module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerCollapse
public import Aurora.Mounts.Rv64SailMount.CoreLower
public import Aurora.Link.SemanticType.Sail

/-!
# Collapsing RV64 instruction words

The guest is a partial map from addresses to 32-bit words. Fetch, decoding and
the reference step are those of `Aurora.Mounts.Rv64SailMount`. `sailWordTable`
reads its step regions over the word machine of `TowerCompiler`, so the
residualizer emits a schedule for the collapsed program directly from the
image. `towerCollapse_rv64_sound` relates a successful evaluation of the
collapsed Core term to that many reference steps on those words.

The translation accepts regions that touch only registers: word arithmetic
without right shifts, variable shifts, 32-bit forms, high multiplication or
division, every comparison, and all direct and indirect jumps. Loads, stores,
traps that need them and the remaining operators have no image in the word
machine, and `sailWordTable` does not fetch them. The word machine's memory
is a view of physical doublewords that the accepted programs leave unchanged.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe
open Aurora.Mounts.Rv64SailMount
open Aurora.Link (SailImage rv64SailCodeMachine rv64SailCodeTable)

set_option autoImplicit false
set_option backward.match.sparseCases false

/-! ## Registers and valuations -/

theorem sailRegIdx_ofIdx : ∀ i < 50, sailRegIdx (sailRegOfIdx i) = i := by decide

abbrev SailVal := rv64SailSig.Val

/-- The word machine numbers registers. Physical doublewords are visible in
every space. Nothing in the accepted fragment writes them. -/
@[expose] def wordVal (v : SailVal) : Val :=
  ⟨v.pc, fun i => if i < 50 then v.regs (sailRegOfIdx i) else 0,
    fun _ a => (v.mem.phys a.toNat).toBitVec, v.meter⟩

theorem wordVal_reg (v : SailVal) (r : Rv64SailReg) : (wordVal v).regs (sailRegIdx r) = v.regs r := by
  show (if sailRegIdx r < 50 then v.regs (sailRegOfIdx (sailRegIdx r)) else 0) = v.regs r
  rw [ite_eq_left (sailRegIdx_lt r), sailRegOfIdx_idx]

/-! ## Operators -/

@[expose] def orT (a b : Operand) : Operand :=
  .bin .bitXor (.bin .bitAnd a (.bin .bitXor b (.const (BitVec.allOnes 64)))) b

@[expose] def biasT (a : Operand) : Operand := .un 0x8000000000000000#64 a

/-- A comparison of the mount as a guard of the word machine. -/
@[expose] def guardT (op : Rv64SailPredOp) (a b : Operand) : Option Guard :=
  match op with
  | .bop .beq => some (.pnot (.por (.cmp false a b) (.cmp true a b)))
  | .bop .bne => some (.por (.cmp false a b) (.cmp true a b))
  | .bop .blt => some (.cmp false (biasT a) (biasT b))
  | .bop .bge => some (.pnot (.cmp false (biasT a) (biasT b)))
  | .bop .bltu => some (.cmp false a b)
  | .bop .bgeu => some (.pnot (.cmp false a b))
  | .testBit n =>
    if n < 64 then some (.cmp false (.const 0) (.bin .bitAnd a (.const (BitVec.twoPow 64 n)))) else none
  | .aligned4Pred => some (.pnot (.cmp false (.const 0) (.bin .bitAnd a (.const 3#64))))

/-- Choose an operand by a guard. -/
@[expose] def chooseT : Guard → Operand → Operand → Operand
  | .litBool b, t, e => if b then t else e
  | .cmp rev a b, t, e => .select rev a b t e
  | .pnot p, t, e => chooseT p e t
  | .pand p q, t, e => chooseT p (chooseT q t e) e
  | .por p q, t, e => chooseT p t (chooseT q t e)

theorem chooseT_eval (v : Val) (env : List Word) (p : Guard) : ∀ t e : Operand,
    evalTerm v env (chooseT p t e) = if evalPred v env p then evalTerm v env t else evalTerm v env e := by
  induction p with
  | litBool b => intro t e; cases b <;> rfl
  | cmp => intro t e; rfl
  | pnot p ih => intro t e; rw [chooseT, ih, evalPred]; cases evalPred v env p <;> rfl
  | pand p q ip iq =>
    intro t e; rw [chooseT, ip, iq, evalPred]; cases evalPred v env p <;> cases evalPred v env q <;> rfl
  | por p q ip iq =>
    intro t e; rw [chooseT, ip, iq, evalPred]; cases evalPred v env p <;> cases evalPred v env q <;> rfl

@[expose] def bitT (op : Rv64BOp) (a b : Operand) : Option Operand :=
  (guardT (.bop op) a b).map fun p => chooseT p (.const 1) (.const 0)

@[expose] def unT : Rv64SailOp1 → Operand → Option Operand
  | .vectorBase, a => some (.bin .bitAnd a (.const (~~~3#64)))
  | .add4, a => some (.un 4#64 a)
  | .addImm12 i, a => some (.un (i.signExtend 64) a)
  | .addImm13 i, a => some (.un (i.signExtend 64) a)
  | .addImm21 i, a => some (.un (i.signExtend 64) a)
  | .addUimm i, a => some (.un (uimm i) a)
  | .jalrTarget i, a => some (.bin .bitAnd (.un (i.signExtend 64) a) (.const (~~~1#64)))
  | .iop .addi i, a => some (.un (i.signExtend 64) a)
  | .iop .slti i, a => bitT .blt a (.const (i.signExtend 64))
  | .iop .sltiu i, a => bitT .bltu a (.const (i.signExtend 64))
  | .iop .xori i, a => some (.bin .bitXor a (.const (i.signExtend 64)))
  | .iop .ori i, a => some (orT a (.const (i.signExtend 64)))
  | .iop .andi i, a => some (.bin .bitAnd a (.const (i.signExtend 64)))
  | .sop .slli s, a => some (.bin .mul a (.const (BitVec.twoPow 64 s.toNat)))
  | _, _ => none

@[expose] def binT : Rv64SailOp2 → Operand → Operand → Option Operand
  | .rop .add, a, b => some (.bin .add a b)
  | .rop .sub, a, b => some (.bin .sub a b)
  | .rop .xor, a, b => some (.bin .bitXor a b)
  | .rop .and, a, b => some (.bin .bitAnd a b)
  | .rop .or, a, b | .bitOr, a, b => some (orT a b)
  | .rop .slt, a, b => bitT .blt a b
  | .rop .sltu, a, b => bitT .bltu a b
  | .mop .mul, a, b => some (.bin .mul a b)
  | _, _, _ => none

@[expose] def termT : StepTerm rv64SailSig → Option Operand
  | .reg r => some (.reg (sailRegIdx r))
  | .pc => some .pc
  | .const w => some (.const w)
  | .bvar i => some (.bvar i)
  | .un op a => (termT a).bind (unT op)
  | .bin op a b => (termT a).bind fun a => (termT b).bind (binT op a)
  | .select op a b t e => (termT a).bind fun a => (termT b).bind fun b =>
      (termT t).bind fun t => (termT e).bind fun e => (guardT op a b).map fun p => chooseT p t e

@[expose] def predT : StepPred rv64SailSig → Option Guard
  | .litBool b => some (.litBool b)
  | .cmp op a b => (termT a).bind fun a => (termT b).bind (guardT op a)
  | .pnot p => (predT p).map .pnot
  | .pand p q => (predT p).bind fun p => (predT q).map (.pand p)
  | .por p q => (predT p).bind fun p => (predT q).map (.por p)

@[expose] def nextT : NextCtrl rv64SailSig Unit → Option Control
  | .jump t => (termT t).map .jump
  | .fault c => some (.fault c)
  | _ => none

@[expose] def writesT : List (Rv64SailReg × StepTerm rv64SailSig) → Option Writes
  | [] => some []
  | (r, t) :: rest => (termT t).bind fun t => (writesT rest).map ((sailRegIdx r, t) :: ·)

/-- A register-only step region of the mount over the word machine. -/
@[expose] def regionT : StepRegion rv64SailSig Unit → Option Region
  | .letVal pol t k => (termT t).bind fun t => (regionT k).map (.letVal pol t)
  | .specCapCheck p k => (predT p).bind fun p => (regionT k).map (.specCapCheck p)
  | .gammaMux p t e => (predT p).bind fun p => (regionT t).bind fun t => (regionT e).map (.gammaMux p t)
  | .commit ws [] cost next => (writesT ws).bind fun ws => (nextT next).map (.commit ws [] cost)
  | _ => none

/-! ## Agreement -/

/-! ### Comparisons and disjunction by the operations at hand -/

private theorem or_via_xor (a b : BitVec 64) :
    (a &&& (b ^^^ BitVec.allOnes 64)) ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_allOnes,
    hi, decide_true]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem beq_via_ult (a b : BitVec 64) : (a == b) = (!a.ult b && !b.ult a) := by
  by_cases h : a = b
  · subst h
    simp [BitVec.ult]
  · have hne : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [beq_false_of_ne h]
    simp only [BitVec.ult]
    by_cases hlt : a.toNat < b.toNat
    · simp [hlt]
    · have hgt : b.toNat < a.toNat := by omega
      simp [hlt, hgt]

private theorem offset_lt (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    ((if 2 * a < 18446744073709551616 then (a : Int) else (a : Int) - 18446744073709551616) <
      (if 2 * b < 18446744073709551616 then (b : Int) else (b : Int) - 18446744073709551616)) ↔
    (a + 9223372036854775808) % 18446744073709551616 <
      (b + 9223372036854775808) % 18446744073709551616 := by
  by_cases h₁ : 2 * a < 18446744073709551616 <;> by_cases h₂ : 2 * b < 18446744073709551616 <;>
    simp only [h₁, h₂, ↓reduceIte] <;> omega

private theorem slt_via_add (a b : BitVec 64) :
    a.slt b = (a + 0x8000000000000000#64).ult (b + 0x8000000000000000#64) := by
  have key := offset_lt a.toNat b.toNat a.isLt b.isLt
  rw [BitVec.slt, BitVec.ult, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_add, BitVec.toNat_add]
  exact decide_eq_decide.mpr key

private theorem testBit_via_and (a : BitVec 64) (bit : Nat) (h : bit < 64) :
    a.getLsbD bit = (0#64).ult (a &&& BitVec.twoPow 64 bit) := by
  rw [BitVec.and_twoPow]
  cases a.getLsbD bit
  · simp [BitVec.ult]
  · have hp : 2 ^ bit < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    simp only [↓reduceIte, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_twoPow,
      Nat.mod_eq_of_lt hp]
    exact (decide_eq_true (Nat.pow_pos (by decide))).symm

private theorem aligned4_via_and (a : BitVec 64) :
    aligned4 a = !(0#64).ult (a &&& 3#64) := by
  have h3 : (a &&& 3#64).toNat = a.toNat % 4 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 2
  have he : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
    simp [BitVec.extractLsb'_toNat]
  unfold aligned4
  by_cases h : a.toNat % 4 = 0
  · have h1 : a.extractLsb' 0 2 = 0#2 := BitVec.eq_of_toNat_eq (by rw [he, h]; rfl)
    simp [h1, BitVec.ult, h3, h]
  · have h1 : a.extractLsb' 0 2 ≠ 0#2 := fun e => h (by rw [← he, e]; rfl)
    have hp : 0 < a.toNat % 4 := Nat.pos_of_ne_zero h
    simp [beq_false_of_ne h1, BitVec.ult, h3, hp]

theorem orT_eval (v : Val) (env : List Word) (a b : Operand) :
    evalTerm v env (orT a b) = evalTerm v env a ||| evalTerm v env b := by
  refine Eq.trans ?_ (or_via_xor _ _)
  show evalBvBin .bitXor (evalBvBin .bitAnd _ (evalBvBin .bitXor _ _)) _ = _
  rw [evalBvBin_bitXor, evalBvBin_bitAnd, evalBvBin_bitXor]
  rfl

theorem guardT_eval (v : Val) (env : List Word) (op : Rv64SailPredOp) (a b : Operand) (p : Guard)
    (h : guardT op a b = some p) :
    evalPred v env p = rv64SailSig.evalPred op (evalTerm (Sig := word64MachineSig) v env a) (evalTerm (Sig := word64MachineSig) v env b) := by
  have eqv : ∀ x y : Word, (x == y) = !(x.ult y || y.ult x) := fun x y => by
    rw [beq_via_ult]; cases x.ult y <;> cases y.ult x <;> rfl
  cases op with
  | bop o =>
    cases o <;> cases h
    · exact (eqv _ _).symm
    · show _ = !(_ == _)
      rw [eqv, Bool.not_not]; rfl
    · exact (slt_via_add _ _).symm
    · exact congrArg (!·) (slt_via_add _ _).symm
    · rfl
    · rfl
  | testBit n =>
    rw [guardT] at h
    split at h
    · rename_i hn
      cases h
      show BitVec.ult _ (evalBvBin .bitAnd _ _) = _
      rw [evalBvBin_bitAnd]
      exact (testBit_via_and _ n hn).symm
    · cases h
  | aligned4Pred =>
    cases h
    show (!BitVec.ult _ (evalBvBin .bitAnd _ _)) = _
    rw [evalBvBin_bitAnd]
    exact (aligned4_via_and _).symm

theorem bitT_eval (v : Val) (env : List Word) (op : Rv64BOp) (a b t : Operand)
    (h : bitT op a b = some t) :
    evalTerm v env t = rvBit (op.cond (evalTerm v env a) (evalTerm v env b)) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [chooseT_eval, guardT_eval v env _ a b p hp]
  rfl

theorem unT_eval (v : Val) (env : List Word) (op : Rv64SailOp1) (a t : Operand)
    (h : unT op a = some t) : evalTerm v env t = rv64SailSig.evalOp1 op (evalTerm (Sig := word64MachineSig) v env a) := by
  cases op with
  | iop o i =>
    cases o with
    | slti => exact bitT_eval v env .blt a _ t h
    | sltiu => exact bitT_eval v env .bltu a _ t h
    | addi => cases h; rfl
    | xori => cases h; exact evalBvBin_bitXor _ _
    | ori => cases h; exact orT_eval v env a _
    | andi => cases h; exact evalBvBin_bitAnd _ _
  | sop o s =>
    cases o <;> cases h
    exact (BitVec.shiftLeft_eq_mul_twoPow _ _).symm
  | vectorBase | jalrTarget => cases h; exact evalBvBin_bitAnd _ _
  | add4 | addImm12 | addImm13 | addImm21 | addUimm => cases h; rfl
  | sopW | addiw | extractSpv | extractSpp => cases h

theorem binT_eval (v : Val) (env : List Word) (op : Rv64SailOp2) (a b t : Operand)
    (h : binT op a b = some t) :
    evalTerm v env t = rv64SailSig.evalOp2 op (evalTerm (Sig := word64MachineSig) v env a) (evalTerm (Sig := word64MachineSig) v env b) := by
  cases op with
  | rop o =>
    cases o with
    | slt => exact bitT_eval v env .blt a b t h
    | sltu => exact bitT_eval v env .bltu a b t h
    | add | sub => cases h; rfl
    | xor => cases h; exact evalBvBin_bitXor _ _
    | and => cases h; exact evalBvBin_bitAnd _ _
    | or => cases h; exact orT_eval v env a b
    | sll | srl | sra => cases h
  | bitOr => cases h; exact orT_eval v env a b
  | mop o => cases o <;> cases h; rfl
  | rwop | mwop | ecallCause | setHstatSpv | setHstatSpvp | setSstatSpp => cases h

theorem termT_eval (v : SailVal) (env : List Word) (x : StepTerm rv64SailSig) :
    ∀ t, termT x = some t → evalTerm (wordVal v) env t = evalTerm v env x := by
  induction x with
  | reg r => intro t h; cases h; exact wordVal_reg v r
  | pc | const | bvar => intro t h; cases h; rfl
  | un op a ih =>
    intro t h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [unT_eval _ _ op a' t h, ih a' ha]; rfl
  | bin op a b ia ib =>
    intro t h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [binT_eval _ _ op a' b' t h, ia a' ha, ib b' hb]; rfl
  | select op a b x y ia ib ix iy =>
    intro t h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x', hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [chooseT_eval, guardT_eval _ _ op a' b' p hp, ia a' ha, ib b' hb, ix x' hx, iy y' hy]; rfl

theorem predT_eval (v : SailVal) (env : List Word) (x : StepPred rv64SailSig) :
    ∀ p, predT x = some p → evalPred (wordVal v) env p = evalPred v env x := by
  induction x with
  | litBool => intro p h; cases h; rfl
  | cmp op a b =>
    intro p h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [guardT_eval _ _ op a' b' p h, termT_eval v env a a' ha, termT_eval v env b b' hb]; rfl
  | pnot x ih =>
    intro p h
    obtain ⟨x', hx, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalPred, ih x' hx]; rfl
  | pand x y ix iy | por x y ix iy =>
    intro p h
    obtain ⟨x', hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y', hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalPred, ix x' hx, iy y' hy]; rfl

theorem writesT_eval (v : SailVal) (env : List Word) : (ws : List (Rv64SailReg × StepTerm rv64SailSig)) →
    ∀ xs, writesT ws = some xs →
      updateRegs word64MachineSig (wordVal v).regs (xs.map fun p => (p.1, evalTerm (wordVal v) env p.2)) =
        fun i => if i < 50 then
          updateRegs rv64SailSig v.regs (ws.map fun p => (p.1, evalTerm v env p.2)) (sailRegOfIdx i) else 0
  | [], xs, h => by cases h; rfl
  | (r, x) :: rest, xs, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := writesT_eval v env rest ys hy
    funext i
    show (if (i == sailRegIdx r) = true then evalTerm (wordVal v) env t else
      updateRegs word64MachineSig _ _ i) = _
    rw [ih, termT_eval v env x t ht]
    show (if (i == sailRegIdx r) = true then evalTerm v env x else if i < 50 then _ else 0) =
      if i < 50 then (if decide (sailRegOfIdx i = r) = true then evalTerm v env x else _) else 0
    by_cases hi : i < 50
    · simp only [hi, ↓reduceIte]
      by_cases he : i = sailRegIdx r
      · rw [ite_eq_left (beq_iff_eq.mpr he), ite_eq_left (decide_eq_true (by rw [he, sailRegOfIdx_idx]))]
      · have ne : sailRegOfIdx i ≠ r := fun e => he (by rw [← e, sailRegIdx_ofIdx i hi])
        rw [ite_eq_right (fun h => he (beq_iff_eq.mp h)), ite_eq_right (fun h => ne (of_decide_eq_true h))]
    · have ne : i ≠ sailRegIdx r := fun e => hi (e ▸ sailRegIdx_lt r)
      simp only [hi, ↓reduceIte]
      rw [ite_eq_right (fun h => ne (beq_iff_eq.mp h))]

/-- **The word region steps as the mounted region does.** Costs, faults and
the out-of-meter case are included. -/
theorem regionT_eval (v : SailVal) (x : StepRegion rv64SailSig Unit) :
    ∀ (r : Region), regionT x = some r → ∀ (env : List Word) (sp sp' : List (Word × Nat))
      (cost n n' : Nat) (d d' : Bool),
      (evalStepRegionAux v env sp cost n d x).1.mapState wordVal =
        (evalStepRegionAux (wordVal v) env sp' cost n' d' r).1 := by
  induction x with
  | letVal pol t k ih =>
    intro r h env sp sp' cost n n' d d'
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalStepRegionAux, evalStepRegionAux, termT_eval v env t t' ht]
    exact ih k' hk _ _ _ _ _ _ _ _
  | letLoad => intro r h; cases h
  | specCapCheck p k ih =>
    intro r h env sp sp' cost n n' d d'
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalStepRegionAux, evalStepRegionAux]
    dsimp only
    rw [predT_eval v env p p' hp]
    cases evalPred v env p
    · rfl
    · exact ih k' hk _ _ _ _ _ _ _ _
  | gammaMux p t e it ie =>
    intro r h env sp sp' cost n n' d d'
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalStepRegionAux, evalStepRegionAux]
    dsimp only
    rw [predT_eval v env p p' hp]
    cases evalPred v env p
    · exact ie e' he _ _ _ _ _ _ _ _
    · exact it t' ht _ _ _ _ _ _ _ _
  | commit ws ss c next =>
    intro r h env sp sp' cost n n' d d'
    cases ss with
    | cons => cases h
    | nil =>
      obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      have hw := writesT_eval v env ws xs hx
      rw [evalStepRegionAux, evalStepRegionAux]
      dsimp only [evalCommitStores]
      rw [show (wordVal v).meter = v.meter from rfl]
      cases decide (cost + c + 0 ≤ v.meter) with
      | false => rfl
      | true =>
        cases next with
        | fault => cases hk; rfl
        | jump t =>
          obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp hk
          have hp := termT_eval v env t t' ht
          show IsaStepOutcome.next _ = IsaStepOutcome.next _
          refine congrArg IsaStepOutcome.next ?_
          show MachineSig.Val.mk _ _ _ _ = MachineSig.Val.mk _ _ _ _
          exact congr (congr (congr (congrArg MachineSig.Val.mk hp.symm) hw.symm) rfl) rfl
        | envCall | halt | haltWord => cases hk

/-! ## The table of an instruction image -/

/-- The instruction at `pc`, if it is aligned, decodes, and is register-only. -/
@[expose] def wordOp (img : SailImage) (pc : Word) : Option Rv64SailInstr :=
  if aligned4 pc then
    ((img pc).bind decodeRv64Word).filter fun op => (regionT (rv64SailSem op)).isSome
  else none

@[expose] def wordImage (img : SailImage) : StaticImage Word Rv64SailInstr := ⟨wordOp img⟩

/-- The reference machine on a pinned image. Fetch is restricted to the
instructions the word machine can express. The step is unrestricted. -/
abbrev sailWordMachine (img : SailImage) : Machine where
  State := Rv64SailState
  Op := Rv64SailInstr
  EnvReq := Unit
  fetch := fun s => wordOp img s.pc
  step := (rv64SailCodeMachine img).step

@[expose] def sailWordVal (s : Rv64SailState) : Val := wordVal (rv64SailEnc s)

theorem wordOp_spec {img : SailImage} {pc : Word} {op : Rv64SailInstr} (h : wordOp img pc = some op) :
    aligned4 pc = true ∧ (∃ w, img pc = some w ∧ decodeRv64Word w = some op) ∧
      ∃ r, regionT (rv64SailSem op) = some r := by
  unfold wordOp at h
  split at h
  · rename_i ha
    obtain ⟨hb, hs⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨ha, Option.bind_eq_some_iff.mp hb, Option.isSome_iff_exists.mp hs⟩
  · cases h

/-- Every row is the mount's row for the decoded word, read over the word
machine. The unused default is a fault. -/
@[expose] def sailWordTable (img : SailImage) : Table (sailWordMachine img) word64MachineSig where
  enc := sailWordVal
  sem := fun op => (regionT (rv64SailSem op)).getD (.commit [] [] 0 (.fault faultIllegalInstr))
  sound := by
    intro s op hf
    obtain ⟨ha, ⟨w, hw, hd⟩, r, hr⟩ := wordOp_spec hf
    have fetched : (rv64SailCodeMachine img).fetch s = some op := by
      show rv64SailFetch { s with code := img } = _
      simp only [rv64SailFetch, ha, ↓reduceIte, hw, hd]
    have step := (rv64SailCodeTable img).sound s op fetched
    have lift : ((rv64SailCodeMachine img).step s).mapState sailWordVal =
        (((rv64SailCodeMachine img).step s).mapState rv64SailEnc).mapState wordVal := by
      cases (rv64SailCodeMachine img).step s <;> rfl
    show ((rv64SailCodeMachine img).step s).mapState sailWordVal = _
    rw [lift, show ((rv64SailCodeMachine img).step s).mapState rv64SailEnc = _ from step, hr]
    exact regionT_eval (rv64SailEnc s) (rv64SailSem op) r hr [] [] [] 0 0 0 true true

theorem sailWord_immutable (img : SailImage) (n : Nat) (s : Rv64SailState) :
    CodeImmutableAlong (sailWordTable img) (wordImage img) n s := by
  induction n generalizing s with
  | zero => simp only [CodeImmutableAlong]
  | succ n ih => exact ⟨rfl, fun next _ => ih next⟩

/-- The Core state that a guest state starts the collapsed program in. The
word credit covers the fixed cost of one unit per instruction. -/
@[expose] def guestState (st : MachineState) (s : Rv64SailState) (credit : Nat) : Prop :=
  sailWordVal s = funded st credit

/-- **Collapse of instruction words.** Residualize a list of addresses of an
image of 32-bit words and collapse the result to one Core term. If that term
succeeds, then the reference RV64 machine, started in any state that encodes
to the same registers, takes one step per address on those words and ends in a
state that encodes to the term's final registers, program counter and meter. -/
theorem towerCollapse_rv64_sound (p : CapPolicy) (img : SailImage) (pcs : List Word)
    (block : ResidualBlock word64MachineSig Unit) (c : CapVal) (lease j : Word)
    (st : MachineState) (result : Word × Word) (t : MachineState)
    (hr : residualize (sailWordTable img) (wordImage img) pcs = some block)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p block.steps)).1 = .ok result t) :
    ∃ cost ≤ (block.steps.map (fun x => fixedBudget x.2)).sum, ∀ slack (s : Rv64SailState),
      guestState st s (cost + slack) →
      ∃ u : Rv64SailState, runMachineSteps (rv64SailCodeMachine img) pcs.length s = some u ∧
        guestState t u slack := by
  obtain ⟨cost, le, run⟩ := towerCollapse_residualize_sound p (sailWordTable img) (wordImage img)
    pcs block c lease j st result t hr h
  refine ⟨cost, le, fun slack s hs => ?_⟩
  obtain ⟨u, hu, he⟩ := run slack s hs (sailWord_immutable img _ s)
  have same : ∀ n x, runMachineSteps (sailWordMachine img) n x =
      runMachineSteps (rv64SailCodeMachine img) n x := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [runMachineSteps, runMachineSteps]
      cases (rv64SailCodeMachine img).step x <;> first | rfl | exact ih _
  exact ⟨u, (same _ _).symm.trans hu, he⟩

/-! ## A guest given as words -/

/-- `addi x5, x0, 5; addi x6, x5, 37; bne x5, x6, +8; addi x10, x0, 9;
sltu x10, x5, x6` at address `0x1000`. -/
@[expose] def branchGuest : SailImage := fun pc =>
  if pc == 0x1000 then some 0x00500293 else if pc == 0x1004 then some 0x02528313
  else if pc == 0x1008 then some 0x00629463 else if pc == 0x100c then some 0x00900513
  else if pc == 0x1010 then some 0x0062B533 else none

/-- The taken path skips the fourth word. -/
@[expose] def branchPcs : List Word := [0x1000, 0x1004, 0x1008, 0x1010]

/-- What the residualizer emits: two additions of an immediate, the inequality
guard with its aligned target, and the comparison as a choice of constants. -/
@[expose] def branchBlock : ResidualBlock word64MachineSig Unit :=
  let next : Control := .jump (.un 4 .pc)
  let target : Operand := .un 8 .pc
  ⟨[(0x1000, .commit [(5, .un 5 (.const 0))] [] 1 next),
    (0x1004, .commit [(6, .un 37 (.reg 5))] [] 1 next),
    (0x1008, .gammaMux (.por (.cmp false (.reg 5) (.reg 6)) (.cmp true (.reg 5) (.reg 6)))
      (.gammaMux (.pnot (.cmp false (.const 0) (.bin .bitAnd target (.const 3))))
        (.commit [] [] 1 (.jump target)) (.commit [] [] 1 (.fault faultJumpMisaligned)))
      (.commit [] [] 1 next)),
    (0x1010, .commit [(10, .select false (.reg 5) (.reg 6) (.const 1) (.const 0))] [] 1 next)]⟩

/-- Start the collapsed program from a guest state. -/
@[expose] def entryState (s : Rv64SailState) : MachineState :=
  { sampleState with
    pc := s.pc, regs := (sailWordVal s).regs, mem := (sailWordVal s).mem, meter := 0 }

theorem branchBlock_residualizes :
    residualize (sailWordTable branchGuest) (wordImage branchGuest) branchPcs = some branchBlock := by
  have h0 : (wordImage branchGuest).lookup 0x1000 = some (.itype .addi 5 0 5) := by decide +kernel
  have h1 : (wordImage branchGuest).lookup 0x1004 = some (.itype .addi 6 5 37) := by decide +kernel
  have h2 : (wordImage branchGuest).lookup 0x1008 = some (.branch .bne 5 6 8) := by decide +kernel
  have h3 : (wordImage branchGuest).lookup 0x1010 = some (.rtype .sltu 10 5 6) := by decide +kernel
  simp only [branchPcs, residualize, h0, h1, h2, h3]
  rfl

private theorem ref_write {p : CapPolicy} {c : CapVal} {st : MachineState} {pc j : Word} {r n : Nat}
    {x t : Operand} {rs : AddrProgram} (hp : st.pc = pc) : ∃ (j' : Word) (st' : MachineState),
    (addrProgramRef p c ((pc, .commit [(r, x)] [] n (.jump t)) :: rs) j st).1 =
      (addrProgramRef p c rs j' st').1 ∧ st'.pc = evalTerm (snapshot st pc) [] t ∧
      st'.regs = updateRegs word64MachineSig st.regs [(r, evalTerm (snapshot st pc) [] x)] := by
  subst hp
  rw [addrProgramRef, beq_self_eq_true, ite_eq_left rfl]
  exact ⟨_, { st with
    pc := evalTerm (snapshot st st.pc) [] t
    regs := updateRegs word64MachineSig st.regs [(r, evalTerm (snapshot st st.pc) [] x)] },
    rfl, rfl, rfl⟩

private theorem ref_jump {p : CapPolicy} {c : CapVal} {st : MachineState} {pc j : Word} {n : Nat}
    {t : Operand} {rs : AddrProgram} (hp : st.pc = pc) : ∃ st' : MachineState,
    (addrProgramRef p c ((pc, .commit [] [] n (.jump t)) :: rs) j st).1 =
      (addrProgramRef p c rs j st').1 ∧ st'.pc = evalTerm (snapshot st pc) [] t ∧
      st'.regs = st.regs := by
  subst hp
  rw [addrProgramRef, beq_self_eq_true, ite_eq_left rfl]
  exact ⟨{ st with pc := evalTerm (snapshot st st.pc) [] t }, rfl, rfl, rfl⟩

private theorem ref_taken {p : CapPolicy} {c : CapVal} {st : MachineState} {pc j : Word}
    {g : Guard} {t e : Region} {rs : AddrProgram} (hp : st.pc = pc)
    (hg : evalPred (snapshot st pc) [] g = true) :
    (addrProgramRef p c ((pc, .gammaMux g t e) :: rs) j st).1 =
      (addrProgramRef p c ((pc, t) :: rs) j st).1 := by
  subst hp
  rw [addrProgramRef, addrProgramRef, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl,
    regionRef, hg, ite_eq_left rfl]

private theorem branchBlock_runs (s : Rv64SailState) (hp : s.pc = 0x1000) :
    ∃ (result : Word × Word) (t : MachineState),
      (evalSem (inputs sampleCap (entryState s).pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) (entryState s)
        (collapseAddrMetaTurtle4 samplePolicy branchBlock.steps)).1 = .ok result t ∧
      t.pc = 0x1014 ∧ t.regs 10 = 1 := by
  have run : ∃ (j : Word) (t : MachineState),
      (addrProgramRef samplePolicy sampleCap branchBlock.steps 0 (entryState s)).1 = .ok j t ∧
        t.pc = 0x1014 ∧ t.regs 10 = 1 := by
    obtain ⟨j1, s1, e1, p1, r1⟩ := ref_write (p := samplePolicy) (c := sampleCap)
      (st := entryState s) (pc := 0x1000) (j := 0) (n := 1) (rs := branchBlock.steps.drop 1)
      (r := 5) (x := .un 5 (.const 0)) (t := .un 4 .pc) hp
    have x5 : s1.regs 5 = 5 := by rw [r1]; rfl
    obtain ⟨j2, s2, e2, p2, r2⟩ := ref_write (p := samplePolicy) (c := sampleCap)
      (st := s1) (pc := 0x1004) (j := j1) (n := 1) (rs := branchBlock.steps.drop 2)
      (r := 6) (x := .un 37 (.reg 5)) (t := .un 4 .pc) p1
    have y5 : s2.regs 5 = 5 := by rw [r2]; exact x5
    have y6 : s2.regs 6 = 42 := by
      rw [r2]
      show BitVec.add (s1.regs 5) 37 = 42
      rw [x5]; rfl
    let aligned : Guard := .pnot (.cmp false (.const 0) (.bin .bitAnd (.un 8 .pc) (.const 3)))
    let go : Region := .commit [] [] 1 (.jump (.un 8 .pc))
    let bad : Region := .commit [] [] 1 (.fault faultJumpMisaligned)
    have e3 := ref_taken (p := samplePolicy) (c := sampleCap) (st := s2) (pc := 0x1008) (j := j2)
      (t := .gammaMux aligned go bad) (e := .commit [] [] 1 (.jump (.un 4 .pc)))
      (rs := branchBlock.steps.drop 3)
      (g := .por (.cmp false (.reg 5) (.reg 6)) (.cmp true (.reg 5) (.reg 6))) p2 (by
        show (BitVec.ult (s2.regs 5) (s2.regs 6) || BitVec.ult (s2.regs 6) (s2.regs 5)) = true
        rw [y5, y6]; rfl)
    have e4 := ref_taken (p := samplePolicy) (c := sampleCap) (st := s2) (pc := 0x1008) (j := j2)
      (g := aligned) (t := go) (e := bad) (rs := branchBlock.steps.drop 3) p2 (by
        show (!BitVec.ult 0 (evalBvBin .bitAnd (0x1010 : Word) 3)) = true
        rw [evalBvBin_bitAnd]; rfl)
    obtain ⟨s3, e5, p3, r3⟩ := ref_jump (p := samplePolicy) (c := sampleCap)
      (st := s2) (pc := 0x1008) (j := j2) (n := 1) (rs := branchBlock.steps.drop 3) (t := .un 8 .pc) p2
    obtain ⟨j4, s4, e6, p4, r4⟩ := ref_write (p := samplePolicy) (c := sampleCap)
      (st := s3) (pc := 0x1010) (j := j2) (n := 1) (rs := []) (r := 10)
      (x := .select false (.reg 5) (.reg 6) (.const 1) (.const 0)) (t := .un 4 .pc) p3
    refine ⟨j4, s4, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), p4, ?_⟩
    rw [r4]
    show (if BitVec.ult (s3.regs 5) (s3.regs 6) = true then (1 : Word) else 0) = 1
    rw [r3, y5, y6]; rfl
  obtain ⟨j, t, h, hpc, h10⟩ := run
  rw [towerCollapse_addr_sound]
  generalize addrProgramRef samplePolicy sampleCap branchBlock.steps 0 (entryState s) = z at h
  obtain ⟨out, obs⟩ := z
  cases h
  exact ⟨_, _, rfl, hpc, h10⟩

private theorem branchBlock_budget : (branchBlock.steps.map (fun x => fixedBudget x.2)).sum = 4 := rfl

/-- For every register file, memory and code field, four steps of the
reference machine on the words of `branchGuest` reach `0x1014` with `x10 = 1`.
The proof runs the collapsed Core term, not the machine. -/
theorem branchGuest_runs (s : Rv64SailState) (hp : s.pc = 0x1000)
    (hm : 4 ≤ s.meter) :
    ∃ u : Rv64SailState, runMachineSteps (rv64SailCodeMachine branchGuest) 4 s = some u ∧
      u.pc = 0x1014 ∧ u.regs (.gpr 10) = 1 := by
  obtain ⟨r, t, ok, hpc, h10⟩ := branchBlock_runs s hp
  obtain ⟨cost, le, run⟩ := towerCollapse_rv64_sound samplePolicy branchGuest branchPcs branchBlock
    sampleCap 42 0 (entryState s) r t branchBlock_residualizes ok
  rw [branchBlock_budget] at le
  have start : guestState (entryState s) s (cost + (s.meter - cost)) := by
    show (⟨s.pc, _, _, s.meter⟩ : Val) = ⟨s.pc, _, _, 0 + (cost + (s.meter - cost))⟩
    rw [show 0 + (cost + (s.meter - cost)) = s.meter by omega]
    rfl
  obtain ⟨u, hu, he⟩ := run _ s start
  refine ⟨u, hu, (congrArg MachineSig.Val.pc he).trans hpc, ?_⟩
  exact (congrFun (congrArg MachineSig.Val.regs he) 10).trans h10

end Aurora.Meta.TowerCollapse
end
