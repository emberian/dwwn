module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerCollapse
public import Aurora.Meta.SkewTower.Liveness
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
open Aurora.Mounts.Rv64SailMount.Core (evalPred_beq evalPred_blt evalPred_testBit evalPred_aligned4 evalOp2_or)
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

theorem orT_eval (v : Val) (env : List Word) (a b : Operand) :
    evalTerm v env (orT a b) = evalTerm v env a ||| evalTerm v env b := by
  refine Eq.trans ?_ (evalOp2_or _ _).symm
  show evalBvBin .bitXor (evalBvBin .bitAnd _ (evalBvBin .bitXor _ _)) _ = _
  rw [evalBvBin_bitXor, evalBvBin_bitAnd, evalBvBin_bitXor]
  rfl

theorem guardT_eval (v : Val) (env : List Word) (op : Rv64SailPredOp) (a b : Operand) (p : Guard)
    (h : guardT op a b = some p) :
    evalPred v env p = rv64SailSig.evalPred op (evalTerm (Sig := word64MachineSig) v env a) (evalTerm (Sig := word64MachineSig) v env b) := by
  have eqv : ∀ x y : Word, (x == y) = !(x.ult y || y.ult x) := fun x y => by
    rw [show (x == y) = _ from evalPred_beq x y]; cases x.ult y <;> cases y.ult x <;> rfl
  cases op with
  | bop o =>
    cases o <;> cases h
    · exact (eqv _ _).symm
    · show _ = !(_ == _)
      rw [eqv, Bool.not_not]; rfl
    · exact (evalPred_blt _ _).symm
    · exact congrArg (!·) (evalPred_blt _ _).symm
    · rfl
    · rfl
  | testBit n =>
    rw [guardT] at h
    split at h
    · rename_i hn
      cases h
      show BitVec.ult _ (evalBvBin .bitAnd _ _) = _
      rw [evalBvBin_bitAnd]
      exact (evalPred_testBit _ 0 n hn).symm
    · cases h
  | aligned4Pred =>
    cases h
    show (!BitVec.ult _ (evalBvBin .bitAnd _ _)) = _
    rw [evalBvBin_bitAnd]
    exact (evalPred_aligned4 _ 0).symm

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

private theorem branchBlock_ref (s : Rv64SailState) (hp : s.pc = 0x1000) :
    ∃ (j : Word) (t : MachineState),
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

private theorem branchBlock_runs (s : Rv64SailState) (hp : s.pc = 0x1000) :
    ∃ (result : Word × Word) (t : MachineState),
      (evalSem (inputs sampleCap (entryState s).pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) (entryState s)
        (collapseAddrMetaTurtle4 samplePolicy branchBlock.steps)).1 = .ok result t ∧
      t.pc = 0x1014 ∧ t.regs 10 = 1 := by
  obtain ⟨j, t, h, hpc, h10⟩ := branchBlock_ref s hp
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

/-! ## `TowerRefinement` as a Constructive `SkewImpl` -/

/-- One live, `specCapSafe` step of the uninstrumented `word64MachineSig` table. -/
structure ValTableStep (v₁ v₂ : Val) : Type where
  reg    : Region
  nextEq : (evalStepRegion reg v₁).1 = .next v₂
  safeEq : (evalStepRegion reg v₁).2.specCapSafe = true

/-- Compositional path of live `word64MachineSig` table steps. -/
inductive ValTableTrace : Val → Val → Type where
  | nil  (v : Val) : ValTableTrace v v
  | cons {v₁ v₂ v₃ : Val} (step : ValTableStep v₁ v₂) (rest : ValTableTrace v₂ v₃) :
      ValTableTrace v₁ v₃

namespace ValTableTrace

@[expose] def append : ∀ {v₁ v₂ v₃ : Val},
    ValTableTrace v₁ v₂ → ValTableTrace v₂ v₃ → ValTableTrace v₁ v₃
  | _, _, _, .nil _, t => t
  | _, _, _, .cons s r, t => .cons s (append r t)

theorem nil_append {v₁ v₂ : Val} (t : ValTableTrace v₁ v₂) :
    append (.nil v₁) t = t :=
  rfl

theorem append_nil : ∀ {v₁ v₂ : Val} (t : ValTableTrace v₁ v₂),
    append t (.nil v₂) = t
  | _, _, .nil _ => rfl
  | _, _, .cons s r => congrArg (cons s) (append_nil r)

theorem append_assoc : ∀ {v₁ v₂ v₃ v₄ : Val}
    (f : ValTableTrace v₁ v₂) (g : ValTableTrace v₂ v₃) (h : ValTableTrace v₃ v₄),
    append (append f g) h = append f (append g h)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons s r, g, h => congrArg (cons s) (append_assoc r g h)

@[expose] def regions : ∀ {v₁ v₂ : Val}, ValTableTrace v₁ v₂ → List Region
  | _, _, .nil _ => []
  | _, _, .cons s rest => s.reg :: rest.regions

/-- Source PCs of executed regions, excluding the final destination. -/
@[expose] def visitedPcs : ∀ {v₁ v₂ : Val}, ValTableTrace v₁ v₂ → List Word
  | _, _, .nil _ => []
  | v₁, _, .cons _ rest => v₁.pc :: rest.visitedPcs

theorem tableRun_eq : ∀ {v₁ v₂ : Val} (tr : ValTableTrace v₁ v₂),
    tableRun tr.regions v₁ = some (v₂, true)
  | _, _, .nil _ => rfl
  | _, _, .cons s rest => by
    dsimp only [regions, tableRun]
    rw [s.nextEq, s.safeEq]
    dsimp only [boundary]
    rw [tableRun_eq rest]
    rfl

end ValTableTrace

/-- Abstract computation category of `word64MachineSig.Val` table executions. -/
@[expose] def valTableCat : SkewTower.CompCat where
  State := Val
  Hom := ValTableTrace
  id := ValTableTrace.nil
  comp := ValTableTrace.append
  id_comp := ValTableTrace.nil_append
  comp_id := ValTableTrace.append_nil
  assoc := ValTableTrace.append_assoc

/-- Concrete Core state paired with its rolling journal and explicit forward fixed-cost meter
credit (`funded st credit`). -/
structure FundedCoreState where
  st      : MachineState
  journal : Word
  credit  : Nat

/-- One live Core region transition carrying its fixed-cost debit `cost ≤ fixedBudget reg` from
`credit` (`x.credit = cost + y.credit`) alongside its induced `Val` step. -/
structure FundedCoreStep (p : CapPolicy) (c : CapVal) (x y : FundedCoreState) : Type where
  reg      : Region
  cost     : Nat
  costLe   : cost ≤ fixedBudget reg
  creditEq : x.credit = cost + y.credit
  coreOk   : (regionRef p c x.st.pc x.journal [] reg [] x.st).1 =
               .ok (true, y.st.pc, y.journal) y.st
  valNext  : (evalStepRegion reg (funded x.st x.credit)).1 = .next (funded y.st y.credit)
  valSafe  : (evalStepRegion reg (funded x.st x.credit)).2.specCapSafe = true

/-- Path of live funded Core region evaluations. -/
inductive FundedCoreTrace (p : CapPolicy) (c : CapVal) :
    FundedCoreState → FundedCoreState → Type where
  | nil  (x : FundedCoreState) : FundedCoreTrace p c x x
  | cons {x y z : FundedCoreState} (step : FundedCoreStep p c x y)
         (rest : FundedCoreTrace p c y z) : FundedCoreTrace p c x z

namespace FundedCoreTrace

@[expose] def append {p : CapPolicy} {c : CapVal} :
    ∀ {x y z : FundedCoreState},
      FundedCoreTrace p c x y → FundedCoreTrace p c y z → FundedCoreTrace p c x z
  | _, _, _, .nil _, t => t
  | _, _, _, .cons s r, t => .cons s (append r t)

theorem nil_append {p : CapPolicy} {c : CapVal} {x y : FundedCoreState}
    (t : FundedCoreTrace p c x y) : append (.nil x) t = t :=
  rfl

theorem append_nil {p : CapPolicy} {c : CapVal} :
    ∀ {x y : FundedCoreState} (t : FundedCoreTrace p c x y), append t (.nil y) = t
  | _, _, .nil _ => rfl
  | _, _, .cons s r => congrArg (cons s) (append_nil r)

theorem append_assoc {p : CapPolicy} {c : CapVal} :
    ∀ {w x y z : FundedCoreState}
      (f : FundedCoreTrace p c w x) (g : FundedCoreTrace p c x y) (h : FundedCoreTrace p c y z),
      append (append f g) h = append f (append g h)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons s r, g, h => congrArg (cons s) (append_assoc r g h)

@[expose] def toValTrace {p : CapPolicy} {c : CapVal} :
    ∀ {x y : FundedCoreState},
      FundedCoreTrace p c x y → ValTableTrace (funded x.st x.credit) (funded y.st y.credit)
  | _, _, .nil x => .nil (funded x.st x.credit)
  | _, _, .cons s rest => .cons ⟨s.reg, s.valNext, s.valSafe⟩ (toValTrace rest)

theorem toValTrace_append {p : CapPolicy} {c : CapVal} :
    ∀ {x y z : FundedCoreState}
      (f : FundedCoreTrace p c x y) (g : FundedCoreTrace p c y z),
      toValTrace (append f g) = ValTableTrace.append (toValTrace f) (toValTrace g)
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons s r, g =>
    congrArg (ValTableTrace.cons ⟨s.reg, s.valNext, s.valSafe⟩) (toValTrace_append r g)

end FundedCoreTrace

/-- Concrete computation category of funded Core schedules under `CapPolicy p` and `CapVal c`. -/
@[expose] def coreFundedCat (p : CapPolicy) (c : CapVal) : SkewTower.CompCat where
  State := FundedCoreState
  Hom := FundedCoreTrace p c
  id := FundedCoreTrace.nil
  comp := FundedCoreTrace.append
  id_comp := FundedCoreTrace.nil_append
  comp_id := FundedCoreTrace.append_nil
  assoc := FundedCoreTrace.append_assoc

/-- Span bridge projecting funded Core states `(st, journal, credit)` to `funded st credit : Val`. -/
@[expose] def towerRefinementBridge (p : CapPolicy) (c : CapVal) :
    SkewTower.Bridge valTableCat (coreFundedCat p c) where
  B := coreFundedCat p c
  abstractLeg := {
    mapState x := funded x.st x.credit
    mapHom := FundedCoreTrace.toValTrace
    map_id _ := rfl
    map_comp := FundedCoreTrace.toValTrace_append
  }
  concreteLeg := SkewTower.CompFunctor.id (coreFundedCat p c)

/-- Realization point of `towerRefinementSkew`: requires at least `minEntryCredit` forward fixed-cost
meter credit provisioned at block entry. -/
structure TowerRealizationPoint (minEntryCredit : Nat) : Type where
  state       : FundedCoreState
  provisioned : PLift (minEntryCredit ≤ state.credit)

/-- `TowerRefinement` instantiated as a genuine `SkewImpl`:
`RealizationPoint`s hold pre-credited forward fixed-cost surplus (`minEntryCredit ≤ credit`),
while `ObservationPoint`s accept any post-prefix `(st, journal, remCredit)` (even after `credit`
has drained below `minEntryCredit`). -/
@[expose] def towerRefinementSkew (p : CapPolicy) (c : CapVal) (minEntryCredit : Nat) :
    SkewTower.SkewImpl valTableCat (coreFundedCat p c) where
  bridge := towerRefinementBridge p c
  RealizationPoint := TowerRealizationPoint minEntryCredit
  ObservationPoint := FundedCoreState
  realizeAt r := r.state
  observeAt o := o

/-- `towerRefinementSkew` enjoys zero-slack `Observability` across arbitrary prefixes. -/
@[expose] def towerRefinementSkew_observability (p : CapPolicy) (c : CapVal)
    (minEntryCredit : Nat) :
    (towerRefinementSkew p c minEntryCredit).Observability
      (SkewTower.noSlack (coreFundedCat p c)) :=
  fun _ {z} f =>
    { target := z
      bridgeRun := f
      slack := .nil z
      slackOk := ⟨rfl, rfl⟩
      accountsEq := (FundedCoreTrace.append_nil f).symm }

/-- `towerRefinementSkew` enjoys constructive `StrongInterpretability` under `noSlack`. -/
@[expose] def towerRefinementSkew_strongInterpretability (p : CapPolicy) (c : CapVal)
    (minEntryCredit : Nat) :
    (towerRefinementSkew p c minEntryCredit).StrongInterpretability
      (SkewTower.noSlack (coreFundedCat p c)) where
  uniqueNext := by
    intro x d₁ d₂
    rcases d₁ with ⟨p₁, s₁, ⟨hp₁, hs₁⟩⟩
    rcases d₂ with ⟨p₂, s₂, ⟨hp₂, hs₂⟩⟩
    dsimp only [towerRefinementSkew, towerRefinementBridge, SkewTower.Bridge.converse,
      SkewTower.Bridge.abstractState, SkewTower.CompFunctor.id] at p₁ p₂ s₁ s₂ hp₁ hs₁ hp₂ hs₂
    subst hp₁; subst hs₁; subst hp₂; subst hs₂
    rfl
  faithful := {
    lift := fun _ _ f => ⟨f, rfl⟩
    unique := fun l => by
      rcases l with ⟨g, hEq⟩
      dsimp only [towerRefinementSkew, towerRefinementBridge,
        SkewTower.Bridge.concreteHom, SkewTower.CompFunctor.id] at hEq
      subst hEq
      rfl
  }

private theorem live_regionRef_nextPc (p : CapPolicy) (c : CapVal) (r : Region)
    (j : Word) (st mid : MachineState) (nextPc j' : Word)
    (hr : (regionRef p c st.pc j [] r [] st).1 = .ok (true, nextPc, j') mid) :
    nextPc = mid.pc := by
  let nop : Region := .commit [] [] 0 (.jump .pc)
  have hSched : (scheduled p c [(st.pc, r), (nextPc, nop)] (true, st.pc, j) st).1 =
      .ok j' { mid with regs := mid.regs, pc := nextPc } := by
    dsimp only [scheduled]
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hFull : regionRef p c st.pc j [] r [] st with
    | mk out obs =>
      rw [hFull] at hr
      dsimp only at hr
      subst hr
      dsimp only [seq]
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
  rw [scheduled_eq, ite_eq_left rfl] at hSched
  dsimp only [addrProgramRef] at hSched
  simp only [beq_self_eq_true, ↓reduceIte] at hSched
  cases hFull : regionRef p c st.pc j [] r [] st with
  | mk out obs =>
    rw [hFull] at hr hSched
    dsimp only at hr
    subst hr
    dsimp only [seq] at hSched
    simp only [↓reduceIte] at hSched
    cases hEq : (mid.pc == nextPc) with
    | false =>
      rw [hEq, ite_eq_right (by decide)] at hSched
      cases hSched
    | true =>
      exact (beq_iff_eq.mp hEq).symm

private theorem single_region_funded_step (p : CapPolicy) (c : CapVal) (r : Region)
    (j : Word) (st mid : MachineState) (nextPc j' : Word)
    (hr : (regionRef p c st.pc j [] r [] st).1 = .ok (true, nextPc, j') mid) :
    nextPc = mid.pc ∧
    ∃ cost ≤ fixedBudget r, ∀ slack,
      (evalStepRegion r (funded st (cost + slack))).1 = .next (funded mid slack) ∧
      (evalStepRegion r (funded st (cost + slack))).2.specCapSafe = true := by
  have hPc := live_regionRef_nextPc p c r j st mid nextPc j' hr
  subst hPc
  have hAddr : (addrProgramRef p c [(st.pc, r)] j st).1 = .ok j' mid := by
    dsimp only [addrProgramRef]
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hFull : regionRef p c st.pc j [] r [] st with
    | mk out obs =>
      rw [hFull] at hr
      dsimp only at hr
      subst hr
      rfl
  obtain ⟨cost, hLe, hRun⟩ := addr_success p c [(st.pc, r)] j st j' mid hAddr
  simp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero] at hLe
  refine ⟨rfl, cost, hLe, fun slack => ?_⟩
  obtain ⟨tr, hEv, _, hSafe⟩ := hRun slack
  dsimp only [evalResidualSteps, word64MachineSig, funded] at hEv
  simp only [beq_self_eq_true, ↓reduceIte] at hEv
  cases hOut : (evalStepRegion r (funded st (cost + slack))).1 with
  | envCall _ _ | halted _ _ | fault _ =>
    dsimp only [funded] at hOut
    rw [hOut] at hEv
    cases hEv
  | next v' =>
    have hOut' : (evalStepRegion r ⟨st.pc, st.regs, st.mem, st.meter + (cost + slack)⟩).1 = .next v' := hOut
    rw [hOut'] at hEv
    dsimp only at hEv
    injection hEv with hPair
    injection hPair with hv htr
    subst hv
    subst htr
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hSafe
    exact ⟨rfl, hSafe⟩

/-- Every successful `addrProgramRef` execution lifts into a concrete `FundedCoreTrace` in
`towerRefinementSkew`, whose observed abstract image executes `tableRun` from
`funded st (cost + slack)` to `funded s slack`. Each step starts at the corresponding scheduled
PC and executes the corresponding region, including when a branch skips an address. -/
theorem addrProgramRef_lifts_to_skew (p : CapPolicy) (c : CapVal) (prog : AddrProgram)
    (j : Word) (st : MachineState) (jFinal : Word) (s : MachineState)
    (h : (addrProgramRef p c prog j st).1 = .ok jFinal s) :
    ∃ cost ≤ (prog.map (fun x => fixedBudget x.2)).sum, ∀ slack,
      let rPt : (towerRefinementSkew p c cost).RealizationPoint :=
        ⟨⟨st, j, cost + slack⟩, ⟨Nat.le_add_right cost slack⟩⟩
      ∃ (f : (coreFundedCat p c).Hom rPt.state ⟨s, jFinal, slack⟩),
        let trip := towerRefinementSkew_observability p c cost rPt f
        tableRun ((towerRefinementSkew p c cost).bridge.abstractHom trip.bridgeRun).regions
          (funded st (cost + slack)) = some (funded s slack, true) ∧
        ((towerRefinementSkew p c cost).bridge.abstractHom trip.bridgeRun).regions =
          prog.map Prod.snd ∧
        ((towerRefinementSkew p c cost).bridge.abstractHom trip.bridgeRun).visitedPcs =
          prog.map Prod.fst := by
  induction prog generalizing j st with
  | nil =>
    dsimp only [addrProgramRef, ok] at h
    injection h with hj hs
    subst hj; subst hs
    refine ⟨0, Nat.zero_le _, fun slack => ?_⟩
    change ∃ (f : FundedCoreTrace p c ⟨st, j, 0 + slack⟩ ⟨st, j, slack⟩),
      tableRun (FundedCoreTrace.toValTrace f).regions (funded st (0 + slack)) =
        some (funded st slack, true) ∧
      (FundedCoreTrace.toValTrace f).regions = ([] : AddrProgram).map Prod.snd ∧
      (FundedCoreTrace.toValTrace f).visitedPcs = ([] : AddrProgram).map Prod.fst
    rw [Nat.zero_add]
    exact ⟨.nil ⟨st, j, slack⟩, rfl, rfl, rfl⟩
  | cons hd rs ih =>
    obtain ⟨expected, r⟩ := hd
    dsimp only [addrProgramRef] at h
    split at h
    · rename_i hHit
      have hPc : st.pc = expected := beq_iff_eq.mp hHit
      subst expected
      cases hFull : regionRef p c st.pc j [] r [] st with
      | mk out obs =>
        rw [hFull] at h
        cases out with
        | trapped _ _ => cases h
        | ok e mid =>
          obtain ⟨live, nextPc, jMid⟩ := e
          dsimp only [seq] at h
          cases live with
          | false => cases h
          | true =>
            rw [ite_eq_left rfl] at h
            obtain ⟨rfl, cost₁, le₁, step₁⟩ :=
              single_region_funded_step p c r j st mid nextPc jMid (congrArg Prod.fst hFull)
            obtain ⟨cost₂, le₂, tailFn⟩ := ih jMid mid h
            refine ⟨cost₁ + cost₂, ?_, fun slack => ?_⟩
            · simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add le₁ le₂
            · obtain ⟨fTail, _, hRegsTail, hPcsTail⟩ := tailFn slack
              have hPcsTail' : (FundedCoreTrace.toValTrace fTail).visitedPcs = rs.map Prod.fst :=
                hPcsTail
              have hRegsTail' : (FundedCoreTrace.toValTrace fTail).regions = rs.map Prod.snd :=
                hRegsTail
              obtain ⟨hNext, hSafe⟩ := step₁ (cost₂ + slack)
              let step : FundedCoreStep p c
                  ⟨st, j, (cost₁ + cost₂) + slack⟩ ⟨mid, jMid, cost₂ + slack⟩ :=
                { reg := r
                  cost := cost₁
                  costLe := le₁
                  creditEq := Nat.add_assoc cost₁ cost₂ slack
                  coreOk := congrArg Prod.fst hFull
                  valNext := by rw [Nat.add_assoc]; exact hNext
                  valSafe := by rw [Nat.add_assoc]; exact hSafe }
              let fAll := FundedCoreTrace.cons step fTail
              exact ⟨fAll,
                ValTableTrace.tableRun_eq
                  ((towerRefinementSkew p c (cost₁ + cost₂)).bridge.abstractHom fAll),
                congrArg (List.cons r) hRegsTail',
                congrArg (List.cons st.pc) hPcsTail'⟩
    · cases h

/-- The taken branch skips `0x100c`. For every initial register file, the funded trace enters
the comparison at `0x1010`, leaves at `0x1014` and returns one in register ten. -/
theorem branchBlock_skew_witness (s : Rv64SailState) :
    let st := entryState { s with pc := 0x1000 }
    ∃ (j : Word) (t : MachineState) (cost : Nat),
      (addrProgramRef samplePolicy sampleCap branchBlock.steps 0 st).1 = .ok j t ∧
      t.pc = 0x1014 ∧ t.regs 10 = 1 ∧ cost ≤ 4 ∧
      ∃ f : FundedCoreTrace samplePolicy sampleCap ⟨st, 0, cost + 1⟩ ⟨t, j, 1⟩,
        f.toValTrace.regions = branchBlock.steps.map Prod.snd ∧
        f.toValTrace.visitedPcs = [0x1000, 0x1004, 0x1008, 0x1010] := by
  intro st
  obtain ⟨j, t, hRun, hPc, hReg⟩ := branchBlock_ref { s with pc := 0x1000 } rfl
  obtain ⟨cost, hLe, lift⟩ :=
    addrProgramRef_lifts_to_skew samplePolicy sampleCap branchBlock.steps 0 st j t hRun
  obtain ⟨f, _, hRegions, hPcs⟩ := lift 1
  rw [branchBlock_budget] at hLe
  exact ⟨j, t, cost, hRun, hPc, hReg, hLe, f, hRegions, hPcs⟩

/-! ## Aligned 64-Bit Physical Doubleword RV64 Memory (`ld` & `sd`) -/

/-- Valuation of the RV64 machine mapping physical doublewords into `CapPolicy`'s authorized `bank`
(with non-target spaces zeroed so `writeCell` in `bank` commutes with `writeMem`). -/
@[expose] def wordBankVal (bank : Nat) (v : SailVal) : Val :=
  ⟨v.pc, fun i => if i < 50 then v.regs (sailRegOfIdx i) else 0,
    fun sp a => if sp == bank then (v.mem.phys a.toNat).toBitVec else 0, v.meter⟩

@[expose] def sailBankVal (bank : Nat) (s : Rv64SailState) : Val :=
  wordBankVal bank (rv64SailEnc s)

private theorem evalTerm_wordBankVal (bank : Nat) (v : SailVal) (env : List Word) (t : Operand) :
    evalTerm (wordBankVal bank v) env t = evalTerm (wordVal v) env t := by
  induction t with
  | reg | pc | const | bvar => rfl
  | un _ _ ih => simp only [evalTerm, ih]
  | bin _ _ _ ia ib => simp only [evalTerm, ia, ib]
  | select _ _ _ _ _ ia ib it ie => simp only [evalTerm, ia, ib, it, ie]

private theorem evalPred_wordBankVal (bank : Nat) (v : SailVal) (env : List Word) (g : Guard) :
    evalPred (wordBankVal bank v) env g = evalPred (wordVal v) env g := by
  induction g with
  | litBool => rfl
  | cmp => simp only [evalPred, evalTerm_wordBankVal]
  | pnot _ ih => simp only [evalPred, ih]
  | pand _ _ ia ib | por _ _ ia ib => simp only [evalPred, ia, ib]

/-- For a register-only region `x` with translation `r`, the reference outcome of `x` at `v`,
mapped through `wordBankVal bank`, is the outcome of `r` at `wordBankVal bank v`. `regionT_eval`
is the same statement for `wordVal`; the two valuations differ in memory outside `bank`. -/
theorem regionT_bank_eval (bank : Nat) (v : SailVal) (x : StepRegion rv64SailSig Unit) :
    ∀ (r : Region), regionT x = some r → ∀ (env : List Word) (sp sp' : List (Word × Nat))
      (cost n n' : Nat) (d d' : Bool),
      (evalStepRegionAux v env sp cost n d x).1.mapState (wordBankVal bank) =
        (evalStepRegionAux (wordBankVal bank v) env sp' cost n' d' r).1 := by
  induction x with
  | letVal pol t k ih =>
    intro r h env sp sp' cost n n' d d'
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalStepRegionAux, evalStepRegionAux, evalTerm_wordBankVal, termT_eval v env t t' ht]
    exact ih k' hk _ _ _ _ _ _ _ _
  | letLoad => intro _ h; cases h
  | specCapCheck p k ih =>
    intro r h env sp sp' cost n n' d d'
    obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalStepRegionAux, evalStepRegionAux]
    dsimp only
    rw [evalPred_wordBankVal, predT_eval v env p p' hp]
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
    rw [evalPred_wordBankVal, predT_eval v env p p' hp]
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
      have hMapFn : ∀ (ys : Writes),
          (ys.map fun p => (p.1, evalTerm (wordBankVal bank v) env p.2)) =
          (ys.map fun p => (p.1, evalTerm (wordVal v) env p.2)) := by
        intro ys
        induction ys with
        | nil => rfl
        | cons hd tl ih => rw [List.map_cons, List.map_cons, evalTerm_wordBankVal, ih]
      have hMap := hMapFn xs
      have hw := writesT_eval v env ws xs hx
      rw [evalStepRegionAux, evalStepRegionAux]
      dsimp only [evalCommitStores]
      rw [show (wordBankVal bank v).meter = v.meter from rfl]
      cases decide (cost + c + 0 ≤ v.meter) with
      | false => rfl
      | true =>
        cases next with
        | fault => cases hk; rfl
        | jump t =>
          obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp hk
          have hp : evalTerm (wordBankVal bank v) env t' = evalTerm v env t :=
            (evalTerm_wordBankVal bank v env t').trans (termT_eval v env t t' ht)
          show IsaStepOutcome.next _ = IsaStepOutcome.next _
          refine congrArg IsaStepOutcome.next ?_
          dsimp only [wordBankVal] at hMap ⊢
          rw [hMap]
          change MachineSig.Val.mk (evalTerm v env t) _ _ _ =
            MachineSig.Val.mk (evalTerm (wordBankVal bank v) env t')
              (updateRegs word64MachineSig (wordVal v).regs
                (xs.map fun p => (p.1, evalTerm (wordVal v) env p.2))) _ _
          rw [hp, hw]
        | envCall | halt | haltWord => cases hk

/-- Guard checking 8-byte doubleword alignment `(a &&& 7) == 0`. -/
@[expose] def aligned8Guard (a : Operand) : Guard :=
  .pnot (.cmp false (.const 0#64) (.bin .bitAnd a (.const 7#64)))

/-- Guard checking M-mode physical addressing (`priv == 3`). -/
@[expose] def privMGuard : Guard :=
  .pnot (.por (.cmp false (.reg (sailRegIdx .priv)) (.const 3#64))
              (.cmp true (.reg (sailRegIdx .priv)) (.const 3#64)))

@[expose] def gprOperand (r : Rv64Gpr) : Operand :=
  if r == ⟨0, by decide⟩ then .const 0#64 else .reg (sailRegIdx (.gpr r))

@[expose] def gprWriteOperand (rd : Rv64Gpr) (rhs : Operand) : Writes :=
  if rd == ⟨0, by decide⟩ then [] else [(sailRegIdx (.gpr rd), rhs)]

/-- Lower any RV64 instruction to `word64MachineSig` `Region`, extending register-only `regionT`
with M-mode 8-byte-aligned 64-bit physical doubleword loads (`ld`) and stores (`sd`). -/
@[expose] def instrMemT (bank : Nat) : Rv64SailInstr → Option Region
  | .load .ld rd rs1 imm =>
    let addrOp : Operand := .un (imm.signExtend 64) (gprOperand rs1)
    some (.letVal .neg addrOp
      (.specCapCheck (.pand privMGuard (aligned8Guard (.bvar 0)))
        (.letLoad .pos bank (.bvar 0)
          (.commit (gprWriteOperand rd (.bvar 0)) [] 1 (.jump (.un 4#64 .pc))))))
  | .store .sd rs1 rs2 imm =>
    let addrOp : Operand := .un (imm.signExtend 64) (gprOperand rs1)
    some (.letVal .neg addrOp
      (.specCapCheck (.pand privMGuard (aligned8Guard (.bvar 0)))
        (.commit [] [(bank, .bvar 0, gprOperand rs2)] 1 (.jump (.un 4#64 .pc)))))
  | op => regionT (rv64SailSem op)

private def packWordBytes (w : Word) : Nat → Nat → Word
  | _, 0 => 0#64
  | k, n + 1 => (w.extractLsb' (8 * k) 8).setWidth 64 ||| (packWordBytes w (k + 1) n <<< 8)

private theorem readPhysBytes_eq_packWordBytes (m : Aul4.PhysMem) (a : Nat)
    (ha : a < 18446744073709551616) (hm : a % 8 = 0) :
    ∀ (n k : Nat), k + n ≤ 8 → readPhysBytes m (a + k) n = packWordBytes (m a).toBitVec k n
  | 0, _, _ => rfl
  | n + 1, k, hkn => by
    rw [Core.readPhysBytes_succ, show a + k + 1 = a + (k + 1) by omega,
        readPhysBytes_eq_packWordBytes m a ha hm n (k + 1) (by omega)]
    have hBase : physBase (a + k) = a := by
      unfold physBase
      omega
    have hMod : (a + k) % 8 = k := by omega
    simp only [Core.physByte, hBase, hMod, packWordBytes]

private theorem packWordBytes_getLsbD (w : Word) :
    ∀ (n k i : Nat), k + n ≤ 8 → i < 64 →
      (packWordBytes w k n).getLsbD i = (decide (i < 8 * n) && w.getLsbD (8 * k + i))
  | 0, _, i, _, _ => by
    simp [packWordBytes]
  | n + 1, k, i, hkn, hi => by
    rw [packWordBytes, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · have hLt : i < 8 * (n + 1) := by omega
      simp [hi, h8, hLt]
    · have hiSub : i - 8 < 64 := by omega
      have ih := packWordBytes_getLsbD w n (k + 1) (i - 8) (by omega) hiSub
      have hSubEq : 8 * (k + 1) + (i - 8) = 8 * k + i := by omega
      have hBoundEq : decide (i - 8 < 8 * n) = decide (i < 8 * (n + 1)) :=
        decide_eq_decide.mpr (by omega)
      rw [hSubEq, hBoundEq] at ih
      simp [hi, h8, ih]

/-- On an 8-byte aligned physical address `a < 2^64`, `loadSubwordPhys .ld` equals the 64-bit word `(m a).toBitVec`. -/
theorem aligned8_loadSubwordPhys_ld (m : Aul4.PhysMem) (a : Nat)
    (ha : a < 18446744073709551616) (hm : a % 8 = 0) :
    loadSubwordPhys .ld m a = (m a).toBitVec := by
  dsimp only [loadSubwordPhys, Rv64LOp.bytes]
  have h0 := readPhysBytes_eq_packWordBytes m a ha hm 8 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packWordBytes_getLsbD (m a).toBitVec 8 0 i (by decide) hi]
  simp [hi]

private theorem writeMem_overwrite (m : Aul4.PhysMem) (a : Nat) (u₁ u₂ : UInt64) :
    Aul4.writeMem (Aul4.writeMem m a u₁) a u₂ = Aul4.writeMem m a u₂ := by
  funext x
  unfold Aul4.writeMem
  split <;> rfl

private theorem writeMem_self (m : Aul4.PhysMem) (a : Nat) (u : UInt64) :
    Aul4.writeMem m a u a = u := by
  unfold Aul4.writeMem
  exact ite_eq_left rfl

private def writeWordSteps (old val : Word) : Nat → Nat → Word
  | _, 0 => old
  | k, n + 1 => writeWordSteps (Core.putByte old (val >>> (8 * k)) k) val (k + 1) n

private theorem writePhysBytes_after_first (m : Aul4.PhysMem) (a : Nat)
    (ha : a < 18446744073709551616) (hm : a % 8 = 0) (val : Word) :
    ∀ (n k : Nat) (cur : Word), k + n ≤ 8 →
      writePhysBytes (Aul4.writeMem m a (UInt64.ofBitVec cur)) (a + k) (val >>> (8 * k)) n =
        Aul4.writeMem m a (UInt64.ofBitVec (writeWordSteps cur val k n))
  | 0, _, _, _ => rfl
  | n + 1, k, cur, hkn => by
    rw [Core.writePhysBytes_succ]
    have hBase : physBase (a + k) = a := by
      unfold physBase
      omega
    have hMod : (a + k) % 8 = k := by omega
    rw [hBase, hMod, writeMem_self, UInt64.toBitVec_ofBitVec, writeMem_overwrite,
        show a + k + 1 = a + (k + 1) by omega, ← BitVec.shiftRight_add,
        show 8 * k + 8 = 8 * (k + 1) by omega]
    exact writePhysBytes_after_first m a ha hm val n (k + 1)
      (Core.putByte cur (val >>> (8 * k)) k) (by omega)

private theorem ff_getLsbD (i : Nat) : (0xff#64).getLsbD i = decide (i < 8) := by
  have e : (0xff#64) = BitVec.ofNat 64 (2^8 - 1) := rfl
  rw [e, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 8
  · simp only [h, decide_true, Bool.and_true, decide_eq_true_eq]
    omega
  · simp only [h, decide_false, Bool.and_false]

private theorem putByte_shifted_getLsbD (old val : Word) (k i : Nat) (_hk : k < 8) (hi : i < 64) :
    (Core.putByte old (val >>> (8 * k)) k).getLsbD i =
      if 8 * k ≤ i ∧ i < 8 * (k + 1) then val.getLsbD i else old.getLsbD i := by
  simp only [Core.putByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, ff_getLsbD, hi, decide_true]
  by_cases hLo : i < 8 * k
  · have hNotRange : ¬ (8 * k ≤ i ∧ i < 8 * (k + 1)) := by omega
    simp [hLo, hNotRange]
  · by_cases hHi : i - 8 * k < 8
    · have hRange : 8 * k ≤ i ∧ i < 8 * (k + 1) := by omega
      have hAdd : 8 * k + (i - 8 * k) = i := by omega
      simp [hLo, hHi, hRange, hAdd]
    · have hNotRange : ¬ (8 * k ≤ i ∧ i < 8 * (k + 1)) := by omega
      simp [hLo, hHi, hNotRange]

private theorem writeWordSteps_getLsbD (val : Word) :
    ∀ (n k : Nat) (old : Word) (i : Nat), k + n ≤ 8 → i < 64 →
      (writeWordSteps old val k n).getLsbD i =
        if 8 * k ≤ i ∧ i < 8 * (k + n) then val.getLsbD i else old.getLsbD i
  | 0, k, old, i, _, _ => by
    have hEmpty : ¬ (8 * k ≤ i ∧ i < 8 * (k + 0)) := by omega
    rw [writeWordSteps, ite_eq_right hEmpty]
  | n + 1, k, old, i, hkn, hi => by
    rw [writeWordSteps, writeWordSteps_getLsbD val n (k + 1) _ i (by omega) hi,
        putByte_shifted_getLsbD old val k i (by omega) hi]
    by_cases hTail : 8 * (k + 1) ≤ i ∧ i < 8 * (k + 1 + n)
    · have hFull : 8 * k ≤ i ∧ i < 8 * (k + (n + 1)) := by omega
      simp [hTail, hFull]
    · by_cases hHead : 8 * k ≤ i ∧ i < 8 * (k + 1)
      · have hFull : 8 * k ≤ i ∧ i < 8 * (k + (n + 1)) := by omega
        simp [hTail, hHead, hFull]
      · have hNotFull : ¬ (8 * k ≤ i ∧ i < 8 * (k + (n + 1))) := by omega
        simp [hTail, hHead, hNotFull]

/-- On an 8-byte aligned physical address `a < 2^64`, `storeSubwordPhys .sd` writes the exact
64-bit word `UInt64.ofBitVec val` at `a` in `PhysMem`. -/
theorem aligned8_storeSubwordPhys_sd (m : Aul4.PhysMem) (a : Nat)
    (ha : a < 18446744073709551616) (hm : a % 8 = 0) (val : Word) :
    storeSubwordPhys .sd m a val = Aul4.writeMem m a (UInt64.ofBitVec val) := by
  dsimp only [storeSubwordPhys, Rv64SWidth.bytes]
  rw [Core.writePhysBytes_succ]
  have hBase0 : physBase a = a := by
    unfold physBase
    omega
  rw [hBase0, hm, show a + 1 = a + 1 from rfl,
      show val >>> 8 = val >>> (8 * 1) from rfl,
      writePhysBytes_after_first m a ha hm val 7 1 (Core.putByte (m a).toBitVec val 0) (by decide)]
  apply congrArg (Aul4.writeMem m a)
  apply congrArg UInt64.ofBitVec
  have hStep0 : writeWordSteps (Core.putByte (m a).toBitVec val 0) val 1 7 =
      writeWordSteps (m a).toBitVec val 0 8 := by
    dsimp only [writeWordSteps]
    rw [Nat.mul_zero, BitVec.ushiftRight_zero]
  rw [hStep0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [writeWordSteps_getLsbD val 8 0 (m a).toBitVec i (by decide) hi]
  have hAll : 8 * 0 ≤ i ∧ i < 8 * (0 + 8) := by omega
  simp [hAll]

private theorem writeCell_sailBankMem (bank : Nat) (phys : Aul4.PhysMem) (a val : Word) :
    writeCell (fun sp x => if sp == bank then (phys x.toNat).toBitVec else 0) bank a val =
      (fun sp x => if sp == bank then
        (Aul4.writeMem phys a.toNat (UInt64.ofBitVec val) x.toNat).toBitVec else 0) := by
  funext sp x
  dsimp only [writeCell, Aul4.writeMem]
  cases hSp : (sp == bank) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | true =>
    cases hAddr : (x == a) with
    | true =>
      have hEq : x = a := beq_iff_eq.mp hAddr
      subst hEq
      simp only [Bool.true_and, ↓reduceIte, UInt64.toBitVec_ofBitVec]
    | false =>
      have hNe : x.toNat ≠ a.toNat := fun e => by
        rw [BitVec.eq_of_toNat_eq e, beq_self_eq_true] at hAddr
        cases hAddr
      simp only [Bool.true_and, Bool.false_eq_true, hNe, ↓reduceIte]

private theorem evalPred_privM_and_aligned8 (bank : Nat) (s : Rv64SailState) (va : Word) :
    evalPred (sailBankVal bank s) [va] (.pand privMGuard (aligned8Guard (.bvar 0))) = true →
      s.regs .priv = 3#64 ∧ va.toNat % 8 = 0 ∧ va.toNat + 8 ≤ 18446744073709551616 := by
  intro h
  simp only [evalPred, privMGuard, aligned8Guard, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨hLt, hGt⟩, hAl⟩
  have hPrivVal : evalTerm (sailBankVal bank s) [va] (.reg (sailRegIdx .priv)) = s.regs .priv :=
    wordVal_reg (rv64SailEnc s) .priv
  have hBv0 : evalTerm (sailBankVal bank s) [va] (.bin .bitAnd (.bvar 0) (.const 7#64)) = va &&& 7#64 :=
    evalBvBin_bitAnd va 7#64
  rw [hPrivVal] at hLt hGt
  rw [hBv0] at hAl
  dsimp only [word64MachineSig, evalTerm] at hLt hGt hAl
  rw [BitVec.ult_eq_decide] at hLt hGt hAl
  have hNotLt : ¬ (s.regs .priv).toNat < (3#64 : Word).toNat := of_decide_eq_false hLt
  have hNotGt : ¬ (3#64 : Word).toNat < (s.regs .priv).toNat := of_decide_eq_false hGt
  have hPrivEq : s.regs .priv = 3#64 :=
    BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.le_of_not_lt hNotGt) (Nat.le_of_not_lt hNotLt))
  have hNotAl : ¬ (0#64 : Word).toNat < (va &&& 7#64).toNat := of_decide_eq_false hAl
  have hMod8 : (va &&& 7#64).toNat = va.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod va.toNat 3
  rw [hMod8, show (0#64 : Word).toNat = 0 from rfl] at hNotAl
  have hZero : va.toNat % 8 = 0 := by omega
  have hVaLt : va.toNat < 18446744073709551616 := va.isLt
  exact ⟨hPrivEq, hZero, by omega⟩

private theorem evalTerm_gprOperand (bank : Nat) (s : Rv64SailState) (env : List Word) (r : Rv64Gpr) :
    evalTerm (sailBankVal bank s) env (gprOperand r) = readGpr (normRegs s.regs) r := by
  unfold gprOperand readGpr
  cases hr : (r == ⟨0, by decide⟩) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact wordVal_reg (rv64SailEnc s) (.gpr r)

private theorem updateRegs_gprWriteOperand (bank : Nat) (s : Rv64SailState) (rd : Rv64Gpr) (w : Word) :
    updateRegs word64MachineSig (sailBankVal bank s).regs
      (if rd == ⟨0, by decide⟩ then [] else [(sailRegIdx (.gpr rd), w)]) =
    fun i => if i < 50 then writeGpr (normRegs s.regs) rd w (sailRegOfIdx i) else 0 := by
  cases hrd : (rd == ⟨0, by decide⟩) with
  | true =>
    unfold writeGpr
    simp only [hrd, ↓reduceIte]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    funext i
    dsimp only [updateRegs, word64MachineSig, writeGpr]
    simp only [hrd, Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i < 50
    · simp only [hi, ↓reduceIte]
      by_cases he : i = sailRegIdx (.gpr rd)
      · rw [ite_eq_left (beq_iff_eq.mpr he),
            ite_eq_left (decide_eq_true (by rw [he, sailRegOfIdx_idx]))]
      · have hne : sailRegOfIdx i ≠ .gpr rd :=
          fun e => he (by rw [← e, sailRegIdx_ofIdx i hi])
        rw [ite_eq_right (fun h => he (beq_iff_eq.mp h)),
            ite_eq_right (fun h => hne (of_decide_eq_true h))]
        simp only [sailBankVal, wordBankVal, rv64SailEnc, hi, ↓reduceIte]
    · have hne : i ≠ sailRegIdx (.gpr rd) := fun e => hi (e ▸ sailRegIdx_lt (.gpr rd))
      simp only [hi, ↓reduceIte]
      rw [ite_eq_right (fun h => hne (beq_iff_eq.mp h))]
      simp only [sailBankVal, wordBankVal, rv64SailEnc, hi, ↓reduceIte]

/-- A continuing entry into the HS trap handler keeps `x0 = 0`, the code image and memory. -/
private theorem enterHsAt_next_frame (x y : Rv64SailState) (c tv ht tgt : Rv64Word)
    (hz : enterHsAt x c tv ht tgt = .next y) :
    y.regs (.gpr 0) = 0#64 ∧ y.code = x.code ∧ y.mem = x.mem := by
  unfold enterHsAt at hz
  split at hz
  · injection hz with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
  · cases hz

/-- A continuing trap entry keeps `x0 = 0`, the code image and memory. -/
private theorem enterTrap_next_frame (x y : Rv64SailState) (c : Nat) (tv : Rv64Word) (fb : Nat)
    (hz : enterTrap x c tv fb = .next y) :
    y.regs (.gpr 0) = 0#64 ∧ y.code = x.code ∧ y.mem = x.mem := by
  dsimp only [enterTrap] at hz
  split at hz
  · split at hz
    · cases hz
    · split at hz
      · injection hz with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
      · cases hz
  · split at hz
    · cases hz
    · exact enterHsAt_next_frame x y _ _ _ _ hz

/-- A continuing reference step of any instruction other than a store keeps `x0 = 0`, the code
image and memory. -/
private theorem rv64SailRefExec_nonstore_frame (x : Rv64SailState) (gop : Rv64SailInstr)
    (hNotStore : ∀ w rs1 rs2 imm, gop ≠ .store w rs1 rs2 imm)
    (y : Rv64SailState) (hy : rv64SailRefExec x gop = .next y) :
    y.regs (.gpr 0) = 0#64 ∧ y.code = x.code ∧ y.mem = x.mem := by
  have hEnterHs (c tv ht tgt : Rv64Word) (hz : enterHsAt x c tv ht tgt = .next y) :
      y.regs (.gpr 0) = 0#64 ∧ y.code = x.code ∧ y.mem = x.mem :=
    enterHsAt_next_frame x y c tv ht tgt hz
  have hEnterTrap (c : Nat) (tv : Rv64Word) (fb : Nat) (hz : enterTrap x c tv fb = .next y) :
      y.regs (.gpr 0) = 0#64 ∧ y.code = x.code ∧ y.mem = x.mem :=
    enterTrap_next_frame x y c tv fb hz
  have hGpr0 : ∀ (base : Rv64SailReg → Rv64Word) (rd : Rv64Gpr) (v : Rv64Word),
      base (.gpr 0) = 0#64 → writeGpr base rd v (.gpr 0) = 0#64 := by
    intro base rd v hb
    dsimp only [writeGpr]
    split
    · exact hb
    · rename_i hNe
      have hFalse : decide (Rv64SailReg.gpr 0 = .gpr rd) = false :=
        decide_eq_false (fun e => hNe (beq_iff_eq.mpr (Rv64SailReg.gpr.inj e).symm))
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
      exact hb
  cases gop with
  | store w rs1 rs2 imm => exact False.elim (hNotStore w rs1 rs2 imm rfl)
  | load lop rd rs1 imm =>
    dsimp only [rv64SailRefExec] at hy
    cases hTr : rv64SailTranslate x.mem (accessMode (normRegs x.regs))
      (readGpr (normRegs x.regs) rs1 + imm.signExtend 64).toNat lop.bytes with
    | none =>
      rw [hTr] at hy
      exact hEnterTrap _ _ _ hy
    | some pair =>
      rw [hTr] at hy
      obtain ⟨pa, pt⟩ := pair
      dsimp only at hy
      cases hPerm : pt.permR with
      | false =>
        simp only [hPerm, Bool.false_eq_true, ↓reduceIte] at hy
        exact hEnterTrap _ _ _ hy
      | true =>
        simp only [hPerm, ↓reduceIte] at hy
        split at hy
        · injection hy with hEq; subst hEq
          exact ⟨hGpr0 _ _ _ rfl, rfl, rfl⟩
        · cases hy
  | ecall => exact hEnterHs _ _ _ _ hy
  | vsToHsTrap _ _ _ => exact hEnterHs _ _ _ _ hy
  | csrrw rd rs1 csr | csrrs rd rs1 csr =>
    dsimp only [rv64SailRefExec, checkedCsr] at hy
    split at hy
    · exact hEnterTrap _ _ _ hy
    · split at hy
      · cases hGuest : guestCsr csr with
        | none => rw [hGuest] at hy; exact hEnterTrap _ _ _ hy
        | some g =>
          rw [hGuest] at hy
          dsimp only [csrExec] at hy
          split at hy
          · injection hy with hEq; subst hEq
            refine ⟨hGpr0 _ _ _ ?_, rfl, rfl⟩
            split
            · rfl
            · cases g <;> rfl
          · cases hy
      · dsimp only [csrExec] at hy
        split at hy
        · injection hy with hEq; subst hEq
          refine ⟨hGpr0 _ _ _ ?_, rfl, rfl⟩
          split
          · rfl
          · cases csr <;> rfl
        · cases hy
  | sret =>
    dsimp only [rv64SailRefExec] at hy
    split at hy
    · exact hEnterTrap _ _ _ hy
    · split at hy
      · split at hy
        · exact hEnterTrap _ _ _ hy
        · split at hy
          · split at hy
            · injection hy with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
            · cases hy
          · split at hy <;> cases hy
      · split at hy
        · split at hy
          · injection hy with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
          · cases hy
        · split at hy <;> cases hy
  | branch _ _ _ _ =>
    dsimp only [rv64SailRefExec] at hy
    split at hy
    · split at hy
      · split at hy
        · injection hy with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
        · cases hy
      · split at hy <;> cases hy
    · split at hy
      · injection hy with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
      · cases hy
  | jal rd _ | jalr rd _ _ =>
    dsimp only [rv64SailRefExec] at hy
    split at hy
    · split at hy
      · injection hy with hEq; subst hEq; exact ⟨hGpr0 _ _ _ rfl, rfl, rfl⟩
      · cases hy
    · split at hy <;> cases hy
  | fence =>
    dsimp only [rv64SailRefExec] at hy
    split at hy
    · injection hy with hEq; subst hEq; exact ⟨rfl, rfl, rfl⟩
    · cases hy
  | rtype _ rd _ _ | itype _ rd _ _ | shiftiop _ rd _ _ | rtypew _ rd _ _
  | shiftiwop _ rd _ _ | addiw rd _ _ | utype _ rd _ | mul _ rd _ _ | mulw _ rd _ _ =>
    dsimp only [rv64SailRefExec] at hy
    split at hy
    · injection hy with hEq; subst hEq; exact ⟨hGpr0 _ _ _ rfl, rfl, rfl⟩
    · cases hy

/-- No store of the mount has a register-only image: `regionT` rejects every store region. -/
private theorem regionT_rv64SailSem_store_none (wWidth : Rv64SWidth) (rs1 rs2 : Rv64Gpr)
    (imm : BitVec 12) : regionT (rv64SailSem (.store wWidth rs1 rs2 imm)) = none := by
  have hByFlagNone : ∀ (reg : Rv64SailReg) (pred : Rv64SailPredOp) (w : Rv64Word)
      (k : Bool → StepRegion rv64SailSig Unit),
      (∀ b, regionT (k b) = none) → regionT (byFlag reg pred w k) = none := by
    intro reg pred w k hk
    dsimp only [byFlag, regionT]
    cases predT (.cmp pred (.reg reg) (.const w)) with
    | none => rfl
    | some _ =>
      dsimp only [Option.bind]
      rw [hk true]
  let storeLeaf (mode : Rv64AccessMode) : StepRegion rv64SailSig Unit :=
    checkedAccess mode .store wWidth.bytes
      (.commit [] [((mode, wWidth), .bvar 1, gprTerm rs2)] 1 (.jump (.un .add4 .pc)))
  have hLeafNone : ∀ (mode : Rv64AccessMode), regionT (storeLeaf mode) = none :=
    fun _ => rfl
  dsimp only [rv64SailSem, accessRegion, regionT]
  cases termT (.un (.addImm12 imm) (gprTerm rs1)) with
  | none => rfl
  | some _ =>
    dsimp only [Option.bind]
    rw [hByFlagNone _ _ _ _ (fun machine => by
      cases machine with
      | true => exact hLeafNone .physical
      | false =>
        exact hByFlagNone _ _ _ _ (fun user =>
          hByFlagNone _ _ _ _ (fun hmxr =>
            hByFlagNone _ _ _ _ (fun guest => by
              cases guest with
              | true =>
                exact hByFlagNone _ _ _ _ (fun sum =>
                  hByFlagNone _ _ _ _ (fun mxr => hLeafNone (.guest user sum mxr hmxr)))
              | false =>
                exact hByFlagNone _ _ _ _ (fun sum => hLeafNone (.host user sum hmxr))))))]
    rfl

/-- Any successful `evalStepRegion` step of `instrMemT bank op` (including aligned 64-bit `ld`/`sd`)
steps `rv64SailCodeMachine img` to a state `s'` encoding to the exact target valuation `v'`,
preserving architectural invariants `s'.regs (.gpr 0) = 0`, `s'.code = .rom img`, and non-aligned
physical words. -/
theorem instrMemT_step_sound (bank : Nat) (img : SailImage) (s : Rv64SailState)
    (op : Rv64SailInstr) (r : Region) (v' : Val)
    (hf : (rv64SailCodeMachine img).fetch s = some op)
    (hr : instrMemT bank op = some r)
    (hStep : (evalStepRegion r (sailBankVal bank s)).1 = .next v') :
    ∃ s' : Rv64SailState,
      (rv64SailCodeMachine img).step s = .next s' ∧
      sailBankVal bank s' = v' ∧
      s'.regs (.gpr 0) = 0#64 ∧
      s'.code = .rom img ∧
      s'.mem.vsSpec = s.mem.vsSpec ∧
      s'.mem.gSpec = s.mem.gSpec ∧
      s'.mem.hostRoot = s.mem.hostRoot ∧
      s'.mem.vsRoot = s.mem.vsRoot ∧
      s'.mem.gRoot = s.mem.gRoot ∧
      s'.mem.tlbOpt = s.mem.tlbOpt ∧
      (∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) → s'.mem.phys a = s.mem.phys a) := by
  have hStepFetch : (rv64SailCodeMachine img).step s = rv64SailRefExec { s with code := .rom img } op := by
    change rv64SailRefStep { s with code := .rom img } = _
    unfold rv64SailRefStep
    change rv64SailFetch { s with code := .rom img } = some op at hf
    rw [hf]
  have hExecPreserve := rv64SailRefExec_nonstore_frame
  have hRegCase (hRegT : regionT (rv64SailSem op) = some r)
      (hNotStore : ∀ w rs1 rs2 imm, op ≠ .store w rs1 rs2 imm) :
      ∃ s' : Rv64SailState,
        (rv64SailCodeMachine img).step s = .next s' ∧
        sailBankVal bank s' = v' ∧
        s'.regs (.gpr 0) = 0#64 ∧
        s'.code = .rom img ∧
        s'.mem.vsSpec = s.mem.vsSpec ∧
        s'.mem.gSpec = s.mem.gSpec ∧
        s'.mem.hostRoot = s.mem.hostRoot ∧
        s'.mem.vsRoot = s.mem.vsRoot ∧
        s'.mem.gRoot = s.mem.gRoot ∧
        s'.mem.tlbOpt = s.mem.tlbOpt ∧
        (∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) → s'.mem.phys a = s.mem.phys a) := by
    have hTbl := (rv64SailCodeTable img).sound s op hf
    have hBank := regionT_bank_eval bank (rv64SailEnc s) (rv64SailSem op) r hRegT
      [] [] [] 0 0 0 true true
    have hLift : ((rv64SailCodeMachine img).step s).mapState (sailBankVal bank) = .next v' := by
      have hComp : ((rv64SailCodeMachine img).step s).mapState (sailBankVal bank) =
          (((rv64SailCodeMachine img).step s).mapState rv64SailEnc).mapState (wordBankVal bank) := by
        cases (rv64SailCodeMachine img).step s <;> rfl
      dsimp only [rv64SailCodeTable, rv64SailTable, evalStepRegion] at hTbl
      dsimp only [evalStepRegion, sailBankVal] at hStep
      rw [hComp, show ((rv64SailCodeMachine img).step s).mapState rv64SailEnc = _ from hTbl,
          hBank]
      exact hStep
    cases hM : (rv64SailCodeMachine img).step s with
    | envCall _ _ | halted _ _ | fault _ =>
      rw [hM] at hLift; cases hLift
    | next s' =>
      rw [hM] at hLift
      injection hLift with hvEq
      rw [hStepFetch] at hM
      obtain ⟨hZero, hCode, hMem⟩ := hExecPreserve { s with code := .rom img } op hNotStore s' hM
      refine ⟨s', rfl, hvEq, hZero, hCode,
        by rw [hMem], by rw [hMem], by rw [hMem], by rw [hMem], by rw [hMem], by rw [hMem],
        fun _ _ => by rw [hMem]⟩
  cases op with
  | load lop rd rs1 imm =>
    cases lop with
    | lb | lh | lw | lbu | lhu | lwu =>
      exact hRegCase hr (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)
    | ld =>
      injection hr with hrEq
      subst hrEq
      let va : Word := BitVec.add (evalTerm (sailBankVal bank s) [] (gprOperand rs1)) (imm.signExtend 64)
      have hVaEq : va = readGpr (normRegs s.regs) rs1 + imm.signExtend 64 := by
        dsimp only [va]
        rw [evalTerm_gprOperand]
        rfl
      dsimp only [evalStepRegion, evalStepRegionAux] at hStep
      have hTermVa : evalTerm (sailBankVal bank s) [] (.un (imm.signExtend 64) (gprOperand rs1)) = va := rfl
      rw [hTermVa] at hStep
      cases hGuard : evalPred (sailBankVal bank s) [va] (.pand privMGuard (aligned8Guard (.bvar 0))) with
      | false =>
        simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hStep
      | true =>
        simp only [hGuard, ↓reduceIte] at hStep
        obtain ⟨hPriv3, hMod8, hFit8⟩ := evalPred_privM_and_aligned8 bank s va hGuard
        dsimp only [evalStepRegionAux, evalTerm, word64MachineSig, evalCommitStores, listGetD, id] at hStep
        have hMeterEq : (sailBankVal bank s).meter = s.meter := rfl
        have hMemBank : (sailBankVal bank s).mem bank va = (s.mem.phys va.toNat).toBitVec := by
          dsimp only [sailBankVal, wordBankVal, rv64SailEnc]
          simp only [beq_self_eq_true, ↓reduceIte]
        rw [hMeterEq, hMemBank] at hStep
        cases hM2 : decide (2 ≤ s.meter) with
        | false =>
          have hM2' : decide (0 + 1 + 1 + 0 ≤ s.meter) = false := hM2
          simp only [hM2', Bool.false_eq_true, ↓reduceIte] at hStep
          cases hStep
        | true =>
          have hM2' : decide (0 + 1 + 1 + 0 ≤ s.meter) = true := hM2
          simp only [hM2', ↓reduceIte] at hStep
          injection hStep with hv'
          subst hv'
          have hMode : accessMode (normRegs s.regs) = .physical := by
            unfold accessMode
            have hNormPriv : normRegs s.regs .priv = s.regs .priv := rfl
            simp only [hNormPriv, hPriv3, beq_self_eq_true, ↓reduceIte]
          have hTrans : rv64SailTranslate s.mem .physical va.toNat 8 =
              some (va.toNat, ⟨va.toNat - va.toNat % 4096, true, true, true⟩) := by
            unfold rv64SailTranslate
            rw [ite_eq_left hFit8]
          have hExec : rv64SailRefExec { s with code := .rom img } (.load .ld rd rs1 imm) =
              .next { s with
                code := .rom img
                pc := s.pc + 4#64
                regs := writeGpr (normRegs s.regs) rd (s.mem.phys va.toNat).toBitVec
                meter := s.meter - 2 } := by
            dsimp only [rv64SailRefExec, Rv64LOp.bytes]
            rw [← hVaEq, hMode, hTrans]
            dsimp only
            simp only [↓reduceIte, hM2, aligned8_loadSubwordPhys_ld s.mem.phys va.toNat va.isLt hMod8]
          refine ⟨_, hStepFetch.trans hExec, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
          · dsimp only [gprWriteOperand]
            have hNormWrite : normRegs (writeGpr (normRegs s.regs) rd (s.mem.phys va.toNat).toBitVec) =
                writeGpr (normRegs s.regs) rd (s.mem.phys va.toNat).toBitVec := by
              funext q
              unfold normRegs
              split
              · rename_i hq
                rw [beq_iff_eq.mp hq]
                dsimp only [writeGpr]
                split
                · rfl
                · rename_i hNe
                  have hFalse : decide (Rv64SailReg.gpr ⟨0, by decide⟩ = .gpr rd) = false :=
                    decide_eq_false (fun e => hNe (beq_iff_eq.mpr (Rv64SailReg.gpr.inj e).symm))
                  simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
                  rfl
              · rfl
            have hWMap : ((if rd == ⟨0, by decide⟩ then ([] : Writes)
                else [(sailRegIdx (.gpr rd), .bvar 0)]).map
                  fun p => (p.1, evalTerm (sailBankVal bank s) [(s.mem.phys va.toNat).toBitVec, va] p.2)) =
                (if rd == ⟨0, by decide⟩ then [] else [(sailRegIdx (.gpr rd), (s.mem.phys va.toNat).toBitVec)]) := by
              cases (rd == ⟨0, by decide⟩) <;> rfl
            rw [hWMap, updateRegs_gprWriteOperand bank s rd (s.mem.phys va.toNat).toBitVec]
            dsimp only [sailBankVal, wordBankVal, rv64SailEnc]
            rw [hNormWrite]
            rfl
          · dsimp only [writeGpr]
            split
            · rfl
            · rename_i hNe
              have hFalse : decide (Rv64SailReg.gpr 0 = .gpr rd) = false :=
                decide_eq_false (fun e => hNe (beq_iff_eq.mpr (Rv64SailReg.gpr.inj e).symm))
              simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
              rfl
  | store width rs1 rs2 imm =>
    have hStoreSemNone : ∀ (wWidth : Rv64SWidth),
        regionT (rv64SailSem (.store wWidth rs1 rs2 imm)) = none :=
      fun wWidth => regionT_rv64SailSem_store_none wWidth rs1 rs2 imm
    cases width with
    | sb => rw [show instrMemT bank (.store .sb rs1 rs2 imm) = _ from hStoreSemNone .sb] at hr; cases hr
    | sh => rw [show instrMemT bank (.store .sh rs1 rs2 imm) = _ from hStoreSemNone .sh] at hr; cases hr
    | sw => rw [show instrMemT bank (.store .sw rs1 rs2 imm) = _ from hStoreSemNone .sw] at hr; cases hr
    | sd =>
      injection hr with hrEq
      subst hrEq
      let va : Word := BitVec.add (evalTerm (sailBankVal bank s) [] (gprOperand rs1)) (imm.signExtend 64)
      have hVaEq : va = readGpr (normRegs s.regs) rs1 + imm.signExtend 64 := by
        dsimp only [va]
        rw [evalTerm_gprOperand]
        rfl
      dsimp only [evalStepRegion, evalStepRegionAux] at hStep
      have hTermVa : evalTerm (sailBankVal bank s) [] (.un (imm.signExtend 64) (gprOperand rs1)) = va := rfl
      rw [hTermVa] at hStep
      cases hGuard : evalPred (sailBankVal bank s) [va] (.pand privMGuard (aligned8Guard (.bvar 0))) with
      | false =>
        simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hStep
      | true =>
        simp only [hGuard, ↓reduceIte] at hStep
        obtain ⟨hPriv3, hMod8, hFit8⟩ := evalPred_privM_and_aligned8 bank s va hGuard
        dsimp only [evalStepRegionAux, evalTerm, word64MachineSig, evalCommitStores, listGetD, id] at hStep
        have hMeterEq : (sailBankVal bank s).meter = s.meter := rfl
        have hValRs2 : evalTerm (sailBankVal bank s) [va] (gprOperand rs2) =
            readGpr (normRegs s.regs) rs2 :=
          evalTerm_gprOperand bank s [va] rs2
        rw [hMeterEq, hValRs2] at hStep
        cases hM2 : decide (2 ≤ s.meter) with
        | false =>
          have hM2' : decide (0 + 1 + (1 + 0) ≤ s.meter) = false := hM2
          simp only [hM2', Bool.false_eq_true, ↓reduceIte] at hStep
          cases hStep
        | true =>
          have hM2' : decide (0 + 1 + (1 + 0) ≤ s.meter) = true := hM2
          simp only [hM2', ↓reduceIte] at hStep
          injection hStep with hv'
          subst hv'
          have hMode : accessMode (normRegs s.regs) = .physical := by
            unfold accessMode
            have hNormPriv : normRegs s.regs .priv = s.regs .priv := rfl
            simp only [hNormPriv, hPriv3, beq_self_eq_true, ↓reduceIte]
          have hTrans : rv64SailTranslate s.mem .physical va.toNat 8 =
              some (va.toNat, ⟨va.toNat - va.toNat % 4096, true, true, true⟩) := by
            unfold rv64SailTranslate
            rw [ite_eq_left hFit8]
          let wStore := readGpr (normRegs s.regs) rs2
          have hExec : rv64SailRefExec { s with code := .rom img } (.store .sd rs1 rs2 imm) =
              .next { s with
                code := .rom img
                pc := s.pc + 4#64
                regs := normRegs s.regs
                mem := { s.mem with phys := Aul4.writeMem s.mem.phys va.toNat (UInt64.ofBitVec wStore) }
                meter := s.meter - 2 } := by
            dsimp only [rv64SailRefExec, Rv64SWidth.bytes]
            rw [← hVaEq, hMode, hTrans]
            dsimp only
            simp only [↓reduceIte, hM2]
            rw [aligned8_storeSubwordPhys_sd s.mem.phys va.toNat va.isLt hMod8 wStore]
          refine ⟨_, hStepFetch.trans hExec, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · dsimp only [sailBankVal, wordBankVal, rv64SailEnc, evalTerm, word64MachineSig, listGetD,
              updateRegs, List.map]
            have hNormIdemp : normRegs (normRegs s.regs) = normRegs s.regs := by
              funext q
              unfold normRegs
              split
              · rfl
              · rfl
            rw [hNormIdemp, writeCell_sailBankMem bank s.mem.phys va wStore]
            rfl
          · intro a hNotAl
            dsimp only [Aul4.writeMem]
            have hNe : a ≠ va.toNat := fun e => hNotAl ⟨e ▸ va.isLt, e ▸ hMod8⟩
            exact ite_eq_right hNe
  | rtype _ _ _ _ | itype _ _ _ _ | shiftiop _ _ _ _ | rtypew _ _ _ _
  | shiftiwop _ _ _ _ | addiw _ _ _ | utype _ _ _ | mul _ _ _ _
  | mulw _ _ _ _ | branch _ _ _ _ | jal _ _ | jalr _ _ _
  | csrrw _ _ _ | csrrs _ _ _ | ecall | vsToHsTrap _ _ _ | sret | fence =>
    exact hRegCase hr (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)

/-- Decode an aligned RV64 word from `img` and emit its `instrMemT bank` region (including `ld`/`sd`). -/
@[expose] def residualizeRv64Mem (bank : Nat) (img : SailImage) :
    List Word → Option (ResidualBlock word64MachineSig Unit)
  | [] => some { steps := [] }
  | pc :: rest =>
    if aligned4 pc then
      match (img pc).bind decodeRv64Word with
      | none => none
      | some op =>
        match instrMemT bank op, residualizeRv64Mem bank img rest with
        | some r, some tail => some { steps := (pc, r) :: tail.steps }
        | _, _ => none
    else none

/--Computable concrete state-recovery function reconstructing the exact `Rv64SailState` at any
handover boundary `(st_mid, remCredit)` from the initial guest `s₀`. -/
@[expose] def recoverSailState (bank : Nat) (img : SailImage) (s₀ : Rv64SailState)
    (st_mid : MachineState) (remCredit : Nat) : Rv64SailState where
  pc    := st_mid.pc
  regs  := fun r => if r == .gpr ⟨0, by decide⟩ then 0#64 else st_mid.regs (sailRegIdx r)
  mem   := { s₀.mem with
             phys := fun a =>
               if decide (a < 18446744073709551616 ∧ a % 8 = 0) then
                 UInt64.ofBitVec (st_mid.mem bank (BitVec.ofNat 64 a))
               else
                 s₀.mem.phys a }
  code  := .rom img
  meter := st_mid.meter + remCredit

theorem evalResidualSteps_rv64Mem_sound (bank : Nat) (img : SailImage) :
    ∀ (pcs : List Word) (steps : AddrProgram),
      residualizeRv64Mem bank img pcs = some { steps := steps } →
      ∀ (s₀ : Rv64SailState) (vFinal : Val) (tr : List (IsaStepObs Word)),
        s₀.regs (.gpr 0) = 0#64 →
        s₀.code = .rom img →
        evalResidualSteps steps (sailBankVal bank s₀) = some (vFinal, tr) →
        ∃ sFinal : Rv64SailState,
          runMachineSteps (rv64SailCodeMachine img) pcs.length s₀ = some sFinal ∧
          sailBankVal bank sFinal = vFinal ∧
          sFinal.regs (.gpr 0) = 0#64 ∧
          sFinal.code = .rom img ∧
          sFinal.mem.vsSpec = s₀.mem.vsSpec ∧
          sFinal.mem.gSpec = s₀.mem.gSpec ∧
          sFinal.mem.hostRoot = s₀.mem.hostRoot ∧
          sFinal.mem.vsRoot = s₀.mem.vsRoot ∧
          sFinal.mem.gRoot = s₀.mem.gRoot ∧
          sFinal.mem.tlbOpt = s₀.mem.tlbOpt ∧
          (∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) →
            sFinal.mem.phys a = s₀.mem.phys a)
  | [], steps, hRes, s₀, vFinal, tr, hz, hCode, hEval => by
    injection hRes with hBlk
    injection hBlk with hSteps
    subst hSteps
    injection hEval with hPair
    injection hPair with hv _
    subst hv
    exact ⟨s₀, rfl, rfl, hz, hCode, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | pc :: rest, steps, hRes, s₀, vFinal, tr, hz, hCode, hEval => by
    unfold residualizeRv64Mem at hRes
    cases ha : aligned4 pc with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hRes
      cases hRes
    | true =>
      simp only [ha, ↓reduceIte] at hRes
      cases hDec : (img pc).bind decodeRv64Word with
      | none =>
        rw [hDec] at hRes
        cases hRes
      | some op =>
        rw [hDec] at hRes
        dsimp only at hRes
        cases hReg : instrMemT bank op with
        | none =>
          rw [hReg] at hRes
          cases hRes
        | some r =>
          rw [hReg] at hRes
          cases hTail : residualizeRv64Mem bank img rest with
          | none =>
            rw [hTail] at hRes
            cases hRes
          | some tailBlk =>
            rw [hTail] at hRes
            injection hRes with hBlk
            injection hBlk with hSteps
            subst hSteps
            unfold evalResidualSteps at hEval
            dsimp only [word64MachineSig] at hEval
            cases hPcB : ((sailBankVal bank s₀).pc == pc) with
            | false =>
              simp only [hPcB, Bool.false_eq_true, ↓reduceIte] at hEval
              cases hEval
            | true =>
              simp only [hPcB, ↓reduceIte] at hEval
              have hPcEq : s₀.pc = pc := beq_iff_eq.mp hPcB
              obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hDec
              have hFetch : (rv64SailCodeMachine img).fetch s₀ = some op := by
                change rv64SailFetch { s₀ with code := .rom img } = some op
                simp only [rv64SailFetch, hPcEq, ha, ↓reduceIte, hw, hd]
              cases hOut : (evalStepRegion r (sailBankVal bank s₀)).1 with
              | envCall _ _ | halted _ _ | fault _ =>
                rw [hOut] at hEval
                cases hEval
              | next v₁ =>
                rw [hOut] at hEval
                dsimp only at hEval
                obtain ⟨s₁, hStep₁, hEnc₁, hz₁, hCode₁, hVs₁, hGs₁, hHr₁, hVr₁, hGr₁, hTl₁, hPhys₁⟩ :=
                  instrMemT_step_sound bank img s₀ op r v₁ hFetch hReg hOut
                rw [← hEnc₁] at hEval
                cases hRest : evalResidualSteps tailBlk.steps (sailBankVal bank s₁) with
                | none =>
                  rw [hRest] at hEval
                  cases hEval
                | some pairTail =>
                  rw [hRest] at hEval
                  rcases pairTail with ⟨vTail, trTail⟩
                  injection hEval with hPair
                  injection hPair with hvF _
                  subst hvF
                  obtain ⟨sF, hRunF, hEncF, hzF, hCodeF, hVsF, hGsF, hHrF, hVrF, hGrF, hTlF, hPhysF⟩ :=
                    evalResidualSteps_rv64Mem_sound bank img rest tailBlk.steps
                      (by rw [hTail]) s₁ vTail trTail hz₁ hCode₁ hRest
                  refine ⟨sF, ?_, hEncF, hzF, hCodeF,
                    hVsF.trans hVs₁, hGsF.trans hGs₁, hHrF.trans hHr₁,
                    hVrF.trans hVr₁, hGrF.trans hGr₁, hTlF.trans hTl₁,
                    fun a hna => (hPhysF a hna).trans (hPhys₁ a hna)⟩
                  change runMachineSteps (rv64SailCodeMachine img) (rest.length + 1) s₀ = some sF
                  unfold runMachineSteps
                  rw [hStep₁]
                  exact hRunF

theorem recoverSailState_eq_of_funded (bank : Nat) (img : SailImage)
    (s₀ sMid : Rv64SailState) (stMid : MachineState) (remCredit : Nat)
    (hVal : sailBankVal bank sMid = funded stMid remCredit)
    (hz : sMid.regs (.gpr 0) = 0#64)
    (hCode : sMid.code = .rom img)
    (hVs : sMid.mem.vsSpec = s₀.mem.vsSpec)
    (hGs : sMid.mem.gSpec = s₀.mem.gSpec)
    (hHr : sMid.mem.hostRoot = s₀.mem.hostRoot)
    (hVr : sMid.mem.vsRoot = s₀.mem.vsRoot)
    (hGr : sMid.mem.gRoot = s₀.mem.gRoot)
    (hTl : sMid.mem.tlbOpt = s₀.mem.tlbOpt)
    (hPhys : ∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) →
      sMid.mem.phys a = s₀.mem.phys a) :
    recoverSailState bank img s₀ stMid remCredit = sMid := by
  have hPc : stMid.pc = sMid.pc := (congrArg MachineSig.Val.pc hVal).symm
  have hMeter : stMid.meter + remCredit = sMid.meter := (congrArg MachineSig.Val.meter hVal).symm
  have hRegsFn : stMid.regs = (sailBankVal bank sMid).regs :=
    (congrArg MachineSig.Val.regs hVal).symm
  have hMemFn : stMid.mem = (sailBankVal bank sMid).mem :=
    (congrArg MachineSig.Val.mem hVal).symm
  have hRegsEq : (fun r => if r == .gpr ⟨0, by decide⟩ then 0#64 else stMid.regs (sailRegIdx r)) =
      sMid.regs := by
    funext r
    cases hr : (r == .gpr ⟨0, by decide⟩) with
    | true =>
      rw [beq_iff_eq.mp hr]
      exact hz.symm
    | false =>
      rw [hRegsFn]
      have hIdx : (sailBankVal bank sMid).regs (sailRegIdx r) = normRegs sMid.regs r :=
        wordVal_reg (rv64SailEnc sMid) r
      rw [hIdx]
      unfold normRegs
      rw [hr]
      rfl
  have hPhysEq : (fun a =>
      if decide (a < 18446744073709551616 ∧ a % 8 = 0) then
        UInt64.ofBitVec (stMid.mem bank (BitVec.ofNat 64 a))
      else s₀.mem.phys a) = sMid.mem.phys := by
    funext a
    by_cases hAl : a < 18446744073709551616 ∧ a % 8 = 0
    · simp only [decide_eq_true hAl, ↓reduceIte, hMemFn, sailBankVal, wordBankVal, rv64SailEnc,
        beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAl.1, UInt64.ofBitVec_toBitVec]
    · simp only [decide_eq_false hAl, Bool.false_eq_true, ↓reduceIte, hPhys a hAl]
  cases sMid with
  | mk pc regs mem code meter =>
    cases mem with
    | mk vsSpec gSpec hostRoot vsRoot gRoot phys tlbOpt =>
      dsimp only [recoverSailState] at hPc hMeter hRegsEq hCode hVs hGs hHr hVr hGr hTl hPhysEq ⊢
      subst hPc; subst hMeter; subst hRegsEq; subst hCode
      subst hVs; subst hGs; subst hHr; subst hVr; subst hGr; subst hTl; subst hPhysEq
      rfl

/-- Full block soundness for collapsed RV64 schedules with aligned 64-bit `ld` and `sd` memory
operations under `CapPolicy p`. -/
theorem towerCollapse_rv64_mem_sound (p : CapPolicy) (img : SailImage) (pcs : List Word)
    (block : ResidualBlock word64MachineSig Unit) (c : CapVal) (lease j : Word)
    (st : MachineState) (result : Word × Word) (t : MachineState)
    (hr : residualizeRv64Mem p.expectedBank img pcs = some block)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p block.steps)).1 = .ok result t) :
    ∃ cost ≤ (block.steps.map (fun x => fixedBudget x.2)).sum, ∀ slack (s₀ : Rv64SailState),
      s₀.regs (.gpr 0) = 0#64 →
      s₀.code = .rom img →
      sailBankVal p.expectedBank s₀ = funded st (cost + slack) →
      runMachineSteps (rv64SailCodeMachine img) pcs.length s₀ =
        some (recoverSailState p.expectedBank img s₀ t slack) ∧
      sailBankVal p.expectedBank (recoverSailState p.expectedBank img s₀ t slack) = funded t slack := by
  obtain ⟨cost, le, stepsFn⟩ :=
    towerCollapse_evalResidualSteps_sound p block.steps c lease j st result t h
  refine ⟨cost, le, fun slack s₀ hz hCode hStart => ?_⟩
  obtain ⟨tr, hResSteps, _, _⟩ := stepsFn slack
  rw [← hStart] at hResSteps
  obtain ⟨sF, hRun, hEnc, hzF, hCodeF, hVs, hGs, hHr, hVr, hGr, hTl, hPhys⟩ :=
    evalResidualSteps_rv64Mem_sound p.expectedBank img pcs block.steps hr s₀ (funded t slack) tr
      hz hCode hResSteps
  have hRecEq := recoverSailState_eq_of_funded p.expectedBank img s₀ sF t slack
    hEnc hzF hCodeF hVs hGs hHr hVr hGr hTl hPhys
  rw [hRecEq]
  exact ⟨hRun, hEnc⟩

/-! ## Dynamic Guard/PC-Miss Continuation Handover via `SkewTower.stitchSkewExact` -/

namespace MachineTableStepInterp

variable {Φ : Ctx}

/-- Exit cleanly with `live = false` on a dynamic PC mismatch instead of trapping `.capFault`,
preserving the executed prefix's committed state, PC, and rolling journal. -/
@[expose] def missExit : Code (ExitCtx Φ) ExitTy :=
  give (.pair zz (.litBool false unused) (.pair zz (get (.there top)) (get top)))

@[expose] def checkPcHandover (expected : Word) (k : Code (ExitCtx Φ) ExitTy) :
    Code (ExitCtx Φ) ExitTy :=
  branch (.bvUlt zz (get (.there top)) (lit expected)) missExit
    (branch (.bvUlt zz (lit expected) (get (.there top))) missExit k)

@[expose] def advanceHandover (h : MachineStepSemantics Code) (c : Ref Φ .cap)
    (acc : Code Φ ExitTy) (x : AddrRegion) : Code Φ ExitTy :=
  joinExit acc
    (checkPcHandover x.1 (lower (region h (stepFrame c) x.2)))
    (give (get (.there (.there (.there top)))))

@[expose] def addrHandoverCode (h : MachineStepSemantics Code)
    (c : Ref Φ .cap) (pc j : Ref Φ W) (rs : AddrProgram) : Code Φ ExitTy :=
  rs.foldl (advanceHandover h c) (initialExit pc j)

end MachineTableStepInterp

/-- Staged Core fast-block term supporting graceful PC-miss exit: returns
`(completedAll, (nextPc, journal))` on dynamic PC mismatch or completion, while still trapping
fail-closed on capability, bounds, alignment, or meter violations. -/
@[expose] def handoverAddrProgram (p : CapPolicy) (prog : AddrProgram) :
    Code turtlePhiCtx ExitTy :=
  MachineTableStepInterp.addrHandoverCode (handlers p) top (.there top) (.there (.there top)) prog

/-- Reference operational semantics of `handoverAddrProgram`. -/
@[expose] def handoverScheduled (p : CapPolicy) (c : CapVal) :
    AddrProgram → Exit → MachineState → Result Exit
  | [], e, s => ok e s
  | (expected, r) :: rs, e, s =>
    if e.1 then
      if e.2.1 == expected then
        seq (regionRef p c e.2.1 e.2.2 [] r [] s) (handoverScheduled p c rs)
      else ok (false, e.2.1, e.2.2) s
    else ok e s

private theorem run_checkPcHandover {Φ : Ctx} (φ : PhiEnv Φ) (e : Exit)
    (st : MachineState) (expected : Word) (k : Code (MachineTableStepInterp.ExitCtx Φ) ExitTy) :
    run (exitEnv φ e) st (MachineTableStepInterp.checkPcHandover expected k) =
      if e.2.1 == expected then run (exitEnv φ e) st k
      else ok (false, e.2.1, e.2.2) st := by
  simp only [MachineTableStepInterp.checkPcHandover, MachineTableStepInterp.missExit,
    run_branch, run_give]
  have hCond1 : truth (evalExpr (exitEnv φ e) erased (.bvUlt zz (get (.there top)) (lit expected))) =
      BitVec.ult e.2.1 expected := rfl
  have hCond2 : truth (evalExpr (exitEnv φ e) erased (.bvUlt zz (lit expected) (get (.there top)))) =
      BitVec.ult expected e.2.1 := rfl
  have hMiss : evalExpr (exitEnv φ e) erased
      (.pair zz (.litBool false unused) (.pair zz (get (.there top)) (get top))) =
      (false, e.2.1, e.2.2) := rfl
  rw [hCond1, hCond2, hMiss]
  simp only [BitVec.ult_eq_decide, decide_eq_true_eq, beq_iff_eq]
  split
  · rename_i hLt
    rw [ite_eq_right (fun he => Nat.lt_irrefl _ (he ▸ hLt))]
    rfl
  · rename_i hNotLt
    split
    · rename_i hGt
      rw [ite_eq_right (fun he => Nat.lt_irrefl _ (he ▸ hGt))]
      rfl
    · rename_i hNotGt
      rw [ite_eq_left (BitVec.eq_of_toNat_eq
        (Nat.le_antisymm (Nat.le_of_not_lt hNotGt) (Nat.le_of_not_lt hNotLt)))]

private theorem run_handoverFold {Φ : Ctx} (p : CapPolicy) (φ : PhiEnv Φ) (c : Ref Φ .cap)
    (prog : AddrProgram) (st : MachineState) (acc : Code Φ ExitTy) :
    run φ st (prog.foldl (MachineTableStepInterp.advanceHandover (handlers p) c) acc) =
      seq (α := Exit) (run φ st acc) (handoverScheduled p (lookupPhi φ c) prog) := by
  induction prog generalizing acc with
  | nil =>
    dsimp only [List.foldl, handoverScheduled]
    obtain ⟨out, obs⟩ := run φ st acc
    cases out with
    | trapped _ _ => rfl
    | ok v s =>
      dsimp only [seq, ok]
      cases obs
      simp only [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty,
        List.append_nil, Nat.add_zero, Bool.or_false]
      rfl
  | cons hd rs ih =>
    obtain ⟨expected, r⟩ := hd
    erw [List.foldl_cons, ih, MachineTableStepInterp.advanceHandover, run_joinExit, seq_assoc]
    apply congrArg (seq _)
    funext e s
    dsimp only [handoverScheduled]
    cases he1 : e.1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, run_give]
      have hGetE : evalExpr (exitEnv φ e) erased (get (.there (.there (.there top)))) = e := rfl
      rw [hGetE]
      erw [seq_ok]
      cases rs with
      | nil => rfl
      | cons _ _ =>
        dsimp only [handoverScheduled]
        rw [he1]
        rfl
    | true =>
      simp only [↓reduceIte, run_checkPcHandover, run_step]
      cases (e.2.1 == expected) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        erw [seq_ok]
        cases rs <;> rfl

/-- Operational soundness of `handoverAddrProgram` in `evalSem`. -/
theorem handoverAddrProgram_sound (p : CapPolicy) (prog : AddrProgram)
    (c : CapVal) (j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) erased st (handoverAddrProgram p prog) =
      handoverScheduled p c prog (true, st.pc, j) st := by
  change run (inputs c st.pc j) st (handoverAddrProgram p prog) = _
  unfold handoverAddrProgram MachineTableStepInterp.addrHandoverCode
  erw [run_handoverFold, MachineTableStepInterp.initialExit, run_give, seq_ok]
  rfl

/-- When `prefixSteps` succeeds (`addrProgramRef p c prefixSteps j st = (.ok jMid stMid, obs)`)
and `stMid.pc ≠ expectedNext`, `handoverAddrProgram` on `prefixSteps ++ (expectedNext, rNext) :: tailSteps`
exits cleanly with `(.ok (false, stMid.pc, jMid) stMid, obs)` — preserving all prefix effects and
observations while skipping `rNext :: tailSteps` without probing or faulting! -/
theorem handoverAddrProgram_prefix_miss (p : CapPolicy) (c : CapVal)
    (prefixSteps tailSteps : AddrProgram) (expectedNext : Word) (rNext : Region)
    (j jMid : Word) (st stMid : MachineState) (obs : StepObs)
    (hPrefix : addrProgramRef p c prefixSteps j st = (.ok jMid stMid, obs))
    (hMiss : stMid.pc ≠ expectedNext) :
    evalSem (inputs c st.pc j) erased st
      (handoverAddrProgram p (prefixSteps ++ (expectedNext, rNext) :: tailSteps)) =
    (.ok (false, stMid.pc, jMid) stMid, obs) := by
  rw [handoverAddrProgram_sound]
  have hGo : ∀ (pre : AddrProgram) (jCur : Word) (stCur : MachineState) (obsCur : StepObs),
      addrProgramRef p c pre jCur stCur = (.ok jMid stMid, obsCur) →
      handoverScheduled p c (pre ++ (expectedNext, rNext) :: tailSteps)
        (true, stCur.pc, jCur) stCur =
      (.ok (false, stMid.pc, jMid) stMid, obsCur) := by
    intro pre
    induction pre with
    | nil =>
      intro jCur stCur obsCur hPre
      dsimp only [addrProgramRef, ok] at hPre
      injection hPre with hOut hObs
      injection hOut with hj hs
      subst hj; subst hs; subst hObs
      dsimp only [List.nil_append, handoverScheduled]
      rw [beq_eq_false_iff_ne.mpr hMiss]
      rfl
    | cons hd rs ih =>
      obtain ⟨exp, r⟩ := hd
      intro jCur stCur obsCur hPre
      dsimp only [addrProgramRef] at hPre
      cases hHit : (stCur.pc == exp) with
      | false =>
        simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hPre
        cases hPre
      | true =>
        simp only [hHit, ↓reduceIte] at hPre
        cases hReg : regionRef p c stCur.pc jCur [] r [] stCur with
        | mk outR obsR =>
          rw [hReg] at hPre
          cases outR with
          | trapped _ _ => cases hPre
          | ok eR midR =>
            obtain ⟨liveR, pcR, jR⟩ := eR
            dsimp only [seq] at hPre
            cases liveR with
            | false => cases hPre
            | true =>
              simp only [↓reduceIte] at hPre
              have hPcEq : pcR = midR.pc :=
                live_regionRef_nextPc p c r jCur stCur midR pcR jR (congrArg Prod.fst hReg)
              subst hPcEq
              cases hTail : addrProgramRef p c rs jR midR with
              | mk outT obsT =>
                rw [hTail] at hPre
                cases outT with
                | trapped _ _ => cases hPre
                | ok vT sT =>
                  injection hPre with hOutEq hObsEq
                  injection hOutEq with hvEq hsEq
                  subst hvEq; subst hsEq; subst hObsEq
                  dsimp only [List.cons_append, handoverScheduled]
                  simp only [hHit, ↓reduceIte, hReg]
                  dsimp only [seq]
                  rw [ih jR midR obsT hTail]
  exact hGo prefixSteps j st obs hPrefix

theorem runMachineSteps_add {M : Machine} :
    ∀ (m n : Nat) (s₁ s₂ s₃ : M.State),
      runMachineSteps M m s₁ = some s₂ →
      runMachineSteps M n s₂ = some s₃ →
      runMachineSteps M (m + n) s₁ = some s₃
  | 0, _, _, _, _, h₁, h₂ => by
    injection h₁ with hEq
    subst hEq
    rw [Nat.zero_add]
    exact h₂
  | m + 1, n, s₁, s₂, s₃, h₁, h₂ => by
    rw [Nat.succ_add]
    dsimp only [runMachineSteps] at h₁ ⊢
    cases hStep : M.step s₁ with
    | envCall _ _ | halted _ _ | fault _ =>
      rw [hStep] at h₁
      cases h₁
    | next sMid =>
      rw [hStep] at h₁
      exact runMachineSteps_add m n sMid s₂ s₃ h₁ h₂

theorem sailExecHom_ext (img : SailImage) {s₁ s₂ : Rv64SailState} {m₁ m₂ : Nat}
    (p₁ : PLift (runMachineSteps (rv64SailCodeMachine img) m₁ s₁ = some s₂))
    (p₂ : PLift (runMachineSteps (rv64SailCodeMachine img) m₂ s₁ = some s₂))
    (hm : m₁ = m₂) :
    (⟨m₁, p₁⟩ : Σ n, PLift (runMachineSteps (rv64SailCodeMachine img) n s₁ = some s₂)) = ⟨m₂, p₂⟩ := by
  subst hm
  cases p₁
  cases p₂
  rfl

/-- Abstract computation category of multi-step `rv64SailCodeMachine img` transitions. -/
@[expose] def sailExecCat (img : SailImage) : SkewTower.CompCat where
  State := Rv64SailState
  Hom s₁ s₂ := Σ (n : Nat), PLift (runMachineSteps (rv64SailCodeMachine img) n s₁ = some s₂)
  id _ := ⟨0, ⟨rfl⟩⟩
  comp f g := ⟨f.1 + g.1, ⟨runMachineSteps_add f.1 g.1 _ _ _ f.2.down g.2.down⟩⟩
  id_comp f :=
    sailExecHom_ext img _ _ (Nat.zero_add f.1)
  comp_id f :=
    sailExecHom_ext img _ _ (Nat.add_zero f.1)
  assoc f g h :=
    sailExecHom_ext img _ _ (Nat.add_assoc f.1 g.1 h.1)

/-! ## Ordered store events of the reference run -/

/-- One store of a reference step: the physical byte address written, the number of bytes, and
the value. -/
structure SailStoreEvent where
  paddr : Nat
  bytes : Nat
  value : Word
  deriving DecidableEq

/-- The stores of one reference step, read from the registers and memory before the step, the
instruction fetched, and the outcome. A `store` whose address translates with write permission and
whose step continues writes `width.bytes` bytes at the translated address. Every other continuing
step writes nothing, and neither does a step that stops. -/
@[expose] def storeEventsOf (regs : Rv64SailReg → Rv64Word) (mem : Rv64SailMem) :
    Option Rv64SailInstr → IsaStepOutcome Rv64SailState Unit → List SailStoreEvent
  | some (.store width rs1 rs2 imm), .next _ =>
    match rv64SailTranslate mem (accessMode (normRegs regs))
        (readGpr (normRegs regs) rs1 + imm.signExtend 64).toNat width.bytes with
    | some (paddr, pt) =>
      if pt.permW then [⟨paddr, width.bytes, readGpr (normRegs regs) rs2⟩] else []
    | none => []
  | _, _ => []

/-- The stores of the reference step of `rv64SailCodeMachine img` at `s`. -/
@[expose] def sailStepStores (img : SailImage) (s : Rv64SailState) : List SailStoreEvent :=
  storeEventsOf s.regs s.mem ((rv64SailCodeMachine img).fetch s) ((rv64SailCodeMachine img).step s)

/-- The stores of `n` reference steps from `s`, in execution order. -/
@[expose] def sailRunStores (img : SailImage) : Nat → Rv64SailState → List SailStoreEvent
  | 0, _ => []
  | n + 1, s =>
    match (rv64SailCodeMachine img).step s with
    | .next s' => sailStepStores img s ++ sailRunStores img n s'
    | .envCall _ _ | .halted _ _ | .fault _ => []

theorem sailRunStores_succ (img : SailImage) (n : Nat) (s s' : Rv64SailState)
    (h : (rv64SailCodeMachine img).step s = .next s') :
    sailRunStores img (n + 1) s = sailStepStores img s ++ sailRunStores img n s' := by
  rw [sailRunStores, h] <;> rfl

theorem sailStepStores_of_not_store (img : SailImage) (s : Rv64SailState) (op : Rv64SailInstr)
    (hf : (rv64SailCodeMachine img).fetch s = some op)
    (hNot : ∀ w rs1 rs2 imm, op ≠ .store w rs1 rs2 imm) :
    sailStepStores img s = [] := by
  unfold sailStepStores
  rw [hf]
  cases op with
  | store w rs1 rs2 imm => exact absurd rfl (hNot w rs1 rs2 imm)
  | _ => cases (rv64SailCodeMachine img).step s <;> rfl

/-- The stores of a run are those of its prefix followed by those of its suffix. -/
theorem sailRunStores_add (img : SailImage) :
    ∀ (m n : Nat) (s₁ s₂ : Rv64SailState),
      runMachineSteps (rv64SailCodeMachine img) m s₁ = some s₂ →
      sailRunStores img (m + n) s₁ = sailRunStores img m s₁ ++ sailRunStores img n s₂
  | 0, n, s₁, s₂, h => by
    injection h with hEq
    subst hEq
    exact (congrArg (fun k => sailRunStores img k s₁) (Nat.zero_add n)).trans rfl
  | m + 1, n, s₁, s₂, h => by
    cases hStep : (rv64SailCodeMachine img).step s₁ with
    | envCall _ _ | halted _ _ | fault _ =>
      rw [runMachineSteps, hStep] at h
      cases h
    | next sMid =>
      rw [runMachineSteps, hStep] at h
      have hAdd : m + 1 + n = (m + n) + 1 := by omega
      rw [hAdd, sailRunStores_succ img (m + n) s₁ sMid hStep,
        sailRunStores_succ img m s₁ sMid hStep,
        sailRunStores_add img m n sMid s₂ h, List.append_assoc]

/-- Apply store events to a physical memory, in order. -/
@[expose] def replaySailStores (evs : List SailStoreEvent) (phys : Aul4.PhysMem) : Aul4.PhysMem :=
  evs.foldl (fun m e => writePhysBytes m e.paddr e.value e.bytes) phys

theorem replaySailStores_append (a b : List SailStoreEvent) (phys : Aul4.PhysMem) :
    replaySailStores (a ++ b) phys = replaySailStores b (replaySailStores a phys) := by
  simp only [replaySailStores, List.foldl_append]

private theorem rv64SailRefExec_store_replay (x y : Rv64SailState) (width : Rv64SWidth)
    (rs1 rs2 : Rv64Gpr) (imm : BitVec 12)
    (hy : rv64SailRefExec x (.store width rs1 rs2 imm) = .next y) :
    y.mem = { x.mem with phys := (replaySailStores
      (storeEventsOf x.regs x.mem (some (.store width rs1 rs2 imm)) (.next y)) x.mem.phys) } := by
  dsimp only [rv64SailRefExec] at hy
  cases hTr : rv64SailTranslate x.mem (accessMode (normRegs x.regs))
      (readGpr (normRegs x.regs) rs1 + imm.signExtend 64).toNat width.bytes with
  | none =>
    rw [hTr] at hy
    have hNil : storeEventsOf x.regs x.mem (some (.store width rs1 rs2 imm)) (.next y) = [] := by
      simp only [storeEventsOf, hTr]
    rw [hNil]
    exact (enterTrap_next_frame x y _ _ _ hy).2.2
  | some pair =>
    rw [hTr] at hy
    obtain ⟨pa, pt⟩ := pair
    dsimp only at hy
    cases hPerm : pt.permW with
    | false =>
      simp only [hPerm, Bool.false_eq_true, ↓reduceIte] at hy
      have hNil : storeEventsOf x.regs x.mem (some (.store width rs1 rs2 imm)) (.next y) = [] := by
        simp only [storeEventsOf, hTr, hPerm, Bool.false_eq_true, ↓reduceIte]
      rw [hNil]
      exact (enterTrap_next_frame x y _ _ _ hy).2.2
    | true =>
      simp only [hPerm, ↓reduceIte] at hy
      have hOne : storeEventsOf x.regs x.mem (some (.store width rs1 rs2 imm)) (.next y) =
          [⟨pa, width.bytes, readGpr (normRegs x.regs) rs2⟩] := by
        simp only [storeEventsOf, hTr, hPerm, ↓reduceIte]
      rw [hOne]
      split at hy
      · injection hy with hEq
        subst hEq
        rfl
      · cases hy

/-- The stores listed for a continuing reference step are its whole effect on memory: replaying
them on the memory before the step gives the memory after it. -/
theorem sailStepStores_replay (img : SailImage) (s s' : Rv64SailState)
    (h : (rv64SailCodeMachine img).step s = .next s') :
    s'.mem = { s.mem with phys := replaySailStores (sailStepStores img s) s.mem.phys } := by
  have hStep : rv64SailRefStep { s with code := .rom img } = .next s' := h
  unfold sailStepStores
  rw [h]
  cases hf : (rv64SailCodeMachine img).fetch s with
  | none =>
    have hf' : rv64SailFetch { s with code := .rom img } = none := hf
    unfold rv64SailRefStep at hStep
    rw [hf'] at hStep
    dsimp only at hStep
    have hFrame : s'.mem = s.mem := by
      split at hStep
      · exact (enterTrap_next_frame _ s' _ _ _ hStep).2.2
      · split at hStep
        · exact (enterTrap_next_frame _ s' _ _ _ hStep).2.2
        · exact (enterTrap_next_frame _ s' _ _ _ hStep).2.2
    exact hFrame.trans rfl
  | some op =>
    have hf' : rv64SailFetch { s with code := .rom img } = some op := hf
    unfold rv64SailRefStep at hStep
    rw [hf'] at hStep
    dsimp only at hStep
    cases op with
    | store w rs1 rs2 imm =>
      exact rv64SailRefExec_store_replay { s with code := .rom img } s' w rs1 rs2 imm hStep
    | _ =>
      have hFrame : s'.mem = s.mem :=
        (rv64SailRefExec_nonstore_frame _ _
          (fun _ _ _ _ e => Rv64SailInstr.noConfusion e) s' hStep).2.2
      exact hFrame.trans rfl

/-- Replaying the stores of a run on its initial memory gives its final memory. -/
theorem sailRunStores_replay (img : SailImage) :
    ∀ (n : Nat) (s s' : Rv64SailState),
      runMachineSteps (rv64SailCodeMachine img) n s = some s' →
      s'.mem = { s.mem with phys := replaySailStores (sailRunStores img n s) s.mem.phys }
  | 0, s, s', h => by
    injection h with hEq
    subst hEq
    rfl
  | n + 1, s, s', h => by
    cases hStep : (rv64SailCodeMachine img).step s with
    | envCall _ _ | halted _ _ | fault _ =>
      rw [runMachineSteps, hStep] at h
      cases h
    | next sMid =>
      rw [runMachineSteps, hStep] at h
      have ih := sailRunStores_replay img n sMid s' h
      have h1 := sailStepStores_replay img s sMid hStep
      rw [sailRunStores_succ img n s sMid hStep, replaySailStores_append]
      exact ih.trans (congrArg (fun m : Rv64SailMem =>
        ({ m with phys := replaySailStores (sailRunStores img n sMid) m.phys } : Rv64SailMem)) h1)

/-- Write events of a Core observation, in order. -/
@[expose] def coreWrites (o : StepObs) : List MemAccess :=
  o.memAccesses.filter (fun e => e.isWrite)

theorem coreWrites_append (o₁ o₂ : StepObs) :
    coreWrites (Aurora.Prelude.StepObs.append o₁ o₂) = coreWrites o₁ ++ coreWrites o₂ := by
  simp only [coreWrites, Aurora.Prelude.StepObs.append, List.filter_append]

/-- The stores a Core step performed: the address and width of each of its write events, with the
value the step left in the written cell. -/
@[expose] def coreStoreEvents (o : StepObs) (post : MachineState) : List SailStoreEvent :=
  (coreWrites o).map fun e => ⟨e.addr.toNat, e.byteCount, post.mem e.space e.addr⟩

/-- No `commit` leaf of the region carries a store. -/
@[expose] def regionStoreFree : Region → Bool
  | .letVal _ _ k | .letLoad _ _ _ k | .specCapCheck _ k => regionStoreFree k
  | .gammaMux _ t e => regionStoreFree t && regionStoreFree e
  | .commit _ ss _ _ => ss.isEmpty

private theorem seq_no_writes {α β : Type} (x : Result α) (k : α → MachineState → Result β)
    (hx : coreWrites x.2 = [])
    (hk : ∀ a s, coreWrites (k a s).2 = []) :
    coreWrites (seq x k).2 = [] := by
  obtain ⟨out, o⟩ := x
  cases out with
  | trapped => exact hx
  | ok a s =>
    change coreWrites (Aurora.Prelude.StepObs.append o (k a s).2) = []
    rw [coreWrites_append, hk]
    exact (List.append_nil _).trans hx

private theorem loadRef_no_writes (p : CapPolicy) (c : CapVal) (st : MachineState) (s : Nat)
    (x : Word) : coreWrites (loadRef p c st s x).2 = [] := by
  unfold loadRef
  split
  · split <;> rfl
  · rfl

private theorem regionRef_storeFree_no_writes (p : CapPolicy) (c : CapVal) (pc : Word)
    (r : Region) :
    regionStoreFree r = true →
      ∀ (j : Word) (ps : List (Nat × Word)) (env : List Word) (st : MachineState),
        coreWrites (regionRef p c pc j ps r env st).2 = [] := by
  induction r with
  | commit ws ss cost next =>
    intro h j ps env st
    cases ss with
    | cons hd tl => cases h
    | nil =>
      cases next with
      | fault => rfl
      | jump | envCall | halt | haltWord =>
        simp only [regionRef, storesRef, writesRef, controlRef, finishRef]
        split <;> rfl
  | letVal _ _ _ ih =>
    intro h j ps env st
    exact ih h _ _ _ _
  | letLoad _ _ _ _ ih =>
    intro h j ps env st
    rw [regionRef]
    exact seq_no_writes _ _ (loadRef_no_writes p c st _ _) (fun _ _ => ih h _ _ _ _)
  | specCapCheck _ _ ih =>
    intro h j ps env st
    rw [regionRef]
    split
    · exact ih h _ _ _ _
    · rfl
  | gammaMux g t e it ie =>
    intro h j ps env st
    have h' : regionStoreFree t = true ∧ regionStoreFree e = true := Bool.and_eq_true_iff.mp h
    rw [regionRef]
    split
    · exact it h'.1 _ _ _ _
    · exact ie h'.2 _ _ _ _

private theorem regionT_storeFree (x : StepRegion rv64SailSig Unit) :
    ∀ (r : Region), regionT x = some r → regionStoreFree r = true := by
  induction x with
  | letVal pol t k ih =>
    intro r h
    obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih k' hk
  | letLoad => intro _ h; cases h
  | specCapCheck p k ih =>
    intro r h
    obtain ⟨p', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih k' hk
  | gammaMux p t e it ie =>
    intro r h
    obtain ⟨p', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
    show (regionStoreFree t' && regionStoreFree e') = true
    exact Bool.and_eq_true_iff.mpr ⟨it t' ht, ie e' he⟩
  | commit ws ss c next =>
    intro r h
    cases ss with
    | cons => cases h
    | nil =>
      obtain ⟨xs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

private theorem finishRef_frame (st : MachineState) (ps : List (Nat × Word)) (pc j : Word)
    (live upd : Bool) :
    coreWrites (finishRef st ps pc j live upd).2 = [] ∧
    (postState (finishRef st ps pc j live upd).1).mem = st.mem := by
  unfold finishRef
  split <;> exact ⟨rfl, rfl⟩

private theorem seq_storeRef_ok (p : CapPolicy) (c : CapVal) (st : MachineState) (s : Nat)
    (x v j : Word) (k : Word → MachineState → Result Exit) (e : Exit) (st' : MachineState)
    (o : StepObs)
    (h : seq (storeRef p c st s x v j) k = (.ok e st', o))
    (hk : ∀ j' s', coreWrites (k j' s').2 = [] ∧ (postState (k j' s').1).mem = s'.mem) :
    coreWrites o = [⟨s, x, 8, true⟩] ∧ st'.mem = writeCell st.mem s x v := by
  unfold storeRef at h
  split at h
  · split at h
    · cases h
    · have h1 : (k (storeEvent s x v j)
          { st with meter := st.meter - 1, mem := writeCell st.mem s x v }).1 = .ok e st' :=
        congrArg Prod.fst h
      have h2 : Aurora.Prelude.StepObs.append (memObs s x true)
          (k (storeEvent s x v j)
            { st with meter := st.meter - 1, mem := writeCell st.mem s x v }).2 = o :=
        congrArg Prod.snd h
      obtain ⟨hkW, hkM⟩ := hk (storeEvent s x v j)
        { st with meter := st.meter - 1, mem := writeCell st.mem s x v }
      refine ⟨?_, ?_⟩
      · subst h2
        rw [coreWrites_append, hkW] <;> rfl
      · rw [h1] at hkM
        exact hkM
  · cases h

/-- Core evaluation of the lowered `sd` region: a guard, one authorized store, and the jump. -/
private theorem regionRef_sd (p : CapPolicy) (c : CapVal) (st : MachineState) (j : Word)
    (rs1 rs2 : Rv64Gpr) (imm : BitVec 12) :
    regionRef p c st.pc j []
      (.letVal .neg (.un (imm.signExtend 64) (gprOperand rs1))
        (.specCapCheck (.pand privMGuard (aligned8Guard (.bvar 0)))
          (.commit [] [(p.expectedBank, .bvar 0, gprOperand rs2)] 1 (.jump (.un 4#64 .pc)))))
      [] st =
    if evalPred (snapshot st st.pc)
        [evalTerm (snapshot st st.pc) [] (.un (imm.signExtend 64) (gprOperand rs1))]
        (.pand privMGuard (aligned8Guard (.bvar 0))) then
      seq (storeRef p c st p.expectedBank
          (evalTerm (snapshot st st.pc) [] (.un (imm.signExtend 64) (gprOperand rs1)))
          (evalTerm (snapshot st st.pc)
            [evalTerm (snapshot st st.pc) [] (.un (imm.signExtend 64) (gprOperand rs1))]
            (gprOperand rs2)) j)
        (fun j' s' => finishRef s' []
          (evalTerm (snapshot s' st.pc)
            [evalTerm (snapshot st st.pc) [] (.un (imm.signExtend 64) (gprOperand rs1))]
            (.un 4#64 .pc)) j' true true)
    else trap .capFault st :=
  rfl

/-- A Core fast-tier step and the reference step it simulates perform the same stores: the same
address, width and value, and none when the instruction is not a store. -/
private theorem instrMemT_stores_agree (p : CapPolicy) (c : CapVal) (img : SailImage)
    (sCur s₁ : Rv64SailState) (op : Rv64SailInstr) (r : Region)
    (st₀ st₁ : MachineState) (j j₁ pc₁ : Word) (obsR : StepObs) (credit : Nat)
    (hf : (rv64SailCodeMachine img).fetch sCur = some op)
    (hr : instrMemT p.expectedBank op = some r)
    (hStart : sailBankVal p.expectedBank sCur = funded st₀ credit)
    (hCore : regionRef p c st₀.pc j [] r [] st₀ = (.ok (true, pc₁, j₁) st₁, obsR))
    (hSail : (rv64SailCodeMachine img).step sCur = .next s₁) :
    sailStepStores img sCur = coreStoreEvents obsR st₁ := by
  have hNoStore (hNot : ∀ w rs1 rs2 imm, op ≠ .store w rs1 rs2 imm)
      (hFree : regionStoreFree r = true) :
      sailStepStores img sCur = coreStoreEvents obsR st₁ := by
    have hW : coreWrites obsR = [] := by
      have h := regionRef_storeFree_no_writes p c st₀.pc r hFree j [] [] st₀
      rw [hCore] at h
      exact h
    rw [sailStepStores_of_not_store img sCur op hf hNot]
    unfold coreStoreEvents
    rw [hW] <;> rfl
  cases op with
  | store width rs1 rs2 imm =>
    cases width with
    | sb =>
      rw [show instrMemT p.expectedBank (.store .sb rs1 rs2 imm) = none from
        regionT_rv64SailSem_store_none .sb rs1 rs2 imm] at hr
      cases hr
    | sh =>
      rw [show instrMemT p.expectedBank (.store .sh rs1 rs2 imm) = none from
        regionT_rv64SailSem_store_none .sh rs1 rs2 imm] at hr
      cases hr
    | sw =>
      rw [show instrMemT p.expectedBank (.store .sw rs1 rs2 imm) = none from
        regionT_rv64SailSem_store_none .sw rs1 rs2 imm] at hr
      cases hr
    | sd =>
      injection hr with hrEq
      subst hrEq
      have hIf := (regionRef_sd p c st₀ j rs1 rs2 imm).symm.trans hCore
      generalize hXdef :
        evalTerm (snapshot st₀ st₀.pc) [] (.un (imm.signExtend 64) (gprOperand rs1)) = X at hIf
      cases hG : evalPred (snapshot st₀ st₀.pc) [X]
          (.pand privMGuard (aligned8Guard (.bvar 0))) with
      | false =>
        simp only [hG, Bool.false_eq_true, ↓reduceIte] at hIf
        cases hIf
      | true =>
        simp only [hG, ↓reduceIte] at hIf
        obtain ⟨hW, hMem⟩ := seq_storeRef_ok p c st₀ p.expectedBank X _ j _ _ st₁ obsR hIf
          (fun j' s' => finishRef_frame s' [] _ j' true true)
        have hXs : X = readGpr (normRegs sCur.regs) rs1 + imm.signExtend 64 := by
          rw [← hXdef, ← eval_funded st₀ credit, ← hStart]
          show BitVec.add (evalTerm (sailBankVal p.expectedBank sCur) [] (gprOperand rs1))
            (imm.signExtend 64) = _
          rw [evalTerm_gprOperand] <;> rfl
        have hVs : evalTerm (snapshot st₀ st₀.pc) [X] (gprOperand rs2) =
            readGpr (normRegs sCur.regs) rs2 := by
          rw [← eval_funded st₀ credit, ← hStart]
          exact evalTerm_gprOperand p.expectedBank sCur [X] rs2
        have hGs : evalPred (sailBankVal p.expectedBank sCur) [X]
            (.pand privMGuard (aligned8Guard (.bvar 0))) = true := by
          rw [hStart, pred_funded]
          exact hG
        obtain ⟨hPriv3, hMod8, hFit8⟩ := evalPred_privM_and_aligned8 p.expectedBank sCur X hGs
        have hMode : accessMode (normRegs sCur.regs) = .physical := by
          unfold accessMode
          have hNormPriv : normRegs sCur.regs .priv = sCur.regs .priv := rfl
          simp only [hNormPriv, hPriv3, beq_self_eq_true, ↓reduceIte]
        have hTrans : rv64SailTranslate sCur.mem .physical X.toNat 8 =
            some (X.toNat, ⟨X.toNat - X.toNat % 4096, true, true, true⟩) := by
          unfold rv64SailTranslate
          rw [ite_eq_left hFit8]
        have hEv : sailStepStores img sCur =
            [⟨X.toNat, 8, readGpr (normRegs sCur.regs) rs2⟩] := by
          unfold sailStepStores
          rw [hf, hSail]
          simp only [storeEventsOf, Rv64SWidth.bytes, ← hXs, hMode, hTrans, ↓reduceIte]
        have hCell : st₁.mem p.expectedBank X = readGpr (normRegs sCur.regs) rs2 := by
          rw [hMem, ← hVs]
          unfold writeCell
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hCoreEv : coreStoreEvents obsR st₁ =
            [⟨X.toNat, 8, st₁.mem p.expectedBank X⟩] := by
          unfold coreStoreEvents
          rw [hW] <;> rfl
        rw [hEv, hCoreEv, hCell]
  | load lop rd rs1 imm =>
    cases lop with
    | ld =>
      injection hr with hrEq
      subst hrEq
      exact hNoStore (fun _ _ _ _ h => Rv64SailInstr.noConfusion h) rfl
    | lb | lh | lw | lbu | lhu | lwu =>
      exact hNoStore (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)
        (regionT_storeFree (rv64SailSem _) r hr)
  | rtype _ _ _ _ | itype _ _ _ _ | shiftiop _ _ _ _ | rtypew _ _ _ _
  | shiftiwop _ _ _ _ | addiw _ _ _ | utype _ _ _ | mul _ _ _ _
  | mulw _ _ _ _ | branch _ _ _ _ | jal _ _ | jalr _ _ _
  | csrrw _ _ _ | csrrs _ _ _ | ecall | vsToHsTrap _ _ _ | sret | fence =>
    exact hNoStore (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)
      (regionT_storeFree (rv64SailSem _) r hr)

/-! ## Core states that encode an RV64 reference state -/

/-- The Core states that are images of an RV64 reference state under `sailBankVal bank`. The word
machine numbers the fifty architectural registers `0 … 49`, so every register from `50` on is
zero; `x0` reads zero; and physical memory appears in `bank` only. -/
structure Rv64Representable (bank : Nat) (st : MachineState) : Prop where
  highRegs : ∀ i, 50 ≤ i → st.regs i = 0
  x0       : st.regs (sailRegIdx (.gpr 0)) = 0
  offBank  : ∀ sp a, sp ≠ bank → st.mem sp a = 0

/-- The reference state that a Core state `st` holding `credit` units of forward credit encodes:
registers and the `bank` doublewords are read off `st`, the code is the ROM `img`, and the meter
is Core's meter plus the credit. -/
@[expose] def rv64StartOfCore (bank : Nat) (img : SailImage) (st : MachineState) (credit : Nat) :
    Rv64SailState where
  pc := st.pc
  regs := fun r => st.regs (sailRegIdx r)
  mem := { phys := fun a => UInt64.ofBitVec (st.mem bank (BitVec.ofNat 64 a)) }
  code := .rom img
  meter := st.meter + credit

private theorem val_ext (v w : Val) (h1 : v.pc = w.pc) (h2 : v.regs = w.regs)
    (h3 : v.mem = w.mem) (h4 : v.meter = w.meter) : v = w := by
  cases v
  cases w
  dsimp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  rfl

/-- On a representable Core state, `rv64StartOfCore` is a reference state that encodes it. -/
theorem sailBankVal_rv64StartOfCore (bank : Nat) (img : SailImage) (st : MachineState)
    (credit : Nat) (h : Rv64Representable bank st) :
    sailBankVal bank (rv64StartOfCore bank img st credit) = funded st credit := by
  have hRegs : (sailBankVal bank (rv64StartOfCore bank img st credit)).regs = st.regs := by
    funext i
    show (if i < 50 then normRegs (fun r => st.regs (sailRegIdx r)) (sailRegOfIdx i)
      else (0 : Word)) = st.regs i
    by_cases hi : i < 50
    · rw [ite_eq_left hi]
      unfold normRegs
      split
      · rename_i hq
        have hi0 : i = sailRegIdx (.gpr ⟨0, by decide⟩) :=
          (sailRegIdx_ofIdx i hi).symm.trans (congrArg sailRegIdx (beq_iff_eq.mp hq))
        rw [hi0]
        exact h.x0.symm
      · exact congrArg st.regs (sailRegIdx_ofIdx i hi)
    · rw [ite_eq_right hi]
      exact (h.highRegs i (Nat.le_of_not_lt hi)).symm
  have hMem : (sailBankVal bank (rv64StartOfCore bank img st credit)).mem = st.mem := by
    funext sp a
    show (if sp == bank then
      (UInt64.ofBitVec (st.mem bank (BitVec.ofNat 64 a.toNat))).toBitVec else (0 : Word)) =
        st.mem sp a
    by_cases hsp : sp = bank
    · subst hsp
      rw [ite_eq_left (beq_self_eq_true _), UInt64.toBitVec_ofBitVec]
      exact congrArg (st.mem _) (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt a.isLt))
    · rw [ite_eq_right (fun e => hsp (beq_iff_eq.mp e))]
      exact (h.offBank sp a hsp).symm
  exact val_ext _ _ rfl hRegs hMem rfl

/-- Only representable Core states are encoded by a reference state. -/
theorem rv64Representable_of_sailBankVal (bank : Nat) (s : Rv64SailState) (st : MachineState)
    (credit : Nat) (h : sailBankVal bank s = funded st credit) : Rv64Representable bank st where
  highRegs i hi := by
    have hEq : (sailBankVal bank s).regs i = st.regs i :=
      congrFun (congrArg MachineSig.Val.regs h) i
    have hZero : (sailBankVal bank s).regs i = 0 :=
      show (if i < 50 then _ else (0 : Word)) = 0 from ite_eq_right (Nat.not_lt.mpr hi)
    exact hEq.symm.trans hZero
  x0 := by
    have hEq : (sailBankVal bank s).regs (sailRegIdx (.gpr 0)) = st.regs (sailRegIdx (.gpr 0)) :=
      congrFun (congrArg MachineSig.Val.regs h) (sailRegIdx (.gpr 0))
    have hNorm : (sailBankVal bank s).regs (sailRegIdx (.gpr 0)) = normRegs s.regs (.gpr 0) :=
      wordVal_reg (rv64SailEnc s) (.gpr 0)
    exact hEq.symm.trans (hNorm.trans rfl)
  offBank sp a hne := by
    have hEq : (sailBankVal bank s).mem sp a = st.mem sp a :=
      congrFun (congrFun (congrArg MachineSig.Val.mem h) sp) a
    have hZero : (sailBankVal bank s).mem sp a = 0 :=
      show (if sp == bank then _ else (0 : Word)) = 0 from
        ite_eq_right (fun e => hne (beq_iff_eq.mp e))
    exact hEq.symm.trans hZero

/-- Concrete fast-tier state for collapsed RV64 schedules: holds Core `(st, journal)` together with
its explicit forward fixed-cost credit `remCredit` and initial architectural frame `origin` so
`recoverSailState p.expectedBank img origin st remCredit` extracts the live `Rv64SailState`. -/
structure Rv64FastState (p : CapPolicy) (img : SailImage) where
  origin    : Rv64SailState
  st        : MachineState
  journal   : Word
  remCredit : Nat

@[expose] def Rv64FastState.toSail {p : CapPolicy} {img : SailImage}
    (x : Rv64FastState p img) : Rv64SailState :=
  recoverSailState p.expectedBank img x.origin x.st x.remCredit

/-- Credit-reunion flush on `Rv64FastState`: returns all unspent forward schedule credit `x.remCredit`
into Core's `st.meter` and zeroes `remCredit`, reaching a flushed `ObservationPoint` state. -/
@[expose] def Rv64FastState.flush {p : CapPolicy} {img : SailImage}
    (x : Rv64FastState p img) : Rv64FastState p img where
  origin    := x.origin
  st        := { x.st with meter := x.st.meter + x.remCredit }
  journal   := x.journal
  remCredit := 0

theorem Rv64FastState.flush_toSail (p : CapPolicy) (img : SailImage)
    (x : Rv64FastState p img) :
    x.flush.toSail = x.toSail := by
  dsimp only [Rv64FastState.flush, Rv64FastState.toSail, recoverSailState]
  rw [Nat.add_zero]

/-- Single concrete transition in the collapsed RV64 fast tier under policy `p` and capability `c`:
either a genuine Core `regionRef p c` execution of an `instrMemT`-lowered RV64 instruction (consuming
its exact fixed charge `cost ≤ fixedBudget r` from `remCredit` and recording Core's exact `StepObs`),
or an explicit silent `.flushCredit` step reuniting unspent `remCredit` back into `st.meter` with
`remCredit' = 0` and `StepObs.empty`. -/
inductive Rv64FastStep (p : CapPolicy) (c : CapVal) (img : SailImage) :
    Rv64FastState p img → Rv64FastState p img → Type where
  | coreRegion {x y : Rv64FastState p img}
      (op : Rv64SailInstr) (r : Region) (cost : Nat) (stepObs : Aurora.Prelude.StepObs)
      (originEq : y.origin = x.origin)
      (alignedOk : aligned4 x.st.pc = true)
      (decodedOk : (img x.st.pc).bind decodeRv64Word = some op)
      (loweredOk : instrMemT p.expectedBank op = some r)
      (costLe : cost ≤ fixedBudget r)
      (creditEq : x.remCredit = cost + y.remCredit)
      (coreExec : regionRef p c x.st.pc x.journal [] r [] x.st =
        (.ok (true, y.st.pc, y.journal) y.st, stepObs))
      (sailStep : runMachineSteps (rv64SailCodeMachine img) 1 x.toSail = some y.toSail) :
      Rv64FastStep p c img x y
  | flushCredit (x : Rv64FastState p img) :
      Rv64FastStep p c img x x.flush

@[expose] def Rv64FastStep.obs {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastStep p c img x y → Aurora.Prelude.StepObs
  | .coreRegion _ _ _ stepObs _ _ _ _ _ _ _ _ => stepObs
  | .flushCredit _ => Aurora.Prelude.StepObs.empty

@[expose] def Rv64FastStep.sailSteps {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastStep p c img x y → Nat
  | .coreRegion _ _ _ _ _ _ _ _ _ _ _ _ => 1
  | .flushCredit _ => 0

/-- Every `Rv64FastStep`'s `StepObs` is uniquely determined by Core `regionRef` execution on
`.coreRegion` steps and equals `StepObs.empty` on `.flushCredit` steps (never an unconstrained
free `StepObs` field). -/
theorem Rv64FastStep.obs_eq_core {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (s : Rv64FastStep p c img x y) :
    match s with
    | .coreRegion _ r _ _ _ _ _ _ _ _ _ _ =>
      s.obs = (regionRef p c x.st.pc x.journal [] r [] x.st).2
    | .flushCredit _ =>
      s.obs = Aurora.Prelude.StepObs.empty := by
  cases s with
  | coreRegion _ _ _ _ _ _ _ _ _ _ coreExec _ =>
    exact (congrArg Prod.snd coreExec).symm
  | flushCredit =>
    rfl

theorem Rv64FastStep.sailRun {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (s : Rv64FastStep p c img x y) :
    runMachineSteps (rv64SailCodeMachine img) s.sailSteps x.toSail = some y.toSail := by
  cases s with
  | coreRegion _ _ _ _ _ _ _ _ _ _ _ sailStep =>
    exact sailStep
  | flushCredit =>
    dsimp only [Rv64FastStep.sailSteps, runMachineSteps]
    exact congrArg some (Rv64FastState.flush_toSail p img x).symm

/-- Free path category of Core-backed `Rv64FastStep` transitions in the collapsed RV64 fast tier. -/
inductive Rv64FastTrace (p : CapPolicy) (c : CapVal) (img : SailImage) :
    Rv64FastState p img → Rv64FastState p img → Type where
  | nil (x : Rv64FastState p img) :
      Rv64FastTrace p c img x x
  | cons {x y z : Rv64FastState p img}
      (head : Rv64FastStep p c img x y) (tail : Rv64FastTrace p c img y z) :
      Rv64FastTrace p c img x z

@[expose] def Rv64FastTrace.append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : Rv64FastState p img} :
    Rv64FastTrace p c img x y → Rv64FastTrace p c img y z → Rv64FastTrace p c img x z
  | .nil _, g => g
  | .cons h t, g => .cons h (Rv64FastTrace.append t g)

theorem Rv64FastTrace.nil_append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (f : Rv64FastTrace p c img x y) :
    Rv64FastTrace.append (.nil x) f = f :=
  rfl

theorem Rv64FastTrace.append_nil {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (f : Rv64FastTrace p c img x y) :
    Rv64FastTrace.append f (.nil y) = f := by
  induction f with
  | nil _ => rfl
  | cons h t ih => exact congrArg (Rv64FastTrace.cons h) ih

theorem Rv64FastTrace.append_assoc {p : CapPolicy} {c : CapVal} {img : SailImage}
    {w x y z : Rv64FastState p img}
    (f : Rv64FastTrace p c img w x)
    (g : Rv64FastTrace p c img x y)
    (h : Rv64FastTrace p c img y z) :
    Rv64FastTrace.append (Rv64FastTrace.append f g) h =
      Rv64FastTrace.append f (Rv64FastTrace.append g h) := by
  induction f with
  | nil _ => rfl
  | cons s t ih => exact congrArg (Rv64FastTrace.cons s) (ih g)

/-- Concrete computation category of Core-backed collapsed RV64 fast-tier traces. -/
@[expose] def rv64FastCat (p : CapPolicy) (c : CapVal) (img : SailImage) : SkewTower.CompCat where
  State := Rv64FastState p img
  Hom := Rv64FastTrace p c img
  id := Rv64FastTrace.nil
  comp := Rv64FastTrace.append
  id_comp := Rv64FastTrace.nil_append
  comp_id := Rv64FastTrace.append_nil
  assoc := Rv64FastTrace.append_assoc

/-- Recover the executed schedule from the entry PC and region of every Core step.
A credit flush executes no instruction and contributes no entry. -/
@[expose] def Rv64FastTrace.schedule {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastTrace p c img x y → AddrProgram
  | .nil _ => []
  | .cons h t =>
    let rest := Rv64FastTrace.schedule t
    match h with
    | .coreRegion _ r _ _ _ _ _ _ _ _ _ _ => (x.st.pc, r) :: rest
    | .flushCredit _ => rest

@[expose] def Rv64FastTrace.obs {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastTrace p c img x y → Aurora.Prelude.StepObs
  | .nil _ => Aurora.Prelude.StepObs.empty
  | .cons s t => Aurora.Prelude.StepObs.append s.obs (Rv64FastTrace.obs t)

theorem Rv64FastTrace.obs_append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : Rv64FastState p img}
    (f : Rv64FastTrace p c img x y) (k : Rv64FastTrace p c img y z) :
    Rv64FastTrace.obs (Rv64FastTrace.append f k) =
      Aurora.Prelude.StepObs.append (Rv64FastTrace.obs f) (Rv64FastTrace.obs k) := by
  induction f with
  | nil _ =>
    dsimp only [Rv64FastTrace.append, Rv64FastTrace.obs]
    exact (SkewTower.stepObs_empty_append (Rv64FastTrace.obs k)).symm
  | cons s t ih =>
    dsimp only [Rv64FastTrace.append, Rv64FastTrace.obs]
    rw [ih, SkewTower.stepObs_append_assoc]

/-- Monoidal `StepObs` effect homomorphism on `rv64FastCat p c img`, computed directly from Core
`regionRef` observations across the trace. -/
@[expose] def rv64FastObs {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : (rv64FastCat p c img).State} (f : (rv64FastCat p c img).Hom x y) :
    Aurora.Prelude.StepObs :=
  Rv64FastTrace.obs f

theorem rv64FastObs_comp {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : (rv64FastCat p c img).State}
    (f : (rv64FastCat p c img).Hom x y) (k : (rv64FastCat p c img).Hom y z) :
    rv64FastObs ((rv64FastCat p c img).comp f k) =
      Aurora.Prelude.StepObs.append (rv64FastObs f) (rv64FastObs k) :=
  Rv64FastTrace.obs_append f k

@[expose] def Rv64FastTrace.sailSteps {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastTrace p c img x y → Nat
  | .nil _ => 0
  | .cons s t => s.sailSteps + t.sailSteps

theorem Rv64FastTrace.sailSteps_append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : Rv64FastState p img}
    (f : Rv64FastTrace p c img x y) (g : Rv64FastTrace p c img y z) :
    (Rv64FastTrace.append f g).sailSteps = f.sailSteps + g.sailSteps := by
  induction f with
  | nil _ =>
    dsimp only [Rv64FastTrace.append, Rv64FastTrace.sailSteps]
    exact (Nat.zero_add g.sailSteps).symm
  | cons s t ih =>
    dsimp only [Rv64FastTrace.append, Rv64FastTrace.sailSteps]
    rw [ih, Nat.add_assoc]

theorem Rv64FastTrace.sailRun {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (f : Rv64FastTrace p c img x y) :
    runMachineSteps (rv64SailCodeMachine img) f.sailSteps x.toSail = some y.toSail := by
  induction f with
  | nil _ => rfl
  | cons s t ih =>
    exact runMachineSteps_add s.sailSteps t.sailSteps _ _ _ s.sailRun ih

@[expose] def Rv64FastTrace.toSailHom {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (f : Rv64FastTrace p c img x y) :
    (sailExecCat img).Hom x.toSail y.toSail :=
  ⟨f.sailSteps, ⟨f.sailRun⟩⟩

theorem Rv64FastTrace.toSailHom_nil (p : CapPolicy) (c : CapVal) (img : SailImage)
    (x : Rv64FastState p img) :
    (Rv64FastTrace.nil (p := p) (c := c) x).toSailHom = (sailExecCat img).id x.toSail :=
  rfl

theorem Rv64FastTrace.toSailHom_append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : Rv64FastState p img}
    (f : Rv64FastTrace p c img x y) (g : Rv64FastTrace p c img y z) :
    (Rv64FastTrace.append f g).toSailHom =
      (sailExecCat img).comp f.toSailHom g.toSailHom :=
  sailExecHom_ext img _ _ (Rv64FastTrace.sailSteps_append f g)

/-- The stores of a fast-tier step: those its Core region performed, and none for a credit
flush. -/
@[expose] def Rv64FastStep.stores {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastStep p c img x y → List SailStoreEvent
  | .coreRegion _ _ _ stepObs _ _ _ _ _ _ _ _ => coreStoreEvents stepObs y.st
  | .flushCredit _ => []

/-- The stores of a fast-tier trace, in execution order. -/
@[expose] def Rv64FastTrace.stores {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} : Rv64FastTrace p c img x y → List SailStoreEvent
  | .nil _ => []
  | .cons s t => s.stores ++ Rv64FastTrace.stores t

theorem Rv64FastTrace.stores_append {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : Rv64FastState p img}
    (f : Rv64FastTrace p c img x y) (g : Rv64FastTrace p c img y z) :
    (Rv64FastTrace.append f g).stores = f.stores ++ g.stores := by
  induction f with
  | nil _ => rfl
  | cons s t ih =>
    dsimp only [Rv64FastTrace.append, Rv64FastTrace.stores]
    rw [ih, List.append_assoc]

/-- Each fast-tier store is a write event of the trace's Core observation: the same addresses and
widths, in the same order. -/
theorem Rv64FastTrace.stores_spans {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : Rv64FastState p img} (f : Rv64FastTrace p c img x y) :
    f.stores.map (fun e => (e.paddr, e.bytes)) =
      (coreWrites (Rv64FastTrace.obs f)).map (fun e => (e.addr.toNat, e.byteCount)) := by
  induction f with
  | nil _ => rfl
  | cons s t ih =>
    have hs : s.stores.map (fun e => (e.paddr, e.bytes)) =
        (coreWrites s.obs).map (fun e => (e.addr.toNat, e.byteCount)) := by
      cases s with
      | coreRegion op r cost stepObs originEq alignedOk decodedOk loweredOk costLe creditEq
          coreExec sailStep =>
        show (coreStoreEvents stepObs _).map _ = (coreWrites stepObs).map _
        unfold coreStoreEvents
        rw [List.map_map] <;> rfl
      | flushCredit => rfl
    show (s.stores ++ t.stores).map _ =
      (coreWrites (Aurora.Prelude.StepObs.append s.obs (Rv64FastTrace.obs t))).map _
    rw [List.map_append, coreWrites_append, List.map_append, ih, hs]

/-- Ordered store projection on `rv64FastCat p c img`, beside `rv64FastObs`. -/
@[expose] def rv64FastStores {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y : (rv64FastCat p c img).State} (f : (rv64FastCat p c img).Hom x y) :
    List SailStoreEvent :=
  Rv64FastTrace.stores f

theorem rv64FastStores_comp {p : CapPolicy} {c : CapVal} {img : SailImage}
    {x y z : (rv64FastCat p c img).State}
    (f : (rv64FastCat p c img).Hom x y) (k : (rv64FastCat p c img).Hom y z) :
    rv64FastStores ((rv64FastCat p c img).comp f k) = rv64FastStores f ++ rv64FastStores k :=
  Rv64FastTrace.stores_append f k

/-- Realization points of `rv64FastSkewImpl`: compiled fast-block entry PCs provisioned with
forward schedule credit `minBudget ≤ remCredit`. -/
structure Rv64FastEntry (p : CapPolicy) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat) : Type where
  state    : Rv64FastState p img
  pcInFast : PLift (state.st.pc ∈ compiledEntryPcs)
  fundedOk : PLift (minBudget ≤ state.remCredit)

/-- Observation points of `rv64FastSkewImpl`: flushed fast-tier states where all unspent forward
credit has been reunited into `state.st.meter` (`state.remCredit = 0`), covering both scheduled
exits and unscheduled dynamic branch-miss PCs. -/
structure Rv64FastFlushed (p : CapPolicy) (img : SailImage) : Type where
  state   : Rv64FastState p img
  flushed : PLift (state.remCredit = 0)

theorem Rv64FastFlushed.toSail_meter_eq {p : CapPolicy} {img : SailImage}
    (o : Rv64FastFlushed p img) :
    o.state.toSail.meter = o.state.st.meter := by
  dsimp only [Rv64FastState.toSail, recoverSailState]
  rw [o.flushed.down, Nat.add_zero]

/-- Partial fast-tier `SkewImpl` over `sailExecCat img` with Core-backed `rv64FastCat p c img`
and distinct provisioned `RealizationPoint` (`minBudget ≤ remCredit`) vs flushed `ObservationPoint`
(`remCredit = 0`). -/
@[expose] def rv64FastSkewImpl (p : CapPolicy) (c : CapVal) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat) :
    SkewTower.SkewImpl (sailExecCat img) (rv64FastCat p c img) where
  bridge := {
    B := rv64FastCat p c img
    abstractLeg := {
      mapState x := x.toSail
      mapHom f := f.toSailHom
      map_id := Rv64FastTrace.toSailHom_nil p c img
      map_comp := fun f g => Rv64FastTrace.toSailHom_append f g
    }
    concreteLeg := SkewTower.CompFunctor.id (rv64FastCat p c img)
  }
  RealizationPoint := Rv64FastEntry p img compiledEntryPcs minBudget
  ObservationPoint := Rv64FastFlushed p img
  realizeAt r := r.state
  observeAt o := o.state

/-- Whenever `0 < minBudget`, provisioned fast-tier `RealizationPoint`s (`minBudget ≤ remCredit`)
and flushed `ObservationPoint`s (`remCredit = 0`) are strictly disjoint (`R ∩ O = ∅`). -/
theorem rv64FastSkewImpl_disjoint_crossings (p : CapPolicy) (c : CapVal) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat) (hPos : 0 < minBudget)
    (r : (rv64FastSkewImpl p c img compiledEntryPcs minBudget).RealizationPoint)
    (o : (rv64FastSkewImpl p c img compiledEntryPcs minBudget).ObservationPoint) :
    (rv64FastSkewImpl p c img compiledEntryPcs minBudget).realizeAt r ≠
      (rv64FastSkewImpl p c img compiledEntryPcs minBudget).observeAt o := by
  intro hEq
  have hRemEq : r.state.remCredit = o.state.remCredit :=
    congrArg Rv64FastState.remCredit hEq
  have hMinLe : minBudget ≤ r.state.remCredit := r.fundedOk.down
  have hZero : o.state.remCredit = 0 := o.flushed.down
  omega

/-- Identity-leg uniqueness. The concrete leg of `rv64FastSkewImpl` is the identity functor on
`rv64FastCat`, whose arrows are already certified fast traces, so a `ConcreteLift` of the trace `f`
is `f` itself. This does not reconstruct a trace from a raw Core execution; what Core execution
determines about a step's observation is `Rv64FastStep.obs_eq_core`. -/
theorem rv64FastConcreteLift_identityLeg_unique (p : CapPolicy) (c : CapVal) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat)
    {r : (rv64FastSkewImpl p c img compiledEntryPcs minBudget).RealizationPoint}
    {o : (rv64FastSkewImpl p c img compiledEntryPcs minBudget).ObservationPoint}
    {f : (rv64FastCat p c img).Hom r.state o.state}
    (l : (rv64FastSkewImpl p c img compiledEntryPcs minBudget).ConcreteLift r o f) :
    l = ⟨f, rfl⟩ := by
  rcases l with ⟨b, hb⟩
  change b = f at hb
  subst hb
  rfl

/-- Faithful interpretability of `rv64FastSkewImpl`: a certified fast trace from a provisioned
`RealizationPoint` to a flushed `ObservationPoint` lifts to itself along the identity concrete leg,
and that is its only lift (`rv64FastConcreteLift_identityLeg_unique`). -/
@[expose] def rv64FastFaithfulInterpretability (p : CapPolicy) (c : CapVal) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat) :
    (rv64FastSkewImpl p c img compiledEntryPcs minBudget).FaithfulInterpretability where
  lift _ _ f := ⟨f, rfl⟩
  unique l := rv64FastConcreteLift_identityLeg_unique p c img compiledEntryPcs minBudget l

/-- Full fallback interpreter `SkewImpl` over `sailExecCat img`. -/
@[expose] def rv64BaseSkewImpl (img : SailImage) :
    SkewTower.SkewImpl (sailExecCat img) (sailExecCat img) :=
  SkewTower.SkewImpl.fromStraight (SkewTower.Bridge.idBridge (sailExecCat img))

/-- Single-step `.flushCredit` trace returning unspent forward credit `z.remCredit` into
`z.flush.st.meter := z.st.meter + z.remCredit` with `z.flush.remCredit = 0` and `StepObs.empty`. -/
@[expose] def rv64FlushCreditTrace (p : CapPolicy) (c : CapVal) (img : SailImage)
    (z : Rv64FastState p img) : Rv64FastTrace p c img z z.flush :=
  .cons (.flushCredit z) (.nil z.flush)

/-- The modeled credit flush is silent, and it is not a reference step. `Rv64FastStep.obs` and
`Rv64FastStep.stores` give `.flushCredit` the empty observation and no stores by definition; the
flush counts for zero reference steps; and the reference state is the same before and after it. The
flush moves unspent forward credit into `st.meter` inside the fast-tier model. This is not a
measurement of an executable Core meter update. -/
theorem rv64FlushCreditTrace_modeled_silent (p : CapPolicy) (c : CapVal) (img : SailImage)
    (z : Rv64FastState p img) :
    rv64FastObs (rv64FlushCreditTrace p c img z) = Aurora.Prelude.StepObs.empty ∧
    rv64FastStores (rv64FlushCreditTrace p c img z) = [] ∧
    (rv64FlushCreditTrace p c img z).sailSteps = 0 ∧
    z.flush.toSail = z.toSail :=
  ⟨SkewTower.stepObs_empty_append Aurora.Prelude.StepObs.empty, rfl, rfl,
    Rv64FastState.flush_toSail p img z⟩

/-- Fast-tier observability under `SilentFlushTest rv64FastObs`: from any mid-flight fast state `z`
(including an early PC-miss state with unspent credit `z.remCredit > 0`), appends the explicit
`.flushCredit z` slack transition to reach the flushed observation point `⟨z.flush, ⟨rfl⟩⟩`
(`remCredit = 0`, `st.meter = z.st.meter + z.remCredit`) while emitting `StepObs.empty`. -/
@[expose] def rv64FastObservability (p : CapPolicy) (c : CapVal) (img : SailImage)
    (compiledEntryPcs : List Word) (minBudget : Nat) :
    (rv64FastSkewImpl p c img compiledEntryPcs minBudget).Observability
      (SkewTower.SilentFlushTest rv64FastObs) :=
  fun _ {z} f =>
    { target := ⟨z.flush, ⟨rfl⟩⟩
      bridgeRun := Rv64FastTrace.append f (rv64FlushCreditTrace p c img z)
      slack := rv64FlushCreditTrace p c img z
      slackOk := ⟨(rv64FlushCreditTrace_modeled_silent p c img z).1⟩
      accountsEq := rfl }

@[expose] def rv64BaseObservability (img : SailImage) :
    (rv64BaseSkewImpl img).Observability (SkewTower.noSlack (sailExecCat img)) :=
  fun _ {z} f =>
    { target := z
      bridgeRun := f
      slack := ⟨0, ⟨rfl⟩⟩
      slackOk := ⟨rfl, rfl⟩
      accountsEq := ((sailExecCat img).comp_id f).symm }

/-- Transport of a successful Core `addrProgramRef` execution over a `residualizeRv64Mem`-lowered
schedule along a matching reference start. For every reference state `sCur` with
`sailBankVal p.expectedBank sCur = funded st₀ (cost + slack)`, the execution lifts step by step into
a Core-backed `Rv64FastTrace p c img` whose `rv64FastObs` is Core's `obs`, whose `sailSteps` is
`pcs.length`, and whose stores are the stores of those reference steps from `sCur`. The trace
executes `steps` in order and its instruction entry PCs are precisely `pcs`.

The hypothesis on `sCur` restricts the Core input: such an `sCur` exists exactly when `st₀` is
`Rv64Representable` (registers from `50` on are zero, `x0` is zero, memory lies in the bank).
`addrProgramRef_to_rv64FastTrace` states the result on that class with the start exhibited. -/
theorem addrProgramRef_to_rv64FastTrace_from (p : CapPolicy) (c : CapVal) (img : SailImage) :
    ∀ (pcs : List Word) (steps : AddrProgram),
      residualizeRv64Mem p.expectedBank img pcs = some { steps := steps } →
      ∀ (j jMid : Word) (st₀ stMid : MachineState) (obs : StepObs),
        addrProgramRef p c steps j st₀ = (.ok jMid stMid, obs) →
        ∃ cost ≤ (steps.map (fun x => fixedBudget x.2)).sum,
          ∀ (slack : Nat) (origin sCur : Rv64SailState),
            sCur.regs (.gpr 0) = 0#64 →
            sCur.code = .rom img →
            sCur.mem.vsSpec = origin.mem.vsSpec →
            sCur.mem.gSpec = origin.mem.gSpec →
            sCur.mem.hostRoot = origin.mem.hostRoot →
            sCur.mem.vsRoot = origin.mem.vsRoot →
            sCur.mem.gRoot = origin.mem.gRoot →
            sCur.mem.tlbOpt = origin.mem.tlbOpt →
            (∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) →
              sCur.mem.phys a = origin.mem.phys a) →
            sailBankVal p.expectedBank sCur = funded st₀ (cost + slack) →
            ∃ (f : Rv64FastTrace p c img
                ⟨origin, st₀, j, cost + slack⟩ ⟨origin, stMid, jMid, slack⟩),
              rv64FastObs f = obs ∧
              f.sailSteps = pcs.length ∧
              f.stores = sailRunStores img pcs.length sCur ∧
              f.schedule = steps ∧
              f.schedule.map Prod.fst = pcs ∧
              ∃ sMid : Rv64SailState,
                runMachineSteps (rv64SailCodeMachine img) pcs.length sCur = some sMid ∧
                recoverSailState p.expectedBank img origin stMid slack = sMid ∧
                sailBankVal p.expectedBank sMid = funded stMid slack
  | [], steps, hRes, j, jMid, st₀, stMid, obs, hRef => by
    injection hRes with hBlk
    injection hBlk with hSteps
    subst hSteps
    dsimp only [addrProgramRef, ok] at hRef
    injection hRef with hOut hObs
    injection hOut with hj hs
    subst hj; subst hs; subst hObs
    refine ⟨0, Nat.zero_le _, fun slack origin sCur hz hCode hVs hGs hHr hVr hGr hTl hPhys hStart => ?_⟩
    rw [Nat.zero_add] at hStart ⊢
    have hRec := recoverSailState_eq_of_funded p.expectedBank img origin sCur st₀ slack
      hStart hz hCode hVs hGs hHr hVr hGr hTl hPhys
    exact ⟨.nil ⟨origin, st₀, j, slack⟩, rfl, rfl, rfl, rfl, rfl, sCur, rfl, hRec, hStart⟩
  | pc :: rest, steps, hRes, j, jMid, st₀, stMid, obs, hRef => by
    unfold residualizeRv64Mem at hRes
    cases ha : aligned4 pc with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hRes
      cases hRes
    | true =>
      simp only [ha, ↓reduceIte] at hRes
      cases hDec : (img pc).bind decodeRv64Word with
      | none =>
        rw [hDec] at hRes
        cases hRes
      | some op =>
        rw [hDec] at hRes
        dsimp only at hRes
        cases hReg : instrMemT p.expectedBank op with
        | none =>
          rw [hReg] at hRes
          cases hRes
        | some r =>
          rw [hReg] at hRes
          cases hTailRes : residualizeRv64Mem p.expectedBank img rest with
          | none =>
            rw [hTailRes] at hRes
            cases hRes
          | some tailBlk =>
            rw [hTailRes] at hRes
            injection hRes with hBlk
            injection hBlk with hSteps
            subst hSteps
            dsimp only [addrProgramRef] at hRef
            cases hHit : (st₀.pc == pc) with
            | false =>
              simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hRef
              cases hRef
            | true =>
              simp only [hHit, ↓reduceIte] at hRef
              have hPcEq : st₀.pc = pc := beq_iff_eq.mp hHit
              cases hRegRef : regionRef p c st₀.pc j [] r [] st₀ with
              | mk outR obsR =>
                rw [hRegRef] at hRef
                cases outR with
                | trapped _ _ => cases hRef
                | ok eR st₁ =>
                  obtain ⟨liveR, pc₁, j₁⟩ := eR
                  dsimp only [seq] at hRef
                  cases liveR with
                  | false => cases hRef
                  | true =>
                    simp only [↓reduceIte] at hRef
                    obtain ⟨hPc₁, costR, hLeR, hStepFn⟩ :=
                      single_region_funded_step p c r j st₀ st₁ pc₁ j₁ (congrArg Prod.fst hRegRef)
                    subst hPc₁
                    cases hTailRef : addrProgramRef p c tailBlk.steps j₁ st₁ with
                    | mk outT obsT =>
                      rw [hTailRef] at hRef
                      cases outT with
                      | trapped _ _ => cases hRef
                      | ok vT sT =>
                        injection hRef with hOutEq hObsEq
                        injection hOutEq with hvEq hsEq
                        subst vT; subst sT
                        obtain ⟨costT, hLeT, ihFn⟩ :=
                          addrProgramRef_to_rv64FastTrace_from p c img rest tailBlk.steps
                            (by rw [hTailRes]) j₁ jMid st₁ stMid obsT hTailRef
                        refine ⟨costR + costT, Nat.add_le_add hLeR hLeT,
                          fun slack origin sCur hz hCode hVs hGs hHr hVr hGr hTl hPhys hStart => ?_⟩
                        have hRecCur : recoverSailState p.expectedBank img origin st₀
                            ((costR + costT) + slack) = sCur :=
                          recoverSailState_eq_of_funded p.expectedBank img origin sCur st₀
                            ((costR + costT) + slack) hStart hz hCode hVs hGs hHr hVr hGr hTl hPhys
                        have hCurPc : sCur.pc = pc := by
                          have h1 : sCur.pc = st₀.pc := congrArg MachineSig.Val.pc hStart
                          exact h1.trans hPcEq
                        obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hDec
                        have hFetch : (rv64SailCodeMachine img).fetch sCur = some op := by
                          change rv64SailFetch { sCur with code := .rom img } = some op
                          simp only [rv64SailFetch, hCurPc, ha, ↓reduceIte, hw, hd]
                        have hStartAssoc : sailBankVal p.expectedBank sCur =
                            funded st₀ (costR + (costT + slack)) := by
                          rw [← Nat.add_assoc]
                          exact hStart
                        have hEval₁ : (evalStepRegion r (sailBankVal p.expectedBank sCur)).1 =
                            .next (funded st₁ (costT + slack)) := by
                          rw [hStartAssoc]
                          exact (hStepFn (costT + slack)).1
                        obtain ⟨s₁, hSail₁, hEnc₁, hz₁, hCode₁, hVs₁, hGs₁, hHr₁, hVr₁, hGr₁, hTl₁, hPhys₁⟩ :=
                          instrMemT_step_sound p.expectedBank img sCur op r (funded st₁ (costT + slack))
                            hFetch hReg hEval₁
                        have hVs₁' := hVs₁.trans hVs
                        have hGs₁' := hGs₁.trans hGs
                        have hHr₁' := hHr₁.trans hHr
                        have hVr₁' := hVr₁.trans hVr
                        have hGr₁' := hGr₁.trans hGr
                        have hTl₁' := hTl₁.trans hTl
                        have hPhys₁' : ∀ a : Nat, ¬ (a < 18446744073709551616 ∧ a % 8 = 0) →
                            s₁.mem.phys a = origin.mem.phys a :=
                          fun a hna => (hPhys₁ a hna).trans (hPhys a hna)
                        have hRec₁ : recoverSailState p.expectedBank img origin st₁ (costT + slack) = s₁ :=
                          recoverSailState_eq_of_funded p.expectedBank img origin s₁ st₁ (costT + slack)
                            hEnc₁ hz₁ hCode₁ hVs₁' hGs₁' hHr₁' hVr₁' hGr₁' hTl₁' hPhys₁'
                        have hRun1Fast :
                            runMachineSteps (rv64SailCodeMachine img) 1
                              (⟨origin, st₀, j, (costR + costT) + slack⟩ : Rv64FastState p img).toSail =
                            some (⟨origin, st₁, j₁, costT + slack⟩ : Rv64FastState p img).toSail := by
                          change runMachineSteps (rv64SailCodeMachine img) 1
                            (recoverSailState p.expectedBank img origin st₀ ((costR + costT) + slack)) =
                            some (recoverSailState p.expectedBank img origin st₁ (costT + slack))
                          rw [hRecCur, hRec₁]
                          unfold runMachineSteps
                          rw [hSail₁]
                          rfl
                        let stepHead : Rv64FastStep p c img
                            ⟨origin, st₀, j, (costR + costT) + slack⟩
                            ⟨origin, st₁, j₁, costT + slack⟩ :=
                          .coreRegion op r costR obsR
                            rfl
                            (hPcEq.symm ▸ ha)
                            (hPcEq.symm ▸ hDec)
                            hReg
                            hLeR
                            (Nat.add_assoc costR costT slack)
                            hRegRef
                            hRun1Fast
                        obtain ⟨fTail, hObsTail, hStepsTail, hStoresTail, hScheduleTail, hPcsTail,
                            sMid, hRunTail, hRecMid, hEncMid⟩ :=
                          ihFn slack origin s₁ hz₁ hCode₁ hVs₁' hGs₁' hHr₁' hVr₁' hGr₁' hTl₁' hPhys₁' hEnc₁
                        refine ⟨.cons stepHead fTail, ?_, ?_, ?_, ?_, ?_, sMid, ?_, hRecMid, hEncMid⟩
                        · change Aurora.Prelude.StepObs.append obsR (rv64FastObs fTail) = obs
                          rw [hObsTail]
                          exact hObsEq
                        · dsimp only [Rv64FastTrace.sailSteps, Rv64FastStep.sailSteps, List.length]
                          rw [hStepsTail, Nat.add_comm 1 rest.length]
                        · change coreStoreEvents obsR st₁ ++ fTail.stores =
                            sailRunStores img (rest.length + 1) sCur
                          rw [sailRunStores_succ img rest.length sCur s₁ hSail₁, hStoresTail,
                            instrMemT_stores_agree p c img sCur s₁ op r st₀ st₁ j j₁ st₁.pc obsR _
                              hFetch hReg hStart hRegRef hSail₁]
                        · change (st₀.pc, r) :: fTail.schedule = (pc, r) :: tailBlk.steps
                          rw [hPcEq, hScheduleTail]
                        · change st₀.pc :: fTail.schedule.map Prod.fst = pc :: rest
                          rw [hPcEq, hPcsTail]
                        · change runMachineSteps (rv64SailCodeMachine img) (rest.length + 1) sCur = some sMid
                          unfold runMachineSteps
                          rw [hSail₁]
                          exact hRunTail

/-- **Fast-tier lift of a Core prefix on the representable input class.** A successful Core
`addrProgramRef` execution over a `residualizeRv64Mem`-lowered schedule has a cost `cost` within
the schedule's fixed budget such that, for every `slack`:

1. a reference state encoding `funded st₀ (cost + slack)` exists exactly when `st₀` is
   `Rv64Representable` — every register from `50` on is zero, `x0` is zero, and memory outside
   `p.expectedBank` is zero; and
2. when `st₀` is representable, `rv64StartOfCore p.expectedBank img st₀ (cost + slack)` is such a
   state, and from it the execution lifts into a Core-backed `Rv64FastTrace p c img` whose
   `rv64FastObs` is Core's `obs`, whose `sailSteps` is `pcs.length`, whose stores are the stores of
   those reference steps, and which ends at the recovered reference state. Its executed schedule
   is `steps` and its instruction entry PCs are `pcs`.

`addrProgramRef_to_rv64FastTrace_from` is the same lift from any matching reference start. -/
theorem addrProgramRef_to_rv64FastTrace (p : CapPolicy) (c : CapVal) (img : SailImage)
    (pcs : List Word) (steps : AddrProgram)
    (hRes : residualizeRv64Mem p.expectedBank img pcs = some { steps := steps })
    (j jMid : Word) (st₀ stMid : MachineState) (obs : StepObs)
    (hRef : addrProgramRef p c steps j st₀ = (.ok jMid stMid, obs)) :
    ∃ cost ≤ (steps.map (fun x => fixedBudget x.2)).sum, ∀ slack : Nat,
      ((∃ sCur : Rv64SailState,
          sailBankVal p.expectedBank sCur = funded st₀ (cost + slack)) ↔
        Rv64Representable p.expectedBank st₀) ∧
      (Rv64Representable p.expectedBank st₀ →
        let s₀ := rv64StartOfCore p.expectedBank img st₀ (cost + slack)
        s₀.regs (.gpr 0) = 0#64 ∧
        s₀.code = .rom img ∧
        sailBankVal p.expectedBank s₀ = funded st₀ (cost + slack) ∧
        ∃ (f : Rv64FastTrace p c img ⟨s₀, st₀, j, cost + slack⟩ ⟨s₀, stMid, jMid, slack⟩),
          rv64FastObs f = obs ∧
          f.sailSteps = pcs.length ∧
          f.stores = sailRunStores img pcs.length s₀ ∧
          f.schedule = steps ∧
          f.schedule.map Prod.fst = pcs ∧
          ∃ sMid : Rv64SailState,
            runMachineSteps (rv64SailCodeMachine img) pcs.length s₀ = some sMid ∧
            recoverSailState p.expectedBank img s₀ stMid slack = sMid ∧
            sailBankVal p.expectedBank sMid = funded stMid slack) := by
  obtain ⟨cost, hLe, hFn⟩ :=
    addrProgramRef_to_rv64FastTrace_from p c img pcs steps hRes j jMid st₀ stMid obs hRef
  refine ⟨cost, hLe, fun slack => ⟨⟨?_, ?_⟩, fun hRep => ?_⟩⟩
  · intro hEx
    obtain ⟨sCur, hCur⟩ := hEx
    exact rv64Representable_of_sailBankVal p.expectedBank sCur st₀ (cost + slack) hCur
  · intro hRep
    exact ⟨rv64StartOfCore p.expectedBank img st₀ (cost + slack),
      sailBankVal_rv64StartOfCore p.expectedBank img st₀ (cost + slack) hRep⟩
  · have hStart := sailBankVal_rv64StartOfCore p.expectedBank img st₀ (cost + slack) hRep
    have hz : (rv64StartOfCore p.expectedBank img st₀ (cost + slack)).regs (.gpr 0) = 0#64 :=
      hRep.x0
    let s₀ := rv64StartOfCore p.expectedBank img st₀ (cost + slack)
    obtain ⟨f, hObs, hCount, hStores, hSchedule, hPcs, hMid⟩ :=
      hFn slack s₀ s₀ hz rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) hStart
    exact ⟨hz, rfl, hStart, f, hObs, hCount, hStores, hSchedule, hPcs, hMid⟩

/-- **Dynamic RV64 PC-Miss Continuation Handover (`rv64_dynamic_handover_stitch_sound`):**
Suppose a collapsed fast block `prefixBlock.steps ++ (expectedNext, rNext) :: tailSteps` executes
its valid prefix `prefixPcs` (including aligned 64-bit `ld`/`sd` memory accesses!) in Core via
`handoverAddrProgram` and exits early on an unscheduled branch target `stMid.pc ≠ expectedNext`.
Lifting the Core execution into `rv64FastCat p c img` and instantiating `SkewTower.stitchSkewExact`
under `SkewTower.SilentFlushTest rv64FastObs` between `rv64FastSkewImpl` (`RealizationPoint` with
`cost ≤ remCredit`, `ObservationPoint` with `remCredit = 0`) and `rv64BaseSkewImpl`:
1. executes the explicit `.flushCredit` slack step reuniting `stMid.meter` and unspent `slack` into
   `(fastImpl.observeAt stitched.fastTrip.target).st.meter = stMid.meter + slack` with `remCredit = 0`
   (so `sailBankVal p.expectedBank sMid` equals the unfunded Core `snapshot` of the flushed state!),
2. emits **zero extra memory or transcript events** during flush (`obs.transcriptCount = 0`,
   `stMid.blindNonce = st₀.blindNonce`, `stMid.transcript = st₀.transcript`,
   `rv64FastObs stitched.fastTrip.slack = StepObs.empty`), and
3. given a successful `suffixSteps`-step run of `rv64SailCodeMachine img` from
   `sMid := recoverSailState p.expectedBank img s₀ stMid slack`, joins the executed schedule
   `prefixBlock.steps` at the entry PCs `prefixPcs` to this suffix in a single continuous execution
   `runMachineSteps (rv64SailCodeMachine img) (prefixPcs.length + suffixSteps) s₀ = some sFinal`
   with **zero rollback to instruction 0** and **exact meter accounting**, and
4. loses, duplicates and reorders no store: the ordered stores of the reference run
   (`sailRunStores`, read off the fetched instruction and outcome of each reference step) are the
   stores of the fast prefix (`rv64FastStores fFast`, read off Core's write events and the cells
   they wrote) followed by the stores of the fallback suffix from `sMid`. The prefix stores are
   the stores of the first `prefixPcs.length` reference steps, which end at `sMid`; they have the
   addresses and widths of the write events of `obs`, in order; the flush adds none; and replaying
   the concatenated list on `s₀`'s memory gives `sFinal`'s memory.

The fast entry is `⟨s₀, st₀, j, cost + slack⟩` and the state before the flush is
`⟨s₀, stMid, jMid, slack⟩`. A reference start `s₀` matching `funded st₀ (cost + slack)` exists
exactly when `st₀` is `Rv64Representable` (`addrProgramRef_to_rv64FastTrace`). -/
theorem rv64_dynamic_handover_stitch_sound (p : CapPolicy) (c : CapVal) (img : SailImage)
    (prefixPcs : List Word) (prefixBlock : ResidualBlock word64MachineSig Unit)
    (expectedNext : Word) (rNext : Region) (tailSteps : AddrProgram)
    (j jMid : Word) (st₀ stMid : MachineState) (obs : StepObs)
    (hResPrefix : residualizeRv64Mem p.expectedBank img prefixPcs = some prefixBlock)
    (hPrefixRef : addrProgramRef p c prefixBlock.steps j st₀ = (.ok jMid stMid, obs))
    (hMiss : stMid.pc ≠ expectedNext) :
    evalSem (inputs c st₀.pc j) erased st₀
      (handoverAddrProgram p (prefixBlock.steps ++ (expectedNext, rNext) :: tailSteps)) =
        (.ok (false, stMid.pc, jMid) stMid, obs) ∧
    obs.transcriptCount = 0 ∧
    stMid.blindNonce = st₀.blindNonce ∧
    stMid.transcript = st₀.transcript ∧
    obs.memAccesses.all (eventAllowed p c) = true ∧
    ∃ cost ≤ (prefixBlock.steps.map (fun x => fixedBudget x.2)).sum,
      ∀ slack (s₀ sFinal : Rv64SailState) (suffixSteps : Nat),
        s₀.regs (.gpr 0) = 0#64 →
        s₀.code = .rom img →
        sailBankVal p.expectedBank s₀ = funded st₀ (cost + slack) →
        let sMid := recoverSailState p.expectedBank img s₀ stMid slack
        runMachineSteps (rv64SailCodeMachine img) suffixSteps sMid = some sFinal →
        let fastImpl := rv64FastSkewImpl p c img [st₀.pc] cost
        let baseImpl := rv64BaseSkewImpl img
        ∃ (rFast : fastImpl.RealizationPoint)
          (zFast : (rv64FastCat p c img).State)
          (fFast : (rv64FastCat p c img).Hom (fastImpl.rConcreteState rFast) zFast)
          (stitched : SkewTower.DirectStitchedRun fastImpl baseImpl
            (SkewTower.SilentFlushTest rv64FastObs)
            (SkewTower.noSlack (sailExecCat img)) rFast fFast),
          fastImpl.rAbstractState rFast = s₀ ∧
          zFast.remCredit = slack ∧
          (fastImpl.observeAt stitched.fastTrip.target).remCredit = 0 ∧
          (fastImpl.observeAt stitched.fastTrip.target).st.meter = stMid.meter + slack ∧
          sailBankVal p.expectedBank sMid =
            snapshot (fastImpl.observeAt stitched.fastTrip.target).st
              (fastImpl.observeAt stitched.fastTrip.target).st.pc ∧
          stitched.baseStart = sMid ∧
          sailBankVal p.expectedBank sMid = funded stMid slack ∧
          rv64FastObs fFast = obs ∧
          rv64FastObs stitched.fastTrip.slack = Aurora.Prelude.StepObs.empty ∧
          rv64FastObs (fastImpl.bridge.concreteHom stitched.fastTrip.bridgeRun) = obs ∧
          baseImpl.oAbstractState stitched.baseTrip.target = sFinal ∧
          stitched.totalAbstract.1 = prefixPcs.length + suffixSteps ∧
          runMachineSteps (rv64SailCodeMachine img) (prefixPcs.length + suffixSteps) s₀ =
            some sFinal ∧
          fastImpl.rConcreteState rFast = (⟨s₀, st₀, j, cost + slack⟩ : Rv64FastState p img) ∧
          zFast = (⟨s₀, stMid, jMid, slack⟩ : Rv64FastState p img) ∧
          sailRunStores img (prefixPcs.length + suffixSteps) s₀ =
            rv64FastStores fFast ++ sailRunStores img suffixSteps sMid ∧
          (rv64FastStores fFast).map (fun e => (e.paddr, e.bytes)) =
            (coreWrites obs).map (fun e => (e.addr.toNat, e.byteCount)) ∧
          rv64FastStores (fastImpl.bridge.concreteHom stitched.fastTrip.bridgeRun) =
            rv64FastStores fFast ∧
          sFinal.mem = { s₀.mem with phys := (replaySailStores
            (rv64FastStores fFast ++ sailRunStores img suffixSteps sMid) s₀.mem.phys) } ∧
          runMachineSteps (rv64SailCodeMachine img) prefixPcs.length s₀ = some sMid ∧
          rv64FastStores fFast = sailRunStores img prefixPcs.length s₀ ∧
          Rv64FastTrace.schedule fFast = prefixBlock.steps ∧
          (Rv64FastTrace.schedule fFast).map Prod.fst = prefixPcs := by
  have hHandover := handoverAddrProgram_prefix_miss p c prefixBlock.steps tailSteps
    expectedNext rNext j jMid st₀ stMid obs hPrefixRef hMiss
  have hPreSafe := addrProgramRef_safe p c prefixBlock.steps j st₀
  rw [hPrefixRef] at hPreSafe
  obtain ⟨cost, hLe, hTraceFn⟩ :=
    addrProgramRef_to_rv64FastTrace_from p c img prefixPcs prefixBlock.steps hResPrefix
      j jMid st₀ stMid obs hPrefixRef
  refine ⟨hHandover, hPreSafe.count, hPreSafe.nonce, hPreSafe.tape, hPreSafe.allowed,
    cost, hLe, fun slack s₀ sFinal suffixSteps hz₀ hCode₀ hStart hBaseSteps => ?_⟩
  obtain ⟨fFast, hObsFast, hStepsFast, hStoresFast, hSchedule, hPcs,
      sMidTrue, hRunPre, hRecMid, hEncMid⟩ :=
    hTraceFn slack s₀ s₀ hz₀ hCode₀ rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) hStart
  have hRecStart : recoverSailState p.expectedBank img s₀ st₀ (cost + slack) = s₀ :=
    recoverSailState_eq_of_funded p.expectedBank img s₀ s₀ st₀ (cost + slack)
      hStart hz₀ hCode₀ rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
  let fastImpl := rv64FastSkewImpl p c img [st₀.pc] cost
  let baseImpl := rv64BaseSkewImpl img
  let x₀ : Rv64FastState p img := ⟨s₀, st₀, j, cost + slack⟩
  let xMid : Rv64FastState p img := ⟨s₀, stMid, jMid, slack⟩
  let rFast : fastImpl.RealizationPoint :=
    ⟨x₀, ⟨.head _⟩, ⟨Nat.le_add_right cost slack⟩⟩
  have hx₀Eq : x₀.toSail = s₀ := hRecStart
  let runSuffixFn (rB : Rv64SailState) : Σ (z : Rv64SailState), (sailExecCat img).Hom rB z :=
    match hRunB : runMachineSteps (rv64SailCodeMachine img) suffixSteps rB with
    | some z => ⟨z, ⟨suffixSteps, ⟨hRunB⟩⟩⟩
    | none => ⟨rB, ⟨0, ⟨rfl⟩⟩⟩
  have hSuffixEq :
      runSuffixFn (recoverSailState p.expectedBank img s₀ stMid slack) =
        ⟨sFinal, ⟨suffixSteps, ⟨hBaseSteps⟩⟩⟩ := by
    dsimp only [runSuffixFn]
    split
    · rename_i z hEqSome
      have hSame : some z = some sFinal := hEqSome.symm.trans hBaseSteps
      injection hSame with hzEq
      subst hzEq
      rfl
    · rename_i hEqNone
      rw [hBaseSteps] at hEqNone
      cases hEqNone
  let stitched := SkewTower.stitchSkewExact fastImpl baseImpl rFast fFast
    (rv64FastObservability p c img [st₀.pc] cost rFast)
    (fun o => ⟨o.state.toSail, ⟨rfl⟩⟩)
    runSuffixFn
    (rv64BaseObservability img)
  have hBaseStart : stitched.baseStart = recoverSailState p.expectedBank img s₀ stMid slack :=
    Rv64FastState.flush_toSail p img xMid
  have hSilent := SkewTower.stitchSkewExact_silent_prefix
    fastImpl baseImpl rv64FastObs rv64FastObs_comp rFast fFast stitched
  have hBaseTarget : baseImpl.oAbstractState stitched.baseTrip.target = sFinal := by
    change (runSuffixFn stitched.baseStart).1 = sFinal
    rw [hBaseStart, hSuffixEq]
  have hFastBridgeSteps :
      (Rv64FastTrace.append fFast (rv64FlushCreditTrace p c img xMid)).sailSteps =
        prefixPcs.length := by
    rw [Rv64FastTrace.sailSteps_append, hStepsFast]
    rfl
  have hTotalSteps : stitched.totalAbstract.1 = prefixPcs.length + suffixSteps := by
    change (Rv64FastTrace.append fFast (rv64FlushCreditTrace p c img xMid)).sailSteps +
      (runSuffixFn stitched.baseStart).2.1 =
      prefixPcs.length + suffixSteps
    rw [hFastBridgeSteps, hBaseStart, hSuffixEq]
  have hTotalRun : runMachineSteps (rv64SailCodeMachine img)
      (prefixPcs.length + suffixSteps) s₀ = some sFinal := by
    have hFromStitched := stitched.totalAbstract.2.down
    rw [hTotalSteps] at hFromStitched
    have hStartEq : fastImpl.rAbstractState rFast = s₀ := hx₀Eq
    have hEndEq : baseImpl.oAbstractState stitched.baseTrip.target = sFinal := hBaseTarget
    rw [hStartEq, hEndEq] at hFromStitched
    exact hFromStitched
  have hEncMid' : sailBankVal p.expectedBank (recoverSailState p.expectedBank img s₀ stMid slack) =
      funded stMid slack := by
    rw [hRecMid]
    exact hEncMid
  have hStoresTotal : sailRunStores img (prefixPcs.length + suffixSteps) s₀ =
      rv64FastStores fFast ++
        sailRunStores img suffixSteps (recoverSailState p.expectedBank img s₀ stMid slack) := by
    rw [hRecMid, sailRunStores_add img prefixPcs.length suffixSteps s₀ sMidTrue hRunPre]
    exact congrArg (· ++ sailRunStores img suffixSteps sMidTrue) hStoresFast.symm
  have hSpans : (rv64FastStores fFast).map (fun e => (e.paddr, e.bytes)) =
      (coreWrites obs).map (fun e => (e.addr.toNat, e.byteCount)) := by
    rw [← hObsFast]
    exact Rv64FastTrace.stores_spans fFast
  have hFlushStores :
      rv64FastStores (fastImpl.bridge.concreteHom stitched.fastTrip.bridgeRun) =
        rv64FastStores fFast := by
    change (Rv64FastTrace.append fFast (rv64FlushCreditTrace p c img xMid)).stores = fFast.stores
    rw [Rv64FastTrace.stores_append]
    exact List.append_nil _
  have hReplay : sFinal.mem = { s₀.mem with phys := (replaySailStores
      (rv64FastStores fFast ++
        sailRunStores img suffixSteps (recoverSailState p.expectedBank img s₀ stMid slack))
      s₀.mem.phys) } := by
    rw [← hStoresTotal]
    exact sailRunStores_replay img (prefixPcs.length + suffixSteps) s₀ sFinal hTotalRun
  have hRunPreMid : runMachineSteps (rv64SailCodeMachine img) prefixPcs.length s₀ =
      some (recoverSailState p.expectedBank img s₀ stMid slack) := by
    rw [hRecMid]
    exact hRunPre
  refine ⟨rFast, xMid, fFast, stitched, hx₀Eq, rfl, rfl, rfl, hEncMid', hBaseStart, hEncMid',
    hObsFast, hSilent.1, hSilent.2.trans hObsFast, hBaseTarget, hTotalSteps, hTotalRun,
    rfl, rfl, hStoresTotal, hSpans, hFlushStores, hReplay, hRunPreMid, hStoresFast,
    hSchedule, hPcs⟩

/-! ## Closed End-to-End Witness: Authorized `sd` Store + Unscheduled Branch Handover -/

/-- Concrete RV64 binary exercising aligned 64-bit `sd` store + dynamic PC-miss handover:
- `0x1000`: `addi x5, x0, 0x55` (`x5 := 0x55`)
- `0x1004`: `sd x5, 16(x0)` (stores `0x55` to physical doubleword address `16` in bank `7`)
- `0x1008`: `bne x5, x0, +16` (jumps to unscheduled `0x1018`, missing scheduled slot 4 `0x100c`)
- `0x100c`: `addi x10, x0, 0` (scheduled fallthrough slot 4, skipped on PC miss!)
- `0x1018`: `lbu x6, 16(x0)` (uncompiled byte load reading `0x55` written by instruction 2!)
- `0x101c`: `addiw x10, x6, 1` (uncompiled 32-bit `addiw` computing `x10 := 0x56`!) -/
@[expose] def handoverGuest : SailImage := fun pc =>
  if pc == 0x1000 then some (encodeRv64Word (.itype .addi ⟨5, by decide⟩ ⟨0, by decide⟩ 0x55#12))
  else if pc == 0x1004 then some (encodeRv64Word (.store .sd ⟨0, by decide⟩ ⟨5, by decide⟩ 16#12))
  else if pc == 0x1008 then some (encodeRv64Word (.branch .bne ⟨5, by decide⟩ ⟨0, by decide⟩ 16#13))
  else if pc == 0x100c then some (encodeRv64Word (.itype .addi ⟨10, by decide⟩ ⟨0, by decide⟩ 0#12))
  else if pc == 0x1018 then some (encodeRv64Word (.load .lbu ⟨6, by decide⟩ ⟨0, by decide⟩ 16#12))
  else if pc == 0x101c then some (encodeRv64Word (.addiw ⟨10, by decide⟩ ⟨6, by decide⟩ 1#12))
  else none

@[expose] def handoverInitialSail : Rv64SailState where
  pc := 0x1000
  regs := fun r => if r == .priv then 3#64 else 0#64
  mem := { phys := fun _ => 0 }
  code := .rom handoverGuest
  meter := 9

@[expose] def handoverInitialCore : MachineState :=
  { sampleState with
    pc := 0x1000
    regs := (sailBankVal 7 handoverInitialSail).regs
    mem := (sailBankVal 7 handoverInitialSail).mem
    meter := 2 }

/-- The Core entry state of the handover witness is representable: with seven units of forward
credit it is the image of `handoverInitialSail`. -/
theorem handoverInitialCore_representable : Rv64Representable 7 handoverInitialCore :=
  rv64Representable_of_sailBankVal 7 handoverInitialSail handoverInitialCore 7 rfl

set_option maxRecDepth 4096 in
/-- Closed end-to-end verification of `rv64_dynamic_handover_stitch_sound`:
executes `addi` + authorized aligned `sd` + `bne` inside the collapsed Core fast block
`handoverAddrProgram` (missing scheduled slot `0x100c` on jump to `0x1018`), executes the explicit
non-identity `.flushCredit` slack step reuniting `stMid.meter = 1` and `zFast.remCredit = 4` into
`(fastImpl.observeAt stitched.fastTrip.target).st.meter = 5` with `remCredit = 0` and
`rv64FastObs stitched.fastTrip.slack = StepObs.empty`, hands over via `SkewTower.stitchSkewExact`
to `rv64SailCodeMachine handoverGuest` to execute `lbu` + `addiw`, and reaches `0x1020` with
`x10 = 0x56`, `mem.phys 16 = 0x55`, and remaining meter `2` in `3 + 2 = 5` continuous RV64 steps
with zero rollback.

The stitched trace is the exhibited one: its abstract start is `handoverInitialSail`, its fast
entry is `⟨handoverInitialSail, handoverInitialCore, 0, cost + 4⟩`, and its state before the flush
is `⟨handoverInitialSail, stMid, jMid, 4⟩`. The five reference steps perform exactly the stores of
the fast prefix, a single 8-byte store of `0x55` at physical address `16`; the fallback suffix
stores nothing. -/
theorem rv64_store_and_unscheduled_branch_handover_witness :
    ∃ (fullBlock prefixBlock : ResidualBlock word64MachineSig Unit)
      (jMid : Word) (stMid : MachineState) (obs : StepObs) (sFinal : Rv64SailState)
      (cost : Nat),
      let fastImpl := rv64FastSkewImpl samplePolicy sampleCap handoverGuest [0x1000#64] cost
      let baseImpl := rv64BaseSkewImpl handoverGuest
      residualizeRv64Mem 7 handoverGuest [0x1000, 0x1004, 0x1008, 0x100c] = some fullBlock ∧
      residualizeRv64Mem 7 handoverGuest [0x1000, 0x1004, 0x1008] = some prefixBlock ∧
      addrProgramRef samplePolicy sampleCap prefixBlock.steps 0 handoverInitialCore =
        (.ok jMid stMid, obs) ∧
      cost = 3 ∧
      sailBankVal 7 handoverInitialSail = funded handoverInitialCore (cost + 4) ∧
      evalSem (inputs sampleCap handoverInitialCore.pc 0) erased handoverInitialCore
        (handoverAddrProgram samplePolicy fullBlock.steps) =
          (.ok (false, 0x1018#64, jMid) stMid, obs) ∧
      obs.memAccesses = [⟨7, 16#64, 8, true⟩] ∧
      obs.transcriptCount = 0 ∧
      stMid.blindNonce = handoverInitialCore.blindNonce ∧
      stMid.transcript = handoverInitialCore.transcript ∧
      stMid.mem 7 16#64 = 0x55#64 ∧
      stMid.meter = 1 ∧
      let sMid := recoverSailState 7 handoverGuest handoverInitialSail stMid 4
      sMid.pc = 0x1018#64 ∧
      sMid.mem.phys 16 = 0x55 ∧
      sMid.meter = 5 ∧
      (∃ (rFast : fastImpl.RealizationPoint)
         (zFast : (rv64FastCat samplePolicy sampleCap handoverGuest).State)
         (fFast : (rv64FastCat samplePolicy sampleCap handoverGuest).Hom
           (fastImpl.rConcreteState rFast) zFast)
         (stitched : SkewTower.DirectStitchedRun fastImpl baseImpl
           (SkewTower.SilentFlushTest rv64FastObs)
           (SkewTower.noSlack (sailExecCat handoverGuest)) rFast fFast),
         fastImpl.rAbstractState rFast = handoverInitialSail ∧
         fastImpl.rConcreteState rFast =
           (⟨handoverInitialSail, handoverInitialCore, 0, cost + 4⟩ :
             Rv64FastState samplePolicy handoverGuest) ∧
         zFast = (⟨handoverInitialSail, stMid, jMid, 4⟩ :
           Rv64FastState samplePolicy handoverGuest) ∧
         sailRunStores handoverGuest 5 handoverInitialSail = rv64FastStores fFast ∧
         rv64FastStores fFast = [⟨16, 8, 0x55#64⟩] ∧
         zFast.remCredit = 4 ∧
         (fastImpl.observeAt stitched.fastTrip.target).remCredit = 0 ∧
         (fastImpl.observeAt stitched.fastTrip.target).st.meter = 5 ∧
         zFast ≠ fastImpl.observeAt stitched.fastTrip.target ∧
         rv64FastObs fFast = obs ∧
         rv64FastObs stitched.fastTrip.slack = Aurora.Prelude.StepObs.empty ∧
         rv64FastObs (fastImpl.bridge.concreteHom stitched.fastTrip.bridgeRun) = obs ∧
         stitched.baseStart = sMid ∧
         baseImpl.oAbstractState stitched.baseTrip.target = sFinal ∧
         stitched.totalAbstract.1 = 5 ∧
         Rv64FastTrace.schedule fFast = prefixBlock.steps ∧
         (Rv64FastTrace.schedule fFast).map Prod.fst = [0x1000, 0x1004, 0x1008]) ∧
      sailRunStores handoverGuest 2 sMid = [] ∧
      runMachineSteps (rv64SailCodeMachine handoverGuest) 2 sMid = some sFinal ∧
      runMachineSteps (rv64SailCodeMachine handoverGuest) 5 handoverInitialSail = some sFinal ∧
      sFinal.pc = 0x1020#64 ∧
      sFinal.regs (.gpr ⟨10, by decide⟩) = 0x56#64 ∧
      sFinal.mem.phys 16 = 0x55 ∧
      sFinal.meter = 2 := by
  let r0 : Region :=
    (instrMemT 7 (.itype .addi ⟨5, by decide⟩ ⟨0, by decide⟩ 0x55#12)).get (by decide)
  let r1 : Region :=
    (instrMemT 7 (.store .sd ⟨0, by decide⟩ ⟨5, by decide⟩ 16#12)).get (by decide)
  let r2 : Region :=
    (instrMemT 7 (.branch .bne ⟨5, by decide⟩ ⟨0, by decide⟩ 16#13)).get (by decide)
  let r3 : Region :=
    (instrMemT 7 (.itype .addi ⟨10, by decide⟩ ⟨0, by decide⟩ 0#12)).get (by decide)
  let prefixSteps : AddrProgram := [(0x1000, r0), (0x1004, r1), (0x1008, r2)]
  let fullSteps : AddrProgram := prefixSteps ++ [(0x100c, r3)]
  have hResPre : residualizeRv64Mem 7 handoverGuest [0x1000, 0x1004, 0x1008] =
      some ⟨prefixSteps⟩ := rfl
  have hResFull : residualizeRv64Mem 7 handoverGuest [0x1000, 0x1004, 0x1008, 0x100c] =
      some ⟨fullSteps⟩ := rfl
  let resPre := addrProgramRef samplePolicy sampleCap prefixSteps 0 handoverInitialCore
  let stMid : MachineState := postState resPre.1
  let jMid : Word := match resPre.1 with | .ok v _ => v | .trapped _ _ => 0
  have hRes1 : resPre.1 = .ok jMid stMid := rfl
  have hPcMid : stMid.pc = 0x1018#64 := rfl
  have hMemMid : stMid.mem 7 16#64 = 0x55#64 := rfl
  have hMeterMid : stMid.meter = 1 := rfl
  have hObsMid : resPre.2.memAccesses = [⟨7, 16#64, 8, true⟩] := rfl
  have hPreEq : addrProgramRef samplePolicy sampleCap prefixSteps 0 handoverInitialCore =
      (.ok jMid stMid, resPre.2) := Prod.ext hRes1 rfl
  have hMiss : stMid.pc ≠ 0x100c#64 := by rw [hPcMid]; decide
  let sMid := recoverSailState 7 handoverGuest handoverInitialSail stMid 4
  have hsMidPc : sMid.pc = 0x1018#64 := rfl
  have hsMidMem : sMid.mem.phys 16 = 0x55 := rfl
  have hsMidMeter : sMid.meter = 5 := rfl
  have hTailRun : ∃ sFinal : Rv64SailState,
      runMachineSteps (rv64SailCodeMachine handoverGuest) 2 sMid = some sFinal ∧
      sFinal.pc = 0x1020#64 ∧
      sFinal.regs (.gpr ⟨10, by decide⟩) = 0x56#64 ∧
      sFinal.mem.phys 16 = 0x55 ∧
      sFinal.meter = 2 ∧
      sailRunStores handoverGuest 2 sMid = [] := by
    have hFetch18 : (rv64SailCodeMachine handoverGuest).fetch sMid =
        some (.load .lbu ⟨6, by decide⟩ ⟨0, by decide⟩ 16#12) := by
      change rv64SailFetch { sMid with code := .rom handoverGuest } = _
      have hAl : aligned4 sMid.pc = true := by rw [hsMidPc]; decide
      have hLookup : handoverGuest sMid.pc =
          some (encodeRv64Word (.load .lbu ⟨6, by decide⟩ ⟨0, by decide⟩ 16#12)) := by
        rw [hsMidPc]; rfl
      simp only [rv64SailFetch, hAl, ↓reduceIte, hLookup]
      exact decodeRv64Word_encodeRv64Word _ trivial
    have hsMidPriv : sMid.regs .priv = 3#64 := rfl
    have hStep18 : ∃ s1 : Rv64SailState,
        (rv64SailCodeMachine handoverGuest).step sMid = .next s1 ∧
        s1.pc = 0x101c#64 ∧
        s1.regs (.gpr ⟨6, by decide⟩) = 0x55#64 ∧
        s1.regs .priv = 3#64 ∧
        s1.mem.phys 16 = 0x55 ∧
        s1.meter = 3 := by
      have hRef : (rv64SailCodeMachine handoverGuest).step sMid =
          rv64SailRefExec { sMid with code := .rom handoverGuest }
            (.load .lbu ⟨6, by decide⟩ ⟨0, by decide⟩ 16#12) := by
        change rv64SailRefStep { sMid with code := .rom handoverGuest } = _
        unfold rv64SailRefStep
        change rv64SailFetch { sMid with code := .rom handoverGuest } = _ at hFetch18
        rw [hFetch18]
      rw [hRef]
      dsimp only [rv64SailRefExec, Rv64LOp.bytes]
      have hMode : accessMode (normRegs sMid.regs) = .physical := by
        unfold accessMode
        have hNP : normRegs sMid.regs .priv = sMid.regs .priv := rfl
        simp only [hNP, hsMidPriv, beq_self_eq_true, ↓reduceIte]
      have hVa : (readGpr (normRegs sMid.regs) ⟨0, by decide⟩ + (16#12 : BitVec 12).signExtend 64).toNat = 16 := rfl
      rw [hMode, hVa]
      have hTr : rv64SailTranslate sMid.mem .physical 16 1 =
          some (16, ⟨16 - 16 % 4096, true, true, true⟩) := rfl
      rw [hTr]
      dsimp only
      have hM2 : decide (2 ≤ sMid.meter) = true := by rw [hsMidMeter]; decide
      simp only [↓reduceIte, hM2]
      have hLoadByte : loadSubwordPhys .lbu sMid.mem.phys 16 = 0x55#64 := by
        dsimp only [loadSubwordPhys, Rv64LOp.bytes, readPhysBytes]
        have hB : physBase 16 = 16 := rfl
        rw [hB, hsMidMem]
        decide
      rw [hLoadByte]
      refine ⟨_, rfl, ?_, rfl, hsMidPriv, hsMidMem, ?_⟩
      · rw [hsMidPc]; rfl
      · rw [hsMidMeter]
    obtain ⟨s1, hs1Step, hs1Pc, hs1R6, hs1Priv, hs1Mem, hs1Meter⟩ := hStep18
    have hFetch1c : (rv64SailCodeMachine handoverGuest).fetch s1 =
        some (.addiw ⟨10, by decide⟩ ⟨6, by decide⟩ 1#12) := by
      change rv64SailFetch { s1 with code := .rom handoverGuest } = _
      have hAl : aligned4 s1.pc = true := by rw [hs1Pc]; decide
      have hLookup : handoverGuest s1.pc =
          some (encodeRv64Word (.addiw ⟨10, by decide⟩ ⟨6, by decide⟩ 1#12)) := by
        rw [hs1Pc]; rfl
      simp only [rv64SailFetch, hAl, ↓reduceIte, hLookup]
      exact decodeRv64Word_encodeRv64Word _ trivial
    have hStep1c : ∃ s2 : Rv64SailState,
        (rv64SailCodeMachine handoverGuest).step s1 = .next s2 ∧
        s2.pc = 0x1020#64 ∧
        s2.regs (.gpr ⟨10, by decide⟩) = 0x56#64 ∧
        s2.mem.phys 16 = 0x55 ∧
        s2.meter = 2 := by
      have hRef : (rv64SailCodeMachine handoverGuest).step s1 =
          rv64SailRefExec { s1 with code := .rom handoverGuest }
            (.addiw ⟨10, by decide⟩ ⟨6, by decide⟩ 1#12) := by
        change rv64SailRefStep { s1 with code := .rom handoverGuest } = _
        unfold rv64SailRefStep
        change rv64SailFetch { s1 with code := .rom handoverGuest } = _ at hFetch1c
        rw [hFetch1c]
      rw [hRef]
      dsimp only [rv64SailRefExec]
      have hM1 : decide (1 ≤ s1.meter) = true := by rw [hs1Meter]; decide
      simp only [hM1, ↓reduceIte]
      have hR6 : readGpr (normRegs s1.regs) ⟨6, by decide⟩ = 0x55#64 := hs1R6
      rw [hR6]
      refine ⟨_, rfl, ?_, rfl, hs1Mem, ?_⟩
      · rw [hs1Pc]; rfl
      · rw [hs1Meter]
    obtain ⟨s2, hs2Step, hs2Pc, hs2R10, hs2Mem, hs2Meter⟩ := hStep1c
    refine ⟨s2, ?_, hs2Pc, hs2R10, hs2Mem, hs2Meter, ?_⟩
    · unfold runMachineSteps
      rw [hs1Step]
      dsimp only
      unfold runMachineSteps
      rw [hs2Step]
      rfl
    · refine (sailRunStores_succ handoverGuest 1 sMid s1 hs1Step).trans ?_
      rw [sailStepStores_of_not_store handoverGuest sMid _ hFetch18
        (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)]
      show sailRunStores handoverGuest (0 + 1) s1 = []
      rw [sailRunStores_succ handoverGuest 0 s1 s2 hs2Step,
        sailStepStores_of_not_store handoverGuest s1 _ hFetch1c
          (fun _ _ _ _ h => Rv64SailInstr.noConfusion h)] <;> rfl
  obtain ⟨sFinal, hRun2, hfPc, hfR10, hfMem, hfMeter, hTailStores⟩ := hTailRun
  obtain ⟨hHandEval, hTrZero, hNonceEq, hTapeEq, _, cost, hCostLe, hStitchFn⟩ :=
    rv64_dynamic_handover_stitch_sound samplePolicy sampleCap handoverGuest
      [0x1000, 0x1004, 0x1008] ⟨prefixSteps⟩ 0x100c#64 r3 []
      0 jMid handoverInitialCore stMid resPre.2
      hResPre hPreEq hMiss
  have hBudget3 : (prefixSteps.map (fun x => fixedBudget x.2)).sum = 3 := rfl
  rw [hBudget3] at hCostLe
  let slack : Nat := 7 - cost
  have hStartEq : sailBankVal 7 handoverInitialSail =
      funded handoverInitialCore (cost + slack) := by
    dsimp only [funded, handoverInitialCore, handoverInitialSail, sailBankVal, wordBankVal, rv64SailEnc]
    have hSum : 2 + (cost + slack) = 9 := by omega
    rw [hSum]
  let sMidSlack := recoverSailState 7 handoverGuest handoverInitialSail stMid slack
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRunPre0, _⟩ :=
    hStitchFn slack handoverInitialSail sMidSlack 0 rfl rfl hStartEq rfl
  have hEvMeter :
      (evalResidualSteps prefixSteps (sailBankVal 7 handoverInitialSail)).map
        (fun p => p.1.meter) = some 5 := rfl
  cases hEvC : evalResidualSteps prefixSteps (sailBankVal 7 handoverInitialSail) with
  | none =>
    rw [hEvC] at hEvMeter
    cases hEvMeter
  | some pairC =>
    obtain ⟨vMidC, trConcrete⟩ := pairC
    rw [hEvC] at hEvMeter
    dsimp only [Option.map] at hEvMeter
    injection hEvMeter with hvMeter5
    obtain ⟨sMidC, hRun3C, hEncC, _⟩ :=
      evalResidualSteps_rv64Mem_sound 7 handoverGuest [0x1000, 0x1004, 0x1008] prefixSteps
        hResPre handoverInitialSail vMidC trConcrete rfl rfl hEvC
    have hsMidEqC : some sMidSlack = some sMidC := hRunPre0.symm.trans hRun3C
    injection hsMidEqC with hsMidEq
    have hMeterEqC : sMidSlack.meter = 5 := by
      have hm1 : sMidSlack.meter = sMidC.meter := congrArg Rv64SailState.meter hsMidEq
      have hm2 : sMidC.meter = vMidC.meter := congrArg MachineSig.Val.meter hEncC
      exact (hm1.trans hm2).trans hvMeter5
    have hSlackEq4 : slack = 4 := by
      dsimp only [sMidSlack, recoverSailState] at hMeterEqC
      rw [hMeterMid] at hMeterEqC
      omega
    have hCost3 : cost = 3 := by omega
    have hStart4 : sailBankVal 7 handoverInitialSail = funded handoverInitialCore (cost + 4) := by
      rw [hSlackEq4] at hStartEq
      exact hStartEq
    have hRun2Slack : runMachineSteps (rv64SailCodeMachine handoverGuest) 2 sMidSlack = some sFinal := by
      dsimp only [sMidSlack]
      rw [hSlackEq4]
      exact hRun2
    obtain ⟨rFast, zFast, fFast, stitched, hAbs0, hzRem, hoRem, hoMeter, _, hBaseStart, _,
        hObsF, hObsSlack, hObsBridge, hBaseTgt, hTotSteps, hRunTotal,
        hEntry, hzEq, hStoresTot, hSpans, _, hReplayW, _, _, hSchedule, hPcs⟩ :=
      hStitchFn slack handoverInitialSail sFinal 2 rfl rfl hStartEq hRun2Slack
    have hEntry4 :
        (rv64FastSkewImpl samplePolicy sampleCap handoverGuest [0x1000#64] cost).rConcreteState
            rFast =
          (⟨handoverInitialSail, handoverInitialCore, 0, cost + 4⟩ :
            Rv64FastState samplePolicy handoverGuest) :=
      hEntry.trans (congrArg (fun k => (⟨handoverInitialSail, handoverInitialCore, 0, cost + k⟩ :
        Rv64FastState samplePolicy handoverGuest)) hSlackEq4)
    have hzEq4 : zFast = (⟨handoverInitialSail, stMid, jMid, 4⟩ :
        Rv64FastState samplePolicy handoverGuest) :=
      hzEq.trans (congrArg (fun k => (⟨handoverInitialSail, stMid, jMid, k⟩ :
        Rv64FastState samplePolicy handoverGuest)) hSlackEq4)
    have hNoSuffixStores : sailRunStores handoverGuest 2 sMidSlack = [] := by
      dsimp only [sMidSlack]
      rw [hSlackEq4]
      exact hTailStores
    have hStores5 : sailRunStores handoverGuest 5 handoverInitialSail = rv64FastStores fFast :=
      (hStoresTot.trans (congrArg (rv64FastStores fFast ++ ·) hNoSuffixStores)).trans
        (List.append_nil _)
    have hWrites16 : (coreWrites resPre.2).map (fun e => (e.addr.toNat, e.byteCount)) =
        [(16, 8)] := by
      unfold coreWrites
      rw [hObsMid] <;> rfl
    have hSpans16 : (rv64FastStores fFast).map (fun e => (e.paddr, e.bytes)) = [(16, 8)] :=
      hSpans.trans hWrites16
    have hPhys16 : sFinal.mem.phys 16 =
        replaySailStores (rv64FastStores fFast ++ sailRunStores handoverGuest 2 sMidSlack)
          handoverInitialSail.mem.phys 16 :=
      congrArg (fun m : Rv64SailMem => m.phys 16) hReplayW
    rw [hNoSuffixStores, List.append_nil, hfMem] at hPhys16
    have hFastClosed : rv64FastStores fFast = [⟨16, 8, 0x55#64⟩] := by
      cases hL : rv64FastStores fFast with
      | nil =>
        rw [hL] at hSpans16
        cases hSpans16
      | cons e tl =>
        rw [hL] at hSpans16 hPhys16
        cases tl with
        | cons e2 tl2 =>
          simp only [List.map_cons] at hSpans16
          injection hSpans16 with _ hTl
          cases hTl
        | nil =>
          simp only [List.map_cons, List.map_nil] at hSpans16
          injection hSpans16 with hHead _
          injection hHead with hpa hn
          have hW : replaySailStores [e] handoverInitialSail.mem.phys =
              storeSubwordPhys .sd handoverInitialSail.mem.phys 16 e.value := by
            show writePhysBytes handoverInitialSail.mem.phys e.paddr e.value e.bytes =
              writePhysBytes handoverInitialSail.mem.phys 16 e.value 8
            rw [hpa, hn]
          rw [hW, aligned8_storeSubwordPhys_sd handoverInitialSail.mem.phys 16
            (by decide) (by decide) e.value] at hPhys16
          have hSelf : Aul4.writeMem handoverInitialSail.mem.phys 16
              (UInt64.ofBitVec e.value) 16 = UInt64.ofBitVec e.value := by
            show (if (16 : Nat) = 16 then _ else _) = _
            exact ite_eq_left rfl
          rw [hSelf] at hPhys16
          have hVal : e.value = 0x55#64 := by
            have h3 := congrArg UInt64.toBitVec hPhys16
            rw [UInt64.toBitVec_ofBitVec] at h3
            exact h3.symm
          cases e with
          | mk pa n v =>
            have e1 : pa = 16 := hpa
            have e2 : n = 8 := hn
            have e3 : v = 0x55#64 := hVal
            subst e1; subst e2; subst e3
            rfl
    have hzRem4 : zFast.remCredit = 4 := hzRem.trans hSlackEq4
    have hoRem' : stitched.fastTrip.target.state.remCredit = 0 := hoRem
    have hoMeter' : stitched.fastTrip.target.state.st.meter = stMid.meter + slack := hoMeter
    have hoMeter5 :
        ((rv64FastSkewImpl samplePolicy sampleCap handoverGuest [0x1000#64] cost).observeAt
          stitched.fastTrip.target).st.meter = 5 :=
      hoMeter'.trans (by rw [hMeterMid, hSlackEq4])
    have hNonId :
        zFast ≠ (rv64FastSkewImpl samplePolicy sampleCap handoverGuest [0x1000#64] cost).observeAt
          stitched.fastTrip.target := by
      intro hEq
      have hRemSame : zFast.remCredit = stitched.fastTrip.target.state.remCredit :=
        congrArg Rv64FastState.remCredit hEq
      exact absurd (hzRem4.symm.trans (hRemSame.trans hoRem')) (by decide)
    have hBaseStart4 : stitched.baseStart = sMid := by
      dsimp only [sMidSlack, sMid] at hBaseStart ⊢
      rw [hSlackEq4] at hBaseStart
      exact hBaseStart
    have hHandEvalFull : evalSem (inputs sampleCap handoverInitialCore.pc 0) erased handoverInitialCore
        (handoverAddrProgram samplePolicy fullSteps) =
          (.ok (false, 0x1018#64, jMid) stMid, resPre.2) := by
      rw [← hPcMid]
      exact hHandEval
    exact ⟨⟨fullSteps⟩, ⟨prefixSteps⟩, jMid, stMid, resPre.2, sFinal, cost,
      hResFull, hResPre, hPreEq, hCost3, hStart4, hHandEvalFull, hObsMid, hTrZero,
      hNonceEq, hTapeEq, hMemMid, hMeterMid,
      hsMidPc, hsMidMem, hsMidMeter,
      ⟨rFast, zFast, fFast, stitched, hAbs0, hEntry4, hzEq4, hStores5, hFastClosed,
        hzRem4, hoRem, hoMeter5, hNonId, hObsF, hObsSlack,
        hObsBridge, hBaseStart4, hBaseTgt, hTotSteps, hSchedule, hPcs⟩,
      hTailStores, hRun2, hRunTotal, hfPc, hfR10, hfMem, hfMeter⟩

end Aurora.Meta.TowerCollapse
end
