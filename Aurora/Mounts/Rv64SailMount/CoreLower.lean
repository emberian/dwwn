module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.TableAndRefinement

/-!
# Lowering step regions of the byte-decoded RV64 table to Core terms

`lowerStep` compiles a `StepRegion rv64SailSig Unit` whose leaves are register
commits or architectural faults into a closed `Aurora.Core.Syntax.Term`.
`lowerStep_sound` relates the term to the region for every machine valuation:
a successful step is a Core run that updates exactly the program counter and the
fifty register slots, and an architectural fault is a Core capability trap that
leaves them alone.

The Core expression language has addition, subtraction, multiplication, XOR, AND
and an unsigned comparison. An operator of the table is lowered when it can be
written with those: comparisons and the status-bit operators become a public
branch that selects between two residual programs. Right shifts, shifts by a
register, the 32-bit forms, high multiplication, division, loads and stores are
refused by `lowerableRegion`, so `lowerStep` returns `none` for them.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Core Aurora.Lift Aul4
open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv
  Expr Term RegWriteBatch BvBinOp evalExpr evalSem mkEntryVal splitDeltaEnv
  applyRegUpdates evalRegWriteBatch listNodupNat regWriteIds MachineState)

/-! ## Register numbering -/

/-- Core register number of an architectural register. `x0 .. x31` keep their
numbers; the privilege state and CSRs follow. -/
def sailRegIdx : Rv64SailReg → Nat
  | .gpr r => r.val
  | .priv => 32 | .vBit => 33 | .sstatus => 34 | .hstatus => 35 | .vsstatus => 36
  | .stvec => 37 | .sepc => 38 | .scause => 39 | .stval => 40 | .sscratch => 41
  | .vsscratch => 42 | .vscause => 43 | .vstval => 44 | .hgatp => 45 | .hedeleg => 46
  | .htval => 47 | .vstvec => 48 | .vsepc => 49

def sailRegOfIdx (i : Nat) : Rv64SailReg :=
  if h : i < 32 then .gpr ⟨i, h⟩ else
  match i with
  | 32 => .priv | 33 => .vBit | 34 => .sstatus | 35 => .hstatus | 36 => .vsstatus
  | 37 => .stvec | 38 => .sepc | 39 => .scause | 40 => .stval | 41 => .sscratch
  | 42 => .vsscratch | 43 => .vscause | 44 => .vstval | 45 => .hgatp | 46 => .hedeleg
  | 47 => .htval | 48 => .vstvec | _ => .vsepc

theorem sailRegOfIdx_idx (r : Rv64SailReg) : sailRegOfIdx (sailRegIdx r) = r := by
  cases r with
  | gpr r => simp only [sailRegOfIdx, sailRegIdx, r.isLt, ↓reduceDIte]
  | _ => rfl

theorem sailRegIdx_injective {a b : Rv64SailReg} (h : sailRegIdx a = sailRegIdx b) : a = b := by
  rw [← sailRegOfIdx_idx a, ← sailRegOfIdx_idx b, h]

theorem sailRegIdx_lt (r : Rv64SailReg) : sailRegIdx r < 50 := by
  cases r with
  | gpr r => exact Nat.lt_trans r.isLt (by decide)
  | _ => decide

/-! ## Environments -/

/-- The entry snapshot: slot `j` of `omegaCtx k` holds register `k - 1 - j`. -/
def snapEnv (regs : Nat → BitVec 64) : (k : Nat) → DeltaEnv (omegaCtx k)
  | 0 => .nil
  | k + 1 =>
    .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (regs k))
      (snapEnv regs k)

/-- Bound values in front of the fifty-register snapshot. -/
def coreEnv (regs : Nat → BitVec 64) :
    (env : List Rv64Word) → DeltaEnv (omegaCtx (50 + env.length))
  | [] => snapEnv regs 50
  | w :: rest =>
    .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega w)
      (coreEnv regs rest)

/-- Read registers `k - 1, ..., 0` into the snapshot. -/
def snapPrologue {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} :
    (k : Nat) → Term stdAlgSig Φ (omegaCtx k) 0 0 .unit .pub →
    Term stdAlgSig Φ [] 0 0 .unit .pub
  | 0, body => body
  | k + 1, body => snapPrologue k (.readReg k .omega ⟨by decide, by decide⟩ body)

theorem evalSem_snapPrologue {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}
    (φ : PhiEnv Φ) (st : MachineState) :
    (k : Nat) → (body : Term stdAlgSig Φ (omegaCtx k) 0 0 .unit .pub) →
    evalSem φ .nil st (snapPrologue k body) = evalSem φ (snapEnv st.regs k) st body
  | 0, _ => rfl
  | k + 1, body => by
    rw [snapPrologue, evalSem_snapPrologue φ st k]
    rfl

private theorem lookup_snapEnv (regs : Nat → BitVec 64) :
    (k j : Nat) → (h : j < k) →
    Syntax.lookupDelta (snapEnv regs k) (deltaVarOmega k j h) = regs (k - 1 - j)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    have e : regs k = regs (k + 1 - 1 - 0) := congrArg regs (by omega)
    exact e
  | k + 1, j + 1, h =>
    (lookup_snapEnv regs k j (Nat.lt_of_succ_lt_succ h)).trans (congrArg regs (by omega))

private theorem lookup_coreEnv_reg (regs : Nat → BitVec 64) (i : Nat) (hi : i < 50) :
    (env : List Rv64Word) →
    Syntax.lookupDelta (coreEnv regs env)
      (deltaVarOmega (50 + env.length) ((49 - i) + env.length) (by omega)) = regs i
  | [] => (lookup_snapEnv regs 50 (49 - i) (by omega)).trans (congrArg regs (by omega))
  | _ :: rest => lookup_coreEnv_reg regs i hi rest

private theorem lookup_coreEnv_bvar (regs : Nat → BitVec 64) :
    (env : List Rv64Word) → (idx : Nat) → (h : idx < env.length) →
    Syntax.lookupDelta (coreEnv regs env)
      (deltaVarOmega (50 + env.length) idx (by omega)) = listGetD env idx 0#64
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rest, idx + 1, h => lookup_coreEnv_bvar regs rest idx (Nat.lt_of_succ_lt_succ h)

private theorem listGetD_ge {α : Type} (d : α) :
    (xs : List α) → (idx : Nat) → ¬ (idx < xs.length) → listGetD xs idx d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd (Nat.zero_lt_succ _) h
  | _ :: rest, idx + 1, h => listGetD_ge d rest idx (fun hlt => h (Nat.succ_lt_succ hlt))

/-! ## Expressions and public branches -/

abbrev WExpr (Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)) (n : Nat) :=
  Expr stdAlgSig Φ (omegaCtx n) (.word 64) .pub

abbrev UTerm (Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)) (n : Nat) :=
  Term stdAlgSig Φ (omegaCtx n) 0 0 .unit .pub

section Exprs

variable {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} {n : Nat}

def eLit (w : BitVec 64) : WExpr Φ n := .litWord w (unusedOmegaCtx n)

def eBin (op : BvBinOp) (a b : WExpr Φ n) : WExpr Φ n := .bvBin op (splitOmegaCtx n) a b

/-- `a ||| b` as `(a &&& ~~~b) ^^^ b`. -/
def eOr (a b : WExpr Φ n) : WExpr Φ n :=
  eBin .bitXor (eBin .bitAnd a (eBin .bitXor b (eLit (BitVec.allOnes 64)))) b

def eUlt (a b : WExpr Φ n) : Expr stdAlgSig Φ (omegaCtx n) .bool .pub :=
  .bvUlt (splitOmegaCtx n) a b

/-- A branch on a public condition. -/
def mux (c : Expr stdAlgSig Φ (omegaCtx n) .bool .pub) (t e : UTerm Φ n) : UTerm Φ n :=
  .gammaMux (secCond := .pub) (splitOmegaCtx n) c t e

/-- The trap every refused or faulting leaf lowers to. -/
def capFail : UTerm Φ n :=
  .specCapCheck 1 1 (splitOmegaCtx n)
    (.litCap ⟨0, 0, 0, 0, 0⟩ (unusedOmegaCtx n))
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx n)))

variable (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)

theorem eLit_eval (w : BitVec 64) : evalExpr φ δ (eLit (Φ := Φ) (n := n) w) = w := rfl

theorem eBin_eval (op : BvBinOp) (a b : WExpr Φ n) :
    evalExpr φ δ (eBin op a b) = Syntax.evalBvBin op (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eBin, evalExpr, splitOmegaCtx_env]
  rfl

theorem eAdd_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eBin .add a b) =
      @HAdd.hAdd (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) := eBin_eval φ δ .add a b

theorem eSub_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eBin .sub a b) =
      @HSub.hSub (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) := eBin_eval φ δ .sub a b

theorem eMul_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eBin .mul a b) =
      @HMul.hMul (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) := eBin_eval φ δ .mul a b

theorem eXor_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eBin .bitXor a b) =
      @HXor.hXor (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  (eBin_eval φ δ .bitXor a b).trans (Syntax.evalBvBin_bitXor _ _)

theorem eAnd_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eBin .bitAnd a b) =
      @HAnd.hAnd (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  (eBin_eval φ δ .bitAnd a b).trans (Syntax.evalBvBin_bitAnd _ _)

private theorem or_via_xor (a b : BitVec 64) :
    (a &&& (b ^^^ BitVec.allOnes 64)) ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_allOnes,
    hi, decide_true]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem eOr_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eOr a b) =
      @HOr.hOr (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eOr, eXor_eval, eAnd_eval, eLit_eval]
  exact or_via_xor _ _

theorem eUlt_eval (a b : WExpr Φ n) :
    evalExpr φ δ (eUlt a b) = BitVec.ult (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eUlt, evalExpr, splitOmegaCtx_env]
  rfl

private theorem obs_empty_append (o : Aurora.Prelude.StepObs) :
    Aurora.Prelude.StepObs.append Aurora.Prelude.StepObs.empty o = o := by
  cases o
  simp [Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty]

/-- A public branch adds nothing to the observation of the arm it selects. -/
theorem mux_eval (c : Expr stdAlgSig Φ (omegaCtx n) .bool .pub) (t e : UTerm Φ n) :
    evalSem φ δ st (mux c t e) =
      bif evalExpr φ δ c then evalSem φ δ st t else evalSem φ δ st e := by
  rw [mux, evalSem, splitOmegaCtx_env]
  dsimp only
  generalize evalExpr φ δ c = b
  change Bool at b
  cases b
  · exact Prod.ext rfl (obs_empty_append _)
  · exact Prod.ext rfl (obs_empty_append _)

theorem capFail_eval :
    evalSem φ δ st (capFail (Φ := Φ) (n := n)) =
      (.trapped .capFault st, Aurora.Prelude.StepObs.empty) := by
  simp only [capFail, evalSem, splitOmegaCtx_env, evalExpr]
  rfl

end Exprs

/-! ## Comparisons -/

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

/-- Comparison operators the lowering accepts. -/
def lowerablePred : Rv64SailPredOp → Bool
  | .testBit bit => decide (bit < 64)
  | _ => true

section Preds

variable {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} {n : Nat}

/-- Select between two residual programs by a table comparison. -/
def predMux (op : Rv64SailPredOp) (a b : WExpr Φ n) (t e : UTerm Φ n) : UTerm Φ n :=
  match op with
  | .bop .beq => mux (eUlt a b) e (mux (eUlt b a) e t)
  | .bop .bne => mux (eUlt a b) t (mux (eUlt b a) t e)
  | .bop .blt =>
    mux (eUlt (eBin .add a (eLit 0x8000000000000000#64))
      (eBin .add b (eLit 0x8000000000000000#64))) t e
  | .bop .bge =>
    mux (eUlt (eBin .add a (eLit 0x8000000000000000#64))
      (eBin .add b (eLit 0x8000000000000000#64))) e t
  | .bop .bltu => mux (eUlt a b) t e
  | .bop .bgeu => mux (eUlt a b) e t
  | .testBit bit => mux (eUlt (eLit 0#64) (eBin .bitAnd a (eLit (BitVec.twoPow 64 bit)))) t e
  | .aligned4Pred => mux (eUlt (eLit 0#64) (eBin .bitAnd a (eLit 3#64))) e t

theorem predMux_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (op : Rv64SailPredOp) (h : lowerablePred op = true) (a b : WExpr Φ n) (t e : UTerm Φ n) :
    evalSem φ δ st (predMux op a b t e) =
      if rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b) then evalSem φ δ st t
      else evalSem φ δ st e := by
  obtain ⟨x, hx⟩ : ∃ x : BitVec 64, evalExpr φ δ a = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : BitVec 64, evalExpr φ δ b = y := ⟨_, rfl⟩
  cases op with
  | bop o =>
    cases o <;> simp only [predMux, mux_eval, eUlt_eval, eAdd_eval, eLit_eval, hx, hy]
    · change _ = if (x == y) = true then _ else _
      rw [beq_via_ult]
      cases x.ult y <;> cases y.ult x <;> rfl
    · change _ = if (x != y) = true then _ else _
      rw [bne, beq_via_ult]
      cases x.ult y <;> cases y.ult x <;> rfl
    · change _ = if x.slt y = true then _ else _
      rw [slt_via_add]
      cases (x + 0x8000000000000000#64).ult (y + 0x8000000000000000#64) <;> rfl
    · change _ = if (!x.slt y) = true then _ else _
      rw [slt_via_add]
      cases (x + 0x8000000000000000#64).ult (y + 0x8000000000000000#64) <;> rfl
    · change _ = if x.ult y = true then _ else _
      cases x.ult y <;> rfl
    · change _ = if (!x.ult y) = true then _ else _
      cases x.ult y <;> rfl
  | testBit bit =>
    simp only [predMux, mux_eval, eUlt_eval, eAnd_eval, eLit_eval, hx]
    change _ = if x.getLsbD bit = true then _ else _
    rw [testBit_via_and x bit (of_decide_eq_true h)]
    cases (0#64).ult (x &&& BitVec.twoPow 64 bit) <;> rfl
  | aligned4Pred =>
    simp only [predMux, mux_eval, eUlt_eval, eAnd_eval, eLit_eval, hx]
    change _ = if aligned4 x = true then _ else _
    rw [aligned4_via_and]
    cases (0#64).ult (x &&& 3#64) <;> rfl

/-- Continue with one of two expressions, chosen by a table comparison. -/
def selK (op : Rv64SailPredOp) (a b x y : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) : UTerm Φ n :=
  predMux op a b (k x) (k y)

theorem selK_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (op : Rv64SailPredOp) (h : lowerablePred op = true) (a b x y : WExpr Φ n)
    (k : WExpr Φ n → UTerm Φ n) :
    ∃ e : WExpr Φ n, evalExpr φ δ e =
        (if rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b) then evalExpr φ δ x
         else evalExpr φ δ y) ∧
      evalSem φ δ st (selK op a b x y k) = evalSem φ δ st (k e) := by
  rw [selK, predMux_eval φ δ st op h]
  cases rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b)
  · exact ⟨y, rfl, rfl⟩
  · exact ⟨x, rfl, rfl⟩

end Preds

/-! ## Operators -/

def lowerableOp1 : Rv64SailOp1 → Bool
  | .sop .srli _ | .sop .srai _ | .sopW _ _ | .addiw _ => false
  | _ => true

def lowerableOp2 : Rv64SailOp2 → Bool
  | .rop .sll | .rop .srl | .rop .sra | .rwop _ | .mwop _ => false
  | .mop .mul => true
  | .mop _ => false
  | _ => true

section Ops

variable {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} {n : Nat}

def un1 (op : Rv64SailOp1) (a : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) : UTerm Φ n :=
  match op with
  | .vectorBase => k (eBin .bitAnd a (eLit (~~~3#64)))
  | .add4 => k (eBin .add a (eLit 4#64))
  | .addImm12 imm => k (eBin .add a (eLit (imm.signExtend 64)))
  | .addImm13 imm => k (eBin .add a (eLit (imm.signExtend 64)))
  | .addImm21 imm => k (eBin .add a (eLit (imm.signExtend 64)))
  | .addUimm imm => k (eBin .add a (eLit (uimm imm)))
  | .jalrTarget imm => k (eBin .bitAnd (eBin .add a (eLit (imm.signExtend 64))) (eLit (~~~1#64)))
  | .iop .addi imm => k (eBin .add a (eLit (imm.signExtend 64)))
  | .iop .xori imm => k (eBin .bitXor a (eLit (imm.signExtend 64)))
  | .iop .andi imm => k (eBin .bitAnd a (eLit (imm.signExtend 64)))
  | .iop .ori imm => k (eOr a (eLit (imm.signExtend 64)))
  | .iop .slti imm => selK (.bop .blt) a (eLit (imm.signExtend 64)) (eLit 1#64) (eLit 0#64) k
  | .iop .sltiu imm => selK (.bop .bltu) a (eLit (imm.signExtend 64)) (eLit 1#64) (eLit 0#64) k
  | .sop .slli sh => k (eBin .mul a (eLit (BitVec.twoPow 64 sh.toNat)))
  | .extractSpv => selK (.testBit 7) a a (eLit 1#64) (eLit 0#64) k
  | .extractSpp => selK (.testBit 8) a a (eLit 1#64) (eLit 0#64) k
  | _ => k (eLit 0#64)

private theorem iop_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (o : Rv64IOp) (imm : BitVec 12) (a : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) :
    ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e)
        (rv64SailSig.evalOp1 (.iop o imm) (evalExpr φ δ a)) ∧
      evalSem φ δ st (un1 (.iop o imm) a k) = evalSem φ δ st (k e) := by
  cases o with
  | addi => exact ⟨eBin .add a (eLit (imm.signExtend 64)), eAdd_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | xori => exact ⟨eBin .bitXor a (eLit (imm.signExtend 64)), eXor_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | andi => exact ⟨eBin .bitAnd a (eLit (imm.signExtend 64)), eAnd_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | ori => exact ⟨eOr a (eLit (imm.signExtend 64)), eOr_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | slti =>
    obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.bop .blt) rfl a (eLit (imm.signExtend 64))
      (eLit 1#64) (eLit 0#64) k
    exact ⟨e, he, hs⟩
  | sltiu =>
    obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.bop .bltu) rfl a (eLit (imm.signExtend 64))
      (eLit 1#64) (eLit 0#64) k
    exact ⟨e, he, hs⟩

theorem un1_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (op : Rv64SailOp1) (h : lowerableOp1 op = true) (a : WExpr Φ n)
    (k : WExpr Φ n → UTerm Φ n) :
    ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e) (rv64SailSig.evalOp1 op (evalExpr φ δ a)) ∧
      evalSem φ δ st (un1 op a k) = evalSem φ δ st (k e) := by
  cases op with
  | vectorBase => exact ⟨eBin .bitAnd a (eLit (~~~3#64)), eAnd_eval φ δ a (eLit (~~~3#64)), rfl⟩
  | add4 => exact ⟨eBin .add a (eLit 4#64), eAdd_eval φ δ a (eLit 4#64), rfl⟩
  | addImm12 imm => exact ⟨eBin .add a (eLit (imm.signExtend 64)), eAdd_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | addImm13 imm => exact ⟨eBin .add a (eLit (imm.signExtend 64)), eAdd_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | addImm21 imm => exact ⟨eBin .add a (eLit (imm.signExtend 64)), eAdd_eval φ δ a (eLit (imm.signExtend 64)), rfl⟩
  | addUimm imm => exact ⟨eBin .add a (eLit (uimm imm)), eAdd_eval φ δ a (eLit (uimm imm)), rfl⟩
  | jalrTarget imm =>
    refine ⟨eBin .bitAnd (eBin .add a (eLit (imm.signExtend 64))) (eLit (~~~1#64)), ?_, rfl⟩
    rw [eAnd_eval, eAdd_eval]
    rfl
  | iop o imm => exact iop_eval φ δ st o imm a k
  | sop o sh =>
    cases o with
    | slli =>
      refine ⟨_, ?_, rfl⟩
      rw [eMul_eval]
      exact (BitVec.shiftLeft_eq_mul_twoPow _ _).symm
    | srli => cases h
    | srai => cases h
  | sopW o sh => cases h
  | addiw imm => cases h
  | extractSpv =>
    obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.testBit 7) rfl a a (eLit 1#64) (eLit 0#64) k
    exact ⟨e, he, hs⟩
  | extractSpp =>
    obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.testBit 8) rfl a a (eLit 1#64) (eLit 0#64) k
    exact ⟨e, he, hs⟩

/-- Set or clear the bits of `mask` in `a` according to whether `b` is zero. -/
def setMaskK (mask : Rv64Word) (a b : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) : UTerm Φ n :=
  selK (.bop .beq) b (eLit 0#64) (eBin .bitAnd a (eLit (~~~mask))) (eOr a (eLit mask)) k

theorem setMaskK_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (mask : Rv64Word) (a b : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) :
    ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e)
        (setBitMask64 (evalExpr φ δ a) mask (@bne (BitVec 64) _ (evalExpr φ δ b) 0#64)) ∧
      evalSem φ δ st (setMaskK mask a b k) = evalSem φ δ st (k e) := by
  obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.bop .beq) rfl b (eLit 0#64)
    (eBin .bitAnd a (eLit (~~~mask))) (eOr a (eLit mask)) k
  refine ⟨e, ?_, hs⟩
  refine he.trans ?_
  rw [eAnd_eval, eOr_eval]
  obtain ⟨x, hx⟩ : ∃ x : BitVec 64, evalExpr φ δ a = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : BitVec 64, evalExpr φ δ b = y := ⟨_, rfl⟩
  rw [hx, hy]
  change (if (y == 0#64) = true then x &&& ~~~mask else x ||| mask) = _
  unfold setBitMask64
  cases hz : (y == 0#64) <;> simp [bne, hz]

def bin2 (op : Rv64SailOp2) (a b : WExpr Φ n) (k : WExpr Φ n → UTerm Φ n) : UTerm Φ n :=
  match op with
  | .rop .add => k (eBin .add a b)
  | .rop .sub => k (eBin .sub a b)
  | .rop .xor => k (eBin .bitXor a b)
  | .rop .and => k (eBin .bitAnd a b)
  | .rop .or => k (eOr a b)
  | .rop .slt => selK (.bop .blt) a b (eLit 1#64) (eLit 0#64) k
  | .rop .sltu => selK (.bop .bltu) a b (eLit 1#64) (eLit 0#64) k
  | .mop .mul => k (eBin .mul a b)
  | .bitOr => k (eOr a b)
  | .ecallCause =>
    predMux (.bop .beq) b (eLit 3#64) (k (eLit 11#64))
      (predMux (.bop .beq) b (eLit 0#64) (k (eLit 8#64))
        (predMux (.bop .beq) a (eLit 1#64) (k (eLit 10#64)) (k (eLit 9#64))))
  | .setHstatSpv => setMaskK hstatusSpvMask a b k
  | .setHstatSpvp => setMaskK hstatusSpvpMask a b k
  | .setSstatSpp => setMaskK sstatusSppMask a b k
  | _ => k (eLit 0#64)

theorem bin2_eval (φ : PhiEnv Φ) (δ : DeltaEnv (omegaCtx n)) (st : MachineState)
    (op : Rv64SailOp2) (h : lowerableOp2 op = true) (a b : WExpr Φ n)
    (k : WExpr Φ n → UTerm Φ n) :
    ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e)
        (rv64SailSig.evalOp2 op (evalExpr φ δ a) (evalExpr φ δ b)) ∧
      evalSem φ δ st (bin2 op a b k) = evalSem φ δ st (k e) := by
  cases op with
  | rop o =>
    cases o with
    | add => exact ⟨_, eAdd_eval φ δ _ _, rfl⟩
    | sub => exact ⟨_, eSub_eval φ δ _ _, rfl⟩
    | xor => exact ⟨_, eXor_eval φ δ _ _, rfl⟩
    | and => exact ⟨_, eAnd_eval φ δ _ _, rfl⟩
    | or => exact ⟨_, eOr_eval φ δ _ _, rfl⟩
    | slt =>
      obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.bop .blt) rfl a b (eLit 1#64) (eLit 0#64) k
      exact ⟨e, he, hs⟩
    | sltu =>
      obtain ⟨e, he, hs⟩ := selK_eval φ δ st (.bop .bltu) rfl a b (eLit 1#64) (eLit 0#64) k
      exact ⟨e, he, hs⟩
    | sll => cases h
    | srl => cases h
    | sra => cases h
  | rwop o => cases h
  | mop o =>
    cases o with
    | mul => exact ⟨_, eMul_eval φ δ _ _, rfl⟩
    | _ => cases h
  | mwop o => cases h
  | bitOr => exact ⟨_, eOr_eval φ δ _ _, rfl⟩
  | ecallCause =>
    obtain ⟨x, hx⟩ : ∃ x : BitVec 64, evalExpr φ δ a = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : BitVec 64, evalExpr φ δ b = y := ⟨_, rfl⟩
    simp only [bin2, predMux_eval φ δ st (.bop .beq) rfl, eLit_eval, hx, hy]
    change ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e) (ecallCause x y) ∧
      (if (y == 3#64) = true then evalSem φ δ st (k (eLit 11#64))
        else if (y == 0#64) = true then evalSem φ δ st (k (eLit 8#64))
        else if (x == 1#64) = true then evalSem φ δ st (k (eLit 10#64))
        else evalSem φ δ st (k (eLit 9#64))) = evalSem φ δ st (k e)
    unfold ecallCause
    change ∃ e : WExpr Φ n, @Eq (BitVec 64) (evalExpr φ δ e) (if (y == 3#64) = true then 11#64
      else if (y == 0#64) = true then 8#64 else if (x == 1#64) = true then 10#64 else 9#64) ∧ _
    cases y == 3#64
    · cases y == 0#64
      · cases x == 1#64
        · exact ⟨eLit 9#64, rfl, rfl⟩
        · exact ⟨eLit 10#64, rfl, rfl⟩
      · exact ⟨eLit 8#64, rfl, rfl⟩
    · exact ⟨eLit 11#64, rfl, rfl⟩
  | setHstatSpv => exact setMaskK_eval φ δ st hstatusSpvMask a b k
  | setHstatSpvp => exact setMaskK_eval φ δ st hstatusSpvpMask a b k
  | setSstatSpp => exact setMaskK_eval φ δ st sstatusSppMask a b k

end Ops

/-! ## Terms -/

def lowerableTerm : StepTerm rv64SailSig → Bool
  | .reg _ | .pc | .const _ | .bvar _ => true
  | .un op a => lowerableOp1 op && lowerableTerm a
  | .bin op a b => lowerableOp2 op && lowerableTerm a && lowerableTerm b
  | .select p c₁ c₂ t f =>
    lowerablePred p && lowerableTerm c₁ && lowerableTerm c₂ && lowerableTerm t && lowerableTerm f

/-- Compile a term and hand its value to `k`. A comparison inside the term
branches, and `k` is instantiated in both arms. -/
def compileK {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (pc : BitVec 64) (d : Nat) :
    StepTerm rv64SailSig → (WExpr Φ (50 + d) → UTerm Φ (50 + d)) → UTerm Φ (50 + d)
  | .reg r, k =>
    k (.deltaVar (deltaVarOmega (50 + d) ((49 - sailRegIdx r) + d) (by omega)))
  | .pc, k => k (eLit pc)
  | .const w, k => k (eLit w)
  | .bvar idx, k =>
    if h : idx < d then k (.deltaVar (deltaVarOmega (50 + d) idx (by omega)))
    else k (eLit 0#64)
  | .un op a, k => compileK pc d a (fun ea => un1 op ea k)
  | .bin op a b, k => compileK pc d a (fun ea => compileK pc d b (fun eb => bin2 op ea eb k))
  | .select p c₁ c₂ t f, k =>
    compileK pc d c₁ (fun e₁ => compileK pc d c₂ (fun e₂ =>
      predMux p e₁ e₂ (compileK pc d t k) (compileK pc d f k)))

theorem compileK_eval {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (φ : PhiEnv Φ)
    (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (t : StepTerm rv64SailSig) → lowerableTerm t = true →
    (k : WExpr Φ (50 + env.length) → UTerm Φ (50 + env.length)) →
    ∃ e : WExpr Φ (50 + env.length), @Eq (BitVec 64) (evalExpr φ (coreEnv regs env) e) (evalTerm v env t) ∧
      evalSem φ (coreEnv regs env) st (compileK v.pc env.length t k) =
        evalSem φ (coreEnv regs env) st (k e)
  | .reg r, _, k => by
    have hd : (49 - sailRegIdx r) + env.length < 50 + env.length := by omega
    refine ⟨.deltaVar (deltaVarOmega (50 + env.length) ((49 - sailRegIdx r) + env.length) hd),
      ?_, rfl⟩
    exact (lookup_coreEnv_reg regs (sailRegIdx r) (sailRegIdx_lt r) env).trans (hr r)
  | .pc, _, k => ⟨eLit v.pc, rfl, rfl⟩
  | .const w, _, k => ⟨eLit w, rfl, rfl⟩
  | .bvar idx, _, k => by
    by_cases h : idx < env.length
    · refine ⟨.deltaVar (deltaVarOmega (50 + env.length) idx (by omega)), ?_, ?_⟩
      · exact lookup_coreEnv_bvar regs env idx h
      · simp only [compileK, h, ↓reduceDIte]
    · refine ⟨eLit 0#64, ?_, ?_⟩
      · exact (listGetD_ge (0#64 : Rv64Word) env idx h).symm
      · simp only [compileK, h, ↓reduceDIte]
  | .un op a, hl, k => by
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ea, hea, hsa⟩ := compileK_eval φ regs v env hr st a ha (fun ea => un1 op ea k)
    obtain ⟨e, he, hs⟩ := un1_eval φ (coreEnv regs env) st op ho ea k
    refine ⟨e, ?_, ?_⟩
    · rw [he, hea]; rfl
    · rw [compileK, hsa, hs]
  | .bin op a b, hl, k => by
    obtain ⟨hoa, hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hoa
    obtain ⟨ea, hea, hsa⟩ := compileK_eval φ regs v env hr st a ha
      (fun ea => compileK v.pc env.length b (fun eb => bin2 op ea eb k))
    obtain ⟨eb, heb, hsb⟩ := compileK_eval φ regs v env hr st b hb (fun eb => bin2 op ea eb k)
    obtain ⟨e, he, hs⟩ := bin2_eval φ (coreEnv regs env) st op ho ea eb k
    refine ⟨e, ?_, ?_⟩
    · rw [he, hea, heb]; rfl
    · rw [compileK, hsa, hsb, hs]
  | .select p c₁ c₂ t f, hl, k => by
    obtain ⟨h4, hf⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨h3, ht⟩ := Bool.and_eq_true_iff.mp h4
    obtain ⟨h2, hc₂⟩ := Bool.and_eq_true_iff.mp h3
    obtain ⟨hp, hc₁⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨e₁, he₁, hs₁⟩ := compileK_eval φ regs v env hr st c₁ hc₁
      (fun e₁ => compileK v.pc env.length c₂ (fun e₂ =>
        predMux p e₁ e₂ (compileK v.pc env.length t k) (compileK v.pc env.length f k)))
    obtain ⟨e₂, he₂, hs₂⟩ := compileK_eval φ regs v env hr st c₂ hc₂
      (fun e₂ => predMux p e₁ e₂ (compileK v.pc env.length t k) (compileK v.pc env.length f k))
    obtain ⟨et, het, hst⟩ := compileK_eval φ regs v env hr st t ht k
    obtain ⟨ef, hef, hsf⟩ := compileK_eval φ regs v env hr st f hf k
    have hm := predMux_eval φ (coreEnv regs env) st p hp e₁ e₂
      (compileK v.pc env.length t k) (compileK v.pc env.length f k)
    rw [he₁, he₂] at hm
    cases hc : rv64SailSig.evalPred p (evalTerm v env c₁) (evalTerm v env c₂)
    · refine ⟨ef, ?_, ?_⟩
      · refine hef.trans ?_
        rw [evalTerm, hc]
        rfl
      · rw [compileK, hs₁, hs₂, hm, hc]; simpa using hsf
    · refine ⟨et, ?_, ?_⟩
      · refine het.trans ?_
        rw [evalTerm, hc]
        rfl
      · rw [compileK, hs₁, hs₂, hm, hc]; simpa using hst

/-! ## Guards, register batches and regions -/

def lowerableGuard : StepPred rv64SailSig → Bool
  | .litBool _ => true
  | .cmp op a b => lowerablePred op && lowerableTerm a && lowerableTerm b
  | .pnot p => lowerableGuard p
  | .pand p q | .por p q => lowerableGuard p && lowerableGuard q

def compileGuard {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (pc : BitVec 64)
    (d : Nat) : StepPred rv64SailSig → UTerm Φ (50 + d) → UTerm Φ (50 + d) → UTerm Φ (50 + d)
  | .litBool b, t, e => if b then t else e
  | .cmp op a b, t, e =>
    compileK pc d a (fun ea => compileK pc d b (fun eb => predMux op ea eb t e))
  | .pnot p, t, e => compileGuard pc d p e t
  | .pand p q, t, e => compileGuard pc d p (compileGuard pc d q t e) e
  | .por p q, t, e => compileGuard pc d p t (compileGuard pc d q t e)

theorem compileGuard_eval {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (φ : PhiEnv Φ)
    (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (p : StepPred rv64SailSig) → lowerableGuard p = true →
    (t e : UTerm Φ (50 + env.length)) →
    evalSem φ (coreEnv regs env) st (compileGuard v.pc env.length p t e) =
      if evalPred v env p then evalSem φ (coreEnv regs env) st t
      else evalSem φ (coreEnv regs env) st e
  | .litBool b, _, t, e => by cases b <;> rfl
  | .cmp op a b, hl, t, e => by
    obtain ⟨hoa, hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hoa
    obtain ⟨ea, hea, hsa⟩ := compileK_eval φ regs v env hr st a ha
      (fun ea => compileK v.pc env.length b (fun eb => predMux op ea eb t e))
    obtain ⟨eb, heb, hsb⟩ := compileK_eval φ regs v env hr st b hb
      (fun eb => predMux op ea eb t e)
    rw [compileGuard, hsa, hsb, predMux_eval φ _ st op ho, hea, heb]
    rfl
  | .pnot p, hl, t, e => by
    rw [compileGuard, compileGuard_eval φ regs v env hr st p hl e t]
    cases hp : evalPred v env p <;> simp [evalPred, hp]
  | .pand p q, hl, t, e => by
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hl
    rw [compileGuard, compileGuard_eval φ regs v env hr st p hp,
      compileGuard_eval φ regs v env hr st q hq]
    cases h1 : evalPred v env p <;> cases h2 : evalPred v env q <;> simp [evalPred, h1, h2]
  | .por p q, hl, t, e => by
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hl
    rw [compileGuard, compileGuard_eval φ regs v env hr st p hp,
      compileGuard_eval φ regs v env hr st q hq]
    cases h1 : evalPred v env p <;> cases h2 : evalPred v env q <;> simp [evalPred, h1, h2]

def compileWrites {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (pc : BitVec 64)
    (d : Nat) : List (Rv64SailReg × StepTerm rv64SailSig) →
    (RegWriteBatch stdAlgSig Φ (omegaCtx (50 + d)) → UTerm Φ (50 + d)) → UTerm Φ (50 + d)
  | [], k => k (.nil (unusedOmegaCtx (50 + d)))
  | (r, t) :: rest, k =>
    compileK pc d t (fun e => compileWrites pc d rest (fun b =>
      k (.cons (sailRegIdx r) (splitOmegaCtx (50 + d)) e b)))

theorem compileWrites_eval {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}
    (φ : PhiEnv Φ) (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (ws : List (Rv64SailReg × StepTerm rv64SailSig)) →
    (ws.all fun p => lowerableTerm p.2) = true →
    (k : RegWriteBatch stdAlgSig Φ (omegaCtx (50 + env.length)) → UTerm Φ (50 + env.length)) →
    ∃ b, regWriteIds b = ws.map (fun p => sailRegIdx p.1) ∧
      evalRegWriteBatch φ (coreEnv regs env) b =
        ws.map (fun p => (sailRegIdx p.1, evalTerm v env p.2)) ∧
      evalSem φ (coreEnv regs env) st (compileWrites v.pc env.length ws k) =
        evalSem φ (coreEnv regs env) st (k b)
  | [], _, k => ⟨_, rfl, rfl, rfl⟩
  | (r, t) :: rest, hl, k => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨e, he, hs⟩ := compileK_eval φ regs v env hr st t hl.1
      (fun e => compileWrites v.pc env.length rest (fun b =>
        k (.cons (sailRegIdx r) (splitOmegaCtx (50 + env.length)) e b)))
    obtain ⟨b, hids, hev, hsb⟩ := compileWrites_eval φ regs v env hr st rest hl.2
      (fun b => k (.cons (sailRegIdx r) (splitOmegaCtx (50 + env.length)) e b))
    refine ⟨.cons (sailRegIdx r) (splitOmegaCtx (50 + env.length)) e b, ?_, ?_, ?_⟩
    · simp only [regWriteIds, hids, List.map]
    · simp only [evalRegWriteBatch, splitOmegaCtx_env, hev, List.map]
      exact congrArg (· :: _) (Prod.ext rfl he)
    · rw [compileWrites, hs, hsb]

/-- A register commit followed by a jump. Other leaves trap. -/
def compileCommit {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (pc : BitVec 64)
    (d : Nat) (ws : List (Rv64SailReg × StepTerm rv64SailSig))
    (next : NextCtrl rv64SailSig Unit) : UTerm Φ (50 + d) :=
  match next with
  | .jump tgt =>
    compileWrites pc d ws (fun batch => compileK pc d tgt (fun et =>
      .parCommit (splitOmegaCtx (50 + d)) (splitOmegaCtx (50 + d)) batch
        (some (.wordToAddr et)) (fun _ => unusedOmegaCtx (50 + d))
        (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx (50 + d))))))
  | _ => capFail

/-- The complete outcome and observation of a lowered commit. -/
theorem compileCommit_jump_eval {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}
    (φ : PhiEnv Φ) (v : rv64SailSig.Val) (env : List Rv64Word) (st : MachineState)
    (hr : ∀ r, st.regs (sailRegIdx r) = v.regs r)
    (ws : List (Rv64SailReg × StepTerm rv64SailSig)) (tgt : StepTerm rv64SailSig)
    (hn : listNodupNat (ws.map fun p => sailRegIdx p.1) = true)
    (hw : (ws.all fun p => lowerableTerm p.2) = true) (ht : lowerableTerm tgt = true) :
    evalSem φ (coreEnv st.regs env) st (compileCommit v.pc env.length ws (.jump tgt)) =
      (.ok () { st with
          regs := applyRegUpdates st.regs (ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2))
          pc := evalTerm v env tgt },
        { Aurora.Prelude.StepObs.empty with pcTrace := [evalTerm v env tgt] }) := by
  obtain ⟨b, hids, hev, hsb⟩ := compileWrites_eval φ st.regs v env hr st ws hw
    (fun batch => compileK v.pc env.length tgt (fun et =>
      .parCommit (splitOmegaCtx (50 + env.length)) (splitOmegaCtx (50 + env.length)) batch
        (some (.wordToAddr et)) (fun _ => unusedOmegaCtx (50 + env.length))
        (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx (50 + env.length))))))
  obtain ⟨et, het, hst⟩ := compileK_eval φ st.regs v env hr st tgt ht (fun et =>
      .parCommit (splitOmegaCtx (50 + env.length)) (splitOmegaCtx (50 + env.length)) b
        (some (.wordToAddr et)) (fun _ => unusedOmegaCtx (50 + env.length))
        (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx (50 + env.length)))))
  rw [compileCommit, hsb, hst]
  simp only [evalSem, splitOmegaCtx_env, hids, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, evalExpr]
  generalize evalExpr φ (coreEnv st.regs env) et = x at het ⊢
  change BitVec 64 at x
  subst het
  rfl

def lowerableRegion : StepRegion rv64SailSig Unit → Bool
  | .letVal _ t b => lowerableTerm t && lowerableRegion b
  | .letLoad _ _ _ _ => false
  | .specCapCheck g b => lowerableGuard g && lowerableRegion b
  | .gammaMux g t f => lowerableGuard g && lowerableRegion t && lowerableRegion f
  | .commit ws [] _ (.jump t) =>
    listNodupNat (ws.map fun p => sailRegIdx p.1) && (ws.all fun p => lowerableTerm p.2) &&
      lowerableTerm t
  | .commit _ [] _ (.fault _) => true
  | .commit _ _ _ _ => false

/-- Bind a value. A positive binding is committed to the transcript first. -/
def lowerValue {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (d : Nat)
    (pol : SysDPolarity) (e : WExpr Φ (50 + d))
    (body : ∀ {Ψ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}, UTerm Ψ (50 + (d + 1))) :
    UTerm Φ (50 + d) :=
  let n := 50 + d
  match pol with
  | .pos =>
    .letPhi (splitOmegaCtx n)
      (.shiftCommit .localProver 0x504f5300 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n) e
        (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here rfl rfl (unusedOmegaCtx n))))))
      (.letNeed (a := .word 64) .omega (by decide) (splitOmegaCtx n)
        (.phiVar (.here rfl) (unusedOmegaCtx n)) body)
  | .neg | .need | .coneed =>
    .letNeed (a := .word 64) .omega (by decide) (splitOmegaCtx n) e body

def compileRegion (pc : BitVec 64) :
    (d : Nat) → StepRegion rv64SailSig Unit →
    ∀ {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}, UTerm Φ (50 + d)
  | d, .letVal pol t b, _ =>
    compileK pc d t (fun e => lowerValue d pol e (compileRegion pc (d + 1) b))
  | _, .letLoad _ _ _ _, _ => capFail
  | d, .specCapCheck g b, _ => compileGuard pc d g (compileRegion pc d b) capFail
  | d, .gammaMux g t f, _ => compileGuard pc d g (compileRegion pc d t) (compileRegion pc d f)
  | d, .commit ws _ _ next, _ => compileCommit pc d ws next

/-- What a Core run must be for a given outcome of the step region. A step
changes the program counter, registers below fifty and the transcript. A fault
other than meter exhaustion is a capability trap that changes at most the
transcript. No lowered region requests an environment call or halts. -/
def CoreOutcome (st : MachineState) (out : IsaStepOutcome rv64SailSig.Val Unit)
    (res : Syntax.StepOutcome Unit) : Prop :=
  match out with
  | .next v' =>
    ∃ regs' tr, res = .ok () { st with pc := v'.pc, regs := regs', transcript := tr } ∧
      (∀ r, regs' (sailRegIdx r) = v'.regs r) ∧ (∀ i, 50 ≤ i → regs' i = st.regs i)
  | .fault code =>
    code = faultOutOfMeter ∨ ∃ tr, res = .trapped .capFault { st with transcript := tr }
  | _ => False

private theorem applyRegUpdates_matches (base : Nat → BitVec 64) (baseRv : Rv64SailReg → Rv64Word)
    (hb : ∀ r, base (sailRegIdx r) = baseRv r) (q : Rv64SailReg) :
    (ws : List (Rv64SailReg × Rv64Word)) →
    applyRegUpdates base (ws.map fun p => (sailRegIdx p.1, p.2)) (sailRegIdx q) =
      updateRegs rv64SailSig baseRv ws q
  | [] => hb q
  | (r, w) :: rest => by
    have ih := applyRegUpdates_matches base baseRv hb q rest
    simp only [List.map, applyRegUpdates, updateRegs, rv64SailSig]
    by_cases hq : q = r
    · subst hq
      simp only [beq_self_eq_true, decide_true, ↓reduceIte]
    · have hne : sailRegIdx q ≠ sailRegIdx r := fun h => hq (sailRegIdx_injective h)
      simp only [beq_false_of_ne hne, hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem applyRegUpdates_high (base : Nat → BitVec 64) (i : Nat) (hi : 50 ≤ i) :
    (ws : List (Rv64SailReg × Rv64Word)) →
    applyRegUpdates base (ws.map fun p => (sailRegIdx p.1, p.2)) i = base i
  | [] => rfl
  | (r, w) :: rest => by
    have hne : i ≠ sailRegIdx r := by have := sailRegIdx_lt r; omega
    simp only [List.map, applyRegUpdates, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact applyRegUpdates_high base i hi rest

theorem compileRegion_sound (v : rv64SailSig.Val) :
    (reg : StepRegion rv64SailSig Unit) → (env : List Rv64Word) →
    {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} → (φ : PhiEnv Φ) →
    (st : MachineState) → (∀ r, st.regs (sailRegIdx r) = v.regs r) →
    lowerableRegion reg = true →
    ∀ (revPtes : List Rv64Word) (revSpans : List (Rv64Word × Nat)) (accCost accCommits : Nat)
      (accDoit : Bool),
      CoreOutcome st
        (evalStepRegionAux v env revSpans accCost accCommits accDoit reg revPtes).1
        (evalSem φ (coreEnv st.regs env) st (compileRegion v.pc env.length reg)).1
  | .letVal pol rhs body, env, Φ, φ, st, hr, hl, revPtes, revSpans, accCost, accCommits, accDoit => by
    obtain ⟨hrhs, hbody⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨e, he, hs⟩ := compileK_eval φ st.regs v env hr st rhs hrhs
      (fun e => lowerValue env.length pol e (compileRegion v.pc (env.length + 1) body))
    rw [evalStepRegionAux, compileRegion, hs]
    cases pol with
    | pos =>
      have ih := compileRegion_sound v body (evalTerm v env rhs :: env)
        (PhiEnv.cons (ty := .word 64) (sec := .pub) (evalTerm v env rhs) φ)
        { st with transcript := st.transcript ++
            (0x504f5300 :: UInt64.ofNat (0 + st.phaseOffset) ::
              Syntax.Ty.encodeWords (Sig := stdAlgSig) (.word 64) (evalTerm v env rhs)) }
        hr hbody revPtes revSpans accCost (accCommits + polarityCommitCost .pos)
        (accDoit && termDoitSafe rhs)
      simp only [lowerValue, evalSem, splitOmegaCtx_env]
      generalize evalExpr φ (coreEnv st.regs env) e = x at he ⊢
      change BitVec 64 at x
      subst he
      exact ih
    | neg | need | coneed =>
      simp only [lowerValue, evalSem, splitOmegaCtx_env]
      generalize evalExpr φ (coreEnv st.regs env) e = x at he ⊢
      change BitVec 64 at x
      subst he
      exact compileRegion_sound v body (evalTerm v env rhs :: env) φ st hr hbody revPtes revSpans _ _ _
  | .letLoad _ _ _ _, _, _, _, _, _, hl, _, _, _, _, _ => by cases hl
  | .specCapCheck g body, env, Φ, φ, st, hr, hl, revPtes, revSpans, accCost, accCommits, accDoit => by
    obtain ⟨hg, hbody⟩ := Bool.and_eq_true_iff.mp hl
    rw [evalStepRegionAux, compileRegion, compileGuard_eval φ st.regs v env hr st g hg]
    cases hp : evalPred v env g
    · simp only [Bool.false_eq_true, ↓reduceIte, capFail_eval]
      exact Or.inr ⟨st.transcript, rfl⟩
    · simp only [↓reduceIte]
      exact compileRegion_sound v body env φ st hr hbody revPtes revSpans accCost accCommits _
  | .gammaMux g t f, env, Φ, φ, st, hr, hl, revPtes, revSpans, accCost, accCommits, accDoit => by
    obtain ⟨hgt, hf⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp hgt
    rw [evalStepRegionAux, compileRegion, compileGuard_eval φ st.regs v env hr st g hg]
    cases hp : evalPred v env g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact compileRegion_sound v f env φ st hr hf revPtes revSpans accCost accCommits _
    · simp only [↓reduceIte]
      exact compileRegion_sound v t env φ st hr ht revPtes revSpans accCost accCommits _
  | .commit ws ss baseCost next, env, Φ, φ, st, hr, hl, revPtes, revSpans, accCost, accCommits, accDoit => by
    cases ss with
    | cons s rest => cases next <;> cases hl
    | nil =>
      cases next with
      | envCall _ _ => cases hl
      | halt _ => cases hl
      | haltWord _ _ => cases hl
      | fault code =>
        rw [compileRegion]
        change CoreOutcome st _ (evalSem φ _ st capFail).1
        rw [capFail_eval]
        simp only [evalStepRegionAux, evalCommitStores]
        split
        · exact Or.inr ⟨st.transcript, rfl⟩
        · exact Or.inl rfl
      | jump tgt =>
        simp only [lowerableRegion, Bool.and_eq_true] at hl
        obtain ⟨⟨hn, hw⟩, ht⟩ := hl
        rw [compileRegion, compileCommit_jump_eval φ v env st hr ws tgt hn hw ht]
        simp only [evalStepRegionAux, evalCommitStores]
        split
        · refine ⟨_, st.transcript, rfl, ?_, ?_⟩
          · intro r
            have hm : (ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2)) =
                (ws.map fun p => (p.1, evalTerm v env p.2)).map
                  (fun p => (sailRegIdx p.1, p.2)) := by
              rw [List.map_map]; rfl
            rw [hm]
            exact applyRegUpdates_matches st.regs v.regs hr r _
          · intro i hi
            have hm : (ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2)) =
                (ws.map fun p => (p.1, evalTerm v env p.2)).map
                  (fun p => (sailRegIdx p.1, p.2)) := by
              rw [List.map_map]; rfl
            rw [hm]
            exact applyRegUpdates_high st.regs i hi _
        · exact Or.inl rfl

/-! ## One instruction -/

/-- Lower one step region at a known code address. Registers, branch targets
and comparison operands are read at run time. -/
def lowerStep {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (pc : BitVec 64)
    (reg : StepRegion rv64SailSig Unit) : Option (Term stdAlgSig Φ [] 0 0 .unit .pub) :=
  if lowerableRegion reg then some (snapPrologue 50 (compileRegion pc 0 reg)) else none

/-- Core registers agree with the architectural register file. -/
def CoreRegsRel (v : rv64SailSig.Val) (st : MachineState) : Prop :=
  ∀ r, st.regs (sailRegIdx r) = v.regs r

/-- **Soundness of the lowering, for every valuation and every Core state whose
registers agree with it.** The outcome of the region determines the outcome of
the lowered term as `CoreOutcome` says. -/
theorem lowerStep_sound {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (φ : PhiEnv Φ)
    (reg : StepRegion rv64SailSig Unit) (term : Term stdAlgSig Φ [] 0 0 .unit .pub)
    (v : rv64SailSig.Val) (st : MachineState)
    (hc : lowerStep v.pc reg = some term) (hr : CoreRegsRel v st) :
    CoreOutcome st (evalStepRegion reg v).1 (evalSem φ .nil st term).1 := by
  unfold lowerStep at hc
  split at hc
  · rename_i hl
    cases hc
    rw [evalSem_snapPrologue]
    exact compileRegion_sound v reg [] φ st hr hl [] [] 0 0 true
  · cases hc

/-- A step of the byte-decoded machine is a run of the lowered term. -/
theorem lowerStep_next {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (φ : PhiEnv Φ)
    (reg : StepRegion rv64SailSig Unit) (term : Term stdAlgSig Φ [] 0 0 .unit .pub)
    (v v' : rv64SailSig.Val) (obs : IsaStepObs Rv64Word) (st : MachineState)
    (hc : lowerStep v.pc reg = some term) (hr : CoreRegsRel v st)
    (hs : evalStepRegion reg v = (.next v', obs)) :
    ∃ regs' tr,
      (evalSem φ .nil st term).1 =
        .ok () { st with pc := v'.pc, regs := regs', transcript := tr } ∧
      (∀ r, regs' (sailRegIdx r) = v'.regs r) ∧ (∀ i, 50 ≤ i → regs' i = st.regs i) := by
  have h := lowerStep_sound φ reg term v st hc hr
  rw [hs] at h
  exact h

/-- An architectural fault of the region, other than meter exhaustion, is a
capability trap of the lowered term with the registers and program counter of
the entry state. -/
theorem lowerStep_fault {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} (φ : PhiEnv Φ)
    (reg : StepRegion rv64SailSig Unit) (term : Term stdAlgSig Φ [] 0 0 .unit .pub)
    (v : rv64SailSig.Val) (obs : IsaStepObs Rv64Word) (st : MachineState) (code : Nat)
    (hc : lowerStep v.pc reg = some term) (hr : CoreRegsRel v st)
    (hs : evalStepRegion reg v = (.fault code, obs)) (hcode : code ≠ faultOutOfMeter) :
    ∃ tr, (evalSem φ .nil st term).1 = .trapped .capFault { st with transcript := tr } := by
  have h := lowerStep_sound φ reg term v st hc hr
  rw [hs] at h
  exact h.resolve_left hcode

/-- The same for an instruction fetched and executed by the reference machine. -/
theorem lowerTableStep_next (s s' : Rv64SailState) (op : Rv64SailInstr) (st : MachineState)
    (term : Term stdAlgSig [] [] 0 0 .unit .pub)
    (hc : lowerStep s.pc (rv64SailSem op) = some term)
    (hf : rv64SailFetch s = some op) (hstep : rv64SailRefStep s = .next s')
    (hr : CoreRegsRel (rv64SailEnc s) st) :
    ∃ regs' tr,
      (evalSem .nil .nil st term).1 =
        .ok () { st with pc := s'.pc, regs := regs', transcript := tr } ∧
      (∀ r, regs' (sailRegIdx r) = (rv64SailEnc s').regs r) ∧
      (∀ i, 50 ≤ i → regs' i = st.regs i) := by
  have h := rv64SailTable.sound s op hf
  change (rv64SailRefStep s).mapState rv64SailEnc =
    (evalStepRegion (rv64SailSem op) (rv64SailEnc s)).1 at h
  rw [hstep] at h
  exact lowerStep_next .nil (rv64SailSem op) term (rv64SailEnc s) (rv64SailEnc s')
    (evalStepRegion (rv64SailSem op) (rv64SailEnc s)).2 st hc hr (Prod.ext h.symm rfl)

end Aurora.Mounts.Rv64SailMount
end
