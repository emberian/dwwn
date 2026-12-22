module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.TableAndRefinement

/-!
# Core expressions for the word operators of the RV64 table

Core words have addition, subtraction, multiplication, XOR, AND and an unsigned
comparison. Every operator of the mounted table except division, remainder and
the high halves of a product is written here as a Core program over those, with
its operands in persistent slots. Each program is proved to return the table's
value, leave the machine state alone and stop.

There is no Core shift. A right shift by `s` is a bounded loop (`extractT`) that
walks a one-bit mask from bit `s` upward and adds the matching power of two to
an accumulator, so its size does not depend on `s`. A left shift is a product
with a power of two. The 32-bit forms compute on 64 bits and sign-extend with
one mask, one XOR and one subtraction.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount.Core

open Aurora.Core Aurora.Lift Aul4
open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv PhiVar
  Expr Term BvBinOp evalExpr evalSem mkEntryVal splitDeltaEnv lookupPhi MachineState)

/-! ## Contexts that every subterm may read -/

abbrev Ports := List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)
abbrev Slots := List (BindEntry stdAlgSig)

/-- A context whose entries can all be dropped or copied. -/
structure Shared (Δ : Slots) where
  unused : UnusedCtx Δ
  split : SplitCtx Δ Δ Δ
  env : ∀ δ : DeltaEnv Δ, splitDeltaEnv split δ = (δ, δ)

namespace Shared

def nil : Shared [] := ⟨.nil, .nil, fun δ => by cases δ; rfl⟩

def cons (ty : Syntax.Ty stdAlgSig) {Δ : Slots} (s : Shared Δ) :
    Shared (⟨ty, .omega, .pub⟩ :: Δ) where
  unused := .cons rfl s.unused
  split := .cons (by decide) (by decide) s.split
  env := by
    intro δ
    cases δ with
    | cons v rest =>
      simp only [splitDeltaEnv, s.env rest]
      rfl

/-- A slot whose supply is spent. -/
def spent (ty : Syntax.Ty stdAlgSig) {Δ : Slots} (s : Shared Δ) :
    Shared (⟨ty, .zero, .pub⟩ :: Δ) where
  unused := .cons rfl s.unused
  split := .cons (by decide) (by decide) s.split
  env := by
    intro δ
    cases δ with
    | cons v rest =>
      simp only [splitDeltaEnv, s.env rest]
      rfl

def omega : (n : Nat) → Shared (omegaCtx n)
  | 0 => nil
  | n + 1 => cons (.word 64) (omega n)

end Shared

abbrev PVar (Φ : Ports) := PhiVar Φ (.word 64) .pub
abbrev WExpr (Φ : Ports) (Δ : Slots) := Expr stdAlgSig Φ Δ (.word 64) .pub
abbrev Prog (Φ : Ports) (Δ : Slots) (ty : Syntax.Ty stdAlgSig) := Term stdAlgSig Φ Δ 0 0 ty .pub
abbrev WProg (Φ : Ports) (Δ : Slots) := Prog Φ Δ (.word 64)

/-- The outcome of a run, without its observation. -/
abbrev outcome {Φ : Ports} {Δ : Slots} {ty : Syntax.Ty stdAlgSig} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st : MachineState) (t : Prog Φ Δ ty) : Syntax.StepOutcome ty.denote :=
  (evalSem φ δ st t).1

section Terms

variable {Φ : Ports} {Δ : Slots} (s : Shared Δ) {ty : Syntax.Ty stdAlgSig}

def eVar (v : PVar Φ) : WExpr Φ Δ := .phiVar v s.unused
def eLit (w : BitVec 64) : WExpr Φ Δ := .litWord w s.unused
def eBin (op : BvBinOp) (a b : WExpr Φ Δ) : WExpr Φ Δ := .bvBin op s.split a b

/-- `a ||| b` as `(a &&& ~~~b) ^^^ b`. -/
def eOr (a b : WExpr Φ Δ) : WExpr Φ Δ :=
  eBin s .bitXor (eBin s .bitAnd a (eBin s .bitXor b (eLit s (BitVec.allOnes 64)))) b

def eUlt (a b : WExpr Φ Δ) : Expr stdAlgSig Φ Δ .bool .pub := .bvUlt s.split a b

def ret (e : WExpr Φ Δ) : WProg Φ Δ := .ret (Nat.le_refl 0) e

/-- Run `a` and give its value the first persistent slot of `b`. -/
def bind {tx : Syntax.Ty stdAlgSig} (a : Prog Φ Δ tx) (b : Prog ((tx, .pub) :: Φ) Δ ty) :
    Prog Φ Δ ty := .letPhi s.split a b

/-- A branch on a public condition. -/
def mux (c : Expr stdAlgSig Φ Δ .bool .pub) (t e : Prog Φ Δ ty) : Prog Φ Δ ty :=
  .gammaMux (secCond := .pub) s.split c t e

/-- The trap every faulting leaf lowers to. -/
def capFail (e : Expr stdAlgSig Φ Δ ty .pub) : Prog Φ Δ ty :=
  .specCapCheck 1 1 s.split (.litCap ⟨0, 0, 0, 0, 0⟩ s.unused) (.ret (Nat.le_refl 0) e)

variable (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)

theorem eVar_eval (v : PVar Φ) : evalExpr φ δ (eVar s v) = lookupPhi φ v := rfl
theorem eLit_eval (w : BitVec 64) : evalExpr φ δ (eLit s w : WExpr Φ Δ) = w := rfl

theorem eBin_eval (op : BvBinOp) (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s op a b) = Syntax.evalBvBin op (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eBin, evalExpr, s.env]
  rfl

theorem eAdd_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s .add a b) =
      @HAdd.hAdd (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  eBin_eval s φ δ .add a b

theorem eSub_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s .sub a b) =
      @HSub.hSub (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  eBin_eval s φ δ .sub a b

theorem eMul_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s .mul a b) =
      @HMul.hMul (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  eBin_eval s φ δ .mul a b

theorem eXor_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s .bitXor a b) =
      @HXor.hXor (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  (eBin_eval s φ δ .bitXor a b).trans (Syntax.evalBvBin_bitXor _ _)

theorem eAnd_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eBin s .bitAnd a b) =
      @HAnd.hAnd (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) :=
  (eBin_eval s φ δ .bitAnd a b).trans (Syntax.evalBvBin_bitAnd _ _)

private theorem or_via_xor (a b : BitVec 64) :
    (a &&& (b ^^^ BitVec.allOnes 64)) ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_allOnes,
    hi, decide_true]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem eOr_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eOr s a b) =
      @HOr.hOr (BitVec 64) (BitVec 64) (BitVec 64) _ (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eOr, eXor_eval, eAnd_eval, eLit_eval]
  exact or_via_xor _ _

theorem eUlt_eval (a b : WExpr Φ Δ) :
    evalExpr φ δ (eUlt s a b) = BitVec.ult (evalExpr φ δ a) (evalExpr φ δ b) := by
  simp only [eUlt, evalExpr, s.env]
  rfl

theorem ret_eval (e : WExpr Φ Δ) : outcome φ δ st (ret e) = .ok (evalExpr φ δ e) st := rfl

theorem bind_ok {tx : Syntax.Ty stdAlgSig} (a : Prog Φ Δ tx) (b : Prog ((tx, .pub) :: Φ) Δ ty)
    (w : tx.denote) (st' : MachineState) (h : outcome φ δ st a = .ok w st') :
    outcome φ δ st (bind s a b) = outcome (PhiEnv.cons (ty := tx) (sec := .pub) w φ) δ st' b := by
  unfold outcome at h ⊢
  simp only [bind, evalSem, s.env]
  rw [h]

theorem bind_trap {tx : Syntax.Ty stdAlgSig} (a : Prog Φ Δ tx) (b : Prog ((tx, .pub) :: Φ) Δ ty)
    (r : Aurora.Prelude.TrapReason) (st' : MachineState) (h : outcome φ δ st a = .trapped r st') :
    outcome φ δ st (bind s a b) = .trapped r st' := by
  unfold outcome at h ⊢
  simp only [bind, evalSem, s.env]
  rw [h]

theorem mux_eval (c : Expr stdAlgSig Φ Δ .bool .pub) (t e : Prog Φ Δ ty) :
    outcome φ δ st (mux s c t e) =
      bif evalExpr φ δ c then outcome φ δ st t else outcome φ δ st e := by
  unfold outcome
  rw [mux, evalSem, s.env]
  dsimp only
  generalize evalExpr φ δ c = b
  change Bool at b
  cases b <;> rfl

theorem capFail_eval (e : Expr stdAlgSig Φ Δ ty .pub) :
    outcome φ δ st (capFail s e) = .trapped .capFault st := by
  unfold outcome
  simp only [capFail, evalSem, s.env, evalExpr]
  rfl

end Terms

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

/-! The table's comparisons over the one comparison Core has. -/

theorem evalPred_beq (a b : Rv64Word) :
    rv64SailSig.evalPred (.bop .beq) a b = (!a.ult b && !b.ult a) := beq_via_ult a b

theorem evalPred_blt (a b : Rv64Word) : rv64SailSig.evalPred (.bop .blt) a b =
    (a + 0x8000000000000000#64).ult (b + 0x8000000000000000#64) := slt_via_add a b

theorem evalPred_testBit (a b : Rv64Word) (bit : Nat) (h : bit < 64) :
    rv64SailSig.evalPred (.testBit bit) a b = (0#64).ult (a &&& BitVec.twoPow 64 bit) :=
  testBit_via_and a bit h

theorem evalPred_aligned4 (a b : Rv64Word) :
    rv64SailSig.evalPred .aligned4Pred a b = !(0#64).ult (a &&& 3#64) := aligned4_via_and a

theorem evalOp2_or (a b : Rv64Word) :
    rv64SailSig.evalOp2 (.rop .or) a b = (a &&& (b ^^^ BitVec.allOnes 64)) ^^^ b :=
  (or_via_xor a b).symm

/-- Comparison operators the lowering accepts. -/
def lowerablePred : Rv64SailPredOp → Bool
  | .testBit bit => decide (bit < 64)
  | _ => true

section Preds

variable {Φ : Ports} {Δ : Slots} (s : Shared Δ) {ty : Syntax.Ty stdAlgSig}

/-- Select between two programs by a table comparison. -/
def predMux (op : Rv64SailPredOp) (a b : WExpr Φ Δ) (t e : Prog Φ Δ ty) : Prog Φ Δ ty :=
  match op with
  | .bop .beq => mux s (eUlt s a b) e (mux s (eUlt s b a) e t)
  | .bop .bne => mux s (eUlt s a b) t (mux s (eUlt s b a) t e)
  | .bop .blt =>
    mux s (eUlt s (eBin s .add a (eLit s 0x8000000000000000#64))
      (eBin s .add b (eLit s 0x8000000000000000#64))) t e
  | .bop .bge =>
    mux s (eUlt s (eBin s .add a (eLit s 0x8000000000000000#64))
      (eBin s .add b (eLit s 0x8000000000000000#64))) e t
  | .bop .bltu => mux s (eUlt s a b) t e
  | .bop .bgeu => mux s (eUlt s a b) e t
  | .testBit bit => mux s (eUlt s (eLit s 0#64) (eBin s .bitAnd a (eLit s (BitVec.twoPow 64 bit)))) t e
  | .aligned4Pred => mux s (eUlt s (eLit s 0#64) (eBin s .bitAnd a (eLit s 3#64))) e t

theorem predMux_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (op : Rv64SailPredOp) (h : lowerablePred op = true) (a b : WExpr Φ Δ) (t e : Prog Φ Δ ty) :
    outcome φ δ st (predMux s op a b t e) =
      if rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b) then outcome φ δ st t
      else outcome φ δ st e := by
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

/-- Equality test in the form used below. -/
theorem eqMux_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (a b : WExpr Φ Δ)
    (x y : BitVec 64) (ha : evalExpr φ δ a = x) (hb : evalExpr φ δ b = y) (t e : Prog Φ Δ ty) :
    outcome φ δ st (predMux s (.bop .beq) a b t e) =
      if x = y then outcome φ δ st t else outcome φ δ st e := by
  rw [predMux_eval s φ δ st (.bop .beq) rfl, ha, hb]
  change (if (x == y) = true then _ else _) = _
  simp only [beq_iff_eq]

/-- Return one of two pure expressions. -/
def sel (op : Rv64SailPredOp) (a b x y : WExpr Φ Δ) : WProg Φ Δ := predMux s op a b (ret x) (ret y)

theorem sel_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (op : Rv64SailPredOp) (h : lowerablePred op = true) (a b x y : WExpr Φ Δ) :
    outcome φ δ st (sel s op a b x y) =
      .ok (if rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b) then evalExpr φ δ x
        else evalExpr φ δ y) st := by
  rw [sel, predMux_eval s φ δ st op h]
  cases rv64SailSig.evalPred op (evalExpr φ δ a) (evalExpr φ δ b) <;> rfl

end Preds

/-! ## Bit fields by a bounded loop -/

section Loop

abbrev loopTy : Syntax.Ty stdAlgSig := .prod (.word 64) (.prod (.word 64) (.word 64))

/-- One loop state: probe mask, output mask, accumulator. -/
abbrev loopCtx : Slots :=
  [⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .pub⟩,
    ⟨.prod (.word 64) (.word 64), .omega, .pub⟩, ⟨loopTy, .zero, .pub⟩]

def loopShared : Shared loopCtx :=
  .cons _ (.cons _ (.cons _ (.cons _ (.spent _ .nil))))

variable {Φ : Ports}

def outMask : WExpr Φ loopCtx :=
  .deltaVar (.here rfl rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
def accum : WExpr Φ loopCtx :=
  .deltaVar (.there rfl (.here rfl rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
def probe : WExpr Φ loopCtx :=
  .deltaVar (.there rfl (.there rfl (.here rfl rfl (.cons rfl (.cons rfl .nil)))))

def dbl (e : WExpr Φ loopCtx) : WExpr Φ loopCtx := eBin loopShared .add e e

def loopNext (acc : WExpr Φ loopCtx) : Prog Φ loopCtx (.sum loopTy (.word 64)) :=
  .ret (Nat.le_refl 0) (.inl (.pair loopShared.split (dbl probe)
    (.pair loopShared.split (dbl outMask) acc)))

/-- Test one bit of `x`. The loop ends when the probe mask reaches `hi`. -/
def loopBody (x hi : PVar Φ) : Prog Φ loopCtx (.sum loopTy (.word 64)) :=
  predMux loopShared (.bop .beq) probe (eVar loopShared hi)
    (.ret (Nat.le_refl 0) (.inr accum))
    (predMux loopShared (.bop .beq) (eBin loopShared .bitAnd (eVar loopShared x) probe)
      (eLit loopShared 0#64) (loopNext accum)
      (loopNext (eBin loopShared .add accum outMask)))

def loopStep (x hi : PVar Φ) : Prog Φ [⟨loopTy, .lin, .pub⟩] (.sum loopTy (.word 64)) :=
  .letPair .omega .omega (by decide) (by decide)
    (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
    (.deltaVar (.here rfl rfl .nil))
    (.letPair .omega .omega (by decide) (by decide)
      (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
        (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
          (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)))
      (.deltaVar (.there rfl (.here rfl rfl (.cons rfl .nil))))
      (loopBody x hi))

/-- The bits of `x` from mask `lo` up to but excluding mask `hi`, moved to bit zero. -/
def extractT {Δ : Slots} (s : Shared Δ) (x lo hi : PVar Φ) : WProg Φ Δ :=
  .thetaLoop (phaseStride := 0) 65 s.split
    (.pair s.split (eVar s lo) (.pair s.split (eLit s 1#64) (eLit s 0#64)))
    (loopStep x hi)
    (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl s.unused)))

def loopEnv (m o a : BitVec 64) : DeltaEnv loopCtx :=
  .cons (mkEntryVal (ty := .word 64) (sec := .pub) .omega o)
    (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .omega a)
      (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .omega m)
        (.cons (mkEntryVal (ty := .prod (.word 64) (.word 64)) (sec := .pub) .omega (o, a))
          (.cons () .nil))))

/-- One iteration on values: stop at mask `H`, or test bit `m` of `X`. -/
def loopResult (X H m o a : BitVec 64) : (BitVec 64 × BitVec 64 × BitVec 64) ⊕ BitVec 64 :=
  if m = H then .inr a else .inl (m + m, o + o, if X &&& m = 0#64 then a else a + o)

theorem loopBody_eval (φ : PhiEnv Φ) (st : MachineState) (x hi : PVar Φ) (m o a X H : BitVec 64)
    (hx : lookupPhi φ x = X) (hh : lookupPhi φ hi = H) :
    outcome φ (loopEnv m o a) st (loopBody x hi) =
      .ok (loopResult X H m o a) st := by
  rw [loopBody, eqMux_eval loopShared φ _ st _ _ m H rfl ((eVar_eval loopShared φ _ hi).trans hh),
    eqMux_eval loopShared φ _ st _ _
      (X &&& m) 0#64 ((eAnd_eval loopShared φ (loopEnv m o a) (eVar loopShared x) probe).trans
        (congrArg (fun w : BitVec 64 => w &&& m) hx)) rfl]
  have next (e : WExpr Φ loopCtx) (w : BitVec 64) (h : evalExpr φ (loopEnv m o a) e = w) :
      outcome φ (loopEnv m o a) st (loopNext e) = .ok (.inl (m + m, o + o, w)) st := by
    subst h
    rfl
  rw [next accum a rfl, next _ (a + o) (eAdd_eval loopShared φ _ _ _)]
  unfold loopResult
  split
  · rfl
  · split <;> rfl

theorem loopStep_eval (φ : PhiEnv Φ) (st : MachineState) (x hi : PVar Φ) (m o a X H : BitVec 64)
    (hx : lookupPhi φ x = X) (hh : lookupPhi φ hi = H) :
    outcome φ (.cons (mkEntryVal (ty := loopTy) (sec := .pub) .lin (m, o, a)) .nil) st
        (loopStep x hi) =
      .ok (loopResult X H m o a) st :=
  (show outcome φ (.cons (mkEntryVal (ty := loopTy) (sec := .pub) .lin (m, o, a)) .nil) st
      (loopStep x hi) = outcome φ (loopEnv m o a) st (loopBody x hi) from rfl).trans
    (loopBody_eval φ st x hi m o a X H hx hh)

private theorem mask_step (k : Nat) :
    BitVec.ofNat 64 (2^k) + BitVec.ofNat 64 (2^k) = BitVec.ofNat 64 (2^(k+1)) := by
  rw [← BitVec.ofNat_add, Nat.pow_succ, Nat.mul_two]

private theorem mask_ne (i n : Nat) (hi : i < n) (hn : n ≤ 64) :
    BitVec.ofNat 64 (2^i) ≠ BitVec.ofNat 64 (2^n) := by
  intro h
  have h := congrArg BitVec.toNat h
  have small : 2^i < 2^64 := Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le hi hn)
  have pos : 0 < 2^i := Nat.pow_pos (by decide)
  have lt : 2^i < 2^n := Nat.pow_lt_pow_right (by decide) hi
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
  rcases Nat.lt_or_eq_of_le hn with l | rfl
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) l)] at h
    omega
  · rw [Nat.mod_self] at h
    omega

private theorem mask_test (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2^k) = 0#64) ↔ x.toNat / 2^k % 2 = 0 := by
  have e : BitVec.ofNat 64 (2^k) = BitVec.twoPow 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow]
  have bit : x.getLsbD k = decide (x.toNat / 2^k % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [e, BitVec.and_twoPow, bit]
  by_cases h : x.toNat / 2^k % 2 = 1
  · have ne : BitVec.twoPow 64 k ≠ 0#64 := by
      intro z
      have := congrArg BitVec.toNat z
      rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)] at this
      exact absurd this (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    simp only [h, decide_true, ↓reduceIte, ne, false_iff]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
    omega

private theorem field_step (X s j : Nat) :
    X / 2^s % 2^(j+1) = X / 2^s % 2^j + 2^j * (X / 2^(s+j) % 2) := by
  rw [Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem loop_stop {A B C : Type}
    (f : A → MachineState → Syntax.StepOutcome (A ⊕ B) × Aurora.Prelude.StepObs)
    (c : B → MachineState → Syntax.StepOutcome C × Aurora.Prelude.StepObs)
    (k : Nat) (a : A) (w : B) (st st' : MachineState) (h : (f a st).1 = .ok (.inr w) st') :
    (Syntax.runThetaLoop f c (k+1) a st).1 = (c w st').1 := by
  rw [Syntax.runThetaLoop]
  cases hf : f a st with
  | mk o b =>
    rw [hf] at h
    subst h
    rfl

private theorem loop_go {A B C : Type}
    (f : A → MachineState → Syntax.StepOutcome (A ⊕ B) × Aurora.Prelude.StepObs)
    (c : B → MachineState → Syntax.StepOutcome C × Aurora.Prelude.StepObs)
    (k : Nat) (a a' : A) (st st' : MachineState) (h : (f a st).1 = .ok (.inl a') st') :
    (Syntax.runThetaLoop f c (k+1) a st).1 = (Syntax.runThetaLoop f c k a' st').1 := by
  rw [Syntax.runThetaLoop]
  cases hf : f a st with
  | mk o b =>
    rw [hf] at h
    subst h
    rfl

private theorem loop_run (φ : PhiEnv Φ) (st : MachineState) (x hi : PVar Φ) (b n : Nat)
    (fits : b + n ≤ 64) (hhi : lookupPhi φ hi = BitVec.ofNat 64 (2^(b+n)))
    (X : BitVec 64) (hx : lookupPhi φ x = X)
    (cont : BitVec 64 → MachineState → Syntax.StepOutcome (BitVec 64) × Aurora.Prelude.StepObs)
    (hcont : ∀ w t, (cont w t).1 = .ok w t) :
    ∀ (r j extra : Nat), j + r = n →
      (Syntax.runThetaLoop
        (fun acc cur => evalSem φ (.cons (mkEntryVal (ty := loopTy) (sec := .pub) .lin acc) .nil)
          cur (loopStep x hi)) cont (r + 1 + extra)
        (BitVec.ofNat 64 (2^(b+j)), BitVec.ofNat 64 (2^j),
          BitVec.ofNat 64 (X.toNat / 2^b % 2^j)) st).1 =
        .ok (BitVec.ofNat 64 (X.toNat / 2^b % 2^n)) st := by
  intro r
  induction r with
  | zero =>
    intro j extra hj
    obtain rfl : j = n := by omega
    have e : 0 + 1 + extra = extra + 1 := by omega
    have h := loopStep_eval φ st x hi (BitVec.ofNat 64 (2^(b+j))) (BitVec.ofNat 64 (2^j))
      (BitVec.ofNat 64 (X.toNat / 2^b % 2^j)) X _ hx hhi
    rw [loopResult, ite_eq_left rfl] at h
    rw [e]
    exact (loop_stop _ cont extra _ _ st st h).trans (hcont _ _)
  | succ r ih =>
    intro j extra hj
    have e : r + 1 + 1 + extra = (r + 1 + extra) + 1 := by omega
    have h := loopStep_eval φ st x hi (BitVec.ofNat 64 (2^(b+j))) (BitVec.ofNat 64 (2^j))
      (BitVec.ofNat 64 (X.toNat / 2^b % 2^j)) X _ hx hhi
    rw [loopResult, ite_eq_right (mask_ne (b+j) (b+n) (by omega) fits)] at h
    have acc : (if X &&& BitVec.ofNat 64 (2^(b+j)) = 0#64 then BitVec.ofNat 64 (X.toNat / 2^b % 2^j)
        else BitVec.ofNat 64 (X.toNat / 2^b % 2^j) + BitVec.ofNat 64 (2^j)) =
        BitVec.ofNat 64 (X.toNat / 2^b % 2^(j+1)) := by
      rw [field_step]
      by_cases z : X.toNat / 2^(b+j) % 2 = 0
      · rw [ite_eq_left ((mask_test X (b+j) (by omega)).mpr z), z, Nat.mul_zero, Nat.add_zero]
      · have one : X.toNat / 2^(b+j) % 2 = 1 := by omega
        rw [ite_eq_right (fun h => z ((mask_test X (b+j) (by omega)).mp h)), one, Nat.mul_one,
          BitVec.ofNat_add]
    rw [acc, mask_step, mask_step] at h
    rw [e]
    exact (loop_go _ cont (r + 1 + extra) _ _ st st h).trans (ih (j+1) extra (by omega))

/-- The loop returns bits `b .. b + n - 1` of `x`. -/
theorem extractT_eval {Δ : Slots} (s : Shared Δ) (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st : MachineState) (x lo hi : PVar Φ) (X : BitVec 64) (hx : lookupPhi φ x = X)
    (b n : Nat) (fits : b + n ≤ 64) (hlo : lookupPhi φ lo = BitVec.ofNat 64 (2^b))
    (hhi : lookupPhi φ hi = BitVec.ofNat 64 (2^(b+n))) :
    outcome φ δ st (extractT s x lo hi) = .ok (BitVec.ofNat 64 (X.toNat / 2^b % 2^n)) st := by
  unfold outcome extractT
  simp only [evalSem, s.env, Syntax.runStridedThetaLoop]
  have run := loop_run φ st x hi b n fits hhi X hx
    (fun w t => evalSem φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin w) δ) t
      (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl s.unused)) :
        WProg Φ (⟨.word 64, .lin, .pub⟩ :: Δ)))
    (fun _ _ => rfl) n 0 (64 - n) (Nat.zero_add n)
  have f : n + 1 + (64 - n) = 65 := by omega
  rw [f, Nat.add_zero, Nat.pow_zero, Nat.mod_one] at run
  have init : (evalExpr φ δ (.pair s.split (eVar s lo) (.pair s.split (eLit s 1#64) (eLit s 0#64))) :
      BitVec 64 × BitVec 64 × BitVec 64) = (BitVec.ofNat 64 (2^b), 1#64, 0#64) := by
    simp only [evalExpr, s.env]
    exact congrArg (fun w : BitVec 64 => (w, 1#64, 0#64)) hlo
  refine Eq.trans ?_ run
  exact congrArg (fun i => (Syntax.runThetaLoop _ _ 65 i st).1) init

end Loop

/-! ## Word operators -/

/-- The program returns `w` and leaves the machine state as it found it. -/
def Runs {Φ : Ports} {Δ : Slots} (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : WProg Φ Δ) (w : BitVec 64) : Prop := outcome φ δ st t = .ok w st

/-- Extend the persistent environment with one word. -/
abbrev push {Φ : Ports} (φ : PhiEnv Φ) (w : BitVec 64) : PhiEnv ((.word 64, .pub) :: Φ) :=
  PhiEnv.cons (ty := .word 64) (sec := .pub) w φ

abbrev top {Φ : Ports} : PVar ((.word 64, .pub) :: Φ) := .here rfl

section Values

private theorem field_shr (X : BitVec 64) (m : Nat) (h : m < 64) :
    BitVec.ofNat 64 (X.toNat / 2^m % 2^(64-m)) = X >>> m := by
  apply BitVec.eq_of_toNat_eq
  have split : 2^64 = 2^m * 2^(64-m) := by rw [← Nat.pow_add]; congr 1; omega
  have lt : X.toNat / 2^m < 2^(64-m) := by
    apply Nat.div_lt_of_lt_mul
    rw [← split]
    exact X.isLt
  rw [Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) X.isLt)]

private theorem shl_mul (a : BitVec 64) (m : Nat) : a * BitVec.ofNat 64 (2^m) = a <<< m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod_mod]

/-- Sign extension of the low `n` bits, by a mask and two constants. -/
private theorem sext_mask (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32) (w : BitVec 64) :
    ((w + BitVec.ofNat 64 (2^(n-1))) &&& BitVec.ofNat 64 (2^n - 1)) - BitVec.ofNat 64 (2^(n-1)) =
      (w.setWidth n).signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_add]
  rcases hn with rfl | rfl | rfl <;>
    simp only [BitVec.toNat_ofNat, BitVec.msb_eq_decide, BitVec.toNat_setWidth, decide_eq_true_eq] <;>
    rw [show ∀ k, k < 64 → (2^k - 1) % 2^64 = 2^k - 1 from fun k hk =>
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)),
      Nat.and_two_pow_sub_one_eq_mod] <;>
    first | omega | (split <;> omega)

private theorem sext_lo32 (w : BitVec 64) :
    ((w + 0x80000000#64) &&& 0xffffffff#64) - 0x80000000#64 = sext32 (lo32 w) :=
  sext_mask 32 (.inr (.inr rfl)) w

private theorem lo32_add (a b : BitVec 64) : lo32 (a + b) = lo32 a + lo32 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

private theorem lo32_sub (a b : BitVec 64) : lo32 (a - b) = lo32 a - lo32 b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

private theorem lo32_mul (a b : BitVec 64) : lo32 (a * b) = lo32 a * lo32 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), ← Nat.mul_mod]

private theorem lo32_shl (a : BitVec 64) (m : Nat) :
    lo32 (a * BitVec.ofNat 64 (2^m)) = lo32 a <<< m := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_mod_mod, Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), Nat.mod_mul_mod]

private theorem lo32_shr (a : BitVec 64) (m : Nat) :
    lo32 ((a &&& 0xffffffff#64) >>> m) = lo32 a >>> m := by
  have mask : (a &&& 0xffffffff#64).toNat = a.toNat % 2^32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 32
  apply BitVec.eq_of_toNat_eq
  rw [lo32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, mask, BitVec.toNat_ushiftRight,
    lo32, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))

private theorem sext_sar (a : BitVec 32) (m : Nat) :
    (sext32 a).sshiftRight m = sext32 (a.sshiftRight m) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, sext32, sext32, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sshiftRight]

private theorem sar_flip (x : BitVec 64) (m : Nat) :
    let f := if x.slt 0#64 then BitVec.allOnes 64 else 0#64
    ((x ^^^ f) >>> m) ^^^ f = x.sshiftRight m := by
  have h : x.slt 0#64 = x.msb := by
    rw [BitVec.slt_zero_eq_msb]
  rw [h]
  cases hm : x.msb with
  | true =>
    simp only [↓reduceIte, BitVec.xor_allOnes]
    exact (BitVec.sshiftRight_eq_of_msb_true hm).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    exact (BitVec.sshiftRight_eq_of_msb_false hm).symm

end Values

section Ops

variable {Φ : Ports} {Δ : Slots} (s : Shared Δ)

theorem runs_ret {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState} {e : WExpr Φ Δ}
    {w : BitVec 64} (h : evalExpr φ δ e = w) : Runs φ δ st (ret e) w := by
  subst h
  rfl

theorem top_val {φ : PhiEnv Φ} {w : BitVec 64} : lookupPhi (push φ w) top = w := rfl

theorem there_val {φ : PhiEnv Φ} {w A : BitVec 64} {v : PVar Φ} (h : lookupPhi φ v = A) :
    lookupPhi (push φ w) (.there v) = A :=
  (show lookupPhi (push φ w) (.there v) = lookupPhi φ v from rfl).trans h

theorem var_val {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {v : PVar Φ} {A : BitVec 64}
    (h : lookupPhi φ v = A) : evalExpr φ δ (eVar s v) = A := (eVar_eval s φ δ v).trans h

theorem lit_val {φ : PhiEnv Φ} {δ : DeltaEnv Δ} (w : BitVec 64) :
    evalExpr φ δ (eLit s w) = w := rfl

section Vals
variable {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {a b : WExpr Φ Δ} {A B : BitVec 64}
  (ha : evalExpr φ δ a = A) (hb : evalExpr φ δ b = B)
include ha hb
theorem add_val : evalExpr φ δ (eBin s .add a b) = A + B := by subst ha hb; exact eAdd_eval s φ δ a b
theorem sub_val : evalExpr φ δ (eBin s .sub a b) = A - B := by subst ha hb; exact eSub_eval s φ δ a b
theorem mul_val : evalExpr φ δ (eBin s .mul a b) = A * B := by subst ha hb; exact eMul_eval s φ δ a b
theorem xor_val : evalExpr φ δ (eBin s .bitXor a b) = A ^^^ B := by
  subst ha hb; exact eXor_eval s φ δ a b
theorem and_val : evalExpr φ δ (eBin s .bitAnd a b) = A &&& B := by
  subst ha hb; exact eAnd_eval s φ δ a b
theorem or_val : evalExpr φ δ (eOr s a b) = A ||| B := by subst ha hb; exact eOr_eval s φ δ a b
end Vals

theorem runs_cast {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState} {t : WProg Φ Δ}
    {w w' : BitVec 64} (r : Runs φ δ st t w) (e : w = w') : Runs φ δ st t w' := e ▸ r

theorem runs_bind {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState} {a : WProg Φ Δ}
    {b : WProg ((.word 64, .pub) :: Φ) Δ} {w v : BitVec 64} (ha : Runs φ δ st a w)
    (hb : Runs (push φ w) δ st b v) : Runs φ δ st (bind s a b) v :=
  (bind_ok s φ δ st a b w st ha).trans hb

theorem runs_sel {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState}
    {op : Rv64SailPredOp} (h : lowerablePred op = true) {a b x y : WExpr Φ Δ}
    {va vb vx vy : BitVec 64} (ha : evalExpr φ δ a = va) (hb : evalExpr φ δ b = vb)
    (hx : evalExpr φ δ x = vx) (hy : evalExpr φ δ y = vy) :
    Runs φ δ st (sel s op a b x y) (if rv64SailSig.evalPred op va vb then vx else vy) := by
  subst ha hb hx hy
  exact sel_eval s φ δ st op h a b x y

/-- `2 ^ (c mod 2 ^ k)`. -/
def pow2T {Φ : Ports} : (k : Nat) → PVar Φ → WProg Φ Δ
  | 0, _ => ret (eLit s 1#64)
  | k + 1, c =>
    bind s (pow2T k c)
      (predMux s (.bop .beq) (eBin s .bitAnd (eVar s (.there c)) (eLit s (BitVec.ofNat 64 (2^k))))
        (eLit s 0#64) (ret (eVar s top))
        (ret (eBin s .mul (eVar s top) (eLit s (BitVec.ofNat 64 (2^(2^k)))))))

theorem pow2T_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) {c : PVar Φ}
    {C : BitVec 64} (hc : lookupPhi φ c = C) :
    (k : Nat) → k ≤ 64 → Runs φ δ st (pow2T s k c) (BitVec.ofNat 64 (2^(C.toNat % 2^k)))
  | 0, _ => by rw [Nat.pow_zero, Nat.mod_one]; exact runs_ret rfl
  | k + 1, hk => by
    refine runs_bind s (pow2T_runs δ st hc k (by omega)) ?_
    unfold Runs
    rw [eqMux_eval s _ δ st _ _ (C &&& BitVec.ofNat 64 (2^k)) 0#64
      (and_val s (var_val s (there_val hc)) (lit_val s _)) (lit_val s _)]
    have step : C.toNat % 2^(k+1) = C.toNat % 2^k + 2^k * (C.toNat / 2^k % 2) := Nat.mod_pow_succ
    by_cases z : C.toNat / 2^k % 2 = 0
    · rw [ite_eq_left ((mask_test C k (by omega)).mpr z), step, z, Nat.mul_zero, Nat.add_zero]
      exact runs_ret rfl
    · have one : C.toNat / 2^k % 2 = 1 := by omega
      rw [ite_eq_right (fun h => z ((mask_test C k (by omega)).mp h)), step, one, Nat.mul_one,
        Nat.pow_add, BitVec.ofNat_mul]
      exact runs_ret (mul_val s (var_val s top_val) (lit_val s _))

def shlT (k : Nat) (a c : PVar Φ) : WProg Φ Δ :=
  bind s (pow2T s k c) (ret (eBin s .mul (eVar s (.there a)) (eVar s top)))

theorem shlT_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) {a c : PVar Φ}
    {A C : BitVec 64} (ha : lookupPhi φ a = A) (hc : lookupPhi φ c = C) (k : Nat) (hk : k ≤ 64) :
    Runs φ δ st (shlT s k a c) (A * BitVec.ofNat 64 (2^(C.toNat % 2^k))) := by
  refine runs_bind s (pow2T_runs s δ st hc k hk) (runs_ret (mul_val s (var_val s (there_val ha)) (var_val s top_val)))

def shrT (k : Nat) (x c : PVar Φ) : WProg Φ Δ :=
  bind s (pow2T s k c) (bind s (ret (eLit s 0#64)) (extractT s (.there (.there x)) (.there top) top))

theorem shrT_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) {x c : PVar Φ}
    {X C : BitVec 64} (hx : lookupPhi φ x = X) (hc : lookupPhi φ c = C) (k : Nat) (hk : k ≤ 6) :
    Runs φ δ st (shrT s k x c) (X >>> (C.toNat % 2^k)) := by
  have small : C.toNat % 2^k < 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.pow_le_pow_right (by decide) hk)
  refine runs_bind s (pow2T_runs s δ st hc k (by omega)) (runs_bind s (runs_ret rfl) ?_)
  rw [← field_shr X _ small]
  have top64 : (0#64 : BitVec 64) = BitVec.ofNat 64 (2^(C.toNat % 2^k + (64 - C.toNat % 2^k))) := by
    rw [show C.toNat % 2^k + (64 - C.toNat % 2^k) = 64 by omega]; rfl
  exact extractT_eval s _ δ st _ _ _ X (there_val (there_val hx)) (C.toNat % 2^k)
    (64 - C.toNat % 2^k) (by omega) (there_val top_val) (top_val.trans top64)

/-- Arithmetic shift: flip a negative operand, shift, flip back. -/
def sarT (k : Nat) (x c : PVar Φ) : WProg Φ Δ :=
  bind s (sel s (.bop .blt) (eVar s x) (eLit s 0#64) (eLit s (BitVec.allOnes 64)) (eLit s 0#64)) <|
  bind s (ret (eBin s .bitXor (eVar s (.there x)) (eVar s top))) <|
  bind s (shrT s k top (.there (.there c))) <|
  ret (eBin s .bitXor (eVar s top) (eVar s (.there (.there top))))

theorem sarT_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) {x c : PVar Φ}
    {X C : BitVec 64} (hx : lookupPhi φ x = X) (hc : lookupPhi φ c = C) (k : Nat) (hk : k ≤ 6) :
    Runs φ δ st (sarT s k x c) (X.sshiftRight (C.toNat % 2^k)) := by
  rw [← sar_flip]
  let f := if X.slt 0#64 then BitVec.allOnes 64 else 0#64
  have sign : Runs φ δ st (sel s (.bop .blt) (eVar s x) (eLit s 0#64) (eLit s (BitVec.allOnes 64))
      (eLit s 0#64)) f :=
    runs_sel s rfl (var_val s hx) (lit_val s _) (lit_val s _) (lit_val s _)
  exact runs_bind s sign (runs_bind s
    (runs_ret (xor_val s (var_val s (there_val hx)) (var_val s top_val)))
    (runs_bind s (shrT_runs s δ st top_val (there_val (there_val hc)) k hk)
      (runs_ret (xor_val s (var_val s top_val) (var_val s (there_val (there_val top_val)))))))

/-- Sign-extend the low `n` bits. -/
def sextE (n : Nat) (e : WExpr Φ Δ) : WExpr Φ Δ :=
  eBin s .sub (eBin s .bitAnd (eBin s .add e (eLit s (BitVec.ofNat 64 (2^(n-1)))))
    (eLit s (BitVec.ofNat 64 (2^n - 1)))) (eLit s (BitVec.ofNat 64 (2^(n-1))))

theorem sextE_eval {φ : PhiEnv Φ} {δ : DeltaEnv Δ} (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {e : WExpr Φ Δ} {w : BitVec 64} (h : evalExpr φ δ e = w) :
    evalExpr φ δ (sextE s n e) = (w.setWidth n).signExtend 64 := by
  exact (sub_val s (and_val s (add_val s h (lit_val s _)) (lit_val s _)) (lit_val s _)).trans
    (sext_mask n hn w)

/-- Run a program and sign-extend its low 32 bits. -/
def thenSext (t : WProg Φ Δ) : WProg Φ Δ := bind s t (ret (sextE s 32 (eVar s top)))

theorem thenSext_runs {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState} {t : WProg Φ Δ}
    {w : BitVec 64} (h : Runs φ δ st t w) : Runs φ δ st (thenSext s t) (sext32 (lo32 w)) :=
  runs_bind s h (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (var_val s top_val)))

/-- Supply a constant operand in a persistent slot. -/
def withLit (w : BitVec 64) (t : WProg ((.word 64, .pub) :: Φ) Δ) : WProg Φ Δ :=
  bind s (ret (eLit s w)) t

theorem runs_withLit {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {st : MachineState} {w v : BitVec 64}
    {t : WProg ((.word 64, .pub) :: Φ) Δ} (h : Runs (push φ w) δ st t v) :
    Runs φ δ st (withLit s w t) v := runs_bind s (runs_ret rfl) h

def op1T (op : Rv64SailOp1) (v : PVar Φ) : WProg Φ Δ :=
  let a : WExpr Φ Δ := eVar s v
  match op with
  | .vectorBase => ret (eBin s .bitAnd a (eLit s (~~~3#64)))
  | .add4 => ret (eBin s .add a (eLit s 4#64))
  | .addImm12 imm => ret (eBin s .add a (eLit s (imm.signExtend 64)))
  | .addImm13 imm => ret (eBin s .add a (eLit s (imm.signExtend 64)))
  | .addImm21 imm => ret (eBin s .add a (eLit s (imm.signExtend 64)))
  | .addUimm imm => ret (eBin s .add a (eLit s (uimm imm)))
  | .jalrTarget imm =>
    ret (eBin s .bitAnd (eBin s .add a (eLit s (imm.signExtend 64))) (eLit s (~~~1#64)))
  | .iop .addi imm => ret (eBin s .add a (eLit s (imm.signExtend 64)))
  | .iop .xori imm => ret (eBin s .bitXor a (eLit s (imm.signExtend 64)))
  | .iop .andi imm => ret (eBin s .bitAnd a (eLit s (imm.signExtend 64)))
  | .iop .ori imm => ret (eOr s a (eLit s (imm.signExtend 64)))
  | .iop .slti imm => sel s (.bop .blt) a (eLit s (imm.signExtend 64)) (eLit s 1#64) (eLit s 0#64)
  | .iop .sltiu imm => sel s (.bop .bltu) a (eLit s (imm.signExtend 64)) (eLit s 1#64) (eLit s 0#64)
  | .sop .slli sh => ret (eBin s .mul a (eLit s (BitVec.ofNat 64 (2^sh.toNat))))
  | .sop .srli sh => withLit s (sh.setWidth 64) (shrT s 6 (.there v) top)
  | .sop .srai sh => withLit s (sh.setWidth 64) (sarT s 6 (.there v) top)
  | .sopW .slli sh => ret (sextE s 32 (eBin s .mul a (eLit s (BitVec.ofNat 64 (2^sh.toNat)))))
  | .sopW .srli sh =>
    thenSext s (withLit s (sh.setWidth 64) (bind s
      (ret (eBin s .bitAnd (eVar s (.there v)) (eLit s 0xffffffff#64))) (shrT s 5 top (.there top))))
  | .sopW .srai sh =>
    withLit s (sh.setWidth 64) (bind s (ret (sextE s 32 (eVar s (.there v))))
      (sarT s 5 top (.there top)))
  | .addiw imm => ret (sextE s 32 (eBin s .add a (eLit s (imm.signExtend 64))))
  | .extractSpv => sel s (.testBit 7) a a (eLit s 1#64) (eLit s 0#64)
  | .extractSpp => sel s (.testBit 8) a a (eLit s 1#64) (eLit s 0#64)

private theorem amount (n : Nat) (hn : n ≤ 64) (sh : BitVec n) : (sh.setWidth 64).toNat % 2^n = sh.toNat := by
  have h := sh.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn)),
    Nat.mod_eq_of_lt h]

private theorem imm_lo32 (imm : BitVec 12) : lo32 (imm.signExtend 64) = imm.signExtend 32 :=
  BitVec.eq_of_toInt_eq (by
    rw [lo32, BitVec.toInt_setWidth, ← BitVec.toInt_bmod_cancel (w := 32) (imm.signExtend 32),
      BitVec.toInt_signExtend_of_le (by decide)]
    have wide := BitVec.toInt_signExtend_of_le (x := imm) (v := 64) (by decide)
    rw [BitVec.toInt_eq_toNat_cond] at wide
    have small := (imm.signExtend 64).isLt
    rw [Int.bmod_def, Int.bmod_def]
    have lo := BitVec.le_toInt imm
    have hi := BitVec.toInt_lt (x := imm)
    split at wide <;> omega)

/-- Every unary operator of the table is computed exactly. -/
theorem op1T_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) (op : Rv64SailOp1)
    {v : PVar Φ} {A : BitVec 64} (hv : lookupPhi φ v = A) :
    Runs φ δ st (op1T s op v) (rv64SailSig.evalOp1 op A) := by
  subst hv
  cases op with
  | vectorBase => exact runs_ret (eAnd_eval s φ δ _ _)
  | add4 | addImm12 | addImm13 | addImm21 | addUimm => exact runs_ret (eAdd_eval s φ δ _ _)
  | jalrTarget imm =>
    refine runs_ret ?_
    rw [eAnd_eval, eAdd_eval]
    rfl
  | iop o imm =>
    cases o with
    | addi => exact runs_ret (eAdd_eval s φ δ _ _)
    | xori => exact runs_ret (eXor_eval s φ δ _ _)
    | andi => exact runs_ret (eAnd_eval s φ δ _ _)
    | ori => exact runs_ret (eOr_eval s φ δ _ _)
    | slti | sltiu => exact runs_sel s rfl rfl rfl rfl rfl
  | sop o sh =>
    cases o with
    | slli => exact runs_ret ((eMul_eval s φ δ _ _).trans (shl_mul _ _))
    | srli =>
      have h := runs_withLit s (shrT_runs (φ := push φ (sh.setWidth 64)) s δ st
        (x := .there v) (c := top) (X := lookupPhi φ v) (C := sh.setWidth 64) rfl rfl 6 (Nat.le_refl 6))
      rw [amount 6 (by decide)] at h
      exact h
    | srai =>
      have h := runs_withLit s (sarT_runs (φ := push φ (sh.setWidth 64)) s δ st
        (x := .there v) (c := top) (X := lookupPhi φ v) (C := sh.setWidth 64) rfl rfl 6 (Nat.le_refl 6))
      rw [amount 6 (by decide)] at h
      exact h
  | sopW o sh =>
    cases o with
    | slli =>
      refine runs_ret ((sextE_eval s 32 (.inr (.inr rfl)) (eMul_eval s φ δ _ _)).trans ?_)
      exact congrArg sext32 (lo32_shl _ _)
    | srli =>
      have h := thenSext_runs (φ := φ) s (runs_withLit s (w := sh.setWidth 64) (runs_bind s
        (runs_ret (and_val s (var_val s (there_val (v := v) rfl)) (lit_val s 0xffffffff#64)))
        (shrT_runs s δ st top_val (there_val top_val) 5 (by decide))))
      rw [amount 5 (by decide)] at h
      exact runs_cast h (congrArg sext32 (lo32_shr _ _))
    | srai =>
      have h := runs_withLit (φ := φ) s (w := sh.setWidth 64) (runs_bind s
        (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (var_val s (there_val (v := v) rfl))))
        (sarT_runs s δ st top_val (there_val top_val) 5 (by decide)))
      rw [amount 5 (by decide)] at h
      exact runs_cast h (sext_sar _ _)
  | addiw imm =>
    refine runs_ret ((sextE_eval s 32 (.inr (.inr rfl)) (eAdd_eval s φ δ _ _)).trans ?_)
    exact congrArg sext32 ((lo32_add _ _).trans (congrArg (_ + ·) (imm_lo32 imm)))
  | extractSpv | extractSpp => exact runs_sel s rfl rfl rfl rfl rfl

/-- Set or clear the bits of `mask` in `a` according to whether `b` is zero. -/
def setMaskT (mask : Rv64Word) (a b : WExpr Φ Δ) : WProg Φ Δ :=
  sel s (.bop .beq) b (eLit s 0#64) (eBin s .bitAnd a (eLit s (~~~mask))) (eOr s a (eLit s mask))

theorem setMaskT_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) (mask : Rv64Word)
    {a b : WExpr Φ Δ} {A B : BitVec 64} (ha : evalExpr φ δ a = A) (hb : evalExpr φ δ b = B) :
    Runs φ δ st (setMaskT s mask a b) (setBitMask64 A mask (B != 0#64)) := by
  subst ha
  have h := runs_sel (st := st) s (op := .bop .beq) rfl hb (eLit_eval s φ δ 0#64)
    (eAnd_eval s φ δ a (eLit s (~~~mask))) (eOr_eval s φ δ a (eLit s mask))
  refine h.trans (congrArg (fun w => Aurora.Prelude.StepOutcome.ok w st) ?_)
  change (if (B == 0#64) = true then _ &&& ~~~mask else _ ||| mask) = _
  unfold setBitMask64
  cases hz : (B == 0#64) <;> simp [bne, hz]

/-- Binary operators with a lowering: all but division, remainder and the high
halves of a product. -/
def lowerableOp2 : Rv64SailOp2 → Bool
  | .mop .mul | .mwop .mulw => true
  | .mop _ | .mwop _ => false
  | _ => true

def op2T (op : Rv64SailOp2) (x y : PVar Φ) : WProg Φ Δ :=
  let a : WExpr Φ Δ := eVar s x
  let b : WExpr Φ Δ := eVar s y
  match op with
  | .rop .add => ret (eBin s .add a b)
  | .rop .sub => ret (eBin s .sub a b)
  | .rop .xor => ret (eBin s .bitXor a b)
  | .rop .and => ret (eBin s .bitAnd a b)
  | .rop .or | .bitOr => ret (eOr s a b)
  | .rop .slt => sel s (.bop .blt) a b (eLit s 1#64) (eLit s 0#64)
  | .rop .sltu => sel s (.bop .bltu) a b (eLit s 1#64) (eLit s 0#64)
  | .rop .sll => shlT s 6 x y
  | .rop .srl => shrT s 6 x y
  | .rop .sra => sarT s 6 x y
  | .rwop .addw => ret (sextE s 32 (eBin s .add a b))
  | .rwop .subw => ret (sextE s 32 (eBin s .sub a b))
  | .rwop .sllw => thenSext s (shlT s 5 x y)
  | .rwop .srlw =>
    thenSext s (bind s (ret (eBin s .bitAnd a (eLit s 0xffffffff#64))) (shrT s 5 top (.there y)))
  | .rwop .sraw => bind s (ret (sextE s 32 a)) (sarT s 5 top (.there y))
  | .mop .mul => ret (eBin s .mul a b)
  | .mwop .mulw => ret (sextE s 32 (eBin s .mul a b))
  | .ecallCause =>
    predMux s (.bop .beq) b (eLit s 3#64) (ret (eLit s 11#64))
      (predMux s (.bop .beq) b (eLit s 0#64) (ret (eLit s 8#64))
        (sel s (.bop .beq) a (eLit s 1#64) (eLit s 10#64) (eLit s 9#64)))
  | .setHstatSpv => setMaskT s hstatusSpvMask a b
  | .setHstatSpvp => setMaskT s hstatusSpvpMask a b
  | .setSstatSpp => setMaskT s sstatusSppMask a b
  | .mop _ | .mwop _ => ret (eLit s 0#64)

private theorem low_bits (b : BitVec 64) (n : Nat) : (b.extractLsb' 0 n).toNat = b.toNat % 2^n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem op2T_runs {φ : PhiEnv Φ} (δ : DeltaEnv Δ) (st : MachineState) (op : Rv64SailOp2)
    (h : lowerableOp2 op = true) {x y : PVar Φ} {A B : BitVec 64} (hx : lookupPhi φ x = A)
    (hy : lookupPhi φ y = B) : Runs φ δ st (op2T s op x y) (rv64SailSig.evalOp2 op A B) := by
  cases op with
  | rop o =>
    cases o with
    | sll =>
      refine runs_cast (shlT_runs s δ st hx hy 6 (by decide)) ((shl_mul _ _).trans ?_)
      rw [← low_bits]
      rfl
    | srl =>
      refine runs_cast (shrT_runs s δ st hx hy 6 (by decide)) ?_
      rw [← low_bits]
      rfl
    | sra =>
      refine runs_cast (sarT_runs s δ st hx hy 6 (by decide)) ?_
      rw [← low_bits]
      rfl
    | slt | sltu => exact runs_sel s rfl hx hy rfl rfl
    | add => exact runs_ret (add_val s hx hy)
    | sub => exact runs_ret (sub_val s hx hy)
    | xor => exact runs_ret (xor_val s hx hy)
    | or => exact runs_ret (or_val s hx hy)
    | and => exact runs_ret (and_val s hx hy)
  | rwop o =>
    cases o with
    | addw =>
      exact runs_cast (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (add_val s hx hy)))
        (congrArg sext32 (lo32_add _ _))
    | subw =>
      exact runs_cast (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (sub_val s hx hy)))
        (congrArg sext32 (lo32_sub _ _))
    | sllw =>
      refine runs_cast (thenSext_runs s (shlT_runs s δ st hx hy 5 (by decide))) (congrArg sext32 ?_)
      rw [lo32_shl, ← low_bits]
      rfl
    | srlw =>
      refine runs_cast (thenSext_runs s (runs_bind s (runs_ret (and_val s hx (lit_val s _)))
        (shrT_runs s δ st top_val (there_val hy) 5 (by decide)))) (congrArg sext32 ?_)
      refine (lo32_shr _ _).trans ?_
      rw [← low_bits]
      rfl
    | sraw =>
      refine runs_cast (runs_bind s (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) hx))
        (sarT_runs s δ st top_val (there_val hy) 5 (by decide))) ((sext_sar _ _).trans (congrArg sext32 ?_))
      rw [← low_bits]
      rfl
  | mop o =>
    cases o with
    | mul => exact runs_ret (mul_val s hx hy)
    | _ => cases h
  | mwop o =>
    cases o with
    | mulw =>
      exact runs_cast (runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (mul_val s hx hy)))
        (congrArg sext32 (lo32_mul _ _))
    | _ => cases h
  | bitOr => exact runs_ret (or_val s hx hy)
  | ecallCause =>
    unfold Runs op2T
    rw [eqMux_eval s φ δ st _ _ B 3#64 (var_val s hy) (lit_val s _),
      eqMux_eval s φ δ st _ _ B 0#64 (var_val s hy) (lit_val s _)]
    change _ = Aurora.Prelude.StepOutcome.ok (ecallCause A B) st
    unfold ecallCause
    by_cases h3 : B = 3#64
    · subst h3; rfl
    · rw [ite_eq_right h3, show (B == 3) = false from beq_eq_false_iff_ne.mpr h3]
      by_cases h0 : B = 0#64
      · subst h0; rfl
      · rw [ite_eq_right h0, show (B == 0) = false from beq_eq_false_iff_ne.mpr h0]
        exact runs_sel s rfl hx rfl rfl rfl
  | setHstatSpv => exact setMaskT_runs s δ st hstatusSpvMask hx hy
  | setHstatSpvp => exact setMaskT_runs s δ st hstatusSpvpMask hx hy
  | setSstatSpp => exact setMaskT_runs s δ st sstatusSppMask hx hy

end Ops

end Aurora.Mounts.Rv64SailMount.Core
end
