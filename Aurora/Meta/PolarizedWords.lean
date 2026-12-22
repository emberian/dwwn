module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.PolarizedReduction
public import Aurora.Meta.PolarizedSubst

/-!
# Word arithmetic as System D commands

A bit is a sum of units and a word is a right-nested tensor of bits, least
significant first. A command computes by eliminating its free variables and
returns its answer to covariable zero. `Returns c s A p` says that under any
valuation `s` of the variables, and against any observer, the reducer brings
`c` to a cut of the value `p` with that observer. Addition, subtraction, the
two bitwise operations and unsigned comparison are one ripple gadget at
different truth tables. The gadget has one case tree per bit position.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core Aurora.Core.Syntax

/-! ## Commands that return a value -/

/-- Return a value to the innermost covariable. -/
@[expose] def giveD (v : ProdD) (A : SysDTy) : CmdD := .cut v A .pos (.covar 0)

/-- Run `c`, bind its answer as variable zero of `d`. -/
@[expose] def seqD (c : CmdD) (A : SysDTy) (d : CmdD) : CmdD := .cut (.mu c) A .pos (.muTilde d)

/-- Eliminate a sum variable. Each arm binds its payload. -/
@[expose] def caseD (i : Nat) (A B : SysDTy) (c d : CmdD) : CmdD :=
  .cut (.var i) (.plus A B) .pos (.casePlus c d)

/-- Eliminate a tensor variable. The components become variables 0 and 1. -/
@[expose] def splitD (i : Nat) (A B : SysDTy) (c : CmdD) : CmdD :=
  .cut (.var i) (.tensor A B) .pos (.lamPair c)

/-- Extend a valuation of the variables. -/
@[expose] def pushD (p : ProdD) (s : Nat → ProdD) : Nat → ProdD
  | 0 => p
  | i+1 => s i

@[expose] def Returns (c : CmdD) (s : Nat → ProdD) (A : SysDTy) (p : ProdD) : Prop :=
  ∀ κ : Nat → ConsD, StepsD (substCmdD ⟨s, κ⟩ c) (.cut p A .pos (κ 0))

theorem push_eq (p : ProdD) (s : Nat → ProdD) (κ : Nat → ConsD) :
    DSub.pushVar p ⟨s, κ⟩ = ⟨pushD p s, κ⟩ :=
  DSub.ext' (fun | 0 => rfl | _+1 => rfl) (fun _ => rfl)

theorem step_bind {p : ProdD} (val : isSubstVal p = true) (A : SysDTy) (d : CmdD) :
    stepCmdD (.cut p A .pos (.muTilde d)) = some (substVarCmdD 0 p d) := by
  cases p <;> first | rfl | cases val

theorem returns_give {v p : ProdD} {A : SysDTy} {s : Nat → ProdD}
    (h : ∀ κ, substProdD ⟨s, κ⟩ v = p) : Returns (giveD v A) s A p := by
  intro κ
  rw [giveD, substCmdD, h κ]
  exact .refl

theorem returns_seq {c d : CmdD} {A B : SysDTy} {s : Nat → ProdD} {p q : ProdD}
    (val : isSubstVal p = true) (hc : Returns c s A p) (hd : Returns d (pushD p s) B q) :
    Returns (seqD c A d) s B q := by
  intro κ
  refine .step (d := substCovarCmdD 0 (.muTilde (substCmdD (DSub.left ⟨s, κ⟩) d))
    (substCmdD (DSub.right ⟨s, κ⟩) c)) rfl ?_
  rw [substCovarCmdD_right]
  refine (hc _).trans (.step (step_bind val A _) ?_)
  rw [substVarCmdD_left, push_eq]
  exact hd κ

theorem steps_case {i : Nat} {A B : SysDTy} {c d : CmdD} {s : Nat → ProdD} {κ : Nat → ConsD}
    (b : Bool) {p : ProdD} (hs : s i = if b then .inlVal p else .inrVal p) :
    StepsD (substCmdD ⟨s, κ⟩ (caseD i A B c d))
      (substCmdD ⟨pushD p s, κ⟩ (if b then c else d)) := by
  have e : substCmdD ⟨s, κ⟩ (caseD i A B c d) =
      .cut (s i) (.plus A B) .pos (.casePlus (substCmdD (DSub.left ⟨s, κ⟩) c)
        (substCmdD (DSub.left ⟨s, κ⟩) d)) := rfl
  rw [e, hs, ← push_eq, ← substVarCmdD_left]
  cases b <;> exact .single rfl

theorem steps_split {i : Nat} {A B : SysDTy} {c : CmdD} {s : Nat → ProdD} {κ : Nat → ConsD}
    {p q : ProdD} (hs : s i = .pairVal p q) :
    StepsD (substCmdD ⟨s, κ⟩ (splitD i A B c)) (substCmdD ⟨pushD p (pushD q s), κ⟩ c) := by
  have e : substCmdD ⟨s, κ⟩ (splitD i A B c) =
      .cut (s i) (.tensor A B) .pos (.lamPair (substCmdD (DSub.left (DSub.left ⟨s, κ⟩)) c)) := rfl
  rw [e, hs, ← push_eq, ← push_eq, ← substPair_left]
  exact .single rfl

theorem returns_split {i : Nat} {A B C : SysDTy} {c : CmdD} {s : Nat → ProdD} {p q r : ProdD}
    (hs : s i = .pairVal p q) (hc : Returns c (pushD p (pushD q s)) C r) :
    Returns (splitD i A B c) s C r := fun κ => (steps_split hs).trans (hc κ)

/-- Typing with the answer type innermost and any outer covariables. -/
@[expose] def Gives (Γ : List SysDTy) (c : CmdD) (A : SysDTy) : Prop :=
  ∀ Δ, SysDCmdTyped Γ (A :: Δ) c

theorem gives_give {Γ : List SysDTy} {v : ProdD} {A : SysDTy} (hk : SysDTyKinded A .pos)
    (hv : ∀ Δ, SysDProdTyped Γ Δ true v A) : Gives Γ (giveD v A) A :=
  fun _ => .cut hk (hv _).focusR (.covarL rfl)

theorem gives_seq {Γ : List SysDTy} {c d : CmdD} {A B : SysDTy} (hk : SysDTyKinded A .pos)
    (hc : Gives Γ c A) (hd : Gives (A :: Γ) d B) : Gives Γ (seqD c A d) B :=
  fun _ => .cut hk (.actR (hc _)) (.actL (hd _))

theorem gives_split {Γ : List SysDTy} {i : Nat} {c : CmdD} {A B C : SysDTy}
    (ha : SysDTyKinded A .pos) (hb : SysDTyKinded B .pos) (hi : Γ[i]? = some (.tensor A B))
    (hc : Gives (A :: B :: Γ) c C) : Gives Γ (splitD i A B c) C :=
  fun Δ => .cut (.tensor ha hb) (.varR hi) (.pairL (hc Δ))

/-! ## Bits and words -/

@[expose] def bitTy : SysDTy := .plus .unitPos .unitPos
@[expose] def bitV (b : Bool) : ProdD := if b then .inlVal .unitVal else .inrVal .unitVal

@[expose] def wordTy : Nat → SysDTy
  | 0 => .unitPos
  | n+1 => .tensor bitTy (wordTy n)

@[expose] def bitsV : Nat → (Nat → Bool) → ProdD
  | 0, _ => .unitVal
  | n+1, f => .pairVal (bitV (f 0)) (bitsV n fun i => f (i+1))

@[expose] def wordV {w : Nat} (v : BitVec w) : ProdD := bitsV w v.getLsbD

theorem bitTy_kinded : SysDTyKinded bitTy .pos := .plus .unitPos .unitPos

theorem wordTy_kinded : (n : Nat) → SysDTyKinded (wordTy n) .pos
  | 0 => .unitPos
  | n+1 => .tensor bitTy_kinded (wordTy_kinded n)

theorem bitV_typed (b : Bool) {Γ Δ : List SysDTy} : SysDProdTyped Γ Δ true (bitV b) bitTy := by
  cases b
  · exact .inrR .unitR
  · exact .inlR .unitR

theorem bitsV_typed : (n : Nat) → (f : Nat → Bool) → {Γ Δ : List SysDTy} →
    SysDProdTyped Γ Δ true (bitsV n f) (wordTy n)
  | 0, _, _, _ => .unitR
  | n+1, f, _, _ => .pairR (bitV_typed (f 0)) (bitsV_typed n _)

theorem bitV_subst (σ : DSub) (b : Bool) : substProdD σ (bitV b) = bitV b := by cases b <;> rfl

theorem bitsV_subst (σ : DSub) : (n : Nat) → (f : Nat → Bool) → substProdD σ (bitsV n f) = bitsV n f
  | 0, _ => rfl
  | n+1, f => by rw [bitsV, substProdD, bitV_subst, bitsV_subst σ n]

theorem bitV_val (b : Bool) : isSubstVal (bitV b) = true := by cases b <;> rfl
theorem bitsV_val (n : Nat) (f : Nat → Bool) : isSubstVal (bitsV n f) = true := by cases n <;> rfl

theorem bitV_inj {a b : Bool} (h : bitV a = bitV b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem bitsV_congr : (n : Nat) → {f g : Nat → Bool} → (∀ i, i < n → f i = g i) →
    bitsV n f = bitsV n g
  | 0, _, _, _ => rfl
  | n+1, _, _, h => by
    rw [bitsV, bitsV, h 0 (Nat.succ_pos n), bitsV_congr n fun i hi => h (i+1) (Nat.succ_lt_succ hi)]

theorem bitsV_inj : (n : Nat) → {f g : Nat → Bool} → bitsV n f = bitsV n g →
    ∀ i, i < n → f i = g i
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, _, _, h, i, hi => by
    injection h with h0 ht
    cases i with
    | zero => exact bitV_inj h0
    | succ i => exact bitsV_inj n ht i (Nat.lt_of_succ_lt_succ hi)

theorem wordV_inj {w : Nat} {a b : BitVec w} (h : wordV a = wordV b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => bitsV_inj w h i hi

/-- Branch on a bit variable. The arms are indexed by the bit. -/
@[expose] def bitCaseD (i : Nat) (k : Bool → CmdD) : CmdD :=
  caseD i .unitPos .unitPos (k true) (k false)

theorem steps_bitCase {i : Nat} {k : Bool → CmdD} {s : Nat → ProdD} {κ : Nat → ConsD} {b : Bool}
    (hs : s i = bitV b) :
    StepsD (substCmdD ⟨s, κ⟩ (bitCaseD i k)) (substCmdD ⟨pushD .unitVal s, κ⟩ (k b)) := by
  have h := steps_case (A := .unitPos) (B := .unitPos) (c := k true) (d := k false) (κ := κ) b hs
  cases b <;> exact h

theorem returns_bitCase {i : Nat} {k : Bool → CmdD} {s : Nat → ProdD} {b : Bool} {A : SysDTy}
    {p : ProdD} (hs : s i = bitV b) (hk : Returns (k b) (pushD .unitVal s) A p) :
    Returns (bitCaseD i k) s A p := fun κ => (steps_bitCase hs).trans (hk κ)

theorem typed_bitCase {Γ Δ : List SysDTy} {i : Nat} {k : Bool → CmdD}
    (hi : Γ[i]? = some bitTy) (hk : ∀ b, SysDCmdTyped (.unitPos :: Γ) Δ (k b)) :
    SysDCmdTyped Γ Δ (bitCaseD i k) :=
  .cut bitTy_kinded (.varR hi) (.plusL (hk true) (hk false))

/-! ## The ripple gadget -/

/-- Truth table of one position: carry in, both bits, then output and carry out. -/
abbrev BitTable := Bool → Bool → Bool → Bool × Bool

@[expose] def tableD (T : BitTable) (ic ia ib : Nat) : CmdD :=
  bitCaseD ic fun c => bitCaseD (ia+1) fun a => bitCaseD (ib+2) fun b =>
    giveD (.pairVal (bitV (T c a b).1) (bitV (T c a b).2)) (.tensor bitTy bitTy)

/-- Consume two words of width `n` and a carry. Return the output word and the
final carry. The size is linear in `n`: the case tree returns to the tail. -/
@[expose] def rippleD (T : BitTable) : Nat → Nat → Nat → Nat → CmdD
  | 0, _, _, ic => giveD (.pairVal .unitVal (.var ic)) (.tensor .unitPos bitTy)
  | n+1, ia, ib, ic =>
    splitD ia bitTy (wordTy n) <|
    splitD (ib+2) bitTy (wordTy n) <|
    seqD (tableD T (ic+4) 2 0) (.tensor bitTy bitTy) <|
    splitD 0 bitTy bitTy <|
    seqD (rippleD T n 6 4 1) (.tensor (wordTy n) bitTy) <|
    splitD 0 (wordTy n) bitTy <|
    giveD (.pairVal (.pairVal (.var 3) (.var 0)) (.var 1)) (.tensor (wordTy (n+1)) bitTy)
termination_by structural n => n

@[expose] def carryAt (T : BitTable) (f g : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => c
  | i+1 => (T (carryAt T f g c i) (f i) (g i)).2

@[expose] def outAt (T : BitTable) (f g : Nat → Bool) (c : Bool) (i : Nat) : Bool :=
  (T (carryAt T f g c i) (f i) (g i)).1

theorem carryAt_shift (T : BitTable) (f g : Nat → Bool) (c : Bool) (i : Nat) :
    carryAt T (fun i => f (i+1)) (fun i => g (i+1)) (T c (f 0) (g 0)).2 i = carryAt T f g c (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [carryAt, ih]; rfl

theorem table_returns (T : BitTable) {ic ia ib : Nat} {s : Nat → ProdD} {c a b : Bool}
    (hc : s ic = bitV c) (ha : s ia = bitV a) (hb : s ib = bitV b) :
    Returns (tableD T ic ia ib) s (.tensor bitTy bitTy)
      (.pairVal (bitV (T c a b).1) (bitV (T c a b).2)) :=
  returns_bitCase hc <| returns_bitCase ha <| returns_bitCase hb <| returns_give fun κ => by
    rw [substProdD, bitV_subst, bitV_subst]

theorem ripple_returns (T : BitTable) : (n : Nat) → {ia ib ic : Nat} → {s : Nat → ProdD} →
    {f g : Nat → Bool} → {c : Bool} →
    s ia = bitsV n f → s ib = bitsV n g → s ic = bitV c →
    Returns (rippleD T n ia ib ic) s (.tensor (wordTy n) bitTy)
      (.pairVal (bitsV n (outAt T f g c)) (bitV (carryAt T f g c n)))
  | 0, _, _, ic, s, _, _, c, _, _, hc => returns_give fun κ => by
    show ProdD.pairVal .unitVal (s ic) = _
    rw [hc]; rfl
  | n+1, ia, ib, ic, s, f, g, c, ha, hb, hc => by
    refine returns_split ha <| returns_split hb <|
      returns_seq rfl (table_returns T (c := c) (a := f 0) (b := g 0) hc rfl rfl) <|
      returns_split rfl <|
      returns_seq rfl (ripple_returns T n (f := fun i => f (i+1)) (g := fun i => g (i+1)) rfl rfl rfl) <|
      returns_split rfl <| returns_give fun κ => ?_
    show ProdD.pairVal (.pairVal (bitV (T c (f 0) (g 0)).1) (bitsV n _)) (bitV _) = _
    rw [carryAt_shift, bitsV]
    refine congrArg (fun x => ProdD.pairVal (.pairVal _ x) _) (bitsV_congr n fun i _ => ?_)
    unfold outAt
    rw [carryAt_shift]

theorem table_gives (T : BitTable) {ic ia ib : Nat} {Γ : List SysDTy}
    (hc : Γ[ic]? = some bitTy) (ha : Γ[ia]? = some bitTy) (hb : Γ[ib]? = some bitTy) :
    Gives Γ (tableD T ic ia ib) (.tensor bitTy bitTy) := fun Δ =>
  typed_bitCase hc fun _ => typed_bitCase ha fun _ => typed_bitCase hb fun _ =>
    gives_give (.tensor bitTy_kinded bitTy_kinded) (fun _ => .pairR (bitV_typed _) (bitV_typed _)) Δ

theorem ripple_gives (T : BitTable) : (n : Nat) → {ia ib ic : Nat} → {Γ : List SysDTy} →
    Γ[ia]? = some (wordTy n) → Γ[ib]? = some (wordTy n) → Γ[ic]? = some bitTy →
    Gives Γ (rippleD T n ia ib ic) (.tensor (wordTy n) bitTy)
  | 0, _, _, _, _, _, _, hc =>
    gives_give (.tensor .unitPos bitTy_kinded) fun _ => .pairR .unitR (.varR hc)
  | n+1, ia, ib, ic, Γ, ha, hb, hc => by
    have W := wordTy_kinded n
    have P := SysDTyKinded.tensor bitTy_kinded bitTy_kinded
    have R := SysDTyKinded.tensor W bitTy_kinded
    refine gives_split bitTy_kinded W ha <| gives_split bitTy_kinded W hb <|
      gives_seq P (table_gives T (ic := ic+4) (ia := 2) (ib := 0) hc rfl rfl) <|
      gives_split bitTy_kinded bitTy_kinded rfl <|
      gives_seq R (ripple_gives T n (ia := 6) (ib := 4) (ic := 1) rfl rfl rfl) <|
      gives_split W bitTy_kinded rfl <|
      gives_give (.tensor (.tensor bitTy_kinded W) bitTy_kinded) fun _ => ?_
    exact .pairR (.pairR (.varR rfl) (.varR rfl)) (.varR rfl)

/-! ## Machine word operations -/

@[expose] def addTable : BitTable := fun c a b => (a ^^ (b ^^ c), Bool.atLeastTwo a b c)
/-- Add the complement. The carry starts at one. -/
@[expose] def subTable : BitTable := fun c a b => (a ^^ (!b ^^ c), Bool.atLeastTwo a (!b) c)

@[expose] def opTable : BvBinOp → BitTable × Bool
  | .add => (addTable, false)
  | .sub => (subTable, true)
  | .bitXor => (fun _ a b => (a ^^ b, false), false)
  | .bitAnd => (fun _ a b => (a && b, false), false)
  | .mul => (fun _ _ _ => (false, false), false)

theorem carryAt_add {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) :
    carryAt addTable x.getLsbD y.getLsbD c i = BitVec.carry i x y c := by
  induction i with
  | zero => exact BitVec.carry_zero.symm
  | succ i ih => rw [carryAt, ih, BitVec.carry_succ]; rfl

theorem carryAt_sub {w : Nat} (x y : BitVec w) (i : Nat) (hi : i ≤ w) :
    carryAt subTable x.getLsbD y.getLsbD true i = BitVec.carry i x (~~~y) true := by
  induction i with
  | zero => exact BitVec.carry_zero.symm
  | succ i ih =>
    rw [carryAt, ih (Nat.le_of_succ_le hi), BitVec.carry_succ, BitVec.getLsbD_not,
      decide_eq_true (Nat.lt_of_succ_le hi), Bool.true_and]
    rfl

private theorem sub_via_carry {w : Nat} (x y : BitVec w) :
    x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-- The ripple computes the source operator for every operator but `mul`. -/
theorem opTable_correct (op : BvBinOp) (h : op ≠ .mul) {w : Nat} (x y : BitVec w) :
    bitsV w (outAt (opTable op).1 x.getLsbD y.getLsbD (opTable op).2) = wordV (evalBvBin op x y) := by
  refine bitsV_congr w fun i hi => ?_
  cases op with
  | mul => exact absurd rfl h
  | add =>
    show (x.getLsbD i ^^ (y.getLsbD i ^^ carryAt addTable _ _ false i)) = (x + y).getLsbD i
    rw [carryAt_add, BitVec.getLsbD_add hi]
  | sub =>
    show (x.getLsbD i ^^ (!y.getLsbD i ^^ carryAt subTable _ _ true i)) = (x - y).getLsbD i
    rw [carryAt_sub x y i (Nat.le_of_lt hi), sub_via_carry, BitVec.getLsbD_add_add_bool hi,
      BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  | bitXor => rw [evalBvBin_bitXor]; exact (BitVec.getLsbD_xor).symm
  | bitAnd => rw [evalBvBin_bitAnd]; exact (BitVec.getLsbD_and).symm

/-- Apply a word operator to variables 1 and 0. -/
@[expose] def wordOpD (op : BvBinOp) (w : Nat) : CmdD :=
  seqD (giveD (bitV (opTable op).2) bitTy) bitTy <|
  seqD (rippleD (opTable op).1 w 2 1 0) (.tensor (wordTy w) bitTy) <|
  splitD 0 (wordTy w) bitTy <| giveD (.var 0) (wordTy w)

theorem wordOp_returns (op : BvBinOp) (h : op ≠ .mul) {w : Nat} (x y : BitVec w) (s : Nat → ProdD) :
    Returns (wordOpD op w) (pushD (wordV y) (pushD (wordV x) s)) (wordTy w)
      (wordV (evalBvBin op x y)) :=
  returns_seq (bitV_val _) (returns_give fun _ => bitV_subst _ _) <|
  returns_seq rfl (ripple_returns _ w (f := x.getLsbD) (g := y.getLsbD) rfl rfl rfl) <|
  returns_split rfl <| returns_give fun _ => opTable_correct op h x y

theorem wordOp_gives (op : BvBinOp) (w : Nat) (Γ : List SysDTy) :
    Gives (wordTy w :: wordTy w :: Γ) (wordOpD op w) (wordTy w) :=
  gives_seq bitTy_kinded (gives_give bitTy_kinded fun _ => bitV_typed _) <|
  gives_seq (.tensor (wordTy_kinded w) bitTy_kinded) (ripple_gives _ w rfl rfl rfl) <|
  gives_split (wordTy_kinded w) bitTy_kinded rfl <|
  gives_give (wordTy_kinded w) fun _ => .varR rfl

/-- Unsigned comparison of variables 1 and 0: subtract and negate the carry. -/
@[expose] def ultD (w : Nat) : CmdD :=
  seqD (giveD (bitV true) bitTy) bitTy <|
  seqD (rippleD subTable w 2 1 0) (.tensor (wordTy w) bitTy) <|
  splitD 0 (wordTy w) bitTy <| bitCaseD 1 fun c => giveD (bitV !c) bitTy

theorem ult_returns {w : Nat} (x y : BitVec w) (s : Nat → ProdD) :
    Returns (ultD w) (pushD (wordV y) (pushD (wordV x) s)) bitTy (bitV (BitVec.ult x y)) := by
  rw [BitVec.ult_eq_not_carry, ← carryAt_sub x y w (Nat.le_refl w)]
  exact returns_seq (bitV_val true) (returns_give fun _ => bitV_subst _ _) <|
    returns_seq rfl (ripple_returns _ w (f := x.getLsbD) (g := y.getLsbD) rfl rfl rfl) <|
    returns_split rfl <| returns_bitCase rfl <| returns_give fun _ => bitV_subst _ _

theorem ult_gives (w : Nat) (Γ : List SysDTy) :
    Gives (wordTy w :: wordTy w :: Γ) (ultD w) bitTy :=
  gives_seq bitTy_kinded (gives_give bitTy_kinded fun _ => bitV_typed _) <|
  gives_seq (.tensor (wordTy_kinded w) bitTy_kinded) (ripple_gives _ w rfl rfl rfl) <|
  gives_split (wordTy_kinded w) bitTy_kinded rfl <|
  fun Δ => typed_bitCase rfl fun _ => gives_give bitTy_kinded (fun _ => bitV_typed _) Δ

end Aurora.Meta.PolarizedMetatheory
end
