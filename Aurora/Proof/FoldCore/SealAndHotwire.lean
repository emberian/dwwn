module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Proof.PresSquares.Receiver

public section

namespace Aurora.Proof.FoldCore

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares (ListNodup)

/-! ## `SealC` Blinded Product & QuickSilver Line-Point Check, & `OpeningShipped` (`UniformPlanLayout`) -/

/-- Ring subtraction `a - b := a + (-b)` over any `CommRingModel R`. -/
@[expose] def ringSub {R : Type} (C : CommRingModel R) (a b : R) : R :=
  C.ringSub a b

private theorem ringSub_one_involutive {R : Type} (C : CommRingModel R) (x : R) :
    ringSub C C.one (ringSub C C.one x) = x := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.ringNeg_add_distrib, C.neg_neg, ← C.add_assoc, C.add_right_neg, C.zero_add]

private theorem eq_of_ringSub_eq_zero {R : Type} (C : CommRingModel R) {x y : R}
    (h : ringSub C x y = C.zero) : x = y := by
  calc
    x = C.add x C.zero := (C.add_zero x).symm
    _ = C.add x (C.add (C.neg y) y) := by rw [C.add_left_neg]
    _ = C.add (ringSub C x y) y := (C.add_assoc x (C.neg y) y).symm
    _ = C.add C.zero y := by rw [h]
    _ = y := C.zero_add y

private theorem ringSub_add_cancel_right {R : Type} (C : CommRingModel R) (x y k : R) :
    ringSub C (C.add x k) (C.add y k) = ringSub C x y := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.ringNeg_add_distrib y k, C.add_four_interchange x (C.neg y) k (C.neg k),
      C.add_right_neg k, C.add_zero]

private theorem mul_ringSub_right {R : Type} (C : CommRingModel R) (a b c : R) :
    C.mul (ringSub C a b) c = ringSub C (C.mul a c) (C.mul b c) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.right_distrib, C.ringMul_neg_left]

private theorem mul_ringSub_left {R : Type} (C : CommRingModel R) (c a b : R) :
    C.mul c (ringSub C a b) = ringSub C (C.mul c a) (C.mul c b) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.left_distrib, C.ringMul_neg_right]

/-- Correlated linear cross-mask $r_{ab} = a \cdot r_b + b \cdot r_a + r_a \cdot r_b - r_c$
for `SealC` blinded values $\hat{a} = a + r_a$, $\hat{b} = b + r_b$, $\hat{c} = c + r_c$. -/
@[expose] def sealCCrossMask {R : Type} (C : CommRingModel R) (a b ra rb rc : R) : R :=
  C.add (C.add (C.mul a rb) (C.mul b ra)) (C.add (C.mul ra rb) (C.neg rc))

/-- **`SealC` Blinded Product Soundness & Completeness (`sealC_blinded_product_iff`):**
Over any commutative ring `R`, the blinded relation $(\hat{a} \cdot \hat{b}) - \hat{c} = r_{ab}$
holds **if and only if** the underlying witness triple satisfies $a \cdot b = c$, requiring `0`
outer R1CS circuits and `0` double-mask codewords. -/
theorem sealC_blinded_product_iff {R : Type} (C : CommRingModel R)
    (a b c ra rb rc : R) :
    let aHat := C.add a ra
    let bHat := C.add b rb
    let cHat := C.add c rc
    let rCross := sealCCrossMask C a b ra rb rc
    C.add (C.mul aHat bHat) (C.neg cHat) = rCross ↔ C.mul a b = c := by
  intro aHat bHat cHat rCross
  have hDecomp : C.add (C.mul aHat bHat) (C.neg cHat) =
      C.add (C.add (C.mul a b) (C.neg c)) rCross := by
    dsimp [aHat, bHat, cHat, rCross, sealCCrossMask]
    rw [C.left_distrib, C.right_distrib, C.right_distrib, C.mul_comm ra b, C.ringNeg_add_distrib c rc]
    rw [C.add_four_interchange (C.mul a b) (C.mul a rb) (C.mul b ra) (C.mul ra rb)]
    rw [C.add_assoc (C.mul a b) (C.mul a rb) (C.add (C.mul b ra) (C.mul ra rb)),
        ← C.add_assoc (C.mul a rb) (C.mul b ra) (C.mul ra rb)]
    let M := C.add (C.mul a rb) (C.mul b ra)
    change C.add (C.add (C.mul a b) (C.add M (C.mul ra rb))) (C.add (C.neg c) (C.neg rc)) =
      C.add (C.add (C.mul a b) (C.neg c)) (C.add M (C.add (C.mul ra rb) (C.neg rc)))
    rw [C.add_four_interchange (C.mul a b) (C.neg c) (C.add M (C.mul ra rb)) (C.neg rc),
        C.add_assoc M (C.mul ra rb) (C.neg rc)]
  rw [hDecomp]
  constructor
  · intro hEq
    have hSub := congrArg (fun z => C.add z (C.neg rCross)) hEq
    rw [C.add_assoc, C.add_right_neg, C.add_zero] at hSub
    have hAddC := congrArg (fun z => C.add z c) hSub
    rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at hAddC
    exact hAddC
  · intro hMul
    rw [hMul, C.add_right_neg, C.zero_add]

/-- QuickSilver / `SealC` 2-equation line-point verification predicate:
there exists blinded wire evaluation `z` such that `e · a + α = z` and `z · b = e · w + t`. -/
@[expose] def sealCLinePointCheck {R : Type} (C : CommRingModel R)
    (a b w alpha t e : R) : Prop :=
  ∃ z : R, C.add (C.mul e a) alpha = z ∧ C.mul z b = C.add (C.mul e w) t

/-- **`SealC` QuickSilver 2-Equation Bad-Challenge Uniqueness (`sealC_line_point_bad_challenge_unique`):**
Over any integral domain (`∀ x y, x · y = 0 → x = 0 ∨ y = 0`), if `w ≠ a · b`, then any two
challenges `e₁, e₂` satisfying both QuickSilver line-point equations (`e · a + α = z` and
`z · b = e · w + t`) for fixed `(a, b, w, α, t)` must be equal (`e₁ = e₂`). -/
theorem sealC_line_point_bad_challenge_unique {R : Type} (C : CommRingModel R)
    (hDomain : ∀ x y : R, C.mul x y = C.zero → x = C.zero ∨ y = C.zero)
    (a b w alpha t e₁ e₂ : R)
    (hBad : w ≠ C.mul a b)
    (h₁ : sealCLinePointCheck C a b w alpha t e₁)
    (h₂ : sealCLinePointCheck C a b w alpha t e₂) :
    e₁ = e₂ := by
  rcases h₁ with ⟨z₁, hz₁, hEq₁⟩
  rcases h₂ with ⟨z₂, hz₂, hEq₂⟩
  have hLine₁ : C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b) = C.add (C.mul e₁ w) t := by
    calc
      C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b)
          = C.add (C.mul (C.mul e₁ a) b) (C.mul alpha b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e₁ a) alpha) b := (C.right_distrib _ _ _).symm
      _   = C.mul z₁ b := by rw [hz₁]
      _   = C.add (C.mul e₁ w) t := hEq₁
  have hLine₂ : C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b) = C.add (C.mul e₂ w) t := by
    calc
      C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b)
          = C.add (C.mul (C.mul e₂ a) b) (C.mul alpha b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e₂ a) alpha) b := (C.right_distrib _ _ _).symm
      _   = C.mul z₂ b := by rw [hz₂]
      _   = C.add (C.mul e₂ w) t := hEq₂
  have hDiff : C.mul (ringSub C e₁ e₂) (C.mul a b) = C.mul (ringSub C e₁ e₂) w := by
    calc
      C.mul (ringSub C e₁ e₂) (C.mul a b)
          = ringSub C (C.mul e₁ (C.mul a b)) (C.mul e₂ (C.mul a b)) :=
              mul_ringSub_right C e₁ e₂ (C.mul a b)
      _   = ringSub C
              (C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b))
              (C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b)) :=
              (ringSub_add_cancel_right C _ _ (C.mul alpha b)).symm
      _   = ringSub C (C.add (C.mul e₁ w) t) (C.add (C.mul e₂ w) t) := by rw [hLine₁, hLine₂]
      _   = ringSub C (C.mul e₁ w) (C.mul e₂ w) := ringSub_add_cancel_right C _ _ t
      _   = C.mul (ringSub C e₁ e₂) w := (mul_ringSub_right C e₁ e₂ w).symm
  have hProdZero : C.mul (ringSub C e₁ e₂) (ringSub C (C.mul a b) w) = C.zero := by
    rw [mul_ringSub_left, hDiff]
    exact C.add_right_neg _
  cases hDomain _ _ hProdZero with
  | inl hE => exact eq_of_ringSub_eq_zero C hE
  | inr hW => exact absurd (eq_of_ringSub_eq_zero C hW).symm hBad

/-- Cardinality corollary: over any integral domain, if `w ≠ a · b`, any duplicate-free list `L`
of challenges satisfying `sealCLinePointCheck` has length at most `1`. -/
theorem sealC_line_point_bad_challenge_card_le_one {R : Type} [DecidableEq R]
    (C : CommRingModel R)
    (hDomain : ∀ x y : R, C.mul x y = C.zero → x = C.zero ∨ y = C.zero)
    (a b w alpha t : R) (hBad : w ≠ C.mul a b)
    (L : List R) (hNd : ListNodup L)
    (hAll : ∀ e ∈ L, sealCLinePointCheck C a b w alpha t e) :
    L.length ≤ 1 := by
  cases L with
  | nil => exact Nat.zero_le 1
  | cons e₁ rest =>
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons e₂ tail =>
      have hEq : e₁ = e₂ :=
        sealC_line_point_bad_challenge_unique C hDomain a b w alpha t e₁ e₂ hBad
          (hAll e₁ (.head _)) (hAll e₂ (.tail _ (.head _)))
      exact False.elim (hNd.1 (hEq ▸ .head _))

/-- `OpeningShipped` (`UniformPlan`) reversible pad-shift witness masking structure (`0`-TV shift). -/
structure MaskedOpening (Wit Pad : Type) where
  maskShift   : Pad → Wit → Wit
  unmaskShift : Pad → Wit → Wit
  left_inv    : ∀ (p : Pad) (w : Wit), unmaskShift p (maskShift p w) = w
  right_inv   : ∀ (p : Pad) (w : Wit), maskShift p (unmaskShift p w) = w

/-- Pointwise codeword pad-masking `maskCodeword C pad cw i := cw i + pad i` over `CommRingModel R`. -/
@[expose] def maskCodeword {Idx R : Type} (C : CommRingModel R)
    (pad : Idx → R) (cw : Idx → R) : Idx → R :=
  fun i => C.add (cw i) (pad i)

/-- Pointwise codeword pad-unmasking `unmaskCodeword C pad cw i := cw i - pad i`. -/
@[expose] def unmaskCodeword {Idx R : Type} (C : CommRingModel R)
    (pad : Idx → R) (cw : Idx → R) : Idx → R :=
  fun i => C.add (cw i) (C.neg (pad i))

/-- Construct an `OpeningShipped` `MaskedOpening` instance on codeword functions `Idx → R`. -/
@[expose] def codewordMaskedOpening {Idx R : Type} (C : CommRingModel R) :
    MaskedOpening (Idx → R) (Idx → R) where
  maskShift   := maskCodeword C
  unmaskShift := unmaskCodeword C
  left_inv := fun p w => by
    funext i
    unfold maskCodeword unmaskCodeword
    rw [C.add_assoc, C.add_right_neg, C.add_zero]
  right_inv := fun p w => by
    funext i
    unfold maskCodeword unmaskCodeword
    rw [C.add_assoc, C.add_left_neg, C.add_zero]

/-- In characteristic-2 rings (`∀ x, x + x = 0`), `maskCodeword C pad` is a strict two-sided involution. -/
theorem maskCodeword_char2_involutive {Idx R : Type} (C : CommRingModel R)
    (hChar2 : ∀ x : R, C.add x x = C.zero) (pad cw : Idx → R) :
    maskCodeword C pad (maskCodeword C pad cw) = cw := by
  funext i
  unfold maskCodeword
  rw [C.add_assoc, hChar2 (pad i), C.add_zero]

/-- **`OpeningShipped` Exact Fiber Bijection (`maskedOpening_fiber_bijective`):**
For every pad `p`, `M.maskShift p` is a two-sided bijection on witness fibers (injective and surjective),
and in particular `maskCodeword C pad` induces an exact fiber bijection on codewords (involutive in char 2). -/
theorem maskedOpening_fiber_bijective {Wit Pad : Type} (M : MaskedOpening Wit Pad) (p : Pad) :
    (∀ w₁ w₂ : Wit, M.maskShift p w₁ = M.maskShift p w₂ → w₁ = w₂) ∧
    (∀ y : Wit, ∃ w : Wit, M.maskShift p w = y) := by
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ hEq
    calc
      w₁ = M.unmaskShift p (M.maskShift p w₁) := (M.left_inv p w₁).symm
      _  = M.unmaskShift p (M.maskShift p w₂) := by rw [hEq]
      _  = w₂ := M.left_inv p w₂
  · intro y
    exact ⟨M.unmaskShift p y, M.right_inv p y⟩

theorem maskCodeword_fiber_bijective {Idx R : Type} (C : CommRingModel R) (pad : Idx → R) :
    (∀ cw₁ cw₂ : Idx → R, maskCodeword C pad cw₁ = maskCodeword C pad cw₂ → cw₁ = cw₂) ∧
    (∀ y : Idx → R, ∃ cw : Idx → R, maskCodeword C pad cw = y) :=
  maskedOpening_fiber_bijective (codewordMaskedOpening C) pad

/-- Single-codeword `OpeningShipped` (`UniformPlan`) layout partitioning rows into the
unmasked `Off` data region `[0, dataRows)` and the masked `Supp` uniform+pad region
`[dataRows, dataRows + uniformRows + 2^padBits)` (`uniformRows := 16` by default), with
pad-nullity guard `5 + queries ≤ 2 ^ padBits`. -/
structure UniformPlanLayout where
  dataRows    : Nat
  uniformRows : Nat := 16
  padBits     : Nat
  queries     : Nat
  deriving DecidableEq, Repr, Inhabited

namespace UniformPlanLayout

/-- Total rows inside the single unified codeword (`Off` + `Supp`). -/
@[expose] def totalRows (p : UniformPlanLayout) : Nat :=
  p.dataRows + p.uniformRows + 2 ^ p.padBits

/-- Membership in the `Off` (data) region of the single codeword. -/
@[expose] def inOff (p : UniformPlanLayout) (i : Nat) : Bool :=
  decide (i < p.dataRows)

/-- Membership in the `Supp` (uniform + pad) region of the single codeword. -/
@[expose] def inSupp (p : UniformPlanLayout) (i : Nat) : Bool :=
  decide (p.dataRows ≤ i ∧ i < p.totalRows)

/-- Pad-nullity safety guard: requires at least 5 free pad dimensions (`5 + queries ≤ 2 ^ padBits`). -/
@[expose] def padNullityOk (p : UniformPlanLayout) : Bool :=
  decide (5 + p.queries ≤ 2 ^ p.padBits)

end UniformPlanLayout

/-- `Off` and `Supp` regions are strictly disjoint inside the single unified codeword. -/
theorem uniformPlan_off_supp_disjoint (p : UniformPlanLayout) (i : Nat) :
    ¬ (p.inOff i = true ∧ p.inSupp i = true) := by
  intro ⟨hOff, hSupp⟩
  unfold UniformPlanLayout.inOff at hOff
  unfold UniformPlanLayout.inSupp at hSupp
  have h1 : i < p.dataRows := of_decide_eq_true hOff
  have h2 : p.dataRows ≤ i ∧ i < p.totalRows := of_decide_eq_true hSupp
  omega

/-- **Pad-Nullity Refusal Under 5 Free Dimensions (`uniformPlan_padNull_refuses_under5`):**
Whenever `2 ^ p.padBits - p.queries < 5`, `p.padNullityOk` unconditionally returns `false`. -/
theorem uniformPlan_padNull_refuses_under5 (p : UniformPlanLayout)
    (hUnder : 2 ^ p.padBits - p.queries < 5) :
    p.padNullityOk = false := by
  unfold UniformPlanLayout.padNullityOk
  exact decide_eq_false (by omega)

/-- Single-codeword support-restricted pad masking: shifts indices inside `Supp` (`uniform + pad`)
by `pad` while leaving the `Off` (data) region untouched. -/
@[expose] def maskUniformPlanSupport {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad cw : Nat → R) : Nat → R :=
  fun i => if p.inSupp i then C.add (cw i) (pad i) else cw i

/-- Inverse support-restricted pad unmasking on `UniformPlanLayout`. -/
@[expose] def unmaskUniformPlanSupport {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad cw : Nat → R) : Nat → R :=
  fun i => if p.inSupp i then C.add (cw i) (C.neg (pad i)) else cw i

/-- `MaskedOpening` instance for single-codeword `UniformPlanLayout` support masking. -/
@[expose] def uniformPlanMaskedOpening {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) : MaskedOpening (Nat → R) (Nat → R) where
  maskShift   := maskUniformPlanSupport C p
  unmaskShift := unmaskUniformPlanSupport C p
  left_inv := fun pad cw => by
    funext i
    unfold maskUniformPlanSupport unmaskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    · simp only [hS, ↓reduceIte, C.add_assoc, C.add_right_neg, C.add_zero]
  right_inv := fun pad cw => by
    funext i
    unfold maskUniformPlanSupport unmaskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, C.add_assoc, C.add_left_neg, C.add_zero]

/-- In characteristic-2 rings, `maskUniformPlanSupport C p pad` is a strict involution on the
uniform/pad support while preserving every `Off` coordinate identically. -/
theorem maskUniformPlanSupport_char2_involutive {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ x : R, C.add x x = C.zero) (p : UniformPlanLayout) (pad cw : Nat → R) :
    maskUniformPlanSupport C p pad (maskUniformPlanSupport C p pad cw) = cw ∧
    (∀ i, p.inOff i = true → maskUniformPlanSupport C p pad cw i = cw i) := by
  refine ⟨?_, ?_⟩
  · funext i
    unfold maskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, C.add_assoc, hChar2 (pad i), C.add_zero]
  · intro i hOff
    have hNotSupp : p.inSupp i = false := by
      cases hS : p.inSupp i with
      | false => rfl
      | true => exact False.elim (uniformPlan_off_supp_disjoint p i ⟨hOff, hS⟩)
    simp [maskUniformPlanSupport, hNotSupp]

/-- Support-restricted `UniformPlanLayout` masking is an exact fiber bijection on `Nat → R`. -/
theorem maskUniformPlanSupport_fiber_bijective {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad : Nat → R) :
    (∀ cw₁ cw₂ : Nat → R,
      maskUniformPlanSupport C p pad cw₁ = maskUniformPlanSupport C p pad cw₂ → cw₁ = cw₂) ∧
    (∀ y : Nat → R, ∃ cw : Nat → R, maskUniformPlanSupport C p pad cw = y) :=
  maskedOpening_fiber_bijective (uniformPlanMaskedOpening C p) pad

/-! ## `Hotwire` Multilinear Antipodal Mirror Theorem -/

/-- Antipodal reflection `r ↦ (1 - r_0, ..., 1 - r_{k-1})` over any `CommRingModel R`. -/
@[expose] def antipodalPt {R : Type} (C : CommRingModel R) (r : List R) : List R :=
  r.map (fun x => ringSub C C.one x)

/-- `Hotwire` mirror equation right-hand side `∏_{j=0}^{k-1} r_j · (1 - r_j)`. -/
@[expose] def hotwireMirrorRhs {R : Type} (C : CommRingModel R) (r : List R) : R :=
  r.foldl (fun acc x => C.mul acc (C.mul x (ringSub C C.one x))) C.one

/-- Unit basis hypercube table `e_idx : Nat → R` (`1` at `idx`, `0` elsewhere). -/
@[expose] def unitTable {R : Type} (C : CommRingModel R) (idx : Nat) : Nat → R :=
  fun i => if i == idx then C.one else C.zero

/-- Multilinear equality weight `eq(bits, r) = ∏_j ((1 - r_j) if bit_j = false else r_j)`. -/
@[expose] def eqWeight {R : Type} (C : CommRingModel R) : List Bool → List R → R
  | [], _ => C.one
  | _, [] => C.one
  | b :: bs, x :: xs =>
      C.mul (if b then x else ringSub C C.one x) (eqWeight C bs xs)

/-- Exact multilinear extension of a `2^k`-entry LSB-first hypercube table `f : Nat → R` at `r`. -/
@[expose] def mleTable {R : Type} (C : CommRingModel R) : Nat → (Nat → R) → List R → R
  | 0, f, _ => f 0
  | _ + 1, f, [] => f 0
  | k + 1, f, x :: xs =>
      let lo := mleTable C k (fun i => f (2 * i)) xs
      let hi := mleTable C k (fun i => f (2 * i + 1)) xs
      C.add (C.mul (ringSub C C.one x) lo) (C.mul x hi)

private theorem mleTable_zero {R : Type} (C : CommRingModel R) :
    (k : Nat) → (r : List R) → r.length = k → mleTable C k (fun _ => C.zero) r = C.zero
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | k + 1, x :: xs, h => by
      have ih := mleTable_zero C k xs (Nat.succ.inj h)
      simp only [mleTable, ih, C.mul_zero, C.add_zero]

private theorem mleTable_ext {R : Type} (C : CommRingModel R) :
    (k : Nat) → (f g : Nat → R) → (∀ i, i < 2 ^ k → f i = g i) →
    (r : List R) → r.length = k → mleTable C k f r = mleTable C k g r
  | 0, f, g, hfg, _, _ => hfg 0 (by decide)
  | _ + 1, _, _, _, [], h => by cases h
  | k + 1, f, g, hfg, x :: xs, h => by
      have hLen : xs.length = k := Nat.succ.inj h
      have hLo := mleTable_ext C k (fun i => f (2 * i)) (fun i => g (2 * i))
        (fun i hi => hfg (2 * i) (by rw [Nat.pow_succ]; omega)) xs hLen
      have hHi := mleTable_ext C k (fun i => f (2 * i + 1)) (fun i => g (2 * i + 1))
        (fun i hi => hfg (2 * i + 1) (by rw [Nat.pow_succ]; omega)) xs hLen
      simp only [mleTable, hLo, hHi]

private theorem foldl_mul_init {R : Type} (C : CommRingModel R) (g : R → R) :
    (xs : List R) → (init : R) →
    xs.foldl (fun acc y => C.mul acc (g y)) init =
      C.mul init (xs.foldl (fun acc y => C.mul acc (g y)) C.one)
  | [], init => (C.mul_one init).symm
  | y :: ys, init => by
      dsimp only [List.foldl]
      rw [foldl_mul_init C g ys (C.mul init (g y)),
          foldl_mul_init C g ys (C.mul C.one (g y)),
          C.one_mul, C.mul_assoc]

private theorem hotwireMirrorRhs_cons {R : Type} (C : CommRingModel R) (x : R) (xs : List R) :
    hotwireMirrorRhs C (x :: xs) =
      C.mul (C.mul x (ringSub C C.one x)) (hotwireMirrorRhs C xs) := by
  unfold hotwireMirrorRhs
  dsimp only [List.foldl]
  rw [C.one_mul, foldl_mul_init C (fun y => C.mul y (ringSub C C.one y)) xs]

/-- **Multilinear Antipodal Mirror Theorem (`hotwire_mirror_unit_basis_exact`):**
Over **any** commutative ring `CommRingModel R` (regardless of characteristic), every unit basis
vector `unitTable C idx` (`idx < 2 ^ k`) satisfies the exact `Hotwire` antipodal mirror identity
`MLE(e_idx, r) · MLE(e_idx, 1 - r) = ∏_{j=0}^{k-1} r_j · (1 - r_j)` for all `r` of length `k`. -/
theorem hotwire_mirror_unit_basis_exact {R : Type} (C : CommRingModel R) :
    (k : Nat) → (idx : Nat) → idx < 2 ^ k → (r : List R) → r.length = k →
    C.mul (mleTable C k (unitTable C idx) r)
          (mleTable C k (unitTable C idx) (antipodalPt C r)) =
      hotwireMirrorRhs C r
  | 0, idx, hIdx, r, hLen => by
      have h0 : idx = 0 := by
        simp only [Nat.pow_zero] at hIdx
        omega
      subst h0
      cases r with
      | cons _ _ => cases hLen
      | nil =>
        simp only [mleTable, unitTable, beq_self_eq_true, ↓reduceIte,
          hotwireMirrorRhs, List.foldl_nil, C.mul_one]
  | k + 1, idx, hIdx, [], hLen => by cases hLen
  | k + 1, idx, hIdx, x :: xs, hLen => by
      have hXsLen : xs.length = k := Nat.succ.inj hLen
      have hAntiLen : (antipodalPt C xs).length = k := by
        rw [antipodalPt, List.length_map, hXsLen]
      have hQlt : idx / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hIdx
        omega
      have ih := hotwire_mirror_unit_basis_exact C k (idx / 2) hQlt xs hXsLen
      rw [hotwireMirrorRhs_cons]
      by_cases hEven : idx % 2 = 0
      · have hLoEq : ∀ i, i < 2 ^ k → unitTable C idx (2 * i) = unitTable C (idx / 2) i := by
          intro i _
          unfold unitTable
          have hIff : (2 * i = idx) ↔ (i = idx / 2) := by omega
          by_cases h : i = idx / 2
          · have h2 : 2 * i = idx := hIff.mpr h
            rw [beq_iff_eq.mpr h2, beq_iff_eq.mpr h]
          · have h2 : 2 * i ≠ idx := fun e => h (hIff.mp e)
            rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h]
        have hHiZero : ∀ i, i < 2 ^ k → unitTable C idx (2 * i + 1) = C.zero := by
          intro i _
          unfold unitTable
          have hNe : 2 * i + 1 ≠ idx := by omega
          rw [beq_eq_false_iff_ne.mpr hNe]
          rfl
        have hMleR :
            mleTable C (k + 1) (unitTable C idx) (x :: xs) =
              C.mul (ringSub C C.one x) (mleTable C k (unitTable C (idx / 2)) xs) := by
          dsimp only [mleTable]
          rw [mleTable_ext C k _ _ hLoEq xs hXsLen,
              mleTable_ext C k _ _ hHiZero xs hXsLen,
              mleTable_zero C k xs hXsLen, C.mul_zero, C.add_zero]
        have hMleA :
            mleTable C (k + 1) (unitTable C idx) (antipodalPt C (x :: xs)) =
              C.mul x (mleTable C k (unitTable C (idx / 2)) (antipodalPt C xs)) := by
          change mleTable C (k + 1) (unitTable C idx) (ringSub C C.one x :: antipodalPt C xs) = _
          dsimp only [mleTable]
          rw [ringSub_one_involutive C x,
              mleTable_ext C k _ _ hLoEq (antipodalPt C xs) hAntiLen,
              mleTable_ext C k _ _ hHiZero (antipodalPt C xs) hAntiLen,
              mleTable_zero C k (antipodalPt C xs) hAntiLen, C.mul_zero, C.add_zero]
        rw [hMleR, hMleA, C.mul_four_interchange, C.mul_comm (ringSub C C.one x) x, ih]
      · have hLoZero : ∀ i, i < 2 ^ k → unitTable C idx (2 * i) = C.zero := by
          intro i _
          unfold unitTable
          have hNe : 2 * i ≠ idx := by omega
          rw [beq_eq_false_iff_ne.mpr hNe]
          rfl
        have hHiEq : ∀ i, i < 2 ^ k → unitTable C idx (2 * i + 1) = unitTable C (idx / 2) i := by
          intro i _
          unfold unitTable
          have hIff : (2 * i + 1 = idx) ↔ (i = idx / 2) := by omega
          by_cases h : i = idx / 2
          · have h2 : 2 * i + 1 = idx := hIff.mpr h
            rw [beq_iff_eq.mpr h2, beq_iff_eq.mpr h]
          · have h2 : 2 * i + 1 ≠ idx := fun e => h (hIff.mp e)
            rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h]
        have hMleR :
            mleTable C (k + 1) (unitTable C idx) (x :: xs) =
              C.mul x (mleTable C k (unitTable C (idx / 2)) xs) := by
          dsimp only [mleTable]
          rw [mleTable_ext C k _ _ hLoZero xs hXsLen,
              mleTable_ext C k _ _ hHiEq xs hXsLen,
              mleTable_zero C k xs hXsLen, C.mul_zero, C.zero_add]
        have hMleA :
            mleTable C (k + 1) (unitTable C idx) (antipodalPt C (x :: xs)) =
              C.mul (ringSub C C.one x) (mleTable C k (unitTable C (idx / 2)) (antipodalPt C xs)) := by
          change mleTable C (k + 1) (unitTable C idx) (ringSub C C.one x :: antipodalPt C xs) = _
          dsimp only [mleTable]
          rw [ringSub_one_involutive C x,
              mleTable_ext C k _ _ hLoZero (antipodalPt C xs) hAntiLen,
              mleTable_ext C k _ _ hHiEq (antipodalPt C xs) hAntiLen,
              mleTable_zero C k (antipodalPt C xs) hAntiLen, C.mul_zero, C.zero_add]
        rw [hMleR, hMleA, C.mul_four_interchange, ih]

/-- Weight-3 Boolean table `[1, 1, 1, 0]` over `GF2_64` on `k = 2`. -/
@[expose] def weight3TableGF2_64 : Nat → GF2_64 :=
  fun i => if i < 3 then GF2_64.one else GF2_64.zero

/-- **Characteristic-2 Weight-3 Refutation (`hotwire_char2_weight3_refuted`):**
On `k = 2` over `GF2_64`, the non-one-hot weight-3 table `[1, 1, 1, 0]` passes a naive sum-equals-1
check (`1 + 1 + 1 + 0 = 1` in characteristic 2!), yet is **refuted** by the `Hotwire` antipodal
mirror equation at the explicit challenge point `r = [X, X^2]` (`[⟨2#64⟩, ⟨4#64⟩]`). -/
theorem hotwire_char2_weight3_refuted :
    let r : List GF2_64 := [⟨2#64⟩, ⟨4#64⟩]
    GF2_64.add (GF2_64.add (GF2_64.add (weight3TableGF2_64 0) (weight3TableGF2_64 1))
                           (weight3TableGF2_64 2)) (weight3TableGF2_64 3) = GF2_64.one ∧
    GF2_64.mul (mleTable GF2_64.ringModel 2 weight3TableGF2_64 r)
               (mleTable GF2_64.ringModel 2 weight3TableGF2_64
                 (antipodalPt GF2_64.ringModel r)) ≠
      hotwireMirrorRhs GF2_64.ringModel r := by
  refine ⟨rfl, fun hEq => ?_⟩
  have hv := congrArg GF2_64.val hEq
  revert hv
  decide

/-! ### Hotwire §5.1. Aligned blocks, least significant chunk first. -/

section Hotwire
variable {R S : Type} (C : CommRingModel R)

/-- Sum over the half-open interval [0,n). -/
@[expose] def hotwireSum (f : Nat → R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (hotwireSum f n) (f n)

private theorem hwSum_split (f : Nat → R) (n : Nat) :
    hotwireSum C f (n * 2) =
      C.add (hotwireSum C (fun j => f (2*j)) n) (hotwireSum C (fun j => f (2*j+1)) n) := by
  induction n with
  | zero => simp only [hotwireSum, C.add_zero]
  | succ n ih =>
    rw [Nat.succ_mul, hotwireSum, hotwireSum, ih, Nat.mul_comm n 2]
    simp only [hotwireSum]
    rw [C.add_assoc (C.add _ _), C.add_four_interchange]

private theorem hwSum_scale (x : R) (f : Nat → R) (n : Nat) :
    hotwireSum C (fun j => C.mul x (f j)) n = C.mul x (hotwireSum C f n) := by
  induction n with
  | zero => exact (C.mul_zero x).symm
  | succ n ih => rw [hotwireSum, ih, hotwireSum, C.left_distrib]

/-- LSB-first equality kernel, extended by zero outside the Boolean cube. -/
@[expose] def hotwireEq : List R → Nat → R
  | [], j => if j = 0 then C.one else C.zero
  | x :: xs, j => C.mul (if j % 2 = 0 then C.ringSub C.one x else x) (hotwireEq xs (j / 2))

private theorem hwEq_even (x : R) (xs : List R) (j : Nat) :
    hotwireEq C (x :: xs) (2*j) = C.mul (C.ringSub C.one x) (hotwireEq C xs j) := by
  rw [hotwireEq, ite_eq_left (by omega), show 2*j / 2 = j by omega]

private theorem hwEq_odd (x : R) (xs : List R) (j : Nat) :
    hotwireEq C (x :: xs) (2*j+1) = C.mul x (hotwireEq C xs j) := by
  rw [hotwireEq, ite_eq_right (by omega), show (2*j+1) / 2 = j by omega]

theorem hotwireEq_outside (r : List R) (j : Nat) (hj : 2^r.length ≤ j) :
    hotwireEq C r j = C.zero := by
  induction r generalizing j with
  | nil => simp only [List.length_nil, Nat.pow_zero] at hj; exact ite_eq_right (by omega)
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at hj
    rw [hotwireEq, ih (j / 2) (by omega), C.mul_zero]

/-- The same MLE used in the antipodal mirror proof, expanded on the Boolean basis. -/
theorem hotwire_mle_expansion (r : List R) (e : Nat → R) :
    hotwireSum C (fun j => C.mul (e j) (hotwireEq C r j)) (2^r.length) =
      mleTable C r.length e r := by
  induction r generalizing e with
  | nil => simp [hotwireSum, hotwireEq, mleTable, C.mul_one, C.zero_add]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, hwSum_split, mleTable]
    have swap (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
      rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
    simp only [hwEq_even, hwEq_odd]
    simp only [swap _ (C.ringSub C.one x), swap _ x]
    rw [hwSum_scale, hwSum_scale, ih (fun i => e (2*i)), ih (fun i => e (2*i+1))]
    rfl

/-- Equation (7). Zero extension implements the window indicator even for a gated-off offset. -/
@[expose] def hotwireChi (r : List R) (e : Nat → R) (offset : Nat) : R :=
  hotwireSum C (fun v => C.mul (e v) (hotwireEq C r (v + offset))) (2^r.length)

theorem hotwireChi_zero (r : List R) (e : Nat → R) :
    hotwireChi C r e 0 = mleTable C r.length e r := hotwire_mle_expansion C r e

private theorem hwSum_unit (f : Nat → R) (n i : Nat) :
    hotwireSum C (fun v => C.mul (unitTable C i v) (f v)) n =
      if i < n then f i else C.zero := by
  induction n with
  | zero => simp [hotwireSum]
  | succ n ih =>
    rw [hotwireSum, ih]
    by_cases h : n = i
    · subst n; simp [unitTable, C.one_mul, C.zero_add]
    · simp [unitTable, h, C.zero_mul, C.add_zero, show i < n + 1 ↔ i < n by omega]

theorem hotwireChi_unit (r : List R) (i : Fin (2^r.length)) (offset : Nat) :
    hotwireChi C r (unitTable C i.val) offset = hotwireEq C r (i.val + offset) := by
  unfold hotwireChi
  rw [hwSum_unit C (fun v => hotwireEq C r (v + offset)), ite_eq_left i.isLt]

/-- A chunk consists of its challenge point and its committed table. -/
@[expose] def hotwireHighProduct : List (List R × (Nat → R)) → R
  | [] => C.one
  | (r,e) :: rest => C.mul (mleTable C r.length e r) (hotwireHighProduct rest)

@[expose] def hotwireAlignedWindowEq (r : List R) (e : Nat → R)
    (high : List (List R × (Nat → R))) (offset : Nat) : R :=
  C.mul (hotwireChi C r e offset) (hotwireHighProduct C high)

structure HotwireChunk (R : Type) where
  point : List R
  digit : Fin (2^point.length)

@[expose] def hotwirePack : List (HotwireChunk R) → Nat
  | [] => 0
  | a :: rest => a.digit.val + 2^a.point.length * hotwirePack rest

private theorem hwEq_append (r t : List R) (i j : Nat) (hi : i < 2^r.length) :
    hotwireEq C (r ++ t) (i + 2^r.length * j) =
      C.mul (hotwireEq C r i) (hotwireEq C t j) := by
  induction r generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hi
    simp [show i = 0 by omega, hotwireEq, C.one_mul]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at hi ⊢
    rw [List.cons_append, hotwireEq, hotwireEq,
        Nat.mul_right_comm (2^xs.length) 2 j,
        show (i + 2^xs.length * j * 2) % 2 = i % 2 by omega,
        show (i + 2^xs.length * j * 2) / 2 = i / 2 + 2^xs.length * j by omega,
        ih (i/2) (by omega), C.mul_assoc]

private theorem hwHigh_unit (high : List (HotwireChunk R)) :
    hotwireHighProduct C (high.map fun a => (a.point, unitTable C a.digit.val)) =
      hotwireEq C (high.flatMap HotwireChunk.point) (hotwirePack high) := by
  induction high with
  | nil => simp [hotwireHighProduct, hotwireEq, hotwirePack]
  | cons a high ih =>
    simp only [List.map_cons, List.flatMap_cons, hotwireHighProduct, hotwirePack]
    rw [← hotwireChi_zero, hotwireChi_unit, Nat.add_zero, ih, hwEq_append C _ _ _ _ a.digit.isLt]

/-- A valid offset increments the packed address. Overflow contributes zero, with no carry
into the next committed chunk. -/
theorem hotwireAlignedWindowEq_sound (r : List R) (i : Fin (2^r.length))
    (high : List (HotwireChunk R)) (offset : Nat) :
    hotwireAlignedWindowEq C r (unitTable C i.val)
      (high.map fun a => (a.point, unitTable C a.digit.val)) offset =
    if i.val + offset < 2^r.length then
      hotwireEq C (r ++ high.flatMap HotwireChunk.point) (hotwirePack (⟨r,i⟩ :: high) + offset)
    else C.zero := by
  rw [hotwireAlignedWindowEq, hotwireChi_unit, hwHigh_unit]
  split
  next h => rw [hotwirePack, Nat.add_right_comm, hwEq_append C _ _ _ _ h]
  next h => rw [hotwireEq_outside C _ _ (Nat.le_of_not_gt h), C.zero_mul]

theorem hotwireAlignedWindowEq_batch (r : List R) (e : Nat → R)
    (high : List (List R × (Nat → R))) (offsets : List Nat) (ξ : Nat → R) :
    offsets.foldr (fun l s => C.add (C.mul (ξ l) (hotwireAlignedWindowEq C r e high l)) s) C.zero =
    C.mul (offsets.foldr (fun l s => C.add (C.mul (ξ l) (hotwireChi C r e l)) s) C.zero)
      (hotwireHighProduct C high) := by
  induction offsets with
  | nil => exact (C.zero_mul _).symm
  | cons l ls ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, hotwireAlignedWindowEq, C.right_distrib, C.mul_assoc]

/-! ### Equation (8). Suffix products for equality and increment, in one traversal. -/

/-- The first accumulator multiplies equality factors for the high bits. The second
sums over the lowest zero bit, propagating a carry when the current bit is one. -/
@[expose] def eqPlusProducts : List R → List R → R × R
  | [], [] => (C.one, C.zero)
  | z :: zs, x :: xs =>
    let p := eqPlusProducts zs xs
    let nz := C.ringSub C.one z
    let nx := C.ringSub C.one x
    (C.mul (C.add (C.mul nx nz) (C.mul x z)) p.1,
     C.add (C.mul (C.mul nx z) p.1) (C.mul (C.mul x nz) p.2))
  | [], _ :: _ => (C.zero, C.zero)
  | _ :: _, [] => (C.zero, C.zero)

@[expose] def eqPlusFast (ζ r : List R) : R := (eqPlusProducts C ζ r).2

private theorem hwSum_pair (x y : R) (f g : Nat → R) (n : Nat) :
    hotwireSum C (fun j => C.mul (C.mul x (f j)) (C.mul y (g j))) n =
    C.mul (C.mul x y) (hotwireSum C (fun j => C.mul (f j) (g j)) n) := by
  rw [← hwSum_scale]
  exact congrArg (fun k => hotwireSum C k n)
    (funext fun j => C.mul_four_interchange x (f j) y (g j))

private theorem hwProducts_exact (ζ r : List R) (h : ζ.length = r.length) :
    eqPlusProducts C ζ r =
      (hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ j)) (2^r.length),
       hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ (j+1))) (2^r.length)) := by
  induction r generalizing ζ with
  | nil =>
    have : ζ = [] := List.eq_nil_of_length_eq_zero h
    subst ζ
    simp [eqPlusProducts, hotwireSum, hotwireEq, C.mul_one, C.mul_zero, C.zero_add]
  | cons x xs ih =>
    cases ζ with
    | nil => cases h
    | cons z zs =>
      rw [eqPlusProducts, ih zs (Nat.succ.inj h), List.length_cons, Nat.pow_succ,
        hwSum_split, hwSum_split]
      have carry (j : Nat) : hotwireEq C (z :: zs) (2*j+1+1) =
          C.mul (C.ringSub C.one z) (hotwireEq C zs (j+1)) := by
        rw [show 2*j+1+1 = 2*(j+1) by omega, hwEq_even]
      simp only [carry, hwEq_even, hwEq_odd, hwSum_pair, C.right_distrib]

theorem hotwire_eqPlus_running_product_exact (ζ r : List R) (h : ζ.length = r.length) :
    eqPlusFast C ζ r =
      hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ (j+1))) (2^r.length - 1) := by
  rw [eqPlusFast, hwProducts_exact C ζ r h]
  dsimp only
  have last : 2^r.length - 1 + 1 = 2^r.length := Nat.sub_add_cancel (Nat.two_pow_pos _)
  conv => lhs; arg 3; rw [← last]
  rw [hotwireSum, last, hotwireEq_outside C ζ _ (by rw [h]; exact Nat.le_refl _),
    C.mul_zero, C.add_zero]

/-! ### Hotwire §§5.2–5.3. The list concatenates just the active rows of all tables. -/

structure HotwireActiveRow (S : Type) where
  cyc : Nat
  sPre : S
  sPost : S

/-- A gated read of all columns of one entry. The target contains only real entries. -/
structure HotwireAccess (V : Type) where
  target : Nat
  base : Nat
  offset : Nat
  gate : Bool
  value : V

@[expose] def lookupLinkHolds {V : Type} (targets : Nat → List V)
    (reads : List (HotwireAccess V)) : Prop :=
  ∀ a ∈ reads, a.gate = true → (targets a.target)[a.base + a.offset]? = some a.value

theorem lookupLinkHolds_witness :
    lookupLinkHolds (fun _ => [7,8]) [⟨0, 0, 1, true, 8⟩, ⟨0, 2, 3, false, 4⟩] := by
  simp [lookupLinkHolds]

@[expose] def cycleRows (rows : List (HotwireActiveRow S)) (j : Nat) :=
  rows.filter (fun a => a.cyc == j)

@[expose] def actualRowCount (rows : List (HotwireActiveRow S)) (j : Nat) : Nat :=
  (cycleRows rows j).length

@[expose] def cycleSum (rows : List (HotwireActiveRow S)) (j : Nat)
    (f : HotwireActiveRow S → R) : R :=
  (cycleRows rows j).foldr (fun a acc => C.add (f a) acc) C.zero

/-- One coordinate of Definition 5.3. The predecessor of zero never wraps around. -/
@[expose] def stateLinkErr (rows : List (HotwireActiveRow S)) (T j : Nat)
    (encode : S → R) (sInit sFin : S) : R :=
  C.ringSub
    (C.add (cycleSum C rows j (fun a => encode a.sPre)) (if j = T then encode sFin else C.zero))
    (if j = 0 then encode sInit else cycleSum C rows (j-1) (fun a => encode a.sPost))

/-- Both coordinates of the error vanish throughout the padded index space. -/
@[expose] def stateLinkHolds (encodeS : S → R) (rows : List (HotwireActiveRow S))
    (T W : Nat) (sInit sFin : S) : Prop :=
  rows.length = T ∧ T < 2^W ∧ (∀ a ∈ rows, a.cyc < 2^W) ∧
  ∀ j < 2^W,
    stateLinkErr C rows T j (fun _ => C.one) sInit sFin = C.zero ∧
    stateLinkErr C rows T j encodeS sInit sFin = C.zero

/-- Ring counts give coverage. No inference from a residue to an integer count is needed. -/
theorem hotwire_ring_count_one {encodeS : S → R} {rows : List (HotwireActiveRow S)}
    {T W : Nat} {sInit sFin : S} (h : stateLinkHolds C encodeS rows T W sInit sFin)
    (j : Nat) (hj : j < T) :
    cycleSum C rows j (fun _ => C.one) = C.one := by
  have recCount (i : Nat) (hi : i < T) :
      cycleSum C rows i (fun _ => C.one) =
        if i = 0 then C.one else cycleSum C rows (i-1) (fun _ => C.one) := by
    have he := (h.2.2.2 i (Nat.lt_trans hi h.2.1)).1
    unfold stateLinkErr at he
    rw [ite_eq_right (Nat.ne_of_lt hi), C.add_zero] at he
    exact eq_of_ringSub_eq_zero C he
  induction j with
  | zero => exact recCount 0 hj
  | succ j ih => rw [recCount _ hj, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]; exact ih (by omega)

theorem hotwire_cycle_occupied (nontrivial : C.one ≠ C.zero) {encodeS : S → R}
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (h : stateLinkHolds C encodeS rows T W sInit sFin) (j : Nat) (hj : j < T) :
    1 ≤ actualRowCount rows j := by
  have he := hotwire_ring_count_one C h j hj
  unfold actualRowCount
  unfold cycleSum at he
  cases hs : cycleRows rows j with
  | nil =>
    rw [hs, List.foldr_nil] at he
    exact False.elim (nontrivial he.symm)
  | cons a rest => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Constructive pigeonhole argument. Remove one occurrence per required cycle.
Equal lengths force the residual multiset to be empty. -/
private theorem hwPerm (required actual : List Nat) (nd : required.Nodup)
    (sub : required ⊆ actual) (len : actual.length = required.length) :
    actual.Perm required := by
  induction required generalizing actual with
  | nil =>
    have : actual = [] := List.eq_nil_of_length_eq_zero len
    subst actual; exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hit, rest⟩ := List.cons_subset.mp sub
    refine (List.perm_cons_erase hit).trans (.cons x (ih (actual.erase x) tail ?_ ?_))
    · intro i hi
      have ne : i ≠ x := fun e => fresh (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (rest hi)
    · rw [List.length_erase_of_mem hit, len, List.length_cons, Nat.add_sub_cancel]

/-- Proposition 5.4. The cycle permutation counts occurrences even when entire rows
are duplicated. The trace equation includes both boundaries, including T = 0. -/
theorem hotwire_stateLink_columns_sound {ι : Type} (first : ι) (nontrivial : C.one ≠ C.zero)
    {columns : ι → S → R} (inj : ∀ x y, (∀ k, columns k x = columns k y) → x = y)
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (links : ∀ k, stateLinkHolds C (columns k) rows T W sInit sFin) :
    (rows.map HotwireActiveRow.cyc).Perm (List.range T) ∧
    (∀ j, actualRowCount rows j = if j < T then 1 else 0) ∧
    ∃ step : Nat → HotwireActiveRow S,
      (∀ j < T, cycleRows rows j = [step j] ∧ step j ∈ rows ∧ (step j).cyc = j) ∧
      (∀ j ≤ T, (if j < T then (step j).sPre else sFin) =
        (if j = 0 then sInit else (step (j-1)).sPost)) := by
  have h := links first
  have coverage : List.range T ⊆ rows.map HotwireActiveRow.cyc := by
    intro j hj
    apply List.count_pos_iff.mp
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    exact hotwire_cycle_occupied C nontrivial h j (List.mem_range.mp hj)
  have perm := hwPerm _ _ List.nodup_range coverage (by rw [List.length_map, h.1, List.length_range])
  have count (j : Nat) : actualRowCount rows j = if j < T then 1 else 0 := by
    have he := List.perm_iff_count.mp perm j
    rw [List.nodup_range.count, List.count_eq_length_filter, List.filter_map, List.length_map] at he
    simpa only [actualRowCount, cycleRows, Function.comp_def, List.mem_range] using he
  let step (j : Nat) := (cycleRows rows j).headD ⟨j, sInit, sFin⟩
  have uniqueRow (j : Nat) (hj : j < T) : cycleRows rows j = [step j] := by
    have hc := count j
    rw [ite_eq_left hj] at hc
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hc
    unfold step
    rw [ha]; rfl
  refine ⟨perm, count, step, ?_, ?_⟩
  · intro j hj
    have mem : step j ∈ cycleRows rows j := by rw [uniqueRow j hj]; exact .head _
    obtain ⟨hm, he⟩ := List.mem_filter.mp mem
    exact ⟨uniqueRow j hj, hm, beq_iff_eq.mp he⟩
  · intro j hj
    apply inj
    intro k
    let encodeS := columns k
    have he := ((links k).2.2.2 j (Nat.lt_of_le_of_lt hj h.2.1)).2
    change stateLinkErr C rows T j encodeS sInit sFin = C.zero at he
    unfold stateLinkErr at he
    have before :
        C.add (cycleSum C rows j (fun a => encodeS a.sPre)) (if j = T then encodeS sFin else C.zero) =
        encodeS (if j < T then (step j).sPre else sFin) := by
      by_cases lt : j < T
      · simp only [cycleSum, uniqueRow j lt, List.foldr_cons, List.foldr_nil, C.add_zero,
          ite_eq_left lt, ite_eq_right (Nat.ne_of_lt lt)]
      · have empty : cycleRows rows j = [] :=
          List.eq_nil_of_length_eq_zero ((count j).trans (ite_eq_right lt))
        simp only [cycleSum, empty, List.foldr_nil, ite_eq_left (show j = T by omega),
          C.zero_add, ite_eq_right lt]
    have after :
        (if j = 0 then encodeS sInit else cycleSum C rows (j-1) (fun a => encodeS a.sPost)) =
        encodeS (if j = 0 then sInit else (step (j-1)).sPost) := by
      by_cases hz : j = 0
      · rw [ite_eq_left hz, ite_eq_left hz]
      · rw [ite_eq_right hz, ite_eq_right hz, cycleSum, uniqueRow _ (by omega),
          List.foldr_cons, List.foldr_nil, C.add_zero]
    rw [before, after] at he
    exact eq_of_ringSub_eq_zero C he

/-- A single injective state coordinate suffices as a special case. -/
theorem hotwire_stateLink_cycle_bijection_sound (nontrivial : C.one ≠ C.zero)
    {encodeS : S → R} (inj : ∀ x y, encodeS x = encodeS y → x = y)
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (h : stateLinkHolds C encodeS rows T W sInit sFin) :
    (rows.map HotwireActiveRow.cyc).Perm (List.range T) ∧
    (∀ j, actualRowCount rows j = if j < T then 1 else 0) ∧
    ∃ step : Nat → HotwireActiveRow S,
      (∀ j < T, cycleRows rows j = [step j] ∧ step j ∈ rows ∧ (step j).cyc = j) ∧
      (∀ j ≤ T, (if j < T then (step j).sPre else sFin) =
        (if j = 0 then sInit else (step (j-1)).sPost)) := by
  exact hotwire_stateLink_columns_sound C () nontrivial (columns := fun _ => encodeS)
    (fun x y he => inj x y (he ())) (fun _ => h)

/-- Package the ordered execution for consumers that supply a local step checker.
The lookup obligation binds every enabled block coordinate to a real target entry. -/
theorem hotwire_links_columns_execution {V ι : Type} (first : ι) (nontrivial : C.one ≠ C.zero)
    {columns : ι → S → R} (inj : ∀ x y, (∀ k, columns k x = columns k y) → x = y)
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (links : ∀ k, stateLinkHolds C (columns k) rows T W sInit sFin)
    (targets : Nat → List V) (reads : HotwireActiveRow S → List (HotwireAccess V))
    (valid : S → S → Prop)
    (lookups : ∀ a ∈ rows, lookupLinkHolds targets (reads a))
    (localStep : ∀ a ∈ rows, lookupLinkHolds targets (reads a) → valid a.sPre a.sPost) :
    ∃ state : Nat → S, state 0 = sInit ∧ state T = sFin ∧
      ∀ j < T, valid (state j) (state (j+1)) ∧
        cycleRows rows j = [⟨j,state j,state (j+1)⟩] := by
  obtain ⟨_,_,step,uniqueRow,chain⟩ :=
    hotwire_stateLink_columns_sound C first nontrivial inj links
  let state (j : Nat) := if j = 0 then sInit else (step (j-1)).sPost
  refine ⟨state,rfl,?_,?_⟩
  · have last := chain T (Nat.le_refl _)
    rw [ite_eq_right (Nat.lt_irrefl _)] at last
    exact last.symm
  · intro j hj
    obtain ⟨bucket,mem,cyc⟩ := uniqueRow j hj
    have pre : (step j).sPre = state j := by
      have eq := chain j (Nat.le_of_lt hj)
      rw [ite_eq_left hj] at eq
      exact eq
    have post : state (j+1) = (step j).sPost := by
      simp only [state, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← pre, post, bucket]
    refine ⟨localStep _ mem (lookups _ mem),?_⟩
    exact congrArg (fun i => [HotwireActiveRow.mk i (step j).sPre (step j).sPost]) cyc

theorem hotwire_links_execution {V : Type} (nontrivial : C.one ≠ C.zero)
    {encodeS : S → R} (inj : ∀ x y, encodeS x = encodeS y → x = y)
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (link : stateLinkHolds C encodeS rows T W sInit sFin)
    (targets : Nat → List V) (reads : HotwireActiveRow S → List (HotwireAccess V))
    (valid : S → S → Prop)
    (lookups : ∀ a ∈ rows, lookupLinkHolds targets (reads a))
    (localStep : ∀ a ∈ rows, lookupLinkHolds targets (reads a) → valid a.sPre a.sPost) :
    ∃ state : Nat → S, state 0 = sInit ∧ state T = sFin ∧
      ∀ j < T, valid (state j) (state (j+1)) ∧
        cycleRows rows j = [⟨j,state j,state (j+1)⟩] := by
  exact hotwire_links_columns_execution C () nontrivial (columns := fun _ => encodeS)
    (fun x y he => inj x y (he ())) (fun _ => link) targets reads valid lookups localStep

/-- Two active rows in reverse order, including a nonconstant state coordinate in characteristic two. -/
theorem stateLinkHolds_witness :
    stateLinkHolds gf2RingModel id [⟨1,true,false⟩, ⟨0,false,true⟩] 2 2 false false := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · simp
  · intro j hj
    have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem stateLinkHolds_empty_witness :
    stateLinkHolds gf2RingModel id [] 0 0 true true := by
  refine ⟨rfl, by decide, by simp, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j; exact ⟨rfl,rfl⟩

end Hotwire

end Aurora.Proof.FoldCore

end
