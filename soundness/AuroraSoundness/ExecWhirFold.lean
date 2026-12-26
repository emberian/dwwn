module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ExecWhirCode
public import AuroraSoundness.MutualCorrelatedAgreement

/-!
# Mutual correlated agreement for the executable WHIR fold

An executable WHIR stage reads an authenticated payload at a queried position
and reduces its interleaved columns with a table combiner `cs` and the `k`
sumcheck challenges `rs`: `answer [1] rs row` on folded 1-table stages, and
`answer [1, γ] rs row` on the 2-table `[f_wit, f_mask]` Stage-0 commitment.
`MutualCorrelatedAgreement` proves unique-decoding mutual correlated agreement
for the binary fold tree `foldWordTree`, which combines `f₀ + γ f₁`. The
executable combiner is `f₀ + γ (f₀ + f₁)`. The two differ by the Boolean-table
to monomial change of basis `mobN`, an involution in characteristic two.

* `exec_fold_mutual_correlated_agreement` instantiates
  `reedSolomon_multiword_fold_udr_mca` for 1-table `[1]` stages.
* `exec_weighted_fold_mutual_correlated_agreement` covers arbitrary fixed table
  combiners `cs : List W`.
* `exec_two_table_fold_mutual_correlated_agreement` covers Stage-0 2-table
  `[1, γ]` folding across both `γ` and `rs`, extracting both tables `(f₀, f₁)`
  on a single shared agreement set `S` whose `[1, γ]` combination folds to `g`.
-/

public section
noncomputable section

namespace AuroraSoundness.ExecWhir

open Polynomial
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab mle mix atRow slices answer Payload)
open Aurora.Exec.Scaled384 (cosetPoint)

/-! ## Boolean-table to monomial change of basis -/

section Mobius

variable {V : Type*} [AddCommMonoid V]

/-- Replace each pair `(a, b)` of sibling entries by `(a, a + b)`, on every
one of the low `r` index bits. -/
@[expose] def mobN : ℕ → (ℕ → V) → ℕ → V
  | 0, f => f
  | r + 1, f => fun m =>
    if m % 2 = 0 then mobN r (fun j => f (2 * j)) (m / 2)
    else mobN r (fun j => f (2 * j) + f (2 * j + 1)) (m / 2)

theorem mobN_succ (r : ℕ) (f : ℕ → V) (m : ℕ) :
    mobN (r + 1) f m =
      if m % 2 = 0 then mobN r (fun j => f (2 * j)) (m / 2)
      else mobN r (fun j => f (2 * j) + f (2 * j + 1)) (m / 2) := rfl

theorem mobN_even (r : ℕ) (f : ℕ → V) (j : ℕ) :
    mobN (r + 1) f (2 * j) = mobN r (fun j => f (2 * j)) j := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  rw [mobN_succ, ite_eq_left h1, h2]

theorem mobN_odd (r : ℕ) (f : ℕ → V) (j : ℕ) :
    mobN (r + 1) f (2 * j + 1) = mobN r (fun j => f (2 * j) + f (2 * j + 1)) j := by
  have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [mobN_succ, ite_eq_right h1, h2]

theorem mobN_add (r : ℕ) : ∀ (f g : ℕ → V) (m : ℕ),
    mobN r (fun m => f m + g m) m = mobN r f m + mobN r g m := by
  induction r with
  | zero => intro f g m; rfl
  | succ r ih =>
    intro f g m
    rw [mobN_succ, mobN_succ, mobN_succ]
    by_cases h : m % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      exact ih (fun j => f (2 * j)) (fun j => g (2 * j)) (m / 2)
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      have e : (fun j => f (2 * j) + g (2 * j) + (f (2 * j + 1) + g (2 * j + 1))) =
          fun j => (f (2 * j) + f (2 * j + 1)) + (g (2 * j) + g (2 * j + 1)) :=
        funext fun j => add_add_add_comm _ _ _ _
      rw [e]
      exact ih (fun j => f (2 * j) + f (2 * j + 1)) (fun j => g (2 * j) + g (2 * j + 1)) (m / 2)

theorem mobN_map {V' : Type*} [AddCommMonoid V'] (φ : V →+ V') (r : ℕ) :
    ∀ (f : ℕ → V) (m : ℕ), mobN r (fun m => φ (f m)) m = φ (mobN r f m) := by
  induction r with
  | zero => intro f m; rfl
  | succ r ih =>
    intro f m
    rw [mobN_succ, mobN_succ]
    by_cases h : m % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h]
      exact ih (fun j => f (2 * j)) (m / 2)
    · rw [ite_eq_right h, ite_eq_right h]
      have e : (fun j => φ (f (2 * j)) + φ (f (2 * j + 1))) =
          fun j => φ (f (2 * j) + f (2 * j + 1)) :=
        funext fun j => (map_add φ _ _).symm
      rw [e]
      exact ih (fun j => f (2 * j) + f (2 * j + 1)) (m / 2)

theorem mobN_congr (r : ℕ) : ∀ (f g : ℕ → V), (∀ m < 2 ^ r, f m = g m) →
    ∀ m < 2 ^ r, mobN r f m = mobN r g m := by
  induction r with
  | zero => intro f g h m hm; exact h m hm
  | succ r ih =>
    intro f g h m hm
    rw [pow_succ] at h hm
    have hm2 : m / 2 < 2 ^ r := by omega
    rw [mobN_succ, mobN_succ]
    by_cases hp : m % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp]
      exact ih _ _ (fun j hj => h (2 * j) (by omega)) _ hm2
    · rw [ite_eq_right hp, ite_eq_right hp]
      refine ih _ _ (fun j hj => ?_) _ hm2
      show f (2 * j) + f (2 * j + 1) = g (2 * j) + g (2 * j + 1)
      rw [h (2 * j) (by omega), h (2 * j + 1) (by omega)]

theorem mobN_induction (p : V → Prop) (hadd : ∀ a b, p a → p b → p (a + b)) (r : ℕ) :
    ∀ f : ℕ → V, (∀ m, p (f m)) → ∀ m, p (mobN r f m) := by
  induction r with
  | zero => intro f h m; exact h m
  | succ r ih =>
    intro f h m
    rw [mobN_succ]
    by_cases hp : m % 2 = 0
    · rw [ite_eq_left hp]
      exact ih _ (fun j => h (2 * j)) _
    · rw [ite_eq_right hp]
      exact ih _ (fun j => hadd _ _ (h (2 * j)) (h (2 * j + 1))) _

/-- In characteristic two the change of basis is its own inverse. -/
theorem mobN_involutive (hV : ∀ v : V, v + v = 0) (r : ℕ) :
    ∀ (f : ℕ → V) (m : ℕ), mobN r (mobN r f) m = f m := by
  induction r with
  | zero => intro f m; rfl
  | succ r ih =>
    intro f m
    rw [mobN_succ]
    by_cases h : m % 2 = 0
    · rw [ite_eq_left h]
      have e : (fun j => mobN (r + 1) f (2 * j)) = mobN r (fun j => f (2 * j)) :=
        funext fun j => mobN_even r f j
      rw [e, ih]
      show f (2 * (m / 2)) = f m
      congr 1
      omega
    · rw [ite_eq_right h]
      have e : (fun j => mobN (r + 1) f (2 * j) + mobN (r + 1) f (2 * j + 1)) =
          mobN r (fun j => f (2 * j) + (f (2 * j) + f (2 * j + 1))) := by
        funext j
        rw [mobN_even, mobN_odd]
        exact (mobN_add r (fun j => f (2 * j)) (fun j => f (2 * j) + f (2 * j + 1)) j).symm
      rw [e, ih]
      show f (2 * (m / 2)) + (f (2 * (m / 2)) + f (2 * (m / 2) + 1)) = f m
      rw [← add_assoc, hV, zero_add]
      congr 1
      omega

end Mobius

/-! ## The executable fold is the binary fold tree in monomial coordinates -/

section Fold

variable {ι : Type*}

/-- `foldWordTree` on families indexed by `ℕ`. -/
@[expose] def foldNat : (r : ℕ) → (Fin r → W) → (ℕ → ι → W) → ι → W
  | 0, _, f => f 0
  | r + 1, γ, f => foldNat r (γ ∘ Fin.succ) (fun j i => f (2 * j) i + γ 0 * f (2 * j + 1) i)

theorem foldWordTree_eq_foldNat (r : ℕ) : ∀ (γ : Fin r → W) (f : ℕ → ι → W),
    foldWordTree r γ (fun m : Fin (2 ^ r) => f m.val) = foldNat r γ f := by
  induction r with
  | zero => intro γ f; rfl
  | succ r ih =>
    intro γ f
    exact ih (γ ∘ Fin.succ) (fun j i => f (2 * j) i + γ 0 * f (2 * j + 1) i)

/-- Pointwise multiplication by a constant, as an additive map on words. -/
@[expose] def smulHom (c : W) : (ι → W) →+ (ι → W) where
  toFun v := fun i => c * v i
  map_zero' := by funext i; simp
  map_add' v w := by funext i; simp [mul_add]

theorem foldNat_mobN (r : ℕ) : ∀ (γ : Fin r → W) (f : ℕ → ι → W),
    foldNat r γ (mobN r f) = fun i => mle (List.ofFn γ) (fun c => f c i) := by
  induction r with
  | zero => intro γ f; funext i; simp [foldNat, mobN, mle]
  | succ r ih =>
    intro γ f
    have e : (fun j i => mobN (r + 1) f (2 * j) i + γ 0 * mobN (r + 1) f (2 * j + 1) i) =
        mobN r (fun j => f (2 * j) + smulHom (γ 0) (f (2 * j) + f (2 * j + 1))) := by
      funext j
      rw [mobN_even, mobN_odd]
      have h1 : mobN r (fun j => f (2 * j) + smulHom (γ 0) (f (2 * j) + f (2 * j + 1))) j =
          mobN r (fun j => f (2 * j)) j +
            mobN r (fun j => smulHom (γ 0) (f (2 * j) + f (2 * j + 1))) j :=
        mobN_add r (fun j => f (2 * j)) (fun j => smulHom (γ 0) (f (2 * j) + f (2 * j + 1))) j
      have h2 : mobN r (fun j => smulHom (γ 0) (f (2 * j) + f (2 * j + 1))) j =
          smulHom (γ 0) (mobN r (fun j => f (2 * j) + f (2 * j + 1)) j) :=
        mobN_map (smulHom (γ 0)) r (fun j => f (2 * j) + f (2 * j + 1)) j
      rw [h1, h2]
      rfl
    show foldNat r (γ ∘ Fin.succ)
      (fun j i => mobN (r + 1) f (2 * j) i + γ 0 * mobN (r + 1) f (2 * j + 1) i) = _
    rw [e, ih]
    funext i
    rw [List.ofFn_succ, ← Aurora.Exec.Scaled.mle_bind]
    rfl

/-- **The executable fold is the MCA combiner.** Reducing a row of `2^k`
symbols with the challenges `rs` is the `k`-layer binary fold tree of
`MutualCorrelatedAgreement` applied to the columns in monomial coordinates. -/
theorem exec_fold_eq_foldWordTree (k : ℕ) (rs : Fin k → W) (col : ℕ → ι → W) (i : ι) :
    mle (List.ofFn rs) (fun c => col c i) =
      foldWordTree k rs (fun m : Fin (2 ^ k) => mobN k col m.val) i := by
  rw [foldWordTree_eq_foldNat k rs (mobN k col), foldNat_mobN]

end Fold

theorem mle_const_zero (xs : List W) : mle xs (fun _ => (0 : W)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show mix x (mle xs (fun _ => (0 : W))) (mle xs (fun _ => (0 : W))) = 0
    rw [ih, mix_def]
    simp

theorem atRow_eq_getD (vs : List W) (c : ℕ) : atRow vs c = vs[c]?.getD gf192Zero := by
  unfold atRow
  induction vs generalizing c with
  | nil => rfl
  | cons _ xs ih => cases c with | zero => rfl | succ c => exact ih c

theorem atRow_ofFn {m : ℕ} (g : Fin m → W) (c : ℕ) (hc : c < m) :
    atRow (List.ofFn g) c = g ⟨c, hc⟩ := by
  have hlen : c < (List.ofFn g).length := by simpa using hc
  rw [atRow_eq_getD, List.getElem?_eq_getElem hlen, List.getElem_ofFn, Option.getD_some]

/-- With the single batching coefficient one, the verifier's reduction of an
authenticated payload reads only its first column list. -/
theorem answer_one (rs : List W) (row : Payload) :
    answer [gf192One] rs row = mle rs (atRow (row.headD [])) := by
  have hd : ∀ l : List W, Aurora.Exec.Scaled.dot [] l = (0 : W) := fun l => by cases l <;> rfl
  cases row with
  | nil =>
    have e : atRow ([] : List W) = fun _ => (0 : W) := by
      funext j
      simp [atRow]
      rfl
    show Aurora.Exec.Scaled.dot [gf192One] [] = mle rs (atRow ([] : List W))
    rw [e, mle_const_zero]
    rfl
  | cons v vs =>
    unfold answer
    rw [List.map_cons, Aurora.Exec.Scaled.dot, hd]
    exact (add_zero _).trans (one_mul _)

/-- Pointwise `cs`-weighted linear combination of the column lists in a payload. -/
@[expose] def weightedRow (cs : List W) (row : Payload) : Tab :=
  fun c => Aurora.Exec.Scaled.dot cs (row.map (fun r => atRow r c))

/-- For any batching coefficients `cs`, `answer cs rs row` is the multilinear
extension of the `cs`-weighted payload row. -/
theorem answer_eq_mle_weightedRow (cs rs : List W) (row : Payload) :
    answer cs rs row = mle rs (weightedRow cs row) := by
  have hdotNil : ∀ l : List W, Aurora.Exec.Scaled.dot [] l = (0 : W) :=
    fun l => by cases l <;> rfl
  induction cs generalizing row with
  | nil =>
    unfold answer weightedRow
    have hz : (fun c => Aurora.Exec.Scaled.dot [] (row.map (fun r => atRow r c))) =
        fun _ => (0 : W) := funext fun _ => hdotNil _
    rw [hdotNil, hz, mle_const_zero]
  | cons c₀ cs ih =>
    cases row with
    | nil =>
      have hz : weightedRow (c₀ :: cs) [] = fun _ => (0 : W) := funext fun _ => rfl
      rw [hz, mle_const_zero]
      rfl
    | cons r₀ rows' =>
      unfold answer
      rw [List.map_cons, Aurora.Exec.Scaled.dot]
      have htail : Aurora.Exec.Scaled.dot cs (rows'.map (fun r => mle rs (atRow r))) =
          answer cs rs rows' := rfl
      rw [htail, ih rows', ← Aurora.Exec.Scaled.mle_scale rs c₀ (atRow r₀),
        ← Aurora.Exec.Scaled.mle_add]
      rfl

/-- With the Stage-0 2-table combiner `[1, γ]`, the verifier's reduction of an
authenticated payload combines the multilinear extensions of its first two
column lists with `[1, γ]`. -/
theorem answer_two (γ : W) (rs : List W) (row : Payload) :
    answer [gf192One, γ] rs row =
      mle rs (atRow (row.headD [])) + γ * mle rs (atRow (row.tail.headD [])) := by
  have hd : ∀ l : List W, Aurora.Exec.Scaled.dot [] l = (0 : W) := fun l => by cases l <;> rfl
  have hnil : atRow ([] : List W) = fun _ => (0 : W) := by
    funext j
    simp [atRow]
    rfl
  cases row with
  | nil =>
    show (0 : W) = mle rs (atRow []) + γ * mle rs (atRow [])
    rw [hnil, mle_const_zero]
    simp
  | cons r₀ rest =>
    cases rest with
    | nil =>
      show gf192AddExec (gf192MulExec gf192One (mle rs (atRow r₀))) gf192Zero =
        mle rs (atRow r₀) + γ * mle rs (atRow [])
      rw [hnil, mle_const_zero]
      change (1 : W) * mle rs (atRow r₀) + 0 = mle rs (atRow r₀) + γ * 0
      simp
    | cons r₁ tail =>
      unfold answer
      rw [List.map_cons, List.map_cons, Aurora.Exec.Scaled.dot, Aurora.Exec.Scaled.dot, hd]
      change (1 : W) * mle rs (atRow r₀) + (γ * mle rs (atRow r₁) + 0) =
        mle rs (atRow r₀) + γ * mle rs (atRow r₁)
      simp

/-! ## The universal fold bound -/

theorem mem_rsWordAgreeSet {ι : Type*} [Fintype ι] (dom w : ι → W) (P : W[X]) (i : ι) :
    i ∈ rsWordAgreeSet dom w P ↔ P.eval (dom i) = w i := by
  unfold rsWordAgreeSet
  simp

/-- Positions below `N` at which the old word is present. -/
abbrev PresentRows (N : ℕ) (rows : ℕ → Option Payload) :=
  {i : Fin N // (rows i.val).isSome = true}

/-- Column `c` of the old word, on present positions. -/
@[expose] def presentCol (N : ℕ) (rows : ℕ → Option Payload) (c : ℕ) (i : PresentRows N rows) : W :=
  atRow (((rows i.val.val).getD []).headD []) c

/-- Exceptional challenges per folded pair at agreement above `5/8`: the
Berlekamp–Welch kernel-height bound `k · ⌊N / (2A - k + 1 - N)⌋ + (N - k)` of
`reedSolomon_full_udr_mca` with `N = 2^(n+rate)`, `k = 2^n` and
`A = ⌊5N/8⌋ + 1`. At rate `1/4` the denominator is `3`. -/
@[expose] def foldPairExBound (n rate : ℕ) : ℕ :=
  2 ^ n * (2 ^ (n + rate) / (2 * (5 * 2 ^ (n + rate) / 8 + 1) - 2 ^ n + 1 - 2 ^ (n + rate))) +
    (2 ^ (n + rate) - 2 ^ n)

/-- **Unique-decoding mutual correlated agreement for one executable WHIR
fold.** Fix any old word `rows` (a missing row never agrees with anything),
any stage geometry with rate at most `1/4`, and any number `k` of fold
variables. There are exceptional sets of challenges, one per layer and prefix,
of the stated sizes, such that for every challenge vector `rs` avoiding them
and every table `g`:

if the reduced answers agree with the codeword of `g` on a set `A` of more
than `5/8` of the positions, then a single interleaved table `f` exists whose
codeword rows equal the old word on a set `S` of more than `5/8` of the
positions, and `g` is the fold of `f` by `rs`.

The hypothesis is about `answer`, `cosetPoint` and `mle` as executed. -/
theorem exec_fold_mutual_correlated_agreement (n rate k : ℕ) (hrate : 2 ≤ rate)
    (cap : n + rate + 1 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) ∧
      ∀ rs : Fin k → W,
        (∀ t : Fin k, rs t ∉ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        ∀ (g : Tab) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (n + rate)) →
          5 * 2 ^ (n + rate) < 8 * A.card →
          (∀ i ∈ A, ∃ row, rows i = some row ∧
            answer [gf192One] (List.ofFn rs) row = mle (cosetPoint n rate i) g) →
          ∃ (f : Tab) (S : Finset ℕ), S ⊆ Finset.range (2 ^ (n + rate)) ∧
            5 * 2 ^ (n + rate) < 8 * S.card ∧
            (∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
              atRow (row.headD []) c =
                mle (cosetPoint n rate i) (fun t => f (2 ^ k * t + c))) ∧
            ∀ j < 2 ^ n, g j =
              ((List.ofFn rs).foldl (fun h r => Aurora.Exec.Scaled.bind r h) f) j := by
  -- the domain: present positions, with the code's own evaluation points
  let dom : PresentRows (2 ^ (n + rate)) rows → W := fun i => cosetDomain n rate i.val
  have hInj : Function.Injective dom :=
    (cosetDomain_injective n rate cap).comp Subtype.val_injective
  let col := presentCol (2 ^ (n + rate)) rows
  have hcardLe : Fintype.card (PresentRows (2 ^ (n + rate)) rows) ≤ 2 ^ (n + rate) := by
    have h := Fintype.card_le_of_injective
      (Subtype.val : PresentRows (2 ^ (n + rate)) rows → Fin (2 ^ (n + rate)))
      Subtype.val_injective
    rwa [Fintype.card_fin] at h
  have hk4 : 4 * 2 ^ n ≤ 2 ^ (n + rate) := by
    have h4 : 2 ^ 2 ≤ 2 ^ rate := Nat.pow_le_pow_right (by decide) hrate
    have h := Nat.mul_le_mul_left (2 ^ n) h4
    rw [pow_add]
    omega
  have hkPos : 0 < 2 ^ n := Nat.two_pow_pos n
  -- every claimed agreement set embeds in the agreement set on present rows
  have hAgree : ∀ (rs : Fin k → W) (g : Tab) (A : Finset ℕ),
      A ⊆ Finset.range (2 ^ (n + rate)) →
      (∀ i ∈ A, ∃ row, rows i = some row ∧
        answer [gf192One] (List.ofFn rs) row = mle (cosetPoint n rate i) g) →
      A.card ≤ (rsWordAgreeSet dom (fun i => mle (List.ofFn rs) (fun c => col c i))
        (codePoly n g)).card := by
    intro rs g A hAsub hA
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun i :
      PresentRows (2 ^ (n + rate)) rows => i.val.val))
    intro i hi
    have hiN : i < 2 ^ (n + rate) := Finset.mem_range.mp (hAsub hi)
    obtain ⟨row, hrow, hans⟩ := hA i hi
    have hsome : (rows i).isSome = true := by rw [hrow]; rfl
    refine Finset.mem_image.mpr ⟨⟨⟨i, hiN⟩, hsome⟩, ?_, rfl⟩
    rw [mem_rsWordAgreeSet]
    have hcol : (fun c => col c ⟨⟨i, hiN⟩, hsome⟩) = atRow (row.headD []) := by
      funext c
      show atRow (((rows i).getD []).headD []) c = _
      rw [hrow]
      rfl
    show (codePoly n g).eval (cosetDomain n rate ⟨i, hiN⟩) = _
    rw [cosetDomain_apply, codePoly_eval_coset n rate i g cap hiN, ← hans, answer_one, hcol]
  by_cases hbig : 5 * 2 ^ (n + rate) / 8 + 1 ≤ Fintype.card (PresentRows (2 ^ (n + rate)) rows)
  swap
  · -- too few present rows: no challenge can reach the threshold
    refine ⟨fun _ _ => ∅, fun t pref => by simp, ?_⟩
    intro rs _ g A hAsub hAcard hA
    have h1 := hAgree rs g A hAsub hA
    have h2 := Finset.card_le_univ (rsWordAgreeSet dom
      (fun i => mle (List.ofFn rs) (fun c => col c i)) (codePoly n g))
    omega
  · have hkn : 2 ^ n ≤ Fintype.card (PresentRows (2 ^ (n + rate)) rows) := by omega
    have hUdr : 2 * (Fintype.card (PresentRows (2 ^ (n + rate)) rows) -
        (5 * 2 ^ (n + rate) / 8 + 1)) <
        Fintype.card (PresentRows (2 ^ (n + rate)) rows) - (2 ^ n - 1) := by omega
    obtain ⟨ExL, hExCard, hMain⟩ := reedSolomon_multiword_fold_udr_mca hInj hkPos hkn hUdr k
      (fun m : Fin (2 ^ k) => mobN k col m.val)
    have hAeq : Fintype.card (PresentRows (2 ^ (n + rate)) rows) -
        (Fintype.card (PresentRows (2 ^ (n + rate)) rows) - (5 * 2 ^ (n + rate) / 8 + 1)) =
        5 * 2 ^ (n + rate) / 8 + 1 := by omega
    refine ⟨ExL, fun t pref => ?_, ?_⟩
    · refine (hExCard t pref).trans (Nat.mul_le_mul_left _ ?_)
      rw [hAeq]
      unfold foldPairExBound
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.div_le_div hcardLe (by omega) (by omega)))
        (Nat.sub_le_sub_right hcardLe _)
    · intro rs hrs g A hAsub hAcard hA
      have hA1 := hAgree rs g A hAsub hA
      have hfold : foldWordTree k rs (fun m : Fin (2 ^ k) => mobN k col m.val) =
          fun i => mle (List.ofFn rs) (fun c => col c i) :=
        funext fun i => (exec_fold_eq_foldWordTree k rs col i).symm
      obtain ⟨U, S, hUdeg, hScard, hUS⟩ := hMain rs hrs
        ⟨codePoly n g, codePoly_natDegree_lt n g, by rw [hfold, hAeq]; omega⟩
      rw [hAeq] at hScard
      -- back to Boolean-table coordinates
      let U' : ℕ → W[X] := fun m => if h : m < 2 ^ k then U ⟨m, h⟩ else 0
      have hVdeg : ∀ m, (mobN k U' m).natDegree < 2 ^ n := by
        refine mobN_induction (fun P : W[X] => P.natDegree < 2 ^ n)
          (fun a b ha hb => lt_of_le_of_lt (natDegree_add_le a b) (max_lt ha hb)) k U' ?_
        intro m
        show (if h : m < 2 ^ k then U ⟨m, h⟩ else 0).natDegree < 2 ^ n
        split
        · exact hUdeg _
        · simp
      have hVS : ∀ i ∈ S, ∀ c < 2 ^ k, (mobN k U' c).eval (dom i) = col c i := by
        intro i hi c hc
        have h1 := mobN_map (Polynomial.evalRingHom (dom i)).toAddMonoidHom k U' c
        have h2 := mobN_congr k (fun m => (Polynomial.evalRingHom (dom i)).toAddMonoidHom (U' m))
          (fun m => Pi.evalAddMonoidHom (fun _ => W) i (mobN k col m))
          (fun m hm => by
            show (if h : m < 2 ^ k then U ⟨m, h⟩ else 0).eval (dom i) = mobN k col m i
            rw [dite_eq_left hm]
            exact hUS i hi ⟨m, hm⟩) c hc
        have h3 := mobN_map (Pi.evalAddMonoidHom (fun _ => W) i) k (mobN k col) c
        have h4 := mobN_involutive (V := PresentRows (2 ^ (n + rate)) rows → W)
          (fun v => funext fun x => add_self_W (v x)) k col c
        show (Polynomial.evalRingHom (dom i)).toAddMonoidHom (mobN k U' c) = col c i
        rw [← h1, h2, h3, h4]
        rfl
      choose F hF using fun c : ℕ => codePoly_surjective n (by omega) (mobN k U' c) (hVdeg c)
      let f : Tab := fun j => F (j % 2 ^ k) (j / 2 ^ k)
      have hslice : ∀ c < 2 ^ k, (fun t => f (2 ^ k * t + c)) = F c := by
        intro c hc
        funext t
        have h1 : (2 ^ k * t + c) % 2 ^ k = c := by
          rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hc
        have h2 : (2 ^ k * t + c) / 2 ^ k = t := by
          rw [Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hc, Nat.add_zero]
        show F ((2 ^ k * t + c) % 2 ^ k) ((2 ^ k * t + c) / 2 ^ k) = F c t
        rw [h1, h2]
      -- the old word equals the codeword rows of `f` on `S`
      have hrowS : ∀ i ∈ S, ∀ c < 2 ^ k,
          col c i = mle (cosetPoint n rate i.val.val) (fun t => f (2 ^ k * t + c)) := by
        intro i hi c hc
        rw [hslice c hc, ← hVS i hi c hc, ← hF c]
        show (codePoly n (F c)).eval (cosetDomain n rate i.val) = _
        rw [cosetDomain_apply]
        exact codePoly_eval_coset n rate i.val.val (F c) cap i.val.isLt
      refine ⟨f, S.image (fun i => i.val.val), ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr i.val.isLt
      · rw [Finset.card_image_of_injective _
          (fun a b h => Subtype.ext (Fin.ext h))]
        omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp i.property
        refine ⟨row, hrow, fun c hc => ?_⟩
        rw [← hrowS i hi c hc]
        show _ = atRow (((rows i.val.val).getD []).headD []) c
        rw [hrow]
        rfl
      · -- the candidate is the fold of `f`
        let h : Tab := (List.ofFn rs).foldl (fun h r => Aurora.Exec.Scaled.bind r h) f
        have hfoldS : ∀ i ∈ S, (codePoly n h).eval (dom i) =
            mle (List.ofFn rs) (fun c => col c i) := by
          intro i hi
          show (codePoly n h).eval (cosetDomain n rate i.val) = _
          rw [cosetDomain_apply, codePoly_eval_coset n rate i.val.val h cap i.val.isLt]
          show mle (cosetPoint n rate i.val.val)
            ((List.ofFn rs).foldl (fun h r => Aurora.Exec.Scaled.bind r h) f) = _
          rw [Aurora.Exec.Scaled.mle_fold, ← Aurora.Exec.Scaled.mle_slices]
          apply Aurora.Exec.Scaled.mle_congr
          intro c hc
          have hc' : c < 2 ^ k := by simpa using hc
          have hAtRow : ∀ (vs : List W) (j : Nat),
              Aurora.Exec.Scaled.atRowAux vs j = vs[j]?.getD gf192Zero := by
            intro vs
            induction vs with
            | nil => intro _; rfl
            | cons _ xs ih => intro j; cases j with | zero => rfl | succ j => exact ih j
          rw [hrowS i hi c hc']
          simp [atRow, hAtRow, slices, hc']
        have heq : codePoly n g = codePoly n h := by
          by_contra hne
          have hD : codePoly n g - codePoly n h ≠ 0 := sub_ne_zero.mpr hne
          let T := rsWordAgreeSet dom (fun i => mle (List.ofFn rs) (fun c => col c i))
            (codePoly n g) ∩ S
          have hTroot : (T.image dom).val ⊆ (codePoly n g - codePoly n h).roots := by
            intro a ha
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
            obtain ⟨hiA, hiS⟩ := Finset.mem_inter.mp hi
            rw [Polynomial.mem_roots hD, Polynomial.IsRoot.def, eval_sub, hfoldS i hiS,
              (mem_rsWordAgreeSet _ _ _ _).mp hiA, sub_self]
          have hc1 := Polynomial.card_le_degree_of_subset_roots hTroot
          rw [Finset.card_image_of_injective _ hInj] at hc1
          have hc2 := (natDegree_sub_le (codePoly n g) (codePoly n h))
          have hc3 := codePoly_natDegree_lt n g
          have hc4 := codePoly_natDegree_lt n h
          have hc5 := Finset.card_union_add_card_inter
            (rsWordAgreeSet dom (fun i => mle (List.ofFn rs) (fun c => col c i)) (codePoly n g)) S
          have hc6 := Finset.card_le_univ
            (rsWordAgreeSet dom (fun i => mle (List.ofFn rs) (fun c => col c i)) (codePoly n g) ∪ S)
          have hc7 : T.card = (rsWordAgreeSet dom
            (fun i => mle (List.ofFn rs) (fun c => col c i)) (codePoly n g) ∩ S).card := rfl
          omega
        intro j hj
        exact codePoly_injective n (by omega) g h heq j hj

/-- **Unique-decoding mutual correlated agreement for any fixed table combiner `cs`.**
For any batching vector `cs : List W`, agreement above `5/8` between
`answer cs (List.ofFn rs)` and the codeword of `g` forces the `cs`-weighted
payload columns to decode to a single interleaved table `f` whose fold by `rs`
is `g`. -/
theorem exec_weighted_fold_mutual_correlated_agreement (cs : List W) (n rate k : ℕ)
    (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) ∧
      ∀ rs : Fin k → W,
        (∀ t : Fin k, rs t ∉ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        ∀ (g : Tab) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (n + rate)) →
          5 * 2 ^ (n + rate) < 8 * A.card →
          (∀ i ∈ A, ∃ row, rows i = some row ∧
            answer cs (List.ofFn rs) row = mle (cosetPoint n rate i) g) →
          ∃ (f : Tab) (S : Finset ℕ), S ⊆ Finset.range (2 ^ (n + rate)) ∧
            5 * 2 ^ (n + rate) < 8 * S.card ∧
            (∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
              weightedRow cs row c =
                mle (cosetPoint n rate i) (fun t => f (2 ^ k * t + c))) ∧
            ∀ j < 2 ^ n, g j =
              ((List.ofFn rs).foldl (fun h r => Aurora.Exec.Scaled.bind r h) f) j := by
  let vrows : ℕ → Option Payload := fun i =>
    (rows i).map fun row => [List.ofFn fun c : Fin (2 ^ k) => weightedRow cs row c.val]
  obtain ⟨Ex, hEx, hMain⟩ := exec_fold_mutual_correlated_agreement n rate k hrate cap vrows
  refine ⟨Ex, hEx, fun rs hrs g A hAsub hAcard hA => ?_⟩
  have hAv : ∀ i ∈ A, ∃ vrow, vrows i = some vrow ∧
      answer [gf192One] (List.ofFn rs) vrow = mle (cosetPoint n rate i) g := by
    intro i hi
    obtain ⟨row, hrow, hans⟩ := hA i hi
    refine ⟨[List.ofFn fun c : Fin (2 ^ k) => weightedRow cs row c.val], by simp [vrows, hrow], ?_⟩
    rw [answer_one, ← hans, answer_eq_mle_weightedRow]
    apply Aurora.Exec.Scaled.mle_congr
    intro c hc
    have hc' : c < 2 ^ k := by simpa using hc
    exact atRow_ofFn _ c hc'
  obtain ⟨f, S, hS, hScard, hSrows, hg⟩ := hMain rs hrs g A hAsub hAcard hAv
  refine ⟨f, S, hS, hScard, ?_, hg⟩
  intro i hi
  obtain ⟨vrow, hvrow, hvcol⟩ := hSrows i hi
  obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp hvrow
  refine ⟨row, hrow, fun c hc => ?_⟩
  simpa [atRow_ofFn _ c hc] using hvcol c hc

/-- Virtual single-table payload of width `2^(k+1)` whose leading `mix γ` step
realizes the `[1, γ]` linear combination of the first two column lists of `row`. -/
@[expose] def twoTableVirtualRow (k : ℕ) (row : Payload) : Payload :=
  [List.ofFn fun m : Fin (2 ^ (k + 1)) =>
    if m.val % 2 = 0 then
      atRow (row.headD []) (m.val / 2)
    else
      atRow (row.headD []) (m.val / 2) + atRow (row.tail.headD []) (m.val / 2)]

theorem answer_twoTableVirtualRow (k : ℕ) (γ : W) (rs : List W) (hk : rs.length = k)
    (row : Payload) :
    answer [gf192One] (γ :: rs) (twoTableVirtualRow k row) =
      answer [gf192One, γ] rs row := by
  rw [answer_one, answer_two, mle]
  let v := atRow ((twoTableVirtualRow k row).headD [])
  have hEven : mle rs (fun c => v (2 * c)) = mle rs (atRow (row.headD [])) := by
    apply Aurora.Exec.Scaled.mle_congr
    intro c hc
    have hc' : c < 2 ^ k := by simpa [hk] using hc
    have h2c : 2 * c < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hmod : (2 * c) % 2 = 0 := by omega
    have hdiv : (2 * c) / 2 = c := by omega
    dsimp only [v, twoTableVirtualRow, List.headD_cons]
    rw [atRow_ofFn _ (2 * c) h2c]
    simp [hmod, hdiv]
  have hOdd : mle rs (fun c => v (2 * c + 1)) =
      mle rs (atRow (row.headD [])) + mle rs (atRow (row.tail.headD [])) := by
    change mle rs (fun c => v (2 * c + 1)) =
      gf192AddExec (mle rs (atRow (row.headD []))) (mle rs (atRow (row.tail.headD [])))
    rw [← Aurora.Exec.Scaled.mle_add]
    apply Aurora.Exec.Scaled.mle_congr
    intro c hc
    have hc' : c < 2 ^ k := by simpa [hk] using hc
    have h2c1 : 2 * c + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hdiv : (2 * c + 1) / 2 = c := by omega
    dsimp only [v, twoTableVirtualRow, List.headD_cons]
    rw [atRow_ofFn _ (2 * c + 1) h2c1]
    simp [hdiv]
    rfl
  change mix γ (mle rs (fun c => v (2 * c))) (mle rs (fun c => v (2 * c + 1))) = _
  rw [hEven, hOdd, mix_def, ← add_assoc (mle rs (atRow (row.headD []))),
    add_self_W (mle rs (atRow (row.headD []))), zero_add]

/-- **Stage-0 2-table `[1, γ]` mutual correlated agreement.**
For any 2-table old word `rows`, there is a pre-`γ` exceptional set `Exγ`
(depending only on `rows`, of size at most `2^k · foldPairExBound n rate`) and
for each `γ` an adaptive per-round family `ExRs γ` (of size at most
`2^(k - 1 - t) · foldPairExBound n rate` at round `t < k`) such that whenever
`γ ∉ Exγ` and `rs` avoids `ExRs γ`, agreement above `5/8` between
`answer [1, γ] (List.ofFn rs)` and the codeword of `g` extracts **both**
interleaved tables `f₀` and `f₁` on a **single shared** agreement set `S`
(`5 · 2^(n+rate) < 8 · |S|`), with `g` equal to the `rs`-fold of
`weighted [1, γ] [f₀, f₁]`. -/
theorem exec_two_table_fold_mutual_correlated_agreement (n rate k : ℕ) (hrate : 2 ≤ rate)
    (cap : n + rate + 1 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n rate ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) ∧
      ∀ (γ : W) (rs : Fin k → W),
        γ ∉ Exγ →
        (∀ t : Fin k, rs t ∉ ExRs γ t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        ∀ (g : Tab) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (n + rate)) →
          5 * 2 ^ (n + rate) < 8 * A.card →
          (∀ i ∈ A, ∃ row, rows i = some row ∧
            answer [gf192One, γ] (List.ofFn rs) row = mle (cosetPoint n rate i) g) →
          ∃ (f₀ f₁ : Tab) (S : Finset ℕ), S ⊆ Finset.range (2 ^ (n + rate)) ∧
            5 * 2 ^ (n + rate) < 8 * S.card ∧
            (∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
              atRow (row.headD []) c =
                mle (cosetPoint n rate i) (fun t => f₀ (2 ^ k * t + c)) ∧
              atRow (row.tail.headD []) c =
                mle (cosetPoint n rate i) (fun t => f₁ (2 ^ k * t + c))) ∧
            ∀ j < 2 ^ n, g j =
              ((List.ofFn rs).foldl (fun h r => Aurora.Exec.Scaled.bind r h)
                (Aurora.Exec.Scaled.weighted [gf192One, γ] [f₀, f₁])) j := by
  let vrows : ℕ → Option Payload := fun i => (rows i).map (twoTableVirtualRow k)
  obtain ⟨Ex, hEx, hMain⟩ := exec_fold_mutual_correlated_agreement n rate (k + 1) hrate cap vrows
  let Exγ : Finset W := Ex 0 Fin.elim0
  let ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W :=
    fun γ t pref => Ex t.succ (Fin.cons γ pref)
  refine ⟨Exγ, ExRs, ?_, ?_, ?_⟩
  · have hc := hEx 0 Fin.elim0
    have hsub : k + 1 - 1 - (0 : Fin (k + 1)).val = k := by simp
    rwa [hsub] at hc
  · intro γ t pref
    have hcard := hEx t.succ (Fin.cons γ pref)
    have hsub : k + 1 - 1 - t.succ.val = k - 1 - t.val := by
      simp only [Fin.val_succ]; omega
    rwa [hsub] at hcard
  · intro γ rs hγ hrs g A hAsub hAcard hA
    let rs' : Fin (k + 1) → W := Fin.cons γ rs
    have hrs'List : List.ofFn rs' = γ :: List.ofFn rs := by
      rw [List.ofFn_succ]
      simp [rs']
    have hrs' : ∀ t' : Fin (k + 1),
        rs' t' ∉ Ex t' (fun s => rs' ⟨s.val, lt_trans s.isLt t'.isLt⟩) := by
      intro t'
      refine Fin.cases ?_ ?_ t'
      · have hpref : (fun s : Fin (0 : Fin (k + 1)).val =>
            rs' ⟨s.val, lt_trans s.isLt (0 : Fin (k + 1)).isLt⟩) = Fin.elim0 :=
          funext fun s => Fin.elim0 s
        rw [hpref]
        exact hγ
      · intro t
        have hpref : (fun s : Fin t.succ.val => rs' ⟨s.val, lt_trans s.isLt t.succ.isLt⟩) =
            Fin.cons γ (fun s : Fin t.val => rs ⟨s.val, lt_trans s.isLt t.isLt⟩) := by
          funext s
          refine Fin.cases rfl (fun _ => rfl) s
        rw [hpref]
        exact hrs t
    have hAv : ∀ i ∈ A, ∃ vrow, vrows i = some vrow ∧
        answer [gf192One] (List.ofFn rs') vrow = mle (cosetPoint n rate i) g := by
      intro i hi
      obtain ⟨row, hrow, hans⟩ := hA i hi
      refine ⟨twoTableVirtualRow k row, by simp [vrows, hrow], ?_⟩
      rw [hrs'List, answer_twoTableVirtualRow k γ (List.ofFn rs) (List.length_ofFn), hans]
    obtain ⟨f, S, hS, hScard, hSrows, hg⟩ := hMain rs' hrs' g A hAsub hAcard hAv
    let f₀ : Tab := fun idx => f (2 * idx)
    let f₁ : Tab := fun idx => f (2 * idx) + f (2 * idx + 1)
    refine ⟨f₀, f₁, S, hS, hScard, ?_, ?_⟩
    · intro i hi
      obtain ⟨vrow, hvrow, hvcol⟩ := hSrows i hi
      obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp hvrow
      refine ⟨row, hrow, fun c hc => ?_⟩
      have h2c : 2 * c < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have h2c1 : 2 * c + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hmod0 : (2 * c) % 2 = 0 := by omega
      have hmod1 : ¬ (2 * c + 1) % 2 = 0 := by omega
      have hdiv0 : (2 * c) / 2 = c := by omega
      have hdiv1 : (2 * c + 1) / 2 = c := by omega
      have hev := hvcol (2 * c) h2c
      have hod := hvcol (2 * c + 1) h2c1
      dsimp only [twoTableVirtualRow, List.headD_cons] at hev hod
      rw [atRow_ofFn _ (2 * c) h2c] at hev
      rw [atRow_ofFn _ (2 * c + 1) h2c1] at hod
      simp only [hmod0, ↓reduceIte, hdiv0] at hev
      simp only [hmod1, ↓reduceIte, hdiv1] at hod
      have hf0Eq : (fun t => f (2 ^ (k + 1) * t + 2 * c)) = fun t => f₀ (2 ^ k * t + c) := by
        funext t
        dsimp only [f₀]
        congr 1
        rw [pow_succ]
        ring
      have hf1Eq : (fun t => f₁ (2 ^ k * t + c)) =
          fun t => gf192AddExec (f (2 ^ (k + 1) * t + 2 * c))
            (f (2 ^ (k + 1) * t + (2 * c + 1))) := by
        funext t
        change f (2 * (2 ^ k * t + c)) + f (2 * (2 ^ k * t + c) + 1) =
          f (2 ^ (k + 1) * t + 2 * c) + f (2 ^ (k + 1) * t + (2 * c + 1))
        have e1 : 2 * (2 ^ k * t + c) = 2 ^ (k + 1) * t + 2 * c := by rw [pow_succ]; ring
        rw [e1, Nat.add_assoc]
      rw [hf0Eq] at hev
      refine ⟨hev, ?_⟩
      rw [hf1Eq, Aurora.Exec.Scaled.mle_add, hf0Eq]
      change atRow (row.tail.headD []) c =
        mle (cosetPoint n rate i) (fun t => f₀ (2 ^ k * t + c)) +
          mle (cosetPoint n rate i) (fun t => f (2 ^ (k + 1) * t + (2 * c + 1)))
      rw [← hev, ← hod, ← add_assoc, add_self_W, zero_add]
    · intro j hj
      have hgj := hg j hj
      rw [hrs'List, List.foldl_cons] at hgj
      have hbind : Aurora.Exec.Scaled.bind γ f =
          Aurora.Exec.Scaled.weighted [gf192One, γ] [f₀, f₁] := by
        funext idx
        change mix γ (f (2 * idx)) (f (2 * idx + 1)) =
          (1 : W) * f₀ idx + (γ * f₁ idx + 0)
        rw [mix_def, one_mul, add_zero]
      rwa [hbind] at hgj

end AuroraSoundness.ExecWhir

end
end
