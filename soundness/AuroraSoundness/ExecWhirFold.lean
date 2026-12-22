module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ExecWhirCode
public import AuroraSoundness.MutualCorrelatedAgreement

/-!
# Mutual correlated agreement for the executable WHIR fold

One WHIR stage reads a row of `2^k` interleaved symbols at a queried position
and reduces it with the `k` sumcheck challenges: `answer [1] rs row` is the
multilinear extension `mle rs` of the row. `MutualCorrelatedAgreement` proves
unique-decoding mutual correlated agreement for the binary fold tree
`foldWordTree`, which combines `f₀ + γ f₁`. The executable combiner is
`f₀ + γ (f₀ + f₁)`. The two differ by the Boolean-table to monomial change of
basis `mobN`, an involution in characteristic two.

`exec_fold_mutual_correlated_agreement` instantiates
`reedSolomon_multiword_fold_udr_mca` at the code proved Reed–Solomon in
`ExecWhirCode`, on the positions where the old word is present. It quantifies
over every old word. No prover, transcript or decoder appears in it.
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
          rw [hrowS i hi c hc']
          simp [atRow, slices, hc']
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

end AuroraSoundness.ExecWhir

end
end
