module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ExecWhirFold
public import AuroraSoundness.LatticeAndProbGhost
public import Aurora.Exec.WhirStages384
public import Aurora.Exec.CircuitProximity
public import Aurora.Exec.CircuitSecurity

/-!
# What the Mathlib stratum proves about the executable WHIR stage

`Aurora.Exec.CircuitProximity` charges an accepted first stage to

* `hits`: the queried positions all agree although overall agreement is at
  most `5/8` (bounded there by `queryError`), and
* `residual = unmatched ∨ retained ∨ ¬small`, which it measures and does not
  bound.

This module covers the `¬small` disjunct for every old word by three
alternatives: the companion-mask coin `γ` lies in a counted set, the Stage-0
fold challenges lie in counted sets, or the old word is within the
unique-decoding radius of an interleaved codeword whose fold is the candidate.
On admitted statements it turns the first alternative into a mass over the
verifier's coins.

* `foldAgreement_udr_mca`, `foldAgreement_two_udr_mca`: outside counted
  exceptional sets of fold challenges, agreement above `5/8` between the folded
  old word and the codeword of any table `g` forces the old word itself to be
  within the unique-decoding radius of an interleaved codeword (`DecodesToFold`
  on 1-table `[1]` stages, and `DecodesToFoldTwo` extracting both tables
  `(f₀, f₁)` on a single shared agreement set on the 2-table `[1, γ]` Stage 0).
* `fold_bad_challenge_set`, `two_table_fold_bad_challenge_set`: counted sets of
  bad fold challenges per old word (`≤ (2^k - 1) · foldPairExBound n rate · |F|^(k-1)`
  for 1-table stages, and pre-`γ` `Badγ` of size `≤ 2^k · foldPairExBound n rate`
  paired with `BadPair` of size `≤ (2^(k+1) - 1) · foldPairExBound n rate · |F|^k`
  for Stage-0 2-table folding; below `2^-166` when at most ten variables remain
  after the fold, and below `2^-162` for the fixed-buffer profile,
  whose tables have up to sixteen variables).
* `decodes_unique`, `decodesToFold_unique`, `decodes_two_unique`,
  `decodesToFoldTwo_unique`: the decoded table(s), and so their fold, are
  uniquely determined by the old word.
* `not_small_cover`, `residual_cover`: cover `observeWith [1]` on 1-table
  folded stages (`> 0`).
* `not_small_cover_two`, `residual_cover_two`, `first_not_small_cover`,
  `first_residual_cover`: cover `observeWith [1, γ]` and wire directly to the
  Stage-0 observation `CircuitProximity.first`.
* `admitted_first_stage_geometry`, `gamma_event_interactiveMass_le`,
  `admitted_residualMass_gamma_split`: every admitted statement folds four
  variables and leaves at most eighteen. The coin `γ` is uniform in
  `interactiveMass`. The `γ` alternative has mass at most `2^-163` for up to
  twelve remaining variables and at most `2^-151` through eighteen.

What is not bounded here. `unmatched` (an opened row differs from the logged
row) is a hash-binding event. `retained` (a constraint handed to the next
stage is false on the candidate) needs the recursion over later stages; the
reference game of `CircuitProximity` observes only the first. `bias` compares
Fiat–Shamir query positions with independent draws. The count of exceptional
fold challenges is a count over field elements: the reference game derives
those challenges from the transcript hash, so turning the count into a
probability is the Fiat–Shamir transfer, which is outside this module.
The last alternative of every cover, `DecodesToFold` or `DecodesToFoldTwo`, is
not an error event. To charge it one needs that the extractor of
`CircuitExtraction` returns the decoded tables whenever they exist (it is
proved to do so only when one aligned block of rows is free of errors, and its
locator fallback has no completeness theorem), and then a bound on the Stage-0
sumcheck at transcript-derived challenges. Neither is proved.
-/

public section
noncomputable section

namespace AuroraSoundness.ExecWhir

open Polynomial
open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab mle atRow answer Payload)
open Aurora.Exec.Scaled384 (cosetPoint foldAgreement nextTable Stage scNext queryError)
open Aurora.Exec.Circuit384 (StageDecoder384)
open Aurora.Exec.Circuit384.Proximity (observeWith small first)
open Aurora.Proof.Soundcalc (ExactRat)

/-- The old word `rows` agrees, on more than `5/8` of the `2^(n+rate)`
positions, with the rows of the interleaved codeword of one table `f`, and `g`
is the fold of `f` by the challenges `rs` on the `2^n` entries a codeword
depends on. Positions with no row never count. -/
@[expose] def DecodesToFold (n rate k : ℕ) (rows : ℕ → Option Payload) (rs : List W)
    (g : Tab) : Prop :=
  ∃ (f : Tab) (S : Finset ℕ), S ⊆ Finset.range (2 ^ (n + rate)) ∧
    5 * 2 ^ (n + rate) < 8 * S.card ∧
    (∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c = mle (cosetPoint n rate i) (fun t => f (2 ^ k * t + c))) ∧
    ∀ j < 2 ^ n, g j = (rs.foldl (fun h r => Aurora.Exec.Scaled.bind r h) f) j

/-- **The universal bound on high fold agreement.** For every old word, every
stage geometry of rate at most `1/4` and every number `k` of fold variables
there are exceptional challenge sets of the stated sizes such that, for every
challenge vector avoiding them and every candidate table `g`: if the
executable agreement test `foldAgreement` succeeds on more than `5/8` of the
domain, then the old word decodes to a table whose fold is `g`. -/
theorem foldAgreement_udr_mca (n rate k : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) ∧
      ∀ rs : Fin k → W,
        (∀ t : Fin k, rs t ∉ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        ∀ g : Tab,
          5 * 2 ^ (n + rate) < 8 * ((List.range (2 ^ (n + rate))).filter
            (foldAgreement n rate [gf192One] (List.ofFn rs) rows g)).length →
          DecodesToFold n rate k rows (List.ofFn rs) g := by
  obtain ⟨Ex, hEx, hMain⟩ := exec_fold_mutual_correlated_agreement n rate k hrate cap rows
  refine ⟨Ex, hEx, fun rs hrs g hcount => ?_⟩
  have hnd : ((List.range (2 ^ (n + rate))).filter
      (foldAgreement n rate [gf192One] (List.ofFn rs) rows g)).Nodup :=
    List.Nodup.filter _ (List.nodup_range (n := 2 ^ (n + rate)))
  refine hMain rs hrs g ((List.range (2 ^ (n + rate))).filter
    (foldAgreement n rate [gf192One] (List.ofFn rs) rows g)).toFinset ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr
      (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1)
  · rw [List.toFinset_card_of_nodup hnd]
    exact hcount
  · intro i hi
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    unfold foldAgreement at h
    cases hr : rows i with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some row => rw [hr] at h; exact ⟨row, rfl, of_decide_eq_true h⟩

/-- The premise of `foldAgreement_udr_mca` is met by the honest oracle at
every position, for every challenge list of the stage's length. -/
theorem honest_foldAgreement (k n rate : ℕ) (f : Tab) (rs : List W) (hk : rs.length = k)
    (i : ℕ) (hi : i < 2 ^ (n + rate)) :
    foldAgreement n rate [gf192One] rs
      (fun j => some ((Aurora.Exec.Scaled384.oracle k n rate [f]).row j))
      (rs.foldl (fun g x => Aurora.Exec.Scaled.bind x g) f) i = true := by
  have h := Aurora.Exec.Scaled384.answer_eq k n rate [gf192One] rs [f] hk i hi
  rw [Aurora.Exec.Scaled.weighted_one] at h
  simp only [foldAgreement]
  exact decide_eq_true h

/-! ## The decoding is unique -/

/-- Iterated `bind` at one output index is the multilinear extension of the
block of `2^rs.length` inputs it reads. -/
theorem foldl_bind_apply (rs : List W) : ∀ (f : Tab) (j : ℕ),
    (rs.foldl (fun h r => Aurora.Exec.Scaled.bind r h) f) j =
      mle rs (fun c => f (2 ^ rs.length * j + c)) := by
  induction rs with
  | nil => intro f j; simp [mle]
  | cons x xs ih =>
    intro f j
    have e : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := by
      rw [List.length_cons, pow_succ, mul_comm]
    rw [List.foldl_cons, ih, ← Aurora.Exec.Scaled.mle_bind]
    congr 1
    funext c
    show Aurora.Exec.Scaled.mix x (f (2 * (2 ^ xs.length * j + c)))
        (f (2 * (2 ^ xs.length * j + c) + 1)) =
      Aurora.Exec.Scaled.mix x (f (2 ^ (x :: xs).length * j + 2 * c))
        (f (2 ^ (x :: xs).length * j + (2 * c + 1)))
    rw [e]
    have e1 : 2 * (2 ^ xs.length * j + c) = 2 * 2 ^ xs.length * j + 2 * c := by ring
    rw [e1, Nat.add_assoc]

/-- **Unique decoding of the old word.** Two tables whose codeword rows both
equal the old word on more than `5/8` of the positions coincide on every
entry the code reads. -/
theorem decodes_unique (n rate k : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) (f f' : Tab) (S S' : Finset ℕ)
    (hS : S ⊆ Finset.range (2 ^ (n + rate))) (hS' : S' ⊆ Finset.range (2 ^ (n + rate)))
    (hc : 5 * 2 ^ (n + rate) < 8 * S.card) (hc' : 5 * 2 ^ (n + rate) < 8 * S'.card)
    (h : ∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c = mle (cosetPoint n rate i) (fun t => f (2 ^ k * t + c)))
    (h' : ∀ i ∈ S', ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c = mle (cosetPoint n rate i) (fun t => f' (2 ^ k * t + c))) :
    ∀ c < 2 ^ k, ∀ t < 2 ^ n, f (2 ^ k * t + c) = f' (2 ^ k * t + c) := by
  intro c hc2 t ht
  have hk4 : 4 * 2 ^ n ≤ 2 ^ (n + rate) := by
    have h4 : 2 ^ 2 ≤ 2 ^ rate := Nat.pow_le_pow_right (by decide) hrate
    have hm := Nat.mul_le_mul_left (2 ^ n) h4
    rw [pow_add]
    omega
  have hbound : 2 ^ (n + rate) + 2 ^ (n + rate) ≤ 2 ^ 64 := by
    have h1 : 2 ^ (n + rate + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) cap
    rw [pow_succ] at h1
    omega
  have heq : codePoly n (fun t => f (2 ^ k * t + c)) =
      codePoly n (fun t => f' (2 ^ k * t + c)) := by
    by_contra hne
    have hD : codePoly n (fun t => f (2 ^ k * t + c)) -
        codePoly n (fun t => f' (2 ^ k * t + c)) ≠ 0 := sub_ne_zero.mpr hne
    have hinj : Set.InjOn (fun i => rsPoint (i + 2 ^ (n + rate))) (↑(S ∩ S') : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp (hS (Finset.mem_inter.mp (Finset.mem_coe.mp ha)).1)
      have hb' := Finset.mem_range.mp (hS (Finset.mem_inter.mp (Finset.mem_coe.mp hb)).1)
      have hab' := rsPoint_injective _ _ (by omega) (by omega) hab
      omega
    have hroot : ((S ∩ S').image (fun i => rsPoint (i + 2 ^ (n + rate)))).val ⊆
        (codePoly n (fun t => f (2 ^ k * t + c)) -
          codePoly n (fun t => f' (2 ^ k * t + c))).roots := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
      obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
      obtain ⟨row, hrow, hr⟩ := h i hi1
      obtain ⟨row', hrow', hr'⟩ := h' i hi2
      have hrr : row = row' := Option.some.inj (hrow.symm.trans hrow')
      have hiN := Finset.mem_range.mp (hS hi1)
      rw [Polynomial.mem_roots hD, Polynomial.IsRoot.def, eval_sub,
        codePoly_eval_coset n rate i (fun t => f (2 ^ k * t + c)) cap hiN,
        codePoly_eval_coset n rate i (fun t => f' (2 ^ k * t + c)) cap hiN,
        ← hr c hc2, ← hr' c hc2, hrr, sub_self]
    have h1 := Polynomial.card_le_degree_of_subset_roots hroot
    rw [Finset.card_image_of_injOn hinj] at h1
    have h2 := natDegree_sub_le (codePoly n (fun t => f (2 ^ k * t + c)))
      (codePoly n (fun t => f' (2 ^ k * t + c)))
    have h3 := codePoly_natDegree_lt n (fun t => f (2 ^ k * t + c))
    have h4 := codePoly_natDegree_lt n (fun t => f' (2 ^ k * t + c))
    have h5 := Finset.card_union_add_card_inter S S'
    have h6 : (S ∪ S').card ≤ 2 ^ (n + rate) := by
      have h7 := Finset.card_le_card (Finset.union_subset hS hS')
      rwa [Finset.card_range] at h7
    omega
  exact codePoly_injective n (by omega) _ _ heq t ht

/-- The table in `DecodesToFold` is determined by the old word, so its fold is
too: two candidates that both satisfy it coincide on every entry a codeword
depends on. -/
theorem decodesToFold_unique (n rate : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) (rs : List W) (g g' : Tab)
    (h : DecodesToFold n rate rs.length rows rs g)
    (h' : DecodesToFold n rate rs.length rows rs g') :
    ∀ j < 2 ^ n, g j = g' j := by
  obtain ⟨f, S, hS, hc, hrow, hg⟩ := h
  obtain ⟨f', S', hS', hc', hrow', hg'⟩ := h'
  intro j hj
  rw [hg j hj, hg' j hj, foldl_bind_apply, foldl_bind_apply]
  apply Aurora.Exec.Scaled.mle_congr
  intro c hc2
  exact decodes_unique n rate rs.length hrate cap rows f f' S S' hS hS' hc hc' hrow hrow'
    c hc2 j hj

/-! ## Counting the exceptional challenge vectors -/

theorem geom_reverse_sum (k : ℕ) : (∑ t ∈ Finset.range k, 2 ^ (k - 1 - t)) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ t ∈ Finset.range k, 2 ^ (k + 1 - 1 - (t + 1)) = 2 ^ (k - 1 - t) := by
      intro t _
      congr 1
      omega
    have h0 : 2 ^ (k + 1 - 1 - 0) = 2 ^ k := by simp
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e, h0, pow_succ]
    omega

/-- A union bound over layers. Each layer's set may depend on the earlier
challenges, so a vector is charged through its other `k - 1` coordinates. -/
theorem exceptional_vectors_card {k : ℕ} (Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W)
    (b : ℕ → ℕ) (hEx : ∀ (t : Fin k) (pref : Fin t.val → W), (Ex t pref).card ≤ b t.val) :
    (Finset.univ.filter (fun rs : Fin k → W =>
      ∃ t : Fin k, rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card ≤
      (∑ t ∈ Finset.range k, b t) * Fintype.card W ^ (k - 1) := by
  have hone : ∀ t : Fin k, (Finset.univ.filter (fun rs : Fin k → W =>
      rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card ≤
      b t.val * Fintype.card W ^ (k - 1) := by
    intro t
    let e := Equiv.funSplitAt t W
    let pre : ({j : Fin k // j ≠ t} → W) → (Fin t.val → W) := fun y s =>
      y ⟨⟨s.val, lt_trans s.isLt t.isLt⟩,
        fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt s.isLt)⟩
    have hsub : (Finset.univ.filter (fun rs : Fin k → W =>
        rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))) ⊆
        (Finset.univ : Finset ({j : Fin k // j ≠ t} → W)).biUnion
          (fun y => (Ex t (pre y)).image (fun x => e.symm (x, y))) := by
      intro rs hrs
      have hmem := (Finset.mem_filter.mp hrs).2
      refine Finset.mem_biUnion.mpr ⟨(e rs).2, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨rs t, hmem, ?_⟩⟩
      exact e.symm_apply_apply rs
    have hc : Fintype.card {j : Fin k // j ≠ t} = k - 1 := by
      have h := Fintype.card_subtype_compl (fun j : Fin k => j = t)
      simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h
      exact h
    calc (Finset.univ.filter (fun rs : Fin k → W =>
          rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card
        ≤ ((Finset.univ : Finset ({j : Fin k // j ≠ t} → W)).biUnion
          (fun y => (Ex t (pre y)).image (fun x => e.symm (x, y)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y : ({j : Fin k // j ≠ t} → W),
          ((Ex t (pre y)).image (fun x => e.symm (x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ _y : ({j : Fin k // j ≠ t} → W), b t.val :=
          Finset.sum_le_sum (fun y _ => Finset.card_image_le.trans (hEx t (pre y)))
      _ = b t.val * Fintype.card W ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hc, smul_eq_mul, mul_comm]
  have hsubAll : (Finset.univ.filter (fun rs : Fin k → W =>
      ∃ t : Fin k, rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun t => Finset.univ.filter (fun rs : Fin k → W =>
        rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))) := by
    intro rs hrs
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hrs).2
    exact Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  calc (Finset.univ.filter (fun rs : Fin k → W =>
        ∃ t : Fin k, rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card
      ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun t => Finset.univ.filter
          (fun rs : Fin k → W =>
            rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)))).card :=
        Finset.card_le_card hsubAll
    _ ≤ ∑ t : Fin k, (Finset.univ.filter (fun rs : Fin k → W =>
          rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ t : Fin k, b t.val * Fintype.card W ^ (k - 1) :=
        Finset.sum_le_sum (fun t _ => hone t)
    _ = (∑ t ∈ Finset.range k, b t) * Fintype.card W ^ (k - 1) := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun t => b t) k]

/-- With the layer sizes of `foldAgreement_udr_mca`, at most
`(2^k - 1) · foldPairExBound n rate · (2^192)^(k-1)` of the `(2^192)^k`
challenge vectors meet an exceptional set. -/
theorem exceptional_fold_vectors_card (n rate k : ℕ)
    (Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W)
    (hEx : ∀ (t : Fin k) (pref : Fin t.val → W),
      (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) :
    (Finset.univ.filter (fun rs : Fin k → W =>
      ∃ t : Fin k, rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩))).card ≤
      (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ (k - 1) := by
  have h := exceptional_vectors_card Ex (fun t => 2 ^ (k - 1 - t) * foldPairExBound n rate) hEx
  have hs := geom_reverse_sum k
  rw [← Finset.sum_mul, card_gf192Word] at h
  have e : (∑ t ∈ Finset.range k, 2 ^ (k - 1 - t)) = 2 ^ k - 1 := by omega
  rwa [e] at h

/-- A first stage that folds four variables of a table of at most fourteen,
at rate `1/4`. Fewer than `2^25 · (2^192)^3` of the `(2^192)^4` challenge
vectors are exceptional: a fraction below `2^-167`. Admitted statements have
tables of up to sixteen variables; `admitted_fold_exception_numerator` is the
bound that covers all of them. -/
theorem shipped_fold_exception_numerator : ∀ n ≤ 10, 15 * foldPairExBound n 2 ≤ 2 ^ 25 := by
  decide

/-- Both counted charges of the shipped first stage: the stratified-query term
of `CircuitProximity` and the exceptional fold challenges of this module. The
two are counts over different coins and are stated side by side, not as one
probability. -/
theorem shipped_first_stage_charges (n : ℕ) (hn : n ≤ 10) :
    (queryError 8 (ExactRat.mkPos 5 8)).le (ExactRat.mkPos 1 (2 ^ 173)) ∧
    15 * foldPairExBound n 2 * 2 ^ 167 ≤ 2 ^ 192 := by
  refine ⟨Aurora.Exec.Circuit384.shippedProfile_charges.1, ?_⟩
  have h := Nat.mul_le_mul_right (2 ^ 167) (shipped_fold_exception_numerator n hn)
  rwa [← pow_add] at h

/-- **One set of bad fold challenges per old word.** For every old word there
is a set `Bad` of at most `(2^k - 1) · foldPairExBound n rate · (2^192)^(k-1)`
challenge vectors, out of `(2^192)^k`, such that for every other vector and
every candidate `g`, agreement above `5/8` implies that the old word decodes to
a table whose fold is `g`. -/
theorem fold_bad_challenge_set (n rate k : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) :
    ∃ Bad : Finset (Fin k → W),
      Bad.card ≤ (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ (k - 1) ∧
      ∀ rs : Fin k → W, rs ∉ Bad → ∀ g : Tab,
        5 * 2 ^ (n + rate) < 8 * ((List.range (2 ^ (n + rate))).filter
          (foldAgreement n rate [gf192One] (List.ofFn rs) rows g)).length →
        DecodesToFold n rate k rows (List.ofFn rs) g := by
  obtain ⟨Ex, hEx, hMain⟩ := foldAgreement_udr_mca n rate k hrate cap rows
  refine ⟨Finset.univ.filter (fun rs : Fin k → W =>
    ∃ t : Fin k, rs t ∈ Ex t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)),
    exceptional_fold_vectors_card n rate k Ex hEx, ?_⟩
  intro rs hrs g hcount
  refine hMain rs (fun t ht => hrs ?_) g hcount
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht⟩

/-- A first stage with `k = 4` fold variables, rate `1/4` and at most ten
remaining variables: the bad challenge vectors are a fraction below `2^-167`
of all vectors. The bound on ten is a hypothesis here, not a consequence of
the statement being admitted or of its query profile. -/
theorem shipped_fold_bad_challenge_set (n : ℕ) (hn : n ≤ 10) (rows : ℕ → Option Payload) :
    ∃ Bad : Finset (Fin 4 → W),
      Bad.card * 2 ^ 167 ≤ (2 ^ 192) ^ 4 ∧
      ∀ rs : Fin 4 → W, rs ∉ Bad → ∀ g : Tab,
        5 * 2 ^ (n + 2) < 8 * ((List.range (2 ^ (n + 2))).filter
          (foldAgreement n 2 [gf192One] (List.ofFn rs) rows g)).length →
        DecodesToFold n 2 4 rows (List.ofFn rs) g := by
  obtain ⟨Bad, hcard, hMain⟩ := fold_bad_challenge_set n 2 4 (by decide) (by omega) rows
  refine ⟨Bad, ?_, hMain⟩
  have h1 : Bad.card ≤ 15 * foldPairExBound n 2 * (2 ^ 192) ^ 3 := hcard
  have h2 := shipped_fold_exception_numerator n hn
  calc Bad.card * 2 ^ 167 ≤ 15 * foldPairExBound n 2 * (2 ^ 192) ^ 3 * 2 ^ 167 :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 ^ 25 * (2 ^ 192) ^ 3 * 2 ^ 167 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    _ = (2 ^ 192) ^ 4 := by norm_num

/-- Over the fixed-buffer profile (`depth ≤ 16`, so `remain depth ≤ 12`),
fewer than `2^29 · (2^192)^3` of the `(2^192)^4` first-stage challenge vectors
are exceptional: a fraction below `2^-163`. -/
theorem admitted_fold_exception_numerator : ∀ n ≤ 12, 15 * foldPairExBound n 2 ≤ 2 ^ 29 := by
  decide

theorem admitted_first_stage_charges (n : ℕ) (hn : n ≤ 12) :
    (queryError 8 (ExactRat.mkPos 5 8)).le (ExactRat.mkPos 1 (2 ^ 173)) ∧
    15 * foldPairExBound n 2 * 2 ^ 163 ≤ 2 ^ 192 := by
  refine ⟨Aurora.Exec.Circuit384.shippedProfile_charges.1, ?_⟩
  have h := Nat.mul_le_mul_right (2 ^ 163) (admitted_fold_exception_numerator n hn)
  rwa [← pow_add] at h

theorem admitted_fold_bad_challenge_set (n : ℕ) (hn : n ≤ 12) (rows : ℕ → Option Payload) :
    ∃ Bad : Finset (Fin 4 → W),
      Bad.card * 2 ^ 163 ≤ (2 ^ 192) ^ 4 ∧
      ∀ rs : Fin 4 → W, rs ∉ Bad → ∀ g : Tab,
        5 * 2 ^ (n + 2) < 8 * ((List.range (2 ^ (n + 2))).filter
          (foldAgreement n 2 [gf192One] (List.ofFn rs) rows g)).length →
        DecodesToFold n 2 4 rows (List.ofFn rs) g := by
  obtain ⟨Bad, hcard, hMain⟩ := fold_bad_challenge_set n 2 4 (by decide) (by omega) rows
  refine ⟨Bad, ?_, hMain⟩
  have h1 : Bad.card ≤ 15 * foldPairExBound n 2 * (2 ^ 192) ^ 3 := hcard
  have h2 := admitted_fold_exception_numerator n hn
  calc Bad.card * 2 ^ 163 ≤ 15 * foldPairExBound n 2 * (2 ^ 192) ^ 3 * 2 ^ 163 :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 ^ 29 * (2 ^ 192) ^ 3 * 2 ^ 163 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    _ = (2 ^ 192) ^ 4 := by norm_num

/-! ## The `¬small` disjunct of the recorded observation -/

/-- The challenge list meets one of the layer sets. -/
@[expose] def HitsException {k : ℕ} (Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W)
    (rs : List W) : Prop :=
  ∃ t : Fin k, rs.getD t.val 0 ∈ Ex t (fun s => rs.getD s.val 0)

/-- **High agreement on a 1-table folded stage (`observeWith [1]`) is explained
or exceptional.** For any decoder, seed and stage message on a 1-table stage: if
the folded old word agrees with the decoder's candidate on more than `5/8` of
the domain (`small = false`), then either the stage's fold challenges meet a
counted exceptional set, or the old word decodes to a table whose fold is the
candidate. -/
theorem not_small_cover (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        small n (observeWith [gf192One] n kq rows candidate seed u) = false →
        HitsException Ex ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample) ∨
        DecodesToFold n 2 k rows
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample)
          (nextTable n u.ood (candidate seed u.messages u.root u.ood)) := by
  obtain ⟨Ex, hEx, hMain⟩ := foldAgreement_udr_mca n 2 k (by decide) (by omega) rows
  refine ⟨Ex, hEx, ?_⟩
  intro kq candidate seed u hlen hsmall
  generalize hrs : (u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample = rs
  have hrsLen : rs.length = k := by
    rw [← hrs]
    simp [hlen]
  have hns : ¬ ((List.range (2 ^ (n + 2))).filter (foldAgreement n 2 [gf192One] rs rows
      (nextTable n u.ood (candidate seed u.messages u.root u.ood)))).length * 8 ≤
      5 * 2 ^ (n + 2) := by
    rw [← hrs]
    exact of_decide_eq_false hsmall
  by_cases hhit : HitsException Ex rs
  · exact Or.inl hhit
  · right
    let v : Fin k → W := fun t => rs.getD t.val 0
    have hv : List.ofFn v = rs := by
      apply List.ext_getElem
      · simp [hrsLen]
      · intro i h1 h2
        simp [v, h2]
    have h := hMain v (fun t ht => hhit ⟨t, ht⟩)
      (nextTable n u.ood (candidate seed u.messages u.root u.ood)) (by rw [hv]; omega)
    rwa [hv] at h

/-- The cover of `residual` for a 1-table folded stage (`observeWith [1]`). -/
theorem residual_cover (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        Aurora.Exec.Circuit384.Proximity.residual n
          (some (observeWith [gf192One] n kq rows candidate seed u)) = true →
        (observeWith [gf192One] n kq rows candidate seed u).unmatched = true ∨
        (observeWith [gf192One] n kq rows candidate seed u).retained = true ∨
        HitsException Ex ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample) ∨
        DecodesToFold n 2 k rows
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample)
          (nextTable n u.ood (candidate seed u.messages u.root u.ood)) := by
  obtain ⟨Ex, hEx, hMain⟩ := not_small_cover n k cap rows
  refine ⟨Ex, hEx, ?_⟩
  intro kq candidate seed u hlen hres
  simp only [Aurora.Exec.Circuit384.Proximity.residual, Bool.or_eq_true,
    Bool.not_eq_true'] at hres
  rcases hres with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hMain kq candidate seed u hlen h))

/-! ## Stage-0 2-table `[1, γ]` folding and `CircuitProximity.first` -/

/-- The 2-table Stage-0 old word `rows` agrees, on more than `5/8` of the
`2^(n+rate)` positions, with the interleaved codeword rows of two tables `f₀`
and `f₁`, and `g` is the `rs`-fold of `weighted [1, γ] [f₀, f₁]` on the `2^n`
entries a codeword depends on. -/
@[expose] def DecodesToFoldTwo (n rate k : ℕ) (rows : ℕ → Option Payload) (γ : W)
    (rs : List W) (g : Tab) : Prop :=
  ∃ (f₀ f₁ : Tab) (S : Finset ℕ), S ⊆ Finset.range (2 ^ (n + rate)) ∧
    5 * 2 ^ (n + rate) < 8 * S.card ∧
    (∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c =
        mle (cosetPoint n rate i) (fun t => f₀ (2 ^ k * t + c)) ∧
      atRow (row.tail.headD []) c =
        mle (cosetPoint n rate i) (fun t => f₁ (2 ^ k * t + c))) ∧
    ∀ j < 2 ^ n, g j =
      (rs.foldl (fun h r => Aurora.Exec.Scaled.bind r h)
        (Aurora.Exec.Scaled.weighted [gf192One, γ] [f₀, f₁])) j

/-- **Universal bound on high Stage-0 2-table `[1, γ]` fold agreement.**
Outside a pre-`γ` exceptional set `Exγ` of size `≤ 2^k · foldPairExBound n rate`
and adaptive per-round sets `ExRs γ` of size
`≤ 2^(k - 1 - t) · foldPairExBound n rate`, `foldAgreement n rate [1, γ]` above
`5/8` forces joint 2-table unique-decoding agreement (`DecodesToFoldTwo`). -/
theorem foldAgreement_two_udr_mca (n rate k : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) :
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n rate ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n rate) ∧
      ∀ (γ : W) (rs : Fin k → W),
        γ ∉ Exγ →
        (∀ t : Fin k, rs t ∉ ExRs γ t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        ∀ g : Tab,
          5 * 2 ^ (n + rate) < 8 * ((List.range (2 ^ (n + rate))).filter
            (foldAgreement n rate [gf192One, γ] (List.ofFn rs) rows g)).length →
          DecodesToFoldTwo n rate k rows γ (List.ofFn rs) g := by
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ :=
    exec_two_table_fold_mutual_correlated_agreement n rate k hrate cap rows
  refine ⟨Exγ, ExRs, hExγ, hExRs, fun γ rs hγ hrs g hcount => ?_⟩
  have hnd : ((List.range (2 ^ (n + rate))).filter
      (foldAgreement n rate [gf192One, γ] (List.ofFn rs) rows g)).Nodup :=
    List.Nodup.filter _ (List.nodup_range (n := 2 ^ (n + rate)))
  refine hMain γ rs hγ hrs g ((List.range (2 ^ (n + rate))).filter
    (foldAgreement n rate [gf192One, γ] (List.ofFn rs) rows g)).toFinset ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr
      (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1)
  · rw [List.toFinset_card_of_nodup hnd]
    exact hcount
  · intro i hi
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    unfold foldAgreement at h
    cases hr : rows i with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some row => rw [hr] at h; exact ⟨row, rfl, of_decide_eq_true h⟩

/-- The premise of `foldAgreement_two_udr_mca` is met at every position by the
honest salted 2-table Stage-0 oracle, for every salt schedule, `γ` and `rs`. -/
theorem honest_foldAgreement_two (k n rate : ℕ) (salt : ℕ → Digest384)
    (f₀ f₁ : Tab) (γ : W) (rs : List W) (hk : rs.length = k)
    (i : ℕ) (hi : i < 2 ^ (n + rate)) :
    foldAgreement n rate [gf192One, γ] rs
      (fun j => some ((Aurora.Exec.Scaled384.oracleSalted k n rate salt [f₀, f₁]).row j))
      (rs.foldl (fun g x => Aurora.Exec.Scaled.bind x g)
        (Aurora.Exec.Scaled.weighted [gf192One, γ] [f₀, f₁])) i = true := by
  have h := Aurora.Exec.Scaled384.answer_eq_salted k n rate salt [gf192One, γ] rs [f₀, f₁] hk i hi
  simp only [foldAgreement]
  exact decide_eq_true h

/-- **Unique 2-table decoding of Stage 0.** Two table pairs `(f₀, f₁)` and
`(f₀', f₁')` that each match the old word on more than `5/8` of the positions
coincide on every entry of both tables that the code reads. -/
theorem decodes_two_unique (n rate k : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) (f₀ f₁ f₀' f₁' : Tab) (S S' : Finset ℕ)
    (hS : S ⊆ Finset.range (2 ^ (n + rate))) (hS' : S' ⊆ Finset.range (2 ^ (n + rate)))
    (hc : 5 * 2 ^ (n + rate) < 8 * S.card) (hc' : 5 * 2 ^ (n + rate) < 8 * S'.card)
    (h : ∀ i ∈ S, ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c = mle (cosetPoint n rate i) (fun t => f₀ (2 ^ k * t + c)) ∧
      atRow (row.tail.headD []) c = mle (cosetPoint n rate i) (fun t => f₁ (2 ^ k * t + c)))
    (h' : ∀ i ∈ S', ∃ row, rows i = some row ∧ ∀ c < 2 ^ k,
      atRow (row.headD []) c = mle (cosetPoint n rate i) (fun t => f₀' (2 ^ k * t + c)) ∧
      atRow (row.tail.headD []) c = mle (cosetPoint n rate i) (fun t => f₁' (2 ^ k * t + c))) :
    ∀ c < 2 ^ k, ∀ t < 2 ^ n,
      f₀ (2 ^ k * t + c) = f₀' (2 ^ k * t + c) ∧
      f₁ (2 ^ k * t + c) = f₁' (2 ^ k * t + c) := by
  intro c hc2 t ht
  refine ⟨decodes_unique n rate k hrate cap rows f₀ f₀' S S' hS hS' hc hc'
    (fun i hi => by obtain ⟨r, hr, hcol⟩ := h i hi; exact ⟨r, hr, fun c' hc' => (hcol c' hc').1⟩)
    (fun i hi => by obtain ⟨r, hr, hcol⟩ := h' i hi; exact ⟨r, hr, fun c' hc' => (hcol c' hc').1⟩)
    c hc2 t ht, ?_⟩
  refine decodes_unique n rate k hrate cap (fun i => (rows i).map List.tail) f₁ f₁' S S'
    hS hS' hc hc' ?_ ?_ c hc2 t ht
  · intro i hi
    obtain ⟨r, hr, hcol⟩ := h i hi
    exact ⟨r.tail, by simp [hr], fun c' hc' => (hcol c' hc').2⟩
  · intro i hi
    obtain ⟨r, hr, hcol⟩ := h' i hi
    exact ⟨r.tail, by simp [hr], fun c' hc' => (hcol c' hc').2⟩

/-- Both tables in `DecodesToFoldTwo` are determined by the old word, so their
`[1, γ]`-weighted `rs`-fold is uniquely determined as well. -/
theorem decodesToFoldTwo_unique (n rate : ℕ) (hrate : 2 ≤ rate) (cap : n + rate + 1 ≤ 64)
    (rows : ℕ → Option Payload) (γ : W) (rs : List W) (g g' : Tab)
    (h : DecodesToFoldTwo n rate rs.length rows γ rs g)
    (h' : DecodesToFoldTwo n rate rs.length rows γ rs g') :
    ∀ j < 2 ^ n, g j = g' j := by
  obtain ⟨f₀, f₁, S, hS, hc, hrow, hg⟩ := h
  obtain ⟨f₀', f₁', S', hS', hc', hrow', hg'⟩ := h'
  intro j hj
  rw [hg j hj, hg' j hj, foldl_bind_apply, foldl_bind_apply]
  apply Aurora.Exec.Scaled.mle_congr
  intro c hc2
  obtain ⟨he0, he1⟩ := decodes_two_unique n rate rs.length hrate cap rows
    f₀ f₁ f₀' f₁' S S' hS hS' hc hc' hrow hrow' c hc2 j hj
  simp only [Aurora.Exec.Scaled.weighted]
  rw [he0, he1]

/-- **Counted bad challenge sets for Stage-0 2-table `[1, γ]` folding.**
For every old word `rows`, there is a pre-`γ` set `Badγ` of size at most
`2^k · foldPairExBound n rate`, per-`γ` fold challenge sets `BadRs γ` of size
at most `(2^k - 1) · foldPairExBound n rate · (2^192)^(k - 1)`, and their joint
bad set `BadPair ⊆ W × (Fin k → W)` of size at most
`(2^(k + 1) - 1) · foldPairExBound n rate · (2^192)^k` out of `(2^192)^(k + 1)`,
outside which high `[1, γ]` fold agreement implies `DecodesToFoldTwo`. -/
theorem two_table_fold_bad_challenge_set (n rate k : ℕ) (hrate : 2 ≤ rate)
    (cap : n + rate + 1 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ (Badγ : Finset W) (BadRs : W → Finset (Fin k → W))
      (BadPair : Finset (W × (Fin k → W))),
      Badγ.card ≤ 2 ^ k * foldPairExBound n rate ∧
      (∀ γ : W, (BadRs γ).card ≤ (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ (k - 1)) ∧
      BadPair.card ≤ (2 ^ (k + 1) - 1) * foldPairExBound n rate * (2 ^ 192) ^ k ∧
      (∀ (γ : W) (rs : Fin k → W), (γ, rs) ∈ BadPair ↔ γ ∈ Badγ ∨ rs ∈ BadRs γ) ∧
      ∀ (γ : W) (rs : Fin k → W), (γ, rs) ∉ BadPair → ∀ g : Tab,
        5 * 2 ^ (n + rate) < 8 * ((List.range (2 ^ (n + rate))).filter
          (foldAgreement n rate [gf192One, γ] (List.ofFn rs) rows g)).length →
        DecodesToFoldTwo n rate k rows γ (List.ofFn rs) g := by
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ := foldAgreement_two_udr_mca n rate k hrate cap rows
  let BadRs : W → Finset (Fin k → W) := fun γ =>
    Finset.univ.filter fun rs : Fin k → W =>
      ∃ t : Fin k, rs t ∈ ExRs γ t (fun s => rs ⟨s.val, lt_trans s.isLt t.isLt⟩)
  have hBadRs : ∀ γ : W,
      (BadRs γ).card ≤ (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ (k - 1) :=
    fun γ => exceptional_fold_vectors_card n rate k (ExRs γ) (hExRs γ)
  let BadPair : Finset (W × (Fin k → W)) :=
    Finset.univ.filter fun p => p.1 ∈ Exγ ∨ p.2 ∈ BadRs p.1
  have hCardVec : Fintype.card (Fin k → W) = (2 ^ 192) ^ k := by
    rw [Fintype.card_fun, card_gf192Word, Fintype.card_fin]
  have hSub : BadPair ⊆
      (Exγ ×ˢ (Finset.univ : Finset (Fin k → W))) ∪
        (Finset.univ : Finset W).biUnion (fun γ => (BadRs γ).image (fun rs => (γ, rs))) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2, h2, Prod.eta p⟩⟩)
  have hFirst : (Exγ ×ˢ (Finset.univ : Finset (Fin k → W))).card ≤
      2 ^ k * foldPairExBound n rate * (2 ^ 192) ^ k := by
    rw [Finset.card_product, Finset.card_univ, hCardVec]
    exact Nat.mul_le_mul_right _ hExγ
  have hSecond :
      ((Finset.univ : Finset W).biUnion (fun γ => (BadRs γ).image (fun rs => (γ, rs)))).card ≤
        (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ k := by
    rcases k with _ | m
    · have hBiEmpty :
          (Finset.univ : Finset W).biUnion
            (fun γ => (BadRs γ).image (fun rs => (γ, rs))) = ∅ := by
        ext p
        simp [BadRs]
      rw [hBiEmpty]
      simp
    · calc
        ((Finset.univ : Finset W).biUnion (fun γ => (BadRs γ).image (fun rs => (γ, rs)))).card
            ≤ ∑ γ : W, ((BadRs γ).image (fun rs => (γ, rs))).card := Finset.card_biUnion_le
        _ ≤ ∑ _γ : W, (2 ^ (m + 1) - 1) * foldPairExBound n rate * (2 ^ 192) ^ m :=
              Finset.sum_le_sum fun γ _ => Finset.card_image_le.trans (hBadRs γ)
        _ = (2 ^ (m + 1) - 1) * foldPairExBound n rate * (2 ^ 192) ^ (m + 1) := by
              rw [Finset.sum_const, Finset.card_univ, card_gf192Word, smul_eq_mul,
                pow_succ (2 ^ 192) m]
              ring
  have hPairCard : BadPair.card ≤ (2 ^ (k + 1) - 1) * foldPairExBound n rate * (2 ^ 192) ^ k := by
    have hPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hCoeff : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    calc
      BadPair.card ≤ (Exγ ×ˢ (Finset.univ : Finset (Fin k → W))).card +
          ((Finset.univ : Finset W).biUnion
            (fun γ => (BadRs γ).image (fun rs => (γ, rs)))).card :=
            (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
      _ ≤ 2 ^ k * foldPairExBound n rate * (2 ^ 192) ^ k +
            (2 ^ k - 1) * foldPairExBound n rate * (2 ^ 192) ^ k := Nat.add_le_add hFirst hSecond
      _ = (2 ^ k + (2 ^ k - 1)) * foldPairExBound n rate * (2 ^ 192) ^ k := by ring
      _ = (2 ^ (k + 1) - 1) * foldPairExBound n rate * (2 ^ 192) ^ k := by rw [hCoeff]
  refine ⟨Exγ, BadRs, BadPair, hExγ, hBadRs, hPairCard, ?_, ?_⟩
  · intro γ rs
    simp [BadPair]
  · intro γ rs hNot g hcount
    have hNot' : ¬ (γ ∈ Exγ ∨ rs ∈ BadRs γ) := fun h =>
      hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine hMain γ rs (fun h => hNot' (Or.inl h)) (fun t ht => hNot' (Or.inr ?_)) g hcount
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht⟩

theorem shipped_two_table_fold_exception_numerator :
    ∀ n ≤ 10, 31 * foldPairExBound n 2 ≤ 2 ^ 26 ∧ 16 * foldPairExBound n 2 ≤ 2 ^ 25 := by
  decide

/-- Stage-0 2-table `[1, γ]` bad challenge bound under the hypothesis `n ≤ 10`
(`k = 4`, `rate = 2`): pre-`γ` `Badγ` is a fraction below `2^-167` of `W`, and joint
`(γ, rs)` `BadPair` is a fraction below `2^-166` of `W × (Fin 4 → W)`. -/
theorem shipped_two_table_fold_bad_challenge_set (n : ℕ) (hn : n ≤ 10)
    (rows : ℕ → Option Payload) :
    ∃ (Badγ : Finset W) (BadPair : Finset (W × (Fin 4 → W))),
      Badγ.card * 2 ^ 167 ≤ 2 ^ 192 ∧
      BadPair.card * 2 ^ 166 ≤ (2 ^ 192) ^ 5 ∧
      ∀ (γ : W) (rs : Fin 4 → W), (γ, rs) ∉ BadPair → ∀ g : Tab,
        5 * 2 ^ (n + 2) < 8 * ((List.range (2 ^ (n + 2))).filter
          (foldAgreement n 2 [gf192One, γ] (List.ofFn rs) rows g)).length →
        DecodesToFoldTwo n 2 4 rows γ (List.ofFn rs) g := by
  obtain ⟨Badγ, _, BadPair, hγ, _, hPair, _, hMain⟩ :=
    two_table_fold_bad_challenge_set n 2 4 (by decide) (by omega) rows
  obtain ⟨h31, h16⟩ := shipped_two_table_fold_exception_numerator n hn
  refine ⟨Badγ, BadPair, ?_, ?_, hMain⟩
  · calc Badγ.card * 2 ^ 167 ≤ 16 * foldPairExBound n 2 * 2 ^ 167 := Nat.mul_le_mul_right _ hγ
      _ ≤ 2 ^ 25 * 2 ^ 167 := Nat.mul_le_mul_right _ h16
      _ = 2 ^ 192 := by norm_num
  · have h1 : BadPair.card ≤ 31 * foldPairExBound n 2 * (2 ^ 192) ^ 4 := hPair
    calc BadPair.card * 2 ^ 166 ≤ 31 * foldPairExBound n 2 * (2 ^ 192) ^ 4 * 2 ^ 166 :=
          Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ 26 * (2 ^ 192) ^ 4 * 2 ^ 166 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h31)
      _ = (2 ^ 192) ^ 5 := by norm_num

theorem admitted_two_table_fold_exception_numerator :
    ∀ n ≤ 12, 31 * foldPairExBound n 2 ≤ 2 ^ 30 ∧ 16 * foldPairExBound n 2 ≤ 2 ^ 29 := by
  decide

/-- Admitted Stage-0 2-table `[1, γ]` bad challenge bound (`n ≤ 12`, `k = 4`,
`rate = 2`): pre-`γ` `Badγ` is a fraction below `2^-163` of `W`, and joint
`(γ, rs)` `BadPair` is a fraction below `2^-162` of `W × (Fin 4 → W)`. -/
theorem admitted_two_table_fold_bad_challenge_set (n : ℕ) (hn : n ≤ 12)
    (rows : ℕ → Option Payload) :
    ∃ (Badγ : Finset W) (BadPair : Finset (W × (Fin 4 → W))),
      Badγ.card * 2 ^ 163 ≤ 2 ^ 192 ∧
      BadPair.card * 2 ^ 162 ≤ (2 ^ 192) ^ 5 ∧
      ∀ (γ : W) (rs : Fin 4 → W), (γ, rs) ∉ BadPair → ∀ g : Tab,
        5 * 2 ^ (n + 2) < 8 * ((List.range (2 ^ (n + 2))).filter
          (foldAgreement n 2 [gf192One, γ] (List.ofFn rs) rows g)).length →
        DecodesToFoldTwo n 2 4 rows γ (List.ofFn rs) g := by
  obtain ⟨Badγ, _, BadPair, hγ, _, hPair, _, hMain⟩ :=
    two_table_fold_bad_challenge_set n 2 4 (by decide) (by omega) rows
  obtain ⟨h31, h16⟩ := admitted_two_table_fold_exception_numerator n hn
  refine ⟨Badγ, BadPair, ?_, ?_, hMain⟩
  · calc Badγ.card * 2 ^ 163 ≤ 16 * foldPairExBound n 2 * 2 ^ 163 := Nat.mul_le_mul_right _ hγ
      _ ≤ 2 ^ 29 * 2 ^ 163 := Nat.mul_le_mul_right _ h16
      _ = 2 ^ 192 := by norm_num
  · have h1 : BadPair.card ≤ 31 * foldPairExBound n 2 * (2 ^ 192) ^ 4 := hPair
    calc BadPair.card * 2 ^ 162 ≤ 31 * foldPairExBound n 2 * (2 ^ 192) ^ 4 * 2 ^ 162 :=
          Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ 30 * (2 ^ 192) ^ 4 * 2 ^ 162 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h31)
      _ = (2 ^ 192) ^ 5 := by norm_num

/-- **High agreement on Stage 0 (`observeWith [1, γ]`) is explained or
exceptional.** If the `[1, γ]`-folded old word agrees with the decoder's
candidate on more than `5/8` of the domain (`small = false`), then either `γ`
meets the pre-`γ` set `Exγ`, or the stage's sumcheck challenges `rs` meet
`ExRs γ`, or `rows` decodes jointly to two tables `(f₀, f₁)` whose `[1, γ]`
combination folds under `rs` to the candidate. -/
theorem not_small_cover_two (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n 2 ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (γ : W) (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        small n (observeWith [gf192One, γ] n kq rows candidate seed u) = false →
        γ ∈ Exγ ∨
        HitsException (ExRs γ)
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample) ∨
        DecodesToFoldTwo n 2 k rows γ
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample)
          (nextTable n u.ood (candidate seed u.messages u.root u.ood)) := by
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ :=
    foldAgreement_two_udr_mca n 2 k (by decide) (by omega) rows
  refine ⟨Exγ, ExRs, hExγ, hExRs, ?_⟩
  intro γ kq candidate seed u hlen hsmall
  by_cases hγ : γ ∈ Exγ
  · exact Or.inl hγ
  · right
    generalize hrs : (u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample = rs
    have hrsLen : rs.length = k := by
      rw [← hrs]
      simp [hlen]
    have hns : ¬ ((List.range (2 ^ (n + 2))).filter (foldAgreement n 2 [gf192One, γ] rs rows
        (nextTable n u.ood (candidate seed u.messages u.root u.ood)))).length * 8 ≤
        5 * 2 ^ (n + 2) := by
      rw [← hrs]
      exact of_decide_eq_false hsmall
    by_cases hhit : HitsException (ExRs γ) rs
    · exact Or.inl hhit
    · right
      let v : Fin k → W := fun t => rs.getD t.val 0
      have hv : List.ofFn v = rs := by
        apply List.ext_getElem
        · simp [hrsLen]
        · intro i h1 h2
          simp [v, h2]
      have h := hMain γ v hγ (fun t ht => hhit ⟨t, ht⟩)
        (nextTable n u.ood (candidate seed u.messages u.root u.ood)) (by rw [hv]; omega)
      rwa [hv] at h

/-- Cover of `residual` for Stage-0 `observeWith [1, γ]`. -/
theorem residual_cover_two (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n 2 ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (γ : W) (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        Aurora.Exec.Circuit384.Proximity.residual n
          (some (observeWith [gf192One, γ] n kq rows candidate seed u)) = true →
        (observeWith [gf192One, γ] n kq rows candidate seed u).unmatched = true ∨
        (observeWith [gf192One, γ] n kq rows candidate seed u).retained = true ∨
        γ ∈ Exγ ∨
        HitsException (ExRs γ)
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample) ∨
        DecodesToFoldTwo n 2 k rows γ
          ((u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample)
          (nextTable n u.ood (candidate seed u.messages u.root u.ood)) := by
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ := not_small_cover_two n k cap rows
  refine ⟨Exγ, ExRs, hExγ, hExRs, ?_⟩
  intro γ kq candidate seed u hlen hres
  simp only [Aurora.Exec.Circuit384.Proximity.residual, Bool.or_eq_true,
    Bool.not_eq_true'] at hres
  rcases hres with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hMain γ kq candidate seed u hlen h))

private theorem first_eq_some (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (root : Digest384) (log : Aurora.Exec.Circuit384.PreChallenge384)
    (a : Aurora.Exec.Circuit384.CircuitStrategy384) (candidate : StageDecoder384)
    (ts : List W) (tr : Aurora.Proof.ProvableCircuit.RoundLog W) (e β γ : W)
    (o : Aurora.Exec.Circuit384.Proximity.Observation)
    (hfirst : first s root log a candidate ts tr e β γ = some o) :
    ∃ u rest, a.stages ts tr e β γ = u :: rest ∧
      (a.stages ts tr e β γ).head? = some u ∧
      o = observeWith [gf192One, γ] (Aurora.Exec.Scaled.remain s.depth) s.logQueries
        (log.rowAt root (Aurora.Exec.Circuit384.Decode.height s.depth)) candidate
        (Aurora.Exec.Circuit384.stageSeed s root a ts tr e β) u := by
  dsimp only [first] at hfirst
  split_ifs at hfirst
  obtain ⟨u, huHead, huObs⟩ := Option.map_eq_some_iff.mp hfirst
  cases hstages : a.stages ts tr e β γ with
  | nil =>
    rw [hstages] at huHead
    cases huHead
  | cons u' rest =>
    rw [hstages, List.head?_cons, Option.some.injEq] at huHead
    subst huHead
    exact ⟨u', rest, rfl, rfl, huObs.symm⟩

/-- **Direct `¬small` cover on the observation `CircuitProximity.first` records.**
When `whirPass384` accepts and `CircuitProximity.first` produces an observation
`o` with `small = false`, the stage message length `u.messages.length = width s.depth`
is discharged automatically from `verifyScheduled_trace`, and either `γ ∈ Exγ`,
Stage 0's fold challenges `rs` meet `ExRs γ`, or the prefix log decodes jointly
to two Stage-0 tables (`DecodesToFoldTwo`) whose `[1, γ]` combination folds to
the Stage-0 candidate. -/
theorem first_not_small_cover (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (cap : Aurora.Exec.Scaled.remain s.depth + 3 ≤ 64)
    (root : Digest384) (log : Aurora.Exec.Circuit384.PreChallenge384) :
    let n := Aurora.Exec.Scaled.remain s.depth
    let k := Aurora.Exec.Scaled.width s.depth
    let rows := log.rowAt root (Aurora.Exec.Circuit384.Decode.height s.depth)
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n 2 ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (a : Aurora.Exec.Circuit384.CircuitStrategy384) (candidate : StageDecoder384)
        (ts : List W) (tr : Aurora.Proof.ProvableCircuit.RoundLog W) (e β γ : W)
        (o : Aurora.Exec.Circuit384.Proximity.Observation),
        Aurora.Exec.Circuit384.whirPass384 s root a ts tr e β γ = true →
        first s root log a candidate ts tr e β γ = some o →
        small n o = false →
        ∃ u, (a.stages ts tr e β γ).head? = some u ∧
          let seed := Aurora.Exec.Circuit384.stageSeed s root a ts tr e β
          let rs := (u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample
          (γ ∈ Exγ ∨
           HitsException (ExRs γ) rs ∨
           DecodesToFoldTwo n 2 k rows γ rs
             (nextTable n u.ood (candidate seed u.messages u.root u.ood))) := by
  intro n k rows
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ := not_small_cover_two n k cap rows
  refine ⟨Exγ, ExRs, hExγ, hExRs, ?_⟩
  intro a candidate ts tr e β γ o hpass hfirst hsmall
  obtain ⟨u, rest, hstages, huHead, rfl⟩ :=
    first_eq_some s root log a candidate ts tr e β γ o hfirst
  unfold Aurora.Exec.Circuit384.whirPass384 at hpass
  rw [hstages] at hpass
  have htr := Aurora.Exec.Scaled384.verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ hpass
  rw [Aurora.Exec.Scaled384.StageTrace] at htr
  exact ⟨u, huHead, hMain γ s.logQueries candidate
    (Aurora.Exec.Circuit384.stageSeed s root a ts tr e β) u htr.1 hsmall⟩

/-- **Direct `residual` cover on `CircuitProximity.first`.**
For any accepted WHIR run (`whirPass384 = true`, in particular whenever
`pcsFailure384 = true`) with `residual (remain s.depth) (first ...) = true`,
either an opened row mismatches the prefix log (`o.unmatched = true`), a
constraint passed to Stage 1 fails on the candidate (`o.retained = true`),
`γ ∈ Exγ`, Stage 0's sumcheck challenges hit `ExRs γ`, or the prefix log
satisfies `DecodesToFoldTwo`. -/
theorem first_residual_cover (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (cap : Aurora.Exec.Scaled.remain s.depth + 3 ≤ 64)
    (root : Digest384) (log : Aurora.Exec.Circuit384.PreChallenge384) :
    let n := Aurora.Exec.Scaled.remain s.depth
    let k := Aurora.Exec.Scaled.width s.depth
    let rows := log.rowAt root (Aurora.Exec.Circuit384.Decode.height s.depth)
    ∃ (Exγ : Finset W) (ExRs : W → ∀ t : Fin k, (Fin t.val → W) → Finset W),
      Exγ.card ≤ 2 ^ k * foldPairExBound n 2 ∧
      (∀ (γ : W) (t : Fin k) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (a : Aurora.Exec.Circuit384.CircuitStrategy384) (candidate : StageDecoder384)
        (ts : List W) (tr : Aurora.Proof.ProvableCircuit.RoundLog W) (e β γ : W),
        Aurora.Exec.Circuit384.whirPass384 s root a ts tr e β γ = true →
        Aurora.Exec.Circuit384.Proximity.residual n
          (first s root log a candidate ts tr e β γ) = true →
        ∃ u o, (a.stages ts tr e β γ).head? = some u ∧
          first s root log a candidate ts tr e β γ = some o ∧
          let seed := Aurora.Exec.Circuit384.stageSeed s root a ts tr e β
          let rs := (u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample
          (o.unmatched = true ∨
           o.retained = true ∨
           γ ∈ Exγ ∨
           HitsException (ExRs γ) rs ∨
           DecodesToFoldTwo n 2 k rows γ rs
             (nextTable n u.ood (candidate seed u.messages u.root u.ood))) := by
  intro n k rows
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ := first_not_small_cover s cap root log
  refine ⟨Exγ, ExRs, hExγ, hExRs, ?_⟩
  intro a candidate ts tr e β γ hpass hres
  have hfoEq : ∃ fo, first s root log a candidate ts tr e β γ = fo := ⟨_, rfl⟩
  rcases hfoEq with ⟨_ | o, hfo⟩
  · rw [hfo] at hres
    cases hres
  · have hres' := hres
    rw [hfo] at hres'
    simp only [Aurora.Exec.Circuit384.Proximity.residual, Bool.or_eq_true,
      Bool.not_eq_true'] at hres'
    obtain ⟨u, _, _, huEq, _⟩ := first_eq_some s root log a candidate ts tr e β γ o hfo
    rcases hres' with (h | h) | h
    · exact ⟨u, o, huEq, hfo, Or.inl h⟩
    · exact ⟨u, o, huEq, hfo, Or.inr (Or.inl h)⟩
    · obtain ⟨u', huEq', hcov⟩ := hMain a candidate ts tr e β γ o hpass hfo h
      exact ⟨u', o, huEq', hfo, Or.inr (Or.inr hcov)⟩

/-! ## The first-stage charges on admitted statements, as masses over the verifier's coins -/

/-- Every admitted statement runs its first stage with four fold variables and
between four and eighteen remaining variables. -/
theorem admitted_first_stage_geometry (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (ok : s.admitted = true) :
    Aurora.Exec.Scaled.width s.depth = 4 ∧
      Aurora.Exec.Scaled.remain s.depth = s.depth - 4 ∧
      4 ≤ Aurora.Exec.Scaled.remain s.depth ∧ Aurora.Exec.Scaled.remain s.depth ≤ 18 := by
  obtain ⟨_, _, hd⟩ := s.bounds ok
  have h8 := s.depth_ge_eight
  have hw : Aurora.Exec.Scaled.width s.depth = 4 := by
    have h : Aurora.Exec.Scaled.width s.depth = min 4 s.depth := rfl
    rw [h]
    omega
  have hr : Aurora.Exec.Scaled.remain s.depth = s.depth - 4 := by
    show s.depth - Aurora.Exec.Scaled.width s.depth = s.depth - 4
    rw [hw]
  refine ⟨hw, hr, ?_, ?_⟩ <;> rw [hr] <;> omega

/-- A test that reads only the second draw is counted once per first draw. -/
theorem countPairs_snd {A B : Type} (xs : List A) (ys : List B) (p : B → Bool) :
    Aurora.Proof.ProvableCircuit.countPairs xs ys (fun _ y => p y) =
      xs.length * (ys.filter p).length := by
  simp only [Aurora.Proof.ProvableCircuit.countPairs, List.length_flatMap, List.map_const',
    List.sum_replicate_nat]

/-- Among all ordered triples of coins, those whose last coordinate passes `p`. -/
theorem draws₃_filter_last {X : Type} (xs : List X) (p : X → Bool) :
    ((Aurora.Exec.Circuit384.draws₃ xs).filter (fun t => p t.2.2)).length =
      xs.length * (xs.length * (xs.filter p).length) := by
  simp only [Aurora.Exec.Circuit384.draws₃, Aurora.Exec.Circuit384.draws₂, List.filter_flatMap,
    List.filter_map, Function.comp_def, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat]

theorem filter_mem_length_le {C : Type} [DecidableEq C] (coins : List C) (nd : coins.Nodup)
    (E : Finset C) : (coins.filter (fun c => decide (c ∈ E))).length ≤ E.card := by
  have hnd := List.Nodup.filter (fun c => decide (c ∈ E)) nd
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun x hx => ?_
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2

/-- **A set of values of the last coin has mass at most its density.** With
any first draws `xs` and all ordered triples of a duplicate-free coin list, the
pairs whose last coin lies in `E` number at most
`|xs| · |coins|² · |E|`. -/
theorem countPairs_last_coin {A C : Type} [DecidableEq C] (xs : List A) (coins : List C)
    (nd : coins.Nodup) (E : Finset C) (b : ℕ) (hE : E.card * 2 ^ b ≤ coins.length) :
    Aurora.Proof.ProvableCircuit.countPairs xs (Aurora.Exec.Circuit384.draws₃ coins)
        (fun _ t => decide (t.2.2 ∈ E)) * 2 ^ b ≤
      1 * (xs.length * (Aurora.Exec.Circuit384.draws₃ coins).length) := by
  rw [countPairs_snd xs (Aurora.Exec.Circuit384.draws₃ coins) (fun t => decide (t.2.2 ∈ E)),
    draws₃_filter_last coins (fun c => decide (c ∈ E)), Aurora.Exec.Circuit384.draws₃_card,
    Nat.one_mul]
  have hf := filter_mem_length_le coins nd E
  have hfb : (coins.filter (fun c => decide (c ∈ E))).length * 2 ^ b ≤ coins.length :=
    (Nat.mul_le_mul_right _ hf).trans hE
  calc xs.length * (coins.length * (coins.length *
          (coins.filter (fun c => decide (c ∈ E))).length)) * 2 ^ b
      = xs.length * (coins.length * (coins.length *
          ((coins.filter (fun c => decide (c ∈ E))).length * 2 ^ b))) := by ring
    _ ≤ xs.length * (coins.length * (coins.length * coins.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfb))

attribute [local irreducible] Aurora.Exec.Circuit384.fieldRange

/-- **The companion-mask coin `γ` is uniform in the interactive experiment.**
For every strategy, a set `E` of field elements with `|E| · 2^b ≤ 2^192` is hit
by `γ` with mass at most `2^-b` over the verifier's coins. -/
theorem gamma_event_interactiveMass_le (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (a : Aurora.Exec.Circuit384.CircuitStrategy384) (E : Finset W) (b : ℕ)
    (hE : E.card * 2 ^ b ≤ 2 ^ 192) :
    (Aurora.Exec.Circuit384.interactiveMass s a (Aurora.Exec.Circuit384.fieldRange (2 ^ 192))
      Aurora.Exec.Circuit384.fieldCoins_pos (fun _ _ _ _ γ => decide (γ ∈ E))).le
      (ExactRat.mkPos 1 (2 ^ b) (Nat.pow_pos (by decide))) := by
  have h := countPairs_last_coin
    (Aurora.Exec.Circuit384.draws₂ (Aurora.Proof.PresSquares.coinDraws
      (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) s.circuit.depth))
    (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_nodup E b
    (by rw [Aurora.Exec.Circuit384.fieldCoins_length]; exact hE)
  exact h

theorem toRat_mkPos (a b : ℕ) (h : 0 < b) :
    (ExactRat.mkPos a b h).toRat = (a : ℚ) / (b : ℚ) := rfl

/-- A failure event splits into a loss event and the failures off it. -/
theorem stageMass_le_loss_add_rest {A B : Type} (xs : List A) (ys : List B)
    (hx : 0 < xs.length) (hy : 0 < ys.length) (bad loss : A → B → Bool) :
    (Aurora.Exec.Circuit384.stageMass xs ys hx hy bad).le
      ((Aurora.Exec.Circuit384.stageMass xs ys hx hy loss).add
        (Aurora.Exec.Circuit384.stageMass xs ys hx hy (fun x y => bad x y && !loss x y))) := by
  have h := Aurora.Exec.Circuit384.CircuitRbr.pair_split xs ys bad loss
  show Aurora.Proof.ProvableCircuit.countPairs xs ys bad *
      ((xs.length * ys.length) * (xs.length * ys.length)) ≤
    (Aurora.Proof.ProvableCircuit.countPairs xs ys loss * (xs.length * ys.length) +
      Aurora.Proof.ProvableCircuit.countPairs xs ys (fun x y => bad x y && !loss x y) *
        (xs.length * ys.length)) * (xs.length * ys.length)
  calc Aurora.Proof.ProvableCircuit.countPairs xs ys bad *
        ((xs.length * ys.length) * (xs.length * ys.length))
      ≤ (Aurora.Proof.ProvableCircuit.countPairs xs ys (fun x y => bad x y && !loss x y) +
          Aurora.Proof.ProvableCircuit.countPairs xs ys loss) *
        ((xs.length * ys.length) * (xs.length * ys.length)) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- The small-profile charge remains unchanged. Six more variables multiply
the quadratic size bound by up to `2^12`. -/
@[expose] def gammaBits (n : ℕ) : ℕ := if n ≤ 12 then 163 else 151

theorem gammaBits_bound :
    ∀ n ≤ 18, 16 * foldPairExBound n 2 * 2 ^ gammaBits n ≤ 2 ^ 192 := by
  decide

/-- **The first-stage residual of an admitted statement, split at the
companion-mask coin.** Fix an admitted statement, a root and a pre-challenge
log. There are a set `Exγ` of at most `2^(192 - gammaBits)` elements and per-round sets
`ExRs γ`, all determined by the logged old word alone, such that for every
strategy and candidate decoder:

* the residual mass of `CircuitProximity` is at most `2^-gammaBits` plus the mass of
  the residual event restricted to `γ ∉ Exγ`. This charge is a probability
  over the verifier's own uniform coin `γ`, not a count of hash outputs;
* on that restricted event, every accepted run has an opened row that differs
  from the log, or hands a false constraint to the next stage, or has Stage-0
  fold challenges in `ExRs γ`, or its logged old word decodes jointly to two
  tables whose `[1, γ]` combination folds to the candidate.

On the shipped query profile the same split bounds the interactive knowledge
error of `CircuitKnowledge` by `2^-162` for up to twelve remaining variables
and `2^-150` through eighteen, plus the measured query bias and the mass of
that restricted event.

The fold challenges are transcript hashes in the reference game, so the third
alternative stays a counted set. The fourth is not an error event: nothing
here shows that the extractor of `CircuitExtraction` returns the decoded pair. -/
theorem admitted_residualMass_gamma_split (s : Aurora.Exec.Circuit384.CircuitDynamicStatement)
    (ok : s.admitted = true) (root : Digest384) (log : Aurora.Exec.Circuit384.PreChallenge384) :
    ∃ (Exγ : Finset W)
      (ExRs : W → ∀ t : Fin (Aurora.Exec.Scaled.width s.depth), (Fin t.val → W) → Finset W),
      Exγ.card * 2 ^ gammaBits (Aurora.Exec.Scaled.remain s.depth) ≤ 2 ^ 192 ∧
      (∀ (γ : W) (t : Fin (Aurora.Exec.Scaled.width s.depth)) (pref : Fin t.val → W),
        (ExRs γ t pref).card ≤ 2 ^ (Aurora.Exec.Scaled.width s.depth - 1 - t.val) *
          foldPairExBound (Aurora.Exec.Scaled.remain s.depth) 2) ∧
      ∀ (a : Aurora.Exec.Circuit384.CircuitStrategy384) (candidate : StageDecoder384),
        (Aurora.Exec.Circuit384.Proximity.residualMass s a
            (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
            (first s root log a candidate)).le
          ((ExactRat.mkPos 1 (2 ^ gammaBits (Aurora.Exec.Scaled.remain s.depth)) (Nat.two_pow_pos _)).add
            (Aurora.Exec.Circuit384.interactiveMass s a
              (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
              (fun ts tr e β γ =>
                Aurora.Exec.Circuit384.Proximity.residual (Aurora.Exec.Scaled.remain s.depth)
                  (first s root log a candidate ts tr e β γ) && !decide (γ ∈ Exγ)))) ∧
        (s.logQueries = Aurora.Exec.Circuit384.shippedLogQueries →
          (Aurora.Exec.Circuit384.interactiveMass s a
              (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
              (Aurora.Exec.Circuit384.knowledgeFailure384 s root log a)).toRat ≤
            1 / 2 ^ (gammaBits (Aurora.Exec.Scaled.remain s.depth) - 1) +
            (Aurora.Exec.Circuit384.Proximity.excess
              (Aurora.Exec.Circuit384.Proximity.observedMass s a
                (Aurora.Exec.Circuit384.fieldRange (2 ^ 192))
                Aurora.Exec.Circuit384.fieldCoins_pos (first s root log a candidate))
              (Aurora.Exec.Circuit384.Proximity.referenceMass s a
                (Aurora.Exec.Circuit384.fieldRange (2 ^ 192))
                Aurora.Exec.Circuit384.fieldCoins_pos (first s root log a candidate))).toRat +
            (Aurora.Exec.Circuit384.interactiveMass s a
              (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
              (fun ts tr e β γ =>
                Aurora.Exec.Circuit384.Proximity.residual (Aurora.Exec.Scaled.remain s.depth)
                  (first s root log a candidate ts tr e β γ) && !decide (γ ∈ Exγ))).toRat) ∧
        ∀ (ts : List W) (tr : Aurora.Proof.ProvableCircuit.RoundLog W) (e β γ : W),
          Aurora.Exec.Circuit384.whirPass384 s root a ts tr e β γ = true →
          (Aurora.Exec.Circuit384.Proximity.residual (Aurora.Exec.Scaled.remain s.depth)
            (first s root log a candidate ts tr e β γ) && !decide (γ ∈ Exγ)) = true →
          ∃ u o, (a.stages ts tr e β γ).head? = some u ∧
            first s root log a candidate ts tr e β γ = some o ∧
            let seed := Aurora.Exec.Circuit384.stageSeed s root a ts tr e β
            let rs := (u.messages.scanl scNext seed).tail.map Aurora.Exec.CircuitFS.sample
            (o.unmatched = true ∨
             o.retained = true ∨
             HitsException (ExRs γ) rs ∨
             DecodesToFoldTwo (Aurora.Exec.Scaled.remain s.depth) 2
               (Aurora.Exec.Scaled.width s.depth)
               (log.rowAt root (Aurora.Exec.Circuit384.Decode.height s.depth)) γ rs
               (nextTable (Aurora.Exec.Scaled.remain s.depth) u.ood
                 (candidate seed u.messages u.root u.ood))) := by
  obtain ⟨hw, _, _, hn⟩ := admitted_first_stage_geometry s ok
  obtain ⟨Exγ, ExRs, hExγ, hExRs, hMain⟩ := first_residual_cover s (by omega) root log
  have hCard : Exγ.card * 2 ^ gammaBits (Aurora.Exec.Scaled.remain s.depth) ≤ 2 ^ 192 := by
    rw [hw] at hExγ
    exact Nat.le_trans (Nat.mul_le_mul_right _ hExγ) (gammaBits_bound _ hn)
  refine ⟨Exγ, ExRs, hCard, hExRs, fun a candidate => ?_⟩
  have hSplit : (Aurora.Exec.Circuit384.Proximity.residualMass s a
      (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
      (first s root log a candidate)).le
      ((ExactRat.mkPos 1 (2 ^ gammaBits (Aurora.Exec.Scaled.remain s.depth)) (Nat.two_pow_pos _)).add
        (Aurora.Exec.Circuit384.interactiveMass s a
          (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) Aurora.Exec.Circuit384.fieldCoins_pos
          (fun ts tr e β γ =>
            Aurora.Exec.Circuit384.Proximity.residual (Aurora.Exec.Scaled.remain s.depth)
              (first s root log a candidate ts tr e β γ) && !decide (γ ∈ Exγ)))) := by
    have hγ := gamma_event_interactiveMass_le s a Exγ (gammaBits (Aurora.Exec.Scaled.remain s.depth)) hCard
    have hsplit := stageMass_le_loss_add_rest
      (Aurora.Exec.Circuit384.draws₂ (Aurora.Proof.PresSquares.coinDraws
        (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)) s.circuit.depth))
      (Aurora.Exec.Circuit384.draws₃ (Aurora.Exec.Circuit384.fieldRange (2 ^ 192)))
      (by rw [Aurora.Exec.Circuit384.draws₂_card, Aurora.Proof.PresSquares.coinDraws_card]
          exact Nat.mul_pos (Nat.pow_pos Aurora.Exec.Circuit384.fieldCoins_pos)
            (Nat.pow_pos Aurora.Exec.Circuit384.fieldCoins_pos))
      (by rw [Aurora.Exec.Circuit384.draws₃_card]
          exact Nat.mul_pos Aurora.Exec.Circuit384.fieldCoins_pos
            (Nat.mul_pos Aurora.Exec.Circuit384.fieldCoins_pos
              Aurora.Exec.Circuit384.fieldCoins_pos))
      (fun tapes triple =>
        Aurora.Exec.Circuit384.Proximity.residual (Aurora.Exec.Scaled.remain s.depth)
          (first s root log a candidate tapes.1
            (Aurora.Proof.PresSquares.play (a.send tapes.1) tapes.2)
            triple.1 triple.2.1 triple.2.2))
      (fun _ triple => decide (triple.2.2 ∈ Exγ))
    exact ExactRat.le_trans hsplit
      (Aurora.Prob.FinProb.QProb.add_le_add hγ (ExactRat.le_refl _))
  refine ⟨hSplit, ?_, ?_⟩
  · intro profile
    have hK := (ExactRat.toRat_le_iff _ _).mp
      (Aurora.Exec.Circuit384.interactive_knowledge384_full s root log a candidate)
    have hAlg := (ExactRat.toRat_le_iff _ _).mp (Aurora.Exec.Circuit384.algebraBudget_le s ok)
    have hQ := (ExactRat.toRat_le_iff _ _).mp Aurora.Exec.Circuit384.shippedProfile_charges.1
    have hR := (ExactRat.toRat_le_iff _ _).mp hSplit
    simp only [Aurora.Exec.Circuit384.proximityError384, Aurora.Exec.Circuit384.algebraBudget,
      ExactRat.toRat_add, toRat_mkPos] at hK hAlg hQ hR
    rw [profile] at hK
    push_cast at hK hAlg hQ hR
    have hnum : (92 : ℚ) / 2 ^ 192 + 1 / 2 ^ 173 +
        1 / 2 ^ gammaBits (Aurora.Exec.Scaled.remain s.depth) ≤
        1 / 2 ^ (gammaBits (Aurora.Exec.Scaled.remain s.depth) - 1) := by
      unfold gammaBits
      split <;> norm_num
    linarith
  · intro ts tr e β γ hpass hres
    obtain ⟨hres', hnot⟩ := Bool.and_eq_true_iff.mp hres
    have hγ : γ ∉ Exγ := by simpa using hnot
    obtain ⟨u, o, hu, ho, hcov⟩ := hMain a candidate ts tr e β γ hpass hres'
    refine ⟨u, o, hu, ho, ?_⟩
    rcases hcov with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h hγ
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end AuroraSoundness.ExecWhir

end
end
