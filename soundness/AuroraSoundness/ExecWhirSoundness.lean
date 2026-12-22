module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ExecWhirFold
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

This module bounds the `¬small` disjunct for every old word.

* `foldAgreement_udr_mca`: outside counted exceptional sets of fold challenges,
  agreement above `5/8` between the folded old word and the codeword of any
  table `g` forces the old word itself to be within the unique-decoding radius
  of an interleaved codeword whose fold is `g` (`DecodesToFold`).
* `fold_bad_challenge_set`: the challenge vectors that meet an exceptional set
  form one set per old word, of at most
  `(2^k - 1) · foldPairExBound n rate · |F|^(k-1)` of the `|F|^k` vectors;
  at the shipped first stage a fraction below `2^-167`
  (`shipped_fold_bad_challenge_set`).
* `decodes_unique`, `decodesToFold_unique`: the decoded table, and so its fold,
  is determined by the old word.
* `not_small_cover`, `residual_cover`: the same statement for the observation
  that `CircuitProximity.first` records.

What is not bounded here. `unmatched` (an opened row differs from the logged
row) is a hash-binding event. `retained` (a constraint handed to the next
stage is false on the candidate) needs the recursion over later stages; the
reference game of `CircuitProximity` observes only the first. `bias` compares
Fiat–Shamir query positions with independent draws. The count of exceptional
fold challenges is a count over field elements: the reference game derives
those challenges from the transcript hash, so turning the count into a
probability is the Fiat–Shamir transfer, which is outside this module.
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
open Aurora.Exec.Circuit384.Proximity (observe small)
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

/-- The circuit's first stage folds four variables of a table of at most
fourteen, at rate `1/4`. Fewer than `2^25 · (2^192)^3` of the `(2^192)^4`
challenge vectors are exceptional: a fraction below `2^-167`. -/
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

/-- The shipped first stage (`k = 4` fold variables, rate `1/4`, at most ten
remaining variables): the bad challenge vectors are a fraction below `2^-167`
of all vectors. -/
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

/-! ## The `¬small` disjunct of the recorded observation -/

/-- The challenge list meets one of the layer sets. -/
@[expose] def HitsException {k : ℕ} (Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W)
    (rs : List W) : Prop :=
  ∃ t : Fin k, rs.getD t.val 0 ∈ Ex t (fun s => rs.getD s.val 0)

/-- **High agreement at the first stage is explained or exceptional.** For the
observation recorded by `CircuitProximity`, with any decoder, seed and stage
message: if the folded old word agrees with the decoder's candidate on more
than `5/8` of the domain (`small = false`), then either the stage's fold
challenges meet a counted exceptional set, or the old word decodes to a table
whose fold is the candidate. The sets depend only on the old word. -/
theorem not_small_cover (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        small n (observe n kq rows candidate seed u) = false →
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

/-- The cover of `residual` that this module adds. The first two alternatives
are the unbounded ones. -/
theorem residual_cover (n k : ℕ) (cap : n + 3 ≤ 64) (rows : ℕ → Option Payload) :
    ∃ Ex : ∀ t : Fin k, (Fin t.val → W) → Finset W,
      (∀ (t : Fin k) (pref : Fin t.val → W),
        (Ex t pref).card ≤ 2 ^ (k - 1 - t.val) * foldPairExBound n 2) ∧
      ∀ (kq : ℕ) (candidate : StageDecoder384) (seed : Digest384) (u : Stage),
        u.messages.length = k →
        Aurora.Exec.Circuit384.Proximity.residual n
          (some (observe n kq rows candidate seed u)) = true →
        (observe n kq rows candidate seed u).unmatched = true ∨
        (observe n kq rows candidate seed u).retained = true ∨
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

end AuroraSoundness.ExecWhir

end
end
