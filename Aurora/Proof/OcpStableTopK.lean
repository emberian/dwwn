module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-!
# Stable integer routing for MoE and sparse attention

Sable §6.6 uses a threshold ID to certify a selection. Equal scores prefer smaller IDs.
Here scores are the integer inputs to selection, after any rounding or score transform.
The reference sorts the IDs. Verification only reads the supplied pivot and checks
the mask and its population in a single backwards pass.
-/

public section
namespace Aurora.Proof.OcpMxfp4AndTopK

/-- Descending score, then ascending ID. Only in-range IDs participate in routing. -/
@[expose] def beatsOrEq (scores : Array Int) (i j : Nat) : Bool :=
  let a := scores.getD i 0
  let b := scores.getD j 0
  decide (a > b ∨ (a = b ∧ i ≤ j))

/-- The reference order is a permutation of the input indices. -/
@[expose] def rankedIds (scores : Array Int) : List Nat :=
  (List.range scores.size).mergeSort (beatsOrEq scores)

/-- IDs through the pivot, in original array order. -/
@[expose] def thresholdMask (scores : Array Int) (pivotIdx : Nat) : Array Bool :=
  Array.ofFn fun i : Fin scores.size => beatsOrEq scores i.val pivotIdx

/-- Choose the kth ID in the reference order. Invalid k gives an empty selection. -/
@[expose] def stableTopK (scores : Array Int) (k : Nat) : Array Bool :=
  if 0 < k ∧ k ≤ scores.size then
    thresholdMask scores ((rankedIds scores)[k - 1]?.getD 0)
  else Array.replicate scores.size false

/-- Tail-recursive scan. The accumulator counts set bits in the already checked suffix. -/
@[expose] def scanTopK (scores : Array Int) (mask : Array Bool) (pivotIdx k : Nat) :
    Nat → Nat → Bool
  | 0, count => count == k
  | i+1, count =>
    let bit := mask.getD i false
    if bit == beatsOrEq scores i pivotIdx then
      scanTopK scores mask pivotIdx k i (count + if bit then 1 else 0)
    else false

/-- Validate an untrusted mask and pivot. Extra or missing mask entries are rejected. -/
@[expose] def checkTopK (scores : Array Int) (mask : Array Bool) (pivotIdx k : Nat) : Bool :=
  mask.size == scores.size && decide (pivotIdx < scores.size) && mask.getD pivotIdx false &&
    scanTopK scores mask pivotIdx k scores.size 0

private theorem beats_refl (s : Array Int) (i : Nat) : beatsOrEq s i i = true := by
  simp [beatsOrEq]

private theorem beats_antisymm (s : Array Int) {i j : Nat}
    (h : beatsOrEq s i j = true) (g : beatsOrEq s j i = true) : i = j := by
  simp only [beatsOrEq, decide_eq_true_eq] at h g
  omega

private theorem ranked_sorted (s : Array Int) :
    (rankedIds s).Pairwise (fun i j => beatsOrEq s i j = true) := by
  apply List.pairwise_mergeSort
  · intro a b c
    simp only [beatsOrEq, decide_eq_true_eq]
    omega
  · intro a b
    simp only [Bool.or_eq_true, beatsOrEq, decide_eq_true_eq]
    omega

/-- In a sorted list without duplicates, exactly the first j+1 IDs beat or tie ID j. -/
private theorem count_rank (s : Array Int) {ids : List Nat}
    (ord : ids.Pairwise (fun i j => beatsOrEq s i j = true)) (nd : ids.Nodup)
    (j : Nat) (hj : j < ids.length) :
    ids.countP (fun i => beatsOrEq s i ids[j]) = j + 1 := by
  induction ids generalizing j with
  | nil => simp at hj
  | cons a ids ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.countP_cons, beats_refl, ↓reduceIte]
      have empty : ids.countP (fun i => beatsOrEq s i a) = 0 :=
        List.countP_eq_zero.mpr fun i hi h => fresh (beats_antisymm s (head i hi) h ▸ hi)
      rw [empty]
    | succ j =>
      have lt := Nat.lt_of_succ_lt_succ hj
      have wins := head ids[j] (List.getElem_mem lt)
      simp only [List.getElem_cons_succ, List.countP_cons, wins, ↓reduceIte, ih tail uniq j lt]

private theorem rank_at (s : Array Int) {p j : Nat} (pos : (rankedIds s)[j]? = some p) :
    p < s.size ∧ (List.range s.size).countP (fun i => beatsOrEq s i p) = j + 1 := by
  have perm : (rankedIds s).Perm (List.range s.size) := List.mergeSort_perm _ _
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp pos
  refine ⟨List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj)), ?_⟩
  rw [← perm.countP_eq]
  exact count_rank s (ranked_sorted s) (perm.symm.nodup List.nodup_range) j hj

private theorem scan_spec (s : Array Int) (m : Array Bool) (p k n c : Nat) :
    scanTopK s m p k n c = true ↔
      (∀ i < n, m.getD i false = beatsOrEq s i p) ∧
      c + (List.range n).countP (fun i => beatsOrEq s i p) = k := by
  induction n generalizing c with
  | zero => simp [scanTopK]
  | succ n ih =>
    rw [scanTopK, Nat.forall_lt_succ_right, List.range_succ, List.countP_append,
        List.countP_singleton]
    by_cases h : m.getD n false = beatsOrEq s n p
    · simp only [h, beq_self_eq_true, ↓reduceIte, ih, and_true]
      rw [Nat.add_right_comm, Nat.add_assoc]
    · simp only [beq_iff_eq, h, ↓reduceIte, and_false, false_and, Bool.false_eq_true]

private theorem check_spec (s : Array Int) (m : Array Bool) (p k : Nat) :
    checkTopK s m p k = true ↔
      p < s.size ∧ (List.range s.size).countP (fun i => beatsOrEq s i p) = k ∧
      m = thresholdMask s p := by
  simp only [checkTopK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, scan_spec, Nat.zero_add]
  constructor
  · rintro ⟨⟨⟨len, hp⟩, _⟩, bits, count⟩
    refine ⟨hp, count, Array.ext (by simpa [thresholdMask] using len) ?_⟩
    intro i hi _
    simp only [thresholdMask, Array.getElem_ofFn]
    rw [Array.getElem_eq_getD false]
    exact bits i (len ▸ hi)
  · rintro ⟨hp, count, rfl⟩
    have bits (i : Nat) (hi : i < s.size) :
        (thresholdMask s p).getD i false = beatsOrEq s i p := by
      simp [thresholdMask, hi]
    exact ⟨⟨⟨Array.size_ofFn, hp⟩, (bits _ hp).trans (beats_refl s p)⟩, bits, count⟩

/-- Certification determines both the entire mask and the unique threshold ID. -/
theorem checkTopK_iff_ranked (scores : Array Int) (mask : Array Bool) (pivotIdx k : Nat) :
    checkTopK scores mask pivotIdx k = true ↔
      0 < k ∧ k ≤ scores.size ∧ (rankedIds scores)[k - 1]? = some pivotIdx ∧
      mask = stableTopK scores k := by
  rw [check_spec]
  constructor
  · rintro ⟨hp, count, rfl⟩
    have mem : pivotIdx ∈ rankedIds scores :=
      List.mem_mergeSort.mpr (List.mem_range.mpr hp)
    obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp mem
    have rank := (rank_at scores pos).2
    have bound : j < scores.size := by
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp pos
      simpa [rankedIds] using lt
    have valid : 0 < k ∧ k ≤ scores.size := by omega
    have last : (rankedIds scores)[k - 1]? = some pivotIdx := by
      rw [show k - 1 = j by omega, pos]
    refine ⟨valid.1, valid.2, last, ?_⟩
    rw [stableTopK, ite_eq_left valid, last]
    rfl
  · rintro ⟨hk, hn, last, rfl⟩
    obtain ⟨hp, count⟩ := rank_at scores last
    refine ⟨hp, count.trans (by omega), ?_⟩
    rw [stableTopK, ite_eq_left ⟨hk, hn⟩, last]
    rfl

/-- An honest opening exists exactly for the canonical stable selection at a valid k. -/
theorem checkTopK_iff_stableTopK (scores : Array Int) (mask : Array Bool) (k : Nat) :
    (∃ pivotIdx, checkTopK scores mask pivotIdx k = true) ↔
      0 < k ∧ k ≤ scores.size ∧ mask = stableTopK scores k := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨hk, hn, _, hm⟩ := (checkTopK_iff_ranked scores mask p k).mp h
    exact ⟨hk, hn, hm⟩
  · rintro ⟨hk, hn, hm⟩
    have h : k - 1 < (rankedIds scores).length := by
      simp only [rankedIds, List.length_mergeSort, List.length_range]
      omega
    exact ⟨_, (checkTopK_iff_ranked scores mask _ k).mpr
      ⟨hk, hn, List.getElem?_eq_getElem h, hm⟩⟩

/-- Independent characterization of the reference mask by sorted position alone.
For valid k it marks exactly the first k entries of the sorted permutation. -/
theorem stableTopK_at_rank (scores : Array Int) (k : Nat) (j : Fin (rankedIds scores).length) :
    (stableTopK scores k).getD (rankedIds scores)[j.val] false = true ↔
      j.val < k ∧ k ≤ scores.size := by
  have len : (rankedIds scores).length = scores.size := by simp [rankedIds]
  have hi := (rank_at scores (List.getElem?_eq_getElem j.isLt)).1
  rw [stableTopK]
  split
  · rename_i valid
    have hp : k - 1 < (rankedIds scores).length := by omega
    have ord := List.pairwise_iff_getElem.mp (ranked_sorted scores)
    simp only [List.getElem?_eq_getElem hp, Option.getD_some, thresholdMask,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi]
    constructor
    · intro wins
      refine ⟨?_, valid.2⟩
      apply Nat.lt_of_not_ge
      intro loser
      have back := ord (k-1) j.val hp j.isLt (by omega)
      have eq := beats_antisymm scores wins back
      have perm : (rankedIds scores).Perm (List.range scores.size) := List.mergeSort_perm _ _
      have nd := perm.symm.nodup List.nodup_range
      have := List.nodup_iff_eq_of_getElem_eq.mp nd _ _ j.isLt hp eq
      omega
    · rintro ⟨lt, _⟩
      rcases Nat.lt_or_eq_of_le (show j.val ≤ k - 1 by omega) with h|h
      · exact ord _ _ j.isLt hp h
      · simp only [← h, beats_refl]
  · rename_i invalid
    simp [hi]
    omega

/-- A tie spanning the cutoff. The higher ID cannot replace ID 1 or serve as pivot. -/
theorem mixed_score_tie :
    checkTopK #[-2, -1, 4, -1] #[false, true, true, false] 1 2 = true ∧
    checkTopK #[-2, -1, 4, -1] #[false, false, true, true] 3 2 = false ∧
    checkTopK #[-2, -1, 4, -1] #[false, true, true, false] 2 2 = false := by
  decide

/-- On constant scores the first k IDs win, even across the tie at k and k+1. -/
theorem checkTopK_all_ties (n k : Nat) (v : Int) (h : 0 < k ∧ k ≤ n) :
    checkTopK (Array.replicate n v)
      (Array.ofFn fun i : Fin n => decide (i.val < k)) (k - 1) k = true := by
  let s := Array.replicate n v
  have size : s.size = n := Array.size_replicate
  have hk : k - 1 < n := by omega
  have cmp (i j : Nat) (hi : i < n) (hj : j < n) :
      beatsOrEq s i j = decide (i ≤ j) := by
    simp [beatsOrEq, s, hi, hj]
  have sorted : rankedIds s = List.range n := by
    rw [rankedIds, size]
    apply List.mergeSort_of_pairwise
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_range] at hi hj
    rw [List.getElem_range, List.getElem_range, cmp i j hi hj]
    exact decide_eq_true (Nat.le_of_lt hij)
  have last : (rankedIds s)[k - 1]? = some (k - 1) := by
    rw [sorted, List.getElem?_eq_getElem (by simpa using hk), List.getElem_range]
  have valid : 0 < k ∧ k ≤ s.size := size.symm ▸ h
  apply (checkTopK_iff_ranked s _ _ _).mpr
  refine ⟨valid.1, valid.2, last, ?_⟩
  rw [stableTopK, ite_eq_left valid, last]
  apply Array.ext (by simp only [thresholdMask, Array.size_ofFn, size])
  intro i hi _
  simp only [Array.size_ofFn] at hi
  simp only [thresholdMask, Array.getElem_ofFn, Option.getD_some, cmp i _ hi hk]
  exact decide_eq_decide.mpr (by omega)

theorem moe_equal_scores :
    checkTopK (Array.replicate 256 0)
      (Array.ofFn fun i : Fin 256 => decide (i.val < 8)) 7 8 = true := by
  exact checkTopK_all_ties 256 8 0 (by decide)

theorem qsa_equal_scores :
    checkTopK (Array.replicate 32768 0)
      (Array.ofFn fun i : Fin 32768 => decide (i.val < 512)) 511 512 = true := by
  exact checkTopK_all_ties 32768 512 0 (by decide)

end Aurora.Proof.OcpMxfp4AndTopK

