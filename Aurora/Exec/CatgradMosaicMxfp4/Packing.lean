module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MosaicHolography
public import Aurora.Proof.SableMoeBlock

set_option autoImplicit false

public section

namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.MosaicHolography Aurora.Proof.ProvableCircuit
open Aurora.Proof.MoeFold Aurora.Proof.OcpMxfp4AndTopK Aurora.Proof.SableMoeBlock

/-! ## Stable routing and sparse dispatch (Sable §6.6)

The pivot determines membership, including ties. The slot number used by
Mosaic is the rank in the filtered list of expert IDs, independent of the
order in which workers complete their contributions.
-/

private theorem scan_population (scores : Array Int) (mask : Array Bool) (p k n c : Nat)
    (ok : scanTopK scores mask p k n c = true) :
    c + (List.range n).countP (fun j => mask.getD j false) = k := by
  induction n generalizing c with
  | zero => simpa [scanTopK] using ok
  | succ n ih =>
    rw [scanTopK] at ok
    dsimp only at ok
    split at ok
    · have h := ih _ ok
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      omega
    · contradiction

private theorem activeSum_perm {R : Type} {e : Nat} (C : CommRingModel R)
    (gate out : Fin e → R) {as bs : List (Fin e)} (perm : as.Perm bs) :
    moeActiveSum C gate out as = moeActiveSum C gate out bs := by
  induction perm with
  | nil => rfl
  | cons a _ ih => rw [moeActiveSum, moeActiveSum, ih]
  | swap a b l =>
    simp only [moeActiveSum]
    rw [← C.add_assoc, C.add_comm (C.mul (gate b) (out b)), C.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem selected_merge {R : Type} (C : CommRingModel R)
    (scores : Array Int) (mask : Array Bool) (p k : Nat)
    (ok : checkTopK scores mask p k = true)
    (gate out : Fin scores.size → R) (ids : List (Fin scores.size))
    (perm : ids.Perm (selected scores.size mask)) :
    moeActiveSum C gate out ids =
      moeFullSum C (fun j => if (stableTopK scores k).getD j.val false then gate j else C.zero)
        out := by
  rw [activeSum_perm C gate out perm]
  let gated := fun j : Fin scores.size => if mask.getD j.val false then gate j else C.zero
  have agree : ∀ xs : List (Fin scores.size), (∀ j ∈ xs, mask.getD j.val false = true) →
      moeActiveSum C gated out xs = moeActiveSum C gate out xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons j js ih =>
      intro h
      rw [moeActiveSum, moeActiveSum, ih (fun i hi => h i (List.mem_cons_of_mem j hi)),
        show gated j = gate j from ite_eq_left (h j List.mem_cons_self)]
  have run : checkedMoeSum C scores mask p k gate out =
      some (moeActiveSum C gate out (selected scores.size mask)) := by
    rw [checkedMoeSum, ite_eq_left ok]
    exact congrArg some (agree (selected scores.size mask) (fun _ hj => (List.mem_filter.mp hj).2))
  exact ((checkedMoeSum_iff C scores mask p k gate out _).mp run).2.2.2.2.symm

/-- Both the checked cardinality and the support used by the expert gather.
Any permutation of these slots gives the stable dense masked sum. -/
structure RoutingExact (scores : Array Int) (mask : Array Bool) (p k : Nat) : Prop where
  positive : 0 < k
  bound : k ≤ scores.size
  pivot : p < scores.size
  rank : (rankedIds scores)[k - 1]? = some p
  stable : mask = stableTopK scores k
  count : (selected scores.size mask).length = k
  unique : (selected scores.size mask).Nodup
  threshold : ∀ j : Fin scores.size, j ∉ selected scores.size mask →
    scores.getD j.val 0 ≤ scores.getD p 0
  merge : ∀ {R : Type} (C : CommRingModel R) (gate out : Fin scores.size → R)
    (ids : List (Fin scores.size)), ids.Perm (selected scores.size mask) →
    moeActiveSum C gate out ids =
      moeFullSum C (fun j => if (stableTopK scores k).getD j.val false then gate j else C.zero) out

theorem routing_exact (scores : Array Int) (mask : Array Bool) (p k : Nat)
    (ok : checkTopK scores mask p k = true) : RoutingExact scores mask p k := by
  obtain ⟨hk, he, hr, hm⟩ := (checkTopK_iff_ranked _ _ _ _).mp ok
  obtain ⟨pre, scan⟩ := Bool.and_eq_true_iff.mp ok
  have hp : p < scores.size :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).2
  refine ⟨hk, he, hp, hr, hm, ?_,
    (List.nodup_finRange scores.size).filter (fun j : Fin scores.size => mask.getD j.val false), ?_,
    fun {_} C => selected_merge C scores mask p k ok⟩
  · have pop := scan_population scores mask p k scores.size 0 scan
    have ids : (List.finRange scores.size).map Fin.val = List.range scores.size := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
    rw [Nat.zero_add, ← ids, List.countP_map] at pop
    rw [selected, ← List.countP_eq_length_filter]
    exact pop
  · intro j hj
    have off : mask.getD j.val false ≠ true :=
      fun h => hj (List.mem_filter.mpr ⟨List.mem_finRange j, h⟩)
    have bit : mask.getD j.val false = beatsOrEq scores j.val p := by
      rw [hm, stableTopK, ite_eq_left ⟨hk, he⟩, hr]
      simp only [Option.getD_some, thresholdMask, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, dite_eq_left j.isLt]
    rw [bit, beatsOrEq] at off
    exact Int.le_of_not_gt (fun h => off (decide_eq_true (.inl h)))

/-! ## Equal-size Mosaic subcubes (Magnetar §5.2, Eq. 4)

Low bits index the tile. High bits encode a slot in the smallest cube
containing k slots. Unused suffixes have no segment and therefore read zero.
-/

@[expose] def activeSegment (v k i : Nat) : MosaicSegmentSpec :=
  ⟨v, Array.ofFn fun b : Fin (circuitDepth k) => testBitNat i b.val⟩

@[expose] def activeLayout (v k : Nat) : MosaicSubcubeLayout :=
  ⟨v + circuitDepth k, Array.ofFn fun i : Fin k => activeSegment v k i.val⟩

theorem activeLayout_size (v k : Nat) : (activeLayout v k).segments.size = k :=
  Array.size_ofFn

theorem activeLayout_at (v k i : Nat) (hi : i < k) :
    (activeLayout v k).segments[i]? = some (activeSegment v k i) := by
  simp only [activeLayout, Array.getElem?_ofFn, dite_eq_left hi]

private theorem equal_width_diverge (a b : List Bool) (len : a.length = b.length)
    (ne : a ≠ b) : revSuffixesDiverge a b = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact False.elim (ne rfl)
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [revSuffixesDiverge, Bool.or_eq_true]
      by_cases e : x = y
      · subst y
        exact .inr (ih ys (Nat.succ.inj len) (fun h => ne (congrArg (x :: ·) h)))
      · exact .inl (bne_iff_ne.mpr e)

private theorem slot_separated (v k i j : Nat) (hi : i < k) (hj : j < k) (lt : i < j) :
    suffixesDisjoint (activeSegment v k i).suffix (activeSegment v k j).suffix = true := by
  apply equal_width_diverge
  · simp only [List.length_reverse, Array.length_toList, activeSegment, Array.size_ofFn]
  intro eq
  have aeq := Array.toList_inj.mp (List.reverse_inj.mp eq)
  obtain ⟨x, hx⟩ := cubeIndex_surjective i (Nat.lt_of_lt_of_le hi (circuitDepth_fits k))
  obtain ⟨y, hy⟩ := cubeIndex_surjective j (Nat.lt_of_lt_of_le hj (circuitDepth_fits k))
  have xy : x = y := by
    funext b
    have eqAt := congrArg (fun s : Array Bool => s[b.val]?) aeq
    simp only [activeSegment, Array.getElem?_ofFn, dite_eq_left b.isLt, Option.some.injEq,
      ← hx, ← hy, cubeIndex, testBitNat_toNatBits] at eqAt
    exact eqAt
  exact Nat.ne_of_lt lt (hx.symm.trans ((congrArg cubeIndex xy).trans hy))

private theorem suffix_check (segs : List MosaicSegmentSpec)
    (ok : segs.Pairwise fun a b => suffixesDisjoint a.suffix b.suffix = true) :
    pairwiseSuffixDisjoint segs = true := by
  induction segs with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr head, ih tail⟩

theorem activeLayout_valid (v k : Nat) : checkDisjointMosaic (activeLayout v k) = true := by
  simp only [checkDisjointMosaic, activeLayout, Array.toList_ofFn, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    simp [activeSegment]
  · apply suffix_check
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact slot_separated v k i j hi hj lt

/-- Count words in the entire padded table, including the unused suffixes. -/
theorem activeLayout_words (v k : Nat) (hk : 0 < k) :
    2 ^ (activeLayout v k).ambientVars = 2 ^ v * 2 ^ circuitDepth k ∧
    2 ^ v * k ≤ 2 ^ (activeLayout v k).ambientVars ∧
    2 ^ (activeLayout v k).ambientVars < 2 ^ v * (2 * k) := by
  have upper : 2 ^ circuitDepth k < 2 * k := by
    cases hd : circuitDepth k with
    | zero => rw [Nat.pow_zero]; omega
    | succ n =>
      have small : 2 ^ n < k := Nat.lt_of_not_ge fun h => by
        have := circuitDepth_minimal h
        omega
      rw [Nat.pow_succ]
      omega
  rw [show 2 ^ (activeLayout v k).ambientVars = 2 ^ v * 2 ^ circuitDepth k from
    Nat.pow_add 2 v (circuitDepth k)]
  exact ⟨rfl, Nat.mul_le_mul_left _ (circuitDepth_fits k),
    Nat.mul_lt_mul_of_pos_left upper (Nat.two_pow_pos _)⟩

variable {R : Type} {e : Nat}

/-- Gather each selected ID once. The resulting table addresses the gathered
array by slot, never by the original expert number. -/
@[expose] def activeTables (C : CommRingModel R) (ids : List (Fin e))
    (rows : Fin e → Array R) : Nat → (v : Nat) → (Fin v → Bool) → R :=
  let gathered := (ids.map rows).toArray
  fun i _ x => (gathered[i]?.getD #[]).getD (toNatBits x) C.zero

theorem activeTables_at (C : CommRingModel R) (ids : List (Fin e)) (rows : Fin e → Array R)
    (i : Nat) (hi : i < ids.length) (v : Nat) :
    activeTables C ids rows i v = fun x => (rows ids[i]).getD (toNatBits x) C.zero := by
  simp only [activeTables, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

theorem activeTables_congr (C : CommRingModel R) (ids : List (Fin e))
    (a b : Fin e → Array R) (same : ∀ j ∈ ids, a j = b j) :
    activeTables C ids a = activeTables C ids b := by
  unfold activeTables
  rw [show ids.map a = ids.map b from List.map_congr_left same]

theorem activeLift (C : CommRingModel R) (v k : Nat) (ids : List (Fin e))
    (rows : Fin e → Array R) (hlen : ids.length = k) (i : Nat) (hi : i < ids.length)
    (ri : Array R) (hr : ri.size = v) :
    mle C (packMosaicTable C (activeLayout v k) (activeTables C ids rows))
      (liftMosaicEvalPoint C (activeLayout v k).ambientVars (activeSegment v k i) ri) =
    mle C (fun x : Fin v → Bool => (rows ids[i]).getD (toNatBits x) C.zero)
      (vecOfArray C v ri) := by
  have hik : i < k := hlen ▸ hi
  have his : i < (activeLayout v k).segments.size := by rw [activeLayout_size]; exact hik
  have seg : (activeLayout v k).segments[i] = activeSegment v k i :=
    Option.some.inj ((Array.getElem?_eq_getElem his).symm.trans (activeLayout_at v k i hik))
  have h := mosaic_subcube_lift_exact C (activeLayout v k) (activeLayout_valid v k)
    (activeTables C ids rows) i his ri (by rw [seg]; exact hr)
  dsimp only at h
  rw [seg, activeTables_at C ids rows i hi] at h
  exact h

end Aurora.Exec.CatgradMosaicMxfp4

end
