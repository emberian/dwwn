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

/-- Exact two-sided equivalence between `checkTopK` and `RoutingExact`: no valid stable
top-`k` route is rejected, and any malformed count, wrong pivot, or unstable tie-break
is rejected (`checkTopK = false`). -/
theorem checkTopK_iff_routingExact (scores : Array Int) (mask : Array Bool) (p k : Nat) :
    checkTopK scores mask p k = true ↔ RoutingExact scores mask p k :=
  ⟨routing_exact scores mask p k, fun h =>
    (checkTopK_iff_ranked scores mask p k).mpr ⟨h.positive, h.bound, h.rank, h.stable⟩⟩

theorem checkTopK_eq_false_iff_not_routingExact (scores : Array Int) (mask : Array Bool)
    (p k : Nat) :
    checkTopK scores mask p k = false ↔ ¬ RoutingExact scores mask p k := by
  rw [← Bool.not_eq_true, not_congr (checkTopK_iff_routingExact scores mask p k)]

/-- Every selected expert strictly beats the pivot score or ties the pivot at an equal-or-lower
expert index (`i.val ≤ p`), while every unselected expert strictly loses to the pivot score or
ties the pivot at a strictly higher expert index (`p < j.val`). -/
theorem RoutingExact.tie_break_order {scores : Array Int} {mask : Array Bool} {p k : Nat}
    (h : RoutingExact scores mask p k) :
    (∀ i ∈ selected scores.size mask,
      scores.getD p 0 < scores.getD i.val 0 ∨
        (scores.getD i.val 0 = scores.getD p 0 ∧ i.val ≤ p)) ∧
    (∀ j : Fin scores.size, j ∉ selected scores.size mask →
      scores.getD j.val 0 < scores.getD p 0 ∨
        (scores.getD j.val 0 = scores.getD p 0 ∧ p < j.val)) := by
  have bitOf (j : Fin scores.size) : mask.getD j.val false = beatsOrEq scores j.val p := by
    rw [h.stable, stableTopK, ite_eq_left ⟨h.positive, h.bound⟩, h.rank]
    simp only [Option.getD_some, thresholdMask, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, dite_eq_left j.isLt]
  refine ⟨?_, ?_⟩
  · intro i hi
    have onBit : mask.getD i.val false = true := (List.mem_filter.mp hi).2
    rw [bitOf i, beatsOrEq, decide_eq_true_eq] at onBit
    exact onBit
  · intro j hj
    have offBit : mask.getD j.val false ≠ true :=
      fun hm => hj (List.mem_filter.mpr ⟨List.mem_finRange j, hm⟩)
    rw [bitOf j, beatsOrEq] at offBit
    have hNot : ¬ (scores.getD p 0 < scores.getD j.val 0 ∨
        (scores.getD j.val 0 = scores.getD p 0 ∧ j.val ≤ p)) :=
      fun hor => offBit (decide_eq_true hor)
    omega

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

/-- Any distinct slot indices `< 2 ^ circuitDepth k` (including unused slots `slot ≥ k`)
have suffix-disjoint subcubes in `{0,1}^(v + circuitDepth k)`. -/
theorem activeSegment_disjoint_of_ne (v k i j : Nat)
    (hi : i < 2 ^ circuitDepth k) (hj : j < 2 ^ circuitDepth k) (hne : i ≠ j) :
    suffixesDisjoint (activeSegment v k i).suffix (activeSegment v k j).suffix = true := by
  apply equal_width_diverge
  · simp only [List.length_reverse, Array.length_toList, activeSegment, Array.size_ofFn]
  intro eq
  have aeq := Array.toList_inj.mp (List.reverse_inj.mp eq)
  obtain ⟨x, hx⟩ := cubeIndex_surjective i hi
  obtain ⟨y, hy⟩ := cubeIndex_surjective j hj
  have xy : x = y := by
    funext b
    have eqAt := congrArg (fun s : Array Bool => s[b.val]?) aeq
    simp only [activeSegment, Array.getElem?_ofFn, dite_eq_left b.isLt, Option.some.injEq,
      ← hx, ← hy, cubeIndex, testBitNat_toNatBits] at eqAt
    exact eqAt
  exact hne (hx.symm.trans ((congrArg cubeIndex xy).trans hy))

/-- Out-of-range slot indices in `activeTables` read `C.zero` identically, and in-range slots read
`C.zero` on all padding indices `(rows ids[s]).size ≤ toNatBits x`. -/
theorem activeTables_zero_outside (C : CommRingModel R) (ids : List (Fin e))
    (rows : Fin e → Array R) (v : Nat) :
    (∀ slot, ids.length ≤ slot → ∀ x : Fin v → Bool, activeTables C ids rows slot v x = C.zero) ∧
    (∀ (s : Nat) (hs : s < ids.length) (x : Fin v → Bool),
      (rows ids[s]).size ≤ toNatBits x → activeTables C ids rows s v x = C.zero) := by
  refine ⟨?_, ?_⟩
  · intro slot hge x
    simp [activeTables, List.getElem?_eq_none hge]
  · intro s hs x hpad
    rw [activeTables_at C ids rows s hs v]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hpad]

private theorem packMosaicSegmentsAux_append_zero (C : CommRingModel R) (ℓ : Nat)
    (tables : Nat → (v : Nat) → (Fin v → Bool) → R) (seg : MosaicSegmentSpec) :
    ∀ (idx : Nat) (segs : List MosaicSegmentSpec) (x : Fin ℓ → Bool),
      (∀ t ≥ idx + segs.length, ∀ w y, tables t w y = C.zero) →
      packMosaicSegmentsAux C ℓ tables idx (segs ++ [seg]) x =
        packMosaicSegmentsAux C ℓ tables idx segs x
  | idx, [], x, hZero => by
    simp only [List.nil_append, packMosaicSegmentsAux]
    rw [hZero idx (by simp)]
    cases matchesSuffix seg x <;> rfl
  | idx, s :: rest, x, hZero => by
    simp only [List.cons_append, packMosaicSegmentsAux]
    cases matchesSuffix s x
    · exact packMosaicSegmentsAux_append_zero C ℓ tables seg (idx + 1) rest x (fun t ht =>
        hZero t (by simp only [List.length_cons] at ht ⊢; omega))
    · rfl

private theorem mle_const_zero (C : CommRingModel R) {v : Nat} (pt : Fin v → R) :
    mle C (fun _ : Fin v → Bool => C.zero) pt = C.zero := by
  have hZeroCube : ∀ n, cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cubeSum1, ih, C.add_zero]
  rw [mle_eq_cubeSum1]
  exact (congrArg (cubeSum1 C) (funext fun _ => C.mul_zero _)).trans (hZeroCube v)

/-- An unused slot `k ≤ slot < 2 ^ circuitDepth k` of `activeLayout v k` reads zero at every Boolean
vertex of its subcube, and its lifted multilinear extension is zero at every point of `R^v`. -/
theorem activeLift_unused_slot_zero (C : CommRingModel R) (v k slot : Nat)
    (tables : Nat → (w : Nat) → (Fin w → Bool) → R)
    (hge : k ≤ slot) (hlt : slot < 2 ^ circuitDepth k) :
    (∀ y : Fin v → Bool,
      packMosaicTable C (activeLayout v k) tables
        (liftPointWithSuffix false (activeLayout v k).ambientVars v y
          (activeSegment v k slot).suffix) = C.zero) ∧
    (∀ ri : Array R, ri.size = v →
      mle C (packMosaicTable C (activeLayout v k) tables)
        (liftMosaicEvalPoint C (activeLayout v k).ambientVars (activeSegment v k slot) ri) =
        C.zero) := by
  let extSegs : Array MosaicSegmentSpec := (activeLayout v k).segments.push (activeSegment v k slot)
  let extLayout : MosaicSubcubeLayout := ⟨v + circuitDepth k, extSegs⟩
  let extTables : Nat → (w : Nat) → (Fin w → Bool) → R :=
    fun idx w y => if idx < k then tables idx w y else C.zero
  have hExtValid : checkDisjointMosaic extLayout = true := by
    simp only [checkDisjointMosaic, extLayout, extSegs, activeLayout, Array.toList_push,
      Array.toList_ofFn, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
        simp [activeSegment]
      · obtain rfl := List.mem_singleton.mp h2
        simp [activeSegment]
    · apply suffix_check
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb hab
      let ls := List.ofFn (fun i : Fin k => activeSegment v k i.val) ++ [activeSegment v k slot]
      change a < ls.length at ha
      change b < ls.length at hb
      have hLenL : (List.ofFn (fun i : Fin k => activeSegment v k i.val)).length = k :=
        List.length_ofFn
      have hLenAll : ls.length = k + 1 := by
        dsimp [ls]; rw [List.length_append, hLenL, List.length_singleton]
      by_cases hbLt : b < k
      · have haLt : a < k := Nat.lt_trans hab hbLt
        have hGetA : ls[a] = activeSegment v k a := by
          dsimp [ls]; rw [List.getElem_append_left (by rw [hLenL]; exact haLt), List.getElem_ofFn]
        have hGetB : ls[b] = activeSegment v k b := by
          dsimp [ls]; rw [List.getElem_append_left (by rw [hLenL]; exact hbLt), List.getElem_ofFn]
        rw [hGetA, hGetB]
        exact slot_separated v k a b haLt hbLt hab
      · have hbEq : b = k := by omega
        have haLt : a < k := by omega
        have hGetA : ls[a] = activeSegment v k a := by
          dsimp [ls]; rw [List.getElem_append_left (by rw [hLenL]; exact haLt), List.getElem_ofFn]
        have hGetB : ls[b] = activeSegment v k slot := by
          subst hbEq; dsimp [ls]
          rw [List.getElem_append_right (Nat.le_of_eq hLenL)]
          simp
        rw [hGetA, hGetB]
        exact activeSegment_disjoint_of_ne v k a slot
          (Nat.lt_of_lt_of_le haLt (circuitDepth_fits k)) hlt (by omega)
  have hTableAgree : packMosaicTable C extLayout extTables =
      packMosaicTable C (activeLayout v k) tables := by
    have hBase : ∀ (idx : Nat) (segs : List MosaicSegmentSpec) (x : Fin (v + circuitDepth k) → Bool),
        idx + segs.length ≤ k →
        packMosaicSegmentsAux C (v + circuitDepth k) extTables idx segs x =
          packMosaicSegmentsAux C (v + circuitDepth k) tables idx segs x := by
      intro idx segs x hBnd
      induction segs generalizing idx with
      | nil => rfl
      | cons s rest ih =>
        simp only [List.length_cons] at hBnd
        simp only [packMosaicSegmentsAux]
        cases matchesSuffix s x
        · exact ih (idx + 1) (by omega)
        · have hLt : idx < k := by omega
          simp [extTables, hLt]
    funext x
    unfold packMosaicTable
    dsimp only [extLayout, extSegs, activeLayout]
    rw [Array.toList_push,
        packMosaicSegmentsAux_append_zero C (v + circuitDepth k) extTables (activeSegment v k slot)
          0 _ x (fun t ht => by
            simp only [Array.length_toList, Array.size_ofFn, Nat.zero_add] at ht
            have hNot : ¬ (t < k) := by omega
            simp [extTables, hNot]),
        hBase 0 _ x (by simp)]
  have hSegK : k < extLayout.segments.size := by
    simp [extLayout, extSegs, activeLayout]
  have hAtK : extLayout.segments[k]'hSegK = activeSegment v k slot := by
    simp [extLayout, extSegs, activeLayout, Array.getElem_push]
  have hLiftZero : ∀ ri : Array R, ri.size = v →
      mle C (packMosaicTable C (activeLayout v k) tables)
        (liftMosaicEvalPoint C (activeLayout v k).ambientVars (activeSegment v k slot) ri) =
        C.zero := by
    intro ri hri
    rw [← hTableAgree]
    have h := mosaic_subcube_lift_exact C extLayout hExtValid extTables k hSegK ri
      (by rw [hAtK]; exact hri)
    dsimp only at h
    have hNotLt : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hAtK, extTables, hNotLt, ↓reduceIte] at h
    exact h.trans (mle_const_zero C _)
  refine ⟨?_, hLiftZero⟩
  intro y
  let ri : Array R := Array.ofFn (fun i : Fin v => C.ofBool (y i))
  have hPt : liftMosaicEvalPoint C (activeLayout v k).ambientVars (activeSegment v k slot) ri =
      C.ofBoolVec (liftPointWithSuffix false (activeLayout v k).ambientVars v y
        (activeSegment v k slot).suffix) := by
    funext j
    unfold liftMosaicEvalPoint liftPointWithSuffix CommRingModel.ofBoolVec
    have hSz : ri.size = v := Array.size_ofFn
    rw [hSz]
    by_cases hj : j.val < v
    · simp [hj, ri, Array.getD_eq_getD_getElem?]
    · simp [hj]
  have hEval := hLiftZero ri Array.size_ofFn
  rw [hPt, mle_agrees_on_bool] at hEval
  exact hEval

end Aurora.Exec.CatgradMosaicMxfp4

end
