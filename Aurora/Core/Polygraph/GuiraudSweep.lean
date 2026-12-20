module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudPorts
import Std.Data.HashMap.Lemmas

/-!
# Cached current and demand sweeps

In Guiraud §5 the heat of each box consumes the currents from its prefix
and the loads from its suffix. Record only that box's input currents on
a stack. While popping the stack, charge the box *before* clearing its
outputs and accumulating all input contributions.

Each pass visits each box once. Work is linear in boxes, port occurrences
and stored row/heat coefficients, assuming unit-cost arithmetic, constant
time boundary reads and amortized constant time hash-table operations.
Only per-box snapshots survive the forward pass. Keeping the whole table
at every cut would defeat in-place updates.
-/

public section
namespace Aurora.Core.Polygraph

@[expose] def guiraudBiBoxesHeat (x y : Wires) : List PolyOpBox → Nat
  | [] => 0
  | b::bs =>
    boxHeat x (propagateDemands y bs) b + guiraudBiBoxesHeat (stepCurrents x b) y bs

theorem propagateCurrents_append (x : Wires) (bs cs : List PolyOpBox) :
    propagateCurrents x (bs ++ cs) = propagateCurrents (propagateCurrents x bs) cs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b _ ih => exact ih (stepCurrents x b)

theorem propagateDemands_append (y : Wires) (bs cs : List PolyOpBox) :
    propagateDemands y (bs ++ cs) = propagateDemands (propagateDemands y cs) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, propagateDemands, ih]

/-- Sequential composition, Guiraud §5. -/
theorem guiraudBiBoxesHeat_append (x y : Wires) (bs cs : List PolyOpBox) :
    guiraudBiBoxesHeat x y (bs ++ cs) =
      guiraudBiBoxesHeat x (propagateDemands y cs) bs +
      guiraudBiBoxesHeat (propagateCurrents x bs) y cs := by
  induction bs generalizing x with
  | nil => simp [guiraudBiBoxesHeat, propagateCurrents]
  | cons b bs ih =>
    simp only [List.cons_append, guiraudBiBoxesHeat, propagateCurrents, propagateDemands_append,
      ih (stepCurrents x b), Nat.add_assoc]

/-! ### Monotonicity only on the wires read by the scan -/

private theorem sum_mono {x x' : Wires} (ps : List Nat) (h : ∀ w ∈ ps, x w ≤ x' w) :
    sumListNat (ps.map x) ≤ sumListNat (ps.map x') := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.add_le_add (h p (.head _)) (ih (fun w hw => h w (.tail _ hw)))

private theorem weighted_mono {x x' : Wires} (ps : List Nat) (h : ∀ w ∈ ps, x w ≤ x' w)
    (as : List Nat) : weightedPorts x ps as ≤ weightedPorts x' ps as := by
  induction ps generalizing as with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases as with
    | nil => exact Nat.le_refl _
    | cons a as =>
      exact Nat.add_le_add (Nat.mul_le_mul_left a (h p (.head _))) (ih (fun w hw => h w (.tail _ hw)) as)

private theorem row_mono {x x' : Wires} (ps : List Nat) (h : ∀ w ∈ ps, x w ≤ x' w)
    (rs : List PortRow) (i : Nat) : rowValue x ps rs i ≤ rowValue x' ps rs i := by
  exact Nat.add_le_add_right (weighted_mono ps h _) _

private theorem collect_mono {d d' : Wires} (h : ∀ i, d i ≤ d' i) (w ps i) :
    collectDemand d w ps i ≤ collectDemand d' w ps i := by
  induction ps generalizing i with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [collectDemand]
    apply Nat.add_le_add _ (ih _)
    split
    · exact h _
    · exact Nat.le_refl _

theorem cur_mono {x x' : Wires} (b : PolyOpBox) (h : ∀ w ∈ b.inPorts, x w ≤ x' w)
    (w : Nat) (hw : x w ≤ x' w) : stepCurrents x b w ≤ stepCurrents x' b w := by
  unfold stepCurrents
  split
  · unfold boxOutgoingCurrent
    split
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (sum_mono _ h) _)
    · exact row_mono _ h _ _
  · exact hw

theorem dem_mono {y y' : Wires} (b : PolyOpBox) (h : ∀ w ∈ b.outPorts, y w ≤ y' w)
    (w : Nat) (hw : y w ≤ y' w) : stepDemands y b w ≤ stepDemands y' b w := by
  have hl : (if w ∈ b.outPorts then 0 else y w) ≤ (if w ∈ b.outPorts then 0 else y' w) := by
    split
    · exact Nat.le_refl _
    · exact hw
  unfold stepDemands
  dsimp only
  split
  · apply Nat.add_le_add _ hl
    apply collect_mono
    intro i
    unfold boxIncomingDemand
    split
    · exact Nat.add_le_add_right (sum_mono _ h) _
    · exact row_mono _ h _ _
  · exact hl

private theorem heat_mono {x x' y y' : Wires} (b : PolyOpBox)
    (hx : ∀ w ∈ b.inPorts, x w ≤ x' w) (hy : ∀ w ∈ b.outPorts, y w ≤ y' w) :
    boxHeat x y b ≤ boxHeat x' y' b :=
  by
    unfold boxHeat
    split
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_left (sum_mono _ hx) _)
        (Nat.add_le_add_left (sum_mono _ hy) _))
    · exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (weighted_mono _ hx _) _) (weighted_mono _ hy _))
        (Nat.mul_le_mul (weighted_mono _ hx _) (weighted_mono _ hy _))
    · have hi := weighted_mono _ hx [1]
      have hj := weighted_mono _ hx [0,1]
      have hl := weighted_mono _ hy [0,1]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hl)
        (Nat.mul_le_mul hl hi)) hj

theorem heat_congr {x x' y y' : Wires} (b : PolyOpBox)
    (hx : ∀ w ∈ b.inPorts, x w = x' w) (hy : ∀ w ∈ b.outPorts, y w = y' w) :
    boxHeat x y b = boxHeat x' y' b :=
  Nat.le_antisymm (heat_mono b (fun i h => Nat.le_of_eq (hx i h)) (fun i h => Nat.le_of_eq (hy i h)))
    (heat_mono b (fun i h => Nat.le_of_eq (hx i h).symm) (fun i h => Nat.le_of_eq (hy i h).symm))

theorem propagateCurrents_monotone {c₁ c₂ : Wires} (h : ∀ w, c₁ w ≤ c₂ w) :
    (bs : List PolyOpBox) → ∀ w, propagateCurrents c₁ bs w ≤ propagateCurrents c₂ bs w
  | [], w => h w
  | b::bs, w => propagateCurrents_monotone (fun i => cur_mono b (fun j _ => h j) i (h i)) bs w

private theorem demands_on {y y' : Wires} (bs : List PolyOpBox)
    (h : ∀ b ∈ bs, ∀ w ∈ b.outPorts, y w ≤ y' w) (w : Nat) (hw : y w ≤ y' w) :
    propagateDemands y bs w ≤ propagateDemands y' bs w := by
  induction bs generalizing w with
  | nil => exact hw
  | cons b bs ih =>
    have tailLe := ih (fun c hc => h c (.tail _ hc))
    exact dem_mono b (fun i hi => tailLe i (h b (.head _) i hi)) w (tailLe w hw)

theorem propagateDemands_monotone {d₁ d₂ : Wires} (h : ∀ w, d₁ w ≤ d₂ w)
    (bs : List PolyOpBox) (w : Nat) : propagateDemands d₁ bs w ≤ propagateDemands d₂ bs w :=
  demands_on bs (fun _ _ i _ => h i) w (h w)

theorem guiraudBiBoxesHeat_mono_on (bs : List PolyOpBox) {x x' y y' : Wires}
    (hx : ∀ b ∈ bs, ∀ w ∈ b.inPorts, x w ≤ x' w)
    (hy : ∀ b ∈ bs, ∀ w ∈ b.outPorts, y w ≤ y' w) :
    guiraudBiBoxesHeat x y bs ≤ guiraudBiBoxesHeat x' y' bs := by
  induction bs generalizing x x' with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have tailLe := fun c hc => hy c (List.mem_cons_of_mem b hc)
    exact Nat.add_le_add
      (heat_mono b (hx b (.head _)) (fun i hi => demands_on bs tailLe i (hy b (.head _) i hi)))
      (ih (fun c hc w hw => cur_mono b (hx b (.head _)) w (hx c (.tail _ hc) w hw)) tailLe)

theorem guiraudBiBoxesHeat_monotone {c₁ c₂ d₁ d₂ : Wires}
    (hx : ∀ w, c₁ w ≤ c₂ w) (hy : ∀ w, d₁ w ≤ d₂ w) (bs : List PolyOpBox) :
    guiraudBiBoxesHeat c₁ d₁ bs ≤ guiraudBiBoxesHeat c₂ d₂ bs :=
  guiraudBiBoxesHeat_mono_on bs (fun _ _ w _ => hx w) (fun _ _ w _ => hy w)

theorem guiraudBiBoxesHeat_congr (bs : List HyperBox) (x x' y y' : Wires)
    (hx : ∀ b ∈ bs, ∀ w ∈ b.inPorts, x w = x' w)
    (hy : ∀ b ∈ bs, ∀ w ∈ b.outPorts, y w = y' w) :
    guiraudBiBoxesHeat x y bs = guiraudBiBoxesHeat x' y' bs :=
  Nat.le_antisymm
    (guiraudBiBoxesHeat_mono_on bs (fun b hb w hw => Nat.le_of_eq (hx b hb w hw))
      (fun b hb w hw => Nat.le_of_eq (hy b hb w hw)))
    (guiraudBiBoxesHeat_mono_on bs (fun b hb w hw => Nat.le_of_eq (hx b hb w hw).symm)
      (fun b hb w hw => Nat.le_of_eq (hy b hb w hw).symm))

private abbrev WireCache := Std.HashMap Nat Nat

private def readCache (base : Wires) (m : WireCache) : Wires :=
  fun w => m.getD w (base w)

private theorem readCache_empty (base : Wires) : readCache base ∅ = base := by
  funext w
  simp [readCache]

/-- Right fold retains the first write, exactly the convention of `idxOf`. -/
private def overwrite (m : WireCache) (writes : List (Nat × Nat)) : WireCache :=
  writes.foldr (fun p t => t.insert p.1 p.2) m

private theorem read_overwrite (base : Wires) (m : WireCache) (ports : List Nat)
    (val : Nat → Nat → Nat) (w : Nat) :
    readCache base (overwrite m (ports.mapIdx fun i p => (p, val i p))) w =
      if w ∈ ports then val (ports.idxOf w) w else readCache base m w := by
  induction ports generalizing val with
  | nil => simp [overwrite]
  | cons p ps ih =>
    simp only [List.mapIdx_cons, overwrite, List.foldr_cons, readCache,
      Std.HashMap.getD_insert, List.mem_cons, List.idxOf_cons, beq_iff_eq]
    by_cases h : p = w
    · subst p
      simp
    · simp only [h, Ne.symm h, false_or, ↓reduceIte]
      exact ih (fun i => val (i + 1))

private def accumulate (base : Wires) (m : WireCache) (loads : List (Nat × Nat)) : WireCache :=
  loads.foldr (fun p t => t.insert p.1 (p.2 + readCache base t p.1)) m

private theorem read_accumulate (base : Wires) (m : WireCache) (ports : List Nat)
    (d : Wires) (w start : Nat) :
    readCache base (accumulate base m (ports.mapIdx fun i p => (p, d (start + i)))) w =
      collectDemand d w ports start + readCache base m w := by
  induction ports generalizing start with
  | nil => simp [accumulate, collectDemand]
  | cons p ps ih =>
    have shift : (fun i p : Nat => (p, d (start + (i + 1)))) =
        (fun i p : Nat => (p, d (start + 1 + i))) := by
      funext i p
      rw [Nat.add_comm i 1, Nat.add_assoc]
    simp only [List.mapIdx_cons, shift, Nat.add_zero, collectDemand]
    let rest := accumulate base m (ps.mapIdx fun i p => (p, d (start + 1 + i)))
    change readCache base (rest.insert p (d start + readCache base rest p)) w = _
    have hr : readCache base rest w =
        collectDemand d w ps (start + 1) + readCache base m w := ih _
    by_cases h : p = w
    · subst p
      rw [show readCache base (rest.insert w (d start + readCache base rest w)) w =
        d start + readCache base rest w by simp [readCache]]
      simp only [hr, ↓reduceIte, Nat.add_assoc]
    · rw [show readCache base (rest.insert p (d start + readCache base rest p)) w =
        readCache base rest w by simp [readCache, Std.HashMap.getD_insert, h]]
      simp only [hr, Ne.symm h, ↓reduceIte, Nat.zero_add]

private theorem no_contribution (d : Wires) (w i : Nat) (ps : List Nat) (hw : w ∉ ps) :
    collectDemand d w ps i = 0 := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.ne_and_not_mem_of_not_mem_cons hw
    simp [collectDemand, hp, ih _ hs]

/-- Both the gate's common value and the row table are concrete data.
Returning a function here lets eta expansion defer the common computation
until each individual port read. -/
private structure PortValues where
  table : Array Nat
  fallback : Nat

private def PortValues.atPort (v : PortValues) (i : Nat) : Nat :=
  v.table[i]?.getD v.fallback

private def computeRows (x : Wires) (ports : List Nat) (rows : List PortRow) : PortValues :=
  ⟨rows.toArray.map (fun r => weightedPorts x ports r.weights + r.bias), 0⟩

private theorem computeRows_eq (x : Wires) (ps : List Nat) (rs : List PortRow) (i : Nat) :
    (computeRows x ps rs).atPort i = rowValue x ps rs i := by
  simp only [computeRows, PortValues.atPort, Array.getElem?_map, List.getElem?_toArray, rowValue, List.head?_drop]
  cases rs[i]? <;> cases ps <;> simp [weightedPorts]

private def forwardValues (x : Wires) (b : PolyOpBox) : PortValues :=
  match b.action with
  | .gate => ⟨#[], boxIncomingCurrent x b * b.currentGain⟩
  | .affine f _ => computeRows x b.inPorts f

private def backwardValues (y : Wires) (b : PolyOpBox) : PortValues :=
  match b.action with
  | .gate => ⟨#[], boxOutgoingDemand y b + b.demandBias⟩
  | .affine _ g => computeRows y b.outPorts g

private theorem forwardValues_eq (x : Wires) (b : PolyOpBox) (i : Nat) :
    (forwardValues x b).atPort i = boxOutgoingCurrent x b i := by
  cases h : b.action with
  | gate => simp [forwardValues, boxOutgoingCurrent, h, PortValues.atPort]
  | affine => simp [forwardValues, boxOutgoingCurrent, h, computeRows_eq]

private theorem backwardValues_eq (y : Wires) (b : PolyOpBox) (i : Nat) :
    (backwardValues y b).atPort i = boxIncomingDemand y b i := by
  cases h : b.action with
  | gate => simp [backwardValues, boxIncomingDemand, h, PortValues.atPort]
  | affine => simp [backwardValues, boxIncomingDemand, h, computeRows_eq]

private def advanceCurrent (x : Wires) (m : WireCache) (b : PolyOpBox) : WireCache :=
  let values := forwardValues (readCache x m) b
  let writes := b.outPorts.mapIdx fun i p => (p, values.atPort i)
  overwrite m writes

private def advanceDemand (y : Wires) (m : WireCache) (b : PolyOpBox) : WireCache :=
  let values := backwardValues (readCache y m) b
  let loads := b.inPorts.mapIdx fun i p => (p, values.atPort i)
  let cleared := overwrite m (b.outPorts.mapIdx fun _ p => (p, 0))
  accumulate y cleared loads

private theorem advanceCurrent_eq (x : Wires) (m : WireCache) (b : PolyOpBox) :
    readCache x (advanceCurrent x m b) = stepCurrents (readCache x m) b := by
  funext w
  unfold advanceCurrent
  simp only [forwardValues_eq]
  exact read_overwrite x m b.outPorts (fun i _ => boxOutgoingCurrent (readCache x m) b i) w

private theorem advanceDemand_eq (y : Wires) (m : WireCache) (b : PolyOpBox) :
    readCache y (advanceDemand y m b) = stepDemands (readCache y m) b := by
  funext w
  let d := boxIncomingDemand (readCache y m) b
  let c := overwrite m (b.outPorts.mapIdx fun _ p => (p, 0))
  have clearAt : readCache y c w = if w ∈ b.outPorts then 0 else readCache y m w :=
    read_overwrite y m b.outPorts (fun _ _ => 0) w
  have h := read_accumulate y c b.inPorts d w 0
  simp only [Nat.zero_add, clearAt] at h
  simp only [advanceDemand, backwardValues_eq, stepDemands]
  split
  · exact h
  · rename_i hw
    rw [no_contribution d w 0 _ hw, Nat.zero_add] at h
    exact h

/-- Materialize the local table now. A delayed wire function would keep
the entire prefix alive, forcing a copy at each subsequent insertion. -/
private def inputSnapshot (x : Wires) (b : PolyOpBox) : WireCache :=
  overwrite ∅ (b.inPorts.mapIdx fun _ p => (p, x p))

private theorem inputSnapshot_heat (x y : Wires) (b : PolyOpBox) :
    boxHeat (readCache (fun _ => 0) (inputSnapshot x b)) y b = boxHeat x y b := by
  have h (w : Nat) (hw : w ∈ b.inPorts) : readCache (fun _ => 0) (inputSnapshot x b) w = x w :=
    (read_overwrite (fun _ => 0) ∅ b.inPorts (fun _ p => x p) w).trans (ite_eq_left hw)
  have he := guiraudBiBoxesHeat_congr [b] (readCache (fun _ => 0) (inputSnapshot x b)) x y y
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact h) (fun _ _ _ _ => rfl)
  simpa only [guiraudBiBoxesHeat, propagateDemands, Nat.add_zero] using he

private abbrev HeatStack := List (PolyOpBox × WireCache)

private def recordBox (x : Wires) (s : WireCache × HeatStack) (b : PolyOpBox) :
    WireCache × HeatStack :=
  let localX := inputSnapshot (readCache x s.1) b
  (advanceCurrent x s.1 b, (b,localX) :: s.2)

private def chargeBox (y : Wires) (s : WireCache × Nat) (entry : PolyOpBox × WireCache) :
    WireCache × Nat :=
  let heat := boxHeat (readCache (fun _ => 0) entry.2) (readCache y s.1) entry.1 + s.2
  (advanceDemand y s.1 entry.1, heat)

/-- With an arbitrary older stack, the new boxes run first in reverse.
This invariant accounts for exactly one demand update per box. -/
private theorem sweep_stack (x y : Wires) (bs : List PolyOpBox) (m : WireCache)
    (stack : HeatStack) :
    ∃ loads : WireCache,
      readCache y loads = propagateDemands y bs ∧
      (bs.foldl (recordBox x) (m, stack)).2.foldl (chargeBox y) (∅, 0) =
        stack.foldl (chargeBox y) (loads, guiraudBiBoxesHeat (readCache x m) y bs) := by
  induction bs generalizing m stack with
  | nil => exact ⟨∅, readCache_empty y, rfl⟩
  | cons b bs ih =>
    obtain ⟨loads, he, hs⟩ := ih (advanceCurrent x m b)
      ((b, inputSnapshot (readCache x m) b) :: stack)
    refine ⟨advanceDemand y loads b, ?_, ?_⟩
    · rw [advanceDemand_eq, he, propagateDemands]
    · rw [List.foldl_cons, recordBox]
      dsimp only
      rw [hs, List.foldl_cons, chargeBox]
      simp only [inputSnapshot_heat, advanceCurrent_eq, he, guiraudBiBoxesHeat]

/-- Return both the accumulated input demands and the total bidirectional
heat. Handles repeated input occurrences and shared consumers. -/
def sweepBackwardDemandFast (x y : Wires) (bs : List PolyOpBox) : Wires × Nat :=
  let stack := (bs.foldl (recordBox x) (∅, [])).2
  let result := stack.foldl (chargeBox y) (∅, 0)
  (readCache y result.1, result.2)

theorem sweepBackwardDemandFast_eq (x y : Wires) (bs : List PolyOpBox) :
    sweepBackwardDemandFast x y bs = (propagateDemands y bs, guiraudBiBoxesHeat x y bs) := by
  obtain ⟨loads, he, hs⟩ := sweep_stack x y bs ∅ []
  simp only [sweepBackwardDemandFast, hs, List.foldl_nil, he, readCache_empty]

/-- Compilation uses the cached sweep through each original heat entry
point, including callers that pass the function itself as an argument. -/
def guiraudBiBoxesHeatFast (x y : Wires) (bs : List PolyOpBox) : Nat :=
  (sweepBackwardDemandFast x y bs).2

@[csimp] theorem guiraudBiBoxesHeat_csimp : guiraudBiBoxesHeat = guiraudBiBoxesHeatFast := by
  funext x y bs
  rw [guiraudBiBoxesHeatFast, sweepBackwardDemandFast_eq]

/-- Defined after registration of the cached implementation so that the
compiled contextual and total entry points both call the same sweep. -/
@[expose] def guiraudBiContextualHeat (x y : Wires) (G : MDACospan) : Nat :=
  guiraudBiBoxesHeat x y G.boxes

abbrev guiraudTotalHeat := guiraudBiContextualHeat

end Aurora.Core.Polygraph
end
