module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudResource
public import Aurora.Core.OpenHypergraph.Basic

public section

namespace Aurora.Core.Polygraph

/-! ## Distribution over shared inputs

We use the scheduled DAG presentation of the §6.1 duplication rule. Parallel
copies of φ read the same input wires, so copying an input needs no crossing
or extra box. This is the natural-valued interpretation for sharing, unlike
the explicit braid presentation where each crossing also produces heat.
The copy transmits the sum of its loads, with no bias, exactly as in a
reverse optic. φ charges the output demand. The explicit copy charges its
input current, which is positive even at zero external load. -/

@[expose] def copyPorts (id src : Nat) (outs : List Nat) : PolyOpBox :=
  { id, inPorts := [src], outPorts := outs
    action := .affine (List.replicate outs.length ⟨0,[1]⟩)
      [⟨0,List.replicate outs.length 1⟩]
    heatLaw := .polynomial 0 [1] [] [] [] }

/-- For binary fan-out, only the allocation charge changes. -/
theorem copyPorts_two (id a b c : Nat) :
    copyPorts id a [b,c] = { dupBox id a b c with heatLaw := .polynomial 0 [1] [] [] [] } := rfl

private theorem ones_weight (y : Wires) (ps : List Nat) :
    weightedPorts y ps (List.replicate ps.length 1) = sumListNat (ps.map y) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.replicate_succ, weightedPorts, sumListNat, ih]

theorem copyPorts_current (x : Wires) (id src : Nat) (outs : List Nat) {o : Nat} (ho : o ∈ outs) :
    stepCurrents x (copyPorts id src outs) o = x src := by
  simp [stepCurrents, copyPorts, ho, boxOutgoingCurrent, rowValue, weightedPorts,
    -List.drop_replicate, List.head?_drop, List.getElem?_replicate_of_lt (List.idxOf_lt_length_of_mem ho)]

theorem copyPorts_demand (y : Wires) (id src : Nat) (outs : List Nat) :
    stepDemands y (copyPorts id src outs) src =
      sumListNat (outs.map y) + (if src ∈ outs then 0 else y src) := by
  simp [stepDemands, copyPorts, collectDemand, boxIncomingDemand, rowValue, ones_weight]
  rfl

/-- The box identifier is the single output name. -/
@[expose] def karyGate (ins : List Nat) (o : Nat) : PolyOpBox :=
  { id := o, inPorts := ins, outPorts := [o], heatLaw := .polynomial 0 [] [1] [] [] }

/-- The input list fixes k. Both k and fan-out are unbounded.
The intermediate wire is fresh for the two interfaces. -/
structure DuplicationWiring where
  ins : List Nat
  outs : List Nat
  mid : Nat
  positive : ins ≠ []
  fanout : outs ≠ []
  inputs : ins.Nodup
  outputs : outs.Nodup
  separate : ∀ w ∈ ins, w ∉ outs
  freshIn : mid ∉ ins
  freshOut : mid ∉ outs

namespace DuplicationWiring

@[expose] def shared (d : DuplicationWiring) :=
  [karyGate d.ins d.mid, copyPorts (d.mid + 1) d.mid d.outs]

@[expose] def distributed (d : DuplicationWiring) := d.outs.map (karyGate d.ins)

theorem nodup_spec (ps : List Nat) : noDupNat ps = true ↔ ps.Nodup := by
  induction ps with
  | nil => simp [noDupNat]
  | cons p ps ih =>
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', ih, List.nodup_cons]
    rw [← Bool.not_eq_true, memNat_eq_true_iff]

private theorem produced (ins outs : List Nat) :
    (outs.map (karyGate ins)).flatMap PolyOpBox.outPorts = outs := by
  induction outs <;> simp_all [karyGate]

private theorem distributed_schedule (ins outs : List Nat) (nd : outs.Nodup)
    (sep : ∀ w ∈ ins, w ∉ outs) : isScheduled (outs.map (karyGate ins)) = true := by
  induction outs with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have next := ih tail (fun w hw h => sep w hw (.tail _ h))
    simp only [List.map_cons, isScheduled, Bool.and_eq_true, produced, nodup_spec, disjointNat_spec]
    exact ⟨⟨⟨by simp [karyGate], fun w hw => List.mem_singleton.mp hw ▸ fresh⟩, sep⟩, next⟩

theorem shared_valid (d : DuplicationWiring) :
    validScheduledCospan ⟨d.ins, d.outs, d.shared⟩ = true := by
  have sep : ∀ w ∈ d.ins, w ∉ d.mid :: d.outs := by
    intro w hw
    exact fun h => (List.mem_cons.mp h).elim (fun e => d.freshIn (e ▸ hw)) (d.separate w hw)
  simp only [validScheduledCospan, scheduledCospan, shared, isScheduled, Bool.and_eq_true,
    nodup_spec, disjointNat_spec, List.all_eq_true, memNat_eq_true_iff, karyGate, copyPorts,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
  simp [d.inputs, d.outputs, d.freshOut]
  <;> grind

theorem distributed_valid (d : DuplicationWiring) :
    validScheduledCospan ⟨d.ins, d.outs, d.distributed⟩ = true := by
  simp only [validScheduledCospan, scheduledCospan, distributed, produced, Bool.and_eq_true,
    nodup_spec, disjointNat_spec, List.all_eq_true, memNat_eq_true_iff]
  refine ⟨⟨⟨⟨distributed_schedule _ _ d.outputs d.separate, d.separate⟩, d.inputs⟩, d.outputs⟩, ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact List.mem_append_right _ h
  obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp hb
  exact List.mem_append_left _ hi

@[expose] def before (d : DuplicationWiring) : ScheduledCospan := ⟨_, d.shared_valid⟩
@[expose] def after (d : DuplicationWiring) : ScheduledCospan := ⟨_, d.distributed_valid⟩

private theorem whole_convex (g : MDACospan) :
    checkConvexDpoi (g.boxes.map PolyOpBox.id) g = true := by
  let ids := g.boxes.map PolyOpBox.id
  have none (p : PolyOpBox → Bool) :
      g.boxes.filter (fun b => !(memNat b.id ids) && p b) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    have mem : memNat b.id ids = true := (memNat_eq_true_iff _ _).mpr (List.mem_map_of_mem hb)
    simp [mem]
  have expand (n : Nat) : expandOutsideReach g ids n [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [expandOutsideReach]
      simp only [Bool.and_assoc, none, List.map_nil, List.append_nil, ih]
  unfold checkConvexDpoi
  simp only [← show ids = g.boxes.map PolyOpBox.id from rfl, none, List.map_nil, expand]
  simp [memNat]

theorem whole_match {ins outs : List Nat} {bs : List PolyOpBox}
    (valid : validScheduledCospan ⟨ins,outs,bs⟩ = true)
    (ids : (bs.map PolyOpBox.id).Nodup) : scheduledMatch ins outs [] bs [] = true := by
  simp only [validScheduledCospan, Bool.and_eq_true] at valid
  simp only [scheduledMatch, List.nil_append, List.append_nil, Bool.and_eq_true, nodup_spec]
  exact ⟨⟨valid.1.1.1,ids⟩, whole_convex _⟩


private theorem collect_const (w n : Nat) (ins : List Nat) (hn : ins.Nodup) (i : Nat) :
    collectDemand (fun _ => n) w ins i = if w ∈ ins then n else 0 := by
  induction ins generalizing i with
  | nil => simp [collectDemand]
  | cons a as ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hn
    rw [collectDemand, ih nd]
    by_cases e : w = a <;> simp [e, fresh]

theorem gate_demand (ins : List Nat) (o : Nat) (y : Wires) (nd : ins.Nodup)
    (w : Nat) (hw : w ∈ ins) (diff : w ≠ o) :
    stepDemands y (karyGate ins o) w = y o + y w := by
  have h : boxIncomingDemand y (karyGate ins o) = fun _ => y o := by
    funext i
    simp [boxIncomingDemand, karyGate, boxOutgoingDemand, sumListNat]
  simp only [stepDemands, h]
  simp [karyGate, hw, diff, collect_const w (y o) ins nd]

private theorem skip_outputs (y : Wires) (ins outs : List Nat) (w : Nat)
    (hi : w ∉ ins) (ho : w ∉ outs) :
    propagateDemands y (outs.map (karyGate ins)) w = y w := by
  induction outs with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨hne,tail⟩ := not_or.mp (mt List.mem_cons.mpr ho)
    simp only [List.map_cons, propagateDemands, stepDemands, karyGate, hi, List.mem_singleton,
      hne, ↓reduceIte]
    exact ih tail

private theorem distributed_demand (ins outs : List Nat) (ni : ins.Nodup) (nd : outs.Nodup)
    (sep : ∀ w ∈ ins, w ∉ outs) (y : Wires) (w : Nat) (hw : w ∈ ins) :
    propagateDemands y (outs.map (karyGate ins)) w = sumListNat (outs.map y) + y w := by
  induction outs with
  | nil => simp [propagateDemands, sumListNat]
  | cons o os ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ho : o ∉ ins := fun h => sep _ h (.head _)
    have diff : w ≠ o := fun e => ho (e ▸ hw)
    rw [List.map_cons, propagateDemands, gate_demand _ _ _ ni _ hw diff,
      skip_outputs y ins os o ho fresh, ih tail (fun u hu h => sep u hu (.tail _ h)),
      List.map_cons, sumListNat, Nat.add_assoc]

private theorem distributed_heat (ins outs : List Nat) (nd : outs.Nodup)
    (sep : ∀ w ∈ ins, w ∉ outs) (x y : Wires) :
    guiraudBiBoxesHeat x y (outs.map (karyGate ins)) = sumListNat (outs.map y) := by
  induction outs generalizing x with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ho : o ∉ ins := fun h => sep _ h (.head _)
    rw [List.map_cons, guiraudBiBoxesHeat, ih tail (fun u hu h => sep u hu (.tail _ h))]
    simp [boxHeat, karyGate, weightedPorts, sumListNat, skip_outputs y ins os o ho fresh]

private theorem distributed_current (ins outs : List Nat) (sep : ∀ w ∈ ins, w ∉ outs)
    (x : Wires) (w : Nat) :
    propagateCurrents x (outs.map (karyGate ins)) w =
      if w ∈ outs then 1 + sumListNat (ins.map x) else x w := by
  induction outs generalizing x with
  | nil => simp [propagateCurrents]
  | cons o os ih =>
    have eq : ins.map (stepCurrents x (karyGate ins o)) = ins.map x := by
      apply List.map_congr_left
      intro i hi
      have h : i ≠ o := fun e => sep _ hi (List.mem_cons.mpr (.inl e))
      simp [stepCurrents, karyGate, h]
    rw [List.map_cons, propagateCurrents, ih (fun u hu h => sep u hu (.tail _ h)), eq]
    simp [stepCurrents, karyGate, boxOutgoingCurrent, boxIncomingCurrent]
    <;> grind

theorem shared_heat (d : DuplicationWiring) (x y : Wires) :
    guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.shared =
      sumListNat (d.outs.map (boundaryLoads d.outs y)) + (1 + sumListNat (d.ins.map x)) := by
  simp only [shared, guiraudBiBoxesHeat, propagateDemands]
  have m := copyPorts_demand (boundaryLoads d.outs y) (d.mid+1) d.mid d.outs
  simp only [boundaryLoads, d.freshOut, ↓reduceIte, Nat.add_zero] at m
  simp [karyGate, boxHeat, weightedPorts, stepCurrents, boxOutgoingCurrent, boxIncomingCurrent,
    copyPorts] at m ⊢
  exact m

theorem demand_eq (d : DuplicationWiring) (y : Wires) (w : Nat) (hw : w ∈ d.ins) :
    let l := boundaryLoads d.outs y
    propagateDemands l d.shared w = propagateDemands l d.distributed w := by
  intro l
  have diff : w ≠ d.mid := fun e => d.freshIn (e ▸ hw)
  have fresh : l d.mid = 0 := ite_eq_right d.freshOut
  rw [distributed, distributed_demand _ _ d.inputs d.outputs d.separate _ _ hw, shared,
    propagateDemands, propagateDemands, propagateDemands, gate_demand _ _ _ d.inputs _ hw diff,
    copyPorts_demand, ite_eq_right d.freshOut, fresh, Nat.add_zero]
  simp [stepDemands, copyPorts, diff, d.separate w hw]

theorem current_eq (d : DuplicationWiring) (x : Wires) (w : Nat) (hw : w ∈ d.outs) :
    propagateCurrents x d.shared w = propagateCurrents x d.distributed w := by
  rw [shared, propagateCurrents, propagateCurrents, propagateCurrents, copyPorts_current _ _ _ _ hw,
    distributed, distributed_current _ _ d.separate, ite_eq_left hw]
  simp [stepCurrents, karyGate, boxOutgoingCurrent, boxIncomingCurrent]

theorem first_gate (ins : List Nat) (o : Nat) :
    firstPassBox (karyGate ins o) = karyGate ins o := by
  unfold firstPassBox
  simp only [karyGate]

theorem first_before (d : DuplicationWiring) : firstPass d.before = d.before := by
  apply Subtype.ext
  simp only [firstPass, before, shared, List.map_cons, List.map_nil, first_gate]
  rfl

theorem first_after (d : DuplicationWiring) : firstPass d.after = d.after := by
  apply Subtype.ext
  simp only [firstPass, after, distributed, List.map_map, Function.comp_def, first_gate]

theorem step (d : DuplicationWiring) (x y : Wires) : BoundaryStep x y d.after d.before := by
  have old := whole_match d.shared_valid (by simp [shared, karyGate, copyPorts])
  have new := whole_match d.distributed_valid (by simpa [distributed, Function.comp_def, karyGate]
    using d.outputs)
  refine parallel_step old new (d.current_eq x) (d.demand_eq y) ?_
  change guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.distributed <
    guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.shared
  rw [d.shared_heat, distributed, distributed_heat _ _ d.outputs d.separate]
  omega

end DuplicationWiring

/-- First-stage strictness holds even when some or all downstream loads vanish. -/
theorem guiraud_kary_duplication_strict_decrease (d : DuplicationWiring) (x y : Wires) :
    GuiraudResourceStep x y d.after d.before ∧ scheduledHeat x y d.after < scheduledHeat x y d.before := by
  refine ⟨Or.inl ?_, (d.step x y).decreases⟩
  rw [d.first_before, d.first_after]
  exact d.step x y

theorem guiraud_kary_duplication_cached (d : DuplicationWiring) (x y : Wires) :
    let l := boundaryLoads d.outs y
    (sweepBackwardDemandFast x l d.distributed).2 <
      (sweepBackwardDemandFast x l d.shared).2 ∧
    ∀ w ∈ d.ins, (sweepBackwardDemandFast x l d.distributed).1 w =
      (sweepBackwardDemandFast x l d.shared).1 w := by
  simp only [sweepBackwardDemandFast_eq]
  exact ⟨(guiraud_kary_duplication_strict_decrease d x y).2,
    fun w hw => (d.demand_eq y w hw).symm⟩

theorem guiraud_kary_duplication_witness :
    let d : DuplicationWiring := ⟨[0,1,2], [4,5,6,7], 3, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
    GuiraudResourceStep Nat.succ Nat.succ d.after d.before ∧
      scheduledHeat Nat.succ Nat.succ d.before = scheduledHeat Nat.succ Nat.succ d.after + 7 :=
  ⟨(guiraud_kary_duplication_strict_decrease _ _ _).1, by decide⟩

/-! ## Structural open hypergraph edges

Use the dual affine rows for copy and addition. A repeated add input
occurs twice and therefore contributes twice to the same wire. -/

open Aurora.Core.OpenHypergraph Aurora.Core.Syntax

@[expose] def addPorts (id a b o : Nat) : PolyOpBox :=
  { id, inPorts := [a,b], outPorts := [o]
    action := .affine [⟨0,[1,1]⟩] [⟨0,[1]⟩,⟨0,[1]⟩] }

variable {Sig : AlgSig}

/-- Check both input and output arities when lowering structural edges. -/
@[expose] def structuralBox? (e : HEdge Sig) : Option PolyOpBox :=
  match e.op, e.srcs, e.tgts with
  | .copy _ n, [a], os => if os.length = n then some (copyPorts a a os) else none
  | .add _, [a,b], [o] => some (addPorts o a b o)
  | _, _, _ => none

/-- Fail closed on unsupported operations. The wire load convention is the
same as for a scheduled cospan, with external loads supplied by the caller. -/
def sweepStructuralEdges? (x y : Wires) (edges : List (HEdge Sig)) : Option (Wires × Nat) :=
  (edges.mapM structuralBox?).map (sweepBackwardDemandFast x y)

theorem sweepStructuralEdges_eq (x y : Wires) (edges : List (HEdge Sig)) :
    sweepStructuralEdges? x y edges =
      (edges.mapM structuralBox?).map (fun bs => (propagateDemands y bs, guiraudBiBoxesHeat x y bs)) := by
  unfold sweepStructuralEdges?
  rw [show sweepBackwardDemandFast x y = _ from funext (sweepBackwardDemandFast_eq x y)]

/-- Every target occurrence contributes its load. The existing input load
is preserved whenever that input is not also an output. -/
theorem sweepHOp_copy (r : Sig.Regime) (x y : Wires) (src : Nat) (os : List Nat) :
    (sweepStructuralEdges? (Sig := Sig) x y [⟨.copy r os.length, [src], os⟩]).map
      (fun result => result.1 src) =
      some (sumListNat (os.map y) + (if src ∈ os then 0 else y src)) := by
  rw [sweepStructuralEdges_eq]
  have h : structuralBox? (Sig := Sig) ⟨.copy r os.length, [src], os⟩ =
      some (copyPorts src src os) := by simp [structuralBox?]
  simp [List.mapM_cons, h, propagateDemands, copyPorts_demand]

theorem sweepHOp_add (r : Sig.Regime) (x y : Wires) (a b o w : Nat) :
    (sweepStructuralEdges? (Sig := Sig) x y [⟨.add r, [a,b], [o]⟩]).map
      (fun result => result.1 w) = some
      ((if w = a then y o else 0) + (if w = b then y o else 0) + (if w = o then 0 else y w)) := by
  rw [sweepStructuralEdges_eq]
  simp [List.mapM_cons, structuralBox?, propagateDemands, stepDemands, addPorts,
    boxIncomingDemand, collectDemand, rowValue, weightedPorts]
  <;> grind

end Aurora.Core.Polygraph
end
