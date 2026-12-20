module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudHeat

public section
namespace Aurora.Core.Polygraph
namespace DuplicationWiring

/-! ## The explicit rectangle of copies

For every pair (input i, output o) allocate a fresh internal wire. Row i
is produced by the i-th copy. Column o is consumed by the o-th gate.
Named wiring realizes the transpose directly. No implicit fan-out or
crossing generator is needed on the distributed side. -/

private abbrev Parallel (bs : List PolyOpBox) : Prop :=
  bs.Pairwise (fun a b => ∀ w ∈ footprint a, w ∉ footprint b)

private theorem frame (x y : Wires) (bs : List PolyOpBox) (w : Nat)
    (h : ∀ b ∈ bs, w ∉ footprint b) :
    propagateCurrents x bs w = x w ∧ propagateDemands y bs w = y w := by
  induction bs generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have rest := ih (stepCurrents x b) (fun a ha => h a (.tail _ ha))
    rw [propagateCurrents, rest.1, cur_outside _ _ _ (h _ (.head _)),
      propagateDemands, dem_outside _ _ _ (h _ (.head _)), rest.2]
    exact ⟨rfl,rfl⟩

private theorem localize {bs : List PolyOpBox} (p : Parallel bs) (x y : Wires)
    (b : PolyOpBox) (hb : b ∈ bs) (w : Nat) (hw : w ∈ footprint b) :
    propagateCurrents x bs w = stepCurrents x b w ∧
    propagateDemands y bs w = stepDemands y b w := by
  induction bs generalizing x with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp p
    rw [propagateCurrents, propagateDemands]
    rcases List.mem_cons.mp hb with rfl | hb
    · have same (v : Nat) (hv : v ∈ footprint b) :=
        frame (stepCurrents x b) y bs v (fun c hc => sep c hc v hv)
      refine ⟨(same w hw).1, Nat.le_antisymm ?_ ?_⟩
      · exact dem_mono b (fun v hv => Nat.le_of_eq (same v (List.mem_append_right _ hv)).2) w
          (Nat.le_of_eq (same w hw).2)
      · exact dem_mono b (fun v hv => Nat.le_of_eq (same v (List.mem_append_right _ hv)).2.symm) w
          (Nat.le_of_eq (same w hw).2.symm)
    · have skip (v : Nat) (hv : v ∈ footprint b) : v ∉ footprint a :=
        fun h => sep b hb v h hv
      have same := ih tail (stepCurrents x a) hb
      rw [same.1, dem_outside _ _ _ (skip w hw), same.2]
      refine ⟨Nat.le_antisymm ?_ ?_, rfl⟩
      · exact cur_mono b (fun v hv => Nat.le_of_eq (cur_outside x a v (skip v (List.mem_append_left _ hv))))
          w (Nat.le_of_eq (cur_outside x a w (skip w hw)))
      · exact cur_mono b (fun v hv => Nat.le_of_eq (cur_outside x a v (skip v (List.mem_append_left _ hv))).symm)
          w (Nat.le_of_eq (cur_outside x a w (skip w hw)).symm)

private theorem parallel_heat {bs : List PolyOpBox} (p : Parallel bs) (x y : Wires) :
    guiraudBiBoxesHeat x y bs = sumListNat (bs.map (boxHeat x y)) := by
  induction bs generalizing x with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp p
    rw [guiraudBiBoxesHeat, ih tail, List.map_cons, sumListNat]
    congr 1
    · exact heat_congr a (fun _ _ => rfl) (fun v hv =>
        (frame x y bs v (fun b hb => sep b hb v (List.mem_append_right _ hv))).2)
    · apply congrArg sumListNat
      apply List.map_congr_left
      intro b hb
      exact heat_congr b (fun v hv =>
        cur_outside _ _ _ (fun h => sep b hb v h (List.mem_append_left _ hv))) (fun _ _ => rfl)

private theorem parallel_schedule {bs post : List PolyOpBox} (p : Parallel bs)
    (wf : ∀ b ∈ bs, b.outPorts.Nodup ∧ (∀ w ∈ b.inPorts, w ∉ b.outPorts))
    (afterOk : isScheduled post = true)
    (safe : ∀ b ∈ bs, ∀ w ∈ footprint b, w ∉ post.flatMap PolyOpBox.outPorts) :
    isScheduled (bs ++ post) = true := by
  induction bs with
  | nil => exact afterOk
  | cons a bs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp p
    have hn (w : Nat) (hw : w ∈ footprint a) : w ∉ (bs ++ post).flatMap PolyOpBox.outPorts := by
      rw [List.flatMap_append, List.mem_append]
      refine not_or.mpr ⟨?_,safe a (.head _) w hw⟩
      intro h
      obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp h
      exact sep b hb w hw (List.mem_append_right _ ho)
    have ha := wf a (.head _)
    simp only [List.cons_append, isScheduled, Bool.and_eq_true, nodup_spec, disjointNat_spec]
    exact ⟨⟨⟨ha.1, fun w hw => hn w (List.mem_append_right _ hw)⟩,
      fun w hw h => (List.mem_append.mp h).elim (ha.2 w hw) (hn w (List.mem_append_left _ hw))⟩,
      ih tail (fun b hb => wf b (.tail _ hb)) (fun b hb => safe b (.tail _ hb))⟩

private theorem lt_span {xs : List Nat} {w : Nat} (h : w ∈ xs) : w < sumListNat xs + 1 := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [sumListNat]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · specialize ih h
      omega

@[expose] def rectangleWire (d : DuplicationWiring) (i o : Nat) :=
  (i + 1) * (sumListNat (d.ins ++ d.outs ++ [d.mid]) + 1) + o

private theorem fresh (d : DuplicationWiring) (i o : Nat) :
    rectangleWire d i o ∉ d.ins ∧ rectangleWire d i o ∉ d.outs := by
  have h : rectangleWire d i o ∉ d.ins ++ d.outs ++ [d.mid] := by
    intro h
    have hn := lt_span h
    rw [rectangleWire, Nat.succ_mul] at hn
    omega
  exact ⟨fun hi => h (List.mem_append_left _ (List.mem_append_left _ hi)),
    fun ho => h (List.mem_append_left _ (List.mem_append_right _ ho))⟩

private theorem inject (d : DuplicationWiring) {i j o p : Nat} (ho : o ∈ d.outs) (hp : p ∈ d.outs)
    (e : d.rectangleWire i o = d.rectangleWire j p) : i = j ∧ o = p := by
  have lt (a b c t : Nat) (hc : c ∈ d.outs) (h : a < b) :
      d.rectangleWire a c < d.rectangleWire b t := by
    let n := sumListNat (d.ins ++ d.outs ++ [d.mid]) + 1
    have l : c < n := lt_span (List.mem_append_left _ (List.mem_append_right _ hc))
    have u := Nat.mul_le_mul_right n (show a + 1 + 1 ≤ b + 1 by omega)
    rw [Nat.succ_mul] at u
    change (a+1)*n+c < (b+1)*n+t
    omega
  have he := Nat.le_antisymm (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (lt j i p o hp h) e.symm))
    (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (lt i j o p ho h) e))
  subst j
  exact ⟨rfl,Nat.add_left_cancel e⟩

@[expose] def row (d : DuplicationWiring) (i : Nat) := d.outs.map (d.rectangleWire i)
@[expose] def col (d : DuplicationWiring) (o : Nat) := d.ins.map (fun i => d.rectangleWire i o)
@[expose] def copies (d : DuplicationWiring) :=
  d.ins.map (fun i => copyPorts i i (d.row i))
@[expose] def gates (d : DuplicationWiring) := d.outs.map (fun o => karyGate (d.col o) o)
@[expose] def explicitBoxes (d : DuplicationWiring) := d.copies ++ d.gates

private theorem row_nodup (d : DuplicationWiring) (i : Nat) : (d.row i).Nodup :=
  List.pairwise_map.mpr (d.outputs.imp_of_mem (fun ha hb h e => h (d.inject ha hb e).2))

private theorem col_nodup (d : DuplicationWiring) {o : Nat} (ho : o ∈ d.outs) : (d.col o).Nodup :=
  List.pairwise_map.mpr (d.inputs.imp_of_mem (fun _ _ h e => h (d.inject ho ho e).1))

private theorem row_fresh (d : DuplicationWiring) {i w : Nat} (h : w ∈ d.row i) :
    w ∉ d.ins ∧ w ∉ d.outs := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp h
  exact d.fresh i o

private theorem col_fresh (d : DuplicationWiring) {o w : Nat} (h : w ∈ d.col o) :
    w ∉ d.ins ∧ w ∉ d.outs := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact d.fresh i o

private theorem copies_parallel (d : DuplicationWiring) : Parallel d.copies := by
  apply List.pairwise_map.mpr
  apply d.inputs.imp_of_mem
  intro i j hi hj h w hw hv
  simp only [footprint, copyPorts, List.singleton_append, List.mem_cons] at hw hv
  rcases hw with rfl | hw <;> rcases hv with rfl | hv
  · exact h rfl
  · exact (d.row_fresh hv).1 hi
  · exact (d.row_fresh hw).1 hj
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hw
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hv
    exact h (d.inject ho hp e.symm).1

private theorem gates_parallel (d : DuplicationWiring) : Parallel d.gates := by
  apply List.pairwise_map.mpr
  apply d.outputs.imp_of_mem
  intro o p ho hp h w hw hv
  simp only [footprint, karyGate, List.mem_append, List.mem_singleton] at hw hv
  rcases hw with hw | rfl <;> rcases hv with hv | rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,_,e⟩ := List.mem_map.mp hv
    exact h (d.inject ho hp e.symm).2
  · exact (d.col_fresh hw).2 hp
  · exact (d.col_fresh hv).2 ho
  · exact h rfl

private theorem gate_outputs (d : DuplicationWiring) :
    d.gates.flatMap PolyOpBox.outPorts = d.outs := by
  simp [gates, List.flatMap_map, karyGate]

private theorem legal (d : DuplicationWiring) : isScheduled d.explicitBoxes = true := by
  have g : isScheduled d.gates = true := by
    rw [← List.append_nil d.gates]
    refine parallel_schedule d.gates_parallel ?_ rfl (by simp)
    intro b hb
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
    refine ⟨by simp [karyGate], ?_⟩
    intro w hw he
    exact (d.col_fresh hw).2 (List.mem_singleton.mp he ▸ ho)
  refine parallel_schedule d.copies_parallel ?_ g ?_
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact ⟨d.row_nodup i,fun w hw he => (d.row_fresh he).1 (List.mem_singleton.mp hw ▸ hi)⟩
  · intro b hb w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    rw [gate_outputs]
    rcases List.mem_append.mp hw with h | h
    · rw [List.mem_singleton.mp h]
      exact d.separate _ hi
    · exact (d.row_fresh h).2

theorem explicit_valid (d : DuplicationWiring) :
    validScheduledCospan ⟨d.ins,d.outs,d.explicitBoxes⟩ = true := by
  simp only [validScheduledCospan, scheduledCospan, Bool.and_eq_true, nodup_spec, disjointNat_spec,
    List.all_eq_true, memNat_eq_true_iff]
  refine ⟨⟨⟨⟨d.legal, ?_⟩,d.inputs⟩,d.outputs⟩, ?_⟩
  · intro w hw
    rw [explicitBoxes, List.flatMap_append, gate_outputs, List.mem_append]
    refine not_or.mpr ⟨?_,d.separate w hw⟩
    intro h
    obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (d.row_fresh hh).1 hw
  · intro w hw
    simp only [explicitBoxes, List.flatMap_append, gate_outputs, List.mem_append] at hw ⊢
    rcases hw with h | h | h
    · exact .inr (.inr h)
    · obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact .inl (List.mem_singleton.mp hh ▸ hi)
    · obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp h
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
      exact .inr (.inl (List.mem_flatMap.mpr ⟨copyPorts i i (d.row i),
        List.mem_map_of_mem hi, List.mem_map_of_mem ho⟩))

@[expose] def explicitAfter (d : DuplicationWiring) : ScheduledCospan := ⟨_,d.explicit_valid⟩

private theorem wire_current (d : DuplicationWiring) (x : Wires) {i o : Nat}
    (hi : i ∈ d.ins) (ho : o ∈ d.outs) :
    propagateCurrents x d.copies (d.rectangleWire i o) = x i := by
  have h : d.rectangleWire i o ∈ d.row i := List.mem_map_of_mem ho
  exact (localize d.copies_parallel x x (copyPorts i i (d.row i)) (List.mem_map_of_mem hi)
    _ (List.mem_append_right _ h)).1.trans (copyPorts_current x i i _ h)

theorem explicit_current (d : DuplicationWiring) (x : Wires) (o : Nat) (ho : o ∈ d.outs) :
    propagateCurrents x d.shared o = propagateCurrents x d.explicitBoxes o := by
  have h : (d.col o).map (propagateCurrents x d.copies) = d.ins.map x := by
    rw [col, List.map_map]
    exact List.map_congr_left (fun i hi => d.wire_current x hi ho)
  rw [explicitBoxes, propagateCurrents_append,
    (localize d.gates_parallel _ x (karyGate (d.col o) o) (List.mem_map_of_mem ho)
      o (List.mem_append_right _ (.head _))).1,
    shared, propagateCurrents, propagateCurrents, propagateCurrents, copyPorts_current _ _ _ _ ho]
  simp [stepCurrents, karyGate, boxOutgoingCurrent, boxIncomingCurrent, h]

private theorem wire_load (d : DuplicationWiring) (y : Wires) {i o : Nat}
    (hi : i ∈ d.ins) (ho : o ∈ d.outs) :
    propagateDemands (boundaryLoads d.outs y) d.gates (d.rectangleWire i o) =
      boundaryLoads d.outs y o := by
  have h : d.rectangleWire i o ∈ d.col o := List.mem_map_of_mem hi
  have neq : d.rectangleWire i o ≠ o := fun e => (d.fresh i o).2 (by rw [e]; exact ho)
  rw [(localize d.gates_parallel y _ (karyGate (d.col o) o) (List.mem_map_of_mem ho)
    _ (List.mem_append_left _ h)).2, gate_demand _ _ _ (d.col_nodup ho) _ h neq]
  simp [boundaryLoads, (d.fresh i o).2]

theorem explicit_demand (d : DuplicationWiring) (y : Wires) (i : Nat) (hi : i ∈ d.ins) :
    let l := boundaryLoads d.outs y
    propagateDemands l d.shared i = propagateDemands l d.explicitBoxes i := by
  intro l
  have h : (d.row i).map (propagateDemands l d.gates) = d.outs.map l := by
    rw [row, List.map_map]
    exact List.map_congr_left (fun o ho => d.wire_load y hi ho)
  have untouched := (frame y l d.gates i (by
    intro b hb he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp he with hh | hh
    · exact (d.col_fresh hh).1 hi
    · exact d.separate i hi (List.mem_singleton.mp hh ▸ ho))).2
  have uncharged : i ∉ d.row i := fun hr => (d.row_fresh hr).1 hi
  have diff : i ≠ d.mid := fun e => d.freshIn (e ▸ hi)
  have clean : l d.mid = 0 := ite_eq_right d.freshOut
  rw [explicitBoxes, propagateDemands_append,
    (localize d.copies_parallel y _ (copyPorts i i (d.row i)) (List.mem_map_of_mem hi)
      i (List.mem_append_left _ (.head _))).2,
    copyPorts_demand, h, ite_eq_right uncharged, untouched, shared, propagateDemands,
    propagateDemands, propagateDemands, gate_demand _ _ _ d.inputs _ hi diff, copyPorts_demand,
    ite_eq_right d.freshOut, clean, Nat.add_zero]
  simp [stepDemands, copyPorts, diff, d.separate i hi]

theorem explicit_heat (d : DuplicationWiring) (x y : Wires) :
    guiraudBiBoxesHeat x y d.explicitBoxes =
      sumListNat (d.ins.map x) + sumListNat (d.outs.map y) := by
  rw [explicitBoxes, guiraudBiBoxesHeat_append, parallel_heat d.copies_parallel,
    parallel_heat d.gates_parallel]
  simp [copies, gates, Function.comp_def, copyPorts, karyGate, boxHeat, weightedPorts]

private theorem first_explicit (d : DuplicationWiring) : firstPass d.explicitAfter = d.explicitAfter := by
  apply Subtype.ext
  have aux (i : Nat) : firstPassBox (copyPorts i i (d.row i)) = copyPorts i i (d.row i) := rfl
  simp only [firstPass, explicitAfter, explicitBoxes, copies, gates, List.map_append,
    List.map_map, Function.comp_def, first_gate, aux]

theorem explicit_step (d : DuplicationWiring) (x y : Wires) :
    BoundaryStep x y d.explicitAfter d.before := by
  have old := whole_match d.shared_valid (by simp [shared, karyGate, copyPorts])
  have ids : (d.ins ++ d.outs).Nodup :=
    List.nodup_append.mpr ⟨d.inputs,d.outputs,fun i hi o ho h => d.separate i hi (h ▸ ho)⟩
  have new := whole_match d.explicit_valid (by
    simpa [explicitBoxes, copies, gates, Function.comp_def, karyGate, copyPorts] using ids)
  refine parallel_step old new (d.explicit_current x) (d.explicit_demand y) ?_
  change guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.explicitBoxes <
    guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.shared
  rw [d.shared_heat, d.explicit_heat]
  omega

private def rectangleExample : DuplicationWiring :=
  ⟨[0,1],[2,3,4],5, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private theorem rectangle_parallel :
    Parallel rectangleExample.copies ∧ Parallel rectangleExample.gates :=
  ⟨copies_parallel _, gates_parallel _⟩

end DuplicationWiring

/-- Explicit copies charge one current per input. The sole extra unit
on the left is φ's positive output increment. -/
theorem guiraud_kary_explicit_duplication_strict_decrease (d : DuplicationWiring) (x y : Wires) :
    GuiraudResourceStep x y d.explicitAfter d.before ∧
    scheduledHeat x y d.before = scheduledHeat x y d.explicitAfter + 1 := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [d.first_before, d.first_explicit]
    exact d.explicit_step x y
  · change guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.shared =
      guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.explicitBoxes + 1
    rw [d.shared_heat, d.explicit_heat]
    omega

namespace DuplicationWiring

private theorem parallel_unique {bs : List PolyOpBox} (p : Parallel bs)
    (f : PolyOpBox → List Nat) (sub : ∀ b w, w ∈ f b → w ∈ footprint b)
    (each : ∀ b ∈ bs, (f b).Nodup) : (bs.flatMap f).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp p
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨each b (.head _), ih tail (fun a ha => each a (.tail _ ha)), ?_⟩
    rintro w hw _ hv rfl
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hv
    exact sep a ha _ (sub b _ hw) (sub a _ he)

/-- Each internal wire has one producer and one consumer, even though
the row order of the copy stack differs from the gate stack's column order. -/
theorem explicit_monogamous (d : DuplicationWiring) :
    isMonogamous d.explicitAfter.val = true := by
  have prod := parallel_unique d.copies_parallel PolyOpBox.outPorts
    (fun _ _ h => List.mem_append_right _ h) (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact d.row_nodup i)
  have use := parallel_unique d.gates_parallel PolyOpBox.inPorts
    (fun _ _ h => List.mem_append_left _ h) (by
      intro b hb
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
      exact d.col_nodup ho)
  have rows (w : Nat) (hw : w ∈ d.copies.flatMap PolyOpBox.outPorts) :
      w ∉ d.ins ∧ w ∉ d.outs := by
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact d.row_fresh he
  have cols (w : Nat) (hw : w ∈ d.gates.flatMap PolyOpBox.inPorts) :
      w ∉ d.ins ∧ w ∉ d.outs := by
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hw
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hb
    exact d.col_fresh he
  have copy_inputs : d.copies.flatMap PolyOpBox.inPorts = d.ins := by
    simp [copies, List.flatMap_map, copyPorts]
  simp only [isMonogamous, explicitAfter, explicitBoxes, List.flatMap_append, copy_inputs,
    gate_outputs, Bool.and_eq_true, nodup_spec, List.nodup_append]
  refine ⟨⟨d.inputs, ⟨prod,d.outputs,?_⟩,?_⟩, ⟨d.outputs,⟨d.inputs,use,?_⟩,?_⟩⟩
  · rintro w hw _ ho rfl
    exact (rows w hw).2 ho
  · rintro w hi _ hw rfl
    exact (List.mem_append.mp hw).elim (fun h => (rows w h).1 hi) (d.separate w hi)
  · rintro w hi _ hw rfl
    exact (cols w hw).1 hi
  · rintro w ho _ hw rfl
    exact (List.mem_append.mp hw).elim (fun hi => d.separate w hi ho) (fun h => (cols w h).2 ho)

end DuplicationWiring

/-- Reconcile the two interpretations at arity one. The biased binary copy
charges the right load on both sides and adds one to the incoming demand
of the unduplicated gate. Its gap is therefore two instead of one. -/
theorem guiraud_explicit_unary (x y : Wires) :
    let d : DuplicationWiring := ⟨[0],[1,2],3, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
    GuiraudResourceStep x y d.explicitAfter d.before ∧
    scheduledHeat x y (duplicationDiagram false) = scheduledHeat x y d.before + y 2 + 1 ∧
    scheduledHeat x y (duplicationDiagram true) = scheduledHeat x y d.explicitAfter + y 2 := by
  intro d
  refine ⟨(guiraud_kary_explicit_duplication_strict_decrease d x y).1, ?_, ?_⟩
  · change guiraudBiBoxesHeat x (boundaryLoads [1,2] y) (duplicationWord false) =
      guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.shared + y 2 + 1
    rw [duplicationWord_heat, d.shared_heat]
    simp [d, sumListNat, boundaryLoads]
    omega
  · change guiraudBiBoxesHeat x (boundaryLoads [1,2] y) (duplicationWord true) =
      guiraudBiBoxesHeat x (boundaryLoads d.outs y) d.explicitBoxes + y 2
    rw [duplicationWord_heat, d.explicit_heat]
    simp [d, sumListNat, boundaryLoads]
    omega

theorem guiraud_explicit_witness :
    let d : DuplicationWiring := ⟨[0,1],[2,3,4],5, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
    GuiraudResourceStep Nat.succ Nat.succ d.explicitAfter d.before ∧
    isMonogamous d.explicitAfter.val = true ∧
    scheduledHeat Nat.succ Nat.succ d.before = scheduledHeat Nat.succ Nat.succ d.explicitAfter + 1 := by
  intro d
  obtain ⟨step,gap⟩ := guiraud_kary_explicit_duplication_strict_decrease d Nat.succ Nat.succ
  exact ⟨step,d.explicit_monogamous,gap⟩

end Aurora.Core.Polygraph
end
