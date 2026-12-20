module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudSweep

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Transport along a wire injection

Reindexing preserves the order and multiplicity of ports. Box identifiers
do not participate in either scan, so their remapping is unrestricted here.
Schedule and match checks still apply to the resulting diagram. -/

@[expose] def renameBox (ρ κ : Nat → Nat) (b : PolyOpBox) : PolyOpBox :=
  { b with id := κ b.id, inPorts := b.inPorts.map ρ, outPorts := b.outPorts.map ρ }

private theorem wire_mem_rename (ρ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (w : Nat) (ps : List Nat) : ρ w ∈ ps.map ρ ↔ w ∈ ps := by
  refine ⟨?_, List.mem_map_of_mem⟩
  intro hw
  obtain ⟨p,hp,e⟩ := List.mem_map.mp hw
  exact hρ _ _ e ▸ hp

private theorem wire_idxOf_rename (ρ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (w : Nat) (ps : List Nat) : (ps.map ρ).idxOf (ρ w) = ps.idxOf w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : ρ p = ρ w ↔ p = w := ⟨hρ _ _, congrArg ρ⟩
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, eq, ih]

private theorem weightedPorts_rename (ρ x : Wires) (ps as : List Nat) :
    weightedPorts x (ps.map ρ) as = weightedPorts (x ∘ ρ) ps as := by
  induction ps generalizing as with
  | nil => rfl
  | cons p ps ih =>
    cases as with
    | nil => rfl
    | cons a as => rw [List.map_cons, weightedPorts, weightedPorts, ih]; rfl

private theorem collectDemand_rename (ρ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (d : Wires) (w : Nat) (ps : List Nat) (i : Nat) :
    collectDemand d (ρ w) (ps.map ρ) i = collectDemand d w ps i := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have eq : ρ w = ρ p ↔ w = p := ⟨hρ _ _, congrArg ρ⟩
    simp only [List.map_cons, collectDemand, eq, ih]

private theorem stepCurrents_rename (ρ κ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (x : Wires) (b : PolyOpBox) :
    stepCurrents x (renameBox ρ κ b) ∘ ρ = stepCurrents (x ∘ ρ) b := by
  funext w
  simp only [Function.comp_apply, stepCurrents, boxOutgoingCurrent, boxIncomingCurrent,
    renameBox, wire_mem_rename ρ hρ, wire_idxOf_rename ρ hρ, List.map_map, rowValue, weightedPorts_rename]

private theorem stepDemands_rename (ρ κ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (y : Wires) (b : PolyOpBox) :
    stepDemands y (renameBox ρ κ b) ∘ ρ = stepDemands (y ∘ ρ) b := by
  have eq : boxIncomingDemand y (renameBox ρ κ b) = boxIncomingDemand (y ∘ ρ) b := by
    funext i
    simp only [boxIncomingDemand, boxOutgoingDemand, renameBox, List.map_map, rowValue, weightedPorts_rename]
  funext w
  simp only [Function.comp_apply, stepDemands, eq]
  simp only [renameBox, wire_mem_rename ρ hρ, collectDemand_rename ρ hρ]

private theorem boxHeat_rename (ρ κ : Nat → Nat) (x y : Wires) (b : PolyOpBox) :
    boxHeat x y (renameBox ρ κ b) = boxHeat (x ∘ ρ) (y ∘ ρ) b := by
  simp only [boxHeat, boxIncomingCurrent, boxOutgoingDemand, renameBox, List.map_map, weightedPorts_rename]

theorem propagateCurrents_rename (ρ κ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (x : Wires) (bs : List PolyOpBox) (w : Nat) :
    propagateCurrents x (bs.map (renameBox ρ κ)) (ρ w) = propagateCurrents (x ∘ ρ) bs w := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, propagateCurrents, ih, stepCurrents_rename ρ κ hρ, propagateCurrents]

theorem propagateDemands_rename (ρ κ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (y : Wires) (bs : List PolyOpBox) (w : Nat) :
    propagateDemands y (bs.map (renameBox ρ κ)) (ρ w) = propagateDemands (y ∘ ρ) bs w := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    have e : propagateDemands y (bs.map (renameBox ρ κ)) ∘ ρ = propagateDemands (y ∘ ρ) bs :=
      funext ih
    rw [List.map_cons, propagateDemands, propagateDemands, ← e, ← stepDemands_rename ρ κ hρ]
    rfl

theorem guiraudBiBoxesHeat_rename (ρ κ : Nat → Nat) (hρ : ∀ a b, ρ a = ρ b → a = b)
    (x y : Wires) (bs : List PolyOpBox) :
    guiraudBiBoxesHeat x y (bs.map (renameBox ρ κ)) = guiraudBiBoxesHeat (x ∘ ρ) (y ∘ ρ) bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    have e : propagateDemands y (bs.map (renameBox ρ κ)) ∘ ρ = propagateDemands (y ∘ ρ) bs :=
      funext (propagateDemands_rename ρ κ hρ y bs)
    rw [List.map_cons, guiraudBiBoxesHeat, boxHeat_rename, e, ih, stepCurrents_rename ρ κ hρ,
      guiraudBiBoxesHeat]


/-! ### Peiffer exchange

Read/write and read/read overlap are both excluded. Exchange preserves the
entire two-way state and the composed heat, even inside a larger schedule. -/

@[expose] def footprint (b : PolyOpBox) := b.inPorts ++ b.outPorts
@[expose] def peifferIndependent (a b : PolyOpBox) := disjointNat (footprint a) (footprint b)

@[expose] def peifferSwapBoxes (pre : List PolyOpBox) (a b : PolyOpBox) (post : List PolyOpBox) :
    Option (List PolyOpBox) :=
  if peifferIndependent a b then some (pre ++ [b,a] ++ post) else none

theorem cur_outside (x : Wires) (b : PolyOpBox) (w : Nat) (hw : w ∉ footprint b) :
    stepCurrents x b w = x w :=
  ite_eq_right (fun h => hw (List.mem_append_right _ h))

theorem dem_outside (y : Wires) (b : PolyOpBox) (w : Nat) (hw : w ∉ footprint b) :
    stepDemands y b w = y w := by
  simp only [stepDemands, ite_eq_right (show w ∉ b.inPorts from fun h => hw (List.mem_append_left _ h)),
    ite_eq_right (show w ∉ b.outPorts from fun h => hw (List.mem_append_right _ h))]

private def Separate (a b : PolyOpBox) := ∀ w ∈ footprint a, w ∉ footprint b

private theorem separate {a b : PolyOpBox} (h : peifferIndependent a b = true) : Separate a b := by
  intro w ha hb
  have hn := List.all_eq_true.mp h w ha
  simp only [(memNat_eq_true_iff _ _).mpr hb, Bool.not_true, Bool.false_eq_true] at hn

private theorem Separate.symm {a b : PolyOpBox} (h : Separate a b) : Separate b a :=
  fun w hb ha => h w ha hb

private theorem steps_commute (step : Wires → PolyOpBox → Wires)
    (outside : ∀ x b w, w ∉ footprint b → step x b w = x w)
    (mono : ∀ {x x' : Wires} b, (∀ i ∈ footprint b, x i ≤ x' i) →
      ∀ w, x w ≤ x' w → step x b w ≤ step x' b w)
    (x : Wires) {a b : PolyOpBox} (h : Separate a b) :
    step (step x a) b = step (step x b) a := by
  have skip : ∀ {u v}, Separate u v → ∀ w, w ∉ footprint v → step (step x v) u w = step x u w := by
    intro u v huv w hw
    exact Nat.le_antisymm
      (mono u (fun i hi => Nat.le_of_eq (outside x v i (huv i hi))) w (Nat.le_of_eq (outside x v w hw)))
      (mono u (fun i hi => Nat.le_of_eq (outside x v i (huv i hi)).symm) w
        (Nat.le_of_eq (outside x v w hw).symm))
  funext w
  by_cases hw : w ∈ footprint a
  · rw [outside _ b w (h w hw), skip h w (h w hw)]
  · rw [outside _ a w hw, skip h.symm w hw]

private theorem independent_pair (x y : Wires) {a b : PolyOpBox} (h : Separate a b) :
    propagateCurrents x [a,b] = propagateCurrents x [b,a] ∧
    propagateDemands y [a,b] = propagateDemands y [b,a] ∧
    guiraudBiBoxesHeat x y [a,b] = guiraudBiBoxesHeat x y [b,a] := by
  have skip : ∀ {u v}, Separate u v →
      boxHeat x (stepDemands y v) u = boxHeat x y u ∧
      boxHeat (stepCurrents x v) y u = boxHeat x y u := by
    intro u v huv
    exact ⟨heat_congr u (fun _ _ => rfl)
        (fun w hw => dem_outside y v w (huv w (List.mem_append_right _ hw))),
      heat_congr u (fun w hw => cur_outside x v w (huv w (List.mem_append_left _ hw)))
        (fun _ _ => rfl)⟩
  refine ⟨steps_commute stepCurrents cur_outside
      (fun b hb => cur_mono b (fun i hi => hb i (List.mem_append_left _ hi))) x h,
    steps_commute stepDemands dem_outside
      (fun b hb => dem_mono b (fun i hi => hb i (List.mem_append_right _ hi))) y h.symm, ?_⟩
  simp only [guiraudBiBoxesHeat, propagateDemands, Nat.add_zero, (skip h).1, (skip h).2,
    (skip h.symm).1, (skip h.symm).2]
  exact Nat.add_comm _ _

theorem guiraudBiBoxesHeat_peiffer_swap_invariant (pre post : List PolyOpBox)
    (a b : PolyOpBox) (x y : Wires) (h : peifferIndependent a b = true) :
    let L := pre ++ [a,b] ++ post
    let R := pre ++ [b,a] ++ post
    propagateCurrents x L = propagateCurrents x R ∧
    propagateDemands y L = propagateDemands y R ∧
    guiraudBiBoxesHeat x y L = guiraudBiBoxesHeat x y R := by
  obtain ⟨hc,hd,hh⟩ := independent_pair (propagateCurrents x pre) (propagateDemands y post) (separate h)
  simp only [List.append_assoc, guiraudBiBoxesHeat_append, propagateCurrents_append,
    propagateDemands_append, hc, hd, hh, and_self]

/-- Equal interfaces, a box permutation with multiplicities, and the same
observations for every choice of external loads. -/
@[expose] def HypergraphSemEquiv (G H : MDACospan) : Prop :=
  G.inputs = H.inputs ∧ G.outputs = H.outputs ∧ G.boxes.Perm H.boxes ∧
  ∀ x y, propagateCurrents x G.boxes = propagateCurrents x H.boxes ∧
    propagateDemands y G.boxes = propagateDemands y H.boxes ∧
    guiraudBiContextualHeat x y G = guiraudBiContextualHeat x y H

theorem peifferSwapBoxes_equiv (inputs outputs : List Nat) (pre post : List PolyOpBox)
    (a b : PolyOpBox) (rankOf x y : Wires) (hDistinct : a ≠ b) (h : peifferIndependent a b = true) :
    let G : MDACospan := ⟨inputs, outputs, pre ++ [a,b] ++ post⟩
    let H : MDACospan := ⟨inputs, outputs, pre ++ [b,a] ++ post⟩
    G ≠ H ∧ HypergraphSemEquiv G H ∧ isAcyclicByRank rankOf G = isAcyclicByRank rankOf H ∧
    guiraudTotalHeat x y G = guiraudTotalHeat x y H := by
  intro G H
  have perm : G.boxes.Perm H.boxes :=
    ((List.Perm.swap b a []).append_left pre).append_right post
  refine ⟨?_, ⟨rfl, rfl, perm, fun u v => guiraudBiBoxesHeat_peiffer_swap_invariant pre post a b u v h⟩,
    ?_, (guiraudBiBoxesHeat_peiffer_swap_invariant pre post a b x y h).2.2⟩
  · intro he
    have e : pre ++ [a,b] ++ post = pre ++ [b,a] ++ post := congrArg MDACospan.boxes he
    exact hDistinct (List.cons.inj (List.append_cancel_left (List.append_cancel_right e))).1
  · unfold isAcyclicByRank
    exact perm.all_eq

theorem disjointNat_spec (xs ys : List Nat) :
    disjointNat xs ys = true ↔ ∀ w ∈ xs, w ∉ ys := by
  simp only [disjointNat, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, memNat_eq_true_iff]

private theorem disjointNat_append_right (xs ys zs : List Nat) :
    disjointNat xs (ys ++ zs) = (disjointNat xs ys && disjointNat xs zs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, disjointNat_spec, List.mem_append, not_or, forall_and]

/-- No earlier box or external input can distinguish the ordering of later definitions. -/
private theorem swap_disjoint_outputs (xs : List Nat) (pre post : List PolyOpBox) (a b : PolyOpBox) :
    disjointNat xs ((pre ++ [a,b] ++ post).flatMap PolyOpBox.outPorts) =
    disjointNat xs ((pre ++ [b,a] ++ post).flatMap PolyOpBox.outPorts) := by
  simp only [List.flatMap_append, List.flatMap_cons, disjointNat_append_right,
    Bool.and_left_comm, Bool.and_comm]

/-- Disjoint boxes can exchange places without introducing a forward reference
or a second producer. All prefix checks depend only on the set of later outputs. -/
theorem isScheduled_peiffer_swap (pre post : List PolyOpBox) (a b : PolyOpBox)
    (h : peifferIndependent a b = true) :
    isScheduled (pre ++ [a,b] ++ post) = isScheduled (pre ++ [b,a] ++ post) := by
  induction pre with
  | nil =>
    have avoids : ∀ {u v}, Separate u v →
        disjointNat u.inPorts v.outPorts = true ∧ disjointNat u.outPorts v.outPorts = true := by
      intro u v huv
      exact ⟨(disjointNat_spec _ _).mpr fun w hw hv =>
        huv w (List.mem_append_left _ hw) (List.mem_append_right _ hv),
        (disjointNat_spec _ _).mpr fun w hw hv =>
        huv w (List.mem_append_right _ hw) (List.mem_append_right _ hv)⟩
    have ab := avoids (separate h)
    have ba := avoids (separate h).symm
    simp only [List.nil_append, List.cons_append, isScheduled, List.flatMap_cons,
      disjointNat_append_right, ab.1, ab.2, ba.1, ba.2, Bool.true_and,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  | cons c pre ih =>
    simp only [List.cons_append, isScheduled, ih, disjointNat_append_right, swap_disjoint_outputs _ pre post a b]

/-- Exchange preserves valid schedules, including disjointness of declared
inputs from all produced wires. -/
theorem peifferSwap_preserves_validSchedule (inputs outputs : List Nat) (pre post : List PolyOpBox)
    (a b : PolyOpBox) (h : peifferIndependent a b = true)
    (valid : scheduledCospan ⟨inputs, outputs, pre ++ [a,b] ++ post⟩ = true) :
    scheduledCospan ⟨inputs, outputs, pre ++ [b,a] ++ post⟩ = true := by
  unfold scheduledCospan at valid ⊢
  rw [isScheduled_peiffer_swap pre post a b h, swap_disjoint_outputs inputs pre post a b] at valid
  exact valid

/-- Two independently duplicated branches between a shared source and a braid. -/
theorem peifferSwap_preserves_validSchedule_witness :
    let pre := [dupBox 0 0 1 2]
    let a := dupBox 1 1 3 4
    let b := dupBox 2 2 5 6
    let post := [braidBox 3 3 5 7 8]
    let valid := fun bs => scheduledCospan ⟨[0], [4,6,7,8], bs⟩ = true
    peifferIndependent a b = true ∧ valid (pre ++ [a,b] ++ post) ∧
    peifferSwapBoxes pre a b post = some (pre ++ [b,a] ++ post) ∧ valid (pre ++ [b,a] ++ post) := by
  intro pre a b post valid
  have h : peifferIndependent a b = true := by decide
  have hs : valid (pre ++ [a,b] ++ post) := by decide
  exact ⟨h, hs, rfl, peifferSwap_preserves_validSchedule [0] [4,6,7,8] pre post a b h hs⟩

/-! ### Strict decrease with fresh internal wires (Guiraud §5)

In a convex, topologically scheduled replacement, only post's input reads
can observe changed forward values. Only pre's output reads can observe
changed demands. The proof works for any contiguous replacement satisfying
these two separation properties. -/

private theorem cur_frame (x : Wires) (bs : List PolyOpBox) (w : Nat)
    (h : ∀ b ∈ bs, w ∉ b.outPorts) : propagateCurrents x bs w = x w := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [propagateCurrents, ih _ (fun c hc => h c (.tail _ hc)), stepCurrents, ite_eq_right (h b (.head _))]

private theorem dem_frame (y : Wires) (bs : List PolyOpBox) (w : Nat)
    (h : ∀ b ∈ bs, w ∉ footprint b) : propagateDemands y bs w = y w := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [propagateDemands, dem_outside _ _ w (h b (.head _)), ih (fun c hc => h c (.tail _ hc))]

private theorem heat_drop (pre lhs rhs post : List PolyOpBox) (x y : Wires)
    (hf : ∀ b ∈ post, ∀ w ∈ b.inPorts,
      propagateCurrents (propagateCurrents x pre) rhs w ≤ propagateCurrents (propagateCurrents x pre) lhs w)
    (hb : ∀ b ∈ pre, ∀ w ∈ b.outPorts,
      propagateDemands (propagateDemands y post) rhs w ≤ propagateDemands (propagateDemands y post) lhs w)
    (hd : guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) rhs <
      guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) lhs) :
    guiraudBiBoxesHeat x y (pre ++ rhs ++ post) < guiraudBiBoxesHeat x y (pre ++ lhs ++ post) := by
  simp only [List.append_assoc, guiraudBiBoxesHeat_append, propagateDemands_append]
  exact Nat.add_lt_add_of_le_of_lt
    (guiraudBiBoxesHeat_mono_on pre (fun _ _ _ _ => Nat.le_refl _) hb)
    (Nat.add_lt_add_of_lt_of_le hd (guiraudBiBoxesHeat_mono_on post hf (fun _ _ _ _ => Nat.le_refl _)))

/-- A topological schedule with unique producers separates earlier writes
from all definitions in a subsequent match. -/
private theorem scheduled_writes {inputs outputs pre part post}
    (h : scheduledMatch inputs outputs pre part post = true)
    (a : PolyOpBox) (ha : a ∈ pre) (w : Nat) (hw : w ∈ a.outPorts)
    (b : PolyOpBox) (hb : b ∈ part) : w ∉ b.outPorts := by
  have hs : isScheduled (pre ++ part ++ post) = true := by
    simp only [scheduledMatch, scheduledCospan, Bool.and_eq_true] at h
    exact h.1.1.1
  clear h
  induction pre with
  | nil => contradiction
  | cons u us ih =>
    simp only [List.cons_append, isScheduled, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp ha with rfl | ha
    · have hn := List.all_eq_true.mp hs.1.1.2 w hw
      intro hout
      have hm : w ∈ ((us ++ part) ++ post).flatMap PolyOpBox.outPorts :=
        List.mem_flatMap.mpr ⟨b,List.mem_append_left _ (List.mem_append_right _ hb),hout⟩
      rw [(memNat_eq_true_iff _ _).mpr hm] at hn
      contradiction
    · exact ih ha hs.2

/-- Every shared wire observable across the cut is in the relevant interface.
In particular, an output read downstream must have a definition on both
sides. An unrelated wire bypassing the match may still be read by the suffix. -/
@[expose] def interfaceScoped (subIn subOut : List Nat) (pre lhs rhs post : List PolyOpBox) : Prop :=
  (∀ a ∈ pre, ∀ w ∈ a.outPorts, ∀ b ∈ lhs ++ rhs, w ∈ b.inPorts → w ∈ subIn) ∧
  (∀ a ∈ post, ∀ w ∈ a.inPorts,
    (w ∈ subOut ↔ w ∈ lhs.flatMap PolyOpBox.outPorts) ∧
    (w ∈ subOut ↔ w ∈ rhs.flatMap PolyOpBox.outPorts))

theorem interfaceScoped_retains_output {subIn subOut pre lhs rhs post}
    (scope : interfaceScoped subIn subOut pre lhs rhs post) {a : PolyOpBox} (ha : a ∈ post)
    {w : Nat} (hw : w ∈ a.inPorts) (defined : w ∈ lhs.flatMap PolyOpBox.outPorts) :
    w ∈ rhs.flatMap PolyOpBox.outPorts :=
  (scope.2 a ha w hw).2.mp ((scope.2 a ha w hw).1.mpr defined)

theorem compare_observations (R : Nat → Nat → Prop) (refl : ∀ n, R n n)
    (inputs outputs subIn subOut : List Nat) (pre lhs rhs post : List PolyOpBox) (x y : Wires)
    (before : scheduledMatch inputs outputs pre lhs post = true)
    (after : scheduledMatch inputs outputs pre rhs post = true)
    (scope : interfaceScoped subIn subOut pre lhs rhs post)
    (hf : ∀ w ∈ subOut,
      R (propagateCurrents (propagateCurrents x pre) rhs w) (propagateCurrents (propagateCurrents x pre) lhs w))
    (hb : ∀ w ∈ subIn,
      R (propagateDemands (propagateDemands y post) rhs w) (propagateDemands (propagateDemands y post) lhs w)) :
    (∀ a ∈ post, ∀ w ∈ a.inPorts,
      R (propagateCurrents (propagateCurrents x pre) rhs w) (propagateCurrents (propagateCurrents x pre) lhs w)) ∧
    (∀ a ∈ pre, ∀ w ∈ a.outPorts,
      R (propagateDemands (propagateDemands y post) rhs w) (propagateDemands (propagateDemands y post) lhs w)) := by
  constructor
  · intro a ha w hw
    by_cases h : w ∈ subOut
    · exact hf w h
    · have out := scope.2 a ha w hw
      rw [cur_frame _ rhs w (fun b h' hw' => h (out.2.mpr (List.mem_flatMap.mpr ⟨b,h',hw'⟩))),
          cur_frame _ lhs w (fun b h' hw' => h (out.1.mpr (List.mem_flatMap.mpr ⟨b,h',hw'⟩)))]
      exact refl _
  · intro a ha w hw
    by_cases h : w ∈ subIn
    · exact hb w h
    · have inp := scope.1 a ha w hw
      have absent : ∀ part, scheduledMatch inputs outputs pre part post = true →
          (∀ b ∈ part, b ∈ lhs ++ rhs) → ∀ b ∈ part, w ∉ footprint b := by
        intro part hs sub b hb' he
        rcases List.mem_append.mp he with hin | hout
        · exact h (inp b (sub b hb') hin)
        · exact scheduled_writes hs a ha w hw b hb' hout
      rw [dem_frame _ rhs w (absent rhs after (fun _ he => List.mem_append_right _ he)),
          dem_frame _ lhs w (absent lhs before (fun _ he => List.mem_append_left _ he))]
      exact refl _

/-- The inequalities use the cut alone. The two schedule checks restrict
the raw scan lemma to convex matches in topological order. -/
theorem guiraudBiContextualHeat_interface_strict_decrease
    (inputs outputs subIn subOut : List Nat) (pre lhs rhs post : List PolyOpBox) (x y : Wires)
    (before : scheduledMatch inputs outputs pre lhs post = true)
    (after : scheduledMatch inputs outputs pre rhs post = true)
    (scope : interfaceScoped subIn subOut pre lhs rhs post)
    (hf : ∀ w ∈ subOut,
      propagateCurrents (propagateCurrents x pre) rhs w ≤ propagateCurrents (propagateCurrents x pre) lhs w)
    (hb : ∀ w ∈ subIn,
      propagateDemands (propagateDemands y post) rhs w ≤ propagateDemands (propagateDemands y post) lhs w)
    (hd : guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) rhs <
      guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) lhs) :
    guiraudBiContextualHeat x y ⟨inputs, outputs, pre ++ rhs ++ post⟩ <
    guiraudBiContextualHeat x y ⟨inputs, outputs, pre ++ lhs ++ post⟩ := by
  obtain ⟨cur,dem⟩ := compare_observations Nat.le Nat.le_refl inputs outputs subIn subOut pre lhs rhs post x y before after scope hf hb
  exact heat_drop pre lhs rhs post x y cur dem hd

theorem guiraudBiContextualHeat_strict_decrease
    (inputs outputs : List Nat) (pre lhs rhs post : List PolyOpBox) (x y : Wires)
    (before : scheduledMatch inputs outputs pre lhs post = true)
    (after : scheduledMatch inputs outputs pre rhs post = true)
    (retain : ∀ a ∈ post, ∀ w ∈ a.inPorts,
      w ∈ lhs.flatMap PolyOpBox.outPorts ↔ w ∈ rhs.flatMap PolyOpBox.outPorts)
    (hf : ∀ w,
      propagateCurrents (propagateCurrents x pre) rhs w ≤ propagateCurrents (propagateCurrents x pre) lhs w)
    (hb : ∀ w,
      propagateDemands (propagateDemands y post) rhs w ≤ propagateDemands (propagateDemands y post) lhs w)
    (hd : guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) rhs <
      guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post) lhs) :
    guiraudBiContextualHeat x y ⟨inputs, outputs, pre ++ rhs ++ post⟩ <
    guiraudBiContextualHeat x y ⟨inputs, outputs, pre ++ lhs ++ post⟩ :=
  guiraudBiContextualHeat_interface_strict_decrease inputs outputs
    (pre.flatMap PolyOpBox.outPorts) (lhs.flatMap PolyOpBox.outPorts) pre lhs rhs post x y before after
    ⟨fun a ha _ hw _ _ _ => List.mem_flatMap.mpr ⟨a,ha,hw⟩,
     fun a ha w hw => ⟨Iff.rfl, retain a ha w hw⟩⟩
    (fun w _ => hf w) (fun w _ => hb w) hd

abbrev guiraudTotalHeat_strict_decrease_of_convex_dpoi :=
  guiraudBiContextualHeat_interface_strict_decrease

/-! ### Port, exchange and replacement witnesses -/

theorem guiraud_braid (x y : Wires) :
    let b := braidBox 10 0 1 2 3
    boxOutgoingCurrent x b 0 = x 1 ∧ boxOutgoingCurrent x b 1 = x 0 ∧
    boxIncomingDemand y b 0 = y 3 ∧ boxIncomingDemand y b 1 = y 2 ∧ boxHeat x y b = 0 := by
  change 0 * x 0 + (1 * x 1 + 0) + 0 = x 1 ∧ 1 * x 0 + (0 * x 1 + 0) + 0 = x 0 ∧
    0 * y 2 + (1 * y 3 + 0) + 0 = y 3 ∧ 1 * y 2 + (0 * y 3 + 0) + 0 = y 2 ∧ _ * 0 = 0
  simp

theorem guiraud_duplication (x y : Wires) (bias : Nat) :
    let b := dupBox 11 0 1 2 bias
    propagateCurrents x [b] 1 = x 0 ∧ propagateCurrents x [b] 2 = x 0 ∧
    boxIncomingDemand y b 0 = y 1 + y 2 + bias ∧
    propagateDemands y [b] 0 = y 1 + y 2 + bias + y 0 := by
  change 1 * x 0 + 0 + 0 = x 0 ∧ 1 * x 0 + 0 + 0 = x 0 ∧
    1 * y 1 + (1 * y 2 + 0) + bias = y 1 + y 2 + bias ∧
    (1 * y 1 + (1 * y 2 + 0) + bias + 0) + y 0 = y 1 + y 2 + bias + y 0
  simp

/-- With only the two output ports loaded, the input receives exactly their sum. -/
theorem guiraudFanOut_duplication_demand_sum_witness (y : Wires) :
    propagateDemands (fun w => if w = 0 then 0 else y w) [dupBox 11 0 1 2] 0 = y 1 + y 2 :=
  (guiraud_duplication (fun _ => 0) (fun w => if w = 0 then 0 else y w) 0).2.2.2

@[expose] def wireGate (id i o heat : Nat) (gain : Nat := 1) : PolyOpBox :=
  { id, inPorts := [i], outPorts := [o], localHeat := heat, currentGain := gain }

theorem guiraud_demand_accumulation :
    let y := fun w : Nat => if w = 1 then 5 else if w = 2 then 7 else 0
    let consumers := [wireGate 1 0 1 1, wireGate 2 0 2 1]
    let repeated : PolyOpBox :=
      { id := 3, inPorts := [0,0], outPorts := [1,2],
        action := .affine [⟨0,[1,0]⟩,⟨0,[0,1]⟩] [⟨0,[1,0]⟩,⟨0,[0,1]⟩] }
    propagateDemands y consumers 0 = 12 ∧ propagateDemands y consumers.reverse 0 = 12 ∧
    propagateDemands y [repeated] 0 = 12 ∧ propagateDemands y [dupBox 4 0 1 2 1] 0 = 13 ∧
    propagateDemands y consumers 1 = 0 ∧
    propagateDemands y [braidBox 5 3 4 1 2] 3 = 7 ∧ propagateDemands y [braidBox 5 3 4 1 2] 4 = 5 ∧
    propagateCurrents y [braidBox 5 1 2 3 4] 3 = 7 ∧ propagateCurrents y [braidBox 5 1 2 3 4] 4 = 5 ∧
    guiraudBiBoxesHeat (fun _ => 0) y (wireGate 6 3 0 1 :: consumers) = 41 := by
  decide

theorem peifferSwap_concrete_witness :
    let a := wireGate 1 0 2 2
    let b := wireGate 2 1 3 3
    let G : MDACospan := ⟨[0,1], [2,3], [a,b]⟩
    let H : MDACospan := ⟨[0,1], [2,3], [b,a]⟩
    peifferSwapBoxes [] a b [] = some H.boxes ∧ G ≠ H ∧ HypergraphSemEquiv G H := by
  have h := peifferSwapBoxes_equiv [0,1] [2,3] [] [] (wireGate 1 0 2 2) (wireGate 2 1 3 3)
    (fun w => w) (fun _ => 1) (fun _ => 1) (by decide) (by decide)
  exact ⟨rfl, h.1, h.2.1⟩

theorem peiffer_dependent_rejected :
    let a := wireGate 1 0 1 1 2
    let b := wireGate 2 1 2 1
    let heat := guiraudBiBoxesHeat (fun _ => 1) (fun _ => 0)
    heat [a,b] = 7 ∧ heat [b,a] = 4 ∧
    scheduledMatch [0] [2] [] [a,b] [] = true ∧ scheduledMatch [0] [2] [] [b,a] [] = false ∧
    isScheduled [wireGate 1 0 0 1] = false ∧
    isScheduled [a,wireGate 3 2 1 1] = false ∧ peifferSwapBoxes [] a b [] = none ∧
    peifferSwapBoxes [] a (wireGate 3 0 3 1) [] = none ∧
    peifferSwapBoxes [] a (wireGate 4 4 1 1) [] = none := by
  decide

theorem guiraud_convex_dpoi_fusion_witness :
    let lhs := [wireGate 1 0 1 4 2, wireGate 2 1 2 3 2]
    let rhs := [wireGate 12 0 2 4 2]
    let post := [wireGate 3 2 3 5]
    let x : Wires := fun _ => 1
    let y : Wires := fun w => if w = 3 then 1 else 0
    checkConvexDpoi [1,2] ⟨[0],[3],lhs ++ post⟩ = true ∧
    propagateCurrents x lhs 2 = 10 ∧ propagateCurrents x rhs 2 = 4 ∧
    guiraudBiBoxesHeat x y (rhs ++ post) < guiraudBiBoxesHeat x y (lhs ++ post) := by
  intro lhs rhs post x y
  refine ⟨rfl, rfl, rfl, guiraudBiContextualHeat_strict_decrease [0] [3] [] lhs rhs post x y
    (by decide) (by decide) (by simp [post, lhs, rhs, wireGate]) ?_ ?_ ?_⟩
  · intro w
    match w with
    | 0 | 1 | 2 => decide
    | _ + 3 => exact Nat.le_refl _
  · intro w
    match w with
    | 0 | 1 | 2 => decide
    | _ + 3 => exact Nat.le_refl _
  · decide

/-- Merely designating the missing wire as an output cannot save the match. -/
theorem interface_dropped_output_rejected :
    let lhs := [wireGate 1 0 1 7]
    let post := [wireGate 2 1 2 3]
    ¬ interfaceScoped [0] [1] [] lhs [] post := by
  intro lhs post h
  have := interfaceScoped_retains_output h (a := wireGate 2 1 2 3) (by decide)
    (w := 1) (by decide) (by decide)
  contradiction

theorem split_gate_scope :
    interfaceScoped [1] [2] [wireGate 1 0 1 2] [wireGate 2 1 2 8 2]
      [wireGate 4 1 9 1, wireGate 5 9 2 1] [wireGate 3 2 3 2] := by
  simp [interfaceScoped, wireGate]

/-- Splitting a costly gate introduces wire 9 with positive current. The
all-wire inequality fails there. Both nonempty contexts see only the cut. -/
theorem guiraud_fresh_internal_witness :
    let pre := [wireGate 1 0 1 2]
    let lhs := [wireGate 2 1 2 8 2]
    let rhs := [wireGate 4 1 9 1, wireGate 5 9 2 1]
    let post := [wireGate 3 2 3 2]
    let x : Wires := fun w => if w = 0 then 1 else 0
    let y : Wires := fun w => if w = 3 then 7 else 0
    let G : MDACospan := ⟨[0],[3],pre ++ lhs ++ post⟩
    let H : MDACospan := ⟨[0],[3],pre ++ rhs ++ post⟩
    checkConvexDpoi [2] G = true ∧ checkConvexDpoi [4,5] H = true ∧
    isMonogamous G = true ∧ isMonogamous H = true ∧
    propagateCurrents x (pre ++ lhs) 9 < propagateCurrents x (pre ++ rhs) 9 ∧
    interfaceScoped [1] [2] pre lhs rhs post ∧
    guiraudBiContextualHeat x y H < guiraudBiContextualHeat x y G := by
  intro pre lhs rhs post x y G H
  have scope : interfaceScoped [1] [2] pre lhs rhs post := split_gate_scope
  refine ⟨by decide, by decide, by decide, by decide, by decide, scope,
    guiraudBiContextualHeat_interface_strict_decrease [0] [3] [1] [2] pre lhs rhs post x y
      (by decide) (by decide) scope ?_ ?_ ?_⟩
  · intro w hw
    rw [List.mem_singleton.mp hw]
    decide
  · intro w hw
    rw [List.mem_singleton.mp hw]
    decide
  · decide

private theorem separated_operators_witness :
    Separate (braidBox 0 0 1 2 3) (dupBox 1 4 5 6) :=
  separate (by decide)

/-- An unobserved change at wire 9 leaves the gate heat fixed. Increasing
all currents and demands gives the pointwise monotonicity comparison. -/
theorem guiraud_scan_witness :
    let gate := wireGate 1 0 1 2
    let low : Wires := fun _ => 1
    let high : Wires := fun _ => 2
    let other : Wires := fun i => if i = 9 then 8 else 1
    (0 ∉ gate.outPorts ∧ ∀ c ∈ [wireGate 2 1 2 3], 0 ∉ c.outPorts) ∧
    guiraudBiBoxesHeat low low [gate] = guiraudBiBoxesHeat other other [gate] ∧
    guiraudBiBoxesHeat low low [gate] ≤ guiraudBiBoxesHeat high high [gate] := by
  intro gate low high other
  exact ⟨isScheduled_no_forward_reference [] [wireGate 2 1 2 3] gate (by decide) 0 (by decide),
    guiraudBiBoxesHeat_congr [gate] low other low other
      (by simp [low, other, gate, wireGate]) (by simp [low, other, gate, wireGate]),
    guiraudBiBoxesHeat_monotone (fun _ => Nat.le_succ 1) (fun _ => Nat.le_succ 1) [gate]⟩

end Aurora.Core.Polygraph
end
