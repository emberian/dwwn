module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudWords
import Std.Data.HashSet.Lemmas

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Relative termination (§6.1)

The first comparison may leave a class of exceptional steps tied. The
reduction below isolates that class by well-founded induction, for any
well-founded heat order. For the concrete words above, the first pass
changes only the interpretation of crossings. -/

/-- Guiraud's relative termination argument (Lemma 6.1.1). For a family
of rules, the premises are the inclusion and the per-rule comparisons. -/
theorem guiraud_relative_termination {M : Type} {lt : M → M → Prop}
    {allSteps ties : ScheduledCospan → ScheduledCospan → Prop} (rank : ScheduledCospan → M)
    (wf : WellFounded lt) (incl : Subrelation ties allSteps)
    (cmp : ∀ {a b}, allSteps a b → lt (rank a) (rank b) ∨ (rank a = rank b ∧ ties a b)) :
    WellFounded allSteps ↔ WellFounded ties := by
  refine ⟨Subrelation.wf incl, fun tied => ⟨fun b => ?_⟩⟩
  suffices ∀ m, ∀ a, rank a = m → Acc allSteps a from this _ b rfl
  intro m
  induction m using wf.induction with
  | h m lower =>
    intro a
    induction a using tied.induction with
    | h a smaller =>
      intro he
      apply Acc.intro
      intro c hc
      rcases cmp hc with h | ⟨h,t⟩
      · rw [he] at h
        exact lower _ h c rfl
      · exact smaller c t (h.trans he)

/-- First interpretation for the strict crossing signature. Wiring and
all unrelated box interpretations remain unchanged. -/
@[expose] def firstPassBox (b : PolyOpBox) : PolyOpBox :=
  match b.inPorts, b.outPorts with
  | [a,c], [d,e] =>
    if b = crossing true b.id a c d e then crossing false b.id a c d e else b
  | _, _ => b

private theorem firstPass_ports (b : PolyOpBox) :
    (firstPassBox b).inPorts = b.inPorts ∧ (firstPassBox b).outPorts = b.outPorts := by
  unfold firstPassBox
  split
  · split
    · rename_i eq
      exact ⟨(congrArg PolyOpBox.inPorts eq).symm, (congrArg PolyOpBox.outPorts eq).symm⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem firstPass_valid (g : MDACospan) :
    validScheduledCospan {g with boxes := g.boxes.map firstPassBox} = validScheduledCospan g := by
  have outs (bs : List PolyOpBox) :
      (bs.map firstPassBox).flatMap PolyOpBox.outPorts = bs.flatMap PolyOpBox.outPorts := by
    simp only [List.flatMap_map, (firstPass_ports _).2]
  have ins (bs : List PolyOpBox) :
      (bs.map firstPassBox).flatMap PolyOpBox.inPorts = bs.flatMap PolyOpBox.inPorts := by
    simp only [List.flatMap_map, (firstPass_ports _).1]
  have sched (bs : List PolyOpBox) : isScheduled (bs.map firstPassBox) = isScheduled bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, isScheduled, outs, (firstPass_ports b).1, (firstPass_ports b).2, ih]
  simp only [validScheduledCospan, scheduledCospan, outs, ins, sched]

@[expose] def firstPass (g : ScheduledCospan) : ScheduledCospan :=
  ⟨{g.val with boxes := g.val.boxes.map firstPassBox}, (firstPass_valid g.val).trans g.property⟩

@[expose] def scheduledHeat (x y : Wires) (G : ScheduledCospan) : Nat :=
  guiraudBiContextualHeat x (boundaryLoads G.val.outputs y) G.val

/-- Materialize the boundary once so that reading the external load
does not scan the output list for every visited wire. -/
def scheduledHeatFast (x y : Wires) (G : ScheduledCospan) : Nat :=
  let outs := Std.HashSet.ofList G.val.outputs
  guiraudBiBoxesHeatFast x (fun w => if outs.contains w then y w else 0) G.val.boxes

@[csimp] theorem scheduledHeat_csimp : scheduledHeat = scheduledHeatFast := by
  funext x y G
  simp [scheduledHeat, guiraudBiContextualHeat, scheduledHeatFast, guiraudBiBoxesHeat_csimp,
    Std.HashSet.contains_ofList]
  rfl

/-- Fix the external loads once for an entire chain of parallel diagrams. -/
@[expose] def BoundaryStep (x y : Wires) (a b : ScheduledCospan) : Prop :=
  GuiraudScheduledStep x (boundaryLoads b.val.outputs y) a b

theorem BoundaryStep.decreases {x y : Wires} {a b : ScheduledCospan}
    (h : BoundaryStep x y a b) : scheduledHeat x y a < scheduledHeat x y b := by
  have eq : a.val.outputs = b.val.outputs := by
    unfold BoundaryStep at h
    cases h with
    | replace _ _ _ _ _ _ src dst _ _ _ _ _ _ _ _ => rw [src, dst]
  unfold scheduledHeat
  rw [eq]
  exact guiraudScheduledStep_heat_decreases h

/-- The second order is required only on the equal-heat part of the first. -/
@[expose] def GuiraudTieStep (x y : Wires) (a b : ScheduledCospan) : Prop :=
  scheduledHeat x y (firstPass a) = scheduledHeat x y (firstPass b) ∧ BoundaryStep x y a b

@[expose] def GuiraudResourceStep (x y : Wires) (a b : ScheduledCospan) : Prop :=
  BoundaryStep x y (firstPass a) (firstPass b) ∨ GuiraudTieStep x y a b

theorem guiraud_lemma_6_1_1 (x y : Wires) :
    WellFounded (GuiraudResourceStep x y) ↔ WellFounded (GuiraudTieStep x y) := by
  refine guiraud_relative_termination (fun a => scheduledHeat x y (firstPass a))
    Nat.lt_wfRel.wf (fun h => Or.inr h) ?_
  rintro a b (h | h)
  · exact Or.inl h.decreases
  · exact Or.inr ⟨h.1,h⟩

theorem guiraud_lemma_6_1_2 (x y : Wires) : WellFounded (GuiraudTieStep x y) :=
  Subrelation.wf (fun h => BoundaryStep.decreases h.2) (measure (scheduledHeat x y)).wf

theorem guiraudResourceStep_wellFounded (x y : Wires) : WellFounded (GuiraudResourceStep x y) :=
  (guiraud_lemma_6_1_1 x y).mpr (guiraud_lemma_6_1_2 x y)

theorem guiraudResourceStep_examples (x y : Wires) :
    GuiraudTieStep x y (braidDiagram true true) (braidDiagram true false) ∧
    GuiraudResourceStep x y (braidDiagram true true) (braidDiagram true false) ∧
    GuiraudResourceStep x y (duplicationDiagram true) (duplicationDiagram false) := by
  have tie : GuiraudTieStep x y (braidDiagram true true) (braidDiagram true false) :=
    ⟨(braidWord_resource_balance x y).symm, (guiraud_lemma_6_1_1_braid_orientation x y).2.2⟩
  exact ⟨tie, Or.inr tie, Or.inl (guiraud_lemma_6_1_2_duplication_orientation x y).2⟩

theorem guiraudResourceStep_witness :
    GuiraudTieStep (fun w => w+1) (fun w => w+2)
      (braidDiagram true true) (braidDiagram true false) ∧
    BoundaryStep (fun w => w+1) (fun w => w+2) (duplicationDiagram true) (duplicationDiagram false) ∧
    GuiraudResourceStep (fun w => w+1) (fun w => w+2) (duplicationDiagram true) (duplicationDiagram false) :=
  ⟨(guiraudResourceStep_examples _ _).1, (guiraud_lemma_6_1_2_duplication_orientation _ _).2,
    (guiraudResourceStep_examples _ _).2.2⟩

/-! ### Lifting word calculations through wiring and context

The comparisons below hold for every descending current and every load
that vanishes on internal definitions. The prefix and suffix can share
unrelated wires. Internal wires need no assumptions on their initial currents. -/

@[expose] def WordGap (ins outs : List Nat) (lhs rhs : List PolyOpBox) (gap : Nat) : Prop :=
  ∀ x y : Wires,
    (∀ w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts, w ∉ outs → y w = 0) →
    (∀ w ∈ outs, propagateCurrents x rhs w = propagateCurrents x lhs w) ∧
    (∀ w ∈ ins, propagateDemands y rhs w = propagateDemands y lhs w) ∧
    guiraudBiBoxesHeat x y lhs = guiraudBiBoxesHeat x y rhs + gap

theorem WordGap.rename {ins outs lhs rhs gap} (h : WordGap ins outs lhs rhs gap)
    (ρ κ₁ κ₂ : Nat → Nat) (inj : ∀ a b, ρ a = ρ b → a = b) :
    WordGap (ins.map ρ) (outs.map ρ) (lhs.map (renameBox ρ κ₁)) (rhs.map (renameBox ρ κ₂)) gap := by
  intro x y clean
  have hv : ∀ w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts, w ∉ outs → (y ∘ ρ) w = 0 := by
    intro w hw ho
    have absent : ρ w ∉ outs.map ρ := by
      intro he
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp he
      exact ho (inj _ _ eq ▸ hp)
    apply clean (ρ w) _ absent
    obtain ⟨b,hb,hw'⟩ := List.mem_flatMap.mp hw
    apply List.mem_flatMap.mpr
    rcases List.mem_append.mp hb with hl | hr
    · exact ⟨renameBox ρ κ₁ b,List.mem_append_left _ (List.mem_map_of_mem hl),List.mem_map_of_mem hw'⟩
    · exact ⟨renameBox ρ κ₂ b,List.mem_append_right _ (List.mem_map_of_mem hr),List.mem_map_of_mem hw'⟩
  obtain ⟨f,b,g⟩ := h (x ∘ ρ) (y ∘ ρ) hv
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rw [propagateCurrents_rename _ _ inj, propagateCurrents_rename _ _ inj, f v hv]
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rw [propagateDemands_rename _ _ inj, propagateDemands_rename _ _ inj, b v hv]
  · rw [guiraudBiBoxesHeat_rename _ _ inj, guiraudBiBoxesHeat_rename _ _ inj, g]

private theorem internal_unloaded {ins outs pre lhs rhs post} {outputs : List Nat}
    (scope : interfaceScoped ins outs pre lhs rhs post)
    (exposed : ∀ w ∈ outputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts → w ∈ outs)
    (y : Wires) (w : Nat) (hw : w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts) (ho : w ∉ outs) :
    propagateDemands (boundaryLoads outputs y) post w = 0 := by
  have noRead : ∀ b ∈ post, w ∉ b.inPorts := by
    intro b hb hi
    obtain ⟨hl,hr⟩ := scope.2 b hb w hi
    rw [List.flatMap_append, List.mem_append] at hw
    exact ho (hw.elim hl.mpr hr.mpr)
  have none : w ∉ outputs := fun h => ho (exposed w h hw)
  clear scope
  induction post with
  | nil => exact ite_eq_right none
  | cons b bs ih =>
    have hz := ih (fun c hc => noRead c (.tail _ hc))
    simp only [propagateDemands, stepDemands, ite_eq_right (noRead b (.head _)), hz, ite_self]

/-- Includes heat equality in arbitrary context when the first interpretation
assigns zero gap to a crossing rule. -/
theorem WordGap.context {ins outs lhs rhs gap} (h : WordGap ins outs lhs rhs gap)
    (inputs outputs : List Nat) (pre post : List PolyOpBox) (x y : Wires)
    (before : scheduledMatch inputs outputs pre lhs post = true)
    (after : scheduledMatch inputs outputs pre rhs post = true)
    (scope : interfaceScoped ins outs pre lhs rhs post)
    (exposed : ∀ w ∈ outputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts → w ∈ outs) :
    let d := boundaryLoads outputs y
    guiraudBiBoxesHeat x d (pre ++ lhs ++ post) =
      guiraudBiBoxesHeat x d (pre ++ rhs ++ post) + gap := by
  intro d
  obtain ⟨f,b,g⟩ := h (propagateCurrents x pre) (propagateDemands d post)
    (internal_unloaded scope exposed y)
  obtain ⟨cur,dem⟩ := compare_observations Eq (fun _ => rfl) _ _ _ _ _ _ _ _ x d
    before after scope f b
  simp only [List.append_assoc, guiraudBiBoxesHeat_append, propagateDemands_append]
  rw [guiraudBiBoxesHeat_congr pre x x _ _ (fun _ _ _ _ => rfl) dem,
    guiraudBiBoxesHeat_congr post _ _ d d cur (fun _ _ _ _ => rfl), g]
  omega

/-- Instantiate the local certificate in any well-wired scheduled replacement.
No ambient heat inequality is assumed. -/
theorem WordGap.step {ins outs lhs rhs gap} (h : WordGap ins outs lhs rhs gap)
    (positive : 0 < gap) (x y : Wires)
    {inputs outputs : List Nat} {pre post : List PolyOpBox} {A B : ScheduledCospan}
    (src : B.val = ⟨inputs, outputs, pre ++ lhs ++ post⟩)
    (dst : A.val = ⟨inputs, outputs, pre ++ rhs ++ post⟩)
    (before : scheduledMatch inputs outputs pre lhs post = true)
    (after : scheduledMatch inputs outputs pre rhs post = true)
    (scope : interfaceScoped ins outs pre lhs rhs post)
    (ein : ∀ w ∈ inputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.inPorts → w ∈ ins)
    (eout : ∀ w ∈ outputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts → w ∈ outs) :
    BoundaryStep x y A B := by
  unfold BoundaryStep
  rw [show B.val.outputs = outputs by rw [src]]
  obtain ⟨f,b,g⟩ := h (propagateCurrents x pre) _ (internal_unloaded scope eout y)
  refine .replace pre lhs rhs post ins outs src dst before after scope ein eout
    (fun w hw => Nat.le_of_eq (f w hw)) (fun w hw => Nat.le_of_eq (b w hw)) ?_
  rw [g]
  exact Nat.lt_add_of_pos_right positive

/-- The calculations use no assumption on a pre-existing load at an input.
Only the three intermediate definitions must be fresh. -/
theorem braidWord_gap (strict : Bool) :
    WordGap [0,1,2] [6,7,8] (braidWord strict false) (braidWord strict true)
      (if strict then 1 else 0) := by
  intro x y hz
  have h3 : y 3 = 0 := hz 3 (by cases strict <;> decide) (by decide)
  have h4 : y 4 = 0 := hz 4 (by cases strict <;> decide) (by decide)
  have h5 : y 5 = 0 := hz 5 (by cases strict <;> decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · have ⟨a,b,c⟩ := braidWord_currents strict true x
    have ⟨a',b',c'⟩ := braidWord_currents strict false x
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact a.trans a'.symm
    · exact b.trans b'.symm
    · exact c.trans c'.symm
  · cases strict <;>
      simp [braidWord, crossing, braidBox, propagateDemands, stepDemands, boxIncomingDemand,
        collectDemand, rowValue, weightedPorts, h3, h4, h5]
  · cases strict with
    | true => rw [braidWord_heat, braidWord_heat]; rfl
    | false =>
      simp [braidWord, crossing, braidBox, guiraudBiBoxesHeat, boxHeat, propagateDemands, stepDemands,
        boxIncomingDemand, collectDemand, stepCurrents, boxOutgoingCurrent, List.idxOf_cons, rowValue,
        weightedPorts, h3, h4, h5]
      omega

theorem duplicationWord_gap : WordGap [0] [1,2] (duplicationWord false) (duplicationWord true) 2 := by
  intro x y hz
  have h3 : y 3 = 0 := hz 3 (by decide) (by decide)
  have h4 : y 4 = 0 := hz 4 (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · have a := duplicationWord_currents true x
    have b := duplicationWord_currents false x
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact a.1.trans b.1.symm
    · exact a.2.trans b.2.symm
  · simp [duplicationWord, dupBox, wireGate, propagateDemands, stepDemands,
      boxIncomingDemand, collectDemand, rowValue, weightedPorts, boxOutgoingDemand, sumListNat, h3, h4]
  · simp [duplicationWord, dupBox, wireGate, guiraudBiBoxesHeat, boxHeat, propagateDemands, stepDemands,
      boxIncomingDemand, collectDemand, stepCurrents, boxOutgoingCurrent, rowValue, weightedPorts,
      boxOutgoingDemand, sumListNat, boxIncomingCurrent, h3, h4]
    omega

/-- A nonempty prefix and suffix surround the duplication. This instance
renumbers the rule, checks the cut and derives both the step and exact gap. -/
theorem contextual_duplication_witness :
    let pre := [wireGate 3 0 1 4]
    let post := [wireGate 4 3 9 5]
    let lhs := (duplicationWord false).map (renameBox Nat.succ id)
    let rhs := (duplicationWord true).map (renameBox Nat.succ id)
    let x : Wires := fun _ => 1
    let y : Wires := fun i => i+1
    let d := boundaryLoads [2,9] y
    ∃ A B : ScheduledCospan,
      B.val = ⟨[0],[2,9],pre ++ lhs ++ post⟩ ∧ A.val = ⟨[0],[2,9],pre ++ rhs ++ post⟩ ∧
      BoundaryStep x y A B ∧
      guiraudBiContextualHeat x d B.val = guiraudBiContextualHeat x d A.val + 2 := by
  intro pre post lhs rhs x y d
  let A : ScheduledCospan := ⟨⟨[0],[2,9],pre ++ rhs ++ post⟩, by decide⟩
  let B : ScheduledCospan := ⟨⟨[0],[2,9],pre ++ lhs ++ post⟩, by decide⟩
  have gap : WordGap [1] [2,3] lhs rhs 2 :=
    duplicationWord_gap.rename Nat.succ id id (fun _ _ => Nat.succ.inj)
  have old : scheduledMatch [0] [2,9] pre lhs post = true := by decide
  have new : scheduledMatch [0] [2,9] pre rhs post = true := by decide
  have scope : interfaceScoped [1] [2,3] pre lhs rhs post := by
    simp [interfaceScoped, pre, post, lhs, rhs, duplicationWord, renameBox, wireGate, dupBox]
  have ein : ∀ w ∈ [0], w ∈ (lhs ++ rhs).flatMap PolyOpBox.inPorts → w ∈ [1] := by
    intro w hw
    rw [List.mem_singleton.mp hw]
    decide
  have eout : ∀ w ∈ [2,9], w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts → w ∈ [2,3] := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide
  exact ⟨A, B, rfl, rfl, gap.step (by decide) x y rfl rfl old new scope ein eout,
    gap.context [0] [2,9] pre post x y old new scope eout⟩

/-- Producer uniqueness and consumer uniqueness are independent. The
additive scan accepts sharing, while the monogamy check excludes it. -/
theorem monogamy_and_schedule_regressions :
    let shared : MDACospan := ⟨[0],[1,2],[wireGate 1 0 1 1,wireGate 2 0 2 1]⟩
    let duplicate : MDACospan := ⟨[0,1],[2],[wireGate 1 0 2 1,wireGate 2 1 2 1]⟩
    isMonogamous shared = false ∧ isMonogamous duplicate = false ∧
    validScheduledCospan shared = true ∧ validScheduledCospan duplicate = false ∧
    validScheduledCospan ⟨[0],[1],[]⟩ = false ∧
    validScheduledCospan ⟨[0],[1],[wireGate 1 2 1 1]⟩ = false := by
  decide

end Aurora.Core.Polygraph
end
