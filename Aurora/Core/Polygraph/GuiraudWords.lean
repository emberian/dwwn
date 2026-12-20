module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudExchange

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Scheduled reduction and termination

In addition to the topological check we require every read (including a
declared global output) to have a source. Consumers can share a wire.
Each step carries the *local* three comparisons of Guiraud §5. -/

@[expose] def validScheduledCospan (G : MDACospan) : Bool :=
  let sources := G.inputs ++ G.boxes.flatMap PolyOpBox.outPorts
  scheduledCospan G && noDupNat G.inputs && noDupNat G.outputs &&
    (G.outputs ++ G.boxes.flatMap PolyOpBox.inPorts).all (fun w => memNat w sources)

abbrev ScheduledCospan := { G : MDACospan // validScheduledCospan G = true }


/-- The exchange also preserves source coverage for every input read and
every declared output. Both lists of wire occurrences are permuted. -/
theorem peifferSwap_preserves_validScheduledCospan (inputs outputs : List Nat)
    (pre post : List PolyOpBox) (a b : PolyOpBox) (h : peifferIndependent a b = true)
    (valid : validScheduledCospan ⟨inputs, outputs, pre ++ [a,b] ++ post⟩ = true) :
    validScheduledCospan ⟨inputs, outputs, pre ++ [b,a] ++ post⟩ = true := by
  have perm := ((List.Perm.swap b a []).append_left pre).append_right post
  have reads := (perm.flatMap_right PolyOpBox.inPorts).append_left outputs
  have sources := (perm.flatMap_right PolyOpBox.outPorts).append_left inputs
  simp only [validScheduledCospan, Bool.and_eq_true, List.all_eq_true, memNat_eq_true_iff] at valid ⊢
  obtain ⟨⟨⟨hs,hi⟩,ho⟩,covers⟩ := valid
  exact ⟨⟨⟨peifferSwap_preserves_validSchedule inputs outputs pre post a b h hs, hi⟩, ho⟩,
    fun w hw => sources.subset (covers w (reads.symm.subset hw))⟩

theorem peifferSwap_preserves_validScheduledCospan_witness :
    let pre := [dupBox 0 0 1 2]
    let a := dupBox 1 1 3 4
    let b := dupBox 2 2 5 6
    let post := [braidBox 3 3 5 7 8]
    ∃ G H : ScheduledCospan,
      G.val = ⟨[0], [4,6,7,8], pre ++ [a,b] ++ post⟩ ∧
      peifferSwapBoxes pre a b post = some H.val.boxes ∧
      G.val ≠ H.val ∧ HypergraphSemEquiv G.val H.val := by
  intro pre a b post
  have valid : validScheduledCospan ⟨[0], [4,6,7,8], pre ++ [a,b] ++ post⟩ = true := by decide
  have h : peifferIndependent a b = true := by decide
  have swapped := peifferSwap_preserves_validScheduledCospan [0] [4,6,7,8] pre post a b h valid
  have eqv := peifferSwapBoxes_equiv [0] [4,6,7,8] pre post a b id id id (by decide) h
  exact ⟨⟨_,valid⟩, ⟨_,swapped⟩, rfl, rfl, eqv.1, eqv.2.1⟩


/-- The smaller graph comes first, as in Lean's `WellFounded` relation. -/
inductive GuiraudScheduledStep (initCur outDem : Wires) :
    ScheduledCospan → ScheduledCospan → Prop where
  | replace {after before : ScheduledCospan} {inputs outputs : List Nat}
      (pre lhs rhs post : List PolyOpBox) (subIn subOut : List Nat)
      (src : before.val = ⟨inputs, outputs, pre ++ lhs ++ post⟩)
      (dst : after.val = ⟨inputs, outputs, pre ++ rhs ++ post⟩)
      (oldMatch : scheduledMatch inputs outputs pre lhs post = true)
      (newMatch : scheduledMatch inputs outputs pre rhs post = true)
      (scope : interfaceScoped subIn subOut pre lhs rhs post)
      (exposedIn : ∀ w ∈ inputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.inPorts → w ∈ subIn)
      (exposedOut : ∀ w ∈ outputs, w ∈ (lhs ++ rhs).flatMap PolyOpBox.outPorts → w ∈ subOut)
      (forward : ∀ w ∈ subOut,
        propagateCurrents (propagateCurrents initCur pre) rhs w ≤
        propagateCurrents (propagateCurrents initCur pre) lhs w)
      (backward : ∀ w ∈ subIn,
        propagateDemands (propagateDemands outDem post) rhs w ≤
        propagateDemands (propagateDemands outDem post) lhs w)
      (localDrop : guiraudBiBoxesHeat (propagateCurrents initCur pre) (propagateDemands outDem post) rhs <
        guiraudBiBoxesHeat (propagateCurrents initCur pre) (propagateDemands outDem post) lhs) :
      GuiraudScheduledStep initCur outDem after before

theorem guiraudScheduledStep_heat_decreases {x y : Wires} {after before : ScheduledCospan}
    (step : GuiraudScheduledStep x y after before) :
    guiraudBiContextualHeat x y after.val < guiraudBiContextualHeat x y before.val := by
  cases step with
  | replace pre lhs rhs post subIn subOut src dst oldMatch newMatch scope _ _ f b d =>
    rw [src, dst]
    exact guiraudBiContextualHeat_interface_strict_decrease _ _ subIn subOut pre lhs rhs post x y
      oldMatch newMatch scope f b d

theorem guiraudScheduledStep_wellFounded (initCur outDem : Wires) :
    WellFounded (GuiraudScheduledStep initCur outDem) :=
  Subrelation.wf (fun step => guiraudScheduledStep_heat_decreases step)
    (measure (fun G : ScheduledCospan => guiraudBiContextualHeat initCur outDem G.val)).wf

theorem guiraudScheduledStep_no_infinite_chain (x y : Wires) (f : Nat → ScheduledCospan) :
    ¬ ∀ n, GuiraudScheduledStep x y (f (n+1)) (f n) := by
  intro chain
  suffices ∀ G : ScheduledCospan, ∀ n, f n = G → False from this (f 0) 0 rfl
  intro G
  induction G using (guiraudScheduledStep_wellFounded x y).induction with
  | h G ih =>
    rintro n rfl
    exact ih _ (chain n) (n+1) rfl

/-- Reduction with no surrounding boxes. Interface equality is sufficient
for the two weak inequalities, but a strict local heat gap is still needed. -/
theorem parallel_step {inputs outputs : List Nat} {lhs rhs : List PolyOpBox}
    {x y : Wires} {old : validScheduledCospan ⟨inputs,outputs,lhs⟩ = true}
    {new : validScheduledCospan ⟨inputs,outputs,rhs⟩ = true}
    (hm : scheduledMatch inputs outputs [] lhs [] = true)
    (hn : scheduledMatch inputs outputs [] rhs [] = true)
    (hf : ∀ w ∈ outputs, propagateCurrents x lhs w = propagateCurrents x rhs w)
    (hb : ∀ w ∈ inputs, propagateDemands y lhs w = propagateDemands y rhs w)
    (hd : guiraudBiBoxesHeat x y rhs < guiraudBiBoxesHeat x y lhs) :
    GuiraudScheduledStep x y ⟨_,new⟩ ⟨_,old⟩ := by
  exact .replace [] lhs rhs [] inputs outputs (by simp) (by simp) hm hn
    (by simp [interfaceScoped]) (fun _ hw _ => hw) (fun _ hw _ => hw)
    (fun w hw => Nat.le_of_eq (hf w hw).symm)
    (fun w hw => Nat.le_of_eq (hb w hw).symm) hd

/-! ### The two interpretations of §6.1

Lemma 6.1.1 treats α as the exceptional equality. Lemma 6.1.2 sends
(i,j) to (j,i+1) at a crossing and charges i+j, orienting that equality.
The lists below use fresh intermediate wires 3,4,5 and the same ordered
boundary 0,1,2 → 6,7,8 on both sides. -/

/-- Restrict an externally supplied load to declared outputs. -/
@[expose] def boundaryLoads (outs : List Nat) (y : Wires) : Wires :=
  fun w => if w ∈ outs then y w else 0

@[expose] def crossing (strict : Bool) (id a b c d : Nat) : PolyOpBox :=
  if strict then
    { id, inPorts := [a,b], outPorts := [c,d]
      action := .affine [⟨0,[0,1]⟩,⟨1,[1,0]⟩] [⟨0,[0,1]⟩,⟨0,[1,0]⟩]
      heatLaw := .polynomial 0 [1,1] [] [] [] }
  else
    { braidBox id a b c d with heatLaw := .resourceCrossing }

@[expose] def braidWord (strict right : Bool) : List PolyOpBox :=
  let τ := crossing strict
  if right then [τ 1 0 1 3 4, τ 2 4 2 5 8, τ 3 3 5 6 7]
  else [τ 1 1 2 3 4, τ 2 0 3 6 5, τ 3 5 4 7 8]

@[expose] def braidDiagram (strict right : Bool) : ScheduledCospan :=
  ⟨⟨[0,1,2],[6,7,8],braidWord strict right⟩, by cases strict <;> cases right <;> decide⟩

theorem braidWord_currents (strict right : Bool) (x : Wires) :
    let z := propagateCurrents x (braidWord strict right)
    let b := if strict then 1 else 0
    z 6 = x 2 ∧ z 7 = x 1 + b ∧ z 8 = x 0 + 2*b := by
  cases strict <;> cases right <;>
    simp [braidWord, crossing, braidBox, propagateCurrents, stepCurrents, boxOutgoingCurrent,
      List.idxOf_cons, rowValue, weightedPorts] <;> omega

theorem braidWord_demands (strict right : Bool) (y : Wires) :
    let z := propagateDemands (boundaryLoads [6,7,8] y) (braidWord strict right)
    z 0 = y 8 ∧ z 1 = y 7 ∧ z 2 = y 6 := by
  cases strict <;> cases right <;>
    simp [braidWord, crossing, braidBox, propagateDemands, stepDemands, boxIncomingDemand,
      collectDemand, rowValue, weightedPorts, boundaryLoads]

/-- The image of the first interpretation under summing generator values
has the same three summands in reverse order. -/
theorem braidWord_resource_balance (x y : Wires) :
    let h := guiraudBiBoxesHeat x (boundaryLoads [6,7,8] y)
    h (braidWord false false) = h (braidWord false true) := by
  simp [braidWord, crossing, braidBox, guiraudBiBoxesHeat, boxHeat, propagateDemands, stepDemands,
    boxIncomingDemand, collectDemand, stepCurrents, boxOutgoingCurrent, List.idxOf_cons, rowValue,
    weightedPorts, boundaryLoads]
  omega

theorem braidWord_heat (right : Bool) (x y : Wires) :
    guiraudBiBoxesHeat x y (braidWord true right) =
      2*x 0 + 2*x 1 + 2*x 2 + (if right then 1 else 2) := by
  cases right <;>
    simp [braidWord, crossing, guiraudBiBoxesHeat, boxHeat, stepCurrents, boxOutgoingCurrent,
      List.idxOf_cons, rowValue, weightedPorts] <;> omega

/-- Yang–Baxter α. The first equality is the exception in Lemma 6.1.1.
The strict gap comes from the second interpretation of Lemma 6.1.2. -/
theorem guiraud_lemma_6_1_1_braid_orientation (x y : Wires) :
    let d := boundaryLoads [6,7,8] y
    let h := guiraudBiBoxesHeat x d
    h (braidWord false false) = h (braidWord false true) ∧
    h (braidWord true false) = h (braidWord true true) + 1 ∧
    GuiraudScheduledStep x d (braidDiagram true true) (braidDiagram true false) := by
  intro d h
  have gap : h (braidWord true false) = h (braidWord true true) + 1 := by
    unfold h
    rw [braidWord_heat, braidWord_heat]
    rfl
  refine ⟨braidWord_resource_balance x y, gap, parallel_step (by decide) (by decide) ?_ ?_ ?_⟩
  · have ⟨a,b,c⟩ := braidWord_currents true false x
    have ⟨a',b',c'⟩ := braidWord_currents true true x
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact a.trans a'.symm
    · exact b.trans b'.symm
    · exact c.trans c'.symm
  · have ⟨a,b,c⟩ := braidWord_demands true false y
    have ⟨a',b',c'⟩ := braidWord_demands true true y
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact a.trans a'.symm
    · exact b.trans b'.symm
    · exact c.trans c'.symm
  · exact Nat.lt_of_succ_le (Nat.le_of_eq gap.symm)

/-- A cross term can select a specific input and the opposite output load. -/
theorem guiraud_cross_heat (x y : Wires) :
    boxHeat x y { braidBox 0 0 1 2 3 with heatLaw := .polynomial 0 [] [] [1] [0,1] } =
      x 0 * y 3 := by
  simp [boxHeat, braidBox, weightedPorts]

/-- Unary local duplication from §6.1, evaluated at generator n ↦ n.
φ advances its current by one, returns the output demand and charges it.
δ copies the current, returns j+k+1 and charges i+k. -/
@[expose] def duplicationWord (distributed : Bool) : List PolyOpBox :=
  let φ := fun id a b => { wireGate id a b 0 with heatLaw := .polynomial 0 [] [1] [] [] }
  let δ := fun a b c => { dupBox 0 a b c 1 with heatLaw := .polynomial 0 [1] [0,1] [] [] }
  if distributed then [δ 0 3 4, φ 1 3 1, φ 2 4 2] else [φ 1 0 3, δ 3 1 2]

@[expose] def duplicationDiagram (distributed : Bool) : ScheduledCospan :=
  ⟨⟨[0],[1,2],duplicationWord distributed⟩, by cases distributed <;> decide⟩

theorem duplicationWord_currents (distributed : Bool) (x : Wires) :
    let z := propagateCurrents x (duplicationWord distributed)
    z 1 = 1 + x 0 ∧ z 2 = 1 + x 0 := by
  cases distributed <;> simp [duplicationWord, dupBox, wireGate, propagateCurrents, stepCurrents,
    boxOutgoingCurrent, List.idxOf_cons, rowValue, weightedPorts, boxIncomingCurrent, sumListNat]

theorem duplicationWord_demands (distributed : Bool) (y : Wires) :
    propagateDemands (boundaryLoads [1,2] y) (duplicationWord distributed) 0 = y 1 + y 2 + 1 := by
  cases distributed <;> simp [duplicationWord, dupBox, wireGate, propagateDemands, stepDemands,
    boxIncomingDemand, collectDemand, rowValue, weightedPorts, boundaryLoads, boxOutgoingDemand, sumListNat]

theorem duplicationWord_heat (distributed : Bool) (x y : Wires) :
    guiraudBiBoxesHeat x (boundaryLoads [1,2] y) (duplicationWord distributed) =
      x 0 + y 1 + 2*y 2 + (if distributed then 0 else 2) := by
  cases distributed <;>
    simp [duplicationWord, dupBox, wireGate, guiraudBiBoxesHeat, boxHeat, propagateDemands, stepDemands,
      boxIncomingDemand, collectDemand, stepCurrents, boxOutgoingCurrent, rowValue,
      weightedPorts, boundaryLoads, boxOutgoingDemand, sumListNat, boxIncomingCurrent] <;> omega

/-- δ ∘ φ → (φ ⊗ φ) ∘ δ. This is the unary instance of the first
interpretation (Lemma 6.1.1). The second interpretation makes δ free. -/
theorem guiraud_lemma_6_1_2_duplication_orientation (x y : Wires) :
    let d := boundaryLoads [1,2] y
    guiraudBiBoxesHeat x d (duplicationWord false) = guiraudBiBoxesHeat x d (duplicationWord true) + 2 ∧
    GuiraudScheduledStep x d (duplicationDiagram true) (duplicationDiagram false) := by
  intro d
  have gap : guiraudBiBoxesHeat x d (duplicationWord false) =
      guiraudBiBoxesHeat x d (duplicationWord true) + 2 := by
    unfold d
    rw [duplicationWord_heat, duplicationWord_heat]
    rfl
  refine ⟨gap, parallel_step (by decide) (by decide) ?_ ?_ ?_⟩
  · intro w hw
    have a := duplicationWord_currents false x
    have b := duplicationWord_currents true x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact a.1.trans b.1.symm
    · exact a.2.trans b.2.symm
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact (duplicationWord_demands false y).trans (duplicationWord_demands true y).symm
  · rw [gap]
    exact Nat.lt_add_of_pos_right (by decide)

/-- Closed nonempty examples of the step relation with independently chosen
boundary valuations, including the formerly neutral braid. -/
theorem guiraudScheduledStep_witness :
    let x := fun w : Nat => w + 1
    let y := fun w : Nat => w + 2
    GuiraudScheduledStep x (boundaryLoads [6,7,8] y) (braidDiagram true true) (braidDiagram true false) ∧
    GuiraudScheduledStep x (boundaryLoads [1,2] y) (duplicationDiagram true) (duplicationDiagram false) :=
  ⟨(guiraud_lemma_6_1_1_braid_orientation _ _).2.2,
   (guiraud_lemma_6_1_2_duplication_orientation _ _).2⟩

end Aurora.Core.Polygraph
end
