module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudShapes

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

@[expose] def braidBox (id a b c d : Nat) : PolyOpBox :=
  let swap : List PortRow := [⟨0,[0,1]⟩,⟨0,[1,0]⟩]
  { id, inPorts := [a,b], outPorts := [c,d], action := .affine swap swap }

@[expose] def dupBox (id a b c : Nat) (bias : Nat := 0) : PolyOpBox :=
  { id, inPorts := [a], outPorts := [b,c],
    action := .affine [⟨0,[1]⟩,⟨0,[1]⟩] [⟨bias,[1,1]⟩] }

/-- Monogamous Directed Acyclic Open Hypergraph (`MDACospan`):
global boundary wires `(inputs, outputs)` connected by a finite list of `HyperBox`es. -/
structure MDACospan where
  inputs  : List Nat
  outputs : List Nat
  boxes   : List HyperBox
  deriving DecidableEq, Repr

/-- **Monogamy Check (`isMonogamous`):**
Every wire has $\le 1$ producer (across global `inputs` and all `box.outPorts`) AND
$\le 1$ consumer (across global `outputs` and all `box.inPorts`). -/
@[expose] def isMonogamous (G : MDACospan) : Bool :=
  let producers := G.inputs ++ G.boxes.flatMap (·.outPorts)
  let consumers := G.outputs ++ G.boxes.flatMap (·.inPorts)
  noDupNat producers && noDupNat consumers

/-- **Rank-Certified Acyclicity (`isAcyclicByRank`):**
Returns `true` iff every wire flows strictly upward in topological rank across every box
(`∀ b ∈ G.boxes, ∀ i ∈ b.inPorts, ∀ o ∈ b.outPorts, rankOf i < rankOf o`). -/
@[expose] def isAcyclicByRank (rankOf : Nat → Nat) (G : MDACospan) : Bool :=
  G.boxes.all fun b =>
    b.inPorts.all fun i =>
      b.outPorts.all fun o => decide (rankOf i < rankOf o)

/-- **Self-Loop Impossibility (`acyclic_no_self_loop`):**
Under `isAcyclicByRank rankOf G = true`, no box in `G` can carry the same wire on both an input
port and an output port. -/
theorem acyclic_no_self_loop (rankOf : Nat → Nat) (G : MDACospan)
    (hAcyc : isAcyclicByRank rankOf G = true)
    (b : HyperBox) (hb : b ∈ G.boxes)
    (w : Nat) (hIn : w ∈ b.inPorts) (hOut : w ∈ b.outPorts) : False := by
  unfold isAcyclicByRank at hAcyc
  have hbAll := List.all_eq_true.mp hAcyc b hb
  have hiAll := List.all_eq_true.mp hbAll w hIn
  have hoLt := of_decide_eq_true (List.all_eq_true.mp hiAll w hOut)
  exact Nat.lt_irrefl (rankOf w) hoLt

/-- **2-Box Cycle Impossibility (`acyclic_no_two_box_cycle`):**
Under `isAcyclicByRank rankOf G = true`, no two boxes `b₁, b₂ ∈ G.boxes` can form a directed cycle
`b₁ —w₁→ b₂ —w₂→ b₁`. -/
theorem acyclic_no_two_box_cycle (rankOf : Nat → Nat) (G : MDACospan)
    (hAcyc : isAcyclicByRank rankOf G = true)
    (b₁ b₂ : HyperBox) (hb₁ : b₁ ∈ G.boxes) (hb₂ : b₂ ∈ G.boxes)
    (w₁ w₂ : Nat)
    (h1Out : w₁ ∈ b₁.outPorts) (h2In : w₁ ∈ b₂.inPorts)
    (h2Out : w₂ ∈ b₂.outPorts) (h1In : w₂ ∈ b₁.inPorts) : False := by
  unfold isAcyclicByRank at hAcyc
  have hLt1 : rankOf w₂ < rankOf w₁ :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hAcyc b₁ hb₁) w₂ h1In) w₁ h1Out)
  have hLt2 : rankOf w₁ < rankOf w₂ :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hAcyc b₂ hb₂) w₁ h2In) w₂ h2Out)
  exact Nat.lt_irrefl (rankOf w₁) (Nat.lt_trans hLt2 hLt1)

/-- Direct wire dependency edge `b₁ → b₂`: `b₁` produces at least one wire consumed by `b₂`. -/
@[expose] def boxEdge (b₁ b₂ : HyperBox) : Bool :=
  b₁.outPorts.any (fun w => memNat w b₂.inPorts)

/-- Fueled outside-box reachability expansion staying outside `subBoxIds`. -/
@[expose] def expandOutsideReach (G : MDACospan) (subBoxIds : List Nat) :
    Nat → List Nat → List Nat
  | 0, frontier => frontier
  | fuel + 1, frontier =>
    let newIds := (G.boxes.filter fun cand =>
      !(memNat cand.id subBoxIds) &&
      !(memNat cand.id frontier) &&
      G.boxes.any fun cur => memNat cur.id frontier && boxEdge cur cand).map (·.id)
    expandOutsideReach G subBoxIds fuel (frontier ++ newIds)

/-- **Convex DPOI Sub-Hypergraph Checker (`checkConvexDpoi`):**
Returns `true` iff no directed path in `G` starts inside `subBoxIds`, exits to a box outside
`subBoxIds`, and later re-enters a box in `subBoxIds` (Bonchi–Gadducci–Kissinger–Sobociński–Zanasi
convexity condition guaranteeing pushout-complement existence in DPOI rewriting). -/
@[expose] def checkConvexDpoi (subBoxIds : List Nat) (G : MDACospan) : Bool :=
  let directOut := (G.boxes.filter fun b =>
    !(memNat b.id subBoxIds) &&
    G.boxes.any fun m => memNat m.id subBoxIds && boxEdge m b).map (·.id)
  let outsideReach := expandOutsideReach G subBoxIds G.boxes.length directOut
  !(G.boxes.any fun u =>
    memNat u.id outsideReach &&
    G.boxes.any fun m => memNat m.id subBoxIds && boxEdge u m)

/-- A topological scan may only read earlier definitions or external
inputs. Multiple consumers are allowed, multiple producers are not. -/
@[expose] def isScheduled : List PolyOpBox → Bool
  | [] => true
  | b::bs =>
    let later := bs.flatMap (·.outPorts)
    noDupNat b.outPorts && disjointNat b.outPorts later &&
      disjointNat b.inPorts (b.outPorts ++ later) && isScheduled bs

/-- A schedule for a cospan must also respect its named external inputs.
Global `outputs` are consumers and may share wires (e.g. `outputs = [0, 0]`). -/
@[expose] def scheduledCospan (G : MDACospan) : Bool :=
  isScheduled G.boxes && disjointNat G.inputs (G.boxes.flatMap (·.outPorts))

/-- The match uses box IDs. Check their uniqueness before testing convexity. -/
@[expose] def scheduledMatch (inputs outputs : List Nat) (pre part post : List PolyOpBox) : Bool :=
  let G : MDACospan := ⟨inputs,outputs,pre ++ part ++ post⟩
  scheduledCospan G && noDupNat (G.boxes.map (·.id)) && checkConvexDpoi (part.map (·.id)) G

/-- Three-box chain `A (id 1: 0→1) → B (id 2: 1→2) → C (id 3: 2→3)`. -/
@[expose] def chainABC : MDACospan :=
  { inputs := [0], outputs := [3],
    boxes := [
      { id := 1, inPorts := [0], outPorts := [1], localHeat := 4 },
      { id := 2, inPorts := [1], outPorts := [2], localHeat := 3 },
      { id := 3, inPorts := [2], outPorts := [3], localHeat := 2 }
    ] }

/-- Convex match `{1, 2}` (`A → B`) is accepted by `checkConvexDpoi`, and `chainABC` is monogamous
and acyclic by wire-identity rank. -/
theorem checkConvexDpoi_convex_accepted :
    isMonogamous chainABC = true ∧
    isAcyclicByRank (fun w => w) chainABC = true ∧
    checkConvexDpoi [1, 2] chainABC = true :=
  ⟨rfl, rfl, rfl⟩

/-- Non-convex match `{1, 3}` (`A` and `C`, skipping intermediate `B`) leaves to `B` and re-enters
at `C`, so `checkConvexDpoi` unconditionally rejects it (`false`). -/
theorem checkConvexDpoi_nonconvex_rejected :
    checkConvexDpoi [1, 3] chainABC = false :=
  rfl

/-- A path entirely inside the match never counts as a path leaving and
re-entering it. In particular all three boxes form a convex match. -/
theorem convex_whole_chain :
    checkConvexDpoi [1,2,3] chainABC = true ∧
    scheduledMatch [0] [3] [] chainABC.boxes [] = true := by
  decide

/-- No input can be supplied by its own box or by any later box. -/
theorem isScheduled_no_forward_reference (pre post : List PolyOpBox) (b : PolyOpBox)
    (h : isScheduled (pre ++ b::post) = true) (w : Nat) (hw : w ∈ b.inPorts) :
    w ∉ b.outPorts ∧ ∀ c ∈ post, w ∉ c.outPorts := by
  induction pre with
  | nil =>
    simp only [List.nil_append, isScheduled, Bool.and_eq_true] at h
    have hd := List.all_eq_true.mp h.1.2 w hw
    have hn : w ∉ b.outPorts ++ post.flatMap (·.outPorts) := by
      intro he
      have hm := (memNat_eq_true_iff _ _).mpr he
      simp only [hm, Bool.not_true, Bool.false_eq_true] at hd
    exact ⟨fun he => hn (List.mem_append_left _ he),
      fun c hc he => hn (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,he⟩))⟩
  | cons a pre ih =>
    rw [List.cons_append, isScheduled] at h
    simp only [Bool.and_eq_true] at h
    exact ih h.2

/-- A path entering a match for the first time is harmless, as is a
path leaving it without a return. Each singleton of a chain is convex. -/
theorem convex_singletons :
    checkConvexDpoi [1] chainABC = true ∧ checkConvexDpoi [2] chainABC = true ∧
    checkConvexDpoi [3] chainABC = true := by
  decide

end Aurora.Core.Polygraph
end
