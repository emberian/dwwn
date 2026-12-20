module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGraph
public import Aurora.Exec.CatgradReverseGate

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude

/-! # Factor the open hypergraph into two monogamous legs

A product input fans out *explicitly*, once to the product and once to the
residual boundary. The two legs agree on the order of these ports without
depending on the particular Kahn order. The reverse leg transposes generators
and exchanges source and target wires in place. Extra wire IDs occupy disjoint
address ranges, so even disconnected components can be compiled independently.
-/

variable {R : Type}

@[expose] def savedSources (e : HgEdge R) : List Nat :=
  match e.1 with
  | .mul => e.2.1
  | .const _ | .copy _ | .add | .scale _ | .matVec _ _ _ => []

@[expose] def residualSources (g : DiffGraph R) : List Nat :=
  (hgEdges g).flatMap savedSources

@[expose] def residualPorts (g : DiffGraph R) : List Nat :=
  (residualSources g).map (resId g.w.size)

@[expose] def forwardGate (n : Nat) (e : HgEdge R) : List (HgEdge R) :=
  match e.1 with
  | .mul =>
    (e.2.1.map fun w => (.copy 2, [w], [resId n w, 2*n + w])) ++
      [(.mul, e.2.1.map (fun w => 2*n + w), e.2.2)]
  | .const _ | .copy _ | .add | .scale _ | .matVec _ _ _ => [e]

/-- No auxiliary allocation at all on linear or affine forward passes. -/
@[expose] def forwardGraph (g : DiffGraph R) : DiffGraph R :=
  if (residualSources g).isEmpty then g
  else packHg (3 * g.w.size) g.s.table.toList (g.t.table.toList ++ residualPorts g)
    ((hgEdges g).flatMap (forwardGate g.w.size))

variable (C : CommRingModel R)

@[expose] def reverseGraph (g : DiffGraph R) : DiffGraph R :=
  packHg (4 * g.w.size) (residualPorts g ++ g.t.table.toList) g.s.table.toList
    ((droppedWires g).map (fun w => (.const C.zero, [], [w])) ++
      (hgEdges g).flatMap (reverseGate C g.w.size))

@[expose] def opticLegs (g : DiffGraph R) : CompiledOptic Unit R :=
  ⟨forwardGraph g, reverseGraph C g, (residualPorts g).length⟩

theorem residualSources_linear (g : DiffGraph R) (h : ∀ op ∈ g.x.toList, op ≠ .mul) :
    residualSources g = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  have hn := h _ (hgEdge_mem _ _ he)
  unfold savedSources
  cases heq : e.1 <;> first | rfl | exact absurd heq hn

theorem forwardGraph_outputs (g : DiffGraph R) :
    (forwardGraph g).t.table.toList = g.t.table.toList ++ residualPorts g := by
  unfold forwardGraph
  split
  · rename_i h
    simp only [residualPorts, List.isEmpty_iff.mp h, List.map_nil, List.append_nil]
  · simp only [packHg, List.toList_toArray]

private theorem residual_mem (g : DiffGraph R) (e : HgEdge R) (he : e ∈ hgEdges g)
    (hm : e.1 = .mul) (w : Nat) (hw : w ∈ e.2.1) : w ∈ residualSources g :=
  List.mem_flatMap.mpr ⟨e, he, by simpa only [savedSources, hm] using hw⟩

private theorem forwardGate_sound (n : Nat) (e : HgEdge R) (v : Nat → R)
    (h : ∀ a ∈ forwardGate n e, satisfied C v a) :
    satisfied C v e ∧ ∀ w ∈ savedSources e, v (resId n w) = v w := by
  rcases e with ⟨op, s, t⟩
  cases op with
  | mul =>
    have cp (w : Nat) (hw : w ∈ s) : [v (resId n w), v (2*n+w)] = [v w, v w] :=
      h _ (List.mem_append_left _ (List.mem_map_of_mem hw))
    have hv : (s.map fun w => 2*n + w).map v = s.map v := by
      rw [List.map_map]
      exact List.map_inj_left.mpr fun w hw => (List.cons.inj (List.cons.inj (cp w hw)).2).1
    have hm : t.map v = gate C .mul ((s.map fun w => 2*n + w).map v) :=
      h _ (List.mem_append_right _ List.mem_cons_self)
    rw [hv] at hm
    exact ⟨hm, fun w hw => (List.cons.inj (cp w hw)).1⟩
  | const _ | copy _ | add | scale _ | matVec _ _ _ =>
    exact ⟨h _ List.mem_cons_self, fun _ hw => nomatch hw⟩

/-- Original wire values solve the original equations. The auxiliary outputs
export exactly the multiplicands in CSR port order. -/
theorem forwardGraph_sound (g : DiffGraph R) (v : Nat → R)
    (hf : ∀ e ∈ hgEdges (forwardGraph g), satisfied C v e) :
    (∀ e ∈ hgEdges g, satisfied C v e) ∧
      ∀ w ∈ residualSources g, v (resId g.w.size w) = v w := by
  unfold forwardGraph at hf
  split at hf
  · rename_i h
    exact ⟨hf, by rw [List.isEmpty_iff.mp h]; exact fun _ hw => nomatch hw⟩
  · rw [hgEdges_pack] at hf
    have hs (e) (he : e ∈ hgEdges g) := forwardGate_sound C g.w.size e v
      (fun a ha => hf a (List.mem_flatMap.mpr ⟨e, he, ha⟩))
    refine ⟨fun e he => (hs e he).1, ?_⟩
    intro w hw
    obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hw
    exact (hs e he).2 w hw

/-- Duality at the graph level follows from the equations of the *emitted*
reverse graph, using the same gate semantics as the primal graph. -/
theorem reverseGraph_pairing (g : DiffGraph R) (v d u : Nat → R)
    (hb : portBalance g = true)
    (hs : ∀ e ∈ hgEdges g, gateShaped e = true)
    (ht : ∀ e ∈ hgEdges g, e.2.2.map d = tangentGate C e.1 (e.2.1.map v) (e.2.1.map d))
    (hr : ∀ w ∈ residualSources g, u (resId g.w.size w) = v w)
    (hu : ∀ e ∈ hgEdges (reverseGraph C g), satisfied C u e) :
    portPair C u d g.t.table.toList = portPair C u d g.s.table.toList := by
  rw [reverseGraph, hgEdges_pack] at hu
  apply boundary_pairing C u d g hb
  · intro w hw
    have hz : [u w] = [C.zero] := hu _ (List.mem_append_left _ (List.mem_map_of_mem hw))
    exact (List.cons.inj hz).1
  intro e he
  obtain ⟨hsrc, htgt⟩ := gateShaped_sizes e (hs e he)
  have heq := reverseGate_sound C g.w.size e v u hsrc htgt
    (fun hm w hw => hr w (residual_mem g e he hm w hw))
    (fun a ha => hu a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ha⟩)))
  unfold portPair
  rw [heq, ht e he]
  exact gate_duality C _ _ _ _ ((List.length_map _).trans hsrc) ((List.length_map _).trans hsrc)
    ((List.length_map _).trans htgt)

end Aurora.Exec.OpenHypergraph

end
