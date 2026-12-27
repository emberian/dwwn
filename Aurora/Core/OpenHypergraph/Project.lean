module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/

public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Core.OpenHypergraph.OpticSound
public import Aurora.Exec.CatgradOpticPullback
import all Aurora.Core.OpenHypergraph.Net

/-! # The executable CSR graph of a graded net

A net is the spine. Its regime-`r` executable graph keeps the wire count,
the boundary legs and both incidence rows, and replaces each operation by
its `DiffHgOp` image when it has one. The CSR evaluator schedules that graph
by its own layering and accepts only explicit-copy incidence, while the net
is run in list order. Whenever the CSR evaluator answers, the net evaluates
and the outputs are equal; the same holds for the two tangent programs, and
the two compiled reverse programs then pair identically with a direction.
The last section shows that the tangent is the linear part of evaluation:
moving the inputs by a nilsquare multiple of a direction moves every output
by that multiple of its tangent.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax
open Aurora.Exec.OpenHypergraph (DiffGraph HgEdge packHg hgEdges hgEdges_pack gate gateShaped
  gateShaped_sizes hgInputs hgOutputs validPayload hgMatVec evalHg evalWires solveGraph
  graphOrder solveHg solveHg_sound solveHg_unique tangentGate jvpHg forwardGraph
  forwardGraph_sound solveGraph_sound satisfied compileOptic optic_vjp_duality gate_length
  Assignment.put Assignment.visit)

variable {Sig : AlgSig}

@[expose] def HEdge.toGate? (r : Sig.Regime) (e : HEdge Sig) :
    Option (HgEdge (Sig.Carrier r)) :=
  (e.op.toDiffHgOp? r).map fun op => (op, e.srcs, e.tgts)

/-- Fails on the first operation with no gate image in regime `r`. Edge
order is kept, so edge indices agree on both sides. -/
@[expose] def HNet.toDiffGraph? (r : Sig.Regime) (net : HNet Sig) :
    Option (DiffGraph (Sig.Carrier r)) :=
  (net.edges.mapM (HEdge.toGate? r)).map
    (packHg net.wires.length net.inputs net.outputs)

/-- The value one scalar row assigns to its target. -/
@[expose] def rowValue (r : Sig.Regime) (u : RegimeAssign Sig r) (ms : List (Monomial Sig)) :
    Sig.Carrier r :=
  ms.foldr (fun m acc => (Sig.ring r).add (m.value r u) acc) (Sig.ring r).zero

private theorem assign_outside {R β : Type} (val : Nat × β → R) (rs : List (Nat × β))
    (u : Nat → R) (i : Nat) (hi : i ∉ rs.map Prod.fst) :
    rs.foldl (fun u p => fun j => if j = p.1 then val p else u j) u i = u i := by
  induction rs generalizing u with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [List.foldl_cons, ih _ hi.2]
    exact ite_eq_right hi.1

private theorem assign_targets {R β : Type} (val : Nat × β → R) (rs : List (Nat × β))
    (u : Nat → R) (nd : (rs.map Prod.fst).Nodup) :
    (rs.map Prod.fst).map (rs.foldl (fun u p => fun j => if j = p.1 then val p else u j) u) =
      rs.map val := by
  induction rs generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.foldl_cons, List.map_cons, List.map_cons, List.map_cons, ih _ nd.2,
      assign_outside val ps _ p.1 nd.1]
    simp

/-- A row table emitted over the edge's own targets writes each target once
and nothing else. -/
private theorem step_emit {r : Sig.Regime} {e : HEdge Sig} {f : Nat → List (Monomial Sig)}
    (hr : rows e = some (e.tgts.zipIdx.map fun p => (p.1, f p.2))) (nd : e.tgts.Nodup)
    (u : RegimeAssign Sig r) :
    ∃ w, step r u e = some w ∧ (∀ i, i ∉ e.tgts → w i = u i) ∧
      e.tgts.map w = (List.range e.tgts.length).map fun i => rowValue r u (f i) := by
  have fst : (e.tgts.zipIdx.map fun p => (p.1, f p.2)).map Prod.fst = e.tgts := by
    rw [List.map_map]
    exact List.zipIdx_map_fst ..
  refine ⟨_, by simp only [step, hr]; rfl, ?_, ?_⟩
  · intro i hi
    exact assign_outside (fun p => rowValue r u p.2) _ u i (by rw [fst]; exact hi)
  · have h := assign_targets (fun p : Nat × List (Monomial Sig) => rowValue r u p.2)
      (e.tgts.zipIdx.map fun p => (p.1, f p.2)) u (by rw [fst]; exact nd)
    rw [fst] at h
    refine h.trans ?_
    rw [List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 e.tgts, List.map_map]
    rfl

private theorem foldr_congr {α β : Type} (l : List α) (f g : α → β → β) (z : β)
    (h : ∀ a ∈ l, ∀ b, f a b = g a b) : l.foldr f z = l.foldr g z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h a List.mem_cons_self]

private theorem one_target {l : List Nat} (h : l.length = 1) : ∃ t, l = [t] := by
  match l, h with
  | [t], _ => exact ⟨t, rfl⟩

private theorem two_sources {l : List Nat} (h : l.length = 2) : ∃ a b, l = [a,b] := by
  match l, h with
  | [a,b], _ => exact ⟨a, b, rfl⟩

/-- Contribution of one monomial to the tangent accumulated at its target. -/
@[expose] def monoTangent (r : Sig.Regime) (v d : RegimeAssign Sig r) (acc : Sig.Carrier r) :
    Monomial Sig → Sig.Carrier r
  | .lit .. => acc
  | .route _ a => (Sig.ring r).add acc ((Sig.ring r).mul (Sig.ring r).one (d a))
  | .lin s c a =>
    (Sig.ring r).add acc ((Sig.ring r).mul (if h : s = r then h ▸ c else (Sig.ring r).zero) (d a))
  | .bil s a b =>
    (Sig.ring r).add
      ((Sig.ring r).add acc ((Sig.ring r).mul (if s = r then v b else (Sig.ring r).zero) (d a)))
      ((Sig.ring r).mul (if s = r then v a else (Sig.ring r).zero) (d b))

@[expose] def monoReads : Monomial Sig → List Nat
  | .lit .. => []
  | .route _ a | .lin _ _ a => [a]
  | .bil _ a b => [a,b]

/-- The tangent instructions of one edge, applied to a tangent assignment. -/
@[expose] def edgePass (r : Sig.Regime) (v d : RegimeAssign Sig r) (e : HEdge Sig) :
    RegimeAssign Sig r :=
  ((((rows e).getD []).flatMap fun p => p.2.flatMap (differential p.1)).map
    (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d

theorem jvpRegime_fold (r : Sig.Regime) (net : HNet Sig) (v dx : RegimeAssign Sig r) :
    jvpRegime r net v dx =
      net.edges.foldl (edgePass r v) (scatter (Sig.ring r) net.inputs (net.inputs.map dx)) := by
  unfold jvpRegime slopes
  generalize scatter (Sig.ring r) net.inputs (net.inputs.map dx) = d
  generalize net.edges = es
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, List.foldl_cons]
    exact ih _

private theorem mono_same {r : Sig.Regime} (v d d' : RegimeAssign Sig r) (m : Monomial Sig)
    (h : ∀ a ∈ monoReads m, d' a = d a) (acc : Sig.Carrier r) :
    monoTangent r v d' acc m = monoTangent r v d acc m := by
  cases m with
  | lit => rfl
  | route s a => simp only [monoTangent, h a (by simp [monoReads])]
  | lin s c a => simp only [monoTangent, h a (by simp [monoReads])]
  | bil s a b => simp only [monoTangent, h a (by simp [monoReads]), h b (by simp [monoReads])]

private theorem foldl_mono_same {r : Sig.Regime} (v d d' : RegimeAssign Sig r)
    (ms : List (Monomial Sig)) (h : ∀ m ∈ ms, ∀ a ∈ monoReads m, d' a = d a)
    (acc : Sig.Carrier r) :
    ms.foldl (monoTangent r v d') acc = ms.foldl (monoTangent r v d) acc := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, List.foldl_cons, mono_same v d d' m (h m List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem mono_pass {r : Sig.Regime} (v d : RegimeAssign Sig r) (t : Nat)
    (m : Monomial Sig) (apart : t ∉ monoReads m) :
    ((differential t m).map (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d =
      fun w => if w = t then monoTangent r v d (d t) m else d w := by
  funext w
  cases m with
  | lit => by_cases h : w = t <;> simp [differential, monoTangent, h]
  | route s a =>
    by_cases h : w = t <;> simp [differential, monoTangent, shear, Slope.atPoint, h]
  | lin s c a =>
    by_cases h : w = t <;> simp [differential, monoTangent, shear, Slope.atPoint, h]
  | bil s a b =>
    simp only [monoReads, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    have hb : b ≠ t := fun e => apart.2 e.symm
    by_cases h : w = t <;> simp [differential, monoTangent, shear, Slope.atPoint, h, hb]

private theorem row_pass {r : Sig.Regime} (v d : RegimeAssign Sig r) (t : Nat)
    (ms : List (Monomial Sig)) (apart : ∀ m ∈ ms, t ∉ monoReads m) :
    ((ms.flatMap (differential t)).map (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d =
      fun w => if w = t then ms.foldl (monoTangent r v d) (d t) else d w := by
  induction ms generalizing d with
  | nil => funext w; by_cases h : w = t <;> simp [h]
  | cons m ms ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append,
      mono_pass v d t m (apart m List.mem_cons_self),
      ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx))]
    funext w
    by_cases h : w = t
    · simp only [h, ite_true, List.foldl_cons]
      apply foldl_mono_same
      intro x hx a ha
      exact ite_eq_right (fun e : a = t => apart x (List.mem_cons_of_mem _ hx) (e ▸ ha))
    · simp only [h, ite_false]

private theorem rows_pass {r : Sig.Regime} (v : RegimeAssign Sig r)
    (rs : List (Nat × List (Monomial Sig))) (d : RegimeAssign Sig r)
    (nd : (rs.map Prod.fst).Nodup)
    (apart : ∀ p ∈ rs, ∀ m ∈ p.2, ∀ q ∈ rs, q.1 ∉ monoReads m) :
    (∀ i, i ∉ rs.map Prod.fst →
      ((rs.flatMap fun p => p.2.flatMap (differential p.1)).map
        (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d i = d i) ∧
    (rs.map Prod.fst).map (((rs.flatMap fun p => p.2.flatMap (differential p.1)).map
        (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d) =
      rs.map fun p => p.2.foldl (monoTangent r v d) (d p.1) := by
  induction rs generalizing d with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have here : ∀ m ∈ p.2, p.1 ∉ monoReads m :=
      fun m hm => apart p List.mem_cons_self m hm p List.mem_cons_self
    obtain ⟨out, val⟩ := ih (fun w => if w = p.1 then p.2.foldl (monoTangent r v d) (d p.1) else d w)
      nd.2 (fun q hq m hm x hx =>
        apart q (List.mem_cons_of_mem _ hq) m hm x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.map_append, List.foldl_append, row_pass v d p.1 p.2 here]
    constructor
    · intro i hi
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [out i hi.2]
      exact ite_eq_right hi.1
    · rw [List.map_cons, List.map_cons, List.map_cons, out p.1 nd.1, val]
      simp only [ite_true, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro q hq
      have ne : q.1 ≠ p.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem hq)
      rw [ite_eq_right ne]
      apply foldl_mono_same
      intro m hm a ha
      exact ite_eq_right (fun e : a = p.1 =>
        apart q (List.mem_cons_of_mem _ hq) m hm p List.mem_cons_self (e ▸ ha))

/-- The tangent pass of an edge whose rows are emitted over its own targets:
each target, zero before, receives the accumulated row tangent. -/
private theorem tangent_emit {r : Sig.Regime} {e : HEdge Sig} {f : Nat → List (Monomial Sig)}
    (hr : rows e = some (e.tgts.zipIdx.map fun p => (p.1, f p.2))) (nd : e.tgts.Nodup)
    (apart : ∀ i, ∀ m ∈ f i, ∀ t ∈ e.tgts, t ∉ monoReads m) (v d : RegimeAssign Sig r)
    (zero : ∀ t ∈ e.tgts, d t = (Sig.ring r).zero) :
    (∀ i, i ∉ e.tgts → edgePass r v d e i = d i) ∧
    e.tgts.map (edgePass r v d e) =
      (List.range e.tgts.length).map fun i => (f i).foldl (monoTangent r v d) (Sig.ring r).zero := by
  have fst : (e.tgts.zipIdx.map fun p => (p.1, f p.2)).map Prod.fst = e.tgts := by
    rw [List.map_map]
    exact List.zipIdx_map_fst ..
  obtain ⟨out, val⟩ := rows_pass v (e.tgts.zipIdx.map fun p => (p.1, f p.2)) d
    (by rw [fst]; exact nd) (by
      intro p hp m hm q hq
      obtain ⟨p', _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact apart p'.2 m hm q'.1 (List.fst_mem_of_mem_zipIdx hq'))
  rw [fst] at out val
  simp only [edgePass, hr, Option.getD_some]
  refine ⟨out, val.trans ?_⟩
  rw [List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 e.tgts, List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, zero p.1 (List.fst_mem_of_mem_zipIdx hp)]

private theorem foldl_add_foldr {R α : Type} (C : CommRingModel R) (g : α → R) (l : List α)
    (z : R) :
    l.foldl (fun acc x => C.add acc (g x)) z =
      C.add z (l.foldr (fun x acc => C.add (g x) acc) C.zero) := by
  induction l generalizing z with
  | nil => exact (C.add_zero z).symm
  | cons x xs ih => rw [List.foldl_cons, ih, List.foldr_cons, C.add_assoc]

/-- The rows of a projected, well-shaped edge: they read sources only, their
values are the gate, and their accumulated tangents are the tangent gate. -/
private theorem gate_rows {r : Sig.Regime} {e : HEdge Sig} {op : DiffHgOp (Sig.Carrier r)}
    (proj : e.op.toDiffHgOp? r = some op) (shaped : gateShaped (op, e.srcs, e.tgts) = true) :
    ∃ f : Nat → List (Monomial Sig),
      rows e = some (e.tgts.zipIdx.map fun p => (p.1, f p.2)) ∧
      (∀ i, ∀ m ∈ f i, ∀ a ∈ monoReads m, a ∈ e.srcs) ∧
      (∀ u : RegimeAssign Sig r, ((List.range e.tgts.length).map fun i => rowValue r u (f i)) =
        gate (Sig.ring r) op (e.srcs.map u)) ∧
      ∀ v d : RegimeAssign Sig r,
        ((List.range e.tgts.length).map fun i =>
          (f i).foldl (monoTangent r v d) (Sig.ring r).zero) =
          tangentGate (Sig.ring r) op (e.srcs.map v) (e.srcs.map d) := by
  obtain ⟨o, srcs, tgts⟩ := e
  obtain ⟨hs, ht⟩ := gateShaped_sizes _ shaped
  have payload := (Bool.and_eq_true_iff.mp shaped).2
  dsimp only at proj hs ht ⊢
  cases o <;> simp only [HOp.toDiffHgOp?] at proj
  all_goals try cases proj
  case const s c =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨t, rfl⟩ := one_target ht
      obtain rfl := List.eq_nil_of_length_eq_zero hs
      refine ⟨fun _ => [.lit s c], rfl, by simp [monoReads], ?_, ?_⟩
      · intro u; simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero]
      · intro v d; simp [monoTangent, tangentGate]
    · cases proj
  case copy s k =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨a, rfl⟩ := one_target hs
      refine ⟨fun _ => [.lin s (Sig.ring s).one a], by simp [rows, emitRows, ht],
        by simp [monoReads], ?_, ?_⟩
      · intro u
        simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero, (Sig.ring s).one_mul,
          ht, List.map_const']
      · intro v d
        simp [monoTangent, tangentGate, gate, (Sig.ring s).zero_add, (Sig.ring s).one_mul,
          ht, List.map_const']
    · cases proj
  case add s =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨t, rfl⟩ := one_target ht
      obtain ⟨a, b, rfl⟩ := two_sources hs
      refine ⟨fun _ => [.route s a, .route s b], rfl, by simp [monoReads], ?_, ?_⟩
      · intro u; simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero]
      · intro v d
        simp [monoTangent, tangentGate, gate, (Sig.ring s).zero_add, (Sig.ring s).one_mul]
    · cases proj
  case neg s =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨t, rfl⟩ := one_target ht
      obtain ⟨a, rfl⟩ := one_target hs
      refine ⟨fun _ => [.lin s ((Sig.ring s).neg (Sig.ring s).one) a], rfl,
        by simp [monoReads], ?_, ?_⟩
      · intro u; simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero]
      · intro v d; simp [monoTangent, tangentGate, gate, (Sig.ring s).zero_add]
    · cases proj
  case scale s c =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨t, rfl⟩ := one_target ht
      obtain ⟨a, rfl⟩ := one_target hs
      refine ⟨fun _ => [.lin s c a], rfl, by simp [monoReads], ?_, ?_⟩
      · intro u; simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero]
      · intro v d; simp [monoTangent, tangentGate, gate, (Sig.ring s).zero_add]
    · cases proj
  case mul s =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      obtain ⟨t, rfl⟩ := one_target ht
      obtain ⟨a, b, rfl⟩ := two_sources hs
      refine ⟨fun _ => [.bil s a b], rfl, by simp [monoReads], ?_, ?_⟩
      · intro u; simp [rowValue, Monomial.value, gate, (Sig.ring s).add_zero]
      · intro v d
        simp [monoTangent, tangentGate, (Sig.ring s).zero_add, (Sig.ring s).mul_comm (v b)]
    · cases proj
  case matVec s m n wts =>
    split at proj
    · next h =>
      subst h
      cases proj
      simp only [hgInputs, hgOutputs] at hs ht
      simp only [validPayload, beq_iff_eq] at payload
      refine ⟨fun i => (List.range n).map fun j =>
          .lin s (wts.getD (i*n+j) (Sig.ring s).zero) (srcs.toArray.getD j 0),
        by simp [rows, emitRows, hs, ht, payload], ?_, ?_, ?_⟩
      · intro i mo hm a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        have lt : j < srcs.length := hs ▸ List.mem_range.mp hj
        simp only [monoReads, List.mem_singleton] at ha
        subst ha
        simp [Array.getD_eq_getD_getElem?, lt]
      · intro u
        simp only [ht, gate, hgMatVec]
        apply List.map_congr_left
        intro i _
        simp only [rowValue, List.foldr_map]
        apply foldr_congr
        intro j hj acc
        have lt : j < srcs.length := hs ▸ List.mem_range.mp hj
        simp [Monomial.value, Array.getD_eq_getD_getElem?, lt]
      · intro v d
        simp only [ht, tangentGate, gate, hgMatVec]
        apply List.map_congr_left
        intro i _
        rw [List.foldl_map, List.foldr_map]
        simp only [monoTangent, dite_true]
        rw [foldl_add_foldr (Sig.ring s)
          (fun j => (Sig.ring s).mul (wts.getD (i*n+j) (Sig.ring s).zero)
            (d (srcs.toArray.getD j 0))), (Sig.ring s).zero_add]
        apply foldr_congr
        intro j hj acc
        have lt : j < srcs.length := hs ▸ List.mem_range.mp hj
        simp [Array.getD_eq_getD_getElem?, lt]
    · cases proj

/-- One step of the net interpreter is the gate of the projected operation
on the values of its sources. -/
theorem step_gate {r : Sig.Regime} {e : HEdge Sig} {op : DiffHgOp (Sig.Carrier r)}
    (proj : e.op.toDiffHgOp? r = some op) (shaped : gateShaped (op, e.srcs, e.tgts) = true)
    (nd : e.tgts.Nodup) (u : RegimeAssign Sig r) :
    ∃ w, step r u e = some w ∧ (∀ i, i ∉ e.tgts → w i = u i) ∧
      e.tgts.map w = gate (Sig.ring r) op (e.srcs.map u) := by
  obtain ⟨f, hr, _, value, _⟩ := gate_rows proj shaped
  obtain ⟨w, run, out, val⟩ := step_emit hr nd u
  exact ⟨w, run, out, val.trans (value u)⟩

/-- The tangent pass of one edge is the tangent gate of the projected
operation, when its targets are fresh and still zero. -/
theorem tangent_gate {r : Sig.Regime} {e : HEdge Sig} {op : DiffHgOp (Sig.Carrier r)}
    (proj : e.op.toDiffHgOp? r = some op) (shaped : gateShaped (op, e.srcs, e.tgts) = true)
    (nd : e.tgts.Nodup) (apart : ∀ a ∈ e.srcs, a ∉ e.tgts) (v d : RegimeAssign Sig r)
    (zero : ∀ t ∈ e.tgts, d t = (Sig.ring r).zero) :
    (∀ i, i ∉ e.tgts → edgePass r v d e i = d i) ∧
    e.tgts.map (edgePass r v d e) =
      tangentGate (Sig.ring r) op (e.srcs.map v) (e.srcs.map d) := by
  obtain ⟨f, hr, reads, _, tangent⟩ := gate_rows proj shaped
  obtain ⟨out, val⟩ := tangent_emit hr nd
    (fun i m hm t ht hmem => apart t (reads i m hm t hmem) ht) v d zero
  exact ⟨out, val.trans (tangent v d)⟩

private theorem mem_definedAfter {es : List (HEdge Sig)} {d : List Nat} {w : Nat}
    (h : w ∈ definedAfter es d) : w ∈ d ∨ ∃ e ∈ es, w ∈ e.tgts := by
  induction es generalizing d with
  | nil => exact Or.inl h
  | cons e es ih =>
    rw [definedAfter] at h
    rcases ih h with h | ⟨f, hf, hw⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr ⟨e, List.mem_cons_self, h⟩
      · exact Or.inl h
    · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hw⟩

private theorem toGates_cons {r : Sig.Regime} {e : HEdge Sig} {es : List (HEdge Sig)}
    {gs : List (HgEdge (Sig.Carrier r))} (h : (e :: es).mapM (HEdge.toGate? r) = some gs) :
    ∃ op rest, e.op.toDiffHgOp? r = some op ∧ es.mapM (HEdge.toGate? r) = some rest ∧
      gs = (op, e.srcs, e.tgts) :: rest := by
  rw [List.mapM_cons] at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hg
  cases h
  exact ⟨op, rest, hop, hrest, rfl⟩

private theorem toGates_targets {r : Sig.Regime} {es : List (HEdge Sig)}
    {gs : List (HgEdge (Sig.Carrier r))} (h : es.mapM (HEdge.toGate? r) = some gs)
    {e : HEdge Sig} (he : e ∈ es) : ∃ g ∈ gs, g.2.2 = e.tgts := by
  induction es generalizing gs with
  | nil => cases he
  | cons a es ih =>
    obtain ⟨op, rest, _, hrest, rfl⟩ := toGates_cons h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨g, hg, eq⟩ := ih hrest he
      exact ⟨g, List.mem_cons_of_mem _ hg, eq⟩

/-- A scheduled list of projected edges runs to completion from any start,
keeps the wires defined before it, and its final assignment satisfies the
gate equation of every edge. -/
theorem run_gates {r : Sig.Regime} (es : List (HEdge Sig))
    (gs : List (HgEdge (Sig.Carrier r))) (proj : es.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (d : List Nat) (ok : orderedFrom es d = true)
    (u : RegimeAssign Sig r) :
    ∃ w, es.foldlM (step r) u = some w ∧ (∀ i ∈ d, w i = u i) ∧
      ∀ g ∈ gs, g.2.2.map w = gate (Sig.ring r) g.1 (g.2.1.map w) := by
  induction es generalizing gs d u with
  | nil =>
    cases proj
    exact ⟨u, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons e es ih =>
    obtain ⟨op, rest, hop, hrest, rfl⟩ := toGates_cons proj
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨reads, fresh⟩, nd⟩, later⟩ := ok
    obtain ⟨m, hm, out, val⟩ := step_gate hop (shaped _ List.mem_cons_self) nd u
    obtain ⟨w, run, keep, eqs⟩ := ih rest hrest
      (fun g hg => shaped g (List.mem_cons_of_mem _ hg)) (e.tgts ++ d) later m
    have before (i : Nat) (hi : i ∈ d) : w i = u i :=
      (keep i (List.mem_append_right _ hi)).trans (out i (fun h => fresh i h hi))
    refine ⟨w, by rw [List.foldlM_cons, hm]; exact run, before, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have targets : e.tgts.map w = e.tgts.map m :=
        List.map_congr_left fun i hi => keep i (List.mem_append_left _ hi)
      have sources : e.srcs.map w = e.srcs.map u :=
        List.map_congr_left fun i hi => before i (reads i hi)
      change e.tgts.map w = gate (Sig.ring r) op (e.srcs.map w)
      rw [targets, sources, val]
    · exact eqs g hg

/-- Agreement of the two evaluators, forward. If the CSR evaluator answers
on the projected graph of a graded net, the net evaluates on the same inputs
and its outputs are that answer. -/
theorem evalHg_agrees {net : HNet Sig} {r : Sig.Regime} {g : DiffGraph (Sig.Carrier r)}
    (proj : net.toDiffGraph? r = some g) (wf : wfGraded (toHg net) = true)
    {x : List (Sig.Carrier r)} {y : Array (Sig.Carrier r)}
    (run : evalHg (Sig.ring r) g x.toArray = some y) :
    ∃ v, evalRegime r net x = some v ∧ net.outputs.map v = y.toList := by
  obtain ⟨gs, hmap, rfl⟩ := Option.map_eq_some_iff.mp proj
  obtain ⟨vE, hv, rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨order, hord, hsolve⟩ := Option.bind_eq_some_iff.mp hv
  have shaped : ∀ g ∈ gs, gateShaped g = true := by
    unfold graphOrder at hord
    split at hord
    · next ok =>
      have all := (Bool.and_eq_true_iff.mp ok).2
      rw [hgEdges_pack] at all
      exact List.all_eq_true.mp all
    · cases hord
  rw [hgEdges_pack] at hsolve
  simp only [packHg, List.toList_toArray, Array.size_replicate] at hsolve ⊢
  obtain ⟨nd, ordered, defined⟩ := wfGraded_ordered wf
  have hin := (solveHg_sound _ _ _ _ _ _ _ _ hsolve).1
  have len : x.length = net.inputs.length := by
    rw [← hin, List.length_map]
  obtain ⟨vC, hrun, keep, eqs⟩ := run_gates net.edges gs hmap shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs x)
  have inputs : net.inputs.map vC = x := by
    rw [← hin]
    apply List.map_congr_left
    intro i hi
    rw [keep i hi, ← hin]
    exact scatter_nodup _ _ _ _ nd hi
  have same (w : Nat) (hw : w ∈ net.inputs ++ (gs.map fun e => (e, e.2)).flatMap fun e => e.2.2) :
      vE w = vC w :=
    solveHg_unique _ _ _ _ _ _ _ vE vC hsolve inputs (by
      intro e he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      exact eqs g hg) w hw
  refine ⟨vC, by rw [evalRegime, ite_eq_left len]; exact hrun, ?_⟩
  apply List.map_congr_left
  intro w hw
  refine (same w ?_).symm
  rcases mem_definedAfter (defined w hw) with hw | ⟨e, he, hw⟩
  · exact List.mem_append_left _ hw
  · obtain ⟨g, hg, eq⟩ := toGates_targets hmap he
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(g, g.2), List.mem_map_of_mem hg, eq ▸ hw⟩)

/-- The tangent passes of a scheduled list of projected edges, started from
a tangent that vanishes off the wires defined so far, keep those wires and
satisfy the tangent-gate equation of every edge at the given primal point. -/
theorem run_tangents {r : Sig.Regime} (es : List (HEdge Sig))
    (gs : List (HgEdge (Sig.Carrier r))) (proj : es.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (D : List Nat) (ok : orderedFrom es D = true)
    (v d : RegimeAssign Sig r) (zero : ∀ i, i ∉ D → d i = (Sig.ring r).zero) :
    (∀ i ∈ D, es.foldl (edgePass r v) d i = d i) ∧
    ∀ g ∈ gs, g.2.2.map (es.foldl (edgePass r v) d) =
      tangentGate (Sig.ring r) g.1 (g.2.1.map v) (g.2.1.map (es.foldl (edgePass r v) d)) := by
  induction es generalizing gs D d with
  | nil =>
    cases proj
    exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons e es ih =>
    obtain ⟨op, rest, hop, hrest, rfl⟩ := toGates_cons proj
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨reads, fresh⟩, nd⟩, later⟩ := ok
    obtain ⟨out, val⟩ := tangent_gate hop (shaped _ List.mem_cons_self) nd
      (fun a ha ht => fresh a ht (reads a ha)) v d (fun t ht => zero t (fresh t ht))
    obtain ⟨keep, eqs⟩ := ih rest hrest (fun g hg => shaped g (List.mem_cons_of_mem _ hg))
      (e.tgts ++ D) later (edgePass r v d e) (by
        intro i hi
        simp only [List.mem_append, not_or] at hi
        rw [out i hi.1]
        exact zero i hi.2)
    rw [List.foldl_cons]
    have before (i : Nat) (hi : i ∈ D) : es.foldl (edgePass r v) (edgePass r v d e) i = d i :=
      (keep i (List.mem_append_right _ hi)).trans (out i (fun h => fresh i h hi))
    refine ⟨before, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have targets : e.tgts.map (es.foldl (edgePass r v) (edgePass r v d e)) =
          e.tgts.map (edgePass r v d e) :=
        List.map_congr_left fun i hi => keep i (List.mem_append_left _ hi)
      have sources : e.srcs.map (es.foldl (edgePass r v) (edgePass r v d e)) = e.srcs.map d :=
        List.map_congr_left fun i hi => before i (reads i hi)
      change e.tgts.map _ = tangentGate (Sig.ring r) op (e.srcs.map v) (e.srcs.map _)
      rw [targets, sources, val]
    · exact eqs g hg

/-- Two assignments that satisfy the same row equations of a scheduled list
and agree before it agree on every wire it defines and on every source row. -/
theorem ordered_unique {r : Sig.Regime}
    (run : HgEdge (Sig.Carrier r) → List (Sig.Carrier r) → List (Sig.Carrier r))
    (es : List (HEdge Sig)) (gs : List (HgEdge (Sig.Carrier r)))
    (proj : es.mapM (HEdge.toGate? r) = some gs) (D : List Nat)
    (ok : orderedFrom es D = true) (u u' : RegimeAssign Sig r)
    (agree : ∀ i ∈ D, u i = u' i)
    (h : ∀ g ∈ gs, g.2.2.map u = run g (g.2.1.map u))
    (h' : ∀ g ∈ gs, g.2.2.map u' = run g (g.2.1.map u')) :
    (∀ w ∈ definedAfter es D, u w = u' w) ∧ ∀ g ∈ gs, g.2.1.map u = g.2.1.map u' := by
  induction es generalizing gs D with
  | nil =>
    cases proj
    exact ⟨agree, fun _ hg => nomatch hg⟩
  | cons e es ih =>
    obtain ⟨op, rest, hop, hrest, rfl⟩ := toGates_cons proj
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨reads, _⟩, _⟩, later⟩ := ok
    have sources : e.srcs.map u = e.srcs.map u' :=
      List.map_congr_left fun i hi => agree i (reads i hi)
    have targets : e.tgts.map u = e.tgts.map u' := by
      have a := h _ List.mem_cons_self
      have b := h' _ List.mem_cons_self
      dsimp only at a b
      rw [a, b, sources]
    obtain ⟨defined, srcs⟩ := ih rest hrest (e.tgts ++ D) later
      (by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact List.map_eq_map_iff.mp targets i hi
        · exact agree i hi)
      (fun g hg => h g (List.mem_cons_of_mem _ hg))
      (fun g hg => h' g (List.mem_cons_of_mem _ hg))
    refine ⟨by rw [definedAfter]; exact defined, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact sources
    · exact srcs g hg

/-- Agreement of the two tangent programs. If the CSR tangent evaluator
answers on the projected graph of a graded net, the net evaluates at the
same point and its output tangent, in any direction with those input
components, is that answer. -/
theorem jvpHg_agrees {net : HNet Sig} {r : Sig.Regime} {g : DiffGraph (Sig.Carrier r)}
    (proj : net.toDiffGraph? r = some g) (wf : wfGraded (toHg net) = true)
    {x dx : List (Sig.Carrier r)} {dy : Array (Sig.Carrier r)}
    (run : jvpHg (Sig.ring r) g x.toArray dx.toArray = some dy) :
    ∃ v, evalRegime r net x = some v ∧
      ∀ d : RegimeAssign Sig r, net.inputs.map d = dx →
        net.outputs.map (jvpRegime r net v d) = dy.toList := by
  obtain ⟨gs, hmap, rfl⟩ := Option.map_eq_some_iff.mp proj
  unfold jvpHg at run
  obtain ⟨vF, hvF, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨dE, hdE, rfl⟩ := Option.map_eq_some_iff.mp run
  have shaped : ∀ g ∈ gs, gateShaped g = true := by
    obtain ⟨order, hord, _⟩ := Option.bind_eq_some_iff.mp hdE
    unfold graphOrder at hord
    split at hord
    · next ok =>
      have all := (Bool.and_eq_true_iff.mp ok).2
      rw [hgEdges_pack] at all
      exact List.all_eq_true.mp all
    · cases hord
  obtain ⟨hinF, heF⟩ := solveGraph_sound (Sig.ring r) _ _ _ vF hvF
  have src : (forwardGraph (packHg net.wires.length net.inputs net.outputs gs)).s.table.toList =
      net.inputs := by
    unfold forwardGraph
    split <;> simp [packHg]
  rw [src, List.toList_toArray] at hinF
  have heG := (forwardGraph_sound (Sig.ring r) _ vF heF).1
  rw [hgEdges_pack] at heG
  obtain ⟨hinD, heD⟩ := solveGraph_sound (Sig.ring r) _ _ _ dE hdE
  rw [hgEdges_pack] at heD
  simp only [packHg, List.toList_toArray] at hinD ⊢
  obtain ⟨nd, ordered, defined⟩ := wfGraded_ordered wf
  have len : x.length = net.inputs.length := by
    rw [← hinF, List.length_map]
  obtain ⟨vC, hrun, keep, eqs⟩ := run_gates net.edges gs hmap shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs x)
  have primal := (ordered_unique (fun g args => gate (Sig.ring r) g.1 args) net.edges gs hmap
    net.inputs ordered vF vC (by
      intro i hi
      rw [keep i hi, ← hinF]
      exact (scatter_nodup _ _ _ _ nd hi).symm) heG eqs).2
  refine ⟨vC, by rw [evalRegime, ite_eq_left len]; exact hrun, ?_⟩
  intro d hd
  obtain ⟨keepT, eqsT⟩ := run_tangents net.edges gs hmap shaped net.inputs ordered vC
    (scatter (Sig.ring r) net.inputs (net.inputs.map d))
    (fun i hi => scatter_outside _ _ _ _ hi)
  have tangent := (ordered_unique
    (fun g args => tangentGate (Sig.ring r) g.1 (g.2.1.map vC) args) net.edges gs hmap
    net.inputs ordered dE _ (by
      intro i hi
      rw [keepT i hi, scatter_nodup _ _ _ _ nd hi]
      exact List.map_eq_map_iff.mp (hinD.trans hd.symm) i hi)
    (by
      intro g hg
      rw [← primal g hg]
      exact heD g hg) eqsT).1
  rw [jvpRegime_fold]
  apply List.map_congr_left
  intro w hw
  exact (tangent w (defined w hw)).symm

private theorem pair_ports {R : Type} (C : CommRingModel R) (ps : List Nat) (a b : Nat → R)
    (z : R) :
    (List.range ps.length).foldl (fun acc k => C.add acc
        (C.mul ((ps.map a).toArray.getD k C.zero) ((ps.map b).toArray.getD k C.zero))) z =
      ps.foldl (fun acc w => C.add acc (C.mul (a w) (b w))) z := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      List.foldl_cons]
    simpa [Array.getD_eq_getD_getElem?] using ih _

/-- Agreement of the two reverse programs. Take the optic compiled by the
CSR stack from the projected graph and run it as its own duality theorem
prescribes, with cotangent `cot` on the outputs. The reverse leg that the
net's own optic emits, under any cut mask, runs on the net's activations and
pairs with the direction `d` to the same scalar as the CSR gradient. -/
theorem vjp_agrees {net : HNet Sig} {r : Sig.Regime} {g : DiffGraph (Sig.Carrier r)}
    (proj : net.toDiffGraph? r = some g) (wf : wfGraded (toHg net) = true)
    {opt : CompiledOptic Unit (Sig.Carrier r)} {x : List (Sig.Carrier r)}
    {fwdOut dy gradX : Array (Sig.Carrier r)} (d cot : RegimeAssign Sig r)
    (hc : compileOptic (Sig.ring r) g = some opt)
    (hf : evalHg (Sig.ring r) opt.fwd x.toArray = some fwdOut)
    (hj : jvpHg (Sig.ring r) g x.toArray (net.inputs.map d).toArray = some dy)
    (hr : evalHg (Sig.ring r) opt.rev
      (fwdOut.extract (fwdOut.size - opt.residualCount) fwdOut.size ++
        (net.outputs.map cot).toArray) = some gradX)
    (mask : CutMask) :
    ∃ v rev, evalRegime r net x = some v ∧
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ net.outputs.map cot) = some rev ∧
      dotPorts r net.inputs rev d =
        (List.range net.inputs.length).foldl (fun acc i => (Sig.ring r).add acc
          ((Sig.ring r).mul (gradX.getD i (Sig.ring r).zero)
            ((net.inputs.map d).toArray.getD i (Sig.ring r).zero))) (Sig.ring r).zero := by
  obtain ⟨v, hv, tan⟩ := jvpHg_agrees proj wf hj
  have out := tan d (List.toList_toArray ..)
  obtain ⟨rev, hrev, dual⟩ := reverse_correct r mask net v d cot
  have len : x.length = net.inputs.length := by
    unfold evalRegime at hv
    split at hv
    · assumption
    · cases hv
  have dyEq : dy = (net.outputs.map (jvpRegime r net v d)).toArray := by
    rw [out]
  obtain ⟨_, pair⟩ := optic_vjp_duality (Sig.ring r) g opt x.toArray (net.inputs.map d).toArray
    (net.outputs.map cot).toArray fwdOut dy gradX hc hf hj
    (by rw [dyEq]; simp) (by simp [len]) hr
  refine ⟨v, rev, hv, hrev, ?_⟩
  rw [← dual]
  simp only [List.size_toArray, List.length_map] at pair
  rw [← pair, dyEq]
  simp only [List.size_toArray, List.length_map]
  exact (pair_ports (Sig.ring r) net.outputs cot (jvpRegime r net v d) _).symm

/-! ## The tangent is the linear part of evaluation -/

/-- Move each value by `ε` times the matching direction. -/
@[expose] def nudge {R : Type} (C : CommRingModel R) (ε : R) (xs dxs : List R) : List R :=
  List.zipWith (fun a b => C.add a (C.mul ε b)) xs dxs

private theorem map_nudge {R : Type} (C : CommRingModel R) (ε : R) (ws : List Nat)
    (a b : Nat → R) :
    ws.map (fun w => C.add (a w) (C.mul ε (b w))) = nudge C ε (ws.map a) (ws.map b) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, nudge, List.zipWith_cons_cons] at ih ⊢; rw [ih]

private theorem mul_swap {R : Type} (C : CommRingModel R) (c ε d : R) :
    C.mul c (C.mul ε d) = C.mul ε (C.mul c d) := by
  rw [← C.mul_assoc, C.mul_comm c ε, C.mul_assoc]

private theorem scale_nudge {R : Type} (C : CommRingModel R) (c ε a da : R) :
    C.mul c (C.add a (C.mul ε da)) = C.add (C.mul c a) (C.mul ε (C.mul c da)) := by
  rw [C.left_distrib, mul_swap]

private theorem add_nudge {R : Type} (C : CommRingModel R) (ε a da b db : R) :
    C.add (C.add a (C.mul ε da)) (C.add b (C.mul ε db)) =
      C.add (C.add a b) (C.mul ε (C.add da db)) := by
  rw [C.add_four_interchange, C.left_distrib]

private theorem mul_nudge {R : Type} (C : CommRingModel R) (ε : R) (nil : C.mul ε ε = C.zero)
    (a da b db : R) :
    C.mul (C.add a (C.mul ε da)) (C.add b (C.mul ε db)) =
      C.add (C.mul a b) (C.mul ε (C.add (C.mul da b) (C.mul a db))) := by
  have square : C.mul (C.mul ε da) (C.mul ε db) = C.zero := by
    rw [C.mul_assoc, mul_swap C da ε db, ← C.mul_assoc, nil, C.zero_mul]
  rw [C.right_distrib, C.left_distrib, C.left_distrib, square, C.add_zero, mul_swap C a ε db,
    C.mul_assoc, C.add_assoc, ← C.left_distrib, C.add_comm (C.mul a db)]

private theorem sum_nudge {R α : Type} (C : CommRingModel R) (ε : R) (js : List α)
    (w x dx : α → R) :
    js.foldr (fun j acc => C.add (C.mul (w j) (C.add (x j) (C.mul ε (dx j)))) acc) C.zero =
      C.add (js.foldr (fun j acc => C.add (C.mul (w j) (x j)) acc) C.zero)
        (C.mul ε (js.foldr (fun j acc => C.add (C.mul (w j) (dx j)) acc) C.zero)) := by
  induction js with
  | nil => rw [List.foldr_nil, List.foldr_nil, List.foldr_nil, C.mul_zero, C.add_zero]
  | cons j js ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, scale_nudge,
      C.add_four_interchange, C.left_distrib]

/-- Exact first-order expansion of each gate along a nilsquare. Only the
product uses the hypothesis on `ε`. -/
theorem gate_nudge {R : Type} (C : CommRingModel R) (op : DiffHgOp R) (ε : R)
    (nil : C.mul ε ε = C.zero) (xs dxs : List R) (hx : xs.length = hgInputs op)
    (hd : dxs.length = hgInputs op) :
    gate C op (nudge C ε xs dxs) = nudge C ε (gate C op xs) (tangentGate C op xs dxs) := by
  cases op with
  | const c =>
    simp [gate, tangentGate, nudge, C.mul_zero, C.add_zero]
  | copy k =>
    obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := by
      match xs, hx with
      | [a], _ => exact ⟨a, rfl⟩
    obtain ⟨da, rfl⟩ : ∃ a, dxs = [a] := by
      match dxs, hd with
      | [a], _ => exact ⟨a, rfl⟩
    simp [gate, tangentGate, nudge, List.zipWith_replicate]
  | add =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a,b] := by
      match xs, hx with
      | [a,b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨da, db, rfl⟩ : ∃ a b, dxs = [a,b] := by
      match dxs, hd with
      | [a,b], _ => exact ⟨a, b, rfl⟩
    simp [gate, tangentGate, nudge, add_nudge]
  | scale c =>
    obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := by
      match xs, hx with
      | [a], _ => exact ⟨a, rfl⟩
    obtain ⟨da, rfl⟩ : ∃ a, dxs = [a] := by
      match dxs, hd with
      | [a], _ => exact ⟨a, rfl⟩
    simp [gate, tangentGate, nudge, scale_nudge]
  | mul =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a,b] := by
      match xs, hx with
      | [a,b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨da, db, rfl⟩ : ∃ a b, dxs = [a,b] := by
      match dxs, hd with
      | [a,b], _ => exact ⟨a, b, rfl⟩
    simp [gate, tangentGate, nudge, mul_nudge C ε nil]
  | matVec m n w =>
    simp only [hgInputs] at hx hd
    simp only [gate, tangentGate, hgMatVec, nudge, List.zipWith_map_left, List.zipWith_map_right,
      List.zipWith_self]
    apply List.map_congr_left
    intro i _
    simp only [List.foldr_map]
    rw [← sum_nudge C ε (List.range n) (fun j => w.getD (i*n+j) C.zero)
      (fun j => xs.toArray.getD j C.zero) (fun j => dxs.toArray.getD j C.zero)]
    apply foldr_congr
    intro j hj acc
    have lx : j < xs.length := hx ▸ List.mem_range.mp hj
    have ld : j < dxs.length := hd ▸ List.mem_range.mp hj
    simp [Array.getD_eq_getD_getElem?, List.getElem?_zipWith, lx, ld]

/-- The tangent is the linear part of evaluation. For a graded net whose
operations project and are well shaped, and any `ε` with `ε * ε = 0`,
moving the inputs by `ε` times a direction moves every output by `ε` times
its tangent in that direction, exactly. -/
theorem evalRegime_nudge {net : HNet Sig} {r : Sig.Regime}
    {gs : List (HgEdge (Sig.Carrier r))} (proj : net.edges.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (wf : wfGraded (toHg net) = true)
    {x : List (Sig.Carrier r)} {v : RegimeAssign Sig r} (ev : evalRegime r net x = some v)
    (d : RegimeAssign Sig r) (ε : Sig.Carrier r)
    (nil : (Sig.ring r).mul ε ε = (Sig.ring r).zero) :
    ∃ v', evalRegime r net
        (net.inputs.map fun i => (Sig.ring r).add (v i) ((Sig.ring r).mul ε (d i))) = some v' ∧
      ∀ w ∈ net.outputs,
        v' w = (Sig.ring r).add (v w) ((Sig.ring r).mul ε (jvpRegime r net v d w)) := by
  obtain ⟨nd, ordered, defined⟩ := wfGraded_ordered wf
  obtain ⟨v0, run0, _, eqs⟩ := run_gates net.edges gs proj shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs x)
  have same : v0 = v := by
    unfold evalRegime at ev
    split at ev
    · exact Option.some.inj (run0.symm.trans ev)
    · cases ev
  subst same
  obtain ⟨v', run', keep', eqs'⟩ := run_gates net.edges gs proj shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs
      (net.inputs.map fun i => (Sig.ring r).add (v0 i) ((Sig.ring r).mul ε (d i))))
  obtain ⟨keepT, eqsT⟩ := run_tangents net.edges gs proj shaped net.inputs ordered v0
    (scatter (Sig.ring r) net.inputs (net.inputs.map d))
    (fun i hi => scatter_outside _ _ _ _ hi)
  rw [← jvpRegime_fold] at keepT eqsT
  refine ⟨v', by rw [evalRegime, ite_eq_left (List.length_map ..)]; exact run', ?_⟩
  have all := (ordered_unique (fun g args => gate (Sig.ring r) g.1 args) net.edges gs proj
    net.inputs ordered v'
    (fun w => (Sig.ring r).add (v0 w) ((Sig.ring r).mul ε (jvpRegime r net v0 d w)))
    (by
      intro i hi
      rw [keep' i hi, scatter_nodup _ _ _ _ nd hi, keepT i hi, scatter_nodup _ _ _ _ nd hi])
    eqs' (by
      intro g hg
      have lens := gateShaped_sizes g (shaped g hg)
      rw [map_nudge, map_nudge, eqs g hg, eqsT g hg]
      exact (gate_nudge (Sig.ring r) g.1 ε nil _ _ (by simpa using lens.1)
        (by simpa using lens.1)).symm)).1
  exact fun w hw => all w (defined w hw)

/-! ## The array solver on the net's own schedule

The CSR evaluator layers a graph itself and accepts one reader per wire.
A graded net already carries a schedule, its edge order, and a wire may be
read as often as its grade allows. `HNet.exec` therefore hands the projected
gates to the same array solver in list order. On every runnable net it
answers, and the answer is the value of the net.
-/

section Solver
variable {R A : Type}

/-- The wire table holds exactly the wires defined so far, at the values of
one fixed assignment. -/
private def Holds (n : Nat) (v : Nat → R) (D : List Nat) (s : Array (Option R)) : Prop :=
  s.size = n ∧ (∀ w ∈ D, s[w]? = some (some (v w))) ∧ ∀ w, w < n → w ∉ D → s[w]? = some none

private theorem holds_singleton_witness :
    Holds (R := Nat) 1 (fun i => i + 7) [0] #[some 7] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro w hw
    rcases List.mem_singleton.mp hw with rfl
    rfl
  · intro w hw hnot
    obtain rfl : w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hw)
    exact False.elim (hnot List.mem_cons_self)

/-- Each row reads wires defined before it and writes distinct, fresh,
declared wires. -/
private def Scheduled (n : Nat) : List (A × List Nat × List Nat) → List Nat → Prop
  | [], _ => True
  | e :: es, D => (∀ w ∈ e.2.1, w ∈ D) ∧ (∀ w ∈ e.2.2, w ∉ D ∧ w < n) ∧ e.2.2.Nodup ∧
      Scheduled n es (e.2.2 ++ D)

private theorem put_holds {n : Nat} {v : Nat → R} (ws : List Nat) {D : List Nat}
    {s : Array (Option R)} (h : Holds n v D s) (nd : ws.Nodup) (fresh : ∀ w ∈ ws, w ∉ D)
    (bound : ∀ w ∈ ws, w < n) :
    ∃ t, Assignment.put s ws (ws.map v) = some t ∧ Holds n v (ws ++ D) t := by
  induction ws generalizing D s with
  | nil => exact ⟨s, rfl, h⟩
  | cons w ws ih =>
    rw [List.nodup_cons] at nd
    have lt : w < s.size := h.1 ▸ bound w List.mem_cons_self
    have empty : s[w].isNone = true := by
      have e := h.2.2 w (bound w List.mem_cons_self) (fresh w List.mem_cons_self)
      rw [getElem?_pos s w lt] at e
      rw [Option.some.inj e]
      rfl
    have next : Holds n v (w :: D) (s.set w (some (v w)) lt) := by
      refine ⟨by rw [Array.size_set]; exact h.1, ?_, ?_⟩
      · intro i hi
        rw [Array.getElem?_set]
        by_cases e : w = i
        · subst e
          simp
        · rw [ite_eq_right e]
          exact h.2.1 i ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
      · intro i hi out
        have e : w ≠ i := fun e => out (e ▸ List.mem_cons_self)
        rw [Array.getElem?_set, ite_eq_right e]
        exact h.2.2 i hi (fun m => out (List.mem_cons_of_mem _ m))
    obtain ⟨t, run, done⟩ := ih next nd.2
      (fun i hi m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact nd.1 hi
        · exact fresh i (List.mem_cons_of_mem _ hi) m)
      (fun i hi => bound i (List.mem_cons_of_mem _ hi))
    have swap (i : Nat) : i ∈ ws ++ (w :: D) ↔ i ∈ (w :: ws) ++ D := by
      simp [or_left_comm]
    refine ⟨t, ?_, done.1, fun i hi => done.2.1 i ((swap i).mpr hi),
      fun i hi out => done.2.2 i hi (fun m => out ((swap i).mp m))⟩
    simp only [List.map_cons, Assignment.put, lt, ↓reduceDIte, empty, ↓reduceIte]
    exact run

private theorem get_holds {n : Nat} {v : Nat → R} {D : List Nat} {s : Array (Option R)}
    (h : Holds n v D s) (ws : List Nat) (mem : ∀ w ∈ ws, w ∈ D) :
    ws.mapM (fun w => s[w]?.join) = some (ws.map v) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.mapM_cons, h.2.1 w (mem w List.mem_cons_self),
      ih (fun i hi => mem i (List.mem_cons_of_mem _ hi))]
    rfl

private theorem retire {α : Type} (k : Nat) (a : α) (rest : List (Option α)) :
    (List.replicate k none ++ some a :: rest).set k none =
      List.replicate (k+1) none ++ rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.set_cons_succ, ih, List.replicate_succ (n := k+1),
      List.cons_append]

/-- Visiting a scheduled list of rows in list order succeeds, and the
resulting assignment agrees with any assignment that satisfies the row
equations and is held by the starting table. -/
private theorem visit_holds (z : R) (run : A → List R → List R) {n : Nat} {v : Nat → R}
    (es : List (A × List Nat × List Nat)) (k : Nat) {D : List Nat} {s : Array (Option R)}
    (h : Holds n v D s) (ok : Scheduled n es D)
    (eqs : ∀ e ∈ es, e.2.2.map v = run e.1 (e.2.1.map v)) :
    ∃ f, Assignment.visit z run (List.replicate k none ++ es.map some).toArray s
        (List.range' k es.length) = some f ∧
      (∀ w ∈ D, f w = v w) ∧ ∀ e ∈ es, ∀ w ∈ e.2.2, f w = v w := by
  induction es generalizing k D s with
  | nil =>
    refine ⟨fun i => s[i]?.join.getD z, ?_, ?_, fun _ m => nomatch m⟩
    · simp [Assignment.visit]
    · intro w hw
      simp [h.2.1 w hw]
  | cons e es ih =>
    obtain ⟨reads, fresh, nd, later⟩ := ok
    obtain ⟨t, written, held⟩ := put_holds e.2.2 h nd (fun w hw => (fresh w hw).1)
      (fun w hw => (fresh w hw).2)
    obtain ⟨f, rest, keep, defs⟩ := ih (k+1) held later
      (fun a ha => eqs a (List.mem_cons_of_mem _ ha))
    refine ⟨f, ?_, fun w hw => keep w (List.mem_append_right _ hw), ?_⟩
    · have here : (List.replicate k none ++ (e :: es).map some).toArray[k]?.join = some e := by
        simp
      have next : (List.replicate k none ++ (e :: es).map some).toArray.setIfInBounds k none =
          (List.replicate (k+1) none ++ es.map some).toArray := by
        rw [List.setIfInBounds_toArray, List.map_cons, retire]
      rw [List.length_cons, List.range'_succ, Assignment.visit]
      simp only [here, get_holds h e.2.1 reads, ← eqs e List.mem_cons_self, written, next,
        bind, Option.bind]
      exact rest
    · intro a ha w hw
      rcases List.mem_cons.mp ha with rfl | ha
      · exact keep w (List.mem_append_left _ hw)
      · exact defs a ha w hw

end Solver

/-- Scattering a list over distinct ports and reading the ports back
returns the list. -/
theorem scatter_ports {R : Type} (C : CommRingModel R) (ps : List Nat) (x : List R)
    (nd : ps.Nodup) (len : x.length = ps.length) : ps.map (scatter C ps x) = x := by
  induction ps generalizing x with
  | nil =>
    cases x with
    | nil => rfl
    | cons a as => simp at len
  | cons p ps ih =>
    cases x with
    | nil => simp at len
    | cons a as =>
      rw [List.nodup_cons] at nd
      simp only [List.length_cons, Nat.succ.injEq] at len
      have head : scatter C (p :: ps) (a :: as) p = a := by
        simp [scatter, scatter_outside C ps as p nd.1, C.zero_add]
      have tail : ps.map (scatter C (p :: ps) (a :: as)) = ps.map (scatter C ps as) := by
        apply List.map_congr_left
        intro w hw
        have ne : w ≠ p := fun e => nd.1 (e ▸ hw)
        simp [scatter, ne]
      rw [List.map_cons, head, tail, ih as nd.2 len]

/-- The regime-`r` values of the outputs, computed by the array solver of the
CSR stack over the projected gates in the net's own edge order. -/
@[expose] def HNet.exec (r : Sig.Regime) (net : HNet Sig) (x : List (Sig.Carrier r)) :
    Option (List (Sig.Carrier r)) :=
  (net.edges.mapM (HEdge.toGate? r)).bind fun gs =>
    (solveHg (Sig.ring r).zero (gate (Sig.ring r)) net.wires.length net.inputs x gs
      (List.range gs.length)).map fun v => net.outputs.map v

/-- What the array solver needs: distinct inputs, an SSA schedule that
defines every output, declared inputs and targets, and a well-shaped gate
image for every edge. Reads are not counted. -/
@[expose] def HNet.runnable (r : Sig.Regime) (net : HNet Sig) : Bool :=
  decide net.inputs.Nodup && orderedFrom net.edges net.inputs &&
  net.outputs.all (fun w => decide (w ∈ definedAfter net.edges net.inputs)) &&
  (net.inputs ++ net.edges.flatMap HEdge.tgts).all (fun w => decide (w < net.wires.length)) &&
  net.edges.all fun e => ((e.toGate? r).map gateShaped).getD false

private theorem toGates_total {r : Sig.Regime} (es : List (HEdge Sig))
    (h : ∀ e ∈ es, ((e.toGate? r).map gateShaped).getD false = true) :
    ∃ gs, es.mapM (HEdge.toGate? r) = some gs ∧ ∀ g ∈ gs, gateShaped g = true := by
  induction es with
  | nil => exact ⟨[], rfl, fun _ m => nomatch m⟩
  | cons e es ih =>
    obtain ⟨gs, rest, shaped⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have here := h e List.mem_cons_self
    cases hg : e.toGate? r with
    | none => rw [hg] at here; cases here
    | some g =>
      rw [hg] at here
      refine ⟨g :: gs, by rw [List.mapM_cons, hg, rest]; rfl, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact here
      · exact shaped a ha

private theorem scheduled_gates {r : Sig.Regime} {n : Nat} (es : List (HEdge Sig))
    (gs : List (HgEdge (Sig.Carrier r))) (proj : es.mapM (HEdge.toGate? r) = some gs)
    (D : List Nat) (ok : orderedFrom es D = true) (bound : ∀ e ∈ es, ∀ w ∈ e.tgts, w < n) :
    Scheduled n gs D := by
  induction es generalizing gs D with
  | nil => cases proj; exact trivial
  | cons e es ih =>
    obtain ⟨op, rest, _, hrest, rfl⟩ := toGates_cons proj
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨reads, fresh⟩, nd⟩, later⟩ := ok
    exact ⟨reads, fun w hw => ⟨fresh w hw, bound e List.mem_cons_self w hw⟩, nd,
      ih rest hrest _ later (fun a ha => bound a (List.mem_cons_of_mem _ ha))⟩

/-- On a runnable net the array solver answers, and its answer is the value
the net assigns to its outputs. -/
theorem HNet.exec_eq {net : HNet Sig} {r : Sig.Regime} (ok : net.runnable r = true)
    {x : List (Sig.Carrier r)} (len : x.length = net.inputs.length) :
    ∃ v, evalRegime r net x = some v ∧ net.exec r x = some (net.outputs.map v) := by
  simp only [HNet.runnable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨nd, ordered⟩, defined⟩, bounds⟩, images⟩ := ok
  obtain ⟨gs, proj, shaped⟩ := toGates_total net.edges images
  obtain ⟨v, run, keep, eqs⟩ := run_gates net.edges gs proj shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs x)
  have inputs : net.inputs.map v = x :=
    (List.map_congr_left fun i hi => keep i hi).trans (scatter_ports (Sig.ring r) net.inputs x nd len)
  have blank : Holds net.wires.length v [] (Array.replicate net.wires.length none) := by
    refine ⟨Array.size_replicate, (fun _ m => nomatch m), fun w hw _ => ?_⟩
    simp [hw]
  obtain ⟨t, written, held⟩ := put_holds net.inputs blank nd (fun _ _ => List.not_mem_nil)
    (fun w hw => bounds w (List.mem_append_left _ hw))
  rw [inputs] at written
  obtain ⟨f, visited, keepF, defs⟩ := visit_holds (Sig.ring r).zero (gate (Sig.ring r)) gs 0 held
    (scheduled_gates net.edges gs proj _ (by rw [List.append_nil]; exact ordered)
      (fun e he w hw => bounds w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hw⟩))))
    eqs
  refine ⟨v, by rw [evalRegime, ite_eq_left len]; exact run, ?_⟩
  have solved : solveHg (Sig.ring r).zero (gate (Sig.ring r)) net.wires.length net.inputs x gs
      (List.range gs.length) = some f := by
    rw [solveHg, written, List.range_eq_range']
    exact visited
  rw [HNet.exec, proj, Option.bind_some, solved, Option.map_some]
  congr 1
  apply List.map_congr_left
  intro w hw
  rcases mem_definedAfter (defined w hw) with hw | ⟨e, he, hw⟩
  · exact keepF w (List.mem_append_left _ hw)
  · obtain ⟨g, hg, eq⟩ := toGates_targets proj he
    exact defs g hg w (eq ▸ hw)

/-! ## The tangent as the dual part of evaluation over `R[ε]/(ε²)`

In an integral domain (`Int`, `Fp61`, `GF2_64`, `GF2_192`) the premise `ε * ε = 0` of
`evalRegime_nudge` forces `ε = 0`, and the theorem then says nothing. Evaluating the net over
`DualCarrier R := R × R`, where `(0, 1)` squares to zero in every commutative ring, gives the
same statement with a nonzero infinitesimal: the second component of each output is
`jvpRegime`.
-/

/-- Dual-number carrier `R[ε]/(ε²)` represented as `(primal, tangent) : R × R`. -/
abbrev DualCarrier (R : Type _) : Type _ := R × R

/-- Constructive commutative ring structure on `DualCarrier R = R[ε]/(ε²)` for any
`CommRingModel R`: `(a, u) + (b, v) = (a + b, u + v)` and
`(a, u) * (b, v) = (a * b, a * v + u * b)`. -/
@[expose] def dualCommRingModel {R : Type _} (C : CommRingModel R) :
    CommRingModel (DualCarrier R) where
  zero := (C.zero, C.zero)
  one  := (C.one, C.zero)
  add  := fun p q => (C.add p.1 q.1, C.add p.2 q.2)
  mul  := fun p q => (C.mul p.1 q.1, C.add (C.mul p.1 q.2) (C.mul p.2 q.1))
  neg  := fun p => (C.neg p.1, C.neg p.2)
  add_assoc := fun a b c => Prod.ext (C.add_assoc a.1 b.1 c.1) (C.add_assoc a.2 b.2 c.2)
  add_comm  := fun a b => Prod.ext (C.add_comm a.1 b.1) (C.add_comm a.2 b.2)
  zero_add  := fun a => Prod.ext (C.zero_add a.1) (C.zero_add a.2)
  add_zero  := fun a => Prod.ext (C.add_zero a.1) (C.add_zero a.2)
  add_left_neg := fun a => Prod.ext (C.add_left_neg a.1) (C.add_left_neg a.2)
  mul_assoc := fun a b c => by
    refine Prod.ext (C.mul_assoc a.1 b.1 c.1) ?_
    dsimp only
    rw [C.right_distrib (C.mul a.1 b.2) (C.mul a.2 b.1) c.1,
        C.left_distrib a.1 (C.mul b.1 c.2) (C.mul b.2 c.1),
        C.mul_assoc a.1 b.1 c.2, C.mul_assoc a.1 b.2 c.1, C.mul_assoc a.2 b.1 c.1,
        C.add_assoc]
  mul_comm := fun a b => by
    refine Prod.ext (C.mul_comm a.1 b.1) ?_
    dsimp only
    rw [C.mul_comm a.1 b.2, C.mul_comm a.2 b.1, C.add_comm]
  one_mul := fun a => by
    refine Prod.ext (C.one_mul a.1) ?_
    dsimp only
    rw [C.one_mul, C.zero_mul, C.add_zero]
  mul_one := fun a => by
    refine Prod.ext (C.mul_one a.1) ?_
    dsimp only
    rw [C.mul_zero, C.mul_one, C.zero_add]
  zero_mul := fun a => by
    refine Prod.ext (C.zero_mul a.1) ?_
    dsimp only
    rw [C.zero_mul, C.zero_mul, C.add_zero]
  mul_zero := fun a => by
    refine Prod.ext (C.mul_zero a.1) ?_
    dsimp only
    rw [C.mul_zero, C.mul_zero, C.add_zero]
  left_distrib := fun a b c => by
    refine Prod.ext (C.left_distrib a.1 b.1 c.1) ?_
    dsimp only
    rw [C.left_distrib a.1 b.2 c.2, C.left_distrib a.2 b.1 c.1, C.add_four_interchange]
  right_distrib := fun a b c => by
    refine Prod.ext (C.right_distrib a.1 b.1 c.1) ?_
    dsimp only
    rw [C.right_distrib a.1 b.1 c.2, C.right_distrib a.2 b.2 c.1, C.add_four_interchange]

/-- Infinitesimal generator `ε = (0, 1)` of `DualCarrier R`. -/
@[expose] def dualEps {R : Type _} (C : CommRingModel R) : DualCarrier R :=
  (C.zero, C.one)

/-- Scalar constant embedding `a ↦ (a, 0)` into `DualCarrier R`. -/
@[expose] def dualConst {R : Type _} (C : CommRingModel R) (a : R) : DualCarrier R :=
  (a, C.zero)

/-- `(0, 1) * (0, 1) = (0, 0)` in `DualCarrier R`, for every ring `R`. -/
theorem dualEps_sq_zero {R : Type _} (C : CommRingModel R) :
    (dualCommRingModel C).mul (dualEps C) (dualEps C) = (dualCommRingModel C).zero := by
  refine Prod.ext (C.zero_mul C.zero) ?_
  dsimp only [dualCommRingModel, dualEps]
  rw [C.zero_mul, C.one_mul, C.add_zero]

theorem dualNudge_pair {R : Type _} (C : CommRingModel R) (a da : R) :
    (dualCommRingModel C).add (dualConst C a)
      ((dualCommRingModel C).mul (dualEps C) (dualConst C da)) = (a, da) := by
  refine Prod.ext ?_ ?_ <;> dsimp only [dualCommRingModel, dualConst, dualEps]
  · rw [C.zero_mul, C.add_zero]
  · rw [C.zero_mul, C.one_mul, C.zero_add, C.zero_add]

private theorem zip_eq_dual_nudge {R : Type _} (C : CommRingModel R) :
    ∀ (xs dxs : List R), xs.length = dxs.length →
      List.zip xs dxs =
        nudge (dualCommRingModel C) (dualEps C) (xs.map (dualConst C)) (dxs.map (dualConst C))
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: xs, da :: dxs, h => by
    simp only [List.zip_cons_cons, List.map_cons, nudge, List.zipWith_cons_cons,
      dualNudge_pair, zip_eq_dual_nudge C xs dxs (Nat.succ.inj h)]

/-- Lift a `DiffHgOp R` gate to `DualCarrier R` by embedding static coefficients with zero tangent. -/
@[expose] def _root_.Aurora.Exec.OpenHypergraph.DiffHgOp.toDual {R : Type} (C : CommRingModel R) :
    DiffHgOp R → DiffHgOp (DualCarrier R)
  | .const c => .const (dualConst C c)
  | .copy k => .copy k
  | .add => .add
  | .scale c => .scale (dualConst C c)
  | .mul => .mul
  | .matVec rows cols w => .matVec rows cols (w.map (dualConst C))

private theorem dualConst_add {R : Type} (C : CommRingModel R) (a b : R) :
    (dualCommRingModel C).add (dualConst C a) (dualConst C b) = dualConst C (C.add a b) :=
  Prod.ext rfl (C.add_zero C.zero)

private theorem dualConst_mul {R : Type} (C : CommRingModel R) (a b : R) :
    (dualCommRingModel C).mul (dualConst C a) (dualConst C b) = dualConst C (C.mul a b) := by
  refine Prod.ext rfl ?_
  dsimp only [dualCommRingModel, dualConst]
  rw [C.mul_zero, C.zero_mul, C.add_zero]

private theorem gate_dualConst {R : Type} (C : CommRingModel R) (op : DiffHgOp R)
    (xs : List R) (hx : xs.length = hgInputs op) :
    gate (dualCommRingModel C) (op.toDual C) (xs.map (dualConst C)) =
      (gate C op xs).map (dualConst C) := by
  cases op with
  | const c => rfl
  | copy k =>
    obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := by match xs, hx with | [a], _ => exact ⟨a, rfl⟩
    simp [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, gate, List.map_replicate]
  | add =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
      match xs, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    simp [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, gate, dualConst_add]
  | scale c =>
    obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := by match xs, hx with | [a], _ => exact ⟨a, rfl⟩
    simp [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, gate, dualConst_mul]
  | mul =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
      match xs, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    simp [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, gate, dualConst_mul]
  | matVec m n w =>
    simp only [hgInputs] at hx
    simp only [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, gate, hgMatVec, List.map_map]
    apply List.map_congr_left
    intro i _
    have aux : ∀ (js : List Nat),
        (∀ j ∈ js, j < xs.length) →
        js.foldr (fun j acc => (dualCommRingModel C).add
          ((dualCommRingModel C).mul ((w.map (dualConst C)).getD (i * n + j) (dualCommRingModel C).zero)
            (((xs.map (dualConst C)).toArray).getD j (dualCommRingModel C).zero)) acc)
          (dualCommRingModel C).zero =
        dualConst C (js.foldr (fun j acc => C.add
          (C.mul (w.getD (i * n + j) C.zero) (xs.toArray.getD j C.zero)) acc) C.zero) := by
      intro js
      induction js with
      | nil => intro _; rfl
      | cons j js ih =>
        intro hjs
        have hj : j < xs.length := hjs j List.mem_cons_self
        rw [List.foldr_cons, List.foldr_cons, ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk))]
        have hW : (w.map (dualConst C)).getD (i * n + j) (dualCommRingModel C).zero =
            dualConst C (w.getD (i * n + j) C.zero) := by
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
          cases w[i * n + j]? <;> rfl
        have hX : ((xs.map (dualConst C)).toArray).getD j (dualCommRingModel C).zero =
            dualConst C (xs.toArray.getD j C.zero) := by
          simp [Array.getD_eq_getD_getElem?, hj]
        rw [hW, hX, dualConst_mul, dualConst_add]
    simp only [List.foldr_map, Function.comp_apply]
    exact aux (List.range n) (fun j hj => hx ▸ List.mem_range.mp hj)

private theorem tangentGate_dualConst {R : Type} (C : CommRingModel R) (op : DiffHgOp R)
    (xs dxs : List R) (hx : xs.length = hgInputs op) (hd : dxs.length = hgInputs op) :
    tangentGate (dualCommRingModel C) (op.toDual C)
        (xs.map (dualConst C)) (dxs.map (dualConst C)) =
      (tangentGate C op xs dxs).map (dualConst C) := by
  cases op with
  | const c => rfl
  | copy k | add | scale c | matVec m n w =>
    exact gate_dualConst C _ dxs hd
  | mul =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
      match xs, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨da, db, rfl⟩ : ∃ a b, dxs = [a, b] := by
      match dxs, hd with | [a, b], _ => exact ⟨a, b, rfl⟩
    simp [Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, tangentGate, dualConst_mul, dualConst_add]

/-- A gate evaluated over `DualCarrier R` on `(input, tangent)` pairs returns the pairs
`(output, tangent of output)`, with no nilsquare premise on `R`. -/
theorem gate_toDual {R : Type} (C : CommRingModel R) (op : DiffHgOp R)
    (xs dxs : List R) (hx : xs.length = hgInputs op) (hd : dxs.length = hgInputs op) :
    gate (dualCommRingModel C) (op.toDual C) (List.zip xs dxs) =
      List.zip (gate C op xs) (tangentGate C op xs dxs) := by
  have hLen : xs.length = dxs.length := hx.trans hd.symm
  have hOutLen : (gate C op xs).length = (tangentGate C op xs dxs).length := by
    rw [gate_length C op xs]
    cases op with
    | const _ => rfl
    | copy _ | add | scale _ | matVec _ _ _ => exact (gate_length C _ dxs).symm
    | mul =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
        match xs, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
      obtain ⟨da, db, rfl⟩ : ∃ a b, dxs = [a, b] := by
        match dxs, hd with | [a, b], _ => exact ⟨a, b, rfl⟩
      rfl
  have hInDual : hgInputs (op.toDual C) = hgInputs op := by cases op <;> rfl
  rw [zip_eq_dual_nudge C xs dxs hLen,
      gate_nudge (dualCommRingModel C) (op.toDual C) (dualEps C) (dualEps_sq_zero C)
        (xs.map (dualConst C)) (dxs.map (dualConst C))
        (by rw [List.length_map, hInDual]; exact hx)
        (by rw [List.length_map, hInDual]; exact hd),
      gate_dualConst C op xs hx,
      tangentGate_dualConst C op xs dxs hx hd,
      ← zip_eq_dual_nudge C (gate C op xs) (tangentGate C op xs dxs) hOutLen]

/-- Lift an entire multi-regime signature `Sig` to its dual-number signature `dualAlgSig Sig`. -/
@[expose] def dualAlgSig (Sig : AlgSig) : AlgSig where
  Regime := Sig.Regime
  decEqRegime := Sig.decEqRegime
  Carrier := fun r => DualCarrier (Sig.Carrier r)
  ring := fun r => dualCommRingModel (Sig.ring r)
  decEqCarrier := fun r => by
    letI := Sig.decEqCarrier r
    infer_instance
  encodeWords := fun r p => Ty.cutFrame (Sig.encodeWords r p.2) (Sig.encodeWords r p.1)
  radixGen := fun r => dualConst (Sig.ring r) (Sig.radixGen r)
  challengeCodec := Sig.challengeCodec
  challengeWords := Sig.challengeWords
  decodeChallengeWords := fun r ws => dualConst (Sig.ring r) (Sig.decodeChallengeWords r ws)

@[expose] def _root_.Aurora.Core.Syntax.Ty.toDual : Ty Sig → Ty (dualAlgSig Sig)
  | .unit => .unit
  | .bool => .bool
  | .word w => .word w
  | .addr => .addr
  | .cap => .cap
  | .alg r => .alg r
  | .prod a b => .prod a.toDual b.toDual
  | .sum a b => .sum a.toDual b.toDual
  | .downPos a => .downPos a.toDual
  | .upNeg r => .upNeg r
  | .sharedNeed a => .sharedNeed a.toDual
  | .coCut a b => .coCut a.toDual b.toDual

@[expose] def WireDecl.toDual (w : WireDecl Sig) : WireDecl (dualAlgSig Sig) :=
  ⟨w.ty.toDual, w.grade, w.sec⟩

@[expose] def HOp.toDual : HOp Sig → HOp (dualAlgSig Sig)
  | .const r c => .const r (dualConst (Sig.ring r) c)
  | .copy r k => .copy r k
  | .add r => .add r
  | .neg r => .neg r
  | .scale r c => .scale r (dualConst (Sig.ring r) c)
  | .mul r => .mul r
  | .matVec r rows cols w => .matVec r rows cols (w.map (dualConst (Sig.ring r)))
  | .varMatVec r rows cols tr => .varMatVec r rows cols tr
  | .outer r rows cols => .outer r rows cols
  | .rankOneUpdate r dim a => .rankOneUpdate r dim (dualConst (Sig.ring r) a)
  | .hadamard r k => .hadamard r k
  | .mbpPerm r n g => .mbpPerm r n g
  | .lookup r t => .lookup r (t.map (dualConst (Sig.ring r)))
  | .bvPrim w op => .bvPrim w op
  | .bridgeEmbed w r₁ r₂ => .bridgeEmbed w r₁ r₂
  | .blindCommit r h tag ph => .blindCommit r h tag ph
  | .squeezeChal r ph => .squeezeChal r ph
  | .memEffect sp w wr => .memEffect sp w wr
  | .gammaSec r => .gammaSec r

@[expose] def HEdge.toDual (e : HEdge Sig) : HEdge (dualAlgSig Sig) :=
  ⟨e.op.toDual, e.srcs, e.tgts⟩

@[expose] def HNet.toDual (net : HNet Sig) : HNet (dualAlgSig Sig) :=
  ⟨net.wires.map WireDecl.toDual, net.edges.map HEdge.toDual,
   net.inputs, net.padInputs, net.outputs⟩

/-- Evaluate a regime-`r` net over `DualCarrier (Sig.Carrier r)` on primal inputs `x`
paired with input tangents `dx`. -/
@[expose] def evalDualGates (r : Sig.Regime) (net : HNet Sig)
    (x dx : List (Sig.Carrier r)) : Option (RegimeAssign (dualAlgSig Sig) r) :=
  if x.length = dx.length then
    evalRegime (Sig := dualAlgSig Sig) r net.toDual (List.zip x dx)
  else none

private theorem toDiffHgOp_toDual (r : Sig.Regime) (op : HOp Sig)
    {dop : DiffHgOp (Sig.Carrier r)} (h : op.toDiffHgOp? r = some dop) :
    HOp.toDiffHgOp? (Sig := dualAlgSig Sig) r op.toDual = some (dop.toDual (Sig.ring r)) := by
  cases op <;> simp only [HOp.toDiffHgOp?] at h
  all_goals try cases h
  case const s c =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h
  case copy s k =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h
  case add s =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h
  case neg s =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      split
      · exact congrArg (fun c => some (Aurora.Exec.OpenHypergraph.DiffHgOp.scale c))
          (Prod.ext rfl (Sig.ring s).neg_zero)
      · next hne => exact absurd rfl hne
    · cases h
  case scale s c =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h
  case mul s =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h
  case matVec s m n w =>
    split at h
    · next hEq =>
      subst hEq; cases h
      simp only [HOp.toDual, HOp.toDiffHgOp?]
      first | exact ite_eq_left rfl | exact dif_pos rfl
    · cases h

private theorem toGates_toDual (r : Sig.Regime) :
    ∀ (es : List (HEdge Sig)) (gs : List (HgEdge (Sig.Carrier r))),
      es.mapM (HEdge.toGate? r) = some gs →
      (es.map HEdge.toDual).mapM (HEdge.toGate? (Sig := dualAlgSig Sig) r) =
        some (gs.map fun g => (g.1.toDual (Sig.ring r), g.2.1, g.2.2))
  | [], _, h => by cases h; rfl
  | e :: es, gs, h => by
    obtain ⟨op, rest, hop, hrest, rfl⟩ := toGates_cons h
    have hHead : HEdge.toGate? (Sig := dualAlgSig Sig) r e.toDual =
        some (op.toDual (Sig.ring r), e.srcs, e.tgts) := by
      simp only [HEdge.toDual, HEdge.toGate?, toDiffHgOp_toDual r e.op hop]
      rfl
    simp only [List.map_cons, List.mapM_cons, hHead, toGates_toDual r es rest hrest]
    rfl

private theorem gateShaped_toDual {R : Type} (C : CommRingModel R) (g : HgEdge R)
    (h : gateShaped g = true) :
    gateShaped (g.1.toDual C, g.2.1, g.2.2) = true := by
  rcases g with ⟨op, srcs, tgts⟩
  cases op <;> simpa [gateShaped, Aurora.Exec.OpenHypergraph.DiffHgOp.toDual, hgInputs, hgOutputs, validPayload] using h

private theorem orderedFrom_toDual :
    ∀ (es : List (HEdge Sig)) (d : List Nat),
      orderedFrom (es.map HEdge.toDual) d = orderedFrom es d
  | [], _ => rfl
  | e :: es, d => by
    simp only [List.map_cons, orderedFrom, HEdge.toDual, orderedFrom_toDual es]

private theorem definedAfter_toDual :
    ∀ (es : List (HEdge Sig)) (d : List Nat),
      definedAfter (es.map HEdge.toDual) d = definedAfter es d
  | [], _ => rfl
  | e :: es, d => by
    simp only [List.map_cons, definedAfter, HEdge.toDual, definedAfter_toDual es]

private theorem map_pair_eq_zip {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ (xs : List α), xs.map (fun a => (f a, g a)) = List.zip (xs.map f) (xs.map g)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.zip_cons_cons, map_pair_eq_zip f g xs]

/-- For a graded net whose operations all project to well-shaped gates, over any
`CommRingModel` (integral domains included), evaluating `net` over `DualCarrier` on
primal inputs `x` paired with tangents `net.inputs.map d` produces primal output `(vd w).1 = v w`
and dual tangent `(vd w).2 = jvpRegime r net v d w` at every output wire `w ∈ net.outputs`. -/
theorem evalDualGates_eq_jvpRegime {net : HNet Sig} {r : Sig.Regime}
    {gs : List (HgEdge (Sig.Carrier r))} (proj : net.edges.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (wf : wfGraded (toHg net) = true)
    {x : List (Sig.Carrier r)} {v : RegimeAssign Sig r} (ev : evalRegime r net x = some v)
    (d : RegimeAssign Sig r) :
    ∃ vd, evalDualGates r net x (net.inputs.map d) = some vd ∧
      ∀ w ∈ net.outputs, vd w = (v w, jvpRegime r net v d w) := by
  obtain ⟨nd, ordered, defined⟩ := wfGraded_ordered wf
  have hLenX : x.length = net.inputs.length := by
    unfold evalRegime at ev
    split at ev
    · assumption
    · cases ev
  obtain ⟨v0, run0, keep0, eqs0⟩ := run_gates net.edges gs proj shaped net.inputs ordered
    (scatter (Sig.ring r) net.inputs x)
  have hSame : v0 = v := by
    unfold evalRegime at ev
    rw [ite_eq_left hLenX] at ev
    exact Option.some.inj (run0.symm.trans ev)
  subst hSame
  obtain ⟨keepT, eqsT⟩ := run_tangents net.edges gs proj shaped net.inputs ordered v0
    (scatter (Sig.ring r) net.inputs (net.inputs.map d))
    (fun i hi => scatter_outside _ _ _ _ hi)
  rw [← jvpRegime_fold] at keepT eqsT
  have hInMap : net.inputs.map v0 = x :=
    (List.map_congr_left fun i hi => keep0 i hi).trans
      (scatter_ports (Sig.ring r) net.inputs x nd hLenX)
  have projD := toGates_toDual r net.edges gs proj
  have shapedD : ∀ g ∈ gs.map (fun g => (g.1.toDual (Sig.ring r), g.2.1, g.2.2)),
      gateShaped g = true := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact gateShaped_toDual (Sig.ring r) g0 (shaped g0 hg0)
  have ordD : orderedFrom net.toDual.edges net.toDual.inputs = true := by
    simpa [HNet.toDual, orderedFrom_toDual] using ordered
  have hZipEq : List.zip x (net.inputs.map d) = net.inputs.map (fun i => (v0 i, d i)) := by
    rw [← hInMap, ← map_pair_eq_zip]
  obtain ⟨vd, runD, keepD, eqsD⟩ := run_gates (Sig := dualAlgSig Sig) net.toDual.edges _ projD
    shapedD net.toDual.inputs ordD
    (scatter (dualCommRingModel (Sig.ring r)) net.inputs (List.zip x (net.inputs.map d)))
  have hLenDX : x.length = (net.inputs.map d).length := by rw [List.length_map]; exact hLenX
  have hZipLen : (List.zip x (net.inputs.map d)).length = net.toDual.inputs.length := by
    simp [HNet.toDual, hLenX]
  refine ⟨vd, ?_, ?_⟩
  · simp only [evalDualGates, hLenDX, ↓reduceIte]
    unfold evalRegime
    split
    · exact runD
    · next hne => exact absurd hZipLen hne
  · have all := (ordered_unique (Sig := dualAlgSig Sig)
      (fun g args => gate (dualCommRingModel (Sig.ring r)) g.1 args)
      net.toDual.edges _ projD net.toDual.inputs ordD
      vd (fun w => (v0 w, jvpRegime r net v0 d w))
      (by
        intro i hi
        have hi' : i ∈ net.inputs := hi
        rw [keepD i hi, hZipEq]
        exact (scatter_nodup (dualCommRingModel (Sig.ring r)) net.inputs (fun i => (v0 i, d i)) i
          nd hi').trans (by rw [keepT i hi', scatter_nodup _ _ _ _ nd hi']))
      eqsD
      (by
        intro g hg
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
        have lens := gateShaped_sizes g0 (shaped g0 hg0)
        dsimp only
        have e1 := map_pair_eq_zip v0 (jvpRegime r net v0 d) g0.2.2
        have e2 := map_pair_eq_zip v0 (jvpRegime r net v0 d) g0.2.1
        rw [eqs0 g0 hg0, eqsT g0 hg0] at e1
        exact e1.trans ((gate_toDual (Sig.ring r) g0.1 (g0.2.1.map v0)
          (g0.2.1.map (jvpRegime r net v0 d))
          (by simpa using lens.1) (by simpa using lens.1)).symm.trans
          (congrArg (gate (dualCommRingModel (Sig.ring r)) (g0.1.toDual (Sig.ring r))) e2.symm)))).1
    intro w hw
    apply all w
    simpa [HNet.toDual, definedAfter_toDual] using defined w hw

/-- The compiled reverse optic run on per-port cotangents `qs` pairs with the input direction
exactly as `qs` pairs with the tangent parts of the dual-number evaluation. There is no
nilsquare premise on `Sig.Carrier r`. -/
theorem toOptic_vjp_ports_eq_dual_derivative {net : HNet Sig} {r : Sig.Regime}
    {gs : List (HgEdge (Sig.Carrier r))} (proj : net.edges.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (wf : wfGraded (toHg net) = true)
    {x : List (Sig.Carrier r)} {v : RegimeAssign Sig r} (ev : evalRegime r net x = some v)
    (mask : CutMask) (d : RegimeAssign Sig r)
    (qs : List (Sig.Carrier r)) (hlen : qs.length = net.outputs.length) :
    ∃ vd revAssign,
      evalDualGates r net x (net.inputs.map d) = some vd ∧
      (∀ w ∈ net.outputs, vd w = (v w, jvpRegime r net v d w)) ∧
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ qs) = some revAssign ∧
      dotPortValues r net.outputs qs (fun w => (vd w).2) =
        dotPorts r net.inputs revAssign d := by
  obtain ⟨vd, hDual, hOut⟩ := evalDualGates_eq_jvpRegime proj shaped wf ev d
  obtain ⟨revAssign, hRev, hAdj⟩ := reverse_correct_ports r mask net v d qs hlen
  refine ⟨vd, revAssign, hDual, hOut, hRev, ?_⟩
  have hCongr : dotPortValues r net.outputs qs (fun w => (vd w).2) =
      dotPortValues r net.outputs qs (jvpRegime r net v d) := by
    simp only [dotPortValues]
    generalize (Sig.ring r).zero = acc
    have hMem : ∀ p ∈ net.outputs.zip qs, p.1 ∈ net.outputs := by
      intro p hp
      exact (List.of_mem_zip hp).1
    generalize net.outputs.zip qs = pairs at hMem
    induction pairs generalizing acc with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons, hOut p.1 (hMem p List.mem_cons_self)]
      exact ih _ (fun q hq => hMem q (List.mem_cons_of_mem _ hq))
  exact hCongr.trans hAdj

/-- Assignment-indexed specialization of `toOptic_vjp_ports_eq_dual_derivative`, composing
directly with `HypergraphOpticSpine.toOptic_vjp_sound`. -/
theorem toOptic_vjp_eq_dual_derivative {net : HNet Sig} {r : Sig.Regime}
    {gs : List (HgEdge (Sig.Carrier r))} (proj : net.edges.mapM (HEdge.toGate? r) = some gs)
    (shaped : ∀ g ∈ gs, gateShaped g = true) (wf : wfGraded (toHg net) = true)
    {x : List (Sig.Carrier r)} {v : RegimeAssign Sig r} (ev : evalRegime r net x = some v)
    (mask : CutMask) (d q : RegimeAssign Sig r) :
    ∃ vd revAssign,
      evalDualGates r net x (net.inputs.map d) = some vd ∧
      (∀ w ∈ net.outputs, vd w = (v w, jvpRegime r net v d w)) ∧
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ (net.outputs.map q)) = some revAssign ∧
      dotPorts r net.outputs q (fun w => (vd w).2) =
        dotPorts r net.inputs revAssign d := by
  obtain ⟨vd, revAssign, hDual, hOut, hRev, hEq⟩ :=
    toOptic_vjp_ports_eq_dual_derivative proj shaped wf ev mask d (net.outputs.map q)
      (List.length_map q)
  rw [dotPortValues_map] at hEq
  exact ⟨vd, revAssign, hDual, hOut, hRev, hEq⟩

/-- Quadratic polynomial `f(x) = x * x` as a single-gate graded net. -/
@[expose] def dualSquareNet (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 2 ⟨.alg r, .omega, .pub⟩, [⟨.mul r, [0, 0], [1]⟩], [0], [], [1]⟩

/-- `Int` instance (`x * x` at `x = 3, dx = 1, q = 1`):
dual evaluation produces `(9, 6)` with non-zero derivative `6 ≠ 0`, and `toOptic` VJP
equals the exact dual directional derivative `6 ≠ 0` over the integral domain `Int`. -/
theorem dualSquareNet_int_vjp_six :
    let net := dualSquareNet (Sig := stdAlgSig) .intRing
    let d : RegimeAssign stdAlgSig .intRing := fun _ => (1 : Int)
    let q : RegimeAssign stdAlgSig .intRing := fun _ => (1 : Int)
    ∃ vd revAssign,
      evalDualGates (Sig := stdAlgSig) .intRing net [(3 : Int)] [(1 : Int)] = some vd ∧
      vd 1 = ((9 : Int), (6 : Int)) ∧
      (vd 1).2 ≠ (0 : Int) ∧
      evalRegime (Sig := stdAlgSig) .intRing (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map (fun _ => (3 : Int))) ++ [(1 : Int)]) = some revAssign ∧
      dotPorts (Sig := stdAlgSig) .intRing net.outputs q (fun w => (vd w).2) =
        dotPorts (Sig := stdAlgSig) .intRing net.inputs revAssign d ∧
      dotPorts (Sig := stdAlgSig) .intRing net.inputs revAssign d = (6 : Int) := by
  let net := dualSquareNet (Sig := stdAlgSig) .intRing
  let d : RegimeAssign stdAlgSig .intRing := fun _ => (1 : Int)
  let q : RegimeAssign stdAlgSig .intRing := fun _ => (1 : Int)
  let v : RegimeAssign stdAlgSig .intRing := fun i => if i = 1 then (9 : Int) else if i = 0 then (3 : Int) else (0 : Int)
  have hProj : net.edges.mapM (HEdge.toGate? (Sig := stdAlgSig) .intRing) = some [(.mul, [0, 0], [1])] := rfl
  have hShaped : ∀ g ∈ ([(.mul, [0, 0], [1])] : List (HgEdge Int)), gateShaped g = true := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl; rfl
  have hWf : wfGraded (toHg net) = true := by rw [wfGraded, ofHg_toHg]; rfl
  have hEv : evalRegime (Sig := stdAlgSig) .intRing net [(3 : Int)] = some v := rfl
  obtain ⟨vd, revAssign, hDual, hOut, hRev, hAdj⟩ :=
    toOptic_vjp_eq_dual_derivative hProj hShaped hWf hEv #[] d q
  have hVd1 : vd 1 = ((9 : Int), (6 : Int)) := by
    have h1 := hOut 1 List.mem_cons_self
    have hJ : jvpRegime (Sig := stdAlgSig) .intRing net v d 1 = (6 : Int) := rfl
    rw [h1, hJ]
    rfl
  have hRes : (toOptic #[] net).residuals = [0] := rfl
  rw [hRes] at hRev
  refine ⟨vd, revAssign, hDual, hVd1, by rw [hVd1]; show (6 : Int) ≠ 0; decide, hRev, hAdj, ?_⟩
  rw [← hAdj]
  simp [net, dualSquareNet, dotPorts, q, hVd1, stdAlgSig, Aurora.Proof.MBP.intRingModel]

/-- `Fp61` instance (`x * x` at `x = 3, dx = 1, q = 1`):
dual evaluation and `toOptic` VJP both equal `6 ≠ 0` in the prime field `Fp61`. -/
theorem dualSquareNet_fp61_vjp_six :
    let net := dualSquareNet (Sig := stdAlgSig) .fp61
    let d : RegimeAssign stdAlgSig .fp61 := fun _ => Fp61.one
    let q : RegimeAssign stdAlgSig .fp61 := fun _ => Fp61.one
    ∃ vd revAssign,
      evalDualGates (Sig := stdAlgSig) .fp61 net [Fp61.ofNat 3] [Fp61.one] = some vd ∧
      vd 1 = (Fp61.ofNat 9, Fp61.ofNat 6) ∧
      (vd 1).2 ≠ Fp61.zero ∧
      evalRegime (Sig := stdAlgSig) .fp61 (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map (fun _ => Fp61.ofNat 3)) ++ [Fp61.one]) = some revAssign ∧
      dotPorts (Sig := stdAlgSig) .fp61 net.outputs q (fun w => (vd w).2) =
        dotPorts (Sig := stdAlgSig) .fp61 net.inputs revAssign d ∧
      dotPorts (Sig := stdAlgSig) .fp61 net.inputs revAssign d = Fp61.ofNat 6 := by
  let net := dualSquareNet (Sig := stdAlgSig) .fp61
  let d : RegimeAssign stdAlgSig .fp61 := fun _ => Fp61.one
  let q : RegimeAssign stdAlgSig .fp61 := fun _ => Fp61.one
  let v : RegimeAssign stdAlgSig .fp61 :=
    fun i => if i = 1 then Fp61.ofNat 9 else if i = 0 then Fp61.ofNat 3 else Fp61.zero
  have hProj : net.edges.mapM (HEdge.toGate? (Sig := stdAlgSig) .fp61) = some [(.mul, [0, 0], [1])] := rfl
  have hShaped : ∀ g ∈ ([(.mul, [0, 0], [1])] : List (HgEdge Fp61)), gateShaped g = true := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl; rfl
  have hWf : wfGraded (toHg net) = true := by rw [wfGraded, ofHg_toHg]; rfl
  have hEv : evalRegime (Sig := stdAlgSig) .fp61 net [Fp61.ofNat 3] = some v := rfl
  obtain ⟨vd, revAssign, hDual, hOut, hRev, hAdj⟩ :=
    toOptic_vjp_eq_dual_derivative hProj hShaped hWf hEv #[] d q
  have hVd1 : vd 1 = (Fp61.ofNat 9, Fp61.ofNat 6) := by
    have h1 := hOut 1 List.mem_cons_self
    have hJ : jvpRegime (Sig := stdAlgSig) .fp61 net v d 1 = Fp61.ofNat 6 := rfl
    have hV1 : v 1 = Fp61.ofNat 9 := rfl
    rw [h1, hV1, hJ]
    rfl
  have hRes : (toOptic #[] net).residuals = [0] := rfl
  rw [hRes] at hRev
  have hV0 : v 0 = Fp61.ofNat 3 := rfl
  simp only [List.map_cons, List.map_nil, hV0] at hRev
  have hNe : (vd 1).2 ≠ Fp61.zero := by
    rw [hVd1]
    show Fp61.ofNat 6 ≠ Fp61.zero
    intro h
    exact absurd (congrArg ModRing.val h) (by decide)
  refine ⟨vd, revAssign, hDual, hVd1, hNe, hRev, hAdj, ?_⟩
  rw [← hAdj]
  simp only [net, dualSquareNet, dotPorts, List.foldl_cons, List.foldl_nil, q, hVd1]
  rfl

/-- Bilinear product `f(x, y) = (x * y, x * y)` exported at two output ports `[2, 2]`
with `.omega` grade. Unlike `x * x` (whose derivative `2x` vanishes in characteristic 2),
`x * y` has nonzero partial derivatives `y` and `x` in every ring, including `GF(2^64)` and
`GF(2^192)`, while exercising repeated-output reverse-port cotangent summing on `toOptic`. -/
@[expose] def mulDupOutNet (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 3 ⟨.alg r, .omega, .pub⟩, [⟨.mul r, [0, 1], [2]⟩], [0, 1], [], [2, 2]⟩

/-- In any characteristic-2 ring (`a + a = 0`), the dual derivative of `dualSquareNet` (`x * x`)
vanishes identically (`d(x^2)/dx = 2x = 0`), which is why characteristic-2 derivative tests use
a bilinear multi-input net such as `mulDupOutNet`. -/
theorem dualSquareNet_char2_vanishes (r : Sig.Regime)
    (hChar2 : ∀ a : Sig.Carrier r, (Sig.ring r).add a a = (Sig.ring r).zero)
    (x dx : Sig.Carrier r) :
    let net := dualSquareNet (Sig := Sig) r
    ∃ vd, evalDualGates r net [x] [dx] = some vd ∧
      vd 1 = ((Sig.ring r).mul x x, (Sig.ring r).zero) := by
  intro net
  let C := Sig.ring r
  let d : RegimeAssign Sig r := fun i => if i = 0 then dx else C.zero
  have hProj : net.edges.mapM (HEdge.toGate? r) = some [(.mul, [0, 0], [1])] := by
    simp [net, dualSquareNet, HEdge.toGate?, HOp.toDiffHgOp?]
  have hShaped : ∀ g ∈ ([(.mul, [0, 0], [1])] : List (HgEdge (Sig.Carrier r))),
      gateShaped g = true := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl; rfl
  have hWf : wfGraded (toHg net) = true := by rw [wfGraded, ofHg_toHg]; rfl
  obtain ⟨nd, ordered, _⟩ := wfGraded_ordered hWf
  obtain ⟨v, hRun, hKeep, hEqs⟩ := run_gates net.edges _ hProj hShaped net.inputs ordered
    (scatter C net.inputs [x])
  have hEv : evalRegime r net [x] = some v := by
    have hLen : [x].length = net.inputs.length := rfl
    rw [evalRegime, ite_eq_left hLen]; exact hRun
  have hV0 : v 0 = x := by
    rw [hKeep 0 List.mem_cons_self]
    simp [net, dualSquareNet, scatter, C.zero_add]
  have hV1 : v 1 = C.mul x x := by
    have h1 := hEqs (.mul, [0, 0], [1]) List.mem_cons_self
    simp only [List.map_cons, List.map_nil, gate, List.cons.injEq, and_true, hV0] at h1
    exact h1
  obtain ⟨keepT, eqsT⟩ := run_tangents net.edges _ hProj hShaped net.inputs ordered v
    (scatter C net.inputs (net.inputs.map d)) (fun i hi => scatter_outside C _ _ i hi)
  rw [← jvpRegime_fold] at keepT eqsT
  have hJ0 : jvpRegime r net v d 0 = dx := by
    rw [keepT 0 List.mem_cons_self, scatter_nodup C net.inputs d 0 nd List.mem_cons_self]
    rfl
  have hJ1 : jvpRegime r net v d 1 = C.zero := by
    have h1 := eqsT (.mul, [0, 0], [1]) List.mem_cons_self
    simp only [List.map_cons, List.map_nil, tangentGate, List.headD_cons, List.tail_cons,
      List.cons.injEq, and_true, hV0, hJ0] at h1
    rw [h1, C.mul_comm x dx, hChar2 (C.mul dx x)]
  obtain ⟨vd, hDual, hOut⟩ := evalDualGates_eq_jvpRegime hProj hShaped hWf hEv d
  have hDMap : net.inputs.map d = [dx] := rfl
  rw [hDMap] at hDual
  refine ⟨vd, hDual, ?_⟩
  rw [hOut 1 List.mem_cons_self, hV1, hJ1]

/-- Universal per-port dual-derivative / reverse-optic pairing on `mulDupOutNet` (`x * y`
exported twice at `[2, 2]`): holds over every commutative ring (including characteristic-2
binary fields), with distinct reverse input ports (`Nodup`) and arbitrary per-port cotangents
`[q₀, q₁]` summing to `(q₀ + q₁) * (dx * y + x * dy)`. -/
theorem mulDupOutNet_vjp_ports (r : Sig.Regime)
    (x y dx dy q₀ q₁ : Sig.Carrier r) :
    let net := mulDupOutNet (Sig := Sig) r
    let C := Sig.ring r
    let d : RegimeAssign Sig r := fun i => if i = 0 then dx else if i = 1 then dy else C.zero
    wfGraded (toHg net) = true ∧
    (toOptic #[] net).rev.inputs.Nodup ∧
    ∃ v vd revAssign,
      evalRegime r net [x, y] = some v ∧
      evalDualGates r net [x, y] [dx, dy] = some vd ∧
      vd 2 = (C.mul x y, C.add (C.mul dx y) (C.mul x dy)) ∧
      evalRegime r (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map v) ++ [q₀, q₁]) = some revAssign ∧
      dotPortValues r net.outputs [q₀, q₁] (fun w => (vd w).2) =
        dotPorts r net.inputs revAssign d ∧
      dotPorts r net.inputs revAssign d =
        C.mul (C.add q₀ q₁) (C.add (C.mul dx y) (C.mul x dy)) := by
  intro net C d
  have hProj : net.edges.mapM (HEdge.toGate? r) = some [(.mul, [0, 1], [2])] := by
    simp [net, mulDupOutNet, HEdge.toGate?, HOp.toDiffHgOp?]
  have hShaped : ∀ g ∈ ([(.mul, [0, 1], [2])] : List (HgEdge (Sig.Carrier r))),
      gateShaped g = true := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl; rfl
  have hWf : wfGraded (toHg net) = true := by rw [wfGraded, ofHg_toHg]; rfl
  have hNd : (toOptic #[] net).rev.inputs.Nodup :=
    toOptic_rev_inputs_nodup #[] net fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨r, rfl⟩
      · rcases List.mem_singleton.mp hw with rfl
        exact ⟨r, rfl⟩
  obtain ⟨nd, ordered, _⟩ := wfGraded_ordered hWf
  obtain ⟨v, hRun, hKeep, hEqs⟩ := run_gates net.edges _ hProj hShaped net.inputs ordered
    (scatter C net.inputs [x, y])
  have hEv : evalRegime r net [x, y] = some v := by
    have hLen : [x, y].length = net.inputs.length := rfl
    rw [evalRegime, ite_eq_left hLen]; exact hRun
  have hV0 : v 0 = x := by
    rw [hKeep 0 List.mem_cons_self]
    simp [net, mulDupOutNet, scatter, C.zero_add]
  have hV1 : v 1 = y := by
    rw [hKeep 1 (List.mem_cons_of_mem _ List.mem_cons_self)]
    simp [net, mulDupOutNet, scatter, C.zero_add]
  have hV2 : v 2 = C.mul x y := by
    have h2 := hEqs (.mul, [0, 1], [2]) List.mem_cons_self
    simp only [List.map_cons, List.map_nil, gate, List.cons.injEq, and_true, hV0, hV1] at h2
    exact h2
  obtain ⟨keepT, eqsT⟩ := run_tangents net.edges _ hProj hShaped net.inputs ordered v
    (scatter C net.inputs (net.inputs.map d)) (fun i hi => scatter_outside C _ _ i hi)
  rw [← jvpRegime_fold] at keepT eqsT
  have hJ0 : jvpRegime r net v d 0 = dx := by
    rw [keepT 0 List.mem_cons_self, scatter_nodup C net.inputs d 0 nd List.mem_cons_self]
    rfl
  have hJ1 : jvpRegime r net v d 1 = dy := by
    rw [keepT 1 (List.mem_cons_of_mem _ List.mem_cons_self),
      scatter_nodup C net.inputs d 1 nd (List.mem_cons_of_mem _ List.mem_cons_self)]
    rfl
  have hJ2 : jvpRegime r net v d 2 = C.add (C.mul dx y) (C.mul x dy) := by
    have h2 := eqsT (.mul, [0, 1], [2]) List.mem_cons_self
    simp only [List.map_cons, List.map_nil, tangentGate, List.headD_cons, List.tail_cons,
      List.cons.injEq, and_true, hV0, hV1, hJ0, hJ1] at h2
    exact h2
  obtain ⟨vd, revAssign, hDual, hOut, hRev, hAdj⟩ :=
    toOptic_vjp_ports_eq_dual_derivative hProj hShaped hWf hEv #[] d [q₀, q₁] rfl
  have hDMap : net.inputs.map d = [dx, dy] := rfl
  rw [hDMap] at hDual
  have hVd2 : vd 2 = (C.mul x y, C.add (C.mul dx y) (C.mul x dy)) := by
    rw [hOut 2 List.mem_cons_self, hV2, hJ2]
  refine ⟨hWf, hNd, v, vd, revAssign, hEv, hDual, hVd2, hRev, hAdj, ?_⟩
  rw [← hAdj]
  change C.add (C.add C.zero (C.mul q₀ (vd 2).2)) (C.mul q₁ (vd 2).2) = _
  rw [C.zero_add, ← C.right_distrib, hVd2]

/-- Characteristic-2 `GF2_192` witness on `mulDupOutNet` (`x * y` exported twice `[2, 2]`):
distinct cotangents `q₀ ≠ q₁` yield a nonzero dual derivative and nonzero paired VJP, whereas
equal cotangents `[q₀, q₀]` cancel to `0` (`q₀ + q₀ = 0`), and the compiled reverse net is
itself graded (`wfGraded = true`). -/
theorem mulDupOutNet_gf2_192_nonzero :
    let net := mulDupOutNet (Sig := stdAlgSig) .gf2_192
    let C := stdAlgSig.ring .gf2_192
    let x : stdAlgSig.Carrier .gf2_192 := (⟨⟨2#64⟩, ⟨1#64⟩, ⟨0#64⟩⟩ : GF2_192)
    let y : stdAlgSig.Carrier .gf2_192 := (GF2_192.one : GF2_192)
    let dx : stdAlgSig.Carrier .gf2_192 := (GF2_192.one : GF2_192)
    let dy : stdAlgSig.Carrier .gf2_192 := (GF2_192.zero : GF2_192)
    let d : RegimeAssign stdAlgSig .gf2_192 := fun i => if i = 0 then dx else if i = 1 then dy else C.zero
    let q₀ : stdAlgSig.Carrier .gf2_192 := (GF2_192.one : GF2_192)
    let q₁ : stdAlgSig.Carrier .gf2_192 := (⟨⟨0#64⟩, ⟨1#64⟩, ⟨0#64⟩⟩ : GF2_192)
    wfGraded (toHg (toOptic #[] net).rev) = true ∧
    q₀ ≠ q₁ ∧
    (∃ v vd revAssign,
      evalRegime (Sig := stdAlgSig) .gf2_192 net [x, y] = some v ∧
      evalDualGates (Sig := stdAlgSig) .gf2_192 net [x, y] [dx, dy] = some vd ∧
      (vd 2).2 ≠ C.zero ∧
      evalRegime (Sig := stdAlgSig) .gf2_192 (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map v) ++ [q₀, q₁]) = some revAssign ∧
      dotPortValues (Sig := stdAlgSig) .gf2_192 net.outputs [q₀, q₁] (fun w => (vd w).2) =
        dotPorts (Sig := stdAlgSig) .gf2_192 net.inputs revAssign d ∧
      dotPorts (Sig := stdAlgSig) .gf2_192 net.inputs revAssign d ≠ C.zero) ∧
    (∃ v vd revAssign,
      evalRegime (Sig := stdAlgSig) .gf2_192 net [x, y] = some v ∧
      evalDualGates (Sig := stdAlgSig) .gf2_192 net [x, y] [dx, dy] = some vd ∧
      evalRegime (Sig := stdAlgSig) .gf2_192 (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map v) ++ [q₀, q₀]) = some revAssign ∧
      dotPorts (Sig := stdAlgSig) .gf2_192 net.inputs revAssign d = C.zero) := by
  intro net C x y dx dy d q₀ q₁
  have hRevWf : wfGraded (toHg (toOptic #[] net).rev) = true := by
    rw [wfGraded, ofHg_toHg]; decide +kernel
  have hQNe : q₀ ≠ q₁ := by
    intro h
    exact absurd (congrArg (fun z : GF2_192 => z.c0.val) h) (by decide)
  obtain ⟨_, _, v, vd, revAssign, hEv, hDual, hVd2, hRev, hAdj, hVal⟩ :=
    mulDupOutNet_vjp_ports (Sig := stdAlgSig) .gf2_192 x y dx dy q₀ q₁
  have hTanEq : C.add (C.mul dx y) (C.mul x dy) = C.one := by
    change C.add (C.mul C.one C.one) (C.mul x C.zero) = C.one
    rw [C.one_mul, C.mul_zero, C.add_zero]
  have hTanNe : (vd 2).2 ≠ C.zero := by
    rw [hVd2]; dsimp only; rw [hTanEq]
    intro h; exact absurd (congrArg (fun z : GF2_192 => z.c0.val) h) (by decide)
  have hDotNe : dotPorts (Sig := stdAlgSig) .gf2_192 net.inputs revAssign d ≠ C.zero := by
    rw [hVal, hTanEq, C.mul_one]
    intro h; exact absurd (congrArg (fun z : GF2_192 => z.c0.val) h) (by decide)
  obtain ⟨_, _, v', vd', revAssign', hEv', hDual', _, hRev', _, hVal'⟩ :=
    mulDupOutNet_vjp_ports (Sig := stdAlgSig) .gf2_192 x y dx dy q₀ q₀
  have hCancel : dotPorts (Sig := stdAlgSig) .gf2_192 net.inputs revAssign' d = C.zero := by
    have hQQ : (stdAlgSig.ring .gf2_192).add q₀ q₀ = C.zero := GF2_192.ringModel.add_left_neg q₀
    rw [hVal', hQQ, C.zero_mul]
  exact ⟨hRevWf, hQNe, ⟨v, vd, revAssign, hEv, hDual, hTanNe, hRev, hAdj, hDotNe⟩,
    ⟨v', vd', revAssign', hEv', hDual', hRev', hCancel⟩⟩

/-- Characteristic-2 `GF2_64` witness on `mulDupOutNet` (`x * y` exported twice `[2, 2]`):
distinct cotangents `q₀ ≠ q₁` yield a nonzero dual derivative and nonzero paired VJP, and
the compiled reverse net is graded (`wfGraded = true`). -/
theorem mulDupOutNet_gf2_64_nonzero :
    let net := mulDupOutNet (Sig := stdAlgSig) .gf2_64
    let C := stdAlgSig.ring .gf2_64
    let x : stdAlgSig.Carrier .gf2_64 := (⟨3#64⟩ : GF2_64)
    let y : stdAlgSig.Carrier .gf2_64 := (GF2_64.one : GF2_64)
    let dx : stdAlgSig.Carrier .gf2_64 := (GF2_64.one : GF2_64)
    let dy : stdAlgSig.Carrier .gf2_64 := (GF2_64.zero : GF2_64)
    let d : RegimeAssign stdAlgSig .gf2_64 := fun i => if i = 0 then dx else if i = 1 then dy else C.zero
    let q₀ : stdAlgSig.Carrier .gf2_64 := (GF2_64.one : GF2_64)
    let q₁ : stdAlgSig.Carrier .gf2_64 := (⟨2#64⟩ : GF2_64)
    wfGraded (toHg (toOptic #[] net).rev) = true ∧
    q₀ ≠ q₁ ∧
    ∃ v vd revAssign,
      evalRegime (Sig := stdAlgSig) .gf2_64 net [x, y] = some v ∧
      evalDualGates (Sig := stdAlgSig) .gf2_64 net [x, y] [dx, dy] = some vd ∧
      (vd 2).2 ≠ C.zero ∧
      evalRegime (Sig := stdAlgSig) .gf2_64 (toOptic #[] net).rev
        (((toOptic #[] net).residuals.map v) ++ [q₀, q₁]) = some revAssign ∧
      dotPortValues (Sig := stdAlgSig) .gf2_64 net.outputs [q₀, q₁] (fun w => (vd w).2) =
        dotPorts (Sig := stdAlgSig) .gf2_64 net.inputs revAssign d ∧
      dotPorts (Sig := stdAlgSig) .gf2_64 net.inputs revAssign d ≠ C.zero := by
  intro net C x y dx dy d q₀ q₁
  have hRevWf : wfGraded (toHg (toOptic #[] net).rev) = true := by
    rw [wfGraded, ofHg_toHg]; decide +kernel
  have hQNe : q₀ ≠ q₁ := by
    intro h; exact absurd (congrArg GF2_64.val h) (by decide)
  obtain ⟨_, _, v, vd, revAssign, hEv, hDual, hVd2, hRev, hAdj, hVal⟩ :=
    mulDupOutNet_vjp_ports (Sig := stdAlgSig) .gf2_64 x y dx dy q₀ q₁
  have hTanEq : C.add (C.mul dx y) (C.mul x dy) = C.one := by
    change C.add (C.mul C.one C.one) (C.mul x C.zero) = C.one
    rw [C.one_mul, C.mul_zero, C.add_zero]
  have hTanNe : (vd 2).2 ≠ C.zero := by
    rw [hVd2]; dsimp only; rw [hTanEq]
    intro h; exact absurd (congrArg GF2_64.val h) (by decide)
  have hDotNe : dotPorts (Sig := stdAlgSig) .gf2_64 net.inputs revAssign d ≠ C.zero := by
    rw [hVal, hTanEq, C.mul_one]
    intro h; exact absurd (congrArg GF2_64.val h) (by decide)
  exact ⟨hRevWf, hQNe, v, vd, revAssign, hEv, hDual, hTanNe, hRev, hAdj, hDotNe⟩

end Aurora.Core.OpenHypergraph
end
