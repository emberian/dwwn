module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/

public import Aurora.Core.OpenHypergraph.Adapt

/-! # Convex matches of graded open hypergraphs

The two layers follow strict/hypergraph/arrow.rs. A work item is an edge
at a source layer. As soon as any source is reached, every target becomes
reachable in the destination layer and that item can be retired forever.
The proof below shows this computes the *least* closed set, even on cyclic
hosts. There is no path-length assumption on the graph.
-/

set_option backward.match.sparseCases false

public section
namespace Aurora.Core.OpenHypergraph

@[expose] section
deriving instance DecidableEq for HOp
deriving instance DecidableEq for HEdge
end

end Aurora.Core.OpenHypergraph

namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph

variable {Sig : AlgSig}

/-- Pointwise preservation of wire declarations, edge labels and both
ordered incidence rows. Ill-bounded source incidences cannot use the
fallback index of the renaming. Range checks on both maps are implicit
in the comparison with a list of successful lookups. -/
@[expose] def validateHypergraphMorphism (lhs host : HNet Sig) (w x : List Nat) : Bool :=
  let ws := w.toArray
  let ds := host.wires.toArray
  let es := host.edges.toArray
  decide (w.map (fun i => ds[i]?) = lhs.wires.map some) &&
  lhs.edges.all (fun e => (e.srcs ++ e.tgts).all (· < ws.size)) &&
  decide (x.map (fun i => es[i]?) =
    lhs.edges.map (fun e => some (rewire (fun i => ws.getD i 0) e)))

theorem validateHypergraphMorphism_iff (lhs host : HNet Sig) (w x : List Nat) :
    validateHypergraphMorphism lhs host w x = true ↔
      w.map (fun i => host.wires[i]?) = lhs.wires.map some ∧
      (∀ e ∈ lhs.edges, ∀ i ∈ e.srcs ++ e.tgts, i < w.length) ∧
      x.map (fun i => host.edges[i]?) = lhs.edges.map
        (fun e => some (rewire (fun i => w.toArray.getD i 0) e)) := by
  simp only [validateHypergraphMorphism, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.getElem?_toArray, List.size_toArray, and_assoc]

theorem validateHypergraphMorphism_lengths {lhs host : HNet Sig} {w x : List Nat}
    (h : validateHypergraphMorphism lhs host w x = true) :
    w.length = lhs.wires.length ∧ x.length = lhs.edges.length := by
  obtain ⟨hw, _, hx⟩ := (validateHypergraphMorphism_iff ..).mp h
  exact ⟨by simpa only [List.length_map] using congrArg List.length hw,
    by simpa only [List.length_map] using congrArg List.length hx⟩

namespace Convex

/-- Layer one records a path which has used at least one outside edge. -/
abbrev Vertex := Nat × Bool
abbrev Job (Sig : AlgSig) := (HEdge Sig × Nat) × Bool

@[expose] def jobs (host : HNet Sig) : List (Job Sig) :=
  host.edges.zipIdx.flatMap fun p => [(p, false), (p, true)]

@[expose] def enabled (seen : List Vertex) (j : Job Sig) : Bool :=
  j.1.1.srcs.any fun i => seen.contains (i, j.2)

@[expose] def successors (x : List Nat) (j : Job Sig) : List Vertex :=
  j.1.1.tgts.map fun i => (i, j.2 || decide (j.1.2 ∉ x))

/-- One round resumes all newly enabled incidences and drops them from the
remaining work list. Each nonterminal round uses at least one job. -/
@[expose] def visit (x : List Nat) : Nat → List (Job Sig) → List Vertex → List Vertex
  | 0, _, seen => seen
  | n+1, pending, seen =>
    let fired := pending.filter (enabled seen)
    if fired.isEmpty then seen
    else visit x n (pending.filter fun j => !(enabled seen j))
      (fired.flatMap (successors x) ++ seen)

/-- The search contains the seed, satisfies every transition, and is
included in every invariant containing the seed. -/
private theorem visit_spec (x : List Nat) (fuel : Nat) (pending : List (Job Sig))
    (seen : List Vertex) (enough : pending.length ≤ fuel) :
    let out := visit x fuel pending seen
    (∀ v ∈ seen, v ∈ out) ∧
    (∀ j ∈ pending, enabled out j = true → ∀ v ∈ successors x j, v ∈ out) ∧
    (∀ P : Vertex → Prop, (∀ v ∈ seen, P v) →
      (∀ j ∈ pending, ∀ i ∈ j.1.1.srcs, P (i, j.2) → ∀ v ∈ successors x j, P v) →
      ∀ v ∈ out, P v) := by
  induction fuel generalizing pending seen with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    subst pending
    exact ⟨fun _ h => h, by simp, fun _ start _ => start⟩
  | succ n ih =>
    simp only [visit]
    split
    · next done =>
      refine ⟨fun _ h => h, ?_, fun _ start _ => start⟩
      intro j hj he
      have mem := List.mem_filter.mpr ⟨hj, he⟩
      rw [List.isEmpty_iff.mp done] at mem
      contradiction
    · next progress =>
      let rest := pending.filter fun j => !(enabled seen j)
      let nextSeen := (pending.filter (enabled seen)).flatMap (successors x) ++ seen
      have lt : rest.length < pending.length := by
        obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (pending.filter (enabled seen))
          (fun h => progress (List.isEmpty_iff.mpr h))
        obtain ⟨hp,he⟩ := List.mem_filter.mp hj
        exact List.length_filter_lt_length_iff_exists.mpr ⟨j,hp,by simp [he]⟩
      obtain ⟨keep,closed,least⟩ := ih rest nextSeen
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt enough))
      refine ⟨fun _ h => keep _ (List.mem_append_right _ h), ?_, ?_⟩
      · intro j hj active v hv
        cases he : enabled seen j with
        | false => exact closed j (List.mem_filter.mpr ⟨hj, by simp [he]⟩) active v hv
        | true =>
          exact keep v (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨j, List.mem_filter.mpr ⟨hj,he⟩, hv⟩))
      · intro P start step
        apply least P
        · intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp hv
            obtain ⟨hp,he⟩ := List.mem_filter.mp hj
            obtain ⟨i,hi,hs⟩ := List.any_eq_true.mp he
            exact step j hp i hi (start _ (List.contains_iff_mem.mp hs)) v ht
          · exact start v hv
        · exact fun j hj => step j (List.mem_filter.mp hj).1

@[expose] def reached (host : HNet Sig) (w x : List Nat) : List Vertex :=
  let todo := jobs host
  visit x todo.length todo (w.map fun i => (i, false))

/-- Directed paths in the host, independent of the search procedure.
The tag is the disjunction of the complement tests along the path. -/
inductive Path (host : HNet Sig) (w x : List Nat) : Vertex → Prop where
  | seed {i} : i ∈ w → Path host w x (i, false)
  | step {i k t b} {e : HEdge Sig} :
      Path host w x (i, b) → host.edges[k]? = some e →
      i ∈ e.srcs → t ∈ e.tgts → Path host w x (t, b || decide (k ∉ x))

private theorem job_iff (host : HNet Sig) (e : HEdge Sig) (k : Nat) (b : Bool) :
    ((e, k), b) ∈ jobs host ↔ host.edges[k]? = some e := by
  cases b <;> simp [jobs, List.mk_mem_zipIdx_iff_getElem?]

theorem reached_iff (host : HNet Sig) (w x : List Nat) (v : Vertex) :
    v ∈ reached host w x ↔ Path host w x v := by
  obtain ⟨keep,closed,least⟩ := visit_spec x _ (jobs host)
    (w.map fun i => (i, false)) (Nat.le_refl _)
  constructor
  · intro hv
    refine least (Path host w x) ?_ ?_ v hv
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      exact .seed hi
    · rintro ⟨⟨e,k⟩,b⟩ hj i hi hp u hu
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      exact .step hp ((job_iff host e k b).mp hj) hi ht
  · intro h
    induction h with
    | seed h => exact keep _ (List.mem_map.mpr ⟨_,h,rfl⟩)
    | @step i k t b e _ he hi ht ih =>
      refine closed ((e,k),b) ((job_iff host e k b).mpr he) ?_ _ ?_
      · exact List.any_eq_true.mpr ⟨i,hi,List.contains_iff_mem.mpr ih⟩
      · exact List.mem_map.mpr ⟨t,ht,rfl⟩

end Convex

/-- The match must be injective on both sorts, and no selected wire may be
reached again after crossing an edge outside the image. -/
@[expose] def isConvexSubgraphMorphism (lhs host : HNet Sig) (w x : List Nat) : Bool :=
  validateHypergraphMorphism lhs host w x && decide w.Nodup && decide x.Nodup &&
  (let seen := Convex.reached host w x
   w.all fun i => !(seen.contains (i, true)))

theorem isConvexSubgraphMorphism_iff (lhs host : HNet Sig) (w x : List Nat) :
    isConvexSubgraphMorphism lhs host w x = true ↔
    validateHypergraphMorphism lhs host w x = true ∧ w.Nodup ∧ x.Nodup ∧
      ∀ i ∈ w, ¬ Convex.Path host w x (i, true) := by
  simp [isConvexSubgraphMorphism, and_assoc, ← Convex.reached_iff]

namespace Convex

/-- Two parallel negations selected at opposite ends of a longer chain. -/
@[expose] def parallelNeg (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 4 ⟨.alg r, .lin, .pub⟩,
    [⟨.neg r,[0],[1]⟩, ⟨.neg r,[2],[3]⟩], [0,2], [], [1,3]⟩

@[expose] def negChain (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 5 ⟨.alg r, .lin, .pub⟩,
    [⟨.neg r,[0],[1]⟩, ⟨.neg r,[1],[4]⟩,
     ⟨.neg r,[4],[2]⟩, ⟨.neg r,[2],[3]⟩], [0], [], [3]⟩

/-- Exchanging the two output legs would close the cycle 1 → 4 → 2 → 1.
Both original schedules are acyclic, both maps injective, and the two
omitted edges must be followed consecutively to observe re-entry. -/
theorem rejects_cycle :
    orderedFrom (parallelNeg (Sig := stdAlgSig) .intRing).edges (parallelNeg (Sig := stdAlgSig) .intRing).inputs = true ∧
    orderedFrom (negChain (Sig := stdAlgSig) .intRing).edges (negChain (Sig := stdAlgSig) .intRing).inputs = true ∧
    validateHypergraphMorphism (parallelNeg (Sig := stdAlgSig) .intRing) (negChain (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,3] = true ∧
    isConvexSubgraphMorphism (parallelNeg (Sig := stdAlgSig) .intRing) (negChain (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,3] = false ∧
    isConvexSubgraphMorphism (parallelNeg (Sig := stdAlgSig) .intRing) (parallelNeg (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,1] = true := by
    have chain : validateHypergraphMorphism (parallelNeg (Sig := stdAlgSig) .intRing) (negChain (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,3] = true := by
      rw [validateHypergraphMorphism_iff]
      exact ⟨rfl, by simp [parallelNeg], rfl⟩
    have identityMap :
        validateHypergraphMorphism (parallelNeg (Sig := stdAlgSig) .intRing) (parallelNeg (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,1] = true := by
      rw [validateHypergraphMorphism_iff]
      exact ⟨rfl, by simp [parallelNeg], rfl⟩
    refine ⟨rfl,rfl,chain,?_,?_⟩
    · rw [isConvexSubgraphMorphism, chain]
      rfl
    · rw [isConvexSubgraphMorphism, identityMap]
      rfl

theorem outside_path : Path (negChain (Sig := stdAlgSig) .intRing) [0,1,2,3] [0,3] (2, true) :=
  (reached_iff ..).mp (by decide)

end Convex
end Aurora.Rewrite
end
