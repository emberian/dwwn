module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/

public import Aurora.Core.OpenHypergraph.Adapt
public import Std.Data.HashMap
public import Std.Data.HashSet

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

/-! ## Stable incidence rows

Grouping by an inexpensive discriminator is shared with structural search.
Each row keeps the input order and all occurrences. `alter` gives the push
exclusive access to a row when the index is built linearly. -/

namespace Incidence
variable {K A B : Type} [BEq K] [Hashable K]

abbrev Rows (K B : Type) [BEq K] [Hashable K] := Std.HashMap K (Array B)

@[expose] def row (m : Rows K B) (k : K) : Array B := m[k]?.getD #[]

@[expose] def group (key : A → K) (val : A → B) (xs : List A) : Rows K B :=
  xs.foldl (fun m a => m.alter (key a) fun r => some ((r.getD #[]).push (val a))) ∅

theorem row_group [LawfulBEq K] (key : A → K) (val : A → B) (xs : List A) (k : K) :
    (row (group key val xs) k).toList = (xs.filter fun a => key a == k).map val := by
  suffices aux : ∀ m : Rows K B,
      (row (xs.foldl (fun m a =>
        m.alter (key a) fun r => some ((r.getD #[]).push (val a))) m) k).toList =
        (row m k).toList ++ (xs.filter fun a => key a == k).map val by
    simpa [group, row] using aux ∅
  intro m
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : key a = k <;> simp [row, Std.HashMap.getElem?_alter, h]

end Incidence

namespace Convex

/-! ## Indexed two-layer reachability

A wire row holds the jobs reading that wire. A job row holds its targets.
Thus a many-input, many-output edge needs one entry per port, even if all
inputs are reachable. Sparse keys also cover undeclared wires on a path.
An entire row moves from the index to the stack on its first discovery.
The sum of the number of unconsumed rows and the stack length decreases
each round, including on cycles. -/

open Incidence

/-- The first bit distinguishes a job from a wire. The last bit is the layer. -/
abbrev Point := Bool × Vertex

structure Frontier where
  todo : Rows Point Point
  stack : List (Array Point)
  seen : Std.HashSet Point

@[expose] def discover (s : Frontier) (u : Point) : Frontier :=
  let stack := s.todo[u]?.toList ++ s.stack
  ⟨s.todo.erase u, stack, s.seen.insert u⟩

@[expose] def drain : Nat → Frontier → Std.HashSet Point
  | 0, s => s.seen
  | n+1, s =>
    match s.stack with
    | [] => s.seen
    | r :: rs => drain n (r.foldl discover { s with stack := rs })

private def retired (s : Frontier) : Prop := ∀ u ∈ s.seen, s.todo[u]? = none

private def work (s : Frontier) : Nat := s.todo.size + s.stack.length

/-- Obligations for a closed superset of the answer. -/
private def invariant (s : Frontier) (P : Point → Prop) : Prop :=
  (∀ u ∈ s.seen, P u) ∧
  (∀ r ∈ s.stack, ∀ u ∈ r, P u) ∧
  (∀ u, P u → ∀ r, s.todo[u]? = some r → ∀ v ∈ r, P v)

private theorem discover_retired {s : Frontier} (h : retired s) (u : Point) :
    retired (discover s u) := by
  intro v hv
  simp only [discover, Std.HashSet.mem_insert, beq_iff_eq] at hv
  simp only [discover, Std.HashMap.getElem?_erase, beq_iff_eq]
  split
  · rfl
  · next ne => exact h v (hv.resolve_left ne)

private theorem discover_work (s : Frontier) (u : Point) : work (discover s u) ≤ work s := by
  cases h : s.todo[u]? with
  | none => simpa [work, discover, h] using
      Nat.add_le_add_right (Std.HashMap.size_erase_le (m := s.todo) (k := u)) s.stack.length
  | some r =>
    have mem : u ∈ s.todo := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
    have pos : s.todo.size ≠ 0 := by
      intro hz
      have empty : s.todo.isEmpty = true := by simp [Std.HashMap.isEmpty_eq_size_eq_zero, hz]
      have miss : s.todo[u]? = none := Std.HashMap.getElem?_of_isEmpty empty
      rw [h] at miss
      contradiction
    simp [work, discover, Std.HashMap.size_erase, mem]
    omega

private theorem discover_invariant (s : Frontier) (u : Point) (P : Point → Prop) :
    invariant (discover s u) P ↔ P u ∧ invariant s P := by
  simp only [invariant, discover, Std.HashSet.mem_insert, beq_iff_eq,
    List.mem_append, Option.mem_toList, Std.HashMap.getElem?_erase]
  constructor
  · rintro ⟨done, pending, step⟩
    refine ⟨done u (.inl rfl), fun v hv => done v (.inr hv),
      fun r hr => pending r (.inr hr), ?_⟩
    intro v hv r hr
    by_cases e : u = v
    · subst v
      exact pending r (.inl hr)
    · exact step v hv r (by simp [e, hr])
  · rintro ⟨hu, done, pending, step⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro v (rfl | hv)
      · exact hu
      · exact done v hv
    · rintro r (hr | hr)
      · exact step u hu r hr
      · exact pending r hr
    · intro v hv r hr
      split at hr
      · contradiction
      · exact step v hv r hr

private theorem expand_spec (r : List Point) (s : Frontier) (h : retired s) :
    retired (r.foldl discover s) ∧ work (r.foldl discover s) ≤ work s ∧
    ∀ P, invariant (r.foldl discover s) P ↔ (∀ v ∈ r, P v) ∧ invariant s P := by
  induction r generalizing s with
  | nil => exact ⟨h, Nat.le_refl _, fun _ => by simp⟩
  | cons u r ih =>
    obtain ⟨good, bound, eq⟩ := ih _ (discover_retired h u)
    refine ⟨good, Nat.le_trans bound (discover_work s u), fun P => ?_⟩
    rw [List.foldl_cons, eq, discover_invariant]
    simp only [List.forall_mem_cons, and_assoc, and_left_comm]

private theorem drain_spec (fuel : Nat) (s : Frontier) (h : retired s) (bound : work s ≤ fuel) :
    invariant s (fun u => u ∈ drain fuel s) ∧
    ∀ P, invariant s P → ∀ u ∈ drain fuel s, P u := by
  have finish (a : Frontier) (good : retired a) (empty : a.stack = []) :
      invariant a (fun u => u ∈ a.seen) ∧ ∀ P, invariant a P → ∀ u ∈ a.seen, P u := by
    refine ⟨⟨fun _ hu => hu, by simp [empty], ?_⟩, fun _ hi => hi.1⟩
    intro u hu r hr
    rw [good u hu] at hr
    contradiction
  induction fuel generalizing s with
  | zero =>
    have empty : s.stack = [] := List.eq_nil_of_length_eq_zero (by unfold work at bound; omega)
    rw [drain]
    exact finish s h empty
  | succ n ih =>
    rw [drain]
    cases eq : s.stack with
    | nil => exact finish s h eq
    | cons r rs =>
      let a := { s with stack := rs }
      obtain ⟨good, small, same⟩ := expand_spec r.toList a h
      rw [Array.foldl_toList] at good small same
      have enough : work (r.foldl discover a) ≤ n := by
        apply Nat.le_trans small
        simp only [work, eq, List.length_cons] at bound
        exact Nat.le_of_succ_le_succ bound
      have equiv (P : Point → Prop) : invariant (r.foldl discover a) P ↔ invariant s P := by
        rw [same]
        simp only [invariant, eq, a, List.forall_mem_cons, Array.mem_toList_iff,
          and_assoc, and_left_comm]
      obtain ⟨closed, least⟩ := ih _ good enough
      exact ⟨(equiv _).mp closed, fun P hp => least P ((equiv P).mpr hp)⟩

@[expose] def arcs (host : HNet Sig) (x : List Nat) : List (Point × Point) :=
  let inside := Std.HashSet.ofList x
  (jobs host).flatMap fun j =>
    let task := (true, j.1.2, j.2)
    (j.1.1.srcs.map fun i => ((false, i, j.2), task)) ++
    (j.1.1.tgts.map fun t => (task, (false, t, j.2 || !inside.contains j.1.2)))

@[expose] def start (host : HNet Sig) (w x : List Nat) : Frontier :=
  ⟨group Prod.fst Prod.snd (arcs host x), [(w.map fun i => (false, i, false)).toArray], ∅⟩

@[expose] def reachable (host : HNet Sig) (w x : List Nat) : Std.HashSet Point :=
  let s := start host w x
  drain (s.todo.size + 1) s

private theorem start_invariant (host : HNet Sig) (w x : List Nat) (P : Point → Prop) :
    invariant (start host w x) P ↔ (∀ i ∈ w, P (false, i, false)) ∧
      (∀ u v, (u, v) ∈ arcs host x → P u → P v) := by
  let m := group Prod.fst Prod.snd (arcs host x)
  have arc (u v : Point) : v ∈ row m u ↔ (u, v) ∈ arcs host x := by
    rw [← Array.mem_toList_iff, row_group]
    simp [List.mem_map, List.mem_filter, Prod.exists]
  have closed : (∀ u, P u → ∀ r, m[u]? = some r → ∀ v ∈ r, P v) ↔
      ∀ u v, (u, v) ∈ arcs host x → P u → P v := by
    constructor
    · intro h u v edge hu
      have hv := (arc u v).mpr edge
      unfold row at hv
      cases q : m[u]? with
      | none => simp [q] at hv
      | some r => exact h u hu r q v (by simpa [q] using hv)
    · intro h u hu r q v hv
      exact h u v ((arc u v).mp (by simpa [row, q] using hv)) hu
  rw [← closed]
  simp [invariant, start, m]

private theorem arcs_iff (host : HNet Sig) (x : List Nat) (u v : Point) :
    (u, v) ∈ arcs host x ↔
      ∃ (e : HEdge Sig) (k : Nat) (b : Bool), host.edges[k]? = some e ∧
        ((∃ i ∈ e.srcs, (false, i, b) = u ∧ (true, k, b) = v) ∨
         (∃ t ∈ e.tgts, (true, k, b) = u ∧ (false, t, b || decide (k ∉ x)) = v)) := by
  have outside (k : Nat) : (!(Std.HashSet.ofList x).contains k) = decide (k ∉ x) := by
    apply Bool.eq_iff_iff.mpr
    simp [← Bool.not_eq_true]
  simp only [arcs, List.mem_flatMap, List.mem_append, List.mem_map, Prod.mk.injEq,
    Prod.exists, job_iff, outside]

theorem reachable_iff (host : HNet Sig) (w x : List Nat) (v : Vertex) :
    (false, v) ∈ reachable host w x ↔ Path host w x v := by
  obtain ⟨closed, least⟩ := drain_spec ((start host w x).todo.size + 1) (start host w x)
    (by simp [retired, start]) (Nat.le_refl _)
  obtain ⟨seed, step⟩ := (start_invariant ..).mp closed
  constructor
  · intro h
    let P : Point → Prop
      | (false, p) => Path host w x p
      | (true, k, b) => ∃ e, host.edges[k]? = some e ∧ ∃ i ∈ e.srcs, Path host w x (i, b)
    change P (false, v)
    refine least P ?_ (false, v) h
    rw [start_invariant]
    refine ⟨fun _ hi => Path.seed hi, ?_⟩
    intro a b ab ha
    obtain ⟨e,k,l,edge,link⟩ := (arcs_iff ..).mp ab
    rcases link with ⟨i,hi,rfl,rfl⟩ | ⟨t,ht,rfl,rfl⟩
    · exact ⟨e, edge, i, hi, ha⟩
    · obtain ⟨d,hd,i,hi,prev⟩ := ha
      cases hd.symm.trans edge
      exact Path.step prev hd hi ht
  · intro h
    induction h with
    | seed hi => exact seed _ hi
    | @step i k t b e _ he hi ht ih =>
      have job := step (false, i, b) (true, k, b)
        ((arcs_iff ..).mpr ⟨e,k,b,he,.inl ⟨i,hi,rfl,rfl⟩⟩) ih
      exact step _ _ ((arcs_iff ..).mpr ⟨e,k,b,he,.inr ⟨t,ht,rfl,rfl⟩⟩) job

/-- Detect repeated images while building the set, stopping at the first duplicate. -/
@[expose] def distinct (seen : Std.HashSet Nat) : List Nat → Bool
  | [] => true
  | i :: is =>
    let found := seen.containsThenInsert i
    !found.1 && distinct found.2 is

private theorem distinct_iff (seen : Std.HashSet Nat) (xs : List Nat) :
    distinct seen xs = true ↔ xs.Nodup ∧ ∀ i ∈ xs, i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [distinct]
  | cons i is ih =>
    simp only [distinct, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ih,
      List.nodup_cons, List.forall_mem_cons, Std.HashSet.mem_insert, beq_iff_eq, not_or]
    constructor
    · rintro ⟨fresh, nd, rest⟩
      exact ⟨⟨fun hi => (rest i hi).1 rfl, nd⟩, fresh, fun j hj => (rest j hj).2⟩
    · rintro ⟨⟨new, nd⟩, fresh, rest⟩
      exact ⟨fresh, nd, fun j hj => ⟨fun e => new (e.symm ▸ hj), rest j hj⟩⟩

end Convex

@[expose] def isConvexSubgraphMorphismFast (lhs host : HNet Sig) (w x : List Nat) : Bool :=
  validateHypergraphMorphism lhs host w x && Convex.distinct ∅ w && Convex.distinct ∅ x &&
  (let seen := Convex.reachable host w x
   w.all fun i => !(seen.contains (false, i, true)))

@[csimp] theorem isConvexSubgraphMorphism_csimp :
    @isConvexSubgraphMorphism = @isConvexSubgraphMorphismFast := by
  funext Sig lhs host w x
  rw [Bool.eq_iff_iff, isConvexSubgraphMorphism_iff]
  simp [isConvexSubgraphMorphismFast, Convex.distinct_iff, and_assoc, ← Bool.not_eq_true,
    Std.HashSet.contains_iff_mem, Convex.reachable_iff]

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
