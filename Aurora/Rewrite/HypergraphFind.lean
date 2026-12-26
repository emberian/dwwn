module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/

public import Aurora.Rewrite.HypergraphDpo
public import Std.Data.TreeMap

/-! # Finding the matches of a rule

A match is a pair of index maps, one for wires and one for edges, and the
edge map determines the wire map on every wire that lies on an edge. The
search therefore assigns left-hand edges one at a time. The first edge may
go to any host edge with the same operation. Every later edge that shares a
wire with an earlier one is looked up in the incidence list of the host wire
already chosen for it, as in Remark 36 of Bonchi, Gadducci, Kissinger,
Sobociński and Zanasi, "String diagram rewrite theory II". For a connected
left-hand side this visits each host edge once as an anchor and then follows
incidence.

The enumeration returns structural candidates. `applySmcRewrite` remains
the only judge of a match: convexity, the boundary condition, the frame
conditions and the grades of the result are tested there.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
variable {Sig : AlgSig}

namespace Find

/-- A partial index map, newest binding first. -/
abbrev Assign := List (Nat × Nat)

@[expose] def bind (σ : Assign) (a b : Nat) : Option Assign :=
  match List.lookup a σ with
  | some b' => if b' = b then some σ else none
  | none => some ((a,b) :: σ)

@[expose] def bindAll : Assign → List Nat → List Nat → Option Assign
  | σ, [], [] => some σ
  | σ, a :: as, b :: bs => (bind σ a b).bind fun τ => bindAll τ as bs
  | _, _, _ => none

/-- Equal operations and consistent images at every port, in port order. -/
@[expose] def unify (σ : Assign) (e h : HEdge Sig) : Option Assign :=
  if e.op = h.op then (bindAll σ e.srcs h.srcs).bind fun τ => bindAll τ e.tgts h.tgts
  else none

@[expose] def note (k : Nat) (a : Array (List Nat)) (w : Nat) : Array (List Nat) :=
  a.modify w fun ks => if ks.head? = some k then ks else k :: ks

/-- For each declared wire, the host edges that mention it. -/
@[expose] def incidence (host : HNet Sig) : Array (List Nat) :=
  host.edges.zipIdx.foldl (fun a p => (p.1.srcs ++ p.1.tgts).foldl (note p.2) a)
    (Array.replicate host.wires.length [])

/-- The host wire already chosen for some port of the edge. -/
@[expose] def anchor (σ : Assign) (ws : List Nat) : Option Nat :=
  ws.findSome? fun a => List.lookup a σ

/-- Host edges worth trying. An undeclared host wire has no incidence row
and falls back to the whole schedule. -/
@[expose] def candidates (inc : Array (List Nat)) (count : Nat) (σ : Assign)
    (e : HEdge Sig) : List Nat :=
  match anchor σ (e.srcs ++ e.tgts) with
  | some b => (inc[b]?).getD (List.range count)
  | none => List.range count

@[expose] def extend (lhs host : Array (HEdge Sig)) (inc : Array (List Nat)) :
    List Nat → Assign → Assign → List (Assign × Assign)
  | [], σ, χ => [(σ,χ)]
  | i :: order, σ, χ =>
    match lhs[i]? with
    | none => extend lhs host inc order σ χ
    | some e =>
      (candidates inc host.size σ e).flatMap fun k =>
        match host[k]? with
        | none => []
        | some h =>
          match unify σ e h with
          | none => []
          | some τ => extend lhs host inc order τ ((i,k) :: χ)

@[expose] def wiresAt (es : Array (HEdge Sig)) (i : Nat) : List Nat :=
  match es[i]? with
  | some e => e.srcs ++ e.tgts
  | none => []

/-- Prefer an unvisited edge on a wire that is already assigned. -/
@[expose] def greedyOrder (lhs : HNet Sig) : List Nat :=
  let es := lhs.edges.toArray
  let all := List.range es.size
  let pick := fun (st : List Nat × List Nat) (_ : Nat) =>
    let rest := all.filter fun i => !st.1.contains i
    match (rest.find? fun i => (wiresAt es i).any st.2.contains) <|> rest.head? with
    | some i => (i :: st.1, wiresAt es i ++ st.2)
    | none => st
  (all.foldl pick ([],[])).1.reverse

@[expose] def searchOrder (lhs : HNet Sig) : List Nat :=
  let g := greedyOrder lhs
  g ++ (List.range lhs.edges.length).filter fun i => !g.contains i

/- Pattern planning also used to filter every edge against the whole
visited prefix at every step. Cache the port rows once, then search in
the original order with indexed membership on both sorts. -/
private structure PlanState where
  order : List Nat
  picked : Std.HashSet Nat
  touched : Std.HashSet Nat

private def mark (xs : List Nat) (s : Std.HashSet Nat) :=
  xs.foldr (fun x t => t.insert x) s

private theorem mark_contains (xs : List Nat) (i : Nat) :
    (mark xs ∅).contains i = xs.contains i := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    rw [show mark (x :: xs) ∅ = (mark xs ∅).insert x from rfl,
      Std.HashSet.contains_insert, ih, List.contains_cons]
    simp only [BEq.comm (a := x) (b := i)]

private def planState (st : List Nat × List Nat) : PlanState :=
  ⟨st.1, mark st.1 ∅, mark st.2 ∅⟩

private def choose (ids : Array Nat) (ports : Nat → List Nat) (s : PlanState) (_ : Nat) :
    PlanState :=
  let free := fun i => !s.picked.contains i
  match (ids.find? fun i => free i && (ports i).any s.touched.contains) <|> ids.find? free with
  | some i => ⟨i :: s.order, s.picked.insert i, mark (ports i) s.touched⟩
  | none => s

def searchOrderFast (lhs : HNet Sig) : List Nat :=
  let es := lhs.edges.toArray
  let ports := es.map fun e => e.srcs ++ e.tgts
  let ids := List.range es.size
  let s := ids.foldl (choose ids.toArray (fun i => ports[i]?.getD [])) ⟨[], ∅, ∅⟩
  s.order.reverse ++ ids.filter fun i => !s.picked.contains i

@[csimp] theorem searchOrder_csimp : @searchOrder = @searchOrderFast := by
  funext Sig lhs
  let es := lhs.edges.toArray
  let ids := List.range es.size
  let pick := fun (st : List Nat × List Nat) (_ : Nat) =>
    let rest := ids.filter fun i => !st.1.contains i
    match (rest.find? fun i => (wiresAt es i).any st.2.contains) <|> rest.head? with
    | some i => (i :: st.1, wiresAt es i ++ st.2)
    | none => st
  have ports : (fun i => (es.map fun e => e.srcs ++ e.tgts)[i]?.getD []) = wiresAt es := by
    funext i
    simp only [wiresAt, Array.getElem?_map]
    cases es[i]? <;> rfl
  have step (st : List Nat × List Nat) (i : Nat) :
      planState (pick st i) = choose ids.toArray (wiresAt es) (planState st) i := by
    have eq : (mark st.2 ∅).contains = st.2.contains := funext (mark_contains st.2)
    have both (a b : Bool) : decide (a = true ∧ b = true) = (a && b) := by cases a <;> cases b <;> rfl
    simp only [planState, pick, choose, List.find?_filter, List.head?_filter,
      ← Array.find?_toList, mark_contains, eq, both]
    cases (ids.find? fun i => !st.1.contains i && (wiresAt es i).any st.2.contains) <|>
        ids.find? (fun i => !st.1.contains i) <;> simp only [mark, List.foldr_cons, List.foldr_append]
  have run := List.foldl_hom (l := ids) (init := ([], [])) planState (g₁ := pick)
    (g₂ := choose ids.toArray (wiresAt es)) (fun st i => (step st i).symm)
  simp only [searchOrderFast]
  rw [ports]
  change _ = (ids.foldl _ (planState ([],[]))).order.reverse ++
    ids.filter (fun i => !(ids.foldl _ (planState ([],[]))).picked.contains i)
  rw [run]
  simp only [searchOrder, greedyOrder, planState, mark_contains, List.contains_reverse,
    ids, es, pick, List.size_toArray]

@[expose] def table (σ : Assign) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | i, n+1 =>
    match List.lookup i σ, table σ (i+1) n with
    | some b, some bs => some (b :: bs)
    | _, _ => none

@[expose] def assemble (lhs : HNet Sig) (p : Assign × Assign) : Option SmcRewriteMatch :=
  match table p.1 0 lhs.wires.length, table p.2 0 lhs.edges.length with
  | some w, some x => some ⟨w,x⟩
  | _, _ => none

/-- Every wire of the left-hand side lies on one of its edges. -/
@[expose] def covered (lhs : HNet Sig) : Bool :=
  (List.range lhs.wires.length).all fun a => lhs.edges.any fun e => (e.srcs ++ e.tgts).contains a

end Find

/-- Structural candidates in search order. -/
@[expose] def matchCandidates (host lhs : HNet Sig) : List SmcRewriteMatch :=
  (Find.extend lhs.edges.toArray host.edges.toArray (Find.incidence host)
    (Find.searchOrder lhs) [] []).filterMap (Find.assemble lhs)

@[expose] def findMatches (host : HNet Sig) (rule : SmcRewriteRule Sig) : List SmcRewriteMatch :=
  (matchCandidates host rule.lhs).filter fun m => (applySmcRewrite host rule m).isSome

@[expose] def findMatch? (host : HNet Sig) (rule : SmcRewriteRule Sig) : Option SmcRewriteMatch :=
  (matchCandidates host rule.lhs).find? fun m => (applySmcRewrite host rule m).isSome

namespace Find

open Incidence

/-! ## Stable operator buckets

A source component starts in schedule order, whereas an incident row is
in the reverse order accumulated by `note`. Keep both orders, including
the full-schedule fallback for a missing row. The constructor is a cheap
discriminator for arbitrary signatures. Unification still compares the
regime and all payloads exactly. -/

structure Buckets where
  schedule : Rows Nat Nat
  incident : Array (Rows Nat Nat)

@[expose] def opAt (es : Array (HEdge Sig)) (k : Nat) : Nat :=
  match es[k]? with
  | some e => e.op.ctorIdx
  | none => 0

@[expose] def buckets (es : Array (HEdge Sig)) (inc : Array (List Nat)) : Buckets :=
  let partition := group (opAt es) id
  ⟨partition (List.range es.size), inc.map partition⟩

/-- Branches retain their parent environment, so use persistent maps for
the assignments and exclusively built arrays for the shared host rows. -/
abbrev Bindings := Std.TreeMap Nat Nat

@[expose] def choices (idx : Buckets) (σ : Bindings) (e : HEdge Sig) : Array Nat :=
  let anchor := (e.srcs ++ e.tgts).findSome? (fun a => σ[a]?)
  let rows := (anchor.bind fun b => idx.incident[b]?).getD idx.schedule
  row rows e.op.ctorIdx

@[expose] def bindPorts : Bindings → List Nat → List Nat → Option Bindings
  | σ, [], [] => some σ
  | σ, a :: as, b :: bs =>
    match σ[a]? with
    | some c => if c = b then bindPorts σ as bs else none
    | none => bindPorts (σ.insert a b) as bs
  | _, _, _ => none

@[expose] def unifyPorts (σ : Bindings) (e h : HEdge Sig) : Option Bindings :=
  if e.op = h.op then (bindPorts σ e.srcs h.srcs).bind fun τ => bindPorts τ e.tgts h.tgts
  else none

@[expose] def readBindings (σ : Bindings) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | i, n+1 => do
    let b ← σ[i]?
    return b :: (← readBindings σ (i+1) n)

@[expose] def site (nw ne : Nat) (σ χ : Bindings) : Option SmcRewriteMatch := do
  let w ← readBindings σ 0 nw
  let x ← readBindings χ 0 ne
  return ⟨w,x⟩

/-- One traversal for both consumers. `visit` decides whether to collect
all results or to stop evaluating branches at the first success. -/
@[expose] def search {β : Type} (lhs host : Array (HEdge Sig)) (idx : Buckets)
    (nw : Nat) (visit : Array Nat → (Nat → β) → β) (finish : Option SmcRewriteMatch → β) :
    List Nat → Bindings → Bindings → β
  | [], σ, χ => finish (site nw lhs.size σ χ)
  | i :: order, σ, χ =>
    match lhs[i]? with
    | none => search lhs host idx nw visit finish order σ χ
    | some e =>
      visit (choices idx σ e) fun k =>
        match host[k]?.bind (unifyPorts σ e) with
        | none => finish none
        | some τ => search lhs host idx nw visit finish order τ (χ.insert i k)

@[expose] def run {β : Type} (host lhs : HNet Sig)
    (visit : Array Nat → (Nat → β) → β)
    (finish : Array (List Nat) → Option SmcRewriteMatch → β) : β :=
  let es := host.edges.toArray
  let inc := incidence host
  search lhs.edges.toArray es (buckets es inc) lhs.wires.length
    visit (finish inc) (searchOrder lhs) ∅ ∅

private def bindings : Assign → Bindings
  | [] => ∅
  | (a,b) :: σ => (bindings σ).insert a b

private theorem lookup_bindings (σ : Assign) (a : Nat) : (bindings σ)[a]? = List.lookup a σ := by
  induction σ with
  | nil => simp [bindings]
  | cons h σ ih =>
    obtain ⟨k,v⟩ := h
    by_cases e : a = k
    · simp [bindings, e]
    · have miss : (a == k) = false := by simp [e]
      simp [bindings, Std.TreeMap.getElem?_insert, List.lookup_cons, ih, miss, Ne.symm e]

private theorem choices_eq (es : Array (HEdge Sig)) (inc : Array (List Nat)) (σ : Assign)
    (e : HEdge Sig) :
    (choices (buckets es inc) (bindings σ) e).toList =
      (candidates inc es.size σ e).filter fun k => opAt es k == e.op.ctorIdx := by
  simp only [choices, lookup_bindings, candidates, anchor, buckets]
  cases (e.srcs ++ e.tgts).findSome? (fun a => List.lookup a σ) with
  | none => simp [row_group]
  | some b =>
    cases h : inc[b]? <;> simp [Array.getElem?_map, h, row_group]

private theorem bindPorts_eq (σ : Assign) (as bs : List Nat) :
    bindPorts (bindings σ) as bs = (bindAll σ as bs).map bindings := by
  induction as generalizing σ bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [bindPorts, lookup_bindings, bindAll, bind]
      cases h : List.lookup a σ with
      | none => exact ih ((a,b) :: σ) bs
      | some c =>
        by_cases e : c = b <;> simp [e, ih]

private theorem unifyPorts_eq (σ : Assign) (e h : HEdge Sig) :
    unifyPorts (bindings σ) e h = (unify σ e h).map bindings := by
  unfold unifyPorts unify
  split
  · rw [bindPorts_eq]
    cases bindAll σ e.srcs h.srcs with
    | none => rfl
    | some τ => exact bindPorts_eq τ _ _
  · rfl

private theorem readBindings_eq (σ : Assign) (i n : Nat) :
    readBindings (bindings σ) i n = table σ i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [readBindings, lookup_bindings, ih, table]
    cases List.lookup i σ <;> cases table σ (i+1) n <;> rfl

private theorem site_eq (lhs : HNet Sig) (σ χ : Assign) :
    site lhs.wires.length lhs.edges.toArray.size (bindings σ) (bindings χ) =
      assemble lhs (σ,χ) := by
  simp only [site, List.size_toArray, readBindings_eq, assemble]
  cases table σ 0 lhs.wires.length <;> cases table χ 0 lhs.edges.length <;> rfl

private theorem keep_successes {α : Type} (ks : List Nat) (f : Nat → List α) (p : Nat → Bool)
    (keep : ∀ k, p k = false → f k = []) :
    (ks.filter p).flatMap f = ks.flatMap f := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases e : p k with
    | true => simp [e, ih]
    | false => simp [e, keep k e, ih]

private theorem search_eq {β : Type} (lhs : HNet Sig) (es : Array (HEdge Sig))
    (inc : Array (List Nat)) (visit : Array Nat → (Nat → β) → β)
    (finish : Option SmcRewriteMatch → β) (collect : List SmcRewriteMatch → β)
    (stop : ∀ m, finish m = collect m.toList)
    (distrib : ∀ (ks : Array Nat) (f : Nat → List SmcRewriteMatch),
      visit ks (fun k => collect (f k)) = collect (ks.toList.flatMap f))
    (order : List Nat) (σ χ : Assign) :
    search lhs.edges.toArray es (buckets es inc) lhs.wires.length visit finish order
      (bindings σ) (bindings χ) =
      collect ((extend lhs.edges.toArray es inc order σ χ).filterMap (assemble lhs)) := by
  induction order generalizing σ χ with
  | nil =>
    rw [search, site_eq, stop, extend]
    cases h : assemble lhs (σ,χ) <;> simp [h]
  | cons i order ih =>
    rw [search, extend]
    cases h : lhs.edges.toArray[i]? with
    | none => exact ih σ χ
    | some e =>
      let f := fun k =>
        match es[k]? with
        | none => []
        | some b =>
          match unify σ e b with
          | none => []
          | some τ => extend lhs.edges.toArray es inc order τ ((i,k) :: χ)
      have keep : ∀ k, (opAt es k == e.op.ctorIdx) = false → f k = [] := by
        intro k hk
        unfold f
        cases q : es[k]? with
        | none => rfl
        | some b =>
          have ne : e.op ≠ b.op := by
            intro eq
            simp [opAt, q, eq] at hk
          simp [unify, ne]
      have same :
          (choices (buckets es inc) (bindings σ) e).toList.flatMap f =
            (candidates inc es.size σ e).flatMap f := by
        rw [choices_eq, keep_successes _ _ _ keep]
      simp only
      rw [← same, List.filterMap_flatMap, ← distrib]
      apply congrArg (visit _)
      funext k
      unfold f
      cases q : es[k]? with
      | none => exact stop none
      | some b =>
        simp only [Option.bind_some, unifyPorts_eq]
        cases u : unify σ e b with
        | none => exact stop none
        | some τ => exact ih τ ((i,k) :: χ)

theorem run_eq {β : Type} (host lhs : HNet Sig) (visit : Array Nat → (Nat → β) → β)
    (finish : Array (List Nat) → Option SmcRewriteMatch → β) (collect : List SmcRewriteMatch → β)
    (stop : ∀ m, finish (incidence host) m = collect m.toList)
    (distrib : ∀ (ks : Array Nat) (f : Nat → List SmcRewriteMatch),
      visit ks (fun k => collect (f k)) = collect (ks.toList.flatMap f)) :
    run host lhs visit finish = collect (matchCandidates host lhs) :=
  search_eq lhs _ _ visit (finish (incidence host)) collect stop distrib (searchOrder lhs) [] []

/-! ## Reject a private wire with any use outside the hole

A successful double pushout cannot keep such a use (`Dpo.complement`).
Inspect just the legs and the incidence rows of the candidate before paying
for grouping, grading, convexity and replay. -/

private def Accurate (host : HNet Sig) (a : Array (List Nat)) : Prop :=
  ∀ (w : Nat) (ks : List Nat), a[w]? = some ks → ∀ k ∈ ks,
    ∃ e : HEdge Sig, host.edges[k]? = some e ∧ w ∈ e.srcs ++ e.tgts

private theorem note_accurate {host : HNet Sig} {a : Array (List Nat)} {w k : Nat}
    {e : HEdge Sig} (good : Accurate host a) (he : host.edges[k]? = some e)
    (hw : w ∈ e.srcs ++ e.tgts) : Accurate host (note k a w) := by
  intro v ks hit j hj
  rw [note, Array.getElem?_modify] at hit
  split at hit
  · next eq =>
    subst v
    obtain ⟨old,hold,hks⟩ := Option.map_eq_some_iff.mp hit
    split at hks
    · exact good _ _ hold _ (hks.symm ▸ hj)
    · subst ks
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨e, he, hw⟩
      · exact good _ _ hold _ hj
  · exact good _ _ hit _ hj

private theorem incidence_accurate (host : HNet Sig) : Accurate host (incidence host) := by
  unfold incidence
  apply List.foldlRecOn (motive := Accurate host)
  · intro w ks hit
    rw [Array.getElem?_replicate] at hit
    split at hit
    · cases hit
      simp
    · contradiction
  · intro a ha p mem
    have he : host.edges[p.2]? = some p.1 := List.mk_mem_zipIdx_iff_getElem?.mp mem
    apply List.foldlRecOn (motive := Accurate host) _ _ ha
    exact fun _ good _ hw => note_accurate good he hw

structure Context where
  count : Nat
  legs : Std.HashSet Nat

@[expose] def context (host : HNet Sig) : Context :=
  ⟨host.wires.length, Std.HashSet.ofList (host.inputs ++ host.outputs ++ host.padInputs)⟩

@[expose] def fits (ctx : Context) (inc : Array (List Nat)) (lhs : HNet Sig)
    (m : SmcRewriteMatch) : Bool :=
  let ws := m.w.toArray
  let f := fun i => ws.getD i (ctx.count + (i - ws.size))
  let boundary := Std.HashSet.ofList ((lhs.inputs ++ lhs.outputs).map f)
  let selected := Std.HashSet.ofList m.x
  m.w.all fun w => boundary.contains w ||
    (!ctx.legs.contains w && (inc[w]?.getD []).all (fun k => selected.contains k))

private theorem fits_of_success {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (ok : applySmcRewrite host rule m = some out) :
    fits (context host) (incidence host) rule.lhs m = true := by
  obtain ⟨_,_,_,_,_,a,c,_,_,rest,kept⟩ := Dpo.complement ok
  let f := Dpo.embedding host m
  let boundary := (rule.lhs.inputs ++ rule.lhs.outputs).map f
  change (m.w.all fun w => (Std.HashSet.ofList boundary).contains w ||
    (!(Std.HashSet.ofList (host.inputs ++ host.outputs ++ host.padInputs)).contains w &&
      ((incidence host)[w]?.getD []).all (fun k => (Std.HashSet.ofList m.x).contains k))) = true
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, Bool.not_eq_true']
  intro w hw
  by_cases hb : w ∈ boundary
  · exact .inl hb
  have privateWire : w ∉ host.inputs ++ host.outputs ++ host.padInputs ++
        (a ++ c).flatMap (fun e => e.srcs ++ e.tgts) := by
    intro h
    apply hb
    simpa only [boundary, List.map_append, f, renameBlock] using kept w h hw
  right
  constructor
  · simpa using (show w ∉ host.inputs ++ host.outputs ++ host.padInputs from
      fun h => privateWire (List.mem_append_left _ h))
  · intro k hk
    cases row : (incidence host)[w]? with
    | none => simp [row] at hk
    | some ks =>
      obtain ⟨e,edge,port⟩ := incidence_accurate host w ks row k (by simpa [row] using hk)
      apply Decidable.byContradiction
      intro miss
      have outside : e ∈ a ++ c := rest.mem_iff.mp
        (List.mem_map.mpr ⟨(e,k), List.mem_filter.mpr
          ⟨List.mk_mem_zipIdx_iff_getElem?.mpr edge, by simpa using miss⟩, rfl⟩)
      exact privateWire (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,outside,port⟩))

@[expose] def accepts (host : HNet Sig) (rule : SmcRewriteRule Sig)
    (ctx : Context) (inc : Array (List Nat)) (m : SmcRewriteMatch) : Bool :=
  fits ctx inc rule.lhs m && (applySmcRewrite host rule m).isSome

theorem accepts_eq (host : HNet Sig) (rule : SmcRewriteRule Sig) :
    accepts host rule (context host) (incidence host) =
      fun m => (applySmcRewrite host rule m).isSome := by
  funext m
  cases h : applySmcRewrite host rule m with
  | none => simp [accepts, h]
  | some out => simp [accepts, fits_of_success h, h]

end Find

@[expose] def matchCandidatesFast (host lhs : HNet Sig) : List SmcRewriteMatch :=
  (Find.run host lhs (fun ks f => ks.flatMap f) (fun _ m => m.toArray)).toList

@[csimp] theorem matchCandidates_csimp : @matchCandidates = @matchCandidatesFast := by
  funext Sig host lhs
  unfold matchCandidatesFast
  rw [Find.run_eq _ _ _ _ List.toArray]
  · simp
  · intro ks f
    apply Array.toList_inj.mp
    simp

@[expose] def findMatchFast? (host : HNet Sig) (rule : SmcRewriteRule Sig) : Option SmcRewriteMatch :=
  let ctx := Find.context host
  Find.run host rule.lhs (fun ks f => ks.findSome? f)
    (fun inc m => m.filter (Find.accepts host rule ctx inc))

@[csimp] theorem findMatch?_csimp : @findMatch? = @findMatchFast? := by
  funext Sig host rule
  simp only [findMatchFast?]
  rw [Find.run_eq _ _ _ _ (fun ms => ms.find? fun m => (applySmcRewrite host rule m).isSome)]
  · rfl
  · intro m
    rw [Find.accepts_eq]
    cases m with
    | none => rfl
    | some m => cases h : (applySmcRewrite host rule m).isSome <;> simp [Option.filter, h]
  · intro ks f
    rw [List.find?_flatMap, Array.findSome?_toList]

@[expose] def findMatchesFast (host : HNet Sig) (rule : SmcRewriteRule Sig) : List SmcRewriteMatch :=
  let ctx := Find.context host
  (Find.run host rule.lhs (fun ks f => ks.flatMap f)
    (fun inc m => (m.filter (Find.accepts host rule ctx inc)).toArray)).toList

@[csimp] theorem findMatches_csimp : @findMatches = @findMatchesFast := by
  funext Sig host rule
  simp only [findMatchesFast]
  rw [Find.run_eq _ _ _ _
    (fun ms => (ms.filter fun m => (applySmcRewrite host rule m).isSome).toArray)]
  · simp [findMatches]
  · intro m
    rw [Find.accepts_eq]
    cases m with
    | none => rfl
    | some m => cases h : (applySmcRewrite host rule m).isSome <;> simp [Option.filter, h]
  · intro ks f
    apply Array.toList_inj.mp
    simp [List.filter_flatMap]

theorem findMatches_sound {host : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (h : m ∈ findMatches host rule) : ∃ out, applySmcRewrite host rule m = some out :=
  Option.isSome_iff_exists.mp (List.mem_filter.mp h).2

theorem findMatch?_sound {host : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (h : findMatch? host rule = some m) : ∃ out, applySmcRewrite host rule m = some out :=
  Option.isSome_iff_exists.mp
    (List.find?_some (p := fun m => (applySmcRewrite host rule m).isSome) h)

/-- Candidates depend on the left side through its edges and its wire count
only, never through a declaration. -/
theorem matchCandidates_redeclare (host lhs : HNet Sig) (ws : List (WireDecl Sig))
    (len : ws.length = lhs.wires.length) :
    matchCandidates host { lhs with wires := ws } = matchCandidates host lhs := by
  have same : Find.assemble { lhs with wires := ws } = Find.assemble lhs := by
    funext p
    simp only [Find.assemble, len]
  simp only [matchCandidates, same]
  rfl

namespace Find

private def Agrees (w : List Nat) (σ : Assign) : Prop :=
  ∀ a b, List.lookup a σ = some b → w[a]? = some b

private def Grows (σ τ : Assign) : Prop :=
  ∀ c, (List.lookup c σ).isSome = true → (List.lookup c τ).isSome = true

private theorem agrees_nil (w : List Nat) : Agrees w [] := fun _ _ h => by cases h

private theorem bind_agrees {w : List Nat} {σ : Assign} {a b : Nat} (ag : Agrees w σ)
    (hit : w[a]? = some b) :
    ∃ τ, bind σ a b = some τ ∧ Agrees w τ ∧ (List.lookup a τ).isSome = true ∧ Grows σ τ := by
  cases h : List.lookup a σ with
  | some b' =>
    have eq := (ag a b' h).symm.trans hit
    cases eq
    exact ⟨σ, by simp [bind, h], ag, by simp [h], fun _ k => k⟩
  | none =>
    refine ⟨(a,b) :: σ, by simp [bind, h], ?_, by simp [List.lookup], ?_⟩
    · intro c d hc
      rw [List.lookup_cons] at hc
      split at hc
      · rename_i eq
        cases hc
        rw [beq_iff_eq.mp eq]
        exact hit
      · exact ag c d hc
    · intro c hc
      rw [List.lookup_cons]
      split
      · rfl
      · exact hc

private theorem bindAll_agrees {w : List Nat} (f : Nat → Nat) (as : List Nat) (σ : Assign)
    (ag : Agrees w σ) (hit : ∀ a ∈ as, w[a]? = some (f a)) :
    ∃ τ, bindAll σ as (as.map f) = some τ ∧ Agrees w τ ∧
      (∀ a ∈ as, (List.lookup a τ).isSome = true) ∧ Grows σ τ := by
  induction as generalizing σ with
  | nil => exact ⟨σ, rfl, ag, by simp, fun _ k => k⟩
  | cons a as ih =>
    obtain ⟨τ,hb,agτ,here,grow⟩ := bind_agrees ag (hit a List.mem_cons_self)
    obtain ⟨υ,hrest,agυ,tot,grow'⟩ := ih τ agτ (fun c hc => hit c (List.mem_cons_of_mem _ hc))
    refine ⟨υ, by simp [bindAll, hb, hrest], agυ, ?_, fun c hc => grow' c (grow c hc)⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact grow' _ here
    · exact tot c hc

private theorem unify_agrees {w : List Nat} (f : Nat → Nat) (e : HEdge Sig) (σ : Assign)
    (ag : Agrees w σ) (hit : ∀ a ∈ e.srcs ++ e.tgts, w[a]? = some (f a)) :
    ∃ τ, unify σ e (rewire f e) = some τ ∧ Agrees w τ ∧
      (∀ a ∈ e.srcs ++ e.tgts, (List.lookup a τ).isSome = true) ∧ Grows σ τ := by
  obtain ⟨τ,hs,agτ,ts,grow⟩ := bindAll_agrees f e.srcs σ ag
    (fun a ha => hit a (List.mem_append_left _ ha))
  obtain ⟨υ,ht,agυ,tt,grow'⟩ := bindAll_agrees f e.tgts τ agτ
    (fun a ha => hit a (List.mem_append_right _ ha))
  refine ⟨υ, by simp [unify, rewire, hs, ht], agυ, ?_, fun c hc => grow' c (grow c hc)⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact grow' a (ts a ha)
  · exact tt a ha

private def Has (a : Array (List Nat)) (b k : Nat) : Prop :=
  ∀ ks, a[b]? = some ks → k ∈ ks

private theorem note_keeps {a : Array (List Nat)} {b j : Nat} (k w : Nat) (h : Has a b j) :
    Has (note k a w) b j := by
  intro ks get
  rw [note, Array.getElem?_modify] at get
  split at get
  · cases old : a[b]? with
    | none => rw [old] at get; cases get
    | some ks0 =>
      rw [old, Option.map_some, Option.some.injEq] at get
      subst get
      have mem := h ks0 old
      split
      · exact mem
      · exact List.mem_cons_of_mem _ mem
  · exact h ks get

private theorem note_self (a : Array (List Nat)) (k w : Nat) : Has (note k a w) w k := by
  intro ks get
  rw [note, Array.getElem?_modify, ite_eq_left rfl] at get
  cases old : a[w]? with
  | none => rw [old] at get; cases get
  | some ks0 =>
    rw [old, Option.map_some, Option.some.injEq] at get
    subst get
    split
    · rename_i hd
      cases ks0 with
      | nil => cases hd
      | cons x xs =>
        cases hd
        exact List.mem_cons_self
    · exact List.mem_cons_self

private theorem notes_keep {a : Array (List Nat)} {b j : Nat} (k : Nat) (ws : List Nat)
    (h : Has a b j) : Has (ws.foldl (note k) a) b j := by
  induction ws generalizing a with
  | nil => exact h
  | cons w ws ih => exact ih (note_keeps k w h)

private theorem notes_self (a : Array (List Nat)) (k : Nat) (ws : List Nat) {b : Nat}
    (hb : b ∈ ws) : Has (ws.foldl (note k) a) b k := by
  induction ws generalizing a with
  | nil => cases hb
  | cons w ws ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact notes_keep k ws (note_self a k b)
    · exact ih _ hb

private theorem incidence_has {host : HNet Sig} {k b : Nat} {h : HEdge Sig}
    (edge : host.edges[k]? = some h) (hb : b ∈ h.srcs ++ h.tgts) :
    Has (incidence host) b k := by
  have mem : (h,k) ∈ host.edges.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr edge
  unfold incidence
  generalize host.edges.zipIdx = ps at mem
  generalize Array.replicate host.wires.length [] = a
  induction ps generalizing a with
  | nil => cases mem
  | cons p ps ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have keep : ∀ (qs : List (HEdge Sig × Nat)) (c : Array (List Nat)), Has c b k →
          Has (qs.foldl (fun a p => (p.1.srcs ++ p.1.tgts).foldl (note p.2) a) c) b k := by
        intro qs
        induction qs with
        | nil => exact fun _ h => h
        | cons q qs ihq => exact fun c hc => ihq _ (notes_keep q.2 _ hc)
      exact keep ps _ (notes_self a k _ hb)
    · exact ih mem _

private theorem anchor_image {w : List Nat} {σ : Assign} {ws : List Nat} {b : Nat}
    (f : Nat → Nat) (ag : Agrees w σ) (hit : ∀ a ∈ ws, w[a]? = some (f a))
    (h : anchor σ ws = some b) : b ∈ ws.map f := by
  obtain ⟨a,ha,look⟩ := List.exists_of_findSome?_eq_some h
  have eq := (ag a b look).symm.trans (hit a ha)
  cases eq
  exact List.mem_map_of_mem ha

private theorem candidates_complete {host : HNet Sig} {w : List Nat} {σ : Assign}
    (f : Nat → Nat) (e : HEdge Sig) {k : Nat} (ag : Agrees w σ)
    (hit : ∀ a ∈ e.srcs ++ e.tgts, w[a]? = some (f a))
    (edge : host.edges[k]? = some (rewire f e)) :
    k ∈ candidates (incidence host) host.edges.toArray.size σ e := by
  have range : k ∈ List.range host.edges.toArray.size := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp edge
    simpa using lt
  unfold candidates
  split
  · next b found =>
    have mem : b ∈ (rewire f e).srcs ++ (rewire f e).tgts := by
      simpa [rewire] using anchor_image f ag hit found
    cases row : (incidence host)[b]? with
    | none => exact range
    | some ks => exact incidence_has edge mem ks row
  · exact range

private theorem extend_complete {lhs host : HNet Sig} {m : SmcRewriteMatch}
    (ok : validateHypergraphMorphism lhs host m.w m.x = true) (order : List Nat)
    (σ χ : Assign) (agw : Agrees m.w σ) (agx : Agrees m.x χ) :
    ∃ p ∈ extend lhs.edges.toArray host.edges.toArray (incidence host) order σ χ,
      Agrees m.w p.1 ∧ Agrees m.x p.2 ∧ Grows σ p.1 ∧ Grows χ p.2 ∧
      ∀ i ∈ order, ∀ e, lhs.edges[i]? = some e →
        (List.lookup i p.2).isSome = true ∧
        ∀ a ∈ e.srcs ++ e.tgts, (List.lookup a p.1).isSome = true := by
  obtain ⟨_,bounds,image⟩ := (validateHypergraphMorphism_iff ..).mp ok
  obtain ⟨f,hf⟩ : ∃ f : Nat → Nat, f = fun i => m.w.toArray.getD i 0 := ⟨_,rfl⟩
  rw [← hf] at image
  induction order generalizing σ χ with
  | nil => exact ⟨(σ,χ), List.mem_singleton.mpr rfl, agw, agx, fun _ h => h, fun _ h => h,
      fun _ h => by cases h⟩
  | cons i order ih =>
    cases at_i : lhs.edges[i]? with
    | none =>
      obtain ⟨p,hp,a1,a2,g1,g2,tot⟩ := ih σ χ agw agx
      refine ⟨p, by simpa [extend, at_i] using hp, a1, a2, g1, g2, ?_⟩
      intro j hj e he
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [at_i] at he; cases he
      · exact tot j hj e he
    | some e =>
      have mem : e ∈ lhs.edges := List.mem_of_getElem? at_i
      have hit : ∀ a ∈ e.srcs ++ e.tgts, m.w[a]? = some (f a) := by
        intro a ha
        have lt := bounds e mem a ha
        rw [hf]
        simp [Array.getD_eq_getD_getElem?, lt]
      have at_x := congrArg (fun l => l[i]?) image
      simp only [List.getElem?_map, at_i, Option.map_some] at at_x
      obtain ⟨k,xk,edge⟩ := Option.map_eq_some_iff.mp at_x
      obtain ⟨τ,un,agτ,tot,grow⟩ := unify_agrees f e σ agw hit
      have agχ : Agrees m.x ((i,k) :: χ) := by
        intro c d hc
        rw [List.lookup_cons] at hc
        split at hc
        · rename_i eq
          cases hc
          rw [beq_iff_eq.mp eq]
          exact xk
        · exact agx c d hc
      obtain ⟨p,hp,a1,a2,g1,g2,rest⟩ := ih τ ((i,k) :: χ) agτ agχ
      have here : (List.lookup i p.2).isSome = true := g2 i (by simp [List.lookup])
      refine ⟨p, ?_, a1, a2, fun c hc => g1 c (grow c hc), ?_, ?_⟩
      · simp only [extend, List.getElem?_toArray, at_i]
        refine List.mem_flatMap.mpr ⟨k, candidates_complete f e agw hit edge, ?_⟩
        simp only [edge, un]
        exact hp
      · intro c hc
        apply g2 c
        rw [List.lookup_cons]
        split
        · rfl
        · exact hc
      · intro j hj e' he'
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [at_i] at he'
          cases he'
          exact ⟨here, fun a ha => g1 a (tot a ha)⟩
        · exact rest j hj e' he'

private theorem table_agrees {l : List Nat} {σ : Assign} (ag : Agrees l σ)
    (tot : ∀ a, a < l.length → (List.lookup a σ).isSome = true) (n i : Nat)
    (fit : i + n = l.length) : table σ i n = some (l.drop i) := by
  induction n generalizing i with
  | zero =>
    rw [table, List.drop_of_length_le (by omega)]
  | succ n ih =>
    have lt : i < l.length := by omega
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (tot i lt)
    have val := ag i b hb
    rw [List.getElem?_eq_getElem lt, Option.some.injEq] at val
    rw [table, hb, ih (i+1) (by omega), List.drop_eq_getElem_cons lt, val]

private theorem mem_greedy_or_rest (lhs : HNet Sig) {i : Nat} (h : i < lhs.edges.length) :
    i ∈ searchOrder lhs := by
  unfold searchOrder
  by_cases g : i ∈ greedyOrder lhs
  · exact List.mem_append_left _ g
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr h, by simpa using g⟩)

end Find
open Find

/-- The enumeration contains every morphism of a covered left-hand side:
type-preserving wire map, label-preserving edge map, both incidence rows
respected. Injectivity and convexity are not needed here. -/
theorem mem_matchCandidates {host lhs : HNet Sig} {m : SmcRewriteMatch}
    (cov : covered lhs = true) (ok : validateHypergraphMorphism lhs host m.w m.x = true) :
    m ∈ matchCandidates host lhs := by
  obtain ⟨p,hp,agw,agx,_,_,tot⟩ :=
    extend_complete ok (searchOrder lhs) [] [] (agrees_nil _) (agrees_nil _)
  obtain ⟨lw,lx⟩ := validateHypergraphMorphism_lengths ok
  have edges : ∀ i, i < m.x.length → (List.lookup i p.2).isSome = true := by
    intro i hi
    rw [lx] at hi
    exact (tot i (mem_greedy_or_rest lhs hi) _ (List.getElem?_eq_getElem hi)).1
  have wires : ∀ a, a < m.w.length → (List.lookup a p.1).isSome = true := by
    intro a ha
    rw [lw] at ha
    simp only [covered, List.all_eq_true, List.mem_range, List.any_eq_true,
      List.contains_iff_mem] at cov
    obtain ⟨e,he,on⟩ := cov a ha
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    exact (tot i (mem_greedy_or_rest lhs hi) _ (List.getElem?_eq_getElem hi)).2 a on
  have tw := table_agrees agw wires m.w.length 0 (by omega)
  have tx := table_agrees agx edges m.x.length 0 (by omega)
  rw [lw] at tw
  rw [lx] at tx
  exact List.mem_filterMap.mpr ⟨p, hp, by simp [assemble, tw, tx]⟩

/-- Completeness of the finder for a covered left-hand side: every match that
`applySmcRewrite` accepts is returned. -/
theorem findMatches_complete {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (cov : covered rule.lhs = true)
    (ok : applySmcRewrite host rule m = some out) : m ∈ findMatches host rule := by
  have convex := (Dpo.replay_result ok).2.2.2.2.1
  have valid := ((isConvexSubgraphMorphism_iff ..).mp convex).1
  exact List.mem_filter.mpr ⟨mem_matchCandidates cov valid, by simp [ok]⟩

theorem mem_findMatches_iff {host : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (cov : covered rule.lhs = true) :
    m ∈ findMatches host rule ↔ ∃ out, applySmcRewrite host rule m = some out :=
  ⟨findMatches_sound, fun ⟨_,ok⟩ => findMatches_complete cov ok⟩

/-- No answer from the finder means that the rule applies nowhere. -/
theorem findMatch?_eq_none {host : HNet Sig} {rule : SmcRewriteRule Sig}
    (cov : covered rule.lhs = true) (none : findMatch? host rule = none)
    (m : SmcRewriteMatch) : applySmcRewrite host rule m = Option.none := by
  cases ok : applySmcRewrite host rule m with
  | none => rfl
  | some out =>
    have mem := (List.mem_filter.mp (findMatches_complete cov ok)).1
    have miss := List.find?_eq_none.mp none m mem
    simp [ok] at miss

end Aurora.Rewrite
end
