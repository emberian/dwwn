module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaReplay
public import Aurora.Rewrite.CutOptimal
public import Aurora.Rewrite.CutLowering
public import Aurora.Surface.VerifierBase
/-!
# One arena and one selected cut plan for the verifier compiler

The source tape is an array of handles. The existing word projection reads
the shared arena back into a topological DAG. Every assertion contributes a
root, including repeated or intermediate assertions. Selected cuts determine
the Core commitment sites. The arithmetic target needs only the values, so it
erases polarities and rechecks the correspondence of *all* source wires.
The tape tests each root at its first definition, preserving multiplicities.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.ArenaCuts
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Rewrite.CutAssign
open Aurora.Prelude Aurora.Core.ABT Aurora.Rewrite.CutDp Aurora.Proof.FoldCore
open Aurora.Meta.Stage

structure Build where
  arena : HomoiconicArena := .empty
  handles : Array Nat := #[]
  links : Array (Nat × Nat) := #[]
  roots : Array Nat := #[]

@[expose] def literal (k : UInt64) : ArenaNode24 :=
  .opNode (.kernel (.Prim64 (.lit k))) [] 1 false

@[expose] def binary (b : BinPrim64) (i j : Nat) : ArenaNode24 :=
  .opNode (.kernel (.Prim64 (.bin b))) [(0,i), (0,j)] 1 false

@[expose] def define (b : Build) (node : ArenaNode24) (aux : Nat := 0) : Option Build := do
  let (arena, out) ← b.arena.internNode24? node
  return { b with
    arena := arena
    handles := b.handles.push out.toNat
    links := b.links.push (out.toNat, aux) }

/-- A scalar has one operand. The arena weight holds all coefficient
bits, including zero and one. Constructor 220 is the scalar action in
this projection, distinct from the packed graded net constructors. -/
@[expose] def scale (k : UInt64) (i : Nat) : ArenaNode24 :=
  .opNode (.kernel (.Con 220 1)) [(0,i)] k false

@[expose] def negate (b : Build) (i : Nat) : Option Build := do
  let (a, aux) ← b.arena.internNode24? (literal 0)
  define { b with arena := a } (binary .sub aux.toNat (← b.handles[i]?)) aux.toNat

@[expose] def intern (b : Build) (op : Op) : Option Build := do
  let h := b.handles
  match op with
  | .loadInput i => define b (.bvar i false)
  | .loadConst k => define b (literal k)
  | .addWires i j => define b (binary .add (← h[i]?) (← h[j]?))
  | .subWires i j => define b (binary .sub (← h[i]?) (← h[j]?))
  | .mulWires i j => define b (binary .mul (← h[i]?) (← h[j]?))
  | .negWire i => negate b i
  | .scaleWire k i => define b (scale k (← h[i]?))
  | .assertZero i => return { b with roots := b.roots.push (← h[i]?) }

/-- The first child of a gamma is the handle naming its Boolean port.
The external valuation is keyed by that handle, independently of data
inputs. Both branches retain their original handle indices. -/
@[expose] def project (node : ArenaNode24) : Option Node := do
  if let .opNode (.kernel (.Con 220 1)) [(0,i)] k false := node then
    return ⟨.scale k i, .neg⟩
  if let .opNode (.gammaMux _) [(0,c),(0,i),(0,j)] 1 false := node then
    return ⟨.mux c i j, .neg⟩
  let op ← Aurora.Surface.Core.wordNodeOp node
  let o : PolNodeOp UInt64 ← match op with
    | .loadInput i => some (.input i)
    | .loadConst k => some (.const k)
    | .addWires i j => some (.add i j)
    | .subWires i j => some (.sub i j)
    | .mulWires i j => some (.mul i j)
    | .scaleWire k i => some (.scale k i)
    | .assertZero _ | .negWire _ => none
  return ⟨o, .neg⟩

/-- Sharing is by complete arena-node equality. A digest hit alone never
authorizes a merge. Missing sources and out-of-capacity handles fail closed. -/
@[expose] def projectSource (ops : List Op) : Option (PolDag UInt64 × Links) := do
  let b ← ops.foldlM intern {}
  let ns ← b.arena.nodes.toList.mapM project
  return (⟨ns, b.roots.toList⟩, b.links.toList)

private theorem nodeValid {a b : HomoiconicArena} {h : CamHandle} {n : ArenaNode24}
    (ha : a.Valid) (hn : a.internNode24? n = some (b, h)) : b.Valid := by
  obtain ⟨⟨scope, cap⟩, eq⟩ := (a.internNode24?_spec _ _).mp hn
  have v := (a.internNode24_spec ha n scope cap).1
  rw [eq] at v
  exact v

private theorem defineValid {b next : Build} {n : ArenaNode24} {aux : Nat}
    (v : b.arena.Valid) (a : b.handles.toList = b.links.toList.map Prod.fst)
    (h : define b n aux = some next) :
    next.arena.Valid ∧ next.handles.toList = next.links.toList.map Prod.fst := by
  unfold define at h
  obtain ⟨⟨_, _⟩, hit, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨nodeValid v hit, ?_⟩
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, a]

private theorem internValid {b next : Build} {op : Op}
    (v : b.arena.Valid) (a : b.handles.toList = b.links.toList.map Prod.fst)
    (h : intern b op = some next) :
    next.arena.Valid ∧ next.handles.toList = next.links.toList.map Prod.fst := by
  cases op <;> simp only [intern, negate] at h
  · exact defineValid v a h
  · exact defineValid v a h
  all_goals
    obtain ⟨x, hit, h⟩ := Option.bind_eq_some_iff.mp h
    first
    | exact defineValid v a h
    | cases h; exact ⟨v,a⟩
    | obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      first
      | exact defineValid v a h
      | exact defineValid (b := {b with arena := x.1}) (nodeValid v hit) a h

private theorem internFoldValid (ops : List Op) (b : Build) :
    ∀ start : Build, start.arena.Valid →
      start.handles.toList = start.links.toList.map Prod.fst →
      ops.foldlM intern start = some b →
      b.arena.Valid ∧ b.handles.toList = b.links.toList.map Prod.fst := by
  induction ops with
  | nil =>
    intro start v a h
    cases h
    exact ⟨v, a⟩
  | cons op rest ih =>
    intro start v a h
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, later⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', a'⟩ := internValid v a first
    exact ih next v' a' later

/-- Every decoded node belongs to the collision-resolved arena constructed
by the source traversal. The witness's destinations are exactly its handles,
and its root list is the complete assertion stream. -/
theorem projectSource_origin (ops : List Op) (d : PolDag UInt64) (links : Links)
    (h : projectSource ops = some (d, links)) :
    ∃ b : Build, ops.foldlM intern {} = some b ∧ b.arena.Valid ∧
      b.arena.nodes.toList.mapM project = some d.nodes ∧
      b.handles.toList = links.map Prod.fst ∧
      b.links.toList = links ∧ b.roots.toList = d.outputs := by
  unfold projectSource at h
  obtain ⟨b, built, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, decoded, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨v, a⟩ := internFoldValid ops b {} HomoiconicArena.empty_valid rfl built
  exact ⟨b, built, v, decoded, a, rfl, rfl⟩

/-! ## Totality of projection and translation validation

Track every decoded node at its arena index, including the auxiliary zero
for negation. A hit uses the existing slot. A miss extends all later replay
tables by one, so old source links stay valid on the final table. -/

private abbrev Table := List Node
private abbrev opAt (ns : Table) (i : Nat) := (ns.map PolNode.op)[i]?

private structure Catalog (arity : Nat) (arena : HomoiconicArena) (ns : Table) : Prop where
  valid : arena.Valid
  size : ns.length = arena.nodes.size
  decoded : arena.nodes.toList.mapM project = some ns
  scope : ∀ i op, opAt ns i = some op → ScopedAt arity i none op

private def Extends (ns ns' : Table) : Prop :=
  ns.length ≤ ns'.length ∧ ∀ i op, opAt ns i = some op → opAt ns' i = some op

private theorem Extends.refl (ns : Table) : Extends ns ns :=
  ⟨Nat.le_refl _, fun _ _ p => p⟩

private theorem Extends.trans {xs ys zs : Table} (h : Extends xs ys) (k : Extends ys zs) :
    Extends xs zs :=
  ⟨Nat.le_trans h.1 k.1, fun i op p => k.2 i op (h.2 i op p)⟩

private theorem project_at {xs : List ArenaNode24} {ns : Table} {i : Nat}
    {n : ArenaNode24} {op : PolNodeOp UInt64} (h : xs.mapM project = some ns)
    (atI : xs[i]? = some n) (eq : project n = some ⟨op,.neg⟩) : opAt ns i = some op := by
  induction xs generalizing i ns with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨nd, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, more, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases i with
    | zero =>
      cases Option.some.inj atI
      cases first.symm.trans eq
      rfl
    | succ i => exact ih (ns := tail) (i := i) more atI

private theorem insert_projected {arity : Nat} {a : HomoiconicArena} {ns : Table}
    (inv : Catalog arity a ns) (cap : a.nodes.size + 1 < 2147483648)
    (n : ArenaNode24) (op : PolNodeOp UInt64) (closed : a.NodeClosedIn n)
    (image : project n = some ⟨op,.neg⟩) (safe : ScopedAt arity ns.length none op) :
    ∃ a' k ns', a.internNode24? n = some (a',k) ∧ Catalog arity a' ns' ∧
      a'.nodes.size ≤ a.nodes.size + 1 ∧ Extends ns ns' ∧ opAt ns' k.toNat = some op := by
  let r := a.internNode24 n
  obtain ⟨valid, _, slot, _⟩ := a.internNode24_spec inv.valid n closed cap
  have shape : r.1.nodes = a.nodes ∨ r.1.nodes = a.nodes.push n := by
    unfold r HomoiconicArena.internNode24
    dsimp only
    split
    · exact .inl rfl
    · exact .inr rfl
  have ok : a.internNode24? n = some r :=
    (a.internNode24?_spec _ _).mpr ⟨⟨closed, cap⟩, rfl⟩
  have finish (ns' : Table) (new : Catalog arity r.1 ns') :
      opAt ns' r.2.toNat = some op :=
    project_at new.decoded (by rw [Array.getElem?_toList]; exact slot) image
  rcases shape with old | fresh
  · have new : Catalog arity r.1 ns :=
      ⟨valid, by rw [old, inv.size], by rw [old]; exact inv.decoded, inv.scope⟩
    exact ⟨r.1, r.2, _, ok, new, by rw [old]; exact Nat.le_succ _, Extends.refl _,
      finish ns new⟩
  · let ns' := ns ++ [⟨op,.neg⟩]
    have new : Catalog arity r.1 ns' := by
      refine ⟨valid, ?_, ?_, ?_⟩
      · simp only [fresh, ns', List.length_append, List.length_cons, List.length_nil,
          Array.size_push, inv.size]
      · rw [fresh, Array.toList_push, List.mapM_append, inv.decoded, List.mapM_cons, image]
        rfl
      · intro i p h
        have lt := (List.getElem?_eq_some_iff.mp h).choose
        simp only [ns', List.length_map, List.length_append, List.length_cons, List.length_nil] at lt
        simp only [opAt, ns', List.map_append] at h
        by_cases hi : i < ns.length
        · rw [List.getElem?_append_left (by rwa [List.length_map])] at h
          exact inv.scope i p h
        · have eq : i = ns.length := by omega
          subst i
          rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _), List.length_map,
            Nat.sub_self] at h
          cases Option.some.inj h
          exact safe
    refine ⟨r.1, r.2, _, ok, new, by rw [fresh, Array.size_push]; exact Nat.le_refl _, ⟨?_, ?_⟩, finish ns' new⟩
    · simp only [ns', List.length_append, Nat.le_add_right]
    · intro i p h
      rw [opAt, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h

private def Wires (b : Build) (ns : Table) : Prop :=
  ∀ i, i < b.handles.size → b.handles.getD i 0 < ns.length

private theorem initial_catalog (arity : Nat) : Catalog arity .empty [] :=
  ⟨HomoiconicArena.empty_valid, rfl, rfl, by intro i op h; contradiction⟩

private theorem initial_wires (ns : Table) : Wires {} ns :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Changing polarities preserves the operand and external-input checks
of each definition, for every source arena and mask. -/
private theorem Catalog.mask_scoped {arity : Nat} {a : HomoiconicArena}
    {d : PolDag UInt64} (cat : Catalog arity a d.nodes) (mask : List Bool)
    (i : Nat) (op : PolNodeOp UInt64) (h : opAt (applyCutMask d mask).nodes i = some op) :
    ScopedAt arity i none op := by
  have same : (applyCutMask d mask).nodes.map PolNode.op = d.nodes.map PolNode.op :=
    congrArg Prod.fst (erasePol_applyCutMask d mask)
  unfold opAt at h
  rw [same] at h
  exact cat.scope i op h

private def Compiles (arity : Nat) (b : Build) (ns : Table) (ops : List Op) : Prop :=
  ∃ final table links roots, ops.foldlM intern b = some final ∧
    Catalog arity final.arena table ∧ Extends ns table ∧
    final.links.toList = b.links.toList ++ links ∧ final.roots.toList = b.roots.toList ++ roots ∧
    outputsInBounds table.length roots = true ∧
    replay arity (table.map PolNode.op).toArray b.handles ops links roots = true

private theorem compile_from (arity : Nat) (ops : List Op) (b : Build) (ns : Table)
    (inv : Catalog arity b.arena ns) (wires : Wires b ns)
    (room : b.arena.nodes.size + 2 * ops.length < 2147483648)
    (well : checkVProgWellScopedFrom arity b.handles.size ops = true) :
    Compiles arity b ns ops := by
  induction ops generalizing b ns with
  | nil =>
    exact ⟨b, ns, [], [], rfl, inv, Extends.refl _,
      (List.append_nil _).symm, (List.append_nil _).symm, rfl, rfl⟩
  | cons op ops ih =>
    rw [List.length_cons] at room
    obtain ⟨sc, later⟩ := Bool.and_eq_true_iff.mp well
    have put (a : HomoiconicArena) (ts : Table) (aux : Nat) (node : ArenaNode24)
        (p : PolNodeOp UInt64) (prior : Catalog arity a ts) (old : Extends ns ts)
        (sz : a.nodes.size ≤ b.arena.nodes.size + 1)
        (defn : intern b op = define {b with arena := a} node aux)
        (closed : a.NodeClosedIn node) (image : project node = some ⟨p,.neg⟩)
        (safe : ScopedAt arity ts.length none p)
        (step : nextVDef b.handles.size op = b.handles.size + 1)
        (link : ∀ table dst, Extends ts table → opAt table dst = some p →
          redirects (table.map PolNode.op).toArray b.handles dst aux op = true) :
        Compiles arity b ns (op :: ops) := by
      obtain ⟨next, k, us, made, cat, sz', ext, atK⟩ :=
        insert_projected prior (by omega) node p closed image safe
      let b' : Build := ⟨next, b.handles.push k.toNat, b.links.push (k.toNat,aux), b.roots⟩
      have one : intern b op = some b' := by rw [defn, define]; simp only [made]; rfl
      have new : Wires b' us := by
        intro i hi
        change i < (b.handles.push k.toNat).size at hi
        change (b.handles.push k.toNat).getD i 0 < _
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        split
        · have h := (List.getElem?_eq_some_iff.mp atK).choose
          rwa [List.length_map] at h
        · have h : i < b.handles.size := by rw [Array.size_push] at hi; omega
          rw [← Array.getD_eq_getD_getElem?]
          exact Nat.lt_of_lt_of_le (wires i h) (old.trans ext).1
      have cap : b'.arena.nodes.size + 2 * ops.length < 2147483648 := by
        change next.nodes.size + _ < _
        omega
      rw [step, ← Array.size_push k.toNat] at later
      obtain ⟨final, table, ls, os, done, cat', ext', links, roots, bound, check⟩ :=
        ih b' us cat new cap later
      refine ⟨final, table, (k.toNat,aux) :: ls, os, ?_, cat', old.trans (ext.trans ext'),
        ?_, roots, bound, ?_⟩
      · rw [List.foldlM_cons, one]; exact done
      · simp only [links, b', Array.toList_push, List.append_assoc, List.singleton_append]
      · have yes := link table k.toNat (ext.trans ext') (ext'.2 _ _ atK)
        rw [replay.eq_def, Bool.and_eq_true]
        refine ⟨sc, ?_⟩
        split
        · simp only [nextVDef] at step; omega
        · exact Bool.and_eq_true_iff.mpr ⟨yes, check⟩
    have get (i : Nat) (hi : i < b.handles.size) :
        b.handles[i]? = some (b.handles.getD i 0) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl
    have inside (i : Nat) (hi : i < b.handles.size) : b.handles.getD i 0 < b.arena.nodes.size :=
      inv.size ▸ wires i hi
    have self : Extends ns ns := Extends.refl _
    cases op <;> simp only [vopReadsInScope, Bool.and_eq_true, decide_eq_true_eq] at sc
    case loadConst k =>
      apply put _ _ 0 (literal k) (.const k) inv self (Nat.le_succ _) rfl
        ⟨rfl, by simp⟩ rfl ⟨rfl,trivial⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case loadInput i =>
      apply put _ _ 0 (.bvar i) (.input i) inv self (Nat.le_succ _) rfl
        trivial rfl ⟨rfl,sc⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case addWires i j =>
      have ci := inside i sc.1
      have cj := inside j sc.2
      apply put _ _ 0 (binary .add (b.handles.getD i 0) (b.handles.getD j 0)) (.add _ _)
        inv self (Nat.le_succ _) (by simp only [intern, get i sc.1, get j sc.2]; rfl)
        ⟨rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl) <;> assumption⟩
        rfl ⟨decide_eq_true ⟨wires i sc.1, wires j sc.2⟩,trivial⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case subWires i j =>
      have ci := inside i sc.1
      have cj := inside j sc.2
      apply put _ _ 0 (binary .sub (b.handles.getD i 0) (b.handles.getD j 0)) (.sub _ _)
        inv self (Nat.le_succ _) (by simp only [intern, get i sc.1, get j sc.2]; rfl)
        ⟨rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl) <;> assumption⟩
        rfl ⟨decide_eq_true ⟨wires i sc.1, wires j sc.2⟩,trivial⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case mulWires i j =>
      have ci := inside i sc.1
      have cj := inside j sc.2
      apply put _ _ 0 (binary .mul (b.handles.getD i 0) (b.handles.getD j 0)) (.mul _ _)
        inv self (Nat.le_succ _) (by simp only [intern, get i sc.1, get j sc.2]; rfl)
        ⟨rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl) <;> assumption⟩
        rfl ⟨decide_eq_true ⟨wires i sc.1, wires j sc.2⟩,trivial⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case scaleWire k i =>
      apply put _ _ 0 (scale k (b.handles.getD i 0)) (.scale k _) inv self (Nat.le_succ _)
        (by simp only [intern, get i sc]; rfl) ⟨rfl, by simp only [List.mem_singleton]; rintro x rfl; exact inside i sc⟩ rfl
        ⟨decide_eq_true (wires i sc),trivial⟩ rfl
      intro table dst _ atDst
      simpa only [redirects, decide_eq_true_eq, List.getElem?_toArray] using atDst
    case negWire i =>
      obtain ⟨a, z, ts, zero, prior, sz, ext, atZ⟩ := insert_projected inv
        (by omega) (literal 0) (.const 0) ⟨rfl, by simp⟩ rfl ⟨rfl,trivial⟩
      have lt := (List.getElem?_eq_some_iff.mp atZ).choose
      rw [List.length_map] at lt
      have bd := Nat.lt_of_lt_of_le (wires i sc) ext.1
      apply put a ts z.toNat (binary .sub z.toNat (b.handles.getD i 0)) (.sub _ _)
        prior ext sz (by simp only [intern, negate, zero, get i sc]; rfl) _ rfl
        ⟨decide_eq_true (And.intro lt bd),trivial⟩ rfl
      · intro table dst more atDst
        simp only [redirects, Bool.and_eq_true, decide_eq_true_eq, List.getElem?_toArray]
        exact ⟨more.2 _ _ atZ, atDst⟩
      · refine ⟨rfl, ?_⟩
        rw [← prior.size]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl|rfl) <;> assumption
    case assertZero i =>
      let w := b.handles.getD i 0
      let b' := { b with roots := b.roots.push w }
      have one : intern b (.assertZero i) = some b' := by simp only [intern, get i sc]; rfl
      obtain ⟨final, table, ls, os, done, cat, ext, links, roots, bound, check⟩ :=
        ih b' ns inv wires (by change b.arena.nodes.size + _ < _; omega) later
      refine ⟨final, table, ls, w :: os, ?_, cat, ext, links, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, one]; exact done
      · simp only [roots, b', Array.toList_push, List.append_assoc, List.singleton_append]
      · exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Nat.lt_of_lt_of_le (wires i sc) ext.1), bound⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true sc,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,check⟩⟩

private theorem scope_of_catalog {arity : Nat} (ns : Table)
    (sc : ∀ i op, opAt ns i = some op → ScopedAt arity i none op) :
    nodesWellScopedFrom 0 ns = true := by
  have aux (ts : Table) (start : Nat)
      (h : ∀ i op, opAt ts i = some op → ScopedAt arity (start+i) none op) :
      nodesWellScopedFrom start ts = true := by
    induction ts generalizing start with
    | nil => rfl
    | cons n ts ih =>
      refine Bool.and_eq_true_iff.mpr ⟨(h 0 n.op rfl).1, ih _ ?_⟩
      intro i op hi
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact h (i+1) op hi
  exact aux ns 0 (fun i op h => by rw [Nat.zero_add]; exact sc i op h)

/-- Every well-scoped source with room for two insertions per instruction
(the worst case is negation) projects successfully. Validation and target
scope checking then succeed for *every* cut mask, without a search premise. -/
theorem projectSource_complete (arity : Nat) (ops : List Op)
    (scope : checkVProgWellScoped arity ops = true) (capacity : 2 * ops.length < 2147483648) :
    ∃ d links, projectSource ops = some (d, links) ∧ ∀ mask,
      validate arity ops (applyCutMask d mask) links = true ∧
      ∃ target, emitGraph (applyCutMask d mask) = some target ∧
        checkVProgWellScoped arity target = true := by
  obtain ⟨b, ns, ls, os, built, cat, _, links, roots, ok, check⟩ :=
    compile_from arity ops {} [] (initial_catalog arity) (initial_wires _)
      (by change 0 + _ < _; rw [Nat.zero_add]; exact capacity) scope
  let d : PolDag UInt64 := ⟨ns, os⟩
  refine ⟨d,ls, ?_, ?_⟩
  · rw [projectSource, built]
    simp only [Bind.bind, Option.bind, cat.decoded, roots, links]; rfl
  · intro mask
    have eq := congrArg Prod.fst (erasePol_applyCutMask d mask)
    have same : ((applyCutMask d mask).nodes.map PolNode.op) = ns.map PolNode.op := eq
    have len : (applyCutMask d mask).nodes.length = ns.length := by
      simpa only [List.length_map] using congrArg List.length same
    have safe := Catalog.mask_scoped (d := d) cat mask
    have bounds : outputsInBounds (applyCutMask d mask).nodes.length (applyCutMask d mask).outputs = true :=
      by rw [len]; exact ok
    refine ⟨?_, emitGraph_complete arity _ none bounds safe⟩
    rw [validate, PolDag.isWellScoped, scope_of_catalog _ safe, bounds, eq]
    exact check

structure Plan where
  ops : List Op
  graph : PolDag UInt64
  mask : List Bool
  price : Nat
  peak : Nat
  committedCells : Nat
  rbrDelta : Aurora.Choreo.RatBound

@[expose] def Plan.outputs (plan : Plan) : List Nat := plan.graph.outputs
@[expose] def Plan.nodes (plan : Plan) : Nat := plan.graph.nodes.length

/-- The arithmetic tape and the Core consumer share a single cut graph.
The price counts its definitions, independent of the order of zero tests. -/
@[expose] def compileArenaCuts (arity : Nat) (ops : List Op)
    (maxDeg : Nat := 2) (width : Nat := 6) (spec : ProofBackendSpec := defaultBinPcsSpec) :
    Except String Plan :=
  if checkVProgWellScoped arity ops then
    match projectSource ops with
    | none => .error "invalid arena reference or unsupported word node"
    | some (before, links) =>
      match searchMinBackendCostCuts before maxDeg width true spec with
      | .unknown why => .error s!"no checked cut plan: {repr why}"
      | .verifiedCandidate mask cert =>
        let after := applyCutMask before mask
        match emitGraph after with
        | none => .error "unsupported selector in word verifier"
        | some target =>
          if validate arity ops after links && checkVProgWellScoped arity target then
            .ok ⟨target, after, mask, dagBackendCost spec after, cert.peak, mask.countP id,
              cutRbrDelta spec before after⟩
          else .error "arena, commitment or wire replay failed"
  else .error "ill-scoped verifier"

/-- The published target and the selected cut plan come from the same
projection, including the inline schedule and exact commitment count. -/
theorem compileArenaCuts_checked {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan) :
    checkVProgWellScoped n ops = true ∧ checkVProgWellScoped n plan.ops = true ∧
    plan.committedCells = plan.mask.countP id ∧
    ∃ before links, projectSource ops = some (before, links) ∧
      (searchMinBackendCostCuts before cap width true spec).summary? =
        some (plan.mask, plan.peak) ∧
      plan.graph = applyCutMask before plan.mask ∧
      checkCutFeasible before plan.graph ⟨plan.mask, cap⟩ = true ∧
      plan.price = dagBackendCost spec plan.graph ∧
      plan.rbrDelta = cutRbrDelta spec before plan.graph ∧
      validate n ops plan.graph links = true ∧
      emitGraph plan.graph = some plan.ops := by
  unfold compileArenaCuts at h
  split at h
  · rename_i scope
    split at h
    · contradiction
    · rename_i before links proj
      split at h
      · contradiction
      · rename_i mask cert search
        dsimp only at h
        split at h
        · contradiction
        · rename_i target emit
          split at h
          · rename_i checked
            cases h
            rw [Bool.and_eq_true] at checked
            refine ⟨scope, checked.2, rfl, before, links, proj, ?_, rfl,
              cert.checked, rfl, rfl, checked.1, emit⟩
            rw [search]; rfl
          · contradiction
  · contradiction

/-- The price accounts for precisely the definitions in the actual tape.
The remaining instructions are all the original root tests. -/
theorem compileArenaCuts_price {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan) :
    plan.ops.length = plan.nodes + plan.outputs.length ∧
      plan.price = priceMetricsForBackend spec (dagCircuitMetrics plan.graph)
        (plan.ops.length - plan.outputs.length) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, price, _, _, emit⟩ := compileArenaCuts_checked h
  have len := emitGraph_length emit
  refine ⟨len, ?_⟩
  rw [len, Plan.outputs, Nat.add_sub_cancel]
  exact price

/-- A certified search on a projected program never fails the subsequent
translation checks. In particular there is no condition on assertion order. -/
theorem compileArenaCuts_of_search {arity cap width peak : Nat} {ops : List Op}
    {spec : ProofBackendSpec} {d : PolDag UInt64} {links : Links} {mask : List Bool}
    (scope : checkVProgWellScoped arity ops = true) (capacity : 2 * ops.length < 2147483648)
    (proj : projectSource ops = some (d,links))
    (found : (searchMinBackendCostCuts d cap width true spec).summary? = some (mask,peak)) :
    ∃ plan, compileArenaCuts arity ops cap width spec = .ok plan ∧
      plan.graph = applyCutMask d mask ∧ plan.mask = mask ∧ plan.peak = peak := by
  obtain ⟨_,_,pr,all⟩ := projectSource_complete arity ops scope capacity
  cases Option.some.inj (pr.symm.trans proj)
  obtain ⟨valid, target, emit, safe⟩ := all mask
  rw [compileArenaCuts, ite_eq_left scope, proj]
  dsimp only
  cases h : searchMinBackendCostCuts d cap width true spec with
  | unknown _ => rw [h] at found; cases found
  | verifiedCandidate m cert =>
    rw [h] at found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found : (m,cert.peak) = (mask,peak))
    simp only [emit, valid, safe, Bool.and_self, ↓reduceIte]
    exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- Projection exists by scope and capacity alone. A feasible placement
covering the outputs and a sufficient live width on that projection
guarantee a plan. Neither a successful search nor replay is assumed. -/
theorem compileArenaCuts_complete {arity cap width : Nat} {ops : List Op}
    (spec : ProofBackendSpec) (scope : checkVProgWellScoped arity ops = true)
    (capacity : 2 * ops.length < 2147483648)
    (feasible : ∀ d links, projectSource ops = some (d,links) →
      frontierWidth d true ≤ width ∧ ∃ mask,
        checkCutFeasible d (applyCutMask d mask) ⟨mask,cap⟩ = true ∧
        outputsCovered true d.outputs mask = true) :
    ∃ plan, compileArenaCuts arity ops cap width spec = .ok plan := by
  obtain ⟨d,ls,pr,_⟩ := projectSource_complete arity ops scope capacity
  obtain ⟨fits,other,valid,outputs⟩ := feasible d ls pr
  obtain ⟨mask,cert,found⟩ :=
    searchMinBackendCostCuts_complete d cap width true spec other valid outputs fits
  have result : (searchMinBackendCostCuts d cap width true spec).summary? = some (mask,cert.peak) := by
    rw [found]; rfl
  obtain ⟨p,h,_⟩ := compileArenaCuts_of_search scope capacity pr result
  exact ⟨p,h⟩

private theorem fresh_node (a : HomoiconicArena) (node : ArenaNode24)
    (fresh : node ∉ a.nodes) (closed : a.NodeClosedIn node)
    (room : a.nodes.size + 1 < 2147483648) :
    ∃ b h, a.internNode24? node = some (b,h) ∧ b.nodes = a.nodes.push node ∧
      h.toNat = a.nodes.size := by
  refine ⟨(a.internNode24 node).1,(a.internNode24 node).2,
    (a.internNode24?_spec _ _).mpr ⟨⟨closed,room⟩,rfl⟩,
    a.internNode24_nodes_of_fresh node fresh, ?_⟩
  unfold HomoiconicArena.internNode24
  dsimp only
  split
  · next i hit =>
    exact False.elim (fresh (Array.mem_of_getElem? (a.findExactAux_some _ _ _ hit).2))
  · unfold CamHandle.ofNat CamHandle.toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem define_hit (b : Build) (node : ArenaNode24) {a : HomoiconicArena} {h : CamHandle}
    {i : Nat} (hit : b.arena.internNode24? node = some (a,h)) (index : h.toNat = i) :
    define b node 0 = some ⟨a,b.handles.push i,b.links.push (i,0),b.roots⟩ := by
  rw [define, hit]
  simp only [Bind.bind, Option.bind, index]
  rfl

private theorem projected {ops : List Op} {b : Build} {ns : List Node}
    (built : ops.foldlM intern {} = some b) (decoded : b.arena.nodes.toList.mapM project = some ns) :
    projectSource ops = some (⟨ns,b.roots.toList⟩, b.links.toList) := by
  rw [projectSource, built]
  simp only [Bind.bind, Option.bind, decoded]
  rfl

private theorem input_step (b : Build) (i : Nat) :
    intern b (.loadInput i) = define b (.bvar i) 0 := rfl

private theorem literal_step (b : Build) (q : UInt64) :
    intern b (.loadConst q) = define b (literal q) 0 := rfl

private theorem scale_step (b : Build) (q : UInt64) {j i : Nat}
    (atJ : b.handles[j]? = some i) : intern b (.scaleWire q j) = define b (scale q i) 0 := by
  simp only [intern, atJ]
  rfl

private theorem fold_step {a b c : Build} {op : Op} {ops : List Op}
    (one : intern a op = some b) (more : ops.foldlM intern b = some c) :
    (op :: ops).foldlM intern a = some c := by
  rw [List.foldlM_cons, one]
  exact more

private theorem scale_projection (q : UInt64) :
    projectSource [.loadConst q, .assertZero 0, .loadInput 0, .scaleWire q 1, .assertZero 2] =
      some (⟨[⟨.const q,.neg⟩, ⟨.input 0,.neg⟩, ⟨.scale q 1,.neg⟩], [0,2]⟩, [(0,0),(1,0),(2,0)]) := by
    obtain ⟨a,x,hx,na,ix⟩ := fresh_node .empty (literal q)
      (by simp [HomoiconicArena.empty]) ⟨rfl, by simp⟩ (by decide)
    change x.toNat = 0 at ix
    obtain ⟨b,y,hy,nb,iy⟩ := fresh_node a (.bvar 0)
      (by simp [na,HomoiconicArena.empty,literal]) trivial (by rw [na, Array.size_push]; decide)
    rw [na] at iy nb
    change y.toNat = 1 at iy
    obtain ⟨c,z,hz,nc,iz⟩ := fresh_node b (scale q 1)
      (by simp [nb,HomoiconicArena.empty,literal,scale])
      ⟨rfl, by rw [nb]; simp [HomoiconicArena.empty]⟩ (by rw [nb, Array.size_push, Array.size_push]; decide)
    rw [nb] at nc iz
    change z.toNat = 2 at iz
    let first : Build := ⟨a,#[0],#[(0,0)],#[]⟩
    let tested : Build := {first with roots := #[0]}
    let second : Build := ⟨b,#[0,1],#[(0,0),(1,0)],#[0]⟩
    let third : Build := ⟨c,#[0,1,2],#[(0,0),(1,0),(2,0)],#[0]⟩
    let done : Build := {third with roots := #[0,2]}
    have one : intern {} (.loadConst q) = some first :=
      (literal_step {} q).trans (define_hit {} (literal q) hx ix)
    have two : intern tested (.loadInput 0) = some second :=
      (input_step tested 0).trans (define_hit tested (.bvar 0) hy iy)
    have three : intern second (.scaleWire q 1) = some third :=
      (scale_step second q (i := 1) (j := 1) rfl).trans (define_hit second (scale q 1) hz iz)
    have built : [VOp.loadConst q, .assertZero 0, .loadInput 0, .scaleWire q 1, .assertZero 2].foldlM
        intern {} = some done := by
      have c1 : intern first (.assertZero 0) = some tested := rfl
      have c2 : intern third (.assertZero 2) = some done := rfl
      exact fold_step one (fold_step c1 (fold_step two (fold_step three
        (fold_step c2 (ops := []) rfl))))
    have dec : done.arena.nodes.toList.mapM project =
        some [⟨.const q,.neg⟩, ⟨.input 0,.neg⟩, ⟨.scale q 1,.neg⟩] := by
      change c.nodes.toList.mapM project = _
      rw [nc]
      rfl
    exact projected built dec

private theorem two_roots {m : List Bool} (first : listGetD m 0 false = true)
    (last : listGetD m 2 false = true) :
    ∃ b rest, m = true :: b :: true :: rest := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c,rest⟩⟩⟩
  · contradiction
  · contradiction
  · contradiction
  · change a = true at first
    change c = true at last
    exact ⟨b,rest,by rw [first,last]⟩

/-- The asserted constant and the coefficient may coincide at any bit
pattern. The scale has just one incoming edge, so the constant's mandatory
commitment cannot raise the scale's degree. -/
theorem compileArenaCuts_scale (q : UInt64) :
    let ops : List Op := [.loadConst q, .assertZero 0, .loadInput 0, .scaleWire q 1, .assertZero 2]
    ∃ plan, compileArenaCuts 1 ops 1 6 = .ok plan ∧ plan.ops = ops ∧ plan.price = 57 := by
  intro ops
  let d : PolDag UInt64 := ⟨[⟨.const q,.neg⟩, ⟨.input 0,.neg⟩, ⟨.scale q 1,.neg⟩], [0,2]⟩
  let links : Links := [(0,0),(1,0),(2,0)]
  have pr : projectSource ops = some (d,links) := by
    exact scale_projection q
  let mask := [true,false,true]
  have checked : checkCutFeasible d (applyCutMask d mask) ⟨mask,1⟩ = true := by
    rw [checkCutFeasible, erasePol_applyCutMask, beq_self_eq_true]
    rfl
  have width : frontierWidth d true ≤ 6 := by
    have h : frontierWidth d true = 0 := rfl
    rw [h]; exact Nat.zero_le _
  obtain ⟨p,h⟩ := compileArenaCuts_complete (arity := 1) (ops := ops) (cap := 1)
    (width := 6) defaultBinPcsSpec rfl (by change 2 * 5 < _; decide) (by
      intro before ls equiv
      cases Option.some.inj (pr.symm.trans equiv)
      exact ⟨width,mask,checked,rfl⟩)
  obtain ⟨_,_,_,before,ls,eq,found,graph,_,price,_,_,emit⟩ := compileArenaCuts_checked h
  cases Option.some.inj (pr.symm.trans eq)
  have out := (searchMinBackendCostCuts_checked 6 found).2 rfl
  have low := searchMinBackendCostCuts_optimal d 1 6 true defaultBinPcsSpec _ _ found mask checked rfl
  obtain ⟨b,rest,m⟩ := two_roots (out 0 (by simp [d])) (out 2 (by simp [d]))
  rw [graph, m] at emit price
  rw [m] at low
  cases b with
  | false => exact ⟨p,h,Option.some.inj emit.symm,price⟩
  | true => exact False.elim (of_decide_eq_false rfl low)

theorem compileArenaCuts_scale_witness :
    ∃ plan, compileArenaCuts 1 [.loadConst 0,.assertZero 0,.loadInput 0,.scaleWire 0 1,
      .assertZero 2] 1 6 = .ok plan ∧ plan.ops.length = 5 ∧ plan.price = 57 := by
  obtain ⟨p,h,ops,price⟩ := compileArenaCuts_scale 0
  exact ⟨p,h,by rw [ops]; rfl,price⟩

/-- A repeated definition with two non-adjacent uses as an output.
Both tests now run immediately after the shared load. -/
theorem inline_checks_share :
    let source : List Op := [.loadInput 0,.assertZero 0,.loadInput 0,.addWires 0 1,
      .assertZero 2,.assertZero 1]
    let d : PolDag UInt64 := ⟨[⟨.input 0,.pos⟩,⟨.add 0 0,.pos⟩],[0,1,0]⟩
    validate 1 source d [(0,0),(0,0),(1,0)] = true ∧
      emitGraph d = some [.loadInput 0,.assertZero 0,.assertZero 0,.addWires 0 0,.assertZero 1] :=
  ⟨rfl,rfl⟩

/-- Wires read as data by a definition, including both arms of a selector. -/
@[expose] def dataReads : PolNodeOp UInt64 → List Nat
  | .add i j | .sub i j | .mul i j | .mux _ i j => [i, j]
  | .scale _ i => [i]
  | .input _ | .const _ => []

/-- A mux names its selector by a port index, not by a wire, so the value of
the arena node at that handle never decides the branch. Accept only a handle
naming an input leaf that no definition, data arm or root reads: its word slot
then carries no value that could disagree with the Boolean valuation. -/
@[expose] def selectorPorts (d : PolDag UInt64) : Bool :=
  let data := d.outputs ++ d.nodes.flatMap (fun nd => dataReads nd.op)
  d.nodes.all fun nd => match nd.op with
    | .mux k _ _ =>
      (match d.nodes[k]? with
        | some ⟨.input _, _⟩ => true
        | _ => false) && !data.contains k
    | _ => true

/-- Native arena selectors name external Boolean ports by the first
child's handle, which must be a dedicated input leaf (selectorPorts). The
cut graph retains those ports. Only the VOp target specializes them, since
its instruction set is purely arithmetic. -/
@[expose] def compileGuardedArena (a : HomoiconicArena) (roots : List Nat) (g : Nat → Bool)
    (arity cap width : Nat) (spec : ProofBackendSpec := defaultBinPcsSpec) : Option Plan := do
  guard a.checkHomoiconicArenaValid
  let ns ← a.nodes.toList.mapM project
  let before : PolDag UInt64 := ⟨ns, roots⟩
  guard (selectorPorts before)
  let (mask, peak) ← (searchMinBackendCostCuts before cap width true spec).summary?
  let after := applyCutMask before mask
  let target ← emitGraph after (some g)
  guard (checkVProgWellScoped arity target)
  return ⟨target, after, mask, dagBackendCost spec after, peak,
    mask.countP id, cutRbrDelta spec before after⟩

theorem compileGuardedArena_sound {a : HomoiconicArena} {roots : List Nat} {g : Nat → Bool}
    {arity cap width : Nat} {spec : ProofBackendSpec} {p : Plan}
    (ok : compileGuardedArena a roots g arity cap width spec = some p) :
    a.Valid ∧ checkVProgWellScoped arity p.ops = true ∧
      ∃ ns, a.nodes.toList.mapM project = some ns ∧
        selectorPorts ⟨ns,roots⟩ = true ∧
        checkCutFeasible ⟨ns,roots⟩ p.graph ⟨p.mask,cap⟩ = true ∧
        ∀ xs, (evalVProg u64RingModel xs p.ops).2 =
          (evalPolDag u64RingModel (vTapeGet u64RingModel xs) g ⟨ns,roots⟩).all
            (fun w => decide (w = u64RingModel.zero)) := by
  unfold compileGuardedArena at ok
  obtain ⟨_, valid, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ns, projected, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, ports, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask, peak⟩, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨target, emitted, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, safe, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨(a.checkHomoiconicArenaValid_iff).mp ?_, ?_, ns, projected, ?_,
    (searchMinBackendCostCuts_checked width found).1, ?_⟩
  · cases h : a.checkHomoiconicArenaValid <;> simp [guard, h] at valid ⊢
  · change checkVProgWellScoped arity target = true
    cases h : checkVProgWellScoped arity target <;> simp [guard, h] at safe ⊢
  · cases h : selectorPorts ⟨ns, roots⟩ <;> simp [guard, h] at ports ⊢
  · intro xs
    have run := emitGraph_verdict _ _ emitted xs
    rw [evalPolDag_of_erasePol_eq u64RingModel (erasePol_applyCutMask _ mask).symm] at run
    exact run

theorem gamma_replay_witness (g : Nat → Bool) :
    let d : PolDag UInt64 :=
      ⟨[⟨.input 0,.neg⟩,⟨.input 1,.neg⟩,⟨.mux 1 0 1,.neg⟩],[2]⟩
    project (.opNode (.gammaMux true) [(0,1),(0,0),(0,1)]) = some ⟨.mux 1 0 1,.neg⟩ ∧
      emitGraph d (some g) = some [.loadInput 0,.loadInput 1,
        .scaleWire 1 (if g 1 then 0 else 1),.assertZero 2] ∧
      emitGraph d = none := ⟨rfl,rfl,rfl⟩

/-- compileGuardedArena refuses the replay witness above, whose selector
wire is also the else-arm datum, as well as a selector naming an arithmetic
node or a root. A selector on its own unread input leaf is accepted. -/
theorem selectorPorts_regressions :
    selectorPorts ⟨[⟨.input 0,.neg⟩,⟨.input 1,.neg⟩,⟨.mux 1 0 1,.neg⟩],[2]⟩ = false ∧
    selectorPorts ⟨[⟨.input 0,.neg⟩,⟨.input 1,.neg⟩,⟨.add 0 0,.neg⟩,
      ⟨.mux 2 0 1,.neg⟩],[3]⟩ = false ∧
    selectorPorts ⟨[⟨.input 0,.neg⟩,⟨.input 1,.neg⟩,⟨.mux 1 0 0,.neg⟩],[1,2]⟩ = false ∧
    selectorPorts ⟨[⟨.input 0,.neg⟩,⟨.input 1,.neg⟩,⟨.input 2,.neg⟩,
      ⟨.mux 2 0 1,.neg⟩],[3]⟩ = true := by
  decide

/-- The quoted backend price is globally minimal on the shared arena DAG.
This includes candidates that increase the cell count to reduce degree. -/
theorem compileArenaCuts_optimal {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan) :
    ∃ before links, projectSource ops = some (before, links) ∧
      ∀ mask, checkCutFeasible before (applyCutMask before mask) ⟨mask, cap⟩ = true →
        outputsCovered true before.outputs mask = true →
        plan.price ≤ dagBackendCost spec (applyCutMask before mask) := by
  obtain ⟨_, _, _, before, links, projected, found, graph, _, price, _⟩ :=
    compileArenaCuts_checked h
  refine ⟨before, links, projected, ?_⟩
  rw [price, graph]
  exact searchMinBackendCostCuts_optimal before cap width true spec _ _ found

/-- Reinterpret coefficients after interning. No word arithmetic can fold
a field-valued expression. Only the zero literal used in unary negation
must map to the target's zero. -/
theorem compileArenaCuts_mapped {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    {R : Type} [DecidableEq R] (C : CommRingModel R) (f : UInt64 → R)
    (zero : f 0 = C.zero) (xs : List R) :
    (evalVProg C xs (plan.ops.map (mapOp f))).2 = (evalVProg C xs (ops.map (mapOp f))).2 := by
  obtain ⟨_, _, _, _, links, _, _, _, _, _, _, valid, emit⟩ := compileArenaCuts_checked h
  exact validate_mapped C f zero n _ _ _ links valid emit xs

theorem compileArenaCuts_sound {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    (xs : List UInt64) :
    (evalVProg u64RingModel xs plan.ops).2 = (evalVProg u64RingModel xs ops).2 := by
  have same : mapOp (id : UInt64 → UInt64) = id := by funext op; cases op <;> rfl
  simpa only [same, List.map_id] using compileArenaCuts_mapped h u64RingModel id rfl xs

open CutAssign.Lower

/-- Concrete execution of the Core consumer agrees with the same residuals
as the CLI kernels. A malformed projection cannot hide behind vacuous
success of the zero-test fold because replay checks every assertion. -/
theorem compileArenaCuts_core {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    (xs : List UInt64) (st : MachineState) :
    let term := lowerCutAssign wordSig () 0 plan.graph ⟨plan.mask, cap⟩
    let φ := inputs wordSig () (ports plan.graph.nodes)
      (vTapeGet u64RingModel xs) (fun _ => false)
    (costStaticCircuit term).committedCells = plan.committedCells ∧
      ((outcomeVal (evalSem φ .nil st term).1).map (unpack wordSig () plan.graph.outputs)).map
        (fun (roots : List UInt64) => roots.all (fun x => decide (x = u64RingModel.zero))) =
      some (evalVProg u64RingModel xs ops).2 := by
  obtain ⟨_, _, cells, before, links, _, _, _, feasible, _, _, valid, emit⟩ :=
    compileArenaCuts_checked h
  letI : DecidableEq (wordSig.Carrier ()) := wordSig.decEqCarrier ()
  have lower := checkCutFeasible_lower_sound wordSig () 0 before plan.graph
    ⟨plan.mask, cap⟩ feasible
  refine ⟨lower.1.trans cells.symm, ?_⟩
  have agree := validate_mapped u64RingModel id rfl n ops plan.ops plan.graph links valid emit xs
  have same : mapOp (id : UInt64 → UInt64) = id := by funext op; cases op <;> rfl
  simp only [same, List.map_id] at agree
  erw [lowerCutAssign_evalSem wordSig () 0 plan.graph ⟨plan.mask, cap⟩
    (vTapeGet u64RingModel xs) (fun _ => false) st,
    ← agree, emitGraph_verdict plan.graph _ emit]
  rfl

end Aurora.Rewrite.ArenaCuts
end
