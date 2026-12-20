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
A final choice retains the source schedule when interning cannot shorten it
or moving assertions could extend live intervals.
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

@[expose] def withLiteral (b : Build) (k : UInt64) (op : BinPrim64) (i : Nat) :
    Option Build := do
  let (a, aux) ← b.arena.internNode24? (literal k)
  define { b with arena := a } (binary op aux.toNat (← b.handles[i]?)) aux.toNat

@[expose] def intern (b : Build) (op : Op) : Option Build := do
  let h := b.handles
  match op with
  | .loadInput i => define b (.bvar i false)
  | .loadConst k => define b (literal k)
  | .addWires i j => define b (binary .add (← h[i]?) (← h[j]?))
  | .subWires i j => define b (binary .sub (← h[i]?) (← h[j]?))
  | .mulWires i j => define b (binary .mul (← h[i]?) (← h[j]?))
  | .negWire i => withLiteral b 0 .sub i
  | .scaleWire k i => withLiteral b k .mul i
  | .assertZero i => return { b with roots := b.roots.push (← h[i]?) }

@[expose] def project (node : ArenaNode24) : Option Node := do
  let op ← Aurora.Surface.Core.wordNodeOp node
  let o : PolNodeOp UInt64 ← match op with
    | .loadInput i => some (.input i)
    | .loadConst k => some (.const k)
    | .addWires i j => some (.add i j)
    | .subWires i j => some (.sub i j)
    | .mulWires i j => some (.mul i j)
    | .assertZero _ | .negWire _ | .scaleWire .. => none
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
  cases op <;> simp only [intern, withLiteral] at h
  · exact defineValid v a h
  · exact defineValid v a h
  all_goals
    obtain ⟨x, hit, h⟩ := Option.bind_eq_some_iff.mp h
    first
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

/-- A check between two definitions can release its operands immediately.
Only sink checks when they were already a suffix, and only when interning
strictly decreases the number of instructions. -/
@[expose] def earlyCheck : List Op → Bool
  | [] => false
  | .assertZero _ :: rest =>
    rest.any fun op => match op with
      | .assertZero _ => false
      | .loadInput _ | .loadConst _ | .negWire _ | .scaleWire .. |
        .addWires .. | .subWires .. | .mulWires .. => true
  | _ :: rest => earlyCheck rest

@[expose] def choose (source shared : List Op) : List Op :=
  if earlyCheck source || decide (source.length ≤ shared.length) then source else shared

theorem preserve_early_checks (source shared : List Op) (h : earlyCheck source = true) :
    choose source shared = source := by
  simp only [choose, h, Bool.true_or, ↓reduceIte]

/-- The 513 reads have disjoint lifetimes. Moving the assertions to the
end of the tape would keep them all simultaneously live. -/
theorem alternating_checks_keep_order (shared : List Op) :
    let source : List Op := (List.range 513).flatMap fun i => [.loadInput i, .assertZero i]
    choose source shared = source := by
  intro source
  apply preserve_early_checks
  decide +kernel

/-- The two generated consumers share the selected DAG. The arithmetic
consumer can retain a cheaper or less demanding source schedule. The Core
binder count is computed directly from the checked mask. Its equality with
the cost of the emitted term is proved below, outside the runtime path. -/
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
            .ok ⟨choose ops target, after, mask, dagBackendCost spec after, cert.peak, mask.countP id,
              cutRbrDelta spec before after⟩
          else .error "arena, commitment or wire replay failed"
  else .error "ill-scoped verifier"

/-- The published target and the selected cut plan come from the same
projection, including the final schedule choice and exact commitment count. -/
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
      ∃ shared, emitGraph plan.graph = some shared ∧ plan.ops = choose ops shared := by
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
            refine ⟨scope, ?_, rfl, before, links, proj, ?_, rfl,
              cert.checked, rfl, rfl, checked.1, target, emit, rfl⟩
            · change checkVProgWellScoped n (choose ops target) = true
              unfold choose
              split <;> first | exact scope | exact checked.2
            · rw [search]; rfl
          · contradiction
  · contradiction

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
  obtain ⟨_, _, _, _, links, _, _, _, _, _, _, valid, shared, emit, chosen⟩ := compileArenaCuts_checked h
  rw [chosen]
  unfold choose
  split
  · rfl
  · exact validate_mapped C f zero n _ _ _ links valid emit xs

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
  obtain ⟨_, _, cells, before, links, _, _, _, feasible, _, _, valid, shared, emit, _⟩ :=
    compileArenaCuts_checked h
  letI : DecidableEq (wordSig.Carrier ()) := wordSig.decEqCarrier ()
  have lower := checkCutFeasible_lower_sound wordSig () 0 before plan.graph
    ⟨plan.mask, cap⟩ feasible
  refine ⟨lower.1.trans cells.symm, ?_⟩
  have agree := validate_mapped u64RingModel id rfl n ops shared plan.graph links valid emit xs
  have same : mapOp (id : UInt64 → UInt64) = id := by funext op; cases op <;> rfl
  simp only [same, List.map_id] at agree
  erw [lowerCutAssign_evalSem wordSig () 0 plan.graph ⟨plan.mask, cap⟩
    (vTapeGet u64RingModel xs) (fun _ => false) st,
    ← agree, emitGraph_verdict plan.graph _ emit]
  rfl

end Aurora.Rewrite.ArenaCuts
end
