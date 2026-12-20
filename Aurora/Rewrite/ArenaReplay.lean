module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutAssign
public import Aurora.Target.TwoStratumReceiver

/-!
# Translation validation for arithmetic arena sharing

Recheck every source definition against the actual interned DAG. The witness
records its new handle and, for a unary operation, the handle of the extra
literal. It may map many old definitions to one slot. Assertions consume the
ordered list of roots without changing the wire numbering.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.ArenaCuts
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Rewrite.CutAssign

/-- The native target uses wrapping arithmetic throughout its Core term. -/
@[expose] def wordSig : AlgSig where
  Regime := Unit
  decEqRegime := inferInstance
  Carrier _ := UInt64
  ring _ := u64RingModel
  decEqCarrier _ := inferInstance
  encodeWords _ k := [k]

abbrev Node := PolNode UInt64
abbrev Op := VOp UInt64

/-- No constant folding takes place at the word-to-ring boundary.
A field-valued caller can use the UInt64 payloads as constant pool indices. -/
@[expose] def mapOp {S R : Type} (f : S → R) : VOp S → VOp R
  | .loadInput i => .loadInput i
  | .loadConst k => .loadConst (f k)
  | .addWires i j => .addWires i j
  | .subWires i j => .subWires i j
  | .mulWires i j => .mulWires i j
  | .negWire i => .negWire i
  | .scaleWire k i => .scaleWire (f k) i
  | .assertZero i => .assertZero i

/-- An arithmetic verifier cannot contain a free selector port. -/
@[expose] def instruction (n : Node) : Option Op :=
  match n.op with
  | .input i => some (.loadInput i)
  | .const k => some (.loadConst k)
  | .add i j => some (.addWires i j)
  | .sub i j => some (.subWires i j)
  | .mul i j => some (.mulWires i j)
  | .scale c i => some (.scaleWire c i)
  | .mux .. => none

@[expose] def emitGraph (d : PolDag UInt64) : Option (List Op) := do
  let defs ← d.nodes.mapM instruction
  return defs ++ d.outputs.map VOp.assertZero

/-- A checked source map records one pair per definition, including shared
definitions. The auxiliary handle is used for the scalar in k*x or 0-x. -/
abbrev Links := List (Nat × Nat)

@[expose] def redirects (table : Array (PolNodeOp UInt64)) (a : Array Nat)
    (dst aux : Nat) (op : Op) : Bool :=
  let atDst := table[dst]?
  let read := fun i => a.getD i 0
  match op with
  | .loadConst c => decide (atDst = some (.const c))
  | .loadInput i => decide (atDst = some (.input i))
  | .addWires i j => decide (atDst = some (.add (read i) (read j)))
  | .subWires i j => decide (atDst = some (.sub (read i) (read j)))
  | .mulWires i j => decide (atDst = some (.mul (read i) (read j)))
  | .negWire i =>
    decide (table[aux]? = some (.const 0)) && decide (atDst = some (.sub aux (read i)))
  | .scaleWire k i =>
    decide (table[aux]? = some (.const k)) && decide (atDst = some (.mul aux (read i)))
  | .assertZero _ => false

@[expose] def replay (arity : Nat) (table : Array (PolNodeOp UInt64)) (a : Array Nat) :
    List Op → Links → List Nat → Bool
  | [], links, roots => links.isEmpty && roots.isEmpty
  | op :: rest, links, roots =>
    vopReadsInScope arity a.size op &&
    match op with
    | .assertZero i => match roots with
      | j :: js => decide (a.getD i 0 = j) && replay arity table a rest links js
      | [] => false
    | _ => match links with
      | (dst, aux) :: more =>
        redirects table a dst aux op && replay arity table (a.push dst) rest more roots
      | [] => false

@[expose] def validate (arity : Nat) (source : List Op) (d : PolDag UInt64) (links : Links) : Bool :=
  d.isWellScoped && replay arity (erasePol d).1.toArray #[] source links d.outputs

section
variable {R : Type} (C : Aurora.Prelude.CommRingModel R) (f : UInt64 → R)

private def transport : PolNodeOp UInt64 → PolNodeOp R
  | .const k => .const (f k)
  | .input i => .input i
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .scale k i => .scale (f k) i
  | .mux i j k => .mux i j k

private abbrev read (a : Array R) := fun i => a.getD i C.zero
private abbrev env (xs : List R) := vTapeGet C xs
private abbrev value (xs : List R) (vs : Array R) (op : PolNodeOp UInt64) :=
  evalNodeOp C (env C xs) (fun _ => false) (read C vs) (transport f op)
private abbrev sweep (xs : List R) (vs : Array R) (ns : List Node) :=
  evalDagArray C (env C xs) (fun _ => false) vs
    (ns.map (fun nd => ⟨transport f nd.op, nd.pol⟩))

private theorem array_read (vs : Array R) (i : Nat) :
    vTapeGet C vs.toList i = read C vs i := by
  simp only [vTapeGet, read, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  cases vs[i]? <;> rfl

private theorem prefix_stable (xs : List R) (ns : List Node)
    (vs : Array R) (i : Nat) (hi : i < vs.size) :
    read C (sweep C f xs vs ns) i = read C vs i := by
  induction ns generalizing vs with
  | nil => rfl
  | cons n ns ih =>
    change read C (sweep C f xs (vs.push (value C f xs vs n.op)) ns) i = _
    rw [ih _ (Nat.lt_trans hi (by rw [Array.size_push]; exact Nat.lt_succ_self _))]
    simp [read, Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

private theorem sweep_eq (xs : List R) (ns : List Node) (vs : Array R)
    (scope : nodesWellScopedFrom vs.size ns = true)
    (i : Nat) (op : PolNodeOp UInt64) (atNode : (ns.map PolNode.op)[i]? = some op) :
    let done := sweep C f xs vs ns
    read C done (vs.size + i) = value C f xs done op := by
  induction ns generalizing vs i with
  | nil => simp at atNode
  | cons n ns ih =>
    have both := Bool.and_eq_true_iff.mp scope
    let vs' := vs.push (value C f xs vs n.op)
    have size : vs'.size = vs.size + 1 := Array.size_push _
    have sc : nodesWellScopedFrom vs'.size ns = true := by rw [size]; exact both.2
    change read C (sweep C f xs vs' ns) (vs.size + i) = value C f xs (sweep C f xs vs' ns) op
    cases i with
    | succ i =>
      have recEq := ih vs' sc i atNode
      rw [Nat.add_comm i 1, ← Nat.add_assoc, ← size]
      exact recEq
    | zero =>
      have eq : n.op = op := Option.some.inj atNode
      subst op
      have stable (j : Nat) (hj : j < vs.size) :
          read C (sweep C f xs vs' ns) j = read C vs j :=
        prefix_stable C f xs (n :: ns) vs j hj
      rw [Nat.add_zero, prefix_stable C f _ _ _ _ (by rw [size]; exact Nat.lt_succ_self _)]
      have here : read C vs' vs.size = value C f xs vs n.op := by simp [vs', read, Array.getD]
      rw [here]
      have valid := both.1
      cases h : n.op <;> rw [h] at valid <;>
        simp only [opWellScopedAt, decide_eq_true_eq] at valid
      · rfl
      · rfl
      · simp only [value, transport, evalNodeOp, stable _ valid.1, stable _ valid.2]
      · simp only [value, transport, evalNodeOp, stable _ valid.1, stable _ valid.2]
      · simp only [value, transport, evalNodeOp, stable _ valid]
      · simp only [value, transport, evalNodeOp, stable _ valid.1, stable _ valid.2]
      · simp only [value, transport, evalNodeOp, stable _ valid.1, stable _ valid.2]

variable [DecidableEq R]

private theorem emit_step (xs : List R) (vs : Array R) (n : Node) (op : Op)
    (h : instruction n = some op) :
    evalVOp C xs (vs.toList, true) (mapOp f op) =
      ((vs.push (value C f xs vs n.op)).toList, true) := by
  unfold instruction at h
  cases nop : n.op <;> rw [nop] at h <;> cases h <;> simp only [mapOp, evalVOp, Array.toList_push, value, transport, evalNodeOp, array_read] <;> rfl

private theorem emit_defs (xs : List R) (ns : List Node) (vs : Array R)
    (ops : List Op) (h : ns.mapM instruction = some ops) :
    (ops.map (mapOp f)).foldl (evalVOp C xs) (vs.toList, true) =
      ((sweep C f xs vs ns).toList, true) := by
  induction ns generalizing ops vs with
  | nil => change some [] = some ops at h; cases h; rfl
  | cons n ns ih =>
    rw [List.mapM_cons] at h
    obtain ⟨op, a, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, b, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.map_cons, List.foldl_cons, emit_step C f _ _ _ _ a, ih _ _ b]
    rfl

private def checks (vs : Array R) (roots : List Nat) (ok : Bool) : Bool :=
  roots.foldl (fun yes i => yes && decide (read C vs i = C.zero)) ok

private theorem emit_checks (xs : List R) (vs : Array R) (roots : List Nat)
    (ok : Bool) :
    ((roots.map VOp.assertZero).foldl (evalVOp C xs) (vs.toList, ok)).2 =
      checks C vs roots ok := by
  induction roots generalizing ok with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons, List.foldl_cons, evalVOp, array_read, ih]
    rfl

private abbrev mapped (vs : Array R) (a : Array Nat) := a.toList.map (read C vs)

omit [DecidableEq R] in
private theorem read_mapped (vs : Array R) (a : Array Nat) (i : Nat) (hi : i < a.size) :
    vTapeGet C (mapped C vs a) i = read C vs (a.getD i 0) := by
  simp [mapped, vTapeGet, Array.getD, hi]

variable (zero : f 0 = C.zero)
include zero

private theorem redirect_eq (xs : List R) (vs : Array R)
    (table : Array (PolNodeOp UInt64)) (a : Array Nat) (dst aux arity : Nat)
    (eq : ∀ i op, table[i]? = some op → read C vs i = value C f xs vs op)
    (ok : Bool) (op : Op) (sc : vopReadsInScope arity a.size op = true)
    (h : redirects table a dst aux op = true) :
    evalVOp C xs (mapped C vs a, ok) (mapOp f op) = (mapped C vs (a.push dst), ok) := by
  have pushed : mapped C vs (a.push dst) = mapped C vs a ++ [read C vs dst] := by simp [mapped]
  rw [pushed]
  cases op <;>
    simp only [vopReadsInScope, Bool.and_eq_true, decide_eq_true_eq, redirects] at h sc
  · rw [eq _ _ h]; rfl
  · rw [eq _ _ h]; rfl
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc.1, read_mapped C _ _ _ sc.2, eq _ _ h]; rfl
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc.1, read_mapped C _ _ _ sc.2, eq _ _ h]; rfl
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc.1, read_mapped C _ _ _ sc.2, eq _ _ h]; rfl
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc, eq _ _ h.2]
    simp only [value, transport, evalNodeOp, eq _ _ h.1]
    rw [zero, C.zero_add]
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc, eq _ _ h.2]
    simp only [value, transport, evalNodeOp, eq _ _ h.1]
  · contradiction

private theorem replay_eq (xs : List R) (vs : Array R)
    (table : Array (PolNodeOp UInt64)) (arity : Nat)
    (eq : ∀ i op, table[i]? = some op → read C vs i = value C f xs vs op)
    (ops : List Op) (a : Array Nat) (ok : Bool) (links : Links) (roots : List Nat)
    (h : replay arity table a ops links roots = true) :
    ((ops.map (mapOp f)).foldl (evalVOp C xs) (mapped C vs a, ok)).2 = checks C vs roots ok := by
  induction ops generalizing a ok links roots with
  | nil =>
    simp only [replay, Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.2]; rfl
  | cons op ops ih =>
    rw [replay.eq_def, Bool.and_eq_true] at h
    obtain ⟨sc, h⟩ := h
    rw [List.map_cons, List.foldl_cons]
    split at h
    · rename_i i
      cases roots with
      | nil => contradiction
      | cons j js =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [mapOp, evalVOp, read_mapped C _ _ _ (of_decide_eq_true sc), h.1, ih a _ _ _ h.2]
        rfl
    · cases links with
      | nil => contradiction
      | cons pair more =>
        obtain ⟨dst, aux⟩ := pair
        simp only [Bool.and_eq_true] at h
        rw [redirect_eq C f zero _ _ _ _ _ _ _ eq ok op sc h.1]
        exact ih _ _ _ _ h.2

/-- Successful replay gives the same verdict for *every* input environment.
The lowered program may define fewer wires and test the roots later. -/
theorem validate_mapped (arity : Nat) (source target : List Op) (d : PolDag UInt64)
    (links : Links) (h : validate arity source d links = true) (emit : emitGraph d = some target)
    (xs : List R) :
    (evalVProg C xs (target.map (mapOp f))).2 = (evalVProg C xs (source.map (mapOp f))).2 := by
  simp only [validate, PolDag.isWellScoped, Bool.and_eq_true] at h
  unfold emitGraph at emit
  obtain ⟨defs, hdefs, emit⟩ := Option.bind_eq_some_iff.mp emit
  cases emit
  let vs := sweep C f xs #[] d.nodes
  have eq : ∀ i op, (erasePol d).1.toArray[i]? = some op → read C vs i = value C f xs vs op := by
    intro i op hi
    rw [List.getElem?_toArray] at hi
    simpa only [Array.size_empty, Nat.zero_add] using sweep_eq C f xs _ #[] h.1.1 i op hi
  have src := replay_eq C f zero xs vs _ _ eq source #[] true links _ h.2
  have tgt := emit_defs C f xs d.nodes #[] defs hdefs
  unfold evalVProg
  rw [List.map_append, List.foldl_append, List.map_map]
  have ht : mapOp f ∘ VOp.assertZero = VOp.assertZero := rfl
  rw [ht]
  change (defs.map (mapOp f)).foldl _ ([], true) = (vs.toList, true) at tgt
  rw [tgt, emit_checks]
  exact src.symm

omit zero in
private theorem checks_all (vs : Array R) (roots : List Nat) (ok : Bool) :
    checks C vs roots ok =
      (ok && (roots.map (read C vs)).all (fun w => decide (w = C.zero))) := by
  unfold checks
  induction roots generalizing ok with
  | nil => exact (Bool.and_true _).symm
  | cons i is ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.all_cons, Bool.and_assoc]

end

/-- The final root order includes every original assertion. The observable
verdict is the conjunction of all residual zero tests. -/
theorem emitGraph_verdict (d : PolDag UInt64) (target : List Op)
    (emit : emitGraph d = some target) (xs : List UInt64) :
    (evalVProg u64RingModel xs target).2 =
      (evalPolDag u64RingModel (vTapeGet u64RingModel xs) (fun _ => false) d).all
        (fun w => decide (w = u64RingModel.zero)) := by
  unfold emitGraph at emit
  obtain ⟨defs, hdefs, emit⟩ := Option.bind_eq_some_iff.mp emit
  cases emit
  have hd := emit_defs u64RingModel id xs d.nodes #[] defs hdefs
  have m : mapOp (id : UInt64 → UInt64) = id := by funext op; cases op <;> rfl
  have n : (fun nd : Node => (⟨transport id nd.op, nd.pol⟩ : Node)) = id := by
    funext nd
    rcases nd with ⟨op,pol⟩
    cases op <;> rfl
  simp only [sweep, n, m, List.map_id] at hd
  unfold evalVProg
  rw [List.foldl_append, hd, emit_checks, checks_all, Bool.true_and]
  rfl

/-- A valid CSE collapse with two identical assertion sites. Mutating an
input, redirecting the subtraction, or dropping a repeated assertion fails. -/
theorem replay_regressions :
    let src : List Op := [.loadInput 0, .assertZero 0, .loadInput 0,
      .subWires 1 0, .assertZero 2, .assertZero 0]
    let d : PolDag UInt64 := ⟨[⟨.input 0, .pos⟩, ⟨.sub 0 0, .pos⟩], [0,1,0]⟩
    let links := [(0,0),(0,0),(1,0)]
    validate 1 src d links = true ∧
    validate 1 src d [(0,0),(1,0),(1,0)] = false ∧
    validate 1 src {d with outputs := [0,1]} links = false ∧
    validate 1 src {d with outputs := [0,0,1]} links = false ∧
    validate 1 src {d with nodes := [⟨.input 1,.pos⟩, ⟨.sub 0 0,.pos⟩]} links = false ∧
    validate 1 src {d with nodes := [⟨.input 0,.pos⟩, ⟨.sub 0 1,.pos⟩]} links = false := by
  decide +kernel

/-- Check each source form on a nonidentity renaming. For unary forms,
changing either the helper literal or its destination must invalidate the
witness. Keep a constant and an input with the same numeral distinct. -/
theorem opcode_regressions :
    let table : Array (PolNodeOp UInt64) :=
      #[.input 1, .const 1, .const 0, .add 1 0, .sub 1 0, .mul 1 0, .sub 2 0, .mul 0 1]
    let ok := redirects table #[1,0]
    ok 0 0 (.loadInput 1) = true ∧
    ok 1 0 (.loadConst 1) = true ∧
    ok 3 0 (.addWires 0 1) = true ∧
    ok 4 0 (.subWires 0 1) = true ∧
    ok 5 0 (.mulWires 0 1) = true ∧
    ok 6 2 (.negWire 1) = true ∧
    ok 5 1 (.scaleWire 1 1) = true ∧
    ok 4 1 (.negWire 1) = false ∧
    ok 3 2 (.negWire 1) = false ∧
    ok 5 1 (.scaleWire 2 1) = false ∧
    ok 7 1 (.scaleWire 1 1) = false ∧
    ok 1 0 (.assertZero 0) = false ∧
    ok 1 0 (.loadInput 1) = false ∧
    ok 0 0 (.loadConst 1) = false ∧
    ok 3 0 (.addWires 1 0) = false ∧
    ok 4 0 (.subWires 1 0) = false ∧
    ok 5 0 (.mulWires 1 0) = false := by
  decide +kernel

theorem instruction_regressions :
    instruction ⟨.mux 0 1 2, .neg⟩ = none ∧
    instruction ⟨.scale 7 9, .pos⟩ = some (.scaleWire 7 9) := ⟨rfl, rfl⟩

end Aurora.Rewrite.ArenaCuts
end

