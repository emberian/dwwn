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
records its new handle and, for negation, the handle of the extra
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

/-- A VOp has no selector input. Specializing a mux to the supplied
Boolean valuation copies the selected arm with the unit coefficient.
A missing valuation is distinct from a valuation which always selects false. -/
@[expose] def instruction (n : Node) (guards : Option (Nat → Bool) := none) : Option Op :=
  match n.op with
  | .input i => some (.loadInput i)
  | .const k => some (.loadConst k)
  | .add i j => some (.addWires i j)
  | .sub i j => some (.subWires i j)
  | .mul i j => some (.mulWires i j)
  | .scale c i => some (.scaleWire c i)
  | .mux k i j => guards.map fun g => .scaleWire 1 (if g k then i else j)

/-- One pass groups the roots by defining handle. Repeated observations
of a shared wire require as many tests as there were source assertions. -/
@[expose] def rootCounts (bound : Nat) (os : List Nat) : Array Nat :=
  os.foldl (fun a j => a.modify j Nat.succ) (Array.replicate bound 0)

@[expose] def emitAt (counts : Array Nat) (guards : Option (Nat → Bool)) :
    Nat → List Node → Option (List Op)
  | _, [] => some []
  | i, n :: ns => do
    let op ← instruction n guards
    let tail ← emitAt counts guards (i + 1) ns
    return op :: (List.replicate (counts.getD i 0) (.assertZero i) ++ tail)

@[expose] def emitGraph (d : PolDag UInt64) (guards : Option (Nat → Bool) := none) :
    Option (List Op) :=
  if outputsInBounds d.nodes.length d.outputs then
    emitAt (rootCounts d.nodes.length d.outputs) guards 0 d.nodes
  else none

private def visits (counts : Array Nat) : Nat → List Node → List Nat
  | _, [] => []
  | i, _ :: ns => List.replicate (counts.getD i 0) i ++ visits counts (i + 1) ns

private theorem rootCounts_at (bound : Nat) (os : List Nat) (i : Nat) (lt : i < bound) :
    (rootCounts bound os).getD i 0 = os.count i := by
  have aux (xs : List Nat) (a : Array Nat) (h : i < a.size) :
      (xs.foldl (fun t j => t.modify j Nat.succ) a).getD i 0 = a.getD i 0 + xs.count i := by
    induction xs generalizing a with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (by rwa [Array.size_modify]), List.count_cons]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, beq_iff_eq,
        Array.getElem?_eq_getElem h]
      by_cases eq : j = i <;> simp only [eq, ↓reduceIte, Option.map_some, Option.getD_some] <;> omega
  rw [rootCounts, aux _ _ (by rwa [Array.size_replicate])]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, lt, ↓reduceIte,
    Option.getD_some, Nat.zero_add]

private theorem visits_perm (ns : List Node) (os : List Nat)
    (ok : outputsInBounds ns.length os = true) :
    (visits (rootCounts ns.length os) 0 ns).Perm os := by
  have count (a : Array Nat) (i j : Nat) (nodes : List Node) :
      (visits a i nodes).count j =
        if i ≤ j ∧ j < i + nodes.length then a.getD j 0 else 0 := by
    induction nodes generalizing i with
    | nil => simp only [visits, List.count_nil, List.length_nil]; split <;> omega
    | cons n ns ih =>
      rw [visits, List.count_append, List.count_replicate, ih, List.length_cons]
      simp only [beq_iff_eq]
      by_cases eq : i = j
      · subst i; simp only [↓reduceIte]; split <;> split <;> omega
      · rw [ite_eq_right eq, Nat.zero_add]
        split <;> split <;> omega
  apply List.perm_iff_count.mpr
  intro j
  rw [count, Nat.zero_add]
  split
  · next h => exact rootCounts_at _ _ _ h.2
  · next h =>
    symm
    apply List.count_eq_zero_of_not_mem
    intro mem
    apply h
    refine ⟨Nat.zero_le _, ?_⟩
    clear h
    induction os with
    | nil => contradiction
    | cons k os ih =>
      have both := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl | m
      · exact of_decide_eq_true both.1
      · exact ih both.2 m

/-- The target allocates one definition per priced node and contains every
assertion, including repetitions and non-monotone lists of output indices. -/
theorem emitGraph_length {d : PolDag UInt64} {guards : Option (Nat → Bool)} {ops : List Op}
    (h : emitGraph d guards = some ops) : ops.length = d.nodes.length + d.outputs.length := by
  unfold emitGraph at h
  split at h
  · next bound =>
    have aux (a : Array Nat) (i : Nat) (ns : List Node) (xs : List Op)
        (done : emitAt a guards i ns = some xs) :
        xs.length = ns.length + (visits a i ns).length := by
      induction ns generalizing xs i with
      | nil => cases done; rfl
      | cons n ns ih =>
        rw [emitAt] at done
        obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨tail, ok, done⟩ := Option.bind_eq_some_iff.mp done
        cases done
        simp only [visits, List.length_cons, List.length_append, List.length_replicate,
          ih _ _ ok]
        omega
    rw [aux _ _ _ _ h, (visits_perm _ _ bound).length_eq]
  · contradiction

/-- Both the degree sweep and the VOp interpreter consume these indices. -/
@[expose] def ScopedAt (arity i : Nat) (guards : Option (Nat → Bool))
    (op : PolNodeOp UInt64) : Prop :=
  opWellScopedAt i op = true ∧
    match op with
    | .input k => k < arity
    | .mux .. => guards.isSome = true
    | _ => True

theorem emitGraph_complete (arity : Nat) (d : PolDag UInt64) (guards : Option (Nat → Bool))
    (bound : outputsInBounds d.nodes.length d.outputs = true)
    (scope : ∀ i op, (erasePol d).1[i]? = some op → ScopedAt arity i guards op) :
    ∃ ops, emitGraph d guards = some ops ∧ checkVProgWellScoped arity ops = true := by
  have aux (a : Array Nat) (i : Nat) (ns : List Node)
      (valid : ∀ j op, (ns.map PolNode.op)[j]? = some op → ScopedAt arity (i+j) guards op) :
      ∃ ops, emitAt a guards i ns = some ops ∧ checkVProgWellScopedFrom arity i ops = true := by
    induction ns generalizing i with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons n ns ih =>
      obtain ⟨tail, done, safe⟩ := ih (i+1) (fun j op atJ => by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact valid (j+1) op atJ)
      have extra (k : Nat) : checkVProgWellScopedFrom arity (i+1)
          (List.replicate k (.assertZero i) ++ tail) = true := by
        induction k with
        | zero => exact safe
        | succ k ih =>
          rw [List.replicate_succ, List.cons_append, checkVProgWellScopedFrom, nextVDef,
            vopReadsInScope, decide_eq_true (Nat.lt_succ_self _), Bool.true_and, ih]
      have here := valid 0 n.op rfl
      obtain ⟨op, emit, ok, step⟩ : ∃ op, instruction n guards = some op ∧
          vopReadsInScope arity i op = true ∧ nextVDef i op = i+1 := by
        cases n with
        | mk op pol =>
          cases op <;> simp only [ScopedAt, opWellScopedAt, decide_eq_true_eq] at here
          · exact ⟨_, rfl, decide_eq_true here.2, rfl⟩
          · exact ⟨_, rfl, rfl, rfl⟩
          · exact ⟨_, rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true here.1.1,
              decide_eq_true here.1.2⟩, rfl⟩
          · exact ⟨_, rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true here.1.1,
              decide_eq_true here.1.2⟩, rfl⟩
          · exact ⟨_, rfl, decide_eq_true here.1, rfl⟩
          · exact ⟨_, rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true here.1.1,
              decide_eq_true here.1.2⟩, rfl⟩
          · cases guards with
            | none => cases here.2
            | some g =>
              refine ⟨_, rfl, ?_, rfl⟩
              rw [vopReadsInScope, decide_eq_true_eq]
              split
              · exact here.1.1
              · exact here.1.2
      rw [emitAt, emit, done]
      refine ⟨_, rfl, ?_⟩
      rw [checkVProgWellScopedFrom, ok, step, Bool.true_and]
      exact extra _
  rw [emitGraph, ite_eq_left bound]
  exact aux _ 0 _ (fun j op atJ => by rw [Nat.zero_add]; exact scope j op atJ)

/-- A checked source map records one pair per definition, including shared
definitions. The auxiliary handle is used for zero in 0-x. -/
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
    decide (atDst = some (.scale k (read i)))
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
private abbrev value (g : Nat → Bool) (xs : List R) (vs : Array R) (op : PolNodeOp UInt64) :=
  evalNodeOp C (env C xs) g (read C vs) (transport f op)
private abbrev sweep (g : Nat → Bool) (xs : List R) (vs : Array R) (ns : List Node) :=
  evalDagArray C (env C xs) g vs
    (ns.map (fun nd => ⟨transport f nd.op, nd.pol⟩))

private theorem array_read (vs : Array R) (i : Nat) :
    vTapeGet C vs.toList i = read C vs i := by
  simp only [vTapeGet, read, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  cases vs[i]? <;> rfl

private theorem prefix_stable (g : Nat → Bool) (xs : List R) (ns : List Node)
    (vs : Array R) (i : Nat) (hi : i < vs.size) :
    read C (sweep C f g xs vs ns) i = read C vs i := by
  induction ns generalizing vs with
  | nil => rfl
  | cons n ns ih =>
    change read C (sweep C f g xs (vs.push (value C f g xs vs n.op)) ns) i = _
    rw [ih _ (Nat.lt_trans hi (by rw [Array.size_push]; exact Nat.lt_succ_self _))]
    simp [read, Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

private theorem sweep_eq (g : Nat → Bool) (xs : List R) (ns : List Node) (vs : Array R)
    (scope : nodesWellScopedFrom vs.size ns = true)
    (i : Nat) (op : PolNodeOp UInt64) (atNode : (ns.map PolNode.op)[i]? = some op) :
    let done := sweep C f g xs vs ns
    read C done (vs.size + i) = value C f g xs done op := by
  induction ns generalizing vs i with
  | nil => simp at atNode
  | cons n ns ih =>
    have both := Bool.and_eq_true_iff.mp scope
    let vs' := vs.push (value C f g xs vs n.op)
    have size : vs'.size = vs.size + 1 := Array.size_push _
    have sc : nodesWellScopedFrom vs'.size ns = true := by rw [size]; exact both.2
    change read C (sweep C f g xs vs' ns) (vs.size + i) = value C f g xs (sweep C f g xs vs' ns) op
    cases i with
    | succ i =>
      have recEq := ih vs' sc i atNode
      rw [Nat.add_comm i 1, ← Nat.add_assoc, ← size]
      exact recEq
    | zero =>
      have eq : n.op = op := Option.some.inj atNode
      subst op
      have stable (j : Nat) (hj : j < vs.size) :
          read C (sweep C f g xs vs' ns) j = read C vs j :=
        prefix_stable C f g xs (n :: ns) vs j hj
      rw [Nat.add_zero, prefix_stable C f g _ _ _ _ (by rw [size]; exact Nat.lt_succ_self _)]
      have here : read C vs' vs.size = value C f g xs vs n.op := by simp [vs', read, Array.getD]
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

private theorem emit_step (guards : Option (Nat → Bool)) (unit : guards.isSome → f 1 = C.one)
    (xs : List R) (vs : Array R) (n : Node) (op : Op) (ok : Bool)
    (h : instruction n guards = some op) :
    evalVOp C xs (vs.toList, ok) (mapOp f op) =
      ((vs.push (value C f (guards.getD (fun _ => false)) xs vs n.op)).toList, ok) := by
  cases n with
  | mk p pol =>
    cases p <;> simp only [instruction] at h
    case mux k i j =>
      cases guards with
      | none => contradiction
      | some g =>
        cases h
        simp only [mapOp, evalVOp, Array.toList_push, value, transport, evalNodeOp,
          array_read, Option.getD_some, unit rfl, C.one_mul]
        split <;> rfl
    all_goals
      cases h
      simp only [mapOp, evalVOp, Array.toList_push, value, transport, evalNodeOp, array_read]

private def checks (vs : Array R) (roots : List Nat) (ok : Bool) : Bool :=
  roots.foldl (fun yes i => yes && decide (read C vs i = C.zero)) ok

private theorem checks_all (vs : Array R) (roots : List Nat) (ok : Bool) :
    checks C vs roots ok =
      (ok && (roots.map (read C vs)).all (fun w => decide (w = C.zero))) := by
  unfold checks
  induction roots generalizing ok with
  | nil => exact (Bool.and_true _).symm
  | cons i is ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.all_cons, Bool.and_assoc]

private theorem emit_eval (guards : Option (Nat → Bool)) (unit : guards.isSome → f 1 = C.one)
    (xs : List R) (counts : Array Nat) (ns : List Node) (vs : Array R) (ok : Bool)
    (ops : List Op) (h : emitAt counts guards vs.size ns = some ops) :
    let final := sweep C f (guards.getD (fun _ => false)) xs vs ns
    ((ops.map (mapOp f)).foldl (evalVOp C xs) (vs.toList, ok)).2 =
      checks C final (visits counts vs.size ns) ok := by
  induction ns generalizing ops vs ok with
  | nil => cases h; rfl
  | cons n ns ih =>
    rw [emitAt] at h
    obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, done, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    let g := guards.getD (fun _ => false)
    let next := vs.push (value C f g xs vs n.op)
    let final := sweep C f g xs next ns
    have stable : read C final vs.size = read C next vs.size :=
      prefix_stable C f g xs ns next _ (by rw [show next.size = _ from Array.size_push _]; omega)
    have tests (k : Nat) (b : Bool) :
        (List.replicate k (.assertZero vs.size)).foldl (evalVOp C xs) (next.toList,b) =
          (next.toList, checks C final (List.replicate k vs.size) b) := by
      induction k generalizing b with
      | zero => rfl
      | succ k ik =>
        rw [List.replicate_succ, List.foldl_cons, evalVOp, array_read, ik, List.replicate_succ]
        unfold checks
        rw [List.foldl_cons, stable]
    have size : next.size = vs.size + 1 := Array.size_push _
    rw [List.map_cons, List.foldl_cons, emit_step C f guards unit _ _ _ _ _ hop,
      List.map_append, List.map_replicate, mapOp, List.foldl_append, tests,
      ih next _ tail (by rw [size]; exact done), size, visits]
    dsimp only
    unfold checks
    rw [List.foldl_append]
    rfl

private theorem emit_verdict (guards : Option (Nat → Bool)) (unit : guards.isSome → f 1 = C.one)
    (xs : List R) (d : PolDag UInt64) (ops : List Op) (h : emitGraph d guards = some ops) :
    (evalVProg C xs (ops.map (mapOp f))).2 =
      checks C (sweep C f (guards.getD (fun _ => false)) xs #[] d.nodes) d.outputs true := by
  unfold emitGraph at h
  split at h
  · next bound =>
    unfold evalVProg
    rw [emit_eval C f guards unit xs _ _ #[] true ops h, checks_all, checks_all,
      Array.size_empty, ((visits_perm _ _ bound).map (read C _)).all_eq]
  · contradiction

private abbrev mapped (vs : Array R) (a : Array Nat) := a.toList.map (read C vs)

omit [DecidableEq R] in
private theorem read_mapped (vs : Array R) (a : Array Nat) (i : Nat) (hi : i < a.size) :
    vTapeGet C (mapped C vs a) i = read C vs (a.getD i 0) := by
  simp [mapped, vTapeGet, Array.getD, hi]

variable (zero : f 0 = C.zero)
include zero

private theorem redirect_eq (xs : List R) (vs : Array R)
    (table : Array (PolNodeOp UInt64)) (a : Array Nat) (dst aux arity : Nat)
    (eq : ∀ i op, table[i]? = some op → read C vs i = value C f (fun _ => false) xs vs op)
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
  · rw [mapOp, evalVOp, read_mapped C _ _ _ sc, eq _ _ h]; rfl
  · contradiction

private theorem replay_eq (xs : List R) (vs : Array R)
    (table : Array (PolNodeOp UInt64)) (arity : Nat)
    (eq : ∀ i op, table[i]? = some op → read C vs i = value C f (fun _ => false) xs vs op)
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
The lowered program tests each root as soon as it becomes available. -/
theorem validate_mapped (arity : Nat) (source target : List Op) (d : PolDag UInt64)
    (links : Links) (h : validate arity source d links = true) (emit : emitGraph d = some target)
    (xs : List R) :
    (evalVProg C xs (target.map (mapOp f))).2 = (evalVProg C xs (source.map (mapOp f))).2 := by
  simp only [validate, PolDag.isWellScoped, Bool.and_eq_true] at h
  let vs := sweep C f (fun _ => false) xs #[] d.nodes
  have eq : ∀ i op, (erasePol d).1.toArray[i]? = some op →
      read C vs i = value C f (fun _ => false) xs vs op := by
    intro i op hi
    rw [List.getElem?_toArray] at hi
    simpa only [Array.size_empty, Nat.zero_add] using
      sweep_eq C f (fun _ => false) xs _ #[] h.1.1 i op hi
  rw [emit_verdict C f none (by intro bad; contradiction) xs _ _ emit]
  exact (replay_eq C f zero xs vs _ _ eq source #[] true links _ h.2).symm

end

/-- The order of inline tests is a permutation of the original roots.
The verdict therefore agrees with evaluating every original output. -/
theorem emitGraph_verdict {guards : Option (Nat → Bool)} (d : PolDag UInt64) (target : List Op)
    (emit : emitGraph d guards = some target) (xs : List UInt64) :
    (evalVProg u64RingModel xs target).2 =
      (evalPolDag u64RingModel (vTapeGet u64RingModel xs)
        (guards.getD (fun _ => false)) d).all (fun w => decide (w = u64RingModel.zero)) := by
  have hd := emit_verdict u64RingModel id guards (fun _ => rfl) xs d target emit
  have m : mapOp (id : UInt64 → UInt64) = id := by funext op; cases op <;> rfl
  have n : (fun nd : Node => (⟨transport id nd.op, nd.pol⟩ : Node)) = id := by
    funext nd
    rcases nd with ⟨op,pol⟩
    cases op <;> rfl
  simp only [sweep, n, m, List.map_id, checks_all, Bool.true_and] at hd
  exact hd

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
      #[.input 1, .const 1, .const 0, .add 1 0, .sub 1 0, .mul 1 0, .sub 2 0, .mul 0 1, .scale 1 0]
    let ok := redirects table #[1,0]
    ok 0 0 (.loadInput 1) = true ∧
    ok 1 0 (.loadConst 1) = true ∧
    ok 3 0 (.addWires 0 1) = true ∧
    ok 4 0 (.subWires 0 1) = true ∧
    ok 5 0 (.mulWires 0 1) = true ∧
    ok 6 2 (.negWire 1) = true ∧
    ok 8 0 (.scaleWire 1 1) = true ∧
    ok 5 1 (.scaleWire 1 1) = false ∧
    ok 4 1 (.negWire 1) = false ∧
    ok 3 2 (.negWire 1) = false ∧
    ok 8 0 (.scaleWire 2 1) = false ∧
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
    instruction ⟨.mux 0 1 2, .neg⟩ (some fun _ => true) = some (.scaleWire 1 1) ∧
    instruction ⟨.mux 0 1 2, .neg⟩ (some fun _ => false) = some (.scaleWire 1 2) ∧
    instruction ⟨.scale 7 9, .pos⟩ = some (.scaleWire 7 9) := ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Rewrite.ArenaCuts
end

