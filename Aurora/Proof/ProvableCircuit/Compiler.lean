module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGate
public import Aurora.Exec.FastReceiver
public import Std.Data.TreeMap.Lemmas

/-!
# Sparse rank-one constraints for the receiver algebra

The full-tape specification contributes one row per instruction. The
commitment compiler `compileVProgOptic` emits only multiplication and
assertion rows, with a private destination only for multiplication.
Public inputs and private wires have independent indices. A read beyond the
current definition frontier compiles to zero, even if a later instruction
writes that index. This gives the total semantics of `evalVProg` on every
program. Use `compileReceiverCircuit` to enforce the receiver's scope check.
-/

set_option autoImplicit false

public section

namespace Aurora.Proof.ProvableCircuit

open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Proof.MBP

@[expose] section
/-- Affine form on two disjoint banks of wires, with sparse coefficients. -/
structure SparseAffine (R : Type) where
  offset : R
  inputs : List (Nat × R) := []
  wires : List (Nat × R) := []
  deriving DecidableEq, Repr

/-- A single constraint `left * right = out`. -/
structure GateRow (R : Type) where
  left : SparseAffine R
  right : SparseAffine R
  out : SparseAffine R
  deriving DecidableEq, Repr

structure ProvableCircuit (R : Type) where
  rows : List (GateRow R)
  numInputs : Nat := 0
  deriving DecidableEq, Repr
end

variable {R : Type}

@[inline, expose] def evalCoeff (C : CommRingModel R) (xs : Array R) (t : Nat × R) : R :=
  C.mul t.2 (xs[t.1]?.getD C.zero)

@[expose] def SparseAffine.eval (a : SparseAffine R) (C : CommRingModel R)
    (pubIn privWit : Array R) : R :=
  a.inputs.foldr (fun t z => C.add (evalCoeff C pubIn t) z)
    (a.wires.foldr (fun t z => C.add (evalCoeff C privWit t) z) a.offset)

private theorem sumBank (C : CommRingModel R) (a : Array R) (ts : List (Nat × R)) (z : R) :
    ts.foldr (fun t r => C.add (evalCoeff C a t) r) z =
      C.add ((ts.map (evalCoeff C a)).foldr C.add C.zero) z := by
  induction ts with
  | nil => exact (C.zero_add _).symm
  | cons _ _ ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.foldr_cons, C.add_assoc]

/-- A column is the sum of its public and private dot products plus the offset. -/
theorem SparseAffine.eval_sum (a : SparseAffine R) (C : CommRingModel R) (p w : Array R) :
    a.eval C p w =
      C.add (C.add ((a.inputs.map (evalCoeff C p)).foldr C.add C.zero)
        ((a.wires.map (evalCoeff C w)).foldr C.add C.zero)) a.offset := by
  rw [SparseAffine.eval, sumBank, sumBank, C.add_assoc]

/-- Shared column evaluations for clear checking and the sumcheck tables. -/
@[expose] def GateRow.eval (g : GateRow R) (C : CommRingModel R)
    (pubIn privWit : Array R) : R × R × R :=
  (g.left.eval C pubIn privWit, g.right.eval C pubIn privWit, g.out.eval C pubIn privWit)

@[expose] def ProvableCircuit.evalClear [DecidableEq R] (c : ProvableCircuit R)
    (C : CommRingModel R) (pubIn privWit : Array R) : Bool :=
  c.rows.all fun g =>
    let t := g.eval C pubIn privWit
    decide (C.mul t.1 t.2.1 = t.2.2)

variable (C : CommRingModel R)

/-- Clear checking is exactly the conjunction of the rank-one equations,
also for hand-authored sparse rows of arbitrary length. -/
theorem ProvableCircuit.evalClear_iff_rows [DecidableEq R] (c : ProvableCircuit R) (p w : Array R) :
    c.evalClear C p w = true ↔ ∀ g ∈ c.rows,
      C.mul (g.left.eval C p w) (g.right.eval C p w) = g.out.eval C p w := by
  rw [evalClear, List.all_eq_true]
  exact ⟨fun h g hg => of_decide_eq_true (h g hg),
    fun h g hg => decide_eq_true (h g hg)⟩

/-- A future or missing wire has coefficient zero. In particular, no
out-of-scope read can constrain or depend on the result of its own row. -/
@[expose] def sourceCoeff (defs i : Nat) (k : R) : Nat × R :=
  (i, if i < defs then k else C.zero)

@[expose] def compileGate (defs : Nat) (op : VOp R) : GateRow R :=
  let src := sourceCoeff C defs
  let one : SparseAffine R := { offset := C.one }
  let dst : SparseAffine R := { offset := C.zero, wires := [(defs, C.one)] }
  let lin := fun ts => SparseAffine.mk C.zero [] ts
  match op with
  | .loadConst k => ⟨{ offset := k }, one, dst⟩
  | .loadInput i => ⟨{ offset := C.zero, inputs := [(i, C.one)] }, one, dst⟩
  | .addWires i j => ⟨lin [src i C.one, src j C.one], one, dst⟩
  | .subWires i j => ⟨lin [src i C.one, src j (C.neg C.one)], one, dst⟩
  | .mulWires i j => ⟨lin [src i C.one], lin [src j C.one], dst⟩
  | .negWire i => ⟨lin [src i (C.neg C.one)], one, dst⟩
  | .scaleWire k i => ⟨lin [src i k], one, dst⟩
  | .assertZero i => ⟨lin [src i C.one], one, { offset := C.zero }⟩

@[expose] def compileRows : Nat → List (VOp R) → List (GateRow R)
  | _, [] => []
  | defs, op :: ops => compileGate C defs op :: compileRows (nextVDef defs op) ops

/-- Accumulate in reverse order so that large kernels use bounded stack. -/
@[expose] def compileRowsRev : Nat → List (VOp R) → List (GateRow R) → List (GateRow R)
  | _, [], acc => acc.reverse
  | defs, op :: ops, acc =>
    compileRowsRev (nextVDef defs op) ops (compileGate C defs op :: acc)

theorem compileRowsRev_eq (defs : Nat) (vops : List (VOp R)) (acc : List (GateRow R)) :
    compileRowsRev C defs vops acc = acc.reverse ++ compileRows C defs vops := by
  induction vops generalizing defs acc with
  | nil => rw [compileRowsRev, compileRows, List.append_nil]
  | cons _ _ ih =>
    rw [compileRowsRev, ih, List.reverse_cons, List.append_assoc, compileRows]
    rfl

@[expose] def compileVProgToCircuit (numInputs : Nat) (vops : List (VOp R)) :
    ProvableCircuit R :=
  ⟨compileRowsRev C 0 vops [], numInputs⟩

theorem compileVProgToCircuit_rows (numInputs : Nat) (vops : List (VOp R)) :
    (compileVProgToCircuit C numInputs vops).rows = compileRows C 0 vops := by
  exact compileRowsRev_eq C 0 vops []

/-- For callers that require a statically scoped kernel. -/
@[expose] def compileReceiverCircuit (numInputs : Nat) (prog : TwoStratumProg R) :
    Option (ProvableCircuit R) :=
  if checkVProgWellScoped numInputs prog.vops then
    some (compileVProgToCircuit C numInputs prog.vops)
  else none

theorem compileRows_length (defs : Nat) (vops : List (VOp R)) :
    (compileRows C defs vops).length = vops.length := by
  induction vops generalizing defs with
  | nil => rfl
  | cons _ _ ih => rw [compileRows, List.length_cons, ih, List.length_cons]

private def Agrees (w : Array R) (st : List R × Bool) : Prop :=
  st.2 = true ∧ ∀ i, i < st.1.length → w[i]?.getD C.zero = vTapeGet C st.1 i

private theorem agrees_snoc (w : Array R) (t : List R) (ok : Bool) (v : R) :
    Agrees C w (t ++ [v], ok) ↔ Agrees C w (t, ok) ∧ v = w[t.length]?.getD C.zero := by
  have old (i : Nat) (h : i < t.length) : vTapeGet C (t ++ [v]) i = vTapeGet C t i := by
    unfold vTapeGet
    rw [List.getElem?_append_left h]
  have last : vTapeGet C (t ++ [v]) t.length = v := by
    unfold vTapeGet
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  simp only [Agrees, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨⟨h, fun i hi => (hw i (Nat.lt_succ_of_lt hi)).trans (old i hi)⟩, ?_⟩
    exact ((hw _ (Nat.lt_succ_self _)).trans last).symm
  · rintro ⟨⟨h, hw⟩, hv⟩
    refine ⟨h, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact (hw i lt).trans (old i lt).symm
    · subst i
      exact hv.symm.trans last.symm

private theorem agrees_witness : Agrees intRingModel #[3] ([3], true) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  have h : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  rfl

private theorem agrees_assert (w : Array R) (t : List R) (ok b : Bool) :
    Agrees C w (t, ok && b) ↔ Agrees C w (t, ok) ∧ b = true := by
  simp only [Agrees, Bool.and_eq_true]
  exact ⟨fun ⟨⟨ho,hb⟩,hw⟩ => ⟨⟨ho,hw⟩,hb⟩, fun ⟨⟨ho,hw⟩,hb⟩ => ⟨⟨ho,hb⟩,hw⟩⟩

private theorem eval_src (w : Array R) (t : List R)
    (h : ∀ i, i < t.length → w[i]?.getD C.zero = vTapeGet C t i) (i : Nat) (k : R) :
    evalCoeff C w (sourceCoeff C t.length i k) = C.mul k (vTapeGet C t i) := by
  simp only [evalCoeff, sourceCoeff]
  split
  · next hi => rw [h i hi]
  · next hi =>
    rw [C.zero_mul]
    unfold vTapeGet
    rw [List.getElem?_eq_none (Nat.not_lt.mp hi)]
    exact (C.mul_zero _).symm

private theorem eval_unit (w : Array R) (i : Nat) :
    evalCoeff C w (i, C.one) = w[i]?.getD C.zero := C.one_mul _

private theorem read_list (w : Array R) (i : Nat) :
    vTapeGet C w.toList i = w[i]?.getD C.zero := by
  rw [vTapeGet, Array.getElem?_toList]
  cases w[i]? <;> rfl

variable [DecidableEq R]

private theorem gate_iff (p w : Array R) (st : List R × Bool) (op : VOp R) :
    Agrees C w (evalVOp C p.toList st op) ↔
      Agrees C w st ∧
        (let t := (compileGate C st.1.length op).eval C p w
         decide (C.mul t.1 t.2.1 = t.2.2)) = true := by
  rcases st with ⟨t,ok⟩
  cases op <;> simp only [evalVOp, agrees_snoc, agrees_assert] <;>
    apply and_congr_right <;> intro hw <;>
    simp only [compileGate, GateRow.eval, SparseAffine.eval, List.foldr_cons, List.foldr_nil,
      eval_src C w t hw.2, eval_unit, read_list, C.add_zero, C.ringMul_neg_left,
      C.one_mul, C.mul_one, decide_eq_true_eq]

private theorem def_count (p : List R) (st : List R × Bool) (op : VOp R) :
    (evalVOp C p st op).1.length = nextVDef st.1.length op := by
  cases st
  cases op <;> simp only [evalVOp, nextVDef, List.length_append, List.length_singleton]

private theorem rows_iff (p w : Array R) (vops : List (VOp R)) (st : List R × Bool) :
    Agrees C w (vops.foldl (evalVOp C p.toList) st) ↔
      Agrees C w st ∧ (compileRows C st.1.length vops).all (fun g =>
        let t := g.eval C p w
        decide (C.mul t.1 t.2.1 = t.2.2)) = true := by
  induction vops generalizing st with
  | nil => exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
  | cons op ops ih =>
    rw [List.foldl_cons, ih, gate_iff, def_count, compileRows, List.all_cons,
      Bool.and_eq_true, and_assoc]

/-- A successful witness is pinned on *every* defined wire. The array may
omit trailing zeros or include unused cells, neither of which affect a row. -/
theorem compileVProgToCircuit_exact (numInputs : Nat) (vops : List (VOp R))
    (p w : Array R) :
    (compileVProgToCircuit C numInputs vops).evalClear C p w = true ↔
      (evalVProg C p.toList vops).2 = true ∧ ∀ i, i < (evalVProg C p.toList vops).1.length →
        w[i]?.getD C.zero = vTapeGet C (evalVProg C p.toList vops).1 i := by
  have init : Agrees C w ([], true) := ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  rw [ProvableCircuit.evalClear, compileVProgToCircuit_rows]
  exact (and_iff_right init).symm.trans (rows_iff C p w vops ([], true)).symm

/-- Materialize the private extension using the array receiver. -/
@[expose] def circuitWires (inputs : List R) (vops : List (VOp R)) : Array R :=
  (Aurora.Exec.evalVProgExec (plainReceiverAlg C) inputs vops).1

theorem circuitWires_eq (inputs : List R) (vops : List (VOp R)) :
    (circuitWires C inputs vops).toList = (evalVProg C inputs vops).1 := by
  have h := Aurora.Exec.evalVProgExec_eq_spec (plainReceiverAlg C) inputs vops
  rw [evalVProgAlg_plain_eq] at h
  exact congrArg Prod.fst h

theorem circuitWires_complete (numInputs : Nat) (vops : List (VOp R)) (inputs : List R) :
    (compileVProgToCircuit C numInputs vops).evalClear C inputs.toArray
      (circuitWires C inputs vops) = true ↔ (evalVProg C inputs vops).2 = true := by
  rw [compileVProgToCircuit_exact, List.toList_toArray]
  refine ⟨And.left, fun h => ⟨h, fun i _ => ?_⟩⟩
  rw [← circuitWires_eq, read_list]

/-- Total compiler correctness, including failed assertions and out-of-range
reads, without any well-scopedness or acceptance hypothesis. -/
theorem compileVProgToCircuit_iff_evalVProg (numInputs : Nat) (vops : List (VOp R))
    (inputs : List R) :
    (∃ w, (compileVProgToCircuit C numInputs vops).evalClear C inputs.toArray w = true) ↔
      (evalVProg C inputs vops).2 = true := by
  constructor
  · rintro ⟨w, hw⟩
    rw [compileVProgToCircuit_exact, List.toList_toArray] at hw
    exact hw.1
  · exact fun h => ⟨_, (circuitWires_complete C numInputs vops inputs).mpr h⟩

/-- A successful scoped compilation checks the same combined shell and
kernel statement as the two-stratum receiver at the declared input width. -/
theorem compileReceiverCircuit_iff (numInputs : Nat) (prog : TwoStratumProg R)
    (inputs : List R) (hash : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64) (init : ShellState) :
    (∃ c, compileReceiverCircuit C numInputs prog = some c ∧
      inputs.length = c.numInputs ∧ (evalShellProg hash sponge init prog.shell).ok = true ∧
      ∃ w, c.evalClear C inputs.toArray w = true) ↔
    checkVProgWellScoped numInputs prog.vops = true ∧ inputs.length = numInputs ∧
      (evalTwoStratum hash sponge (plainReceiverAlg C) init inputs prog).accepted = true := by
  cases hs : checkVProgWellScoped numInputs prog.vops with
  | false => simp [compileReceiverCircuit, hs]
  | true =>
    simp only [compileReceiverCircuit, hs, ↓reduceIte, Option.some.injEq, exists_eq_left',
      true_and, evalTwoStratum, Bool.and_eq_true, evalVProgAlg_plain_eq,
      compileVProgToCircuit_iff_evalVProg]
    rfl

theorem scoped_compiler_witness :
    let prog : TwoStratumProg Int := ⟨[], [], [.loadInput 0, .subWires 0 0, .assertZero 1]⟩
    let c := compileVProgToCircuit intRingModel 1 prog.vops
    compileReceiverCircuit intRingModel 1 prog = some c ∧
      c.evalClear intRingModel #[7] (circuitWires intRingModel [7] prog.vops) = true ∧
      compileReceiverCircuit intRingModel 0 prog = none := by decide

/-- Out-of-scope source 0 precedes its own write. The assertion between
definitions consumes no slot. All remaining operations use real wires. -/
theorem compiler_witness :
    let ops : List (VOp Int) :=
      [.negWire 0, .assertZero 0, .loadInput 0, .scaleWire (-2) 1, .loadConst 6,
       .addWires 2 3, .assertZero 4, .mulWires 1 3, .subWires 5 5, .assertZero 6]
    let c := compileVProgToCircuit intRingModel 1 ops
    c.evalClear intRingModel #[3] #[0, 3, -6, 6, 0, 18, 0] = true ∧
      c.evalClear intRingModel #[3] #[0, 3, -6, 6, 0, 19, 0] = false ∧
      (evalVProg intRingModel [4] ops).2 = false ∧
      compileReceiverCircuit intRingModel 1 ⟨[], [], ops⟩ = none := by decide


/-! ## Eliminate linear definitions before committing a witness

The full tape contract above pins every source definition. At the commitment
boundary substitute those definitions into the rows instead. Both assertion
and product rows then refer only to public inputs and earlier product slots.
-/

open Aurora.Exec
omit [DecidableEq R] in
section

namespace SparseAffine

@[expose] def scale (k : R) (a : SparseAffine R) : SparseAffine R :=
  let f := fun t : Nat × R => (t.1, C.mul k t.2)
  ⟨C.mul k a.offset, a.inputs.map f, a.wires.map f⟩

private def bank (v : Array R) (xs : List (Nat × R)) := (xs.map (evalCoeff C v)).foldr C.add C.zero

private theorem bank_cons (v : Array R) (a : Nat × R) (xs : List (Nat × R)) :
    bank C v (a :: xs) = C.add (evalCoeff C v a) (bank C v xs) := rfl

private theorem bank_perm (v : Array R) {xs ys : List (Nat × R)} (h : xs.Perm ys) :
    bank C v xs = bank C v ys := by
  apply (h.map (evalCoeff C v)).foldr_eq' (f := C.add)
  intro x _ y _ z
  rw [← C.add_assoc, C.add_comm y x, C.add_assoc]

/-- One search per update. A coefficient that cancels stays in the support. -/
@[expose] def addCoeff (a : Std.TreeMap Nat R) (i : Nat) (k : R) : Std.TreeMap Nat R :=
  a.alter i fun
    | none => some k
    | some b => some (C.add k b)

private theorem bank_addCoeff (v : Array R) (a : Std.TreeMap Nat R) (i : Nat) (k : R) :
    bank C v (addCoeff C a i k).toList = C.add (evalCoeff C v (i,k)) (bank C v a.toList) := by
  have changed : (addCoeff C a i k).toList =
      (a.insert i (C.add k (a[i]?.getD C.zero))).toList := by
    apply Std.TreeMap.Equiv.toList_eq
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro j
    rw [addCoeff, Std.TreeMap.getElem?_alter, Std.TreeMap.getElem?_insert]
    split
    · cases a[i]? <;> simp only [Option.getD_none, Option.getD_some, C.add_zero]
    · rfl
  rw [changed, bank_perm C v Std.TreeMap.toList_insert_perm, bank_cons]
  cases h : a[i]? with
  | none =>
    rw [Option.getD_none, C.add_zero, List.filter_eq_self.mpr ?_]
    rintro ⟨j,b⟩ hj
    have ne : i ≠ j := by
      rintro rfl
      have eq := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hj
      rw [h] at eq
      contradiction
    simp [ne]
  | some b =>
    have same : (a.insert i b).toList = a.toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro j
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
      split
      · subst j; exact h.symm
      · rfl
    have old := bank_perm C v (Std.TreeMap.toList_insert_perm (t := a) (k := i) (v := b))
    rw [same, bank_cons] at old
    rw [old, Option.getD_some]
    simp only [evalCoeff, C.right_distrib, C.add_assoc]

private theorem bank_fold (v : Array R) (xs : List (Nat × R)) (a : Std.TreeMap Nat R) :
    bank C v (xs.foldl (fun m t => addCoeff C m t.1 t.2) a).toList =
      C.add (bank C v xs) (bank C v a.toList) := by
  induction xs generalizing a with
  | nil => exact (C.zero_add _).symm
  | cons t xs ih =>
    rw [List.foldl_cons, ih, bank_addCoeff, bank_cons, ← C.add_assoc,
      C.add_comm (bank C v xs)]

/-- Traverse the smaller support and share the untouched subtrees of the larger one. -/
@[expose] def mergeTerms (a b : Std.TreeMap Nat R) : Std.TreeMap Nat R :=
  if a.size ≤ b.size then a.foldl (addCoeff C) b else b.foldl (addCoeff C) a

private theorem bank_merge (v : Array R) (a b : Std.TreeMap Nat R) :
    bank C v (mergeTerms C a b).toList = C.add (bank C v a.toList) (bank C v b.toList) := by
  unfold mergeTerms
  split
  · rw [Std.TreeMap.foldl_eq_foldl_toList, bank_fold]
  · rw [Std.TreeMap.foldl_eq_foldl_toList, bank_fold, C.add_comm]

private theorem bank_scale (v : Array R) (xs : List (Nat × R)) (k : R) :
    bank C v (xs.map (fun t => (t.1, C.mul k t.2))) = C.mul k (bank C v xs) := by
  induction xs with
  | nil => exact (C.mul_zero _).symm
  | cons a xs ih =>
    rw [List.map_cons, bank_cons, ih, bank_cons, C.left_distrib]
    exact congrArg (fun z => C.add z _) (C.mul_assoc _ _ _)

theorem eval_scale (p w : Array R) (k : R) (a : SparseAffine R) :
    (scale C k a).eval C p w = C.mul k (a.eval C p w) := by
  simp only [eval_sum, scale, ← bank.eq_def, bank_scale, C.left_distrib]

/-- Persistent working storage for linear operations. A chain of scale or
negate instructions updates only the offset and the pending multiplier. -/
structure Accumulator (R : Type) where
  offset : R
  inputs : Std.TreeMap Nat R := ∅
  wires : Std.TreeMap Nat R := ∅
  factor : Option R := none

namespace Accumulator

@[expose] def ofRow (a : SparseAffine R) : Accumulator R :=
  let pack := fun xs : List (Nat × R) => xs.foldl (fun m t => addCoeff C m t.1 t.2) ∅
  { offset := a.offset, inputs := pack a.inputs, wires := pack a.wires }

@[expose] def scaled (k : Option R) (m : Std.TreeMap Nat R) : Std.TreeMap Nat R :=
  match k with
  | none => m
  | some r => m.map (fun _ => C.mul r)

/-- Materialize in ascending index order at the constraint boundary. -/
@[expose] def emit (a : Accumulator R) : SparseAffine R :=
  ⟨a.offset, (scaled C a.factor a.inputs).toList, (scaled C a.factor a.wires).toList⟩

@[expose] def plus (a b : Accumulator R) : Accumulator R :=
  let combine := fun x y => mergeTerms C (scaled C a.factor x) (scaled C b.factor y)
  { offset := C.add a.offset b.offset
    inputs := combine a.inputs b.inputs
    wires := combine a.wires b.wires }

@[expose] def scale (k : R) (a : Accumulator R) : Accumulator R :=
  let factor := match a.factor with
    | none => k
    | some r => C.mul k r
  { a with offset := C.mul k a.offset, factor := some factor }

theorem eval_ofRow (p w : Array R) (a : SparseAffine R) :
    (emit C (ofRow C a)).eval C p w = a.eval C p w := by
  have empty (v : Array R) : bank C v (∅ : Std.TreeMap Nat R).toList = C.zero := rfl
  simp only [eval_sum, emit, ofRow, scaled, ← bank.eq_def, bank_fold, empty, C.add_zero]

theorem eval_plus (p w : Array R) (a b : Accumulator R) :
    (emit C (plus C a b)).eval C p w =
      C.add ((emit C a).eval C p w) ((emit C b).eval C p w) := by
  simp only [eval_sum, emit, plus, scaled, ← bank.eq_def, bank_merge]
  rw [C.add_four_interchange (bank C p _) (bank C w _),
    C.add_four_interchange _ a.offset _ b.offset]

theorem eval_scale (p w : Array R) (k : R) (a : Accumulator R) :
    (emit C (scale C k a)).eval C p w = C.mul k ((emit C a).eval C p w) := by
  rw [← SparseAffine.eval_scale C p w k (emit C a)]
  suffices emit C (scale C k a) = SparseAffine.scale C k (emit C a) by rw [this]
  rcases a with ⟨off, ins, ws, f⟩
  cases f <;> simp only [emit, scale, scaled, SparseAffine.scale, Std.TreeMap.toList_map,
    List.map_map, Function.comp_def, C.mul_assoc]

end Accumulator

/-- Normalize both banks, also accepting hand-authored rows with repeated indices. -/
def plus (a b : SparseAffine R) : SparseAffine R :=
  Accumulator.emit C (Accumulator.plus C (Accumulator.ofRow C a) (Accumulator.ofRow C b))

theorem eval_plus (p w : Array R) (a b : SparseAffine R) :
    (plus C a b).eval C p w = C.add (a.eval C p w) (b.eval C p w) := by
  rw [plus, Accumulator.eval_plus, Accumulator.eval_ofRow, Accumulator.eval_ofRow]

/-- The public and private indices remain separate. The repeated public
index cancels to a stored zero while the emitted form evaluates to 19. -/
theorem accumulator_witness :
    let a : SparseAffine Int := ⟨1, [(1,2), (0,-1), (1,-2)], [(0,4)]⟩
    let b := Accumulator.emit intRingModel (Accumulator.ofRow intRingModel a)
    b.inputs = [(0,-1), (1,0)] ∧ b.wires = [(0,4)] ∧ b.eval intRingModel #[2,3] #[5] = 19 := by
  intro a b
  refine ⟨rfl, rfl, ?_⟩
  exact (Accumulator.eval_ofRow intRingModel #[2,3] #[5] a).trans rfl

end SparseAffine

@[expose] def isMulOp : VOp R → Bool
  | .mulWires .. => true
  | _ => false

@[expose] def countMulOps (ops : List (VOp R)) : Nat := ops.countP isMulOp

/-- Number of private destinations in compiler output. Assertions have no
destination. Product rows write consecutive, distinct slots (see below). -/
@[expose] def numAuxWitnessWires (c : ProvableCircuit R) : Nat :=
  (c.rows.flatMap (fun g => g.out.wires)).length

structure OpticState (R : Type) where
  env : Array (SparseAffine.Accumulator R)
  aux : Nat
  revRows : List (GateRow R)

@[expose] def OpticState.read (s : OpticState R) (i : Nat) : SparseAffine.Accumulator R :=
  s.env[i]?.getD {offset := C.zero}

@[expose] def opticStep (s : OpticState R) (op : VOp R) : OpticState R :=
  let get := s.read C
  let push := fun a => {s with env := s.env.push a}
  let neg := SparseAffine.Accumulator.scale C (C.neg C.one)
  match op with
  | .loadConst k => push {offset := k}
  | .loadInput i => push {offset := C.zero, inputs := {(i,C.one)}}
  | .addWires i j => push (SparseAffine.Accumulator.plus C (get i) (get j))
  | .subWires i j => push (SparseAffine.Accumulator.plus C (get i) (neg (get j)))
  | .negWire i => push (neg (get i))
  | .scaleWire k i => push (SparseAffine.Accumulator.scale C k (get i))
  | .mulWires i j =>
    let dst : SparseAffine R := {offset := C.zero, wires := [(s.aux,C.one)]}
    let row : GateRow R := ⟨SparseAffine.Accumulator.emit C (get i), SparseAffine.Accumulator.emit C (get j), dst⟩
    ⟨s.env.push (SparseAffine.Accumulator.ofRow C dst), s.aux+1, row :: s.revRows⟩
  | .assertZero i =>
    {s with revRows := ⟨SparseAffine.Accumulator.emit C (get i),{offset := C.one},{offset := C.zero}⟩ :: s.revRows}

@[expose] def compileVProgOptic (numInputs : Nat) (ops : List (VOp R)) : ProvableCircuit R :=
  ⟨(ops.foldl (opticStep C) ⟨#[],0,[]⟩).revRows.reverse, numInputs⟩

private theorem optic_slots (ops : List (VOp R)) (s : OpticState R)
    (h : (s.revRows.reverse.flatMap (fun g => g.out.wires)).map Prod.fst = List.range s.aux) :
    ((ops.foldl (opticStep C) s).revRows.reverse.flatMap (fun g => g.out.wires)).map Prod.fst =
      List.range (s.aux + countMulOps ops) := by
  induction ops generalizing s with
  | nil => simp [countMulOps, h]
  | cons op ops ih =>
    rw [List.foldl_cons, ih]
    · cases op <;> simp [opticStep, countMulOps, List.countP_cons, isMulOp, Nat.add_assoc,
        Nat.add_comm 1]
    · cases op <;> simp [opticStep, List.flatMap_append, h, List.range_succ]

theorem compileVProgOptic_slots (numInputs : Nat) (ops : List (VOp R)) :
    ((compileVProgOptic C numInputs ops).rows.flatMap (fun g => g.out.wires)).map Prod.fst =
      List.range (countMulOps ops) := by
  simpa only [Nat.zero_add, compileVProgOptic] using optic_slots C ops ⟨#[],0,[]⟩ rfl

theorem compileVProgOptic_numAuxWitnessWires (numInputs : Nat) (ops : List (VOp R)) :
    numAuxWitnessWires (compileVProgOptic C numInputs ops) = countMulOps ops := by
  simpa only [numAuxWitnessWires, List.length_map, List.length_range] using
    congrArg List.length (compileVProgOptic_slots C numInputs ops)
end

/-- Run the array receiver once, retaining only its multiplication results
for the witness. The full working tape is discarded at the boundary. -/
@[expose] def collectProducts (p : Array R) (s : (Array R × Bool) × Array R)
    (op : VOp R) : (Array R × Bool) × Array R :=
  let dst := s.1.1.size
  let t := evalVOpExec (plainReceiverAlg C) p s.1 op
  (t, if isMulOp op then s.2.push (t.1[dst]?.getD C.zero) else s.2)

@[expose] def opticWires (inputs : List R) (ops : List (VOp R)) : Array R :=
  (ops.foldl (collectProducts C inputs.toArray) ((#[],true),#[])).2


omit [DecidableEq R] in
theorem compileVProgOptic_linear (numInputs : Nat) (ops : List (VOp R))
    (linear : ∀ op ∈ ops, isMulOp op = false) :
    numAuxWitnessWires (compileVProgOptic C numInputs ops) = 0 := by
  rw [compileVProgOptic_numAuxWitnessWires, countMulOps]
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.countP_cons, linear op List.mem_cons_self,
      ih (fun x hx => linear x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem collect_fst (p : Array R) (ops : List (VOp R)) (s : (Array R × Bool) × Array R) :
    (ops.foldl (collectProducts C p) s).1 =
      ops.foldl (evalVOpExec (plainReceiverAlg C) p) s.1 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, ih]; rfl

theorem opticWires_size (inputs : List R) (ops : List (VOp R)) :
    (opticWires C inputs ops).size = countMulOps ops := by
  suffices h : ∀ s, (ops.foldl (collectProducts C inputs.toArray) s).2.size =
      s.2.size + countMulOps ops by
    simpa [opticWires] using h ((#[],true),#[])
  induction ops with
  | nil => simp [countMulOps]
  | cons op ops ih =>
    intro s
    rw [List.foldl_cons, ih]
    cases op <;> simp [collectProducts, countMulOps, List.countP_cons, isMulOp,
      Nat.add_assoc, Nat.add_comm 1]

private def RowsHold (p w : Array R) (rows : List (GateRow R)) : Prop :=
  rows.all (fun g => let t := g.eval C p w; decide (C.mul t.1 t.2.1 = t.2.2)) = true

private theorem hold_cons (p w : Array R) (rows : List (GateRow R)) (a b c : SparseAffine R) :
    RowsHold C p w (⟨a,b,c⟩ :: rows) ↔
      RowsHold C p w rows ∧ C.mul (a.eval C p w) (b.eval C p w) = c.eval C p w := by
  simp only [RowsHold, List.all_cons, Bool.and_eq_true, GateRow.eval, and_comm]
  exact and_congr (iff_of_eq decide_eq_true_eq) Iff.rfl

private def Matches (p w : Array R) (s : OpticState R) (t : (Array R × Bool) × Array R) : Prop :=
  s.aux = t.2.size ∧
  (RowsHold C p w s.revRows ↔ Agrees C w (t.2.toList, t.1.2)) ∧
  (RowsHold C p w s.revRows → (s.env.toList.map (fun a => (SparseAffine.Accumulator.emit C a).eval C p w)) = t.1.1.toList)

private theorem matches_init (p w : Array R) :
    Matches C p w ⟨#[],0,[]⟩ ((#[],true),#[]) :=
  ⟨rfl, ⟨fun _ => ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩, fun _ => rfl⟩,
    fun _ => rfl⟩

omit [DecidableEq R] in
private theorem eval_read (p w : Array R) (s : OpticState R) (t : Array R)
    (h : s.env.toList.map (fun a => (SparseAffine.Accumulator.emit C a).eval C p w) = t.toList) (i : Nat) :
    (SparseAffine.Accumulator.emit C (s.read C i)).eval C p w = t[i]?.getD C.zero := by
  have eq := congrArg (fun xs : List R => xs[i]?) h
  simp only [List.getElem?_map, Array.getElem?_toList] at eq
  rw [← eq, OpticState.read]
  cases s.env[i]? <;> rfl

private theorem matches_step (p w : Array R) (s : OpticState R) (t : (Array R × Bool) × Array R)
    (op : VOp R) (h : Matches C p w s t) :
    Matches C p w (opticStep C s op) (collectProducts C p t op) := by
  rcases t with ⟨⟨xs,ok⟩,prod⟩
  rcases h with ⟨n,rows,env⟩
  dsimp only at n rows env
  by_cases pass : RowsHold C p w s.revRows
  · have hw := rows.mp pass
    have he := env pass
    have hr := eval_read C p w s xs he
    have hemit (k : R) : SparseAffine.Accumulator.emit C {offset := k} = {offset := k} := rfl
    have hinput (i : Nat) :
        SparseAffine.Accumulator.emit C {offset := C.zero, inputs := {(i,C.one)}} =
          {offset := C.zero, inputs := [(i,C.one)]} := rfl
    cases op <;> simp only [Matches, opticStep, collectProducts, isMulOp, evalVOpExec, readTape,
      plainReceiverAlg, ↓reduceIte, Bool.false_eq_true, Array.getElem?_push_size,
      Option.getD_some, Array.size_push, Array.toList_push, Array.length_toList, n,
      hold_cons, agrees_snoc, agrees_assert, pass, hw, he, List.map_append, List.map_cons,
      List.map_nil, SparseAffine.Accumulator.eval_plus, SparseAffine.Accumulator.eval_scale,
      SparseAffine.Accumulator.eval_ofRow, hemit, hinput, hr, C.ringMul_neg_left,
      C.one_mul, decide_eq_true_eq, true_and, true_implies, iff_self, and_true]
    all_goals simp [SparseAffine.eval, evalCoeff, C.one_mul, C.add_zero, C.mul_one]
    exact Eq.symm
  · have hw := mt rows.mpr pass
    cases op <;> simp only [Matches, opticStep, collectProducts, isMulOp, evalVOpExec,
      ↓reduceIte, Bool.false_eq_true, Array.size_push, Array.toList_push, n, hold_cons,
      agrees_snoc, agrees_assert, pass, hw, false_and, false_implies, iff_self, and_true]

private theorem matches_fold (p w : Array R) (ops : List (VOp R)) (s : OpticState R)
    (t : (Array R × Bool) × Array R) (h : Matches C p w s t) :
    Matches C p w (ops.foldl (opticStep C) s) (ops.foldl (collectProducts C p) t) := by
  induction ops generalizing s t with
  | nil => exact h
  | cons op ops ih => exact ih _ _ (matches_step C p w s t op h)

private theorem matches_witness :
    let ops : List (VOp Int) := [.loadInput 0, .mulWires 0 0]
    Matches intRingModel #[3] #[9] (ops.foldl (opticStep intRingModel) ⟨#[],0,[]⟩)
      (ops.foldl (collectProducts intRingModel #[3]) ((#[],true),#[])) :=
  matches_fold intRingModel #[3] #[9] _ _ _ (matches_init intRingModel _ _)

theorem compileVProgOptic_exact (numInputs : Nat) (ops : List (VOp R)) (inputs : List R)
    (w : Array R) :
    (compileVProgOptic C numInputs ops).evalClear C inputs.toArray w = true ↔
      (evalVProg C inputs ops).2 = true ∧ ∀ i, i < (opticWires C inputs ops).size →
        w[i]?.getD C.zero = (opticWires C inputs ops)[i]?.getD C.zero := by
  have h := (matches_fold C _ _ ops _ _ (matches_init C inputs.toArray w)).2.1
  have e := Aurora.Exec.evalVProgExec_eq_spec (plainReceiverAlg C) inputs ops
  rw [evalVProgAlg_plain_eq] at e
  rw [collect_fst] at h
  rw [← e]
  simpa only [ProvableCircuit.evalClear, compileVProgOptic, List.all_reverse, RowsHold, Agrees,
    Array.length_toList, read_list, opticWires, evalVProgExec, Prod.map, id] using h

theorem opticWires_complete (numInputs : Nat) (ops : List (VOp R)) (inputs : List R) :
    (compileVProgOptic C numInputs ops).evalClear C inputs.toArray (opticWires C inputs ops) = true ↔
      (evalVProg C inputs ops).2 = true := by
  rw [compileVProgOptic_exact]
  exact ⟨And.left, fun ok => ⟨ok, fun _ _ => rfl⟩⟩

theorem compileVProgOptic_iff_evalVProg (numInputs : Nat) (ops : List (VOp R)) (inputs : List R) :
    (∃ w, (compileVProgOptic C numInputs ops).evalClear C inputs.toArray w = true) ↔
      (evalVProg C inputs ops).2 = true :=
  ⟨fun ⟨w,hw⟩ => ((compileVProgOptic_exact C numInputs ops inputs w).mp hw).1,
    fun h => ⟨_, (opticWires_complete C numInputs ops inputs).mpr h⟩⟩


/-! ## Symbolic CSR gates

Run the same CSR assignment solver over affine forms. Annotate each operation
with the number of *preceding products in CSR order*, so witness addresses do
not depend on the topological order used by the solver. -/

omit [DecidableEq R] in
section
namespace Csr
open Aurora.Exec.OpenHypergraph

abbrev Edge (R : Type) := (DiffHgOp R × Nat) × List Nat × List Nat

@[expose] def numbered : Nat → List (DiffHgOp R × List Nat × List Nat) → List (Edge R)
  | _, [] => []
  | i, e :: es => ((e.1, i), e.2) :: numbered (if isProduct e.1 then i+1 else i) es

@[expose] def forget (e : Edge R) := (e.1.1, e.2)

theorem numbered_forget (i : Nat) (es : List (DiffHgOp R × List Nat × List Nat)) :
    (numbered i es).map forget = es := by
  induction es generalizing i <;> simp_all [numbered, forget]

@[expose] def leaf (i : Nat) : SparseAffine R := ⟨C.zero, [(i,C.one)], []⟩
@[expose] def slot (i : Nat) : SparseAffine R := ⟨C.zero, [], [(i,C.one)]⟩
@[expose] def lit (r : R) : SparseAffine R := ⟨r, [], []⟩
@[expose] def read (p w : Array R) (a : SparseAffine R) := a.eval C p w

theorem read_slot (p w : Array R) (i : Nat) :
    read C p w (slot C i) = w[i]?.getD C.zero := by
  simp [read, slot, SparseAffine.eval, evalCoeff, C.one_mul, C.add_zero]

theorem read_leaf (p w : Array R) :
    ((List.range p.size).map (leaf C)).map (read C p w) = p.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have lt : i < p.size := by simpa using hi
    simp [read, leaf, SparseAffine.eval, evalCoeff, C.one_mul, C.add_zero, lt]

/-- Keep the symbolic graph in the same representation as the instruction
compiler. A matrix row consumes each scaled column immediately. -/
@[expose] def accumulateGate (a : DiffHgOp R × Nat) (xs : List (SparseAffine.Accumulator R)) :
    List (SparseAffine.Accumulator R) :=
  let z : SparseAffine.Accumulator R := {offset := C.zero}
  match a.1 with
  | .const c => [{offset := c}]
  | .copy k => List.replicate k (xs.headD z)
  | .add => [SparseAffine.Accumulator.plus C (xs.headD z) (xs.tail.headD z)]
  | .scale k => [SparseAffine.Accumulator.scale C k (xs.headD z)]
  | .mul => [SparseAffine.Accumulator.ofRow C (slot C a.2)]
  | .matVec r c w =>
    let x := xs.toArray
    let js := List.range c
    (List.range r).map fun i =>
      js.foldl (fun acc j => SparseAffine.Accumulator.plus C acc
        (SparseAffine.Accumulator.scale C (w.getD (i*c+j) C.zero) (x.getD j z))) z

theorem accumulateGate_length (a : DiffHgOp R × Nat) (xs : List (SparseAffine.Accumulator R)) :
    (accumulateGate C a xs).length = hgOutputs a.1 := by
  rcases a with ⟨op,i⟩; cases op <;> simp [accumulateGate, hgOutputs]

/-- Replay the linear part after cutting the products at witness slots. -/
@[expose] def cutGate (w : Array R) (a : DiffHgOp R × Nat) (xs : List R) : List R :=
  if isProduct a.1 then [w[a.2]?.getD C.zero] else gate C a.1 xs

@[expose] def observe (p w : Array R) (a : SparseAffine.Accumulator R) := read C p w (SparseAffine.Accumulator.emit C a)

theorem observe_inputs (p w : Array R) (xs : List (SparseAffine R)) :
    (xs.map (SparseAffine.Accumulator.ofRow C)).map (observe C p w) = xs.map (read C p w) := by
  rw [List.map_map]
  apply List.map_congr_left
  exact fun x _ => SparseAffine.Accumulator.eval_ofRow C p w x

private theorem observe_sum (p w : Array R) (js : List Nat)
    (f : Nat → SparseAffine.Accumulator R) (z : SparseAffine.Accumulator R) :
    observe C p w (js.foldl (fun acc j => SparseAffine.Accumulator.plus C acc (f j)) z) =
      C.add (observe C p w z) ((js.map fun j => observe C p w (f j)).foldr C.add C.zero) := by
  induction js generalizing z with
  | nil => exact (C.add_zero _).symm
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.foldr_cons]
    simp only [observe, read, SparseAffine.Accumulator.eval_plus, C.add_assoc]

private theorem observe_head (p w : Array R) (xs : List (SparseAffine.Accumulator R)) :
    observe C p w (xs.headD {offset := C.zero}) = (xs.map (observe C p w)).headD C.zero := by
  cases xs <;> rfl

theorem accumulateGate_eval (p w : Array R) (a : DiffHgOp R × Nat) (xs : List (SparseAffine.Accumulator R)) :
    (accumulateGate C a xs).map (observe C p w) = cutGate C w a (xs.map (observe C p w)) := by
  have hscale (k : R) (x : SparseAffine.Accumulator R) :
      observe C p w (SparseAffine.Accumulator.scale C k x) = C.mul k (observe C p w x) :=
    SparseAffine.Accumulator.eval_scale C p w k x
  have hplus (x y : SparseAffine.Accumulator R) :
      observe C p w (SparseAffine.Accumulator.plus C x y) = C.add (observe C p w x) (observe C p w y) :=
    SparseAffine.Accumulator.eval_plus C p w x y
  have hslot (i : Nat) : observe C p w (SparseAffine.Accumulator.ofRow C (slot C i)) = w[i]?.getD C.zero :=
    (SparseAffine.Accumulator.eval_ofRow C p w (slot C i)).trans (read_slot C p w i)
  have hz : observe C p w {offset := C.zero} = C.zero := rfl
  rcases a with ⟨op,i⟩
  cases op with
  | const => rfl
  | copy | scale | add | mul =>
    simp only [accumulateGate, cutGate, gate, isProduct, hscale, hplus, observe_head, hslot,
      List.map_tail, List.map_cons, List.map_nil, List.map_replicate, Bool.false_eq_true, ↓reduceIte]
  | matVec r c m =>
    have hget (j : Nat) : observe C p w (xs.toArray.getD j {offset := C.zero}) =
        (xs.map (observe C p w)).toArray.getD j C.zero := by
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
      cases xs[j]? <;> rfl
    simp only [accumulateGate, cutGate, isProduct, gate, hgMatVec, List.map_map, Function.comp_def,
      Bool.false_eq_true, ↓reduceIte, observe_sum, hz, C.zero_add, hscale, hget]

/-- Row-facing interface for callers supplying arbitrary sparse lists. -/
@[expose] def affineGate (a : DiffHgOp R × Nat) (xs : List (SparseAffine R)) :
    List (SparseAffine R) :=
  (accumulateGate C a (xs.map (SparseAffine.Accumulator.ofRow C))).map (SparseAffine.Accumulator.emit C)

theorem affineGate_length (a : DiffHgOp R × Nat) (xs : List (SparseAffine R)) :
    (affineGate C a xs).length = hgOutputs a.1 := by
  rw [affineGate, List.length_map, accumulateGate_length]

theorem affineGate_eval (p w : Array R) (a : DiffHgOp R × Nat) (xs : List (SparseAffine R)) :
    (affineGate C a xs).map (read C p w) = cutGate C w a (xs.map (read C p w)) := by
  rw [affineGate, List.map_map]
  exact (accumulateGate_eval C p w a _).trans (congrArg (cutGate C w a) (observe_inputs C p w xs))

private theorem read_head (p w : Array R) (xs : List (SparseAffine R)) :
    read C p w (xs.headD (lit C.zero)) = (xs.map (read C p w)).headD C.zero := by
  cases xs <;> rfl

@[expose] def productRows (v : Nat → SparseAffine R) (e : Edge R) : List (GateRow R) :=
  if isProduct e.1.1 then
    let xs := e.2.1.map v
    [⟨xs.headD (lit C.zero), xs.tail.headD (lit C.zero), slot C e.1.2⟩]
  else []

theorem slots (v : Nat → SparseAffine R) (es : List (DiffHgOp R × List Nat × List Nat))
    (i : Nat) :
    (((numbered i es).flatMap (productRows C v)).flatMap (fun r => r.out.wires)).map Prod.fst =
      List.range' i ((es.map Prod.fst).countP isProduct) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    cases h : isProduct e.1 <;> simp [numbered, productRows, slot, h, ih, List.range']

theorem productRows_iff (v : Nat → SparseAffine R) (p w : Array R) (e : Edge R) :
    (∀ g ∈ productRows C v e,
        C.mul (g.left.eval C p w) (g.right.eval C p w) = g.out.eval C p w) ↔
      cutGate C w e.1 (e.2.1.map (read C p w ∘ v)) =
        gate C e.1.1 (e.2.1.map (read C p w ∘ v)) := by
  cases h : e.1.1 with
  | mul =>
    simp only [productRows, h, isProduct, cutGate, gate, ↓reduceIte, List.mem_singleton,
      forall_eq, List.cons.injEq, and_true]
    change C.mul (read C p w _) (read C p w _) = read C p w (slot C _) ↔ _
    rw [read_head, read_head, read_slot, List.map_tail, List.map_map, eq_comm]
  | const | scale | copy | matVec | add => simp [productRows, cutGate, h, isProduct]


@[expose] def productValues (v : Nat → R) : List (DiffHgOp R × List Nat × List Nat) → List R
  | [] => []
  | e :: es =>
    if isProduct e.1 then
      (gate C e.1 (e.2.1.map v)).headD C.zero :: productValues v es
    else productValues v es

theorem cut_honest (v : Nat → R) (es : List (DiffHgOp R × List Nat × List Nat))
    (pre : List R) (e : Edge R) (he : e ∈ numbered pre.length es) :
    cutGate C (pre ++ productValues C v es).toArray e.1 (e.2.1.map v) =
      gate C e.1.1 (e.2.1.map v) := by
  induction es generalizing pre with
  | nil => contradiction
  | cons a es ih =>
    rw [numbered, List.mem_cons] at he
    rcases he with rfl | hm
    · cases h : a.1 with
      | mul =>
        simp only [cutGate, h, isProduct, ↓reduceIte, productValues, List.getElem?_toArray,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      | const | add | scale | copy | matVec => simp [cutGate, isProduct]
    · rw [productValues]
      split
      · rename_i hp
        rw [ite_eq_left hp] at hm
        rw [← List.singleton_append, ← List.append_assoc]
        exact ih _ (by simpa using hm)
      · rename_i hp
        rw [ite_eq_right hp] at hm
        exact ih _ hm

@[expose] def pin (a : SparseAffine R) (y : R) : GateRow R := ⟨a, lit C.one, lit y⟩

theorem pins_iff (v : Nat → SparseAffine R) (p w : Array R) (ts : List Nat) (ys : List R)
    (len : ts.length = ys.length) :
    (∀ g ∈ List.zipWith (pin C) (ts.map v) ys,
      C.mul (g.left.eval C p w) (g.right.eval C p w) = g.out.eval C p w) ↔
      ts.map (read C p w ∘ v) = ys := by
  induction ts generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i ts ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.map_cons, List.zipWith_cons_cons, List.forall_mem_cons, ih ys len,
        List.cons.injEq]
      exact and_congr_left fun _ => by
        change C.mul _ C.one = y ↔ _
        rw [C.mul_one]; rfl

theorem pins_slots (as : List (SparseAffine R)) (ys : List R) :
    (List.zipWith (pin C) as ys).flatMap (fun r => r.out.wires) = [] := by
  induction as generalizing ys with
  | nil => rfl
  | cons _ _ ih =>
    cases ys <;> simp [pin, lit, ih]

end Csr
end

end Aurora.Proof.ProvableCircuit
end
