module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackSched

/-!
# Size of the shared Cancun schedule before the deployment check

Charge two cheap instructions locally to each operand. Count any delayed work
in excess of this amount once per remaining consumer. A multiple-use definition
is either cheap already or replaced by a two-instruction reload. A single-use
definition transfers its excess to its only consumer. This bounds the raw
bytecode independently of both the clipping threshold and EIP-170.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.JauneEvm.StackSched
open Aurora.Core.Syntax Aurora.Mounts.JauneEvmMount
open StackMount

private theorem count_fold (i : Nat) (indices : List Nat) (a : Array Nat) (hi : i < a.size) :
    (indices.foldl (fun counts j => counts.modify j (· + 1)) a)[i]? =
      some (a[i] + indices.count i) := by
  induction indices generalizing a with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih _ (by rw [Array.size_modify]; exact hi),
      Array.getElem_modify, List.count_cons]
    by_cases h : j = i
    · subst j; simp [Nat.add_assoc, Nat.add_comm]
    · simp [h, beq_eq_false_iff_ne.mpr h]

/-- The count array includes each consuming operation exactly once per wire. -/
theorem fanout_exact {R : Type} (prog : List (VOp R)) {i : Nat} (h : i < prog.length) :
    (fanout prog)[i]?.getD 0 = (prog.flatMap consumers).count i := by
  rw [fanout, count_fold i _ _ (by simpa using h), Array.getElem_replicate, Nat.zero_add]
  rfl

private def bytes (ops : List CancunOp) := (ops.flatMap encode).length

private theorem bytes_append (a b : List CancunOp) :
    bytes (a ++ b) = bytes a + bytes b := by rw [bytes, List.flatMap_append, List.length_append]; rfl

private theorem bytes_cons (o : CancunOp) (os : List CancunOp) :
    bytes (o :: os) = (encode o).length + bytes os := by rw [bytes, List.flatMap_cons, List.length_append]; rfl

private theorem push_length (n : Nat) : (encode (push n)).length ≤ 33 := by
  have le (w : Nat) (v : EvmWord) : (encode (.push w v)).length ≤ 33 := by
    change ((wordToBytes32BE v).drop (32 - w)).length + 1 ≤ 33
    simp only [List.length_drop, wordToBytes32BE, List.length_map, List.length_range]
    omega
  exact le _ _

private theorem modulus_length (modulusP d : Nat) : (encode (modulusAt d modulusP)).length ≤ 33 := by
  unfold modulusAt
  split
  · exact Nat.le_of_lt (by decide : 1 < 33)
  · exact push_length _

private theorem guards_length (modulusP arity : Nat) : bytes (guards arity modulusP) ≤ 68 + 37 * arity := by
  have bound (indices : List Nat) :
      bytes (indices.flatMap fun i => [CancunOp.dup 2, push (32 * i), .calldataload,
        .lt, .andOp]) ≤ 37 * indices.length := by
    induction indices with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      rw [List.flatMap_cons, bytes_append, List.length_cons, bytes_cons, bytes_cons]
      change 1 + ((encode (push (32*i))).length + 3) + _ ≤ _
      have h := push_length (32*i)
      omega
  have ht := bound (List.range arity)
  rw [List.length_range] at ht
  rw [guards, bytes_append, bytes_cons, bytes_cons, bytes_cons]
  change (encode (push modulusP)).length + (1 + ((encode (push (32*arity))).length + 1)) + _ ≤ _
  have hi := push_length (32*arity)
  have hp := push_length modulusP
  omega

/-- One PUSH with up to 32 data bytes followed by a load fits 34 bytes.
Reserve 34 bytes for the first extra instruction (a full modulus
and SUB for a complemented literal) and 25 for each remaining one.
Thus a binary gate combining two cheap leaves needs at most
5 * 25 + 9 = 134 new credits, leaving room for a spill. -/
private def credit (w : Wire) : Nat :=
  25 * (w.size - 2) + 9 * min (w.size - 2) 1

private def Costed (w : Wire) : Prop :=
  0 < w.size ∧
  (∀ d, bytes (w.emit d) ≤ 34 + credit w) ∧
  (∀ f, w.test = some f → bytes (f ()) ≤ 36 + credit w)

private theorem residual_length {w : Wire} (hw : Costed w) :
    bytes (residual w) ≤ 36 + credit w := by
  unfold residual
  split
  · rw [bytes_append]
    change bytes (w.emit 1) + 2 ≤ _
    have := hw.2.1 1
    omega
  · exact hw.2.2 _ ‹_›

private theorem literal_cost (n : Nat) (modulusP : Nat := p251) : Costed (literal n modulusP) := by
  refine ⟨Nat.zero_lt_succ _, fun _ => ?_, fun _ h => by cases h⟩
  change bytes [push (n%modulusP)] ≤ 34
  rw [bytes_cons]
  exact Nat.le_trans (push_length _) (by decide)

private theorem input_cost (i : Nat) : Costed (input i) := by
  refine ⟨Nat.zero_lt_succ _, fun _ => ?_, fun _ h => by cases h⟩
  change bytes [push (32*i), .calldataload] ≤ 34
  rw [bytes_cons]
  exact Nat.add_le_add (push_length _) (Nat.le_refl 1)

private theorem reload_cost (i : Nat) : Costed (reload i) := by
  refine ⟨Nat.zero_lt_succ _, fun _ => ?_, fun _ h => by cases h⟩
  change bytes [push (address i), .mload] ≤ 34
  rw [bytes_cons]
  exact Nat.add_le_add (push_length _) (Nat.le_refl 1)

/-- The Ershov score counts live expression operands, excluding the
shared modulus and scratch flag. The emitted schedule evaluates the larger
score first and realizes the smaller of the two candidate stack demands.
Equal scores favor the no-SWAP layout. -/
theorem binary_pressure (op : CancunOp) (x y : Wire) (q d : Nat) :
    let w := binary op x y q
    w.pressure = min (max x.pressure (1 + y.pressure)) (max y.pressure (1 + x.pressure)) ∧
      if x.pressure < y.pressure then
        w.pressure = max y.pressure (1 + x.pressure) ∧
        w.emit d = y.emit d ++ [modulusAt (d+1) q] ++ [.swap 1] ++ x.emit (d+2) ++ [op]
      else if y.pressure < x.pressure then
        w.pressure = max x.pressure (1 + y.pressure) ∧
        w.emit d = x.emit d ++ y.emit (d+1) ++ [modulusAt (d+2) q] ++ [.swap 2, op]
      else
        w.pressure = x.pressure + 1 ∧
        w.emit d = [modulusAt d q] ++ y.emit (d+1) ++ x.emit (d+2) ++ [op] := by
  simp only [binary]
  constructor
  · split <;> omega
  split
  · exact ⟨by split <;> omega, rfl⟩
  · split <;> exact ⟨by split <;> omega, rfl⟩

private theorem binary_length (modulusP : Nat) {x y : Wire} (hx : Costed x) (hy : Costed y)
    {op : CancunOp} (hop : (encode op).length = 1) (d : Nat) :
    bytes ((binary op x y modulusP).emit d) ≤ 103 + credit x + credit y := by
  have := hx.2.1 d
  have := hx.2.1 (d+2)
  have := hy.2.1 d
  have := hy.2.1 (d+1)
  have := modulus_length modulusP d
  have := modulus_length modulusP (d+1)
  have := modulus_length modulusP (d+2)
  have h := (binary_pressure op x y modulusP d).2
  by_cases h₁ : x.pressure < y.pressure
  · rw [ite_eq_left h₁] at h
    rw [h.2]
    simp only [bytes_append, bytes_cons, hop, show bytes [] = 0 from rfl,
      show (encode (.swap 1)).length = 1 from rfl]
    omega
  · rw [ite_eq_right h₁] at h
    split at h <;> rw [h.2]
    · simp only [bytes_append, bytes_cons, hop, show bytes [] = 0 from rfl,
        show (encode (.swap 2)).length = 1 from rfl]
      omega
    · simp only [bytes_append, bytes_cons, hop, show bytes [] = 0 from rfl]
      omega

private theorem binary_cost (modulusP : Nat) {x y : Wire} (hx : Costed x) (hy : Costed y)
    {op : CancunOp} (hop : (encode op).length = 1) : Costed (binary op x y modulusP) := by
  refine ⟨Nat.zero_lt_succ _, fun d => ?_, fun _ h => by cases h⟩
  refine Nat.le_trans (binary_length modulusP hx hy hop d) ?_
  have := hx.1
  have := hy.1
  simp only [credit, binary]
  omega

private theorem twin_cost (modulusP : Nat) {x : Wire} (hx : Costed x)
    {op : CancunOp} (hop : (encode op).length = 1) : Costed (twin op x modulusP) := by
  refine ⟨Nat.zero_lt_succ _, fun d => ?_, fun _ h => by cases h⟩
  have := hx.1
  have := hx.2.1 0
  have := modulus_length modulusP d
  simp only [credit] at *
  simp only [twin, bytes_append, bytes_cons, show (encode (.dup 1)).length = 1 from rfl,
    hop, show bytes [] = 0 from rfl]
  omega

private theorem complement_cost (modulusP : Nat) {y : Wire} (hy : Costed y) : Costed (complement y modulusP) := by
  refine ⟨Nat.zero_lt_succ _, fun d => ?_, fun _ h => by cases h⟩
  have := hy.1
  have := hy.2.1 d
  have := modulus_length modulusP (d+1)
  simp only [credit] at *
  simp only [complement, bytes_append, bytes_cons, show (encode .sub).length = 1 from rfl,
    show bytes [] = 0 from rfl]
  omega

private theorem difference_cost (modulusP : Nat) {x y : Wire} (hx : Costed x) (hy : Costed y) :
    Costed (difference x y modulusP) := by
  have h := binary_cost modulusP hx (complement_cost modulusP hy) (op := .addmod) rfl
  refine ⟨h.1, h.2.1, ?_⟩
  intro f hf
  simp only [difference, Option.some.injEq] at hf
  subst f
  rw [bytes_append, bytes_append]
  change _ + 2 ≤ _
  have := hx.2.1 1
  have := hy.2.1 2
  simp only [credit] at *
  simp only [difference, complement, binary]
  omega

/-- Remaining byte credit of references to already defined wires. A future wire
(or malformed read) contributes zero until its definition is scheduled. -/
private def pending (ws : Array Wire) (is : List Nat) : Nat :=
  (is.map fun i => credit (wireAt ws i)).sum

private theorem pending_nil (ws : Array Wire) : pending ws [] = 0 := rfl

private theorem pending_cons (ws : Array Wire) (i : Nat) (is : List Nat) :
    pending ws (i :: is) = credit (wireAt ws i) + pending ws is := by
  rw [pending, List.map_cons, List.sum_cons]
  rfl

private theorem pending_append (ws : Array Wire) (xs ys : List Nat) :
    pending ws (xs ++ ys) = pending ws xs + pending ws ys := by
  induction xs with
  | nil => rw [List.nil_append, pending_nil, Nat.zero_add]
  | cons x xs ih => rw [List.cons_append, pending_cons, ih, pending_cons, Nat.add_assoc]

private theorem pending_push (ws : Array Wire) (w : Wire) (is : List Nat) :
    pending (ws.push w) is = pending ws is + is.count ws.size * credit w := by
  induction is with
  | nil => simp [pending_nil]
  | cons i is ih =>
    rw [pending_cons, ih, pending_cons, List.count_cons, Nat.add_mul]
    by_cases h : i = ws.size
    · subst i
      have z : wireAt ws ws.size = literal 0 := by
        rw [wireAt, Array.getElem?_eq_none (Nat.le_refl _)]
        rfl
      rw [beq_self_eq_true, ite_eq_left rfl, Nat.one_mul, z,
        show credit (literal 0) = 0 by rfl, wireAt, Array.getElem?_push_size, Option.getD_some]
      omega
    · simp only [wireAt, Array.getElem?_push, h, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]

private theorem pending_empty (is : List Nat) : pending #[] is = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [pending_cons, ih]
    have h : wireAt #[] i = literal 0 := by
      rw [wireAt, Array.getElem?_eq_none (Nat.zero_le _)]
      rfl
    rw [h]
    rfl

private def Seed (inputs : Array Wire) : Prop :=
  ∀ i, Costed (wireAt inputs i) ∧ (wireAt inputs i).size ≤ 2

private theorem input_seed (arity : Nat) :
    Seed ((List.range arity).map input).toArray := by
  intro i
  simp only [wireAt, List.getElem?_toArray, List.getElem?_map]
  cases (List.range arity)[i]? with
  | none => exact ⟨literal_cost 0, by decide⟩
  | some j => exact ⟨input_cost j, Nat.le_refl 2⟩

private theorem memory_seed (arity : Nat) : Seed (memoryInputs arity).toArray := by
  intro i
  simp only [memoryInputs, wireAt, List.getElem?_toArray, List.getElem?_map]
  cases (List.range arity)[i]? with
  | none => exact ⟨literal_cost 0, by decide⟩
  | some j =>
    refine ⟨⟨Nat.zero_lt_succ _, fun _ => ?_, fun _ h => by cases h⟩, Nat.le_refl 2⟩
    change bytes [push (0x2000 + 32*j), .mload] ≤ 34
    rw [bytes_cons]
    exact Nat.add_le_add (push_length _) (Nat.le_refl 1)

private def Accounted (ws : Array Wire) : Prop := ∀ i, Costed (wireAt ws i)

private theorem Accounted.push {ws : Array Wire} {w : Wire} (h : Accounted ws) (hw : Costed w) :
    Accounted (ws.push w) := by
  intro i
  rw [wireAt, Array.getElem?_push]
  split
  · exact hw
  · exact h i

/-- Each operation pays for either its spill or its single deferred use. -/
private def Pays (s : Stage) (is : List Nat) (w : Wire) : Prop :=
  Costed w ∧ credit w ≤ 204 + pending s.wires is ∧
    bytes (w.emit 1) + 34 ≤ 204 + pending s.wires is

private theorem pays_small {s : Stage} {is : List Nat} {w : Wire} (h : Costed w)
    (hc : credit w ≤ 136 + pending s.wires is) : Pays s is w := by
  have := h.2.1 1
  exact ⟨h, by omega, by omega⟩

private theorem pays_neg (modulusP : Nat) {s : Stage} {is : List Nat} {x y : Wire}
    (hx : Costed x) (hy : Costed y)
    (h : credit x + credit y ≤ pending s.wires is) :
    credit (binary .addmod x (complement y modulusP) modulusP) ≤ 204 + pending s.wires is ∧
    bytes ((binary .addmod x (complement y modulusP) modulusP).emit 1) + 34 ≤ 204 + pending s.wires is := by
  have := binary_length modulusP hx (complement_cost modulusP hy) (op := .addmod) rfl 1
  simp only [credit, binary, complement] at h this ⊢
  constructor <;> omega

private def StepBound (s t : Stage) (is rest : List Nat) : Prop :=
  Accounted t.wires ∧ t.wires.size ≤ s.wires.size + 1 ∧
    bytes t.ops + pending t.wires rest ≤
      204 + bytes s.ops + pending s.wires is + pending s.wires rest

private theorem paid_bind {s : Stage} {w : Wire} {is rest : List Nat} {uses : Array Nat}
    (hs : Accounted s.wires) (hr : rest.count s.wires.size ≤ uses[s.wires.size]?.getD 0)
    (hw : Pays s is w) :
    StepBound s (bindWire uses s w) is rest := by
  obtain ⟨cost, hc, he⟩ := hw
  unfold bindWire StepBound
  split
  · refine ⟨hs.push (reload_cost s.slots), by simp, ?_⟩
    simp only [Stage.ops, Array.toList_append, bytes_append, pending_push,
      show credit (reload s.slots) = 0 from rfl, Nat.mul_zero, spill, bytes_cons]
    have := push_length (address s.slots)
    rw [show (encode .mstore).length = 1 from rfl, show bytes [] = 0 from rfl]
    omega
  · rename_i h
    refine ⟨hs.push cost, by simp, ?_⟩
    have hone : rest.count s.wires.size * credit w ≤ credit w := by
      by_cases tiny : w.size ≤ 2
      · simp [credit, Nat.sub_eq_zero_of_le tiny]
      · have : rest.count s.wires.size ≤ 1 := by omega
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (credit w) this
    simp only [Stage.ops, pending_push]
    omega

private theorem step_bound (modulusP : Nat) {s : Stage} {inputs : Array Wire} {uses : Array Nat}
    (hi : Seed inputs) (hs : Accounted s.wires)
    (op : VOp Nat) {rest : List Nat}
    (hr : rest.count s.wires.size ≤ uses[s.wires.size]?.getD 0) :
    StepBound s (scheduleStep inputs uses s op modulusP) (consumers op) rest := by
  cases op <;> simp only [scheduleStep, consumers]
  case loadConst n =>
    apply paid_bind hs hr
    exact pays_small (literal_cost n modulusP) (by simp [credit, literal])
  case loadInput i =>
    apply paid_bind hs hr
    exact pays_small (hi i).1 (by have := (hi i).2; unfold credit; omega)
  case addWires i j | mulWires i j =>
    apply paid_bind hs hr
    split
    · apply pays_small (twin_cost modulusP (hs i) rfl)
      simp only [pending_cons, pending_nil, credit, twin]
      omega
    · apply pays_small (binary_cost modulusP (hs i) (hs j) rfl)
      simp only [pending_cons, pending_nil, credit, binary]
      omega
  case subWires i j =>
    apply paid_bind hs hr
    split
    · exact pays_small (literal_cost 0) (by simp [credit, literal])
    · exact ⟨difference_cost modulusP (hs i) (hs j), pays_neg modulusP (hs i) (hs j) (by simp [pending_cons, pending_nil])⟩
  case negWire i =>
    apply paid_bind hs hr
    exact ⟨binary_cost modulusP (literal_cost 0) (complement_cost modulusP (hs i)) rfl,
      pays_neg modulusP (literal_cost 0) (hs i) (by simp [pending_cons, pending_nil, credit, literal])⟩
  case scaleWire k i =>
    apply paid_bind hs hr
    apply pays_small (binary_cost modulusP (literal_cost k modulusP) (hs i) rfl)
    simp only [pending_cons, pending_nil, credit, binary, literal]
    omega
  case assertZero i =>
    refine ⟨hs, Nat.le_succ _, ?_⟩
    have := residual_length (hs i)
    simp only [Stage.ops, Array.toList_append, bytes_append, pending_cons]
    omega

private theorem fold_bound (modulusP : Nat) (inputs : Array Wire) (uses : Array Nat)
    (hi : Seed inputs) (ops : List (VOp Nat)) (s : Stage) (t : Nat)
    (hs : Accounted s.wires) (hsize : s.wires.size + ops.length ≤ t)
    (hr : ∀ i, i < t → (ops.flatMap consumers).count i ≤ uses[i]?.getD 0) :
    bytes (ops.foldl (fun s op => scheduleStep inputs uses s op modulusP) s).ops ≤
      bytes s.ops + pending s.wires (ops.flatMap consumers) + 204 * ops.length := by
  induction ops generalizing s with
  | nil => simp only [List.foldl_nil, List.flatMap_nil, pending_nil, List.length_nil, Nat.mul_zero,
      Nat.add_zero, Nat.le_refl]
  | cons op ops ih =>
    simp only [List.flatMap_cons, List.count_append] at hr
    rw [List.length_cons] at hsize
    have hrest (i : Nat) (h : i < t) := Nat.le_trans (Nat.le_add_left _ _) (hr i h)
    obtain ⟨hw, hl, hb⟩ := step_bound modulusP hi hs op (rest := ops.flatMap consumers)
      (hrest _ (by omega))
    rw [List.foldl_cons, List.flatMap_cons, pending_append, List.length_cons]
    exact Nat.le_trans (ih _ hw (by omega) hrest) (by omega)

private theorem schedule_linear (inputs : List Wire) (seed : Seed inputs.toArray)
    (prog : List (VOp Nat)) (modulusP : Nat) :
    ((schedule inputs prog modulusP).ops.flatMap encode).length ≤ 204 * prog.length := by
  have hs : Accounted #[] := by
    intro i
    rw [wireAt, Array.getElem?_eq_none (Nat.zero_le _)]
    exact literal_cost _
  have h := fold_bound modulusP _ (fanout prog) seed prog {} prog.length hs
    (by simp) (fun i hi => Nat.le_of_eq (fanout_exact prog hi).symm)
  rw [pending_empty, show bytes (Stage.ops {}) = 0 from rfl, Nat.zero_add] at h
  exact h

/-- Bound arithmetic bytes without running the decoder or testing EIP-170.
The potential argument accounts for users of shared wires even when a
consumer is itself shared. It needs no well-scopedness premise. -/
theorem arithmetic_linear (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) :
    ((arithmetic arity prog modulusP).ops.flatMap encode).length ≤ 204 * prog.length :=
  schedule_linear _ (input_seed arity) prog modulusP

/-- Inputs materialized by a preceding verifier shell have the same linear
bound. Their offsets fit ordinary PUSH instructions in the deployed image. -/
theorem memoryInputs_linear (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) :
    ((schedule (memoryInputs arity) prog modulusP).ops.flatMap encode).length ≤ 204 * prog.length :=
  schedule_linear _ (memory_seed arity) prog modulusP

/-- Nine bytes for the nonpayable guard, up to 68 for the modulus and arity,
at most 37 per input, at most 204 amortized per VOp, and 17 for both exits. -/
theorem runtime_linear (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) :
    (runtime (body arity prog modulusP)).length ≤ 94 + 37 * arity + 204 * prog.length := by
  rw [runtime, List.length_append, List.length_append, nonpayableGuard_length,
    show suffix.length = 17 from rfl]
  change 9 + (bytes (guards arity modulusP ++ (arithmetic arity prog modulusP).ops) + 17) ≤ _
  rw [bytes_append]
  have ha : bytes (arithmetic arity prog modulusP).ops ≤ 204 * prog.length := arithmetic_linear arity prog modulusP
  have hg := guards_length modulusP arity
  omega

/-- An intermediate shared between a product and an equality check. -/
@[expose] def mixedFanout : List (VOp Nat) :=
  [.loadInput 0, .addWires 0 0, .mulWires 1 0, .subWires 2 1, .assertZero 3]

/-- A doubling feeds two distinct consumers, one of which also uses the
original input. DUP handles the repeated operand and only the computed wire
requires a slot. The two reloads are present in the final arithmetic body. -/
private theorem shared_wire_witness :
    let prog := mixedFanout
    let seed := #[input 0]
    let w := twin .addmod (input 0)
    let s : Stage := {wires := seed}
    Seed seed ∧ Accounted seed ∧ Costed w ∧ Pays s [0] w ∧
      fanout prog = #[2,2,1,1,0] ∧
      (arithmetic 1 prog).slots = 1 ∧
      (arithmetic 1 prog).ops.count .mstore = 1 ∧ (arithmetic 1 prog).ops.count .mload = 2 := by
  intro prog seed w s
  have h : Seed seed := input_seed 1
  have hw : Costed w := twin_cost p251 (input_cost 0) rfl
  refine ⟨h, fun i => (h i).1, hw, pays_small hw ?_, ?_⟩
  · exact Nat.le_trans (by decide : 84 ≤ 136) (Nat.le_add_right _ _)
  · decide +kernel

end Aurora.Target.JauneEvm.StackSched

namespace Aurora.Target.JauneEvm
open Aurora.Core.Syntax StackSched

theorem compileEvmStack_linear {arity modulusP : Nat} {prog : List (VOp Nat)} {code : List UInt8}
    (h : compileEvmStack arity prog modulusP = some code) :
    code.length ≤ 94 + 37 * arity + 204 * prog.length := by
  unfold compileEvmStack at h
  split at h
  · rw [(Plan.checked h).2.2.2]
    exact runtime_linear arity prog modulusP
  · contradiction

/-- Published DAG witness. This shape has two overlapping uses and is
distinct from a chain of self-products. -/
theorem shared_runtime_witness :
    let prog := mixedFanout
    ∃ code, compileEvmStack 1 prog = some code ∧ code = runtime (body 1 prog) ∧
      code.length ≤ 94 + 37 * 1 + 204 * prog.length := by
  intro prog
  have h : compileEvmStack 1 prog = some (runtime (body 1 prog)) := by decide +kernel
  exact ⟨_, h, rfl, compileEvmStack_linear h⟩

end Aurora.Target.JauneEvm
end
