module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmBytecode
public import Aurora.Target.CancunNonpayable
public import Aurora.Target.EvmStackMount
public import Aurora.Target.TwoStratumReceiver

/-!
# Checked Cancun stack scheduling for modular arithmetic verifiers

Following the greedy EVM strategy of Albert et al. (PLDI 2024, §3.1), place
the reusable modulus permanently below the result flag and generate operands
only where required. Repeated consumers of an arithmetic result share a
scratch word. A self-operation duplicates its operand directly. Validation
checks every instruction and the branch to the ABI exit before publication.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.JauneEvm

open Aurora.Core.Syntax Aurora.Target.Receiver

/-- 256-bit EVM word modulus $2^{256}$. -/
@[expose] def evmWordMod : Nat := 2 ^ 256

/-- Default modulus $2^{251} - 9$. The machine uses ADDMOD and MULMOD
with the chosen 256-bit modulus. The compiler's contract concerns modular
arithmetic and carries no protocol-level soundness estimate. -/
@[expose] def p251 : Nat := Aurora.Mounts.JauneEvmMount.p251

theorem p251_bounds : 0 < p251 ∧ p251 < evmWordMod := by
  exact ⟨Nat.lt_trans (by decide : 0 < 1) Aurora.Mounts.JauneEvmMount.p251_gt_one,
    Aurora.Mounts.JauneEvmMount.p251_lt_word⟩

/-- Interpret a total tape read at the same modulus as the consuming program. -/
@[expose] def p251TapeGet (tape : List Nat) (idx : Nat) (modulusP : Nat := p251) : Nat :=
  match tape[idx]? with
  | some v => v % modulusP
  | none   => 0

/-- Every gate evaluates modulo the chosen runtime guard bound. The default
keeps the original four-word verifier ABI. -/
@[expose] def evalVOpModP251 (inputs : List Nat) (st : List Nat × Bool) (op : VOp Nat)
    (modulusP : Nat := p251) : List Nat × Bool :=
  let (tape, ok) := st
  let read := fun i => p251TapeGet tape i modulusP
  match op with
  | .loadConst c   => (tape ++ [c % modulusP], ok)
  | .loadInput i   => (tape ++ [p251TapeGet inputs i modulusP], ok)
  | .addWires i j  => (tape ++ [(read i + read j) % modulusP], ok)
  | .subWires i j  => (tape ++ [(read i + (modulusP - read j)) % modulusP], ok)
  | .mulWires i j  => (tape ++ [(read i * read j) % modulusP], ok)
  | .negWire i     => (tape ++ [(modulusP - read i) % modulusP], ok)
  | .scaleWire k i => (tape ++ [((k % modulusP) * read i) % modulusP], ok)
  | .assertZero i  => (tape, ok && decide (read i = 0))

@[expose] def evalVProgModP251 (inputs : List Nat) (prog : List (VOp Nat))
    (modulusP : Nat := p251) : List Nat × Bool :=
  prog.foldl (evalVOpModP251 inputs (modulusP := modulusP)) ([], true)

theorem p251TapeGet_lt_p251 (tape : List Nat) (i : Nat)
    (modulusP : Nat := p251) (hPos : 0 < modulusP := by decide) :
    p251TapeGet tape i modulusP < modulusP := by
  unfold p251TapeGet
  cases tape[i]? with
  | none => exact hPos
  | some v => exact Nat.mod_lt v hPos

namespace StackSched

open Aurora.Mounts.JauneEvmMount (CancunOp EvmWord readWordBE wordToBytes32BE)
open StackMount

theorem run_append {data : List UInt8} {s t : List EvmWord} {ops : List CancunOp}
    (h : stackRun data s ops = some t) (more : List CancunOp) :
    stackRun data s (ops ++ more) = stackRun data t more := by
  unfold stackRun at *
  rw [List.foldlM_append, h]
  rfl

/-- Width zero is Cancun PUSH0, otherwise use the least number of whole bytes. -/
@[expose] def push (n : Nat) : CancunOp :=
  let v := BitVec.ofNat 256 n
  .push (if v.toNat = 0 then 0 else v.toNat.log2 / 8 + 1) v

/-- DUP indexes the modulus relative to the operands currently being computed.
A deep expression can rematerialize it when the depth exceeds DUP16. -/
@[expose] def modulusAt (depth : Nat) (modulusP : Nat := p251) : CancunOp :=
  if depth < 16 then .dup (depth + 1) else push modulusP

/-- Source wires are delayed code generators. A use requests code to place
one value above the current stack. Fanout and the instruction estimate
determine which definitions to store. -/
structure Wire where
  size : Nat
  emit : Nat → List CancunOp
  test : Option (Unit → List CancunOp)
  /-- Ershov number. It is independent of our rematerialization size estimate. -/
  pressure : Nat

@[expose] def literal (n : Nat) (modulusP : Nat := p251) : Wire :=
  ⟨1, fun _ => [push (n % modulusP)], none, 1⟩

@[expose] def input (i : Nat) : Wire :=
  ⟨2, fun _ => [push (32 * i), .calldataload], none, 1⟩

/-- Evaluate the higher-pressure child before pushing the modulus. SWAP1
and SWAP2 restore the operand order even when the right child runs first.
Equal pressure uses the shorter sequence with no shuffle. -/
@[expose] def binary (op : CancunOp) (x y : Wire) (modulusP : Nat := p251) : Wire :=
  ⟨(x.size + y.size + 3), fun d =>
    if x.pressure < y.pressure then
      y.emit d ++ [modulusAt (d+1) modulusP] ++ [.swap 1] ++ x.emit (d+2) ++ [op]
    else if y.pressure < x.pressure then
      x.emit d ++ y.emit (d+1) ++ [modulusAt (d+2) modulusP] ++ [.swap 2, op]
    else [modulusAt d modulusP] ++ y.emit (d+1) ++ x.emit (d+2) ++ [op], none,
    if x.pressure = y.pressure then x.pressure + 1 else max x.pressure y.pressure⟩

/-- Materialize the modulus once per binary self-operation. The copy is
already the child's topmost modulus, so even a long chain of squares can
reuse it at depth zero. DUP1 then supplies the second copy of the operand. -/
@[expose] def twin (op : CancunOp) (x : Wire) (modulusP : Nat := p251) : Wire :=
  ⟨x.size + 3, fun d => [modulusAt d modulusP] ++ x.emit 0 ++ [.dup 1, op],
    none, max 2 x.pressure⟩

/-- For canonical y, p-y has no 256-bit underflow. It may equal p, hence
the consumer is always ADDMOD and never a direct zero test. -/
@[expose] def complement (y : Wire) (modulusP : Nat := p251) : Wire :=
  ⟨y.size + 2, fun d => y.emit d ++ [modulusAt (d+1) modulusP] ++ [.sub], none, max 2 y.pressure⟩

/-- Keep the subtraction available to arithmetic users. A zero-test consumer
instead compares the canonical operands directly, skipping both modular steps. -/
@[expose] def difference (x y : Wire) (modulusP : Nat := p251) : Wire :=
  { binary .addmod x (complement y modulusP) modulusP with
    test := some fun _ => x.emit 1 ++ y.emit 2 ++ [.eq, .andOp] }

/-- Count consumers, collapsing two operands of the same operation into one
use. A self-product or doubling consumes the materialized operand via DUP1. -/
@[expose] def consumers {R : Type} : VOp R → List Nat
  | .loadConst _ | .loadInput _ => []
  | .addWires i j | .subWires i j | .mulWires i j => if i = j then [i] else [i,j]
  | .negWire i | .scaleWire _ i | .assertZero i => [i]

@[expose] def fanout {R : Type} (prog : List (VOp R)) : Array Nat :=
  (prog.flatMap consumers).foldl (fun counts i => counts.modify i (· + 1))
    (Array.replicate prog.length 0)

/-- Slots are densely numbered in first-definition order. The first four
words are reserved for the ABI and the surrounding caller. -/
@[expose] def address (slot : Nat) : Nat := 128 + 32 * slot

@[expose] def reload (slot : Nat) : Wire :=
  ⟨2, fun _ => [push (address slot), .mload], none, 1⟩

@[expose] def spill (slot : Nat) (w : Wire) : List CancunOp :=
  w.emit 1 ++ [push (address slot), .mstore]

/-- At each definition the two permanent stack words are the accumulated
validity flag and the modulus. Each stored value stays live through the body. -/
structure Stage where
  wires : Array Wire := #[]
  out : Array CancunOp := #[]
  slots : Nat := 0

@[expose] def Stage.ops (s : Stage) : List CancunOp := s.out.toList

@[expose] def wireAt (wires : Array Wire) (idx : Nat) : Wire :=
  wires[idx]?.getD (literal 0)

/-- Small immediates and calldata reads cost no more instructions than a
reload. Share computed wires with multiple consumers. Cap single-use
expression height, including degenerate trees with no shared nodes. -/
@[expose] def bindWire (uses : Array Nat) (s : Stage) (w : Wire) : Stage :=
  if 160 < w.size ∨ (2 < w.size ∧ 2 ≤ uses[s.wires.size]?.getD 0) then
    ⟨s.wires.push (reload s.slots), s.out ++ (spill s.slots w).toArray, s.slots + 1⟩
  else { s with wires := s.wires.push w }

@[expose] def residual (w : Wire) : List CancunOp :=
  match w.test with
  | none => w.emit 1 ++ [.iszero, .andOp]
  | some test => test ()

@[expose] def scheduleStep (inputs : Array Wire) (uses : Array Nat) (s : Stage)
    (op : VOp Nat) (modulusP : Nat := p251) : Stage :=
  let w := wireAt s.wires
  match op with
  | .loadConst c => bindWire uses s (literal c modulusP)
  | .loadInput i => bindWire uses s (wireAt inputs i)
  | .addWires i j => bindWire uses s (if i = j then twin .addmod (w i) modulusP else binary .addmod (w i) (w j) modulusP)
  | .subWires i j => bindWire uses s (if i = j then literal 0 else difference (w i) (w j) modulusP)
  | .mulWires i j => bindWire uses s (if i = j then twin .mulmod (w i) modulusP else binary .mulmod (w i) (w j) modulusP)
  | .negWire i => bindWire uses s (binary .addmod (literal 0) (complement (w i) modulusP) modulusP)
  | .scaleWire k i => bindWire uses s (binary .mulmod (literal k modulusP) (w i) modulusP)
  | .assertZero i => { s with out := s.out ++ (residual (w i)).toArray }

@[expose] def schedule (inputs : List Wire) (prog : List (VOp Nat)) (modulusP : Nat := p251) : Stage :=
  let ins := inputs.toArray
  let uses := fanout prog
  prog.foldl (fun s op => scheduleStep ins uses s op modulusP) {}

@[expose] def arithmetic (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) : Stage :=
  schedule ((List.range arity).map input) prog modulusP

/-- The shell places canonical inputs above all arithmetic scratch. -/
@[expose] def memoryInputs (arity : Nat) : List Wire :=
  (List.range arity).map fun i => ⟨2, fun _ => [push (0x2000 + 32*i), .mload], none, 1⟩

/-- Keep the cumulative validity flag above the modulus. Arity, all ranges and
all equations contribute to a single guard with an explicit empty REVERT. -/
@[expose] def guards (arity : Nat) (modulusP : Nat := p251) : List CancunOp :=
  [push modulusP, .calldatasize, push (32 * arity), .eq] ++
  (List.range arity).flatMap fun i =>
    [.dup 2, push (32 * i), .calldataload, .lt, .andOp]

structure Plan where
  ops : List CancunOp
  slots : Nat

@[expose] def body (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) : Plan :=
  let sched := arithmetic arity prog modulusP
  ⟨guards arity modulusP ++ sched.ops, sched.slots⟩

@[expose] def readInput (data : List UInt8) (i : Nat) : Nat :=
  (readWordBE (fun j => data.getD j 0) (32 * i)).toNat

@[expose] def calldataInputs (arity : Nat) (data : List UInt8) : List Nat :=
  (List.range arity).map (readInput data)

@[expose] def canonical (arity : Nat) (data : List UInt8) (modulusP : Nat := p251) : Bool :=
  decide (data.length = 32 * arity) &&
    (calldataInputs arity data).all (fun x => decide (x < modulusP))

/-- Byte-level source specification, including every partial and extra word. -/
@[expose] def accepts (arity : Nat) (prog : List (VOp Nat)) (data : List UInt8)
    (modulusP : Nat := p251) : Bool :=
  canonical arity data modulusP && (evalVProgModP251 (calldataInputs arity data) prog modulusP).2

@[expose] def scratchSize (n : Nat) : Nat :=
  if n = 0 then 0 else address n

/-- CALLVALUE guard, fixed body cost, memory expansion through the high-water
mark and success suffix. The return word expands memory only for a stack-only
schedule. -/
@[expose] def successGas (p : Plan) : Nat :=
  19 + bodyGas p.ops +
    Aurora.Mounts.JauneEvmMount.calcMemoryGasCost (max 32 (scratchSize p.slots)) + 32

@[expose] def runtime (p : Plan) : List UInt8 :=
  Aurora.Mounts.JauneEvmMount.nonpayableGuard ++ (emitEvmBytes p.ops ++ suffix)

/-- Replay the actual decoder and meter before publishing bytes. Both
arithmetic profiles use the same contract for a scheduled plan. -/
@[inline, expose] def Plan.emit? (p : Plan) : Option (List UInt8) :=
  let code := runtime p
  if checkEip170ByteLength code.length && decide (successGas p ≤ 8 * code.length + 40) &&
      validateGuarded code p.ops then some code else none

theorem Plan.checked {p : Plan} {code : List UInt8} (h : p.emit? = some code) :
    code.length ≤ eip170MaxBytes ∧ successGas p ≤ 8 * code.length + 40 ∧
      validateGuarded code p.ops = true ∧ code = runtime p := by
  unfold Plan.emit? at h
  dsimp only at h
  split at h
  · rename_i tests
    cases h
    simp only [checkEip170ByteLength, Bool.and_eq_true, decide_eq_true_eq] at tests
    exact ⟨tests.1.1, tests.1.2, tests.2, rfl⟩
  · contradiction

end StackSched

open StackSched StackMount

/-- A verifier is published only after checking SSA reads, resource bounds,
actual instruction boundaries, exact branch destination and stack bounds. -/
@[expose] def compileEvmStack (arity : Nat) (prog : List (VOp Nat)) (modulusP : Nat := p251) : Option (List UInt8) :=
  if (decide (1 < modulusP) && decide (modulusP < evmWordMod) && checkVProgWellScoped arity prog) &&
      decide (32 * arity < evmWordMod) &&
      decide (arity ≤ eip170MaxBytes) && decide (address prog.length < evmWordMod) then
    (body arity prog modulusP).emit?
  else none

@[expose] def cancunVerifierBytes : List UInt8 :=
  (compileEvmStack 4 demoTwoStratumP251.vops).getD []

@[expose] def cancunVerifierGas : Nat :=
  successGas (body 4 demoTwoStratumP251.vops)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stack_demo_budget :
    0 < cancunVerifierBytes.length ∧ cancunVerifierBytes.length ≤ 140 ∧
    cancunVerifierGas < 260 := by decide +kernel

/-- A shared chain whose naive rematerialization would exceed EIP-170.
Thirty-two consecutive squarings require thirty-two DUP1 instructions. -/
@[expose] def squareChain (n : Nat) : List (VOp Nat) :=
  [.loadInput 0] ++ ((List.range n).map fun i => .mulWires i i) ++ [.assertZero n]

theorem stack_scope_regressions :
    compileEvmStack 1 [.assertZero 9] = none ∧
    compileEvmStack 1 [.loadInput 1] = none := by decide

/-- The straight-line stack profile, including the PC-relative exit check
and the nonpayable entry. This only measures depth. The independent layout
replay still checks the byte image, operand arities and branch target. -/
@[expose] def StackSched.Plan.peakDepth (plan : Plan) : Nat :=
  let (d, peak) := plan.ops.foldl (fun (d,p) op =>
    let after := nextDepth d op
    (after, max p after)) (0, 2)
  max peak (d + 2)

/-- Each adjacent pair feeds a new sum, and each interior sum has two uses. -/
@[expose] def fibProg (n : Nat) : List (VOp Nat) :=
  [.loadInput 0, .loadInput 1] ++
    (List.range n).map (fun i => .addWires i (i+1)) ++ [.assertZero (n+1)]

/-- The same two-word accumulator as the sBPF liveness stress test, with
a selectable number of additions. -/
@[expose] def accProg (n : Nat) : List (VOp Nat) :=
  [.loadInput 0, .loadInput 1] ++
    (List.range n).map (fun i => .addWires (i+1) 0) ++
    [.loadConst (n+1), .subWires (n+1) (n+2), .assertZero (n+3)]

/-- The mounted machine must accept and reject at the schedule's own gas
bound. No host-side reduction may turn a noncanonical word into a valid one. -/
@[expose] def schedulingStressCheck : Bool :=
  let check := fun ops p (good bad : List Nat) =>
    let plan := body 2 ops p
    match compileEvmStack 2 ops p with
    | none => false
    | some code =>
      let verdict := fun xs => runMountedEvm code (xs.flatMap natTo32BytesBE) (successGas plan)
      code.length < 6000 && plan.peakDepth < 32 && validateGuarded code plan.ops &&
        verdict good == some true && verdict bad == some false &&
        verdict [p,0] == some false
  check (fibProg 20) p251 [0,0] [1,1] &&
  check (accProg 1024) p251 [1,1] [1,2] &&
  check (accProg 32) 17 [1,1] [1,2]

theorem reject_invalid_modulus :
    compileEvmStack 0 [] 0 = none ∧ compileEvmStack 0 [] 1 = none ∧
    compileEvmStack 0 [] evmWordMod = none := by decide

end Aurora.Target.JauneEvm
end
