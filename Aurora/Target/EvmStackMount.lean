module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmBytecode

/-!
# Replay straight-line stack schedules on the Cancun byte machine

The scheduler chooses a list of mounted instructions. Replay checks the actual
decoder at every PC, the peak stack depth and the exit branch destination.
The body uses stack and scratch memory. Its output flag controls an empty
REVERT or a RETURN of the ABI word one. Calldata is byte-addressed even when
short.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.JauneEvm

open Aurora.Mounts.JauneEvmMount
open Aurora.Lift

/-- Distinguish normal RETURN of one, explicit empty REVERT, and exceptional exits. -/
@[expose] def mountedVerdict (code : List UInt8) (out : IsaStepOutcome CancunState Unit) : Option Bool :=
  match out with
  | .halted s 0 =>
    if !s.world.reverted && s.pc + 1 == code.length && code[s.pc]? == some 0xf3 &&
        s.world.returnData == wordToBytes32BE 1 then
      some true
    else none
  | .halted s 1 =>
    if s.world.reverted && code[s.pc]? == some 0xfd && s.world.returnData == [] then some false else none
  | _ => none

/-- Execute the deployed byte buffer in a fresh static frame. -/
@[expose] def mountedRun (code calldata : List UInt8) (gas : Nat) : IsaStepOutcome CancunState Unit :=
  let frame := startFrame code calldata gas (fun _ => 0) (fun _ => 0)
  let st := { frame with world := { frame.world with isStatic := true } }
  runCancunFuel code.length st

@[expose] def runMountedEvm (code calldata : List UInt8) (gas : Nat := 1380000) : Option Bool :=
  mountedVerdict code (mountedRun code calldata gas)

namespace StackMount

set_option backward.match.sparseCases false in
/-- Base fee of a scheduled instruction, excluding memory expansion. -/
@[expose] def fee : CancunOp → Nat
  | .push k _ => if k == 0 then gasBase else gasVeryLow
  | .pop | .calldatasize => gasBase
  | .addmod | .mulmod => gasMid
  | .mulfield => gasEip8288Mulfield
  | _ => gasVeryLow

/-- The body executes every instruction on both paths. The ABI suffix charges
32 gas on success or 22 on rejection before adding the cumulative cost of
the active memory, including the return word on success. -/
@[expose] def bodyGas (ops : List CancunOp) : Nat :=
  ops.foldl (fun acc op => acc + fee op) 0

theorem bodyGas_cons (op : CancunOp) (ops : List CancunOp) :
    bodyGas (op :: ops) = fee op + bodyGas ops := by
  have fold (xs : List CancunOp) (a b : Nat) :
      xs.foldl (fun acc o => acc + fee o) (a + b) =
      a + xs.foldl (fun acc o => acc + fee o) b := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, Nat.add_assoc, ih, List.foldl_cons]
  rw [bodyGas, List.foldl_cons, Nat.add_comm 0, fold]
  rfl

@[expose] def gasRemaining : IsaStepOutcome CancunState Unit → Option Nat
  | .halted s _ => some s.gasRem
  | _ => none

/-- Project the pure body instructions to the operand stack. The layout pass
checks both underflow and overflow statically. Any operand underflow or non-body op yields none. -/
@[expose] def stackStep (data : List UInt8) (stk : List EvmWord) (op : CancunOp) :
    Option (List EvmWord) :=
  match op with
  | .push _ x => some (x :: stk)
  | .dup d => stk[d-1]?.map (· :: stk)
  | .swap d => stackSwapAt stk d
  | .pop => match stk with | _ :: xs => some xs | _ => none
  | .eq => match stk with | a :: b :: xs => some (evmEq a b :: xs) | _ => none
  | .lt => match stk with | a :: b :: xs => some (evmLt a b :: xs) | _ => none
  | .andOp => match stk with | a :: b :: xs => some ((a &&& b) :: xs) | _ => none
  | .xorOp => match stk with | a :: b :: xs => some ((a ^^^ b) :: xs) | _ => none
  | .mulfield =>
    match stk with
    | a :: b :: xs =>
      some (gf192ToWord256 (Aurora.Core.Syntax.GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)) :: xs)
    | _ => none
  | .addmod => match stk with | a :: b :: m :: xs => some (evmAddmod a b m :: xs) | _ => none
  | .mulmod => match stk with | a :: b :: m :: xs => some (evmMulmod a b m :: xs) | _ => none
  | .sub => match stk with | a :: b :: xs => some ((a - b) :: xs) | _ => none
  | .iszero => match stk with | a :: xs => some (evmIsZero a :: xs) | _ => none
  | .calldataload =>
    match stk with
    | off :: xs => some (readWordBE (fun i => data.getD i 0) off.toNat :: xs)
    | _ => none
  | .calldatasize => some (BitVec.ofNat 256 data.length :: stk)
  | _ => none

@[expose] def stackRun (data : List UInt8) (stk : List EvmWord) (ops : List CancunOp) :
    Option (List EvmWord) := ops.foldlM (stackStep data) stk

/-- Scratch accesses use the mounted memory operations on actual byte addresses.
The original stack-only interpreter is shared by all non-memory operations. -/
@[expose] def memStep (data : List UInt8) (s : List EvmWord × EvmMem) (op : CancunOp) :
    Option (List EvmWord × EvmMem) :=
  match op, s.1 with
  | .mload, off :: xs =>
    let (v, m) := s.2.loadWord off.toNat
    some (v :: xs, m)
  | .mstore, off :: v :: xs => some (xs, s.2.storeWord off.toNat v)
  | _, _ => (stackStep data s.1 op).map (·, s.2)

@[expose] def memRun (data : List UInt8) (s : List EvmWord × EvmMem) (ops : List CancunOp) :
    Option (List EvmWord × EvmMem) :=
  ops.foldlM (memStep data) s

private theorem memStep_pure {data xs ys op m} (h : stackStep data xs op = some ys) :
    memStep data (xs,m) op = some (ys,m) := by
  cases op <;> first | exact congrArg (Option.map (·, m)) h | cases h

theorem memRun_pure {data xs ys ops m} (h : stackRun data xs ops = some ys) :
    memRun data (xs,m) ops = some (ys,m) := by
  induction ops generalizing xs with
  | nil => exact congrArg (Option.map (·, m)) h
  | cons op ops ih =>
    change (stackStep data xs op >>= fun ys => stackRun data ys ops) = _ at h
    obtain ⟨zs, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    change (memStep data (xs,m) op >>= fun t => memRun data t ops) = _
    rw [memStep_pure h₁]
    exact ih h₂

/-- The PC-relative guard is position independent and leaves all scratch values
below its flag untouched. Both terminal paths fit in the two reserved words. -/
@[expose] def suffix : List UInt8 :=
  revertZeroBytes ++ [0x60, 1, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]

@[expose] def nextDepth (n : Nat) : CancunOp → Nat
  | .push .. | .dup .. | .calldatasize => n + 1
  | .pop | .eq | .lt | .andOp | .xorOp | .sub | .mulfield => n - 1
  | .addmod | .mulmod | .mstore => n - 2
  | _ => n

@[expose] def afterPc (pc : Nat) : CancunOp → Nat
  | .push w _ => pc + 1 + w
  | _ => pc + 1

@[expose] def checkExitWith (code : List UInt8) (fetch : Nat → CancunOp) (pc : Nat) : Bool :=
  decide (pc + 17 = code.length) &&
  decide (pc + 8 < 2^256) && isValidJumpDest code (pc + 8) &&
  decide (code[pc+7]? = some 0xfd) && decide (code[pc+16]? = some 0xf3) &&
  decide (fetch pc = .pc) &&
  decide (fetch (pc+1) = .push 1 8) &&
  decide (fetch (pc+3) = .add) &&
  decide (fetch (pc+4) = .jumpi) &&
  decide (fetch (pc+5) = .push 0 0) &&
  decide (fetch (pc+6) = .push 0 0) &&
  decide (fetch (pc+7) = .revert) &&
  decide (fetch (pc+8) = .jumpdest) &&
  decide (fetch (pc+9) = .push 1 1) &&
  decide (fetch (pc+11) = .push 0 0) &&
  decide (fetch (pc+12) = .mstore) &&
  decide (fetch (pc+13) = .push 1 32) &&
  decide (fetch (pc+15) = .push 0 0) &&
  decide (fetch (pc+16) = .ret)

@[expose] def checkExit (code : List UInt8) (pc : Nat) : Bool :=
  checkExitWith code (decodeCancunAt code) pc

set_option backward.match.sparseCases false in
/-- Number of operands, including words inspected but retained by DUP and
SWAP. A non-body instruction or a zero shuffle index requires a depth that
cannot satisfy the checker's strict room bound. -/
@[expose] def stackNeed : CancunOp → Nat
  | .push .. | .calldatasize => 0
  | .pop | .iszero | .calldataload | .mload => 1
  | .eq | .lt | .andOp | .xorOp | .sub | .mulfield | .mstore => 2
  | .addmod | .mulmod => 3
  | .dup (i+1) => i+1
  | .swap (i+1) => i+2
  | _ => maxStackDepth

/-- Check before subtracting, since natural subtraction saturates at zero.
The ABI jump at the end also consumes a word from the body. -/
@[expose] def checkLayoutWith (code : List UInt8) (fetch : Nat → CancunOp) :
    Nat → Nat → List CancunOp → Bool
  | pc, d, [] => decide (0 < d) && decide (d + 2 ≤ maxStackDepth) && checkExitWith code fetch pc
  | pc, d, op :: ops =>
    decide (d < maxStackDepth) && decide (stackNeed op ≤ d) &&
    decide (fetch pc = op) &&
    checkLayoutWith code fetch (afterPc pc op) (nextDepth d op) ops

@[expose] def checkLayout (code : List UInt8) : Nat → Nat → List CancunOp → Bool :=
  checkLayoutWith code (decodeCancunAt code)

/-- Reuse a single indexed fetch function through the entire schedule and its exit. -/
@[expose] def checkLayoutIndexed (code : List UInt8) : Nat → Nat → List CancunOp → Bool :=
  checkLayoutWith code (decodeCancunAtIndexed code.toArray)

@[csimp] theorem checkLayout_csimp : checkLayout = checkLayoutIndexed := by
  funext code
  exact congrArg (checkLayoutWith code) (funext (decodeCancunAtIndexed_eq code)).symm

private theorem memStep_total (data : List UInt8) (op : CancunOp)
    (xs : List EvmWord) (m : EvmMem) (room : xs.length < maxStackDepth)
    (enough : stackNeed op ≤ xs.length) :
    ∃ t, memStep data (xs, m) op = some t ∧ t.1.length = nextDepth xs.length op := by
  cases op
  case push | calldatasize => exact ⟨_, rfl, rfl⟩
  case pop | iszero | calldataload | mload =>
    cases xs with
    | nil => simp [stackNeed] at enough
    | cons x xs => simp [memStep, stackStep, nextDepth]
  case eq | lt | andOp | xorOp | sub | mulfield | mstore =>
    cases xs with
    | nil => simp [stackNeed] at enough
    | cons x xs =>
      cases xs with
      | nil => simp [stackNeed] at enough
      | cons y xs => simp [memStep, stackStep, nextDepth]
  case addmod | mulmod =>
    cases xs with
    | nil => simp [stackNeed] at enough
    | cons x xs =>
      cases xs with
      | nil => simp [stackNeed] at enough
      | cons y xs =>
        cases xs with
        | nil => simp [stackNeed] at enough
        | cons z xs => simp [memStep, stackStep, nextDepth]
  case dup i =>
    cases i with
    | zero => exact False.elim (Nat.not_le.mpr room enough)
    | succ i =>
      have hi : i < xs.length := enough
      simp only [memStep, stackStep, Nat.succ_sub_one, List.getElem?_eq_getElem hi, Option.map_some]
      exact ⟨_, rfl, rfl⟩
  case swap i =>
    cases i with
    | zero => exact False.elim (Nat.not_le.mpr room enough)
    | succ i =>
      cases xs with
      | nil => exact False.elim (Nat.not_succ_le_zero (i+1) enough)
      | cons x xs =>
        have hi : i < xs.length := Nat.le_of_succ_le_succ enough
        simp only [memStep, stackStep, stackSwapAt, Nat.succ_sub_one, List.getElem?_eq_getElem hi,
          show (i + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        exact ⟨_, rfl, by simp [nextDepth]⟩
  all_goals exact False.elim (Nat.not_le.mpr room enough)

/-- Static layout validation suffices for progress on any data, memory and
initial stack of the checked depth. There is no successful-execution premise.
The result includes the condition consumed by the exit jump and room for
the two additional words required by the suffix. -/
theorem checkLayout_no_underflow (code data : List UInt8) (pc : Nat)
    (xs : List EvmWord) (mem : EvmMem) (ops : List CancunOp)
    (h : checkLayout code pc xs.length ops = true) :
    ∃ flag tail finalMem, memRun data (xs,mem) ops = some (flag :: tail, finalMem) ∧
      (flag :: tail).length + 2 ≤ maxStackDepth := by
  induction ops generalizing pc xs mem with
  | nil =>
    simp only [checkLayout, checkLayoutWith, Bool.and_eq_true, decide_eq_true_eq] at h
    cases xs with
    | nil => exact False.elim (Nat.lt_irrefl _ h.1.1)
    | cons x xs => exact ⟨x, xs, mem, rfl, h.1.2⟩
  | cons op ops ih =>
    simp only [checkLayout, checkLayoutWith, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ys, next⟩, step, len⟩ := memStep_total data op xs mem h.1.1.1 h.1.1.2
    obtain ⟨flag, tail, last, run, room⟩ := ih (afterPc pc op) ys next (len.symm ▸ h.2)
    refine ⟨flag, tail, last, ?_, room⟩
    change (memStep data (xs,mem) op >>= fun s => memRun data s ops) = _
    rw [step]
    exact run

/-- Include a final PUSH0 so each negative case still has a verdict if the
underflowing instruction were erroneously treated as saturating. -/
theorem layout_underflow_regressions :
    checkLayout ([0x50,0x5f] ++ suffix) 0 0 [.pop,.push 0 0] = false ∧
    checkLayout ([0x80,0x5f] ++ suffix) 0 0 [.dup 1,.push 0 0] = false ∧
    checkLayout ([0x08,0x5f] ++ suffix) 0 0 [.addmod,.push 0 0] = false ∧
    checkLayout ([0x90,0x5f] ++ suffix) 0 0 [.swap 1,.push 0 0] = false ∧
    checkLayout ([0x5f,0x5f,0x08,0x5f] ++ suffix) 0 0
      [.push 0 0,.push 0 0,.addmod,.push 0 0] = false ∧
    checkLayout ([0x5f,0x52,0x5f] ++ suffix) 0 0 [.push 0 0,.mstore,.push 0 0] = false ∧
    checkLayout suffix 0 0 [] = false ∧
    checkLayout (0x8f :: suffix) 0 15 [.dup 16] = false ∧
    checkLayout (0x8f :: suffix) 0 16 [.dup 16] = true ∧
    checkLayout (0x9f :: suffix) 0 16 [.swap 16] = false ∧
    checkLayout (0x9f :: suffix) 0 17 [.swap 16] = true := by
  decide +kernel

@[expose] def validate (code : List UInt8) (ops : List CancunOp) : Bool :=
  decide (ops.length + 11 ≤ code.length) && checkLayout code 0 0 ops

/-- Runtime validation after the nine-byte non-payable guard. Its successful
path takes five instructions, followed by the body and at most eleven exit steps. -/
@[expose] def validateGuarded (code : List UInt8) (ops : List CancunOp) : Bool :=
  decide (ops.length + 16 ≤ code.length) && checkLayout code 9 0 ops

end StackMount
end Aurora.Target.JauneEvm
end
