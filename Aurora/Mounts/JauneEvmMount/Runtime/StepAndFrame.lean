module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable.Step
public import Aurora.Mounts.JauneEvmMount.Runtime.WordAndState

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## Cancun instructions, decoder and jump destinations -/

-- Bytecode validation reduces the derived equality when checking closed schedules.
@[expose] section
/-- Mounted Jaune instructions plus the Aurora draft opcode `MULFIELD`. -/
inductive CancunOp where
  | stop
  | add
  | mul
  | sub
  | div
  | sdiv
  | mod
  | smod
  | addmod
  | mulmod
  | exp
  | signextend
  | lt
  | gt
  | slt
  | sgt
  | eq
  | iszero
  | andOp
  | orOp
  | xorOp
  | notOp
  | byteOp
  | shl
  | shr
  | sar
  | mulfield
  | keccak256
  | caller
  | callvalue
  | calldataload
  | calldatasize
  | calldatacopy
  | codecopy
  | pop
  | mload
  | mstore
  | mstore8
  | sload
  | sstore
  | jump
  | jumpi
  | pc
  | msize
  | gas
  | jumpdest
  | tload
  | tstore
  | mcopy
  | push     (width : Nat) (imm : EvmWord)
  | dup      (depth : Nat)
  | swap     (depth : Nat)
  | ret
  | revert
  | invalid
  deriving DecidableEq, Repr

end

set_option backward.match.sparseCases false in
/-- Encoded byte width of a `CancunOp` (`1 + width` for `PUSH0..PUSH32`, `1` otherwise). -/
@[expose] def cancunOpWidth : CancunOp → Nat
  | .push w _ => 1 + w
  | _         => 1

/-- The opcode table is shared by list and indexed fetch. Only PUSH reads an immediate. -/
@[expose] def decodeCancunByte (b : UInt8) (immediate : Nat → Nat) : CancunOp :=
  if b == 0x00 then .stop
  else if b == 0x01 then .add
  else if b == 0x02 then .mul
  else if b == 0x03 then .sub
  else if b == 0x04 then .div
  else if b == 0x05 then .sdiv
  else if b == 0x06 then .mod
  else if b == 0x07 then .smod
  else if b == 0x08 then .addmod
  else if b == 0x09 then .mulmod
  else if b == 0x0a then .exp
  else if b == 0x0b then .signextend
  else if b == 0x10 then .lt
  else if b == 0x11 then .gt
  else if b == 0x12 then .slt
  else if b == 0x13 then .sgt
  else if b == 0x14 then .eq
  else if b == 0x15 then .iszero
  else if b == 0x16 then .andOp
  else if b == 0x17 then .orOp
  else if b == 0x18 then .xorOp
  else if b == 0x19 then .notOp
  else if b == 0x1a then .byteOp
  else if b == 0x1b then .shl
  else if b == 0x1c then .shr
  else if b == 0x1d then .sar
  else if b == 0x1f then .mulfield
  else if b == 0x20 then .keccak256
  else if b == 0x33 then .caller
  else if b == 0x34 then .callvalue
  else if b == 0x35 then .calldataload
  else if b == 0x36 then .calldatasize
  else if b == 0x37 then .calldatacopy
  else if b == 0x39 then .codecopy
  else if b == 0x50 then .pop
  else if b == 0x51 then .mload
  else if b == 0x52 then .mstore
  else if b == 0x53 then .mstore8
  else if b == 0x54 then .sload
  else if b == 0x55 then .sstore
  else if b == 0x56 then .jump
  else if b == 0x57 then .jumpi
  else if b == 0x58 then .pc
  else if b == 0x59 then .msize
  else if b == 0x5a then .gas
  else if b == 0x5b then .jumpdest
  else if b == 0x5c then .tload
  else if b == 0x5d then .tstore
  else if b == 0x5e then .mcopy
  else if b == 0x5f then .push 0 0#256
  else if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then
    let w := b.toNat - 0x5f
    .push w (BitVec.ofNat 256 (immediate w))
  else if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0x8f then
    .dup (b.toNat - 0x7f)
  else if 0x90 ≤ b.toNat ∧ b.toNat ≤ 0x9f then
    .swap (b.toNat - 0x8f)
  else if b == 0xf3 then .ret
  else if b == 0xfd then .revert
  else .invalid

/-- Decode one instruction from raw EVM bytecode `code` at byte offset `pc`.
Matches `Jaune` / Yellow Paper: reading past `code.length` yields implicit `.stop`;
`0x5f` is `PUSH0`, `0x60..0x7f` are `PUSH1..PUSH32` (zero-padded past end of code),
`0x80..0x8f` are `DUP1..DUP16`, `0x90..0x9f` are `SWAP1..SWAP16`, `0x1f` is Aurora draft `MULFIELD`. -/
@[expose] def decodeCancunAt (code : List UInt8) (pc : Nat) : CancunOp :=
  if code.length ≤ pc then
    .stop
  else
    decodeCancunByte (code.getD pc 0) (fun w => readBytesBE (fun i => code.getD i 0) (pc + 1) w)

/-- Fetch both the opcode and any zero-padded immediate from a prepared code image. -/
@[expose] def decodeCancunAtIndexed (code : Array UInt8) (pc : Nat) : CancunOp :=
  if code.size ≤ pc then .stop
  else decodeCancunByte (code[pc]?.getD 0)
    (fun w => readBytesBE (fun i => code[i]?.getD 0) (pc + 1) w)

theorem decodeCancunAtIndexed_eq (code : List UInt8) (pc : Nat) :
    decodeCancunAtIndexed code.toArray pc = decodeCancunAt code pc := by
  simp only [decodeCancunAtIndexed, decodeCancunAt, List.size_toArray, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

/-- Forward instruction-boundary scanner verifying that `target` is an in-bounds `JUMPDEST`
(`0x5b`) outside any `PUSH1..PUSH32` immediate payload (`Jaune/Machine.lean:3310`). -/
@[expose] def scanJumpDestsAux (code : List UInt8) (target : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | pos, fuel + 1 =>
    if code.length ≤ pos then false
    else if target < pos then false
    else if pos == target then code.getD pos 0 == 0x5b
    else
      let b := code.getD pos 0
      let step := if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then 1 + (b.toNat - 0x5f) else 1
      scanJumpDestsAux code target (pos + step) fuel

/-- Authoritative `JUMPDEST` validator (`isValidJumpDest`). -/
@[expose] def isValidJumpDest (code : List UInt8) (target : Nat) : Bool :=
  scanJumpDestsAux code target 0 (code.length + 1)

/-- Evaluate the mounted jump-destination scan in one pass over the unconsumed
suffix. The reference implementation looks up every opcode from the front. -/
@[expose] def scanSuffix (target : Nat) : List UInt8 → Nat → Nat → Bool
  | _, _, 0 => false
  | [], _, _ + 1 => false
  | b :: xs, pos, fuel + 1 =>
    if target < pos then false
    else if pos == target then b == 0x5b
    else
      let width := if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0
      scanSuffix target (xs.drop width) (pos + (1 + width)) fuel

theorem scanSuffix_eq (code : List UInt8) (target pos fuel : Nat) :
    scanJumpDestsAux code target pos fuel = scanSuffix target (code.drop pos) pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [scanJumpDestsAux]
    cases h : code.drop pos with
    | nil => rw [ite_eq_left (List.drop_eq_nil_iff.mp h)]; rfl
    | cons b xs =>
      have hp : ¬ code.length ≤ pos := by
        intro hle
        rw [List.drop_eq_nil_of_le hle] at h
        contradiction
      have hb : code.getD pos 0 = b := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]
        rfl
      rw [ite_eq_right hp, scanSuffix, hb]
      split <;> first | rfl | skip
      split <;> first | rfl | skip
      dsimp only
      rw [ih, ← List.drop_drop, h]
      split
      · rw [← List.drop_drop]
        rfl
      · rfl

/-- Skip complete PUSH payloads in one traversal of the code. -/
@[expose] def isValidJumpDestLinear (code : List UInt8) (target : Nat) : Bool :=
  scanSuffix target code 0 (code.length + 1)

@[csimp] theorem isValidJumpDest_csimp : isValidJumpDest = isValidJumpDestLinear := by
  funext code target
  exact scanSuffix_eq code target 0 (code.length + 1)

/-- **Push-Data `JUMPDEST` Rejection Witness (`pushData_not_validJumpDest`):**
In `[0x60, 0x5b, 0x5b]` (`PUSH1 0x5b; JUMPDEST`), offset `1` (the `0x5b` inside `PUSH1` immediate
data) is rejected while offset `2` (the real `JUMPDEST`) is accepted. -/
theorem pushData_not_validJumpDest :
    isValidJumpDest [0x60, 0x5b, 0x5b] 1 = false ∧
    isValidJumpDest [0x60, 0x5b, 0x5b] 2 = true := by
  decide

/-- Execute one pure `CancunOp` transition on `CancunWorld`, returning
`(nextWorld, accessedMemSpans, gasCost, nextPc)` or `none` on exceptional fault
(stack underflow/overflow, invalid opcode, invalid jump destination, static write, or SSTORE
2300-gas stipend sentry). -/
@[expose] def cancunApplyOp (op : CancunOp) (w : CancunWorld) (pc gasBefore : Nat) :
    Option (CancunWorld × List (Nat × Nat) × Nat × Nat) :=
  match op with
  | .stop =>
    some ({ w with returnData := [], reverted := false }, [], 0, pc)
  | .add =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a + b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .mul =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a * b) :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .sub =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a - b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .div =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmDiv a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .sdiv =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSdiv a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .mod =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmMod a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .smod =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSmod a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .exp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmExp a b :: rest }, [], expGas b, pc + 1)
    | _ => none
  | .signextend =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSignextend a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .mcopy =>
    match w.stack with
    | dst :: src :: n :: rest =>
      some ({ w with stack := rest, mem := w.mem.move dst.toNat src.toNat n.toNat },
        [(src.toNat, n.toNat), (dst.toNat, n.toNat)],
        moveGas w.mem.activeSize dst.toNat src.toNat n.toNat, pc + 1)
    | _ => none
  | .addmod =>
    match w.stack with
    | a :: b :: m :: rest => some ({ w with stack := evmAddmod a b m :: rest }, [], gasMid, pc + 1)
    | _ => none
  | .mulmod =>
    match w.stack with
    | a :: b :: m :: rest => some ({ w with stack := evmMulmod a b m :: rest }, [], gasMid, pc + 1)
    | _ => none
  | .lt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmLt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .gt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmGt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .slt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSlt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .sgt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSgt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .eq =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmEq a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .iszero =>
    match w.stack with
    | a :: rest => some ({ w with stack := evmIsZero a :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .andOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a &&& b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .orOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a ||| b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .xorOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a ^^^ b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .notOp =>
    match w.stack with
    | a :: rest => some ({ w with stack := (~~~a) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .byteOp =>
    match w.stack with
    | idx :: val :: rest => some ({ w with stack := evmByte idx val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .shl =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmShl sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .shr =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmShr sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .sar =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmSar sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .mulfield =>
    match w.stack with
    | a :: b :: rest =>
      let prod := gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b))
      some ({ w with stack := prod :: rest }, [], gasEip8288Mulfield, pc + 1)
    | _ => none
  | .keccak256 =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := gasKeccak256 + gasKeccak256Word * ceilDiv sz 32 +
        memoryExpansionCost w.mem.activeSize off sz
      let (slice, mem') := w.mem.readSlice off sz
      let digest := keccakSlice slice
      some ({ w with stack := digest :: rest, mem := mem' }, [(off, sz)], cost, pc + 1)
    | _ => none
  | .calldataload =>
    match w.stack with
    | offW :: rest =>
      let word := readWordBE (fun i => w.calldata.getD i 0) offW.toNat
      some ({ w with stack := word :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .callvalue =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := w.callvalue :: w.stack }, [], gasBase, pc + 1)
    else none
  | .caller =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 w.caller.toNat :: w.stack }, [], gasBase, pc + 1)
    else none
  | .calldatasize =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 w.calldata.length :: w.stack }, [], gasBase, pc + 1)
    else none
  | .calldatacopy | .codecopy =>
    match w.stack with
    | dstW :: srcW :: szW :: rest =>
      let dst := dstW.toNat
      let src := srcW.toNat
      let sz := szW.toNat
      let cost := gasVeryLow + gasCopy * ceilDiv sz 32 +
        memoryExpansionCost w.mem.activeSize dst sz
      let source := match op with | .codecopy => w.code | _ => w.calldata
      let mem' := w.mem.copyFrom dst (fun i => source.getD i 0) src sz
      some ({ w with stack := rest, mem := mem' }, [(dst, sz)], cost, pc + 1)
    | _ => none
  | .pop =>
    match w.stack with
    | _ :: rest => some ({ w with stack := rest }, [], gasBase, pc + 1)
    | [] => none
  | .mload =>
    match w.stack with
    | offW :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 32
      let (word, mem') := w.mem.loadWord off
      some ({ w with stack := word :: rest, mem := mem' }, [(off, 32)], cost, pc + 1)
    | _ => none
  | .mstore =>
    match w.stack with
    | offW :: val :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 32
      let mem' := w.mem.storeWord off val
      some ({ w with stack := rest, mem := mem' }, [(off, 32)], cost, pc + 1)
    | _ => none
  | .mstore8 =>
    match w.stack with
    | offW :: val :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 1
      let mem' := w.mem.storeByte off (UInt8.ofNat (val.toNat % 256))
      some ({ w with stack := rest, mem := mem' }, [(off, 1)], cost, pc + 1)
    | _ => none
  | .sload =>
    match w.stack with
    | key :: rest =>
      let isWarm := w.warmSlots key
      let cost := sloadGas isWarm
      let val := w.storage key
      some ({ w with stack := val :: rest, warmSlots := warmSlotAdd w.warmSlots key },
        [(key.toNat, 32)], cost, pc + 1)
    | _ => none
  | .sstore =>
    match w.stack with
    | key :: newVal :: rest =>
      if w.isStatic then none
      else if decide (gasBefore ≤ gasCallStipend) then none
      else
        let isWarm := w.warmSlots key
        let origVal := w.origStorage key
        let curVal := w.storage key
        let cost := sstoreGas isWarm origVal curVal newVal
        some ({ w with
          stack := rest
          storage := storageSet w.storage key newVal
          warmSlots := warmSlotAdd w.warmSlots key }, [(key.toNat, 32)], cost, pc + 1)
    | _ => none
  | .jump =>
    match w.stack with
    | dest :: rest =>
      if isValidJumpDest w.code dest.toNat then
        some ({ w with stack := rest }, [], gasMid, dest.toNat)
      else none
    | _ => none
  | .jumpi =>
    match w.stack with
    | dest :: cond :: rest =>
      if cond == 0#256 then
        some ({ w with stack := rest }, [], gasHigh, pc + 1)
      else if isValidJumpDest w.code dest.toNat then
        some ({ w with stack := rest }, [], gasHigh, dest.toNat)
      else none
    | _ => none
  | .pc =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 pc :: w.stack }, [], gasBase, pc + 1)
    else none
  | .msize =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 w.mem.activeSize :: w.stack }, [], gasBase, pc + 1)
    else none
  | .gas =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 (gasBefore - gasBase) :: w.stack }, [], gasBase, pc + 1)
    else none
  | .jumpdest =>
    some (w, [], gasJumpdest, pc + 1)
  | .tload =>
    match w.stack with
    | key :: rest =>
      some ({ w with stack := w.tstorage key :: rest }, [(key.toNat, 32)], gasWarmStorageRead, pc + 1)
    | _ => none
  | .tstore =>
    match w.stack with
    | key :: val :: rest =>
      if w.isStatic then none
      else
        some ({ w with stack := rest, tstorage := storageSet w.tstorage key val },
          [(key.toNat, 32)], gasWarmStorageRead, pc + 1)
    | _ => none
  | .push width imm =>
    if decide (w.stack.length < maxStackDepth) then
      let cost := if width == 0 then gasBase else gasVeryLow
      some ({ w with stack := imm :: w.stack }, [], cost, pc + 1 + width)
    else none
  | .dup depth =>
    if depth == 0 then none
    else if decide (w.stack.length < maxStackDepth) then
      match w.stack[depth - 1]? with
      | none => none
      | some v => some ({ w with stack := v :: w.stack }, [], gasVeryLow, pc + 1)
    else none
  | .swap depth =>
    match stackSwapAt w.stack depth with
    | none => none
    | some stk' => some ({ w with stack := stk' }, [], gasVeryLow, pc + 1)
  | .ret =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := memoryExpansionCost w.mem.activeSize off sz
      let (out, mem') := w.mem.readSlice off sz
      some ({ w with stack := rest, mem := mem', returnData := out, reverted := false },
        [(off, sz)], cost, pc)
    | _ => none
  | .revert =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := memoryExpansionCost w.mem.activeSize off sz
      let (out, mem') := w.mem.readSlice off sz
      some ({ w.rollback with stack := rest, mem := mem', returnData := out },
        [(off, sz)], cost, pc)
    | _ => none
  | .invalid => none

-- Keep the dispatch match visible to proofs that unfold jauneCancunStep.
-- The indexed interpreter expands exactly the same transition on its fetched opcode.
local macro "cancunDispatch" : term =>
  `(fun (s : CancunState) (op : CancunOp) =>
    (match op with
    | .invalid => .fault faultMemAccess
    | .stop =>
      match cancunApplyOp .stop s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w', _, cost, _) =>
        if decide (cost ≤ s.gasRem) then
          .halted { s with world := w', gasRem := s.gasRem - cost } 0
        else .fault faultOutOfMeter
    | .ret =>
      match cancunApplyOp .ret s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w', _, cost, _) =>
        if decide (cost ≤ s.gasRem) then
          .halted { s with world := w', gasRem := s.gasRem - cost } 0
        else .fault faultOutOfMeter
    | .revert =>
      match cancunApplyOp .revert s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w', _, cost, _) =>
        if decide (cost ≤ s.gasRem) then
          .halted { s with world := w', gasRem := s.gasRem - cost } 1
        else .fault faultOutOfMeter
    | _ =>
      match cancunApplyOp op s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w', _, cost, nextPc) =>
        if decide (cost ≤ s.gasRem) then
          .next { world := w', gasRem := s.gasRem - cost, pc := nextPc }
        else .fault faultOutOfMeter : IsaStepOutcome CancunState Unit))

/-- Authoritative single-step transition for `jauneCancunMachine`.
Exit code `0` = normal `STOP`/`RETURN`, exit code `1` = `REVERT`. -/
@[expose] def jauneCancunStep (s : CancunState) : IsaStepOutcome CancunState Unit :=
  let op := decodeCancunAt s.world.code s.pc
  cancunDispatch s op

@[expose] def jauneCancunStepIndexed (code : Array UInt8) (s : CancunState) :
    IsaStepOutcome CancunState Unit :=
  cancunDispatch s (decodeCancunAtIndexed code s.pc)

private theorem indexed_step_eq (s : CancunState) :
    jauneCancunStepIndexed s.world.code.toArray s = jauneCancunStep s := by
  unfold jauneCancunStepIndexed
  rw [decodeCancunAtIndexed_eq]
  rfl

/-- Reference `Aurora.Lift.Machine` for the mounted Jaune subset and Aurora extension. -/
abbrev jauneCancunMachine : Machine where
  State  := CancunState
  Op     := CancunOp
  EnvReq := Unit
  fetch  := fun s => some (decodeCancunAt s.world.code s.pc)
  step   := jauneCancunStep

/-! ## Frame execution and decoder locality -/

/-- Machine faults carry only a code. Settle them at the frame boundary using
the pre-fault state. Exit codes 2 and higher retain the fault code plus two. -/
@[expose] def settleFault (s : CancunState) (reason : Nat) : IsaStepOutcome CancunState Unit :=
  .halted { s with gasRem := 0, world := { s.world.rollback with returnData := [] } } (reason + 2)

/-- Run up to n instructions, settling exceptional exits, including out of gas. -/
@[expose] def runCancunFuel : Nat → CancunState → IsaStepOutcome CancunState Unit
  | 0, s => .next s
  | n + 1, s =>
    match jauneCancunStep s with
    | .next s' => runCancunFuel n s'
    | .fault reason => settleFault s reason
    | out => out

private theorem apply_keeps_code (op : CancunOp) (w w' : CancunWorld) (pc gas : Nat)
    (spans : List (Nat × Nat)) (fee target : Nat)
    (h : cancunApplyOp op w pc gas = some (w', spans, fee, target)) :
    w'.code = w.code := by
  cases op <;> simp only [cancunApplyOp] at h
  all_goals
    repeat' first
      | (injection h with he; cases he; rfl)
      | split at h
      | contradiction

private theorem next_keeps_code (s t : CancunState) (h : jauneCancunStep s = .next t) :
    t.world.code = s.world.code := by
  unfold jauneCancunStep at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals
    split at h <;> first | contradiction | skip
  all_goals
    rename_i he
    split at h <;> first
      | contradiction
      | (injection h with ht; subst t; exact apply_keeps_code _ _ _ _ _ _ _ _ he)

private def runIndexed (code : Array UInt8) : Nat → CancunState → IsaStepOutcome CancunState Unit
  | 0, s => .next s
  | n + 1, s =>
    match jauneCancunStepIndexed code s with
    | .next s' => runIndexed code n s'
    | .fault reason => settleFault s reason
    | out => out

/-- Index once per frame, keeping the same image even across taken jumps. -/
def runCancunFuelIndexed (fuel : Nat) (s : CancunState) : IsaStepOutcome CancunState Unit :=
  runIndexed s.world.code.toArray fuel s

@[csimp] theorem runCancunFuel_csimp : runCancunFuel = runCancunFuelIndexed := by
  funext fuel s
  unfold runCancunFuelIndexed
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runCancunFuel, runIndexed, indexed_step_eq]
    cases h : jauneCancunStep s with
    | next t =>
      have step := ih t
      rw [next_keeps_code s t h] at step
      exact step
    | _ => rfl

theorem runCancunFuel_add (a b : Nat) (s s₁ : CancunState)
    (h1 : runCancunFuel a s = .next s₁) :
    runCancunFuel (a + b) s = runCancunFuel b s₁ := by
  induction a generalizing s with
  | zero =>
    simp only [runCancunFuel] at h1
    injection h1 with hEq; subst hEq
    simp only [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    rw [runCancunFuel] at h1 ⊢
    cases hStep : jauneCancunStep s with
    | next sNext =>
      rw [hStep] at h1
      exact ih sNext h1
    | envCall _ _ | halted _ _ | fault _ =>
      rw [hStep] at h1; cases h1

/-- Start a fresh transaction. For nested frames preserve origStorage separately. -/
@[expose] def startFrame (code data : List UInt8) (gas : Nat)
    (storage transient : EvmWord → EvmWord) : CancunState where
  world :=
    { stack := [], mem := EvmMem.empty, storage := storage, origStorage := storage
      warmSlots := fun _ => false, tstorage := transient, calldata := data, code := code
      returnData := [], reverted := false, isStatic := false }
  gasRem := gas
  pc := 0

theorem readBytesBE_shift (r t : Nat → UInt8) (a b n : Nat)
    (h : ∀ i, i < n → r (a + i) = t (b + i)) :
    readBytesBE r a n = readBytesBE t b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [readBytesBE, readBytesBE, show r a = t b by simpa using h 0 (by omega)]
    rw [ih (a + 1) (b + 1) (fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega))]


/-- Decoder locality, including PUSH immediates truncated at end of code. -/
theorem decodeCancunAt_append (pre code : List UInt8) (i : Nat) :
    decodeCancunAt (pre ++ code) (pre.length + i) = decodeCancunAt code i := by
  have get (j : Nat) : (pre ++ code).getD (pre.length + j) 0 = code.getD j 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have read (n : Nat) :
      readBytesBE (fun j => (pre ++ code).getD j 0) (pre.length + i + 1) n =
      readBytesBE (fun j => code.getD j 0) (i + 1) n := by
    apply readBytesBE_shift
    intro j _
    rw [show pre.length + i + 1 + j = pre.length + (i + 1 + j) by omega]
    exact get _
  simp only [decodeCancunAt, List.length_append, Nat.add_le_add_iff_left, get, read]

end Aurora.Mounts.JauneEvmMount

end
