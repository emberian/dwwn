module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable.Step
public import Aurora.Mounts.JauneEvmMount.Runtime.FlatMemory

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

/-! ## Frame execution over flat stores

The reference transition builds one closure for each write to memory, storage
or the warm set. The runner below performs the reference transition on a state
whose stores are views of ordered maps, then replaces each new closure by the
view of an updated map. Only instructions that read a long byte string through
a list, or test a jump destination, have an indexed variant. -/

/-- Zero-padded read of a prepared byte string. -/
private def byteAt (bytes : Array UInt8) (i : Nat) : UInt8 := bytes[i]?.getD 0

open Aurora.Prelude (Overlay)

private theorem byteAt_toArray (bytes : List UInt8) :
    byteAt bytes.toArray = fun i => bytes.getD i 0 := by
  funext i
  rw [byteAt, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- One flag for each code byte. `skip` counts the PUSH payload bytes still to pass. -/
private def markDests : List UInt8 → Nat → Array Bool → Array Bool
  | [], _, acc => acc
  | _ :: xs, skip + 1, acc => markDests xs skip (acc.push false)
  | b :: xs, 0, acc =>
    markDests xs (if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0) (acc.push (b == 0x5b))

private theorem markDests_append (xs : List UInt8) (skip : Nat) (acc : Array Bool) :
    markDests xs skip acc = acc ++ markDests xs skip #[] := by
  induction xs generalizing skip acc with
  | nil => rw [markDests, markDests, Array.append_empty]
  | cons b xs ih =>
    cases skip <;>
    · rw [markDests, markDests, ih, ih _ (Array.push #[] _), ← Array.append_assoc]
      rfl

private theorem markDests_cons (b : UInt8) (xs : List UInt8) (skip i : Nat) :
    (markDests (b :: xs) skip #[])[i + 1]?.getD false =
      (markDests xs (match skip with
        | 0 => if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0
        | k + 1 => k) #[])[i]?.getD false := by
  cases skip <;>
  · rw [markDests, markDests_append, Array.getElem?_append_right (Nat.le_add_left 1 i)]
    rfl

private theorem markDests_skip (xs : List UInt8) (skip i : Nat) :
    (markDests xs skip #[])[i]?.getD false =
      if i < skip then false else (markDests (xs.drop skip) 0 #[])[i - skip]?.getD false := by
  induction skip generalizing xs i with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rw [List.drop_nil, markDests, markDests]; split <;> rfl
    | cons b xs =>
      cases i with
      | zero =>
        rw [markDests, markDests_append, ite_eq_left (Nat.succ_pos k),
          Array.getElem?_append_left (Nat.zero_lt_one)]
        rfl
      | succ i =>
        rw [markDests_cons, ih, List.drop_succ_cons, Nat.add_sub_add_right]
        simp only [Nat.add_lt_add_iff_right]

private theorem scanSuffix_marks (target : Nat) (fuel : Nat) (xs : List UInt8) (pos : Nat)
    (enough : xs.length < fuel) :
    scanSuffix target xs pos fuel =
      if target < pos then false else (markDests xs 0 #[])[target - pos]?.getD false := by
  induction fuel generalizing xs pos with
  | zero => omega
  | succ fuel ih =>
    cases xs with
    | nil => rw [scanSuffix, markDests]; split <;> rfl
    | cons b xs =>
      rw [scanSuffix]
      by_cases lt : target < pos
      · rw [ite_eq_left lt, ite_eq_left lt]
      rw [ite_eq_right lt, ite_eq_right lt]
      by_cases eq : pos = target
      · rw [ite_eq_left (beq_iff_eq.mpr eq), eq, Nat.sub_self, markDests, markDests_append,
          Array.getElem?_append_left (Nat.zero_lt_one)]
        rfl
      · rw [ite_eq_right (fun h => eq (beq_iff_eq.mp h))]
        dsimp only
        rw [ih _ _ (by rw [List.length_drop]; rw [List.length_cons] at enough; omega),
          show target - pos = (target - pos - 1) + 1 by omega, markDests_cons]
        dsimp only
        generalize (if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0) = width
        rw [markDests_skip xs width]
        by_cases h : target < pos + (1 + width)
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega),
            show target - (pos + (1 + width)) = target - pos - 1 - width by omega]

private theorem markDests_valid (code : List UInt8) (target : Nat) :
    (markDests code 0 #[])[target]?.getD false = isValidJumpDest code target := by
  rw [isValidJumpDest_csimp, isValidJumpDestLinear, scanSuffix_marks _ _ _ _ (Nat.lt_succ_self _),
    ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero]

/-- What stays fixed while a frame runs: indexed code and calldata, the jump
table, built at the first taken jump, and the stores at entry. -/
private structure FrameImage where
  code : Array UInt8
  data : Array UInt8
  dests : Thunk (Array Bool)
  bytes : Nat → UInt8
  storage : EvmWord → EvmWord
  tstorage : EvmWord → EvmWord
  warm : EvmWord → Bool

private def FrameImage.of (w : CancunWorld) : FrameImage where
  code := w.code.toArray
  data := w.calldata.toArray
  dests := Thunk.mk fun _ => markDests w.code 0 #[]
  bytes := w.mem.bytes
  storage := w.storage
  tstorage := w.tstorage
  warm := w.warmSlots

/-- Everything written since entry. -/
private structure FlatStores where
  mem : WordMemory := ∅
  storage : Overlay EvmWord EvmWord := ∅
  tstorage : Overlay EvmWord EvmWord := ∅
  warm : Overlay EvmWord Bool := ∅

namespace FlatStores

/-- Replace the four stores of a world by views. -/
private def mount (d : FlatStores) (I : FrameImage) (w : CancunWorld) : CancunWorld :=
  { w with
    mem := { w.mem with bytes := d.mem.view I.bytes }
    storage := d.storage.view I.storage
    tstorage := d.tstorage.view I.tstorage
    warmSlots := d.warm.view I.warm }

private theorem mount_eq {d : FlatStores} {I : FrameImage} {w : CancunWorld}
    (hm : d.mem.view I.bytes = w.mem.bytes) (hs : d.storage.view I.storage = w.storage)
    (ht : d.tstorage.view I.tstorage = w.tstorage) (hw : d.warm.view I.warm = w.warmSlots) :
    d.mount I w = w := by
  rw [mount, hm, hs, ht, hw]

private theorem mount_entry (w : CancunWorld) :
    ({} : FlatStores).mount (.of w) w = w :=
  mount_eq (WordMemory.view_empty _) (Overlay.view_empty _) (Overlay.view_empty _)
    (Overlay.view_empty _)

/-- The reference transition, with indexed reads for four instructions. -/
private def apply (d : FlatStores) (I : FrameImage) (op : CancunOp) (w : CancunWorld)
    (pc gas : Nat) : Option (CancunWorld × List (Nat × Nat) × Nat × Nat) :=
  match op with
  | .mload =>
    match w.stack with
    | offW :: rest =>
      let off := offW.toNat
      some ({ w with
          stack := d.mem.loadWord I.bytes off :: rest
          mem := { w.mem with activeSize := memorySizeAfterAccess w.mem.activeSize off 32 } },
        [(off, 32)], gasVeryLow + memoryExpansionCost w.mem.activeSize off 32, pc + 1)
    | _ => none
  | .calldataload =>
    match w.stack with
    | offW :: rest =>
      some ({ w with stack := readWordBE (byteAt I.data) offW.toNat :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .jump =>
    match w.stack with
    | dest :: rest =>
      if I.dests.get[dest.toNat]?.getD false then
        some ({ w with stack := rest }, [], gasMid, dest.toNat)
      else none
    | _ => none
  | .jumpi =>
    match w.stack with
    | dest :: cond :: rest =>
      if cond == 0#256 then some ({ w with stack := rest }, [], gasHigh, pc + 1)
      else if I.dests.get[dest.toNat]?.getD false then
        some ({ w with stack := rest }, [], gasHigh, dest.toNat)
      else none
    | _ => none
  | op => cancunApplyOp op w pc gas

private theorem apply_eq (d : FlatStores) (I : FrameImage) (op : CancunOp) (w : CancunWorld)
    (pc gas : Nat) (hm : d.mem.view I.bytes = w.mem.bytes) (hd : I.data = w.calldata.toArray)
    (hj : I.dests.get = markDests w.code 0 #[]) :
    d.apply I op w pc gas = cancunApplyOp op w pc gas := by
  unfold apply
  split
  · rw [cancunApplyOp]
    cases w.stack with
    | nil => rfl
    | cons off rest =>
      dsimp only
      rw [WordMemory.loadWord_eq, hm]
      rfl
  · rw [cancunApplyOp, hd, byteAt_toArray]
    cases w.stack <;> rfl
  · rw [cancunApplyOp, hj]
    simp only [markDests_valid]
    cases w.stack <;> rfl
  · rw [cancunApplyOp, hj]
    simp only [markDests_valid]
    rcases w.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  · rfl

/-- Follow the writes of one successful instruction, given the world before it. -/
private def after (d : FlatStores) (I : FrameImage) (op : CancunOp) (w : CancunWorld) :
    FlatStores :=
  match op, w.stack with
  | .mstore, off :: v :: _ => { d with mem := d.mem.storeWord I.bytes off.toNat v }
  | .mstore8, off :: v :: _ =>
    { d with
      mem := d.mem.writeSpan
        (writeByte w.mem.bytes off.toNat (UInt8.ofNat (v.toNat % 256))) off.toNat 1 }
  | .mcopy, dst :: src :: n :: _ =>
    { d with
      mem := d.mem.writeSpan
        (copyBytes w.mem.bytes dst.toNat w.mem.bytes src.toNat n.toNat) dst.toNat n.toNat }
  | .calldatacopy, dst :: src :: n :: _ =>
    { d with
      mem := d.mem.writeSpan
        (copyBytes w.mem.bytes dst.toNat (byteAt I.data) src.toNat n.toNat) dst.toNat n.toNat }
  | .codecopy, dst :: src :: n :: _ =>
    { d with
      mem := d.mem.writeSpan
        (copyBytes w.mem.bytes dst.toNat (byteAt I.code) src.toNat n.toNat) dst.toNat n.toNat }
  | .sload, k :: _ => { d with warm := d.warm.insert k true }
  | .sstore, k :: v :: _ =>
    { d with storage := d.storage.insert k v, warm := d.warm.insert k true }
  | .tstore, k :: v :: _ => { d with tstorage := d.tstorage.insert k v }
  | _, _ => d

private theorem view_set {α : Type} (m : Overlay EvmWord α) (base f : EvmWord → α)
    (h : m.view base = f) (k : EvmWord) (v : α) :
    Overlay.view (m.insert k v) base = fun q => if q == k then v else f q := by
  rw [Overlay.view_insert, h]
  funext q
  simp only [beq_iff_eq]

private theorem view_copy (d : FlatStores) (I : FrameImage) (w : CancunWorld)
    (hm : d.mem.view I.bytes = w.mem.bytes) (src : Nat → UInt8) (dst off n : Nat) :
    (d.mem.writeSpan (copyBytes w.mem.bytes dst src off n) dst n).view I.bytes =
      copyBytes w.mem.bytes dst src off n :=
  WordMemory.view_writeSpan _ _ _ _ _ fun i hi => by rw [hm]; exact ite_eq_right hi

private theorem copyFrom_bytes (m : EvmMem) (dst : Nat) (src : Nat → UInt8) (off n : Nat) :
    (m.copyFrom dst src off n).bytes = copyBytes m.bytes dst src off n := by
  unfold EvmMem.copyFrom
  split
  · rename_i h
    funext i
    rw [copyBytes, ite_eq_right (by have := beq_iff_eq.mp h; omega)]
  · rfl

set_option maxHeartbeats 1600000 in
private theorem mount_after (d : FlatStores) (I : FrameImage) (op : CancunOp) (w w' : CancunWorld)
    (pc gas : Nat) (spans : List (Nat × Nat)) (fee target : Nat) (live : op ≠ .revert)
    (h : cancunApplyOp op w pc gas = some (w', spans, fee, target))
    (hc : I.code = w.code.toArray) (hd : I.data = w.calldata.toArray)
    (hw : d.mount I w = w) :
    (d.after I op w).mount I w' = w' ∧ w'.code = w.code ∧ w'.calldata = w.calldata := by
  have hm : d.mem.view I.bytes = w.mem.bytes := congrArg (fun w => w.mem.bytes) hw
  have hs : d.storage.view I.storage = w.storage := congrArg CancunWorld.storage hw
  have ht : d.tstorage.view I.tstorage = w.tstorage := congrArg CancunWorld.tstorage hw
  have hr : d.warm.view I.warm = w.warmSlots := congrArg CancunWorld.warmSlots hw
  cases op
  case revert => exact absurd rfl live
  all_goals
    simp only [cancunApplyOp] at h
    repeat' first
      | contradiction
      | split at h
  all_goals
    injection h with he
    cases he
    refine ⟨?_, rfl, rfl⟩
  all_goals first
    | exact mount_eq hm hs ht hr
    | (first
         | (rename_i e; have stk : w.stack = _ := e)
         | (rename_i e _; have stk : w.stack = _ := e)
         | (rename_i e _ _; have stk : w.stack = _ := e)
       simp only [after, stk]
       first
         | exact mount_eq ((WordMemory.view_storeWord _ _ _ _).trans (by rw [hm]; rfl)) hs ht hr
         | exact mount_eq (WordMemory.view_writeSpan _ _ _ _ _ fun i hi => by
             rw [hm, writeByte, ite_eq_right (fun q => hi (by have := beq_iff_eq.mp q; omega))]) hs ht hr
         | exact mount_eq (view_copy d I w hm _ _ _ _) hs ht hr
         | exact mount_eq (by
             rw [view_copy d I w hm, copyFrom_bytes, hd, byteAt_toArray]) hs ht hr
         | exact mount_eq (by
             rw [view_copy d I w hm, copyFrom_bytes, hc, byteAt_toArray]) hs ht hr
         | exact mount_eq hm hs ht (view_set _ _ _ hr _ _)
         | exact mount_eq hm hs (view_set _ _ _ ht _ _) hr
         | exact mount_eq hm (view_set _ _ _ hs _ _) ht (view_set _ _ _ hr _ _))

end FlatStores

/-- Turn an applied instruction into a step outcome, after the gas test. -/
private def settleStep (op : CancunOp) (s : CancunState)
    (r : Option (CancunWorld × List (Nat × Nat) × Nat × Nat)) : IsaStepOutcome CancunState Unit :=
  match r with
  | none => .fault faultMemAccess
  | some (w, _, cost, pc) =>
    if decide (cost ≤ s.gasRem) then
      match op with
      | .stop | .ret => .halted { s with world := w, gasRem := s.gasRem - cost } 0
      | .revert => .halted { s with world := w, gasRem := s.gasRem - cost } 1
      | _ => .next { world := w, gasRem := s.gasRem - cost, pc := pc }
    else .fault faultOutOfMeter

private theorem step_settle (s : CancunState) :
    jauneCancunStep s = settleStep (decodeCancunAt s.world.code s.pc) s
      (cancunApplyOp (decodeCancunAt s.world.code s.pc) s.world s.pc s.gasRem) := by
  unfold jauneCancunStep
  generalize decodeCancunAt s.world.code s.pc = op
  cases op <;> rfl

private theorem settle_next {op : CancunOp} {s t : CancunState}
    {r : Option (CancunWorld × List (Nat × Nat) × Nat × Nat)} (h : settleStep op s r = .next t) :
    op ≠ .revert ∧ ∃ spans fee, r = some (t.world, spans, fee, t.pc) := by
  unfold settleStep at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · contradiction
      · contradiction
      · rename_i hr
        cases h
        exact ⟨hr, _, _, rfl⟩
    · contradiction

/-- KECCAK256, RETURN and REVERT copy their slice. Test the charge first, so
that an unaffordable length is refused without reading memory. -/
private def sliceUnpaid (op : CancunOp) (w : CancunWorld) (gas : Nat) : Bool :=
  match op, w.stack with
  | .keccak256, off :: n :: _ =>
    !decide (gasKeccak256 + gasKeccak256Word * ceilDiv n.toNat 32 +
      memoryExpansionCost w.mem.activeSize off.toNat n.toNat ≤ gas)
  | .ret, off :: n :: _ | .revert, off :: n :: _ =>
    !decide (memoryExpansionCost w.mem.activeSize off.toNat n.toNat ≤ gas)
  | _, _ => false

private theorem sliceUnpaid_fault (op : CancunOp) (s : CancunState)
    (h : sliceUnpaid op s.world s.gasRem = true) :
    settleStep op s (cancunApplyOp op s.world s.pc s.gasRem) = .fault faultOutOfMeter := by
  unfold sliceUnpaid at h
  split at h
  all_goals first
    | contradiction
    | (rename_i e
       rw [Bool.not_eq_true'] at h
       simp only [cancunApplyOp, e]
       exact ite_eq_right (fun q => Bool.false_ne_true (h.symm.trans q)))

/-- Run up to `fuel` instructions and fold `note` over the successful ones,
given each instruction and the world before it. A fault is settled in place. -/
@[expose] def runCancunNoting {σ : Type} (note : CancunOp → CancunWorld → σ → σ) :
    Nat → σ → CancunState → IsaStepOutcome CancunState Unit × σ
  | 0, a, s => (.next s, a)
  | n + 1, a, s =>
    match jauneCancunStep s with
    | .next t => runCancunNoting note n (note (decodeCancunAt s.world.code s.pc) s.world a) t
    | .fault reason => (settleFault s reason, a)
    | out => (out, a)

private def runFlat {σ : Type} (note : CancunOp → CancunWorld → σ → σ) (I : FrameImage) :
    Nat → FlatStores → σ → CancunState → IsaStepOutcome CancunState Unit × σ
  | 0, _, a, s => (.next s, a)
  | n + 1, d, a, s =>
    let op := decodeCancunAtIndexed I.code s.pc
    if sliceUnpaid op s.world s.gasRem then (settleFault s faultOutOfMeter, a)
    else
      match settleStep op s (d.apply I op s.world s.pc s.gasRem) with
      | .next t =>
        let d' := d.after I op s.world
        runFlat note I n d' (note op s.world a) { t with world := d'.mount I t.world }
      | .fault reason => (settleFault s reason, a)
      | out => (out, a)

private theorem runFlat_eq {σ : Type} (note : CancunOp → CancunWorld → σ → σ) (I : FrameImage)
    (n : Nat) (d : FlatStores) (a : σ) (s : CancunState)
    (hc : I.code = s.world.code.toArray) (hd : I.data = s.world.calldata.toArray)
    (hj : I.dests.get = markDests s.world.code 0 #[]) (hw : d.mount I s.world = s.world) :
    runFlat note I n d a s = runCancunNoting note n a s := by
  induction n generalizing d a s with
  | zero => rfl
  | succ n ih =>
    rw [runFlat, runCancunNoting, step_settle, hc, decodeCancunAtIndexed_eq]
    dsimp only
    generalize hop : decodeCancunAt s.world.code s.pc = op
    by_cases hu : sliceUnpaid op s.world s.gasRem = true
    · rw [ite_eq_left hu, sliceUnpaid_fault op s hu]
    · rw [ite_eq_right hu,
        d.apply_eq I op s.world s.pc s.gasRem (congrArg (fun w => w.mem.bytes) hw) hd hj]
      cases h : settleStep op s (cancunApplyOp op s.world s.pc s.gasRem) with
      | next t =>
        obtain ⟨live, spans, fee, ha⟩ := settle_next h
        obtain ⟨hm, kc, kd⟩ := d.mount_after I op s.world t.world s.pc s.gasRem spans fee t.pc live ha
          hc hd hw
        dsimp only
        rw [hm]
        exact ih _ _ t (hc.trans (congrArg _ kc.symm)) (hd.trans (congrArg _ kd.symm))
          (hj.trans (congrArg (markDests · 0 #[]) kc.symm)) hm
      | _ => rfl

/-- The noted run over ordered maps and an indexed code image. -/
def runCancunNotingFast {σ : Type} (note : CancunOp → CancunWorld → σ → σ)
    (fuel : Nat) (a : σ) (s : CancunState) : IsaStepOutcome CancunState Unit × σ :=
  runFlat note (.of s.world) fuel {} a s

@[csimp] theorem runCancunNoting_csimp : @runCancunNoting = @runCancunNotingFast := by
  funext σ note fuel a s
  exact (runFlat_eq note _ fuel {} a s rfl rfl rfl (FlatStores.mount_entry s.world)).symm

/-- Run a frame without notes. -/
def runCancunFuelFast (fuel : Nat) (s : CancunState) : IsaStepOutcome CancunState Unit :=
  (runCancunNoting (fun _ _ u => u) fuel () s).1

@[csimp] theorem runCancunFuel_csimp : @runCancunFuel = @runCancunFuelFast := by
  funext fuel s
  unfold runCancunFuelFast
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runCancunFuel, runCancunNoting]
    cases jauneCancunStep s with
    | next t => exact ih t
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
