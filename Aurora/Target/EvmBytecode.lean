module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime

/-! Byte encoding for the mounted instruction set used by both algebraic
backends and construction code. A compiler must replay instruction boundaries
on the resulting image before accepting an untrusted schedule. -/

set_option autoImplicit false
public section

namespace Aurora.Target.JauneEvm

/-- EIP-170 contract bytecode size ceiling (`≤ 24,576` bytes). -/
@[expose] def eip170MaxBytes : Nat := 24576

/-- Inclusive EIP-170 limit for serialized runtimes and symbolic byte counts. -/
@[expose] def checkEip170ByteLength (n : Nat) : Bool := decide (n ≤ eip170MaxBytes)

/-- Encode a `Nat` as a big-endian 32-byte `PUSH32` immediate payload. -/
@[expose] def natTo32BytesBE (v : Nat) : List UInt8 :=
  Aurora.Mounts.JauneEvmMount.wordToBytes32BE (BitVec.ofNat 256 v)


open Aurora.Mounts.JauneEvmMount (CancunOp wordToBytes32BE)

namespace StackSched

/-- Low-level encoder. Immediate widths and shuffle depths are checked by
replaying the actual mounted decoder. Out-of-domain encodings are rejected
by that check before publication. -/
@[expose] def encode : CancunOp → List UInt8
  | .push width v => (if width ≤ 32 then UInt8.ofNat (0x5f + width) else 0xfe) :: (wordToBytes32BE v).drop (32 - width)
  | .dup d => [(if 1 ≤ d ∧ d ≤ 16 then UInt8.ofNat (0x7f + d) else 0xfe)]
  | .swap d => [(if 1 ≤ d ∧ d ≤ 16 then UInt8.ofNat (0x8f + d) else 0xfe)]
  | .stop => [0x00]
  | .add => [0x01]
  | .mul => [0x02]
  | .sub => [0x03]
  | .div => [0x04]
  | .sdiv => [0x05]
  | .mod => [0x06]
  | .smod => [0x07]
  | .addmod => [0x08]
  | .mulmod => [0x09]
  | .exp => [0x0a]
  | .signextend => [0x0b]
  | .lt => [0x10]
  | .gt => [0x11]
  | .slt => [0x12]
  | .sgt => [0x13]
  | .eq => [0x14]
  | .iszero => [0x15]
  | .andOp => [0x16]
  | .orOp => [0x17]
  | .xorOp => [0x18]
  | .notOp => [0x19]
  | .byteOp => [0x1a]
  | .shl => [0x1b]
  | .shr => [0x1c]
  | .sar => [0x1d]
  | .mulfield => [0x1f]
  | .keccak256 => [0x20]
  | .caller => [0x33]
  | .callvalue => [0x34]
  | .calldataload => [0x35]
  | .calldatasize => [0x36]
  | .calldatacopy => [0x37]
  | .codecopy => [0x39]
  | .pop => [0x50]
  | .mload => [0x51]
  | .mstore => [0x52]
  | .mstore8 => [0x53]
  | .sload => [0x54]
  | .sstore => [0x55]
  | .jump => [0x56]
  | .jumpi => [0x57]
  | .pc => [0x58]
  | .msize => [0x59]
  | .gas => [0x5a]
  | .jumpdest => [0x5b]
  | .tload => [0x5c]
  | .tstore => [0x5d]
  | .mcopy => [0x5e]
  | .ret => [0xf3]
  | .revert => [0xfd]
  | .invalid => [0xfe]

/-- The decoder must recover every legal depth, including both endpoints.
A bad depth cannot wrap to a different legal opcode. -/
theorem encode_shuffle_boundary :
    ((List.range 16).all fun i =>
      decide (Aurora.Mounts.JauneEvmMount.decodeCancunAt (encode (.dup (i+1))) 0 = .dup (i+1)) &&
      decide (Aurora.Mounts.JauneEvmMount.decodeCancunAt (encode (.swap (i+1))) 0 = .swap (i+1))) = true ∧
    encode (.dup 0) = [0xfe] ∧ encode (.swap 0) = [0xfe] ∧
    encode (.dup 17) = [0xfe] ∧ encode (.swap 17) = [0xfe] ∧
    encode (.dup 257) = [0xfe] ∧ encode (.swap 257) = [0xfe] := by
  decide +kernel

/-- Pin PUSH0, compact immediate order, and the full PUSH32 endpoint.
The two interior zero bytes are part of the payload. -/
theorem encode_immediate_boundary :
    encode (.push 0 0) = [0x5f] ∧
    encode (.push 1 0xff) = [0x60, 0xff] ∧
    encode (.push 4 0xab0000cd) = [0x63, 0xab, 0, 0, 0xcd] ∧
    encode (.push 32 (BitVec.ofNat 256 (2^255+7))) =
      [0x7f,0x80] ++ List.replicate 30 0 ++ [7] ∧
    (encode (.push 33 1)).head? = some 0xfe ∧
    (encode (.push 256 0)).head? = some 0xfe := by
  decide +kernel

end StackSched

/-- Consume a success flag. PC + 8 is the following JUMPDEST. On failure
revert with empty output. -/
@[expose] def revertZeroBytes : List UInt8 :=
  [0x58,0x60,8,0x01,0x57,0x5f,0x5f,0xfd,0x5b]

set_option backward.match.sparseCases false in
@[expose] def evmOpByteLen : CancunOp → Nat
  | .push n _ => 1 + min n 32
  | _ => 1

@[expose] def emitEvmBytes (ops : List CancunOp) : List UInt8 :=
  ops.flatMap StackSched.encode

@[expose] def evmByteLen (ops : List CancunOp) : Nat :=
  (ops.map evmOpByteLen).sum

private theorem encoded_length (op : CancunOp) :
    (StackSched.encode op).length = evmOpByteLen op := by
  cases op <;> try rfl
  simp only [StackSched.encode, wordToBytes32BE, List.length_cons, List.length_drop,
    List.length_map, List.length_range, evmOpByteLen]
  rw [Nat.sub_sub_eq_min, Nat.min_comm, Nat.add_comm]

/-- Consecutive payloads must stay intact across the ABI and MULFIELD boundary. -/
theorem emitEvmBytes_packed :
    emitEvmBytes [.push 2 0x7f80, .push 1 0xfd, .mulfield, .dup 1, .xorOp, .iszero] =
      [0x61, 0x7f, 0x80, 0x60, 0xfd, 0x1f, 0x80, 0x18, 0x15] := by decide

theorem emitEvmBytes_length_eq (ops : List CancunOp) :
    (emitEvmBytes ops).length = evmByteLen ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    unfold emitEvmBytes evmByteLen at *
    rw [List.flatMap_cons, List.length_append, encoded_length, ih, List.map_cons, List.sum_cons]

/-- Check the size without materializing bytecode. -/
@[expose] def checkEip170Fits (ops : List CancunOp) : Bool :=
  checkEip170ByteLength (evmByteLen ops)

theorem checkEip170Fits_iff (ops : List CancunOp) :
    checkEip170Fits ops = true ↔ (emitEvmBytes ops).length ≤ eip170MaxBytes := by
  rw [emitEvmBytes_length_eq]
  simp [checkEip170Fits, checkEip170ByteLength]

end Aurora.Target.JauneEvm

end
