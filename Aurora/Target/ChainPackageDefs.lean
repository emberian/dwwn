module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

set_option autoImplicit false

public section

namespace Aurora.Target.ChainPackage

/-! ## 2. SIMD-0189 Strict `sBPFv3` ELF64 Format Constants & Strict Parser Spec -/

@[expose] def elfMagicU32   : UInt32 := 0x464c457f -- "\x7fELF" little-endian
@[expose] def elfClass64    : UInt8  := 2
@[expose] def elfDataLsb    : UInt8  := 1
@[expose] def evCurrent     : UInt8  := 1
@[expose] def osabiNone     : UInt8  := 0
@[expose] def etDyn         : UInt16 := 3
@[expose] def emBpf         : UInt16 := 0xf7
@[expose] def sbpfV3Flags   : UInt32 := 3
@[expose] def ptLoad        : UInt32 := 1
@[expose] def pfExec        : UInt32 := 1
@[expose] def pfRead        : UInt32 := 4
@[expose] def ehdrBytes     : Nat    := 64
@[expose] def phdrBytes     : Nat    := 56
@[expose] def mmBytecodeVaddr : UInt64 := 0x100000000
@[expose] def mmStackVaddr    : UInt64 := 0x200000000
@[expose] def mmInputVaddr    : UInt64 := 0x400000000

/-- Agave / Firedancer `bpfReturn` exit status convention (`0` = success, nonzero = `InstrError`). -/
@[expose] def agaveStatusSuccess            : UInt64 := 0
@[expose] def agaveStatusInvalidProof       : UInt64 := 1
@[expose] def agaveStatusInvalidAccountData : UInt64 := (4 : UInt64) <<< 32
@[expose] def agaveStatusMissingSignature   : UInt64 := (8 : UInt64) <<< 32

/-- Strict SIMD-0189 loaded image summary recovered by `peekStrictSbpfV3`. -/
structure StrictSbpfImage where
  rodataBytes   : ByteArray
  bytecodeBytes : ByteArray
  entryPc       : Nat
  deriving DecidableEq

/-- EIP-3860 maximum initcode length (`49,152` bytes = `2 * 24,576`). -/
@[expose] def eip3860MaxInitcodeBytes : Nat := 49152

end Aurora.Target.ChainPackage

end
