module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfStrictElf
public import Aurora.Target.ChainSponge

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

/-- The chain-neutral encoding agrees byte-for-byte with the emitter. -/
theorem chainWordLE_eq (w : UInt64) : chainWordLE w = wordToBytesLE w := rfl

@[expose] def sbpfPacketBytes (ws : List UInt64) : ByteArray :=
  ⟨(ws.flatMap wordToBytesLE).toArray⟩

theorem sbpfPacketBytes_size (ws : List UInt64) : (sbpfPacketBytes ws).size = 8 * ws.length :=
  size_inputBytes ws

theorem sbpfPacketBytes_challenge (xs : List UInt64) (cursor : Nat) :
    sbpfPacketBytes (Aurora.Core.Syntax.spongeFrame xs cursor) = chainFrame xs cursor := by
  have e : chainWordLE = wordToBytesLE := funext chainWordLE_eq
  rw [chainFrame, e, sbpfPacketBytes]

/-- Serialize a zero-account instruction. The verifier reads the byte
length at r1+8 and the payload at r1+16. Its code never reads the executing
program's trailing public key. -/
@[expose] def sbpfInstruction (packet : List UInt64) : ByteArray :=
  sbpfPacketBytes (0 :: UInt64.ofNat (8 * packet.length) :: (packet ++ [11,12,13,14]))

theorem sbpfInstruction_length (packet : List UInt64) :
    (sbpfInstruction packet).size = 48 + 8 * packet.length ∧
      loadLE64 (sbpfInstruction packet) 8 8 = UInt64.ofNat (8 * packet.length) := by
  rw [sbpfInstruction]
  constructor
  · simp only [sbpfPacketBytes_size, List.length_cons, List.length_nil, List.length_append]
    omega
  · exact read_word_bytes (0 :: UInt64.ofNat (8 * packet.length) :: (packet ++ [11,12,13,14])) 1 (by simp)

/-- Execute the supplied untrusted bytes directly against a loaded image.
A bad ELF, fault, exhaustion or environmental call is distinct from a normal
Agave program error. The independent fuel bound also admits Keccak-f loops. -/
@[expose] def runBoundSbpfElf (elf input : ByteArray) (budget : Nat := 1400000) : Option UInt64 := do
  let image ← loadStrictSbpfV3 elf
  let region : InputRegion :=
    { vaddrOffset := 0, data := input, addressSpaceReserved := input.size, writable := false }
  let st : SvmV3State := {
    prog := { text := image.words.toArray, entryPc := image.entryPc }
    regs := fun r => match r.val with
      | 1 => inputRegionStart
      | 10 => stackRegionStart + UInt64.ofNat stackFrameSize
      | _ => 0
    pc := UInt64.ofNat image.entryPc, frames := [], cu := budget
    mem := { SvmMemory.empty with
      rodata := image.rodataBytes
      stack := zeroBytes stackFrameSize
      inputs := #[region] } }
  runSvmToExit budget st

@[expose] def runBoundSbpfPacket (code : List SbpfInsn) (packet : List UInt64) : Option Bool :=
  (runBoundSbpfElf (emitStrictSbpfV3Elf [] code) (sbpfInstruction packet)).map (· == 0)

end Aurora.Target.ChainPackage
end
