module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame
public import Aurora.Target.KeccakSchedule

/-!
# Keccak-f[1600] in Cancun bytecode

The EVM hash opcode has a fixed rate and padding. The transcript and the
384-bit Merkle tree instead require the permutation with custom rate lanes.
The installer defines a single relocatable routine. Every invocation runs
24 rounds and returns to the calling instruction stream.

Memory [0x1000, 0x2000) is reserved. Each 64-bit lane occupies the low part
of a 32-byte EVM word. The state uses lane x + 5*y. During a round, parity
is at 0x1320, rotated lanes are at 0x1400, theta corrections are at 0x1720,
and constants occupy [0x1800, 0x1b00). The call target lives at 0x1fe0.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage.CancunKeccakF

open Aurora.Prelude
open Aurora.Mounts.JauneEvmMount
open Aurora.Core.Syntax

/-- Literal numeric lanes are big-endian PUSH8 values on the EVM stack.
The lane order in the permutation is independent of this serialization. -/
@[expose] def pushLane (v : UInt64) : List UInt8 :=
  [0x67, (v >>> 56).toUInt8, (v >>> 48).toUInt8, (v >>> 40).toUInt8, (v >>> 32).toUInt8,
    (v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

/-- Memory offsets within one word of the VM's 16-bit addressing immediates. -/
@[expose] def pushOffset (off : Nat) : List UInt8 :=
  [0x61, UInt8.ofNat (off / 256), UInt8.ofNat off]

@[expose] def readAt (off : Nat) : List UInt8 := pushOffset off ++ [0x51]
@[expose] def writeAt (off : Nat) : List UInt8 := pushOffset off ++ [0x52]
@[expose] def laneAddr (i : Nat) := 0x1000 + 32 * i
@[expose] def loadLane (i : Nat) := readAt (laneAddr i)
@[expose] def storeLane (i : Nat) := writeAt (laneAddr i)

@[expose] def xorLane (i : Nat) : List UInt8 := loadLane i ++ [0x18] ++ storeLane i

@[expose] def clear : List UInt8 :=
  (List.range 25).flatMap fun i => [0x5f] ++ storeLane i

export Aurora.Target.ChainPackage.KeccakSchedule
  (roundConstants roundConstants_eq rhoPiSchedule lanes rhoPiSchedule_eq)

/-- Stack x :: mask :: tail. Truncate the rotated result to the low 64
bits and retain the mask across all 29 rotates in the round. -/
@[expose] def rot (k : Nat) : List UInt8 :=
  if k = 0 then [] else
    [0x80, 0x60, k.toUInt8, 0x1b, 0x90, 0x60, (64-k).toUInt8, 0x1c, 0x17, 0x81, 0x16]

@[expose] def parityAddr (x : Nat) := 0x1320 + 32*x
@[expose] def rhoAddr (i : Nat) := 0x1400 + 32*i
@[expose] def corrAddr (x : Nat) := 0x1720 + 32*x

@[expose] def theta : List UInt8 :=
  let c := (List.range 5).flatMap fun x =>
    loadLane x ++ ((List.range 4).flatMap fun y => loadLane (x+5*(y+1)) ++ [0x18]) ++
      writeAt (parityAddr x)
  let d := (List.range 5).flatMap fun x =>
    readAt (parityAddr ((x+1)%5)) ++ rot 1 ++ readAt (parityAddr ((x+4)%5)) ++
      [0x18] ++ writeAt (corrAddr x)
  c ++ d

@[expose] def rhoPi : List UInt8 :=
  rhoPiSchedule.zipIdx.flatMap fun ((i, k), j) =>
    loadLane i ++ readAt (corrAddr (i%5)) ++ [0x18] ++ rot k ++ writeAt (rhoAddr j)

@[expose] def chi : List UInt8 :=
  (List.range 25).flatMap fun i =>
    let row := 5*(i/5)
    readAt (rhoAddr (row + (i+1)%5)) ++ [0x19] ++
      readAt (rhoAddr (row + (i+2)%5)) ++ [0x16] ++
      readAt (rhoAddr i) ++ [0x18] ++ storeLane i

/-- The top of the stack holds the current round constant pointer.
The bottom holds the return address and the caller's unchanged stack. -/
@[expose] def roundBlock (t rp c : List UInt8) : List UInt8 :=
  let body := [0x5b] ++ pushLane 0xffffffffffffffff ++ t ++ rp ++ c ++
    [0x50, 0x80, 0x51] ++ xorLane 0 ++
    [0x60, 32, 0x01, 0x80] ++ pushOffset 0x1b00 ++ [0x14, 0x15]
  body ++ pushOffset (body.length+3) ++ [0x58, 0x03, 0x57, 0x50, 0x56]

@[expose] def roundLoop := roundBlock theta rhoPi chi

@[expose] def routine : List UInt8 :=
  [0x5b] ++ pushOffset 0x1800 ++ roundLoop

@[expose] def installConstants : List UInt8 :=
  roundConstants.zipIdx.flatMap fun (v,i) => pushLane v ++ writeAt (0x1800 + 32*i)

/-- Store the entry point (PC+14) and skip the routine. The jump after
PUSH2 is relative to the PC at byte 8. The installer is stack-neutral. -/
@[expose] def embed (subroutine table : List UInt8) : List UInt8 :=
  [0x58, 0x60, 14, 0x01] ++ writeAt 0x1fe0 ++
    [0x58] ++ pushOffset (6 + subroutine.length) ++ [0x01, 0x56] ++
    subroutine ++ [0x5b] ++ table

@[expose] def install := embed routine installConstants

/-- Push PC+9 as the return target and transfer control to the installed
permutation. No state outside the reserved memory is overwritten. -/
@[expose] def callKeccakF : List UInt8 :=
  [0x58, 0x60, 9, 0x01] ++ readAt 0x1fe0 ++ [0x56, 0x5b]

/-- Each word producer leaves a UInt64 on the stack. At a 16-word block
boundary the permutation is run immediately, including exact multiples. -/
@[expose] def absorb (pos : Nat) (words : List (List UInt8)) : List UInt8 :=
  let body := (words.zipIdx pos).flatMap fun (w,i) =>
    w ++ xorLane (i%16) ++ (if i%16 = 15 then callKeccakF else [])
  body ++ [0x60,0x06] ++ xorLane ((pos+words.length)%16) ++
    pushLane 0x8000000000000000 ++ xorLane 15 ++ callKeccakF

/-- A squeeze has the exact frame, lane assignments and padding of defaultSponge.
The caller appends the challenge and tag to its transcript after the squeeze. -/
@[expose] def squeeze (words : List (List UInt8)) (cursor : Nat) : List UInt8 :=
  let hdr := 0x3130305346525541 :: (Aurora.Core.ABT.encodeNatLimbs cursor ++
    Aurora.Core.ABT.encodeNatLimbs words.length)
  clear ++ absorb 0 (hdr.map pushLane ++ words) ++ loadLane 0

/-- Compress two six-lane digests. The destination is six consecutive
32-byte words outside the reserved scratch. Invalid arities revert. -/
@[expose] def compress384 (left right : List (List UInt8)) (dst : Nat) : List UInt8 :=
  if left.length = 6 ∧ right.length = 6 ∧ dst + 192 ≤ 65536 ∧
      (dst + 192 ≤ 0x1000 ∨ 0x2000 ≤ dst) then
    clear ++ ((left ++ right).zipIdx.flatMap fun (w,i) => w ++ storeLane i) ++
      pushLane 0x8000000000000001 ++ storeLane 12 ++ callKeccakF ++
      (List.range 6).flatMap fun i => loadLane i ++ writeAt (dst+32*i)
  else [0x5f,0x5f,0xfd]


private theorem flatBytes {α : Type} (xs : List α) (f : α → List UInt8) (n : Nat)
    (h : ∀ i ∈ xs, (f i).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (.head _), ih (fun i hi => h i (.tail _ hi)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem theta_size : theta.length = 260 := by
  unfold theta
  rw [List.length_append, flatBytes _ _ 28 (fun i _ => rfl), flatBytes _ _ 24 (fun i _ => rfl)]
  decide

private theorem rhoPi_size : rhoPi.length = 589 := by
  let body := fun ((i,k),j) =>
    loadLane i ++ readAt (corrAddr (i%5)) ++ [0x18] ++ rot k ++ writeAt (rhoAddr j)
  let rest := rhoPiSchedule.zipIdx.tail
  change (body ((0,0),0) ++ rest.flatMap body).length = _
  rw [List.length_append, flatBytes _ _ 24]
  · rw [show rest.length = 24 by rw [show rest = _ from rfl, List.length_tail, List.length_zipIdx]; rfl]
    rfl
  · intro e he
    have k : ∀ x ∈ rest, x.1.2 ≠ 0 := by decide
    obtain ⟨⟨i,rotBy⟩,j⟩ := e
    have nz : rotBy ≠ 0 := k _ he
    simp only [body, rot, nz, ↓reduceIte]
    rfl

private theorem chi_size : chi.length = 475 := by
  rw [chi, flatBytes _ _ 19 (fun i _ => rfl), List.length_range]

private theorem roundBlock_length (t rp c : List UInt8) :
    (roundBlock t rp c).length = t.length + rp.length + c.length + 39 := by
  simp only [roundBlock, List.length_append, List.length_cons, List.length_nil, pushOffset,
    pushLane, xorLane, loadLane, storeLane, readAt, writeAt]
  omega

private theorem embed_length (subroutine table : List UInt8) :
    (embed subroutine table).length = subroutine.length + table.length + 15 := by
  simp only [embed, List.length_append, List.length_cons, List.length_nil, pushOffset, writeAt]
  omega

/-- Count the exact deployed routine size from the per-lane instruction
lengths without expanding the permutation to a concrete byte array. -/
theorem install_length : install.length = 1694 := by
  have table : installConstants.length = 312 := by
    rw [installConstants, flatBytes _ _ 13 (fun i _ => rfl)]
    rfl
  rw [install, embed_length, table, routine, List.length_append, roundLoop,
    roundBlock_length, theta_size, rhoPi_size, chi_size]
  rfl

end Aurora.Target.ChainPackage.CancunKeccakF
end
