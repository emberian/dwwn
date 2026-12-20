module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotAlloc
public import Aurora.Target.SbpfStrictElf

/-! Reuse the standard allocator in a vault with a run-time input pointer.
The caller reserves the high end of the first frame for account pointers,
hash descriptors and other live data. The allocator owns only the lower
portion. No part of the serialized account span is narrowed to a UInt16. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultLive

/-- `base` must survive all arithmetic temporaries. Registers 6–9 are also
preserved across calls when a hash or transfer precedes the predicate. -/
@[expose] def isBase (base : SbpfReg) : Bool :=
  decide (3 ≤ base.mounted.val ∧ base.mounted.val ≤ 9)

/-- Shift the checked stack by a whole number of words, and read inputs
relative to the caller's dynamic pointer (input region or caller frame). -/
@[expose] def relocate (base : SbpfReg) (keep : Nat) : SbpfInsn → SbpfInsn
  | .ldxdw d .r6 off => .ldxdw d base off
  | .ldxdw d .r10 off => .ldxdw d .r10 (off - slotOff keep)
  | .stxdw .r10 s off => .stxdw .r10 s (off - slotOff keep)
  | i => i

/-- Checked on the original signed offsets, before subtracting the
reservation. Every actual access must fit in the remaining frame. -/
@[expose] def fits (keep : Nat) (i : SbpfInsn) : Bool :=
  match frameOffset? i with
  | some off => decide (61440 + 8 * keep ≤ off.toNat)
  | none => true

end VaultLive

/-- Compile a fall-through Boolean kernel. `base` points to the first input
word. The caller retains r3..r10 and the top `reservedWords` stack words.
The result is in r0, with 1 for success, 0 for failure. -/
@[expose] def compileVaultLiveBody (base : SbpfReg) (reservedWords numInputs : Nat)
    (ops : List (VOp UInt64)) : Option (List SbpfInsn) := do
  guard (VaultLive.isBase base && decide (reservedWords ≤ 512))
  let body ← checkedLiveBody numInputs ops
  guard (body.all (VaultLive.fits reservedWords))
  return .mov32Imm .r0 1 :: body.map (VaultLive.relocate base reservedWords)

/-- The caller provides the verified account/shell prologue and settlement
continuation. The latter consumes the Boolean verdict and must exit using
Agave status codes. The ELF has no instruction outside the linked blocks. -/
@[expose] def compileVaultElf (base : SbpfReg) (reservedWords numInputs : Nat)
    (ops : List (VOp UInt64)) (before after : List SbpfInsn) : Option ByteArray := do
  let body ← compileVaultLiveBody base reservedWords numInputs ops
  let code := before ++ body ++ after
  guard (!after.isEmpty && decide (code.length ≤ 1400000))
  return emitStrictSbpfV3Elf [] code

/-- The vault and standalone executable share exactly one checked plan.
The raw calling convention promotes three colors to registers, whereas a
settlement preserves all three for its caller. The only additional
restriction here is room for the caller's live frame words. -/
theorem compileVaultLiveBody_iff (base : SbpfReg) (keep n : Nat)
    (ops : List (VOp UInt64)) (code : List SbpfInsn) :
    let body := (allocateSlots 0 ops).body
    compileVaultLiveBody base keep n ops = some code ↔
      compileVProgLiveSlots n ops = some (predicateCode n body) ∧
      VaultLive.isBase base = true ∧ keep ≤ 512 ∧
      body.all (VaultLive.fits keep) = true ∧
      code = .mov32Imm .r0 1 :: body.map (VaultLive.relocate base keep) := by
  dsimp only
  cases hc : checkedLiveBody n ops with
  | none => simp [compileVaultLiveBody, compileVProgLiveSlots, hc]
  | some kernel =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := checkedLiveBody_valid hc
    simp [compileVaultLiveBody, compileVProgLiveSlots, hc, guard, Option.bind_eq_some_iff,
      Bool.and_eq_true, and_assoc]
    intro _ _ _
    exact eq_comm

theorem compileVaultLiveBody_checked {base : SbpfReg} {keep n : Nat}
    {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (h : compileVaultLiveBody base keep n ops = some code) :
    let a := allocateSlots 0 ops
    VaultLive.isBase base = true ∧ keep ≤ 512 ∧
    checkVProgWellScoped n ops = true ∧ a.checked = true ∧ a.before = [] ∧
    a.body.all (VaultLive.fits keep) = true ∧
    code = .mov32Imm .r0 1 :: a.body.map (VaultLive.relocate base keep) := by
  obtain ⟨raw, hb, hkeep, fits, exactCode⟩ := (compileVaultLiveBody_iff base keep n ops code).mp h
  obtain ⟨scope, checks, empty, _⟩ := compileVProgLiveSlots_checked raw
  exact ⟨hb,hkeep,scope,checks,empty,fits,exactCode⟩

theorem compileVaultElf_image {base : SbpfReg} {keep n : Nat}
    {ops : List (VOp UInt64)} {before after : List SbpfInsn} {elf : ByteArray}
    (h : compileVaultElf base keep n ops before after = some elf) :
    ∃ body, compileVaultLiveBody base keep n ops = some body ∧
      (before ++ body ++ after).length ≤ 1400000 ∧
      (loadStrictSbpfV3 elf).map StrictSbpfImage.words =
        some ((before ++ body ++ after).map encodeInsnWord) := by
  cases hc : compileVaultLiveBody base keep n ops with
  | none => simp [compileVaultElf, hc] at h
  | some body =>
    simp [compileVaultElf, hc, guard, Option.bind_eq_some_iff, Bool.and_eq_true] at h
    obtain ⟨⟨hne, len⟩, rfl⟩ := h
    rw [← List.append_assoc]
    refine ⟨body, rfl, ?_, loadStrictSbpfV3_words [] _ rfl (by decide) ?_ ?_⟩
    · simpa only [List.length_append, Nat.add_assoc] using len
    · simp [hne]
    · simp only [List.length_append]; omega

/-- The rejected cases guard register aliasing, frame aliasing and narrowing.
The last legal slot still fits a single input load. -/
theorem compileVaultElf_rejects_alias :
    compileVaultLiveBody .r2 0 1 [.loadInput 0] = none ∧
    compileVaultLiveBody .r7 512 1 [.loadInput 0] = none ∧
    compileVaultLiveBody .r7 8 8193 [.loadInput 8192] = none ∧
    compileVaultLiveBody .r7 8 1 [.addWires 0 0] = none ∧
    compileVaultLiveBody .r7 511 1 [.loadInput 0] =
      some [.mov32Imm .r0 1, .ldxdw .r1 .r7 0, .stxdw .r10 .r1 61440] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Aurora.Target.ChainPackage
end
