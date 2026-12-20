module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAuthorization
public import Aurora.Target.AgaveCommit
public import Aurora.Target.AgavePredicate

/-! Three-account settlement on Agave's contiguous v1 input buffer. A checked predicate may
use the first stack frame, read the instruction payload, and return a verdict.
Only the commit block is allowed to write through the input pointer. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Core.Syntax Aurora.Target.Receiver

/-- Preserve r0's verdict before loading the invalid-proof status. Only the
literal verdict 1 skips that exit and reaches the six stores. -/
@[expose] def vaultFinish : List SbpfInsn :=
  [.mov64Reg .r1 .r0, .mov32Imm .r0 1, .jeqImm .r1 1 1, .exit] ++ vaultCommitCode

@[expose] def vaultPrelude : List SbpfInsn :=
  .mov64Reg .r6 .r1 :: (vaultGuards ++ (preparePredicate ++ vaultPointer))

@[expose] def agaveEntryRegs : Regs := fun r =>
  if r = 1 then inputRegionStart else if r = 10 then stackRegionStart + 4096 else 0

/-- Actual fetch starts at the loader's entry PC. The executable package
has no read-only segment. -/
@[expose] def runAgaveElf (elf b : ByteArray) (cu : Nat) : Option (UInt64 × ByteArray) := do
  let img ← loadStrictSbpfV3 elf
  guard (img.rodataBytes.size == 0)
  runVault cu (vaultState img.words.toArray img.entryPc cu agaveEntryRegs b (zeroBytes 4096))

/-- A pure refusal or exact writeback plan. The status distinguishes malformed
metadata, missing signatures and a failed verifier. -/
@[expose] def vaultPlan (b : ByteArray) (accepted : Bool) : UInt64 × ByteArray :=
  if !vaultHeaders.all (VaultCheck.test b) then (agaveStatusInvalidAccountData, b)
  else if !vaultSignature.all (VaultCheck.test b) then (agaveStatusMissingSignature, b)
  else if !vaultBindings.all (VaultCheck.test b) then (agaveStatusInvalidAccountData, b)
  else if accepted then (agaveStatusSuccess, vaultCommit b)
  else (agaveStatusInvalidProof, b)

private theorem returns_finish (r : Regs) (b stack : ByteArray)
    (h6 : r 6 = inputRegionStart) (hb : 31280 ≤ b.size) :
    Returns vaultFinish r b stack (if r 0 == 1 then (0, vaultCommit b) else (1,b)) := by
  refine returns_step (r' := setRegFn r 1 (r 0)) (b' := b) (stack' := stack) ?_ ?_
  · intro t pc cu
    rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
      Nat.zero_le, decide_true, ↓reduceIte, UInt64.ofNat_add]
    rfl
  · apply returns_mov32
    apply returns_jeq_one
    change Returns (if r 0 == 1 then vaultCommitCode else .exit :: vaultCommitCode) _ _ _ _
    split
    · apply returns_commit _ hb
      exact h6
    · exact returns_exit

private theorem returns_guards (r : Regs) (b stack : ByteArray) (tail : List SbpfInsn)
    (ok : Bool) (h6 : r 6 = inputRegionStart) (hb : AgaveBuffer b)
    (k : 31280 ≤ b.size → Returns tail (startPredicate r) b stack
      (if ok then (0, vaultCommit b) else (1,b))) :
    Returns (vaultGuards ++ (preparePredicate ++ tail)) r b stack (vaultPlan b ok) := by
  have hs : ∀ g ∈ vaultSignature, g.need ≤ 31280 := by decide
  have hk : ∀ g ∈ vaultBindings, g.need ≤ 31280 := by decide
  rw [vaultGuards, List.append_assoc, List.append_assoc]
  refine returns_group 4 vaultHeaders h6 (by decide) hb.1 ?_ ?_
  · intro r₁ h₁ e₁ a
    have full := hb.2 a
    refine returns_group 8 vaultSignature h₁ (by decide)
      (checksReadable_full _ _ (fun g hg => Nat.le_trans (hs g hg) full)) ?_ ?_
    · intro r₂ h₂ e₂ c
      refine returns_group 4 vaultBindings h₂ (by decide)
        (checksReadable_full _ _ (fun g hg => Nat.le_trans (hk g hg) full)) ?_ ?_
      · intro r₃ _ e₃ d
        apply returns_prepare
        rw [e₃, e₂, e₁]
        simp only [vaultPlan, a, c, d, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact k full
      · intro d
        simp only [vaultPlan, a, c, Bool.eq_false_iff.mpr d, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rfl
    · intro c
      simp only [vaultPlan, a, Bool.eq_false_iff.mpr c, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  · intro a
    simp only [vaultPlan, Bool.eq_false_iff.mpr a, Bool.not_false, ↓reduceIte]
    rfl

theorem returns_vault {ops : List (VOp UInt64)} {body : List SbpfInsn} (b : ByteArray)
    (built : compileVaultLiveBody .r7 0 14 ops = some body) (hb : AgaveBuffer b) :
    Returns (vaultPrelude ++ body ++ vaultFinish) agaveEntryRegs b (zeroBytes 4096)
      (vaultPlan b (vaultProofOk ops b)) := by
  simp only [vaultPrelude, List.cons_append, List.append_assoc]
  apply returns_moveBase
  refine returns_guards _ _ _ _ _ rfl hb ?_
  intro full
  refine returns_predicate built full Array.size_replicate rfl rfl ?_
  intro r stack h6 hv
  have h := returns_finish r b stack h6 full
  rw [hv] at h
  cases hv : vaultProofOk ops b <;> rw [hv] at h <;> exact h

/-- For any supported arithmetic program, the emitted ELF executes the
authorization checks, the live-slot kernel and the guarded commit. The
meter bound is derived from the compiled image, including its prologue. -/
theorem vault_step_exec (ops : List (VOp UInt64)) (b elf : ByteArray) (cu : Nat)
    (built : compileVaultElf .r7 0 14 ops vaultPrelude vaultFinish = some elf)
    (hb : AgaveBuffer b)
    (budget : (vaultPrelude ++ (compileVaultLiveBody .r7 0 14 ops).getD [] ++
      vaultFinish).length ≤ cu) :
    runAgaveElf elf b cu = some (vaultPlan b (vaultProofOk ops b)) := by
  obtain ⟨body, ok, size, _⟩ := compileVaultElf_image built
  rw [ok, Option.getD_some] at budget
  let code := vaultPrelude ++ body ++ vaultFinish
  have ne : code ≠ [] := by simp [code, vaultPrelude]
  have fit : 8 * code.length < 2^32 := by unfold code; omega
  have emit : elf = emitStrictSbpfV3Elf [] code := by
    simp only [compileVaultElf, ok, Option.bind_eq_bind, Option.bind_some] at built
    simp [guard, Option.bind_eq_some_iff] at built
    unfold code
    rw [List.append_assoc]
    exact built.2.symm
  have hw := loadStrictSbpfV3_words [] code rfl (by decide) ne fit
  have he := loadStrictSbpfV3_emit [] code rfl (by decide) ne fit
  rw [he, Option.map_some] at hw
  have words := Option.some.inj hw
  unfold runAgaveElf
  rw [emit, he]
  change runVault cu (vaultState _ 0 cu agaveEntryRegs b (zeroBytes 4096)) = _
  rw [words]
  apply returns_vault b ok hb _ 0 cu (by omega) budget
  intro j i h
  simp only [code, Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h, Option.map_some]

theorem vaultPlan_atomic (b : ByteArray) (proofOk : Bool) :
    ((vaultPlan b proofOk).1 = 0 ↔ vaultAuthorized b = true ∧ proofOk = true) ∧
    (vaultPlan b proofOk).2 = (if vaultAuthorized b && proofOk then vaultCommit b else b) := by
  unfold vaultPlan vaultAuthorized
  cases vaultHeaders.all (VaultCheck.test b) <;> cases vaultSignature.all (VaultCheck.test b) <;>
    cases vaultBindings.all (VaultCheck.test b) <;> cases proofOk <;>
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, and_self, and_false, false_and,
      agaveStatusInvalidAccountData, agaveStatusMissingSignature, agaveStatusInvalidProof,
      agaveStatusSuccess] <;> first | exact ⟨by decide, rfl⟩ | decide

/-- Full ELF-to-VM statement, including counter monotonicity over naturals,
exact 32-byte roots and preservation of every byte outside the 48-byte update.
The metered machine must actually halt in both directions. -/
theorem vault_step_sound_and_atomic (ops : List (VOp UInt64)) (b elf : ByteArray) (cu : Nat)
    (built : compileVaultElf .r7 0 14 ops vaultPrelude vaultFinish = some elf)
    (hb : AgaveBuffer b)
    (budget : (vaultPrelude ++ (compileVaultLiveBody .r7 0 14 ops).getD [] ++
      vaultFinish).length ≤ cu) :
    ∃ status after,
      runAgaveElf elf b cu = some (status, after) ∧
      (status = agaveStatusSuccess ↔ vaultAuthorized b = true ∧ vaultProofOk ops b = true) ∧
      (status = 0 →
        b.extract 96 128 = b.extract 31136 31168 ∧
        after.extract 96 128 = b.extract 31168 31200 ∧
        (loadLE64 after 128 8).toNat = (loadLE64 b 128 8).toNat + 1 ∧
        (loadLE64 after 136 8).toNat = (loadLE64 b 136 8).toNat + 1 ∧
        after.size = b.size ∧ ∀ i, i < 96 ∨ 144 ≤ i → after.get! i = b.get! i) ∧
      (status ≠ 0 → after = b) := by
  rw [vault_step_exec ops b elf cu built hb budget]
  generalize vaultProofOk ops b = ok
  obtain ⟨iffOk, written⟩ := vaultPlan_atomic b ok
  generalize vaultPlan b ok = pair at *
  obtain ⟨status,after⟩ := pair
  change (status = 0 ↔ _) at iffOk
  change after = _ at written
  refine ⟨status, after, rfl, iffOk, ?_, ?_⟩
  · intro h
    obtain ⟨ha, hp⟩ := iffOk.mp h
    have full : 31280 ≤ b.size := by
      have hh := ha
      simp only [vaultAuthorized, Bool.and_eq_true] at hh
      exact hb.2 hh.1.1
    obtain ⟨_, _, _, old, epoch, cursor⟩ := vaultAuthorized_bindings b full ha
    rw [written, ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨ha,hp⟩)]
    obtain ⟨root, e, c⟩ := vaultCommit_fields b full
    rw [e,c]
    exact ⟨old, root, epoch, cursor, size_vaultCommit b, vaultCommit_other b⟩
  · intro h
    rw [written, ite_eq_right (fun ok => h (iffOk.mpr ((Bool.and_eq_true _ _).mp ok)))]

end Aurora.Target.ChainPackage
end
