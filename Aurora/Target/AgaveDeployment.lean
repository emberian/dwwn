module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveEquations
public import Aurora.Target.AgaveFixture

/-! Specialize the shared compiler and authorization theorem to a signed
three-account regression. Its generated code uses the live-slot allocator. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

@[expose] def vaultProgram : List SbpfInsn :=
  vaultPrelude ++ (compileVaultLiveBody .r7 0 14 vaultVops).getD [] ++ vaultFinish

@[expose] def vaultElf : ByteArray :=
  (compileVaultElf .r7 0 14 vaultVops vaultPrelude vaultFinish).getD .empty

set_option maxRecDepth 8192 in
theorem vaultProgram_length : vaultProgram.length = 280 := by
  decide +kernel

theorem vaultElf_compiled :
    compileVaultElf .r7 0 14 vaultVops vaultPrelude vaultFinish = some vaultElf := by
  have h : (compileVaultElf .r7 0 14 vaultVops vaultPrelude vaultFinish).isSome = true := by
    decide +kernel
  unfold vaultElf
  cases c : compileVaultElf .r7 0 14 vaultVops vaultPrelude vaultFinish with
  | none => rw [c] at h; contradiction
  | some _ => rfl

/-- A nonempty encoded entry and its mounted continuation for signed bytes. -/
theorem vaultProgram_returns :
    EncodedAt (vaultProgram.map encodeInsnWord).toArray 0 vaultProgram ∧
    Returns vaultProgram agaveEntryRegs agaveFixture (zeroBytes 4096)
      (vaultPlan agaveFixture (vaultProofOk vaultVops agaveFixture)) := by
  constructor
  · intro j i h
    rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h]
    rfl
  · obtain ⟨body, h, _, _⟩ := compileVaultElf_image vaultElf_compiled
    rw [vaultProgram, h, Option.getD_some]
    exact returns_vault _ h (agaveBuffer_full _ agaveFixture_full)

theorem vaultElf_exec (b : ByteArray) (hb : AgaveBuffer b) :
    runAgaveElf vaultElf b 280 = some (vaultPlan b (vaultProofOk vaultVops b)) :=
  vault_step_exec vaultVops b _ 280 vaultElf_compiled hb (Nat.le_of_eq vaultProgram_length)

/-- No verdict, memory effect or status is supplied by the caller. Both the
six algebraic checks and the account checks use the actual parameter buffer. -/
theorem vaultElf_rotates_iff (b : ByteArray) (hb : AgaveBuffer b) :
    runAgaveElf vaultElf b 280 = some (0, vaultCommit b) ↔
      vaultAuthorized b = true ∧
      let a := loadLE64 b 31216 8
      let p := loadLE64 b 31224 8
      let c := loadLE64 b 31232 8
      let d := loadLE64 b 31240 8
      c = a*p ∧ d = 3*a + 5*p ∧
      loadLE64 b 31168 8 = loadLE64 b 31136 8 + a ∧
      loadLE64 b 31176 8 = loadLE64 b 31144 8 + p ∧
      loadLE64 b 31184 8 = loadLE64 b 31152 8 + c ∧
      loadLE64 b 31192 8 = loadLE64 b 31160 8 + d := by
  rw [vaultElf_exec b hb, Option.some.injEq, ← vaultProofOk_iff]
  generalize vaultProofOk vaultVops b = ok
  obtain ⟨iffOk, written⟩ := vaultPlan_atomic b ok
  constructor
  · intro h
    exact iffOk.mp (congrArg Prod.fst h)
  · intro h
    rw [ite_eq_left ((Bool.and_eq_true _ _).mpr h)] at written
    exact Prod.ext (iffOk.mpr h) written

theorem agaveFixture_executes :
    AgaveBuffer agaveFixture ∧
    runAgaveElf vaultElf agaveFixture 280 = some (0, vaultCommit agaveFixture) := by
  have full := agaveBuffer_full _ agaveFixture_full
  refine ⟨full, ?_⟩
  rw [vaultElf_rotates_iff _ full, ← vaultProofOk_iff, agaveFixture_authorized,
    vaultProofOk, agaveFixture_words]
  decide

end Aurora.Target.ChainPackage
end
