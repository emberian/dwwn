module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunDeploy

/-! Parameterized deployment for the stateful bound verifier. A factory may
deploy on behalf of an explicit administrator. Slot 0 holds the initial root,
slot 1 the administrator and all other slots (including epoch at 2) start at
zero. Every initializer byte follows the nonpayable guard. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Mounts.JauneEvmMount Aurora.Target.JauneEvm

/-- PUSH32 value, PUSH1 slot, SSTORE. -/
@[expose] def portalPin (slot : UInt8) (value : EvmWord) : List UInt8 :=
  emitPush32 value ++ [0x60,slot,0x55]

@[expose] def portalStoragePreamble (initialRoot : EvmWord) (admin : BitVec 160) : List UInt8 :=
  portalPin 0 initialRoot ++ portalPin 1 (BitVec.ofNat 256 admin.toNat)

theorem portalPin_length (slot : UInt8) (value : EvmWord) :
    (portalPin slot value).length = 36 := by
  rw [portalPin, List.length_append, emitPush32_length]
  rfl

theorem portalStoragePreamble_length (root : EvmWord) (admin : BitVec 160) :
    (portalStoragePreamble root admin).length = 72 := by
  rw [portalStoragePreamble, List.length_append, portalPin_length, portalPin_length]

@[expose] def boundPortalStorage (initialRoot : EvmWord) (admin : BitVec 160) :
    EvmWord → EvmWord :=
  storageSet (storageSet (fun _ => 0) 0 initialRoot) 1 (BitVec.ofNat 256 admin.toNat)

theorem boundPortalStorage_slots (root : EvmWord) (admin : BitVec 160) :
    boundPortalStorage root admin 0 = root ∧
    boundPortalStorage root admin 1 = BitVec.ofNat 256 admin.toNat ∧
    boundPortalStorage root admin 2 = 0 := ⟨rfl,rfl,rfl⟩

/-- Refuse unconfigured deployments and runtime code with no value check. -/
@[expose] def emitBoundPortalInit (initialRoot : EvmWord) (admin : BitVec 160)
    (runtime : List UInt8) : Option (List UInt8) :=
  if initialRoot ≠ 0 ∧ admin ≠ 0 ∧ runtime.take 9 = nonpayableGuard then
    emitCancunDeployWithPrefix (portalStoragePreamble initialRoot admin) runtime
  else none

theorem emitBoundPortalInit_iff (root : EvmWord) (admin : BitVec 160) (runtime init : List UInt8) :
    emitBoundPortalInit root admin runtime = some init ↔
      root ≠ 0 ∧ admin ≠ 0 ∧ runtime.take 9 = nonpayableGuard ∧
      validCancunRuntimeCode runtime = true ∧
      nonpayableGuard ++ portalStoragePreamble root admin ++
        (deployHeader 92 runtime.length ++ runtime) = init := by
  have bound (h : validCancunRuntimeCode runtime = true) :
      92 + runtime.length ≤ eip3860MaxInitcodeBytes := by
    have hv := ((validCancunRuntimeCode_iff _).mp h).1
    unfold eip170MaxBytes at hv
    unfold eip3860MaxInitcodeBytes
    omega
  rw [emitBoundPortalInit, emitCancunDeployWithPrefix_eq, portalStoragePreamble_length]
  split
  · rename_i h
    by_cases hv : validCancunRuntimeCode runtime = true
    · rw [ite_eq_left ⟨hv,bound hv⟩, Option.some.injEq]
      exact ⟨fun a => ⟨h.1,h.2.1,h.2.2,hv,a⟩, fun a => a.2.2.2.2⟩
    · simp [hv]
  · rename_i h
    exact iff_of_false (by simp) (fun a => h ⟨a.1,a.2.1,a.2.2.1⟩)

/-- 44,212 gas for two previously untouched slots, both set to nonzero
values. The constructor's guard and code deposit are included. -/
@[expose] def boundPortalGas (n : Nat) : Nat := 44212 + deployInitcodeGas n

@[expose] def portalCreateFrame (code : List UInt8) (creator : BitVec 160) (gas : Nat) :
    CancunState :=
  let s := startFrame code [] gas (fun _ => 0) (fun _ => 0)
  {s with world := {s.world with caller := creator}}

end Aurora.Target.ChainPackage
end
