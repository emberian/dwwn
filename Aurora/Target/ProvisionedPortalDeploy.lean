module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.ProvisionedPortal

/-! The creation proof begins at pc 0 in a fresh account. Initialization
charges exact cold SSTORE prices for the supplied root and administrator,
then deposits the exact runtime or fails atomically on an underfunded deposit. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section
namespace Aurora.Target.ChainPackage
open Aurora.Lift Aurora.Mounts.JauneEvmMount

@[expose] def applyPortalPin (w : CancunWorld) (key value : EvmWord) : CancunWorld :=
  { w with
    stack := []
    storage := storageSet w.storage key value
    warmSlots := warmSlotAdd w.warmSlots key }

private theorem decodePin (pre tail : List UInt8) (slot : UInt8) :
    let code := pre ++ (0x60 :: slot :: 0x55 :: tail)
    decodeCancunAt code pre.length = .push 1 (BitVec.ofNat 256 slot.toNat) ∧
    decodeCancunAt code (pre.length + 2) = .sstore := by
  change decodeCancunAt (_ ++ _) (pre.length + 0) = _ ∧ _
  simp only [decodeCancunAt_append]
  refine ⟨?_, rfl⟩
  exact congrArg (CancunOp.push 1 ∘ BitVec.ofNat 256)
    (show slot.toNat * 1 + 0 = slot.toNat by simp)

/-- Executing one cold initializer row writes exactly its value and consumes 22,106 gas. -/
theorem portalPin_exec (w : CancunWorld) (slot : UInt8) (value : EvmWord)
    (gas : Nat) (pre tail : List UInt8)
    (hcode : w.code = pre ++ (portalPin slot value ++ tail))
    (hstack : w.stack = []) (hstatic : w.isStatic = false)
    (hcold : w.warmSlots (BitVec.ofNat 256 slot.toNat) = false)
    (horig : w.origStorage (BitVec.ofNat 256 slot.toNat) = 0)
    (hcur : w.storage (BitVec.ofNat 256 slot.toNat) = 0)
    (hnz : value ≠ 0) (hg : 22106 ≤ gas) :
    runCancunFuel 3 ⟨w,gas,pre.length⟩ =
      .next ⟨applyPortalPin w (BitVec.ofNat 256 slot.toNat) value,gas-22106,pre.length+36⟩ := by
  let k := BitVec.ofNat 256 slot.toNat
  have hcode' : w.code = (pre ++ emitPush32 value) ++ (0x60 :: slot :: 0x55 :: tail) := by
    rw [hcode, portalPin, List.append_assoc, List.append_assoc]
    rfl
  have d0 : decodeCancunAt w.code pre.length = .push 32 value := by
    rw [hcode', decodeCancunAt_push32]
  have hd := decodePin (pre ++ emitPush32 value) tail slot
  dsimp only at hd
  rw [← hcode', List.length_append, emitPush32_length] at hd
  have hp : jauneCancunStep ⟨w,gas,pre.length⟩ =
      .next ⟨{w with stack := [value]}, gas-3, pre.length+33⟩ := by
    have h := jauneCancunStep_push ⟨w,gas,pre.length⟩ 32 value d0
      (show w.stack.length < maxStackDepth by rw [hstack]; decide)
      (show 3 ≤ gas by omega)
    rw [hstack] at h
    exact h
  have hk : jauneCancunStep ⟨{w with stack := [value]}, gas-3, pre.length+33⟩ =
      .next ⟨{w with stack := [k, value]}, gas-3-3, pre.length+33+2⟩ := by
    exact jauneCancunStep_push ⟨{w with stack := [value]}, gas-3, pre.length+33⟩
      1 k hd.1 (show 1 < maxStackDepth by decide) (show 3 ≤ gas-3 by omega)
  have fee : sstoreGas (w.warmSlots k) (w.origStorage k) (w.storage k) value = 22100 := by
    have hv : ((0 : EvmWord) != value) = true := bne_iff_ne.mpr (Ne.symm hnz)
    rw [hcold, horig, hcur, sstoreGas, hv]
    rfl
  have sentry : decide (gas-3-3 ≤ gasCallStipend) = false :=
    decide_eq_false (by unfold gasCallStipend; omega)
  rw [runCancunFuel, hp]
  simp only [runCancunFuel, hk]
  simp only [jauneCancunStep, hd.2, cancunApplyOp, hstatic, sentry,
    Bool.false_eq_true, ↓reduceIte, fee, decide_eq_true (show 22100 ≤ gas-3-3 by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd, applyPortalPin,hstatic]
  rfl

private theorem admin_nonzero (admin : BitVec 160) (ha : admin ≠ 0) :
    BitVec.ofNat 256 admin.toNat ≠ 0 := by
  intro h
  apply ha
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  have hlt : admin.toNat < 2^256 := Nat.lt_of_lt_of_le admin.isLt (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact ht

/-- Initialization reads no memory and leaves the stack empty. The fresh
account's remaining storage entries stay zero. -/
private theorem runPreamble (root : EvmWord) (admin creator : BitVec 160)
    (gas : Nat) (init tail : List UInt8) (hr : root ≠ 0) (ha : admin ≠ 0)
    (hcode : nonpayableGuard ++ portalStoragePreamble root admin ++ tail = init)
    (hg : 19 + 44212 ≤ gas) :
    ∃ w, runCancunFuel 11 (portalCreateFrame init creator gas) =
        .next ⟨w,gas-19-44212,81⟩ ∧
      w.code = init ∧ w.stack = [] ∧ w.mem.activeSize = 0 ∧
      w.storage = boundPortalStorage root admin := by
  let w := (portalCreateFrame init creator gas).world
  let r := portalPin 0 root
  let adminWord := BitVec.ofNat 256 admin.toNat
  let a := portalPin 1 adminWord
  let v := applyPortalPin w 0 root
  have first : w.code = nonpayableGuard ++ (r ++ (a ++ tail)) := by
    change init = _
    rw [← hcode, portalStoragePreamble, List.append_assoc, List.append_assoc]
  have second : v.code = (nonpayableGuard ++ r) ++ (a ++ tail) := by
    rw [List.append_assoc]
    exact first
  have guard := run_nonpayable_zero w _ gas first rfl rfl (by omega)
  have h0 := portalPin_exec w 0 root (gas-19) nonpayableGuard (a ++ tail) first
    rfl rfl rfl rfl rfl hr (by omega)
  rw [nonpayableGuard_length] at h0
  have h1 := portalPin_exec v 1 adminWord (gas-19-22106) (nonpayableGuard ++ r) tail second
    rfl rfl rfl rfl rfl (admin_nonzero _ ha) (by omega)
  rw [List.length_append, nonpayableGuard_length, show r.length = 36 by apply portalPin_length] at h1
  refine ⟨applyPortalPin v 1 adminWord, ?_, rfl, rfl, rfl, rfl⟩
  change runCancunFuel (5 + (3 + 3)) ⟨w,gas,0⟩ = _
  rw [runCancunFuel_add _ _ _ _ guard, runCancunFuel_add _ _ _ _ h0]
  rw [Nat.sub_sub (gas-19) 22106 22106] at h1
  exact h1

theorem provisionedPortal_frame (initialRoot : EvmWord) (admin : BitVec 160)
    (runtime : List UInt8) (creator : BitVec 160) (gas : Nat) {init : List UInt8}
    (hemit : emitBoundPortalInit initialRoot admin runtime = some init)
    (hg : 44212 + deployFrameGas runtime.length ≤ gas) :
    ∃ u, runCancunFuel 18 (portalCreateFrame init creator gas) = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.reverted = false ∧
      u.world.storage = boundPortalStorage initialRoot admin ∧
      u.gasRem = gas - (44212 + deployFrameGas runtime.length) := by
  obtain ⟨hr, ha, _, valid, hcode⟩ := (emitBoundPortalInit_iff _ _ _ _).mp hemit
  have size := ((validCancunRuntimeCode_iff _).mp valid).1
  unfold deployFrameGas at hg ⊢
  obtain ⟨w, run, hc, hs, hm, slots⟩ := runPreamble initialRoot admin creator gas
    init _ hr ha hcode (by omega)
  let pre := nonpayableGuard ++ portalStoragePreamble initialRoot admin
  have len : pre.length = 81 := by
    rw [List.length_append, nonpayableGuard_length, portalStoragePreamble_length]
  have step := deployWithPrefix_returns_exact_runtime pre runtime w (gas-19-44212)
    (by rw [hc,len]; exact hcode) size (by
      rw [len]
      unfold JauneEvm.eip170MaxBytes at size
      unfold eip3860MaxInitcodeBytes
      omega) hs hm (by omega)
  rw [len] at step
  obtain ⟨u, hu, bytes, ok, st, _, left⟩ := step
  refine ⟨u, (runCancunFuel_add 11 7 _ _ run).trans hu, bytes, ok, st.trans slots, ?_⟩
  omega

/-- The creator may be any address, including a factory unrelated to the
administrator. The theorem starts at pc zero and includes code deposit. -/
theorem provisionedPortal_deploys (initialRoot : EvmWord) (admin : BitVec 160)
    (runtime : List UInt8) (creator : BitVec 160) (gas : Nat) {init : List UInt8}
    (hemit : emitBoundPortalInit initialRoot admin runtime = some init)
    (hg : boundPortalGas runtime.length ≤ gas) :
    ∃ u, runCancunFuel 18 (portalCreateFrame init creator gas) = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.storage = boundPortalStorage initialRoot admin ∧
      settleCancunCreate (.halted u 0) =
        some (runtime, boundPortalStorage initialRoot admin, gas - boundPortalGas runtime.length) := by
  unfold boundPortalGas deployInitcodeGas at hg ⊢
  obtain ⟨u, run, bytes, ok, slots, left⟩ :=
    provisionedPortal_frame initialRoot admin runtime creator gas hemit (by omega)
  have valid := ((emitBoundPortalInit_iff _ _ _ _).mp hemit).2.2.2.1
  have fee : codeDepositGas runtime.length ≤ u.gasRem := by omega
  refine ⟨u,run,bytes,slots,?_⟩
  simp only [settleCancunCreate, bytes, ok, slots, valid, decide_eq_true fee,
    Bool.not_false, Bool.true_and, ↓reduceIte]
  rw [left, Nat.sub_sub, Nat.add_assoc]

end Aurora.Target.ChainPackage
end
