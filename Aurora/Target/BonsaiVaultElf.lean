module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveSettlement
public import Aurora.Target.AgaveFrame
public import Aurora.Target.AgaveAprof
public import Aurora.Target.AgaveWhir384
public import Aurora.Target.SbpfV3Verify

/-! Strict executable with the complete APRF verifier linked before the CPI.
The CLI loads and checks the resulting words, including all relative jumps
and the Solana static syscall registry. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

/-- Bind a Scaled384 opening to the public statement already checked by
APRF. The proposed portfolio digest must be Keccak256 of the exact pinned
WHIR root, evaluation point and claim. The proof follows these 120 bytes. -/
@[expose] def vaultOpening384 : List SbpfInsn :=
  [.mov32Imm .r0 1] ++
  ((List.range 15).flatMap fun i => VaultAbi.eqImm .r8 (3464 + i*8) 0) ++
  SbpfHash.hashRange .keccak256 .r8 2560 120 352 128 ++
  [.jeqImm .r0 0 1, .exit, .mov32Imm .r0 1] ++
  VaultAbi.sameWords .r10 (65536-128) .r7 64 4 ++
  verifyAgaveWhir384 .r8 2560 .r8 2680

/-- The original APRF is mandatory in both layouts. The account size, set at
creation and never changed by this program, selects the extended verifier.
A transaction cannot downgrade by submitting a shorter proof. -/
@[expose] def settlementVerifier : List SbpfInsn :=
  verifyAgaveAprof ++
  [VaultAbi.account .r8 0, .add64Imm .r8 88] ++ VaultAbi.skipExtended vaultOpening384

theorem extendedVaultBounds :
    2560 + 8 * Whir384.publicWords + 8 * Whir384.proofWords + 15*8 = VaultAbi.extendedSize ∧
    VaultAbi.payload + agaveAprofBytes + 4 + 29*8 = VaultAbi.stateSize := by decide

open Aurora.Mounts.SvmMount

namespace AprofFrame

/-- The cursor saved eight account pointers in the top 64 bytes of the
first frame. Every store and every hash result must stay below this table. -/
@[expose] def belowPointers (addr : UInt64) (bytes : Nat) : Prop :=
  stackRegionStart.toNat ≤ addr.toNat ∧ addr.toNat + bytes ≤ fp.toNat - 64

instance (addr : UInt64) (bytes : Nat) : Decidable (belowPointers addr bytes) := by
  unfold belowPointers
  infer_instance

/-- Check the exact position and displacement of the digest pointer setup.
The account checker additionally rejects jumps into the second or third instruction. -/
@[expose] def stackDest (p : SvmProgram) (lo pc : Nat) : SvmInstr → Bool
  | .store sz d off _ => decide (d = 10 ∧ belowPointers (fp + sx16 off) sz.bytes)
  | .call .. =>
    match p.instrAt (pc-2), p.instrAt (pc-1) with
    | some (.alu .w64 .mov d (.reg r)), some (.alu .w64 .add d' (.imm v)) =>
      decide (lo+2 ≤ pc ∧ d = 3 ∧ r = 10 ∧ d' = 3 ∧ belowPointers (fp + sx32 v) 32)
    | _, _ => false
  | _ => true

@[expose] def protect (p : SvmProgram) (lo hi : Nat) : Bool :=
  (List.range' lo (hi-lo)).all fun pc =>
    match p.instrAt pc with
    | none => false
    | some i => stackDest p lo pc i

@[expose] def safeWrite (p : SvmProgram) (lo pc : Nat) (i : SvmInstr) : Prop :=
    match i with
    | .store sz d off _ => d = 10 ∧ belowPointers (fp + sx16 off) sz.bytes
    | .call .. => lo+2 ≤ pc ∧ ∃ v,
        p.instrAt (pc-2) = some (.alu .w64 .mov 3 (.reg 10)) ∧
        p.instrAt (pc-1) = some (.alu .w64 .add 3 (.imm v)) ∧
        belowPointers (fp + sx32 v) 32
    | _ => True

theorem protection (p : SvmProgram) (lo hi pc : Nat) (i : SvmInstr)
    (ok : protect p lo hi = true) (lower : lo ≤ pc) (upper : pc < hi)
    (fetch : p.instrAt pc = some i) : safeWrite p lo pc i := by
  have h := List.all_eq_true.mp ok pc (List.mem_range'.mpr ⟨pc-lo, by omega, by omega⟩)
  rw [fetch] at h
  change stackDest p lo pc i = true at h
  unfold safeWrite
  cases i with
  | store sz d off src =>
    rw [stackDest, decide_eq_true_eq] at h
    exact h
  | call src imm =>
    rw [stackDest] at h
    split at h
    · rw [decide_eq_true_eq] at h
      obtain ⟨bound, rfl, rfl, rfl, bytes⟩ := h
      exact ⟨bound, _, by assumption, by assumption, bytes⟩
    · contradiction
  | _ => trivial

theorem pointerBoundary :
    belowPointers (fp - 96) 32 ∧ ¬ belowPointers (fp - 95) 32 ∧
    belowPointers (fp - 72) 8 ∧ ¬ belowPointers (fp - 71) 8 := by decide

end AprofFrame

/-- The last verifier word falls through to the token-transfer continuation.
Measure from the end to account for variable live-slot register allocation. -/
@[expose] def verifierEnd (n : Nat) := n - VaultAbi.afterProof.length
@[expose] def verifierBegin (n : Nat) := verifierEnd n - settlementVerifier.length

@[expose] def verifierIsolated (words : List UInt64) :=
  let p : SvmProgram := {text := words.toArray}
  AprofFrame.check p (verifierBegin words.length) (verifierEnd words.length) &&
    AprofFrame.protect p (verifierBegin words.length) (verifierEnd words.length)

theorem verifierIsolated_iff (words : List UInt64) :
    verifierIsolated words = true ↔
      AprofFrame.check {text := words.toArray} (verifierBegin words.length) (verifierEnd words.length) = true ∧
      AprofFrame.protect {text := words.toArray} (verifierBegin words.length) (verifierEnd words.length) = true := by
  rw [verifierIsolated, Bool.and_eq_true]

theorem verifier_range (body : List SbpfInsn) :
    let n := (VaultAbi.before ++ body ++
      (VaultAbi.stagedProof ++ settlementVerifier ++ VaultAbi.afterProof)).length
    verifierBegin n = VaultAbi.before.length + body.length + VaultAbi.stagedProof.length ∧
    verifierEnd n = verifierBegin n + settlementVerifier.length := by
  intro n
  simp only [verifierBegin, verifierEnd, n, List.length_append]
  omega

@[expose] def compileBonsaiVault : Option ByteArray := do
  guard (decide (vaultOpening384.length < 32768))
  let elf ← VaultAbi.link settlementVerifier
  let img ← loadStrictSbpfV3 elf
  guard (img.entryPc == 0 && img.rodataBytes.size == 0 &&
    checkSbpfV3Text vaultSyscalls img.words && verifierIsolated img.words)
  return elf

theorem compiledBonsaiVault_image (elf : ByteArray) (h : compileBonsaiVault = some elf) :
    ∃ img body, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      checkSbpfV3Text vaultSyscalls img.words = true ∧
      compileVaultLiveBody .r9 32 14 VaultAbi.publicChecks = some body ∧
      img.words = (VaultAbi.before ++ body ++
        (VaultAbi.stagedProof ++ settlementVerifier ++ VaultAbi.afterProof)).map encodeInsnWord := by
  simp [compileBonsaiVault, Option.bind_eq_some_iff, guard, Bool.and_eq_true] at h
  obtain ⟨_, e, he, img, hi, ⟨h0,hro,hv,_⟩, rfl⟩ := h
  obtain ⟨body,hb,_,hw⟩ := VaultAbi.link_loaded _ _ he
  rw [hi, Option.map_some] at hw
  exact ⟨img,body,hi,h0,by rw [hro]; rfl,hv,hb,Option.some.inj hw⟩

theorem compiledBonsaiVault_isolated {elf : ByteArray} {img : StrictSbpfImage}
    (built : compileBonsaiVault = some elf) (loaded : loadStrictSbpfV3 elf = some img) :
    verifierIsolated img.words = true := by
  simp [compileBonsaiVault, Option.bind_eq_some_iff, guard, Bool.and_eq_true] at built
  obtain ⟨_, e, _, image, read, ⟨_,_,_,ok⟩, rfl⟩ := built
  rw [loaded, Option.some.injEq] at read
  subst image
  exact ok

/-- From entry into the loaded verifier through either refusal or the
transfer boundary, every observed prefix leaves all accounts untouched.
This covers both vault geometries and either account-mapping mode. -/
theorem compiledBonsaiVault_accounts_unchanged {elf : ByteArray} {img : StrictSbpfImage}
    {s t : SvmV3State} (fuel : Nat)
    (built : compileBonsaiVault = some elf) (loaded : loadStrictSbpfV3 elf = some img)
    (text : s.prog.text = img.words.toArray) (ver : s.prog.version = .v3)
    (start : s.pc.toNat = verifierBegin img.words.length)
    (frame : s.regs 10 = AprofFrame.fp) (outer : s.frames = [])
    (exec : AprofFrame.run (verifierEnd img.words.length) fuel s = some t) :
    t.mem.inputs = s.mem.inputs := by
  refine AprofFrame.accounts_unchanged fuel ?_ start frame outer exec
  have check := compiledBonsaiVault_isolated built loaded
  exact AprofFrame.check_congr _ _ _ _ text ver ((verifierIsolated_iff img.words).mp check).1

/-- All decoded writes in the actual proof interval avoid the saved
account pointers. The immediate operands in a syscall's two-instruction
destination calculation are recovered from the reloaded program. -/
theorem compiledBonsaiVault_destinations {elf : ByteArray} {img : StrictSbpfImage}
    (built : compileBonsaiVault = some elf) (loaded : loadStrictSbpfV3 elf = some img)
    (pc : Nat) (i : SvmInstr) (lo : verifierBegin img.words.length ≤ pc)
    (hi : pc < verifierEnd img.words.length)
    (fetch : ({text := img.words.toArray} : SvmProgram).instrAt pc = some i) :
    AprofFrame.safeWrite {text := img.words.toArray} (verifierBegin img.words.length) pc i := by
  have check := compiledBonsaiVault_isolated built loaded
  exact AprofFrame.protection _ _ _ _ _ ((verifierIsolated_iff img.words).mp check).2 lo hi fetch

open Aurora.Lift

/-- Factor any actual returned VM invocation at its first arrival at the
continuation. The step count is bounded by the invocation's own fuel. -/
theorem AprofFrame.split_return {s : SvmV3State} {out : UInt64 × ByteArray}
    (hi fuel : Nat) (done : runVault fuel s = some out) :
    (∃ t, AprofFrame.run hi fuel s = some t ∧ out = (t.regs 0, t.mem.bytes (.input 0))) ∨
    ∃ k < fuel, ∃ u, runMachineSteps svmV3Machine k s = some u ∧
      AprofFrame.run hi k s = some u ∧ u.pc.toNat = hi ∧
      runVault (fuel-k) u = some out := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    by_cases atEnd : s.pc.toNat = hi
    · exact .inr ⟨0, Nat.zero_lt_succ n, s, rfl, rfl, atEnd, done⟩
    rw [runVault] at done
    cases he : svmV3Machine.step s <;> rw [he] at done
    case next q =>
      have h : svmV3RefStep s = .next q := he
      rcases ih done with ⟨t, run, outEq⟩ | ⟨k,lt,u,steps,run,pc,last⟩
      · refine .inl ⟨t, ?_, outEq⟩
        simp only [AprofFrame.run, atEnd, ↓reduceIte, h, periodically_eq, run]
      · refine .inr ⟨k+1, Nat.succ_lt_succ lt, u, ?_, ?_, pc, ?_⟩
        · rw [runMachineSteps, he]
          exact steps
        · simp only [AprofFrame.run, atEnd, ↓reduceIte, h, periodically_eq, run]
        · rw [Nat.succ_sub_succ_eq_sub]
          exact last
    case halted q st =>
      have h : svmV3RefStep s = .halted q st := he
      left
      refine ⟨q, ?_, ?_⟩
      · simp only [AprofFrame.run, atEnd, ↓reduceIte, h]
      · dsimp only at done
        split at done
        · exact (Option.some.inj done).symm
        · contradiction
    all_goals contradiction

/-- A changed outer result is possible only after the VM reached the
CPI continuation with every input region still intact. This covers every
returning execution, even when the remaining continuation costs less
than the proof splice. -/
theorem compiledBonsaiVault_effect_boundary {elf : ByteArray} {img : StrictSbpfImage}
    {s : SvmV3State} {out : UInt64 × ByteArray} (fuel : Nat)
    (built : compileBonsaiVault = some elf) (loaded : loadStrictSbpfV3 elf = some img)
    (text : s.prog.text = img.words.toArray) (ver : s.prog.version = .v3)
    (start : s.pc.toNat = verifierBegin img.words.length)
    (frame : s.regs 10 = AprofFrame.fp) (outer : s.frames = [])
    (done : runVault fuel s = some out) :
    out.2 = s.mem.bytes (.input 0) ∨
    ∃ k < fuel, ∃ u, runMachineSteps svmV3Machine k s = some u ∧
      u.pc.toNat = verifierEnd img.words.length ∧ u.mem.inputs = s.mem.inputs ∧
      runVault (fuel-k) u = some out := by
  rcases AprofFrame.split_return (verifierEnd img.words.length) fuel done with
    ⟨t, he, rfl⟩ | ⟨k, lt, u, steps, he, pc, last⟩
  · have kept := compiledBonsaiVault_accounts_unchanged _ built loaded text ver start frame outer he
    left
    simp only [SvmMemory.bytes, kept]
  · exact .inr ⟨k, lt, u, steps, pc,
      compiledBonsaiVault_accounts_unchanged _ built loaded text ver start frame outer he, last⟩

end Aurora.Target.ChainPackage
end
