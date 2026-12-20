module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BonsaiVaultElf
public import Aurora.Target.AgaveLiveSound

/-! The public-data check compares four recomputed commitment words and three
claim words to the corresponding signed fields. The proof follows the deployed
ELF through the relocated predicate and the branch that accepts or exits. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 VaultLive

namespace VaultAbi

private theorem eq_gate (x y : UInt64) :
    u64RingModel.add x (u64RingModel.neg y) = u64RingModel.zero ↔ x = y := by
  change x + -y = 0 ↔ _
  rw [← UInt64.sub_eq_add_neg, UInt64.sub_eq_iff_eq_add, UInt64.zero_add]

private theorem check_prefix (xs : List UInt64) (n : Nat) :
    let st := evalVProg u64RingModel xs ((List.range n).flatMap fun i =>
      [.loadInput i, .loadInput (7+i), .subWires (3*i) (3*i+1), .assertZero (3*i+2)])
    st.1.length = 3*n ∧
      (st.2 = true ↔ ∀ i, i < n →
        vTapeGet u64RingModel xs i = vTapeGet u64RingModel xs (7+i)) := by
  induction n with
  | zero => exact ⟨rfl, iff_of_true rfl (fun i hi => (Nat.not_lt_zero _ hi).elim)⟩
  | succ n ih =>
    rw [Nat.forall_lt_succ_right]
    simp only [evalVProg] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.foldl_append]
    generalize List.foldl _ _ _ = st at ih ⊢
    obtain ⟨tape, ok⟩ := st
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil,
      evalVOp, vTapeGet_append_single, List.length_append, List.length_singleton, ih.1,
      Nat.mul_succ, Nat.add_assoc, Bool.and_eq_true, decide_eq_true_eq, ih.2]
    simp [eq_gate]

theorem publicChecks_iff (s : ByteArray) (frame : s.size = 4096) :
    (evalVProg u64RingModel (readWordsFrom s 3840 14) publicChecks).2 = true ↔
      s.extract 3840 3896 = s.extract 3896 3952 := by
  rw [publicChecks, (check_prefix _ 7).2, ← words_iff_bytes s s 3840 3896 7
    (by rw [frame]; decide) (by rw [frame]; decide)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [get_readWordsFrom _ _ _ i (by omega), get_readWordsFrom _ _ _ (7+i) (by omega),
    show 3840 + 8*(7+i) = 3896 + 8*i by omega]

/-- The caller puts the stored or recomputed fields in bytes [3840,3896)
and the signed fields in [3896,3952). These lie above every allocator store.
The verdict is exactly the equality of the two 56-byte slices. -/
theorem publicChecks_transfer {body : Code} {r : Regs} {b s : ByteArray}
    (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840) :
    ∃ a t, Transfer b body r s a t ∧ t.size = 4096 ∧ Saved 32 s t ∧
      a 0 = (if s.extract 3840 3896 = s.extract 3896 3952 then 1 else 0) := by
  have args : Inputs 32 (r SbpfReg.r9.mounted) b s (readWordsFrom s 3840 14) := by
    rw [show SbpfReg.r9.mounted = 9 by rfl, base]
    exact inputs_stack 32 b s 3840 14 (by decide) (by decide)
  obtain ⟨a,t,run,size,saved,verdict⟩ := compileVaultLiveBody_sound
    (base := .r9) (ops := publicChecks) (r := r) (code := body)
    (by rw [length_readWordsFrom]; exact built) args frame hp
  simp only [publicChecks_iff s frame] at verdict
  exact ⟨a, t, run, size, saved, verdict⟩

/-- A failed public input check exits the actual staging prologue before
it can execute the proof or transfer the tokens. -/
private theorem staging_reject {r : Regs} {b s : ByteArray} (tail : Code) (bad : r 0 = 0) :
    Returns (stagedProof ++ tail) r b s (agaveStatusInvalidAccountData, b) := by
  apply returns_alu _ .w64 .mov 1 (.reg 0) (r 0) rfl rfl
  apply returns_alu _ .w64 .mov 0 (.imm 4) 4 rfl rfl
  apply returns_alu _ .w64 .mov 2 (.imm 32) 32 rfl rfl
  apply returns_alu _ .w64 .lsh 0 (.reg 2) agaveStatusInvalidAccountData rfl rfl
  apply returns_jeq_one
  rw [bad]
  exact returns_exit

theorem publicChecks_reject {body : Code} {r : Regs} {b s : ByteArray}
    (tail : Code) (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840)
    (bad : s.extract 3840 3896 ≠ s.extract 3896 3952) :
    Returns (body ++ (stagedProof ++ tail)) r b s (agaveStatusInvalidAccountData, b) := by
  obtain ⟨a,t,run,_,_,verdict⟩ := publicChecks_transfer (b := b) built frame hp base
  rw [ite_eq_right bad] at verdict
  exact run.run _ _ (staging_reject tail verdict)

/-- On equality the exact six-instruction decision prefix skips its EXIT,
retains all caller registers and exposes the same staged APRF suffix. -/
private theorem staging_pass {a : Regs} {b t : ByteArray} (ok : a 0 = 1) :
    ∃ z, Transfer b (stagedProof.take 6) a t z t := by
  let u := setRegFn (setRegFn (setRegFn (setRegFn a 1 (a 0)) 0 4) 2 32) 0 agaveStatusInvalidAccountData
  refine ⟨u, ⟨?_, ?_⟩⟩
  · intro j h
    have ne0 : j ≠ 0 := by intro e; subst j; contradiction
    have ne1 : j ≠ 1 := by intro e; subst j; contradiction
    have ne2 : j ≠ 2 := by intro e; subst j; contradiction
    simp only [u, setRegFn, decide_eq_true_eq, ne0, ne1, ne2, ↓reduceIte]
  · intro tail out k
    apply returns_alu _ .w64 .mov 1 (.reg 0) (a 0) rfl rfl
    apply returns_alu _ .w64 .mov 0 (.imm 4) 4 rfl rfl
    apply returns_alu _ .w64 .mov 2 (.imm 32) 32 rfl rfl
    apply returns_alu _ .w64 .lsh 0 (.reg 2) agaveStatusInvalidAccountData rfl rfl
    apply returns_jeq_one
    rw [ite_eq_left (show (u SbpfReg.r1.mounted == sx32 1) = true by
      change (a 0 == (1 : UInt64)) = true
      exact beq_iff_eq.mpr ok)]
    exact k

theorem publicChecks_pass {body : Code} {r : Regs} {b s : ByteArray}
    (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840)
    (ok : s.extract 3840 3896 = s.extract 3896 3952) :
    ∃ z t, Transfer b (body ++ stagedProof.take 6) r s z t ∧ t.size = 4096 ∧ Saved 32 s t := by
  obtain ⟨a,t,run,size,saved,h⟩ := publicChecks_transfer (b := b) built frame hp base
  rw [ite_eq_left ok] at h
  obtain ⟨z, branch⟩ := staging_pass (b := b) (t := t) h
  exact ⟨z,t,run.append branch,size,saved⟩

/-- The actual allocator produces a body for the seven checks. A matched
frame transfers to proof validation. Flipping the high bit of only the last
claim word returns the Agave error without changing the input image. -/
theorem publicChecks_witness :
    let r : Regs := fun j => if j = 9 then stackRegionStart + 3840
      else if j = 10 then stackRegionStart + 4096 else 0
    let s := zeroBytes 4096
    let bad := storeLE64 s 3944 (loadLE64 s 3888 8 + 0x8000000000000000) 8
    ∃ body, compileVaultLiveBody .r9 32 14 publicChecks = some body ∧
      (∃ z t, Transfer .empty (body ++ stagedProof.take 6) r s z t ∧
        t.size = 4096 ∧ Saved 32 s t) ∧
      EncodedAt ((body ++ stagedProof).map encodeInsnWord).toArray 0 (body ++ stagedProof) ∧
      Returns (body ++ stagedProof) r .empty bad (agaveStatusInvalidAccountData, .empty) := by
  intro r s bad
  have hs : s.size = 4096 := Array.size_replicate
  have hb : bad.size = 4096 := by unfold bad; rw [size_storeLE64, hs]
  have eq : s.extract 3840 3896 = s.extract 3896 3952 := by
    apply (ByteArray.extract_eq_extract_iff_getElem (as := s) (bs := s)
      (i := 3840) (j := 3896) (len := 56) (by rw [hs]; decide) (by rw [hs]; decide)).mpr
    intro i hi
    simp only [ByteArray.getElem_eq_getElem_data, s, zeroBytes, Array.getElem_replicate]
  have ne : bad.extract 3840 3896 ≠ bad.extract 3896 3952 := by
    intro same
    have last := (words_iff_bytes bad bad 3840 3896 7
      (by rw [hb]; decide) (by rw [hb]; decide)).mpr same 6 (by decide)
    change loadLE64 bad 3888 8 = loadLE64 bad 3944 8 at last
    unfold bad at last
    rw [loadLE64_storeLE64_other _ _ _ _ (by decide),
      loadLE64_storeLE64_same _ _ _ (by rw [hs]; decide)] at last
    have err : (0 : UInt64) = 0x8000000000000000 :=
      (UInt64.add_right_inj (loadLE64 s 3888 8)).mp ((UInt64.add_zero _).trans last)
    exact (by decide : (0 : UInt64) ≠ 0x8000000000000000) err
  have h : (compileVaultLiveBody .r9 32 14 publicChecks).isSome = true := by decide +kernel
  obtain ⟨body, built⟩ := Option.isSome_iff_exists.mp h
  refine ⟨body, built, publicChecks_pass (r := r) built hs rfl rfl eq, ?_, ?_⟩
  · intro j i hj
    rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, hj]
    rfl
  · simpa only [List.append_nil] using
      publicChecks_reject (r := r) (b := .empty) [] built hb rfl rfl ne

/-- For every linked verifier, a difference in any of the seven words
returns InvalidAccountData in the deployed image. The initial state is the
entry to the arithmetic block, immediately after the public-input gather. -/
theorem link_publicChecks_reject {verifier : Code} {elf b s : ByteArray} {r : Regs}
    (built : link verifier = some elf)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840)
    (bad : s.extract 3840 3896 ≠ s.extract 3896 3952) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      ∀ cu, img.words.length - before.length ≤ cu →
        runVault cu (vaultState img.words.toArray before.length cu r b s) =
          some (agaveStatusInvalidAccountData,b) := by
  have args : Inputs 32 (r SbpfReg.r9.mounted) b s (readWordsFrom s 3840 14) := by
    rw [show SbpfReg.r9.mounted = 9 by rfl, base]
    exact inputs_stack 32 b s 3840 14 (by decide) (by decide)
  refine compileVaultElf_exec (base := .r9) (ops := publicChecks) (r := r)
    (before := before) (after := stagedProof ++ verifier ++ afterProof)
    (by rw [length_readWordsFrom]; exact built) args frame hp ?_
  intro a t _ _ _ verdict
  simp only [publicChecks_iff s frame, bad, ↓reduceIte] at verdict
  rw [List.append_assoc]
  exact staging_reject _ verdict

end VaultAbi

open VaultAbi

/-- A mismatched public tape always halts at the staging EXIT. The loaded
image is the full CLI artifact and the PC is the first public comparison,
following the caller's input gather. No transfer or account write follows. -/
theorem compiledBonsaiVault_publicChecks_reject {elf b s : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840)
    (bad : s.extract 3840 3896 ≠ s.extract 3896 3952) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      ∀ cu, img.words.length - before.length ≤ cu →
        runVault cu (vaultState img.words.toArray before.length cu r b s) =
          some (agaveStatusInvalidAccountData,b) := by
  obtain ⟨img, body, loaded, _, _, admissible, checked, image⟩ := compiledBonsaiVault_image elf built
  have bound := of_decide_eq_true (p := 0 < img.words.length ∧ 8*img.words.length < 2^32)
    (Bool.and_eq_true_iff.mp admissible).1
  rw [List.append_assoc stagedProof, List.append_assoc before body] at image
  exact ⟨img, loaded, Returns.in_image img image bound.2
    (publicChecks_reject _ checked frame hp base bad)⟩

/-- A matched public tape reaches the remainder of the staged APRF check.
In particular, the original account addresses and the input bytes survive.
The transfer rule accepts an arbitrary proof continuation. -/
theorem compiledBonsaiVault_publicChecks_pass {elf b s : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (base : r 9 = stackRegionStart + 3840)
    (ok : s.extract 3840 3896 = s.extract 3896 3952) :
    ∃ img body z t, loadStrictSbpfV3 elf = some img ∧
      img.words = (before ++ body ++ (stagedProof ++ settlementVerifier ++ afterProof)).map encodeInsnWord ∧
      Transfer b (body ++ stagedProof.take 6) r s z t ∧ t.size = 4096 ∧ Saved 32 s t := by
  obtain ⟨img, body, loaded, _, _, _, checked, image⟩ := compiledBonsaiVault_image elf built
  obtain ⟨z, t, run, size, saved⟩ := publicChecks_pass (b := b) checked frame hp base ok
  exact ⟨img, body, z, t, loaded, image, run, size, saved⟩

end Aurora.Target.ChainPackage
end
