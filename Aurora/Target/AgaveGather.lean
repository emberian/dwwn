module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgavePublicChecks
public import Aurora.Target.AgaveSettlement

/-! Gather caller data without host authentication. The mounted code moves
four computed commitment limbs and three recorded claim limbs into the
upper frame. The declared limbs must come from the actual instruction. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultAbi
open VaultLive

variable {b s t : ByteArray} {r : Regs}

/-- Execute a block of load/store pairs in the first frame. No other bytes
change. This works for a source in the same frame if all its words remain
readable and unchanged throughout the copy. -/
private theorem copy_block (src : SbpfReg) (d x n : Nat) (bytes : ByteArray) (start : Nat)
    (hs : s.size = 4096) (fp : r 10 = stackRegionStart + 4096)
    (high : 3 ≤ src.mounted.val) (fit : d + 8*n ≤ 4096)
    (read : ∀ u : ByteArray, u.size = 4096 →
      (∀ i, d + 8*n ≤ i → u.get! i = s.get! i) →
      ∀ j, j < n → ∃ loc,
        (vaultMem b u).translate {} (r src.mounted + sx16 (off (x + j*8))) 8 false = some loc ∧
        (vaultMem b u).load loc 8 = loadLE64 bytes (start + 8*j) 8) :
    ∃ a t, Transfer b (copyWords .r10 (61440+d) src x n) r s a t ∧ t.size = 4096 ∧
      (∀ i, i < d ∨ d + 8*n ≤ i → t.get! i = s.get! i) ∧
      ∀ i, i < n → loadLE64 t (d + 8*i) 8 = loadLE64 bytes (start + 8*i) 8 := by
  induction n with
  | zero =>
    refine ⟨r,s,?_,hs,fun _ _ => rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    exact Transfer.nil b r s
  | succ n ih =>
    obtain ⟨a,t,run,ht,unchanged,words⟩ := ih (by omega)
      (fun u hu prev i hi => read u hu (fun k hk => prev k (by omega)) i (by omega))
    obtain ⟨loc,hm,hv⟩ := read t ht (fun i hi => unchanged i (.inr (by omega))) n (by omega)
    rw [← run.same _ high] at hm
    have load := Transfer.loadReg (r := a) .r1 src _ _ (by decide) hm
    rw [hv] at load
    let v := loadLE64 bytes (start + 8*n) 8
    let addr := d + 8*n
    let a' := setRegFn a 1 v
    let delta := off (61440+d+n*8)
    have delta_eq : delta.toNat = 61440 + addr := by
      rw [show delta = UInt16.ofNat (61440+d+n*8) by rfl, UInt16.toNat_ofNat']
      unfold addr
      omega
    have r10 : a' 10 = stackRegionStart + 4096 := (run.same 10 (by decide)).trans fp
    have bound : addr + 8 ≤ 4096 := by unfold addr; omega
    have store : Transfer b [.stxdw .r10 .r1 delta] a' t a' (storeLE64 t addr v 8) := by
      refine Transfer.storeReg (r := a') (s := t) (b := b) delta addr ?_
      rw [r10, vault_stack_translate _ _ _ _ (by omega) (by omega) (Nat.le_of_eq ht.symm),
        delta_eq, Nat.add_sub_cancel_left]
    refine ⟨a', storeLE64 t addr v 8, ?_, by rw [size_storeLE64, ht], ?_, ?_⟩
    · rw [copyWords, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have step := load.append store
      exact run.append step
    · intro i hi
      rw [storeLE64, get_storeLE_other _ _ _ _ _ (by unfold addr; omega)]
      exact unchanged i (by omega)
    · intro i hi
      by_cases last : i = n
      · subst i
        exact loadLE64_storeLE64_same _ _ _ (by rw [ht]; exact bound)
      · rw [loadLE64_storeLE64_other _ _ _ _ (by unfold addr; omega)]
        exact words i (by omega)

/-- The first block obtains the computed old commitment from the four words
just below the account pointer table. -/
private theorem copy_commitment (b : ByteArray)
    (hs : s.size = 4096) (hp : r 10 = stackRegionStart + 4096) :
    ∃ a t, Transfer b (copyWords .r10 (65536-256) .r10 (65536-128) 4) r s a t ∧
      t.size = 4096 ∧ (∀ i, i < 3840 ∨ 3872 ≤ i → t.get! i = s.get! i) ∧
      t.extract 3840 3872 = s.extract 3968 4000 := by
  have read : ∀ u : ByteArray, u.size = 4096 →
      (∀ i, 3872 ≤ i → u.get! i = s.get! i) →
      ∀ j, j < 4 → ∃ loc,
        (vaultMem b u).translate {} (r 10 + sx16 (off (65408 + j*8))) 8 false = some loc ∧
        (vaultMem b u).load loc 8 = loadLE64 s (3968 + 8*j) 8 := by
    intro u hu saved j hj
    refine ⟨⟨.stack,3968 + 8*j⟩, ?_, ?_⟩
    · have d : (off (65408 + j*8)).toNat = 65408 + 8*j := by
        rw [off, UInt16.toNat_ofNat']; omega
      rw [hp, vault_stack_translate _ _ _ _ (by omega) (by omega) (Nat.le_of_eq hu.symm),
        d, show 65408 + 8*j - 61440 = 3968 + 8*j by omega]
    · rw [vault_stack_load]
      exact (words_iff_get! u s (3968+8*j) (3968+8*j) 1).mpr
        (fun i _ => saved _ (by omega)) 0 (by decide)
  obtain ⟨a,t,run,ht,unchanged,words⟩ := copy_block (b := b) .r10 3840 65408 4 s 3968
    hs hp (by decide) (by decide) read
  exact ⟨a,t,run,ht,unchanged,(words_iff_bytes t s 3840 3968 4 (by omega) (by omega)).mp words⟩

/-- A relative word offset addresses the serialized instruction or account
even when the full pointer is above 2^15. -/
private theorem copy_input (src : SbpfReg) (d x n start : Nat)
    (hs : s.size = 4096) (fp : r 10 = stackRegionStart + 4096)
    (high : 3 ≤ src.mounted.val) (source : r src.mounted = AgaveCursor.addr start)
    (fit : d + 8*n ≤ 4096) (small : x + 8*n ≤ 32768)
    (bound : start + x + 8*n ≤ b.size) (within : start + x + 8*n ≤ 2^32) :
    ∃ a t, Transfer b (copyWords .r10 (61440 + d) src x n) r s a t ∧
      t.size = 4096 ∧ (∀ i, i < d ∨ d+8*n ≤ i → t.get! i = s.get! i) ∧
      t.extract d (d + 8*n) = b.extract (start+x) (start+x+8*n) := by
  have read : ∀ u : ByteArray, u.size = 4096 →
      (∀ i, d + 8*n ≤ i → u.get! i = s.get! i) →
      ∀ j, j < n → ∃ loc,
        (vaultMem b u).translate {} (r src.mounted + sx16 (off (x + j*8))) 8 false = some loc ∧
        (vaultMem b u).load loc 8 = loadLE64 b (start + x + 8*j) 8 := by
    intro u _ _ j hj
    refine ⟨⟨.input 0,start+x+8*j⟩, ?_, rfl⟩
    have hx : (off (x + j*8)).toNat = x+8*j := by rw [off, UInt16.toNat_ofNat']; omega
    have disp : sx16 (off (x + j*8)) = UInt64.ofNat (x+8*j) := by
      rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), hx, UInt64.toNat_ofNat']
      omega
    rw [source, disp, AgaveCursor.addr_add, ← Nat.add_assoc]
    exact AgaveCursor.translate b _ _ _ (by omega) (by omega)
  obtain ⟨a,t,run,ht,unchanged,words⟩ := copy_block (b := b) src d x n b (start+x)
    hs fp high fit read
  exact ⟨a,t,run,ht,unchanged,(words_iff_bytes t b d (start+x) n (by omega) bound).mp words⟩

private theorem prefix_unchanged (hs : s.size = 4096) (ht : t.size = 4096)
    {d : Nat} (h : ∀ i, i < d → t.get! i = s.get! i) (x y : Nat)
    (lo : x ≤ y) (hi : y ≤ d) (bound : y ≤ 4096) :
    t.extract x y = s.extract x y := by
  rw [show y = x + (y-x) by omega,
    ByteArray.extract_eq_extract_iff_getElem (by omega) (by omega)]
  intro i hlt
  have eq := h (x+i) (by omega)
  change t.data[x+i]! = s.data[x+i]! at eq
  rw [getElem!_pos t.data _ (show x+i < t.size by omega),
    getElem!_pos s.data _ (show x+i < s.size by omega)] at eq
  exact eq

/-- The exact old-root and claim bytes gathered from the caller's state.
The old root starts at r10−128. The account's pinned claim starts at byte
400. The two declared ranges are disjoint in the signed instruction. -/
theorem publicInputs_returns {tail : Code} {out : UInt64 × ByteArray}
    (ix vault : Nat) (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = AgaveCursor.addr ix) (p8 : r 8 = AgaveCursor.addr vault)
    (region : b.size ≤ 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (k : ∀ (a : Regs) (t : ByteArray), a 10 = r 10 → a 7 = r 7 → a 8 = r 8 →
      a 9 = stackRegionStart + 3840 → t.size = 4096 →
      (∀ i, 3952 ≤ i → t.get! i = s.get! i) →
      t.extract 3840 3896 = s.extract 3968 4000 ++ b.extract (vault+400) (vault+424) →
      t.extract 3896 3952 = b.extract (ix+32) (ix+64) ++ b.extract (ix+96) (ix+120) →
      Returns tail a b t out) :
    Returns (publicInputs ++ tail) r b s out := by
  obtain ⟨a₁,s₁,r₁,h₁,u₁,c₁⟩ := copy_commitment b frame hp
  obtain ⟨a₂,s₂,r₂,h₂,u₂,c₂⟩ := copy_input (b := b) .r8 3872 claim 3 vault
    h₁ ((r₁.same 10 (by decide)).trans hp) (by decide)
    ((r₁.same 8 (by decide)).trans p8) (by decide) (by decide) vaultRoom (by unfold claim; omega)
  have first := r₁.append r₂
  obtain ⟨a₃,s₃,r₃,h₃,u₃,c₃⟩ := copy_input (b := b) .r7 3896 32 4 ix
    h₂ ((first.same 10 (by decide)).trans hp) (by decide)
    ((first.same 7 (by decide)).trans p7) (by decide) (by decide) (by omega) (by omega)
  have second := first.append r₃
  obtain ⟨a₄,s₄,r₄,h₄,u₄,c₄⟩ := copy_input (b := b) .r7 3928 96 3 ix
    h₃ ((second.same 10 (by decide)).trans hp) (by decide)
    ((second.same 7 (by decide)).trans p7) (by decide) (by decide) ixRoom (by omega)
  have moves := second.append r₄
  rw [publicInputs, List.append_assoc _ _ tail]
  apply moves.run
  apply returns_alu _ .w64 .mov 9 (.reg 10) (a₄ 10) rfl rfl
  apply returns_alu _ .w64 .add 9 (.imm (UInt32.ofNat (2^32-256)))
    (a₄ 10 + sx32 (UInt32.ofNat (2^32-256))) rfl rfl
  refine k _ _ (moves.same 10 (by decide)) (moves.same 7 (by decide))
    (moves.same 8 (by decide)) ?_ h₄ ?_ ?_ ?_
  · change a₄ 10 + sx32 (UInt32.ofNat (2^32-256)) = _
    rw [moves.same 10 (by decide), hp]
    rfl
  · intro i hi
    rw [u₄ i (.inr hi), u₃ i (.inr (by omega)), u₂ i (.inr (by omega)), u₁ i (.inr (by omega))]
  · rw [prefix_unchanged h₃ h₄ (fun i hi => u₄ i (.inl hi)) 3840 3896
      (by decide) (by decide) (by decide),
      prefix_unchanged h₂ h₃ (fun i hi => u₃ i (.inl hi)) 3840 3896
        (by decide) (by decide) (by decide),
      ByteArray.extract_eq_extract_append_extract 3872 (by decide) (by decide),
      prefix_unchanged h₁ h₂ (fun i hi => u₂ i (.inl hi)) 3840 3872
        (by decide) (by decide) (by decide), c₁]
    exact congrArg (s.extract 3968 4000 ++ ·) c₂
  · rw [ByteArray.extract_eq_extract_append_extract 3928 (by decide) (by decide),
      prefix_unchanged h₃ h₄ (fun i hi => u₄ i (.inl hi)) 3896 3928
        (by decide) (by decide) (by decide)]
    exact (congrArg (· ++ s₄.extract 3928 3952) c₃).trans
      (congrArg (b.extract (ix+32) (ix+64) ++ ·) c₄)

/-- Starting at the gather, the actual live-slot comparison gives the exact
32-byte root and 24-byte claim check. The rest of the transaction retains
r7, r8, r10 and the account pointer and commitment area at the top of the
frame. This rule is independent of the proof system that follows. -/
theorem gathered_publicChecks {body tail : Code} {out : UInt64 × ByteArray}
    (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (ix vault : Nat) (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = AgaveCursor.addr ix) (p8 : r 8 = AgaveCursor.addr vault)
    (region : b.size ≤ 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (k : ∀ (a : Regs) (t : ByteArray), a 10 = r 10 → a 7 = r 7 → a 8 = r 8 →
      t.size = 4096 → Saved 18 s t →
      a 0 = (if s.extract 3968 4000 = b.extract (ix+32) (ix+64) ∧
          b.extract (vault+400) (vault+424) = b.extract (ix+96) (ix+120) then 1 else 0) →
      Returns tail a b t out) :
    Returns (publicInputs ++ (body ++ tail)) r b s out := by
  refine publicInputs_returns ix vault frame hp p7 p8 region ixRoom vaultRoom ?_
  intro a u a10 a7 a8 a9 hu top computed declared
  obtain ⟨z,t,run,size,saved,h⟩ := publicChecks_transfer (b := b) built hu (a10.trans hp) a9
  simp only [computed, declared, ByteArray.append_eq_append_iff_of_size_eq_left
    (ws := s.extract 3968 4000) (xs := b.extract (ix+32) (ix+64)) (by simp; omega)] at h
  refine run.run _ _ (k z t ((run.same _ (by decide)).trans a10) ((run.same _ (by decide)).trans a7)
    ((run.same _ (by decide)).trans a8) size ?_ h)
  intro i hi
  exact (saved i (by omega)).trans (top i (by omega))

theorem gather_reject {body : Code} (tail : Code)
    (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (ix vault : Nat) (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = AgaveCursor.addr ix) (p8 : r 8 = AgaveCursor.addr vault)
    (region : b.size ≤ 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (bad : s.extract 3968 4000 ≠ b.extract (ix+32) (ix+64) ∨
      b.extract (vault+400) (vault+424) ≠ b.extract (ix+96) (ix+120)) :
    Returns (publicInputs ++ (body ++ (stagedProof ++ tail))) r b s (agaveStatusInvalidAccountData,b) := by
  refine publicInputs_returns ix vault frame hp p7 p8 region ixRoom vaultRoom ?_
  intro a u a10 _ _ a9 hu _ computed declared
  refine publicChecks_reject tail built hu (a10.trans hp) a9 ?_
  rw [computed, declared, Ne, ByteArray.append_eq_append_iff_of_size_eq_left (by simp; omega)]
  exact fun eq => bad.elim (fun h => h eq.1) (fun h => h eq.2)

private theorem split_code (pre body full : Code) (h : full = pre ++ body) :
    ∃ p, full = p ++ body ∧ p.length = full.length - body.length := by
  exact ⟨pre,h,by rw [h,List.length_append,Nat.add_sub_cancel]⟩

private theorem gather_layout :
    ∃ pre : Code, before = pre ++ publicInputs ∧ pre.length = before.length - publicInputs.length :=
  split_code _ publicInputs before before.eq_def

/-- The loaded CLI image rejects any mismatch in the caller's recomputed
commitment or the vault's pinned claim before entering proof verification.
The entire serialized region, including all eight accounts, is unchanged. -/
theorem compiledBonsaiVault_gather_reject {elf : ByteArray}
    (built : compileBonsaiVault = some elf)
    (ix vault : Nat) (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = AgaveCursor.addr ix) (p8 : r 8 = AgaveCursor.addr vault)
    (region : b.size ≤ 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (bad : s.extract 3968 4000 ≠ b.extract (ix+32) (ix+64) ∨
      b.extract (vault+400) (vault+424) ≠ b.extract (ix+96) (ix+120)) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      ∀ cu, img.words.length - (before.length - publicInputs.length) ≤ cu →
        runVault cu (vaultState img.words.toArray (before.length - publicInputs.length) cu r b s) =
          some (agaveStatusInvalidAccountData,b) := by
  obtain ⟨img, body, loaded, _, _, admissible, checked, image⟩ := compiledBonsaiVault_image elf built
  have bound := of_decide_eq_true (p := 0 < img.words.length ∧ 8*img.words.length < 2^32)
    (Bool.and_eq_true_iff.mp admissible).1
  obtain ⟨pre, layout, pc⟩ := gather_layout
  rw [layout, List.append_assoc pre publicInputs, List.append_assoc pre,
    List.append_assoc publicInputs, List.append_assoc stagedProof] at image
  rw [← pc]
  exact ⟨img, loaded, Returns.in_image img image bound.2 (gather_reject _ checked ix vault frame hp p7 p8
    region ixRoom vaultRoom bad)⟩

end VaultAbi

end Aurora.Target.ChainPackage
end
