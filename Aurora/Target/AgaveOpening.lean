module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BonsaiVaultCommit
public import Aurora.Target.AgaveKeyChecks
public import Aurora.Target.AgaveGather

/-! Recompute the opening on the installed word stream and then execute the
storage guard and live-slot comparisons. Any mismatch returns before the
proof continuation. The caller supplies no host verdict or digest. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Protocol.DreggFiSpine Aurora.Exec.KeccakDuplexMerkle
open Aurora.Lift

namespace VaultAbi
open Bonsai AgaveCursor Custody

variable {b s : ByteArray} {r : Regs} {ix vault : Nat}

private abbrev AtOpening (ix vault : Nat) (r : Regs) : Prop :=
  r 0 = agaveStatusInvalidAccountData ∧ r 7 = addr ix ∧ r 8 = addr vault ∧
    r 10 = stackRegionStart + 4096

private theorem limb (n : Nat) (hn : n ≤ 24) (frame : s.size = 4096)
    (region : b.size < 2^32) (room : vault + 272 ≤ b.size) :
    Guards b s (AtOpening ix vault) (AtOpening ix vault)
      [.ldxdw .r1 .r8 (off (240+n)), .ldxdw .r2 .r10 (off (65408+n)),
       .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit]
      (loadLE64 b (vault + (240+n)) 8 = loadLE64 s (3968+n) 8) := by
  intro regs h tail out k f
  let x := loadLE64 b (vault + (240+n)) 8
  let y := loadLE64 s (3968+n) 8
  have base : Access b (AtOpening ix vault) .r8 vault (240+n) 8 :=
    ⟨fun _ q => q.2.2.1,by omega,by omega,region⟩
  let a := setRegFn regs 1 x
  have tr : (vaultMem b s).translate {} (a 10 + sx16 (off (65408+n))) 8 false =
      some ⟨.stack,3968+n⟩ := by
    have offEq : (off (65408+n)).toNat = 65408+n := by
      rw [off, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [show a 10 = stackRegionStart + 4096 from h.2.2.2,
      vault_stack_translate _ _ _ _ (by omega) (by omega) (Nat.le_of_eq frame.symm),
      offEq, show 65408+n-61440=3968+n by omega]
  have second := VaultLive.Transfer.loadReg (r := a) .r2 .r10 _ _ (by decide) tr
  refine readWord .r1 base h (second.run _ _ (xorWord ?_))
  refine compareSkip 0 h.1 ?_ ?_
  · intro eq
    exact k _ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩ ((xor_zero x y).mp eq)
  · intro ne
    exact f fun eq => ne ((xor_zero x y).mpr eq)

private theorem stored (ix : Nat) (frame : s.size = 4096)
    (region : b.size < 2^32) (room : vault + 272 ≤ b.size) :
    Guards b s (AtOpening ix vault) (AtOpening ix vault)
      (sameWords .r8 root .r10 (65536-128) 4)
      (b.extract (vault+240) (vault+272) = s.extract 3968 4000) := by
  have check := (limb (ix := ix) 0 (by decide) frame region room).seq
    ((limb 8 (by decide) frame region room).seq ((limb 16 (by decide) frame region room).seq
      (limb 24 (by decide) frame region room)))
  rw [← words_iff_bytes b s (vault+240) 3968 4 room (by omega)]
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]
  simp only [← Nat.add_assoc] at check
  exact check

/-- Any inconsistency in the old opening or submitted claim fails in the
installed program. The state, instruction and recomputed root must all agree. -/
private theorem compare_reject {body tail : Code}
    (built : compileVaultLiveBody .r9 32 14 publicChecks = some body)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = addr ix) (p8 : r 8 = addr vault)
    (region : b.size < 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (bad : b.extract (vault+240) (vault+272) ≠ s.extract 3968 4000 ∨
      s.extract 3968 4000 ≠ b.extract (ix+32) (ix+64) ∨
      b.extract (vault+400) (vault+424) ≠ b.extract (ix+96) (ix+120)) :
    Returns (compareOpening ++ (body ++ (stagedProof ++ tail))) r b s (agaveStatusInvalidAccountData,b) := by
  rw [compareOpening,List.append_assoc,List.append_assoc]
  simp only [AgaveCursor.setError, List.cons_append, List.nil_append]
  refine returns_alu _ .w64 .mov 0 (.imm 4) 4 rfl rfl
    (returns_alu _ .w64 .mov 2 (.imm 32) 32 rfl rfl
      (returns_alu _ .w64 .lsh 0 (.reg 2) agaveStatusInvalidAccountData rfl rfl ?_))
  let v := setRegFn (setRegFn (setRegFn r 0 4) 2 32) 0 agaveStatusInvalidAccountData
  have hr : AtOpening ix vault v := ⟨rfl,p7,p8,hp⟩
  refine stored (vault := vault) ix frame region (by omega) v hr _ _ ?_ (fun _ => rfl)
  intro z hz hmatch
  exact gather_reject _ built ix vault frame hz.2.2.2 hz.2.1 hz.2.2.1
    (Nat.le_of_lt region) ixRoom vaultRoom (bad.resolve_left (fun h => h hmatch))

@[expose] def startOfOpening (code : Code) : Nat :=
  code.length - ((bonsaiCode false).length + compareOpening.length)

@[expose] def openingPc : Nat := startOfOpening before

private theorem split_prefix :
    ∃ pre : Code, before = pre ++ (bonsaiCode false ++ compareOpening) ∧ pre.length = startOfOpening before := by
  suffices h : ∃ pre : Code, before = pre ++ (bonsaiCode false ++ compareOpening) by
    obtain ⟨pre,hpre⟩ := h
    exact ⟨pre,hpre,by rw [hpre,startOfOpening,List.length_append,List.length_append,Nat.add_sub_cancel]⟩
  rw [before.eq_def, List.append_assoc _ _ publicInputs, List.append_assoc _ _ (_ ++ publicInputs),
    List.append_assoc _ _ (AgaveCursor.setError ++ _), compareOpening,
    List.append_assoc AgaveCursor.setError]
  exact ⟨_,rfl⟩

/-- The PC is the first instruction of the old-vault commitment computation.
All seven Keccak calls are paid for. This result does not assume the
loaded root, the instruction's old root, or the pinned claim are authentic. -/
theorem compiledBonsaiVault_opening_reject {elf : ByteArray}
    (built : compileBonsaiVault = some elf)
    (ix vault : Nat) (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (p7 : r 7 = addr ix) (p8 : r 8 = addr vault)
    (region : b.size < 2^32) (ixRoom : ix + 120 ≤ b.size) (vaultRoom : vault + 424 ≤ b.size)
    (bad :
      let digest := hash256ToBytes (commitBonsaiVault defaultCompress256 (opening b vault))
      b.extract (vault+240) (vault+272) ≠ digest ∨
      digest ≠ b.extract (ix+32) (ix+64) ∨
      b.extract (vault+400) (vault+424) ≠ b.extract (ix+96) (ix+120)) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      ∀ cu, 1076 + (img.words.length - openingPc - (bonsaiCode false).length) ≤ cu →
        runVault cu (vaultState img.words.toArray openingPc cu r b s) =
          some (agaveStatusInvalidAccountData,b) := by
  obtain ⟨img, body, loaded, _, _, admissible, checked, image⟩ := compiledBonsaiVault_image elf built
  have bound := of_decide_eq_true (p := 0 < img.words.length ∧ 8*img.words.length < 2^32)
    (Bool.and_eq_true_iff.mp admissible).1
  obtain ⟨pre, layout, pc⟩ := split_prefix
  rw [layout, List.append_assoc pre, List.append_assoc pre,
    List.append_assoc (bonsaiCode false), List.append_assoc (bonsaiCode false),
    List.append_assoc compareOpening, List.append_assoc stagedProof] at image
  obtain ⟨u,t,exec,save,_,size,rootEq,_⟩ :=
    bonsaiCode_executes false b s r vault ix frame region hp p8 p7 (by omega) (fun h => nomatch h)
  have cmp := compare_reject (tail := settlementVerifier ++ afterProof)
    (r := u) checked size ((save _ (by decide)).trans hp) ((save _ (by decide)).trans p7)
    ((save _ (by decide)).trans p8) region ixRoom vaultRoom (by rw [rootEq]; exact bad)
  refine ⟨img,loaded,?_⟩
  intro cu hc
  delta openingPc at hc ⊢
  rw [← pc] at hc ⊢
  rw [image,List.length_map,List.length_append,List.length_append] at hc bound
  rw [image]
  simp only [Bool.false_eq_true, ↓reduceIte] at exec
  refine exec.thenPaid (by decide) cmp _ pre.length cu ?_ ?_ ?_
  · rw [List.length_append]; omega
  · omega
  intro j i hj
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, hj]
  rfl

end VaultAbi

end Aurora.Target.ChainPackage
end
