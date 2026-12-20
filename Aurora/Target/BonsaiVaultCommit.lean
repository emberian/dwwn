module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBonsaiProof
public import Aurora.Target.BonsaiVaultElf

/-! Link the hash block to all three sites in the compiler's checked ELF.
At the end of every metered run the next instructions in the same image
are the caller's actual continuation. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Lift
open Aurora.Exec.KeccakDuplexMerkle Aurora.Protocol.DreggFiSpine Aurora.Prelude

namespace Bonsai
open VaultAbi

/-- Run from the commitment site's first instruction to its fallthrough PC.
The supplied serialized input is retained byte for byte. -/
@[expose] def Mounted (img : StrictSbpfImage) (next : Bool) (post : Code) : Prop :=
  ∃ pc, EncodedAt img.words.toArray pc (bonsaiCode next) ∧
    EncodedAt img.words.toArray (pc + (bonsaiCode next).length) post ∧
    ∀ (b s : ByteArray) (r : Regs) (x ix cu : Nat), s.size = 4096 → b.size < 2^32 →
      r 10 = stackRegionStart + 4096 → r 8 = inputRegionStart + UInt64.ofNat x →
      r 7 = inputRegionStart + UInt64.ofNat ix → x + 240 ≤ b.size →
      (next = true → ix + 96 ≤ b.size) →
      ∃ u t, runMachineSteps svmV3Machine (if next then 259 else 257)
        (vaultState img.words.toArray pc (cu + if next then 1078 else 1076) r b s) =
          some (vaultState img.words.toArray (pc + (bonsaiCode next).length) cu u b t) ∧
        Preserves r u ∧ u 0 = 0 ∧ t.size = 4096 ∧
        t.extract 3968 4000 = hash256ToBytes
          (commitBonsaiVault defaultCompress256 (statement next b x ix)) ∧
        ∀ i, 4000 ≤ i → i < 4096 → t.get! i = s.get! i

private theorem middle (a b c : Code) :
    EncodedAt ((a ++ b ++ c).map encodeInsnWord).toArray a.length b := by
  intro j i h
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [List.getElem?_toArray, List.getElem?_map, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left lt, h, Option.map_some]

private theorem site (img : StrictSbpfImage) (next : Bool) (post code : Code)
    (image : img.words = code.map encodeInsnWord) (bound : 8 * img.words.length < 2^32)
    (present : bonsaiCode next ++ post <:+: code) :
    Mounted img next post := by
  obtain ⟨a,z,eq⟩ := present
  subst code
  have full := image
  rw [← List.append_assoc a] at full
  have atStart : EncodedAt img.words.toArray a.length (bonsaiCode next) := by
    rw [image, List.append_assoc a, List.append_assoc (bonsaiCode next), ← List.append_assoc a]
    exact middle _ _ _
  have atEnd : EncodedAt img.words.toArray (a.length + (bonsaiCode next).length) post := by
    rw [full, ← List.length_append]
    exact middle _ _ _
  refine ⟨a.length,atStart,atEnd,?_⟩
  intro b s r x ix cu hs hm h10 h8 h7 hx hp
  obtain ⟨u,t,exec,rest⟩ := bonsaiCode_executes next b s r x ix hs hm h10 h8 h7 hx hp
  rw [full, List.length_map] at bound
  simp only [List.length_append] at bound
  exact ⟨u,t,exec _ _ cu (by omega) atStart,rest⟩

@[expose] def compareOpening : Code :=
  AgaveCursor.setError ++ sameWords .r8 root .r10 (65536-128) 4 ++ publicInputs

private theorem linked (body proof : Code) :
    let code := before ++ body ++ (stagedProof ++ proof ++ afterProof)
    (bonsaiCode false ++ finishInit <:+: code) ∧
    (bonsaiCode false ++ compareOpening <:+: code) ∧
    (bonsaiCode true ++ (transferCheckedCode ++ writeback) <:+: code) := by
  intro code
  refine ⟨List.infix_append_of_infix_left (List.infix_append_of_infix_left ?_),
    List.infix_append_of_infix_left (List.infix_append_of_infix_left ?_),
    List.infix_append_of_infix_right (List.infix_append_of_infix_right ?_)⟩
  · have init : bonsaiCode false ++ finishInit <:+: dispatch .initialize firstWrite := by
      rw [dispatch, firstWrite, List.append_assoc initVault]
      exact List.infix_append_of_infix_right List.infix_append_right
    simp only [before,List.append_assoc]
    exact List.infix_append_of_infix_right (List.infix_append_of_infix_left init)
  · simp only [before, compareOpening, List.append_assoc]
    repeat first | exact List.infix_append_right | apply List.infix_append_of_infix_right
  · rw [afterProof, List.append_assoc _ transferCheckedCode, List.append_assoc]
    exact List.infix_append_right

end Bonsai

open Bonsai VaultAbi

/-- The loaded CLI program hashes the initial opening before initialization
writeback, hashes the old opening immediately before the root comparisons,
and hashes the successor opening before the token transfer. -/
theorem compiledBonsaiVault_commitments (elf : ByteArray) (built : compileBonsaiVault = some elf) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      Mounted img false finishInit ∧ Mounted img false compareOpening ∧
      Mounted img true (transferCheckedCode ++ writeback) := by
  obtain ⟨img,body,reload,_,_,ok,_,image⟩ := compiledBonsaiVault_image elf built
  have bound := (of_decide_eq_true (p := 0 < img.words.length ∧ 8*img.words.length < 2^32)
    (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨i,o,n⟩ := linked body settlementVerifier
  exact ⟨img,reload,site _ _ _ _ image bound i,site _ _ _ _ image bound o,
    site _ _ _ _ image bound n⟩

end Aurora.Target.ChainPackage
end
