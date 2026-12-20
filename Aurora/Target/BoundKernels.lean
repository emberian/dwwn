module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundReceiver
public import Aurora.Target.BoundResidues
public import Aurora.Target.SbpfV3Emit
public import Aurora.Target.JauneEvmRuntime
public import Aurora.Target.SbpfShell
public import Aurora.Target.CancunShell

/-!
# VM execution of bound verifier kernels

Both target encoders serialize untrusted opening data. The sBPF and Cancun
programs read it, reconstruct their transcripts and paths, and dispatch the
arithmetic using authenticated wire values. The pure BoundReceiver interpreter
is a source-level reference. The residue lemmas below explain the p251 ABI.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Target.SbpfV3 Aurora.Target.JauneEvm

open Aurora.Mounts.JauneEvmMount (readWordBE readBytesBE readBytesBE_nat_eq readBytesBE_shift
  wordToBytes32BE wordByteBE wordByteBE_toNat)

private theorem word_length (x : Nat) : (natTo32BytesBE x).length = 32 := by
  simp only [natTo32BytesBE, wordToBytes32BE, List.length_map, List.length_range]

theorem encodeCalldata_length (xs : List Nat) :
    (encodeCalldata xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (natTo32BytesBE x ++ encodeCalldata xs).length = _
    rw [List.length_append, word_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem read_encoded (xs : List Nat) (i x : Nat) (hi : xs[i]? = some x)
    (hx : x < evmWordMod) : StackSched.readInput (encodeCalldata xs) i = x := by
  unfold evmWordMod at hx
  unfold StackSched.readInput readWordBE
  rw [BitVec.toNat_ofNat]
  suffices readBytesBE (fun k => (encodeCalldata xs).getD k 0) (32 * i) 32 = x by
    rw [this, Nat.mod_eq_of_lt hx]
  induction xs generalizing i with
  | nil => simp only [List.getElem?_nil, reduceCtorEq] at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      have hy : y = x := Option.some.inj hi
      subst y
      rw [Nat.mul_zero]
      apply readBytesBE_nat_eq _ 32 0 x hx
      intro j hj
      simp only [encodeCalldata, List.flatMap_cons, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [word_length]; exact hj)]
      simp only [natTo32BytesBE, wordToBytes32BE, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, wordByteBE_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx]
      rw [Nat.mul_comm (31 - j)]
    | succ i =>
      refine Eq.trans (readBytesBE_shift _ _ _ _ _ ?_) (ih i hi)
      intro j _
      simp only [encodeCalldata, List.flatMap_cons, List.getD_eq_getElem?_getD, Nat.mul_succ]
      rw [Nat.add_comm (32 * i) 32, Nat.add_assoc, List.getElem?_append_right
        (by rw [word_length]; exact Nat.le_add_right _ _), word_length, Nat.add_sub_cancel_left]

theorem decodeBoundCalldata (ws : List UInt64) :
    StackSched.calldataInputs ws.length (encodeCalldata (ws.map UInt64.toNat)) =
      ws.map UInt64.toNat := by
  apply List.ext_getElem
  · simp only [StackSched.calldataInputs, List.length_map, List.length_range]
  · intro i _ hi
    rw [List.length_map] at hi
    simp only [StackSched.calldataInputs, List.getElem_map, List.getElem_range]
    apply read_encoded
    · rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    · exact Nat.lt_trans (u64_lt_p _) p251_bounds.2

theorem accepts_bound_words (ws : List UInt64) (ops : List (VOp Nat)) :
    StackSched.accepts ws.length ops (encodeCalldata (ws.map UInt64.toNat)) =
      (evalVProgAlg p251Alg (ws.map (p251Alg.ofConst ∘ UInt64.toNat)) ops).2 := by
  have all : (ws.map UInt64.toNat).all (fun x => decide (x < p251)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (u64_lt_p w)
  have mapped : ws.map (p251Alg.ofConst ∘ UInt64.toNat) = residues (ws.map UInt64.toNat) := by
    rw [residues, List.map_map]
    rfl
  simp only [StackSched.accepts, StackSched.canonical, encodeCalldata_length, List.length_map,
    decide_true, decodeBoundCalldata, all, Bool.true_and, mapped, p251Alg_agrees]
  rfl

end Aurora.Target.ChainPackage
end
