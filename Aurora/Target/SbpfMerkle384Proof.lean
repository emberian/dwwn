module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfMerkle384
public import Aurora.Target.AgaveCursorSerialization

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Prelude Aurora.Exec

namespace SbpfSteiner

open AgaveCursor in
theorem rejects_packet (expected : UInt32) (actual : UInt64)
    (r : Regs) (b stack : ByteArray) (tail : List SbpfInsn)
    (h7 : r 7 = addr 8) (hb : 16 ≤ b.size)
    (hv : loadLE64 b 8 8 = actual) (bad : actual ≠ sx32 expected) :
    Returns (.ldxdw .r1 .r7 0 :: (SbpfShell.requireEq .r1 expected ++ tail))
      r b stack (1,b) := by
  have rd := Executes.load b stack r .r1 .r7 0 ⟨.input 0, 8⟩ (by
    change (vaultMem b stack).translate {} (r 7 + sx16 0) 8 false = _
    rw [h7, show sx16 0 = 0 by decide, UInt64.add_zero]
    exact translate b stack 8 8 (by decide) hb)
  rw [vault_load, hv] at rd
  let u := setRegFn r 1 actual
  refine rd.thenReturns (Nat.le_refl _) ?_
  refine returns_step (r' := u) (b' := b) (stack' := stack) ?_ ?_
  · intro t pc cu
    rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
    change svmV3RefExec (vaultState t pc (cu+1) u b stack) (.jmp .w64 .eq 1 (.imm expected) 2) = _
    have no : (u 1 == sx32 expected) = false := beq_eq_false_iff_ne.mpr bad
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
      Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, svmCondEval,
      svmCondEval64, no, Bool.false_eq_true, UInt64.ofNat_add]
    rfl
  · exact (Executes.mov32 _ _ _ .r0 1).thenReturns (Nat.le_refl _) returns_exit

theorem expected_bytes (count : Nat) (hc : count ≤ 116) :
    sx32 (UInt32.ofNat (48*count)) = UInt64.ofNat (48*count) := by
  have ht : (UInt32.ofNat (48*count)).toNat = 48*count := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have msb : (UInt32.ofNat (48*count)).toBitVec.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, UInt32.toNat_toBitVec, ht]
    omega
  apply UInt64.toNat_inj.mp
  change ((UInt32.ofNat (48*count)).toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, ht,
    UInt64.toNat_ofNat']
  rfl

open AgaveCursor in
/-- Even a non-word-aligned malformed instruction rejects on the mounted
machine before any digest reads, preserving the entire parameter buffer.
The trailer may contain the program id and direct account pointers. -/
theorem rejects_bad_length (b : Block) (root : Digest384) (count : Nat)
    (data trailer : ByteArray) (hc : count ≤ 116) (small : data.size ≤ 10*1024*1024)
    (bad : data.size ≠ 48*count) :
    let raw := parameters [] data trailer
    Returns (assemble count b root) sampleRegs raw (zeroBytes 4096) (1,raw) := by
  intro raw
  have valid : ValidRows [] := by simp [ValidRows]
  have region : 16 ≤ raw.size := by
    rw [show raw = _ from rfl, parameters_size [] data trailer valid]
    change 16 ≤ 16 + data.size + trailer.size
    omega
  rw [assemble, List.append_assoc]
  refine returns_cursor [] (by decide) rfl rfl (Nat.le_of_eq Array.size_replicate.symm)
    (by omega) (count_field [] data trailer (by decide)) (headers_parameters [] valid _ _) ?_
  intro u s _ _ h7 _ _ _ _ _
  rw [guarded, List.cons_append, List.append_assoc]
  refine rejects_packet _ (UInt64.ofNat data.size) _ _ _ _ h7 region
    (instruction_field [] _ _ valid small) ?_
  rw [expected_bytes _ hc, Ne, ← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

end SbpfSteiner

open SbpfSteiner AgaveCursor in
/-- Every generated verifier has one exact instruction size. Every other
length in the loader domain is rejected with status 1, before any proof
or root computation. This includes byte truncation of an otherwise valid
opening. All stores are constrained to a 968-byte frame interval. -/
theorem compileSbpfMerkle384_guard (height : Nat) (indices : Array Nat) (root : Digest384)
    (code : List SbpfInsn) (compiled : compileSbpfMerkle384 height indices root = some code) :
    ∃ count, count ≤ 116 ∧
      (∀ base src off, SbpfInsn.stxdw base src off ∈ code →
        base = .r10 ∧ 61440 ≤ off.toNat ∧ off.toNat ≤ 62400) ∧
      ∀ data trailer : ByteArray, data.size ≤ 10*1024*1024 → data.size ≠ 48*count →
        let raw := parameters [] data trailer
        Returns code sampleRegs raw (zeroBytes 4096) (1, raw) := by
  obtain ⟨b, _, _, _, _, _, cap, _, rfl, stores, _⟩ := compiled_shape _ _ root code compiled
  refine ⟨b.reads, cap, ?_, fun data trailer h bad => rejects_bad_length b root _ _ _ cap h bad⟩
  intro base src off mem
  have h := List.all_eq_true.mp stores _ mem
  simpa only [localStore, decide_eq_true_eq] using h

end Aurora.Target.ChainPackage
end
