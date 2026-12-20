module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.ChainCompress
public import Aurora.Target.SbpfHash
public import Aurora.Target.SbpfStrictElf

/-! An aligned one-slice Merkle call consumes 118 CU, including the CALL.
The VM reads the 65-byte message before writing the digest and so accepts
an output buffer that aliases the input. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle Aurora.Mounts.SvmMount Aurora.Lift

theorem sol_keccak_merkle_payload (x y : Hash256) :
    SvmHash.keccak256.digest ((hash256ToBytes x ++ hash256ToBytes y).push 1) =
      hash256ToBytes (defaultCompress256 x y) :=
  congrArg hash256ToBytes (keccak_merkle_payload x y)

namespace SbpfHash

/-- Address of a byte within the first V3 stack frame. -/
@[expose] def stackAddress (off : Nat) : UInt64 := stackRegionStart + UInt64.ofNat off

private theorem stack_nat (off : Nat) (h : off ≤ 4096) :
    (stackAddress off).toNat = 0x200000000 + off := by
  rw [stackAddress, UInt64.toNat_add, UInt64.toNat_ofNat']
  change (0x200000000 + off % 2^64) % 2^64 = _
  omega

private theorem stack_access (cfg : SvmMemCfg) (hg : cfg.stackGaps = false) (m : SvmMemory) (off len : Nat) (write : Bool)
    (sized : 4096 ≤ m.stack.size) (h : off + len ≤ 4096) :
    m.translate cfg (stackAddress off) len write = some ⟨.stack, off⟩ := by
  have addr := stack_nat off (by omega)
  have high : (stackAddress off >>> 32).toNat = 2 := by
    rw [UInt64.toNat_shiftRight, addr, Nat.shiftRight_eq_div_pow]
    change (0x200000000 + off) / 2^32 = 2
    omega
  have low : (stackAddress off &&& 0xffffffff).toNat = off := by
    rw [UInt64.toNat_and, addr]
    change (0x200000000 + off) &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have fit := Nat.le_trans h (Nat.le_min.mpr ⟨sized, (by decide : 4096 ≤ stackMax)⟩)
  have bound : len ≤ min m.stack.size stackMax - min off (min m.stack.size stackMax) := by
    rw [Nat.min_eq_left (Nat.le_trans (Nat.le_add_right off _) fit)]
    exact Nat.le_sub_of_add_le' fit
  simp only [SvmMemory.translate, high, low, hg, Bool.false_eq_true, bound, ↓reduceIte]

/-- An aligned SolBytes descriptor following a 65-byte message passes
the mount's address checks at any first-frame scratch offset. -/
theorem merkle_plan (cfg : SvmMemCfg) (hg : cfg.stackGaps = false) (m : SvmMemory) (start out cu : Nat)
    (sized : 4096 ≤ m.stack.size) (space : start + 88 ≤ 4096)
    (outSpace : out + 32 ≤ 4096) (align : start % 8 = 0)
    (budget : 118 ≤ cu)
    (ptr : loadLE64 m.stack (start+72) 8 = stackAddress start)
    (size : loadLE64 m.stack (start+80) 8 = 65) :
    planHash cfg m (stackAddress (start+72)) 1 (stackAddress out) (some cu) =
      .ready 117 [(stackAddress (start+72),16),(stackAddress start,65)]
        m ⟨.stack,out⟩ [(⟨.stack,start⟩,65)] := by
  have algn : ¬ ((stackAddress (start+72)).toNat % 8 ≠ 0 ∨
      m.hostAddr ⟨.stack,start+72⟩ % 8 ≠ 0) := by
    rw [stack_nat _ (by omega)]
    change ¬ ((0x200000000 + (start+72)) % 8 ≠ 0 ∨ (start+72) % 8 ≠ 0)
    omega
  have base : canPayHash (some cu) 85 = true := decide_eq_true (by omega : 85+1 ≤ cu)
  have fee : canPayHash (some cu) 117 = true := decide_eq_true budget
  have high : stackAddress out >>> 32 ≠ 4 := by
    rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, stack_nat _ (by omega), Nat.shiftRight_eq_div_pow]
    change (0x200000000 + out) / 2^32 ≠ 4
    omega
  have first : m.growForWrite cfg (stackAddress out) 32 = m := by
    simp only [SvmMemory.growForWrite, decide_eq_true high, Bool.or_true, ↓reduceIte]
  rw [planHash, ite_eq_right (by decide), base, ite_eq_left rfl, first]
  simp only [stack_access cfg hg m out 32 true sized outSpace, show (1 : UInt64) ≠ 0 by decide, ↓reduceIte, show (1 : UInt64).toNat = 1 by rfl,
    Nat.reduceMul, stack_access cfg hg m (start+72) 16 false sized (by omega), algn]
  have hsize : loadLE64 m.stack (start+72+8) 8 = 65 := size
  simp only [scanHashSlices, SvmMemory.bytes, ptr, hsize, show (65 : UInt64).toNat = 65 by rfl,
    Nat.reducePow,   show (65 : Nat) ≠ 0 by decide, ↓reduceIte,
    stack_access cfg hg m start 65 false sized (by omega)]
  change (if canPayHash (some cu) 117 then _ else _) = _
  rw [fee, ite_eq_left rfl]
  rfl

open Aurora.Target.SbpfV3

/-- A V3 Keccak CALL with the stack layout emitted by `compress256` performs
the actual compression. The 65th byte belongs to the message. No digest, gas
charge or preflight verdict appears among the inputs. -/
theorem compress256_call (s : SvmV3State) (x y : Hash256) (start out : Nat)
    (v3 : s.prog.version = .v3)
    (fetch : s.prog.text[s.pc.toNat]? = some (encodeInsnWord (.callSyscall (syscall .keccak256))))
    (registered : s.prog.isSyscall syscallKeyKeccak256 = true)
    (sized : 4096 ≤ s.mem.stack.size) (space : start + 88 ≤ 4096)
    (outSpace : out + 32 ≤ 4096) (align : start % 8 = 0)
    (budget : 118 ≤ s.cu)
    (src : s.regs 1 = stackAddress (start+72)) (num : s.regs 2 = 1)
    (dst : s.regs 3 = stackAddress out)
    (ptr : loadLE64 s.mem.stack (start+72) 8 = stackAddress start)
    (size : loadLE64 s.mem.stack (start+80) 8 = 65)
    (msg : s.mem.stack.extract start (start+65) =
        (hash256ToBytes x ++ hash256ToBytes y).push 1) :
    let t := { s with
      pc := s.pc + 1, regs := setRegFn s.regs 0 0, cu := s.cu - 118,
      mem := writeDigest s.mem ⟨.stack,out⟩ (hash256ToBytes (defaultCompress256 x y)) }
    svmV3RefStep s = .next t ∧
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 = .next (svmV3Enc t) := by
  have gaps : s.prog.memCfg.stackGaps = false := by
    rw [SvmProgram.memCfg, SvmProgram.stackGaps, v3]
    rfl
  have decoded : s.prog.instrAt s.pc.toNat = some (.call 0 syscallKeyKeccak256) := by
    rw [SvmProgram.instrAt, fetch, v3]
    exact (selected .keccak256 s).1
  have ready := merkle_plan s.prog.memCfg gaps s.mem start out s.cu sized space outSpace align budget ptr size
  rw [← src, ← dst] at ready
  have pre : planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) =
      .ready 117 [(s.regs 1,16),(stackAddress start,65)]
        s.mem ⟨.stack,out⟩ [(⟨.stack,start⟩,65)] := by
    rw [num]
    exact ready
  have step := svmV3_sol_keccak256_exec_sound s _ _ _ _ _ decoded registered pre
  have bytes : hashMessage s.mem [(⟨.stack,start⟩,65)] =
      (hash256ToBytes x ++ hash256ToBytes y).push 1 := by
    simp only [hashMessage, List.foldl_cons, List.foldl_nil, SvmMemory.bytes,
      ByteArray.empty_append, msg]
  have cost := (planHash_ready_charge _ _ _ _ _ _ _ _ _ _ _ pre).1
  rw [← cost, bytes, keccak_merkle_payload] at step
  exact step

/-- The assumptions on the call are attainable for every pair of digests.
The descriptor follows seven alignment bytes, the result starts at 128,
and the machine has precisely the CU needed for the final instruction. -/
theorem compress256_last_instruction (x y : Hash256) :
    let msg := (hash256ToBytes x ++ hash256ToBytes y).push 1
    let desc := StrictElf.le 8 0x200000000 ++ StrictElf.le 8 65
    let stack := msg ++ (zeroBytes 7 ++ (desc ++ zeroBytes 4008))
    let code := compress256 .r6 0 .r7 0 4096 3968
    let s : SvmV3State := {
      prog := { text := (code.map encodeInsnWord).toArray }
      regs := fun r => match r.val with
        | 1 => stackAddress 72
        | 2 => 1
        | 3 => stackAddress 128
        | _ => 0
      pc := 32, frames := [], cu := 118
      mem := { SvmMemory.empty with stack } }
    svmV3RefStep s = .next { s with
      pc := 33, regs := setRegFn s.regs 0 0, cu := 0
      mem := writeDigest s.mem ⟨.stack,128⟩ (hash256ToBytes (defaultCompress256 x y)) } := by
  intro msg desc stack code s
  have size : msg.size = 65 := by
    unfold msg
    rw [ByteArray.size_push, ByteArray.size_append,
      hash256ToBytes_chain_size, hash256ToBytes_chain_size]
  have space : 4096 ≤ stack.size := by
    unfold stack
    rw [ByteArray.size_append, size,
      ByteArray.size_append, ByteArray.size_append,
      show (zeroBytes 7).size = 7 from Array.size_replicate,
      show (zeroBytes 4008).size = 4008 from Array.size_replicate]
    unfold desc
    rw [ByteArray.size_append, StrictElf.size_le, StrictElf.size_le]
    decide
  have field (i : Nat) (h : 72 ≤ i) :
      loadLE64 stack i 8 = loadLE64 (desc ++ zeroBytes 4008) (i - 72) 8 := by
    unfold loadLE64 stack
    rw [StrictElf.load_skip _ _ _ _ (by omega), size, StrictElf.load_skip _ _ _ _
      (by rw [show (zeroBytes 7).size = 7 from Array.size_replicate]; omega),
      show (zeroBytes 7).size = 7 from Array.size_replicate, Nat.sub_sub]
  have ptr : loadLE64 stack 72 8 = stackAddress 0 := by
    rw [field _ (by decide), loadLE64]
    unfold desc
    rw [ByteArray.append_assoc, StrictElf.load_le _ _ _ (by decide)]
    rfl
  have len : loadLE64 stack 80 8 = 65 := by
    rw [field _ (by decide), loadLE64]
    unfold desc
    rw [ByteArray.append_assoc, StrictElf.load_skip _ _ _ _ (by rw [StrictElf.size_le]; decide),
      StrictElf.size_le, StrictElf.load_le _ _ _ (by decide)]
    rfl
  have payload : stack.extract 0 65 = msg :=
    ByteArray.extract_append_eq_left (a := msg) size.symm
  exact (compress256_call s x y 0 128 rfl rfl rfl space (by decide) (by decide) rfl
    (Nat.le_refl _) rfl rfl rfl ptr len payload).1

end SbpfHash

end Aurora.Target.ChainPackage
end
