module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.ExecAndEquiv
import all Aurora.Prelude.Basic
import all Aurora.Exec.KeccakBytes

set_option autoImplicit false
public section

namespace Aurora.Mounts.SvmMount

open Aurora.Lift Aurora.Exec.KeccakDuplexMerkle

/-- Stack descriptors point to rodata "a" and heap "bc". The 32-byte output
overwrites the second slice. Eight bytes of padding keep the unaligned
descriptor test in bounds. -/
@[expose] def svmV3HashKat (key : UInt32) : SvmV3State where
  regs := fun r => match r.val with
    | 0 => 99
    | 1 => stackRegionStart
    | 2 => 2
    | 3 => 0x300000000
    | _ => 0
  pc := 0
  frames := []
  mem := { SvmMemory.empty with
    rodata := ⟨#[0x61]⟩
    stack := ⟨#[0,0,0,0,0,0,0,0, 1,0,0,0,0,0,0,0,
                0,0,0,0,3,0,0,0, 2,0,0,0,0,0,0,0,
                0,0,0,0,0,0,0,0]⟩
    heap := ByteArray.mk #[0x62,0x63] ++ zeroBytes 30 }
  cu := 106
  prog := { text := #[RawSvmInstr.toWord ⟨0x85, 0, 0, 0, key⟩] }

private theorem katPlan (key : UInt32) :
    let s := svmV3HashKat key
    planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) =
      .ready 105 [(stackRegionStart,32),(0,1),(0x300000000,2)] s.mem ⟨.heap,0⟩
        [(⟨.rodata,0⟩,1),(⟨.heap,0⟩,2)] := by
  dsimp only [svmV3HashKat, SvmProgram.memCfg, SvmProgram.stackGaps]
  rfl

/-- The program's single decoded CALL uses the last CU, clears r0, falls through
and overwrites all 32 bytes of the second slice's backing buffer. -/
@[expose] def hashKatResult (key : UInt32) (digest : List UInt8) : Prop :=
  ∃ t, svmV3RefStep (svmV3HashKat key) = .next t ∧
    t.pc = 1 ∧ t.regs 0 = 0 ∧ t.cu = 0 ∧ t.mem.heap.data.toList = digest

theorem svmV3_sol_keccak256_multi_slice_kat :
    hashKatResult syscallKeyKeccak256
      [0x4e,0x03,0x65,0x7a,0xea,0x45,0xa9,0x4f, 0xc7,0xd4,0x7b,0xa8,0x26,0xc8,0xd6,0x67,
       0xc0,0xd1,0xe6,0xe3,0x3a,0x64,0xa0,0x36, 0xec,0x44,0xf5,0x8f,0xa1,0x2d,0x6c,0x45] := by
  have h := svmV3_sol_keccak256_exec_sound (svmV3HashKat syscallKeyKeccak256)
    _ _ _ _ _ rfl rfl (katPlan _)
  refine ⟨_, h.1, rfl, rfl, rfl, ?_⟩
  have hMsg : hashMessage (svmV3HashKat syscallKeyKeccak256).mem
      [(⟨.rodata,0⟩,1),(⟨.heap,0⟩,2)] = ByteArray.mk #[0x61,0x62,0x63] := rfl
  rw [hMsg]
  decide +kernel

theorem svmV3_sol_blake3_multi_slice_kat :
    hashKatResult syscallKeyBlake3
      [0x64,0x37,0xb3,0xac,0x38,0x46,0x51,0x33, 0xff,0xb6,0x3b,0x75,0x27,0x3a,0x8d,0xb5,
       0x48,0xc5,0x58,0x46,0x5d,0x79,0xdb,0x03, 0xfd,0x35,0x9c,0x6c,0xd5,0xbd,0x9d,0x85] := by
  have h := svmV3_sol_blake3_exec_sound (svmV3HashKat syscallKeyBlake3)
    _ _ _ _ _ rfl rfl (katPlan _)
  refine ⟨_, h.1, rfl, rfl, rfl, ?_⟩
  have hMsg : (hashMessage (svmV3HashKat syscallKeyBlake3).mem
      [(⟨.rodata,0⟩,1),(⟨.heap,0⟩,2)]).data.toList = [0x61,0x62,0x63] := rfl
  unfold blake3Hash
  rw [hMsg, Aurora.Exec.Blake3.blake3_abc]
  rfl

private def faultTag : IsaStepOutcome SvmV3State SvmSyscallReq → Option Nat
  | .fault n => some n
  | _ => none

private theorem of_faultTag {x : IsaStepOutcome SvmV3State SvmSyscallReq} {n : Nat}
    (h : faultTag x = some n) : x = .fault n := by
  cases x <;> cases h
  rfl

theorem svmV3_unaligned_descriptor_refused :
    let s := svmV3HashKat syscallKeyKeccak256
    let badHost : InputRegion := ⟨0, s.mem.stack, 40, true, 1⟩
    svmV3RefStep { s with regs := setRegFn s.regs 1 (stackRegionStart + 1) } =
      .fault faultMemAccess ∧
    svmV3RefStep { s with
      regs := setRegFn s.regs 1 inputRegionStart
      mem := { s.mem with inputs := #[badHost] } } = .fault faultMemAccess :=
  by
    dsimp only
    constructor <;> apply of_faultTag <;> decide +kernel

theorem svmV3_hash_fault_witness :
    let s := svmV3HashKat syscallKeyBlake3
    svmV3RefStep { s with cu := 105 } = .fault faultOutOfMeter ∧
    svmV3RefStep { s with regs := setRegFn s.regs 2 20001 } = .fault faultMemAccess ∧
    svmV3RefStep { s with regs := setRegFn s.regs 3 0x300000001 } = .fault faultMemAccess ∧
    svmV3RefStep { s with mem := { s.mem with rodata := .empty } } = .fault faultMemAccess :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem svmV3_hash_trace_witness :
    let s := svmV3HashKat syscallKeyKeccak256
    let obs := (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).2
    obs.memAccesses = [(stackRegionStart,32),(0,1),(0x300000000,2),(0x300000000,32)] ∧
    obs.writeCount = 1 ∧ obs.stepCycles = 106 ∧ obs.isDoitSafe = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Base charge precedes descriptor translation. An unaffordable slice is
never read. The second slice becomes visible only at the full 106 CU. -/
theorem svmV3_hash_short_trace :
    let reads := fun cu =>
      let s := { svmV3HashKat syscallKeyBlake3 with cu }
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).2.memAccesses
    reads 0 = [] ∧ reads 85 = [] ∧ reads 86 = [(stackRegionStart,32)] ∧
      reads 105 = [(stackRegionStart,32),(0,1)] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Aurora.Mounts.SvmMount
end
