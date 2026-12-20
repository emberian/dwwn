module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core

/-! Recovery of each assembled instruction through the mounted decoder. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultPredicate

/-- Direct computation of the mounted decoder on compiler output. -/
@[expose] def decoded : SbpfInsn → SvmInstr
  | .mov32Imm d i => .alu .w32 .mov d.mounted (.imm i)
  | .mov64Imm d i => .alu .w64 .mov d.mounted (.imm i)
  | .mov64Reg d s => .alu .w64 .mov d.mounted (.reg s.mounted)
  | .add64Imm d i => .alu .w64 .add d.mounted (.imm i)
  | .add64 d s => .alu .w64 .add d.mounted (.reg s.mounted)
  | .sub64 d s => .alu .w64 .sub d.mounted (.reg s.mounted)
  | .mul64 d s => .alu .w64 .mul d.mounted (.reg s.mounted)
  | .xor64 d s => .alu .w64 .xor d.mounted (.reg s.mounted)
  | .and64 d s => .alu .w64 .and d.mounted (.reg s.mounted)
  | .lsh64 d s => .alu .w64 .lsh d.mounted (.reg s.mounted)
  | .rsh64 d s => .alu .w64 .rsh d.mounted (.reg s.mounted)
  | .ldxb d s off => .load .b d.mounted s.mounted off
  | .ldxw d s off => .load .w d.mounted s.mounted off
  | .ldxdw d s off => .load .q d.mounted s.mounted off
  | .stxdw d s off => .store .q d.mounted off (.reg s.mounted)
  | .jeqImm d i off => .jmp .w64 .eq d.mounted (.imm i) off
  | .jneImm d i off => .jmp .w64 .ne d.mounted (.imm i) off
  | .jneReg d s off => .jmp .w64 .ne d.mounted (.reg s.mounted) off
  | .callSyscall h => .call 0 h
  | .exit => .exit

theorem decoded_eq (i : SbpfInsn) :
    decodeSvmV3 (encodeInsnWord i) = some (decoded i) := by
  cases i <;> simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip] <;> rfl

/-- Fetching any emitted instruction on the v3 machine preserves every
operand and executes the actual metered instruction, including faults. -/
theorem step_encoded (s : SvmV3State) (i : SbpfInsn) (hv : s.prog.version = .v3)
    (h : s.prog.text[s.pc.toNat]? = some (encodeInsnWord i)) :
    svmV3RefStep s = svmV3RefExec s (decoded i) := by
  have hd := decoded_eq i
  unfold decodeSvmV3 at hd
  simp only [svmV3RefStep, SvmProgram.instrAt, h, hv, hd]

end VaultPredicate
end Aurora.Target.ChainPackage
end
