module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveLiveSound
public import Aurora.Target.AgaveVOp

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Core.Syntax Aurora.Target.Receiver

/-- Derive the typed instruction-data pointer after account authorization.
The allocator's input displacements are relative to this pointer. -/
@[expose] def vaultPointer : List SbpfInsn :=
  [.mov64Reg .r7 .r6, .add64Imm .r7 31136]

/-- For every body returned by the live compiler, execute the two pointer
instructions and the predicate at the resulting PC. No caller-supplied mapping
from wires to scratch words enters the result. -/
theorem returns_predicate {ops : List (VOp UInt64)} {body tail : List SbpfInsn}
    {r : Regs} {b stack : ByteArray} {out : UInt64 × ByteArray}
    (built : compileVaultLiveBody .r7 0 14 ops = some body) (full : 31280 ≤ b.size)
    (frame : stack.size = 4096) (base : r 6 = inputRegionStart)
    (ptr : r 10 = stackRegionStart + 4096)
    (k : ∀ (a : Regs) (t : ByteArray), a 6 = inputRegionStart → a 0 = (if vaultProofOk ops b then 1 else 0) →
      Returns tail a b t out) :
    Returns (vaultPointer ++ (body ++ tail)) r b stack out := by
  let a := setRegFn r 7 (r 6)
  let z := setRegFn a 7 (a 7 + sx32 31136)
  refine returns_alu _ .w64 .mov 7 (.reg 6) (r 6) rfl rfl ?_
  refine returns_alu _ .w64 .add 7 (.imm 31136) (a 7 + sx32 31136) rfl rfl ?_
  have args : VaultLive.Inputs 0 (z SbpfReg.r7.mounted) b stack (vaultInputWords b) := by
    change VaultLive.Inputs 0 (r 6 + sx32 31136) _ _ _
    rw [base]
    exact VaultLive.inputs_buffer 0 b stack 31136 14 (by omega) (by decide)
  obtain ⟨post, t, exec, _, _, verdict⟩ :=
    compileVaultLiveBody_sound (base := .r7) (r := z) (ops := ops) (code := body)
      (by rw [vaultInputWords_length]; exact built) args frame ptr
  exact exec.run tail out (k post t ((exec.same 6 (by decide)).trans base) verdict)

end Aurora.Target.ChainPackage
end
