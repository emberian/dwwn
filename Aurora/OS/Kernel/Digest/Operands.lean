module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.BeltAndDigest

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax

/-- **Concrete AST Digest Sensitivity (`termStructuralDigest_distinguishes_ops`):**
Verifies that `termStructuralDigest` strictly distinguishes:
1. `.bvBin .add` vs `.bvBin .sub` on identical operands;
2. Distinct `PhiVar` de Bruijn indices (`0` vs `1`);
3. Distinct `RegWriteBatch` entries in `.parCommit`. -/
theorem termStructuralDigest_distinguishes_ops :
    let tAdd : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.bvBin .add .nil (.litWord (7 : BitVec 64) .nil) (.litWord (3 : BitVec 64) .nil))
    let tSub : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.bvBin .sub .nil (.litWord (7 : BitVec 64) .nil) (.litWord (3 : BitVec 64) .nil))
    let tPhi0 : Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)
    let tPhi1 : Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (.there (.here rfl)) .nil)
    let tPar0 : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .parCommit .nil .nil
        (.cons 0 .nil (.litWord (1 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil) (.ret (Nat.le_refl 0) (.litUnit .nil))
    let tPar1 : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .parCommit .nil .nil
        (.cons 0 .nil (.litWord (2 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil) (.ret (Nat.le_refl 0) (.litUnit .nil))
    termStructuralDigest tAdd ≠ termStructuralDigest tSub ∧
    termStructuralDigest tPhi0 ≠ termStructuralDigest tPhi1 ∧
    termStructuralDigest tPar0 ≠ termStructuralDigest tPar1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply mt (congrArg (fun d : Digest256 => d.w0.toNat)) <;> decide +kernel

end Aurora.OS
end
