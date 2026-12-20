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

/-- Both literal encoders return the same singleton word. The ring distinguishes them. -/
theorem exprStructuralDigest_distinguishes_regime :
    let a := @Expr.litAlg stdAlgSig [] [] .pub StdRegime.gf2 false .nil
    let b := @Expr.litAlg stdAlgSig [] [] .pub StdRegime.gf2_64 GF2_64.zero .nil
    exprStructuralDigest a ≠ exprStructuralDigest b := by
  dsimp only
  apply mt (congrArg (fun d : Digest256 => d.w0.toNat))
  decide +kernel

/-- Even a body that ignores the challenge commits to its regime and codec. -/
theorem termStructuralDigest_distinguishes_squeeze :
    let t := fun (r : StdRegime) =>
      (Term.squeezeChallenge r (pMid := 1) (by decide) ⟨stdAlgSig.challengeCodec r, rfl⟩
        (.ret (Nat.le_refl 1) (.litUnit .nil)) : Term stdAlgSig [] [] 0 1 .unit .pub)
    termStructuralDigest (t .gf2) ≠ termStructuralDigest (t .gf2_64) := by
  dsimp only
  apply mt (congrArg (fun d : Digest256 => d.w0.toNat))
  decide +kernel

end Aurora.OS
end
