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

theorem termStructuralDigest_distinguishes_bridge :
    let t := fun (r s : StdRegime) =>
      (Term.bridgeCut r s .omega .omega ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ .nil
        (.litWord (sec := .pub) 0#1 .nil)
        (.ret (Nat.le_refl 0) (.litUnit (.cons rfl (.cons rfl .nil)))) :
        Term stdAlgSig [] [] 0 0 .unit .pub)
    termStructuralDigest (t .gf2 .gf2) ≠ termStructuralDigest (t .gf2_64 .gf2) ∧
    termStructuralDigest (t .gf2 .gf2) ≠ termStructuralDigest (t .gf2 .gf2_64) := by
  dsimp only
  constructor <;> apply mt (congrArg (fun d : Digest256 => d.w0.toNat)) <;> decide +kernel

end Aurora.OS
end
