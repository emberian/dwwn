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

/-- Changing only the expected Boolean changes both the pending cut and its digest. -/
theorem termStructuralDigest_distinguishes_parkCut :
    let parked := fun b => (Term.parkCut 0 0 0 .bool (some b) none (Nat.le_refl 0)
      (.litUnit .nil) : Term stdAlgSig [] [] 0 0 (.coCut .unit .bool) .pub)
    termStructuralDigest (parked true) ≠ termStructuralDigest (parked false) := by
  dsimp only
  apply mt (congrArg (fun d : Digest256 => d.w0.toNat))
  decide +kernel

/-- The demand type remains visible with no plug. An explicitly empty word
contract also remains distinct from no contract. -/
theorem termStructuralDigest_distinguishes_demand :
    let parked := fun (d : Ty stdAlgSig) words =>
      (Term.parkCut 0 0 0 d none words (Nat.le_refl 0) (.litUnit .nil) :
        Term stdAlgSig [] [] 0 0 (.coCut .unit d) .pub)
    termStructuralDigest (parked .bool none) ≠ termStructuralDigest (parked .unit none) ∧
    termStructuralDigest (parked .bool none) ≠ termStructuralDigest (parked .bool (some [])) := by
  dsimp only
  constructor <;> apply mt (congrArg (fun d : Digest256 => d.w0.toNat)) <;> decide +kernel

/-- The original one-word slot encoding would erase the high limb. -/
theorem termStructuralDigest_distinguishes_high_limb :
    let parked := fun slot => (Term.parkCut slot 0 0 .bool none none (Nat.le_refl 0)
      (.litUnit .nil) : Term stdAlgSig [] [] 0 0 (.coCut .unit .bool) .pub)
    termStructuralDigest (parked 0) ≠ termStructuralDigest (parked (2^64)) := by
  dsimp only
  apply mt (congrArg (fun d : Digest256 => d.w0.toNat))
  decide +kernel

end Aurora.OS
end
