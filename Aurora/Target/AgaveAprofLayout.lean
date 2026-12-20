module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-! Byte offsets shared by the vault APRF codec and the sBPF wire loader. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

@[expose] def agaveAprofBytes : Nat := 1812

namespace Aprof

/-- Each directory entry contains the tag offset, tag number, first
destination slot and number of payload words. -/
@[expose] def directory : List (Nat × UInt8 × Nat × Nat) :=
  [(10,2,2,4), (45,3,6,4), (80,4,10,12), (179,5,22,9), (254,6,32,136), (1345,7,168,58)]

theorem directory_bounds : ∀ row ∈ directory,
    row.1 + 3 + 8 * row.2.2.2 ≤ agaveAprofBytes ∧
    row.2.2.1 + row.2.2.2 ≤ 226 ∧ 8 * row.2.2.2 < 2^16 := by decide

end Aprof
end Aurora.Target.ChainPackage
end
