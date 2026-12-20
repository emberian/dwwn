module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec

/-! # Register widths for the shared polynomial scratch pool

Reserve the full Cartesian product before combining terms. The pool
advances by the number of surviving terms after coefficient cancellation.
The capacity check is done in the promoted type, before narrowing.
-/
public section

namespace Aurora.MicroKernel.AuroracMicro.C99

open Aurora.Core.Judge

@[expose] def poolEnd (off x y : UInt16) (product : Bool) : UInt32 :=
  off.toUInt32 + if product then x.toUInt32 * y.toUInt32 else x.toUInt32 + y.toUInt32

theorem poolEnd_exact (off x y : UInt16) (product : Bool)
    (ho : off.toNat ≤ 1024) (hx : x.toNat ≤ 1024) (hy : y.toNat ≤ 1024) :
    (poolEnd off x y product).toNat =
      off.toNat + (if product then x.toNat * y.toNat else x.toNat + y.toNat) := by
  have bound := Nat.mul_le_mul hx hy
  cases product <;>
    simp only [poolEnd, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_add, UInt32.toNat_mul,
      UInt16.toNat_toUInt32] <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[expose] def reserve (off : UInt16) (x y : Nat) (product : Bool) : Bool :=
  decide (off.toNat ≤ 1024 ∧ x ≤ 1024 ∧ y ≤ 1024) &&
  decide ((poolEnd off x.toUInt16 y.toUInt16 product).toNat ≤ 1024)

theorem reserve_iff (off : UInt16) (x y : Nat) (product : Bool) :
    reserve off x y product = true ↔
      (off.toNat ≤ 1024 ∧ x ≤ 1024 ∧ y ≤ 1024) ∧
      off.toNat + (if product then x * y else x + y) ≤ 1024 := by
  simp only [reserve, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  rintro ⟨ho, hx, hy⟩
  have ex : x.toUInt16.toNat = x := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
  have ey : y.toUInt16.toNat = y := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
  rw [poolEnd_exact _ _ _ _ ho (ex.symm ▸ hx) (ey.symm ▸ hy), ex, ey]

@[expose] def advance (off : UInt16) (n : Nat) : Option UInt16 :=
  if off.toNat + n ≤ 1024 then some (off + n.toUInt16) else none

theorem advance_exact {off next : UInt16} {n : Nat} (ok : advance off n = some next) :
    next.toNat = off.toNat + n ∧ next.toNat ≤ 1024 := by
  unfold advance at ok
  split at ok
  · rename_i bound
    cases Option.some.inj ok
    have en : n.toUInt16.toNat = n := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
    rw [UInt16.toNat_add, en, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, bound⟩
  · cases ok

@[expose] def atom (i : Nat) : Option PrimPoly :=
  if i < 1024 then some [(1, [.bvar i.toUInt16.toNat])] else none

theorem atom_exact {i : Nat} (h : i < 1024) : atom i = some [(1, [.bvar i])] := by
  have hi : i.toUInt16.toNat = i := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
  rw [atom, ite_eq_left h, hi]

@[expose] def degreeFits (x y : Nat) : Bool :=
  decide (x ≤ 16 ∧ y ≤ 16) && decide (x.toUInt8.toNat + y.toUInt8.toNat ≤ 16)

theorem degreeFits_iff (x y : Nat) : degreeFits x y = true ↔ x + y ≤ 16 := by
  simp only [degreeFits, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : x ≤ 16 ∧ y ≤ 16
  · have ex : x.toUInt8.toNat = x := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    have ey : y.toUInt8.toNat = y := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp only [ex, ey, h, true_and]
  · omega

theorem pool_boundaries :
    reserve 0 256 256 true = false ∧ reserve 0 32 32 true = true ∧
    reserve 1 32 32 true = false ∧ degreeFits 8 8 = true ∧ degreeFits 8 9 = false ∧
    advance 1023 1 = some 1024 ∧ advance 1024 1 = none := by decide

end Aurora.MicroKernel.AuroracMicro.C99
end
