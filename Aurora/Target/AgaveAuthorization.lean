module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveGuards
public import Aurora.Target.AgaveBytes

/-! Exact interpretation of the Agave v1 checks on the original serialized
input. In particular the `UInt64` increments must be successors in `Nat`. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

/-- Boolean branch conditions as independent word equations, before the
key comparisons and non-wrapping counter checks are combined. -/
theorem VaultCheck.test_iff (b : ByteArray) (g : VaultCheck) :
    g.test b = true ↔
    match g with
    | .word o v => loadLE64 b o.toNat 8 = sx32 v
    | .masked o m v => loadLE64 b o.toNat 8 &&& m.toUInt64 = sx32 v
    | .difference x y d => loadLE64 b x.toNat 8 - loadLE64 b y.toNat 8 = sx32 d
    | .nonzero o => loadLE64 b o.toNat 8 ≠ 0 := by
  cases g <;> simp [VaultCheck.test]

private theorem delta_zero (x y : UInt64) : x - y = 0 ↔ x = y := by
  rw [← UInt64.toNat_inj, UInt64.toNat_sub, ← UInt64.toNat_inj (a := x) (b := y)]
  have := x.toNat_lt
  have := y.toNat_lt
  change (_ = 0) ↔ _
  omega

private theorem delta_one (x y : UInt64) :
    (x - y = 1 ∧ x ≠ 0) ↔ x.toNat = y.toNat + 1 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_sub, Ne, ← UInt64.toNat_inj]
  have := x.toNat_lt
  have := y.toNat_lt
  change (_ = 1 ∧ ¬ x.toNat = 0) ↔ _
  omega

private theorem sameKey_words (b : ByteArray) (x y : UInt16) :
    (sameKey x y).all (VaultCheck.test b) = true ↔
    loadLE64 b x.toNat 8 = loadLE64 b y.toNat 8 ∧
    loadLE64 b (x+8).toNat 8 = loadLE64 b (y+8).toNat 8 ∧
    loadLE64 b (x+16).toNat 8 = loadLE64 b (y+16).toNat 8 ∧
    loadLE64 b (x+24).toNat 8 = loadLE64 b (y+24).toNat 8 := by
  simp only [sameKey, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    VaultCheck.test_iff, show sx32 0 = 0 by decide, delta_zero]

private theorem bindings_iff (b : ByteArray) (hb : 31280 ≤ b.size) :
    vaultBindings.all (VaultCheck.test b) = true ↔
    b.extract 48 80 = b.extract 31248 31280 ∧
    b.extract 144 176 = b.extract 10464 10496 ∧
    b.extract 176 208 = b.extract 20800 20832 ∧
    b.extract 96 128 = b.extract 31136 31168 ∧
    (loadLE64 b 31200 8).toNat = (loadLE64 b 128 8).toNat + 1 ∧
    (loadLE64 b 31208 8).toNat = (loadLE64 b 136 8).toNat + 1 := by
  simp only [vaultBindings, List.all_append, Bool.and_eq_true, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [sameKey_words]
    exact words4_iff_bytes32 b 48 31248 (by omega) hb
  · rw [sameKey_words]
    exact words4_iff_bytes32 b 144 10464 (by omega) (by omega)
  · rw [sameKey_words]
    exact words4_iff_bytes32 b 176 20800 (by omega) (by omega)
  · rw [sameKey_words]
    exact words4_iff_bytes32 b 96 31136 (by omega) (by omega)
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      VaultCheck.test_iff,
      show sx32 1 = 1 by decide]
    rw [← and_assoc, delta_one, delta_one]
    rfl

/-- The first account is writable and non-executable. The authority signs.
All three records must be first occurrences. The owner is compared to the
actual trailing program id, and both transaction keys to vault data. -/
theorem vaultAuthorized_iff (b : ByteArray) (hb : 31280 ≤ b.size) :
    vaultAuthorized b = true ↔
    loadLE64 b 0 8 = 3 ∧
    (loadLE64 b 8 8 &&& 0xff) = 0xff ∧
    (loadLE64 b 8 8 &&& 0xffff0000) = 0x10000 ∧
    loadLE64 b 88 8 = 112 ∧
    (loadLE64 b 10456 8 &&& 0xff) = 0xff ∧
    loadLE64 b 10536 8 = 0 ∧
    (loadLE64 b 20792 8 &&& 0xff) = 0xff ∧
    loadLE64 b 20872 8 = 0 ∧
    loadLE64 b 31128 8 = 112 ∧
    (loadLE64 b 10456 8 &&& 0xff00) = 0x100 ∧
    b.extract 48 80 = b.extract 31248 31280 ∧
    b.extract 144 176 = b.extract 10464 10496 ∧
    b.extract 176 208 = b.extract 20800 20832 ∧
    b.extract 96 128 = b.extract 31136 31168 ∧
    (loadLE64 b 31200 8).toNat = (loadLE64 b 128 8).toNat + 1 ∧
    (loadLE64 b 31208 8).toNat = (loadLE64 b 136 8).toNat + 1 := by
  rw [vaultAuthorized, Bool.and_eq_true, bindings_iff b hb]
  simp only [vaultHeaders, vaultSignature, List.all_cons, List.all_nil, Bool.and_true,
    VaultCheck.test_iff, Bool.and_eq_true, and_assoc]
  rfl

theorem vaultAuthorized_bindings (b : ByteArray) (hb : 31280 ≤ b.size)
    (h : vaultAuthorized b = true) :
    b.extract 48 80 = b.extract 31248 31280 ∧
    b.extract 144 176 = b.extract 10464 10496 ∧
    b.extract 176 208 = b.extract 20800 20832 ∧
    b.extract 96 128 = b.extract 31136 31168 ∧
    (loadLE64 b 31200 8).toNat = (loadLE64 b 128 8).toNat + 1 ∧
    (loadLE64 b 31208 8).toNat = (loadLE64 b 136 8).toNat + 1 :=
  (bindings_iff b hb).mp (Bool.and_eq_true _ _ |>.mp h).2

end Aurora.Target.ChainPackage
end
