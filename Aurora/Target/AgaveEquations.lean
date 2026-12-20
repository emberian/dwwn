module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveVault

/-! Exact arithmetic statement of the deployed vault example, without any
precomputed verdict or assumptions about the supplied proof or root bytes. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Mounts.SvmMount Aurora.Target.Receiver

private theorem diff_zero (x y : UInt64) : x + -y = 0 ↔ x = y := by
  rw [← UInt64.sub_eq_add_neg, ← UInt64.toNat_inj, UInt64.toNat_sub,
    ← UInt64.toNat_inj (a := x) (b := y)]
  have := x.toNat_lt
  have := y.toNat_lt
  change (_ = 0) ↔ _
  omega

private theorem diff_eq (x y z : UInt64) : x + -y = z ↔ x = y + z := by
  constructor
  · intro h
    rw [← h, ← UInt64.add_assoc, UInt64.add_comm y x, UInt64.add_assoc,
      (diff_zero y y).mpr rfl, UInt64.add_zero]
  · intro h
    rw [h, UInt64.add_comm y z, UInt64.add_assoc, (diff_zero y y).mpr rfl, UInt64.add_zero]

private theorem eval_words (o0 o1 o2 o3 n0 n1 n2 n3 epoch cursor a b c d : UInt64) :
    (evalVProg u64RingModel [o0,o1,o2,o3,n0,n1,n2,n3,epoch,cursor,a,b,c,d] vaultVops).2 = true ↔
      c = a*b ∧ d = 3*a + 5*b ∧ n0 = o0+a ∧ n1 = o1+b ∧ n2 = o2+c ∧ n3 = o3+d := by
  simp only [evalVProg, vaultVops, productFoldVops, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.foldl_cons, List.foldl_nil, evalVOp, vTapeGet, List.getElem?_cons_succ, List.getElem?_cons_zero]
  change ((((((true && decide (a*b + -c = 0)) && decide ((3*a + 5*b) + -d = 0)) &&
    decide (n0 + -o0 + -a = 0)) && decide (n1 + -o1 + -b = 0)) &&
    decide (n2 + -o2 + -c = 0)) && decide (n3 + -o3 + -d = 0)) = true ↔ _
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, diff_eq, UInt64.add_zero, and_assoc]
  exact and_congr eq_comm (and_congr eq_comm Iff.rfl)

/-- All four transitions are bound to the same four proof words that the
product and affine gates check. Arithmetic wraps in each 64-bit limb.
Epoch, cursor, authorization and old-root equality are separate ABI guards. -/
theorem vaultProofOk_iff (b : ByteArray) :
    vaultProofOk vaultVops b = true ↔
      let a := loadLE64 b 31216 8
      let p := loadLE64 b 31224 8
      let c := loadLE64 b 31232 8
      let d := loadLE64 b 31240 8
      c = a*p ∧ d = 3*a + 5*p ∧
      loadLE64 b 31168 8 = loadLE64 b 31136 8 + a ∧
      loadLE64 b 31176 8 = loadLE64 b 31144 8 + p ∧
      loadLE64 b 31184 8 = loadLE64 b 31152 8 + c ∧
      loadLE64 b 31192 8 = loadLE64 b 31160 8 + d := by
  unfold vaultProofOk
  simp only [vaultInputWords, VaultLive.readWordsFrom, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, eval_words]

end Aurora.Target.ChainPackage
end
