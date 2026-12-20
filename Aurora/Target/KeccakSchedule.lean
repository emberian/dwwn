module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-! The Cancun and sBPF emitters traverse the same scalar schedule.
Slots are little-endian UInt64 lanes numbered by x + 5*y. -/
set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.KeccakSchedule

open Aurora.Prelude

@[expose] def roundConstants : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

theorem roundConstants_eq (s : KState) :
    roundConstants.foldl roundS s = keccakF1600 s := by
  simp only [roundConstants, List.foldl_cons, List.foldl_nil, keccakF1600]

/-- Source lane and rotation, indexed by the destination in rhoPiS. -/
@[expose] def rhoPiSchedule : List (Nat × Nat) := [
  (0,0), (6,44), (12,43), (18,21), (24,14),
  (3,28), (9,20), (10,3), (16,45), (22,61),
  (1,1), (7,6), (13,25), (19,8), (20,18),
  (4,27), (5,36), (11,10), (17,15), (23,56),
  (2,62), (8,55), (14,39), (15,41), (21,2)]

@[expose] def lanes (s : KState) : List UInt64 :=
  [s.a00, s.a01, s.a02, s.a03, s.a04, s.a05, s.a06, s.a07, s.a08, s.a09,
   s.a10, s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19,
   s.a20, s.a21, s.a22, s.a23, s.a24]

theorem rhoPiSchedule_eq (s : KState) :
    rhoPiSchedule.map (fun (i, k) =>
      let x := (lanes s)[i]?.getD 0
      if k = 0 then x else rotl64 x (UInt64.ofNat k) (UInt64.ofNat (64 - k))) =
      lanes (rhoPiS s) := by rfl

end Aurora.Target.ChainPackage.KeccakSchedule
end
