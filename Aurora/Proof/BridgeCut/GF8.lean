module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.BridgeCut.TracePacking

public section

namespace Aurora.Proof.BridgeCut

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ### Closed example in GF(2)[u]/(u³ + u + 1) -/

namespace GF8

/-- Little-endian coefficients of 1, u and u². -/
@[expose] def add (x y : Fin 8) : Fin 8 :=
  let bit := fun d => (x.val / d + y.val / d) % 2
  ⟨(bit 1 + 2 * bit 2 + 4 * bit 4) % 8, Nat.mod_lt _ (by decide)⟩

/-- Powers of u are 1, u, u², u+1, u²+u, u²+u+1, u²+1. -/
@[expose] def mul (x y : Fin 8) : Fin 8 :=
  let log : Nat → Nat
    | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | 6 => 4 | 7 => 5 | _ => 6
  if x.val = 0 ∨ y.val = 0 then 0 else
    match (log x.val + log y.val) % 7 with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 7 | _ => 5

-- Check the ternary identities separately. Commutativity then gives the
-- right distributive law without another table of eight cubed cases.
theorem add_assoc : ∀ a b c : Fin 8, add (add a b) c = add a (add b c) := by decide

theorem mul_assoc : ∀ a b c : Fin 8, mul (mul a b) c = mul a (mul b c) := by decide

theorem mul_comm : ∀ a b : Fin 8, mul a b = mul b a := by decide

theorem left_distrib : ∀ a b c : Fin 8, mul a (add b c) = add (mul a b) (mul a c) :=
  by decide

@[expose] def ring : CommRingModel (Fin 8) where
  zero := 0
  one := 1
  add := add
  mul := mul
  neg := id
  add_assoc := add_assoc
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := left_distrib
  right_distrib := by
    intro a b c
    rw [mul_comm (add a b), left_distrib, mul_comm c a, mul_comm c b]

@[expose] def basis : DualBasisBridge (Fin 8) 3 where
  C := ring
  char2 := by decide
  tr := fun x => decide (x.val % 2 = 1)
  tr_zero := rfl
  tr_add := by decide
  primal := fun i => if i.val = 0 then 1 else if i.val = 1 then 2 else 4
  dual := fun i => if i.val = 0 then 1 else if i.val = 1 then 4 else 2
  biorthVal := by decide

@[expose] def field : FiniteChar2FieldModel (Fin 8) where
  dim := 3
  basis := basis
  spans := by decide
  elems := [0, 1, 2, 3, 4, 5, 6, 7]
  nodup := by decide
  cover := by simp only [List.mem_cons, List.not_mem_nil] <;> decide
  domain := by decide
  tr_sq := by decide
  c1 := 1
  tr_c1 := rfl

/-- The trace is the absolute Frobenius sum on all eight elements. -/
theorem trace_formula : ∀ x : Fin 8, ring.ofBool (basis.tr x) =
    add x (add (mul x x) (mul (mul x x) (mul x x))) := by decide

theorem hilbert90_witness :
    (artinSchreierImage field).length = 4 ∧ (traceKernel field).length = 4 ∧
    (∀ z, basis.tr z = false ↔ ∃ t, add (mul t t) t = z) ∧
    (∃ k, traceBits basis 6 k = true) :=
  ⟨by decide, by decide, char2_trace_zero_iff_artin_schreier field,
   dualBasis_nonzero_coordinate basis field.spans 6 (by decide)⟩

end GF8

/-- A false trace claim with a deliberately inconsistent mask commitment.
Only δ = 1 passes, and a false opening fails even at that challenge. -/
theorem GF8.blinded_witness :
    let Z : Fin 1 → Fin 8 := fun _ => 1
    let U : Fin 1 → Fin 8 := fun _ => 0
    let t : Fin 1 → Fin 8 := fun _ => 1
    GF8.basis.tr (Z 0) = true ∧ GF8.mul 1 1 ≠ 0 ∧
    (GF8.field.elems.filter fun d =>
      blindedAccept GF8.field Z U t 1 0 (fun _ => d) (GF8.add 1 d)) = [1] ∧
    blindedAccept GF8.field Z U t 1 0 (fun _ => 1) 1 = false := by
  decide

/-- The low bit of 1 is set, so claiming zero is false. The trace-zero
message still passes on the zero vector. Both protocols bound the entire
accepting set by 64 of the 512 possible field draws. -/
theorem GF8.packing_witness :
    let X : Fin 1 → Fin 8 := fun _ => 1
    let R : Fin 1 → Fin 3 → Fin 8 := fun _ j => if j.val = 0 then 1 else 0
    let Z := packedClaims GF8.field R X 0
    let zeros : Fin 3 → Fin 8 := fun _ => 0
    let draws := challengeSpace GF8.field.elems 3
    0 ≠ unpackedEvaluation GF8.field R X ∧ draws.length = 512 ∧
    bitpackAccept GF8.field Z zeros zeros = true ∧
    bitpackAccept GF8.field Z zeros (fun _ => 1) = false ∧
    (draws.filter (bitpackAccept GF8.field Z zeros)).length ≤ 64 ∧
    (draws.filter fun δ => blindedAccept GF8.field Z zeros zeros 0 1 δ 0).length ≤ 64 := by
  intro X R Z zeros draws
  have bad : 0 ≠ unpackedEvaluation GF8.field R X := by
    dsimp only [X, R]
    decide
  refine ⟨bad, ?_, ?_, ?_, ?_, ?_⟩
  · exact (challengeSpace_length GF8.field.elems 3).trans (by decide)
  · dsimp only [zeros, Z, R, X]
    decide
  · dsimp only [zeros, Z, R, X]
    decide
  · exact frigo_shelat_figure1_soundness GF8.field R X 0 bad zeros _ GF8.field.nodup
  · exact frigo_shelat_figure2_soundness GF8.field R X 0 bad zeros zeros 0 1 (fun _ => 0)

end Aurora.Proof.BridgeCut

end
