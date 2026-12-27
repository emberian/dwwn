module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGate
public import Aurora.Proof.OcpMxfp4AndTopK

set_option autoImplicit false

public section

namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Exec.OpenHypergraph Aurora.Proof.MBP Aurora.Proof.OcpMxfp4AndTopK

/-! ## Integer coordinates of the MXFP4 optic

An E2M1 lane is half its decoded integer. The shared E8M0 scale
contributes a further factor of 2^(byte - 127) (OCP MX v1.0 §§5.3.3,
5.4.1). Thus both Catgrad boundaries use units of 2⁻¹²⁸ and the
contraction uses units of 2⁻²⁵⁶. Validation excludes NaN scales.
-/

@[expose] def mxScaledBlock (x : OcpMxBlock17) : List Int :=
  let scale : Int := 2 ^ x.scale.toNat
  List.ofFn fun i : Fin 32 => ocpDecodeTwiceE2M1 (x.nibble i) * scale

@[expose] def mxLanes (xs : Array OcpMxBlock17) : List Int :=
  xs.toList.flatMap mxScaledBlock

theorem length_mxLanes (xs : Array OcpMxBlock17) :
    (mxLanes xs).length = xs.size * 32 := by
  simp only [mxLanes, List.length_flatMap, mxScaledBlock, List.length_ofFn,
    List.map_const', List.sum_replicate_nat, Array.length_toList]

private theorem dot_scaled_ofFn {n : Nat} (x w : Fin n → Int) (a b : Int) :
    hgDot intRingModel (List.ofFn fun i => x i * a) (List.ofFn fun i => w i * b) =
      Fin.foldr n (fun i acc => x i * w i + acc) 0 * (a * b) := by
  induction n with
  | zero => rw [List.ofFn_zero, List.ofFn_zero, Fin.foldr_zero, Int.zero_mul] <;> rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.foldr_succ, Int.add_mul]
    have head : x 0 * a * (w 0 * b) = x 0 * w 0 * (a * b) :=
      intRingModel.mul_four_interchange (x 0) a (w 0) b
    change x 0 * a * (w 0 * b) + hgDot intRingModel
      (List.ofFn fun i : Fin n => x i.succ * a)
      (List.ofFn fun i : Fin n => w i.succ * b) = _
    rw [head, ih (fun i => x i.succ) (fun i => w i.succ)]

/-- The scale can be taken out of the 32 products before reduction,
as in the per-block contraction of OCP MX v1.0 §6.1. -/
theorem mxScaledBlock_dot (x w : OcpMxBlock17) :
    hgDot intRingModel (mxScaledBlock x) (mxScaledBlock w) =
      dot32Unscaled x w * 2 ^ (x.scale.toNat + w.scale.toNat) := by
  rw [Int.pow_add]
  exact dot_scaled_ofFn (fun i => ocpDecodeTwiceE2M1 (x.nibble i))
    (fun i => ocpDecodeTwiceE2M1 (w.nibble i)) (2 ^ x.scale.toNat) (2 ^ w.scale.toNat)

/-- Split at any aligned block boundary, even for a non-scalar cotangent. -/
theorem hgDot_append {R : Type} (C : CommRingModel R) (xs ws ys zs : List R)
    (h : xs.length = ws.length) :
    hgDot C (xs ++ ys) (ws ++ zs) = C.add (hgDot C xs ws) (hgDot C ys zs) := by
  have addTail (ps : List R) (v : R) :
      ps.foldr C.add v = C.add (ps.foldr C.add C.zero) v := by
    induction ps with
    | nil => exact (C.zero_add _).symm
    | cons p ps ih => rw [List.foldr_cons, List.foldr_cons, ih, C.add_assoc]
  unfold hgDot
  rw [List.zipWith_append h, List.foldr_append]
  exact addTail _ _

private theorem dot_blocks (xs ws : List OcpMxBlock17) (acc : Int) :
    (List.zipWith blockProduct xs ws).foldl
      (fun a p => a + p.coeff * 2 ^ (p.offset - 0)) acc =
    acc + hgDot intRingModel (xs.flatMap mxScaledBlock) (ws.flatMap mxScaledBlock) := by
  induction xs generalizing ws acc with
  | nil => exact (Int.add_zero acc).symm
  | cons x xs ih =>
    cases ws with
    | nil =>
      rw [List.zipWith_nil_right, List.foldl_nil, List.flatMap_nil, hgDot,
        List.zipWith_nil_right, List.foldr_nil]
      exact (Int.add_zero acc).symm
    | cons w ws =>
      have h : (mxScaledBlock x).length = (mxScaledBlock w).length := by
        simp only [mxScaledBlock, List.length_ofFn]
      rw [List.zipWith_cons_cons, List.foldl_cons, ih, List.flatMap_cons, List.flatMap_cons,
        hgDot_append intRingModel _ _ _ _ h, mxScaledBlock_dot, Int.add_assoc] <;> rfl

/-- The full contraction has exactly the validated dyadic numerator. -/
theorem exactDyadicDot_mxLanes (xs ws : Array OcpMxBlock17) (ok : validBlocks xs ws = true) :
    exactDyadicDot xs ws = some (hgDot intRingModel (mxLanes xs) (mxLanes ws)) := by
  rw [exactDyadicDot, ite_eq_left ok, exactDyadicDotVal, alignedSum, ← Array.foldl_toList,
    products, Array.toList_zipWith, dot_blocks, Int.zero_add] <;> rfl

/-- The checked fast or fallback result rounds the complete Catgrad dot
once. The optic acts on its integer inputs before that final rounding. -/
theorem mxDot_iff (xs ws : Array OcpMxBlock17) (bits : UInt16) :
    dotWithFallback xs ws = some bits ↔ validBlocks xs ws = true ∧
      Bf16Rne (hgDot intRingModel (mxLanes xs) (mxLanes ws)) bits := by
  rw [dotWithFallback_iff]
  by_cases ok : validBlocks xs ws = true
  · rw [exactDyadicDot_mxLanes xs ws ok]
    simp only [Option.some.injEq, exists_eq_left', ok, true_and]
  · simp [exactDyadicDot, ok]

/-- Explicit NaN-scale and length-mismatch rejection converse for `dotWithFallback`:
even when every E2M1 mantissa nibble is zero, an `E8M0` NaN scale (`255`) on either `xs` or `ws`
forces `dotWithFallback xs ws = none`. -/
theorem mxDot_eq_none_iff (xs ws : Array OcpMxBlock17) :
    dotWithFallback xs ws = none ↔ xs.size ≠ ws.size ∨
      (∃ x ∈ xs, x.scale = 255) ∨ (∃ w ∈ ws, w.scale = 255) := by
  rw [dotWithFallback_eq_roundRef, Option.map_eq_none_iff, exactDyadicDot_eq_none_iff]

end Aurora.Exec.CatgradMosaicMxfp4

end
