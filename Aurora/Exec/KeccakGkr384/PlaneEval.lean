module

public import Aurora.Exec.KeccakGkr384
public import Aurora.Exec.KeccakGkr384.Binding
import all Aurora.Exec.KeccakGkr384.Finish
import all Aurora.Proof.JaggedLayout
public import Aurora.Proof.JaggedPcsReduction

/-!
# Evaluating a bit opening from packed coefficient planes

The order in the private bank is permutation, then packed position. The
opening protocol collects a column for each position. Its 192 entries
evaluate the binary coefficients at the permutation point. Evaluating
the remaining eleven coordinates recovers the requested bit opening.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedPcsReduction (rowBasis mle_eq_range)

variable {p : Nat}
local notation "F" => gf192RingModel

@[expose] def permWeights (q : Point p) : List W :=
  List.ofFn fun j : Fin (2^p) => rowBasis F q j.val

theorem permWeights_length (q : Point p) : (permWeights q).length = 2^p := List.length_ofFn

@[expose] def bankRecords (p start : Nat) (priv : Array W) : Records p :=
  fun j => Array.ofFn fun k : Fin 17 => priv[start + 17*cubeIndex j + k.val]?.getD gf192Zero

theorem bankRecords_size (start : Nat) (priv : Array W) (j : Cube p) :
    (bankRecords p start priv j).size = 17 := Array.size_ofFn

theorem bankRecords_get (start : Nat) (priv : Array W) (j : Cube p) (k : Nat) (hk : k < 17) :
    (bankRecords p start priv j)[k]?.getD gf192Zero =
      priv[start + 17*cubeIndex j + k]?.getD gf192Zero := by
  rw [bankRecords, Array.getElem?_ofFn, dite_eq_left hk]
  rfl

private theorem planes_range (w x : Nat → W) (i n : Nat) :
    planes (List.ofFn fun j : Fin n => (w j.val, x j.val)) i =
      sumRange F (fun j => (F).mul (w j) (cellBit (x j) i)) n := by
  induction n generalizing w x with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, planes, sumRange_succ_front]
    exact congrArg ((F).add _) (ih (fun j => w (j+1)) (fun j => x (j+1)))

private theorem column_cells (start : Nat) (priv : Array W) (q : Point p) (k : Fin 17) :
    wireCells (slotPorts start (permWeights q) k) priv =
      List.ofFn fun j : Fin (2^p) =>
        (rowBasis F q j.val, priv[start + 17*j.val + k.val]?.getD gf192Zero) := by
  apply List.ext_getElem?
  intro j
  have len : (wireCells (slotPorts start (permWeights q) k) priv).length = 2^p := by
    rw [wireCells, List.length_map, slotPorts, List.length_ofFn, permWeights_length]
  by_cases h : j < 2^p
  · rw [List.getElem?_eq_getElem (by rwa [len]),
      List.getElem?_eq_getElem (by rwa [List.length_ofFn])]
    have val (a : List W) (t : Fin a.length) : a[t] = a[t.val] := rfl
    simp only [wireCells, List.getElem_map, slotPorts, List.getElem_ofFn,
      val, permWeights]
  · rw [List.getElem?_eq_none (by rw [len]; omega),
      List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]

theorem honestPlanes_cube (start : Nat) (priv : Array W) (q : Point p) (k : Fin 17) (i : Nat) :
    honestPlanes start (permWeights q) priv k i =
      cubeSum1 F (fun j : Cube p => (F).mul (eqBasis F q j)
        (cellBit (priv[start + 17*cubeIndex j + k.val]?.getD gf192Zero) i)) := by
  rw [honestPlanes, column_cells, planes_range (rowBasis F q)
    (fun j => priv[start + 17*j + k.val]?.getD gf192Zero) i (2^p),
    ← mle_eq_range F (fun j => cellBit (priv[start + 17*j + k.val]?.getD gf192Zero) i) q,
    mle_eq_cubeSum1]

/-- The last 64 input bits share slot eight with the first 128 output bits.
No coordinates at or above 1600 in either 11-bit cube select a coefficient. -/
@[expose] def planeBit (fs : PlaneBatch) (out : Bool) (i : Nat) : W :=
  if h : i < 1600 then
    let t := (if out then 1600 else 0) + i
    fs ⟨t/192, by unfold t; split <;> omega⟩ (t%192)
  else gf192Zero

@[expose] def planeEval (fs : PlaneBatch) (out : Bool) (u : Point 11) : W :=
  mle F (fun i => planeBit fs out (cubeIndex i)) u

private theorem planeBit_exact (start : Nat) (priv : Array W) (out : Bool) (q : Point p)
    (fs : PlaneBatch) (heq : ∀ k, ∀ i < 192, fs k i = honestPlanes start (permWeights q) priv k i)
    (i : Nat) :
    planeBit fs out i = cubeSum1 F (fun j =>
      (F).mul (eqBasis F q j) (boundaryBit (bankRecords p start priv) out j i)) := by
  by_cases h : i < 1600
  · rw [planeBit, dite_eq_left h]
    dsimp only
    rw [heq _ _ (Nat.mod_lt _ (by decide)), honestPlanes_cube]
    apply congrArg (cubeSum1 F)
    funext j
    rw [boundaryBit, ite_eq_left h, packedBit_cell, bankRecords_get _ _ _ _ (by split <;> omega)]
  · simp only [planeBit, dite_eq_right h, boundaryBit, ite_eq_right h, cube_const]

private theorem weighted_exchange {n : Nat} (q : Point p) (u : Point n)
    (f : Cube p → Cube n → W) :
    mle F (fun i => cubeSum1 F (fun j => (F).mul (eqBasis F q j) (f j i))) u =
      cubeSum1 F (fun j => (F).mul (eqBasis F q j)
        (cubeSum1 F (fun i => (F).mul (eqBasis F u i) (f j i)))) := by
  simp only [mle_eq_cubeSum1, mul_cubeSum1]
  rw [cube_exchange F (fun i j => (F).mul (eqBasis F u i)
    ((F).mul (eqBasis F q j) (f j i)))]
  apply congrArg (cubeSum1 F)
  funext j
  apply congrArg (cubeSum1 F)
  funext i
  rw [← (F).mul_assoc, (F).mul_comm (eqBasis F u i), (F).mul_assoc]

theorem planeEval_exact (start : Nat) (priv : Array W) (out : Bool) (q : Point p) (u : Point 11)
    (fs : PlaneBatch) (heq : ∀ k, ∀ i < 192, fs k i = honestPlanes start (permWeights q) priv k i) :
    planeEval fs out u = bitEval (bankRecords p start priv) out q u := by
  simp only [planeEval, planeBit_exact start priv out q fs heq]
  exact weighted_exchange q u (fun j i => boundaryBit (bankRecords p start priv) out j (cubeIndex i))

theorem planeEval_honest (start : Nat) (priv : Array W) (out : Bool) (q : Point p) (u : Point 11) :
    planeEval (honestPlanes start (permWeights q) priv) out u =
      bitEval (bankRecords p start priv) out q u :=
  planeEval_exact start priv out q u _ fun _ _ _ => rfl

end Aurora.Exec.KeccakGkr384
end
