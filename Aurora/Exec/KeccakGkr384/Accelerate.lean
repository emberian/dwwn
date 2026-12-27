module

public import Aurora.Exec.KeccakGkr384.Reduction
import all Aurora.Exec.KeccakGkr384.Batch

/-!
# Sharing one Keccak prefix and one equality factor per permutation

The proof-facing columns address the Boolean cube. The array sender reads
the same cells in integer order. Low bits select the prepared permutation
and high bits select the state position. Only the temporary columns for
the current layer survive until the sumcheck fold.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit

variable {n p : Nat}

private theorem jointIndex (y : Cube (n+p)) :
    toNatBits y = toNatBits (instances (n := n) y) +
      2^p * toNatBits (positions (p := p) y) := by
  induction p with
  | zero =>
    have h : positions (p := 0) y = y := by
      funext i
      simp only [positions, Nat.zero_add]
      rfl
    rw [h, Nat.pow_zero, Nat.one_mul]
    exact (Nat.zero_add _).symm
  | succ p ih =>
    have step {m : Nat} (b : Bool) (z : Cube m) :
        toNatBits (consFin b z) = (if b then 1 else 0) + 2 * toNatBits z := rfl
    rw [← consFin_eta y, low_cons, high_cons, step, step, ih, Nat.pow_succ,
      Nat.mul_add, Nat.mul_comm (2^p) 2, Nat.mul_assoc, Nat.add_assoc]

private theorem packByIndex (f : Cube n → W) (g : Nat → W)
    (h : ∀ y, g (toNatBits y) = f y) :
    (Array.ofFn fun j : Fin (2^n) => g j.val) = ColumnArrays.packOne f := by
  unfold ColumnArrays.packOne
  apply congrArg Array.ofFn
  funext j
  obtain ⟨y,hy⟩ := cubeIndex_surjective (m := n) j.val j.isLt
  change toNatBits y = j.val at hy
  simp only [← hy, h, testBitNat_toNatBits, dite_eq_left (Fin.isLt _)]

private theorem packed_get {α : Type} (f : Cube n → α) (d : α) (y : Cube n) :
    (Array.ofFn fun j : Fin (2^n) => f (fun k => testBitNat j.val k.val))[toNatBits y]?.getD d =
      f y := by
  simp only [Array.getElem?_ofFn, dite_eq_left (toNatBits_lt_two_pow y),
    Option.getD_some, testBitNat_toNatBits, dite_eq_left (Fin.isLt _)]

private theorem splitIndex (y : Cube (n+p)) :
    toNatBits y % 2^p = toNatBits (instances (n := n) y) ∧
    toNatBits y / 2^p = toNatBits (positions (p := p) y) := by
  have h := toNatBits_lt_two_pow (instances (n := n) (p := p) y)
  rw [jointIndex (n := n) (p := p), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Force permutation evaluation before the inner bit loop. -/
@[expose] def preparedCells (s : Batch p) : Array (Array UInt64) :=
  Array.ofFn fun j : Fin (2^p) => preparedLanes (s (fun k => testBitNat j.val k.val))

@[expose] def cellAt (width : Nat) (rc : UInt64) (a : Array (Array UInt64)) (i : Nat) :
    Words W :=
  readRound (a[i % width]?.getD #[]) rc (i / width)

private theorem cells_exact (rc : UInt64) (s : Batch p) (y : Cube (11+p)) :
    cellAt (2^p) rc (preparedCells s) (toNatBits y) = roundCells rc s y := by
  obtain ⟨lo,hi⟩ := splitIndex (n := 11) (p := p) y
  simp only [cellAt, preparedCells, lo, hi]
  rw [packed_get (fun j => preparedLanes (s j))]
  rfl

/-- Precompute only the two factors. This takes 2^p + 2048 entries. -/
@[expose] def preparedWeights (w : Weights p) : Array W × Array W :=
  (ColumnArrays.packOne (eqBasis gf192RingModel w.perm), ColumnArrays.packOne w.bit)

@[expose] def weightAt (width : Nat) (a : Array W × Array W) (i : Nat) : W :=
  gf192RingModel.mul (a.1[i % width]?.getD gf192Zero) (a.2[i / width]?.getD gf192Zero)

private theorem weights_exact (w : Weights p) (y : Cube (11+p)) :
    weightAt (2^p) (preparedWeights w) (toNatBits y) = w.table y := by
  obtain ⟨lo,hi⟩ := splitIndex (n := 11) (p := p) y
  simp only [weightAt, preparedWeights, lo, hi, ColumnArrays.packOne, packed_get, Weights.table]

@[expose] def roundArrays (rc : UInt64) (s : Batch p) (w : Weights p) : ColumnArrays W :=
  let weight := preparedWeights w
  let cell := preparedCells s
  let width := 2^p
  let rows := Array.ofFn fun i : Fin (2^(11+p)) => cellAt width rc cell i.val
  ⟨Array.ofFn (fun i : Fin (2^(11+p)) => weightAt width weight i.val),
    rows.map Prod.fst, rows.map (fun t => t.2.1), rows.map (fun t => t.2.2)⟩

theorem roundArrays_exact (rc : UInt64) (s : Batch p) (w : Weights p) :
    roundArrays rc s w = ColumnArrays.pack (roundColumns rc s w) := by
  have proj (k : Words W → W) :
      (Array.ofFn fun i : Fin (2^(11+p)) => cellAt (2^p) rc (preparedCells s) i.val).map k =
        ColumnArrays.packOne (fun y : Cube (11+p) => k (roundCells rc s y)) := by
    rw [Array.map_ofFn]
    exact packByIndex _ (fun i => k (cellAt (2^p) rc (preparedCells s) i))
      fun y => congrArg k (cells_exact ..)
  simp only [roundArrays, ColumnArrays.pack, roundColumns, proj,
    packByIndex w.table (weightAt (2^p) (preparedWeights w)) (weights_exact w)]

@[expose] def proveRound (seed : Digest384) (rc : UInt64) (s : Batch p) (w : Weights p) :
    LayerProof :=
  proveLayer seed (roundColumns rc s w)

@[expose] def proveRoundArray (seed : Digest384) (rc : UInt64) (s : Batch p) (w : Weights p) :
    LayerProof :=
  sendLayerArray (11+p) seed (roundArrays rc s w)

@[csimp] theorem proveRound_eq : @proveRound = @proveRoundArray := by
  funext p seed rc s w
  rw [proveRoundArray, roundArrays_exact, proveRound, proveLayer_csimp]
  rfl

end Aurora.Exec.KeccakGkr384
end
