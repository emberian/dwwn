module

public import Aurora.Exec.KeccakGkr384.Form
public import Aurora.Exec.CircuitLinear
import all Aurora.Exec.CircuitLinear
import Aurora.Proof.JaggedPcsReduction

/-!
# Moving the three Keccak operand openings to the preceding state

The public column bank scatters the three columns into one array, sharing
coefficients when several shifted parity sums read the same state bit.
The affine offset retains both the complement in χ and the constant in ι.
The eleven coordinates here index a bit within one state. All permutations
in a layer use the same array.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.JaggedRound (cube_add)

namespace Pullback
abbrev C := gf192RingModel
abbrev F := GF192Word

/-- Read a zero-extended table through the private bank. Round operands
encode the public data in their affine offsets. -/
private theorem readForm {m : Nat} (a : SparseAffine F) (x : Nat → F)
    (hx : ∀ i, 2^m ≤ i → x i = gf192Zero) :
    (affineForm m (2^m) #[] a).eval x = evalForm a x := by
  let v := Array.ofFn fun j : Fin (2^m) => x j.val
  have sz : v.size = 2^m := Array.size_ofFn
  have get (j : Nat) : v[j]?.getD gf192Zero = x j := by
    unfold v
    rw [Array.getElem?_ofFn]
    split
    · rfl
    · exact (hx _ (by omega)).symm
  have base := eval_affineForm m #[] v a x (Nat.le_of_eq sz) (fun j _ => (get j).symm)
  rw [sz, SparseAffine.eval_sum] at base
  have ep (l : List (Nat × F)) : (l.map (evalCoeff C #[])).foldr C.add C.zero = C.zero := by
    induction l with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.foldr_cons, ih, evalCoeff, Array.getElem?_eq_none (by simp)]
      exact C.add_zero _ |>.trans (C.mul_zero _)
  have ec : evalCoeff C v = fun t => C.mul t.2 (x t.1) := by
    funext t
    exact congrArg (C.mul _) (get _)
  rw [base, ep, ec, C.zero_add, C.add_comm]
  rfl

/-- ColumnBank stores one linear coefficient at each little-endian
address. On a full cube its WHIR evaluation agrees with the dot product. -/
private theorem bankDot {m : Nat} (a : ColumnBank.Acc) (x : Nat → F)
    (sz : a.2.size = 2^m) :
    (ColumnBank.emit m a).eval x = C.add a.1
      (cubeSum1 C (fun y : Fin m → Bool => C.mul (a.2[cubeIndex y]?.getD gf192Zero)
        (x (cubeIndex y)))) := by
  let val := fun i => C.mul (a.2[i]?.getD gf192Zero) (x i)
  have partialSum (n : Nat) (hn : n ≤ 2^m) :
      Scaled.total (ColumnBank.weights m a.2 n) x = sumRange C val n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ColumnBank.total_step, Lin.mle_point m n x hn, ih (Nat.le_of_succ_le hn), sumRange]
  change C.add a.1 (Scaled.total (ColumnBank.weights m a.2 a.2.size) x) =
    C.add a.1 (cubeSum1 C (fun y : Fin m → Bool => val (toNatBits y)))
  rw [sz, partialSum _ (Nat.le_refl _), Aurora.Proof.JaggedPcsReduction.cubeSum1_eq_range]

@[expose] def scatter {m : Nat} (rows : Nat → GateRow F) (u : Fin m → F)
    (beta : F) : ColumnBank.Acc :=
  let data := Array.ofFn fun i : Fin (2^m) => rows i.val
  let z : ColumnBank.Acc := (gf192Zero, Array.replicate (2^m) gf192Zero)
  let o := ColumnBank.accumulate #[] data GateRow.out u 0 1 (C.mul beta beta) z
  let r := ColumnBank.accumulate #[] data GateRow.right u 0 1 beta o
  ColumnBank.accumulate #[] data GateRow.left u 0 1 C.one r

private theorem term {m : Nat} (rows : Nat → GateRow F) (u : Fin m → F)
    (x : Nat → F) (hx : ∀ i, 2^m ≤ i → x i = gf192Zero)
    (select : GateRow F → SparseAffine F) (k : F) (a : ColumnBank.Acc)
    (sz : a.2.size = 2^m) :
    let data := Array.ofFn fun i : Fin (2^m) => rows i.val
    let b := ColumnBank.accumulate #[] data select u 0 1 k a
    b.2.size = 2^m ∧ (ColumnBank.emit m b).eval x =
      C.add (cubeSum1 C (fun y => C.mul (eqBasis C u y)
        (C.mul k (evalForm (select (rows (cubeIndex y))) x)))) ((ColumnBank.emit m a).eval x) := by
  intro data b
  obtain ⟨s,e⟩ := ColumnBank.accumulate_eval m #[] data select u 0 1 k a x
  refine ⟨s.trans sz, e.trans ?_⟩
  apply congrArg (fun t => C.add t _)
  apply congrArg (cubeSum1 C)
  funext y
  have hit : data[cubeIndex y]? = some (rows (cubeIndex y)) := by
    simp only [data, Array.getElem?_ofFn, dite_eq_left (toNatBits_lt_two_pow y)]
  rw [Nat.one_mul, Nat.zero_add, sz, ColumnBank.atRow, hit]
  simp only [Lin.eval_scale, readForm _ _ hx]
  change C.mul (C.mul k (eqBasis C u y)) _ = _
  rw [C.mul_comm k, C.mul_assoc]

end Pullback

/-- One reverse layer needs only these weights and the public offset,
irrespective of the batch width. -/
@[expose] def transpose {m : Nat} (rows : Nat → GateRow GF192Word) (u : Fin m → GF192Word)
    (beta : GF192Word) : GF192Word × ((Fin m → Bool) → GF192Word) :=
  let a := Pullback.scatter rows u beta
  (a.1, fun y => a.2[cubeIndex y]?.getD gf192Zero)

open Pullback in
theorem transpose_exact {m : Nat} (rows : Nat → GateRow GF192Word) (u : Fin m → GF192Word)
    (beta : GF192Word) (x : Nat → GF192Word) (hx : ∀ i, 2^m ≤ i → x i = gf192Zero) :
    cubeSum1 C (fun y => C.mul (eqBasis C u y)
      (let t := evalRow (rows (cubeIndex y)) x
       C.add t.1 (C.add (C.mul beta t.2.1) (C.mul (C.mul beta beta) t.2.2)))) =
    C.add (transpose rows u beta).1 (cubeSum1 C (fun y =>
      C.mul ((transpose rows u beta).2 y) (x (cubeIndex y)))) := by
  simp only [transpose]
  let z : ColumnBank.Acc := (gf192Zero, Array.replicate (2^m) gf192Zero)
  have ez : (ColumnBank.emit m z).eval x = C.zero := by
    simp only [z, ColumnBank.emit, Lin.eval, Array.size_replicate, ColumnBank.total_empty]
    exact C.zero_add _
  obtain ⟨so,eo⟩ := term rows u x hx GateRow.out (C.mul beta beta) z Array.size_replicate
  obtain ⟨sr,er⟩ := term rows u x hx GateRow.right beta _ so
  obtain ⟨sl,el⟩ := term rows u x hx GateRow.left C.one _ sr
  refine Eq.trans ?_ (bankDot (m := m) (scatter rows u beta) x sl)
  unfold scatter
  rw [el, er, eo, ez, C.add_zero]
  simp only [evalRow, C.one_mul, C.left_distrib, cube_add]

end Aurora.Exec.KeccakGkr384
end
