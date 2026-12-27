module

public import Aurora.Exec.KeccakGkr384.Transpose
public import Aurora.Exec.KeccakGkr384.Round

/-!
# Shared Keccak wiring and one product per equality split

Only the ι lane can depend on the round constant. Keep the other
rows across all layers and batches. On a split of weight w at x,
the high child receives w*x and the low child receives w + w*x.
The resulting offset and every coefficient equal the generic transpose.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Pullback

namespace FastScatter

@[expose] def geometry : Array (GateRow F) :=
  Array.ofFn fun i : Fin 1600 => roundRow 0 i.val

@[expose] def row (rc : UInt64) (i : Nat) : GateRow F :=
  if i < 64 then roundRow rc i else geometry[i]?.getD (roundRow 0 1600)

private theorem row_eq (rc : UInt64) (i : Nat) : row rc i = roundRow rc i := by
  rw [row]
  split
  · rfl
  · rename_i hi
    rw [geometry, Array.getElem?_ofFn]
    by_cases h : i < 1600
    · have h₀ : i/64 ≠ 0 := by omega
      simp only [dite_eq_left h, Option.getD_some, roundRow,
        InCircuitJoinSplit.Keccak.chiRow, InCircuitJoinSplit.Keccak.idx,
        beq_eq_false_iff_ne.mpr h₀, Bool.false_and]
    · rw [dite_eq_right h, Option.getD_none, roundRow_pad _ _ (by omega),
        roundRow_pad _ _ (by omega)]

@[inline, expose] def scale (k x : F) : F :=
  if x = gf192Zero then gf192Zero else if x = gf192One then k else gf192MulExec k x

private theorem scale_eq (k x : F) : scale k x = gf192MulExec k x := by
  unfold scale
  split
  · subst x
    exact (C.mul_zero k).symm
  split
  · subst x
    exact (C.mul_one k).symm
  · rfl

@[inline, expose] def addRow (k : F) (r : SparseAffine F) (a : ColumnBank.Acc) :
    ColumnBank.Acc :=
  let base := r.inputs.foldr (fun t z => gf192AddExec (evalCoeff C #[] t) z) r.offset
  (gf192AddExec (scale k base) a.1, r.wires.foldl (ColumnBank.bump k) a.2)

private theorem addRow_eq (k : F) (r : SparseAffine F) (a : ColumnBank.Acc) :
    addRow k r a = ColumnBank.appendRow k #[] r a := by
  simp only [addRow, scale_eq, ColumnBank.appendRow]

@[expose] def accumulate (d : Array (GateRow F)) (sel : GateRow F → SparseAffine F) :
    {k : Nat} → (Fin k → F) → Nat → Nat → F → ColumnBank.Acc → ColumnBank.Acc
  | 0, _, i, _, w, a =>
    match d[i]? with
    | none => a
    | some g => addRow w (sel g) a
  | _+1, x, i, stride, w, a =>
    let tail := tailFin x
    let hi := gf192MulExec w (headFin x)
    let next := accumulate d sel tail (i+stride) (stride*2) hi a
    accumulate d sel tail i (stride*2) (gf192AddExec w hi) next

private theorem accumulate_eq (d : Array (GateRow F)) (sel : GateRow F → SparseAffine F)
    {k : Nat} (x : Fin k → F) (i stride : Nat) (w : F) (a : ColumnBank.Acc) :
    accumulate d sel x i stride w a = ColumnBank.accumulate #[] d sel x i stride w a := by
  induction k generalizing i stride w a with
  | zero =>
    rw [accumulate, ColumnBank.accumulate]
    cases d[i]? with
    | none => rfl
    | some g => exact addRow_eq _ _ _
  | succ k ih =>
    have lo (u : F) : gf192MulExec w (gf192RingModel.eq1 u false) =
        gf192AddExec w (gf192MulExec w u) := by
      change C.mul w (C.add C.one u) = C.add w (C.mul w u)
      rw [C.left_distrib, C.mul_one]
    rw [accumulate, ColumnBank.accumulate, ih, ih, lo]
    rfl

@[expose] def scatter {m : Nat} (rc : UInt64) (u : Fin m → F) (b : F) : ColumnBank.Acc :=
  let d := Array.ofFn fun i : Fin (2^m) => row rc i.val
  let z : ColumnBank.Acc := (gf192Zero, Array.replicate (2^m) gf192Zero)
  let o := accumulate d GateRow.out u 0 1 (C.mul b b) z
  let r := accumulate d GateRow.right u 0 1 b o
  accumulate d GateRow.left u 0 1 C.one r

theorem scatter_eq {m : Nat} (rc : UInt64) (u : Fin m → F) (b : F) :
    scatter rc u b = Pullback.scatter (roundRow rc) u b := by
  simp only [scatter, row_eq, accumulate_eq, Pullback.scatter]

end FastScatter

@[expose] def roundTranspose {m : Nat} (rc : UInt64) (u : Fin m → F) (b : F) :
    F × ((Fin m → Bool) → F) :=
  let a := FastScatter.scatter rc u b
  (a.1, fun y => a.2[cubeIndex y]?.getD gf192Zero)

theorem roundTranspose_eq {m : Nat} (rc : UInt64) (u : Fin m → F) (b : F) :
    roundTranspose rc u b = transpose (roundRow rc) u b := by
  simp only [roundTranspose, FastScatter.scatter_eq, transpose]

end Aurora.Exec.KeccakGkr384
end
