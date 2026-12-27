module

public import Aurora.Exec.KeccakGkr384.Form
public import Aurora.Exec.InCircuitJoinSplit.Keccak
import all Aurora.Exec.InCircuitJoinSplit.Keccak

/-!
# A Keccak-f[1600] round on the eleven-bit cube

Each live position uses the existing θ, ρ, π and χ row constructors.
With the destination wire replaced by zero, the rank-one residual is
the output bit, including ι. There is no intermediate witness bank.
All three forms vanish on the 448 remaining positions.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads
open Aurora.Exec.InCircuitJoinSplit Aurora.Proof.ProvableCircuit
open Aurora.Target.ChainPackage.KeccakSchedule

@[expose] def stateBit (s : KState) (i : Nat) : GF192Word :=
  if h : i < 1600 then ofBit ((kLane s (Keccak.idx ⟨i,h⟩)).toBitVec.getLsbD (i % 64))
  else gf192Zero

theorem stateBit_pad (s : KState) (i : Nat) (hi : 1600 ≤ i) :
    stateBit s i = gf192Zero := dite_eq_right (Nat.not_lt.mpr hi)

theorem stateBit_lane (s : KState) (l : Fin 25) (j : Fin 64) :
    stateBit s (64*l.val+j.val) = ofBit ((kLane s l).toBitVec.getLsbD j.val) := by
  have hi : 64*l.val+j.val < 1600 := by omega
  have hl : Keccak.idx ⟨64*l.val+j.val,hi⟩ = l := Fin.ext (by simp only [Keccak.idx]; omega)
  rw [stateBit, dite_eq_left hi, hl, show (64*l.val+j.val)%64 = j.val by omega]

theorem stateBit_ext {s t : KState} (h : ∀ i < 2048, stateBit s i = stateBit t i) : s = t := by
  have same (l : Fin 25) : kLane s l = kLane t l := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have e := h (64*l.val+j) (by omega)
    rw [stateBit_lane s l ⟨j,hj⟩, stateBit_lane t l ⟨j,hj⟩] at e
    exact bit_inj e
  cases s
  cases t
  rw [KState.mk.injEq]
  exact ⟨same 0, same 1, same 2, same 3, same 4, same 5, same 6, same 7,
    same 8, same 9, same 10, same 11, same 12, same 13, same 14, same 15,
    same 16, same 17, same 18, same 19, same 20, same 21, same 22, same 23, same 24⟩

@[expose] def roundRow (rc : UInt64) (i : Nat) : GateRow GF192Word :=
  if h : i < 1600 then
    let t : Fin 1600 := ⟨i,h⟩
    let b := Keccak.rhoPi (Keccak.theta (Keccak.fromWires 0))
    Keccak.chiRow b rc (Keccak.idx t) (Keccak.pos t) affZero
  else ⟨affZero, affZero, affZero⟩

theorem roundRow_pad (rc : UInt64) (i : Nat) (hi : 1600 ≤ i) :
    roundRow rc i = ⟨affZero, affZero, affZero⟩ := dite_eq_right (Nat.not_lt.mpr hi)

private theorem LocalForm.add {a b : Aff} (ha : LocalForm a) (hb : LocalForm b) :
    LocalForm (affAdd a b) := by
  refine ⟨by simp only [affAdd, ha.inputs, hb.inputs, List.nil_append], ?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (ha.wires t) (hb.wires t)

private theorem LocalForm.const (x : W) : LocalForm (affConst x) :=
  ⟨rfl, fun _ ht => nomatch ht⟩

private theorem LocalForm.input (l : Fin 25) (j : Fin 64) :
    LocalForm (Keccak.fromWires 0 l j) := by
  refine ⟨rfl, ?_⟩
  simp only [Keccak.fromWires, affWire, List.forall_mem_singleton]
  omega

private theorem localColumn (l : Fin 5) (j : Fin 64) :
    LocalForm (Keccak.column (Keccak.fromWires 0) l j) := by
  unfold Keccak.column
  exact ((((LocalForm.input _ j).add (.input _ j)).add (.input _ j)).add (.input _ j)).add
    (.input _ j)

private theorem localLinear (l : Fin 25) (j : Fin 64) :
    LocalForm (Keccak.rhoPi (Keccak.theta (Keccak.fromWires 0)) l j) := by
  unfold Keccak.rhoPi Keccak.theta
  exact (LocalForm.input _ _).add ((localColumn _ _).add (localColumn _ _))

/-- Every nonconstant coefficient reads one of this permutation's 1,600 bits. -/
theorem roundRow_scoped (rc : UInt64) (i : Nat) :
    LocalForm (roundRow rc i).left ∧ LocalForm (roundRow rc i).right ∧
      LocalForm (roundRow rc i).out := by
  have hz : LocalForm affZero := .const gf192Zero
  rw [roundRow]
  split
  · simp only [Keccak.chiRow]
    exact ⟨(LocalForm.const gf192One).add (localLinear _ _), localLinear _ _,
      hz.add ((LocalForm.const _).add (localLinear _ _))⟩
  · exact ⟨hz,hz,hz⟩

private theorem readState (s : KState) (i : Nat) (hi : i < 1600) :
    (Keccak.stateWires s)[i]?.getD gf192Zero = stateBit s i := by
  rw [stateBit, dite_eq_left hi]
  simpa only [Nat.zero_add, Keccak.pos] using
    (Keccak.state_seg _ 0 s).mp (Segment.refl _) ⟨i, hi⟩

private theorem evalForm_state (s : KState) {a : Aff} (ha : LocalForm a) :
    evalForm a (stateBit s) = evalAff a #[] (Keccak.stateWires s) := by
  have he : a.wires.map (evalCoeff gf192RingModel (Keccak.stateWires s)) =
      a.wires.map (fun t => gf192MulExec t.2 (stateBit s t.1)) := by
    refine List.map_congr_left fun t ht => ?_
    exact congrArg (gf192MulExec t.2) (readState s _ (ha.wires t ht))
  rw [evalAff, SparseAffine.eval_sum, ha.inputs, he, List.map_nil, List.foldr_nil,
    gf192RingModel.zero_add, gf192RingModel.add_comm]
  rfl

private theorem evalRow_state (s : KState) (rc : UInt64) (i : Nat) :
    evalRow (roundRow rc i) (stateBit s) =
      (roundRow rc i).eval gf192RingModel #[] (Keccak.stateWires s) := by
  obtain ⟨l,r,o⟩ := roundRow_scoped rc i
  rw [evalRow, evalForm_state s l, evalForm_state s r, evalForm_state s o]
  rfl

private theorem linearRep (s : KState) :
    KRep #[] (Keccak.stateWires s) (Keccak.rhoPi (Keccak.theta (Keccak.fromWires 0)))
      (rhoPiS (thetaS s)) :=
  Keccak.rhoPi_rep (Keccak.theta_rep (Keccak.state_rep 0 (Segment.refl _)))

/-- Each live residual equals the scalar FIPS output at the same address.
The statement covers every state, every round constant and all padding. -/
theorem roundRow_exact (s : KState) (rc : UInt64) (i : Nat) :
    defect gf192RingModel (evalRow (roundRow rc i) (stateBit s)) =
      stateBit (roundS s rc) i := by
  by_cases hi : i < 1600
  · let t : Fin 1600 := ⟨i,hi⟩
    let v := stateBit (roundS s rc) i
    have eq := (Keccak.chi_row (linearRep s) rc (Keccak.idx t) (Keccak.pos t)
      (affConst v)).mpr (by rw [evalAff_const]; exact dite_eq_left hi)
    let b := Keccak.rhoPi (Keccak.theta (Keccak.fromWires 0))
    let g := Keccak.chiRow b rc (Keccak.idx t) (Keccak.pos t) affZero
    have hmul : gf192MulExec (evalAff g.left #[] (Keccak.stateWires s))
        (evalAff g.right #[] (Keccak.stateWires s)) =
        gf192AddExec v (evalAff g.out #[] (Keccak.stateWires s)) := by
      have hz (x : W) : gf192AddExec gf192Zero x = x := gf192RingModel.zero_add x
      simpa only [rowHolds, g, b, Keccak.chiRow, evalAff_add, evalAff_const,
        evalAff_zero, hz] using eq
    rw [evalRow_state, roundRow, dite_eq_left hi]
    exact (Keccak.shift_eq v _ _).mp hmul |>.symm
  · rw [roundRow_pad rc i (Nat.le_of_not_lt hi), stateBit_pad _ i (Nat.le_of_not_lt hi)]
    have zero (C : CommRingModel GF192Word) : defect C (C.zero,C.zero,C.zero) = C.zero := by
      simp only [defect, C.zero_mul, C.ringSub_self]
    have hz (x : Nat → W) : evalForm affZero x = gf192Zero := gf192RingModel.add_zero _
    simp only [evalRow, hz]
    exact zero gf192RingModel

/-- Collect the 25 scalar θ, ρ and π lanes once per permutation. -/
@[expose] def preparedLanes (s : KState) : Array UInt64 :=
  (lanes (rhoPiS (thetaS s))).toArray

/-- Read the left, right and output forms from one prepared permutation. -/
@[expose] def readRound (bs : Array UInt64) (rc : UInt64) (i : Nat) : Words GF192Word :=
  if h : i < 1600 then
    let l := Keccak.idx ⟨i,h⟩
    let j := i % 64
    let read := fun k : Fin 25 => ofBit ((bs[k.val]?.getD 0).toBitVec.getLsbD j)
    (gf192AddExec gf192One (read (Keccak.near l 1)), read (Keccak.near l 2),
      gf192AddExec (ofBit (l.val == 0 && rc.toBitVec.getLsbD j)) (read l))
  else (gf192Zero, gf192Zero, gf192Zero)

@[expose] def roundEval (s : KState) (rc : UInt64) : Nat → Words GF192Word :=
  readRound (preparedLanes s) rc

theorem roundEval_eq (s : KState) (rc : UInt64) (i : Nat) :
    roundEval s rc i = evalRow (roundRow rc i) (stateBit s) := by
  rw [evalRow_state]
  have form (a : Aff) : a.eval gf192RingModel #[] (Keccak.stateWires s) =
      evalAff a #[] (Keccak.stateWires s) := rfl
  by_cases h : i < 1600
  · have hz (x : W) : gf192AddExec gf192Zero x = x := gf192RingModel.zero_add x
    simp only [roundEval, readRound, preparedLanes, roundRow, dite_eq_left h, GateRow.eval, form,
      Keccak.chiRow, evalAff_add, evalAff_const, evalAff_one, evalAff_zero, hz, linearRep s _ _,
      List.getElem?_toArray, kLane, Keccak.pos]
  · simp only [roundEval, readRound, preparedLanes, roundRow, dite_eq_right h, GateRow.eval, form,
      evalAff_zero]

end Aurora.Exec.KeccakGkr384
end
