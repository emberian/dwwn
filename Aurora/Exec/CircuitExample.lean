module

public import Aurora.Exec.CircuitWire

/-!
# Two private factors with a prescribed product and sum

The two public words and a boundary check are fixed before proving.
The statement supports both orders of the factors and any independent
salt. The example uses two distinct constraints and hence a cubic round.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.ProvableCircuit

/-- The product and the sum share the same pair of private wires. -/
@[expose] def factorCircuit : ProvableCircuit W :=
  let cell := fun i => SparseAffine.mk gf192Zero [] [(i,gf192One)]
  let input := fun i => SparseAffine.mk gf192Zero [(i,gf192One)] []
  let sum := SparseAffine.mk gf192Zero [] [(0,gf192One),(1,gf192One)]
  ⟨[⟨cell 0,cell 1,input 0⟩, ⟨sum,⟨gf192One,[],[]⟩,input 1⟩],2⟩

@[expose] def factorStatement (prod sum : W) (actual : Hash256) : CircuitDynamicStatement :=
  { circuit := factorCircuit, pubInputs := #[prod,sum], numWires := 2,
    shell := [.checkBoundary .committedCell ⟨1,2,3,4⟩ actual] }

/-- Evaluate both gates symbolically, even when all three extension limbs
of both factors are nonzero. -/
theorem factorCircuit_exact (prod sum a b : W) :
    factorCircuit.evalClear gf192RingModel #[prod,sum] #[a,b] = true ↔
      gf192MulExec a b = prod ∧ gf192AddExec a b = sum := by
  have proj (v : W) :
      gf192RingModel.add (gf192RingModel.mul gf192One v) gf192Zero = v :=
    (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [factorCircuit, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  change (gf192RingModel.mul
    (gf192RingModel.add (gf192RingModel.mul gf192One a) gf192Zero)
    (gf192RingModel.add (gf192RingModel.mul gf192One b) gf192Zero) =
    gf192RingModel.add (gf192RingModel.mul gf192One prod) gf192Zero ∧
    gf192RingModel.mul (gf192RingModel.add (gf192RingModel.mul gf192One a)
      (gf192RingModel.add (gf192RingModel.mul gf192One b) gf192Zero)) gf192One =
    gf192RingModel.add (gf192RingModel.mul gf192One sum) gf192Zero) ↔ _
  rw [proj,proj,proj,proj,show gf192RingModel.mul gf192One a = a from gf192RingModel.one_mul _,
    show gf192RingModel.mul (gf192RingModel.add a b) gf192One = _ from gf192RingModel.mul_one _]
  rfl

theorem factorStatement_admitted (prod sum : W) (actual : Hash256) :
    (factorStatement prod sum actual).admitted = true ↔ (⟨1,2,3,4⟩ : Hash256) = actual := by
  have shell : (factorStatement prod sum actual).shellOk = true ↔ (⟨1,2,3,4⟩ : Hash256) = actual := by
    change (true && (true && (Hash256.mk 1 2 3 4 == actual))) = true ↔ _
    rw [Bool.true_and,Bool.true_and,beq_iff_eq]
  simp only [CircuitDynamicStatement.admitted,Bool.and_eq_true,decide_eq_true_eq,shell]
  refine ⟨fun h => h.1.1.2, fun eq => ?_⟩
  have h : 2 ≤ CircuitDynamicStatement.maxBank := by decide
  exact ⟨⟨⟨⟨⟨rfl,h,h,h⟩,rfl⟩,eq⟩, (show 75 ≤ CircuitDynamicStatement.maxWords by decide)⟩, Nat.le_refl _⟩

theorem factorStatement_valid (prod sum a b : W) (salt : Digest384) :
    ValidCircuitWitness (factorStatement prod sum ⟨1,2,3,4⟩) ⟨#[a,b],salt⟩ = true ↔
      gf192MulExec a b = prod ∧ gf192AddExec a b = sum := by
  rw [ValidCircuitWitness,(factorStatement_admitted _ _ _).mpr rfl,Bool.true_and,Bool.and_eq_true]
  exact (and_iff_right (show decide (#[a,b].size = 2) = true from rfl)).trans
    (factorCircuit_exact prod sum a b)

/-- Every salt works against this fixed statement. A statement with a
different digest cannot reuse its bytes. Even a complete extra record at
the end causes rejection. The statement is on the shipped 256-query profile,
so the size bound is the shipped one. -/
theorem factorStatement_wire (salt : Digest384) :
    let s := factorStatement gf192One gf192Zero ⟨1,2,3,4⟩
    let w : CircuitDynamicWitness := ⟨#[gf192One,gf192One],salt⟩
    ValidCircuitWitness s w = true ∧
    ∃ p, proveCircuitDynamic384 s w = some p ∧ p.root = commitCircuit384 s w ∧
      let raw := encodeCircuit384 s p
      raw.size ≤ 1337712 ∧ decodeCircuit384 s raw = some p ∧ verifyCircuitBytes384 s raw = true ∧
      (∀ t : CircuitDynamicStatement, s.digest ≠ t.digest → verifyCircuitBytes384 t raw = false) ∧
      (∀ extra : ByteArray, 0 < extra.size → verifyCircuitBytes384 s (raw ++ extra) = false) := by
  intro s w
  have h : ValidCircuitWitness s w = true := (factorStatement_valid _ _ _ _ _).mpr
    ⟨gf192RingModel.mul_one _, gf192RingModel.add_left_neg _⟩
  obtain ⟨p,hp,root,_,decoded,accepted⟩ := circuit_wire_complete s w h
  have checked := accepted
  rw [verifyCircuitBytes384,decoded] at checked
  obtain ⟨adm,sz,paths,_⟩ := verifyCircuitDynamic384_opening s p checked
  have cap := encodeCircuit384_transport_size s p adm sz (by decide) (by decide) paths
  refine ⟨h,p,hp,root,Nat.le_trans cap (Nat.le_of_eq Wire.transportProofBytes_profiles.2),
    decoded,accepted,?_,?_⟩
  · intro t diff
    rw [verifyCircuitBytes384,decodeCircuit384_wrong_digest _ _ _ diff]
  · intro extra pos
    rw [verifyCircuitBytes384,decodeCircuit384_trailing s p adm sz paths extra pos]

/-- With the shell unchanged, replacing both factors by zero preserves
the sum and fails the product row. The prover refuses this input before
building an oracle. -/
theorem factorStatement_bad_wires (salt : Digest384) :
    let s := factorStatement gf192One gf192Zero ⟨1,2,3,4⟩
    let w : CircuitDynamicWitness := ⟨#[gf192Zero,gf192Zero],salt⟩
    s.admitted = true ∧ ValidCircuitWitness s w = false ∧
      proveCircuitDynamic384 s w = none := by
  intro s w
  have bad : ValidCircuitWitness s w = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := ((factorStatement_valid _ _ _ _ _).mp h).1
    have impossible : gf192Zero = gf192One :=
      (gf192RingModel.mul_zero gf192Zero).symm.trans eq
    exact (show (0 : UInt64) ≠ 1 by decide) (congrArg GF192Word.w0 impossible)
  exact ⟨(factorStatement_admitted _ _ _).mpr rfl,bad,by rw [proveCircuitDynamic384,bad]; rfl⟩

/-- Conversely a changed sum is rejected even when the product still
matches. Both checks refer to the same public inputs and wires. -/
theorem factorStatement_bad_sum (salt : Digest384) :
    let s := factorStatement gf192One gf192One ⟨1,2,3,4⟩
    let w : CircuitDynamicWitness := ⟨#[gf192One,gf192One],salt⟩
    s.admitted = true ∧ ValidCircuitWitness s w = false ∧
      proveCircuitDynamic384 s w = none := by
  intro s w
  have bad : ValidCircuitWitness s w = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := ((factorStatement_valid _ _ _ _ _).mp h).2
    have impossible : gf192Zero = gf192One :=
      (gf192RingModel.add_left_neg gf192One).symm.trans eq
    exact (show (0 : UInt64) ≠ 1 by decide) (congrArg GF192Word.w0 impossible)
  exact ⟨(factorStatement_admitted _ _ _).mpr rfl,bad,by rw [proveCircuitDynamic384,bad]; rfl⟩

/-- Changing one boundary word fails the public shell independently of
the arithmetic. Even a satisfying wire vector cannot override the failure. -/
theorem factorStatement_bad_shell (salt : Digest384) :
    let s := factorStatement gf192One gf192Zero ⟨1,2,3,5⟩
    let w : CircuitDynamicWitness := ⟨#[gf192One,gf192One],salt⟩
    s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
      ValidCircuitWitness s w = false ∧ proveCircuitDynamic384 s w = none ∧
      ∀ raw, verifyCircuitBytes384 s raw = false := by
  intro s w
  have good : s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true :=
    (factorCircuit_exact _ _ _ _).mpr ⟨gf192RingModel.mul_one _,gf192RingModel.add_left_neg _⟩
  have no : s.admitted = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (show (4 : UInt64) ≠ 5 by decide)
      (congrArg Hash256.w3 ((factorStatement_admitted _ _ _).mp h))
  have bad : ValidCircuitWitness s w = false := by rw [ValidCircuitWitness,no]; rfl
  refine ⟨good,bad,by rw [proveCircuitDynamic384,bad]; rfl,?_⟩
  intro raw
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,_,valid⟩ := (verifyCircuitBytes384_iff s raw).mp h
  exact Bool.false_ne_true (no.symm.trans (verifyCircuitDynamic384_opening s p valid).1)

end Aurora.Exec.Circuit384

end
