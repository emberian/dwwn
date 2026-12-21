module

public import Aurora.Exec.Workloads
public import Aurora.Exec.WitnessFreeReceiver
public import Aurora.Exec.CircuitExample

/-!
# Shipped workloads as statements of the dynamic circuit proof

A workload's receiver program (its boundary checks and its constraints over
the public cells) compiles to one `CircuitDynamicStatement`. `aurora-prove`
proves that statement with the dynamic circuit prover and `aurora-verify`
checks the bytes against the statement alone. There is no second proof
format and no replay of the prover.

The three receiver workloads are deterministic programs on public cells:
their private wires are the product wires of the program. The factor case
has two free private wires and is the shipped example of a statement with a
secret witness.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Exec.Circuit384 Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit

structure WorkloadCase where
  statement : CircuitDynamicStatement
  witness : CircuitDynamicWitness

/-- `none` when the host run failed its own checks or the program is not
well scoped. `logQueries` selects the opening profile of the statement. -/
@[expose] def receiverCase (e : Execution) (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  if e.ok then
    (ofReceiver e.receiver e.inputs (countMulOps e.constraints) logQueries).map fun s =>
      ⟨s, receiverWitness e.receiver e.inputs salt⟩
  else none

@[expose] def workloadCase (w : ExecWorkloadId) (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  receiverCase (executeWorkload w) salt logQueries

/-- Two secret factors with a public product and sum. -/
@[expose] def factorCase (salt : Digest384) (logQueries : Nat := shippedLogQueries) :
    WorkloadCase :=
  let a : GF192Word := ⟨0x1234,0x77,0x5⟩
  let b : GF192Word := ⟨0xbeef,0x1,0x9⟩
  ⟨{ factorStatement (gf192MulExec a b) (gf192AddExec a b) ⟨1,2,3,4⟩ with
      logQueries := logQueries }, ⟨#[a,b],salt⟩⟩

/-- For every execution, salt and profile: the prover returns bytes exactly
when the statement is admitted and the receiver constraints hold on the
public cells, and those bytes pass the witness-free byte verifier within the
profile's size bound. Nothing about a particular workload is evaluated here. -/
theorem receiverCase_proves (e : Execution) (salt : Digest384) (k : Nat) (c : WorkloadCase)
    (built : receiverCase e salt k = some c) :
    (c.statement.admitted = true ∧
        (evalVProg gf192RingModel e.inputs.toList e.constraints).2 = true) ↔
      ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
        raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
        verifyCircuitBytes384 c.statement raw = true := by
  unfold receiverCase at built
  split at built
  · cases h : ofReceiver e.receiver e.inputs (countMulOps e.constraints) k with
    | none => rw [h] at built; cases built
    | some s =>
      rw [h, Option.map_some] at built
      cases built
      refine (valid_receiverWitness e.receiver e.inputs _ s salt h).symm.trans ?_
      constructor
      · intro valid
        obtain ⟨raw,issued,cap,ok,_⟩ := (proveCircuitBytes384_iff s _).mp valid
        exact ⟨raw,issued,cap,ok⟩
      · rintro ⟨raw,issued,_,_⟩
        unfold proveCircuitBytes384 proveCircuitDynamic384 at issued
        split at issued
        · assumption
        · contradiction
  · cases built

end Aurora.Exec

end
