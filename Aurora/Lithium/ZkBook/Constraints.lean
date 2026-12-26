module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.R1Rup
public import Aurora.Lithium.ZkBook.R1ConvTape
public import Aurora.Lithium.ZkBook.R1Deriv
public import Aurora.Lithium.ZkBook.Rooted
public import Aurora.Exec.CircuitInstance

/-! # The book as one rank-one circuit

A `BookStatement` is public. It fixes a rooted goal, whose cut is a CNF
formula, a ground arena with a list of rule instances, and the sizes of the
private parts. `BookStatement.circuit` is a function of the statement alone.
Its private wires are

* a unit-propagation refutation of the formula,
* an arena that starts with the goal's nodes and goes on with hidden ones,
* a conversion tape over that arena, ending in the goal's two handles,
* a derivation tape over the rule instances, ending in the goal's conclusion.

`BookStatement.publicOk` is what a receiver evaluates on the statement before
it looks at a proof. It reads no private data. No row of the circuit carries
a verdict computed by the prover's host.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit
open Aurora.MicroKernel.AuroracMicro

/-- A public node as shape, payload and three handles. -/
@[expose] def nodeParts (nd : ArenaNode24) : Option (Sh × Nat × Nat × Nat × Nat) :=
  (shapeOf nd).map fun s =>
    let hs := (camKids nd).map Prod.snd
    (s.1, s.2, hs.getD 0 0, hs.getD 1 0, hs.getD 2 0)

/-- The word the code wire of a public node must carry. -/
@[expose] def nodeWord (A : ArenaBounds) (nd : ArenaNode24) : W :=
  match nodeParts nd with
  | none => F.zero
  | some (sh, q, a, b, c) =>
    codeOf A (fun k => decide (k = sh.code)) q.testBit a.testBit b.testBit c.testBit

/-- The node is in the shape table and its numbers fit the bounds. -/
@[expose] def nodeOk (A : ArenaBounds) (nd : ArenaNode24) : Bool :=
  match nodeParts nd with
  | none => false
  | some (sh, q, a, b, c) =>
    decide (sh.node q [a, b, c] = nd) && decide (q < 2 ^ A.pbits ∧ a < 2 ^ A.hbits ∧
      b < 2 ^ A.hbits ∧ c < 2 ^ A.hbits)

/-- The unfoldings the environment allows on public nodes. -/
@[expose] def unfoldings (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) :
    List (Nat × Nat) :=
  (List.range nodes.size).flatMap fun l =>
    (env.toList.map fun e => (l, e.bodyH)).filter fun q => checkDelta nodes env q.1 q.2

/-- Everything a receiver knows. The certificate field of the goal's cut is
not read, so a prover publishes the claim with an empty one. -/
structure BookStatement where
  goal : RootedGoal
  /-- Variables of the formula, derived clauses and hints per clause. -/
  vars : Nat
  rupSteps : Nat
  rupHints : Nat
  /-- Hidden nodes and handle bits of the arena. -/
  hidden : Nat
  hbits : Nat
  /-- Word operators folded by the tape, and its general steps. -/
  prims : List BinPrim64
  convSteps : Nat
  /-- Ground terms, rule instances and the size of the derivation. -/
  ground : GroundArena
  insts : List RuleInst
  stepCost : Nat
  target : Nat
  derivSteps : Nat
  logQueries : Nat := shippedLogQueries
  /-- Public non-wrapping sums checked by the first Prim64 folding slots. -/
  exactSums : List (UInt64 × UInt64 × UInt64) := []
  /-- Statement data, e.g. settlement identities, carried by pinned wire rows. -/
  bindings : Array W := #[]

namespace BookStatement

variable (S : BookStatement)

@[expose] def cnf : CnfFormula :=
  match S.goal.payload with
  | .lrat c _ => c.cnf
  | _ => []

@[expose] def isLrat : Bool :=
  match S.goal.payload with
  | .lrat _ _ => true
  | _ => false

abbrev pub : Nat := S.goal.arena.nodes.size

@[expose] def rup : RupBounds := ⟨S.vars, S.cnf.length, S.rupSteps, S.rupHints⟩
@[expose] def arena : ArenaBounds := ⟨S.pub + S.hidden, S.hbits, 64⟩
@[expose] def arenaAt : Nat := S.rup.wires
@[expose] def tapeAt : Nat := S.arenaAt + S.arena.wires
@[expose] def tape : TapeShape :=
  ⟨S.arena, S.arenaAt, unfoldings S.goal.arena.nodes S.goal.env, S.prims, S.convSteps⟩
@[expose] def derivAt : Nat := S.tapeAt + S.tape.wires
@[expose] def deriv : DerivShape :=
  ⟨S.ground, S.goal.registry, S.goal.trust, S.insts, S.stepCost, S.goal.lobCap, S.target,
    S.derivSteps⟩
@[expose] def bindingAt : Nat := S.derivAt + S.deriv.wires
@[expose] def numWires : Nat := S.bindingAt + S.bindings.size

instance (B : RupBounds) : Decidable B.Ok := by unfold RupBounds.Ok; infer_instance
instance (A : ArenaBounds) : Decidable A.Ok := by unfold ArenaBounds.Ok; infer_instance
instance (T : TapeShape) : Decidable T.Ok := by unfold TapeShape.Ok; infer_instance

/-- The receiver's check of the statement. -/
@[expose] def publicOk : Bool :=
  (S.isLrat &&
    decide (S.prims.take S.exactSums.length = List.replicate S.exactSums.length .add)) &&
  S.cnf.all (fun cl => cl.all fun l => decide (l.var < S.vars)) &&
  S.goal.arena.nodes.toList.all (nodeOk S.arena) &&
  S.goal.env.toList.all (fun e => decide (e.bodyH < S.pub)) &&
  decide (S.rup.Ok ∧ S.tape.Ok ∧ S.goal.lhs < S.pub ∧ S.goal.rhs < S.pub ∧
    S.tape.C + S.tape.D = S.goal.convRoot + 1) &&
  S.deriv.publicOk &&
  decide (groundArenaDecode S.ground S.target = some S.goal.conclusion)

/-- The first nodes of the private arena are the public ones. -/
@[expose] def prefixRows : List (GateRow W) :=
  (List.range S.pub).map fun i => zeroRow
    (.add (.wire (S.arena.cd S.arenaAt i))
      (.const (nodeWord S.arena (S.goal.arena.nodes[i]?.getD (.bvar 0 false)))))

/-- Reuse the three 64-bit decompositions and carry chain of a primitive.
The last carry distinguishes integer addition from word addition. -/
@[expose] def sumRows (q : Nat) (t : UInt64 × UInt64 × UInt64) : List (GateRow W) :=
  let pin := fun i (v : UInt64) => zeroRow (.add
    (.block 64 (fun k => (S.tape.pb S.tapeAt q i k, basis (0 + k)))) (.const (embNat v.toNat)))
  [pin 0 t.1, pin 1 t.2.1, pin 2 t.2.2, zeroRow (.wire (S.tape.pb S.tapeAt q 3 63))]

@[expose] def bindingRows : List (GateRow W) :=
  S.exactSums.zipIdx.flatMap (fun (t, q) => S.sumRows q t) ++
    S.bindings.toList.zipIdx.map (fun (v, i) =>
      zeroRow (.add (.wire (S.bindingAt + i)) (.const v)))

@[expose] def rows : List (GateRow W) :=
  S.rup.rows 0 ++ S.arena.rows S.arenaAt ++ S.prefixRows ++
  S.tape.rows S.tapeAt S.goal.lhs S.goal.rhs ++ S.deriv.rows S.derivAt ++ S.bindingRows

/-- The formula enters through the public inputs. Everything else public is
in the coefficients of the rows, which the statement digest covers. -/
@[expose] def inputs : Array W := (rupInputs S.vars S.cnf).toArray

@[expose] def circuit : ProvableCircuit W := ⟨S.rows, S.cnf.length⟩

/-- The statement the dynamic circuit prover and verifiers take. -/
@[expose] def statement : CircuitDynamicStatement where
  circuit := S.circuit
  pubInputs := S.inputs
  numWires := S.numWires
  logQueries := S.logQueries

end BookStatement

end Aurora.Lithium.ZkCircuit
end
