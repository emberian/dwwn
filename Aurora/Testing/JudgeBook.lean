module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Kernel.Ratchet
public import Aurora.Lithium.ZkBook
public import Aurora.Lithium.ZkBook.Sample

/-! Exercise the book circuit on a certified cost drop. The book concludes the
cost claim of the witness upgrade.

`looseWires` is the check that the rows, and not the host, do the work: it
changes one private wire at a time and evaluates only rows of the circuit.

The book proves a sample conclusion, not the equivalence of the two programs;
program equivalence is the byte judgment `Aurora.OS.checkWordUpgrade`, and the
submission used here is the one that judgment returns
(`witnessSubmission_from_bytes`). Installation does not call the book. -/
public section

namespace Aurora.Testing.JudgeBook

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.Judge.ObjectRules
open Aurora.OS Aurora.Lithium Aurora.Lithium.ZkCircuit Aurora.Proof.PresSquares
open Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit
open Aurora.MicroKernel.AuroracMicro

@[expose] def witnessCost : RatchetCostClaim :=
  ⟨bundleMeasure canonicalCostWeights witnessOldBundle, 5, 10, witnessNewBundle.codeDigest⟩

@[expose] def witnessSubmission : RatchetSubmission witnessFloorInv witnessOldBundle :=
  ⟨witnessNewBundle, some paretoRatchetCert_nontrivial_witness⟩

/-- The submission used below is exactly what the byte judgment returns for
the witness code and certificate bytes. -/
theorem witnessSubmission_from_bytes :
    admitWordUpgrade witnessOldTerm witnessFloor_holds witnessUpgradeBytes =
      some witnessSubmission :=
  witnessUpgrade_admitted

def claim : UpgradeClaim := ⟨Sample.book (upgradeConclusion witnessCost), witnessCost⟩

/-- Wires no row mentions, and wires some row mentions that can still move by
one without breaking a row. -/
def looseWires (S : BookStatement) (w : Array W) : List Nat × List Nat := Id.run do
  let rows := S.rows.toArray
  let mut touching : Array (List Nat) := Array.replicate S.numWires []
  for i in [0:rows.size] do
    if h : i < rows.size then
      let g := rows[i]
      for t in g.left.wires ++ g.right.wires ++ g.out.wires do
        let at_ := touching.getD t.1 []
        unless at_.head? == some i do touching := touching.setIfInBounds t.1 (i :: at_)
  let mut w := w
  let mut unused : List Nat := []
  let mut loose : List Nat := []
  for x in [0:S.numWires] do
    let here := touching.getD x []
    if here.isEmpty then unused := x :: unused
    else
      let old := w.getD x F.zero
      w := w.setIfInBounds x (F.add old F.one)
      let v := w
      let holds := here.all fun i => match rows[i]? with
        | none => true
        | some g => decide (F.mul (g.left.eval F S.inputs v) (g.right.eval F S.inputs v) =
            g.out.eval F S.inputs v)
      if holds then loose := x :: loose
      w := w.setIfInBounds x old
  return (unused.reverse, loose.reverse)

private def satisfied (S : BookStatement) (x : BookWitness) : Bool :=
  S.circuit.evalClear F S.inputs (S.assign x)

/-- Named checks, each of which must hold. -/
def probes : List (String × Bool) :=
  let S := claim.book
  let x := Sample.witness
  let g := S.goal
  let cost := witnessCost
  let digest := cost.claimedDigest
  let other := { cost with claimedDigest := { digest with w3 := digest.w3 + 1 } }
  let refusal := fun (name : String) (y : BookWitness) => (name, !satisfied S y)
  let arenaHolds := fun (y : BookWitness) =>
    (ProvableCircuit.mk (S.arena.rows S.arenaAt) S.cnf.length).evalClear F S.inputs (S.assign y)
  let public_ := fun (name : String) (g : RootedGoal) =>
    (name, !{ S with goal := g }.publicOk)
  [("the public check refused the sample", S.publicOk),
   ("the cost check refused the sample", claim.costOk witnessOldBundle witnessSubmission),
   ("the honest wires fail a row", satisfied S x),
   -- The surviving-literal index of a slot that ends in a conflict is unread.
   ("a wire read by a row can change freely",
     (looseWires S (S.assign x)).2 == [S.rup.yy 0 0 2, S.rup.yy 0 1 2]),
   refusal "accepted premises in the wrong order"
     { x with derivation := [(0, []), (1, []), (2, [1, 0])] },
   refusal "accepted a derivation without the conversion fact"
     { x with derivation := [(1, []), (1, []), (2, [0, 1])] },
   refusal "accepted a congruence over the wrong entry"
     { x with conversion := [.cong 4 9 [2, 3], .trans 13 12, .cong 6 8 [14, 10], .symm 15] },
   refusal "accepted a transitivity whose middles differ"
     { x with conversion := [.cong 4 9 [11, 3], .trans 13 11, .cong 6 8 [14, 10], .symm 15] },
   refusal "accepted a conversion that ends elsewhere"
     { x with conversion := [.cong 4 9 [11, 3], .trans 13 12, .cong 6 8 [14, 10], .trans 0 0] },
   refusal "accepted a wrong sum" { x with foldings := [(2, 3), (9, 1)] },
   refusal "accepted a wrong XOR" { x with foldings := [(2, 7), (9, 0)] },
   refusal "accepted a tape over the wrong hidden node" { x with hidden := [.bvar 0 false] },
   -- The arena rows alone: any new node will do, a node seen before will not.
   ("the arena rows refused a new node", arenaHolds { x with hidden := [.bvar 0 false] }),
   ("the arena rows accepted a duplicate", !arenaHolds { x with hidden := Sample.nodes.take 1 }),
   refusal "accepted a clause that does not propagate"
     { x with refutation := [⟨[⟨1, true⟩], [0, 2]⟩, ⟨[], [4, 2, 3]⟩] },
   refusal "accepted a trace without the empty clause"
     { x with refutation := [⟨[⟨1, true⟩], [0, 1]⟩, ⟨[⟨1, true⟩], [0, 1]⟩] },
   public_ "accepted another conclusion" { g with conclusion := upgradeConclusion other },
   public_ "accepted a cut of another family"
     { g with payload := .farkas sampleFarkasClaim sampleFarkasCert },
   public_ "accepted a sealed definition as unfoldable" { g with env := #[⟨7, 7, true, false⟩] },
   public_ "accepted a budget below the worst case" { g with lobCap := 2 },
   ("accepted a claim about other code",
     !({ claim with cost := other }).costOk witnessOldBundle witnessSubmission),
   ("accepted a submission without evidence",
     !claim.costOk (FloorInv := witnessFloorInv) witnessOldBundle ⟨witnessNewBundle, none⟩)]

end Aurora.Testing.JudgeBook
end
