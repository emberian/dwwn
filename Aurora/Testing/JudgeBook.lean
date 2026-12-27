module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Kernel.Ratchet
public import Aurora.Core.JudgeSpec.Hardware
public import Aurora.Core.JudgeSpec.ObjectRules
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

/-- A certified object admitted from data supplies the three judgments
needed by a book consumer. Replay also pins the exact submitted indices. -/
theorem certifiedReplay {C : ObjectRules.Context} {rules : List ObjectRuleSpec}
    {live cert : ArenaDerivCert} {J : GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr}
    {m : ExecModel} {budget i j ty k : Nat}
    (made : objectJudge? C rules live = some J)
    (ok : J.check m budget (certified i j ty k) cert = .ok) :
    J.decodeClaim cert = some (certified i j ty k) ∧
    ∃ x y A p, C.read i = some x ∧ C.read j = some y ∧ C.read ty = some A ∧
      C.cuts[k]? = some p ∧ ConvRel C.env C.policy x y ∧
      DependentTyping.HasType C.env C.policy [] .one .M0 [] x A ∧ CertCutMeaning p := by
  obtain ⟨decoded, meaning⟩ := objectJudge_sound made ok
  exact ⟨decoded, Meaning.certified_elim meaning⟩

/-- Upgrade the checker for the byte-admitted submission. Its accepted
cost claim survives translation, including the candidate digest. -/
theorem ratchetUpgrade :
    let J := ratchetCostJudgeSpec witnessOldBundle witnessNewBundle
      paretoRatchetCert_nontrivial_witness rfl
    let u := JudgeUpgrade.extendBudget J 2
    J.check .kernelOnly 12 (u.mapObj witnessCost) (u.mapCert witnessSubmission) = .ok ∧
      J.Meaning (u.mapObj witnessCost) ∧ J.Meaning witnessCost := by
  intro J u
  have pass : checkRatchetBundleCost witnessOldBundle .kernelOnly 10 witnessCost witnessSubmission = .ok := by
    unfold witnessCost witnessSubmission
    exact ratchetCostJudge_accepts_certified
  have accepted : J.check .kernelOnly 10 witnessCost witnessSubmission = .ok := by
    dsimp only [J, ratchetCostJudgeSpec]
    exact pass
  exact u.sound (m := .kernelOnly) (b := 10) (o := witnessCost) (c := witnessSubmission) accepted

open Aurora.Hardware.Fabulous

@[expose] def expectedFrame : HardwareRequest.FrameCheck :=
  let frame := (readbackFixture false).frame.toList
  ⟨"fabulous-readback@1", frame.map Prod.fst, crc64 (frame.map Prod.snd)⟩

theorem readbackReplay :
    HardwareRequest.acceptsReadback .kernelOnly 8 expectedFrame
      (readbackFixture false) readbackCert = true ∧
    ReadbackMeaning (readbackFixture false) readbackCert := by
  have pass : HardwareRequest.acceptsReadback .kernelOnly 8 expectedFrame
      (readbackFixture false) readbackCert = true := by
    have ok : checkReadback .kernelOnly 8 (readbackFixture false) readbackCert = .ok :=
      checkReadback_ok.mpr ⟨by decide, readback_registered_good⟩
    simp only [HardwareRequest.acceptsReadback, expectedFrame, decide_true, Bool.true_and,
      HardwareRequest.accepts, fabulousReadbackJudgeSpec, ok]
    rfl
  exact ⟨pass, (HardwareRequest.acceptsReadback_sound pass).2.2.2⟩

@[expose] def readbackChecks : Bool :=
  let run := fun n e order =>
    HardwareRequest.acceptsReadback .kernelOnly n e (readbackFixture false) order
  run 8 expectedFrame readbackCert &&
    !run 7 expectedFrame readbackCert &&
    !run 8 { expectedFrame with version := "fabulous-readback@2" } readbackCert &&
    !run 8 { expectedFrame with layout := expectedFrame.layout.reverse } readbackCert &&
    !run 8 { expectedFrame with crc := expectedFrame.crc + 1 } readbackCert &&
    !run 8 expectedFrame [] &&
    -- A consistent CRC for a changed routing bit still needs a valid circuit.
    !HardwareRequest.acceptsReadback .kernelOnly 8
      { expectedFrame with crc := crc64 ((readbackFixture true).frame.toList.map Prod.snd) }
      (readbackFixture true) readbackCert

@[expose] def upgradeChecks : Bool :=
  let J := diamondConvJudgeSpec
  let u := JudgeUpgrade.extendBudget J 1
  let run := fun b g => J.check .leanKernel b g diamondReverseCert
  decide (run 2 (convEq 4 2) = .refused .derivationFailed) &&
    decide (run 3 (convEq 4 2) = .ok) &&
    decide (J.check .leanKernel (u.mapBudget 2) (u.mapObj (convEq 4 2))
      (u.mapCert diamondReverseCert) = .ok) &&
    decide (run 3 (convEq 2 4) = .refused .conclusionMismatch) &&
    decide (run 3 (convEq 5 1) = .refused .claimRefuted) &&
    decide (run 3 (convEq 2 5) = .refused .claimRefuted) &&
    decide (run 3 (.sym (convEqTag + 1) [.sym 5 [], .sym 1 []]) = .refused .conclusionMismatch) &&
    !refuteConversion diamondConvArena WordModel.zero (.sym (convEqTag + 1) [.sym 5 [], .sym 1 []])

/-- Runtime regression covering every structural rule-admission branch, grade gate,
`certCut?`, `conversion?`, `defEq?`, `matchesAt`, and `isFreeHead` classification. -/
@[expose] def objectAdmissionChecks : Bool :=
  let ccCtx : ObjectRules.Context := { literalContext with cuts := #[.cc sampleCcClaim sampleCcCert] }
  (buildObjectEntry? literalContext .symm).isSome &&
    (buildObjectEntry? literalContext .trans).isSome &&
    (buildObjectEntry? literalContext (.join 0 0 0 0)).isSome &&
    (buildObjectEntry? literalContext .lit).isSome &&
    (buildObjectEntry? literalContext .bin).isSome &&
    (buildObjectEntry? literalContext .wordType).isSome &&
    (buildObjectEntry? literalContext .conv).isSome &&
    (buildObjectEntry? literalContext (.app .omega)).isSome &&
    (buildObjectEntry? literalContext (.app .lin)).isSome &&
    (buildObjectEntry? literalContext (.app .bot)).isNone &&
    (buildObjectEntry? literalContext (.app .zero)).isNone &&
    (literalContext.matchesAt 0 (mkPrimLit 42)).isSome &&
    (literalContext.matchesAt 0 (mkPrimLit 43)).isNone &&
    (buildObjectEntry? literalContext (.conversion 0 0 #[.refl 0])).isSome &&
    (buildObjectEntry? literalContext (.conversion 0 1 #[.refl 0])).isNone &&
    (buildObjectEntry? literalContext (.defEq 0 0 #[.refl 0])).isSome &&
    (buildObjectEntry? literalContext (.defEq 0 1 #[.refl 0])).isNone &&
    (buildObjectEntry? ccCtx (.certCut 10 0)).isSome &&
    (buildObjectEntry? ccCtx (.certCut 0 0)).isNone &&
    (buildObjectEntry? ccCtx (.certCut 10 1)).isNone &&
    isFreeHead (.Shift .downPos) &&
    isFreeHead (.Shift .upNeg) &&
    !isFreeHead (.Prim64 (.lit 0)) &&
    !isFreeHead (.Cut .pos) &&
    !isFreeHead (.Const ⟨0, false, .M0⟩)

end Aurora.Testing.JudgeBook
end
