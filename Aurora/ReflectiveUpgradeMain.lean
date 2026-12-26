import Aurora.OS.Evolution.ReflectiveEqSatRatchet
import Aurora.Lithium.ZkBook.Circuit
import Aurora.Lithium.ZkBook.Witness

set_option autoImplicit false

namespace ReflectiveBench

open Aurora.Prelude Aurora.Exec.Circuit384 Aurora.Lithium Aurora.Lithium.ZkCircuit

private def freshSalt : IO Digest384 := do
  let bs ← IO.getRandomBytes 48
  let word := fun (i : Nat) =>
    (List.range 8).foldl (fun acc j => acc ||| (bs[8*i+j]!.toUInt64 <<< (8*j).toUInt64)) 0
  return ⟨word 0, word 1, word 2, word 3, word 4, word 5⟩

/-- Keep pure calls between the timer reads, even under native optimization. -/
@[noinline] private def timed {α β : Type} (label : String) (f : α → β) (x : α) : IO β := do
  let src ← IO.mkRef x
  let dst ← IO.mkRef (none : Option β)
  let start ← IO.monoNanosNow
  dst.set (some (f (← src.get)))
  let stop ← IO.monoNanosNow
  IO.println s!"{label}_ns={stop - start}"
  let some y ← dst.get | throw (IO.userError "Missing timed result")
  return y

private def negativeChecks (policy : PinnedUpgradePolicy) (claim : PrivateUpgradeClaim)
    (finder : Hash256) (raw : ByteArray) : IO Unit := do
  let other := { finder with w0 := finder.w0 ^^^ 1 }
  let old := policy.expectedOldDigest
  let stale := { policy with expectedOldDigest := { old with w0 := old.w0 ^^^ 1 } }
  let goal := claim.book.goal
  let rogue := { goal with rules := goal.rules ++
    [⟨goal.rules.length + 2, .kernelOnly, 0, [], Aurora.Core.Judge.ObjectRules.pattern goal.conclusion⟩] }
  let injected := { claim with book := { claim.book with goal := rogue } }
  if verifyPrivateUpgrade policy claim other raw then
    throw (IO.userError "Accepted a different finder")
  if verifyPrivateUpgrade stale claim finder raw then
    throw (IO.userError "Accepted a stale baseline")
  if verifyPrivateUpgrade policy injected finder raw then
    throw (IO.userError "Accepted an unpinned rule")
  let missing := { claim with book := { claim.book with exactSums := [] } }
  if verifyPrivateUpgrade policy missing finder raw then
    throw (IO.userError "Accepted omitted cost rows")
  let redirected := { claim with book := { claim.book with goal := { goal with rhs := goal.lhs } } }
  if verifyPrivateUpgrade policy redirected finder raw then
    throw (IO.userError "Accepted a reflexive goal")
  let changed := { claim with book := { claim.book with bindings := #[] } }
  if verifyPrivateUpgrade policy changed finder raw then
    throw (IO.userError "Accepted missing settlement coefficients")
  if verifyPrivateUpgrade policy claim finder (raw.extract 0 (raw.size - 1)) then
    throw (IO.userError "Accepted a truncated proof")
  IO.println "Rejected a changed finder, stale baseline, unpinned rule, missing sums, redirected endpoint, missing settlement data and truncated proof."

open Aurora.OS.Evolution

abbrev Inputs := PinnedUpgradePolicy × ReflectiveUpgrade

private def executeDeployment (wire : ReifiedSkewWirePayload) : IO Unit := do
  let some hdr := decodeReifiedSkewHeaderBytes? BoxedWordsTy FlushedQuadTy PackedSoaWordsTy
    (.word 32) (.word 32) wire | throw (IO.userError "Cannot read deployment")
  let st : Aurora.Core.Syntax.MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 100 }
  let .ok state st' := (execDirectWordMigration hdr.flushTerm hdr.migrateTerm
    ((30#64, 60#64), ((0#64, 0#64), 10#64)) st).1 | throw (IO.userError "Migration trapped")
  unless (show BitVec 64 × BitVec 64 from state) == (0x0000003c00000028#64, 0#64) do throw (IO.userError "Incorrect packing")
  let .ok (wit, paid) _ := (execDirectReifiedExit hdr.realizerTerm hdr.exitTerm state 40#32 st').1 |
    throw (IO.userError "Exit trapped")
  unless (show BitVec 32 from wit) == 40#32 && (show BitVec 64 × BitVec 64 from paid) == (0x0000003c00000000#64, 40#64) do
    throw (IO.userError "Unilateral withdrawal failed")
  IO.println "Migrated 30 + 10 pending, withdrew 40, preserved the other balance of 60."

/-- Prove at the shipped query budget, persist the proof and verify its bytes from disk. -/
def run (produce : Hash256 → Option Inputs) (who : Hash256) (out : System.FilePath) : IO UInt32 := do
  let some (policy, u) ← timed "producer" produce who |
    throw (IO.userError "Upgrade certification failed")
  let finder := who
  let claim := u.claim
  let witness := u.witness
  let p := u.projection
  unless p.arena.nodes.size == 22 && p.hidden.length == 2 && p.prims.length == 7 &&
      p.steps.length == 3 && decide (u.words = vaultWords) do
    throw (IO.userError "Unexpected projection or word profile")
  IO.println s!"aurm_bytes={p.bytes.size} public_nodes={p.arena.nodes.size}"
  let s := claim.book.statement
  let gates := s.circuit.rows.length
  let nonlinear := s.circuit.rows.countP fun g =>
    !(g.left.inputs.isEmpty && g.left.wires.isEmpty) &&
    !(g.right.inputs.isEmpty && g.right.wires.isEmpty)
  IO.println s!"wires={s.numWires} public_inputs={s.pubInputs.size} gates={gates} nonlinear={nonlinear} padded_rows={2 ^ s.circuit.depth} queries={s.queries}"
  unless claim.publicCostOk policy finder do
    throw (IO.userError "Pinned policy rejected the claim")
  unless claim.book.publicOk do
    throw (IO.userError "Book failed its public checks")
  unless s.shipped && s.numWires < 16384 && s.admitted do
    throw (IO.userError s!"Circuit exceeds limits or uses another profile. Statement words={s.words.length}")
  let wires ← timed "assign" claim.book.assign witness
  let w : CircuitDynamicWitness := ⟨wires, ← freshSalt⟩
  let some q := claim.book.exactSums.head? | throw (IO.userError "No word sums")
  let altered := { claim.book with exactSums := (q.1, q.2.1, q.2.2 + 1) :: claim.book.exactSums.tail }
  if altered.circuit.evalClear F altered.inputs wires then
    throw (IO.userError "Changed public sum passed the constraints")
  let carry := claim.book.tape.pb claim.book.tapeAt 0 3 63
  if s.circuit.evalClear F s.pubInputs (wires.setIfInBounds carry F.one) then
    throw (IO.userError "Nonzero final carry passed the constraints")
  IO.println s!"statement_words={s.words.length} hidden_nodes={claim.book.hidden} folds={claim.book.prims.length} conversions={claim.book.convSteps}"
  let some raw ← timed "prove" (proveCircuitBytes384 s) w | do
    let idx := s.circuit.rows.findIdx fun g =>
      let t := g.eval F s.pubInputs w.privWires
      decide (F.mul t.1 t.2.1 ≠ t.2.2)
    throw (IO.userError s!"Prover rejected {wires.size} wires. First failed row (zero based) {idx} of {gates}")
  IO.FS.writeBinFile out raw
  let onDisk ← IO.FS.readBinFile out
  unless onDisk.data == raw.data do
    throw (IO.userError "Proof changed on disk")
  unless ← timed "verify" (verifyPrivateUpgrade policy claim finder) onDisk do
    throw (IO.userError "Receiver rejected fresh proof bytes")
  IO.println s!"accepted=true aprf_bytes={onDisk.size}"
  executeDeployment u.wire
  negativeChecks policy claim finder onDisk
  return 0

end ReflectiveBench

open Aurora.Prelude Aurora.OS.Evolution

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "Supply a path for the upgrade proof")
  let finder : Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
  let baseline := Aurora.OS.termStructuralDigest reifiedBoxedFlushTerm
  ReflectiveBench.run (fun who => do
    let u ← certifyVaultUpgrade who baseline
    let policy ← vaultReceiverPolicy? who baseline u.wire u.claim.book.goal.convRoot
    return (policy, u)) finder path
