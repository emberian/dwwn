import Aurora.Exec.CircuitExtraction

/-!
Run with `lake env lean --run tools/CheckCircuitExtraction.lean`.
The default exercises a nonzero product circuit and erasures that touch
all four aligned interpolation blocks. Pass `--large` to exercise 129 wires
and the largest admitted table in addition to the default checks. A native
build of the driver is recommended for the larger cases.
-/
set_option autoImplicit false

open Aurora.Prelude Aurora.Exec Aurora.Exec.Scaled Aurora.Exec.Circuit384
open Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit

@[noinline] private def pack (n : Nat) (f : Tab) : Array W :=
  Array.ofFn fun i : Fin n => f i.val

/-- Use positions beyond the multiplication gate as well. The output must
recover every value, including wires unconstrained by the circuit. -/
private def assignment (n : Nat) (logQ : Nat := testLogQueries) :
    CircuitDynamicStatement × CircuitDynamicWitness :=
  let x : W := ⟨101, 0xfeed, 0xbeef⟩
  let y : W := ⟨112, 0xaa, 0xbb⟩
  let wire := fun i => SparseAffine.mk gf192Zero [] [(i,gf192One)]
  let gate : GateRow W := ⟨wire 0, wire 1, ⟨gf192Zero,[(0,gf192One)],[]⟩⟩
  let s : CircuitDynamicStatement :=
    { circuit := ⟨[gate],1⟩, pubInputs := #[gf192MulExec x y], numWires := n, logQueries := logQ }
  let v := #[x,y] ++ Array.ofFn (fun i : Fin (n-2) =>
    ⟨i.val.toUInt64, i.val.toUInt64 + 1, 0xabc⟩)
  (s,⟨v,⟨11,22,33,44,55,66⟩⟩)

/-- Exclude leaf inputs before the commitment cutoff and append them after
it. Even if all leaves are eventually queried, later observations cannot
fill the holes in the pre-challenge log. -/
private def transcript (log : PreChallenge384) (missing : Nat) : PreChallenge384 :=
  let sz := log.rows.length
  let keep := fun (q : SaltedRow × Nat) => decide ((q.2 * 13 + 11) % sz ≥ missing)
  let earlier : List PreChallenge384.Query := (log.rows.zipIdx.filter keep).map fun q => Sum.inr q.1
  let later : List PreChallenge384.Query := (log.rows.zipIdx.filter fun q => !(keep q)).map fun q => Sum.inr q.1
  let pre := earlier ++ log.compressions.map Sum.inl
  PreChallenge384.before (pre ++ later) pre.length

private def check (n : Nat) (boundary : Bool) (logQ : Nat := testLogQueries) : IO Unit := do
  let (s,wit) := assignment n logQ
  unless ValidCircuitWitness s wit do throw (IO.userError "invalid product witness")
  let bank := witnessBank s wit
  let mask := maskBank s wit
  let o := Scaled384.commitSalted s.depth 2 (witnessSalts wit 0) [bank.read, mask.read]
  let root := o.tree.root
  let log := PreChallenge384.ofOracle o
  let size := log.rows.length
  let radius := 3*size/8
  let full := pack (2^s.depth) bank.read
  let fullMask := pack (2^s.depth) mask.read
  let cases := if boundary then [0,1,radius,radius+1,size] else [0]
  for missing in cases do
    let pre := transcript log missing
    unless pre.rows.length + missing = size do throw (IO.userError "wrong prefix length")
    let got := extractTables384 s.depth root pre
    if missing ≤ radius then
      unless got = some (full, fullMask) do
        throw (IO.userError s!"table mismatch with {missing} missing rows")
      let some w := extractCircuitWitness384 s root pre | throw (IO.userError "wire extraction failed")
      unless w.privWires = wit.privWires ∧ ValidCircuitWitness s w = true do
        throw (IO.userError "wire mismatch")
    else
      unless got.isNone do throw (IO.userError "table accepted outside the decoding radius")
    IO.println s!"PASS wires={n} table={full.size} rows={size} missing={missing} recovered={got.isSome}"
  if boundary then
    unless (extractCircuitWitness384 s root {log with compressions := []}).isNone do
      throw (IO.userError "missing parent accepted")
    unless (extractCircuitWitness384 s {root with w0 := root.w0 + 1} log).isNone do
      throw (IO.userError "different root accepted")

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--large"] do
    throw (IO.userError "expected no arguments or --large")
  check 7 true
  if args == ["--large"] then
    check 129 true shippedLogQueries
    check CircuitDynamicStatement.maxBank false shippedLogQueries
