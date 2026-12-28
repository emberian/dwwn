import Aurora.TreeCli
import Aurora.Protocol.Custody.FifoClaimDemo
import Aurora.DynamicCli
import Aurora.Exec.WorkloadStatements
import Aurora.Lithium.ZkBook.Sample
import Aurora.Exec.EmitC99AprofVerifier

set_option autoImplicit false

open Aurora.Exec Aurora.Exec.Circuit384 Aurora.DynamicCli

private def usage : IO UInt32 := do
  IO.eprintln "       aurora-prove --fifo-exit-demo alice|bob|carol --emit-pin FILE --out PROOF"
  IO.eprintln "Usage: aurora-prove --dynamic-stmt FILE --dynamic-wit FILE --out PROOF [--emit-stmt FILE.bin] [--emit-c99 FILE] [--test-profile]"
  IO.eprintln "       aurora-prove --dynamic-stmt FILE --emit-stmt FILE.bin [--emit-c99 FILE] [--test-profile]"
  IO.eprintln "       aurora-prove (--all-workloads | --workload w1|w2|w3|factor|book) [--out-dir DIR] [--test-profile]"
  IO.eprintln "       aurora-prove --pocket-tree cold:1,diagonal:2,hot:3,upper:4,cold:5 --emit-stmt FILE --out PROOF"
  IO.eprintln "Dynamic circuit statements default to 256 queries per stage."
  IO.eprintln "--test-profile selects (workloads) or admits (--dynamic-stmt) the four-query test profile."
  return 2

private def separatePaths (paths : List String) : IO Bool := do
  let mut seen : List System.FilePath := []
  for name in paths do
    let p : System.FilePath := name
    let resolved ← if ← p.pathExists then IO.FS.realPath p else do
      let some file := p.fileName | return false
      pure ((← IO.FS.realPath (p.parent.getD ".")) / file)
    if seen.contains resolved then return false
    seen := resolved :: seen
  return true

private def circuitProve (test : Bool) (args : List String) : IO UInt32 := do
  let some opts := options ["--dynamic-stmt", "--dynamic-wit", "--out",
      "--emit-stmt", "--emit-c99"] args | return ← usage
  let some stmtPath := opts.lookup "--dynamic-stmt" | return ← usage
  let witPath := opts.lookup "--dynamic-wit"
  let proofPath := opts.lookup "--out"
  let stmtOut := opts.lookup "--emit-stmt"
  let cFile := opts.lookup "--emit-c99"
  if witPath.isSome != proofPath.isSome || (proofPath.isNone && stmtOut.isNone) then
    return ← usage
  if stmtOut.any (·.endsWith ".json") then
    IO.eprintln "--emit-stmt writes a binary statement. Choose a binary destination."
    return 2
  unless ← separatePaths (opts.map Prod.snd) do
    IO.eprintln "Choose separate input and output paths."
    return 2
  let s ← readCircuitStatement stmtPath test
  if let (some witness, some out) := (witPath, proofPath) then
    let wit ← readCircuitWitness witness
    let some bs := proveCircuitBytes384 s wit | do
      IO.eprintln "The private wires do not satisfy the supplied circuit."
      return 1
    IO.FS.writeBinFile out bs
    IO.println s!"{out} {bs.size} bytes ({s.queries} queries per stage)"
  if let some path := stmtOut then
    emitCircuitStatement path s
    IO.println s!"Wrote public circuit to {path}"
  if let some path := cFile then IO.FS.writeFile path emitC99AprofVerifier
  return 0

/-- The hiding salt of a workload proof is drawn from the operating system. -/
private def freshSalt : IO Aurora.Prelude.Digest384 := do
  let bs ← IO.getRandomBytes 48
  let word := fun (i : Nat) =>
    (List.range 8).foldl (fun acc j => acc ||| (bs[8*i+j]!.toUInt64 <<< (8*j).toUInt64)) 0
  return ⟨word 0, word 1, word 2, word 3, word 4, word 5⟩

private def workloadProve (test : Bool) (args : List String) : IO UInt32 := do
  let all := args.contains "--all-workloads"
  let some opts := options ["--out-dir", "--workload"] (args.erase "--all-workloads")
    | return ← usage
  let dir : System.FilePath := (opts.lookup "--out-dir").getD "."
  let requested := opts.lookup "--workload"
  if all == requested.isSome then return ← usage
  let names := ["w1","w2","w3","factor","book"]
  if requested.any (fun w => !names.contains w) then return ← usage
  IO.FS.createDirAll dir
  let k := if test then testLogQueries else shippedLogQueries
  for name in names do
    if requested.isSome && requested != some name then continue
    let salt ← freshSalt
    let built := match name with
      | "w1" => workloadCase .w1StagedIsaBlock salt k
      | "w2" => workloadCase .w2JoinSplit salt k
      | "w3" => workloadCase .w3Mxfp4MicroBlock salt k
      | "factor" => some (factorCase salt k)
      | _ =>
        let book := Aurora.Lithium.ZkCircuit.Sample.book (.sym 106 []) k
        some ⟨book.statement, book.assign Aurora.Lithium.ZkCircuit.Sample.witness, salt⟩
    let some c := built | do
      IO.eprintln s!"FAIL {name}: the run failed its own checks or its program is not well scoped"
      return 1
    let some bs := proveCircuitBytes384 c.statement c.witness | do
      IO.eprintln s!"FAIL {name}: the statement is not admitted or its constraints do not hold"
      return 1
    -- The check below sees the statement and the bytes only.
    unless verifyCircuitBytes384 c.statement bs do
      IO.eprintln s!"FAIL {name}: the byte verifier rejected the fresh proof"
      return 1
    let stmt := dir / s!"{name}.stmt.bin"
    let proof := dir / s!"{name}.aprf"
    emitCircuitStatement stmt.toString c.statement
    IO.FS.writeBinFile proof bs
    IO.println s!"{proof} {bs.size} bytes ({c.statement.queries} queries per stage, {c.statement.numWires} private wires, {c.statement.circuit.rows.length} rows)"
  return 0

def main (args : List String) : IO UInt32 := do
  let test := args.contains "--test-profile"
  let args := args.erase "--test-profile"
  try
    if args.contains "--fifo-exit-demo" then
      let some opts := options ["--fifo-exit-demo","--emit-pin","--out"] args | return ← usage
      let some who := opts.lookup "--fifo-exit-demo" | return ← usage
      let some pin := opts.lookup "--emit-pin" | return ← usage
      let some proof := opts.lookup "--out" | return ← usage
      if test || !(← separatePaths [pin,proof]) then return ← usage
      let seeds ← (List.range 6).mapM fun _ => freshSalt
      let some (roots,raw) := Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo.send who seeds
        | throw (IO.userError "Could not issue a receipt for the signed example")
      IO.FS.writeBinFile pin roots
      IO.FS.writeBinFile proof raw
      IO.println s!"FIFO demo issued to {who} ({roots.size} pin bytes, {raw.size} proof bytes)"
      return 0
    if args.contains "--pocket-tree" then
      let some opts := options ["--pocket-tree","--emit-stmt","--out"] args | return ← usage
      let some plan := opts.lookup "--pocket-tree" | return ← usage
      let some stmt := opts.lookup "--emit-stmt" | return ← usage
      let some proof := opts.lookup "--out" | return ← usage
      if test || !(← separatePaths [stmt,proof]) then return ← usage
      let some orders := Aurora.TreeCli.parse plan | return ← usage
      let seeds ← orders.mapM fun _ => freshSalt
      let some (pub,raw) := Aurora.TreeCli.prove orders seeds
        | throw (IO.userError "Invalid pocket schedule or insufficient balance")
      unless (Aurora.TreeCli.verify pub raw).isSome do
        throw (IO.userError "Pocket tree failed replay")
      IO.FS.writeBinFile stmt pub
      IO.FS.writeBinFile proof raw
      IO.println s!"{orders.length} withdrawals, {pub.size} public bytes, {raw.size} proof bytes"
      return 0
    if args.contains "--dynamic-stmt" then return ← circuitProve test args
    workloadProve test args
  catch err =>
    IO.eprintln s!"FAIL {err}"
    return 1
