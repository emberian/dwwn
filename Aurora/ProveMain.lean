import Aurora.DynamicCli
import Aurora.Exec.AprofVerifier
import Aurora.Exec.EmitC99AprofVerifier

set_option autoImplicit false

open Aurora.Exec Aurora.Exec.Circuit384 Aurora.DynamicCli

private def usage : IO UInt32 := do
  IO.eprintln "Usage: aurora-prove --dynamic-stmt FILE --dynamic-wit FILE --out PROOF [--emit-stmt FILE.bin] [--emit-c99 FILE]"
  IO.eprintln "       aurora-prove --dynamic-stmt FILE --emit-stmt FILE.bin [--emit-c99 FILE]"
  IO.eprintln "       aurora-prove (--all-workloads | --workload w1|w2|w3) [--out-dir DIR] [--emit-c99 FILE]"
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

private def circuitProve (args : List String) : IO UInt32 := do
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
  let s ← readCircuitStatement stmtPath
  if let (some witness, some out) := (witPath, proofPath) then
    let wit ← readCircuitWitness witness
    let some bs := proveCircuitBytes384 s wit | do
      IO.eprintln "The private wires do not satisfy the supplied circuit."
      return 1
    IO.FS.writeBinFile out bs
    IO.println s!"{out} {bs.size} bytes"
  if let some path := stmtOut then
    emitCircuitStatement path s
    IO.println s!"Wrote public circuit to {path}"
  if let some path := cFile then IO.FS.writeFile path emitC99AprofVerifier
  return 0

def main (args : List String) : IO UInt32 := do
  if args.contains "--dynamic-stmt" then
    try return ← circuitProve args
    catch err =>
      IO.eprintln s!"FAIL {err}"
      return 1
  let allWorkloads := args.contains "--all-workloads"
  let some opts := options ["--out-dir", "--workload", "--emit-c99"]
      (args.erase "--all-workloads") | return ← usage
  let dir : System.FilePath := (opts.lookup "--out-dir").getD "."
  let requested := opts.lookup "--workload"
  if allWorkloads == requested.isSome then return ← usage
  if requested.any (fun w => !["w1","w2","w3"].contains w) then return ← usage
  IO.FS.createDirAll dir
  if let some path := opts.lookup "--emit-c99" then
    IO.FS.writeFile path emitC99AprofVerifier
  let mut count := 0
  for w in [ExecWorkloadId.w1StagedIsaBlock, .w2DreggFiJoinSplit, .w3Mxfp4MicroBlock] do
    let label := s!"w{workloadNumber w}"
    if requested.isSome && requested != some label then continue
    for m in [ExecBackendMode.gentleWhirOpeningShipped,.akitaWhiteoutAjtai,.voleInTheHeadQuicksilver] do
      let file := dir / s!"{label}-m{backendNumber m}.aprof"
      let r := runProver w m
      let bs := encodeAprof r.bundle
      if !r.accept || bs.size >= aproofMaxBytes then
        IO.eprintln s!"FAIL {file} execution={r.execution.ok} opening={r.opening.valid} words={r.opening.words.length} sumcheck={r.sumcheck.valid}"
        return 1
      IO.FS.writeBinFile file bs
      IO.println s!"{file} {bs.size} bytes"
      count := count+1
  return if count > 0 then 0 else 2
