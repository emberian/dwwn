import Aurora.DynamicCli
import Aurora.Exec.CircuitWire

set_option autoImplicit false

open Aurora.Exec Aurora.Exec.Circuit384 Aurora.DynamicCli

private def usage : IO UInt32 := do
  IO.eprintln "Usage: aurora-verify [--tamper-suite] [--test-profile] --dynamic-stmt FILE --proof FILE"
  IO.eprintln "       aurora-verify [--tamper-suite] [--test-profile] --workload-dir DIR"
  IO.eprintln "The verifier reads a public statement and proof bytes. It never runs a prover."
  IO.eprintln "A statement below 256 queries per stage is refused unless --test-profile is given."
  return 2

/-- Exercise the public verifier in-process. Each read starts with the same
statement and exactly one changed bit. The input file is never modified.
Proofs up to 64 KiB have every bit flipped. Larger proofs are sampled at a
fixed stride of bit positions, about fifty thousand flips. -/
private def circuitSuite (stmt : CircuitDynamicStatement) (bs : ByteArray) : IO UInt32 := do
  let bits := 8 * bs.size
  let stride := if bs.size ≤ 65536 then 1 else bits / 50000 + 1
  let mut data := bs
  let mut flips := 0
  let mut pos := 0
  while pos < bits do
    let i := pos / 8
    let original := data[i]!
    data := data.set! i (original ^^^ (1 <<< (pos % 8).toUInt8))
    if verifyCircuitBytes384 stmt data then
      IO.eprintln s!"FAIL accepted flip at byte {i} bit {pos % 8}"
      return 1
    data := data.set! i original
    flips := flips + 1
    pos := pos + stride
  unless verifyCircuitBytes384 stmt data do
    IO.eprintln "FAIL original proof rejected after bit flips"
    return 1
  IO.println s!"PASS {flips} single-bit proof mutations rejected (stride {stride} of {bits} bits)"
  return 0

private def verifyPair (suite test : Bool) (stmtPath proofPath : String) : IO UInt32 := do
  let bs ← readBounded proofPath (circuitProofMaxBytes - 1)
  let stmt ← readCircuitStatement stmtPath test
  unless verifyCircuitBytes384 stmt bs do
    IO.eprintln s!"FAIL {proofPath}"
    return 1
  IO.println s!"PASS {proofPath} ({bs.size} bytes, {stmt.queries} queries per stage)"
  if suite then return ← circuitSuite stmt bs
  return 0

def main (args : List String) : IO UInt32 := do
  let suite := args.contains "--tamper-suite"
  let test := args.contains "--test-profile"
  let args := (args.erase "--tamper-suite").erase "--test-profile"
  try
    let some opts := options ["--dynamic-stmt", "--proof", "--workload-dir"] args | return ← usage
    if let some dir := opts.lookup "--workload-dir" then
      if opts.length != 1 then return ← usage
      let dir : System.FilePath := dir
      for name in ["w1","w2","w3","factor"] do
        let rc ← verifyPair suite test (dir / s!"{name}.stmt.bin").toString
          (dir / s!"{name}.aprf").toString
        if rc != 0 then return rc
      return 0
    let some stmtPath := opts.lookup "--dynamic-stmt" | return ← usage
    let some proofPath := opts.lookup "--proof" | return ← usage
    verifyPair suite test stmtPath proofPath
  catch err =>
    IO.eprintln s!"FAIL {err}"
    return 1
