import Aurora.DynamicCli
import Aurora.Exec.AprofVerifier

set_option autoImplicit false

open Aurora.Exec Aurora.Exec.Circuit384 Aurora.DynamicCli

open Aurora.Target.Receiver in
private def suite (dir : System.FilePath) : IO UInt32 := do
  let mut casesRun := 0
  let mut envelopes := 0
  for w in [1,2,3] do
    for m in [1,2,3] do
      let file := dir / s!"w{w}-m{m}.aprof"
      let bs ← IO.FS.readBinFile file
      unless verifyBytes bs do
        IO.eprintln s!"FAIL {file}"
        return 1
      -- Re-encode a different, well-framed receiver envelope at the same
      -- statement. Format checks alone must not accept a different mode,
      -- challenge width or digest.
      let some b := decodeAprof bs | return 1
      let e := (replay b).envelope
      let hdr := encodeEnvelopeWords e
      if hdr.length != envelopeWordLen e || envelopeFamily? hdr != some e.backend.family then
        IO.eprintln s!"FAIL {file} envelope length or routing"
        return 1
      let mutants : List AgileProofEnvelope :=
        [{e with secrecy := .pub}, {e with backend.family := .clearWitness},
         {e with backend.challengeBits := e.backend.challengeBits + 2^64},
         {e with payloadDigest.w3 := e.payloadDigest.w3 ^^^ 1},
         {e with statementDigest.w0 := e.statementDigest.w0 ^^^ 1}]
      for bad in mutants do
        let changed := encodeEnvelopeWords bad
        let tail := wireField (hashWords (hashTrace changed))
        if b.receiverTail.length != tail.length then return 1
        let tampered := (bs.extract 0 (bs.size - tail.length)) ++ ByteArray.mk tail.toArray
        if decide (hdr = changed) || tampered == bs || verifyBytes tampered then
          IO.eprintln s!"FAIL {file} envelope"
          return 1
        envelopes := envelopes + 1
      let mut off := 5
      for sec in [ExecProofSection.header,.statementDigest,.commitmentRoot,.sumcheckRound,
          .sealCMask,.pcsOpening,.receiverTail] do
        let bad := tamperSection bs sec
        if bad == bs || verifyBytes bad then
          IO.eprintln s!"FAIL {file} tag {repr sec}"
          return 1
        let n := bs[off+1]!.toNat + 256 * bs[off+2]!.toNat
        if n == 0 || off+3+n > bs.size then return 1
        let j := off + 3 + n/2
        let payload := ByteArray.mk (bs.data.setIfInBounds j (bs[j]! ^^^ 1))
        if payload == bs || verifyBytes payload then
          IO.eprintln s!"FAIL {file} payload {repr sec}"
          return 1
        off := off+3+n
        casesRun := casesRun+1
      if off != bs.size then return 1
  IO.println s!"PASS {envelopes} altered envelope commitments rejected"
  IO.println s!"PASS {casesRun} frame tag flips and {casesRun} payload flips rejected"
  return 0

private def usage : IO UInt32 := do
  IO.eprintln "Usage: aurora-verify [--tamper-suite] --dynamic-stmt FILE --proof FILE"
  IO.eprintln "       aurora-verify FILE... | --tamper-suite DIR"
  return 2

/-- Exercise the public verifier in-process. Each read starts with the same
statement and exactly one changed bit. The input file is never modified. -/
private def circuitSuite (stmt : CircuitDynamicStatement) (bs : ByteArray) : IO UInt32 := do
  let mut data := bs
  for i in [:bs.size] do
    let original := data[i]!
    for bit in [:8] do
      data := data.set! i (original ^^^ (1 <<< bit.toUInt8))
      if verifyCircuitBytes384 stmt data then
        IO.eprintln s!"FAIL accepted flip at byte {i} bit {bit}"
        return 1
    data := data.set! i original
  unless verifyCircuitBytes384 stmt data do
    IO.eprintln "FAIL original proof rejected after bit flips"
    return 1
  IO.println s!"PASS {8 * bs.size} single-bit proof mutations rejected"
  return 0

private def dynamicVerify (args : List String) : IO UInt32 := do
  let (test, args) := match args with
    | "--tamper-suite" :: rest => (true, rest)
    | _ => (false, args)
  let some opts := options ["--dynamic-stmt", "--proof"] args | return ← usage
  let some stmtPath := opts.lookup "--dynamic-stmt" | return ← usage
  let some proofPath := opts.lookup "--proof" | return ← usage
  let bs ← readBounded proofPath (aproofMaxBytes - 1)
  let stmt ← readCircuitStatement stmtPath
  unless verifyCircuitBytes384 stmt bs do
    IO.eprintln s!"FAIL {proofPath}"
    return 1
  if test then return ← circuitSuite stmt bs
  IO.println s!"PASS {proofPath} ({bs.size} bytes)"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["--tamper-suite", dir] := args then return ← suite dir
  if args.isEmpty then return ← usage
  if args.any (·.startsWith "--") then
    try return ← dynamicVerify args
    catch err =>
      IO.eprintln s!"FAIL {err}"
      return 1
  let mut failed := false
  for f in args do
    let bs ← IO.FS.readBinFile f
    if verifyBytes bs then IO.println s!"PASS {f} ({bs.size} bytes)"
    else
      IO.eprintln s!"FAIL {f}"
      failed := true
  return if failed then 1 else 0
