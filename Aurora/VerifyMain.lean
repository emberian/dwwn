import Aurora.TreeCli
import Aurora.Protocol.Custody.FifoClaimDemo
import Aurora.DynamicCli
import Aurora.Exec.CircuitWire
import Aurora.Lithium.ZkBook.Circuit
import Aurora.Lithium.ZkBook.Sample

set_option autoImplicit false

open Aurora.Exec Aurora.Exec.Circuit384 Aurora.DynamicCli

open Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection (Indexed)
open Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt

-- Public facts about the local fixture. Keep note keys, openings, individual
-- spend tags and other holders' instructions out of these diagnostics.
private def fifoCheckpoint (t : Indexed) : Lean.Json :=
  let l := t.market.ledger
  let h := l.root
  Lean.Json.mkObj [
    ("height", .num t.market.pipeline.clearCursor),
    ("root", .arr (#[h.w0, h.w1, h.w2, h.w3].map fun x => .num x.toNat)),
    ("nextLeaf", .num l.nextLeaf),
    ("firstNoteSpent", .bool (l.spent Funded.spent0)),
    ("locked", .num t.market.book.home.lockedCollateral),
    ("positions", .num t.rows.size)]

private def usage : IO UInt32 := do
  IO.eprintln "       aurora-verify --fifo-exit-demo alice|bob|carol --pin FILE --proof PROOF [--committed FILE [--through 1|2] [--with-checkpoint]]"
  IO.eprintln "       aurora-verify --fifo-inspect-demo --through 1|2 --committed FILE"
  IO.eprintln "       aurora-verify --fifo-advance-demo --pin FILE --proof PROOF --committed FILE [--with-checkpoint]"
  IO.eprintln "Usage: aurora-verify [--tamper-suite] [--test-profile] --dynamic-stmt FILE --proof FILE"
  IO.eprintln "       aurora-verify [--tamper-suite] [--test-profile] --workload-dir DIR"
  IO.eprintln "       --tamper-suite takes [--flip-start BIT] [--flip-stride BITS]"
  IO.eprintln "       aurora-verify --pocket-tree FILE --proof FILE"
  IO.eprintln "The verifier reads a public statement and proof bytes. It never runs a prover."
  IO.eprintln "A statement below 256 queries per stage is refused unless --test-profile is given."
  return 2

/-- Exercise the public verifier in-process. Each read starts with the same
statement and exactly one changed bit. The input file is never modified.
Proofs up to 8 KiB have every bit flipped. Larger proofs are sampled at a
fixed stride of bit positions, about eight thousand flips: one rejected
flip of a 256-query proof costs most of a full verification. The command line
can fix the first position and the stride instead, so that several processes
cover every bit between them. -/
private def circuitSuite (stmt : CircuitDynamicStatement) (bs : ByteArray)
    (start : Nat) (stride? : Option Nat) : IO UInt32 := do
  let bits := 8 * bs.size
  let stride := stride?.getD (if bs.size ≤ 8192 then 1 else bits / 8192 + 1)
  let mut data := bs
  let mut flips := 0
  let mut pos := start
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

private def verifyPair (suite test : Bool) (start : Nat) (stride? : Option Nat)
    (stmtPath proofPath : String) : IO UInt32 := do
  let bs ← readBounded proofPath (circuitProofMaxBytes - 1)
  let stmt ← readCircuitStatement stmtPath test
  unless verifyCircuitBytes384 stmt bs do
    IO.eprintln s!"FAIL {proofPath}"
    return 1
  IO.println s!"PASS {proofPath} ({bs.size} bytes, {stmt.queries} queries per stage)"
  if suite then return ← circuitSuite stmt bs start stride?
  return 0

def main (args : List String) : IO UInt32 := do
  let suite := args.contains "--tamper-suite"
  let test := args.contains "--test-profile"
  let args := (args.erase "--tamper-suite").erase "--test-profile"
  try
    if args.contains "--fifo-inspect-demo" then
      if suite || test then return ← usage
      let some opts := options ["--through","--committed"] (args.erase "--fifo-inspect-demo") | return ← usage
      let some path := opts.lookup "--committed" | return ← usage
      let some height := opts.lookup "--through" | return ← usage
      unless height == "1" || height == "2" do return ← usage
      let log ← readBounded path (3 * 6 * 48)
      let some live := Demo.recover (if height == "1" then 1 else 2) log
        | throw (IO.userError "Rejected FIFO checkpoint or payment history")
      IO.println (fifoCheckpoint live).compress
      return 0
    let advance := args.contains "--fifo-advance-demo"
    if advance || args.contains "--fifo-exit-demo" then
      if suite || test then return ← usage
      let detailed := args.contains "--with-checkpoint"
      let args := args.erase "--with-checkpoint"
      let keys := if advance then ["--pin","--proof","--committed"]
        else ["--fifo-exit-demo","--pin","--proof","--committed","--through"]
      let some opts := options keys (args.erase "--fifo-advance-demo") | return ← usage
      let some pin := opts.lookup "--pin" | return ← usage
      let some proof := opts.lookup "--proof" | return ← usage
      let roots ← readBounded pin (6 * 48)
      let raw ← readBounded proof (6 * (Aurora.Proof.VirtualSpartanMosaic.mosaicOpeningByteCap + 2048))
      if advance then
        let some path := opts.lookup "--committed" | return ← usage
        let log ← readBounded path (2 * 6 * 48)
        let some (before,after) := Demo.advance log roots raw
          | throw (IO.userError "Rejected FIFO extension")
        let checkpoints := if detailed then
          [("before", fifoCheckpoint before), ("after", fifoCheckpoint after)] else []
        IO.println (Lean.Json.mkObj (("height", .num after.market.pipeline.clearCursor) :: checkpoints)).compress
        return 0
      let some who := opts.lookup "--fifo-exit-demo" | return ← usage
      if let some path := opts.lookup "--committed" then
        let height := (opts.lookup "--through").getD "1"
        unless height == "1" || height == "2" do return ← usage
        let log ← readBounded path (3 * 6 * 48)
        let some (live,updated,fresh,words) := Demo.submit who log roots raw (if height == "1" then 1 else 2)
          | throw (IO.userError "Rejected FIFO history, receipt or claim")
        let added := updated.extract log.size updated.size
        let reply : List (String × Lean.Json) := [("fresh", .bool fresh),
          ("instruction", .arr (words.toArray.map fun x => .num x.toNat))]
        let extra := if detailed then
          [("append", Lean.Json.arr (added.data.map fun x => .num x.toNat)),
           ("checkpoint", fifoCheckpoint live)] else []
        IO.println (Lean.Json.mkObj (reply ++ extra)).compress
        return 0
      if detailed || (opts.lookup "--through").isSome then return ← usage
      let some payment := Demo.receive who roots raw
        | throw (IO.userError "Rejected FIFO receipt or claim")
      IO.println s!"PASS FIFO demo {who}: proceeds={payment.proceeds} refund={payment.refund} replay=refused"
      return 0
    if args.contains "--pocket-tree" then
      if suite || test then return ← usage
      let some opts := options ["--pocket-tree","--proof"] args | return ← usage
      let some stmt := opts.lookup "--pocket-tree" | return ← usage
      let some proof := opts.lookup "--proof" | return ← usage
      let pub ← readBounded stmt (16 + 100 * 64)
      let raw ← readBounded proof (100 * (Aurora.Proof.VirtualSpartanMosaic.mosaicOpeningByteCap + 2048))
      let some z := Aurora.TreeCli.verify pub raw | throw (IO.userError "Invalid pocket tree")
      let [ram] := z.front.acc.ramBoundary | throw (IO.userError "Missing pocket boundary")
      IO.println s!"PASS {ram.preVal} → {ram.postVal}, {z.events.length} merges, {raw.size} proof bytes"
      return 0
    let some opts := options ["--dynamic-stmt", "--proof", "--workload-dir",
      "--flip-start", "--flip-stride"] args | return ← usage
    let number := fun (key : String) => (opts.lookup key).mapM String.toNat?
    let some start? := number "--flip-start" | return ← usage
    let some stride? := number "--flip-stride" | return ← usage
    if stride? == some 0 || (!suite && (start?.isSome || stride?.isSome)) then return ← usage
    let opts := opts.filter fun o => !o.1.startsWith "--flip-"
    let start := start?.getD 0
    if let some dir := opts.lookup "--workload-dir" then
      if opts.length != 1 then return ← usage
      let dir : System.FilePath := dir
      for name in ["w1","w2","w3","factor","book"] do
        let rc ← verifyPair suite test start stride? (dir / s!"{name}.stmt.bin").toString
          (dir / s!"{name}.aprf").toString
        if rc != 0 then return rc
      -- The book's receiver starts from the goal, not from the statement file.
      unless test do
        let raw ← readBounded (dir / "book.aprf").toString (circuitProofMaxBytes - 1)
        unless (Aurora.Lithium.ZkCircuit.Sample.book (.sym 106 [])).verify raw do
          IO.eprintln "FAIL the book receiver rejected book.aprf"
          return 1
        IO.println "PASS book.aprf against the statement computed from its goal"
      return 0
    let some stmtPath := opts.lookup "--dynamic-stmt" | return ← usage
    let some proofPath := opts.lookup "--proof" | return ← usage
    verifyPair suite test start stride? stmtPath proofPath
  catch err =>
    IO.eprintln s!"FAIL {err}"
    return 1
