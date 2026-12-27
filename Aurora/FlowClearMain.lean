/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import Aurora.Protocol.Markets.DealerlessTrioFlowClearing
import Aurora.Protocol.Markets.DealerlessTrioActiveSoundness

/-!
`aurora-flow-clear` executes the 3-party dealerless `(1, 3)` RSS protocol (3 isolated party
instances initialized ONLY with pairwise seeds `(s01, s20)`, `(s12, s01)`, `(s20, s12)`) on the
canonical 48-order batch with off-tick whale walls (`demo48Orders`, `demoLadder`, `reserve = false`),
verifies SPDZ `GF(2^128)` and `𝔽_{Q1}^2` integrity plus wire round-trips, and emits the exact
hex-encoded `ZeroLeakOutcome` and 3-seat `ZLSTK001` `ZeroLeakSeatStock` wire bytes.
-/

open Aurora.Protocol.Markets.DealerlessTrioFlowClearing
open Aurora.Exec.KeccakDuplexMerkle

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def toHex (bs : ByteArray) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty (bs.size * 2)
  for h : i in [0:bs.size] do
    let b := bs[i].toNat
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0x0f))
  String.ofList out.toList

def main (args : List String) : IO UInt32 := do
  let some (st0, st1, st2, out) := runDealerlessTrio48OrderDemo 2 2
    | do
      IO.eprintln "aurora-flow-clear: FAIL the seats aborted (too few mask candidates below Q1)"
      return 1
  let p0 := st0.entries[0]!.prep
  let p1 := st1.entries[0]!.prep
  let p2 := st2.entries[0]!.prep
  unless verifyTrioStockConsistency p0 p1 p2 do
    IO.eprintln "aurora-flow-clear: FAIL stock consistency check"
    return 1
  let b0 := st0.toBytes
  let b1 := st1.toBytes
  let b2 := st2.toBytes
  unless ZeroLeakSeatStock.fromBytes? b0 == some st0 &&
      ZeroLeakSeatStock.fromBytes? b1 == some st1 &&
      ZeroLeakSeatStock.fromBytes? b2 == some st2 do
    IO.eprintln "aurora-flow-clear: FAIL ZLSTK001 wire round-trip"
    return 1
  let outBytes := out.toBytes
  unless ZeroLeakOutcome.fromBytes? outBytes == some out do
    IO.eprintln "aurora-flow-clear: FAIL ZeroLeakOutcome wire round-trip"
    return 1
  unless dealerless48OrderAuditCheck do
    IO.eprintln "aurora-flow-clear: FAIL dealerless48OrderAuditCheck"
    return 1
  unless Aurora.Protocol.Markets.DealerlessTrioActiveSoundness.dealerlessActiveSoundnessAuditCheck do
    IO.eprintln "aurora-flow-clear: FAIL dealerlessActiveSoundnessAuditCheck"
    return 1
  let h0 := hash256ToBytes (keccak256Bytes b0)
  let h1 := hash256ToBytes (keccak256Bytes b1)
  let h2 := hash256ToBytes (keccak256Bytes b2)
  IO.println s!"AURORA_FLOW_CLEAR_ORDERS={demo48Orders.length}"
  IO.println s!"AURORA_FLOW_CLEAR_TICK={out.tick}"
  IO.println s!"AURORA_FLOW_CLEAR_MATCHED_LOTS={out.matchedLots}"
  IO.println s!"AURORA_FLOW_CLEAR_CANDIDATES={out.candidates.length}"
  for c in out.candidates do
    IO.println s!"AURORA_FLOW_CLEAR_CAND=tick:{c.clear.tick},price:{c.clear.price},size:{c.clear.size},k_buy:{c.clear.kBuy},k_sell:{c.clear.kSell},bought:{c.boughtGrains},sold:{c.soldGrains}"
  IO.println s!"AURORA_FLOW_CLEAR_OUTCOME_LEN={outBytes.size}"
  IO.println s!"OUTCOME_HEX={toHex outBytes}"
  IO.println s!"STOCK_SEAT0_LEN={b0.size}"
  IO.println s!"STOCK_SEAT1_LEN={b1.size}"
  IO.println s!"STOCK_SEAT2_LEN={b2.size}"
  IO.println s!"STOCK_SEAT0_KECCAK256={toHex h0}"
  IO.println s!"STOCK_SEAT1_KECCAK256={toHex h1}"
  IO.println s!"STOCK_SEAT2_KECCAK256={toHex h2}"
  match args with
  | ["--write-dir", dir] =>
    let d : System.FilePath := dir
    IO.FS.createDirAll d
    IO.FS.writeBinFile (d / "aurora_dwwn_48order_outcome.bin") outBytes
    IO.FS.writeBinFile (d / "aurora_dwwn_stock_seat0.bin") b0
    IO.FS.writeBinFile (d / "aurora_dwwn_stock_seat1.bin") b1
    IO.FS.writeBinFile (d / "aurora_dwwn_stock_seat2.bin") b2
    IO.println s!"WROTE_FIXTURES_DIR={dir}"
  | ["--stocks-hex"] =>
    IO.println s!"STOCK_SEAT0_HEX={toHex b0}"
    IO.println s!"STOCK_SEAT1_HEX={toHex b1}"
    IO.println s!"STOCK_SEAT2_HEX={toHex b2}"
  | _ =>
    IO.println s!"STOCK_SEAT0_HEAD_HEX={toHex (b0.extract 0 64)}"
    IO.println s!"STOCK_SEAT1_HEAD_HEX={toHex (b1.extract 0 64)}"
    IO.println s!"STOCK_SEAT2_HEAD_HEX={toHex (b2.extract 0 64)}"
  return 0
