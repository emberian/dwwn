/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import Aurora.Core.Syntax
import Aurora.Hardware.TimelineSilicon
import Aurora.Target.TwoStratumReceiver
import Aurora.Target.SbpfV3Emit
import Aurora.Target.JauneEvmEmit
import Aurora.Target.ZeroGcC99Wasm
import Aurora.Target.CirctTimelineEmit

/-!
# `Aurora.CompileMain` — Verified Multi-Target Verifier Codegen CLI (`lake exe aurora-compile`)

Emits runtime kernels for two algebraic checks over four caller-authenticated words.
The example Merkle path is closed and tested separately. The SBPF output is a
predicate (1 valid, 0 invalid), not a Solana transaction entry point. EVM output
is runtime code, returning the word 1 on success and reverting on rejection.
- `--target c99`         : freestanding zero-GC C99 (`aurora_verifier.c`)
- `--target wasm`        : binary and text WebAssembly (`aurora_verifier.wasm`, `aurora_verifier.wat`, `≤ 60 MiB` static cap)
- `--target sbpfv3`      : Solana `SBPFv3` 8-byte little-endian bytecode (`aurora_verifier.sbpf.{bin,hex}`)
- `--target evm-cancun`  : Cancun `p251` commitment-free EVM bytecode (`aurora_verifier_cancun.evm.{bin,hex}`)
- `--target evm-eip8288` : EIP-8288 `MULFIELD (0x1f)` `GF2_192` EVM bytecode (`aurora_verifier_eip8288.evm.{bin,hex}`)
- `--target circt-sv`    : `CIRCT` `Seq.CompReg` SystemVerilog (`aurora_past_pipe.sv`)
- `--target all`         : emits all targets and test drivers into `--out-dir <dir>`
- `--self-test`          : runs in-Lean differential acceptance/forgery checks across all backends
-/

namespace Aurora.CompileMain

open Aurora.Core.Syntax
open Aurora.Hardware
open Aurora.Target.Receiver
open Aurora.Target.SbpfV3
open Aurora.Target.JauneEvm
open Aurora.Target.NativeWasm
open Aurora.Target.Circt

/-! ## 1. Nontrivial Multi-Gate Two-Stratum Demo Verifier Kernel -/

def demoVopsBv64 : List (VOp (BitVec 64)) := productFoldVops 3#64 5#64

/-! ## 2. Hex & Raw Binary Formatting Helpers -/

def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

def byteToHex (b : UInt8) : String :=
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def bytesToHex (bs : List UInt8) : String :=
  String.join (bs.map byteToHex)

def listToByteArray (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-! ## 3. Multi-Target Artifact Generation & Self-Test -/

def demoWasm : List Wasm128Insn := compileVProgToWasm128 demoWireBase demoVopsU64

def demoPages : Nat := 16

def emitWasmBytes : List UInt8 := emitWasmBinaryModule demoWasm demoPages

def emitC99Text : String :=
  let stmt := compileVProgToC99 demoVopsU64
  renderC99Verifier demoVopsU64.length stmt (some 4)

def emitWasmWatText : String :=
  let n := wasmInputCount demoWasm
  renderWasm128Wat n (wasmLocalCount n demoWasm) demoPages demoWasm

def emitSbpfBytes : List UInt8 := verifierWords.flatMap wordToBytesLE

def emitEvmCancunBytes : List UInt8 := emitEvmBytes cancunVerifierOps

def emitEvmEip8288Bytes : List UInt8 := emitEvmBytes mulfieldVerifierOps

def emitCirctSvText : String :=
  let net := compileVProgToCirct demoVopsBv64
  let clk : ClockDomain := { id := 0, periodPs := 1000, periodPos := by decide }
  let win : EventWindow := mkEventWindow clk 0 (net.stageLatency + 2) (Nat.succ_pos _)
  let cap : Aurora.Hardware.ResCap := { unitId := 0, ii := 1, ii_pos := by decide }
  renderCirctSystemVerilog "aurora_past_pipe" 4 cap win net

/-- Run in-Lean self-test verifying both valid and 1-bit forged witnesses across all 6 targets. -/
def runSelfTest : IO UInt32 := do
  -- Valid witness: a=7, b=11, c=77 (=7*11), d=76 (=3*7 + 5*11)
  let validU64 : List UInt64 := [7, 11, 77, 76]
  let forgedU64 : List UInt64 := [7, 11, 76, 76] -- 1-bit flip on c (77 ^^^ 1 = 76)
  let validNat : List Nat := [7, 11, 77, 76]
  let forgedNat : List Nat := [7, 11, 76, 76]
  let validBv : List (BitVec 64) := [7#64, 11#64, 77#64, 76#64]
  let forgedBv : List (BitVec 64) := [7#64, 11#64, 76#64, 76#64]
  -- Valid GF2_192 witness: a=7, b=11, c=mul(7,11), d=add(mul(3,7), mul(5,11))
  let aG := gf192OfNat 7
  let bG := gf192OfNat 11
  let cG := GF2_192.mul aG bG
  let dG := GF2_192.add (GF2_192.mul (gf192OfNat 3) aG) (GF2_192.mul (gf192OfNat 5) bG)
  let forgedCG := GF2_192.add cG GF2_192.one
  let validG : List GF2_192 := [aG, bG, cG, dG]
  let forgedG : List GF2_192 := [aG, bG, forgedCG, dG]

  -- 1. Two-stratum shell + plain kernel
  let initSh : ShellState := { transcript := [], squeezes := 0, ok := true }
  let resValid := evalTwoStratum defaultCompress256 (fun ws s => UInt64.ofNat (ws.length + s))
    (plainReceiverAlg u64RingModel) initSh validU64 demoTwoStratumU64
  let resForged := evalTwoStratum defaultCompress256 (fun ws s => UInt64.ofNat (ws.length + s))
    (plainReceiverAlg u64RingModel) initSh forgedU64 demoTwoStratumU64

  -- 2. Freestanding C99 semantics
  let c99Stmt := compileVProgToC99 demoVopsU64
  let c99Valid := (evalC99Stmt (initC99State validU64) c99Stmt).ok
  let c99Forged := (evalC99Stmt (initC99State forgedU64) c99Stmt).ok

  -- 3. WASM128 semantics + 60 MiB ceiling
  let wasmInsns := demoWasm
  let wasmValid := (runWasm128 (initWasm128State validU64 demoPages) wasmInsns).locals 0 == 1
  let wasmForged := (runWasm128 (initWasm128State forgedU64 demoPages) wasmInsns).locals 0 == 1
  let wasmCeilOk := checkWasm60MiBCeiling demoPages

  -- Read back the wire format and run only mounted VM steps for verdicts.
  let raw := listToByteArray emitSbpfBytes
  let words := (List.range (raw.size / 8)).map fun i =>
    Aurora.Mounts.SvmMount.loadLE64 raw (8 * i) 8
  let sbpf := runMountedSbpf words
  let cancun := fun xs => runMountedEvm emitEvmCancunBytes (encodeCalldata xs)
  let mulfield := fun (xs : List GF2_192) => runMountedEvm emitEvmEip8288Bytes (encodeCalldata (xs.map packGF192))
  let wide := gf192OfNat (2^187 + 2^85 + 7)
  let wideC := GF2_192.mul wide bG
  let wideD := GF2_192.add (GF2_192.mul (gf192OfNat 3) wide) (GF2_192.mul (gf192OfNat 5) bG)
  let highBit := gf192OfNat (2^191)
  let highConst : UInt64 := 0x12345678fedcba98
  let constantProg : TwoStratumProg UInt64 :=
    { bindings := [], shell := [], vops := [.loadInput 0, .loadConst highConst,
        .subWires 0 1, .assertZero 2] }
  let constantWords := (compileTwoStratumToSbpf 1 constantProg).map encodeInsnWord
  let failedShell := { demoTwoStratumU64 with
    shell := [.checkBoundary .authenticatedInput demoLeaf demoSib0] }
  let badWords := (compileTwoStratumToSbpf demoWireBase failedShell).map encodeInsnWord

  -- 7. CIRCT Seq.CompReg pipeline semantics
  let net := compileVProgToCirct demoVopsBv64
  let circtValid :=
    (runCirctCycles (fun i => vTapeGet bv64RingModel validBv i) net (net.stageLatency + 1) initCirctState).ok
  let circtForged :=
    (runCirctCycles (fun i => vTapeGet bv64RingModel forgedBv i) net (net.stageLatency + 1) initCirctState).ok

  let checks : List (String × Bool) :=
    [ ("two-stratum-valid",  resValid.accepted == true)
    , ("two-stratum-forged", resForged.accepted == false)
    , ("c99-valid",          c99Valid == true)
    , ("c99-forged",         c99Forged == false)
    , ("wasm128-valid",      wasmValid == true && wasmCeilOk)
    , ("wasm128-forged",     wasmForged == false)
    , ("wasm-binary-size", emitWasmBytes.length == wasmBinaryModuleLength demoWasm demoPages)
    , ("wasm-abi", wasmInputCount demoWasm == 4 && wasmPages 961 == 960)
    , ("wasm-leb", wasmUleb 624485 == [0xe5, 0x8e, 0x26] &&
        wasmSlebAux 9 (-624485) == [0x9b, 0xf1, 0x59])
    , ("sbpfv3-decode", raw.size == 8 * verifierWords.length && words == verifierWords &&
        words.all fun w => (Aurora.Mounts.SvmMount.decodeSvmV3 w).isSome)
    , ("SvmMount-valid", sbpf validU64 == some 1)
    , ("SvmMount-forged", sbpf forgedU64 == some 0)
    , ("SvmMount-affine", sbpf [7,11,77,77] == some 0)
    , ("SvmMount-shell", runMountedSbpf badWords validU64 == some 0)
    , ("SvmMount-imm64", runMountedSbpf constantWords [highConst] == some 1 &&
        runMountedSbpf constantWords [highConst ^^^ 1] == some 0)
    , ("SvmMount-truncated-input", sbpf [7,11,77] == none)
    , ("cancun-sidecar", demoTwoStratumP251.isCommitmentFree && checkEip170Fits cancunVerifierOps)
    , ("JauneEvmMount-cancun-valid", cancun validNat == some true)
    , ("JauneEvmMount-cancun-forged", cancun forgedNat == some false)
    , ("JauneEvmMount-cancun-affine", cancun [7,11,77,77] == some false)
    , ("JauneEvmMount-cancun-wrap", cancun [p251-1, 2, p251-2, 7] == some true)
    , ("eip8288-size", checkEip170Fits mulfieldVerifierOps && countMulfieldOps mulfieldVerifierOps == 3)
    , ("JauneEvmMount-eip8288-valid", mulfield validG == some true)
    , ("JauneEvmMount-eip8288-forged", mulfield forgedG == some false)
    , ("JauneEvmMount-eip8288-high-limbs", mulfield [wide,bG,wideC,wideD] == some true &&
        mulfield [wide,bG,wideC,GF2_192.add wideD highBit] == some false)
    , ("JauneEvmMount-length", cancun [] == some false && mulfield [] == some false &&
        cancun (validNat ++ [0]) == some false)
    , ("JauneEvmMount-canonical", cancun [p251+7,11,77,76] == some false &&
        runMountedEvm emitEvmEip8288Bytes (encodeCalldata [2^192+7,11,49,46]) == some false)
    , ("JauneEvmMount-fault", runMountedEvm emitEvmCancunBytes (encodeCalldata validNat) 0 == none)
    , ("circt-sv-valid",     circtValid == true)
    , ("circt-sv-forged",    circtForged == false) ]

  let mut failed := 0
  for (label, ok) in checks do
    let tag := if ok then "PASS" else "FAIL"
    IO.println s!"  [{tag}] {label}"
    if !ok then failed := failed + 1
  if failed == 0 then
    IO.println s!"aurora-compile --self-test: ALL {checks.length} CHECKS PASSED"
    return 0
  else
    IO.eprintln s!"aurora-compile --self-test: {failed} CHECK(S) FAILED"
    return 1

structure CliOpts where
  target   : String := "all"
  outDir   : String := "/tmp/aurora_compile_out"
  selfTest : Bool   := false

def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--target" :: t :: rest, opts => parseArgs rest { opts with target := t }
  | "--out-dir" :: d :: rest, opts => parseArgs rest { opts with outDir := d }
  | "--self-test" :: rest, opts => parseArgs rest { opts with selfTest := true }
  | flag :: _, _ => .error s!"unknown or incomplete flag: {flag}"

def writeArtifacts (target outDir : String) : IO UInt32 := do
  IO.FS.createDirAll (System.FilePath.mk outDir)
  let want (name : String) : Bool := target == "all" || target == name
  if !(want "c99" || want "wasm" || want "sbpfv3" || want "evm-cancun" || want "evm-eip8288" || want "circt-sv") then
    IO.eprintln s!"unknown --target '{target}' (expected c99 | wasm | sbpfv3 | evm-cancun | evm-eip8288 | circt-sv | all)"
    return 1

  if want "c99" then
    let c99 := emitC99Text
    let p := System.FilePath.mk (outDir ++ "/aurora_verifier.c")
    IO.FS.writeFile p c99
    IO.FS.writeFile (System.FilePath.mk outDir / "aurora_verifier_test.c") c99TestDriver
    IO.println s!"[c99]         wrote {p} ({c99.utf8ByteSize} bytes)"

  if want "wasm" then
    let wat := emitWasmWatText
    let p := System.FilePath.mk (outDir ++ "/aurora_verifier.wat")
    IO.FS.writeFile p wat
    let wasmPath := System.FilePath.mk outDir / "aurora_verifier.wasm"
    IO.FS.writeBinFile wasmPath (listToByteArray emitWasmBytes)
    IO.FS.writeFile (System.FilePath.mk outDir / "test_wasm.mjs") wasmTestDriver
    IO.println s!"[wasm]        wrote {wasmPath} ({emitWasmBytes.length} bytes)"
    IO.println s!"[wasm]        wrote {p} ({wat.utf8ByteSize} bytes, ceiling<=60MiB={checkWasm60MiBCeiling demoPages})"

  if want "sbpfv3" then
    let bs := emitSbpfBytes
    let hex := bytesToHex bs ++ "\n"
    let pBin := System.FilePath.mk (outDir ++ "/aurora_verifier.sbpf.bin")
    let pHex := System.FilePath.mk (outDir ++ "/aurora_verifier.sbpf.hex")
    IO.FS.writeBinFile pBin (listToByteArray bs)
    IO.FS.writeFile pHex hex
    let cuBound := twoStratumSbpfCuBound demoTwoStratumU64
    IO.println s!"[sbpfv3]      wrote {pBin} ({bs.length} bytes, {bs.length / 8} insns, cuBound={cuBound})"

  if want "evm-cancun" then
    let ops := cancunVerifierOps
    let bs := emitEvmCancunBytes
    let hex := bytesToHex bs ++ "\n"
    let pBin := System.FilePath.mk (outDir ++ "/aurora_verifier_cancun.evm.bin")
    let pHex := System.FilePath.mk (outDir ++ "/aurora_verifier_cancun.evm.hex")
    IO.FS.writeBinFile pBin (listToByteArray bs)
    IO.FS.writeFile pHex hex
    IO.println s!"[evm-cancun]  wrote {pBin} ({bs.length} bytes, staticGas={evmProgGasSum false ops}, eip170={checkEip170Fits ops})"

  if want "evm-eip8288" then
    let ops := mulfieldVerifierOps
    let bs := emitEvmEip8288Bytes
    let hex := bytesToHex bs ++ "\n"
    let pBin := System.FilePath.mk (outDir ++ "/aurora_verifier_eip8288.evm.bin")
    let pHex := System.FilePath.mk (outDir ++ "/aurora_verifier_eip8288.evm.hex")
    IO.FS.writeBinFile pBin (listToByteArray bs)
    IO.FS.writeFile pHex hex
    IO.println s!"[evm-eip8288] wrote {pBin} ({bs.length} bytes, staticGas={evmProgGasSum true ops}, eip170={checkEip170Fits ops})"

  if want "circt-sv" then
    let sv := emitCirctSvText
    let p := System.FilePath.mk (outDir ++ "/aurora_past_pipe.sv")
    IO.FS.writeFile p sv
    let net := compileVProgToCirct demoVopsBv64
    IO.println s!"[circt-sv]    wrote {p} ({sv.utf8ByteSize} bytes, nodes={net.nodes.length}, latency={net.stageLatency})"

  return 0

end Aurora.CompileMain

def main (args : List String) : IO UInt32 := do
  match Aurora.CompileMain.parseArgs args {} with
  | .error msg =>
    IO.eprintln s!"aurora-compile: {msg}"
    return 1
  | .ok opts =>
    if opts.selfTest then
      let rc ← Aurora.CompileMain.runSelfTest
      if rc != 0 then return rc
    Aurora.CompileMain.writeArtifacts opts.target opts.outDir
