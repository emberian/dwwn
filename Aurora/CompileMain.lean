/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import Aurora.Core.Syntax
import Aurora.DynamicCli
import Aurora.Target.StatementKernels
import Aurora.Surface.OpticSelfTest
import Aurora.Rewrite.CutLoop
import Aurora.Target.BoundKernels
import Aurora.Target.CancunPortalSound
import Aurora.Target.BoundPortal
import Aurora.Target.CancunFlatMerkle384
import Aurora.Target.BonsaiVaultElf
import Aurora.Target.SbpfMerkle384
import Aurora.Target.ZeroGcC99Wasm
import Aurora.Target.CirctTimelineEmit
import Aurora.Hardware.Silicon.Emit

/-!
# `Aurora.CompileMain` — Verified Multi-Target Verifier Codegen CLI (`lake exe aurora-compile`)

Use `--stmt <file>` to compile a circuit, a word program or a dynamic shell.
Omitting the statement selects the built-in examples.
The host self-test also runs the shell-bound receiver on the pinned example. The raw SBPF predicate returns
1 for valid and 0 for invalid. The ELF wrapper uses Agave status 0 for success. The raw EVM verifiers
return the word 1 on success and revert on rejection. The portal rotates storage.
- `--target c99`         : freestanding zero-GC C99 (`aurora_verifier.c`)
- `--target wasm`        : binary and text WebAssembly (`aurora_verifier.wasm`, `aurora_verifier.wat`, `≤ 60 MiB` static cap)
- `--target sbpfv3`      : Solana `SBPFv3` 8-byte little-endian bytecode (`aurora_verifier.sbpf.{bin,hex}`)
- `--target sbpfv3-elf`  : Bonsai vault, on-chain bound verifier and Steiner384 programs
- `--target sbpfv3-whir384` : standalone Scaled384 terminal verifier (`aurora_whir384.so`)
- `--target evm-cancun`  : Cancun `p251` commitment-free EVM bytecode (`aurora_verifier_cancun.evm.{bin,hex}`)
- `--target evm-deploy`  : nonpayable bound portal and Steiner384 verifier
- `--admin 0x… --initial-root 0x…` : nonzero 20-byte administrator and 32-byte root
- `--demo-portal`        : select the public test identity and root for a private chain
- `--target evm-eip8288` : EIP-8288 `MULFIELD (0x1f)` `GF2_192` EVM bytecode (`aurora_verifier_eip8288.evm.{bin,hex}`)
- `--target circt-sv`    : `CIRCT` `Seq.CompReg` SystemVerilog (`aurora_past_pipe.sv`, `aurora_past_brick.sv`, `qsag_async_fifo_gray.sv`)
- `--target all`         : emits deployment only with portal options, writes other targets and drivers into `--out-dir <dir>`
- `--self-test`          : runs in-Lean differential acceptance/forgery checks across all backends
-/

namespace Aurora.CompileMain

open Aurora.Core.Syntax
open Aurora.Hardware
open Aurora.Target.Receiver
open Aurora.Target.ChainPackage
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

def demoNative : NativeVerifier := ⟨4, demoVopsU64, by decide⟩

def demoWasm : List Wasm128Insn := demoNative.wasmInsns

def demoPages : Nat := 16

def emitWasmBytes : List UInt8 := emitWasmBinaryModule demoNative demoPages

def emitSbpfBytes : List UInt8 := verifierWords.flatMap wordToBytesLE

def emitEvmCancunBytes : List UInt8 := cancunVerifierBytes

def emitEvmEip8288Bytes : List UInt8 := mulfieldVerifierBytes

private def checkedImage (elf : ByteArray) : Bool := Id.run do
  let some img := loadStrictSbpfV3 elf | return false
  return img.entryPc == 0 && img.rodataBytes.size == 0 &&
    checkSbpfV3Text vaultSyscalls img.words

private def vaultChecks : List (String × Bool) :=
  let elf := compileBonsaiVault.getD .empty
  let reject := fun ws => runBoundSbpfElf elf (sbpfPacketBytes ws) == some agaveStatusInvalidAccountData
  [("vault-elf", checkedImage elf),
   ("vault-count", reject [7]),
   ("vault-duplicate", reject [8,0]),
   ("vault-whir384", checkedImage agaveWhir384Elf)] ++
   sbpfShellChecks ++ sbpfMerkle384Checks ++ cancunShellChecks

private def writeSolana (dir : System.FilePath) (name : String)
    (image : ByteArray) (packet : Option ByteArray := none) : IO Bool := do
  if !checkedImage image then
    IO.eprintln s!"{name} failed strict load or static verification"
    return false
  let path := dir / (name ++ ".so")
  IO.FS.writeBinFile path image
  if let some data := packet then IO.FS.writeBinFile (dir / (name ++ ".ix")) data
  IO.println s!"[sbpfv3-elf]  wrote {path} ({image.size} bytes)"
  return true

private def deploySizesOk : Bool :=
  let runtime := List.replicate 24576 (0 : UInt8)
  let preamble := List.replicate (49152 - 24576 - 20) (0 : UInt8)
  (emitCancunDeployInitcode []).isSome &&
    (emitCancunDeployInitcode runtime).isSome &&
    (emitCancunDeployInitcode (0 :: runtime)).isNone &&
    (emitCancunDeployInitcode [0xef,0x00]).isNone &&
    (emitCancunDeployWithPrefix preamble runtime).isSome &&
    (emitCancunDeployWithPrefix (0 :: preamble) runtime).isNone

open Aurora.Mounts.JauneEvmMount in
private def checkPortalInstaller : Bool := Id.run do
  let creator := 0x1234#160
  let admin := boundPortalDemoAdmin
  let root := boundPortalInitialRoot
  let some init := emitBoundPortalInit root admin boundPortalRuntime | return false
  let gas := boundPortalGas boundPortalRuntime.length
  let create := fun v g => runCancunFuel 18 (portalCreateValueFrame init creator v g)
  let some (runtime, pins, left) := settleCancunCreate (create 0 gas) | return false
  let .halted refused 1 := create 1 gas | return false
  return runtime == boundPortalRuntime && left == 0 && pins 0 == root &&
    pins 1 == BitVec.ofNat 256 admin.toNat && pins 2 == 0 &&
    refused.world.reverted && refused.world.storage 0 == 0 && refused.world.storage 1 == 0 &&
    (settleCancunCreate (create 0 (gas - 1))).isNone &&
    (emitBoundPortalInit 0 admin runtime).isNone && (emitBoundPortalInit root 0 runtime).isNone

private def writePortalArtifacts (dir : System.FilePath) (root : BitVec 256)
    (admin : BitVec 160) : IO UInt32 := do
  let some init := emitBoundPortalInit root admin boundPortalRuntime | do
    IO.eprintln "Invalid portal pins, bytecode, or Cancun creation limits"
    return 1
  let some steiner := emitCancunDeployInitcode demoCancunFlatMerkle384 | do
    IO.eprintln "Invalid Steiner proof verifier or Cancun creation limits"
    return 1
  if demoCancunFlatMerkle384.isEmpty then
    IO.eprintln "Steiner verifier compilation failed"
    return 1
  for (file, bytes) in [("aurora_portal_init.bin", init),
                        ("aurora_portal_runtime.bin", boundPortalRuntime),
                        ("aurora_steiner384_init.bin", steiner),
                        ("aurora_steiner384_runtime.bin", demoCancunFlatMerkle384),
                        ("aurora_steiner384_input.bin", demoCancunFlatMerkle384Input)] do
    IO.FS.writeBinFile (dir / file) (listToByteArray bytes)
    IO.println s!"[evm-deploy]  wrote {dir / file} ({bytes.length} bytes)"
  IO.println s!"[evm-deploy]  Portal execution and code deposit require {boundPortalGas boundPortalRuntime.length} gas plus transaction costs"
  return 0

def renderNet (n : Nat) (ops : List (VOp (BitVec 64))) : String :=
  let net := compileVProgToCirct ops
  let clk : ClockDomain := { id := 0, periodPs := 1000, periodPos := by decide }
  let win : EventWindow := mkEventWindow clk 0 (net.stageLatency + 2) (Nat.succ_pos _)
  let cap : Aurora.Hardware.ResCap := { unitId := 0, ii := 1, ii_pos := by decide }
  renderCirctSystemVerilog "aurora_past_pipe" n cap win net

open Aurora.Rewrite.Futamura Aurora.Rewrite.CutDp Aurora.Core.OpenHypergraph in
/-- Exercise both directions of the residual net. The guard and returned
word alias on the guest, but have independently seeded output ports. -/
private def guestLoopCheck : Bool := Id.run do
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 32 }
  let some (t,p) := specializeWithCuts (Sig := stdAlgSig) accumulatorGuardGuest 1 2 2 6
    | return false
  let .ok answer _ := (evalSem (loopPhi stdAlgSig 1 1) .nil st t).1 | return false
  let some (.ok result _) := runBodyNet p.net 1 1 st 2 0 1 | return false
  let some (v,_) := Aurora.Link.runTracedSteps (Aurora.Link.rv64SailCodeTable accumulatorGuardGuest)
    1 accumulatorGuardEntry | return false
  let some forward := evalRegime () p.net ([1,1,0,1] : List UInt64) | return false
  let optic := p.optic
  let tape : List UInt64 := optic.residuals.map forward
  let some backward := evalRegime () optic.rev (tape ++ [2,3,5,7,11])
    | return false
  let inputs : List UInt64 := p.net.inputs.map backward
  let word : BitVec 64 := answer
  return v.pc == 16 && word == 1#64 && result == word && v.regs Gpr.a1.reg == word &&
    inputs == [0,3,5,20]

open Aurora.Rewrite Aurora.Rewrite.Futamura Aurora.Rewrite.CutDp Aurora.Core.OpenHypergraph in
/-- Rewrite the residual body of the guest specialized at a static step.
The rewritten body must replay from the compiled one by its recorded steps,
run the loop to the same word, and return the same outputs and the same
input cotangents. The line reports the rules that fired and where. -/
private def guestRewrite (δ : UInt64) : Option (Bool × String) := do
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 32 }
  let (_,p) ← specializeWithCuts (Sig := stdAlgSig) accumulatorGuardGuest δ 2 2 6
  let o ← rewriteBody p 2 6
  let x : List UInt64 := [1,1,0,1]
  let seeds : List UInt64 := [2,3,5,7,11]
  let before ← evalRegime () p.net x
  let after ← evalRegime () o.net x
  let tape : List UInt64 := p.optic.residuals.map before
  let tape' : List UInt64 := o.optic.residuals.map after
  let pull ← evalRegime () p.optic.rev (tape ++ seeds)
  let pull' ← evalRegime () o.optic.rev (tape' ++ seeds)
  let outs : List UInt64 := p.net.outputs.map before
  let outs' : List UInt64 := o.net.outputs.map after
  let grad : List UInt64 := p.net.inputs.map pull
  let grad' : List UInt64 := o.net.inputs.map pull'
  let .ok word _ ← runBodyNet p.net 1 1 st 2 0 1 | none
  let .ok word' _ ← runBodyNet o.net 1 1 st 2 0 1 | none
  let replayed ← replaySteps p.net o.steps
  let opName : HOp Aurora.Rewrite.ArenaCuts.wordSig → String
    | .const _ c => s!"const {UInt64.toNat c}"
    | .copy _ k => s!"copy {k}"
    | .add _ => "add"
    | .scale _ c => s!"scale {UInt64.toNat c}"
    | .mul _ => "mul"
    | _ => "other"
  let fired := o.steps.map fun s =>
    s!"{s.rule.lhs.edges.map (opName ·.op)} => {s.rule.rhs.edges.map (opName ·.op)} at wires {s.site.w} edges {s.site.x}"
  let same := word == word' && outs == outs' && grad == grad' &&
    replayed.edges.length == o.net.edges.length &&
    (firstStep (homogeneousRules o.net) o.net).isNone
  return (same, s!"static step {δ}: edges {p.net.edges.length} -> {o.net.edges.length}, " ++
    s!"multiplications {(weight p.net).1 / 2} -> {(weight o.net).1 / 2}, optic price {o.price}, fired {fired}")

/-- Keep the wide cut fixtures out of module initialization. All n definitions
are still live immediately before the first assertion. -/
@[noinline, never_extract] private def liveCutFits (n : Nat) : Bool :=
  let ops := List.replicate n (VOp.loadConst (0 : UInt64)) ++ (List.range n).map VOp.assertZero
  (checkedLiveBody 0 ops).isSome

open Aurora.Mounts.JauneEvmMount in
private def checkCancunFetch : Bool := Id.run do
  let code : List UInt8 := [0x60, 0x5b, 0x5b]
  -- Truncated PUSH2 pads on the right and advances to an implicit STOP.
  let .halted s 0 := runCancunFuel 2 (blankFrame [0x61, 0xab] 3) | return false
  return s.pc == 3 && s.gasRem == 0 && s.world.stack == [0xab00] &&
    !isValidJumpDest code 1 && isValidJumpDest code 2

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
  let leaf : Hash256 := ⟨7,11,77,76⟩
  let badLeaf : Hash256 := ⟨7,11,76,76⟩
  let nextLeaf : Hash256 := ⟨8,11,88,79⟩
  let pub := demoRootWords leaf
  let proof := demoProofWords leaf
  let swapped := demoProofWords ⟨1,2,2,13⟩
  let runS := fun root xs => runBoundSbpf root xs demoBoundU64
  let runE := fun root xs => runBoundCancun root xs (openedProductFold 3 5) 1000000
  let openingChecks := fun (run : List UInt64 → List UInt64 → Option Bool) => run pub proof == some true && run pub swapped == some false &&
    run (demoRootWords badLeaf) (demoProofWords badLeaf) == some false &&
    run (demoRootWords nextLeaf) (demoProofWords nextLeaf) == some true && run pub [] == some false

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
  let constantWords := ((compileVProgLiveSlots 1 constantProg.vops).getD []).map encodeInsnWord

  -- 7. CIRCT Seq.CompReg pipeline semantics
  let net := compileVProgToCirct demoVopsBv64
  let circtValid :=
    (runCirctCycles (fun i => vTapeGet bv64RingModel validBv i) net (net.stageLatency + 1) initCirctState).ok
  let circtForged :=
    (runCirctCycles (fun i => vTapeGet bv64RingModel forgedBv i) net (net.stageLatency + 1) initCirctState).ok

  let checks : List (String × Bool) := vaultChecks ++
    [ ("surface-witness", Aurora.Surface.OpticVerifier.witnessCheck)
    , ("surface-linear-optics", [StdRegime.gf2_64, .gf2_192, .fp61].all Aurora.Surface.OpticVerifier.linearCheck)
    , ("surface-shared-square", Aurora.Surface.OpticVerifier.squareCheck)
    , ("rv64-guest-guard-and-pullback", guestLoopCheck)
    , ("rv64-guest-body-rewrite", [0,1].all fun δ => ((guestRewrite δ).map Prod.fst).getD false)
    , ("surface-word-vjp", Aurora.Surface.OpticVerifier.wordCheck)
    , ("stack-sharing-depth", schedulingStressCheck)
    , ("veil-pad-allocation", veilFreshPadChecks)
    , ("bound-veil", let st := (evalBoundVeil id (fun _ => none) u64RingModel
        UInt64.ofNat pub proof demoBoundU64).2
      st.ok && st.allocated == [0,1,2])
    , ("two-stratum-valid", (runBoundDemo pub proof).accepted)
    , ("two-stratum-forged", !(runBoundDemo (demoRootWords badLeaf) (demoProofWords badLeaf)).accepted)
    , ("two-stratum-swap", !(runBoundDemo pub swapped).accepted)
    , ("two-stratum-empty", !(runBoundDemo pub []).accepted)
    , ("bound-sbpf", openingChecks runS)
    , ("bound-cancun", openingChecks runE)
    , ("arena-unique-reuse", checkArenaReuse)
    , ("arena-zipper-postorder", checkArenaZipper)
    , ("c99-valid",          c99Valid == true)
    , ("c99-forged",         c99Forged == false)
    , ("wasm128-valid",      wasmValid == true && wasmCeilOk)
    , ("wasm128-forged",     wasmForged == false)
    , ("wasm-binary-size", emitWasmBytes.length == wasmBinaryModuleLength demoNative demoPages)
    , ("wasm-abi", wasmInputCount demoWasm == 4 && wasmPages 961 == 960)
    , ("wasm-leb", wasmUleb 624485 == [0xe5, 0x8e, 0x26] &&
        wasmSlebAux 9 (-624485) == [0x9b, 0xf1, 0x59])
    , ("sbpfv3-decode", raw.size == 8 * verifierWords.length && words == verifierWords &&
        words.all fun w => (Aurora.Mounts.SvmMount.decodeSvmV3 w).isSome)
    , ("SvmMount-live-slots", liveSlotStressCheck)
    , ("SvmMount-live-512", liveCutFits 512)
    , ("SvmMount-live-513", !liveCutFits 513)
    , ("SvmMount-live-32768", !liveCutFits 32768)
    , ("SvmMount-valid", sbpf validU64 == some 1)
    , ("SvmMount-forged", sbpf forgedU64 == some 0)
    , ("SvmMount-affine", sbpf [7,11,77,77] == some 0)
    , ("SvmMount-imm64", runMountedSbpf constantWords [highConst] == some 1 &&
        runMountedSbpf constantWords [highConst ^^^ 1] == some 0)
    , ("SvmMount-truncated-input", sbpf [7,11,77] == some 0 && sbpf [0] == some 0 &&
        sbpf [7,11,77,76,0xdeadbeef] == some 0)
    , ("cancun-sidecar", demoTwoStratumP251.isCommitmentFree &&
        !emitEvmCancunBytes.isEmpty && emitEvmCancunBytes.length ≤ 140 && cancunVerifierGas < 260)
    , ("evm-deploy-size-limits", deploySizesOk)
    , ("JauneEvmMount-indexed-fetch", checkCancunFetch)
    , ("JauneEvmMount-portal-installer", checkPortalInstaller)
    , ("JauneEvmMount-portal-rotation", boundPortalSelfTest)
    , ("JauneEvmMount-steiner384", checkDemoCancunFlatMerkle384)
    , ("JauneEvmMount-cancun-valid", cancun validNat == some true)
    , ("JauneEvmMount-cancun-forged", cancun forgedNat == some false)
    , ("JauneEvmMount-cancun-affine", cancun [7,11,77,77] == some false)
    , ("JauneEvmMount-cancun-wrap", cancun [p251-1, 2, p251-2, 7] == some true)
    , ("eip8288-size", checkEip170ByteLength mulfieldVerifierBytes.length && countMulfieldOps mulfieldVerifierOps == 3)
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

  for δ in [0,1] do
    IO.println s!"  [rewrite] {((guestRewrite δ).map Prod.snd).getD "no plan"}"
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
  stmt : Option String := none
  target      : String := "all"
  outDir      : String := "/tmp/aurora_compile_out"
  selfTest    : Bool := false
  demoPortal  : Bool := false
  admin       : Option (BitVec 160) := none
  initialRoot : Option (BitVec 256) := none

private def nonzeroHex (name : String) (digits : Nat) (s : String) :
    Except String (BitVec (digits * 4)) := do
  let '0' :: 'x' :: chars := s.toList | throw s!"{name} requires a 0x prefix"
  unless chars.length = digits do throw s!"{name} requires exactly {digits} hex digits"
  let mut n := 0
  for c in chars do
    let d := c.toNat
    let v := if 48 ≤ d && d ≤ 57 then d - 48
             else if 65 ≤ d && d ≤ 70 then d - 55
             else if 97 ≤ d && d ≤ 102 then d - 87
             else 16
    if v = 16 then throw s!"invalid hex digit in {name}"
    n := 16*n + v
  if n = 0 then throw s!"{name} must be nonzero"
  return BitVec.ofNat _ n

def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => do
    if opts.stmt.isSome && (opts.admin.isSome || opts.demoPortal || opts.initialRoot.isSome) then
      throw "deployment pins do not apply to --stmt"
    if opts.admin.isSome != opts.initialRoot.isSome then
      throw "provide both --admin and --initial-root"
    if opts.demoPortal && opts.admin.isSome then
      throw "--demo-portal cannot be combined with explicit portal pins"
    if opts.target == "evm-deploy" && !opts.demoPortal && opts.admin.isNone then
      throw "evm-deploy requires --admin 0x… --initial-root 0x… or --demo-portal"
    if opts.target != "evm-deploy" && opts.target != "all" &&
        (opts.admin.isSome || opts.demoPortal) then
      throw "portal options require --target evm-deploy or --target all"
    return opts
  | "--stmt" :: path :: rest, opts => do
    if opts.stmt.isSome then throw "duplicate --stmt"
    parseArgs rest { opts with stmt := some path }
  | "--target" :: t :: rest, opts => parseArgs rest { opts with target := t }
  | "--out-dir" :: d :: rest, opts => parseArgs rest { opts with outDir := d }
  | "--self-test" :: rest, opts => parseArgs rest { opts with selfTest := true }
  | "--demo-portal" :: rest, opts => parseArgs rest { opts with demoPortal := true }
  | "--admin" :: value :: rest, opts => do
    if opts.admin.isSome then throw "duplicate --admin"
    let addr ← nonzeroHex "--admin" 40 value
    parseArgs rest { opts with admin := some addr }
  | "--initial-root" :: value :: rest, opts => do
    if opts.initialRoot.isSome then throw "duplicate --initial-root"
    let root ← nonzeroHex "--initial-root" 64 value
    parseArgs rest { opts with initialRoot := some root }
  | flag :: _, _ => .error s!"unknown or incomplete flag: {flag}"

open Aurora.Rewrite.ArenaCuts Aurora.Rewrite.CutDp

private def byteFiles (stem : String) (bs : List UInt8) : List (String × ByteArray) :=
  [(stem ++ ".bin", listToByteArray bs), (stem ++ ".hex", (bytesToHex bs ++ "\n").toUTF8)]

/-- All compilation and replay succeed before writing the first artifact.
The program supplied by the caller determines its ABI and supported targets. -/
private def compileStatement (target : String) (s : Aurora.DynamicCli.CompileStatement) :
    Except String (List (String × ByteArray) × String) := do
  let n := s.arity
  if let some gf := s.gfOps then
    unless target == "all" || target == "evm-eip8288" do
      throw "the three-limb GF192 circuit requires evm-eip8288"
    let (ops, price, mask) ← Aurora.DynamicCli.compileCircuitCuts n gf s.maxDeg s.width
    let some bs := compileEip8288 n ops | throw "GF192 scheduling failed"
    return (byteFiles "aurora_verifier_eip8288.evm" bs,
      s!"gf192 arity={n} ops={ops.length} price={price} mask={mask}")
  let plan ← match s.guardedLoop with
    | some (k,a,b) => compileGuardedVerifier k a b s.maxDeg s.width
    | none => compileArenaCuts n s.ops s.maxDeg s.width
  let ops := plan.ops
  let summary := s!"arity={n} arenaNodes={plan.nodes} ops={ops.length} peak={plan.peak} " ++
    s!"cells={plan.committedCells} metric=dag price={plan.price} " ++
    s!"rbrDelta={plan.rbrDelta.num}/{plan.rbrDelta.den} mask={plan.mask}"
  let primeOps := ops.map (mapOp UInt64.toNat)
  let mut files : List (String × ByteArray) := []
  let want := fun name => target == name || target == "all"
  if let some p := s.bound then
    let q := plan.bindShell p
    unless checkDynShell q do throw "invalid source index, shell slice or opening"
    if s.modulusP.isSome then throw "the bound Cancun ABI fixes the p251 modulus"
    if want "evm-cancun" then
      let evm : BoundTwoStratumProg Nat := {
        prog := ⟨[], [], primeOps⟩, sources := q.sources, dynShell := q.dynShell,
        pubWords := q.pubWords, proofWords := q.proofWords }
      let some bs := compileBoundCancun evm | throw "cannot schedule bound Cancun kernel"
      files := byteFiles "aurora_verifier_cancun.evm" bs ++ files
    if target == "sbpfv3" || target == "sbpfv3-elf" ||
        (target == "all" && !(q.sources.any fun x => match x with
          | .squeezedChallenge _ => true | _ => false)) then
      let some code := compileTwoStratumToSbpf q | throw "cannot schedule bound sBPF kernel"
      let elf := emitStrictSbpfV3Elf [] code
      unless (loadStrictSbpfV3 elf).isSome do throw "invalid sBPF image"
      files := ("aurora_bound_verifier.so", elf) :: byteFiles "aurora_bound_verifier.sbpf" (encodeProg code) ++ files
    if files.isEmpty then throw "a dynamic shell requires evm-cancun or sbpfv3"
    return (files, summary ++ s!" abi=bound-le64 public={q.pubWords} proof={q.proofWords}")
  if s.modulusP.isSome && target != "all" && target != "evm-cancun" then
    throw "modulusP is only meaningful for evm-cancun"
  if s.modulusP.isSome && s.guardedLoop.isSome then
    throw "guarded loops use the default field or the native word ring"
  if want "evm-cancun" then
    let some bs := compileEvmStack n primeOps (s.modulusP.getD p251)
      | throw "Cancun scheduling, size or layout failure"
    files := byteFiles "aurora_verifier_cancun.evm" bs ++ files
  if s.modulusP.isNone then
    if want "sbpfv3" then
      let some code := compileVProgLiveSlots n ops | throw "sBPF frame, input or instruction limit exceeded"
      files := byteFiles "aurora_verifier.sbpf" (encodeProg code) ++ files
    if want "c99" || want "wasm" then
      let some v := NativeVerifier.check n ops | throw "ill-scoped native verifier"
      if want "c99" then
        files := ("aurora_verifier.c", (renderC99Verifier v).toUTF8) :: files
      if want "wasm" then
        if n > 1000 || n + wasmLocalCount n v.wasmInsns > 50000 then
          throw "Wasm parameter or local count exceeds the supported engine limit"
        files := ("aurora_verifier.wasm", listToByteArray (emitWasmBinaryModule v demoPages)) ::
          ("aurora_verifier.wat", (renderWasm128Wat v demoPages).toUTF8) :: files
    if want "circt-sv" then
      if n == 0 then throw "SystemVerilog needs a nonempty input bus"
      let wires := ops.map (mapOp UInt64.toBitVec)
      let some brick := Aurora.Hardware.Sv.emitBrick | throw "PAST compressor lowering failed"
      let some fifo := Aurora.Hardware.Sv.emitFifo | throw "Gray FIFO lowering failed"
      files := ("aurora_past_pipe.sv", (renderNet n wires).toUTF8) ::
        ("aurora_past_brick.sv", brick.toUTF8) :: ("qsag_async_fifo_gray.sv", fifo.toUTF8) :: files
    if want "evm-eip8288" && s.guardedLoop.isNone then
      let some bs := compileEip8288 n (ops.map (mapOp (gf192OfNat ∘ UInt64.toNat)))
        | throw "EIP-8288 scheduling failed"
      files := byteFiles "aurora_verifier_eip8288.evm" bs ++ files
  if files.isEmpty then throw s!"unsupported statement target {target}"
  let modulus := if want "evm-cancun" then s!" cancunModulus={s.modulusP.getD p251}" else ""
  return (files, summary ++ " abi=raw" ++ modulus)

private def writeStatement (opts : CliOpts) : IO UInt32 := do
  try
    let statement ← match opts.stmt with
      | some path => Aurora.DynamicCli.readCompileStatement path
      | none => pure { arity := 4, ops := demoVopsU64 : Aurora.DynamicCli.CompileStatement }
    let (files, summary) ← IO.ofExcept (compileStatement opts.target statement)
    let dir := System.FilePath.mk opts.outDir
    IO.FS.createDirAll dir
    IO.println s!"[statement] {summary}"
    IO.FS.writeFile (dir / "aurora_plan.txt") (summary ++ "\n")
    for (name, data) in files do
      IO.FS.writeBinFile (dir / name) data
      IO.println s!"  {name} ({data.size} bytes)"
    return 0
  catch e =>
    IO.eprintln s!"aurora-compile: {e}"
    return 1

def writeArtifacts (opts : CliOpts) : IO UInt32 := do
  if opts.stmt.isSome then return ← writeStatement opts
  let target := opts.target
  let outDir := opts.outDir
  IO.FS.createDirAll (System.FilePath.mk outDir)
  let want (name : String) : Bool := target == "all" || target == name
  if !(want "c99" || want "wasm" || want "sbpfv3" || want "sbpfv3-elf" || want "sbpfv3-whir384" || want "evm-cancun" || want "evm-deploy" || want "evm-eip8288" || want "circt-sv") then
    IO.eprintln s!"unknown --target '{target}' (expected c99 | wasm | sbpfv3 | sbpfv3-elf | sbpfv3-whir384 | evm-cancun | evm-deploy | evm-eip8288 | circt-sv | all)"
    return 1

  let dir := System.FilePath.mk outDir
  if want "c99" || want "wasm" || want "sbpfv3" || want "evm-cancun" ||
      want "evm-eip8288" || want "circt-sv" then
    let rc ← writeStatement opts
    if rc != 0 then return rc
    if want "c99" then IO.FS.writeFile (dir / "aurora_verifier_test.c") c99TestDriver
    if want "wasm" then IO.FS.writeFile (dir / "test_wasm.mjs") wasmTestDriver

  if want "sbpfv3-elf" then
    let some vault := compileBonsaiVault | do
      IO.eprintln "Failed to link Bonsai vault"
      return 1
    let some (shell, packet) := sbpfShellArtifact | do
      IO.eprintln "Failed to compile bound verifier"
      return 1
    let some (tree, opening) := sbpfMerkle384Artifact | do
      IO.eprintln "Failed to compile Steiner verifier"
      return 1
    unless ← writeSolana dir "aurora_bonsai_vault" vault do return 1
    unless ← writeSolana dir "aurora_bound_verifier" shell (some packet) do return 1
    unless ← writeSolana dir "aurora_merkle384" tree (some opening) do return 1

  if want "sbpfv3-whir384" then
    unless ← writeSolana dir "aurora_whir384" agaveWhir384Elf do return 1

  if want "evm-deploy" then
    if opts.demoPortal then
      IO.println "[evm-deploy]  Public test administrator. Use this demo only on a private test chain."
      let rc ← writePortalArtifacts (System.FilePath.mk outDir) boundPortalInitialRoot boundPortalDemoAdmin
      if rc != 0 then return rc
    else if let (some root, some admin) := (opts.initialRoot, opts.admin) then
      let rc ← writePortalArtifacts (System.FilePath.mk outDir) root admin
      if rc != 0 then return rc
    else
      IO.println "[evm-deploy]  Skipped. Pass --admin and --initial-root or --demo-portal to include deployment."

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
    Aurora.CompileMain.writeArtifacts opts
