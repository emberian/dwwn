module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunMerkle
public import Aurora.Target.CancunKeccakF
public import Aurora.Target.BoundReceiver
public import Aurora.Target.EvmStackSched

/-!
# Cancun verifier shell

The dynamic ABI reads public roots independently from the proof region.
The static ShellOp profile embeds expected roots. Leaves, siblings and
actual boundary digests travel in raw calldata. No host function authenticates them or computes the verdict.
The first four memory words are temporary, the Keccak permutation uses
0x1000 through 0x1fff and the subsequent scheduler spills below 0x2000. Resolved
inputs, squeezed words and transcript bytes start at 0x2000, 0x4000 and
0x8000 respectively. Memory addresses are emitted at full width.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Mounts.JauneEvmMount Aurora.Target.JauneEvm

namespace CancunShell

abbrev Code := List UInt8

@[expose] def push (n : Nat) : Code := StackSched.encode (StackSched.push n)
@[expose] def readAt (addr : Nat) : Code := push addr ++ [0x51]
@[expose] def writeAt (addr : Nat) : Code := push addr ++ [0x52]

@[expose] def openingWords : ShellOp → Nat
  | .verifyMerkle256 _ _ path => 1 + path.length
  | .checkBoundary .. => 1
  | _ => 0

@[expose] def openingBytes : ShellOp → Code
  | .verifyMerkle256 leaf _ path => packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling)
  | .checkBoundary _ _ actual => packHash actual
  | _ => []

/-- A transcript word producer leaves a numeric u64 on top of the stack.
For the native profile, convert it to eight LE bytes at the left of a
32-byte memory write. Successive writes overlap by 24 bytes, all outside
the prefix already absorbed. Hash only the prefix of the final write. -/
@[expose] def nativeSqueeze (words : List Code) (cursor : Nat) : Code :=
  let hdr := 0x3130305346525541 :: (Aurora.Core.ABT.encodeNatLimbs cursor ++
    Aurora.Core.ABT.encodeNatLimbs words.length)
  let frame := hdr.map (fun w => push w.toNat) ++ words
  let stores := frame.zipIdx.flatMap fun (w, i) =>
    w ++ extractLane 3 ++ [0x60,192,0x1b] ++ writeAt (0x8000 + 8*i)
  stores ++ push (8*frame.length) ++ push 0x8000 ++ [0x20] ++ extractLane 0

/-- Compiler state tracks source positions and emitted instructions. It does
not carry the value of any opening or challenge. -/
structure Layout where
  code : Code := []
  transcript : List Code := []
  leaves : List Nat := []
  authenticated : List Hash256 := []
  opening : Nat := 0
  absorbed : Nat := 0
  squeezes : Nat := 0
  fuel : Nat := 0

@[expose] def challengePos (i : Nat) := 0x4000 + 32*i
@[expose] def sourcePos (i : Nat) := 0x2000 + 32*i

/-- Compile a single operation with an existing validity bit on the stack.
Every comparison is ANDed into that bit. Unsupported shell operators are
compilation errors. -/
@[expose] def lower (cpuProfile externalWords : Bool) (base : Nat)
    (s : Layout) (op : ShellOp) : Option Layout :=
  match op with
  | .absorbWords ws =>
    let chunks := ws.zipIdx (base+s.absorbed)
    let loads := chunks.map fun (w,i) => if externalWords then cLoad i else push w.toNat
    let guardCode := if externalWords then
      chunks.flatMap fun (w,i) => cLoad i ++ push w.toNat ++ [0x14,0x16]
      else []
    some {s with
      code := s.code ++ guardCode, transcript := s.transcript ++ loads,
      absorbed := s.absorbed + ws.length }
  | .squeezeChallenge tag =>
    let hash := if cpuProfile then CancunKeccakF.squeeze s.transcript s.squeezes
      else nativeSqueeze s.transcript s.squeezes
    let dst := challengePos s.squeezes
    let calls := (s.transcript.length + 5) / 16 + 1
    some {s with
      code := s.code ++ hash ++ writeAt dst, squeezes := s.squeezes + 1,
      transcript := s.transcript ++ [push tag.toNat, readAt dst],
      fuel := s.fuel + (if cpuProfile then calls*32000 else 0)}
  | .verifyMerkle256 _ expected path =>
    some {s with
      code := s.code ++ merkleGuard s.opening expected path
      leaves := s.leaves ++ [s.opening]
      opening := s.opening + (1 + path.length)}
  | .checkBoundary kind expected _ =>
    some {s with
      code := s.code ++ cLoad s.opening ++ emitPush32 (packWord expected) ++ [0x14,0x16]
      authenticated := if kind == .authenticatedInput then expected :: s.authenticated
        else s.authenticated
      opening := s.opening + 1}
  | .runAlgebraicOps _ => some s
  | .verifyAjtaiModuleSis .. | .verifyVoleItMac .. => none

@[expose] def fromCalldata : BoundInputSource → Bool
  | .authenticatedCalldata _ => true
  | _ => false

/-- Resolve positions, never witness values. The entire frame and all
corresponding boundary digests have runtime comparison guards. -/
@[expose] def source (s : Layout) (bindings : List BoundaryBinding) :
    BoundInputSource → Option Code
  | .verifiedMerkleLeaf i j => s.leaves[i]?.map (fun k => limb k j)
  | .squeezedChallengeLimb .. => none
  | .squeezedChallenge i =>
    if i < s.squeezes then some (readAt (challengePos i)) else none
  | .authenticatedCalldata i =>
    match bindings.filter (fun b => b.inputIdx == i) with
    | [b] =>
      if b.kind == .authenticatedInput && b.secrecy == .pub &&
          s.authenticated.contains b.digest && decide (i < s.absorbed) then
        some (cLoad (s.opening+i))
      else none
    | _ => none


/-- Dynamic shell packet. Lengths in u64 words are checked by the bytecode.
Every offset in a dynamic operation is relative to its advertised region. -/
@[expose] def wordLoad (i : Nat) : Code := loadBytes (8*i)

/-- Move a framed scalar's LE bytes to the top of a memory word. -/
@[expose] def packedLiteral (w : UInt64) : Code :=
  push ((chainWordLE w).foldl (fun n b => 256*n + b.toNat) 0) ++ [0x60,192,0x1b]

/-- Each producer supplies its first eight bytes in transcript order. The
trailing 24 bytes are overwritten or lie beyond the hashed memory range. -/
@[expose] def dynamicSqueeze (words : List Code) (cursor : Nat) : Code :=
  let hdr := 0x3130305346525541 :: (Aurora.Core.ABT.encodeNatLimbs cursor ++
    Aurora.Core.ABT.encodeNatLimbs words.length)
  let frame := hdr.map packedLiteral ++ words
  let stores := frame.zipIdx.flatMap fun (w,i) => w ++ writeAt (0x8000+8*i)
  stores ++ push (8*frame.length) ++ push 0x8000 ++ [0x20]

@[expose] def lowerDynamic (pubWords : Nat) (s : Layout) (op : DynShellOp) : Layout :=
  let proofBase := 2 + pubWords
  let absorb (start count : Nat) := {s with
    transcript := s.transcript ++ (List.range count).map (fun k => wordLoad (start+k)) }
  match op with
  | .absorbPublicSlice off count => absorb (2+off) count
  | .absorbProofSlice off count => absorb (proofBase+off) count
  | .squeezeChallenge256 tag =>
    let msg := s.transcript ++ [packedLiteral tag]
    let dst := challengePos s.squeezes
    {s with
      code := s.code ++ dynamicSqueeze msg s.squeezes ++ writeAt dst
      transcript := msg ++ (List.range 4).map (fun k => readAt (dst + 8*k))
      squeezes := s.squeezes + 1}
  | .verifyMerkle256Dyn l r aux sides =>
    let leaf := proofBase + l
    {s with
      code := s.code ++ dynMerkleGuard leaf (2+r) (proofBase+aux) sides
      leaves := s.leaves ++ [leaf]}

/-- No limb is discarded before reduction. The stack holds the modulus
below the reconstructed 256-bit little-endian challenge. -/
@[expose] def wideChallenge (i : Nat) : Code :=
  let get := fun (j : Fin 4) => readAt (challengePos i) ++ extractLane j
  push JauneEvm.p251 ++ get 0 ++
    ([1,2,3] : List (Fin 4)).flatMap (fun j =>
      get j ++ push (64*j.val) ++ [0x1b,0x17]) ++ [0x06]

@[expose] def dynamicSource (s : Layout) : BoundInputSource → Option Code
  | .verifiedMerkleLeaf i j => s.leaves[i]?.map fun k => wordLoad k ++ extractLane j
  | .authenticatedCalldata i => some (wordLoad (2+i) ++ extractLane 0)
  | .squeezedChallenge i =>
    if i < s.squeezes then some (wideChallenge i) else none
  | .squeezedChallengeLimb i j =>
    if i < s.squeezes then some (readAt (challengePos i) ++ extractLane j) else none

@[expose] def dynamic (p : BoundTwoStratumProg Nat) : Bool :=
  p.prog.shell.isEmpty || !p.dynShell.isEmpty || p.pubWords != 0 || p.proofWords != 0

@[expose] def prepare (cpuProfile : Bool) (p : BoundTwoStratumProg Nat) :
    Option (Layout × List Code × Nat) := do
  if dynamic p then
    guard (!cpuProfile && checkDynShell p)
    guard (p.pubWords + p.proofWords < 2^64)
    let lengthCheck := fun i n => wordLoad i ++ extractLane 0 ++ push n ++ [0x14,0x16]
    let head := lengthCheck 0 p.pubWords ++ lengthCheck 1 p.proofWords
    let s := p.dynShell.foldl (lowerDynamic p.pubWords) {code := head}
    let producers ← p.sources.mapM (dynamicSource s)
    return (s,producers,8*(2+p.pubWords+p.proofWords))
  else
    let externalWords := p.sources.any fromCalldata
    let base := (p.prog.shell.map openingWords).sum
    let s ← p.prog.shell.foldlM (lower cpuProfile externalWords base) ({} : Layout)
    guard (s.opening == base)
    let producers ← p.sources.mapM (source s p.prog.bindings)
    let arity := s.opening + (if externalWords then s.absorbed else 0)
    return (s, producers, 32*arity)

/-- The straight-line path is bounded by its byte length. Only the embedded
24-round permutation has backward edges. -/
structure Image where
  code : Code
  fuel : Nat

@[expose] def entryCode (install inputs : Code) (byteLength : Nat) (s : Layout) : Code :=
  install ++ push JauneEvm.p251 ++ [0x36] ++ push byteLength ++ [0x14] ++ s.code ++ inputs

@[expose] def wireSchedule (p : BoundTwoStratumProg Nat) :=
  StackSched.schedule (StackSched.memoryInputs p.sources.length) p.prog.vops

@[expose] def generate (cpuProfile : Bool) (p : BoundTwoStratumProg Nat) : Option Image := do
  guard (checkVProgWellScoped p.sources.length p.prog.vops)
  guard (p.sources.length ≤ 256)
  let (s, producers, byteLength) ← prepare cpuProfile p
  guard (s.squeezes ≤ 512)
  let inputs := if producers.isEmpty then push 0 ++ writeAt (sourcePos 0 - 32)
    else producers.zipIdx.flatMap fun (bytes,i) => bytes ++ writeAt (sourcePos i)
  let arithmetic := wireSchedule p
  guard (StackSched.address arithmetic.slots ≤ 0x2000)
  let install := if cpuProfile && s.squeezes != 0 then CancunKeccakF.install else []
  let prologue := nonpayableGuard ++ entryCode install inputs byteLength s
  let code := prologue ++ arithmetic.ops.flatMap StackSched.encode ++ StackMount.suffix
  guard (checkEip170ByteLength code.length)
  guard (StackMount.checkLayout code prologue.length 2 arithmetic.ops)
  return ⟨code,code.length+s.fuel⟩

end CancunShell
open CancunShell

/-- Only serialize inputs. The VM checks all framing and authentication. -/
@[expose] def encodeStaticCancun (p : BoundTwoStratumProg Nat) (calldata : List UInt64) : Code :=
  p.prog.shell.flatMap openingBytes ++ calldata.flatMap (fun w => natTo32BytesBE w.toNat)

/-- Native on-chain transcript (onChainSponge). -/
@[expose] def compileBoundCancun (p : BoundTwoStratumProg Nat) : Option Code :=
  if checkDynShell p then (generate false p).map (·.code) else none

/-- Core transcript profile (defaultSponge) via an embedded permutation. -/
@[expose] def compileBoundCancunCpu (p : BoundTwoStratumProg Nat) : Option Code :=
  (generate true p).map (·.code)

/-- Execute a previously compiled contract on arbitrary bytes, including
malformed openings. This is also the entry used by differential tests. -/
@[expose] def runShellCancun (image : Image) (data : Code) (gas : Nat) : Option Bool :=
  let frame := startFrame image.code data gas (fun _ => 0) (fun _ => 0)
  mountedVerdict image.code
    (runCancunFuel image.fuel {frame with world := {frame.world with isStatic := true}})

/-- Dynamic ABI, two independently checked u64 counts followed by the
public words and proof words. All scalar bytes use little-endian order. -/
@[expose] def encodeBoundCancun (pub proof : List UInt64) : Code :=
  (UInt64.ofNat pub.length :: UInt64.ofNat proof.length :: (pub ++ proof)).flatMap chainWordLE

@[expose] def runBoundCancun (pub proof : List UInt64)
    (p : BoundTwoStratumProg Nat) (gas : Nat) : Option Bool := do
  guard (checkDynShell p)
  let image ← generate false p
  runShellCancun image (encodeBoundCancun pub proof) gas

/-- Exercise a squeeze as an actual VOp input. The last two VOp instructions
consume the challenge computed inside the VM. The expected scalar is an
independent known answer used by this regression program only. -/
@[expose] def squeezeExample (cpuProfile : Bool) (expected : UInt64) : BoundTwoStratumProg Nat :=
  let transcript := [7,11,77,76]
  { prog := {
      bindings := demoBindings
      shell := [.absorbWords transcript,
                .squeezeChallenge (if cpuProfile then 0x53484133 else 0x4b454343),
                .checkBoundary .authenticatedInput demoMerkleRoot demoMerkleRoot]
      vops := demoTwoStratumP251.vops ++
        [.loadInput 4, .loadConst expected.toNat, .subWires 10 11, .assertZero 12] }
    sources := (List.range 4).map BoundInputSource.authenticatedCalldata ++ [.squeezedChallenge 0] }

@[expose] def challengeAnswer (cpuProfile : Bool) : UInt64 :=
  let ws := [7,11,77,76]
  if cpuProfile then defaultSponge ws 0 else onChainSponge ws 0

@[expose] def shellMerkleExample : BoundTwoStratumProg Nat :=
  let leaf : Hash256 := ⟨7,11,77,76⟩
  let root := computeMerkleRoot256 defaultCompress256 leaf demoMerklePath
  { prog := ⟨[], [.verifyMerkle256 leaf root demoMerklePath], demoTwoStratumP251.vops⟩
    sources := demoBoundU64.sources }

@[expose] def wideValue (h : Hash256) : Nat :=
  (h.w0.toNat + 2^64 * (h.w1.toNat + 2^64 * (h.w2.toNat + 2^64*h.w3.toNat))) % JauneEvm.p251

@[expose] def dynamicShellExample : BoundTwoStratumProg Nat :=
  let digest := challengeDigest [7,11,77,76,0x4155524f5241] 0
  let p := openedProductFold (3 : Nat) 5
  {p with
    sources := p.sources ++ [.squeezedChallenge 0,.squeezedChallengeLimb 0 3]
    prog := {p.prog with vops := p.prog.vops ++
      [.loadInput 4,.loadConst (wideValue digest),.subWires 10 11,.assertZero 12,
       .loadInput 5,.loadConst digest.w3.toNat,.subWires 13 14,.assertZero 15]}}

/-- Standalone binaries, accepted payloads and tampered payloads. The same
compiled bytes are used for both inputs, including altered sibling bytes. -/
@[expose] def cancunShellVectors : List (String × Code × Code × Code) :=
  let merkleData := encodeStaticCancun shellMerkleExample []
  let challenge (cpu : Bool) (name : String) :=
    let p := squeezeExample cpu (challengeAnswer cpu)
    (name, ((generate cpu p).map Image.code).getD [],
      encodeStaticCancun p [7,11,77,76], encodeStaticCancun p [1,2,2,13])
  let leaf : Hash256 := ⟨7,11,77,76⟩
  let dynPacket := encodeBoundCancun (demoRootWords leaf) (demoProofWords leaf)
  [("merkle", ((generate false shellMerkleExample).map Image.code).getD [], merkleData,
       merkleData.set 32 (merkleData.getD 32 0 ^^^ 1)),
    challenge false "native", challenge true "core",
    ("dyn", (compileBoundCancun dynamicShellExample).getD [], dynPacket,
      dynPacket.set 80 (dynPacket.getD 80 0 ^^^ 1))]

@[expose] def cancunShellChecks : List (String × Bool) :=
  let gas := 1000000
  let challenge (cpu : Bool) :=
    let wrong := squeezeExample cpu (challengeAnswer cpu ^^^ 1)
    match generate cpu wrong with
    | none => false
    | some bin => runShellCancun bin (encodeStaticCancun wrong [7,11,77,76]) gas == some false
  let positive := cancunShellVectors.map fun (name,code,good,bad) =>
    let image : Image := ⟨code,code.length + (if name == "core" then 32000 else 0)⟩
    ("vm-bound-" ++ name,
      runShellCancun image good gas == some true &&
      runShellCancun image bad gas == some false &&
      runShellCancun image good.tail gas == some false)
  positive ++ [("vm-bound-incorrect-challenge", challenge false && challenge true)]

end Aurora.Target.ChainPackage
end
