module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundReceiver
public import Aurora.Target.AgaveLiveSlots
public import Aurora.Target.SbpfTranscript
public import Aurora.Target.SbpfCompress
public import Aurora.Target.SbpfShellPacket
public import Aurora.Target.SbpfV3Verify

/-! The zero-account instruction holds the public and proof word counts,
then both vectors, all little endian. The statement selects the offsets of
Merkle leaves, siblings and expected public roots. Only sibling order and
the shell layout are fixed at compile time. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open Aurora.Target.Receiver

namespace SbpfShell
open SbpfHash

/-- The public vector and proof vector have independent runtime lengths.
Both are checked by the emitted instructions before any selected word is read. -/
@[expose] def checkCounts (pub proof : Nat) : List SbpfInsn :=
  loadPayload .r1 0 ++ requireEq .r1 (UInt32.ofNat pub) ++
  loadPayload .r1 1 ++ requireEq .r1 (UInt32.ofNat proof)

@[expose] def transcriptWords (ops : List DynShellOp) : Nat :=
  ops.foldl (fun total op => total + match op with
    | .absorbPublicSlice _ n | .absorbProofSlice _ n => n
    | .squeezeChallenge256 _ => 5
    | .verifyMerkle256Dyn .. => 0) 0

/-- Keep offsets only. Proof and public payloads are supplied at invocation. -/
structure Layout where
  words : Nat := 0
  challenges : Array Nat := #[]
  leaves : Array Nat := #[]
  code : Array SbpfInsn := #[]

@[expose] def absorb (depth top first count : Nat) : List SbpfInsn :=
  (List.range count).flatMap fun i =>
    loadPayload .r1 (first+i) ++ [.stxdw .r10 .r1 (frame (depth - 8*(top+i)))]

/-- The sibling is read directly from the dynamic proof. Its position is
fixed by the statement. Each tree level ends in a 65-byte Keccak-256 call. -/
@[expose] def pathStep (sibling : Nat) (right : Bool) : List SbpfInsn :=
  let off := 8 + 8*sibling
  (if right then compress256 .r8 0 .r7 off 184 96
   else compress256 .r7 off .r8 0 184 96) ++ requireEq .r0 0

@[expose] def verifyOpening (leaf root siblings : Nat) (dirs : List Bool) : List SbpfInsn :=
  readDigest leaf ++ stackPtr .r8 96 ++
    dirs.zipIdx.flatMap (fun (right,i) => pathStep (siblings + 4*i) right) ++
    (List.range 4).flatMap fun i =>
      loadPayload .r2 (root+i) ++ [.ldxdw .r1 .r8 (slotOff i), .xor64 .r1 .r2] ++ requireEq .r1 0

theorem pathStep_keccak (idx : Nat) (right : Bool) :
    (pathStep idx right).filter callsKeccak = [.callSyscall syscallKeccak256] := by
  cases right <;> rfl

theorem verifyOpening_keccak (leaf root siblings : Nat) (dirs : List Bool) :
    (verifyOpening leaf root siblings dirs).filter callsKeccak =
      List.replicate dirs.length (.callSyscall syscallKeccak256) := by
  have go (ps : List (Bool × Nat)) :
      (ps.flatMap fun (r,i) => pathStep (siblings + 4*i) r).filter callsKeccak =
        List.replicate ps.length (.callSyscall syscallKeccak256) := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      simp only [List.flatMap_cons, List.filter_append, ih, List.length_cons,
        List.replicate_succ, pathStep_keccak, List.cons_append, List.nil_append]
  rw [verifyOpening, List.filter_append, List.filter_append, go, List.length_zipIdx]
  change ([] ++ List.replicate dirs.length (SbpfInsn.callSyscall syscallKeccak256) ++ []) = _
  rw [List.nil_append, List.append_nil]

@[expose] def appendBlock (s : Layout) (block : List SbpfInsn) : Option Layout := do
  guard (s.code.size + block.length ≤ 1400000)
  return {s with code := s.code ++ block.toArray}

@[expose] def compileOp (profile : Profile) (depth pub : Nat) (s : Layout) :
    DynShellOp → Option Layout
  | .absorbPublicSlice i n =>
    appendBlock {s with words := s.words+n} (absorb depth s.words (2+i) n)
  | .absorbProofSlice i n =>
    appendBlock {s with words := s.words+n} (absorb depth s.words (2+pub+i) n)
  | .squeezeChallenge256 tag => do
    let block ← squeeze profile depth s.words s.challenges.size tag
    appendBlock {s with words := s.words+5, challenges := s.challenges.push (s.words+1)} block
  | .verifyMerkle256Dyn i j k dirs => do
    guard (dirs.length * 117 ≤ 1400000)
    let leaf := 2+pub+i
    appendBlock {s with leaves := s.leaves.push leaf}
      (verifyOpening leaf (2+j) (2+pub+k) dirs)

/-- A full challenge cannot be silently narrowed to a UInt64. Each requested
limb is explicit at the source level. -/
@[expose] def source (s : Layout) (depth : Nat) : BoundInputSource → Option (List SbpfInsn)
  | .authenticatedCalldata i => some (loadPayload .r1 (2+i))
  | .verifiedMerkleLeaf i limb => do
    let j ← s.leaves[i]?
    return loadPayload .r1 (j + limb.val)
  | .squeezedChallengeLimb i limb => do
    let j ← s.challenges[i]?
    return [.ldxdw .r1 .r10 (frame (depth-8*(j+limb.val)))]
  | .squeezedChallenge _ => none

@[expose] def packSources (s : Layout) (depth vec : Nat) (ss : List BoundInputSource) :
    Option (List SbpfInsn) := do
  let blocks ← ss.zipIdx.mapM fun (src,i) => do
    let read ← source s depth src
    return read ++ [.stxdw .r10 .r1 (frame (vec - 8*i))]
  return blocks.flatten

/-- The cap charges the full 4096-byte one-slice hash price on every
syscall and a full 24-round permutation on every generated backward edge. -/
@[expose] def cost (code : List SbpfInsn) : Nat :=
  code.foldl (fun n i => n + match i with
    | .callSyscall _ => 2134
    | .jneImm .. => keccakFCu
    | _ => 1) 0

/-- Convert the internal Boolean verdict into the opposite Agave convention. -/
@[expose] def finish : List SbpfInsn :=
  [.jeqImm .r0 1 2, .mov32Imm .r0 1, .exit, .mov32Imm .r0 0, .exit]

/-- The entry checks the serialized account count, then installs r7 at
the instruction length. `compileAt` can also be used after a cursor. -/
@[expose] def entry : List SbpfInsn :=
  [.mov64Reg .r7 .r1, .ldxdw .r1 .r7 0] ++ requireEq .r1 0 ++ [.add64Imm .r7 8]

@[expose] def lengthGuard (n : Nat) : List SbpfInsn :=
  .ldxdw .r1 .r7 0 :: requireEq .r1 (UInt32.ofNat (8*n))

/-- The high 64 bytes of the stack belong to the account cursor, and the
low 79 words are available for software Keccak-f. Once the shell finishes
the arithmetic kernel may reuse that lower scratch. -/
@[expose] def compileAt (profile : Profile) (p : BoundTwoStratumProg UInt64) :
    Option (List SbpfInsn) := do
  let ops := p.dynShell
  let cap := transcriptWords ops
  let keep := 36 + cap + p.sources.length
  let depth := 240 + 8*cap
  let vec := 8*keep
  let n := 2 + p.pubWords + p.proofWords
  guard (checkDynShell p && keep ≤ 433 && n + 2 < 2^28)
  let checks ← ops.foldlM (compileOp profile depth p.pubWords) {}
  let inputs ← packSources checks depth vec p.sources
  let kernel ← compileVaultLiveBody .r8 keep p.sources.length p.prog.vops
  let code := lengthGuard n ++ checkCounts p.pubWords p.proofWords ++
    checks.code.toList ++ inputs ++ stackPtr .r8 vec ++ kernel
  guard (entry.length + cost code + finish.length ≤ 1400000)
  return code

end SbpfShell

/-- Put the proposed openings and statement on the wire without any
host-side digest check, transcript evaluation, or wire reconstruction. -/
@[expose] def encodeBoundSbpf (pub proof : List UInt64) : List UInt64 :=
  UInt64.ofNat pub.length :: UInt64.ofNat proof.length :: (pub ++ proof)

theorem encodeBoundSbpf_length (pub proof : List UInt64) :
    (encodeBoundSbpf pub proof).length = 2 + pub.length + proof.length := by
  simp only [encodeBoundSbpf, List.length_cons, List.length_append]
  omega

end Aurora.Target.ChainPackage

namespace Aurora.Target.SbpfV3
open Aurora.Target.ChainPackage SbpfShell

/-- Compile a fixed statement shape. The runtime executes all shell
checks, the arithmetic, and the Agave status conversion. -/
@[expose] def compileTwoStratumToSbpf (p : BoundTwoStratumProg UInt64)
    (profile : Profile := .keccak256) : Option (List SbpfInsn) := do
  let code ← compileAt profile p
  let result := entry ++ code ++ finish
  guard (checkSbpfV3 result)
  return result

theorem compileTwoStratumToSbpf_checked (p : BoundTwoStratumProg UInt64) (profile : Profile)
    (code : List SbpfInsn) (h : compileTwoStratumToSbpf p profile = some code) :
    checkDynShell p = true ∧ checkSbpfV3 code = true ∧
    ∃ body, compileAt profile p = some body ∧ code = entry ++ body ++ finish ∧
      entry.length + cost body + finish.length ≤ 1400000 := by
  simp only [compileTwoStratumToSbpf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨body, hbody, _, hcheck, eqn⟩ := h
  cases eqn
  refine ⟨?_, by simpa [guard] using hcheck, body, hbody, rfl, ?_⟩
  all_goals
    simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
    obtain ⟨_, hguard, _, _, _, _, _, _, _, hfee, heq⟩ := hbody
    cases heq
    simp [guard] at hguard hfee
    first | exact hguard.1 | simpa using hfee

end Aurora.Target.SbpfV3

namespace Aurora.Target.ChainPackage.SbpfShell
open Aurora.Core.Syntax Aurora.Target.SbpfV3

/-- Each squeeze requires one native hash and each internal Merkle node one
compression. This is independent of the concrete instruction data. -/
@[expose] def hashCalls : DynShellOp → Nat
  | .absorbPublicSlice .. | .absorbProofSlice .. => 0
  | .squeezeChallenge256 .. => 1
  | .verifyMerkle256Dyn _ _ _ dirs => dirs.length

private theorem no_calls {α : Type} (f : α → List SbpfInsn)
    (h : ∀ x, (f x).filter callsKeccak = []) (xs : List α) :
    (xs.flatMap f).filter callsKeccak = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.filter_append, h, ih]; rfl

private theorem squeeze_calls {d i j : Nat} {tag : UInt64} {b : List SbpfInsn}
    (h : squeeze .keccak256 d i j tag = some b) :
    b.filter callsKeccak = [.callSyscall syscallKeccak256] := by
  simp only [squeeze, hashTranscript, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨_, _, h₁⟩, h₂⟩ := h
  cases h₁; cases h₂
  rw [List.filter_append, List.filter_append, List.filter_append]
  have written (base : Nat) (xs : List UInt64) : (writeWords base xs).filter callsKeccak = [] := by
    unfold writeWords; apply no_calls; intro; rfl
  rw [written]
  rfl

private theorem append_calls {s t : Layout} {block : List SbpfInsn}
    (h : appendBlock s block = some t) :
    (t.code.toList.filter callsKeccak).length =
      (s.code.toList.filter callsKeccak).length + (block.filter callsKeccak).length := by
  simp only [appendBlock, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, heq⟩ := h
  cases heq
  simp only [Array.toList_append, List.filter_append, List.length_append]

private theorem compileOp_calls (depth pub : Nat) (s t : Layout) (op : DynShellOp)
    (h : compileOp .keccak256 depth pub s op = some t) :
    (t.code.toList.filter callsKeccak).length =
      (s.code.toList.filter callsKeccak).length + hashCalls op := by
  have absorb_calls (d w j n : Nat) : (absorb d w j n).filter callsKeccak = [] :=
    by unfold absorb; apply no_calls; intro; rfl
  cases op with
  | absorbPublicSlice i n | absorbProofSlice i n =>
    rw [compileOp] at h
    rw [append_calls h, absorb_calls]
    rfl
  | squeezeChallenge256 tag =>
    simp only [compileOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hs, ha⟩ := h
    rw [append_calls ha, squeeze_calls hs]
    rfl
  | verifyMerkle256Dyn l r k dirs =>
    simp only [compileOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ha⟩ := h
    rw [append_calls ha, verifyOpening_keccak, List.length_replicate]
    rfl

theorem compileOps_calls (depth pub : Nat) (s t : Layout) (ops : List DynShellOp)
    (h : ops.foldlM (compileOp .keccak256 depth pub) s = some t) :
    (t.code.toList.filter callsKeccak).length =
      (s.code.toList.filter callsKeccak).length + (ops.map hashCalls).sum := by
  induction ops generalizing s with
  | nil => cases h; rfl
  | cons op ops ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ht⟩ := h
    rw [ih _ ht, compileOp_calls _ _ _ _ _ hu, List.map_cons, List.sum_cons, Nat.add_assoc]

end Aurora.Target.ChainPackage.SbpfShell

namespace Aurora.Target.SbpfV3
open Aurora.Target.ChainPackage SbpfShell

/-- The strict ELF loader starts at the real entry, checks the exact
scheduled text, and recovers the complete hash-bearing instruction segment.
The amount of cryptographic work can be read from the source shape alone. -/
theorem compileTwoStratumToSbpf_image (p : BoundTwoStratumProg UInt64)
    (code : List SbpfInsn) (h : compileTwoStratumToSbpf p = some code) :
    ∃ img shell tail,
      loadStrictSbpfV3 (emitStrictSbpfV3Elf [] code) = some img ∧
      img.entryPc = 0 ∧ img.words = code.map encodeInsnWord ∧
      checkSbpfV3Text vaultSyscalls img.words = true ∧
      code = entry ++ lengthGuard (2 + p.pubWords + p.proofWords) ++
        checkCounts p.pubWords p.proofWords ++ shell ++ tail ∧
      (shell.filter callsKeccak).length = (p.dynShell.map hashCalls).sum := by
  obtain ⟨_, checked, body, hbody, rfl, _⟩ := compileTwoStratumToSbpf_checked p _ _ h
  obtain ⟨img, hi, pc, hw, ht⟩ := checked_elf_reloads (registered := vaultSyscalls) checked
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
  obtain ⟨_, _, l, hl, inputs, _, kernel, _, _, _, eqn⟩ := hbody
  cases eqn
  refine ⟨img, l.code.toList, inputs ++ SbpfHash.stackPtr .r8
    (8*(36 + transcriptWords p.dynShell + p.sources.length)) ++ kernel ++ finish,
    hi, pc, hw, ht, ?_, ?_⟩
  · simp only [List.append_assoc]
  · rw [compileOps_calls _ _ _ _ _ hl]
    exact Nat.zero_add _

end Aurora.Target.SbpfV3

namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.SbpfV3 Aurora.Target.Receiver SbpfShell

@[expose] def runBoundSbpf (pub proof : List UInt64) (p : BoundTwoStratumProg UInt64)
    (profile : Profile := .keccak256) : Option Bool := do
  let code ← compileTwoStratumToSbpf p profile
  runBoundSbpfPacket code (encodeBoundSbpf pub proof)

theorem runBoundSbpf_image (pub proof : List UInt64) (p : BoundTwoStratumProg UInt64)
    (code : List SbpfInsn) (h : compileTwoStratumToSbpf p = some code) :
    runBoundSbpf pub proof p =
      (runBoundSbpfElf (emitStrictSbpfV3Elf [] code)
        (sbpfInstruction (encodeBoundSbpf pub proof))).map (· == 0) := by
  rw [runBoundSbpf, h]
  rfl


namespace SbpfShell

@[expose] def leafA : Hash256 := ⟨7,11,77,76⟩
@[expose] def leafB : Hash256 := ⟨1,2,2,13⟩
@[expose] def badProduct : Hash256 := ⟨7,11,76,76⟩
@[expose] def badAffine : Hash256 := ⟨7,11,77,77⟩

/-- Compare all four explicitly selected limbs of a 256-bit challenge with
the four corresponding public words. The caller supplies the first free wire. -/
@[expose] def compareLanes (wire : Nat) (src : Nat) : List (VOp UInt64) :=
  (List.range 4).flatMap fun i =>
    let w := wire + 3*i
    [.loadInput (src+i), .loadInput (src+4+i), .subWires w (w+1), .assertZero (w+2)]

@[expose] def challengeSources (idx offset : Nat) : List BoundInputSource :=
  [.squeezedChallengeLimb idx 0, .squeezedChallengeLimb idx 1,
   .squeezedChallengeLimb idx 2, .squeezedChallengeLimb idx 3] ++
  (List.range 4).map fun i => .authenticatedCalldata (offset+i)

/-- Check both algebraic equations and all four challenge limbs. The opening
and statement are runtime values. The same program accepts distinct roots. -/
@[expose] def demo : BoundTwoStratumProg UInt64 :=
  { prog := ⟨[], [], productFoldVops 3 5 ++ compareLanes 10 4⟩
    sources := [.verifiedMerkleLeaf 0 0, .verifiedMerkleLeaf 0 1,
      .verifiedMerkleLeaf 0 2, .verifiedMerkleLeaf 0 3] ++ challengeSources 0 4
    pubWords := 8
    proofWords := 8
    dynShell := [.absorbProofSlice 0 4, .squeezeChallenge256 19,
      .absorbPublicSlice 4 4, .verifyMerkle256Dyn 0 0 4 [true]] }

/-- Independent statement construction for the fixture encoder. -/
@[expose] def statement (leaf : Hash256) : List UInt64 :=
  demoRootWords leaf ++ digestLanes (challengeDigest (digestLanes leaf ++ [19]) 0)

@[expose] def squeezeExample (n : Nat) : BoundTwoStratumProg UInt64 :=
  { prog := ⟨[], [], compareLanes 0 0⟩
    sources := challengeSources 1 0
    pubWords := 4
    proofWords := n
    dynShell := [.absorbProofSlice 0 n, .squeezeChallenge256 19, .squeezeChallenge256 33,
      .absorbPublicSlice 0 4] }

@[expose] def profileDigest (profile : Profile) (xs : List UInt64) (i : Nat) : Hash256 :=
  match profile with
  | .keccak256 => challengeDigest xs i
  | .blake3 => Aurora.Exec.KeccakDuplexMerkle.hash256OfBytes
      (Aurora.Mounts.SvmMount.blake3Hash (chainFrame xs i))
  | .core =>
    let (s, pos) := (spongeFrame xs i).foldl (fun (s, pos) w =>
      let next := xorRateLaneK s pos w
      if pos == 15 then (keccakF1600 next, 0) else (next, pos + 1)) (zeroKState, 0)
    let out := keccakF1600 (xorRateLaneK (xorRateLaneK s pos 0x06) 15 0x8000000000000000)
    ⟨out.a00, out.a01, out.a02, out.a03⟩

theorem coreDigest_head (xs : List UInt64) (i : Nat) :
    (profileDigest .core xs i).w0 = defaultSponge xs i := rfl

@[expose] def expectedSecond (profile : Profile) (xs : List UInt64) : List UInt64 :=
  let framed := xs ++ [19]
  let first := profileDigest profile framed 0
  digestLanes (profileDigest profile (framed ++ digestLanes first ++ [33]) 1)

/-- Repeat the same deployment call with a second valid opening, a swapped
leaf, truncated data and a repartitioned packet. Include long paths and
both sibling orders, and compare every verdict with the typed receiver. -/
def openingDifferential (dirs : List Bool) : Bool := Id.run do
  let p := { demoBoundU64 with
    proofWords := 4 + 4 * dirs.length
    dynShell := [.absorbProofSlice 0 4, .squeezeChallenge256 33, .verifyMerkle256Dyn 0 0 4 dirs] }
  let some code := compileTwoStratumToSbpf p | return false
  let opening := fun (leaf : Hash256) =>
    let path := dirs.map fun b => ({ sibling := demoSib0, isRight := b } : MerkleStep256)
    (digestLanes (computeMerkleRoot256 defaultCompress256 leaf path),
      digestLanes leaf ++ dirs.flatMap (fun _ => digestLanes demoSib0))
  let (pub, proof) := opening leafA
  let (other, proof2) := opening ⟨8,11,88,79⟩
  let (_, swap) := opening leafB
  let tests := [(pub, proof), (other, proof2), (pub, proof2), (pub, swap), (pub, proof.drop 1),
    (pub ++ [0], proof), (pub.drop 1, 0 :: proof), ([], [])]
  let expected := tests.map fun (x,y) => some
    (evalTwoStratumBound id (fun _ => none) (plainReceiverAlg u64RingModel) x y p).accepted
  let observed := tests.map fun (x,y) => runBoundSbpfPacket code (encodeBoundSbpf x y)
  return observed == expected && observed ==
    [some true, some true, some false, some false, some false, some false, some false, some false]

end SbpfShell

/-- Independently deployable artifact and the canonical raw instruction data. -/
@[expose] def sbpfShellArtifact : Option (ByteArray × ByteArray) := do
  let code ← compileTwoStratumToSbpf demo
  let data := encodeBoundSbpf (statement leafA) (demoProofWords leafA)
  return (emitStrictSbpfV3Elf [] code, sbpfPacketBytes data)

@[expose] def sbpfShellChecks : List (String × Bool) :=
  let code := compileTwoStratumToSbpf demo
  let verify := fun pub proof => code.bind fun c => runBoundSbpfPacket c (encodeBoundSbpf pub proof)
  let trial := fun profile (xs : List UInt64) =>
    let ws := expectedSecond profile xs
    let test := fun ys => runBoundSbpf ws ys (squeezeExample xs.length) profile
    test xs == some true && test (xs.set 0 999) == some false
  [("sbpf-shell-openings", [[], [true], [false], [false,true,false],
      List.replicate 22 true, List.replicate 64 false].all openingDifferential),
   ("sbpf-shell-merkle", verify (statement leafA) (demoProofWords leafA) == some true &&
      verify (statement leafB) (demoProofWords leafB) == some true),
   ("sbpf-shell-reject-path", verify (statement leafA) (demoProofWords leafB) == some false &&
      verify (statement leafA) (digestLanes leafA ++ digestLanes demoSib1) == some false),
   ("sbpf-shell-authenticated-reject", verify (statement badProduct) (demoProofWords badProduct) == some false &&
      verify (statement badAffine) (demoProofWords badAffine) == some false),
   ("sbpf-shell-partitions", verify (demoRootWords leafA) ((statement leafA).drop 4 ++ demoProofWords leafA) == some false &&
      verify (statement leafA) [] == some false),
   ("sbpf-shell-squeeze", trial .keccak256 [42,17]),
   ("sbpf-shell-blake3", trial .blake3 [42,17]),
   ("sbpf-shell-core-sponge", trial .core (List.replicate 11 11)),
   ("sbpf-shell-wide-rejected", (compileTwoStratumToSbpf
      {demo with sources := demo.sources.set 4 (.squeezedChallenge 0)}).isNone)]

end Aurora.Target.ChainPackage
end
