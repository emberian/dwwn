module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.OpticVerifier
import Aurora.Surface.ProgramExamples
import Aurora.Core.ScopedAlgBlock

/-! The audit and compiler executables exercise the same typed programs. -/

public section
namespace Aurora.Surface.OpticVerifier
open Aurora.Core.Syntax Aurora.Exec.OpenHypergraph Aurora.Surface.Examples
open Aurora.Surface.Core Aurora.Target.Circt

/-- Run the compiled verifier, including wrong values and missing witnesses. -/
def witnessCheck : Bool := Id.run do
  let some ops := compileWitnessVerifier 0 squareWitness 0 | return false
  let accepts := fun ws => evalWitnessVerifier [(.word 64,.pub),(.word 64,.hid)] [49] ws ops
  return checkSquare 49 [7] && accepts [7] && !accepts [8] && !accepts [] && !accepts [7,7]

/-- Check the affine pullback on each standard field, including the sign in odd characteristic. -/
def linearCheck (r : StdRegime) : Bool := Id.run do
  let some opt := compileSurfOptic r [("x",.alg r,.pub), ("y",.alg r,.pub)]
    (.ret (.ringBin .sub (.var "x") (.var "y"))) | return false
  letI : DecidableEq (stdAlgSig.Carrier r) := stdAlgSig.decEqCarrier r
  let C := stdAlgSig.ring r
  return opt.residualCount == 0 &&
    decide (evalCsrDag C opt.fwd #[C.zero,C.one] = some #[C.neg C.one]) &&
    decide (evalCsrDag C opt.rev #[C.one] = some #[C.one,C.neg C.one])

/-- End-to-end `compileSurfaceTermToCircuit` check over both `GF2_64` and `GF2_192`
(including mixed `.pub` + `.hid` inputs):
verifies `c.numInputs` contains only `.pub` inputs (`0` `.hid` inputs, `0` OTP pads), `.hid`
return port `y[0]` is rejected if passed in `yPub`, honest `privWires = #[hidIn..., pad..., mul...]`
passes `evalClear`, and forged commitments or wrong witnesses are rejected. -/
def circuitBridgeCheck : Bool :=
  letI : DecidableEq (stdAlgSig.Carrier .gf2_64) := stdAlgSig.decEqCarrier .gf2_64
  letI : DecidableEq (stdAlgSig.Carrier .gf2_192) := stdAlgSig.decEqCarrier .gf2_192
  Id.run do
  let x64 : GF2_64 := ⟨0x12345#64⟩
  let h64 : GF2_64 := ⟨0x54321#64⟩
  let p64 : GF2_64 := ⟨0xabcde#64⟩
  let sq64 := GF2_64.mul x64 x64
  let prod64 := GF2_64.mul x64 h64
  let yPub64 := #[GF2_64.add sq64 p64]
  let leakedY64 := #[GF2_64.add sq64 x64, GF2_64.add sq64 p64]
  let some c64 := compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm yPub64
    | return false
  let some c64Bad := compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm
    #[sq64] | return false
  let some cHid := compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticHidInputMaskedTerm
    #[GF2_64.add prod64 p64] | return false
  let x192 : GF2_192 := ⟨⟨0x11#64⟩, ⟨0x22#64⟩, ⟨0x33#64⟩⟩
  let p192 : GF2_192 := ⟨⟨0x44#64⟩, ⟨0x55#64⟩, ⟨0x66#64⟩⟩
  let sq192 := GF2_192.mul x192 x192
  let yPub192 := #[GF2_192.add sq192 p192]
  let some c192 := compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_192 opticMasked192Term yPub192
    | return false
  return (compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm leakedY64).isNone &&
    c64.numInputs == 1 &&
    cHid.numInputs == 1 &&
    c192.numInputs == 1 &&
    c64.evalClear GF2_64.ringModel #[x64] #[p64, sq64] &&
    !c64Bad.evalClear GF2_64.ringModel #[x64] #[p64, sq64] &&
    cHid.evalClear GF2_64.ringModel #[x64] #[h64, p64, prod64] &&
    !cHid.evalClear GF2_64.ringModel #[x64] #[h64, GF2_64.zero, prod64] &&
    c192.evalClear GF2_192.ringModel #[x192] #[p192, sq192] &&
    !c192.evalClear GF2_192.ringModel #[x192] #[p192, x192]

/-- End-to-end `.word 64` XOR masking check verifying `lowerWordXor`, `evalCommitPortsXor`,
secrecy-partitioned `compileWordXorTermToCircuit` (`pubInputs = #[x]`, `privWires = #[padWord]`,
`yPub = ports.toArray`), and exact `st'.transcript` agreement with `evalSem`. -/
def wordXorTranscriptCheck : Bool := Id.run do
  let x : BitVec 64 := 0x123456789abcdef0#64
  let padWord : UInt64 := 0xfedcba9876543210
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0
      transcript := [], sponge := fun _ _ => 0, meter := 0, squeezeCursor := 0
      padTape := fun n => if n == 0 then some (fun _ => padWord) else none }
  let φ : PhiEnv [(.word 64, .pub)] := .cons x .nil
  let pads := extractPadTapeWords st (termPadCount opticMaskedWordXorTerm)
  let ports := evalCommitPortsXor φ .nil st pads opticMaskedWordXorTerm
  let some g := lowerWordXor (S := stdAlgSig) opticMaskedWordXorTerm | return false
  let some ys := evalCsrDag bv64XorRingModel g #[x, padWord.toBitVec] | return false
  let some c := compileWordXorTermToCircuit (S := stdAlgSig) opticMaskedWordXorTerm ports.toArray
    | return false
  match (evalSem φ .nil st opticMaskedWordXorTerm).1 with
  | .trapped _ _ => return false
  | .ok v st' =>
    return ys.toList == v :: ports &&
      (compileWordXorTermToCircuit (S := stdAlgSig) opticMaskedWordXorTerm ys).isNone &&
      c.numInputs == 1 &&
      st'.transcript == commitTranscriptOfPorts st.phaseOffset opticMaskedWordXorTerm ports &&
      c.evalClear bv64XorRingModel #[x] #[padWord.toBitVec] &&
      !c.evalClear bv64XorRingModel #[x] #[0#64]

/-- In characteristic two, both equal contributions to the copied sum cancel. -/
def squareCheck : Bool := Id.run do
  let some g := lowerTerm (S := stdAlgSig) .gf2_64 inferredSquare | return false
  let C := GF2_64.ringModel
  let some opt := toCompiledOptic C g | return false
  let some ys := evalCsrDag C opt.fwd #[C.one,C.zero] | return false
  let some shared := Aurora.Core.ScopedFoldEngine.evalBoxedTerm inferredSquare
    [C.one,C.zero] ⟨#[C.one],1,#[C.zero]⟩ | return false
  let same := fun (l r : Array GF2_64) => l == r
  return circuitBridgeCheck && wordXorTranscriptCheck &&
    shared.sp == 1 && same shared.stack #[C.one] && same shared.arena #[C.zero,C.one] &&
    opt.residualCount == 2 && ys == #[C.one,C.one,C.one] &&
    evalCsrDag C opt.rev (ys.extract 1 ys.size ++ #[C.one]) == some #[C.zero,C.zero]

@[expose] def word64Regime : AlgSig where
  Regime := Unit
  decEqRegime := inferInstance
  Carrier _ := BitVec 64
  ring _ := bv64RingModel
  decEqCarrier _ := inferInstance
  encodeWords _ x := [UInt64.ofBitVec x]

/-- Two consecutive full-width calls, with reused scratch and an existing
caller frame. The second call permutes the first result back into the inputs. -/
private def wordBoxCheck : Bool := Id.run do
  let wire : Aurora.Core.OpenHypergraph.WireDecl word64Regime := ⟨.alg (), .omega, .pub⟩
  let net : Aurora.Core.OpenHypergraph.HNet word64Regime :=
    ⟨[wire, wire, {wire with grade := .lin}, wire],
     [⟨.mul (), [0,1], [2]⟩, ⟨.add (), [2,0], [3]⟩], [0,1], [], [3,0]⟩
  let some box := Aurora.Core.HypergraphStackEval.box? net | return false
  let rejected := {net with wires := [{wire with grade := .linExact}, wire, wire, wire]}
  let run := Aurora.Core.HypergraphStackEval.evalBoxedSubNet (Sig := word64Regime) () box
  let some first := run [-1#64, 2#64] ⟨#[99#64], 1, #[13#64]⟩ | return false
  let some next := run [first.arena.getD 2 0#64, first.arena.getD 1 0#64] first | return false
  let same := fun (l r : Array (BitVec 64)) => l == r
  return (Aurora.Core.HypergraphStackEval.box? rejected).isNone &&
    (run [1#64] next).isNone && next.sp == 1 && next.storage.size == 5 &&
    same next.stack #[99#64] && same next.arena #[13#64, -3#64, -1#64, 2#64, -1#64]

/-- For (w² − x, w + pad) the Jacobian at w = 7 has rows (-1,14,0)
and (0,1,1). Check both rows and the three input cotangents independently. -/
def wordCheck : Bool := Id.run do
  let some g := lowerWord squareWitness | return false
  let C := bv64RingModel
  let some opt := toCompiledOptic C g | return false
  let x := #[49#64,7#64,19#64]
  let dx := #[2#64,3#64,5#64]
  let q := #[11#64,13#64]
  let a : Ty stdAlgSig := .word 64
  let pads : DeltaEnv (padContext (S := stdAlgSig) (.word 64) 2) :=
    .cons (e := ⟨.word 64,.linExact,.hid⟩) (23#64)
      (.cons (e := ⟨.word 64,.linExact,.hid⟩) (31#64) .nil)
  let some (ys, sealed) := maskedForward a C opt x 2 pads | return false
  let some dy := jvpCsrDag C g x dx | return false
  let some grad := maskedReverse a C opt sealed q 2 pads | return false
  let same := fun (l r : Array (BitVec 64)) => l == r
  return wordBoxCheck && opt.residualCount == 2 && same ys #[0#64,26#64] && same sealed #[30#64,38#64] &&
    (maskedForward a C opt x 0 .nil).isNone &&
    (maskedReverse a C opt #[30#64] q 2 pads).isNone &&
    (evalCsrDag C opt.fwd #[49#64,7#64]).isNone &&
    dy == #[40#64,8#64] && same grad #[-11#64,167#64,13#64] &&
    hgDot C q.toList dy.toList == hgDot C grad.toList dx.toList

end Aurora.Surface.OpticVerifier
end
