module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.OpticVerifier
import Aurora.Surface.ProgramExamples
import Aurora.Core.ScopedAlgBlock
import Aurora.Core.OpenHypergraph.Project
import Aurora.Exec.CircuitExtraction
import Aurora.Prob.FinProb.Couplings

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

/-- Single-regime `AlgSig` over executable `GF192Word` (`gf192RingModel`). -/
private def gf192WordAlgSig : AlgSig where
  Regime := Unit
  decEqRegime := inferInstance
  Carrier _ := Aurora.Exec.FieldsSoA.GF192Word
  ring _ := Aurora.Exec.FieldsSoA.gf192RingModel
  decEqCarrier _ := inferInstance
  encodeWords _ x := [x.w0, x.w1, x.w2]

/-- Compiled characteristic-2 repeated-output dual-derivative & VJP check over `GF192Word`,
`GF2_192`, and `GF2_64`: `x * y` exported twice `[2, 2]` with distinct cotangents `q₀ ≠ q₁`
yields a nonzero dual derivative and nonzero paired VJP, whereas equal cotangents `[q₀, q₀]`
and `x * x` (`dualSquareNet`) cancel to `0` (`1 + 1 = 0`). -/
def char2MulDupOpticCheck : Bool :=
  let openH := fun {Sig : AlgSig} (r : Sig.Regime)
      (x y dx dy q₀ q₁ : Sig.Carrier r) =>
    letI : DecidableEq (Sig.Carrier r) := Sig.decEqCarrier r
    let C := Sig.ring r
    let net := Aurora.Core.OpenHypergraph.mulDupOutNet (Sig := Sig) r
    let sq := Aurora.Core.OpenHypergraph.dualSquareNet (Sig := Sig) r
    let opt := Aurora.Core.OpenHypergraph.toOptic #[] net
    let d : Aurora.Core.OpenHypergraph.RegimeAssign Sig r :=
      fun i => if i == 0 then dx else if i == 1 then dy else C.zero
    let sqZero :=
      match Aurora.Core.OpenHypergraph.evalDualGates (Sig := Sig) r sq [x] [dx] with
      | some vdSq => (vdSq 1).2 == C.zero
      | none => false
    match Aurora.Core.OpenHypergraph.evalRegime (Sig := Sig) r net [x, y],
          Aurora.Core.OpenHypergraph.evalDualGates (Sig := Sig) r net [x, y] [dx, dy] with
    | some v, some vd =>
      let resVals := opt.residuals.map v
      match Aurora.Core.OpenHypergraph.evalRegime (Sig := Sig) r opt.rev (resVals ++ [q₀, q₁]),
            Aurora.Core.OpenHypergraph.evalRegime (Sig := Sig) r opt.rev (resVals ++ [q₀, q₀]) with
      | some revDiff, some revSame =>
        let lhs := Aurora.Core.OpenHypergraph.dotPortValues (Sig := Sig) r net.outputs [q₀, q₁]
          (fun w => (vd w).2)
        let rhs := Aurora.Core.OpenHypergraph.dotPorts (Sig := Sig) r net.inputs revDiff d
        let cancel := Aurora.Core.OpenHypergraph.dotPorts (Sig := Sig) r net.inputs revSame d
        Aurora.Core.OpenHypergraph.wfGraded (Aurora.Core.OpenHypergraph.toHg opt.rev) &&
          decide opt.rev.inputs.Nodup &&
          sqZero &&
          decide (q₀ ≠ q₁) &&
          decide ((vd 2).2 ≠ C.zero) &&
          decide (lhs = rhs) &&
          decide (rhs ≠ C.zero) &&
          decide (cancel = C.zero)
      | _, _ => false
    | _, _ => false
  let okWord := openH (Sig := gf192WordAlgSig) ()
    ⟨3, 5, 7⟩ ⟨11, 13, 17⟩ ⟨1, 0, 0⟩ ⟨2, 3, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  let ok192 := openH (Sig := stdAlgSig) .gf2_192
    ⟨⟨3#64⟩, ⟨5#64⟩, ⟨7#64⟩⟩ ⟨⟨11#64⟩, ⟨13#64⟩, ⟨17#64⟩⟩
    GF2_192.one ⟨⟨2#64⟩, ⟨3#64⟩, ⟨0#64⟩⟩ GF2_192.one ⟨⟨0#64⟩, ⟨1#64⟩, ⟨0#64⟩⟩
  let ok64 := openH (Sig := stdAlgSig) .gf2_64
    ⟨3#64⟩ ⟨11#64⟩ GF2_64.one ⟨5#64⟩ GF2_64.one ⟨2#64⟩
  okWord && ok192 && ok64

/-- Compiled edge-case check for `repairCoset` / `repairCosetFast` (`@[csimp]`):
0-degree (`n=0, rate=0` & `rate=2`), degree-1 `rate=1` fallback (`d = e`), degree-1 `rate=2`
fast path (`d = e - 2`) at exact bounded-distance limit `3` errors and `4`-error / full-coset
rejection, plus bad-shape rejection. -/
def repairCosetFastCheck : Bool :=
  let W := Aurora.Exec.FieldsSoA.GF192Word
  let zero := Aurora.Exec.FieldsSoA.gf192Zero
  let one := Aurora.Exec.FieldsSoA.gf192One
  let poly1 : List W := [one, ⟨3, 1, 0⟩]
  let code4 : Array W := Array.ofFn fun i : Fin 4 =>
    Aurora.Exec.FieldsSoA.rsEval poly1 (Aurora.Exec.Scaled384.Repair.point 4 i.val)
  let code4Err1 := code4.setIfInBounds 0 zero
  let code4Err2 := (code4.setIfInBounds 0 zero).setIfInBounds 1 zero
  let code8 : Array W := Array.ofFn fun i : Fin 8 =>
    Aurora.Exec.FieldsSoA.rsEval poly1 (Aurora.Exec.Scaled384.Repair.point 8 i.val)
  let code8Err3 := ((code8.setIfInBounds 0 zero).setIfInBounds 3 zero).setIfInBounds 7 zero
  let code8Err4 := code8Err3.setIfInBounds 5 zero
  let code8Full : Array W :=
    #[⟨0, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩, zero, zero, zero, ⟨0, 0, 2⟩, ⟨0, 0, 2⟩]
  let okDeg0 :=
    Aurora.Exec.Scaled384.repairCoset 0 0 #[one] == #[one] &&
    Aurora.Exec.Circuit384.repairCosetFast 0 0 #[one] == #[one] &&
    Aurora.Exec.Scaled384.repairCoset 0 2 #[zero, one, one, one] == #[one] &&
    Aurora.Exec.Scaled384.repairCoset 0 2 #[zero, zero, one, one] == #[] &&
    Aurora.Exec.Scaled384.repairCoset 0 2 #[zero, one, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩] == #[] &&
    Aurora.Exec.Scaled384.repairCoset 0 2 #[one, one] == #[]
  let okDeg1 :=
    Aurora.Exec.Scaled384.repairCoset 1 1 code4Err1 == #[code4.getD 0 zero, code4.getD 1 zero] &&
    Aurora.Exec.Scaled384.repairCoset 1 1 code4Err2 == #[] &&
    Aurora.Exec.Scaled384.repairCoset 1 2 code8Err3 == #[code8.getD 0 zero, code8.getD 1 zero] &&
    Aurora.Exec.Circuit384.repairCosetFast 1 2 code8Err3 == #[code8.getD 0 zero, code8.getD 1 zero] &&
    Aurora.Exec.Scaled384.repairCoset 1 2 code8Err4 == #[] &&
    Aurora.Exec.Scaled384.repairCoset 1 2 code8Full == #[]
  okDeg0 && okDeg1

/-- Compiled check exercising all three `SampleDist` `@[csimp]` loop evaluators
(`probOf`, `mass`, `period`) on point-mass, uniform, and heterogeneous-period `bind`. -/
def sampleDistFastCheck : Bool :=
  let d := Aurora.Prob.FinProb.otpBit false
  let k : Bool → Aurora.Prob.FinProb.SampleDist Bool := fun b =>
    if b then ⟨3, by decide, fun i => i.val == 0⟩ else d
  let b := d.bind k
  let p := b.probOf id
  let pPure := (Aurora.Prob.FinProb.SampleDist.pure true).probOf id
  d.period k == 6 &&
    p.num == 5 && p.den == 12 &&
    b.mass (fun x => if x then 1 else 0) == 5 &&
    pPure.num == 1 && pPure.den == 1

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
    char2MulDupOpticCheck && repairCosetFastCheck && sampleDistFastCheck &&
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
