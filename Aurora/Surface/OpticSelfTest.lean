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

/-- In characteristic two, both equal contributions to the copied sum cancel. -/
def squareCheck : Bool := Id.run do
  let some g := lowerTerm (S := stdAlgSig) .gf2_64 inferredSquare | return false
  let C := GF2_64.ringModel
  let some opt := toCompiledOptic C g | return false
  let some ys := evalCsrDag C opt.fwd #[C.one,C.zero] | return false
  let some shared := Aurora.Core.ScopedFoldEngine.evalBoxedTerm inferredSquare
    [C.one,C.zero] ⟨#[C.one],1,#[C.zero]⟩ | return false
  let same := fun (l r : Array GF2_64) => l == r
  return shared.sp == 1 && same shared.stack #[C.one] && same shared.arena #[C.zero,C.one] &&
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
