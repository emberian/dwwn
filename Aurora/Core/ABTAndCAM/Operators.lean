module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Codec

public section
namespace Aurora.Core.ABT
open Aurora.Prelude

/-- Single-spine 24-tag homoiconic operator signature unifying `KernelOp` (`tags 1..15`) and
multi-sorted machine / Fiat-Shamir / protocol operators (`tags 16..24`):
- `1..15`: `kernel op` (`KernelOp`);
- `16`: `readReg regId`;
- `17`: `memLoad space widthBytes`;
- `18`: `shiftCommit holderTag tagWord isHid`;
- `19`: `squeezeChal codec phaseStep`;
- `20`: `bridgeCut srcCodec dstCodec bitWidth`;
- `21`: `gammaMux isSecretCond`;
- `22`: `thetaLoop fuel phaseStride`;
- `23`: `parCommit regIds hasNextPc`;
- `24`: `coSubCut slotIdx gen demandTag isFill`. -/
inductive AuroraOp where
  | kernel      (op : KernelOp)
  | readReg     (regId : Nat)
  | memLoad     (space widthBytes : Nat)
  | shiftCommit (holderTag : UInt8) (tagWord : UInt64) (isHid : Bool)
  | squeezeChal (codec : ChallengeCodec) (phaseStep : Nat)
  | bridgeCut   (srcCodec dstCodec : ChallengeCodec) (bitWidth : Nat)
  | gammaMux    (isSecretCond : Bool)
  | thetaLoop   (fuel phaseStride : Nat)
  | parCommit   (regIds : List Nat) (hasNextPc : Bool)
  | coSubCut    (slotIdx gen demandTag : Nat) (isFill : Bool)
  deriving DecidableEq, Repr

namespace AuroraOp

/-- Compact 5-bit operator tag (`1..24 < 32`) packed into `CamSummary64v2.tag`. -/
@[expose] def tag5 : AuroraOp → UInt8
  | .kernel op            => op.tag6
  | .readReg _            => 16
  | .memLoad _ _          => 17
  | .shiftCommit _ _ _    => 18
  | .squeezeChal _ _      => 19
  | .bridgeCut _ _ _      => 20
  | .gammaMux _           => 21
  | .thetaLoop _ _        => 22
  | .parCommit _ _        => 23
  | .coSubCut _ _ _ _     => 24

theorem tag5_lt_32 (op : AuroraOp) : op.tag5.toNat < 32 := by
  cases op with
  | kernel kop =>
    cases kop <;> simp [tag5, KernelOp.tag6]
  | readReg _ | memLoad _ _ | shiftCommit _ _ _ | squeezeChal _ _
  | bridgeCut _ _ _ | gammaMux _ | thetaLoop _ _ | parCommit _ _ | coSubCut _ _ _ _ =>
    simp [tag5]

/-- Whether the operator head itself carries `@Hid` secret data or secret control flow. -/
@[expose] def hasHidHead : AuroraOp → Bool
  | .shiftCommit _ _ isHid => isHid
  | .gammaMux isSec        => isSec
  | .kernel _ | .readReg _ | .memLoad _ _ | .squeezeChal _ _
  | .bridgeCut _ _ _ | .thetaLoop _ _ | .parCommit _ _ | .coSubCut _ _ _ _ => false

/-- Whether the operator head introduces a Ghost-mode (`G`) entity. -/
@[expose] def hasGhostHead : AuroraOp → Bool
  | .kernel op => op.hasGhostHead
  | _          => false

/-- Whether the operator head references a sealed global constant. -/
@[expose] def hasSealedHead : AuroraOp → Bool
  | .kernel op => op.hasSealedHead
  | _          => false

/-- Second-order scopes for the machine operators. ReadReg is a value in
the arena. Continuations bind their result(s), including both bridge outputs. -/
@[expose] def valence : AuroraOp → List Nat
  | .kernel op => op.valence
  | .readReg _ => []
  | .memLoad .. | .shiftCommit .. => [0, 1]
  | .squeezeChal .. => [1]
  | .bridgeCut .. => [0, 2]
  | .gammaMux .. => [0, 0, 0]
  | .thetaLoop .. => [0, 1, 1]
  | .parCommit regs next => List.replicate (regs.length + next.toNat + 1) 0
  | .coSubCut _ _ _ fill => if fill then [0, 0, 2] else [0]

/-- Tag followed by payload. Variable-length fields are last in their
record, whose arity is encoded by encodeNatList. -/
@[expose] def kernelFields : KernelOp → List Nat
  | .Univ n g => [1, n, g.toNat]
  | .Hom => [2]
  | .Coh n => [3, n]
  | .Data d n => [4, d, n]
  | .Con t n => [5, t, n]
  | .ElimPos p bs => 6 :: (match p with | .pos => 1 | .neg => 2 | .need => 3 | .coneed => 4) :: bs
  | .Codata d n => [7, d, n]
  | .Cocase bs => 8 :: bs
  | .Obs s n => [9, s, n]
  | .Isect f => [10, match f with | .ty => 1 | .ipair => 2 | .iprojL => 3 | .iprojR => 4]
  | .Shift a => [11, match a with
      | .downPos => 1 | .upNeg => 2 | .downNeed => 3 | .upConeed => 4
      | .upM0L => 5 | .downM0L => 6 | .upM0K => 7 | .downM0K => 8
      | .upGM0 => 9 | .boxDeLaM => 10]
  | .Cut p => [12, match p with | .pos => 1 | .neg => 2 | .need => 3 | .coneed => 4]
  | .Const s => [13, s.id, s.isSealed.toNat,
      match s.mode with | .L => 1 | .K => 2 | .M0 => 3 | .G => 4]
  | .Prim64 (.lit w) => [14, 1, w.toNat]
  | .Prim64 (.bin b) => [14, 2, match b with
      | .add => 1 | .sub => 2 | .mul => 3 | .bitXor => 4 | .bitAnd => 5]
  | .CertCut j => [15, j]

@[expose] def fields : AuroraOp → List Nat
  | .kernel op => kernelFields op
  | .readReg r => [16, r]
  | .memLoad s w => [17, s, w]
  | .shiftCommit h w b => [18, h.toNat, w.toNat, b.toNat]
  | .squeezeChal c p => [19, c.tagWord.toNat, p]
  | .bridgeCut c d w => [20, c.tagWord.toNat, d.tagWord.toNat, w]
  | .gammaMux b => [21, b.toNat]
  | .thetaLoop n s => [22, n, s]
  | .parCommit rs b => 23 :: b.toNat :: rs
  | .coSubCut i g d b => [24, i, g, d, b.toNat]

@[expose] def encodeKernelOpWords (op : KernelOp) := encodeNatList (kernelFields op)
@[expose] def encodeWords (op : AuroraOp) := encodeNatList op.fields

end AuroraOp
end Aurora.Core.ABT
end
