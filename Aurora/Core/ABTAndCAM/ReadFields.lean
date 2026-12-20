module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Operators
public import Aurora.Core.ABTAndCAM.Summary

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false
namespace Aurora.Core.ABT
open Aurora.Prelude
namespace AuroraOp

@[expose] def readCodec : Nat → ChallengeCodec
  | 1 => .gf2 | 2 => .gf2_64 | 3 => .gf2_192 | 4 => .fp61 | 5 => .cycloModQ | _ => .intRing

@[expose] def readPol : Nat → SysDPolarity
  | 1 => .pos | 2 => .neg | 3 => .need | _ => .coneed

/-- Left inverse on canonical fields. Wire readers must also check that the
result re-encodes to the original fields to reject out-of-range inputs. -/
@[expose] def readFields : List Nat → Option AuroraOp
  | [1, n, g] => some (.kernel (.Univ n (g == 1)))
  | [2] => some (.kernel .Hom)
  | [3, n] => some (.kernel (.Coh n))
  | [4, d, n] => some (.kernel (.Data d n))
  | [5, t, n] => some (.kernel (.Con t n))
  | 6 :: p :: bs => some (.kernel (.ElimPos (readPol p) bs))
  | [7, d, n] => some (.kernel (.Codata d n))
  | 8 :: bs => some (.kernel (.Cocase bs))
  | [9, s, n] => some (.kernel (.Obs s n))
  | [10, f] => some (.kernel (.Isect (match f with
      | 1 => .ty | 2 => .ipair | 3 => .iprojL | _ => .iprojR)))
  | [11, a] => some (.kernel (.Shift (match a with
      | 1 => .downPos | 2 => .upNeg | 3 => .downNeed | 4 => .upConeed
      | 5 => .upM0L | 6 => .downM0L | 7 => .upM0K | 8 => .downM0K
      | 9 => .upGM0 | _ => .boxDeLaM)))
  | [12, p] => some (.kernel (.Cut (readPol p)))
  | [13, n, b, m] => some (.kernel (.Const ⟨n, b == 1, match m with
      | 1 => .L | 2 => .K | 3 => .M0 | _ => .G⟩))
  | [14, 1, w] => some (.kernel (.Prim64 (.lit (UInt64.ofNat w))))
  | [14, 2, b] => some (.kernel (.Prim64 (.bin (match b with
      | 1 => .add | 2 => .sub | 3 => .mul | 4 => .bitXor | _ => .bitAnd))))
  | [15, j] => some (.kernel (.CertCut j))
  | [16, r] => some (.readReg r)
  | [17, s, w] => some (.memLoad s w)
  | [18, h, w, b] => some (.shiftCommit (UInt8.ofNat h) (UInt64.ofNat w) (b == 1))
  | [19, c, p] => some (.squeezeChal (readCodec c) p)
  | [20, c, d, w] => some (.bridgeCut (readCodec c) (readCodec d) w)
  | [21, b] => some (.gammaMux (b == 1))
  | [22, n, s] => some (.thetaLoop n s)
  | 23 :: b :: rs => some (.parCommit rs (b == 1))
  | [24, i, g, d, b] => some (.coSubCut i g d (b == 1))
  | _ => none

private theorem readCodec_tag (c : ChallengeCodec) : readCodec c.tagWord.toNat = c := by
  cases c <;> rfl

theorem readFields_fields (op : AuroraOp) : readFields op.fields = some op := by
  cases op with
  | kernel k =>
    cases k with
    | Univ _ b => cases b <;> rfl
    | ElimPos p _ | Cut p => cases p <;> rfl
    | Isect f => cases f <;> rfl
    | Shift a => cases a <;> rfl
    | Const s => rcases s with ⟨n, b, m⟩; cases b <;> cases m <;> rfl
    | Prim64 p =>
      cases p with
      | lit w => simp only [fields, kernelFields, readFields, UInt64.ofNat_toNat]
      | bin b => cases b <;> rfl
    | _ => rfl
  | shiftCommit h w b =>
    cases b <;> simp only [fields, readFields, UInt8.ofNat_toNat, UInt64.ofNat_toNat] <;> rfl
  | squeezeChal _ _ | bridgeCut _ _ _ => simp only [fields, readFields, readCodec_tag]
  | gammaMux b | coSubCut _ _ _ b | parCommit _ b => cases b <;> rfl
  | _ => rfl

theorem fields_injective {a b : AuroraOp} (h : fields a = fields b) : a = b :=
  Option.some.inj (by simpa only [readFields_fields] using congrArg readFields h)

/-- Full 64-bit `splitMix64` payload digest across `encodeWords op`. -/
@[expose] def payloadMix64 (op : AuroraOp) : UInt64 :=
  (encodeWords op).foldl
    (fun acc w => CamSummary64.splitMix64 (acc ^^^ (w + 0x9e3779b97f4a7c15)))
    0x243f6a8885a308d3

end AuroraOp

end Aurora.Core.ABT
end
