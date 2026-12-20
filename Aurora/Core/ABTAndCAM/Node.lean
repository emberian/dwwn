module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Header

public section
namespace Aurora.Core.ABT
open Aurora.Prelude

/-- The summary is tied to the precise tree by an erased equality. With a
resident header this path performs no traversal when the comparison succeeds. -/
@[expose] def substAtFromWord (cutoff : Nat) (arg t : ABT) (word : UInt64)
    (_exact : word = (summaryV2Of t).toWord64) : ABT :=
  let hw := CamSummary64v2.ofWord64 word
  if hw.freeDepth16 < 65535 && hw.freeDepth16 ≤ cutoff then
    t
  else
    substAt cutoff arg t

/-- Direct tree entry point when the caller has no cached summary. -/
@[expose] def substAtV2PackedWord (cutoff : Nat) (arg t : ABT) : ABT :=
  substAtFromWord cutoff arg t (summaryV2Of t).toWord64 rfl

theorem substAtV2PackedWord_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtV2PackedWord cutoff arg t = substAt cutoff arg t := by
  unfold substAtV2PackedWord substAtFromWord
  by_cases h : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535 ∧
               (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte]
    exact (camSummary64v2_single_cmp_subst_bypass cutoff arg t h.1 h.2).symm
  · have hF : (decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535) &&
               decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff)) = false := by
      cases h1 : decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535)
      · rfl
      · cases h2 : decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff)
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ h
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

theorem substAtFromWord_eq_substAt (cutoff : Nat) (arg t : ABT) (word : UInt64)
    (h : word = (summaryV2Of t).toWord64) :
    substAtFromWord cutoff arg t word h = substAt cutoff arg t := by
  subst word
  exact substAtV2PackedWord_eq_substAt cutoff arg t

/-! ## 7. Unified 24-Tag Homoiconic `AuroraOp` & Collision-Resolved `HomoiconicArena` (`CamArena(AuroraOp)`) -/

/-- 31-bit collision-resolved handle indexing into a `HomoiconicArena` (`raw.toNat < 2^31`). -/
structure CamHandle where
  raw : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace CamHandle

@[expose] def toNat (h : CamHandle) : Nat := h.raw.toNat

@[expose] def ofNat (n : Nat) : CamHandle := ⟨UInt32.ofNat n⟩

theorem ext {a b : CamHandle} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; exact congrArg CamHandle.mk h

end CamHandle

/-- One canonical DAG node inside a 24-tag `HomoiconicArena`:
- `.bvar idx isHidLeaf`: de Bruijn variable (optionally marked `@Hid` secret leaf);
- `.opNode op kids weight isHidLeaf`: 24-tag `AuroraOp` node with `(binderCount, childHandleIdx)`
  children, explicit `weight : UInt64` (framing linear pullback/scale weights!), and `@Hid` bit. -/
inductive ArenaNode24 where
  | bvar   (idx : Nat) (isHidLeaf : Bool := false)
  | opNode (op : AuroraOp) (kids : List (Nat × Nat)) (weight : UInt64 := 1) (isHidLeaf : Bool := false)
  deriving DecidableEq, Repr, Inhabited

end Aurora.Core.ABT
end
