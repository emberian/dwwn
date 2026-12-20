module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.ReadFields
public import Aurora.Core.ABTAndCAM.PackedScope

public section
namespace Aurora.Core.ABT
open Aurora.Prelude

/-- Packed 64-bit `CamSummary64v2` hardware DAG header (`Sub-Carbon 2` layout):
`tag(5b, [0..4]) | hasHid(1b, [5]) | hasGhost(1b, [6]) | sealSym(1b, [7]) | freeDepth16(16b, [8..23]) | hash40(40b, [24..63])`.
- `freeDepth16` is `+1`-shifted: `0` certifies closure (one `ZF` check). Below saturation `k + 1` means max loose
  de Bruijn index is `k` (saturated at `65535 = 0xFFFF` sticky sentinel);
- `hash40` is accumulated in full 64-bit `splitMix64` and truncated ONCE (`&&& 0xFFFFFFFFFF`) at packing. -/
structure CamSummary64v2 where
  tag         : UInt8   -- 5 bits [0..4] (0..31)
  hasHid      : Bool    -- 1 bit  [5]
  hasGhost    : Bool    -- 1 bit  [6]
  sealSym     : Bool    -- 1 bit  [7]
  freeDepth16 : Nat     -- 16 bits [8..23], +1 shifted: 0 = closed, k+1 = max loose bvar k
  hash40      : UInt64  -- 40 bits [24..63]
  deriving DecidableEq, Repr, Inhabited

namespace CamSummary64v2

/-- Saturating 16-bit `+1`-shifted depth ceiling (`Nat.min d 65535`). -/
@[expose] def capFreeDepth16 (d : Nat) : Nat :=
  Nat.min d 65535

theorem capFreeDepth16_le (d : Nat) : capFreeDepth16 d ≤ 65535 :=
  Nat.min_le_right d 65535

theorem capFreeDepth16_eq_of_le {d : Nat} (h : d ≤ 65535) : capFreeDepth16 d = d :=
  Nat.min_eq_left h

theorem capFreeDepth16_eq_of_lt {d : Nat} (h : d < 65535) : capFreeDepth16 d = d :=
  Nat.min_eq_left (Nat.le_of_lt h)

/-- Pack `CamSummary64v2` into one 64-bit hardware word:
`tag(5b) | hasHid(1b) | hasGhost(1b) | sealSym(1b) | freeDepth16(16b) | hash40(40b)`. -/
@[expose] def toWord64 (s : CamSummary64v2) : UInt64 :=
  let nTag   : Nat := s.tag.toNat % 32
  let nHid   : Nat := (if s.hasHid then 1 else 0) * 32
  let nGhost : Nat := (if s.hasGhost then 1 else 0) * 64
  let nSeal  : Nat := (if s.sealSym then 1 else 0) * 128
  let nDepth : Nat := capFreeDepth16 s.freeDepth16 * 256
  let nHash  : Nat := (s.hash40.toNat % 1099511627776) * 16777216
  UInt64.ofNat (nTag + nHid + nGhost + nSeal + nDepth + nHash)

/-- Unpack one 64-bit hardware word into `CamSummary64v2`. -/
@[expose] def ofWord64 (w : UInt64) : CamSummary64v2 :=
  let n := w.toNat
  { tag         := UInt8.ofNat (n % 32)
    hasHid      := decide (((n / 32) % 2) = 1)
    hasGhost    := decide (((n / 64) % 2) = 1)
    sealSym     := decide (((n / 128) % 2) = 1)
    freeDepth16 := (n / 256) % 65536
    hash40      := UInt64.ofNat ((n / 16777216) % 1099511627776) }

private theorem packV2_extract (t bHid bGhost bSeal dCap hPart : Nat)
    (hTag : t < 32) (hHid : bHid ≤ 1) (hGhost : bGhost ≤ 1) (hSeal : bSeal ≤ 1)
    (hCap : dCap ≤ 65535) (hHash : hPart < 1099511627776) :
    let N := t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256 + hPart * 16777216
    N < 18446744073709551616 ∧
    N % 32 = t ∧
    (N / 32) % 2 = bHid ∧
    (N / 64) % 2 = bGhost ∧
    (N / 128) % 2 = bSeal ∧
    (N / 256) % 65536 = dCap ∧
    (N / 16777216) % 1099511627776 = hPart := by
  intro N
  have hLow5 : t < 32 := hTag
  have hLow6 : t + bHid * 32 < 64 := by omega
  have hLow7 : t + bHid * 32 + bGhost * 64 < 128 := by omega
  have hLow8 : t + bHid * 32 + bGhost * 64 + bSeal * 128 < 256 := by omega
  have hLow24 : t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256 < 16777216 := by omega
  have hNlt : N < 18446744073709551616 := by
    have hh : hPart * 16777216 ≤ 1099511627775 * 16777216 :=
      Nat.mul_le_mul_right 16777216 (Nat.le_of_lt_succ hHash)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow24 hh) (by decide)
  have hMod32 : N % 32 = t := by
    have hEq : N = t + (bHid + bGhost * 2 + bSeal * 4 + dCap * 8 + hPart * 524288) * 32 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLow5]
  have hDiv32 : (N / 32) % 2 = bHid := by
    have hEq : N = t + (bHid + 2 * (bGhost + bSeal * 2 + dCap * 4 + hPart * 262144)) * 32 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 32),
      Nat.div_eq_of_lt hLow5, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hHid)
  have hDiv64 : (N / 64) % 2 = bGhost := by
    have hEq : N = (t + bHid * 32) + (bGhost + 2 * (bSeal + dCap * 2 + hPart * 131072)) * 64 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hLow6, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hGhost)
  have hDiv128 : (N / 128) % 2 = bSeal := by
    have hEq : N = (t + bHid * 32 + bGhost * 64) + (bSeal + 2 * (dCap + hPart * 65536)) * 128 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 128),
      Nat.div_eq_of_lt hLow7, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hSeal)
  have hDiv256 : (N / 256) % 65536 = dCap := by
    have hEq : N = (t + bHid * 32 + bGhost * 64 + bSeal * 128) + (dCap + hPart * 65536) * 256 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt hLow8, Nat.zero_add, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCap (by decide))
  have hDiv16M : (N / 16777216) % 1099511627776 = hPart := by
    have hEq : N = (t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256) + hPart * 16777216 := rfl
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 16777216),
      Nat.div_eq_of_lt hLow24, Nat.zero_add, Nat.mod_eq_of_lt hHash]
  exact ⟨hNlt, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M⟩

/-- Universal bitfield extraction lemma for `CamSummary64v2`: unpacking `toWord64 s` recovers all
six bitfields exactly (with `freeDepth16` saturated at `65535` and `tag`/`hash40` masked to 5b/40b). -/
theorem ofWord64_toWord64_fields (s : CamSummary64v2) :
    let u := ofWord64 (toWord64 s)
    u.tag = UInt8.ofNat (s.tag.toNat % 32) ∧
    u.hasHid = s.hasHid ∧
    u.hasGhost = s.hasGhost ∧
    u.sealSym = s.sealSym ∧
    u.freeDepth16 = capFreeDepth16 s.freeDepth16 ∧
    u.hash40 = UInt64.ofNat (s.hash40.toNat % 1099511627776) := by
  unfold ofWord64 toWord64
  obtain ⟨hNlt, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M⟩ :=
    packV2_extract
      (s.tag.toNat % 32)
      (if s.hasHid then 1 else 0)
      (if s.hasGhost then 1 else 0)
      (if s.sealSym then 1 else 0)
      (capFreeDepth16 s.freeDepth16)
      (s.hash40.toNat % 1099511627776)
      (Nat.mod_lt _ (by decide))
      (by cases s.hasHid <;> decide)
      (by cases s.hasGhost <;> decide)
      (by cases s.sealSym <;> decide)
      (capFreeDepth16_le s.freeDepth16)
      (Nat.mod_lt _ (by decide))
  let N :=
    s.tag.toNat % 32 +
    (if s.hasHid then 1 else 0) * 32 +
    (if s.hasGhost then 1 else 0) * 64 +
    (if s.sealSym then 1 else 0) * 128 +
    capFreeDepth16 s.freeDepth16 * 256 +
    (s.hash40.toNat % 1099511627776) * 16777216
  have hEqToNat : (UInt64.ofNat N).toNat = N := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hNlt
  dsimp only
  change UInt8.ofNat ((UInt64.ofNat N).toNat % 32) = _ ∧
    decide ((((UInt64.ofNat N).toNat / 32) % 2) = 1) = s.hasHid ∧
    decide ((((UInt64.ofNat N).toNat / 64) % 2) = 1) = s.hasGhost ∧
    decide ((((UInt64.ofNat N).toNat / 128) % 2) = 1) = s.sealSym ∧
    ((UInt64.ofNat N).toNat / 256) % 65536 = capFreeDepth16 s.freeDepth16 ∧
    UInt64.ofNat (((UInt64.ofNat N).toNat / 16777216) % 1099511627776) = _
  rw [hEqToNat, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  · cases s.hasHid <;> rfl
  · cases s.hasGhost <;> rfl
  · cases s.sealSym <;> rfl

/-- **Exact Lossless Pack/Unpack Roundtrip (`camSummary64v2_pack_unpack_roundtrip`):**
For every valid `s : CamSummary64v2` (`tag < 32`, `freeDepth16 ≤ 65535`, `hash40 < 2^40`),
`ofWord64 (toWord64 s) = s` identically across all 64 bits. -/
theorem camSummary64v2_pack_unpack_roundtrip (s : CamSummary64v2)
    (hTag : s.tag.toNat < 32)
    (hDepth : s.freeDepth16 ≤ 65535)
    (hHash : s.hash40.toNat < 1099511627776) :
    ofWord64 (toWord64 s) = s := by
  obtain ⟨hT, hHid, hGh, hSl, hD, hH⟩ := ofWord64_toWord64_fields s
  cases hs : s with
  | mk tag hasHid hasGhost sealSym freeDepth16 hash40 =>
    subst hs
    dsimp only at hT hHid hGh hSl hD hH hTag hDepth hHash
    have hTagEq : UInt8.ofNat (tag.toNat % 32) = tag := by
      rw [Nat.mod_eq_of_lt hTag, UInt8.ofNat_toNat]
    have hDepthEq : capFreeDepth16 freeDepth16 = freeDepth16 :=
      capFreeDepth16_eq_of_le hDepth
    have hHashEq : UInt64.ofNat (hash40.toNat % 1099511627776) = hash40 := by
      rw [Nat.mod_eq_of_lt hHash, UInt64.ofNat_toNat]
    cases hu : ofWord64 (toWord64 ⟨tag, hasHid, hasGhost, sealSym, freeDepth16, hash40⟩) with
    | mk ut uh ug us ud uha =>
      rw [hu] at hT hHid hGh hSl hD hH
      dsimp only at hT hHid hGh hSl hD hH
      rw [hT, hTagEq, hHid, hGh, hSl, hD, hDepthEq, hH, hHashEq]

/-- Concrete 64-bit roundtrip verification witness across all six `CamSummary64v2` bitfields. -/
theorem camSummary64v2_sample_roundtrip :
    let s : CamSummary64v2 :=
      { tag := 24, hasHid := true, hasGhost := false, sealSym := true,
        freeDepth16 := 4097, hash40 := 0x123456789a }
    ofWord64 (toWord64 s) = s := by
  decide

/-- Saturation records loss of information. Even a large binder cannot undo it. -/
@[expose] def liftFreeDepth (k childDepth : Nat) : Nat :=
  if childDepth ≥ 65535 then 65535 else childDepth - k

theorem liftFreeDepth_sticky (k d : Nat) (h : 65535 ≤ d) :
    liftFreeDepth k d = 65535 := ite_eq_left h

/-- Full 64-bit `splitMix64` child fold for `CamSummary64v2` (truncation to 40b deferred to final node). -/
@[expose] def foldChildrenV2 :
    List (Nat × CamSummary64v2) → Nat × Bool × Bool × Bool × UInt64
  | [] => (0, false, false, false, 0x9e3779b97f4a7c15)
  | (k, cs) :: rest =>
    let (rDepth, rHid, rGhost, rSeal, rHash) := foldChildrenV2 rest
    let cDepth := liftFreeDepth k cs.freeDepth16
    let depth' := CamSummary64.natMax cDepth rDepth
    let hid'   := cs.hasHid || rHid
    let ghost' := cs.hasGhost || rGhost
    let seal'  := cs.sealSym || rSeal
    let childMix := CamSummary64.splitMix64
      (cs.hash40 + UInt64.ofNat k * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95)
    let hash' := CamSummary64.splitMix64 (rHash ^^^ childMix)
    (depth', hid', ghost', seal', hash')

/-- `CamSummary64v2` of a de Bruijn variable `.bvar idx` (saturated successor depth). -/
@[expose] def ofBVar (idx : Nat) (isHid : Bool := false) : CamSummary64v2 where
  tag         := 0
  hasHid      := isHid
  hasGhost    := false
  sealSym     := false
  freeDepth16 := capFreeDepth16 (idx + 1)
  hash40      := CamSummary64.splitMix64
    (UInt64.ofNat idx + (if isHid then 0x5555555555555555 else 0) + 0x9e3779b97f4a7c15) &&& 0xFFFFFFFFFF

/-- One algebra for typed trees and arena nodes, including weight and visibility. -/
@[expose] def ofOp (op : AuroraOp) (children : List (Nat × CamSummary64v2))
    (weight : UInt64) (isHid : Bool) : CamSummary64v2 :=
  let (cDepth, cHid, cGhost, cSeal, cHash) := foldChildrenV2 children
  let mix := CamSummary64.splitMix64
    (UInt64.ofNat op.tag5.toNat * 0x9e3779b97f4a7c15 + op.payloadMix64 +
     weight * 0xbf58476d1ce4e5b9 + (if isHid then 0x94d049bb133111eb else 0))
  { tag := op.tag5
    hasHid := isHid || op.hasHidHead || cHid
    hasGhost := op.hasGhostHead || cGhost
    sealSym := op.hasSealedHead || cSeal
    freeDepth16 := cDepth
    hash40 := CamSummary64.splitMix64 (cHash ^^^ mix) &&& 0xFFFFFFFFFF }

@[expose] def ofKernelNode (op : KernelOp) (children : List (Nat × CamSummary64v2)) :=
  ofOp (.kernel op) children 1 false

private theorem depth_bound (xs : List (Nat × CamSummary64v2)) :
    (foldChildrenV2 xs).1 ≤ 65535 := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    simp only [foldChildrenV2, CamSummary64.natMax, liftFreeDepth]
    split <;> split <;> omega

private theorem hash_bound (w : UInt64) : (w &&& 0xFFFFFFFFFF).toNat < 1099511627776 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end CamSummary64v2

mutual
  /-- Homomorphic `CamSummary64v2` of an `ABT` term. -/
  @[expose] def summaryV2Of : ABT → CamSummary64v2
    | .bvar idx => CamSummary64v2.ofBVar idx false
    | .node op kids => CamSummary64v2.ofKernelNode op (summaryV2Kids kids)

  @[expose] def summaryV2Kids :
      {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64v2)
    | _, .nil => []
    | _, .cons k body rest => (k, summaryV2Of body) :: summaryV2Kids rest
end

/- Every edge in this fold crosses the packed hardware interface. -/
mutual
  @[expose] def packedFoldV2 : ABT → UInt64
    | .bvar i => (CamSummary64v2.ofBVar i false).toWord64
    | .node op kids => (CamSummary64v2.ofKernelNode op (packedKidsV2 kids)).toWord64
  @[expose] def packedKidsV2 : {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64v2)
    | _, .nil => []
    | _, .cons k t rest => (k, CamSummary64v2.ofWord64 (packedFoldV2 t)) :: packedKidsV2 rest
end

open CamSummary64v2 in
theorem summaryV2Of_pack_unpack (t : ABT) :
    ofWord64 (summaryV2Of t).toWord64 = summaryV2Of t := by
  cases t with
  | bvar i =>
    exact camSummary64v2_pack_unpack_roundtrip (ofBVar i false)
      (by change 0 < 32; decide) (capFreeDepth16_le _) (hash_bound _)
  | node op kids =>
    exact camSummary64v2_pack_unpack_roundtrip (ofKernelNode op (summaryV2Kids kids))
      (AuroraOp.tag5_lt_32 (.kernel op)) (depth_bound _) (hash_bound _)

mutual
  theorem summaryV2Of_eq_packed_fold : ∀ t : ABT,
      summaryV2Of t = CamSummary64v2.ofWord64 (packedFoldV2 t)
    | .bvar i => (summaryV2Of_pack_unpack (.bvar i)).symm
    | .node op kids => by
      rw [packedFoldV2, ← summaryV2Kids_eq_packed kids]
      exact (summaryV2Of_pack_unpack (.node op kids)).symm
  theorem summaryV2Kids_eq_packed : ∀ {ks} (kids : ScopedKids ks),
      summaryV2Kids kids = packedKidsV2 kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      rw [summaryV2Kids, packedKidsV2, summaryV2Of_eq_packed_fold body, summaryV2Kids_eq_packed rest]
end

private inductive SummaryRelList :
    List (Nat × CamSummary64) → List (Nat × CamSummary64v2) → Prop where
  | nil : SummaryRelList [] []
  | cons {p : Nat × CamSummary64} {q : Nat × CamSummary64v2}
      {xs : List (Nat × CamSummary64)} {ys : List (Nat × CamSummary64v2)} :
      p.1 = q.1 ∧
      (q.2.freeDepth16 < 65535 → (p.2.looseB = false ∧ q.2.freeDepth16 = 0) ∨
       (p.2.looseB = true ∧ q.2.freeDepth16 = p.2.maxLooseBVar + 1)) →
      SummaryRelList xs ys →
      SummaryRelList (p :: xs) (q :: ys)

private theorem foldChildrenV2_matches_v1
    (xs : List (Nat × CamSummary64)) (ys : List (Nat × CamSummary64v2))
    (hRel : SummaryRelList xs ys) :
    let r1 := CamSummary64.foldChildSummaries xs
    let r2 := CamSummary64v2.foldChildrenV2 ys
    r2.1 < 65535 → (r1.1 = false ∧ r2.1 = 0) ∨ (r1.1 = true ∧ r2.1 = r1.2.1 + 1) := by
  induction hRel with
  | nil =>
    exact fun _ => Or.inl ⟨rfl, rfl⟩
  | @cons p q xs ys hHead hTail ih =>
    rcases p with ⟨k₁, s₁⟩
    rcases q with ⟨k₂, s₂⟩
    dsimp only at hHead
    obtain ⟨hkEq, hDepthRel⟩ := hHead
    subst hkEq
    simp only [CamSummary64.foldChildSummaries, CamSummary64v2.foldChildrenV2]
    rcases hR1 : CamSummary64.foldChildSummaries xs with ⟨rLoose, rMax, rGh, rSl, rH⟩
    rcases hR2 : CamSummary64v2.foldChildrenV2 ys with ⟨rDepth, rHid2, rGh2, rSl2, rH2⟩
    rw [hR1, hR2] at ih
    dsimp only at ih ⊢
    intro hBound
    have hChild := Nat.lt_of_le_of_lt (CamSummary64.le_natMax_left _ _) hBound
    have hRest := Nat.lt_of_le_of_lt (CamSummary64.le_natMax_right _ _) hBound
    have hSmall : s₂.freeDepth16 < 65535 := by
      unfold CamSummary64v2.liftFreeDepth at hChild
      split at hChild <;> omega
    specialize ih hRest
    rcases hDepthRel hSmall with ⟨hS1F, hS2Z⟩ | ⟨hS1T, hS2Succ⟩
    · -- child is closed
      have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (false, 0) := by
        simp [CamSummary64.liftBinderScope, hS1F]
      have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = 0 := by
        simp [CamSummary64v2.liftFreeDepth, hS2Z]
      rw [hLift1, hLift2]
      dsimp only
      rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
      · subst hRF; subst hRD
        exact Or.inl ⟨rfl, rfl⟩
      · subst hRT; subst hRD
        exact Or.inr ⟨rfl, by simp [CamSummary64.natMax]⟩
    · -- child is open with freeDepth16 = maxLooseBVar + 1
      by_cases hkle : k₁ ≤ s₁.maxLooseBVar
      · have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (true, s₁.maxLooseBVar - k₁) := by
          simp [CamSummary64.liftBinderScope, hS1T, hkle]
        have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = (s₁.maxLooseBVar - k₁) + 1 := by
          unfold CamSummary64v2.liftFreeDepth
          rw [ite_eq_right (Nat.not_le_of_lt hSmall), hS2Succ]
          omega
        rw [hLift1, hLift2]
        dsimp only
        rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
        · subst hRF; subst hRD
          refine Or.inr ⟨rfl, ?_⟩
          unfold CamSummary64.natMax
          have h0 : ¬ ((s₁.maxLooseBVar - k₁) + 1 ≤ 0) := by omega
          simp [h0]
        · subst hRT; subst hRD
          refine Or.inr ⟨rfl, ?_⟩
          unfold CamSummary64.natMax
          by_cases hcmp : s₁.maxLooseBVar - k₁ ≤ rMax
          · have hcmp' : (s₁.maxLooseBVar - k₁) + 1 ≤ rMax + 1 := by omega
            simp [hcmp, hcmp']
          · have hcmp' : ¬ ((s₁.maxLooseBVar - k₁) + 1 ≤ rMax + 1) := by omega
            simp [hcmp, hcmp']
      · have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (false, 0) := by
          simp [CamSummary64.liftBinderScope, hS1T, hkle]
        have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = 0 := by
          unfold CamSummary64v2.liftFreeDepth
          rw [ite_eq_right (Nat.not_le_of_lt hSmall), hS2Succ]
          omega
        rw [hLift1, hLift2]
        dsimp only
        rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
        · subst hRF; subst hRD
          exact Or.inl ⟨rfl, rfl⟩
        · subst hRT; subst hRD
          exact Or.inr ⟨rfl, by simp [CamSummary64.natMax]⟩

mutual
  private theorem summaryV2Of_matches_v1 :
      (t : ABT) →
      (summaryV2Of t).freeDepth16 < 65535 →
      ((summaryOf t).looseB = false ∧ (summaryV2Of t).freeDepth16 = 0) ∨
      ((summaryOf t).looseB = true ∧ (summaryV2Of t).freeDepth16 = (summaryOf t).maxLooseBVar + 1)
    | .bvar i => by
      intro h
      change min (i + 1) 65535 < 65535 at h
      have hi : i + 1 < 65535 := by
        apply Nat.lt_of_not_ge
        intro he
        rw [Nat.min_eq_right he] at h
        exact Nat.lt_irrefl _ h
      exact Or.inr ⟨rfl, CamSummary64v2.capFreeDepth16_eq_of_lt hi⟩
    | .node _ kids =>
      foldChildrenV2_matches_v1 (summaryKids kids) (summaryV2Kids kids)
        (summaryV2Kids_matches_v1 kids)

  private theorem summaryV2Kids_matches_v1 :
      {ks : List Nat} → (kids : ScopedKids ks) →
      SummaryRelList (summaryKids kids) (summaryV2Kids kids)
    | _, .nil => .nil
    | _, .cons k body rest =>
      .cons ⟨rfl, summaryV2Of_matches_v1 body⟩ (summaryV2Kids_matches_v1 rest)
end

/-- A zero field always certifies closure. A closed term can retain the overflow
marker if an intermediate subtree saturated before its binders were applied. -/
theorem camSummary64v2_closed_iff_freeDepth_zero (t : ABT) :
    (summaryV2Of t).freeDepth16 = 0 ↔
      (summaryOf t).looseB = false ∧ (summaryV2Of t).freeDepth16 < 65535 := by
  by_cases hs : (summaryV2Of t).freeDepth16 < 65535
  · rw [and_iff_left hs]
    rcases summaryV2Of_matches_v1 t hs with ⟨hF, hZ⟩ | ⟨hT, hS⟩
    · exact ⟨fun _ => hF, fun _ => hZ⟩
    · simp [hT, hS]
  · simp [hs, show (summaryV2Of t).freeDepth16 ≠ 0 by omega]

/-- **Single-Comparison Substitution Bypass (`camSummary64v2_single_cmp_subst_bypass`):**
ONE unsigned comparison `freeDepth16 ≤ cutoff` on the packed 64-bit hardware word (when unsaturated
`< 65535`) simultaneously handles BOTH closed terms (`0 ≤ cutoff` for all `cutoff`, including `0`)
AND open terms (`maxLooseBVar + 1 ≤ cutoff ↔ cutoff > maxLooseBVar`) in 1 hardware instruction! -/
theorem camSummary64v2_single_cmp_subst_bypass (cutoff : Nat) (arg t : ABT)
    (hUnsat : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535)
    (hLe : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff) :
    substAt cutoff arg t = t := by
  have hField := (CamSummary64v2.ofWord64_toWord64_fields (summaryV2Of t)).2.2.2.2.1
  rw [hField] at hUnsat hLe
  have hExact : (summaryV2Of t).freeDepth16 < 65535 := by
    by_cases hlt : (summaryV2Of t).freeDepth16 < 65535
    · exact hlt
    · have hGe : 65535 ≤ (summaryV2Of t).freeDepth16 := Nat.le_of_not_lt hlt
      have hMin : (summaryV2Of t).freeDepth16.min 65535 = 65535 := Nat.min_eq_right hGe
      unfold CamSummary64v2.capFreeDepth16 at hUnsat
      rw [hMin] at hUnsat
      exact absurd hUnsat (Nat.lt_irrefl 65535)
  rw [CamSummary64v2.capFreeDepth16_eq_of_lt hExact] at hLe
  rcases summaryV2Of_matches_v1 t hExact with ⟨hClosed, _⟩ | ⟨_, hSucc⟩
  · exact closed_subst_bypass (substAtEnv cutoff arg) t hClosed
  · rw [hSucc] at hLe
    exact open_cutoff_substAt_bypass cutoff arg t (by omega)

end Aurora.Core.ABT
end
