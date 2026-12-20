module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore.StateRestorationAndSumcheck
public import Aurora.Proof.FoldCore.SealAndHotwire
public import Aurora.Proof.FoldCore.BackendAndBinaryTowers

public section

namespace Aurora.Proof.FoldCore

open Aurora.Core.Syntax Aurora.Proof.MBP

/-! ## Open RAM cospans, folding accumulators and cut receipts -/

/-- Additive RAM cospan boundary delta $\Delta(\mathrm{pre}, \mathrm{post}) = \mathrm{post} - \mathrm{pre}$. -/
@[expose] def cospanDelta {R : Type} (C : CommRingModel R) (preFp postFp : R) : R :=
  C.add postFp (C.neg preFp)

/-- **Two-Cospan Boundary Cancellation (`sparseRam_cospan_cancel`):**
Composing two adjacent RAM regions across shared intermediate state `midFp` cancels `midFp`
identically without global RAM sorting. -/
theorem sparseRam_cospan_cancel {R : Type} (C : CommRingModel R) (initFp midFp finalFp : R) :
    C.add (cospanDelta C initFp midFp) (cospanDelta C midFp finalFp) =
      cospanDelta C initFp finalFp := by
  unfold cospanDelta
  rw [C.add_comm (C.add midFp (C.neg initFp)) (C.add finalFp (C.neg midFp)),
      C.add_assoc finalFp (C.neg midFp) (C.add midFp (C.neg initFp)),
      ← C.add_assoc (C.neg midFp) midFp (C.neg initFp),
      C.add_left_neg, C.zero_add]

/-- Sum cospan boundary deltas along a chain of intermediate RAM handoff snapshots. -/
@[expose] def chainCospanDeltas {R : Type} (C : CommRingModel R) : R → List R → R
  | _, [] => C.zero
  | cur, next :: rest => C.add (cospanDelta C cur next) (chainCospanDeltas C next rest)

@[expose] def lastState {R : Type} : R → List R → R
  | cur, [] => cur
  | _, next :: rest => lastState next rest

/-- **Multi-Segment Open RAM Cospan Telescope (`sparseRam_chain_telescope`):**
Across any number of open dynamic jump/syscall cospan boundaries, intermediate RAM fingerprints
cancel to `cospanDelta C initFp (lastState initFp chain)`. -/
theorem sparseRam_chain_telescope {R : Type} (C : CommRingModel R) :
    (chain : List R) → (initFp : R) →
    chainCospanDeltas C initFp chain = cospanDelta C initFp (lastState initFp chain)
  | [], initFp => by
    simp [chainCospanDeltas, lastState, cospanDelta, C.add_right_neg]
  | next :: rest, initFp => by
    simp only [chainCospanDeltas, lastState, sparseRam_chain_telescope C rest next,
      sparseRam_cospan_cancel C initFp next (lastState next rest)]

/-- Sorted per-address `(preVal, postVal)` boundary entry of a coarse macro-shard step. -/
structure RamSlotVal where
  addr    : Nat
  preVal  : Nat
  postVal : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Strict ascending address-order check on sparse RAM boundary slots. -/
@[expose] def StrictlySortedRamSlots : List RamSlotVal → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.addr < b.addr) && StrictlySortedRamSlots (b :: rest)

@[expose] def ramNetDelta : List RamSlotVal → Int
  | [] => 0
  | s :: rest => ((s.postVal : Int) - (s.preVal : Int)) + ramNetDelta rest

/-- Multiplicative grand-product over pre-state `(addr, preVal)` slot fingerprints. -/
@[expose] def ramPreProd {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    List RamSlotVal → R
  | [] => C.one
  | s :: rest => C.mul (fp s.addr s.preVal) (ramPreProd C fp rest)

/-- Multiplicative grand-product over post-state `(addr, postVal)` slot fingerprints. -/
@[expose] def ramPostProd {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    List RamSlotVal → R
  | [] => C.one
  | s :: rest => C.mul (fp s.addr s.postVal) (ramPostProd C fp rest)

@[expose] def mergeConsSlot (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal)) :
    List RamSlotVal → Option (List RamSlotVal)
  | [] => some (x :: xs)
  | y :: ys =>
      if x.addr < y.addr then
        (mergeXs (y :: ys)).map (x :: ·)
      else if y.addr < x.addr then
        (mergeConsSlot x xs mergeXs ys).map (y :: ·)
      else if x.postVal = y.preVal then
        (mergeXs ys).map ({ addr := x.addr, preVal := x.preVal, postVal := y.postVal } :: ·)
      else
        none

/-- Linear $O(|L_1| + |L_2|)$ structural sorted merge-scan cancelling intermediate `s₁.postVal = s₂.preVal`
states across adjacent macro-shards (`0` `WellFounded.fix`, failing closed on stale reads). -/
@[expose] def mergeSparseRamSlots : List RamSlotVal → List RamSlotVal → Option (List RamSlotVal)
  | [], ys => some ys
  | x :: xs, ys => mergeConsSlot x xs (mergeSparseRamSlots xs) ys

private theorem mergeConsSlot_deltaSum_additive (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihX : ∀ s₂ res, mergeXs s₂ = some res → ramNetDelta res = ramNetDelta xs + ramNetDelta s₂) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ramNetDelta res = ramNetDelta (x :: xs) + ramNetDelta ys
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      dsimp only [ramNetDelta]
      rw [Int.add_zero]
  | y :: ys', res, hStep => by
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            have hSub := ihX (y :: ys') tl hRec
            dsimp only [ramNetDelta] at hSub ⊢
            rw [hSub, Int.add_assoc]
      else
        simp only [hxy, ↓reduceIte] at hStep
        if hyx : y.addr < x.addr then
          simp only [hyx, ↓reduceIte] at hStep
          cases hRec : mergeConsSlot x xs mergeXs ys' with
          | none => rw [hRec] at hStep; cases hStep
          | some tl =>
              rw [hRec] at hStep
              injection hStep with hEq
              subst hEq
              have hSub := mergeConsSlot_deltaSum_additive x xs mergeXs ihX ys' tl hRec
              dsimp only [ramNetDelta] at hSub ⊢
              rw [hSub]
              let dx : Int := (x.postVal : Int) - (x.preVal : Int)
              let dy : Int := (y.postVal : Int) - (y.preVal : Int)
              change dy + ((dx + ramNetDelta xs) + ramNetDelta ys') =
                (dx + ramNetDelta xs) + (dy + ramNetDelta ys')
              rw [← Int.add_assoc dy (dx + ramNetDelta xs) _,
                  Int.add_comm dy (dx + ramNetDelta xs),
                  Int.add_assoc (dx + ramNetDelta xs) dy _]
        else
          simp only [hyx, ↓reduceIte] at hStep
          if hMatch : x.postVal = y.preVal then
            simp only [hMatch, ↓reduceIte] at hStep
            cases hRec : mergeXs ys' with
            | none => rw [hRec] at hStep; cases hStep
            | some tl =>
                rw [hRec] at hStep
                injection hStep with hEq
                subst hEq
                have hSub := ihX ys' tl hRec
                dsimp only [ramNetDelta]
                rw [hSub, hMatch]
                let a : Int := (x.preVal : Int)
                let b : Int := (y.preVal : Int)
                let c : Int := (y.postVal : Int)
                have hTele : c - a = (b - a) + (c - b) := by
                  rw [Int.sub_eq_add_neg (a := c) (b := a),
                      Int.sub_eq_add_neg (a := b) (b := a),
                      Int.sub_eq_add_neg (a := c) (b := b),
                      Int.add_comm b (-a), Int.add_assoc (-a) b (c + -b),
                      ← Int.add_assoc b c (-b), Int.add_comm b c, Int.add_assoc c b (-b),
                      Int.add_right_neg b, Int.add_zero c, Int.add_comm (-a) c]
                change (c - a) + (ramNetDelta xs + ramNetDelta ys') =
                  ((b - a) + ramNetDelta xs) + ((c - b) + ramNetDelta ys')
                rw [hTele, Int.add_assoc (b - a) (c - b) _,
                    ← Int.add_assoc (c - b) (ramNetDelta xs) _,
                    Int.add_comm (c - b) (ramNetDelta xs),
                    Int.add_assoc (ramNetDelta xs) (c - b) _,
                    ← Int.add_assoc (b - a) (ramNetDelta xs) _]
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Telescoping Macro-Shard RAM Conservation (`mergeSparseRamSlots_deltaSum_additive`).** -/
theorem mergeSparseRamSlots_deltaSum_additive :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    ramNetDelta merged = ramNetDelta s₁ + ramNetDelta s₂
  | [], ys, merged, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      dsimp only [ramNetDelta]
      rw [Int.zero_add]
  | x :: xs, s₂, merged, h =>
      mergeConsSlot_deltaSum_additive x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_deltaSum_additive xs) s₂ merged h

private theorem strictlySorted_cons_iff (a : RamSlotVal) :
    (xs : List RamSlotVal) →
    (StrictlySortedRamSlots (a :: xs) = true ↔
      (∀ s ∈ xs, a.addr < s.addr) ∧ StrictlySortedRamSlots xs = true)
  | [] => by simp [StrictlySortedRamSlots]
  | b :: rest => by
      change (decide (a.addr < b.addr) && StrictlySortedRamSlots (b :: rest)) = true ↔ _
      rw [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hab, hTail⟩
        have hRest := (strictlySorted_cons_iff b rest).mp hTail
        refine ⟨?_, hTail⟩
        intro s hs
        cases hs with
        | head => exact hab
        | tail _ hIn => exact Nat.lt_trans hab (hRest.1 s hIn)
      · intro ⟨hAll, hTail⟩
        exact ⟨hAll b (.head _), hTail⟩

private theorem mergeConsSlot_addr_mem (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihMem : ∀ s₂ res, mergeXs s₂ = some res →
      ∀ s ∈ res, (∃ a ∈ xs, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr)) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ∀ s ∈ res, (∃ a ∈ x :: xs, s.addr = a.addr) ∨ (∃ b ∈ ys, s.addr = b.addr)
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      intro s hs
      exact Or.inl ⟨s, hs, rfl⟩
  | y :: ys', res, hStep => by
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            intro s hs
            cases hs with
            | head => exact Or.inl ⟨x, .head _, rfl⟩
            | tail _ hIn =>
                cases ihMem (y :: ys') tl hRec s hIn with
                | inl hA => rcases hA with ⟨a, ha, hEqA⟩; exact Or.inl ⟨a, .tail _ ha, hEqA⟩
                | inr hB => exact Or.inr hB
      else
        simp only [hxy, ↓reduceIte] at hStep
        if hyx : y.addr < x.addr then
          simp only [hyx, ↓reduceIte] at hStep
          cases hRec : mergeConsSlot x xs mergeXs ys' with
          | none => rw [hRec] at hStep; cases hStep
          | some tl =>
              rw [hRec] at hStep
              injection hStep with hEq
              subst hEq
              intro s hs
              cases hs with
              | head => exact Or.inr ⟨y, .head _, rfl⟩
              | tail _ hIn =>
                  cases mergeConsSlot_addr_mem x xs mergeXs ihMem ys' tl hRec s hIn with
                  | inl hA => exact Or.inl hA
                  | inr hB => rcases hB with ⟨b, hb, hEqB⟩; exact Or.inr ⟨b, .tail _ hb, hEqB⟩
        else
          simp only [hyx, ↓reduceIte] at hStep
          if hMatch : x.postVal = y.preVal then
            simp only [hMatch, ↓reduceIte] at hStep
            cases hRec : mergeXs ys' with
            | none => rw [hRec] at hStep; cases hStep
            | some tl =>
                rw [hRec] at hStep
                injection hStep with hEq
                subst hEq
                intro s hs
                cases hs with
                | head => exact Or.inl ⟨x, .head _, rfl⟩
                | tail _ hIn =>
                    cases ihMem ys' tl hRec s hIn with
                    | inl hA => rcases hA with ⟨a, ha, hEqA⟩; exact Or.inl ⟨a, .tail _ ha, hEqA⟩
                    | inr hB => rcases hB with ⟨b, hb, hEqB⟩; exact Or.inr ⟨b, .tail _ hb, hEqB⟩
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

private theorem mergeSparseRamSlots_addr_mem :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    ∀ s ∈ merged, (∃ a ∈ s₁, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr)
  | [], ys, merged, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      intro s hs
      exact Or.inr ⟨s, hs, rfl⟩
  | x :: xs, s₂, merged, h =>
      mergeConsSlot_addr_mem x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_addr_mem xs) s₂ merged h

private theorem mergeConsSlot_strictSort (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihMem : ∀ s₂ res, mergeXs s₂ = some res →
      ∀ s ∈ res, (∃ a ∈ xs, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr))
    (ihSort : ∀ s₂ res, StrictlySortedRamSlots xs = true → StrictlySortedRamSlots s₂ = true →
      mergeXs s₂ = some res → StrictlySortedRamSlots res = true) :
    (ys res : List RamSlotVal) →
    StrictlySortedRamSlots (x :: xs) = true →
    StrictlySortedRamSlots ys = true →
    mergeConsSlot x xs mergeXs ys = some res →
    StrictlySortedRamSlots res = true
  | [], res, hSx, _, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      exact hSx
  | y :: ys', res, hSx, hSy, hStep => by
      have ⟨hGtXs, hSortXs⟩ := (strictlySorted_cons_iff x xs).mp hSx
      have ⟨hGtYs, hSortYs⟩ := (strictlySorted_cons_iff y ys').mp hSy
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            rw [strictlySorted_cons_iff]
            refine ⟨?_, ihSort (y :: ys') tl hSortXs hSy hRec⟩
            intro s hs
            cases ihMem (y :: ys') tl hRec s hs with
            | inl hA =>
                rcases hA with ⟨a, ha, hEqA⟩
                rw [hEqA]; exact hGtXs a ha
            | inr hB =>
                rcases hB with ⟨b, hb, hEqB⟩
                rw [hEqB]
                cases hb with
                | head => exact hxy
                | tail _ hIn => exact Nat.lt_trans hxy (hGtYs b hIn)
      else
        simp only [hxy, ↓reduceIte] at hStep
        if hyx : y.addr < x.addr then
          simp only [hyx, ↓reduceIte] at hStep
          cases hRec : mergeConsSlot x xs mergeXs ys' with
          | none => rw [hRec] at hStep; cases hStep
          | some tl =>
              rw [hRec] at hStep
              injection hStep with hEq
              subst hEq
              rw [strictlySorted_cons_iff]
              refine ⟨?_, mergeConsSlot_strictSort x xs mergeXs ihMem ihSort ys' tl hSx hSortYs hRec⟩
              intro s hs
              cases mergeConsSlot_addr_mem x xs mergeXs ihMem ys' tl hRec s hs with
              | inl hA =>
                  rcases hA with ⟨a, ha, hEqA⟩
                  rw [hEqA]
                  cases ha with
                  | head => exact hyx
                  | tail _ hIn => exact Nat.lt_trans hyx (hGtXs a hIn)
              | inr hB =>
                  rcases hB with ⟨b, hb, hEqB⟩
                  rw [hEqB]; exact hGtYs b hb
        else
          simp only [hyx, ↓reduceIte] at hStep
          if hMatch : x.postVal = y.preVal then
            simp only [hMatch, ↓reduceIte] at hStep
            cases hRec : mergeXs ys' with
            | none => rw [hRec] at hStep; cases hStep
            | some tl =>
                rw [hRec] at hStep
                injection hStep with hEq
                subst hEq
                have hAddrEq : x.addr = y.addr := by omega
                rw [strictlySorted_cons_iff]
                refine ⟨?_, ihSort ys' tl hSortXs hSortYs hRec⟩
                intro s hs
                cases ihMem ys' tl hRec s hs with
                | inl hA =>
                    rcases hA with ⟨a, ha, hEqA⟩
                    rw [hEqA]; exact hGtXs a ha
                | inr hB =>
                    rcases hB with ⟨b, hb, hEqB⟩
                    rw [hEqB, hAddrEq]; exact hGtYs b hb
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Strict Address-Order Preservation (`mergeSparseRamSlots_preserves_strictSort`):**
Merging two strictly sorted sparse RAM boundaries yields a strictly sorted merged boundary. -/
theorem mergeSparseRamSlots_preserves_strictSort :
    (s₁ s₂ merged : List RamSlotVal) →
    StrictlySortedRamSlots s₁ = true →
    StrictlySortedRamSlots s₂ = true →
    mergeSparseRamSlots s₁ s₂ = some merged →
    StrictlySortedRamSlots merged = true
  | [], ys, merged, _, hSy, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      exact hSy
  | x :: xs, s₂, merged, hSx, hSy, h =>
      mergeConsSlot_strictSort x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_addr_mem xs)
        (mergeSparseRamSlots_preserves_strictSort xs) s₂ merged hSx hSy h

private theorem mergeConsSlot_poly_cancel {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R)
    (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihPoly : ∀ s₂ res, mergeXs s₂ = some res →
      ∃ mid : R,
        C.mul (ramPreProd C fp xs) (ramPreProd C fp s₂) = C.mul (ramPreProd C fp res) mid ∧
        C.mul (ramPostProd C fp xs) (ramPostProd C fp s₂) = C.mul (ramPostProd C fp res) mid) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ∃ mid : R,
      C.mul (ramPreProd C fp (x :: xs)) (ramPreProd C fp ys) = C.mul (ramPreProd C fp res) mid ∧
      C.mul (ramPostProd C fp (x :: xs)) (ramPostProd C fp ys) = C.mul (ramPostProd C fp res) mid
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      refine ⟨C.one, ?_, ?_⟩
      · simp [ramPreProd, C.mul_one]
      · simp [ramPostProd, C.mul_one]
  | y :: ys', res, hStep => by
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            obtain ⟨mid, hPre, hPost⟩ := ihPoly (y :: ys') tl hRec
            refine ⟨mid, ?_, ?_⟩
            · change C.mul (C.mul (fp x.addr x.preVal) (ramPreProd C fp xs))
                (ramPreProd C fp (y :: ys')) =
                C.mul (C.mul (fp x.addr x.preVal) (ramPreProd C fp tl)) mid
              rw [C.mul_assoc, hPre, C.mul_assoc]
            · change C.mul (C.mul (fp x.addr x.postVal) (ramPostProd C fp xs))
                (ramPostProd C fp (y :: ys')) =
                C.mul (C.mul (fp x.addr x.postVal) (ramPostProd C fp tl)) mid
              rw [C.mul_assoc, hPost, C.mul_assoc]
      else
        simp only [hxy, ↓reduceIte] at hStep
        if hyx : y.addr < x.addr then
          simp only [hyx, ↓reduceIte] at hStep
          cases hRec : mergeConsSlot x xs mergeXs ys' with
          | none => rw [hRec] at hStep; cases hStep
          | some tl =>
              rw [hRec] at hStep
              injection hStep with hEq
              subst hEq
              obtain ⟨mid, hPre, hPost⟩ :=
                mergeConsSlot_poly_cancel C fp x xs mergeXs ihPoly ys' tl hRec
              refine ⟨mid, ?_, ?_⟩
              · change C.mul (ramPreProd C fp (x :: xs))
                  (C.mul (fp y.addr y.preVal) (ramPreProd C fp ys')) =
                  C.mul (C.mul (fp y.addr y.preVal) (ramPreProd C fp tl)) mid
                rw [← C.mul_assoc (ramPreProd C fp (x :: xs)) (fp y.addr y.preVal) _,
                    C.mul_comm (ramPreProd C fp (x :: xs)) (fp y.addr y.preVal),
                    C.mul_assoc (fp y.addr y.preVal) _ (ramPreProd C fp ys'), hPre, C.mul_assoc]
              · change C.mul (ramPostProd C fp (x :: xs))
                  (C.mul (fp y.addr y.postVal) (ramPostProd C fp ys')) =
                  C.mul (C.mul (fp y.addr y.postVal) (ramPostProd C fp tl)) mid
                rw [← C.mul_assoc (ramPostProd C fp (x :: xs)) (fp y.addr y.postVal) _,
                    C.mul_comm (ramPostProd C fp (x :: xs)) (fp y.addr y.postVal),
                    C.mul_assoc (fp y.addr y.postVal) _ (ramPostProd C fp ys'), hPost, C.mul_assoc]
        else
          simp only [hyx, ↓reduceIte] at hStep
          if hMatch : x.postVal = y.preVal then
            simp only [hMatch, ↓reduceIte] at hStep
            cases hRec : mergeXs ys' with
            | none => rw [hRec] at hStep; cases hStep
            | some tl =>
                rw [hRec] at hStep
                injection hStep with hEq
                subst hEq
                have hAddrEq : x.addr = y.addr := by omega
                obtain ⟨mid, hPre, hPost⟩ := ihPoly ys' tl hRec
                refine ⟨C.mul (fp x.addr x.postVal) mid, ?_, ?_⟩
                · dsimp only [ramPreProd]
                  rw [C.mul_four_interchange, hPre, hAddrEq, hMatch,
                      C.mul_four_interchange (fp y.addr x.preVal) (ramPreProd C fp tl)
                        (fp y.addr y.preVal) mid]
                · dsimp only [ramPostProd]
                  rw [C.mul_four_interchange, hPost, hAddrEq,
                      C.mul_comm (fp y.addr x.postVal) (fp y.addr y.postVal),
                      C.mul_four_interchange (fp y.addr y.postVal) (ramPostProd C fp tl)
                        (fp y.addr x.postVal) mid]
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Polynomial Grand-Product Boundary Cancellation (`mergeSparseRamSlots_poly_cancel`):**
Over **any** `CommRingModel R` and slot fingerprint `fp : Nat → Nat → R`, merging two sparse RAM
boundaries cancels every matched intermediate `(addr, mid)` factor `midProd` simultaneously from
`(∏ pre_L) · (∏ pre_R)` and `(∏ post_L) · (∏ post_R)`, establishing the division-free cross-product
identity `(∏ post_L · ∏ post_R) · (∏ pre_merged) = (∏ pre_L · ∏ pre_R) · (∏ post_merged)`. -/
theorem mergeSparseRamSlots_poly_cancel {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    (∃ mid : R,
      C.mul (ramPreProd C fp s₁) (ramPreProd C fp s₂) = C.mul (ramPreProd C fp merged) mid ∧
      C.mul (ramPostProd C fp s₁) (ramPostProd C fp s₂) = C.mul (ramPostProd C fp merged) mid) ∧
    C.mul (C.mul (ramPostProd C fp s₁) (ramPostProd C fp s₂)) (ramPreProd C fp merged) =
      C.mul (C.mul (ramPreProd C fp s₁) (ramPreProd C fp s₂)) (ramPostProd C fp merged) := by
  intro s₁ s₂ merged hMerge
  have hAux : ∀ a b m, mergeSparseRamSlots a b = some m →
      ∃ mid : R,
        C.mul (ramPreProd C fp a) (ramPreProd C fp b) = C.mul (ramPreProd C fp m) mid ∧
        C.mul (ramPostProd C fp a) (ramPostProd C fp b) = C.mul (ramPostProd C fp m) mid := by
    intro a
    induction a with
    | nil =>
        intro b m hm
        dsimp only [mergeSparseRamSlots] at hm
        injection hm with hEq
        subst hEq
        exact ⟨C.one, by simp [ramPreProd, C.one_mul, C.mul_one],
                       by simp [ramPostProd, C.one_mul, C.mul_one]⟩
    | cons x xs ih =>
        intro b m hm
        exact mergeConsSlot_poly_cancel C fp x xs (mergeSparseRamSlots xs) ih b m hm
  have hEx := hAux s₁ s₂ merged hMerge
  refine ⟨hEx, ?_⟩
  rcases hEx with ⟨mid, hPre, hPost⟩
  rw [hPre, hPost, C.mul_assoc, C.mul_comm mid (ramPreProd C fp merged), ← C.mul_assoc,
      C.mul_comm (ramPostProd C fp merged) (ramPreProd C fp merged),
      C.mul_assoc (ramPreProd C fp merged) (ramPostProd C fp merged) mid,
      C.mul_comm (ramPostProd C fp merged) mid, ← C.mul_assoc]

/-- Ground-zero open folding accumulator carrying `[CWYZ26]` staggered phases, deferred `SealC` /
Frigo–Shelat Hilbert-90 linear bank word claims + optional 1-square claim `(r, r^2)`, strictly
sorted sparse RAM boundary, RBR numerator, live Fiat-Shamir digest, and Veiled query budget. -/
structure FoldAcc (R : Type) where
  cwyzPhases         : List (R × R)
  phaseCount         : Nat
  deferredWordClaims : List (Nat × R)
  hilbertSquareClaim : Option (R × R)
  ramBoundary        : List RamSlotVal
  rbrNum             : Nat
  transcriptDigest   : List UInt64
  veiledQueriesUsed  : Nat
  padBits            : Nat
  deriving DecidableEq, Repr

/-- Per-step incremental folding payload fed into `foldAccStep`. -/
structure FoldStepPayload (R : Type) where
  cwyzChallenge   : R × R
  ramDelta        : List RamSlotVal
  rbrStepNum      : Nat
  stepDigestWords : List UInt64
  blindedClaims   : List (Nat × R)
  hilbertSquare   : Option (R × R)
  daStage0Root    : List UInt64
  newQueries      : Nat
  deriving DecidableEq, Repr

/-- Fold two optional Hilbert-90 1-square claims `(rAcc, rAcc^2)` and `(rStep, rStep^2)` at
batching challenge `δ` into `(rAcc + δ·rStep, sqAcc + δ^2·sqStep)` without overwriting prior steps. -/
@[expose] def combineHilbertSquare {R : Type} (C : CommRingModel R) (δ : R) :
    Option (R × R) → Option (R × R) → Option (R × R)
  | none, stepSq => stepSq
  | some accSq, none => some accSq
  | some (rAcc, sqAcc), some (rStep, sqStep) =>
      some (C.add rAcc (C.mul δ rStep),
            C.add sqAcc (C.mul (C.mul δ δ) sqStep))

theorem combineHilbertSquare_none {R : Type} (C : CommRingModel R) (δ : R)
    (claim : Option (R × R)) : combineHilbertSquare C δ claim none = claim := by
  cases claim <;> rfl

/-- All holders merge sorted RAM and accumulate the Hilbert square. Blinded and DA steps reserve five queries, and DA also binds a six-word root. -/
@[expose] def foldAccStep {R : Type} (C : CommRingModel R) (holder : CommitHolder)
    (acc : FoldAcc R) (step : FoldStepPayload R) : Option (FoldAcc R) :=
  if StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta then
    match mergeSparseRamSlots acc.ramBoundary step.ramDelta with
    | none => none
    | some mergedRam =>
        let foldedHilbert :=
          combineHilbertSquare C step.cwyzChallenge.1 acc.hilbertSquareClaim step.hilbertSquare
        match holder with
        | .localProver =>
            some
              { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                phaseCount         := acc.phaseCount + 1
                deferredWordClaims := acc.deferredWordClaims
                hilbertSquareClaim := foldedHilbert
                ramBoundary        := mergedRam
                rbrNum             := acc.rbrNum + step.rbrStepNum
                transcriptDigest   := acc.transcriptDigest ++ step.stepDigestWords
                veiledQueriesUsed  := acc.veiledQueriesUsed
                padBits            := acc.padBits }
        | .blindedTwoParty =>
            let nextQ := acc.veiledQueriesUsed + step.newQueries
            if 5 + nextQ ≤ 2 ^ acc.padBits then
              some
                { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                  phaseCount         := acc.phaseCount + 1
                  deferredWordClaims := acc.deferredWordClaims ++ step.blindedClaims
                  hilbertSquareClaim := foldedHilbert
                  ramBoundary        := mergedRam
                  rbrNum             := acc.rbrNum + step.rbrStepNum
                  transcriptDigest   := acc.transcriptDigest ++ step.stepDigestWords
                  veiledQueriesUsed  := nextQ
                  padBits            := acc.padBits }
            else
              none
        | .offlineDA =>
            let nextQ := acc.veiledQueriesUsed + step.newQueries
            if nextQ + 5 ≤ 2 ^ acc.padBits ∧ step.daStage0Root.length == 6 then
              some
                { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                  phaseCount         := acc.phaseCount + 1
                  deferredWordClaims := acc.deferredWordClaims ++ step.blindedClaims
                  hilbertSquareClaim := foldedHilbert
                  ramBoundary        := mergedRam
                  rbrNum             := acc.rbrNum + step.rbrStepNum
                  transcriptDigest   := acc.transcriptDigest ++ (0xda00 :: step.daStage0Root) ++
                                          step.stepDigestWords
                  veiledQueriesUsed  := nextQ
                  padBits            := acc.padBits }
            else
              none
  else
    none

/-- A nonempty incoming claim changes the accumulator in all three modes.
The transparent step neither allocates a mask nor consumes query budget. -/
theorem foldAccStep_hilbert_witness :
    let a : FoldAcc Bool := ⟨[],0,[],some (false,false),[],0,[],0,4⟩
    let s : FoldStepPayload Bool :=
      ⟨(true,false),[],1,[1],[],some (true,true),[0,1,2,3,4,5],0⟩
    let read := fun holder => (foldAccStep gf2RingModel holder a s).bind FoldAcc.hilbertSquareClaim
    read .localProver = some (true,true) ∧ read .blindedTwoParty = some (true,true) ∧
      read .offlineDA = some (true,true) ∧
      (foldAccStep gf2RingModel .localProver a { s with hilbertSquare := none }).bind
        FoldAcc.hilbertSquareClaim = some (false,false) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- All custody modes preserve the exact combined claim. The square law alone
would also hold for an implementation that discarded the incoming claim. -/
theorem foldAccStep_hilbert_exact {R : Type} (C : CommRingModel R)
    (holder : CommitHolder) (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C holder acc step = some acc') :
    acc'.hilbertSquareClaim =
      combineHilbertSquare C step.cwyzChallenge.1 acc.hilbertSquareClaim step.hilbertSquare := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          cases holder with
          | localProver =>
              injection hStep with hEq
              subst hEq
              rfl
          | blindedTwoParty =>
              dsimp only at hStep
              if hG : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
                simp only [hG, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                rfl
              else
                simp only [hG, ↓reduceIte] at hStep
                cases hStep
          | offlineDA =>
              dsimp only at hStep
              if hG : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
                  step.daStage0Root.length == 6 then
                simp only [hG, and_self, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                rfl
              else
                simp only [hG, ↓reduceIte] at hStep
                cases hStep

/-- **Hilbert-90 1-Square Claim Preservation under Folding (`foldAccStep_hilbert90_square_preserved`):**
In any characteristic-2 `CommRingModel R`, if both `acc.hilbertSquareClaim` and `step.hilbertSquare`
satisfy `sq = r^2`, then every accepted `foldAccStep` preserves `sq' = r'^2` without overwriting
prior steps' square claims. -/
theorem foldAccStep_hilbert90_square_preserved {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ z : R, C.add z z = C.zero)
    (holder : CommitHolder) (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hAccSq : ∀ r sq, acc.hilbertSquareClaim = some (r, sq) → sq = C.mul r r)
    (hStepSq : ∀ r sq, step.hilbertSquare = some (r, sq) → sq = C.mul r r)
    (hStep : foldAccStep C holder acc step = some acc') :
    ∀ r' sq', acc'.hilbertSquareClaim = some (r', sq') → sq' = C.mul r' r' := by
  have hCombSq : ∀ r' sq',
      combineHilbertSquare C step.cwyzChallenge.1 acc.hilbertSquareClaim step.hilbertSquare =
        some (r', sq') → sq' = C.mul r' r' := by
    intro r' sq' hEq
    cases hA : acc.hilbertSquareClaim with
    | none =>
        rw [hA] at hEq
        exact hStepSq r' sq' hEq
    | some pA =>
        rcases pA with ⟨rAcc, sqAcc⟩
        cases hS : step.hilbertSquare with
        | none =>
            rw [hA, hS] at hEq
            injection hEq with hPair
            injection hPair with hr hsq
            subst hr; subst hsq
            exact hAccSq rAcc sqAcc hA
        | some pS =>
            rcases pS with ⟨rStep, sqStep⟩
            rw [hA, hS] at hEq
            unfold combineHilbertSquare at hEq
            injection hEq with hPair
            injection hPair with hr hsq
            subst hr; subst hsq
            have ha := hAccSq rAcc sqAcc hA
            have hs := hStepSq rStep sqStep hS
            rw [ha, hs, char2_frobenius_add C hChar2 rAcc (C.mul step.cwyzChallenge.1 rStep),
                C.mul_four_interchange step.cwyzChallenge.1 rStep step.cwyzChallenge.1 rStep]
  rw [foldAccStep_hilbert_exact C holder acc acc' step hStep]
  exact hCombSq

/-- **Strict Ascending RAM Sort Preservation (`foldAccStep_preserves_strictSort`):**
Every accepted `foldAccStep` unconditionally guarantees `StrictlySortedRamSlots acc'.ramBoundary = true`. -/
theorem foldAccStep_preserves_strictSort {R : Type} (C : CommRingModel R)
    (holder : CommitHolder) (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C holder acc step = some acc') :
    StrictlySortedRamSlots acc'.ramBoundary = true := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      rw [Bool.and_eq_true] at hSort
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          have hSorted := mergeSparseRamSlots_preserves_strictSort _ _ _ hSort.1 hSort.2 hRam
          cases holder with
          | localProver =>
              injection hStep with hEq; subst hEq; exact hSorted
          | blindedTwoParty =>
              dsimp only at hStep
              if hG : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
                simp only [hG, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hSorted
              else
                simp only [hG, ↓reduceIte] at hStep; cases hStep
          | offlineDA =>
              dsimp only at hStep
              if hG : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
                  step.daStage0Root.length == 6 then
                simp only [hG, and_self, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hSorted
              else
                simp only [hG, ↓reduceIte] at hStep; cases hStep

/-- `foldAccStep` unconditionally rejects unsorted RAM boundaries or deltas. -/
theorem foldAccStep_rejects_unsorted_ram {R : Type} (C : CommRingModel R)
    (holder : CommitHolder) (acc : FoldAcc R) (step : FoldStepPayload R)
    (hUnsorted : (StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta) = false) :
    foldAccStep C holder acc step = none := by
  unfold foldAccStep
  rw [hUnsorted]
  rfl

/-- Transparent `.localProver` folding incurs `0` added mask claims and preserves RAM conservation. -/
theorem foldAccStep_localProver_zero_mask_overhead {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .localProver acc step = some acc') :
    acc'.deferredWordClaims = acc.deferredWordClaims ∧
    acc'.phaseCount = acc.phaseCount + 1 ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          injection hStep with hEq
          subst hEq
          exact ⟨rfl, rfl, mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩

/-- `.blindedTwoParty` folding appends `SealC`/Hilbert-90 claims and enforces `5 + q ≤ 2^padBits`. -/
theorem foldAccStep_blindedTwoParty_sound {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .blindedTwoParty acc step = some acc') :
    5 + acc'.veiledQueriesUsed ≤ 2 ^ acc.padBits ∧
    acc'.deferredWordClaims = acc.deferredWordClaims ++ step.blindedClaims ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          dsimp only at hStep
          if hGuard : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
            simp only [hGuard, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            exact ⟨hGuard, rfl, mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩
          else
            simp only [hGuard, ↓reduceIte] at hStep
            cases hStep

/-- `.offlineDA` folding enforces the `VeiledStage1Overlay` query budget, exact 6-word (`384`-bit)
Stage-0 root, and RAM conservation. -/
theorem foldAccStep_offlineDA_sound {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .offlineDA acc step = some acc') :
    acc'.veiledQueriesUsed + 5 ≤ 2 ^ acc.padBits ∧
    step.daStage0Root.length = 6 ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          dsimp only at hStep
          if hGuard : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
              step.daStage0Root.length == 6 then
            simp only [hGuard, and_self, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            exact ⟨hGuard.1, beq_iff_eq.mp hGuard.2,
                   mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩
          else
            simp only [hGuard, ↓reduceIte] at hStep
            cases hStep

/-- `.offlineDA` unconditionally refuses (`none`) when `step.daStage0Root.length ≠ 6`. -/
theorem foldAccStep_offlineDA_refuses_bad_root_length {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hBadLen : step.daStage0Root.length ≠ 6) :
    foldAccStep C .offlineDA acc step = none := by
  unfold foldAccStep
  split
  · cases mergeSparseRamSlots acc.ramBoundary step.ramDelta <;>
      simp [beq_iff_eq, hBadLen]
  · rfl

/-- `.offlineDA` unconditionally refuses (`none`) when the `VeiledStage1Overlay` query budget is exhausted. -/
theorem foldAccStep_offlineDA_refuses_budget_exhaustion {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hExhaust : 2 ^ acc.padBits < acc.veiledQueriesUsed + step.newQueries + 5) :
    foldAccStep C .offlineDA acc step = none := by
  unfold foldAccStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rfl
      | some mergedRam =>
          dsimp only
          have hNot : ¬ (acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
              step.daStage0Root.length == 6) := fun h => Nat.not_le_of_gt hExhaust h.1
          simp only [hNot, ↓reduceIte]

/-- `.blindedTwoParty` unconditionally refuses (`none`) when `5 + q > 2 ^ acc.padBits`. -/
theorem foldAccStep_blindedTwoParty_refuses_budget_exhaustion {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hExhaust : 2 ^ acc.padBits < 5 + (acc.veiledQueriesUsed + step.newQueries)) :
    foldAccStep C .blindedTwoParty acc step = none := by
  unfold foldAccStep
  split
  · cases mergeSparseRamSlots acc.ramBoundary step.ramDelta <;>
      simp [Nat.not_le_of_gt hExhaust]
  · rfl

@[expose] def sumPortDeltas : List Int → Int
  | [] => 0
  | d :: ds => d + sumPortDeltas ds

private theorem sumPortDeltas_append :
    (xs ys : List Int) → sumPortDeltas (xs ++ ys) = sumPortDeltas xs + sumPortDeltas ys
  | [], ys => (Int.zero_add (sumPortDeltas ys)).symm
  | x :: xs, ys => by
      dsimp only [List.cons_append, sumPortDeltas]
      rw [sumPortDeltas_append xs ys, Int.add_assoc]

/-- Enforce `<P | B | Q>` custody compatibility across two composed half-turn holders:
refuses mixing `.localProver` directly with `.blindedTwoParty` (preventing silent blinding
downgrades), while permitting homogeneous compositions and asynchronous `.offlineDA` fills. -/
@[expose] def combinedHolder (h₁ h₂ : CommitHolder) : Option CommitHolder :=
  match h₁, h₂ with
  | .localProver,     .localProver     => some .localProver
  | .blindedTwoParty, .blindedTwoParty => some .blindedTwoParty
  | .offlineDA,       .offlineDA       => some .offlineDA
  | .offlineDA,       .blindedTwoParty => some .blindedTwoParty
  | .blindedTwoParty, .offlineDA       => some .blindedTwoParty
  | .localProver,     .offlineDA       => some .offlineDA
  | .offlineDA,       .localProver     => some .offlineDA
  | .localProver,     .blindedTwoParty => none
  | .blindedTwoParty, .localProver     => none

/-- Like holders compose unchanged. A DA fill takes the stronger custody,
whereas a direct local/blinded splice has no compatible result. -/
theorem combinedHolder_exact (a b : CommitHolder) :
    combinedHolder a b =
      if a = b then some a
      else if a = .offlineDA ∨ b = .offlineDA then
        some (if a = .blindedTwoParty ∨ b = .blindedTwoParty then .blindedTwoParty else .offlineDA)
      else none := by
  cases a <;> cases b <;> rfl

/-- Open half-turn `<P | B` or `B | Q>` `CoReceipt` parameterized by `Aurora.Core.Syntax.CommitHolder`
and carrying an open accumulated claim `openAccClaim : R`. -/
structure HalfTurnReceipt (R InPort OutPort : Type) (Rel : InPort → OutPort → Prop) where
  inPort           : InPort
  outPort          : OutPort
  holder           : CommitHolder
  openAccClaim     : R
  signedPortDeltas : List Int
  relHolds         : Rel inPort outPort

/-- Composed `<P | B | Q>` cut-folded receipt over open `FoldAcc` claims proving the common cut
relation `∃ y : CutPort, RelA inVal y ∧ RelB y outVal`, custody enforcement `holder`, and folded
open claim conservation. -/
structure CutFoldedReceipt (R X CutPort Z : Type)
    (RelA : X → CutPort → Prop) (RelB : CutPort → Z → Prop) where
  inVal           : X
  outVal          : Z
  holder          : CommitHolder
  foldedAccClaim  : R
  combinedDeltas  : List Int
  commonCutHolds  : ∃ y : CutPort, RelA inVal y ∧ RelB y outVal
  portBalanced    : sumPortDeltas combinedDeltas = 0

/-- Fold two open `<P | B` and `B | Q>` half-turns at folding challenge `γ` into one `<P | B | Q>`
cut-folded receipt over `CommRingModel R`, enforcing cut-port equality, zero-sum signed port
deltas, and `CommitHolder` custody compatibility (`combinedHolder`). -/
@[expose] def foldCutCoReceipt {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB) :
    Option (CutFoldedReceipt R X CutPort Z RelA RelB) :=
  match combinedHolder left.holder right.holder with
  | none => none
  | some hComb =>
      if hCut : left.outPort = right.inPort then
        let deltas := left.signedPortDeltas ++ right.signedPortDeltas
        if hBal : sumPortDeltas deltas = 0 then
          some
            { inVal          := left.inPort
              outVal         := right.outPort
              holder         := hComb
              foldedAccClaim := foldClaim C left.openAccClaim γ right.openAccClaim
              combinedDeltas := deltas
              commonCutHolds := ⟨left.outPort, left.relHolds, by rw [hCut]; exact right.relHolds⟩
              portBalanced   := hBal }
        else
          none
      else
        none

/-- Every compatible splice with matching ports and balanced deltas succeeds
for every family selected by a policy meeting the dispatch floors. -/
theorem foldCutCoReceipt_routed_complete {R X Y Z : Type} [DecidableEq Y]
    (C : CommRingModel R) (γ : R) {A : X → Y → Prop} {B : Y → Z → Prop}
    (l : HalfTurnReceipt R X Y A) (r : HalfTurnReceipt R Y Z B)
    (pol : DispatchPolicy) (q : Nat) (hw : pol.tierRbrBits ≤ pol.hashChallengeBits)
    (hd : pol.requireStraightLineQrom = true → qromDigestFloor pol.tierRbrBits q ≤ pol.hashDigestBits)
    (hc : l.holder = r.holder ∨ l.holder = .offlineDA ∨ r.holder = .offlineDA)
    (hp : l.outPort = r.inPort) (hb : sumPortDeltas l.signedPortDeltas + sumPortDeltas r.signedPortDeltas = 0) :
    (routeProofBackend pol).Admitted pol.secrecy pol.requireStraightLineQrom q 1024 ∧
    ∃ out, foldCutCoReceipt C γ l r = some out := by
  refine ⟨routeProofBackend_admitted pol q hw hd, ?_⟩
  have bal := (sumPortDeltas_append l.signedPortDeltas r.signedPortDeltas).trans hb
  unfold foldCutCoReceipt
  rw [combinedHolder_exact]
  by_cases he : l.holder = r.holder
  · simp only [he, ↓reduceIte, hp, bal, ↓reduceDIte]; exact ⟨_, rfl⟩
  · simp only [he, hc.resolve_left he, ↓reduceIte, hp, bal, ↓reduceDIte]; exact ⟨_, rfl⟩

/-- An accepted cut witnesses both relations, balances the ports and preserves the folded claim and custody. -/
theorem foldCutCoReceipt_common_cut_sound {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (res : CutFoldedReceipt R X CutPort Z RelA RelB)
    (hFold : foldCutCoReceipt C γ left right = some res) :
    (∃ y : CutPort, RelA res.inVal y ∧ RelB y res.outVal) ∧
    sumPortDeltas left.signedPortDeltas + sumPortDeltas right.signedPortDeltas = 0 ∧
    res.foldedAccClaim = foldClaim C left.openAccClaim γ right.openAccClaim ∧
    combinedHolder left.holder right.holder = some res.holder := by
  refine ⟨res.commonCutHolds, ?_⟩
  unfold foldCutCoReceipt at hFold
  cases hHold : combinedHolder left.holder right.holder with
  | none =>
      rw [hHold] at hFold
      cases hFold
  | some hComb =>
      rw [hHold] at hFold
      dsimp only at hFold
      if hCut : left.outPort = right.inPort then
        simp only [hCut, ↓reduceDIte] at hFold
        if hBal : sumPortDeltas (left.signedPortDeltas ++ right.signedPortDeltas) = 0 then
          simp only [hBal, ↓reduceDIte, Option.some.injEq] at hFold
          subst hFold
          refine ⟨?_, rfl, rfl⟩
          rw [← sumPortDeltas_append]
          exact hBal
        else
          simp only [hBal, ↓reduceDIte] at hFold
          cases hFold
      else
        simp only [hCut, ↓reduceDIte] at hFold
        cases hFold

/-- Mismatched cut ports (`left.outPort ≠ right.inPort`) are unconditionally rejected. -/
theorem foldCutCoReceipt_mismatch_none {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (hMismatch : left.outPort ≠ right.inPort) :
    foldCutCoReceipt C γ left right = none := by
  unfold foldCutCoReceipt
  cases hHold : combinedHolder left.holder right.holder with
  | none => rfl
  | some _ => simp only [hMismatch, ↓reduceDIte]

/-- Incompatible commitment custody (`combinedHolder left.holder right.holder = none`, e.g. mixing
`.localProver` and `.blindedTwoParty`) is unconditionally rejected. -/
theorem foldCutCoReceipt_rejects_holder_mismatch {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (hIncompat : combinedHolder left.holder right.holder = none) :
    foldCutCoReceipt C γ left right = none := by
  unfold foldCutCoReceipt
  rw [hIncompat]

/-- Nonempty witnesses for subset agreement, state restoration and the line-point check. -/
theorem foldCore_predicates_witnessed :
    parity4CwyzStep.GoodChal parityCwA parityCwB (true, false) ∧
    AllGoodSubsetChals parity4CwyzStep parityCwA [parityCwB] [(true, false)] ∧
    CloseOn parityCode4 allFin4 parityCwA ∧
    MutualCloseOn parityCode4 allFin4 [parityCwA, parityCwB] ∧
    ValidStateRestorationEntry oneRoundAcceptGhost true oneFlipSrEntry ∧
    ValidStateRestorationLog oneRoundAcceptGhost true [oneFlipSrEntry] ∧
    oneRoundAcceptRecv.run true [((), true)] = some () ∧
    sealCLinePointCheck intRingModel (3 : Int) 4 12 5 20 7 := by
  have hCwA : parityCode4 parityCwA := by unfold parityCode4; decide
  have hCwB : parityCode4 parityCwB := by unfold parityCode4; decide
  have hGoodAB : parity4CwyzStep.GoodChal parityCwA parityCwB (true, false) :=
    fun _ => ⟨hCwA, hCwB⟩
  have hSrEntry : ValidStateRestorationEntry oneRoundAcceptGhost true oneFlipSrEntry := by
    refine ⟨Nat.zero_lt_one, ?_, ⟨by decide, trivial⟩, ?_⟩
    · intro hLive
      cases hLive with
      | inl h => cases h
      | inr hEx => rcases hEx with ⟨_, hNil⟩; cases hNil
    · intro c hc
      cases hc with
      | head => exact fun hNot => hNot (Or.inr ⟨(), rfl⟩)
      | tail _ hNil => cases hNil
  refine ⟨hGoodAB, ⟨hGoodAB, trivial⟩, ⟨parityCwA, hCwA, fun _ _ => rfl⟩, ?_,
          hSrEntry, ⟨?_, ⟨by decide, trivial⟩⟩, rfl, ⟨26, rfl, rfl⟩⟩
  · intro w hw
    cases hw with
    | head => exact ⟨parityCwA, hCwA, fun _ _ => rfl⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨parityCwB, hCwB, fun _ _ => rfl⟩
      | tail _ hNil => cases hNil
  · intro e he
    cases he with
    | head => exact hSrEntry
    | tail _ hNil => cases hNil

end Aurora.Proof.FoldCore

end
