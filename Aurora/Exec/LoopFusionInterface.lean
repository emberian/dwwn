module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Exec.FieldsSoA
public import Aurora.Exec.FlatHeap256

set_option autoImplicit false

public section

namespace Aurora.Exec.LoopOpt

open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Exec.FieldsSoA
open Aurora.Exec.KeccakDuplexMerkle

/-!
# `Aurora.Exec.LoopFusionInterface` — Locked Stage-A Contract for Verified Loop Fusion, Hoisting, & Multicore `MIMD × SIMD`

Locks the five metatheoretic laws making loop optimization and `MIMD × SIMD` execution tractable:
1. **Vertical Deforestation (`verticalFoldGruenFuse_eq`)**: 1-pass `soa3FoldLayer` + Gruen `(g0, g2)`.
2. **Horizontal Disjoint Jamming (`horizontalDisjointJam_eq`)**: 2 disjoint `n`-trip loops jam into 1.
3. **Preheader Hoisting (`hoistPreheaderGuard_eq`)**: `MonotoneRecordedProjection` guard hoisted once.
4. **Strip-Mined `SIMD-4` (`stripMineSimd4_eq`, `keccak256x4_eq`)**: 4-lane vector body + `< 4` tail.
5. **Multicore `MIMD` Tile Reduction (`parMimdTileReduce_eq`)**: associative tile reduction = `0..n` fold.
-/

/-- Total `n`-step counted state iterator (`for i in 0..n`). -/
@[expose] def iterRange {S : Type} (n : Nat) (step : Nat → S → S) (s₀ : S) : S :=
  (List.range n).foldl (fun s i => step i s) s₀

/-- Reference 2-pass unfused sumcheck step: materialize `t' := soa3FoldLayer t r` in memory,
then sweep `t'` a second time to accumulate weighted Gruen `(g0, g2)` against `eqEven, eqOdd`. -/
@[expose] def unfusedFoldThenGruen (t : SoA3GF192) (r : GF192Word)
    (eqEven eqOdd : Nat → GF192Word) : SoA3GF192 × (GF192Word × GF192Word) :=
  let t' := soa3FoldLayer t r
  let m := soa3Size t'
  let pair := (List.range m).foldl (fun (acc : GF192Word × GF192Word) j =>
    let v := soa3Get t' j
    let e0 := eqEven j
    let e1 := eqOdd j
    (gf192AddExec acc.1 (gf192MulExec e0 v),
     gf192AddExec acc.2 (gf192MulExec (gf192AddExec e0 e1) v))) (gf192Zero, gf192Zero)
  (t', pair)

/-- Guarded counted loop executing `guard` before every iteration (`none` on guard fault). -/
@[expose] def runGuardedLoop {Key Val : Type}
    (guard : MonotoneRecordedProjection Key Val Bool)
    (body : Nat → (Key → Val) → (Key → Val)) :
    Nat → Nat → (Key → Val) → Option (Key → Val)
  | 0, _, s => some s
  | k + 1, i, s =>
    if (guard.evalWithLog s).1 then
      runGuardedLoop guard body k (i + 1) (body i s)
    else
      none

/-- Preheader-hoisted counted loop with zero-trip (`loop-rotate`) bypass, checking `guard`
**once** at loop entry whenever `0 < n` (avoiding spurious faults on 0-trip loops). -/
@[expose] def runHoistedPreheaderLoop {Key Val : Type}
    (guard : MonotoneRecordedProjection Key Val Bool)
    (body : Nat → (Key → Val) → (Key → Val))
    (n : Nat) (s₀ : Key → Val) : Option (Key → Val) :=
  if n == 0 then
    some s₀
  else if (guard.evalWithLog s₀).1 then
    some (iterRange n body s₀)
  else
    none

/-- 4-lane SIMD vector bundle (`YMM` / `ZMM` logical register pack). -/
structure Vec4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- Lane-wise SIMD masked blend predicating `gammaMux` without control-flow divergence. -/
@[expose] def simdBlend4 {α : Type} (mask : Vec4 Bool) (onTrue onFalse : Vec4 α) : Vec4 α :=
  ⟨if mask.l0 then onTrue.l0 else onFalse.l0,
   if mask.l1 then onTrue.l1 else onFalse.l1,
   if mask.l2 then onTrue.l2 else onFalse.l2,
   if mask.l3 then onTrue.l3 else onFalse.l3⟩

/-- Locked Stage-A contract governing the verified loop-fusion + `MIMD × SIMD` engine. -/
structure LockedLoopOptSimdMimdContract where
  /-- Single-pass vertically fused `soa3FoldLayer` + next-round Gruen `(g0, g2)` operator. -/
  fusedFoldAndGruen :
    SoA3GF192 → GF192Word → (Nat → GF192Word) → (Nat → GF192Word) →
      SoA3GF192 × (GF192Word × GF192Word)
  /-- 1. Vertical fusion theorem (`∀` tables, challenges, and equality weights). -/
  verticalFoldGruenFuse_eq :
    ∀ (t : SoA3GF192) (r : GF192Word) (eqEven eqOdd : Nat → GF192Word),
      fusedFoldAndGruen t r eqEven eqOdd = unfusedFoldThenGruen t r eqEven eqOdd
  /-- 2. Horizontal loop jamming theorem under frame-disjoint step commutativity (`∀ n`). -/
  horizontalDisjointJam_eq :
    ∀ {S : Type} (n : Nat) (step₁ step₂ : Nat → S → S),
      (∀ i j s, step₁ i (step₂ j s) = step₂ j (step₁ i s)) →
      ∀ s₀ : S,
        iterRange n step₂ (iterRange n step₁ s₀) =
          iterRange n (fun i s => step₂ i (step₁ i s)) s₀
  /-- 3. Preheader guard hoisting via `MonotoneRecordedProjection` read-footprint invariance (`∀ n`). -/
  hoistPreheaderGuard_eq :
    ∀ {Key Val : Type} (guard : MonotoneRecordedProjection Key Val Bool)
      (body : Nat → (Key → Val) → (Key → Val)) (n : Nat) (s₀ : Key → Val),
      (∀ i s k, k ∈ (guard.evalWithLog s₀).2 → body i s k = s k) →
      runGuardedLoop guard body n 0 s₀ = runHoistedPreheaderLoop guard body n s₀
  /-- 4a. Strip-mined 4-lane `SoA3GF192` dot product (`n = 4*q + r` vector body + scalar tail). -/
  soa3DotSimd4 : SoA3GF192 → SoA3GF192 → GF192Word
  soa3DotSimd4_eq : ∀ a b : SoA3GF192, soa3DotSimd4 a b = soa3Dot a b
  /-- 4b. Strip-mined 4-lane `SoA3GF192` layer fold (`n = 4*q + r` vector body + scalar tail). -/
  soa3FoldLayerSimd4 : SoA3GF192 → GF192Word → SoA3GF192
  soa3FoldLayerSimd4_eq : ∀ (t : SoA3GF192) (r : GF192Word),
    soa3FoldLayerSimd4 t r = soa3FoldLayer t r
  /-- 4c. 4-lane batched `Keccak-f[1600]×4` leaf hashing equals 4 independent `keccakLeafHash256` calls. -/
  keccakLeafHash256x4 : Vec4 (Array UInt64) → Vec4 Hash256
  keccakLeafHash256x4_eq : ∀ inputs : Vec4 (Array UInt64),
    keccakLeafHash256x4 inputs =
      ⟨keccakLeafHash256 inputs.l0, keccakLeafHash256 inputs.l1,
       keccakLeafHash256 inputs.l2, keccakLeafHash256 inputs.l3⟩
  /-- 5. Multicore `MIMD` tile reduction over any associative monoid (`∀ n, tileSize > 0`). -/
  parMimdTileReduce :
    {M : Type} → (M → M → M) → M → Nat → Nat → (Nat → M) → M
  parMimdTileReduce_eq :
    ∀ {M : Type} (op : M → M → M) (zero : M)
      (_hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
      (_hLeft : ∀ a, op zero a = a) (_hRight : ∀ a, op a zero = a)
      (n tileSize : Nat) (_hTile : 0 < tileSize) (f : Nat → M),
      parMimdTileReduce op zero n tileSize f =
        (List.range n).foldl (fun acc i => op acc (f i)) zero

end Aurora.Exec.LoopOpt

end
