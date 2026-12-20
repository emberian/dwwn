module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FieldsSoA.GF64AndGF192
public import Aurora.Exec.FieldsSoA.GF256Tower
public import Aurora.Exec.FieldsSoA.Fp61

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Exec.FieldsSoA

open UInt64 renaming xor_self → u64_xor_self, zero_xor → u64_zero_xor, xor_zero → u64_xor_zero

/-- Structure-of-Arrays (SoA-3) unboxed storage for `GF(2^192)` vectors (`3 × Array UInt64`). -/
structure SoA3GF192 where
  l0 : Array UInt64
  l1 : Array UInt64
  l2 : Array UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness invariant: all 3 limb lanes of a `SoA3GF192` have equal length. -/
@[expose] def SoA3GF192.wf (s : SoA3GF192) : Prop :=
  s.l0.size = s.l1.size ∧ s.l1.size = s.l2.size

@[inline, expose] def soa3Empty : SoA3GF192 := ⟨#[], #[], #[]⟩

/-- Closed zero-premise witness for `SoA3GF192.wf`. -/
theorem soa3_wf_witness : soa3Empty.wf := ⟨rfl, rfl⟩

@[inline, expose] def soa3MkEmpty (cap : Nat) : SoA3GF192 :=
  ⟨Array.emptyWithCapacity cap, Array.emptyWithCapacity cap, Array.emptyWithCapacity cap⟩

@[inline, expose] def soa3Size (s : SoA3GF192) : Nat :=
  Nat.min s.l0.size (Nat.min s.l1.size s.l2.size)

@[inline, expose] def soa3Get (s : SoA3GF192) (i : Nat) : GF192Word :=
  ⟨s.l0.getD i 0, s.l1.getD i 0, s.l2.getD i 0⟩

@[inline, expose] def soa3Set (s : SoA3GF192) (i : Nat) (v : GF192Word) : SoA3GF192 :=
  ⟨s.l0.setIfInBounds i v.w0, s.l1.setIfInBounds i v.w1, s.l2.setIfInBounds i v.w2⟩

@[inline, expose] def soa3Push (s : SoA3GF192) (v : GF192Word) : SoA3GF192 :=
  ⟨s.l0.push v.w0, s.l1.push v.w1, s.l2.push v.w2⟩

@[expose] def soa3OfWordsLoop (ws : Array GF192Word) (i : Nat)
    (l0 l1 l2 : Array UInt64) : SoA3GF192 :=
  if h : i < ws.size then
    let w := ws[i]
    soa3OfWordsLoop ws (i + 1) (l0.push w.w0) (l1.push w.w1) (l2.push w.w2)
  else
    ⟨l0, l1, l2⟩
termination_by ws.size - i

@[expose] def soa3OfWords (ws : Array GF192Word) : SoA3GF192 :=
  let n := ws.size
  soa3OfWordsLoop ws 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3ToWordsLoop (s : SoA3GF192) (n i : Nat)
    (acc : Array GF192Word) : Array GF192Word :=
  if _ : i < n then
    soa3ToWordsLoop s n (i + 1) (acc.push (soa3Get s i))
  else
    acc
termination_by n - i

@[expose] def soa3ToWords (s : SoA3GF192) : Array GF192Word :=
  let n := soa3Size s
  soa3ToWordsLoop s n 0 (Array.emptyWithCapacity n)

@[expose] def soa3XorLaneLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    soa3XorLaneLoop a b n (i + 1) (out.push (a.getD i 0 ^^^ b.getD i 0))
  else
    out
termination_by n - i

/-- Coordinate-wise $\mathbb{F}_{2^{192}}$ addition (XOR) over `SoA3GF192`. -/
@[expose] def soa3Xor (a b : SoA3GF192) : SoA3GF192 :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  ⟨soa3XorLaneLoop a.l0 b.l0 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l1 b.l1 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l2 b.l2 n 0 (Array.emptyWithCapacity n)⟩

@[expose] def soa3MulLoop (a b : SoA3GF192) (n i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < n then
    let aw0 := a.l0.getD i 0; let aw1 := a.l1.getD i 0; let aw2 := a.l2.getD i 0
    let bw0 := b.l0.getD i 0; let bw1 := b.l1.getD i 0; let bw2 := b.l2.getD i 0
    let p := gf192MulExec ⟨aw0, aw1, aw2⟩ ⟨bw0, bw1, bw2⟩
    soa3MulLoop a b n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2)
  else
    ⟨o0, o1, o2⟩
termination_by n - i

/-- Coordinate-wise $\mathbb{F}_{2^{192}}$ multiplication over `SoA3GF192`. -/
@[expose] def soa3Mul (a b : SoA3GF192) : SoA3GF192 :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  soa3MulLoop a b n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3ScaleLoop (s : GF192Word) (a : SoA3GF192) (n i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < n then
    let p := gf192MulExec s ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0⟩
    soa3ScaleLoop s a n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2)
  else
    ⟨o0, o1, o2⟩
termination_by n - i

/-- Scale every element of a `SoA3GF192` vector by `s : GF192Word`. -/
@[expose] def soa3Scale (s : GF192Word) (a : SoA3GF192) : SoA3GF192 :=
  let n := soa3Size a
  soa3ScaleLoop s a n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3DotLoop (a b : SoA3GF192) (n i : Nat)
    (acc0 acc1 acc2 : UInt64) : GF192Word :=
  if _ : i < n then
    let p := gf192MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0⟩
    soa3DotLoop a b n (i + 1) (acc0 ^^^ p.w0) (acc1 ^^^ p.w1) (acc2 ^^^ p.w2)
  else
    ⟨acc0, acc1, acc2⟩
termination_by n - i

/-- Unboxed inner product $\sum_i a_i \cdot b_i \in \mathbb{F}_{2^{192}}$ over `SoA3GF192`. -/
@[expose] def soa3Dot (a b : SoA3GF192) : GF192Word :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  soa3DotLoop a b n 0 0 0 0

@[expose] def soa3FoldLayerLoop (tbl : SoA3GF192) (chal : GF192Word) (half i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let p := gf192MulExec chal ⟨tbl.l0.getD i1 0, tbl.l1.getD i1 0, tbl.l2.getD i1 0⟩
    soa3FoldLayerLoop tbl chal half (i + 1)
      (o0.push (tbl.l0.getD i0 0 ^^^ p.w0))
      (o1.push (tbl.l1.getD i0 0 ^^^ p.w1))
      (o2.push (tbl.l2.getD i0 0 ^^^ p.w2))
  else
    ⟨o0, o1, o2⟩
termination_by half - i

/-- Sumcheck / BaseFold / GentleWHIR folding layer: collapses length $2m \to m$ via
`out[i] := even[i] ⊕ chal * odd[i]` with zero boxed per-element allocations. -/
@[expose] def soa3FoldLayer (tbl : SoA3GF192) (chal : GF192Word) : SoA3GF192 :=
  let half := soa3Size tbl / 2
  soa3FoldLayerLoop tbl chal half 0
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)

/-! ### Rate-$1/2$ Additive LCH Reed–Solomon Encoding over `SoA3GF192` -/

/-- Forward LCH additive butterfly over `GF(2^64)` twiddle `w` (only 3 `clmul64`s). -/
@[inline, expose] def lchButterflyFwd (w : UInt64) (u v : GF192Word) : GF192Word × GF192Word :=
  let u' := gf192AddExec u (gf192ScaleGF64Exec w v)
  let v' := gf192AddExec u' v
  (u', v')

/-- Exact inverse LCH additive butterfly over `GF(2^64)` twiddle `w`. -/
@[inline, expose] def lchButterflyInv (w : UInt64) (u' v' : GF192Word) : GF192Word × GF192Word :=
  let v := gf192AddExec u' v'
  let u := gf192AddExec u' (gf192ScaleGF64Exec w v)
  (u, v)

/-- **Exact LCH Butterfly Invertibility (`lchButterflyInv_fwd`):**
Every LCH additive butterfly is strictly invertible for all twiddles `w : UInt64`. -/
theorem lchButterflyInv_fwd (w : UInt64) (u v : GF192Word) :
    let p := lchButterflyFwd w u v
    lchButterflyInv w p.1 p.2 = (u, v) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  unfold lchButterflyFwd lchButterflyInv gf192AddExec gf192ScaleGF64Exec
  dsimp only
  have hCancel : ∀ x y : UInt64, (x ^^^ y) ^^^ y = x := fun x y => by
    rw [show (x ^^^ y) ^^^ y = x ^^^ (y ^^^ y) by ac_rfl, u64_xor_self, u64_xor_zero]
  have hCancelL : ∀ x y : UInt64, x ^^^ (x ^^^ y) = y := fun x y => by
    rw [show x ^^^ (x ^^^ y) = (x ^^^ x) ^^^ y by ac_rfl, u64_xor_self, u64_zero_xor]
  simp only [hCancel, hCancelL]

@[expose] def lchNormalizeLoop (cur : Array UInt64) (norm : UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, out => out
  | rem + 1, idx, out =>
    lchNormalizeLoop cur norm rem (idx + 1) (out.push (gf64MulExec (cur.getD idx 0) norm))

@[expose] def lchSquareMapLoop (normalized : Array UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, out => out
  | rem + 1, idx, out =>
    let b := normalized.getD idx 0
    lchSquareMapLoop normalized rem (idx + 1) (out.push (gf64SqExec b ^^^ b))

/-- Precompute the normalized LCH subspace basis images `q_layer(v_i)` for `i = 0 .. logN - 1`. -/
@[expose] def lchBuildLayerBasesLoop (logN : Nat) :
    Nat → Nat → Array UInt64 → Array (Array UInt64) → Array (Array UInt64)
  | 0, _, _, acc => acc
  | rem + 1, layer, cur, acc =>
    let norm := gf64InvExec (cur.getD layer 1)
    let normalized := lchNormalizeLoop cur norm logN 0 (Array.emptyWithCapacity logN)
    let nextCur := lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)
    lchBuildLayerBasesLoop logN rem (layer + 1) nextCur (acc.push normalized)

@[expose] def lchInitBasisLoop : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    lchInitBasisLoop rem (i + 1) (acc.push ((1 : UInt64) <<< UInt64.ofNat i))

@[expose] def lchBuildLayerBases (logN : Nat) : Array (Array UInt64) :=
  let init := lchInitBasisLoop logN 0 (Array.emptyWithCapacity logN)
  lchBuildLayerBasesLoop logN logN 0 init (Array.emptyWithCapacity logN)

@[expose] def lchCosetTwiddleLoop (layerBasis : Array UInt64) :
    Nat → Nat → Nat → UInt64 → UInt64
  | 0, _, _, w => w
  | rem + 1, idx, m, w =>
    let w' := if m % 2 == 1 then w ^^^ layerBasis.getD idx 0 else w
    lchCosetTwiddleLoop layerBasis rem (idx + 1) (m / 2) w'

/-- Evaluate the linear coset twiddle $q_{\mathrm{layer}}(\beta_b) \in \mathbb{F}_{2^{64}}$
from the normalized basis images for block index `b`. -/
@[inline, expose] def lchCosetTwiddle (layerBasis : Array UInt64) (layer logN b : Nat) : UInt64 :=
  lchCosetTwiddleLoop layerBasis (logN - (layer + 1)) (layer + 1) b 0

@[expose] def soa3LchInnerLoop (fwd : Bool) (w : UInt64) (base halfStride : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, _, l0, l1, l2 => ⟨l0, l1, l2⟩
  | rem + 1, off, l0, l1, l2 =>
    let i0 := base + off
    let i1 := i0 + halfStride
    let u : GF192Word := ⟨l0.getD i0 0, l1.getD i0 0, l2.getD i0 0⟩
    let v : GF192Word := ⟨l0.getD i1 0, l1.getD i1 0, l2.getD i1 0⟩
    let res := if fwd then lchButterflyFwd w u v else lchButterflyInv w u v
    soa3LchInnerLoop fwd w base halfStride rem (off + 1)
      ((l0.setIfInBounds i0 res.1.w0).setIfInBounds i1 res.2.w0)
      ((l1.setIfInBounds i0 res.1.w1).setIfInBounds i1 res.2.w1)
      ((l2.setIfInBounds i0 res.1.w2).setIfInBounds i1 res.2.w2)

@[expose] def soa3LchBlockLoop (fwd : Bool) (layerBasis : Array UInt64)
    (logN layer halfStride blockSize : Nat) : Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, s => s
  | rem + 1, b, s =>
    let w := lchCosetTwiddle layerBasis layer logN b
    let s' := soa3LchInnerLoop fwd w (b * blockSize) halfStride halfStride 0 s.l0 s.l1 s.l2
    soa3LchBlockLoop fwd layerBasis logN layer halfStride blockSize rem (b + 1) s'

/-- Apply one LCH additive butterfly stage (forward or inverse) at `layer` across `SoA3GF192`. -/
@[expose] def soa3LchStage (fwd : Bool) (bases : Array (Array UInt64))
    (logN layer : Nat) (s : SoA3GF192) : SoA3GF192 :=
  let halfStride := 1 <<< layer
  let blockSize := halfStride * 2
  let numBlocks := 1 <<< (logN - 1 - layer)
  let layerBasis := bases.getD layer #[]
  soa3LchBlockLoop fwd layerBasis logN layer halfStride blockSize numBlocks 0 s

@[expose] def soa3AdditiveNttLoop (bases : Array (Array UInt64)) (logN : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, cur => cur
  | rem + 1, step, cur =>
    let layer := logN - 1 - step
    soa3AdditiveNttLoop bases logN rem (step + 1) (soa3LchStage true bases logN layer cur)

/-- Top-down $O(N \log N)$ LCH additive NTT evaluating novel-basis coefficients on $W_{\mathrm{logN}}$. -/
@[expose] def soa3AdditiveNtt (logN : Nat) (coeffs : SoA3GF192) : SoA3GF192 :=
  let bases := lchBuildLayerBases logN
  soa3AdditiveNttLoop bases logN logN 0 coeffs

@[expose] def soa3AdditiveInttLoop (bases : Array (Array UInt64)) (logN : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, cur => cur
  | rem + 1, layer, cur =>
    soa3AdditiveInttLoop bases logN rem (layer + 1) (soa3LchStage false bases logN layer cur)

/-- Bottom-up $O(N \log N)$ inverse LCH additive NTT interpolating evaluations on $W_{\mathrm{logN}}$. -/
@[expose] def soa3AdditiveIntt (logN : Nat) (evals : SoA3GF192) : SoA3GF192 :=
  let bases := lchBuildLayerBases logN
  soa3AdditiveInttLoop bases logN logN 0 evals

@[expose] def soa3PadZeroLoop : Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, l0, l1, l2 => ⟨l0, l1, l2⟩
  | rem + 1, l0, l1, l2 => soa3PadZeroLoop rem (l0.push 0) (l1.push 0) (l2.push 0)

/-- Pad a `SoA3GF192` vector with zeros to target length `targetLen`. -/
@[expose] def soa3PadZero (s : SoA3GF192) (targetLen : Nat) : SoA3GF192 :=
  soa3PadZeroLoop (targetLen - soa3Size s) s.l0 s.l1 s.l2

/-- Structural floor-$\log_2$ (up to $2^{63}$, kernel-reducible by `decide`). -/
@[expose] def log2FloorFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 2 then acc else log2FloorFuel fuel (n / 2) (acc + 1)

@[inline, expose] def log2Floor64 (n : Nat) : Nat :=
  log2FloorFuel 64 n 0

/-- Rate-$1/2$ LCH Reed–Solomon encoder over `SoA3GF192`: pads `coeffs` of length $N = 2^k$
with $N$ zeros and evaluates on $W_{k+1}$ (length $2N$) via `soa3AdditiveNtt`. -/
@[expose] def soa3EncodeRsRateHalf (coeffs : SoA3GF192) : SoA3GF192 :=
  let n := soa3Size coeffs
  if n == 0 then
    soa3Empty
  else
    let k := log2Floor64 n
    let pow2 := 1 <<< k
    let msgLen := if pow2 < n then pow2 * 2 else pow2
    let logMsg := if pow2 < n then k + 1 else k
    let padded := soa3PadZero coeffs (msgLen * 2)
    soa3AdditiveNtt (logMsg + 1) padded

/-- Rate-$1/2$ LCH Reed–Solomon decoder recovering `(lowCoeffs, highSyndrome)` via `soa3AdditiveIntt`. -/
@[expose] def soa3DecodeRsRateHalf (codeword : SoA3GF192) : SoA3GF192 :=
  let m := soa3Size codeword
  if m == 0 then
    soa3Empty
  else
    soa3AdditiveIntt (log2Floor64 m) codeword

set_option maxRecDepth 16384 in
/-- Concrete round-trip verification witness for `soa3EncodeRsRateHalf` / `soa3DecodeRsRateHalf`
on a degree-`< 2` polynomial over $\mathbb{F}_{2^{192}}$ (rate $1/2$, codeword length 4). -/
theorem soa3EncodeRsRateHalf_roundtrip_witness :
    let coeffs : SoA3GF192 :=
      ⟨#[1, 2], #[5, 6], #[9, 10]⟩
    let cw := soa3EncodeRsRateHalf coeffs
    let dec := soa3DecodeRsRateHalf cw
    soa3Size cw = 4 ∧
    dec = soa3PadZero coeffs 4 := by
  decide

/-- Structure-of-Arrays (SoA-4) unboxed storage for `GF(2^256)` vectors (`4 × Array UInt64`). -/
structure SoA4GF256 where
  l0 : Array UInt64
  l1 : Array UInt64
  l2 : Array UInt64
  l3 : Array UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness invariant: all 4 limb lanes of a `SoA4GF256` have equal length. -/
@[expose] def SoA4GF256.wf (s : SoA4GF256) : Prop :=
  s.l0.size = s.l1.size ∧ s.l1.size = s.l2.size ∧ s.l2.size = s.l3.size

@[inline, expose] def soa4Empty : SoA4GF256 := ⟨#[], #[], #[], #[]⟩

/-- Closed zero-premise witness for `SoA4GF256.wf`. -/
theorem soa4_wf_witness : soa4Empty.wf := ⟨rfl, rfl, rfl⟩

@[inline, expose] def soa4Size (s : SoA4GF256) : Nat :=
  Nat.min (Nat.min s.l0.size s.l1.size) (Nat.min s.l2.size s.l3.size)

@[inline, expose] def soa4Get (s : SoA4GF256) (i : Nat) : GF256Word :=
  ⟨s.l0.getD i 0, s.l1.getD i 0, s.l2.getD i 0, s.l3.getD i 0⟩

@[inline, expose] def soa4Set (s : SoA4GF256) (i : Nat) (v : GF256Word) : SoA4GF256 :=
  ⟨s.l0.setIfInBounds i v.w0, s.l1.setIfInBounds i v.w1,
   s.l2.setIfInBounds i v.w2, s.l3.setIfInBounds i v.w3⟩

@[inline, expose] def soa4Push (s : SoA4GF256) (v : GF256Word) : SoA4GF256 :=
  ⟨s.l0.push v.w0, s.l1.push v.w1, s.l2.push v.w2, s.l3.push v.w3⟩

@[expose] def soa4Xor (a b : SoA4GF256) : SoA4GF256 :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  ⟨soa3XorLaneLoop a.l0 b.l0 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l1 b.l1 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l2 b.l2 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l3 b.l3 n 0 (Array.emptyWithCapacity n)⟩

@[expose] def soa4MulLoop (a b : SoA4GF256) (n i : Nat)
    (o0 o1 o2 o3 : Array UInt64) : SoA4GF256 :=
  if _ : i < n then
    let p := gf256MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0, a.l3.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0, b.l3.getD i 0⟩
    soa4MulLoop a b n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2) (o3.push p.w3)
  else
    ⟨o0, o1, o2, o3⟩
termination_by n - i

@[expose] def soa4Mul (a b : SoA4GF256) : SoA4GF256 :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  soa4MulLoop a b n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa4ScaleLoop (s : GF256Word) (a : SoA4GF256) (n i : Nat)
    (o0 o1 o2 o3 : Array UInt64) : SoA4GF256 :=
  if _ : i < n then
    let p := gf256MulExec s (soa4Get a i)
    soa4ScaleLoop s a n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2) (o3.push p.w3)
  else
    ⟨o0, o1, o2, o3⟩
termination_by n - i

/-- Multiply each complete four-limb row by the same tower element. -/
@[expose] def soa4Scale (s : GF256Word) (a : SoA4GF256) : SoA4GF256 :=
  let n := soa4Size a
  soa4ScaleLoop s a n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa4DotLoop (a b : SoA4GF256) (n i : Nat)
    (acc0 acc1 acc2 acc3 : UInt64) : GF256Word :=
  if _ : i < n then
    let p := gf256MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0, a.l3.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0, b.l3.getD i 0⟩
    soa4DotLoop a b n (i + 1) (acc0 ^^^ p.w0) (acc1 ^^^ p.w1) (acc2 ^^^ p.w2) (acc3 ^^^ p.w3)
  else
    ⟨acc0, acc1, acc2, acc3⟩
termination_by n - i

@[expose] def soa4Dot (a b : SoA4GF256) : GF256Word :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  soa4DotLoop a b n 0 0 0 0 0

@[expose] def soa4FoldLayerLoop (tbl : SoA4GF256) (chal : GF256Word) (half i : Nat)
    (o0 o1 o2 o3 : Array UInt64) : SoA4GF256 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let p := gf256MulExec chal
      ⟨tbl.l0.getD i1 0, tbl.l1.getD i1 0, tbl.l2.getD i1 0, tbl.l3.getD i1 0⟩
    soa4FoldLayerLoop tbl chal half (i + 1)
      (o0.push (tbl.l0.getD i0 0 ^^^ p.w0))
      (o1.push (tbl.l1.getD i0 0 ^^^ p.w1))
      (o2.push (tbl.l2.getD i0 0 ^^^ p.w2))
      (o3.push (tbl.l3.getD i0 0 ^^^ p.w3))
  else
    ⟨o0, o1, o2, o3⟩
termination_by half - i

/-- Sumcheck / BaseFold folding layer over `SoA4GF256`: collapses $2m \to m$ via `even ⊕ chal * odd`. -/
@[expose] def soa4FoldLayer (tbl : SoA4GF256) (chal : GF256Word) : SoA4GF256 :=
  let half := soa4Size tbl / 2
  soa4FoldLayerLoop tbl chal half 0
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)

/-! ### `Fp61Exec` Vector Kernels over `Array UInt64` -/

@[expose] def fp61VecAddLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecAddLoop a b n (i + 1) (out.push (fp61AddExec (a.getD i 0) (b.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecAdd (a b : Array UInt64) : Array UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecAddLoop a b n 0 (Array.emptyWithCapacity n)

@[expose] def fp61VecMulLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecMulLoop a b n (i + 1) (out.push (fp61MulExec (a.getD i 0) (b.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecMul (a b : Array UInt64) : Array UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecMulLoop a b n 0 (Array.emptyWithCapacity n)

@[expose] def fp61VecScaleLoop (s : UInt64) (a : Array UInt64) (n i : Nat)
    (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecScaleLoop s a n (i + 1) (out.push (fp61MulExec s (a.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecScale (s : UInt64) (a : Array UInt64) : Array UInt64 :=
  fp61VecScaleLoop s a a.size 0 (Array.emptyWithCapacity a.size)

@[expose] def fp61VecDotLoop (a b : Array UInt64) (n i : Nat) (acc : UInt64) : UInt64 :=
  if _ : i < n then
    fp61VecDotLoop a b n (i + 1) (fp61AddExec acc (fp61MulExec (a.getD i 0) (b.getD i 0)))
  else
    acc
termination_by n - i

@[expose] def fp61VecDot (a b : Array UInt64) : UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecDotLoop a b n 0 0

@[expose] def fp61FoldLayerLoop (tbl : Array UInt64) (chal : UInt64) (half i : Nat)
    (out : Array UInt64) : Array UInt64 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let v := fp61AddExec (tbl.getD i0 0) (fp61MulExec chal (tbl.getD i1 0))
    fp61FoldLayerLoop tbl chal half (i + 1) (out.push v)
  else
    out
termination_by half - i

/-- Sumcheck / BaseFold folding layer over `Fp61` (`Array UInt64`): `even + chal * odd (mod p_61)`. -/
@[expose] def fp61FoldLayer (tbl : Array UInt64) (chal : UInt64) : Array UInt64 :=
  let half := tbl.size / 2
  fp61FoldLayerLoop tbl chal half 0 (Array.emptyWithCapacity half)

end Aurora.Exec.FieldsSoA
