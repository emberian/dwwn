module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.LazyDotWide
public import Aurora.Exec.Fp61Lazy8

/-!
# Dot products with delayed reduction, compacting folds and LCH transforms

Each dot worker reads complete rows with a single loop guard. The
accumulators from `LazyDotWide` are passed as scalar parameters, keeping
the reduction and result construction in the exit branch. The two loop
simulations commute reduction with every iteration, for all input lengths.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open FieldsSoA

/-- Proof-directed indexing keeps the scalar loads together, avoiding
branch joins that otherwise allocate a temporary row. -/
@[inline, expose] def soa3Load (s : SoA3GF192) (i : Nat) (hi : i < soa3Size s) : GF192Word :=
  have h : i < s.l0.size ∧ i < s.l1.size ∧ i < s.l2.size := by
    rw [← Nat.lt_min, ← Nat.lt_min]
    exact hi
  ⟨s.l0[i]'h.1, s.l1[i]'h.2.1, s.l2[i]'h.2.2⟩

private theorem soa3Load_eq (s : SoA3GF192) (i : Nat) (hi : i < soa3Size s) :
    soa3Load s i hi = soa3Get s i := by
  simp only [soa3Load, soa3Get, Array.getElem_eq_getD (0 : UInt64)]

@[expose] def soa3DotLazyLoop (a b : SoA3GF192) (n i : Nat)
    (h : n ≤ min (soa3Size a) (soa3Size b))
    (l0 h0 l1 h1 l2 h2 : UInt64) : GF192Word :=
  let x : GF192Wide := ⟨l0, h0, l1, h1, l2, h2⟩
  if hi : i < n then
    have lt := Nat.lt_min.mp (Nat.lt_of_lt_of_le hi h)
    let y := x.add (GF192Wide.mul (soa3Load a i lt.1) (soa3Load b i lt.2))
    soa3DotLazyLoop a b n (i+1) h y.l0 y.h0 y.l1 y.h1 y.l2 y.h2
  else x.reduce
termination_by n - i

private theorem dot3_sim (a b : SoA3GF192) (n i : Nat)
    (h : n ≤ min (soa3Size a) (soa3Size b)) (x : GF192Wide) :
    soa3DotLazyLoop a b n i h x.l0 x.h0 x.l1 x.h1 x.l2 x.h2 =
      soa3DotLoop a b n i x.reduce.w0 x.reduce.w1 x.reduce.w2 := by
  rw [soa3DotLazyLoop, soa3DotLoop]
  split
  · simp only [soa3Load_eq]
    have ih := dot3_sim a b n (i+1) h (x.add (GF192Wide.mul (soa3Get a i) (soa3Get b i)))
    rw [GF192Wide.reduce_add, GF192Wide.reduce_mul] at ih
    exact ih
  · rfl
termination_by n - i

/-- Six carryless products per row and three scalar reductions per dot. -/
@[expose] def soa3DotLazy128 (a b : SoA3GF192) : GF192Word :=
  soa3DotLazyLoop a b (min (soa3Size a) (soa3Size b)) 0 (Nat.le_refl _) 0 0 0 0 0 0

theorem soa3DotLazy128_eq_soa3Dot (a b : SoA3GF192) :
    soa3DotLazy128 a b = soa3Dot a b :=
  dot3_sim a b (min (soa3Size a) (soa3Size b)) 0 (Nat.le_refl _) ⟨0,0,0,0,0,0⟩

/-- Proof-directed indexing keeps the scalar loads together, avoiding
branch joins that otherwise allocate a temporary row. -/
@[inline, expose] def soa4Load (s : SoA4GF256) (i : Nat) (hi : i < soa4Size s) : GF256Word :=
  have h : (i < s.l0.size ∧ i < s.l1.size) ∧ (i < s.l2.size ∧ i < s.l3.size) := by
    rw [← Nat.lt_min, ← Nat.lt_min, ← Nat.lt_min]
    exact hi
  ⟨s.l0[i]'h.1.1, s.l1[i]'h.1.2, s.l2[i]'h.2.1, s.l3[i]'h.2.2⟩

private theorem soa4Load_eq (s : SoA4GF256) (i : Nat) (hi : i < soa4Size s) :
    soa4Load s i hi = soa4Get s i := by
  simp only [soa4Load, soa4Get, Array.getElem_eq_getD (0 : UInt64)]

/-- Structural countdown avoids generating a well-founded tuple over the
eighteen words. The bound is erased and justifies both row loads. -/
@[expose] def soa4DotCountdown (a b : SoA4GF256) (rem i : Nat)
    (h : i+rem ≤ min (soa4Size a) (soa4Size b))
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : UInt64) : GF256Word :=
  let x : GF256Wide :=
    ⟨⟨a0,a1,a2,a3,a4,a5⟩, ⟨b0,b1,b2,b3,b4,b5⟩, ⟨c0,c1,c2,c3,c4,c5⟩⟩
  match rem with
  | 0 => x.reduce
  | r+1 =>
    have lt := Nat.lt_min.mp (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos r)) h)
    let y := x.add (GF256Wide.mul (soa4Load a i lt.1) (soa4Load b i lt.2))
    soa4DotCountdown a b r (i+1) (by rw [Nat.succ_add]; exact h)
      y.lo.l0 y.lo.h0 y.lo.l1 y.lo.h1 y.lo.l2 y.lo.h2
      y.hi.l0 y.hi.h0 y.hi.l1 y.hi.h1 y.hi.l2 y.hi.h2
      y.mix.l0 y.mix.h0 y.mix.l1 y.mix.h1 y.mix.l2 y.mix.h2

/-- Normalize an arbitrary half-open interval to its row count. -/
@[inline, expose] def soa4DotLazyLoop (a b : SoA4GF256) (n i : Nat)
    (h : n ≤ min (soa4Size a) (soa4Size b))
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : UInt64) : GF256Word :=
  soa4DotCountdown a b (n-i) (min i n) (by omega)
    a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5

private theorem dot4_sim (a b : SoA4GF256) (rem i : Nat)
    (h : i+rem ≤ min (soa4Size a) (soa4Size b)) (x : GF256Wide) :
    soa4DotCountdown a b rem i h
      x.lo.l0 x.lo.h0 x.lo.l1 x.lo.h1 x.lo.l2 x.lo.h2
      x.hi.l0 x.hi.h0 x.hi.l1 x.hi.h1 x.hi.l2 x.hi.h2
      x.mix.l0 x.mix.h0 x.mix.l1 x.mix.h1 x.mix.l2 x.mix.h2 =
      soa4DotLoop a b (i+rem) i x.reduce.w0 x.reduce.w1 x.reduce.w2 x.reduce.w3 := by
  induction rem generalizing i x with
  | zero =>
    rw [soa4DotCountdown, soa4DotLoop]
    simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceDIte]
  | succ r ih =>
    have hi : i < i+(r+1) := Nat.lt_add_of_pos_right (Nat.succ_pos r)
    rw [soa4DotCountdown, soa4DotLoop]
    simp only [hi, ↓reduceDIte, soa4Load_eq]
    have step := ih (i+1) (by rw [Nat.succ_add]; exact h)
      (x.add (GF256Wide.mul (soa4Get a i) (soa4Get b i)))
    rw [GF256Wide.reduce_add, GF256Wide.reduce_mul] at step
    conv => rhs; rw [show i+(r+1) = i+1+r by omega]
    exact step

/-- Nine carryless products per row. Both tower recombination and all
nine scalar reductions run only once, even for a long dot product. -/
@[expose] def soa4DotLazy128 (a b : SoA4GF256) : GF256Word :=
  soa4DotLazyLoop a b (min (soa4Size a) (soa4Size b)) 0 (Nat.le_refl _)
    0 0 0 0 0 0  0 0 0 0 0 0  0 0 0 0 0 0

theorem soa4DotLazy128_eq_soa4Dot (a b : SoA4GF256) :
    soa4DotLazy128 a b = soa4Dot a b := by
  let n := min (soa4Size a) (soa4Size b)
  have eq := dot4_sim a b n 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
    ⟨⟨0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0⟩⟩
  conv at eq => rhs; rw [Nat.zero_add]
  simp only [soa4DotLazy128]
  simp only [soa4DotLazyLoop, Nat.sub_zero, Nat.zero_min]
  exact eq

/-! ## Prefix compaction for a fold layer -/

/-- Read rows 2i, 2i+1 before overwriting row i. No subsequent read
can depend on this store. Each array is shrunk once at the end. -/
@[expose] def foldLinearLoop (c : GF192Word) (n i : Nat)
    (l0 l1 l2 : Array UInt64) : SoA3GF192 :=
  if _ : i < n then
    let k := 2*i
    let v : GF192Word := ⟨l0.getD (k+1) 0, l1.getD (k+1) 0, l2.getD (k+1) 0⟩
    let p := (GF192Wide.mul c v).reduce
    foldLinearLoop c n (i+1)
      (l0.setIfInBounds i (l0.getD k 0 ^^^ p.w0))
      (l1.setIfInBounds i (l1.getD k 0 ^^^ p.w1))
      (l2.setIfInBounds i (l2.getD k 0 ^^^ p.w2))
  else ⟨l0.shrink n, l1.shrink n, l2.shrink n⟩
termination_by n - i

/-- With exclusive input lanes the fold reuses the three array buffers.
If an input lane is shared, Lean copies it on its first write. -/
@[expose] def soa3FoldLayerLinear (s : SoA3GF192) (c : GF192Word) : SoA3GF192 :=
  let ⟨l0, l1, l2⟩ := s
  let n := Nat.min l0.size (Nat.min l1.size l2.size) / 2
  foldLinearLoop c n 0 l0 l1 l2

/-- The prefix already stores the reference output. All unread rows
still agree with the input, even if the input lanes have unequal sizes. -/
private structure LaneProgress (n i : Nat) (src cur out : Array UInt64) : Prop where
  capacity : 2*n ≤ cur.size
  finished : cur.shrink i = out
  unread : ∀ j, 2*i ≤ j → cur.getD j 0 = src.getD j 0

private theorem LaneProgress.start (xs : Array UInt64) (n : Nat) (h : 2*n ≤ xs.size) :
    LaneProgress n 0 xs xs (Array.emptyWithCapacity n) := by
  refine ⟨h, ?_, fun _ _ => rfl⟩
  rw [Array.shrink_eq_take, Array.take_eq_extract, Array.extract_zero]
  rfl

private theorem LaneProgress.step {n i : Nat} {src cur out : Array UInt64}
    (h : LaneProgress n i src cur out) (hi : i < n) (v : UInt64) :
    LaneProgress n (i+1) src (cur.setIfInBounds i v) (out.push v) := by
  refine ⟨by rw [Array.size_setIfInBounds]; exact h.capacity, ?_, ?_⟩
  · have lt : i < (cur.toList.set i v).length := by
      rw [List.length_set, Array.length_toList]
      have := h.capacity
      omega
    apply Array.ext'
    rw [← h.finished, Array.toList_shrink, Array.toList_setIfInBounds, Array.toList_push,
        Array.toList_shrink, List.take_succ_eq_append_getElem lt,
        List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
  · intro j hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (by omega : i ≠ j),
        ← Array.getD_eq_getD_getElem?]
    exact h.unread j (by omega)

/-- After overwriting the first pair's even slot, the second pair is intact. -/
private theorem LaneProgress.witness :
    LaneProgress 2 1 #[3,4,5,6] #[7,4,5,6] #[7] :=
  (LaneProgress.start #[3,4,5,6] 2 (by decide)).step (by decide) 7

private theorem fold_sim (s : SoA3GF192) (c : GF192Word) (n i rem : Nat) (hi : i+rem = n)
    (l0 l1 l2 o0 o1 o2 : Array UInt64)
    (p : LaneProgress n i s.l0 l0 o0) (q : LaneProgress n i s.l1 l1 o1)
    (r : LaneProgress n i s.l2 l2 o2) :
    foldLinearLoop c n i l0 l1 l2 = soa3FoldLayerLoop s c n i o0 o1 o2 := by
  induction rem generalizing i l0 l1 l2 o0 o1 o2 with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [foldLinearLoop, soa3FoldLayerLoop]
    simp only [Nat.lt_irrefl, ↓reduceDIte, p.finished, q.finished, r.finished]
  | succ rem ih =>
    have lt : i < n := by omega
    rw [foldLinearLoop, soa3FoldLayerLoop]
    simp only [lt, ↓reduceDIte, GF192Wide.reduce_mul, p.unread (2*i) (Nat.le_refl _),
      q.unread (2*i) (Nat.le_refl _), r.unread (2*i) (Nat.le_refl _),
      p.unread (2*i+1) (Nat.le_succ _), q.unread (2*i+1) (Nat.le_succ _),
      r.unread (2*i+1) (Nat.le_succ _)]
    exact ih (i+1) (by omega) _ _ _ _ _ _ (p.step lt _) (q.step lt _) (r.step lt _)

theorem soa3FoldLayerLinear_eq_soa3FoldLayer (s : SoA3GF192) (c : GF192Word) :
    soa3FoldLayerLinear s c = soa3FoldLayer s c := by
  let n := soa3Size s / 2
  have h : 2*n ≤ s.l0.size ∧ 2*n ≤ s.l1.size ∧ 2*n ≤ s.l2.size := by
    rw [← Nat.le_min, ← Nat.le_min]
    exact Nat.mul_div_le (soa3Size s) 2
  exact fold_sim s c n 0 n (Nat.zero_add n) s.l0 s.l1 s.l2 _ _ _
    (.start _ n h.1) (.start _ n h.2.1) (.start _ n h.2.2)

/-! ## LCH butterflies, one owned lane at a time -/

/-- Shared inner traversal. The normalized coefficient, Boolean-value and
monic coefficient bases differ only in the two scalar outputs of a pair. -/
abbrev Butterfly := UInt64 → UInt64 → UInt64 × UInt64

@[specialize, expose] def lchLaneWith (op : Butterfly) (stride : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, xs => xs
  | rem+1, i, xs =>
    let j := i + stride
    let p := op (xs.getD i 0) (xs.getD j 0)
    lchLaneWith op stride rem (i+1)
      ((xs.setIfInBounds i p.1).setIfInBounds j p.2)

@[inline, expose] def scaleLane (w v : UInt64) : UInt64 :=
  let p := clmul64Fast w v
  reduce128_0x1b p.1 p.2

theorem scaleLane_eq (w v : UInt64) : scaleLane w v = gf64MulExec w v := by
  rw [scaleLane, clmul64Fast_eq_clmul64]
  rfl

/-- The scalar twiddle acts independently on each limb. The two
directions use exactly one carryless multiplication per butterfly limb. -/
@[inline, expose] def lchLane (fwd : Bool) (w : UInt64) (stride rem i : Nat)
    (xs : Array UInt64) : Array UInt64 :=
  lchLaneWith (fun a b =>
    let v := if fwd then b else a ^^^ b
    let u := a ^^^ scaleLane w v
    (u, if fwd then u ^^^ v else v)) stride rem i xs

private theorem lchLane_sim (fwd : Bool) (w : UInt64) (base stride rem off : Nat)
    (x y z : Array UInt64) :
    soa3LchInnerLoop fwd w base stride rem off x y z =
      ⟨lchLane fwd w stride rem (base + off) x,
       lchLane fwd w stride rem (base + off) y,
       lchLane fwd w stride rem (base + off) z⟩ := by
  induction rem generalizing off x y z with
  | zero => rfl
  | succ rem ih =>
    rw [soa3LchInnerLoop, ih]
    cases fwd <;> simp only [lchLane, lchLaneWith, scaleLane, clmul64Fast_eq_clmul64, Nat.add_assoc,
      Bool.false_eq_true, ↓reduceIte, lchButterflyFwd, lchButterflyInv,
      gf192AddExec, gf192ScaleGF64Exec, gf64MulExec]

@[expose] def lchBlocksLinear (fwd : Bool) (basis : Array UInt64)
    (logN layer stride size : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, _, x, y, z => ⟨x,y,z⟩
  | rem+1, b, x, y, z =>
    let w := lchCosetTwiddle basis layer logN b
    lchBlocksLinear fwd basis logN layer stride size rem (b+1)
      (lchLane fwd w stride stride (b*size) x)
      (lchLane fwd w stride stride (b*size) y)
      (lchLane fwd w stride stride (b*size) z)

private theorem lchBlocks_sim (fwd : Bool) (basis : Array UInt64)
    (logN layer stride size rem b : Nat) (x y z : Array UInt64) :
    lchBlocksLinear fwd basis logN layer stride size rem b x y z =
      soa3LchBlockLoop fwd basis logN layer stride size rem b ⟨x,y,z⟩ := by
  induction rem generalizing b x y z with
  | zero => rfl
  | succ rem ih =>
    rw [lchBlocksLinear, soa3LchBlockLoop]
    simp only [lchLane_sim, Nat.add_zero]
    exact ih _ _ _ _

/-- No outer table or pair of tower elements is retained while writing
the lanes. Each input array passes from one block to the next. -/
@[expose] def soa3LchStageLinear (fwd : Bool) (bases : Array (Array UInt64))
    (logN layer : Nat) (s : SoA3GF192) : SoA3GF192 :=
  let ⟨x,y,z⟩ := s
  let stride := 1 <<< layer
  lchBlocksLinear fwd (bases.getD layer #[]) logN layer stride (stride*2)
    (1 <<< (logN - 1 - layer)) 0 x y z

theorem soa3LchStageLinear_eq_soa3LchStage (fwd : Bool) (bases : Array (Array UInt64))
    (logN layer : Nat) (s : SoA3GF192) :
    soa3LchStageLinear fwd bases logN layer s = soa3LchStage fwd bases logN layer s := by
  cases s
  apply lchBlocks_sim

/-- Reuse a normalized basis table across forward and inverse transforms. -/
@[expose] def soa3TransformLinear (fwd : Bool) (bases : Array (Array UInt64)) (logN : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, s => s
  | rem+1, step, s =>
    let layer := if fwd then logN - 1 - step else step
    soa3TransformLinear fwd bases logN rem (step+1)
      (soa3LchStageLinear fwd bases logN layer s)

theorem soa3TransformLinear_eq (fwd : Bool) (bases : Array (Array UInt64)) (logN rem step : Nat)
    (s : SoA3GF192) :
    soa3TransformLinear fwd bases logN rem step s =
      if fwd then soa3AdditiveNttLoop bases logN rem step s
      else soa3AdditiveInttLoop bases logN rem step s := by
  induction rem generalizing step s with
  | zero => cases fwd <;> rfl
  | succ rem ih =>
    simp only [soa3TransformLinear, soa3LchStageLinear_eq_soa3LchStage, ih,
      soa3AdditiveNttLoop, soa3AdditiveInttLoop]
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte]

/-- LCH evaluation or interpolation, with lane ownership threaded through all stages. -/
@[expose] def soa3AdditiveTransformLinear (fwd : Bool) (logN : Nat) (s : SoA3GF192) : SoA3GF192 :=
  soa3TransformLinear fwd (lchBuildLayerBases logN) logN logN 0 s

theorem soa3AdditiveTransformLinear_eq (fwd : Bool) (logN : Nat) (s : SoA3GF192) :
    soa3AdditiveTransformLinear fwd logN s =
      if fwd then soa3AdditiveNtt logN s else soa3AdditiveIntt logN s :=
  soa3TransformLinear_eq fwd (lchBuildLayerBases logN) logN logN 0 s

end Aurora.Exec

end
