module

public import Aurora.Exec.WhirAlgebra
public import Aurora.Exec.AdditiveEvalFast
import all Aurora.Exec.AdditiveEvalFast
import all Aurora.Prelude.ArrayInduction

/-!
# Additive Reed–Solomon evaluation for the scaled WHIR oracle

The message is a table of Boolean-cube values, in low-variable-first order.
Its univariate lift is `MLE(f)(q₀(X), …, qₘ₋₁(X))`, where the normalized
subspace polynomials have degrees 1, 2, 4, … . This gives degree below 2^m.
The rate parameter is the log₂ expansion, so there are 2^(m+rate) symbols.

The in-domain FFT and individual verifier queries use the same normalized
basis images as the additive transform in FieldsSoA. The DEEP evaluation
uses the subspace recurrence directly in the extension field.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec.Scaled

open Aurora.Exec.FieldsSoA

namespace Lch

-- Shared for all benchmark sizes. The full additive domain is at most 64 bits.
@[expose] def basis : Array (Array UInt64) := lchBuildLayerBases 64

@[expose] def factors : Array UInt64 :=
  Array.ofFn fun j : Fin 63 =>
    let b := (basis.getD j.val #[]).getD (j.val + 1) 0
    gf64InvExec (gf64SqExec b ^^^ b)

@[expose] def deepFrom : Nat → Nat → W → List W
  | 0, _, _ => []
  | n+1, j, z =>
    z :: deepFrom n (j+1)
      (Additive.scalePublic (factors.getD j 0) (gf192AddExec (gf192SqExec z) z))

theorem deepFrom_step (n j : Nat) (z : W) :
    deepFrom (n+1) j z = z :: deepFrom n (j+1)
      (gf192ScaleGF64Exec (factors.getD j 0) (gf192AddExec (gf192SqExec z) z)) := by
  rw [deepFrom, Additive.scalePublic_mul, Additive.scale_mul]

end Lch
open Lch

/-- LCH coordinates of an extension-field abscissa. Starting at q₀(z) = z,
normalize qⱼ² + qⱼ by its value on the next binary basis vector. -/
@[expose] def deepPoint (m : Nat) (z : W) : List W := deepFrom m 0 z

theorem deepPoint_length (m : Nat) (z : W) : (deepPoint m z).length = m := by
  suffices ∀ j z, (deepFrom m j z).length = m from this 0 z
  induction m with
  | zero => intros; rfl
  | succ n ih => intros; rw [deepFrom, List.length_cons, ih]

namespace Lch

@[expose] def twiddle (logN j b : Nat) : UInt64 :=
  lchCosetTwiddle (basis.getD j #[]) j logN b

@[expose] def coordinate (w : UInt64) (i : Nat) : W :=
  if i % 2 = 0 then ⟨w,0,0⟩ else gf192AddExec ⟨w,0,0⟩ gf192One

@[expose] def pointFrom (logN : Nat) : Nat → Nat → Nat → List W
  | 0, _, _ => []
  | n+1, j, i =>
    coordinate (twiddle logN j (i/2)) i :: pointFrom logN n (j+1) (i/2)

end Lch

/-- A single verifier query. Bit j switches the j-th coordinate from w to
w+1, while higher coordinates are constant on each pair of siblings. -/
@[expose] def codePoint (m rate i : Nat) : List W := pointFrom (m+rate) m 0 i

theorem codePoint_length (m rate i : Nat) : (codePoint m rate i).length = m := by
  suffices ∀ logN j i, (pointFrom logN m j i).length = m from this (m+rate) 0 i
  induction m with
  | zero => intros; rfl
  | succ n ih => intros; rw [pointFrom, List.length_cons, ih]

/-- The first coordinate distinguishes a DEEP sample from the entire
code domain as soon as one variable remains. -/
theorem deepPoint_ne_codePoint (m rate i : Nat) (z : W) (hne : z.w2 ≠ 0) :
    deepPoint (m+1) z ≠ codePoint (m+1) rate i := by
  intro he
  have h := congrArg (fun xs : List W => (xs.headD gf192Zero).w2) he
  simp only [deepPoint, deepFrom, codePoint, pointFrom, List.headD_cons, coordinate] at h
  apply hne
  split at h
  · exact h
  · simpa [gf192AddExec, gf192One] using h

namespace Lch

-- Precompute one twiddle per coset, shared by every subtransform on a layer.
@[expose] def prepare {α : Type} (n : Nat) (f : Nat → α) : Prepared α :=
  let xs := Array.ofFn fun i : Fin n => f i.val
  ⟨fun i => if h : i < xs.size then xs[i] else f i⟩

@[expose] def memo {α : Type} (n : Nat) (f : Nat → α) : Nat → α :=
  (prepare n f).read

private theorem memo_eq {α : Type} (n : Nat) (f : Nat → α) : memo n f = f := by
  funext i
  unfold memo prepare
  dsimp only
  split
  · rw [Aurora.Prelude.arrayGetOfFn]
  · rfl

/-- Concrete twiddle arrays keep the native compiler from moving either
layer of tabulation into the per-coordinate reader. -/
@[expose] def twiddleRows (m rate : Nat) : Array (Array UInt64) :=
  Array.ofFn fun j : Fin m => Array.ofFn fun p : Fin (2^(m+rate-(j.val+1))) =>
    twiddle (m+rate) j.val p.val

@[expose] def lookup (logN : Nat) (rows : Array (Array UInt64)) (j p : Nat) : UInt64 :=
  if h : j < rows.size then
    let layer := rows[j]
    if hp : p < layer.size then layer[p] else twiddle logN j p
  else twiddle logN j p

@[expose] def preparePlan (m rate : Nat) : Prepared (Nat → UInt64) :=
  let rows := twiddleRows m rate
  ⟨lookup (m+rate) rows⟩

@[expose] def plan (m rate : Nat) : Nat → Nat → UInt64 := (preparePlan m rate).read

private theorem plan_eq (m rate : Nat) : plan m rate = twiddle (m+rate) := by
  funext j p
  simp only [plan, preparePlan, lookup, twiddleRows, Array.size_ofFn]
  split
  · simp only [Aurora.Prelude.arrayGetOfFn, Array.size_ofFn]
    split <;> rfl
  · rfl

-- WHIR starts with Boolean values (a,b), so the slope is a+b.
-- Fuse this change of basis with the normalized LCH butterfly.
open FieldsSoA.Additive.Linear

@[inline, expose] def booleanPair (w : UInt64) : Butterfly := fun a b =>
  let d := a ^^^ b
  let u := a ^^^ scaleLane w d
  (u, u ^^^ d)

private theorem scale_eq (w : UInt64) (d : W) :
    gf192ScaleGF64Exec w d = gf192MulExec ⟨w,0,0⟩ d := by
  apply gf192_eq_of_toSyntax
  rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax]
  rfl

private theorem next_mix (w a b : W) :
    gf192AddExec (mix w a b) (gf192AddExec a b) = mix (gf192AddExec w gf192One) a b := by
  let C := gf192RingModel
  let d := C.add a b
  change C.add (C.add a (C.mul w d)) d = C.add a (C.mul (C.add w C.one) d)
  rw [C.right_distrib, C.one_mul, C.add_assoc]

private theorem booleanPair_eq (w : UInt64) (a b : W) :
    liftPair (booleanPair w) a b =
      (mix ⟨w,0,0⟩ a b, mix (gf192AddExec ⟨w,0,0⟩ gf192One) a b) := by
  rw [← next_mix]
  simp only [mix, ← scale_eq, gf192ScaleGF64Exec, gf192AddExec, liftPair, booleanPair,
    scaleLane_eq]

private theorem fill_shape (f : Tab) (n i : Nat) (a b c : Array UInt64)
    (sa : a.size = i) (sb : b.size = i) (sc : c.size = i) :
    Shape (fill f n i a b c) (i+n) := by
  induction n generalizing i a b c with
  | zero => exact ⟨sa,sb,sc⟩
  | succ n ih =>
    rw [fill, show i + (n+1) = i+1+n by omega]
    exact ih _ _ _ _ (by simp [sa]) (by simp [sb]) (by simp [sc])

private theorem seed_shape (n : Nat) (f : Tab) : Shape (tabulate n f) n := by
  unfold tabulate
  simpa only [Nat.zero_add] using fill_shape f n 0 (Array.emptyWithCapacity n)
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) rfl rfl rfl

/-- A single standalone merge uses the same packed layout as the full FFT. -/
@[expose] def mergeBuffer (half : Nat) (ws : Nat → UInt64) (a b : Tab) : Prepared W :=
  let input := tabulate (half*2) fun i => if i%2 = 0 then a (i/2) else b (i/2)
  ⟨soa3Get (stage (fun q => booleanPair (ws q)) 1 half input)⟩

@[expose] def pairMerge (half : Nat) (ws : Nat → UInt64) (a b : Tab) : Tab :=
  (mergeBuffer half ws a b).read

/-- At depth j the low bits select one of s columns. All columns share the
same twiddles. Replicate the message for the rate expansion once, then
thread the three lanes back through one whole-domain stage per variable. -/
@[expose] def layers (ws : Nat → Nat → UInt64) (rate : Nat) (f : Tab) :
    Nat → Nat → Nat → SoA3GF192
  | 0, _, s => tabulate (s*2^rate) fun i => f (i%s)
  | n+1, j, s =>
    let child := layers ws rate f n (j+1) (2*s)
    stage (fun q => booleanPair (ws j q)) s (2^(n+rate)) child

private theorem layers_shape (ws : Nat → Nat → UInt64) (rate : Nat) (f : Tab)
    (n j s : Nat) : Shape (layers ws rate f n j s) (s*2^(n+rate)) := by
  induction n generalizing j s with
  | zero => rw [layers, Nat.zero_add]; exact seed_shape _ _
  | succ n ih =>
    rw [layers, Nat.succ_add, stride_step]
    exact shape_stage _ _ _ _ _ (ih _ _)

/-- A block of 2^(n+rate) consecutive values on an aligned coset is closed
under all n butterfly stages. Each shift halves when moving to a child. -/
private theorem layers_get (ws : Nat → Nat → UInt64) (logN rate n j s i u block : Nat) (f : Tab)
    (hw : ∀ l < n, ∀ q, ws (j+l) q = twiddle logN (j+l) (q + 2^(n+rate-(l+1))*block))
    (hi : i < 2^(n+rate)) (hu : u < s) :
    soa3Get (layers ws rate f n j s) (s*i+u) =
      mle (pointFrom logN n j (i+2^(n+rate)*block)) (fun t => f (s*t+u)) := by
  induction n generalizing j s i u with
  | zero =>
    rw [Nat.zero_add] at hi
    rw [layers, tabulate_get _ _ _ (seed_lt hu hi), seed_mod _ hu, pointFrom, mle]
    simp only [Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    have lt : i/2 < 2^(n+rate) := by rw [Nat.succ_add, Nat.pow_succ] at hi; omega
    have next (l : Nat) (hl : l < n) (q : Nat) :
        ws (j+1+l) q = twiddle logN (j+1+l) (q + 2^(n+rate-(l+1))*block) := by
      simpa only [show j+(l+1) = j+1+l by omega,
        show n+1+rate-(l+1+1) = n+rate-(l+1) by omega] using hw (l+1) (by omega) q
    have here : ws j (i/2) = twiddle logN j (i/2 + 2^(n+rate)*block) := by
      simpa only [Nat.add_zero, show n+1+rate-(0+1) = n+rate by omega] using
        hw 0 (by omega) (i/2)
    have sh : 2^(n+1+rate)*block = 2*(2^(n+rate)*block) := by
      rw [Nat.succ_add, Nat.pow_succ', Nat.mul_assoc]
    rw [layers, stage_get _ _ _ _ _ _ lt hu (layers_shape _ _ _ _ _ _)]
    dsimp only
    rw [ih _ _ _ _ next lt (show u < 2*s by omega),
      ih _ _ _ _ next lt (show u+s < 2*s by omega), here, booleanPair_eq, pointFrom,
      mle, coordinate, sh, show (i + 2*(2^(n+rate)*block))/2 = i/2 + 2^(n+rate)*block by omega,
      show (i + 2*(2^(n+rate)*block))%2 = i%2 by omega]
    simp only [Nat.mul_succ, ← Nat.mul_assoc s 2, Nat.mul_comm s 2,
      Nat.add_right_comm (2*s*_) s u, ← Nat.add_assoc]
    split <;> rfl

/-- A data result keeps the completed buffer shared between all queries. -/
@[expose] def fftBuffer (ws : Nat → Nat → UInt64) (rate n j : Nat) (f : Tab) : Prepared W :=
  if n = 0 then let x := f 0; ⟨fun _ => x⟩ else ⟨soa3Get (layers ws rate f n j 1)⟩

@[expose] def fft (ws : Nat → Nat → UInt64) (rate n j : Nat) (f : Tab) : Tab :=
  (fftBuffer ws rate n j f).read

private theorem fft_eq (logN rate n j : Nat) (f : Tab) (i : Nat) (hi : i < 2^(n+rate)) :
    fft (twiddle logN) rate n j f i = mle (pointFrom logN n j i) f := by
  unfold fft fftBuffer
  split
  · subst n; rfl
  · simpa only [Nat.one_mul, Nat.add_zero, Nat.mul_zero] using
      layers_get (twiddle logN) logN rate n j 1 i 0 0 f
        (by simp) hi (by decide)

/-- A shared table of twiddles and a column encoder. -/
structure Encoder where
  column : Tab → Prepared W

/-- Specification: read the upper half of the next larger FFT domain. -/
@[expose] def cosetPlan (n rate : Nat) : Encoder :=
  let ws := preparePlan n (rate+1)
  ⟨fun f =>
    let col := fftBuffer ws.read (rate+1) n 0 f
    ⟨fun i => col.read (i + 2^(n+rate))⟩⟩

/-- The concrete row arrays prevent arity expansion from moving preparation
inside the scalar lookup in generated code. -/
@[expose] def upperRows (n rate : Nat) : Array (Array UInt64) :=
  Array.ofFn fun j : Fin n =>
    let width := 2^(n+rate-(j.val+1))
    Array.ofFn fun q : Fin width => twiddle (n+(rate+1)) j.val (q.val+width)

@[expose] def upperTwiddles (n rate : Nat) : Prepared (Nat → UInt64) :=
  let rows := upperRows n rate
  ⟨fun j q => if h : j < rows.size then
    let row := rows[j]
    if hq : q < row.size then row[q]
    else twiddle (n+(rate+1)) j (q+row.size)
  else twiddle (n+(rate+1)) j (q + 2^(n+rate-(j+1)))⟩

/-- Prepare only twiddles in the shifted domain, and only materialize the
symbols the oracle authenticates. -/
@[expose] def upperPlan (n rate : Nat) : Encoder :=
  let ws := upperTwiddles n rate
  ⟨fftBuffer ws.read rate n 0⟩

private theorem upperTwiddles_get (n rate j q : Nat) :
    (upperTwiddles n rate).read j q =
      twiddle (n+(rate+1)) j (q + 2^(n+rate-(j+1))) := by
  simp [upperTwiddles, upperRows]

private theorem zero_after (a : SoA3GF192) (n : Nat) (shape : Shape a n)
    (i : Nat) (hi : n ≤ i) : soa3Get a i = gf192Zero := by
  simp [soa3Get, Array.getD, shape.1, shape.2.1, shape.2.2, Nat.not_lt.mpr hi, gf192Zero]

private theorem upper_column (n rate : Nat) (f : Tab) (i : Nat) :
    ((cosetPlan n rate).column f).read i = ((upperPlan n rate).column f).read i := by
  by_cases hn : n = 0
  · simp [cosetPlan, upperPlan, fftBuffer, hn]
  by_cases hi : i < 2^(n+rate)
  · change fft (plan n (rate+1)) (rate+1) n 0 f (i+2^(n+rate)) = _
    rw [plan_eq, fft_eq _ _ _ _ _ _ (by rw [← Nat.add_assoc, Nat.pow_succ]; omega)]
    simp only [upperPlan, fftBuffer, hn, ↓reduceIte]
    symm
    simpa only [Nat.one_mul, Nat.add_zero, Nat.mul_one] using
      layers_get (upperTwiddles n rate).read (n+(rate+1)) rate n 0 1 i 0 1 f
        (by simp [upperTwiddles_get]) hi (by decide)
  · simp only [cosetPlan, upperPlan, fftBuffer, hn, ↓reduceIte]
    rw [zero_after _ _ (layers_shape _ _ _ _ _ _) _ (by
      rw [Nat.one_mul, ← Nat.add_assoc, Nat.pow_succ]; omega),
      zero_after _ _ (layers_shape _ _ _ _ _ _) _ (by rw [Nat.one_mul]; omega)]

@[csimp] theorem cosetPlan_eq : cosetPlan = upperPlan := by
  funext n rate
  exact congrArg Encoder.mk (funext fun f => congrArg Prepared.mk (funext (upper_column n rate f)))

end Lch

/-- Materialize the additive codeword once, retaining only the output SoA.
The values are arbitrary outside the codeword, so queries must be in range. -/
@[expose] def encode (m rate : Nat) (f : Tab) : Tab := fft (plan m rate) rate m 0 f

/-- Every authenticated symbol equals the specified multilinear evaluation. -/
theorem encode_eq (m rate : Nat) (f : Tab) (i : Nat) (hi : i < 2^(m+rate)) :
    encode m rate f i = mle (codePoint m rate i) f := by
  rw [encode, plan_eq, codePoint, fft_eq _ _ _ _ _ _ hi]

end Aurora.Exec.Scaled

end
