module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedRound

/-!
# A cubic round for weighted rank-one constraints

Interpolate the four columns separately before taking the residual. The
product of the interpolants can differ from the interpolated product even
when every Boolean row is valid. The receiver reconstructs the omitted
linear coefficient after adding the independent mask polynomial.
-/

public section

namespace Aurora.Proof.ProvableCircuit

open Aurora.Proof.MBP Aurora.Proof.FoldCore Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout

variable {R : Type} (C : CommRingModel R) {m : Nat}

/-- The constant, quadratic and cubic coefficients, in wire order. -/
abbrev Words (R : Type) := R × R × R

@[expose] def decode (s : R) (u : Words R) : R → R :=
  evalCubic C u.1 (reconstructG1 C s u.1 u.2.1 u.2.2) u.2.1 u.2.2

@[expose] def plus (u v : Words R) : Words R :=
  (C.add u.1 v.1, C.add u.2.1 v.2.1, C.add u.2.2 v.2.2)

theorem decode_degree (s : R) (u : Words R) : DegreeAtMost C 3 (decode C s u) :=
  deg_three C _ _ _ _

theorem decode_sum (s : R) (u : Words R) :
    C.add (decode C s u C.zero) (decode C s u C.one) = s :=
  gruen_omit_g1_reconstruct_exact C s u.1 u.2.1 u.2.2

private theorem linear_add (s t : R) (u v : Words R) :
    reconstructG1 C (C.add s t) (C.add u.1 v.1) (C.add u.2.1 v.2.1) (C.add u.2.2 v.2.2) =
      C.add (reconstructG1 C s u.1 u.2.1 u.2.2) (reconstructG1 C t v.1 v.2.1 v.2.2) := by
  dsimp only [reconstructG1]
  rw [C.add_four_interchange u.1 u.1 v.1 v.1,
    C.add_four_interchange u.2.1 u.2.2 v.2.1 v.2.2,
    C.add_four_interchange (C.add u.1 u.1), C.ringNeg_add_distrib, C.add_four_interchange s]

/-- A mask has its own running sum, initially zero. Even in characteristic
two the sum of the compressed messages decodes to the sum of the evaluations. -/
theorem decode_add (s t : R) (u v : Words R) (x : R) :
    decode C (C.add s t) (plus C u v) x = C.add (decode C s u x) (decode C t v x) := by
  dsimp only [decode, plus]
  rw [linear_add]
  dsimp only [evalCubic]
  rw [C.right_distrib, C.right_distrib, C.right_distrib,
    C.add_four_interchange (C.mul u.2.1 _),
    C.add_four_interchange (C.mul (reconstructG1 C s _ _ _) _),
    C.add_four_interchange u.1]

/-- Public equality weight and the three affine gate columns. -/
structure Columns (R : Type) (m : Nat) where
  w : Table R m
  l : Table R m
  r : Table R m
  o : Table R m

@[expose] def total (f : Columns R m) : R :=
  cubeSum1 C (fun y => C.mul (f.w y) (C.ringSub (C.mul (f.l y) (f.r y)) (f.o y)))

@[expose] def bindCols (f : Columns R (m+1)) (x : R) : Columns R m :=
  ⟨bindFirst C f.w x, bindFirst C f.l x, bindFirst C f.r x, bindFirst C f.o x⟩

/-- Each column is given by its left endpoint and its difference. Only
the slope of the residual is needed to compute the quadratic word. -/
@[inline, expose] def rowWords (w dw l dl r dr o do' : R) : Words R :=
  let q0 := C.ringSub (C.mul l r) o
  let q1 := C.ringSub (C.add (C.mul l dr) (C.mul dl r)) do'
  let q2 := C.mul dl dr
  (C.mul w q0, C.add (C.mul w q2) (C.mul dw q1), C.mul dw q2)

/-- Sum all three words in a single traversal of the remaining variables. -/
@[expose] def sumWords : {n : Nat} → ((Fin n → Bool) → Words R) → Words R
  | 0, g => g emptyFinVec
  | _ + 1, g => plus C (sumWords (fun y => g (consFin false y)))
      (sumWords (fun y => g (consFin true y)))

@[expose] def honestWords (f : Columns R (m+1)) : Words R :=
  sumWords C fun y =>
    let z := consFin false y
    rowWords C (f.w z) (slope C f.w y) (f.l z) (slope C f.l y)
      (f.r z) (slope C f.r y) (f.o z) (slope C f.o y)

/-! ## Array implementation of the cubic sender

The proof-facing view reads each column at its little-endian Boolean index.
Only the initial materialization constructs Boolean arguments. Subsequent
rounds use contiguous integer indices for both the message and the fold. -/

structure ColumnArrays (R : Type) where
  w : Array R
  l : Array R
  r : Array R
  o : Array R

namespace ColumnArrays

@[expose] def packOne (f : Table R m) : Array R :=
  Array.ofFn fun i : Fin (2^m) => f (fun j => testBitNat i.val j.val)

@[expose] def pack (f : Columns R m) : ColumnArrays R :=
  ⟨packOne f.w, packOne f.l, packOne f.r, packOne f.o⟩

@[expose] def read (m : Nat) (a : Array R) : Table R m :=
  fun y => a.getD (toNatBits y) C.zero

@[expose] def view (m : Nat) (a : ColumnArrays R) : Columns R m :=
  ⟨read C m a.w, read C m a.l, read C m a.r, read C m a.o⟩

private theorem read_packOne (f : Table R m) : read C m (packOne f) = f := by
  funext y
  simp only [read, packOne, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    toNatBits_lt_two_pow, ↓reduceDIte, Option.getD_some,
    testBitNat_toNatBits, Fin.isLt]

theorem view_pack (f : Columns R m) : view C m (pack f) = f := by
  cases f
  simp only [view, pack, read_packOne]

end ColumnArrays

private theorem index_even (y : Fin m → Bool) :
    toNatBits (consFin false y) = 2 * toNatBits y :=
  Nat.zero_add (2 * toNatBits y)

private theorem index_odd (y : Fin m → Bool) :
    toNatBits (consFin true y) = 2 * toNatBits y + 1 :=
  Nat.add_comm 1 (2 * toNatBits y)

/-- Interpolate each adjacent pair once, keeping only the smaller arrays. -/
@[expose] def bindColsArray (m : Nat) (a : ColumnArrays R) (x : R) : ColumnArrays R :=
  let fold := fun t => bindPairs C (2^m) t x
  ⟨fold a.w, fold a.l, fold a.r, fold a.o⟩

private theorem read_bindPairs (m : Nat) (a : Array R) (x : R) :
    ColumnArrays.read C m (bindPairs C (2^m) a x) =
      bindFirst C (ColumnArrays.read C (m+1) a) x := by
  funext y
  rw [affine]
  simp only [slope, ColumnArrays.read,
    bindPairs_get C (2^m) a x (toNatBits y) (toNatBits_lt_two_pow y),
    index_even, index_odd]

theorem view_bindColsArray (m : Nat) (a : ColumnArrays R) (x : R) :
    ColumnArrays.view C m (bindColsArray C m a x) =
      bindCols C (ColumnArrays.view C (m+1) a) x := by
  simp only [ColumnArrays.view, bindColsArray, bindCols, read_bindPairs]

/-- Group consecutive rows, reducing all three coefficients together.
There are 2^m leaf calls and only m levels of pending additions. -/
@[expose] def sumAdjacentWords : Nat → (Nat → Words R) → Words R
  | 0, g => g 0
  | m+1, g => sumAdjacentWords m (fun i => plus C (g (2*i)) (g (2*i+1)))

private theorem sumWords_plus (f g : (Fin m → Bool) → Words R) :
    sumWords C (fun y => plus C (f y) (g y)) = plus C (sumWords C f) (sumWords C g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumWords, ih]
    exact Prod.ext (C.add_four_interchange _ _ _ _)
      (Prod.ext (C.add_four_interchange _ _ _ _) (C.add_four_interchange _ _ _ _))

private theorem sumAdjacentWords_eq (m : Nat) (g : Nat → Words R) :
    sumAdjacentWords C m g = sumWords C (fun y : Fin m → Bool => g (toNatBits y)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    simp only [sumAdjacentWords, ih, sumWords, sumWords_plus, index_even, index_odd]

@[expose] def honestWordsArray (m : Nat) (a : ColumnArrays R) : Words R :=
  sumAdjacentWords C m fun i =>
    let j := 2*i
    let w := a.w.getD j C.zero
    let l := a.l.getD j C.zero
    let r := a.r.getD j C.zero
    let o := a.o.getD j C.zero
    rowWords C w (C.ringSub (a.w.getD (j+1) C.zero) w)
      l (C.ringSub (a.l.getD (j+1) C.zero) l)
      r (C.ringSub (a.r.getD (j+1) C.zero) r)
      o (C.ringSub (a.o.getD (j+1) C.zero) o)

theorem honestWordsArray_eq (m : Nat) (a : ColumnArrays R) :
    honestWordsArray C m a = honestWords C (ColumnArrays.view C (m+1) a) := by
  simp only [honestWordsArray, sumAdjacentWords_eq, honestWords, slope,
    ColumnArrays.view, ColumnArrays.read, index_even, index_odd]

private theorem decode_sumWords (s : Table R m) (u : (Fin m → Bool) → Words R) (x : R) :
    decode C (cubeSum1 C s) (sumWords C u) x = cubeSum1 C (fun y => decode C (s y) (u y) x) := by
  induction m with
  | zero => rfl
  | succ n ih => rw [cubeSum1, sumWords, decode_add, ih, ih]; rfl

private theorem residual_affine (l dl r dr o do' x : R) :
    C.ringSub (C.mul (C.add l (C.mul dl x)) (C.add r (C.mul dr x))) (C.add o (C.mul do' x)) =
      C.add (C.ringSub (C.mul l r) o) (C.add
        (C.mul (C.ringSub (C.add (C.mul l dr) (C.mul dl r)) do') x)
        (C.mul (C.mul dl dr) (C.mul x x))) := by
  dsimp only [Aurora.Prelude.CommRingModel.ringSub]
  rw [product_affine, C.ringNeg_add_distrib, ← C.ringMul_neg_left,
    C.add_four_interchange, C.add_assoc (C.mul _ x) (C.mul _ (C.mul x x)),
    C.add_comm (C.mul _ (C.mul x x)), ← C.add_assoc (C.mul _ x) (C.mul (C.neg _) x),
    ← C.right_distrib]

private theorem times_weight (w dw a b c x : R) :
    C.mul (C.add w (C.mul dw x)) (C.add a (C.add (C.mul b x) (C.mul c (C.mul x x)))) =
    evalCubic C (C.mul w a) (C.add (C.mul w b) (C.mul dw a))
      (C.add (C.mul w c) (C.mul dw b)) (C.mul dw c) x := by
  dsimp only [evalCubic]
  rw [C.right_distrib, C.left_distrib w, C.left_distrib w,
    C.left_distrib (C.mul dw x), C.left_distrib (C.mul dw x),
    ← C.mul_assoc w b, ← C.mul_assoc w c,
    C.mul_assoc dw x a, C.mul_comm x a, ← C.mul_assoc dw a,
    C.mul_four_interchange dw x b x, C.mul_four_interchange dw x c _,
    C.right_distrib, C.right_distrib, C.mul_assoc x x x,
    C.add_assoc (C.mul w a), C.add_four_interchange (C.mul _ x),
    ← C.add_assoc (C.mul _ (C.mul x x))]

private theorem decode_row (w dw l dl r dr o do' x : R) :
    let p := fun z => C.mul (C.add w (C.mul dw z))
      (C.ringSub (C.mul (C.add l (C.mul dl z)) (C.add r (C.mul dr z))) (C.add o (C.mul do' z)))
    decode C (C.add (p C.zero) (p C.one)) (rowWords C w dw l dl r dr o do') x = p x := by
  dsimp only [decode, rowWords]
  simp only [residual_affine, times_weight]
  rw [gruen_reconstructG1_unique C _ _ _ _ _ rfl]

/-- The decoded message at every challenge is exactly the new weighted
gate sum. No division, field law or restrictions on the witness are needed. -/
theorem decode_honest (f : Columns R (m+1)) (x : R) :
    decode C (total C f) (honestWords C f) x = total C (bindCols C f x) := by
  let row := fun z y => C.mul (bindFirst C f.w z y)
    (C.ringSub (C.mul (bindFirst C f.l z y) (bindFirst C f.r z y)) (bindFirst C f.o z y))
  have h : total C f = cubeSum1 C (fun y => C.add (row C.zero y) (row C.one y)) := by
    simp only [row, cube_add, bind_zero, bind_one]
    rfl
  rw [h, honestWords, decode_sumWords]
  apply congrArg (cubeSum1 C)
  funext y
  simp only [row, bindCols, affine]
  exact decode_row C _ _ _ _ _ _ _ _ x

/-- Both Boolean products are correct, but the cubic is nonzero off the
cube. An independent compressed mask adds one at the test challenge. -/
theorem cubic_round_witness :
    let f : Columns Int 1 :=
      ⟨fun y => if y 0 then 4 else 1, fun y => if y 0 then 3 else 2,
       fun y => if y 0 then 7 else 5, fun y => if y 0 then 21 else 10⟩
    let u := honestWords intRingModel f
    total intRingModel f = 0 ∧ u = (0, -4, 6) ∧
      total intRingModel (bindCols intRingModel f 2) = 28 ∧
      decode intRingModel 0 (plus intRingModel u (3, -1, 2)) 2 = 29 ∧
      DegreeAtMost intRingModel 3 (decode intRingModel 0 u) :=
  ⟨rfl, rfl, rfl, rfl, decode_degree intRingModel _ _⟩

end Aurora.Proof.ProvableCircuit
