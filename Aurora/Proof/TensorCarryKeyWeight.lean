module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedLayout
import all Aurora.Proof.JaggedLayout
public import Init.Data.Nat.Fold
public import Aurora.Exec.FieldsSoA.GF384Tower
public import Aurora.Proof.VirtualReduction

/-!
# Tensor weights on a strided progression

Splitting the summation index as `t = d + 2*i` gives two outgoing edges.
After processing the first j bits, each residual offset is its original
quotient by 2^j plus a carry in [0, stride]. The residual length is the
original quotient plus a bit recording whether the discarded index prefix
was below the discarded count prefix. At width zero every surviving
index contributes one, including multiple wraps of the address space.

The sparse suffix contraction and the dense scheduled MBP share the
same transitions. The executable path tabulates one row per level.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.TensorCarryKeyWeight

open Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.JaggedLayout

universe u
variable {R : Type u} (C : CommRingModel R)

/-- Low k bits, little endian. -/
@[expose] def bits (k n : Nat) : Fin k → Bool := fun i => n.testBit i.val

@[expose] def monomial : {k : Nat} → (Fin k → R) → (Fin k → Bool) → R
  | 0, _, _ => C.one
  | _+1, x, b =>
    C.mul (if headFin b then headFin x else C.one) (monomial (tailFin x) (tailFin b))

@[expose] def tensorBasis (mono : Bool) {k : Nat} (x : Fin k → R) (b : Fin k → Bool) : R :=
  if mono then monomial C x b else eqBasis C x b

@[expose] def term (mono : Bool) {k : Nat} (x y : Fin k → R) (off base s₁ s₂ t : Nat) : R :=
  C.mul (tensorBasis C mono x (bits k (off + t*s₁))) (eqBasis C y (bits k (base + t*s₂)))

/-- Direct sum, counting every occurrence, even at repeated addresses. -/
@[expose] def progressionMLE {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) : R :=
  sumRange C (term C mono x y off base s₁ s₂) count

/-- Keep the direct evaluator stack bounded for differential measurements. -/
@[expose] def progressionFold {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) : R :=
  count.fold (fun t _ acc => C.add acc (term C mono x y off base s₁ s₂ t)) C.zero

@[csimp] theorem progressionMLE_csimp : @progressionMLE = @progressionFold := by
  funext R C k x y off base count s₁ s₂ mono
  unfold progressionMLE progressionFold
  induction count with
  | zero => rw [Nat.fold_zero, sumRange]
  | succ n ih => rw [Nat.fold_succ, sumRange, ih]

/-- Boolean matrix of the progression. In equality mode this counts hits
at an address pair. In monomial mode the first address is a subset mask. -/
@[expose] def progressionMatrix (k off base count s₁ s₂ : Nat) (mono : Bool := false)
    (x y : Fin k → Bool) : R :=
  progressionMLE C (C.ofBoolVec x) (C.ofBoolVec y) off base count s₁ s₂ mono

private theorem sumParity (f : Nat → R) (n : Nat) :
    sumRange C f n =
      C.add (sumRange C (fun i => f (2*i)) ((n+1)/2))
        (sumRange C (fun i => f (1+2*i)) (n/2)) := by
  induction n with
  | zero => exact (C.zero_add _).symm
  | succ n ih =>
    rw [sumRange, ih]
    by_cases h : n%2 = 0
    · rw [show (n.succ+1)/2 = (n+1)/2 + 1 by omega, sumRange,
        show 2*((n+1)/2) = n by omega, show n.succ/2 = n/2 by omega]
      rw [C.add_assoc, C.add_assoc, C.add_comm _ (f n)]
    · rw [show (n.succ+1)/2 = (n+1)/2 by omega,
        show n.succ/2 = n/2 + 1 by omega]
      conv => rhs; rhs; rw [sumRange]
      rw [show 1+2*(n/2) = n by omega, C.add_assoc]

private theorem scaleSum (a : R) (f : Nat → R) (n : Nat) :
    C.mul a (sumRange C f n) = sumRange C (fun i => C.mul a (f i)) n := by
  induction n with
  | zero => exact C.mul_zero _
  | succ n ih => rw [sumRange, C.left_distrib, ih, sumRange]

/-- Multiplicity at the empty suffix. Binary doubling takes only additions,
even for lengths exceeding the whole address space. -/
@[expose] def ones (n : Nat) : R :=
  if n = 0 then C.zero else
    let a := ones (n / 2)
    let twice := C.add a a
    if n%2 = 0 then twice else C.add twice C.one
termination_by n
decreasing_by omega

private theorem ones_eq (n : Nat) : ones C n = sumRange C (fun _ => C.one) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ones]
    split
    · subst n; rfl
    · rw [ih (n/2) (by omega)]
      conv => rhs; rw [sumParity]
      by_cases e : n % 2 = 0
      · rw [ite_eq_left e, show (n+1)/2 = n/2 by omega]
      · rw [ite_eq_right e, show (n+1)/2 = n/2 + 1 by omega, sumRange, C.add_assoc, C.add_assoc,
          C.add_comm _ C.one]

@[inline, expose] def digitWeight (mono : Bool) (x : R) (a : Bool) : R :=
  if mono then (if a then x else C.one) else C.eq1 x a

@[inline, expose] def edgeWeight (mono : Bool) (x y : R) (a b : Nat) : R :=
  C.mul (digitWeight C mono x (a.testBit 0)) (C.eq1 y (b.testBit 0))

private theorem bits_tail (k n : Nat) :
    tailFin (bits (k+1) n) = bits k (n/2) := by
  funext i
  exact Nat.testBit_succ n i.val

private theorem tensor_step {k : Nat} (mono : Bool) (x : Fin (k+1) → R) (a : Nat) :
    tensorBasis C mono x (bits (k+1) a) =
      C.mul (digitWeight C mono (headFin x) (a.testBit 0))
        (tensorBasis C mono (tailFin x) (bits k (a/2))) := by
  cases mono <;> simp only [tensorBasis, Bool.false_eq_true, ↓reduceIte, monomial, eqBasis,
    bits_tail, digitWeight] <;> rfl

private theorem term_digit {k : Nat} (mono : Bool) (x y : Fin (k+1) → R)
    (off base s₁ s₂ d i : Nat) :
    term C mono x y off base s₁ s₂ (d + 2*i) =
      C.mul (edgeWeight C mono (headFin x) (headFin y) (off + d*s₁) (base + d*s₂))
        (term C mono (tailFin x) (tailFin y) ((off + d*s₁)/2) ((base + d*s₂)/2) s₁ s₂ i) := by
  have low (o s : Nat) :
      (o + (d + 2*i)*s).testBit 0 = (o + d*s).testBit 0 := by
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.add_mul, Nat.mul_assoc,
      show (o + (d*s + 2*(i*s)))%2 = (o + d*s)%2 by omega]
  have high (o s : Nat) : (o + (d + 2*i)*s)/2 = (o+d*s)/2 + i*s := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  unfold term edgeWeight
  rw [tensor_step, eqBasis, bits_tail, high, high, low, C.mul_four_interchange]
  change C.mul (C.mul _ (C.eq1 _ ((base+(d+2*i)*s₂).testBit 0))) _ = _
  rw [low]

private theorem progression_step {k : Nat} (mono : Bool) (x y : Fin (k+1) → R)
    (off base count s₁ s₂ : Nat) :
    progressionMLE C x y off base count s₁ s₂ mono =
      C.add
        (C.mul (edgeWeight C mono (headFin x) (headFin y) off base)
          (progressionMLE C (tailFin x) (tailFin y) (off/2) (base/2) ((count+1)/2) s₁ s₂ mono))
        (C.mul (edgeWeight C mono (headFin x) (headFin y) (off+s₁) (base+s₂))
          (progressionMLE C (tailFin x) (tailFin y) ((off+s₁)/2) ((base+s₂)/2)
            (count/2) s₁ s₂ mono)) := by
  unfold progressionMLE
  rw [sumParity, scaleSum, scaleSum]
  congr 1
  · apply sumRange_congr
    intro i _
    simpa only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] using
      term_digit C mono x y off base s₁ s₂ 0 i
  · apply sumRange_congr
    intro i _
    simpa only [Nat.one_mul] using term_digit C mono x y off base s₁ s₂ 1 i


/-- Width for the two independent carries and the strict-prefix comparison. -/
abbrev width (s₁ s₂ : Nat) := (s₁+1)*(s₂+1)*2

@[inline, expose] def pack {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨i.val*n + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt)⟩

private theorem unpack_pack {m n : Nat} (h : 0 < n) (i : Fin m) (j : Fin n) :
    unkronIdx h (pack i j) = (i,j) := by
  apply Prod.ext
  · apply Fin.ext
    change (i.val*n + j.val)/n = i.val
    rw [Nat.add_comm, Nat.add_mul_div_right j.val i.val h, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · apply Fin.ext
    change (i.val*n + j.val)%n = j.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

variable {s₁ s₂ : Nat}

@[inline, expose] def encode (a : Fin (s₁+1)) (b : Fin (s₂+1)) (lt : Fin 2) : Fin (width s₁ s₂) :=
  pack (pack a b) lt

@[inline, expose] def decode (q : Fin (width s₁ s₂)) : Fin (s₁+1) × Fin (s₂+1) × Fin 2 :=
  let outer := unkronIdx (by decide : 0 < 2) q
  let inner := unkronIdx (Nat.zero_lt_succ s₂) outer.1
  (inner.1, inner.2, outer.2)

private theorem decode_encode (a : Fin (s₁+1)) (b : Fin (s₂+1)) (lt : Fin 2) :
    decode (encode a b lt) = (a,b,lt) := by
  simp only [encode, decode, unpack_pack]

/-- Choose the low digit of t. The carry is relative to the next offset
quotient, never relative to the full absolute address. -/
@[inline, expose] def carry {s : Nat} (off : Nat) (a : Fin (s+1)) (d : Bool) : Fin (s+1) :=
  ⟨(off + a.val + (if d then s else 0))/2 - off/2, by split <;> omega⟩

@[inline, expose] def boundBit (count : Nat) (lt : Fin 2) (d : Bool) : Fin 2 :=
  ⟨(count + lt.val + (if d then 0 else 1))/2 - count/2, by split <;> omega⟩

@[inline, expose] def target (off base count : Nat) (q : Fin (width s₁ s₂)) (d : Bool) :
    Fin (width s₁ s₂) :=
  let (a,b,lt) := decode q
  encode (carry off a d) (carry base b d) (boundBit count lt d)

@[inline, expose] def weight (mono : Bool) (x y : R) (off base : Nat)
    (q : Fin (width s₁ s₂)) (d : Bool) : R :=
  let (a,b,_) := decode q
  edgeWeight C mono x y (off + a.val + (if d then s₁ else 0))
    (base + b.val + (if d then s₂ else 0))

@[inline, expose] def contract (mono : Bool) (x y : R) (off base count : Nat)
    (v : Fin (width s₁ s₂) → R) (q : Fin (width s₁ s₂)) : R :=
  C.add (C.mul (weight C mono x y off base q false) (v (target off base count q false)))
        (C.mul (weight C mono x y off base q true) (v (target off base count q true)))

@[inline, expose] def finish (count : Nat) (q : Fin (width s₁ s₂)) : R :=
  ones C (count + (decode q).2.2.val)

/-- A materialized suffix row. The recursive call is outside the state loop,
so each level performs four products per state irrespective of count. -/
@[expose] def suffix (s₁ s₂ : Nat) (mono : Bool) :
    {k : Nat} → (Fin k → R) → (Fin k → R) → Nat → Nat → Nat → Array R
  | 0, _, _, _, _, count => Array.ofFn (finish (s₁ := s₁) (s₂ := s₂) C count)
  | _+1, x, y, off, base, count =>
    let v := suffix s₁ s₂ mono (tailFin x) (tailFin y) (off/2) (base/2) (count/2)
    Array.ofFn (contract (s₁ := s₁) (s₂ := s₂) C mono (headFin x) (headFin y)
      off base count (arrayRow C v))

/-- Preserve the original coordinate functions in compiled code. Repeated
`tailFin` closures would otherwise add O(k²) index arithmetic. -/
@[expose] def suffixAt (s₁ s₂ : Nat) (mono : Bool) {n : Nat} (x y : Fin n → R) :
    (k start : Nat) → start+k ≤ n → Nat → Nat → Nat → Array R
  | 0, _, _, _, _, count => Array.ofFn (finish (s₁ := s₁) (s₂ := s₂) C count)
  | k+1, start, h, off, base, count =>
    let v := suffixAt s₁ s₂ mono x y k (start+1) (by omega) (off/2) (base/2) (count/2)
    let i : Fin n := ⟨start, by omega⟩
    Array.ofFn (contract (s₁ := s₁) (s₂ := s₂) C mono (x i) (y i)
      off base count (arrayRow C v))

private theorem suffixAt_eq (s₁ s₂ : Nat) (mono : Bool) {n : Nat} (x y : Fin n → R)
    (k start : Nat) (h : start+k ≤ n) (off base count : Nat) :
    suffixAt C s₁ s₂ mono x y k start h off base count =
      suffix C s₁ s₂ mono (fun i : Fin k => x ⟨start+i.val, by omega⟩)
        (fun i => y ⟨start+i.val, by omega⟩) off base count := by
  induction k generalizing start off base count with
  | zero => rfl
  | succ k ih =>
    rw [suffixAt, ih, suffix]
    simp only [headFin, Nat.add_zero, Nat.add_assoc, Nat.one_add]
    rfl

@[expose] def suffixIndexed (s₁ s₂ : Nat) (mono : Bool) {k : Nat}
    (x y : Fin k → R) (off base count : Nat) : Array R :=
  suffixAt C s₁ s₂ mono x y k 0 (by omega) off base count

@[csimp] theorem suffix_csimp : @suffix = @suffixIndexed := by
  funext R C s₁ s₂ mono k x y off base count
  simp only [suffixIndexed, suffixAt_eq, Nat.zero_add]

@[inline, expose] def initial (s₁ s₂ : Nat) : Fin (width s₁ s₂) :=
  encode (0 : Fin (s₁+1)) (0 : Fin (s₂+1)) 0

/-- Sparse contraction of the read-once schedule at arbitrary ring points. -/
@[expose] def evalStridedCarryFast {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) : R :=
  arrayRow C (suffix C s₁ s₂ mono x y off base count) (initial s₁ s₂)

private theorem carry_exact {s : Nat} (off : Nat) (a : Fin (s+1)) (d : Bool) :
    off/2 + (carry off a d).val = (off + a.val + (if d then s else 0))/2 := by
  unfold carry
  dsimp only
  omega

private theorem bound_exact (count : Nat) (lt : Fin 2) (d : Bool) :
    count/2 + (boundBit count lt d).val = (count + lt.val + (if d then 0 else 1))/2 := by
  unfold boundBit
  dsimp only
  omega

private theorem suffix_eq {k : Nat} (mono : Bool) (x y : Fin k → R) (off base count : Nat)
    (a : Fin (s₁+1)) (b : Fin (s₂+1)) (lt : Fin 2) :
    arrayRow C (suffix C s₁ s₂ mono x y off base count) (encode a b lt) =
      progressionMLE C x y (off+a.val) (base+b.val) (count+lt.val) s₁ s₂ mono := by
  induction k generalizing off base count a b lt with
  | zero =>
    rw [suffix, arrayRow_ofFn]
    simp only [finish, decode_encode, ones_eq, progressionMLE]
    apply sumRange_congr
    intro i _
    simp only [term, tensorBasis, monomial, eqBasis, ite_self, C.one_mul]
  | succ k ih =>
    rw [suffix, arrayRow_ofFn, progression_step]
    simp only [contract, weight, target, decode_encode, ih, carry_exact, bound_exact,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Arithmetic-progression identity over every commutative ring, including
empty runs, k = 0, arbitrary natural strides and wraparound. -/
theorem evalStridedCarryFast_eq_progression_mle {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) :
    evalStridedCarryFast C x y off base count s₁ s₂ mono =
      progressionMLE C x y off base count s₁ s₂ mono := by
  exact suffix_eq C mono x y off base count
    (0 : Fin (s₁+1)) (0 : Fin (s₂+1)) 0


/-! ## Scheduled MBP and its sparse refinement -/

/-- Embed a single edge in a matrix entry. When both edges arrive at the
same state their contributions add. -/
@[expose] def edge (mono : Bool) (x y : R) (off base count : Nat)
    (i j : Fin (width s₁ s₂)) (d : Bool) : R :=
  if j = target off base count i d then weight C mono x y off base i d else C.zero

@[expose] def matrix (mono : Bool) (x y : R) (off base count : Nat)
    (i j : Fin (width s₁ s₂)) : R :=
  C.add (edge C mono x y off base count i j false) (edge C mono x y off base count i j true)

@[expose] def boolMatrix (s₁ s₂ : Nat) (mono : Bool) (off base count : Nat) (x y : Bool) :
    Fin (width s₁ s₂) → Fin (width s₁ s₂) → R :=
  matrix C mono (C.ofBool x) (C.ofBool y) off base count

private theorem interp_digit (mono : Bool) (x : R) (a : Bool) :
    C.add (C.mul (C.eq1 x false) (digitWeight C mono (C.ofBool false) a))
          (C.mul (C.eq1 x true) (digitWeight C mono (C.ofBool true) a)) =
    digitWeight C mono x a := by
  cases mono <;> cases a <;>
    simp only [digitWeight, Bool.false_eq_true, ↓reduceIte,
      C.mul_zero, C.mul_one, C.add_zero, C.zero_add, CommRingModel.ofBool,
      CommRingModel.eq1, C.neg_zero, C.add_right_neg] <;> try exact C.eq1_sum_bool x

private theorem interp_edgeWeight (mono : Bool) (x y : R) (a b : Nat) :
    C.sumBool2 (fun r s => C.mul (C.mul (C.eq1 x r) (C.eq1 y s))
      (edgeWeight C mono (C.ofBool r) (C.ofBool s) a b)) =
      edgeWeight C mono x y a b := by
  dsimp only [edgeWeight, CommRingModel.sumBool2]
  rw [C.mul_four_interchange (C.eq1 x false) (C.eq1 y false),
      C.mul_four_interchange (C.eq1 x false) (C.eq1 y true),
      C.mul_four_interchange (C.eq1 x true) (C.eq1 y false),
      C.mul_four_interchange (C.eq1 x true) (C.eq1 y true),
      ← C.left_distrib, ← C.left_distrib, ← C.right_distrib,
      interp_digit C mono x, show
        C.add (C.mul (C.eq1 y false) (C.eq1 (C.ofBool false) (b.testBit 0)))
          (C.mul (C.eq1 y true) (C.eq1 (C.ofBool true) (b.testBit 0))) = C.eq1 y (b.testBit 0)
        from interp_digit C false y (b.testBit 0)]

private theorem interp_edge (mono : Bool) (x y : R) (off base count : Nat)
    (i j : Fin (width s₁ s₂)) (d : Bool) :
    C.sumBool2 (fun r s => C.mul (C.mul (C.eq1 x r) (C.eq1 y s))
      (edge C mono (C.ofBool r) (C.ofBool s) off base count i j d)) =
      edge C mono x y off base count i j d := by
  by_cases h : j = target off base count i d
  · simp only [edge, h, ↓reduceIte, weight]
    exact interp_edgeWeight C mono x y _ _
  · simp only [edge, h, ↓reduceIte, CommRingModel.sumBool2, C.mul_zero, C.zero_add]

private theorem interp_matrix (s₁ s₂ : Nat) (mono : Bool) (x y : R) (off base count : Nat) :
    interpPairMat C (boolMatrix C s₁ s₂ mono off base count) x y =
      matrix C mono x y off base count := by
  funext i j
  simp only [interpPairMat, boolMatrix, matrix, C.left_distrib, C.sumBool2_add,
    interp_edge]

private theorem dot_matrix {w : Nat} (u v : Fin w → R) (A : Fin w → Fin w → R) :
    vecDot C (vecMat C u A) v = vecDot C u (fun i => vecDot C (A i) v) := by
  unfold vecDot vecMat
  have h (j : Fin w) :
      C.mul (finSum C (fun i => C.mul (u i) (A i j))) (v j) =
      finSum C (fun i => C.mul (u i) (C.mul (A i j) (v j))) := by
    rw [C.mul_comm, mul_finSum]
    apply congrArg (finSum C)
    funext i
    rw [C.mul_comm, C.mul_assoc]
  simp only [h, mul_finSum]
  exact finSum_comm C (fun j i => C.mul (u i) (C.mul (A i j) (v j)))

private theorem dot_edge (mono : Bool) (x y : R) (off base count : Nat)
    (v : Fin (width s₁ s₂) → R) (i : Fin (width s₁ s₂)) (d : Bool) :
    vecDot C (fun j => edge C mono x y off base count i j d) v =
      C.mul (weight C mono x y off base i d) (v (target off base count i d)) := by
  refine Eq.trans ?_ (finSum_single_hit C (target off base count i d)
    (fun j => C.mul (weight C mono x y off base i d) (v j)))
  apply congrArg (finSum C)
  funext j
  by_cases h : j = target off base count i d <;> simp only [edge, h, ↓reduceIte, C.zero_mul]

private theorem dot_contract (mono : Bool) (x y : R) (off base count : Nat)
    (u v : Fin (width s₁ s₂) → R) :
    vecDot C (vecMat C u (interpPairMat C (boolMatrix C s₁ s₂ mono off base count) x y)) v =
      vecDot C u (contract C mono x y off base count v) := by
  rw [interp_matrix, dot_matrix]
  apply congrArg (vecDot C u)
  funext i
  unfold matrix contract
  rw [vecDot_add_left, dot_edge, dot_edge]

@[expose] def layers (s₁ s₂ : Nat) (mono : Bool) {n : Nat} :
    {k : Nat} → Nat → Nat → Nat → (Fin k → Fin n) → (Fin k → Fin n) →
      List (Layer R n (width s₁ s₂))
  | 0, _, _, _, _, _ => []
  | _+1, off, base, count, l, r =>
    .pair (headFin l) (headFin r) (boolMatrix C s₁ s₂ mono off base count) ::
      layers s₁ s₂ mono (off/2) (base/2) (count/2) (tailFin l) (tailFin r)

@[expose] def highCount : Nat → Nat → Nat
  | 0, count => count
  | k+1, count => highCount k (count/2)

/-- The scheduled MBP reads both low bits first and visits each pair once.
Its terminal column accounts for the high bits of count. -/
@[expose] def stridedCarryMbp (k off base count s₁ s₂ : Nat) (mono : Bool := false) :
    MBP R (k+k) (width s₁ s₂) where
  u := fun i => if i = initial s₁ s₂ then C.one else C.zero
  layers := layers C s₁ s₂ mono off base count leftCoord rightCoord
  v := finish C (highCount k count)

private theorem schedule {n k : Nat} (s₁ s₂ : Nat) (mono : Bool) (off base count : Nat)
    (l r : Fin k → Fin n) :
    layersVars (layers C s₁ s₂ mono off base count l r) = pairCollect l r (finRange k) := by
  induction k generalizing off base count with
  | zero => rfl
  | succ k ih =>
    simp only [layers, layersVars, Layer.vars, List.cons_append, List.nil_append,
      ih, finRange, pairCollect]
    generalize finRange k = xs
    congr 2
    induction xs with
    | nil => rfl
    | cons a xs h => simp only [List.map, pairCollect, h]; rfl

theorem stridedCarryMbp_isReadOnce (k off base count s₁ s₂ : Nat) (mono : Bool := false) :
    (stridedCarryMbp C k off base count s₁ s₂ mono).IsReadOnce := by
  unfold MBP.IsReadOnce stridedCarryMbp
  rw [schedule]
  exact nodup_pairCollect_lr (nodup_finRange k)

private theorem suffix_dot {k n : Nat} (mono : Bool) (off base count : Nat)
    (l r : Fin k → Fin n) (z : Fin n → R) (u : Fin (width s₁ s₂) → R) :
    vecDot C (evalLayersMleFast C u (layers C s₁ s₂ mono off base count l r) z)
      (finish C (highCount k count)) =
    vecDot C u (arrayRow C (suffix C s₁ s₂ mono (z ∘ l) (z ∘ r) off base count)) := by
  induction k generalizing off base count u with
  | zero => rw [layers, evalLayersMleFast, highCount, suffix, arrayRow_ofFn]
  | succ k ih =>
    rw [layers, evalLayersMleFast, highCount, ih, dot_contract, suffix, arrayRow_ofFn]
    rfl

private theorem dot_initial {w : Nat} (p : Fin w) (v : Fin w → R) :
    vecDot C (fun i => if i = p then C.one else C.zero) v = v p := by
  refine Eq.trans ?_ (finSum_single_hit C p v)
  apply congrArg (finSum C)
  funext i
  by_cases h : i = p <;> simp only [h, ↓reduceIte, C.one_mul, C.zero_mul]

/-- The executable two-edge contraction refines the canonical interpolated
MBP evaluator, at all points of R, with no restriction on addresses. -/
theorem evalStridedCarryFast_eq_mbp {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) :
    evalStridedCarryFast C x y off base count s₁ s₂ mono =
      evalMleFast2 C (stridedCarryMbp C k off base count s₁ s₂ mono) x y := by
  unfold evalMleFast2 evalMleFast stridedCarryMbp
  rw [suffix_dot, dot_initial]
  simp only [Function.comp_def, packPairVec_left, packPairVec_right, evalStridedCarryFast]

private theorem fast_eq_bool_mle {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool) :
    evalStridedCarryFast C x y off base count s₁ s₂ mono =
      mle2 C (evalBool2 C (stridedCarryMbp C k off base count s₁ s₂ mono)) x y :=
  (evalStridedCarryFast_eq_mbp C x y off base count s₁ s₂ mono).trans
    (mbp_evalMleFast_eq_mle2 C _
      (stridedCarryMbp_isReadOnce C k off base count s₁ s₂ mono) x y)

/-- The terminal holography claim can use the sparse verifier, with its
meaning still stated as the MLE of the public Boolean matrix. -/
theorem evalStridedCarryFast_eq_mle2 {k : Nat} (x y : Fin k → R)
    (off base count s₁ s₂ : Nat) (mono : Bool := false) :
    evalStridedCarryFast C x y off base count s₁ s₂ mono =
      mle2 C (progressionMatrix C k off base count s₁ s₂ mono) x y := by
  rw [fast_eq_bool_mle]
  apply congrArg (fun M => mle2 C M x y)
  funext a b
  have h := fast_eq_bool_mle C (C.ofBoolVec a) (C.ofBoolVec b) off base count s₁ s₂ mono
  rw [mle2_agrees_on_bool, evalStridedCarryFast_eq_progression_mle C _ _ off base count s₁ s₂ mono] at h
  exact h.symm



/-- Selecting the first p bits gives a rung of the prefix product ladder.
The mask is truncated to the available coordinates, just as for other runs. -/
@[expose] def prefixProduct : {n : Nat} → (Fin n → R) → Nat → R
  | 0, _, _ => C.one
  | _+1, _, 0 => C.one
  | _+1, x, p+1 => C.mul (headFin x) (prefixProduct (tailFin x) p)

theorem monomial_prefix {n : Nat} (x : Fin n → R) (p : Nat) :
    monomial C x (bits n (2^p - 1)) = prefixProduct C x p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [monomial]
    have hd : headFin (bits (n+1) (2^p - 1)) = decide (0 < p) := by
      simp only [headFin, bits, Nat.testBit_two_pow_sub_one]
    have tl : tailFin (bits (n+1) (2^p - 1)) = bits n (2^(p-1) - 1) := by
      funext i
      simp only [tailFin, bits, Nat.testBit_two_pow_sub_one]
      exact decide_eq_decide.mpr (by omega)
    rw [hd, tl, ih]
    cases p with
    | zero =>
      rw [prefixProduct]
      change C.mul C.one (prefixProduct C (tailFin x) 0) = C.one
      rw [C.one_mul]
      cases n <;> rfl
    | succ p =>
      rw [prefixProduct, Nat.succ_sub_one]
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]

/-! ## Tuple words sharing a high-address progression -/

/-- Low coordinates precede high coordinates in the schedule. -/
@[expose] def joinDigits {A : Type u} {k : Nat} :
    {l : Nat} → (Fin l → A) → (Fin k → A) → Fin (k+l) → A
  | 0, _, hi => hi
  | _+1, lo, hi => consFin (headFin lo) (joinDigits (tailFin lo) hi)

private theorem basis_join {k l : Nat} (mono : Bool) (lo : Fin l → R) (hi : Fin k → R)
    (a : Fin l → Bool) (b : Fin k → Bool) :
    tensorBasis C mono (joinDigits lo hi) (joinDigits a b) =
      C.mul (tensorBasis C mono lo a) (tensorBasis C mono hi b) := by
  induction l with
  | zero =>
    have e : tensorBasis C mono lo a = C.one := by cases mono <;> rfl
    rw [e, C.one_mul]; rfl
  | succ l ih =>
    have step {n : Nat} (x : Fin (n+1) → R) (y : Fin (n+1) → Bool) :
        tensorBasis C mono x y = C.mul (digitWeight C mono (headFin x) (headFin y))
          (tensorBasis C mono (tailFin x) (tailFin y)) := by cases mono <;> rfl
    rw [step, step lo a, C.mul_assoc, ← ih]
    rfl

/-- A tuple component specifies two low-bit words and an optional scalar weight. -/
structure TupleLane (A : Type u) (l : Nat) where
  left : Fin l → Bool
  right : Fin l → Bool
  coeff : A

variable {k l : Nat}

/-- Contract the high bits once, even when several low words are repeated. -/
@[expose] def evalTupleRun (mono : Bool) (xl yl : Fin l → R) (x y : Fin k → R)
    (off base count sx sy : Nat) (lanes : List (TupleLane R l)) : R :=
  let low := lanes.foldr (fun a z => C.add (C.mul a.coeff
    (C.mul (tensorBasis C mono xl a.left) (eqBasis C yl a.right))) z) C.zero
  C.mul low (evalStridedCarryFast C x y off base count sx sy mono)

/-- Expand every lane and index at full width. -/
@[expose] def tupleRunMLE (mono : Bool) (xl yl : Fin l → R) (x y : Fin k → R)
    (off base count sx sy : Nat) (lanes : List (TupleLane R l)) : R :=
  lanes.foldr (fun a z => C.add (C.mul a.coeff (sumRange C (fun t => C.mul
    (tensorBasis C mono (joinDigits xl x) (joinDigits a.left (bits k (off + t*sx))))
    (eqBasis C (joinDigits yl y) (joinDigits a.right (bits k (base + t*sy))))) count)) z) C.zero

theorem evalTupleRun_eq {k l : Nat} (mono : Bool) (xl yl : Fin l → R) (x y : Fin k → R)
    (off base count sx sy : Nat) (lanes : List (TupleLane R l)) :
    evalTupleRun C mono xl yl x y off base count sx sy lanes =
      tupleRunMLE C mono xl yl x y off base count sx sy lanes := by
  dsimp only [evalTupleRun, tupleRunMLE]
  rw [evalStridedCarryFast_eq_progression_mle C x y off base count sx sy mono]
  induction lanes with
  | nil => exact C.zero_mul _
  | cons a rest ih =>
    rw [List.foldr_cons, List.foldr_cons, C.right_distrib, ih, C.mul_assoc, progressionMLE,
      scaleSum]
    refine congrArg (fun v => C.add (C.mul a.coeff v) _) ?_
    apply sumRange_congr
    intro t _
    have e : eqBasis C (joinDigits yl y) (joinDigits a.right (bits k (base + t*sy))) =
        C.mul (eqBasis C yl a.right) (eqBasis C y (bits k (base + t*sy))) :=
      basis_join C false yl y a.right _
    rw [basis_join, e, term, C.mul_four_interchange]

open Aurora.Exec.FieldsSoA

/-- Instantiations on the executable binary towers use the same contraction. -/
theorem binary_progressions (k off base count sx sy : Nat) (mono : Bool) :
    (∀ x y : Fin k → GF192Word, evalStridedCarryFast gf192RingModel x y off base count sx sy mono =
      progressionMLE gf192RingModel x y off base count sx sy mono) ∧
    (∀ x y : Fin k → GF256Word, evalStridedCarryFast gf256RingModel x y off base count sx sy mono =
      progressionMLE gf256RingModel x y off base count sx sy mono) ∧
    (∀ x y : Fin k → GF384, evalStridedCarryFast gf384RingModel x y off base count sx sy mono =
      progressionMLE gf384RingModel x y off base count sx sy mono) :=
  ⟨fun x y => evalStridedCarryFast_eq_progression_mle _ x y _ _ _ _ _ mono,
   fun x y => evalStridedCarryFast_eq_progression_mle _ x y _ _ _ _ _ mono,
   fun x y => evalStridedCarryFast_eq_progression_mle _ x y _ _ _ _ _ mono⟩

/-- Over a field of characteristic two the hit count of an address pair is
its parity. A progression which visits one pair twice contributes nothing
there: with both strides zero and two terms the whole matrix vanishes.
A router built from `progressionMatrix` over a binary field therefore
needs pairwise distinct address pairs to copy every term. -/
theorem progressionMatrix_repeat_cancels (k off base : Nat) (mono : Bool) (x y : Fin k → Bool) :
    progressionMatrix gf192RingModel k off base 2 0 0 mono x y = gf192Zero := by
  have twice : ∀ T : GF192Word,
      gf192RingModel.add (gf192RingModel.add gf192RingModel.zero T) T = gf192Zero := by
    intro T
    rw [gf192RingModel.zero_add]
    exact gf192RingModel.add_left_neg T
  exact twice _

/-! ## Routing on Boolean rows -/

local instance : DecidableEq (Fin k → Bool) := fun x y =>
  decidable_of_iff (toNatBits x = toNatBits y) ⟨toNatBits_inj, congrArg toNatBits⟩

private theorem basis_on_bits (x y : Fin k → Bool) :
    eqBasis C (C.ofBoolVec x) y = if x = y then C.one else C.zero := by
  induction k with
  | zero =>
    have e : x = y := funext fun i => Fin.elim0 i
    rw [ite_eq_left e, eqBasis]
  | succ k ih =>
    change C.mul (C.eq1 (C.ofBool (headFin x)) (headFin y))
      (eqBasis C (C.ofBoolVec (tailFin x)) (tailFin y)) = _
    rw [C.eq1_ofBool, ih]
    by_cases h : headFin x = headFin y
    · rw [ite_eq_left h, C.one_mul]
      by_cases t : tailFin x = tailFin y
      · have e : x = y := by rw [← consFin_eta x, ← consFin_eta y, h, t]
        rw [ite_eq_left t, ite_eq_left e]
      · rw [ite_eq_right t, ite_eq_right (fun e => t (congrArg tailFin e))]
    · rw [ite_eq_right h, C.zero_mul, ite_eq_right (fun e => h (congrArg headFin e))]

/-- Only the queried pair must be unique. Collisions at other pairs do
not affect this entry. -/
theorem progressionMatrix_unique_pair (off base count sx sy : Nat) (x y : Fin k → Bool)
    (unique : ∀ i j : Fin count,
      x = bits k (off + i.val*sx) → y = bits k (base + i.val*sy) →
      x = bits k (off + j.val*sx) → y = bits k (base + j.val*sy) → i = j) :
    progressionMatrix C k off base count sx sy false x y =
      if ∃ t < count, x = bits k (off + t*sx) ∧ y = bits k (base + t*sy)
      then C.one else C.zero := by
  unfold progressionMatrix progressionMLE
  split
  · rename_i found
    obtain ⟨t, ht, hx, hy⟩ := found
    refine Eq.trans ?_ (finSum_single_hit C (⟨t, ht⟩ : Fin count) (fun _ => C.one))
    rw [finSum_eq_sumRange]
    apply sumRange_congr
    intro i hi
    rw [dite_eq_left hi]
    by_cases hit : (⟨i, hi⟩ : Fin count) = ⟨t, ht⟩
    · rw [ite_eq_left hit]
      have hi' : i = t := congrArg Fin.val hit
      simp only [term, tensorBasis, hi', hx, hy, Bool.false_eq_true, ↓reduceIte,
        basis_on_bits, C.one_mul]
    · rw [ite_eq_right hit]
      simp only [term, tensorBasis, Bool.false_eq_true, ↓reduceIte, basis_on_bits]
      split
      · rename_i e
        rw [ite_eq_right (fun f => hit (unique _ _ e f hx hy)), C.mul_zero]
      · rw [C.zero_mul]
  · rename_i miss
    refine Eq.trans ?_ (finSum_const_zero C (w := count))
    rw [finSum_eq_sumRange]
    apply sumRange_congr
    intro i hi
    rw [dite_eq_left hi]
    simp only [term, tensorBasis, Bool.false_eq_true, ↓reduceIte, basis_on_bits]
    split
    · rename_i e
      rw [ite_eq_right (fun f => miss ⟨i, hi, e, f⟩), C.mul_zero]
    · rw [C.zero_mul]

/-- In equality mode a progression of distinct *truncated* address pairs
has a zero/one incidence matrix, in every characteristic. -/
theorem progressionMatrix_distinct (off base count sx sy : Nat) (x y : Fin k → Bool)
    (distinct : ∀ i j : Fin count,
      (bits k (off + i.val*sx), bits k (base + i.val*sy)) =
      (bits k (off + j.val*sx), bits k (base + j.val*sy)) → i = j) :
    progressionMatrix C k off base count sx sy false x y =
      if ∃ t < count, x = bits k (off + t*sx) ∧ y = bits k (base + t*sy)
      then C.one else C.zero := by
  apply progressionMatrix_unique_pair
  intro i j xi yi xj yj
  exact distinct i j (Prod.ext (xi.symm.trans xj) (yi.symm.trans yj))

/-! ## When a progression visits distinct truncated addresses -/

/-- Truncated `k`-bit vectors agree iff the addresses agree modulo `2 ^ k`. -/
theorem bits_eq_iff_mod_eq (k a b : Nat) :
    bits k a = bits k b ↔ a % 2 ^ k = b % 2 ^ k := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · have e := congrFun h ⟨i, hi⟩
      simp only [bits] at e
      simp [hi, e]
    · simp [hi]
  · intro h
    funext i
    have e := congrArg (fun n => n.testBit i.val) h
    simp only [Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and] at e
    exact e

private theorem eq_of_odd_stride_mod_two_pow (s : Nat) (hOdd : s % 2 = 1) (m off a b : Nat)
    (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : (off + a * s) % 2 ^ m = (off + b * s) % 2 ^ m) : a = b := by
  have hCop : Nat.Coprime (2 ^ m) s := by
    apply Nat.Coprime.pow_left
    show Nat.gcd 2 s = 1
    rw [Nat.gcd_rec, hOdd]
    rfl
  have key : ∀ x y : Nat, x ≤ y → y < 2 ^ m →
      (off + x * s) % 2 ^ m = (off + y * s) % 2 ^ m → x = y := by
    intro x y hxy hy hm
    have hsub : (off + y * s - (off + x * s)) % 2 ^ m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    rw [Nat.add_sub_add_left, ← Nat.sub_mul] at hsub
    have hd : 2 ^ m ∣ y - x := hCop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hsub)
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (Nat.lt_of_le_of_lt (Nat.sub_le y x) hy)
    omega
  rcases Nat.le_total a b with hab | hba
  · exact key a b hab hb h
  · exact (key b a hba ha h.symm).symm

/-- An odd stride visits `count ≤ 2 ^ k` distinct `k`-bit addresses, also when `off + t * s` wraps
around `2 ^ k`. -/
theorem bits_strided_distinct_of_odd (k off count s : Nat)
    (hOdd : s % 2 = 1) (hCount : count ≤ 2 ^ k) :
    ∀ i j : Fin count, bits k (off + i.val * s) = bits k (off + j.val * s) → i = j := by
  intro i j hBits
  apply Fin.ext
  exact eq_of_odd_stride_mod_two_pow s hOdd k off i.val j.val
    (Nat.lt_of_lt_of_le i.isLt hCount)
    (Nat.lt_of_lt_of_le j.isLt hCount)
    ((bits_eq_iff_mod_eq k _ _).mp hBits)

/-- A positive stride whose progression stays below `2 ^ k` visits distinct `k`-bit addresses. -/
theorem bits_strided_distinct_of_lt (k off count s : Nat)
    (hs : 0 < s) (hFit : ∀ t < count, off + t * s < 2 ^ k) :
    ∀ i j : Fin count, bits k (off + i.val * s) = bits k (off + j.val * s) → i = j := by
  intro i j hBits
  have hMod := (bits_eq_iff_mod_eq k _ _).mp hBits
  rw [Nat.mod_eq_of_lt (hFit i.val i.isLt), Nat.mod_eq_of_lt (hFit j.val j.isLt)] at hMod
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hMod)

open Aurora.Proof.VirtualSpartanMosaic Aurora.Proof.MosaicHolography Aurora.Proof.JaggedRound

section
variable {A : Type} (D : CommRingModel A) {L : MosaicSubcubeLayout}
  (seg : VirtualDerivedSegment A L k) (tables : Tables A)

/-- An output row with exactly one visit copies the weighted source
mixture at the corresponding column. Other rows may repeat. -/
theorem derived_progression_unique (off base count sx sy : Nat) (t : Fin count)
    (unique : ∀ i : Fin count, bits k (off + i.val*sx) = bits k (off + t.val*sx) → i = t) :
    derived D seg tables (progressionMatrix D k off base count sx sy false)
        (bits k (off + t.val*sx)) =
      mixture D seg tables (bits k (base + t.val*sy)) := by
  rw [derived, productSum, ← mle_agrees_on_bool D (mixture D seg tables), mle_eq_cubeSum1]
  apply congrArg (cubeSum1 D)
  funext y
  rw [D.mul_comm, basis_on_bits, progressionMatrix_unique_pair D off base count sx sy _ y
    (fun i j xi _ xj _ => (unique i xi.symm).trans (unique j xj.symm).symm)]
  by_cases h : bits k (base + t.val*sy) = y
  · rw [ite_eq_left h, ite_eq_left (Exists.intro t.val ⟨t.isLt, rfl, h.symm⟩)]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨i, hi, hx, hy⟩
    have e : i = t.val := congrArg Fin.val (unique ⟨i, hi⟩ hx.symm)
    exact h (e ▸ hy.symm)

/-- An unvisited output row is zero even when other rows have collisions. -/
theorem derived_progression_unmapped (off base count sx sy : Nat) (x : Fin k → Bool)
    (miss : ∀ i : Fin count, x ≠ bits k (off + i.val*sx)) :
    derived D seg tables (progressionMatrix D k off base count sx sy false) x = D.zero := by
  have empty : progressionMatrix D k off base count sx sy false x = fun _ => D.zero := by
    funext y
    rw [progressionMatrix_unique_pair D off base count sx sy x y
      (fun i _ e => (miss i e).elim), ite_eq_right]
    rintro ⟨i, hi, hx, _⟩
    exact miss ⟨i, hi⟩ hx
  rw [derived, empty, productSum, cube_mul, D.mul_zero]

private theorem cubeSum1_zero_const :
    (n : Nat) → cubeSum1 D (fun _ : Fin n → Bool => D.zero) = D.zero
  | 0 => rfl
  | n + 1 => by rw [cubeSum1, cubeSum1_zero_const n, D.add_zero]

private theorem cubeSum1_eq_ite {n : Nat} (f : (Fin n → Bool) → A) (target : Fin n → Bool) :
    cubeSum1 D (fun y => D.mul (f y) (eqBasis D (D.ofBoolVec y) target)) = f target := by
  have hMle := mle_agrees_on_bool D f target
  rw [mle_eq_cubeSum1] at hMle
  refine Eq.trans ?_ hMle
  apply congrArg (cubeSum1 D)
  funext y
  rw [D.mul_comm, basis_on_bits D y target, basis_on_bits D target y]
  by_cases h : y = target
  · subst h; rfl
  · have hSym : target ≠ y := fun e => h e.symm
    rw [ite_eq_right h, ite_eq_right hSym]

/-- In equality mode, row `x` of `derived` is the sum of the mixture at `bits k (base + t * sy)` over
every `t < count` whose destination is `x`, repeats included. -/
theorem derived_progression_row_sum (off base count sx sy : Nat) (x : Fin k → Bool) :
    derived D seg tables (progressionMatrix D k off base count sx sy false) x =
      sumRange D (fun t =>
        if x = bits k (off + t * sx) then
          mixture D seg tables (bits k (base + t * sy))
        else
          D.zero) count := by
  unfold derived productSum progressionMatrix progressionMLE
  induction count with
  | zero =>
    dsimp only [sumRange]
    have hZ : (fun y => D.mul (mixture D seg tables y) D.zero) = fun _ => D.zero :=
      funext fun _ => D.mul_zero _
    rw [hZ]
    exact cubeSum1_zero_const D k
  | succ n ih =>
    dsimp only [sumRange]
    have hSplit :
        (fun y => D.mul (mixture D seg tables y)
          (D.add (sumRange D (term D false (D.ofBoolVec x) (D.ofBoolVec y) off base sx sy) n)
                 (term D false (D.ofBoolVec x) (D.ofBoolVec y) off base sx sy n))) =
        (fun y => D.add
          (D.mul (mixture D seg tables y)
            (sumRange D (term D false (D.ofBoolVec x) (D.ofBoolVec y) off base sx sy) n))
          (D.mul (mixture D seg tables y)
            (term D false (D.ofBoolVec x) (D.ofBoolVec y) off base sx sy n))) :=
      funext fun _ => D.left_distrib _ _ _
    rw [hSplit, cube_add, ih]
    refine congrArg (D.add _) ?_
    simp only [term, tensorBasis, Bool.false_eq_true, ↓reduceIte]
    rw [basis_on_bits D x (bits k (off + n * sx))]
    by_cases hx : x = bits k (off + n * sx)
    · simp only [ite_eq_left hx]
      have hOne : (fun y => D.mul (mixture D seg tables y)
          (D.mul D.one (eqBasis D (D.ofBoolVec y) (bits k (base + n * sy))))) =
          (fun y => D.mul (mixture D seg tables y)
            (eqBasis D (D.ofBoolVec y) (bits k (base + n * sy)))) := by
        funext y; rw [D.one_mul]
      rw [hOne]
      exact cubeSum1_eq_ite D (mixture D seg tables) (bits k (base + n * sy))
    · simp only [ite_eq_right hx]
      have hZero : (fun y => D.mul (mixture D seg tables y)
          (D.mul D.zero (eqBasis D (D.ofBoolVec y) (bits k (base + n * sy))))) =
          fun _ => D.zero := by
        funext y; rw [D.zero_mul, D.mul_zero]
      rw [hZero]
      exact cubeSum1_zero_const D k

/-- In equality mode, the extension of `derived` at any point `α` is the `count`-term sum of the
mixture at `bits k (base + t * sy)` weighted by `eqBasis α (bits k (off + t * sx))`, for every
progression. -/
theorem mle_derived_progression (off base count sx sy : Nat) (α : Fin k → A) :
    mle D (derived D seg tables (progressionMatrix D k off base count sx sy false)) α =
      sumRange D (fun t =>
        D.mul (eqBasis D α (bits k (off + t * sx)))
              (mixture D seg tables (bits k (base + t * sy)))) count := by
  have hRow : derived D seg tables (progressionMatrix D k off base count sx sy false) =
      fun x => sumRange D (fun t =>
        if x = bits k (off + t * sx) then
          mixture D seg tables (bits k (base + t * sy))
        else D.zero) count :=
    funext (derived_progression_row_sum D seg tables off base count sx sy)
  rw [hRow, mle_eq_cubeSum1]
  clear hRow
  induction count with
  | zero =>
    dsimp only [sumRange]
    have hZ : (fun x => D.mul (eqBasis D α x) D.zero) = fun _ => D.zero :=
      funext fun _ => D.mul_zero _
    rw [hZ]
    exact cubeSum1_zero_const D k
  | succ n ih =>
    dsimp only [sumRange]
    have hSplit :
        (fun x => D.mul (eqBasis D α x)
          (D.add (sumRange D (fun t =>
                    if x = bits k (off + t * sx) then
                      mixture D seg tables (bits k (base + t * sy))
                    else D.zero) n)
                 (if x = bits k (off + n * sx) then
                    mixture D seg tables (bits k (base + n * sy))
                  else D.zero))) =
        (fun x => D.add
          (D.mul (eqBasis D α x)
            (sumRange D (fun t =>
              if x = bits k (off + t * sx) then
                mixture D seg tables (bits k (base + t * sy))
              else D.zero) n))
          (D.mul (eqBasis D α x)
            (if x = bits k (off + n * sx) then
              mixture D seg tables (bits k (base + n * sy))
            else D.zero))) :=
      funext fun _ => D.left_distrib _ _ _
    rw [hSplit, cube_add, ih]
    refine congrArg (D.add _) ?_
    let target := bits k (off + n * sx)
    let val := mixture D seg tables (bits k (base + n * sy))
    have hPoint :
        (fun x => D.mul (eqBasis D α x) (if x = target then val else D.zero)) =
        (fun x => D.mul (D.mul val (eqBasis D α target)) (eqBasis D (D.ofBoolVec x) target)) := by
      funext x
      rw [basis_on_bits D x target]
      by_cases hx : x = target
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl, D.mul_one, D.mul_comm]
      · simp only [hx, ↓reduceIte, D.mul_zero]
    rw [hPoint, ← mul_cubeSum1]
    have hOne : cubeSum1 D (fun x => eqBasis D (D.ofBoolVec x) target) = D.one := by
      have hId := cubeSum1_eq_ite D (fun _ => D.one) target
      have hSimp : (fun y => D.mul D.one (eqBasis D (D.ofBoolVec y) target)) =
          (fun y => eqBasis D (D.ofBoolVec y) target) :=
        funext fun _ => D.one_mul _
      rwa [hSimp] at hId
    rw [hOne, D.mul_one, D.mul_comm]

/-- When the destination rows `bits k (off + t * sx)` are pairwise distinct, `derived` copies the
mixture at `bits k (base + t * sy)` into row `bits k (off + t * sx)` for every `t < count` and is zero
on every other row, in every characteristic. Source columns may repeat (`sy = 0` broadcasts one
entry). -/
theorem derived_strided_copy (off base count sx sy : Nat)
    (distinctDst : ∀ i j : Fin count,
      bits k (off + i.val * sx) = bits k (off + j.val * sx) → i = j) :
    (∀ t : Fin count,
      derived D seg tables (progressionMatrix D k off base count sx sy false)
          (bits k (off + t.val * sx)) =
        mixture D seg tables (bits k (base + t.val * sy))) ∧
    (∀ x : Fin k → Bool, (∀ i : Fin count, x ≠ bits k (off + i.val * sx)) →
      derived D seg tables (progressionMatrix D k off base count sx sy false) x = D.zero) :=
  ⟨fun t => derived_progression_unique D seg tables off base count sx sy t
      (fun i hi => distinctDst i t hi),
   fun x hMiss => derived_progression_unmapped D seg tables off base count sx sy x hMiss⟩

/-- An odd destination stride with `count ≤ 2 ^ k` makes `derived` an exact copy, also when the
progression wraps around `2 ^ k`. -/
theorem derived_odd_stride_copy (off base count sx sy : Nat)
    (hOdd : sx % 2 = 1) (hCount : count ≤ 2 ^ k) :
    (∀ t : Fin count,
      derived D seg tables (progressionMatrix D k off base count sx sy false)
          (bits k (off + t.val * sx)) =
        mixture D seg tables (bits k (base + t.val * sy))) ∧
    (∀ x : Fin k → Bool, (∀ i : Fin count, x ≠ bits k (off + i.val * sx)) →
      derived D seg tables (progressionMatrix D k off base count sx sy false) x = D.zero) :=
  derived_strided_copy D seg tables off base count sx sy
    (bits_strided_distinct_of_odd k off count sx hOdd hCount)

end

/-- `GF192Word` at `k = 2`: offset `3`, base `1`, count `3`, strides `3` and `1`. The progression
wraps and visits rows `3, 2, 1`, leaving row `0` unvisited; the copy is exact and nonzero, whereas the
stride-`0` progression of `progressionMatrix_repeat_cancels` cancels its own entry. -/
theorem gf192_strided_copy_routing_witness :
    let F := gf192RingModel
    let L : MosaicSubcubeLayout := ⟨3, #[⟨2, #[false]⟩, ⟨2, #[true]⟩]⟩
    let seg : VirtualDerivedSegment GF192Word L 2 :=
      ⟨⟨0x11, 0x22, 0x33, 0x44⟩, by decide,
        [⟨⟨0, by decide⟩, rfl, gf192One⟩, ⟨⟨1, by decide⟩, rfl, ⟨2, 0, 0⟩⟩]⟩
    let tables : Tables GF192Word := fun i _ y =>
      ⟨UInt64.ofNat (10 * (i + 1) + toNatBits y + 1), 0, 0⟩
    let M := progressionMatrix F 2 3 1 3 3 1 false
    let α : Fin 2 → GF192Word := fun i => ⟨UInt64.ofNat (5 + i.val), 1, 0⟩
    let β : Fin 2 → GF192Word := fun i => ⟨UInt64.ofNat (9 + i.val), 0, 1⟩
    (stridedCarryMbp F 2 3 1 3 3 1 false).IsReadOnce ∧
    evalStridedCarryFast F α β 3 1 3 3 1 false =
      evalMleFast2 F (stridedCarryMbp F 2 3 1 3 3 1 false) α β ∧
    evalStridedCarryFast F α β 3 1 3 3 1 false = mle2 F M α β ∧
    progressionMatrix F 2 3 1 2 0 0 false (bits 2 3) (bits 2 1) = gf192Zero ∧
    derived F seg tables M (bits 2 3) = mixture F seg tables (bits 2 1) ∧
    derived F seg tables M (bits 2 6) = mixture F seg tables (bits 2 2) ∧
    derived F seg tables M (bits 2 9) = mixture F seg tables (bits 2 3) ∧
    derived F seg tables M (bits 2 0) = gf192Zero ∧
    derived F seg tables M (bits 2 3) ≠ gf192Zero ∧
    mle F (derived F seg tables M) α =
      sumRange F (fun t =>
        F.mul (eqBasis F α (bits 2 (3 + t * 3)))
              (mixture F seg tables (bits 2 (1 + t * 1)))) 3 := by
  intro F L seg tables M α β
  have hCopy := derived_odd_stride_copy F seg tables 3 1 3 3 1 (by decide) (by decide)
  have hT0 := hCopy.1 ⟨0, by decide⟩
  have hT1 := hCopy.1 ⟨1, by decide⟩
  have hT2 := hCopy.1 ⟨2, by decide⟩
  have hMiss0 : derived F seg tables M (bits 2 0) = gf192Zero :=
    hCopy.2 (bits 2 0) (by
      intro ⟨t, ht⟩ hEq
      have hMod := (bits_eq_iff_mod_eq 2 0 (3 + t * 3)).mp hEq
      omega)
  have hNonZero : derived F seg tables M (bits 2 3) ≠ gf192Zero := by
    rw [show bits 2 3 = bits 2 (3 + 0 * 3) from rfl, hT0]
    exact gf192_ne_zero_of_w0 (by decide +kernel)
  exact ⟨stridedCarryMbp_isReadOnce F 2 3 1 3 3 1 false,
    evalStridedCarryFast_eq_mbp F α β 3 1 3 3 1 false,
    evalStridedCarryFast_eq_mle2 F α β 3 1 3 3 1 false,
    progressionMatrix_repeat_cancels 2 3 1 false (bits 2 3) (bits 2 1),
    hT0, hT1, hT2, hMiss0, hNonZero,
    mle_derived_progression F seg tables 3 1 3 3 1 α⟩

end Aurora.Proof.TensorCarryKeyWeight
end
