module
/-
Released under the GNU Affero General Public License v3.0 as described in LICENSE.
-/
public import Aurora.Exec.AdditiveTaylor
public import Aurora.Exec.CyclicConvolution
import all Aurora.Exec.AdditiveEvalFast

/-!
Radix-two transforms at p = 127 · 2^54 + 1. Coefficients are in increasing
degree order. Slots have bit-reversed exponents, with no scaling or Montgomery
factor. Both directions share one linear-size table across all subtransforms.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Exec.FieldsSoA

open Aurora.Core.Syntax Aurora.Proof.BridgeCut
local notation "F" => Fp61.ringModel
local notation "E" => ofSyntaxFp61
local notation "D" => toSyntaxFp61

namespace Radix2

theorem enc_nat (x : Fp61) : (E x).toNat = x.val := by
  rw [ofSyntaxFp61, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans x.lt
    (show fp61Mod < 2^64 by decide))]

theorem enc_lt (x : Fp61) : (E x).toNat < fp61Mod := by rw [enc_nat]; exact x.lt

theorem dec_enc (x : Fp61) : D (E x) = x := by
  apply ModRing.mk_eq
  change (E x).toNat % fp61Mod = x.val
  rw [enc_nat, Nat.mod_eq_of_lt x.lt]

theorem enc_dec (x : UInt64) (hx : x.toNat < fp61Mod) : E (D x) = x := by
  apply UInt64.toNat_inj.mp
  rw [enc_nat]
  exact Nat.mod_eq_of_lt hx

theorem mul_enc (x y : Fp61) : fp61MulExec (E x) (E y) = E ((F).mul x y) := by
  obtain ⟨h, lt⟩ := fp61MulExec_eq_syntax _ _ (enc_lt x) (enc_lt y)
  rw [dec_enc, dec_enc] at h
  exact (enc_dec _ lt).symm.trans (congrArg E h)

theorem add_enc (x y : Fp61) : fp61AddExec (E x) (E y) = E ((F).add x y) := by
  have h := fp61AddExec_eq_syntax _ _ (enc_lt x) (enc_lt y)
  rw [dec_enc, dec_enc] at h
  exact (enc_dec _ (fp61AddExec_lt _ _ (enc_lt x) (enc_lt y))).symm.trans (congrArg E h)

theorem sub_enc (x y : Fp61) : fp61SubExec (E x) (E y) = E ((F).ringSub x y) := by
  have h := fp61SubExec_eq_syntax _ _ (enc_lt x) (enc_lt y)
  rw [dec_enc, dec_enc] at h
  exact (enc_dec _ (fp61SubExec_lt _ _ (enc_lt x) (enc_lt y))).symm.trans (congrArg E h)

/-- The two seeds represent 3^127 and its reciprocal. Only the setup
certificate uses natural powers. Twiddle production uses word products. -/
@[expose] def seed : Fp61 := Fp61.ofNat 878887558841786394
@[expose] def invSeed : Fp61 := Fp61.ofNat 663607626065489185

@[expose] def squares (x : Fp61) : Nat → Fp61
  | 0 => x
  | n+1 => Fp61.ofNat ((squares x n).val ^ 2)

theorem squares_pow (x : Fp61) (n : Nat) : squares x n = rpow F x (2^n) := by
  induction n with
  | zero => exact (rpow_one _ _).symm
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, rpow_add, ← ih]
    apply ModRing.mk_eq
    exact congrArg (· % fp61Mod) (Nat.pow_two (squares x n).val)

theorem pow_pair (x y : Fp61) (h : (F).mul x y = (F).one) (n : Nat) :
    (F).mul (rpow F x n) (rpow F y n) = (F).one := by
  induction n with
  | zero => exact (F).one_mul _
  | succ n ih => rw [rpow, rpow, (F).mul_four_interchange, h, (F).one_mul, ih]

@[expose] def root (k : Nat) : Fp61 := squares seed (54-k)
@[expose] def invRoot (k : Nat) : Fp61 := squares invSeed (54-k)

theorem roots_inverse (k : Nat) : (F).mul (root k) (invRoot k) = (F).one := by
  rw [root, invRoot, squares_pow, squares_pow]
  exact pow_pair _ _ (by decide) _

theorem root_half (k : Nat) (hk : 1 ≤ k ∧ k ≤ 54) :
    rpow F (root k) (2^(k-1)) = (F).neg (F).one := by
  rw [root, squares_pow, rpow_mul, ← Nat.pow_add, show 54-k+(k-1) = 53 by omega,
    ← squares_pow]
  decide

theorem root_full (k : Nat) (hk : k ≤ 54) : rpow F (root k) (2^k) = (F).one := by
  rw [root, squares_pow, rpow_mul, ← Nat.pow_add, Nat.sub_add_cancel hk, ← squares_pow]
  decide

end Radix2
open Radix2

/-- The unique choice here is the generator convention, 3^((p-1)/2^k). -/
@[expose] def fp61PrimitiveRoot2Pow (k : Nat) (_hk : 1 ≤ k ∧ k ≤ 54) : UInt64 :=
  E (root k)

theorem fp61PrimitiveRoot2Pow_eq (k : Nat) (hk : 1 ≤ k ∧ k ≤ 54) :
    D (fp61PrimitiveRoot2Pow k hk) = rpow F (Fp61.ofNat 3) (127 * 2^(54-k)) := by
  rw [fp61PrimitiveRoot2Pow, dec_enc, root, squares_pow, ← rpow_mul]
  exact congrArg (fun x => rpow F x (2^(54-k)))
    (show seed = rpow F (Fp61.ofNat 3) 127 by decide)

theorem fp61PrimitiveRoot2Pow_half_neg_one (k : Nat) (hk : 1 ≤ k ∧ k ≤ 54) :
    rpow F (D (fp61PrimitiveRoot2Pow k hk)) (2^(k-1)) = (F).neg (F).one := by
  rw [fp61PrimitiveRoot2Pow, dec_enc, root_half k hk]

theorem fp61PrimitiveRoot2Pow_pow_one (k : Nat) (hk : 1 ≤ k ∧ k ≤ 54) :
    rpow F (D (fp61PrimitiveRoot2Pow k hk)) (2^k) = (F).one := by
  rw [fp61PrimitiveRoot2Pow, dec_enc, root_full k hk.2]

/-- Read the highest bit into the low bit of the result. -/
@[expose] def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i =>
    if i < 2^k then 2 * bitRev k i else 2 * bitRev k (i - 2^k) + 1

namespace Radix2

theorem bitRev_pair (k i : Nat) (hi : i < 2^k) :
    bitRev (k+1) (2*i) = bitRev k i ∧
    bitRev (k+1) (2*i+1) = bitRev k i + 2^k := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    decide
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    by_cases h : i < 2^k
    · obtain ⟨h₀, h₁⟩ := ih i h
      rw [bitRev.eq_2 (2*i) (k+1), bitRev.eq_2 i k, bitRev.eq_2 (2*i+1) (k+1),
        Nat.pow_succ, ite_eq_left h,
        ite_eq_left (by omega), ite_eq_left (by omega), h₀, h₁]
      omega
    · obtain ⟨h₀, h₁⟩ := ih (i-2^k) (by omega)
      rw [bitRev.eq_2 (2*i) (k+1), bitRev.eq_2 i k, bitRev.eq_2 (2*i+1) (k+1),
        Nat.pow_succ, ite_eq_right h,
        ite_eq_right (by omega), ite_eq_right (by omega), show 2*i-2^k*2 = 2*(i-2^k) by omega,
        show 2*i+1-2^k*2 = 2*(i-2^k)+1 by omega, h₀, h₁]
      omega

@[inline, expose] def tab (n : Nat) (f : Nat → UInt64) : Array UInt64 :=
  Array.ofFn fun i : Fin n => f i.val

theorem tab_get (n : Nat) (f : Nat → UInt64) (i : Nat) (h : i < n) :
    (tab n f).getD i 0 = f i := by simp [tab, Array.getD, h]

/-- The first half is already the table for the next smaller transform. -/
@[expose] def twiddles : Nat → UInt64 → Array UInt64
  | 0, _ => #[1]
  | k+1, w =>
    let a := twiddles k (fp61MulExec w w)
    let n := 2^k
    tab (n*2) fun i =>
      if i < n then a.getD i 0 else fp61MulExec w (a.getD (i-n) 0)

theorem square_pow (w : Fp61) (n : Nat) :
    rpow F ((F).mul w w) n = rpow F w (2*n) := by
  have h : rpow F w 2 = (F).mul w w := by rw [rpow, rpow_one]
  rw [← h, rpow_mul]

theorem twiddles_get (k : Nat) (w : Fp61) (i : Nat) (hi : i < 2^k) :
    (twiddles k (E w)).getD i 0 = E (rpow F w (bitRev k i)) := by
  induction k generalizing i w with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [twiddles, mul_enc, tab_get _ _ _ hi, bitRev]
    by_cases h : i < 2^k
    · rw [ite_eq_left h, ite_eq_left h, ih _ _ h, square_pow]
    · rw [ite_eq_right h, ite_eq_right h, ih _ _ (by omega), square_pow, mul_enc, rpow]

/-! The index functions below also describe the mathematical butterfly
network. Executable subtransforms are always arrays, never closures. -/

@[inline, expose] def part {α : Type} (b : Nat) (f : Nat → α) (i : Nat) := f (2*i+b)

@[inline, expose] def weave {α : Type} (a b : Nat → α) (j : Nat) :=
  if j % 2 = 0 then a (j/2) else b (j/2)

theorem part_zero {α : Type} (a b : Nat → α) : part 0 (weave a b) = a := by
  funext i
  simp [part, weave]

theorem part_one {α : Type} (a b : Nat → α) : part 1 (weave a b) = b := by
  funext i
  rw [part, weave, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem weave_parts {α : Type} (a : Nat → α) : weave (part 0 a) (part 1 a) = a := by
  funext i
  unfold weave part
  split <;> congr 1 <;> omega

@[expose] def half : Fp61 := Fp61.ofNat 1143914305352105985

theorem halve (x : Fp61) : (F).mul half ((F).add x x) = x := by
  have two : (F).mul half ((F).add (F).one (F).one) = (F).one := by decide
  have h := congrArg (fun t => (F).mul t x) two
  simpa only [(F).mul_assoc, (F).right_distrib, (F).one_mul] using h

theorem sum_diff (a b : Fp61) :
    (F).mul half ((F).add ((F).add a b) ((F).ringSub a b)) = a := by
  rw [Aurora.Prelude.CommRingModel.ringSub, (F).add_four_interchange,
    (F).add_right_neg, (F).add_zero, halve]

theorem diff_diff (a b : Fp61) :
    (F).mul half ((F).ringSub ((F).add a b) ((F).ringSub a b)) = b := by
  unfold Aurora.Prelude.CommRingModel.ringSub
  rw [(F).ringNeg_add_distrib, (F).neg_neg, (F).add_four_interchange,
    (F).add_right_neg, (F).zero_add, halve]

@[expose] def weight (k : Nat) (w : Fp61) (i : Nat) := rpow F w (bitRev k i)

@[expose] def mix (k : Nat) (w : Fp61) (a b : Nat → Fp61) : Nat → Fp61 :=
  weave (fun i => (F).add (a i) ((F).mul (weight k w i) (b i)))
        (fun i => (F).ringSub (a i) ((F).mul (weight k w i) (b i)))

@[expose] def avg (y : Nat → Fp61) (i : Nat) :=
  (F).mul half ((F).add (part 0 y i) (part 1 y i))

@[expose] def delta (k : Nat) (v : Fp61) (y : Nat → Fp61) (i : Nat) :=
  (F).mul (weight k v i) ((F).mul half ((F).ringSub (part 0 y i) (part 1 y i)))

theorem avg_mix (k : Nat) (w : Fp61) (a b : Nat → Fp61) :
    avg (mix k w a b) = a := by
  funext i
  rw [avg, mix, part_zero, part_one, sum_diff]

theorem delta_mix (k : Nat) (w v : Fp61) (hv : (F).mul w v = (F).one) (a b : Nat → Fp61) :
    delta k v (mix k w a b) = b := by
  funext i
  rw [delta, mix, part_zero, part_one, diff_diff, ← (F).mul_assoc, (F).mul_comm (weight k v i),
    weight, weight, pow_pair w v hv, (F).one_mul]

theorem mix_delta (k : Nat) (w v : Fp61) (hv : (F).mul w v = (F).one) (y : Nat → Fp61) :
    mix k w (avg y) (delta k v y) = y := by
  have step (i : Nat) : (F).mul (weight k w i) (delta k v y i) =
      (F).mul half ((F).ringSub (part 0 y i) (part 1 y i)) := by
    rw [delta, ← (F).mul_assoc, weight, weight, pow_pair w v hv, (F).one_mul]
  unfold mix
  conv => rhs; rw [← weave_parts y]
  congr 1
  · funext i
    rw [step, avg, ← (F).left_distrib, sum_diff]
  · funext i
    rw [step, avg, Aurora.Prelude.CommRingModel.ringSub, ← (F).ringMul_neg_right,
      ← (F).left_distrib]
    exact diff_diff _ _

@[expose] def forward : Nat → Fp61 → (Nat → Fp61) → Nat → Fp61
  | 0, _, a => a
  | k+1, w, a => mix k w (forward k ((F).mul w w) (part 0 a)) (forward k ((F).mul w w) (part 1 a))

@[expose] def backward : Nat → Fp61 → (Nat → Fp61) → Nat → Fp61
  | 0, _, y => y
  | k+1, v, y =>
    weave (backward k ((F).mul v v) (avg y)) (backward k ((F).mul v v) (delta k v y))

theorem inverse_sq (w v : Fp61) (hv : (F).mul w v = (F).one) :
    (F).mul ((F).mul w w) ((F).mul v v) = (F).one := by
  rw [(F).mul_four_interchange, hv, (F).one_mul]

theorem backward_forward (k : Nat) (w v : Fp61) (hv : (F).mul w v = (F).one) (a : Nat → Fp61) :
    backward k v (forward k w a) = a := by
  induction k generalizing w v a with
  | zero => rfl
  | succ k ih =>
    rw [forward, backward, avg_mix, delta_mix _ _ _ hv, ih _ _ (inverse_sq w v hv),
      ih _ _ (inverse_sq w v hv), weave_parts]

theorem forward_backward (k : Nat) (w v : Fp61) (hv : (F).mul w v = (F).one) (a : Nat → Fp61) :
    forward k w (backward k v a) = a := by
  induction k generalizing w v a with
  | zero => rfl
  | succ k ih =>
    rw [backward, forward, part_zero, part_one, ih _ _ (inverse_sq w v hv),
      ih _ _ (inverse_sq w v hv), mix_delta _ _ _ hv]

/-! Word butterflies. The inverse divides by two at each stage. -/

/-- Share one twiddle product across the two outputs. Write both results
to a uniquely owned preallocated array before advancing to the next pair. -/
@[expose] def butterflies (t u v : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | m+1, i, acc =>
    let x := u.getD i 0
    let y := fp61MulExec (t.getD i 0) (v.getD i 0)
    butterflies t u v m (i+1) ((acc.push (fp61AddExec x y)).push (fp61SubExec x y))

private theorem tab_pair (i : Nat) (f : Nat → UInt64) :
    ((tab (i*2) f).push (f (2*i))).push (f (2*i+1)) = tab ((i+1)*2) f := by
  apply Array.ext (by simp only [Array.size_push, tab, Array.size_ofFn]; omega)
  intro j _ hj
  simp only [tab, Array.size_ofFn] at hj
  simp only [tab, Array.getElem_push, Array.size_push, Array.size_ofFn, Array.getElem_ofFn]
  split
  · split
    · rfl
    · congr 1; omega
  · congr 1; omega

theorem butterflies_eq (t u v : Array UInt64) (n : Nat) :
    butterflies t u v n 0 (Array.emptyWithCapacity (n*2)) =
    tab (n*2) fun j =>
      let i := j/2
      let x := u.getD i 0
      let y := fp61MulExec (t.getD i 0) (v.getD i 0)
      if j%2 = 0 then fp61AddExec x y else fp61SubExec x y := by
  let f (j : Nat) :=
    let x := u.getD (j/2) 0
    let y := fp61MulExec (t.getD (j/2) 0) (v.getD (j/2) 0)
    if j%2 = 0 then fp61AddExec x y else fp61SubExec x y
  have loop (m i : Nat) :
      butterflies t u v m i (tab (i*2) f) = tab ((i+m)*2) f := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      have push := tab_pair i f
      have e : f (2*i) = fp61AddExec (u.getD i 0)
          (fp61MulExec (t.getD i 0) (v.getD i 0)) := by simp [f]
      have o : f (2*i+1) = fp61SubExec (u.getD i 0)
          (fp61MulExec (t.getD i 0) (v.getD i 0)) := by
        simp only [f, show ¬(2*i+1)%2 = 0 by omega, ↓reduceIte, show (2*i+1)/2 = i by omega]
      rw [e, o] at push
      rw [butterflies]
      dsimp only
      rw [push, ih, show i+1+m = i+(m+1) by omega]
  have base : Array.emptyWithCapacity (α := UInt64) (n*2) = tab (0*2) f := by simp [tab]
  rw [base, loop, Nat.zero_add]

@[expose] def fft (t : Array UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, a => a
  | k+1, a =>
    let n := 2^k
    let u := fft t k (tab n (fun i => a.getD (2*i) 0))
    let v := fft t k (tab n (fun i => a.getD (2*i+1) 0))
    butterflies t u v n 0 (Array.emptyWithCapacity (n*2))

@[expose] def ifft (t : Array UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, y => y
  | k+1, y =>
    let n := 2^k
    let a := ifft t k (tab n fun i =>
      fp61MulExec (E half) (fp61AddExec (y.getD (2*i) 0) (y.getD (2*i+1) 0)))
    let b := ifft t k (tab n fun i =>
      fp61MulExec (t.getD i 0) (fp61MulExec (E half)
        (fp61SubExec (y.getD (2*i) 0) (y.getD (2*i+1) 0))))
    tab (n*2) fun i => if i%2 = 0 then a.getD (i/2) 0 else b.getD (i/2) 0

/-! ## One owned buffer in both directions

Column `u` at stride `s` consists of the cells `s*i + u`. Adjacent
columns of the next recursion level occupy offsets `u` and `u+s` at
stride `2*s`. The same scalar block traversal as the additive transform
therefore implements the required interleaving with no permutation pass. -/

open Additive.Linear

@[inline, expose] def ditPair (t : Array UInt64) (q : Nat) : Butterfly :=
  let w := t.getD q 0
  fun x y =>
    let d := fp61MulExec w y
    (fp61AddExec x d, fp61SubExec x d)

@[inline, expose] def difPair (t : Array UInt64) (q : Nat) : Butterfly :=
  let w := t.getD q 0
  fun x y =>
    (fp61MulExec (E half) (fp61AddExec x y),
     fp61MulExec w (fp61MulExec (E half) (fp61SubExec x y)))

/-- DIT starts with the widest pairs. Each stage halves the stride. -/
@[expose] def ditStages (t : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, a => a
  -- Consume the input at the widest stage. Returning it through the
  -- recursive base case would let borrow inference retain a second reference.
  | 1, s, a => blocks (ditPair t) s 1 0 a
  | k+2, s, a => blocks (ditPair t) s (2^(k+1)) 0 (ditStages t (k+1) (2*s) a)

private theorem ditStages_succ (t : Array UInt64) (k s : Nat) (a : Array UInt64) :
    ditStages t (k+1) s a = blocks (ditPair t) s (2^k) 0 (ditStages t k (2*s) a) := by
  cases k <;> rfl

/-- DIF undoes the stages in reverse order, beginning with adjacent pairs. -/
@[expose] def difStages (t : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, a => a
  | k+1, s, a => difStages t k (2*s) (blocks (difPair t) s (2^k) 0 a)

private theorem ditStages_size (t : Array UInt64) (k s : Nat) (a : Array UInt64) :
    (ditStages t k s a).size = a.size := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [ditStages_succ, blocks_size, ih]

private theorem difStages_size (t : Array UInt64) (k s : Nat) (a : Array UInt64) :
    (difStages t k s a).size = a.size := by
  induction k generalizing s a with
  | zero => rfl
  | succ k ih => rw [difStages, ih, blocks_size]

private theorem ditStages_get (t : Array UInt64) (k s : Nat) (a v : Array UInt64) (i u : Nat)
    (hi : i < 2^k) (hu : u < s) (ha : a.size = s*2^k)
    (read : ∀ j < 2^k, a.getD (s*j+u) 0 = v.getD j 0) :
    (ditStages t k s a).getD (s*i+u) 0 = (fft t k v).getD i 0 := by
  induction k generalizing s v i u with
  | zero => exact read i hi
  | succ k ih =>
    rw [stride_step] at ha
    rw [Nat.pow_succ] at hi read
    have lt : i/2 < 2^k := by omega
    have e := ih (2*s) (tab (2^k) fun j => v.getD (2*j) 0) (i/2) u lt (by omega) ha (by
      intro j hj
      rw [tab_get _ _ _ hj, ← read _ (by omega), ← Nat.mul_assoc, Nat.mul_comm s 2])
    have o := ih (2*s) (tab (2^k) fun j => v.getD (2*j+1) 0) (i/2) (u+s) lt (by omega) ha (by
      intro j hj
      rw [tab_get _ _ _ hj, ← read _ (by omega), Nat.mul_succ, ← Nat.mul_assoc,
        Nat.mul_comm s 2, Nat.add_right_comm (2*s*j) s u, Nat.add_assoc])
    rw [ditStages_succ, blocks_get _ _ _ _ _ _ lt hu ((ditStages_size ..).trans ha), fft]
    dsimp only
    rw [e, o, butterflies_eq, tab_get _ _ _ hi]
    simp only [ditPair]

private theorem difStages_get (t : Array UInt64) (k s : Nat) (a v : Array UInt64) (i u : Nat)
    (hi : i < 2^k) (hu : u < s) (ha : a.size = s*2^k)
    (read : ∀ j < 2^k, a.getD (s*j+u) 0 = v.getD j 0) :
    (difStages t k s a).getD (s*i+u) 0 = (ifft t k v).getD i 0 := by
  induction k generalizing s a v i u with
  | zero => exact read i hi
  | succ k ih =>
    rw [stride_step] at ha
    rw [Nat.pow_succ] at hi read
    have lt : i/2 < 2^k := by omega
    let b := blocks (difPair t) s (2^k) 0 a
    have hb : b.size = 2*s*2^k := (blocks_size ..).trans ha
    have row (j : Nat) (hj : j < 2^k) :
        (b.getD (2*s*j+u) 0, b.getD (2*s*j+(u+s)) 0) =
          difPair t j (v.getD (2*j) 0) (v.getD (2*j+1) 0) := by
      have mul := Nat.mul_le_mul_left (2*s) hj
      rw [Nat.mul_succ] at mul
      rw [← read (2*j) (by omega), ← read (2*j+1) (by omega), Nat.mul_succ,
        ← Nat.mul_assoc s 2, Nat.mul_comm s 2, Nat.add_right_comm (2*s*j) s u,
        ← Nat.add_assoc (2*s*j) u s]
      exact blocks_pair (difPair t) s (2^k) 0 a j u (by omega)
    have e := ih (2*s) b (tab (2^k) fun j =>
        fp61MulExec (E half) (fp61AddExec (v.getD (2*j) 0) (v.getD (2*j+1) 0)))
        (i/2) u lt (by omega) hb (by
      intro j hj
      rw [tab_get _ _ _ hj]
      simpa only [difPair] using congrArg Prod.fst (row j hj))
    have o := ih (2*s) b (tab (2^k) fun j =>
        fp61MulExec (t.getD j 0) (fp61MulExec (E half)
          (fp61SubExec (v.getD (2*j) 0) (v.getD (2*j+1) 0))))
        (i/2) (u+s) lt (by omega) hb (by
      intro j hj
      rw [tab_get _ _ _ hj]
      simpa only [difPair] using congrArg Prod.snd (row j hj))
    rw [difStages, ifft]
    dsimp only
    rw [tab_get _ _ _ hi]
    split
    · rw [← e, Nat.mul_comm 2 s, Nat.mul_assoc s 2, show 2*(i/2) = i by omega]
    · rw [← o, ← Nat.add_assoc, Nat.add_right_comm _ u s, Nat.mul_comm 2 s,
        Nat.mul_assoc s 2, ← Nat.mul_succ, show (2*(i/2)).succ = i by omega]

/-- The raw transform's first split pads or truncates irregular inputs.
The public checked entry points always take the identity branch. -/
@[inline, expose] def fit (n : Nat) (a : Array UInt64) : Array UInt64 :=
  if a.size = n then a else tab n (fun j => a.getD j 0)

private theorem fit_size (n : Nat) (a : Array UInt64) : (fit n a).size = n := by
  unfold fit
  split
  · assumption
  · rw [tab, Array.size_ofFn]

private theorem fit_read (n : Nat) (a : Array UInt64) (j : Nat) (hj : j < n) :
    (fit n a).getD (1*j+0) 0 = a.getD j 0 := by
  rw [Nat.one_mul, Nat.add_zero, fit]
  split
  · rfl
  · exact tab_get _ _ _ hj

@[expose] def fftOwned (t : Array UInt64) (k : Nat) (a : Array UInt64) : Array UInt64 :=
  if k = 0 then a else ditStages t k 1 (fit (2^k) a)

@[expose] def ifftOwned (t : Array UInt64) (k : Nat) (a : Array UInt64) : Array UInt64 :=
  if k = 0 then a else difStages t k 1 (fit (2^k) a)

@[csimp] theorem fft_csimp : fft = fftOwned := by
  funext t k a
  unfold fftOwned
  split
  · subst k; rfl
  · symm
    apply lane_ext _ _ (2^k)
    · rw [ditStages_size, fit_size]
    · cases k with
      | zero => contradiction
      | succ k =>
        rw [fft]
        dsimp only
        rw [butterflies_eq, tab, Array.size_ofFn, Nat.pow_succ]
    · intro i hi
      simpa only [Nat.one_mul, Nat.add_zero] using
        ditStages_get t k 1 (fit (2^k) a) a i 0 hi (by decide)
          (by rw [Nat.one_mul, fit_size]) (fit_read _ _)

@[csimp] theorem ifft_csimp : ifft = ifftOwned := by
  funext t k a
  unfold ifftOwned
  split
  · subst k; rfl
  · symm
    apply lane_ext _ _ (2^k)
    · rw [difStages_size, fit_size]
    · cases k with
      | zero => contradiction
      | succ k =>
        rw [ifft]
        dsimp only
        rw [tab, Array.size_ofFn, Nat.pow_succ]
    · intro i hi
      simpa only [Nat.one_mul, Nat.add_zero] using
        difStages_get t k 1 (fit (2^k) a) a i 0 hi (by decide)
          (by rw [Nat.one_mul, fit_size]) (fit_read _ _)

@[expose] def encode (n : Nat) (a : Nat → Fp61) := tab n (fun i => E (a i))

theorem tab_eq (n : Nat) {f g : Nat → UInt64} (h : ∀ i, i < n → f i = g i) :
    tab n f = tab n g := by
  apply congrArg (Array.ofFn (n := n))
  funext i
  exact h i.val i.isLt

theorem get_encode (n : Nat) (a : Nat → Fp61) (i : Nat) (hi : i < n) :
    (encode n a).getD i 0 = E (a i) := tab_get _ _ _ hi

theorem prefix_sq (t : Array UInt64) (w : Fp61) (k : Nat)
    (ht : ∀ i, i < 2^(k+1) → t.getD i 0 = E (weight (k+1) w i)) :
    ∀ i, i < 2^k → t.getD i 0 = E (weight k ((F).mul w w) i) := by
  intro i hi
  rw [ht i (by rw [Nat.pow_succ]; omega), weight, bitRev, ite_eq_left hi, weight, square_pow]

theorem prefix_sub (t : Array UInt64) (w : Fp61) (k : Nat)
    (ht : ∀ i, i < 2^k → t.getD i 0 = E (weight k w i)) :
    ∀ i, i < 2^(k-1) → t.getD i 0 = E (weight (k-1) ((F).mul w w) i) := by
  cases k with
  | zero => exact ht
  | succ k => exact prefix_sq t w k ht

theorem fft_eq (t : Array UInt64) (w : Fp61) (k : Nat) (a : Nat → Fp61)
    (ht : ∀ i, i < 2^(k-1) → t.getD i 0 = E (weight (k-1) w i)) :
    fft t k (encode (2^k) a) = encode (2^k) (forward k w a) := by
  induction k generalizing w a with
  | zero => rfl
  | succ k ih =>
    have sub := prefix_sub t w k ht
    have splitAt (b : Nat) (hb : b < 2) :
        tab (2^k) (fun i => (encode (2^(k+1)) a).getD (2*i+b) 0) =
          encode (2^k) (part b a) := by
      apply tab_eq
      intro i hi
      exact get_encode _ _ _ (by rw [Nat.pow_succ]; omega)
    have h₀ := splitAt 0 (by decide)
    simp only [Nat.add_zero] at h₀
    rw [fft]
    dsimp only
    rw [h₀, splitAt 1 (by decide), ih _ _ sub, ih _ _ sub,
      forward, Nat.pow_succ, butterflies_eq]
    apply tab_eq
    intro j hj
    have h : j/2 < 2^k := by omega
    simp only [get_encode _ _ _ h, ht _ h, mul_enc, add_enc, sub_enc, mix, weave,
      Nat.add_sub_cancel]
    split <;> rfl

theorem ifft_eq (t : Array UInt64) (v : Fp61) (k : Nat) (a : Nat → Fp61)
    (ht : ∀ i, i < 2^(k-1) → t.getD i 0 = E (weight (k-1) v i)) :
    ifft t k (encode (2^k) a) = encode (2^k) (backward k v a) := by
  induction k generalizing v a with
  | zero => rfl
  | succ k ih =>
    have sub := prefix_sub t v k ht
    let y := encode (2^(k+1)) a
    have h₀ : tab (2^k) (fun i =>
        fp61MulExec (E half) (fp61AddExec (y.getD (2*i) 0) (y.getD (2*i+1) 0))) =
        encode (2^k) (avg a) := by
      apply tab_eq
      intro i hi
      unfold y
      rw [get_encode _ _ _ (by rw [Nat.pow_succ]; omega),
        get_encode _ _ _ (by rw [Nat.pow_succ]; omega), add_enc, mul_enc]
      rfl
    have h₁ : tab (2^k) (fun i =>
        fp61MulExec (t.getD i 0) (fp61MulExec (E half)
          (fp61SubExec (y.getD (2*i) 0) (y.getD (2*i+1) 0)))) =
        encode (2^k) (delta k v a) := by
      apply tab_eq
      intro i hi
      unfold y
      rw [get_encode _ _ _ (by rw [Nat.pow_succ]; omega),
        get_encode _ _ _ (by rw [Nat.pow_succ]; omega), ht _ hi, sub_enc, mul_enc, mul_enc]
      rfl
    rw [ifft]
    dsimp only
    unfold y at h₀ h₁
    rw [h₀, h₁, ih _ _ sub, ih _ _ sub, backward, Nat.pow_succ]
    apply tab_eq
    intro j hj
    have h : j/2 < 2^k := by omega
    rw [get_encode _ _ _ h, get_encode _ _ _ h, weave]
    split <;> rfl

@[expose] def monos (n : Nat) (f : Nat → Fp61) :=
  List.ofFn fun i : Fin n => f i.val

theorem monos_succ (n : Nat) (f : Nat → Fp61) :
    monos (n+1) f = f 0 :: monos n (fun i => f (i+1)) := by
  unfold monos
  rw [List.ofFn_succ]
  rfl

theorem horner_split (n : Nat) (x : Fp61) (a : Nat → Fp61) :
    horner F x (monos (2*n) a) =
    (F).add (horner F ((F).mul x x) (monos n (part 0 a)))
      ((F).mul x (horner F ((F).mul x x) (monos n (part 1 a)))) := by
  induction n generalizing a with
  | zero => simp only [Nat.mul_zero, monos, List.ofFn_zero, horner, (F).mul_zero, (F).add_zero]
  | succ n ih =>
    rw [Nat.mul_succ, monos_succ, monos_succ, horner, horner, ih,
      monos_succ n (part 0 a), monos_succ n (part 1 a), horner, horner]
    simp only [part, Nat.mul_succ, Nat.add_zero, Nat.mul_zero, (F).left_distrib,
      (F).mul_assoc, (F).add_assoc]
    rw [(F).add_comm ((F).mul x (a 1)) ((F).add _ _), (F).add_assoc,
      (F).add_comm _ ((F).mul x (a 1))]
    rfl

theorem twiddle_sq (k : Nat) (w : Fp61) (i : Nat) :
    (F).mul (weight k w i) (weight k w i) = weight k ((F).mul w w) i := by
  unfold weight
  rw [square_pow, Nat.two_mul, rpow_add]

theorem horner_forward (k : Nat) (w : Fp61) (a : Nat → Fp61)
    (hw : ∀ m, k = m+1 → rpow F w (2^m) = (F).neg (F).one)
    (j : Nat) (hj : j < 2^k) :
    forward k w a j = horner F (weight k w j) (monos (2^k) a) := by
  induction k generalizing w a j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [forward, Nat.pow_zero, monos_succ, horner, monos, List.ofFn_zero, horner,
      (F).mul_zero, (F).add_zero]
  | succ k ih =>
    have hs (m : Nat) (hm : k = m+1) : rpow F ((F).mul w w) (2^m) = (F).neg (F).one := by
      rw [square_pow, Nat.mul_comm, ← Nat.pow_succ]
      exact hw _ (congrArg Nat.succ hm)
    have top := hw k rfl
    rw [Nat.pow_succ] at hj
    have step (i : Nat) (hi : i < 2^k) :
        (forward (k+1) w a (2*i) =
          horner F (weight (k+1) w (2*i)) (monos (2^(k+1)) a)) ∧
        (forward (k+1) w a (2*i+1) =
          horner F (weight (k+1) w (2*i+1)) (monos (2^(k+1)) a)) := by
      obtain ⟨h₀,h₁⟩ := bitRev_pair k i hi
      have plus : weight (k+1) w (2*i) = weight k w i := by rw [weight, h₀]; rfl
      have minus : weight (k+1) w (2*i+1) = (F).neg (weight k w i) := by
        rw [weight, h₁, rpow_add, top, (F).ringMul_neg_right, (F).mul_one]
        rfl
      constructor
      · change part 0 (forward (k+1) w a) i = _
        rw [forward, mix, part_zero, ih _ _ hs i hi, ih _ _ hs i hi, plus, Nat.pow_succ,
          Nat.mul_comm, horner_split, twiddle_sq]
      · change part 1 (forward (k+1) w a) i = _
        rw [forward, mix, part_one, ih _ _ hs i hi, ih _ _ hs i hi, minus, Nat.pow_succ,
          Nat.mul_comm, horner_split, (F).ringMul_neg_left, (F).ringMul_neg_right,
          (F).neg_neg, twiddle_sq, (F).ringMul_neg_left]
        rfl
    obtain ⟨h₀,h₁⟩ := step (j/2) (by omega)
    by_cases h : j%2 = 0
    · rwa [show 2*(j/2) = j by omega] at h₀
    · rwa [show 2*(j/2)+1 = j by omega] at h₁

theorem encode_size (n : Nat) (a : Nat → Fp61) : (encode n a).size = n := by
  rw [encode, tab, Array.size_ofFn]

theorem encode_decode (n : Nat) (a : Array UInt64) (ha : a.size = n)
    (hc : ∀ i (hi : i < a.size), a[i].toNat < fp61Mod) :
    encode n (fun i => D (a.getD i 0)) = a := by
  apply Array.ext ((encode_size n _).trans ha.symm)
  intro i _ hi
  simp only [encode, tab, Array.getElem_ofFn, Array.getD, hi, ↓reduceDIte]
  exact enc_dec _ (hc i hi)

theorem monos_encode (n : Nat) (a : Nat → Fp61) :
    (encode n a).toList.map D = monos n a := by
  simp only [encode, tab, Array.toList_ofFn, List.map_ofFn, Function.comp_def, dec_enc, monos]

end Radix2

/-- Cooley–Tukey DIT. Supply canonical residues. Invalid lengths and requests
above the two-adicity return the empty array, which is never a valid transform. -/
@[expose] def fp61NttFast (k : Nat) (a : Array UInt64) : Array UInt64 :=
  if k ≤ 54 ∧ a.size = 2^k then fft (twiddles (k-1) (E (root k))) k a else #[]

/-- Inverse DIF, accepting bit-reversed slots and returning natural coefficients. -/
@[expose] def fp61InttFast (k : Nat) (y : Array UInt64) : Array UInt64 :=
  if k ≤ 54 ∧ y.size = 2^k then ifft (twiddles (k-1) (E (invRoot k))) k y else #[]

theorem fp61NttFast_encode (k : Nat) (hk : k ≤ 54) (a : Nat → Fp61) :
    fp61NttFast k (encode (2^k) a) = encode (2^k) (forward k (root k) a) := by
  rw [fp61NttFast, ite_eq_left ⟨hk, encode_size _ _⟩]
  exact fft_eq _ _ _ _ (twiddles_get _ _)

theorem fp61InttFast_encode (k : Nat) (hk : k ≤ 54) (a : Nat → Fp61) :
    fp61InttFast k (encode (2^k) a) = encode (2^k) (backward k (invRoot k) a) := by
  rw [fp61InttFast, ite_eq_left ⟨hk, encode_size _ _⟩]
  exact ifft_eq _ _ _ _ (twiddles_get _ _)

theorem fp61NttFast_eval_eq_poly (k : Nat) (hk : k ≤ 54) (a : Array UInt64)
    (ha : a.size = 2^k) (hc : ∀ i (hi : i < a.size), a[i].toNat < fp61Mod)
    (j : Nat) (hj : j < 2^k) :
    (fp61NttFast k a).getD j 0 =
      E (horner F (rpow F (root k) (bitRev k j)) (a.toList.map D)) := by
  have hw (m : Nat) (h : k = m+1) : rpow F (root k) (2^m) = (F).neg (F).one := by
    subst k
    exact root_half _ ⟨by omega, hk⟩
  rw [← encode_decode _ a ha hc, fp61NttFast_encode _ hk, monos_encode,
    get_encode _ _ _ hj, horner_forward _ _ _ hw j hj]
  rfl

theorem fp61InttFast_nttFast_id (k : Nat) (hk : k ≤ 54) (a : Array UInt64)
    (ha : a.size = 2^k) (hc : ∀ i (hi : i < a.size), a[i].toNat < fp61Mod) :
    fp61InttFast k (fp61NttFast k a) = a := by
  rw [← encode_decode _ a ha hc, fp61NttFast_encode _ hk, fp61InttFast_encode _ hk,
    backward_forward _ _ _ (roots_inverse k)]

theorem fp61NttFast_inttFast_id (k : Nat) (hk : k ≤ 54) (a : Array UInt64)
    (ha : a.size = 2^k) (hc : ∀ i (hi : i < a.size), a[i].toNat < fp61Mod) :
    fp61NttFast k (fp61InttFast k a) = a := by
  rw [← encode_decode _ a ha hc, fp61InttFast_encode _ hk, fp61NttFast_encode _ hk,
    forward_backward _ _ _ (roots_inverse k)]

namespace Radix2

@[expose] def extend {n : Nat} (a : Fin n → Fp61) (i : Nat) :=
  if h : i < n then a ⟨i,h⟩ else (F).zero

@[expose] def pack {n : Nat} (a : Fin n → Fp61) : Array UInt64 :=
  encode n (extend a)

@[expose] def unpack (n : Nat) (a : Array UInt64) (i : Fin n) := D (a.getD i.val 0)

theorem unpack_encode (n : Nat) (a : Nat → Fp61) (i : Fin n) :
    unpack n (encode n a) i = a i.val := by
  rw [unpack, get_encode _ _ _ i.isLt, dec_enc]

theorem unpack_pack {n : Nat} (a : Fin n → Fp61) : unpack n (pack a) = a := by
  funext i
  rw [pack, unpack_encode, extend, dite_eq_left i.isLt]

theorem pack_unpack (n : Nat) (a : Nat → Fp61) : pack (unpack n (encode n a)) = encode n a := by
  unfold pack encode
  apply tab_eq
  intro i hi
  rw [extend, dite_eq_left hi]
  exact congrArg E (unpack_encode n a ⟨i,hi⟩)

theorem monos_extend {n : Nat} (a : Fin n → Fp61) :
    monos n (extend a) = List.ofFn a := by
  apply congrArg (List.ofFn (n := n))
  funext i
  rw [extend, dite_eq_left i.isLt]

theorem weight_full (k : Nat) (hk : k ≤ 54) (i : Nat) :
    rpow F (weight k (root k) i) (2^k) = (F).one := by
  rw [weight, rpow_mul, ← rpow_mod_of_order_dvd _ _ _ _ (root_full k hk),
    Nat.mul_mod_left, rpow_zero]

end Radix2

/-- The same carrier represents two different rings. Coefficient products
are cyclic convolutions, while evaluation products are pointwise. -/
abbrev Fp61Vector (k : Nat) := Fin (2^k) → Fp61

@[macro_inline, expose] def fp61Slots (k : Nat) (a : Fp61Vector k) : Fp61Vector k :=
  unpack (2^k) (fp61NttFast k (pack a))

@[macro_inline, expose] def fp61Coeffs (k : Nat) (y : Fp61Vector k) : Fp61Vector k :=
  unpack (2^k) (fp61InttFast k (pack y))

theorem fp61Coeffs_slots (k : Nat) (hk : k ≤ 54) (a : Fp61Vector k) :
    fp61Coeffs k (fp61Slots k a) = a := by
  rw [fp61Coeffs, fp61Slots, pack.eq_def a, fp61NttFast_encode _ hk, pack_unpack,
    fp61InttFast_encode _ hk, backward_forward _ _ _ (roots_inverse k)]
  exact unpack_pack _

theorem fp61Slots_coeffs (k : Nat) (hk : k ≤ 54) (a : Fp61Vector k) :
    fp61Slots k (fp61Coeffs k a) = a := by
  rw [fp61Slots, fp61Coeffs, pack.eq_def a, fp61InttFast_encode _ hk, pack_unpack,
    fp61NttFast_encode _ hk, forward_backward _ _ _ (roots_inverse k)]
  exact unpack_pack _

theorem fp61Slots_horner (k : Nat) (hk : k ≤ 54) (a : Fp61Vector k) (i : Fin (2^k)) :
    fp61Slots k a i = horner F (weight k (root k) i.val) (List.ofFn a) := by
  have hw (m : Nat) (h : k = m+1) : rpow F (root k) (2^m) = (F).neg (F).one := by
    subst k
    exact root_half _ ⟨by omega, hk⟩
  rw [fp61Slots, pack, fp61NttFast_encode _ hk, unpack_encode,
    horner_forward _ _ _ hw _ i.isLt, monos_extend]

theorem fp61Ntt_negacyclic_or_cyclic_mul_eq (k : Nat) (hk : k ≤ 54)
    (a b : Fp61Vector k) (i : Fin (2^k)) :
    fp61Slots k (cyclicMul F a b) i = (F).mul (fp61Slots k a i) (fp61Slots k b i) := by
  rw [fp61Slots_horner _ hk, fp61Slots_horner _ hk, fp61Slots_horner _ hk,
    horner_cyclicMul _ _ _ _ (weight_full k hk i.val)]

theorem fp61Slots_injective (k : Nat) (hk : k ≤ 54) (a b : Fp61Vector k)
    (h : fp61Slots k a = fp61Slots k b) : a = b := by
  rw [← fp61Coeffs_slots k hk a, ← fp61Coeffs_slots k hk b, h]

/-- O(N log N) cyclic product, with only word operations between the
transforms. The coefficient reference cyclicMul is absent from this path. -/
@[expose] def fp61CyclicMulFast (k : Nat) (a b : Array UInt64) : Array UInt64 :=
  fp61InttFast k (Array.zipWith fp61MulExec (fp61NttFast k a) (fp61NttFast k b))

/-- Share the forward twiddle table and reuse the left result for the
pointwise product. An invalid factor forces the reference zip to be empty. -/
@[expose] def fp61CyclicMulOwned (k : Nat) (a b : Array UInt64) : Array UInt64 :=
  if k ≤ 54 ∧ a.size = 2^k ∧ b.size = 2^k then
    let t := twiddles (k-1) (E (root k))
    let x := fft t k a
    let y := fft t k b
    fp61InttFast k (x.mapIdx fun i u => fp61MulExec u (y.getD i 0))
  else #[]

private theorem zipMul_eq_mapIdx (a b : Array UInt64) (h : a.size = b.size) :
    Array.zipWith fp61MulExec a b = a.mapIdx (fun i u => fp61MulExec u (b.getD i 0)) := by
  apply Array.ext (by rw [Array.size_zipWith, Array.size_mapIdx, h, Nat.min_self])
  intro i _ hi
  rw [Array.size_mapIdx, h] at hi
  rw [Array.getElem_zipWith, Array.getElem_mapIdx, ← Array.getElem_eq_getD (h := hi)]

@[csimp] theorem fp61CyclicMulFast_csimp : fp61CyclicMulFast = fp61CyclicMulOwned := by
  funext k a b
  unfold fp61CyclicMulFast fp61CyclicMulOwned fp61NttFast
  by_cases h : k ≤ 54 ∧ a.size = 2^k ∧ b.size = 2^k
  · rw [ite_eq_left h, ite_eq_left (And.intro h.1 h.2.1), ite_eq_left (And.intro h.1 h.2.2)]
    apply congrArg (fp61InttFast k)
    apply zipMul_eq_mapIdx
    rw [fft_csimp]
    unfold fftOwned
    split
    · exact h.2.1.trans h.2.2.symm
    · rw [ditStages_size, ditStages_size, fit_size, fit_size]
  · rw [ite_eq_right h, fp61InttFast]
    apply ite_eq_right
    rintro ⟨hk, he⟩
    have pos := Nat.two_pow_pos k
    rw [← he, Array.size_zipWith, Nat.lt_min] at pos
    apply h
    refine ⟨hk, ?_, ?_⟩
    · by_cases ha : a.size = 2^k
      · exact ha
      · rw [ite_eq_right (show ¬(k ≤ 54 ∧ a.size = 2^k) from fun hh => ha hh.2),
          Array.size_empty] at pos
        exact False.elim (Nat.lt_irrefl _ pos.1)
    · by_cases hb : b.size = 2^k
      · exact hb
      · rw [ite_eq_right (show ¬(k ≤ 54 ∧ b.size = 2^k) from fun hh => hb hh.2),
          Array.size_empty] at pos
        exact False.elim (Nat.lt_irrefl _ pos.2)

theorem fp61Slots_packed (k : Nat) (hk : k ≤ 54) (a : Fp61Vector k) :
    pack (fp61Slots k a) = fp61NttFast k (pack a) := by
  rw [fp61Slots, pack.eq_def a, fp61NttFast_encode _ hk, pack_unpack]

theorem fp61CyclicMulFast_correct (k : Nat) (hk : k ≤ 54) (a b : Fp61Vector k) :
    fp61CyclicMulFast k (pack a) (pack b) = pack (cyclicMul F a b) := by
  have point (u v : Fp61Vector k) :
      Array.zipWith fp61MulExec (pack u) (pack v) = pack (fun i => (F).mul (u i) (v i)) := by
    apply Array.ext (by simp only [pack, Array.size_zipWith, encode_size, Nat.min_self])
    intro i _ hi
    rw [pack, encode_size] at hi
    simp only [Array.getElem_zipWith, pack, encode, tab, Array.getElem_ofFn, extend, hi,
      ↓reduceDIte, mul_enc]
  rw [fp61CyclicMulFast, ← fp61Slots_packed k hk a, ← fp61Slots_packed k hk b, point,
    ← funext (fp61Ntt_negacyclic_or_cyclic_mul_eq k hk a b), fp61Slots_packed k hk, pack,
    fp61NttFast_encode _ hk, fp61InttFast_encode _ hk, backward_forward _ _ _ (roots_inverse k)]

namespace Radix2

/-- Keep the result type polymorphic here. An extra slot argument introduced
by eta expansion would move the whole transform underneath every lookup. -/
@[noinline, nospecialize, expose] def throughWords {V : Type}
    (write : V → Array UInt64) (read : Array UInt64 → V)
    (op : Array UInt64 → Array UInt64) (a : V) : V :=
  read (op (write a))

@[noinline, nospecialize, expose] def productWords {V : Type}
    (write : V → Array UInt64) (read : Array UInt64 → V)
    (op : Array UInt64 → Array UInt64 → Array UInt64) (a b : V) : V :=
  read (op (write a) (write b))

/-- Install the refined product without changing coefficient addition. -/
@[expose] def withProduct {V : Type} (C : Aurora.Prelude.CommRingModel V)
    (product : V → V → V) (eq : product = C.mul) : Aurora.Prelude.CommRingModel V :=
  { C with
    mul := product
    mul_assoc := by rw [eq]; exact C.mul_assoc
    mul_comm := by rw [eq]; exact C.mul_comm
    one_mul := by rw [eq]; exact C.one_mul
    mul_one := by rw [eq]; exact C.mul_one
    zero_mul := by rw [eq]; exact C.zero_mul
    mul_zero := by rw [eq]; exact C.mul_zero
    left_distrib := by rw [eq]; exact C.left_distrib
    right_distrib := by rw [eq]; exact C.right_distrib }

end Radix2

/-- The coefficient ring Fp61[X]/(X^(2^k) − 1) with ordinary wrapped
coefficient sums. Injectivity follows from the actual inverse program. -/
@[expose] def fp61CyclicRing (k : Nat) (hk : k ≤ 54) :
    Aurora.Prelude.CommRingModel (Fp61Vector k) :=
  let ref := cyclicRingModel F (Nat.two_pow_pos k) fun a b h =>
    fp61Slots_injective k hk a b <| funext fun i => by
      rw [fp61Slots_horner _ hk, fp61Slots_horner _ hk, h _ (weight_full k hk i.val)]
  withProduct ref (productWords pack (unpack (2^k)) (fp61CyclicMulFast k)) (by
    funext a b
    rw [productWords, fp61CyclicMulFast_correct k hk, unpack_pack]
    rfl)

theorem fp61CyclicRing_mul (k : Nat) (hk : k ≤ 54) (a b : Fp61Vector k) :
    (fp61CyclicRing k hk).mul a b = cyclicMul F a b := by
  change unpack (2^k) (fp61CyclicMulFast k (pack a) (pack b)) = _
  rw [fp61CyclicMulFast_correct k hk, unpack_pack]

open Aurora.Proof.MoeFold

@[expose] def fp61ConcreteNttHom (k : Nat) (hk : k ≤ 54) :
    RnsNttHom (Fp61Vector k) Fp61 (2^k) (fp61CyclicRing k hk) F where
  nttEval := throughWords pack (unpack (2^k)) (fp61NttFast k)
  map_zero i := by
    change fp61Slots k (fp61CyclicRing k hk).zero i = _
    rw [fp61Slots_horner _ hk]
    exact horner_ofFn_zero F _
  map_add a b i := by
    change fp61Slots k ((fp61CyclicRing k hk).add a b) i =
      (F).add (fp61Slots k a i) (fp61Slots k b i)
    rw [fp61Slots_horner _ hk, fp61Slots_horner _ hk, fp61Slots_horner _ hk]
    exact horner_ofFn_add F a b _
  map_mul a b i := by
    rw [fp61CyclicRing_mul]
    exact fp61Ntt_negacyclic_or_cyclic_mul_eq k hk a b i

/-- Supplies both inverse laws to the rotation and BSGS interface. -/
@[expose] def fp61SlotCodec (k : Nat) (hk : k ≤ 54) : SlotCodec (fp61ConcreteNttHom k hk) where
  pack := throughWords pack (unpack (2^k)) (fp61InttFast k)
  unpack_pack := fp61Slots_coeffs k hk
  pack_unpack := fp61Coeffs_slots k hk

/-- Evaluate the existing baby-step/giant-step schedule on coefficient
vectors and recover the resulting matrix product exactly in slot order. -/
theorem fp61_bsgs_slots (k : Nat) (hk : k ≤ 54) (g₁ g₂ : Nat) (hd : 2^k = g₁*g₂)
    (W : Fin (2^k) → Fp61Vector k) (p : Fp61Vector k) :
    fp61Slots k ((fp61SlotCodec k hk).bsgs g₁ g₂ W p).1 = matVecDiag F W (fp61Slots k p) :=
  (bsgs_galois_matVec_exact_and_keyswitches (fp61SlotCodec k hk) g₁ g₂ hd W p).1

end Aurora.Exec.FieldsSoA
end
