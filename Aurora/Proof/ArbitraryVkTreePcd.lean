module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanSingleOpening
public import Aurora.Proof.SplitEqSvoSumcheck
public import Aurora.OS.Evolution.SkewRatchet
public import Aurora.Exec.FlatHeap256
meta import Aurora.Proof.SpartanSingleOpening
meta import Aurora.Proof.SplitEqSvoSumcheck
meta import Aurora.OS.Evolution.SkewRatchet
meta import Aurora.Exec.FlatHeap256
import all Aurora.Exec.JaggedOpening
import all Aurora.Proof.VirtualReduction
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# A Fiat–Shamir accumulator for a tree of Mosaic receipts

The verifier reads every leaf and replays every join. One registry fixes
an abstract contract and a set of certified concrete implementations.
Only the latter's digests identify merge jobs. A regular key is evaluated
once by the carry algorithm. All remaining sparse matrices participate
in one sumcheck and share the final row and column weights.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.ArbitraryVkTreePcd

open Aurora.Prelude Aurora.Core.Syntax Aurora.Proof.FoldCore
open Aurora.Proof.MosaicHolography Aurora.Proof.PresSquares Aurora.Proof.JaggedRound
open Aurora.Proof.TensorCarryKeyWeight
open Aurora.Exec.JaggedOpening (natWords natWords_append_inj)
open Aurora.Exec.KeccakDuplexMerkle (keccakLeafHash256)

/-! ## Registered progression matrices -/

structure ProgressionKey (nu : Nat) where
  off : Nat
  base : Nat
  count : Nat
  strideX : Nat
  strideY : Nat
  mono : Bool
  deriving DecidableEq, Inhabited

variable {nu : Nat} {R : Type}

namespace ProgressionKey

/-- Domain tag, width, five self-delimiting naturals and one mode bit. -/
@[expose] def words (k : ProgressionKey nu) : List UInt64 :=
  0x50524f47564b3031 :: (natWords nu ++ (natWords k.off ++ (natWords k.base ++
    (natWords k.count ++ (natWords k.strideX ++ (natWords k.strideY ++
    [if k.mono then 1 else 0]))))))

theorem words_injective (a b : ProgressionKey nu) (h : a.words = b.words) : a = b := by
  obtain ⟨ao,ab,ac,ax,ay,am⟩ := a
  obtain ⟨bo,bb,bc,bx,by',bm⟩ := b
  dsimp only [words] at h
  have h := List.append_cancel_left (List.cons.inj h).2
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  cases am <;> cases bm <;> first | rfl | simp at h

theorem words_width {m : Nat} (a : ProgressionKey nu) (b : ProgressionKey m)
    (h : a.words = b.words) : nu = m :=
  (natWords_append_inj nu m _ _ (List.cons.inj h).2).1

@[expose] def vk (k : ProgressionKey nu) : Hash256 := keccakLeafHash256 k.words.toArray

@[expose] def Collision (a b : ProgressionKey nu) : Prop :=
  a.words ≠ b.words ∧ keccakLeafHash256 a.words.toArray = keccakLeafHash256 b.words.toArray

theorem recover (a b : ProgressionKey nu) (h : a.vk = b.vk) :
    a = b ∨ a.Collision b := by
  by_cases he : a.words = b.words
  · exact .inl (words_injective a b he)
  · exact .inr ⟨he,h⟩

@[expose] def matrix (C : CommRingModel R) (k : ProgressionKey nu) :=
  progressionMatrix C nu k.off k.base k.count k.strideX k.strideY k.mono

end ProgressionKey

open Aurora.Exec
open Aurora.Exec.Circuit384 (gf192_cancel)

open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel gf192Zero gf192One)
open Aurora.Proof.MBP Aurora.Proof.VirtualSpartanMosaic

namespace ProgressionKey

/-- Order of the pair of strides in the product of two cyclic address
spaces. This also covers constant strides, empty runs and zero-bit rows. -/
@[expose] def period (k : ProgressionKey nu) : Nat :=
  2^nu / Nat.gcd (2^nu) (Nat.gcd k.strideX k.strideY)

private theorem period_dvd_iff (k : ProgressionKey nu) (d : Nat) :
    k.period ∣ d ↔ 2^nu ∣ d * k.strideX ∧ 2^nu ∣ d * k.strideY := by
  rw [period, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))),
    Nat.dvd_gcd_mul_iff_dvd_mul, Nat.mul_comm (Nat.gcd _ _) d,
    ← Nat.gcd_mul_left, Nat.dvd_gcd_iff]

/-- No scan, even on a wrapped progression of length 2^nu. -/
@[expose] def distinctPairs (k : ProgressionKey nu) : Bool := decide (k.count ≤ k.period)

theorem distinctPairs_iff (k : ProgressionKey nu) :
    k.distinctPairs = true ↔ ∀ i j : Fin k.count,
      (bits nu (k.off + i.val * k.strideX), bits nu (k.base + i.val * k.strideY)) =
      (bits nu (k.off + j.val * k.strideX), bits nu (k.base + j.val * k.strideY)) → i = j := by
  rw [distinctPairs, decide_eq_true_eq]
  constructor
  · intro fit i j eq
    have step (a s u v : Nat) (h : bits nu (a + u*s) = bits nu (a + v*s)) :
        2^nu ∣ (u-v)*s := by
      have e := Nat.sub_mod_eq_zero_of_mod_eq ((bits_eq_iff_mod_eq nu _ _).mp h)
      rw [Nat.add_sub_add_left, ← Nat.sub_mul] at e
      exact Nat.dvd_of_mod_eq_zero e
    obtain ⟨hx,hy⟩ := Prod.mk.inj eq
    have left := Nat.eq_zero_of_dvd_of_lt
      ((k.period_dvd_iff (i.val-j.val)).mpr ⟨step _ _ _ _ hx, step _ _ _ _ hy⟩)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le i.isLt fit))
    have right := Nat.eq_zero_of_dvd_of_lt
      ((k.period_dvd_iff (j.val-i.val)).mpr ⟨step _ _ _ _ hx.symm, step _ _ _ _ hy.symm⟩)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le j.isLt fit))
    exact Fin.ext (by omega)
  · intro inj
    apply Nat.le_of_not_gt
    intro short
    have pos : 0 < k.period := Nat.div_gcd_pos_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    have wrap (a s : Nat) (h : 2^nu ∣ k.period * s) :
        bits nu (a + k.period * s) = bits nu (a + 0 * s) := by
      rw [bits_eq_iff_mod_eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero,
        Nat.mod_mod, Nat.zero_mul, Nat.add_zero]
    obtain ⟨hx,hy⟩ := (k.period_dvd_iff k.period).mp (Nat.dvd_refl _)
    have e := inj ⟨k.period, short⟩ ⟨0, Nat.lt_trans pos short⟩
      (Prod.ext (wrap k.off _ hx) (wrap k.base _ hy))
    exact (Nat.ne_of_gt pos) (congrArg Fin.val e)

/-- Equality-mode incidence is zero or one. Several different columns
may still contribute to the same row. -/
theorem zero_or_one (k : ProgressionKey nu) (ok : k.distinctPairs = true)
    (mode : k.mono = false) (x y : Fin nu → Bool) :
    k.matrix gf192RingModel x y = gf192Zero ∨ k.matrix gf192RingModel x y = gf192One := by
  rw [matrix, mode, progressionMatrix_distinct gf192RingModel _ _ _ _ _ _ _
    (k.distinctPairs_iff.mp ok)]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A copy, as opposed to a sum of different columns, needs unique
destinations. Check this by replacing the second stride with zero. -/
@[expose] def distinctRows (k : ProgressionKey nu) : Bool :=
  ({k with strideY := 0} : ProgressionKey nu).distinctPairs

theorem derived_copy (k : ProgressionKey nu) (ok : k.distinctRows = true)
    (mode : k.mono = false) {L : MosaicSubcubeLayout}
    (seg : VirtualDerivedSegment GF192Word L nu) (tables : Tables GF192Word) :
    (∀ t : Fin k.count,
      derived gf192RingModel seg tables (k.matrix gf192RingModel)
        (bits nu (k.off + t.val * k.strideX)) =
      mixture gf192RingModel seg tables (bits nu (k.base + t.val * k.strideY))) ∧
    (∀ x : Fin nu → Bool, (∀ i : Fin k.count, x ≠ bits nu (k.off + i.val * k.strideX)) →
      derived gf192RingModel seg tables (k.matrix gf192RingModel) x = gf192Zero) := by
  rw [matrix, mode]
  apply derived_strided_copy
  intro i j h
  exact (distinctPairs_iff {k with strideY := 0}).mp ok i j (Prod.ext h (by simp))

/-- Bound the two carry dimensions independently. Both equality and
monomial mode retain the exact truncated pair check. -/
@[expose] def admitted (k : ProgressionKey nu) : Bool :=
  decide (k.strideX ≤ 32) && decide (k.strideY ≤ 32) && k.distinctPairs

theorem admitted_zero_or_one (k : ProgressionKey nu) (ok : k.admitted = true)
    (mode : k.mono = false) (x y : Fin nu → Bool) :
    k.matrix gf192RingModel x y = gf192Zero ∨ k.matrix gf192RingModel x y = gf192One :=
  k.zero_or_one (Bool.and_eq_true_iff.mp ok).2 mode x y

theorem words_append_inj (a b : ProgressionKey nu) (xs ys : List UInt64)
    (h : a.words ++ xs = b.words ++ ys) : a = b ∧ xs = ys := by
  obtain ⟨ao,ab,ac,ax,ay,am⟩ := a
  obtain ⟨bo,bb,bc,bx,by',bm⟩ := b
  simp only [words, List.cons_append, List.append_assoc] at h
  have h := List.append_cancel_left (List.cons.inj h).2
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  cases am <;> cases bm <;> simp_all

end ProgressionKey

/-! ## Sparse matrix descriptions and one-point evaluation -/

structure SparkEntry (nu : Nat) where
  row : Fin (2^nu)
  col : Fin (2^nu)
  val : GF192Word
  deriving DecidableEq

structure SparkKey (nu : Nat) where
  entries : List (SparkEntry nu)
  deriving DecidableEq, Inhabited

namespace SparkEntry

@[inline, expose] def index (e : SparkEntry nu) : Nat := e.row.val * 2^nu + e.col.val

@[expose] def words (e : SparkEntry nu) : List UInt64 :=
  natWords e.row.val ++ (natWords e.col.val ++ [e.val.w0,e.val.w1,e.val.w2])

theorem words_append_inj (a b : SparkEntry nu) (xs ys : List UInt64)
    (h : a.words ++ xs = b.words ++ ys) : a = b ∧ xs = ys := by
  obtain ⟨ar,ac,⟨a₀,a₁,a₂⟩⟩ := a
  obtain ⟨br,bc,⟨b₀,b₁,b₂⟩⟩ := b
  simp only [words, List.append_assoc] at h
  obtain ⟨hr,h₁⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hc,h₂⟩ := natWords_append_inj _ _ _ _ h₁
  cases Fin.ext hr
  cases Fin.ext hc
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₂
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h₂
  exact ⟨rfl,rfl⟩

end SparkEntry

namespace SparkKey

/-- Require the nonzero entries in strict row-major order. This scans
the list once, keeping the least permitted index. -/
@[expose] def scan : Nat → List (SparkEntry nu) → Bool
  | _, [] => true
  | low, e :: es =>
    decide (low ≤ e.index) && decide (e.val ≠ gf192Zero) && scan (e.index+1) es

@[expose] def admitted (k : SparkKey nu) : Bool := scan 0 k.entries

theorem admitted_spec (k : SparkKey nu) (ok : k.admitted = true) :
    (∀ e ∈ k.entries, e.val ≠ gf192Zero) ∧ k.entries.Pairwise (fun a b => a.index < b.index) := by
  suffices ∀ (es : List (SparkEntry nu)) (low : Nat), scan low es = true →
      (∀ e ∈ es, low ≤ e.index ∧ e.val ≠ gf192Zero) ∧
      es.Pairwise (fun a b => a.index < b.index) by
    have h := this k.entries 0 ok
    exact ⟨fun e m => (h.1 e m).2,h.2⟩
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro low h
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rest,pw⟩ := ih (e.index+1) h.2
    rw [List.forall_mem_cons, List.pairwise_cons]
    exact ⟨⟨h.1,fun a m => ⟨Nat.le_trans h.1.1
      (Nat.le_of_lt (rest a m).1), (rest a m).2⟩⟩,fun a m => (rest a m).1,pw⟩

/-- SPARKVK1, arity, count, then the two addresses and three full
coefficient limbs of every entry. -/
@[expose] def words (k : SparkKey nu) : List UInt64 :=
  0x535041524b564b31 :: (natWords nu ++
    (natWords k.entries.length ++ k.entries.flatMap SparkEntry.words))

private theorem entries_append_inj (a b : List (SparkEntry nu)) (xs ys : List UInt64)
    (len : a.length = b.length)
    (h : a.flatMap SparkEntry.words ++ xs = b.flatMap SparkEntry.words ++ ys) :
    a = b ∧ xs = ys := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,h⟩
    | cons => contradiction
  | cons e a ih =>
    cases b with
    | nil => contradiction
    | cons f b =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl,h₁⟩ := e.words_append_inj f _ _ h
      obtain ⟨rfl,rfl⟩ := ih b (Nat.succ.inj len) h₁
      exact ⟨rfl,rfl⟩

theorem words_append_inj (a b : SparkKey nu) (xs ys : List UInt64)
    (h : a.words ++ xs = b.words ++ ys) : a = b ∧ xs = ys := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  simp only [words, List.cons_append, List.append_assoc] at h
  have h := List.append_cancel_left (List.cons.inj h).2
  obtain ⟨len,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,rfl⟩ := entries_append_inj a b xs ys len h
  exact ⟨rfl,rfl⟩

theorem words_injective (a b : SparkKey nu) (h : a.words = b.words) : a = b :=
  (words_append_inj a b [] [] (by rw [List.append_nil,List.append_nil,h])).1

theorem words_width {m : Nat} (a : SparkKey nu) (b : SparkKey m)
    (h : a.words = b.words) : nu = m :=
  (natWords_append_inj nu m _ _ (List.cons.inj h).2).1

@[expose] def vk (k : SparkKey nu) : Hash256 := keccakLeafHash256 k.words.toArray

@[expose] def Collision (a b : SparkKey nu) : Prop :=
  a.words ≠ b.words ∧ keccakLeafHash256 a.words.toArray = keccakLeafHash256 b.words.toArray

theorem recover (a b : SparkKey nu) (h : a.vk = b.vk) : a = b ∨ a.Collision b := by
  by_cases eq : a.words = b.words
  · exact .inl (words_injective a b eq)
  · exact .inr ⟨eq,h⟩

/-- Each stored coefficient contributes once. Uncached evaluation computes
two basis weights per entry. Cached evaluation reads both by address. -/
@[inline, expose] def contract (k : SparkKey nu) (u v : Fin (2^nu) → GF192Word) : GF192Word :=
  let F := gf192RingModel
  k.entries.foldr (fun e t => F.add (F.mul e.val (F.mul (u e.row) (v e.col))) t) F.zero

@[expose] def eval (k : SparkKey nu) (x y : Fin nu → GF192Word) : GF192Word :=
  k.contract (fun i => eqBasis gf192RingModel x (bits nu i.val))
    (fun j => eqBasis gf192RingModel y (bits nu j.val))

@[expose] def matrix (k : SparkKey nu) : Matrix GF192Word nu :=
  fun a b => k.eval (gf192RingModel.ofBoolVec a) (gf192RingModel.ofBoolVec b)

open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1 mul_cubeSum1 sumRange)

private theorem mle2_weighted_add (C : CommRingModel R) (M N : Matrix R nu)
    (a : R) (x y : Fin nu → R) :
    mle2 C (fun i j => C.add (C.mul a (M i j)) (N i j)) x y =
      C.add (C.mul a (mle2 C M x y)) (mle2 C N x y) := by
  simp only [mle2, mle_eq_cubeSum1, C.left_distrib, cube_add, mul_cubeSum1]
  refine congrArg (fun t => C.add t _) ?_
  apply congrArg (cubeSum1 C)
  funext z
  rw [← C.mul_assoc, C.mul_comm _ a, C.mul_assoc]

private theorem mle2_single (C : CommRingModel R) (i j : Nat) (x y : Fin nu → R) :
    mle2 C (fun u v => C.mul
      (eqBasis C (C.ofBoolVec u) (bits nu i))
      (eqBasis C (C.ofBoolVec v) (bits nu j))) x y =
    C.mul (eqBasis C x (bits nu i)) (eqBasis C y (bits nu j)) := by
  have eq := (evalStridedCarryFast_eq_mle2 C x y i j 1 0 0 false).symm.trans
    (evalStridedCarryFast_eq_progression_mle C x y i j 1 0 0 false)
  have pt : progressionMatrix C nu i j 1 0 0 false = fun u v => C.mul
      (eqBasis C (C.ofBoolVec u) (bits nu i)) (eqBasis C (C.ofBoolVec v) (bits nu j)) := by
    funext u v
    simp only [progressionMatrix, progressionMLE, sumRange, term, tensorBasis,
      Bool.false_eq_true, ↓reduceIte, C.zero_add, Nat.zero_mul, Nat.add_zero]
  rw [pt] at eq
  simpa only [progressionMLE, sumRange, term, tensorBasis,
    Bool.false_eq_true, ↓reduceIte, C.zero_add, Nat.zero_mul, Nat.add_zero] using eq

private theorem mle2_zero (C : CommRingModel R) (x y : Fin nu → R) :
    mle2 C (fun _ _ => C.zero) x y = C.zero := by
  have eq := (evalStridedCarryFast_eq_mle2 C x y 0 0 0 0 0 false).symm.trans
    (evalStridedCarryFast_eq_progression_mle C x y 0 0 0 0 0 false)
  have pt : progressionMatrix C nu 0 0 0 0 0 false = fun _ _ => C.zero := by
    funext x y
    rfl
  rw [pt] at eq
  exact eq

/-- Equality to the dense MLE does not need ordering or sparsity
assumptions. Coincident coordinates would sum their coefficients. -/
theorem eval_eq (k : SparkKey nu) (x y : Fin nu → GF192Word) :
    k.eval x y = mle2 gf192RingModel k.matrix x y := by
  obtain ⟨es⟩ := k
  induction es with
  | nil => exact (mle2_zero gf192RingModel x y).symm
  | cons e es ih =>
    let F := gf192RingModel
    let t : SparkKey nu := ⟨es⟩
    change F.add (F.mul e.val (F.mul
      (eqBasis F x (bits nu e.row.val)) (eqBasis F y (bits nu e.col.val)))) (t.eval x y) =
      mle2 F (fun i j => F.add (F.mul e.val (F.mul
        (eqBasis F (F.ofBoolVec i) (bits nu e.row.val))
        (eqBasis F (F.ofBoolVec j) (bits nu e.col.val)))) (t.matrix i j)) x y
    rw [mle2_weighted_add, mle2_single]
    exact congrArg (F.add _) ih

open Aurora.Proof.SplitEqSvoSumcheck (eqTable eqTable_get fullEq fullEq_cons)

/-- All little-endian weights, one multiplication per internal node.
The caller shares these arrays across all matrices queried at one point. -/
@[expose] def basisTable (x : Fin nu → GF192Word) : Array GF192Word :=
  eqTable gf192RingModel (List.ofFn x)

private theorem fullEq_ofFn (C : CommRingModel R) (x : Fin nu → R) (i : Nat) :
    fullEq C (List.ofFn x) i = eqBasis C x (bits nu i) := by
  induction nu generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, fullEq_cons, ih, eqBasis, C.mul_comm]
    have tail : tailFin (bits (n+1) i) = bits n (i/2) := funext fun j => Nat.testBit_succ i j.val
    rw [tail]
    simp only [headFin, bits, Nat.testBit_zero] <;> rfl

theorem basisTable_get (x : Fin nu → GF192Word) :
    (arrayRow gf192RingModel (basisTable x) : Fin (2^nu) → GF192Word) =
      fun i => eqBasis gf192RingModel x (bits nu i.val) := by
  funext i
  rw [arrayRow, basisTable, eqTable_get _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
    fullEq_ofFn]

@[expose] def evalCached (k : SparkKey nu) (xs ys : Array GF192Word) : GF192Word :=
  k.contract (arrayRow gf192RingModel xs) (arrayRow gf192RingModel ys)

theorem evalCached_eq (k : SparkKey nu) (x y : Fin nu → GF192Word) :
    k.evalCached (basisTable x) (basisTable y) = k.eval x y := by
  rw [evalCached, basisTable_get, basisTable_get, eval]

end SparkKey

/-- The regular and sparse formats have different leading words. Regular
digests remain exactly the original progression digests. -/
inductive RouterKey (nu : Nat) where
  | regular (key : ProgressionKey nu)
  | spark (key : SparkKey nu)
  deriving DecidableEq, Inhabited

namespace RouterKey

@[expose] def words : RouterKey nu → List UInt64
  | .regular k => k.words
  | .spark k => k.words

theorem words_append_inj (a b : RouterKey nu) (xs ys : List UInt64)
    (h : a.words ++ xs = b.words ++ ys) : a = b ∧ xs = ys := by
  have tags : (0x50524f47564b3031 : UInt64) ≠ 0x535041524b564b31 := by decide
  cases a <;> cases b
  · obtain ⟨rfl,rfl⟩ := ProgressionKey.words_append_inj _ _ xs ys h
    exact ⟨rfl,rfl⟩
  · exact False.elim (tags (List.cons.inj h).1)
  · exact False.elim (tags (List.cons.inj h).1.symm)
  · obtain ⟨rfl,rfl⟩ := SparkKey.words_append_inj _ _ xs ys h
    exact ⟨rfl,rfl⟩

theorem words_injective (a b : RouterKey nu) (h : a.words = b.words) : a = b :=
  (words_append_inj a b [] [] (by rw [List.append_nil,List.append_nil,h])).1

theorem words_width {m : Nat} (a : RouterKey nu) (b : RouterKey m)
    (h : a.words = b.words) : nu = m := by
  cases a <;> cases b <;> exact (natWords_append_inj nu m _ _ (List.cons.inj h).2).1

@[expose] def vk (k : RouterKey nu) : Hash256 := keccakLeafHash256 k.words.toArray

@[expose] def Collision (a b : RouterKey nu) : Prop :=
  a.words ≠ b.words ∧ keccakLeafHash256 a.words.toArray = keccakLeafHash256 b.words.toArray

theorem recover (a b : RouterKey nu) (h : a.vk = b.vk) : a = b ∨ a.Collision b := by
  by_cases eq : a.words = b.words
  · exact .inl (words_injective a b eq)
  · exact .inr ⟨eq,h⟩

@[expose] def admitted : RouterKey nu → Bool
  | .regular k => k.admitted
  | .spark k => k.admitted

@[expose] def matrix : RouterKey nu → Matrix GF192Word nu
  | .regular k => k.matrix gf192RingModel
  | .spark k => k.matrix

@[expose] def eval (k : RouterKey nu) (x y : Fin nu → GF192Word) : GF192Word :=
  match k with
  | .regular r => evalStridedCarryFast gf192RingModel x y
      r.off r.base r.count r.strideX r.strideY r.mono
  | .spark s => s.eval x y

theorem eval_eq (k : RouterKey nu) (x y : Fin nu → GF192Word) :
    k.eval x y = mle2 gf192RingModel k.matrix x y := by
  cases k with
  | regular r =>
    exact evalStridedCarryFast_eq_mle2 gf192RingModel x y r.off r.base r.count r.strideX r.strideY r.mono
  | spark s => exact s.eval_eq x y

end RouterKey

/-! ## Semantic keys, concrete routers and the OS floor -/

section SemanticKeys

open Aurora.Meta.SkewTower (CompCat)
open Aurora.OS.Evolution
open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel gf192One gf192Zero)
open Aurora.Proof.VirtualSpartanMosaic.Spartan

variable {L : MosaicSubcubeLayout}

/-- The verifier resolves a semantic name once for the whole tree. Its contract
interprets public ports together with the committed tables. The port map
fixes which linear forms the implementation is allowed to route. -/
structure SemanticSpec where
  semVk : Hash256
  A : CompCat
  floor : AbstractFloorSpec A
  before : LeafPorts → A.State
  after : LeafPorts → A.State
  Step : LeafPorts → Tables GF192Word → Prop
  step_run : ∀ p v, Step p v →
    floor.FloorInv (before p) ∧ Nonempty (A.Hom (before p) (after p))
  PortMap : Type
  checkPorts : ∀ {layout : MosaicSubcubeLayout} {width : Nat},
    PortMap → LeafPorts → LeafStatement layout width → Bool

/-- The registered map must work for every layout and every witness table.
Only its data is used during replay. The proof is supplied at registration. -/
structure GearRefinement (S : SemanticSpec) (k : RouterKey nu) where
  portMap : S.PortMap
  refines : ∀ {layout : MosaicSubcubeLayout} (p : LeafPorts)
      (s : LeafStatement layout nu) (tables : Tables GF192Word),
    p.semVk = S.semVk → s.implVk = k.vk → S.checkPorts portMap p s = true →
    LocalSpartanSat s k.matrix p tables →
    S.Step p tables

structure SemanticSpec.Holds (S : SemanticSpec) (p : LeafPorts) (tables : Tables GF192Word) : Prop where
  step : S.Step p tables
  floorBefore : S.floor.FloorInv (S.before p)
  run : Nonempty (S.A.Hom (S.before p) (S.after p))
  floorAfter : S.floor.FloorInv (S.after p)

section Refinements
variable {S : SemanticSpec} {k : RouterKey nu}

@[expose] def GearRefinement.check (g : GearRefinement S k)
    (p : LeafPorts) (s : LeafStatement L nu) : Bool :=
  hash256EqB p.semVk S.semVk && S.checkPorts g.portMap p s

theorem GearRefinement.check_iff (g : GearRefinement S k)
    (p : LeafPorts) (s : LeafStatement L nu) :
    g.check p s = true ↔ p.semVk = S.semVk ∧ S.checkPorts g.portMap p s = true := by
  simp only [check, Bool.and_eq_true, hash256EqB_eq_true_iff]

/-- Apply the registered refinement only after the deferred claim is settled.
The registry supplies the implementation key equality from its cached digest.
The abstract arrow carries the OS floor across the very same RAM boundary. -/
theorem GearRefinement.sound (g : GearRefinement S k)
    (p : LeafPorts) (s : LeafStatement L nu) (tables : Tables GF192Word)
    (hc : g.check p s = true) (impl : s.implVk = k.vk)
    (he : LocalSpartanSat s k.matrix p tables) :
    p.semVk = S.semVk ∧ s.implVk = k.vk ∧
    S.Holds p tables := by
  obtain ⟨sem, hp⟩ := (g.check_iff p s).mp hc
  have step := g.refines p s tables sem impl hp he
  obtain ⟨start, ⟨run⟩⟩ := S.step_run p _ step
  exact ⟨sem, impl, step, start, ⟨run⟩, S.floor.floor_step start run⟩

/-- Transport the holder's witness along the accepted step, then use the OS
upgrade certificate to realize a concrete exit from the *post*-state. -/
theorem SemanticSpec.Holds.exit_after_upgrade {p : LeafPorts} {tables : Tables GF192Word}
    (ok : S.Holds p tables) {C D : CompCat} {old : ConcreteSkewBundle S.A C}
    {next : ConcreteSkewBundle S.A D} (live : SkewFloorLiveCert S.floor old)
    (upgrade : SkewParetoRatchet S.floor old next)
    (w : S.floor.WitA.Wit (S.before p)) (hw : S.floor.WitA.Valid (S.before p) w) :
    ∃ f : S.A.Hom (S.before p) (S.after p),
      let ex := executeRansomFreeExit (transportSkewFloorLive upgrade live)
        (S.after p) ok.floorAfter (S.floor.WitA.stepWit f w)
      next.impl.oAbstractState ex.departObs = S.after p ∧
      S.floor.FloorInv (next.impl.rAbstractState ex.arriveReal) ∧
      S.floor.ExitTarget (next.impl.rAbstractState ex.arriveReal) ∧
      next.WitC.Valid (next.impl.rConcreteState ex.arriveReal) ex.concreteWit := by
  obtain ⟨f⟩ := ok.run
  exact ⟨f, executeRansomFreeExit_sound (transportSkewFloorLive upgrade live)
    (S.after p) ok.floorAfter _ (S.floor.WitA.stepWit_valid f w hw)⟩

end Refinements

/-! ### Committed withdrawal and multiplicative authorization

The first four packed coordinates are the price word, address, pre-balance
and post-balance. The price's low three bits select the debit. A third
segment holds the authorization product for the routed values. The verifier
fixes all three projections and the public slice independently of the sender. -/

namespace MultiVk

@[expose] def diagonalKey : SparkKey 1 := ⟨[⟨0,0,⟨3,0,0⟩⟩,⟨1,1,⟨5,0,0⟩⟩]⟩

@[expose] def upperKey : SparkKey 1 :=
  ⟨[⟨0,0,gf192One⟩,⟨0,1,⟨2,0,0⟩⟩,⟨1,1,⟨7,0,0⟩⟩]⟩

end MultiVk

namespace Regression

@[expose] def cold : RouterKey 1 := .regular ⟨0,0,2,1,1,false⟩
@[expose] def hot : RouterKey 1 := .regular ⟨0,1,2,1,1,false⟩
@[expose] def diagonal : RouterKey 1 := .spark MultiVk.diagonalKey
@[expose] def upper : RouterKey 1 := .spark MultiVk.upperKey

end Regression

@[expose] def pocketDebit (v : GF192Word) : Nat := v.w0.toNat % 8 + 1

@[expose] def pocketState (b : Nat) : TwoPocketAbstract := ⟨b, 0, 100 - b, 0⟩

@[expose] def pocketSlot (p : LeafPorts) : RamSlotVal := p.ram.headD default

@[expose] def PocketStep (addr : Nat) (p : LeafPorts) (v : GF192Word) : Prop :=
  p.inputs = [v.w0, v.w1, v.w2] ∧
  p.ram = [⟨addr, (pocketSlot p).preVal, (pocketSlot p).postVal⟩] ∧
  (pocketSlot p).preVal ≤ 100 ∧
  (pocketSlot p).postVal + pocketDebit v = (pocketSlot p).preVal

instance (addr : Nat) (p : LeafPorts) (v : GF192Word) : Decidable (PocketStep addr p v) := by
  unfold PocketStep
  infer_instance

@[expose] def pocketLayout : MosaicSubcubeLayout :=
  ⟨3, #[⟨1,#[false,false]⟩,⟨1,#[true,false]⟩,⟨1,#[false,true]⟩]⟩

@[expose] def pocketStatement (vk : Hash256) : LeafStatement pocketLayout 1 :=
  ⟨vk, by decide, [⟨⟨0, by decide⟩, rfl, gf192One⟩],
    [⟨⟨1, by decide⟩, rfl, gf192One⟩], [⟨⟨2, by decide⟩, rfl, gf192One⟩], 0⟩

@[expose] def pocketKeys : List (RouterKey 1) :=
  [Regression.cold, Regression.hot, Regression.diagonal, Regression.upper]

@[expose] def pocketTables (pre post : Nat) (v auth : GF192Word) : Tables GF192Word :=
  fun i n y =>
    let second := if h : 0 < n then y ⟨0,h⟩ else false
    match i with
    | 0 => if second then gf192Zero else v
    | 1 => ⟨UInt64.ofNat (if second then post else pre),0,0⟩
    | 2 => if second then gf192Zero else auth
    | _ => gf192Zero

@[expose] def pocketPrice (p : LeafPorts) : GF192Word :=
  (inputWords p.inputs).headD gf192Zero

@[expose] def pocketSources (xs : List (Source GF192Word L nu)) :=
  xs.map fun x => (x.i.val, x.coeff)

private theorem pocketSources_inj (xs ys : List (Source GF192Word L nu))
    (h : pocketSources xs = pocketSources ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      obtain ⟨ab,rest⟩ := List.cons.inj h
      obtain ⟨i, hi, c⟩ := a
      obtain ⟨j, hj, d⟩ := b
      have ij : i = j := Fin.ext (Prod.mk.inj ab).1
      have cd : c = d := (Prod.mk.inj ab).2
      cases ij
      cases cd
      rw [ih ys rest]

/-- The port check is public. The proof of the withdrawal also needs
the authenticated witness projection and the product relation. -/
@[expose] def PocketShape (s : LeafStatement L nu) : Prop :=
  L = pocketLayout ∧ nu = 1 ∧ s.start = 0 ∧
  pocketSources s.a = [(0,gf192One)] ∧ pocketSources s.b = [(1,gf192One)] ∧
  pocketSources s.c = [(2,gf192One)]

instance (s : LeafStatement L nu) : Decidable (PocketShape s) := by
  unfold PocketShape
  infer_instance

private theorem pocketShape_eq (s : LeafStatement pocketLayout 1) (ok : PocketShape s) :
    s = pocketStatement s.implVk := by
  obtain ⟨_,_,start,ha,hb,hc⟩ := ok
  have ea := pocketSources_inj s.a (pocketStatement s.implVk).a ha
  have eb := pocketSources_inj s.b (pocketStatement s.implVk).b hb
  have ec := pocketSources_inj s.c (pocketStatement s.implVk).c hc
  obtain ⟨vk,valid,a,b,c,t⟩ := s
  change t = 0 at start
  change a = (pocketStatement vk).a at ea
  change b = (pocketStatement vk).b at eb
  change c = (pocketStatement vk).c at ec
  subst t a b c
  rfl

@[expose] def pocketEnabled (k : RouterKey nu) : Bool :=
  if h : nu = 1 then decide ((h ▸ k : RouterKey 1) ∈ pocketKeys) else false

@[expose] def PocketWithdrawal (p : LeafPorts) (tables : Tables GF192Word) : Prop :=
  PocketStep 0 p (tables 0 1 (fun _ => false)) ∧
    ∃ k ∈ pocketKeys, LocalSpartanSat (pocketStatement k.vk) k.matrix p tables

@[expose] def pocketSpec : SemanticSpec where
  semVk := keccakLeafHash256 #[0x504f434b45543032, 0, 100, 8, 1]
  A := PocketVaultCat
  floor := pocketVaultSpec
  before p := pocketState (pocketSlot p).preVal
  after p := pocketState (pocketSlot p).postVal
  Step := PocketWithdrawal
  step_run p tables h := by
    obtain ⟨_, _, bound, debit⟩ := h.1
    refine ⟨?_, ⟨⟨?_⟩⟩⟩
    · dsimp only [pocketVaultSpec, twoPocketSum, pocketState]
      omega
    · dsimp only [twoPocketSum, pocketState]
      exact ⟨by omega, by omega, by omega, Nat.le_refl _⟩
  PortMap := Bool
  checkPorts enabled p s := enabled && decide (PocketShape s ∧ PocketStep 0 p (pocketPrice p))

private theorem pocketRead (p : LeafPorts) (tables : Tables GF192Word) (v : GF192Word)
    (hp : p.inputs = [v.w0,v.w1,v.w2]) (h : PortsBound pocketLayout 0 p tables) :
    tables 0 1 (fun _ => false) = v := by
  have read := h.2
  rw [portWords, hp, inputWords, inputWords, List.cons_append, List.nil_append, ReadBack] at read
  have zeros : bits pocketLayout.ambientVars 0 = fun _ => false :=
    funext fun i => Nat.zero_testBit i.val
  rw [zeros] at read
  have proj : projectSubcubePrefix 1 (fun _ : Fin 3 => false) = fun _ => false := by
    funext i
    rw [projectSubcubePrefix]
    split <;> rfl
  rw [← proj]
  exact read.1

@[expose] def pocketGear (k : RouterKey nu) : GearRefinement pocketSpec k where
  portMap := pocketEnabled k
  refines {L} p s tables _ impl hp sat := by
    obtain ⟨enabled, shape, debit⟩ :=
      (show pocketEnabled k = true ∧ PocketShape s ∧ PocketStep 0 p (pocketPrice p) from by
        simpa only [pocketSpec, Bool.and_eq_true, decide_eq_true_eq] using hp)
    have layout := shape.1
    have width := shape.2.1
    subst L nu
    have eq := (pocketShape_eq s shape).trans (congrArg pocketStatement impl)
    rw [eq] at sat
    have member : k ∈ pocketKeys := by
      simpa only [pocketEnabled, ↓reduceDIte, decide_eq_true_eq] using enabled
    refine ⟨?_, k, member, sat⟩
    rw [pocketRead p tables (pocketPrice p) debit.1 sat.2]
    exact debit

@[expose] def pocketPorts (pre post : Nat) (v : GF192Word) : LeafPorts where
  semVk := pocketSpec.semVk
  inputs := [v.w0, v.w1, v.w2]
  ram := [⟨0, pre, post⟩]

/-- The cold router copies either row. The proof uses distinct destinations,
so no Boolean entry of the authorization column is omitted. -/
private theorem cold_copy (s : VirtualDerivedSegment GF192Word pocketLayout 1)
    (tables : Tables GF192Word) (x : Fin 1 → Bool) :
    derived gf192RingModel s tables Regression.cold.matrix x = mixture gf192RingModel s tables x := by
  let r : ProgressionKey 1 := ⟨0,0,2,1,1,false⟩
  let i : Fin r.count := if x 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have eq : x = bits 1 (r.off + i.val * r.strideX) := by
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    rw [hj]
    cases b : x 0 <;>
      simp only [i,b, Bool.false_eq_true, ↓reduceIte, bits, Fin.val_zero, Nat.testBit_zero, r] <;>
      decide
  rw [eq]
  exact (r.derived_copy (by decide) rfl s tables).1 i

private theorem pocket_projection (pre post : Nat) (v auth : GF192Word)
    (bound : pre ≤ 100) (postBound : post ≤ 100) :
    PortsBound pocketLayout 0 (pocketPorts pre post v) (pocketTables pre post v auth) := by
  rw [PortsBound, pocketPorts, portWords_single _ _ _ _ _ (by decide) (by omega) (by omega)]
  let pair (lo hi : Bool) := fun i : Fin 3 => if i.val = 0 then lo else if i.val = 1 then hi else false
  have coords :
      bits 3 0 = pair false false ∧ bits 3 1 = pair true false ∧
      bits 3 2 = pair false true ∧ bits 3 3 = pair true true := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      funext j
      have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases e with rfl | rfl | rfl <;> unfold pair <;> decide +kernel
  refine ⟨by change 4 ≤ 8; decide, ?_⟩
  change ReadBack (n := 3) _ 0 _
  simp only [ReadBack, Nat.reduceAdd, coords.1, coords.2.1, coords.2.2.1, coords.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem pocketCold_valid (pre post : Nat) (bound : pre ≤ 100) (paid : post + 2 = pre) :
    let k := Regression.cold
    let p := pocketPorts pre post gf192One
    let s := pocketStatement k.vk
    let tables := pocketTables pre post gf192One ⟨UInt64.ofNat pre,0,0⟩
    (pocketGear k).check p s = true ∧ LocalSpartanSat s k.matrix p tables := by
  intro k p s tables
  refine ⟨((pocketGear k).check_iff _ _).mpr ⟨rfl,?_⟩, ?_, ?_⟩
  · change (pocketEnabled k && decide (PocketShape s ∧ PocketStep 0 p (pocketPrice p))) = true
    exact Bool.and_eq_true_iff.mpr ⟨by change pocketEnabled Regression.cold = true; decide +kernel, decide_eq_true
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,bound,paid⟩⟩
  · intro x
    change gf192RingModel.mul (derived gf192RingModel s.segA tables Regression.cold.matrix x)
      (derived gf192RingModel s.segB tables Regression.cold.matrix x) =
        derived gf192RingModel s.segC tables Regression.cold.matrix x
    rw [cold_copy, cold_copy, cold_copy]
    simp only [s, pocketStatement, LeafStatement.segA, LeafStatement.segB, LeafStatement.segC,
      mixture, mixInputs, gf192RingModel.add_zero, show gf192One = gf192RingModel.one from rfl,
      gf192RingModel.one_mul]
    change gf192RingModel.mul (if x 0 then gf192Zero else gf192One)
      ⟨UInt64.ofNat (if x 0 then post else pre),0,0⟩ =
      (if x 0 then gf192Zero else ⟨UInt64.ofNat pre,0,0⟩)
    cases x 0
    · exact gf192RingModel.one_mul _
    · exact gf192RingModel.zero_mul _
  · exact pocket_projection pre post gf192One _ bound (by omega)

/-- The witness of all hundred units persists across the actual OS
upgrade after this debit, and the holder can exit. -/
theorem pocketGear_closed_witness :
    let p := pocketPorts 100 98 gf192One
    let s := pocketStatement Regression.cold.vk
    let tables := pocketTables 100 98 gf192One ⟨100,0,0⟩
    (pocketGear Regression.cold).check p s = true ∧
    LocalSpartanSat s Regression.cold.matrix p tables ∧
    pocketSpec.Holds p tables ∧
    ∃ ex : ConcreteExitExecution pocketVaultSpec packedSoaFullBundle (pocketSpec.after p),
      packedSoaFullBundle.impl.oAbstractState ex.departObs = pocketSpec.after p ∧
      pocketVaultSpec.FloorInv (packedSoaFullBundle.impl.rAbstractState ex.arriveReal) ∧
      pocketVaultSpec.ExitTarget (packedSoaFullBundle.impl.rAbstractState ex.arriveReal) ∧
      packedSoaFullBundle.WitC.Valid (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)
        ex.concreteWit := by
  intro p s tables
  obtain ⟨checked,sat⟩ := pocketCold_valid 100 98 (Nat.le_refl _) rfl
  have ok : pocketSpec.Holds p tables :=
    ((pocketGear Regression.cold).sound p s tables checked rfl sat).2.2
  obtain ⟨f, facts⟩ := ok.exit_after_upgrade boxedOldLive boxedToPackedSoaRatchet (100 : Nat)
    ⟨Nat.le_refl 100, rfl⟩
  exact ⟨checked,sat,ok,executeRansomFreeExit (transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive)
    (pocketSpec.after p) ok.floorAfter (pocketSpec.floor.WitA.stepWit f (100 : Nat)), facts⟩

/-- Both port checks still hold after changing just the private product.
The first Boolean row of the registered matrix distinguishes the witnesses. -/
theorem pocketCold_wrong_product :
    let k := Regression.cold
    let s := pocketStatement k.vk
    let p := pocketPorts 100 98 gf192One
    let tables := pocketTables 100 98 gf192One gf192Zero
    (pocketGear k).check p s = true ∧ PortsBound pocketLayout 0 p tables ∧
      ¬ LocalSpartanSat s k.matrix p tables := by
  intro k s p tables
  refine ⟨(pocketCold_valid 100 98 (Nat.le_refl _) rfl).1,
    pocket_projection _ _ _ _ (by decide) (by decide), ?_⟩
  intro sat
  have row := sat.1 (fun _ => false)
  dsimp only [k] at row
  rw [cold_copy, cold_copy, cold_copy] at row
  simp only [s, pocketStatement, LeafStatement.segA, LeafStatement.segB, LeafStatement.segC,
    mixture, mixInputs, gf192RingModel.add_zero, show gf192One = gf192RingModel.one from rfl,
    gf192RingModel.one_mul] at row
  change gf192RingModel.mul gf192RingModel.one ⟨100,0,0⟩ = gf192Zero at row
  rw [gf192RingModel.one_mul] at row
  exact (by decide : (100 : UInt64) ≠ 0) (congrArg GF192Word.w0 row)

end SemanticKeys

/-- Validate and hash the key once, before replay. The digest and admission
proofs erase. Every gear refines the same contract. -/
structure Gear (S : SemanticSpec) (nu : Nat) where
  key : RouterKey nu
  cert : GearRefinement S key
  digest : Hash256
  bound : key.vk = digest
  admitted : key.admitted = true

@[expose] def registerGear (S : SemanticSpec) (k : RouterKey nu)
    (g : GearRefinement S k) : Option (Gear S nu) :=
  if ok : k.admitted = true then some ⟨k,g,k.vk,rfl,ok⟩ else none

structure Registry (nu : Nat) where
  spec : SemanticSpec
  gears : List (Gear spec nu)

@[expose] def Registry.lookup (reg : Registry nu) (vk : Hash256) : Option (Gear reg.spec nu) :=
  reg.gears.find? fun g => hash256EqB g.digest vk

theorem Registry.lookup_bound (reg : Registry nu) (vk : Hash256) (g : Gear reg.spec nu)
    (hit : reg.lookup vk = some g) : g.key.vk = vk :=
  g.bound.trans ((hash256EqB_eq_true_iff _ _).mp (List.find?_some (p := fun a : Gear reg.spec nu => hash256EqB a.digest vk) hit))

@[expose] def Holds (reg : Registry nu) (c : HoloStructureClaim GF192Word nu) : Prop :=
  ∃ g, reg.lookup c.vk = some g ∧ c.Holds gf192RingModel g.key.matrix

@[expose] def AllValid (reg : Registry nu) (xs : List (HoloStructureClaim GF192Word nu)) :=
  ∀ a ∈ xs, Holds reg a

/-! ## Independent public coins for the matching keys -/

section MergeCounting

/-- Charge all continuations after a bad first draw. For the other draws, use the
conditional bound. The weight is the size of the base pool even when the first
draw is itself a whole tape. -/
private theorem chargeFirstDraw {α : Type} (xs : List α) (n : Nat)
    (test : List α → Bool) (bad : α → Bool) (weight first rest : Nat)
    (headBound : (xs.filter bad).length * weight ≤ first * xs.length)
    (tailBound : ∀ x, bad x = false →
      ((coinDraws xs n).filter fun t => test (x :: t)).length * weight ≤
        rest * (coinDraws xs n).length) :
    ((coinDraws xs (n+1)).filter test).length * weight ≤
      (first + rest) * (coinDraws xs (n+1)).length := by
  let d := coinDraws xs n
  have aux (ys : List α) :
      ((ys.flatMap fun x => d.map (x :: ·)).filter test).length * weight ≤
        ((ys.filter bad).length * weight + rest * ys.length) * d.length := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, Nat.add_mul,
        List.filter_map, List.length_map, List.length_cons, Nat.mul_succ]
      cases hx : bad x with
      | true =>
        rw [List.filter_cons_of_pos hx, List.length_cons, Nat.succ_mul]
        have cap := Nat.mul_le_mul_right weight (List.length_filter_le (test ∘ (x :: ·)) d)
        rw [Nat.mul_comm d.length weight] at cap
        simp only [Nat.add_mul] at ih ⊢
        omega
      | false =>
        rw [List.filter_cons_of_neg (by simp [hx])]
        have cap : (d.filter (test ∘ (x :: ·))).length * weight ≤ rest * d.length :=
          tailBound x hx
        simp only [Nat.add_mul] at ih ⊢
        omega
  rw [length_coinDraws_succ, coinDraws_succ, ← Nat.mul_assoc, Nat.add_mul first]
  exact Nat.le_trans (aux xs) (Nat.mul_le_mul_right d.length (Nat.add_le_add_right headBound _))

/-- A merge fixes the key matrix and both incoming claims before drawing the combiner.
The prover can use the combiner and all preceding rounds in each message. -/
structure MergeStrategy (R : Type) (nu : Nat) where
  left : HoloStructureClaim R nu
  right : HoloStructureClaim R nu
  matrix : (Fin nu → Bool) → (Fin nu → Bool) → R
  send : R → Transcript R → R × R

variable {R : Type} [DecidableEq R] {nu : Nat} (C : CommRingModel R) (dom : Cancel C)

/-- Event counted in the proof only. The verifier never evaluates this test. -/
@[expose] def badMerge (s : MergeStrategy R nu) : List R → Bool
  | [] => false
  | rho :: cs =>
    let claims := [(C.one, s.left), (rho, s.right)]
    decide (¬ GoodHoloRho C s.matrix s.left s.right rho) ||
      decide (¬ NoRbrRoundFlip
        ((holoFold_rbrGhost C dom s.left.vk s.matrix claims).Live
          (holoBatchTarget C s.left.vk claims)) (play (s.send rho) cs))

theorem badMerge_bound (s : MergeStrategy R nu) (coins : List R) (nd : coins.Nodup) :
    let d := coinDraws coins (nu + nu + 1)
    (d.filter (badMerge C dom s)).length * coins.length ≤ (4 * nu + 1) * d.length := by
  intro d
  rw [Nat.add_comm (4 * nu)]
  refine chargeFirstDraw coins (nu + nu) (badMerge C dom s)
    (fun rho => decide (¬ GoodHoloRho C s.matrix s.left s.right rho)) coins.length 1 (4 * nu)
    (Nat.mul_le_mul_right _ (holoTwoClaim_notGoodRho_le_one C dom s.matrix s.left s.right coins nd)) ?_
  intro rho ok
  simp only [badMerge, ok, Bool.false_or]
  exact holoFold_rbrFlip_tapes_le C dom s.left.vk s.matrix [(C.one, s.left), (rho, s.right)]
    (s.send rho) coins nd

/-- The next matching key, both inputs, and the prover can depend on all earlier
tapes. No choice at a merge depends on a future tape. -/
@[expose] def anyBadMerge (next : List (List R) → MergeStrategy R nu) :
    List (List R) → List (List R) → Bool
  | _, [] => false
  | history, tape :: tapes =>
    badMerge C dom (next history) tape || anyBadMerge next (history ++ [tape]) tapes

theorem anyBadMerge_of_event (next : List (List R) → MergeStrategy R nu)
    (history tapes p : List (List R)) (rho : R) (cs : List R) (suffix : List (List R))
    (cut : tapes = p ++ (rho :: cs) :: suffix)
    (bad :
      let s := next (history ++ p)
      let claims := [(C.one, s.left), (rho, s.right)]
      ¬ GoodHoloRho C s.matrix s.left s.right rho ∨
      ¬ NoRbrRoundFlip ((holoFold_rbrGhost C dom s.left.vk s.matrix claims).Live
        (holoBatchTarget C s.left.vk claims)) (play (s.send rho) cs)) :
    anyBadMerge C dom next history tapes = true := by
  subst tapes
  induction p generalizing history with
  | nil =>
    rw [List.nil_append, anyBadMerge, Bool.or_eq_true]
    left
    rw [List.append_nil] at bad
    simpa only [badMerge, Bool.or_eq_true, decide_eq_true_eq] using bad
  | cons t ts ih =>
    rw [List.cons_append, anyBadMerge, Bool.or_eq_true]
    right
    apply ih
    rw [List.append_assoc, List.singleton_append]
    exact bad

/-- Additive bound over independent tapes. This counts the union of all the
bad combiners and round flips, including on paths the verifier may reject.
The denominator is the size of a duplicate-free pool of single field elements. -/
theorem independent_merge_bound (next : List (List R) → MergeStrategy R nu)
    (coins : List R) (nd : coins.Nodup) (numSameVkMerges : Nat) :
    let draws := coinDraws (coinDraws coins (nu + nu + 1)) numSameVkMerges
    (draws.filter (anyBadMerge C dom next [])).length * coins.length ≤
      (4 * nu + 1) * numSameVkMerges * draws.length := by
  suffices ∀ history,
      let draws := coinDraws (coinDraws coins (nu + nu + 1)) numSameVkMerges
      (draws.filter (anyBadMerge C dom next history)).length * coins.length ≤
        (4 * nu + 1) * numSameVkMerges * draws.length from this []
  induction numSameVkMerges with
  | zero =>
    intro history draws
    change ([([] : List (List R))].filter (anyBadMerge C dom next history)).length *
      coins.length ≤ _
    rw [List.filter_cons_of_neg (by simp [anyBadMerge]), List.filter_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    intro history draws
    rw [Nat.mul_succ, Nat.add_comm _ (4 * nu + 1)]
    refine chargeFirstDraw _ n _ _ _ _ _ (badMerge_bound C dom (next history) coins nd) ?_
    intro tape clean
    simp only [anyBadMerge, clean, Bool.false_or]
    exact ih (history ++ [tape])

end MergeCounting

/-! ## Pairing two pending claim lists by digest -/

section Alignment

abbrev PendingVkClaims (R : Type) (nu : Nat) := List (HoloStructureClaim R nu)
abbrev Job (R : Type) (nu : Nat) := HoloStructureClaim R nu × Option (HoloStructureClaim R nu)

variable {R : Type} {nu : Nat}

/-- Remove just the first matching right claim. The other entries keep their order. -/
@[expose] def takeVk (vk : Hash256) :
    PendingVkClaims R nu → Option (HoloStructureClaim R nu) × PendingVkClaims R nu
  | [] => (none, [])
  | y :: ys =>
    if hash256EqB y.vk vk then (some y, ys)
    else
      let (hit, rest) := takeVk vk ys
      (hit, y :: rest)

private theorem takeVk_spec (vk : Hash256) (ys : PendingVkClaims R nu) :
    let (hit, rest) := takeVk vk ys
    (∀ b ∈ hit, b.vk = vk) ∧ (hit.toList ++ rest).Perm ys ∧
    (hit = none → vk ∉ ys.map HoloStructureClaim.vk) := by
  induction ys with
  | nil => simp [takeVk]
  | cons y ys ih =>
    rw [takeVk]
    by_cases h : hash256EqB y.vk vk = true
    · rw [ite_eq_left h]
      exact ⟨by simpa using (hash256EqB_eq_true_iff _ _).mp h, .refl _, by simp⟩
    · rw [ite_eq_right h]
      have neq : y.vk ≠ vk := fun eq => h ((hash256EqB_eq_true_iff _ _).mpr eq)
      dsimp only at ih ⊢
      refine ⟨ih.1, ?_, fun h => ?_⟩
      · refine List.Perm.trans ?_ (ih.2.1.cons y)
        cases (takeVk vk ys).1 with
        | none => exact .refl _
        | some z => exact .swap _ _ _
      · rw [List.map_cons, List.mem_cons]
        exact fun m => m.elim (fun e => neq e.symm) (ih.2.2 h)

/-- An unpaired job passes through. A paired job uses the left claim first. -/
@[expose] def align : PendingVkClaims R nu → PendingVkClaims R nu → List (Job R nu)
  | [], ys => ys.map fun b => (b, none)
  | a :: xs, ys =>
    let (hit, rest) := takeVk a.vk ys
    (a, hit) :: align xs rest

theorem align_match (xs ys : PendingVkClaims R nu) (a b : HoloStructureClaim R nu)
    (h : (a, some b) ∈ align xs ys) : b.vk = a.vk := by
  induction xs generalizing ys with
  | nil => simp [align] at h
  | cons x xs ih =>
    rw [align] at h
    rcases List.mem_cons.mp h with e | m
    · obtain ⟨rfl, eq⟩ := Prod.mk.inj e
      exact (takeVk_spec a.vk ys).1 b eq.symm
    · exact ih _ m

/-- No claim disappears. This equivalence transports both validity and failure
across the grouping operation, even on lists with repeated keys. -/
theorem align_all (P : HoloStructureClaim R nu → Prop) (xs ys : PendingVkClaims R nu) :
    (∀ j ∈ align xs ys, P j.1 ∧ ∀ b ∈ j.2, P b) ↔
      (∀ a ∈ xs, P a) ∧ ∀ b ∈ ys, P b := by
  induction xs generalizing ys with
  | nil => simp [align]
  | cons a xs ih =>
    have rest := (takeVk_spec a.vk ys).2.1
    have cover : (∀ b ∈ ys, P b) ↔
        (∀ b ∈ (takeVk a.vk ys).1, P b) ∧ ∀ b ∈ (takeVk a.vk ys).2, P b := by
      simp only [← rest.mem_iff, List.forall_mem_append, Option.mem_toList, Option.mem_def]
    rw [align]
    dsimp only
    rw [List.forall_mem_cons, ih, List.forall_mem_cons, cover]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem align_keys (xs ys : PendingVkClaims R nu)
    (hx : (xs.map HoloStructureClaim.vk).Nodup) (hy : (ys.map HoloStructureClaim.vk).Nodup) :
    ((align xs ys).map fun j => j.1.vk).Nodup := by
  induction xs generalizing ys with
  | nil => simpa only [align, List.map_map, Function.comp_def] using hy
  | cons a xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hx
    have inv := takeVk_spec a.vk ys
    have perm := inv.2.1.map HoloStructureClaim.vk
    have tail : a.vk ∉ (takeVk a.vk ys).2.map HoloStructureClaim.vk ∧
        ((takeVk a.vk ys).2.map HoloStructureClaim.vk).Nodup := by
      have hnd := perm.nodup_iff.mpr hy
      cases h : (takeVk a.vk ys).1 with
      | none =>
        rw [h] at hnd perm
        exact ⟨fun m => inv.2.2 h (perm.mem_iff.mp m), hnd⟩
      | some b =>
        rw [h] at hnd
        change (b.vk :: _).Nodup at hnd
        rw [inv.1 b h] at hnd
        exact List.nodup_cons.mp hnd
    rw [align]
    dsimp only
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih _ nd tail.2⟩
    have absent := (align_all (fun c => c.vk ≠ a.vk) xs (takeVk a.vk ys).2).mpr
      ⟨fun c hc e => fresh (List.mem_map.mpr ⟨c,hc,e⟩),
       fun c hc e => tail.1 (List.mem_map.mpr ⟨c,hc,e⟩)⟩
    intro m
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp m
    exact (absent j hj).1 eq

theorem align_length (xs ys : PendingVkClaims R nu) :
    (align xs ys).length + ((align xs ys).filter fun j => j.2.isSome).length =
      xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
    rw [align, List.length_map, List.filter_eq_nil_iff.mpr (by simp), List.length_nil, List.length_nil,
      Nat.zero_add, Nat.add_zero]
  | cons a xs ih =>
    have len := (takeVk_spec a.vk ys).2.1.length_eq
    rw [List.length_append] at len
    specialize ih (takeVk a.vk ys).2
    rw [align]
    dsimp only
    cases h : (takeVk a.vk ys).1 <;>
      simp [h] at len ⊢ <;> omega

end Alignment

/-! ## One join, with a postorder stream of messages -/

abbrev NodePath := List Bool
abbrev Claim (R : Type) (nu : Nat) := HoloStructureClaim R nu

structure Message (R : Type) where
  rounds : List (R × R)
  gamma : R

abbrev Receipt (R : Type) := List (Message R)

/-- Computed during replay. No key or claimed challenge is read from the wire. -/
structure Merge (R : Type) (nu : Nat) where
  path : NodePath
  left : Claim R nu
  right : Claim R nu
  rho : R
  tr : Transcript R
  gamma : R

@[expose] def batch (C : CommRingModel R) (a b : Claim R nu) (rho : R) := [(C.one, a), (rho, b)]

@[expose] def Merge.run (C : CommRingModel R) [DecidableEq R] (e : Merge R nu) :=
  foldHoloStructureClaims C e.left.vk (batch C e.left e.right e.rho) e.tr e.gamma

@[expose] def Merge.Bad (reg : Registry nu) (e : Merge GF192Word nu) : Prop :=
  ∃ g, reg.lookup e.left.vk = some g ∧
    (¬ GoodHoloRho gf192RingModel g.key.matrix e.left e.right e.rho ∨
      ¬ NoRbrRoundFlip ((holoFold_rbrGhost gf192RingModel gf192_cancel e.left.vk g.key.matrix
        (batch gf192RingModel e.left e.right e.rho)).Live
        (holoBatchTarget gf192RingModel e.left.vk (batch gf192RingModel e.left e.right e.rho))) e.tr)

theorem Merge.backward (reg : Registry nu) (e : Merge GF192Word nu)
    (o : FoldedHoloClaim GF192Word nu)
    (same : e.right.vk = e.left.vk) (ran : e.run gf192RingModel = some o)
    (good : Holds reg o.claim) (clean : ¬ e.Bad reg) :
    Holds reg e.left ∧ Holds reg e.right := by
  obtain ⟨g, hg, correct⟩ := good
  have back := foldHoloStructureClaims_converse_sound gf192RingModel gf192_cancel
    e.left.vk g.key.matrix (batch gf192RingModel e.left e.right e.rho) e.tr e.gamma o ran correct
  rw [back.1.1] at hg
  have both := back.2.2.2.2 e.left e.right e.rho rfl rfl same
    (Classical.byContradiction fun flip => clean ⟨g,hg,.inr flip⟩)
    (Decidable.byContradiction fun bad => clean ⟨g,hg,.inl bad⟩)
  exact ⟨⟨g,hg,both.1⟩, ⟨g,by rw [same,hg],both.2⟩⟩

structure Replay (R : Type) (nu : Nat) where
  pending : PendingVkClaims R nu
  events : List (Merge R nu)
  rest : Receipt R

/-- Sender result. The flag records precisely the nonzero terminal
weights required at the actual matches, including those below this node. -/
structure Proposal (R : Type) (nu : Nat) where
  pending : PendingVkClaims R nu
  messages : Receipt R
  nonzero : Bool

@[expose] def Merge.output (C : CommRingModel R) (e : Merge R nu) : Claim R nu :=
  let z := point C (m := nu + nu) e.tr
  ⟨e.left.vk,splitHoloAlpha z,splitHoloBeta z,e.gamma⟩

@[expose] def Merge.nonzero (C : CommRingModel R) [DecidableEq R] (e : Merge R nu) : Bool :=
  decide (holoBatchEqFast C e.left.vk (batch C e.left e.right e.rho)
    (point C e.tr) ≠ C.zero)

@[expose] def Merge.message (e : Merge R nu) : Message R := ⟨e.tr.map Prod.fst, e.gamma⟩

/-- Degenerate honest-draw indicator for one `(2 * nu + 1)`-coin merge tape `rho :: cs`:
true iff `1 + rho = 0` or the honest `2 * nu`-round fold hits a zero terminal equality weight. -/
@[expose] def badHonestMergeTape {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (a b : Claim R nu) : List R → Bool
  | [] => false
  | rho :: cs =>
    let cl := batch C a b rho
    decide (C.add C.one rho = C.zero) ||
      decide (holoBatchEqFast C vk cl
        (point C (m := nu + nu) (proveHoloFold C vk M cl cs).1) = C.zero)

private theorem negOne_filter_le_one {R : Type} [DecidableEq R]
    (C : CommRingModel R) (pool : List R) (nd : pool.Nodup) :
    (pool.filter fun rho => decide (C.add C.one rho = C.zero)).length ≤ 1 := by
  have hNd := nd.filter (fun rho => decide (C.add C.one rho = C.zero))
  cases hF : pool.filter (fun rho => decide (C.add C.one rho = C.zero)) with
  | nil => exact Nat.zero_le 1
  | cons r₁ rest =>
    rw [hF] at hNd
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons r₂ _ =>
      have mem₁ : r₁ ∈ pool.filter (fun rho => decide (C.add C.one rho = C.zero)) := by
        rw [hF]; exact .head _
      have mem₂ : r₂ ∈ pool.filter (fun rho => decide (C.add C.one rho = C.zero)) := by
        rw [hF]; exact .tail _ (.head _)
      have hr₁ : C.add C.one r₁ = C.zero :=
        of_decide_eq_true (List.mem_filter.mp mem₁).2
      have hr₂ : C.add C.one r₂ = C.zero :=
        of_decide_eq_true (List.mem_filter.mp mem₂).2
      have hEq : r₁ = r₂ := by
        have e₁ := congrArg (C.add (C.neg C.one)) hr₁
        rw [← C.add_assoc, C.add_left_neg, C.zero_add, C.add_zero] at e₁
        have e₂ := congrArg (C.add (C.neg C.one)) hr₂
        rw [← C.add_assoc, C.add_left_neg, C.zero_add, C.add_zero] at e₂
        exact e₁.trans e₂.symm
      exact False.elim ((List.nodup_cons.mp hNd).1 (hEq ▸ .head _))

/-- **Quantitative Public-Coin Honest Merge Completeness Bound (`honestMerge_zero_tapes_le`):**
For any two matching-`vk` claims `a, b` (`b.vk = a.vk`) and duplicate-free verifier challenge pool
`pool`, at most `(2 * nu + 1) / |pool|` of the `(2 * nu + 1)`-coin verifier draws `rho :: cs` hit a
zero terminal equality weight in `proveHoloFold` (at most `1` draw `rho = -1`, plus at most
`2 * nu / |pool|` sumcheck root tapes at every `1 + rho ≠ 0`). -/
theorem honestMerge_zero_tapes_le {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (a b : Claim R nu) (same : b.vk = a.vk)
    (pool : List R) (nd : pool.Nodup) :
    let d := coinDraws pool (nu + nu + 1)
    (d.filter (badHonestMergeTape C a.vk M a b)).length * pool.length ≤
      (2 * nu + 1) * d.length := by
  intro d
  rw [Nat.add_comm (2 * nu) 1]
  refine chargeFirstDraw pool (nu + nu) (badHonestMergeTape C a.vk M a b)
    (fun rho => decide (C.add C.one rho = C.zero)) pool.length 1 (2 * nu)
    (Nat.mul_le_mul_right _ (negOne_filter_le_one C pool nd)) ?_
  intro rho hOk
  simp only [badHonestMergeTape, hOk, Bool.false_or]
  have hSumNe : C.add C.one rho ≠ C.zero := of_decide_eq_false hOk
  have hNonZero := holoTwoClaim_eqWeight_nonzero C a.vk a b rho rfl same hSumNe
  exact holoBatchEqFast_zero_tapes_le C dom a.vk (batch C a b rho) hNonZero
    (honest C (flattenHoloMatrix M) (holoBatchEqWeight C a.vk (batch C a b rho))) pool nd

/-! ## The tree contains public statements, commitments and proof bytes -/

open Aurora.Proof.VirtualSpartanMosaic.Spartan

/-- Both formats use the same public data. The type of the last field
selects the receiver before any bytes are read. -/
structure Packet (P : Type) (nu : Nat) where
  layout : MosaicSubcubeLayout
  s : LeafStatement layout nu
  ports : LeafPorts
  root : Digest384
  raw : P

variable {P : Type}
@[expose] def Packet.inputs (l : Packet P nu) := l.ports.inputs
@[expose] def Packet.ram (l : Packet P nu) := l.ports.ram

abbrev Leaf := Packet LeafProof
abbrev CompactLeaf := Packet CompactLeafProof

@[expose] def Leaf.fs (l : Leaf nu) := l.s.fsTrace l.ports l.root l.raw

@[expose] def Leaf.verifyWith (l : Leaf nu) (reg : Registry nu) (r : LeafTrace nu) :
    Option (Claim GF192Word nu) :=
  (reg.lookup l.s.implVk).bind fun g =>
    if g.cert.check l.ports l.s then verifyLeafMosaic384 l.s l.ports l.root r
    else none

@[expose] def Leaf.verify (l : Leaf nu) (reg : Registry nu) := l.verifyWith reg l.fs

@[expose] def Leaf.Valid (l : Leaf nu) (reg : Registry nu) : Prop :=
  ∃ c, l.verify reg = some c ∧ Holds reg c

@[expose] def makeLeaf {L : MosaicSubcubeLayout} (s : LeafStatement L nu)
    (ports : LeafPorts) (k : RouterKey nu) (tables : Tables GF192Word)
    (salts : Scaled384.SaltSource) : Leaf nu :=
  let root := commitMosaic384 (packMosaicTable gf192RingModel L tables) (salts 0)
  ⟨L,s,ports,root,proveLeafMosaic384 s ports k.matrix tables salts⟩

theorem makeLeaf_valid {L : MosaicSubcubeLayout} (s : LeafStatement L nu)
    (ports : LeafPorts) (reg : Registry nu) (g : Gear reg.spec nu) (tables : Tables GF192Word)
    (salts : Scaled384.SaltSource) (hit : reg.lookup s.implVk = some g)
    (checked : g.cert.check ports s = true) (hk : nu ≤ 18) (lo : 0 < L.ambientVars)
    (hi : L.ambientVars ≤ 18) (sat : LocalSpartanSat s g.key.matrix ports tables)
    (weights : s.Nondegenerate ports g.key.matrix tables
      (commitMosaic384 (packMosaicTable gf192RingModel L tables) (salts 0))) :
    (makeLeaf s ports g.key tables salts).Valid reg := by
  obtain ⟨c,hc,hk',hm⟩ := verifyLeafMosaic384_complete s ports g.key.matrix tables salts
    hk lo hi sat weights
  refine ⟨c,?_,g,by rw [hk',hit],hm⟩
  simp only [Leaf.verify,Leaf.verifyWith,Leaf.fs,makeLeaf,hit,Option.bind_some,checked,↓reduceIte,hc]

theorem Leaf.replay {l : Leaf nu} {reg : Registry nu} {r : LeafTrace nu}
    (valid : ∃ c, l.verifyWith reg r = some c ∧ Holds reg c) :
    ∃ (g : Gear reg.spec nu) (c : Claim GF192Word nu),
      reg.lookup l.s.implVk = some g ∧ g.key.vk = l.s.implVk ∧
      g.cert.check l.ports l.s = true ∧
      verifyLeafMosaic384 l.s l.ports l.root r = some c ∧ c.vk = l.s.implVk ∧
      c.Holds gf192RingModel g.key.matrix := by
  obtain ⟨c,hc,g,hit,holds⟩ := valid
  rw [Leaf.verifyWith] at hc
  obtain ⟨entry,found,run⟩ := Option.bind_eq_some_iff.mp hc
  split at run
  · rename_i checked
    have key := (verifyLeafMosaic384_replay _ _ _ _ _ run).1
    rw [key,found] at hit
    cases hit
    exact ⟨g,c,found,reg.lookup_bound _ _ found,checked,run,key,holds⟩
  · contradiction

/-- A valid deferred claim settles the *same* matrix which the gear uses
to refine its local constraints. The semantic transition depends on the
witness, including every authenticated public coordinate. -/
theorem Leaf.Valid.sound {l : Leaf nu} {reg : Registry nu} (valid : l.Valid reg)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    ∃ g, reg.lookup l.s.implVk = some g ∧ g.key.vk = l.s.implVk ∧
      g.cert.check l.ports l.s = true ∧
      ∀ tables salt, l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout tables) salt →
        (LocalSpartanSat l.s g.key.matrix l.ports tables ∧ l.ports.semVk = reg.spec.semVk ∧
          reg.spec.Holds l.ports tables) ∨
        LeafMosaicEvent l.s l.ports (Leaf.fs l) g.key.matrix tables salt decode decodeSalt := by
  obtain ⟨g,c,hit,key,checked,ok,_,holds⟩ := Leaf.replay (l := l) (reg := reg) (r := l.fs) valid
  refine ⟨g,hit,key,checked,?_⟩
  intro tables salt committed
  rw [committed] at ok
  rcases verifyLeafMosaic384_sound l.s l.ports (Leaf.fs l) g.key.matrix tables salt
      decode decodeSalt c ok holds with sat | event
  · have step := g.cert.sound l.ports l.s tables checked key.symm sat
    exact .inl ⟨sat,step.1,step.2.2⟩
  · exact .inr event

/-! ## One sumcheck for the remaining sparse matrices

As in §5.3 of ePrint 2026/538, the terminal statement is one linear
combination at a *common* point. Unlike §5.3, which combines homomorphic
matrix commitments and checks one evaluation proof, the registry here
holds the public sparse matrices and the verifier evaluates the
combination itself. It builds one pair of basis tables and reads every
registered nonzero, so the terminal costs O(2^ν + ΣK) and is not succinct
in the matrices. No linearity of the key hashes is needed. The caller
supplies the digest of the entire verified frontier. -/

namespace MultiVk

open Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1 mul_cubeSum1)
open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)
open Aurora.Exec.CircuitFS (step sample)
open Aurora.Exec.JaggedOpening (replay replay_at sendRounds nextRound)

abbrev F := gf192RingModel
abbrev W := GF192Word
abbrev Messages := List (GF192Word × GF192Word)

structure Entry (nu : Nat) where
  claim : HoloStructureClaim GF192Word nu
  matrix : (Fin nu → Bool) → (Fin nu → Bool) → GF192Word
  eval : Array GF192Word → Array GF192Word → GF192Word
  exact_eval : ∀ a b, eval (SparkKey.basisTable a) (SparkKey.basisTable b) =
    mle2 gf192RingModel matrix a b

variable {nu : Nat}

abbrev Terms (nu : Nat) := List (GF192Word × Entry nu)

/-- The coefficient stream and the first round have distinct domains.
All coefficients follow the entire frontier, including all claimed values. -/
@[expose] def assign : Digest384 → List (Entry nu) → Terms nu
  | _, [] => []
  | seed, e :: es =>
    let d := step seed 0x4d564b455441 []
    (sample d, e) :: assign d es

@[expose] def roundSeed (seed : Digest384) (xs : List (Entry nu)) : Digest384 :=
  step seed 0x4d564b5343 (natWords nu ++ natWords xs.length)

@[expose] def target : Terms nu → W
  | [] => F.zero
  | (eta,e) :: ts => F.add (F.mul eta e.claim.gamma) (target ts)

/-- Scalar with the actual matrix values substituted for the claims.
This is proof semantics. The receiver never computes it. -/
@[expose] def actual : Terms nu → W
  | [] => F.zero
  | (eta,e) :: ts =>
    F.add (F.mul eta (mle2 F e.matrix e.claim.alpha e.claim.beta)) (actual ts)

@[expose] def Entry.z (e : Entry nu) := packPairVec e.claim.alpha e.claim.beta

/-- Replace just the coordinates already bound by the verifier. The unbound
suffix stays at the original query. Multilinearity integrates this suffix
against its equality kernel exactly. -/
@[expose] def fill : {n : Nat} → (Fin n → W) → Transcript W → Fin n → W
  | _, a, [] => a
  | 0, a, _ :: _ => a
  | _+1, a, mc :: p => consFin mc.2 (fill (tailFin a) p)

@[expose] def factor : {n : Nat} → (Fin n → W) → Transcript W → W
  | _, _, [] => F.one
  | 0, _, _ :: _ => F.one
  | _+1, a, mc :: p =>
    F.mul (eqCoordFactor F (headFin a) mc.2) (factor (tailFin a) p)

@[expose] def rowValue (e : Entry nu) (p : Transcript W) : W :=
  mle F (flattenHoloMatrix e.matrix) (fill e.z p)

/-- The exact residual of the sum of products after binding the prefix. -/
@[expose] def remaining (p : Transcript W) : Terms nu → W
  | [] => F.zero
  | (eta,e) :: ts =>
    F.add (F.mul (F.mul eta (factor e.z p)) (rowValue e p)) (remaining p ts)

@[expose] def Live (ts : Terms nu) (p : Transcript W) : Prop :=
  remaining p ts = claim F (target ts) p

private theorem initial_remaining (ts : Terms nu) : remaining [] ts = actual ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨eta,e⟩ := a
    rw [remaining, factor, F.mul_one, ih, actual, rowValue, fill]
    rfl

private theorem fill_final {n : Nat} (a : Fin n → W) (p : Transcript W)
    (len : p.length = n) : fill a p = point F p := by
  induction n generalizing p with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    cases p with
    | nil => cases len
    | cons mc p =>
      rw [fill, ih _ p (Nat.succ.inj len)]
      funext ⟨i,_⟩
      simp only [point, List.getElem?_toArray]
      cases i <;> rfl

/-- Array arguments are built once, before the loop over keys. -/
@[expose] def dot (p : Transcript W) (a b : Array W) : Terms nu → W
  | [] => F.zero
  | (eta,e) :: ts =>
    F.add (F.mul (F.mul eta (factor e.z p)) (e.eval a b)) (dot p a b ts)

@[expose] def terminal (ts : Terms nu) (p : Transcript W) : W :=
  let z := point F (m := nu + nu) p
  dot p (SparkKey.basisTable (splitHoloAlpha z)) (SparkKey.basisTable (splitHoloBeta z)) ts

theorem terminal_eq (ts : Terms nu) (p : Transcript W) (len : p.length = nu + nu) :
    terminal ts p = remaining p ts := by
  unfold terminal
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨eta,e⟩ := a
    rw [dot, e.exact_eval, ih, remaining, rowValue, fill_final _ _ len,
      mle_flattenHoloMatrix]

/-- A full batch has one transcript, with exactly two field words per round.
The empty sparse tier is handled without a transcript. -/
@[expose] def verify (seed : Digest384) (xs : List (Entry nu)) (ms : Messages) : Bool :=
  if xs.isEmpty then ms.isEmpty else
    let ts := assign seed xs
    let p := replay (roundSeed seed xs) ms
    decide (p.length = nu + nu ∧ terminal ts p = claim F (target ts) p)

/-- Either actual and announced weighted sums coincide despite a false
entry, or some actual replayed challenge turns a false prefix true. -/
@[expose] def Bad (seed : Digest384) (xs : List (Entry nu)) (ms : Messages) : Prop :=
  let ts := assign seed xs
  let d := roundSeed seed xs
  (¬ (∀ e ∈ xs, e.claim.Holds F e.matrix)) ∧ actual ts = target ts ∨
    ∃ (p : Transcript W) (msg : W × W) (x : W) (rest : Transcript W),
      replay d ms = p ++ (msg,x) :: rest ∧ p.length < nu + nu ∧
      x = sample (nextRound ((p.map Prod.fst).foldl nextRound d) msg) ∧
      ¬ Live ts p ∧ Live ts (p ++ [(msg,x)])

private theorem transition (ts : Terms nu) (p tr : Transcript W)
    (len : (p ++ tr).length = nu + nu)
    (wrong : ¬ Live ts p) (live : Live ts (p ++ tr)) :
    ∃ (q : Transcript W) (msg : W × W) (x : W) (rest : Transcript W),
      p ++ tr = q ++ (msg,x) :: rest ∧ q.length < nu + nu ∧
      ¬ Live ts q ∧ Live ts (q ++ [(msg,x)]) := by
  induction tr generalizing p with
  | nil => rw [List.append_nil] at live; exact False.elim (wrong live)
  | cons mc rest ih =>
    obtain ⟨msg,x⟩ := mc
    by_cases h : remaining (p ++ [(msg,x)]) ts = claim F (target ts) (p ++ [(msg,x)])
    · rw [List.length_append, List.length_cons] at len
      exact ⟨p,msg,x,rest,rfl,by omega,wrong,h⟩
    · have eq : (p ++ [(msg,x)]) ++ rest = p ++ (msg,x) :: rest := by
        rw [List.append_assoc]; rfl
      rw [← eq] at len live ⊢
      exact ih _ len h live

theorem sound (seed : Digest384) (xs : List (Entry nu)) (ms : Messages)
    (ok : verify seed xs ms = true) :
    (∀ e ∈ xs, e.claim.Holds F e.matrix) ∨ Bad seed xs ms := by
  cases xs with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons e es =>
    let xs := e :: es
    let ts := assign seed xs
    let d := roundSeed seed xs
    let p := replay d ms
    by_cases valid : ∀ a ∈ xs, a.claim.Holds F a.matrix
    · exact .inl valid
    right
    change decide (p.length = nu + nu ∧ terminal ts p = claim F (target ts) p) = true at ok
    obtain ⟨len,h⟩ := of_decide_eq_true ok
    rw [terminal_eq ts p len] at h
    by_cases eq : actual ts = target ts
    · exact .inl ⟨valid,eq⟩
    have wrong : ¬ Live ts [] := by
      unfold Live
      rw [initial_remaining]
      exact eq
    obtain ⟨q,msg,x,rest,split,lt,dead,alive⟩ := transition ts [] p len wrong h
    exact .inr ⟨q,msg,x,rest,split,lt,replay_at d ms q msg x rest split,dead,alive⟩

/-! ### Honest messages from two sparse evaluations per matrix and round -/

@[expose] def interp (x lo hi : W) : W :=
  F.add (F.mul (F.eq1 x false) lo) (F.mul (F.eq1 x true) hi)

private theorem mle_head {n : Nat} (f : Table W (n+1)) (a : Fin n → W) (x : W) :
    mle F f (consFin x a) =
      interp x (mle F f (consFin F.zero a)) (mle F f (consFin F.one a)) := by
  rw [← mle_bindFirst F f F.zero, ← mle_bindFirst F f F.one, bind_zero, bind_one,
    interp, mle_eq_cubeSum1, mle_eq_cubeSum1, mle_eq_cubeSum1, cubeSum1,
    mul_cubeSum1, mul_cubeSum1]
  refine congr (congrArg F.add ?_) ?_
  · refine congrArg (cubeSum1 F) ?_
    funext y
    exact F.mul_assoc (F.eq1 x false) (eqBasis F a y) (f (consFin false y))
  · refine congrArg (cubeSum1 F) ?_
    funext y
    exact F.mul_assoc (F.eq1 x true) (eqBasis F a y) (f (consFin true y))

private theorem fill_step {n : Nat} (f : Table W n) (a : Fin n → W)
    (p : Transcript W) (lt : p.length < n) (msg : W × W) (x : W) :
    let lo := mle F f (fill a (p ++ [((F.zero,F.zero),F.zero)]))
    let hi := mle F f (fill a (p ++ [((F.zero,F.zero),F.one)]))
    mle F f (fill a p) = interp (a ⟨p.length,lt⟩) lo hi ∧
    mle F f (fill a (p ++ [(msg,x)])) = interp x lo hi := by
  induction n generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, fill]
      exact ⟨(congrArg (mle F f) (consFin_eta a).symm).trans
        (mle_head f (tailFin a) (headFin a)), mle_head f (tailFin a) x⟩
    | cons mc p =>
      simp only [List.cons_append, fill, ← mle_bindFirst]
      exact ih (bindFirst F f mc.2) (tailFin a) p (Nat.lt_of_succ_lt_succ lt)

private theorem factor_step {n : Nat} (a : Fin n → W)
    (p : Transcript W) (lt : p.length < n) (msg : W × W) (x : W) :
    factor a (p ++ [(msg,x)]) =
      F.mul (factor a p) (eqCoordFactor F (a ⟨p.length,lt⟩) x) := by
  induction n generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases p with
    | nil => rw [List.nil_append, factor, factor, factor, F.mul_one, F.one_mul]; rfl
    | cons mc p =>
      rw [List.cons_append, factor, factor, ih _ p (Nat.lt_of_succ_lt_succ lt),
        F.mul_assoc]
      rfl

@[expose] def Entry.atPoint (e : Entry nu) (p : Transcript W) (x : W) : W :=
  let z := fill e.z (p ++ [((F.zero,F.zero),x)])
  e.eval (SparkKey.basisTable (splitHoloAlpha z)) (SparkKey.basisTable (splitHoloBeta z))

private theorem atPoint_eq (e : Entry nu) (p : Transcript W) (x : W) :
    e.atPoint p x = mle F (flattenHoloMatrix e.matrix)
      (fill e.z (p ++ [((F.zero,F.zero),x)])) := by
  rw [Entry.atPoint, mle_flattenHoloMatrix]
  exact e.exact_eval _ _

/-- At the current coordinate the equality kernel and the partially
evaluated public matrix are both affine. Reuse the one-bit product sender. -/
@[expose] def rowMessage (k a lo hi : W) : W × W :=
  honestRound F (m := 0) (fun i => F.mul k (F.eq1 a (headFin i)))
    (fun i => if headFin i then hi else lo)

private theorem rowMessage_eq (k a lo hi x : W) :
    decoded F (F.mul k (interp a lo hi)) (rowMessage k a lo hi) x =
      F.mul (F.mul k (eqCoordFactor F a x)) (interp x lo hi) := by
  let f : Table W 1 := fun i => F.mul k (F.eq1 a (headFin i))
  let g : Table W 1 := fun i => if headFin i then hi else lo
  have hs : F.mul k (interp a lo hi) = productSum F f g := by
    rw [interp, F.left_distrib, ← F.mul_assoc, ← F.mul_assoc]
    rfl
  rw [hs, show rowMessage k a lo hi = honestRound F f g from rfl, decoded_honest]
  change F.mul (F.add (F.mul (F.eq1 x false) (F.mul k (F.eq1 a false)))
      (F.mul (F.eq1 x true) (F.mul k (F.eq1 a true)))) (interp x lo hi) = _
  rw [F.mul_comm (F.eq1 x false), F.mul_comm (F.eq1 x true), F.mul_assoc k,
    F.mul_assoc k, ← F.left_distrib]
  rfl

@[expose] def messageFor (eta : W) (e : Entry nu) (p : Transcript W) : W × W :=
  if h : p.length < nu + nu then
    rowMessage (F.mul eta (factor e.z p)) (e.z ⟨p.length,h⟩)
      (e.atPoint p F.zero) (e.atPoint p F.one)
  else (F.zero,F.zero)

private theorem one_next (eta : W) (e : Entry nu) (p : Transcript W)
    (lt : p.length < nu + nu) (msg : W × W) (x : W) :
    decoded F (F.mul (F.mul eta (factor e.z p)) (rowValue e p)) (messageFor eta e p) x =
      F.mul (F.mul eta (factor e.z (p ++ [(msg,x)]))) (rowValue e (p ++ [(msg,x)])) := by
  obtain ⟨pre,post⟩ := fill_step (flattenHoloMatrix e.matrix) e.z p lt msg x
  rw [rowValue, rowValue, pre, post, messageFor, dite_eq_left lt, atPoint_eq, atPoint_eq,
    rowMessage_eq, factor_step e.z p lt msg x, F.mul_assoc eta]

@[expose] def send (p : Transcript W) : Terms nu → W × W
  | [] => (F.zero,F.zero)
  | (eta,e) :: ts =>
    let h := messageFor eta e p
    let t := send p ts
    (F.add h.1 t.1, F.add h.2 t.2)

/-- In characteristic two, reconstruction of the omitted linear term
simplifies to the sum of the target and the quadratic coefficient. -/
private theorem decoded_add (a b : W) (u v : W × W) (x : W) :
    decoded F (F.add a b) (F.add u.1 v.1, F.add u.2 v.2) x =
      F.add (decoded F a u x) (decoded F b v x) := by
  have hh : ∀ z, F.add z z = F.zero := F.add_left_neg
  have hneg : ∀ z, F.neg z = z := fun _ => rfl
  simp only [decoded, evalCubic, reconstructG1, hh, F.add_zero, F.zero_add, hneg, F.zero_mul]
  rw [F.add_four_interchange a u.2 b v.2, F.right_distrib, F.right_distrib u.2 v.2,
    F.add_four_interchange (F.mul (F.add a u.2) x) (F.mul u.2 (F.mul x x)),
    F.add_four_interchange u.1 _ v.1]

theorem send_next (ts : Terms nu) (p : Transcript W) (lt : p.length < nu + nu)
    (msg : W × W) (x : W) :
    decoded F (remaining p ts) (send p ts) x = remaining (p ++ [(msg,x)]) ts := by
  induction ts with
  | nil =>
    simp only [send, remaining, decoded, evalCubic, reconstructG1, F.add_zero,
      F.neg_zero, F.zero_mul]
  | cons a ts ih =>
    obtain ⟨eta,e⟩ := a
    simp only [remaining, send, decoded_add, one_next eta e p lt msg x, ih]

/-- All matrices contribute to the same two-word message at each round. -/
@[expose] def prove (seed : Digest384) (xs : List (Entry nu)) : Messages :=
  if xs.isEmpty then [] else
    let ts := assign seed xs
    sendRounds (fun p => send p ts) (nu + nu) (roundSeed seed xs) []

private theorem assign_eq (seed : Digest384) (xs : List (Entry nu))
    (valid : ∀ e ∈ xs, e.claim.Holds F e.matrix) :
    actual (assign seed xs) = target (assign seed xs) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons e es ih =>
    have h : mle2 F e.matrix e.claim.alpha e.claim.beta = e.claim.gamma :=
      valid e (.head _)
    simp only [assign, actual, target, h, ih _ (fun a ha => valid a (.tail _ ha))]

private theorem honest_run (ts : Terms nu) (n : Nat) (d : Digest384) (p : Transcript W)
    (len : p.length + n = nu + nu) (live : Live ts p)
    (clean : NoRbrRoundFlip (Live ts) p) :
    let tr := p ++ replay d (sendRounds (fun q => send q ts) n d p)
    tr.length = nu + nu ∧ Live ts tr ∧ NoRbrRoundFlip (Live ts) tr := by
  induction n generalizing d p with
  | zero =>
    simp only [sendRounds, replay, List.append_nil]
    exact ⟨len,live,clean⟩
  | succ n ih =>
    let msg := send p ts
    let d' := nextRound d msg
    let x := sample d'
    have lt : p.length < nu + nu := by omega
    have hx : Live ts (p ++ [(msg,x)]) := by
      unfold Live at live ⊢
      rw [← send_next ts p lt msg x, live, claim_append]
    have hlen : (p ++ [(msg,x)]).length + n = nu + nu := by
      rw [List.length_append, List.length_singleton]
      omega
    simpa only [sendRounds, replay, List.append_assoc, List.singleton_append] using
      ih d' (p ++ [(msg,x)]) hlen hx (noRbrRoundFlip_snoc _ p _ clean (fun _ => live))

theorem complete_clean (seed : Digest384) (xs : List (Entry nu))
    (valid : ∀ e ∈ xs, e.claim.Holds F e.matrix) :
    verify seed xs (prove seed xs) = true ∧ ¬ Bad seed xs (prove seed xs) := by
  cases xs with
  | nil =>
    refine ⟨rfl,?_⟩
    rintro (⟨h,_⟩ | ⟨p,msg,x,rest,split,_⟩)
    · exact h valid
    · cases p <;> cases split
  | cons e es =>
    let xs := e :: es
    let ts := assign seed xs
    let d := roundSeed seed xs
    let p := replay d (sendRounds (fun q => send q ts) (nu + nu) d [])
    have h0 : Live ts [] := by
      unfold Live
      rw [initial_remaining]
      exact assign_eq seed xs valid
    have h : p.length = nu + nu ∧ Live ts p ∧ NoRbrRoundFlip (Live ts) p :=
      honest_run ts (nu + nu) d [] (Nat.zero_add _) h0 (noRbrRoundFlip_nil _)
    refine ⟨?_,?_⟩
    · change decide (p.length = nu + nu ∧ terminal ts p = claim F (target ts) p) = true
      exact decide_eq_true ⟨h.1,(terminal_eq ts p h.1).trans h.2.1⟩
    · rintro (⟨bad,_⟩ | ⟨q,msg,x,rest,split,_,_,dead,alive⟩)
      · exact bad valid
      · exact dead (h.2.2 q (msg,x) rest split alive)

theorem complete (seed : Digest384) (xs : List (Entry nu))
    (valid : ∀ e ∈ xs, e.claim.Holds F e.matrix) :
    verify seed xs (prove seed xs) = true :=
  (complete_clean seed xs valid).1

/-! ### Local cardinality bounds

These bounds concern fixed prefixes and messages, or fixed other
coefficients. They impose no distributional hypothesis on the hash. -/

private theorem decoded_degree (s : W) (m : W × W) :
    DegreeAtMost F 2 (decoded F s m) := by
  let b := reconstructG1 F s m.1 m.2 F.zero
  refine ⟨m.1, fun x => F.add b (F.mul m.2 x),
    ⟨b, fun _ => m.2, fun _ _ => rfl, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [decoded, evalCubic, b, F.right_distrib, F.mul_assoc, F.zero_mul, F.add_zero]

/-- A fixed false prefix has at most two live next challenges, regardless
of how many matrices contributed to the message. -/
theorem flip_bound (ts : Terms nu) (p : Transcript W) (msg : W × W)
    (lt : p.length < nu + nu) (dead : ¬ Live ts p) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun x => decide (remaining (p ++ [(msg,x)]) ts =
      claim F (target ts) (p ++ [(msg,x)]))).length ≤ 2 := by
  refine agreement_le F Aurora.Exec.Circuit384.gf192_cancel
    (decoded_degree (remaining p ts) (send p ts))
    (decoded_degree (claim F (target ts) p) msg) ?_ _ (nd.filter _) ?_
  · intro eq
    have sum (s : W) (m : W × W) :
        F.add (decoded F s m F.zero) (decoded F s m F.one) = s :=
      gruen_omit_g1_reconstruct_exact F s m.1 m.2 F.zero
    have h := sum (remaining p ts) (send p ts)
    rw [eq, sum] at h
    exact dead h.symm
  · intro x hx
    have h := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [send_next ts p lt msg x, h, claim_append]

private theorem append_terms (xs ys : Terms nu) :
    actual (xs ++ ys) = F.add (actual xs) (actual ys) ∧
    target (xs ++ ys) = F.add (target xs) (target ys) := by
  induction xs with
  | nil => simp only [List.nil_append, actual, target, F.zero_add, and_self]
  | cons a xs ih =>
    obtain ⟨eta,e⟩ := a
    simp only [List.cons_append, actual, target, ih.1, ih.2, F.add_assoc, and_self]

/-- Fix any false entry and every coefficient other than its own.
At most one choice of its coefficient can cancel the aggregate error. -/
theorem cancellation_bound (xs ys : Terms nu) (e : Entry nu)
    (wrong : ¬ e.claim.Holds F e.matrix) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun x => decide (actual (xs ++ (x,e) :: ys) =
      target (xs ++ (x,e) :: ys))).length ≤ 1 := by
  let a := F.add (actual xs) (actual ys)
  let b := mle2 F e.matrix e.claim.alpha e.claim.beta
  let c := F.add (target xs) (target ys)
  let d := e.claim.gamma
  let f := fun x => F.add a (F.mul b x)
  let g := fun x => F.add c (F.mul d x)
  have hf : DegreeAtMost F 1 f := ⟨a,fun _ => b,fun _ _ => rfl,fun _ => rfl⟩
  have hg : DegreeAtMost F 1 g := ⟨c,fun _ => d,fun _ _ => rfl,fun _ => rfl⟩
  have ne : f ≠ g := by
    intro eq
    have h0 := congrFun eq F.zero
    have h1 := congrFun eq F.one
    dsimp only [f,g] at h0 h1
    rw [F.mul_zero,F.mul_zero,F.add_zero,F.add_zero] at h0
    rw [F.mul_one,F.mul_one,h0] at h1
    have h := congrArg (F.add (F.neg c)) h1
    rw [← F.add_assoc _ c b, ← F.add_assoc _ c d, F.add_left_neg, F.zero_add, F.zero_add] at h
    exact wrong h
  refine agreement_le F Aurora.Exec.Circuit384.gf192_cancel hf hg ne _ (nd.filter _) ?_
  intro x hx
  have h := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨ha,ht⟩ := append_terms xs ((x,e) :: ys)
  rw [ha, ht, actual, target, F.add_comm (F.mul x b), F.add_comm (F.mul x d),
    ← F.add_assoc, ← F.add_assoc, F.mul_comm x b, F.mul_comm x d] at h
  exact h

/-- Public-coin receiver for the final sparse tier. The coefficient list is
checked before zipping so no entry can be silently dropped. -/
@[expose] def verifyTape (xs : List (Entry nu)) (etas : List W) (tr : Transcript W) : Bool :=
  if etas.length = xs.length then
    if xs.isEmpty then tr.isEmpty else
      let ts := etas.zip xs
      decide (tr.length = nu + nu ∧ terminal ts tr = claim F (target ts) tr)
  else false

private theorem assign_snd (seed : Digest384) (xs : List (Entry nu)) :
    (assign seed xs).map Prod.snd = xs := by
  induction xs generalizing seed with
  | nil => rfl
  | cons e es ih => rw [assign, List.map_cons, ih]

theorem verify_eq_tape (seed : Digest384) (xs : List (Entry nu)) (ms : Messages) :
    verify seed xs ms = verifyTape xs ((assign seed xs).map Prod.fst)
      (replay (roundSeed seed xs) ms) := by
  have len : ((assign seed xs).map Prod.fst).length = xs.length := by
    rw [List.length_map, ← List.length_map (f := Prod.snd), assign_snd]
  have paired : ((assign seed xs).map Prod.fst).zip xs = assign seed xs :=
    (List.zip_of_prod rfl (assign_snd seed xs)).symm
  rw [verifyTape, ite_eq_left len, verify]
  simp only [paired]
  cases xs <;> cases ms <;> rfl

private theorem zip_valid (xs : List (Entry nu)) (etas : List W)
    (valid : ∀ e ∈ xs, e.claim.Holds F e.matrix) :
    actual (etas.zip xs) = target (etas.zip xs) := by
  induction xs generalizing etas with
  | nil => rw [List.zip_nil_right]; rfl
  | cons e xs ih =>
    cases etas with
    | nil => rfl
    | cons eta etas =>
      have he : mle2 F e.matrix e.claim.alpha e.claim.beta = e.claim.gamma :=
        valid e (.head _)
      rw [List.zip_cons_cons, actual, target, he, ih _ (fun y m => valid y (.tail _ m))]

/-- Condition on the coefficients preceding the last incorrect entry.
All later entries contribute the same value to both sums, whatever their
coefficients. Thus a single exceptional coefficient suffices for the count. -/
private theorem cancellation_tapes (xs : List (Entry nu)) (pre : Terms nu)
    (wrong : ¬ ∀ e ∈ xs, e.claim.Holds F e.matrix) (pool : List W) (nd : pool.Nodup) :
    let d := coinDraws pool xs.length
    (d.filter fun etas => decide (actual (pre ++ etas.zip xs) =
      target (pre ++ etas.zip xs))).length * pool.length ≤ 1 * d.length := by
  induction xs generalizing pre with
  | nil => exact False.elim (wrong (fun _ m => nomatch m))
  | cons e xs ih =>
    intro d
    by_cases rest : ∀ t ∈ xs, t.claim.Holds F t.matrix
    · have err : ¬ e.claim.Holds F e.matrix :=
        fun h => wrong (List.forall_mem_cons.mpr ⟨h,rest⟩)
      refine chargeFirstDraw pool xs.length _
        (fun x => decide (actual (pre ++ [(x,e)]) = target (pre ++ [(x,e)])))
        pool.length 1 0 (Nat.mul_le_mul_right _ (cancellation_bound pre [] e err pool nd)) ?_
      intro x good
      have ne := of_decide_eq_false good
      rw [List.filter_eq_nil_iff.mpr ?_, List.length_nil, Nat.zero_mul]
      · exact Nat.zero_le _
      intro ys _ yes
      apply ne
      have h := of_decide_eq_true yes
      have eq : pre ++ ((x :: ys).zip (e :: xs)) = (pre ++ [(x,e)]) ++ ys.zip xs := by
        rw [List.zip_cons_cons, List.append_assoc, List.singleton_append]
      rw [eq, (append_terms _ _).1, (append_terms _ _).2, zip_valid xs ys rest] at h
      have hc := congrArg (fun v => F.add v (F.neg (target (ys.zip xs)))) h
      simp only [F.add_assoc, F.add_right_neg, F.add_zero] at hc
      exact hc
    · refine chargeFirstDraw pool xs.length _ (fun _ => false) pool.length 0 1 ?_ ?_
      · rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true), List.length_nil, Nat.zero_mul]
        exact Nat.zero_le _
      intro x _
      simpa only [List.append_assoc, List.singleton_append, List.zip_cons_cons] using!
        ih (pre ++ [(x,e)]) rest

private theorem sparse_rounds (xs : List (Entry nu)) (nonempty : xs ≠ [])
    (etas : List W) (separated : actual (etas.zip xs) ≠ target (etas.zip xs))
    (sender : Transcript W → W × W) (pool : List W) (nd : pool.Nodup) :
    let d := coinDraws pool (nu + nu)
    (d.filter fun cs => verifyTape xs etas (play sender cs)).length * pool.length ≤
      4 * nu * d.length := by
  let ts := etas.zip xs
  have finalLive (p : Transcript W) (len : p.length = nu + nu)
      (ok : verifyTape xs etas p = true) : Live ts p := by
    rw [verifyTape] at ok
    split at ok
    · rw [List.isEmpty_eq_false_iff.mpr nonempty, ite_eq_right Bool.false_ne_true] at ok
      exact (terminal_eq ts p len).symm.trans (of_decide_eq_true ok).2
    · contradiction
  have dead : ¬ Live ts [] := by
    rw [Live, initial_remaining]
    exact separated
  have bound := adaptive_tape_bound (nu+nu) (fun _ => 2) (Live ts) sender pool
    (verifyTape xs etas) finalLive (by
      intro p lt no test yes
      refine Nat.le_trans ?_ (flip_bound ts p (sender p) lt no pool nd)
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro x _ hx
      exact decide_eq_true (Decidable.byContradiction (yes x hx)))
    (nu+nu) [] (Nat.zero_add _) dead
  have cost (n : Nat) : Aurora.Proof.BridgeCut.sumBadCard (fun _ => 2) n = 2 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Aurora.Proof.BridgeCut.sumBadCard, ih, Nat.mul_succ]
  rw [cost, show 2 * (nu + nu) = 4 * nu by omega] at bound
  exact bound

/-- Ordered independent coefficient and round tapes. The sender sees every
coefficient before choosing the first message and may adapt at each round.
The root budget allows one coin per sparse entry and two per round. -/
theorem verifyTape_bound (xs : List (Entry nu))
    (wrong : ¬ ∀ e ∈ xs, e.claim.Holds F e.matrix)
    (send : List W → Transcript W → W × W) (pool : List W) (nd : pool.Nodup) :
    let d := drawPairs (coinDraws pool xs.length) (coinDraws pool (nu + nu))
    (d.filter fun p => verifyTape xs p.1 (play (send p.1) p.2)).length * pool.length ≤
      (xs.length + 4 * nu) * d.length := by
  have nonempty : xs ≠ [] := by
    rintro rfl
    exact wrong (fun _ m => nomatch m)
  refine drawPairs_bound _ _ (fun etas => decide (actual (etas.zip xs) = target (etas.zip xs)))
    _ _ _ _ ?_ ?_
  · exact Nat.le_trans (cancellation_tapes xs [] wrong pool nd)
      (Nat.mul_le_mul_right _ (List.length_pos_iff.mpr nonempty))
  intro etas _ clean
  exact sparse_rounds xs nonempty etas (of_decide_eq_false clean) (send etas) pool nd

end MultiVk

inductive ProofTree (P : Type) (nu : Nat) where
  | leaf (l : Packet P nu)
  | join (left right : ProofTree P nu)

abbrev Tree := ProofTree LeafProof
abbrev CompactTree := ProofTree CompactLeafProof

/-- One recursive child and the current local statement. -/
@[expose] def ProofTree.step (child : ProofTree P nu) (localStep : Packet P nu) : ProofTree P nu :=
  .join child (.leaf localStep)

@[expose] def ProofTree.leaves : ProofTree P nu → List (Packet P nu)
  | .leaf l => [l]
  | .join l r => l.leaves ++ r.leaves

@[expose] def ProofTree.span (t : ProofTree P nu) := t.leaves.flatMap Packet.inputs

/-- Independent statement of the sparse RAM handoffs. -/
@[expose] def ProofTree.boundary : ProofTree P nu → Option (List RamSlotVal)
  | .leaf l => if StrictlySortedRamSlots l.ram then some l.ram else none
  | .join l r => l.boundary.bind fun x => r.boundary.bind (mergeSparseRamSlots x)

namespace Tree
@[match_pattern] abbrev leaf (l : Leaf nu) := ProofTree.leaf l
@[match_pattern] abbrev join (l r : Tree nu) := ProofTree.join l r
abbrev step (child : Tree nu) (localStep : Leaf nu) := ProofTree.step child localStep
abbrev leaves (t : Tree nu) : List (Leaf nu) := ProofTree.leaves t
abbrev span (t : Tree nu) := ProofTree.span t
abbrev boundary (t : Tree nu) := ProofTree.boundary t
end Tree

theorem Tree.span_assoc (a b c : Tree nu) :
    ((a.join b).join c).span = (a.join (b.join c)).span := by
  simp only [ProofTree.span,ProofTree.leaves,List.append_assoc]

structure Frontier (R : Type) (nu : Nat) where
  acc : FoldAcc R
  inputs : List UInt64
  pending : PendingVkClaims R nu
  semVk : Hash256

structure Checked (R : Type) (nu : Nat) where
  front : Frontier R nu
  events : List (Merge R nu)
  rest : Receipt R

/-- A frontier carries the sparse RAM boundary and the algebraic charge of
the subtree. The final batch is charged when the root is discharged.
Commitment and opening events are accounted for separately. -/
@[expose] def frontier (semVk : Hash256) (ram : List RamSlotVal) (cost : Nat) (span : List UInt64)
    (xs : PendingVkClaims R nu) : Frontier R nu :=
  ⟨{SkewPresBridge.emptyFoldAcc with ramBoundary := ram, rbrNum := cost},span,xs,semVk⟩

/-- The collapse point costs ν, the cubic rounds cost 3ν, and the
three-way evaluation batch costs two. The two value-only messages
inside the Mosaic reduction do not carry a degree charge. -/
@[expose] def Leaf.charge (l : Leaf nu) : Nat :=
  4 * nu + 2 + 2 * (nu + l.layout.ambientVars + (nu + nu))

/-- The sender and receiver must agree on the leaf charge because it
enters the child frontier digest. No proof conversion is involved. -/
class LeafFormat (P : Type) where
  verify : {n : Nat} → Packet P n → Registry n → Option (Claim GF192Word n)
  charge : {n : Nat} → Packet P n → Nat

instance : LeafFormat LeafProof where
  verify := Leaf.verify
  charge := Leaf.charge

@[expose] def CompactLeaf.verify (l : CompactLeaf nu) (reg : Registry nu) :=
  (reg.lookup l.s.implVk).bind fun g =>
    if g.cert.check l.ports l.s then verifyLeafSingleOpening384 l.s l.ports l.root l.raw
    else none

instance : LeafFormat CompactLeafProof where
  verify := CompactLeaf.verify
  charge := fun {n} l => singleCharge n l.layout.ambientVars (portWords l.ports).length

@[expose] def Packet.cost [LeafFormat P] (l : Packet P nu) := LeafFormat.charge l
@[expose] def Packet.receive [LeafFormat P] (l : Packet P nu) (reg : Registry nu) :=
  LeafFormat.verify l reg
@[expose] def Packet.Settled [LeafFormat P] (l : Packet P nu) (reg : Registry nu) : Prop :=
  ∃ c, l.receive reg = some c ∧ Holds reg c

@[expose] def ProofTree.leafCharge [LeafFormat P] : ProofTree P nu → Nat
  | .leaf l => l.cost
  | .join l r => l.leafCharge + r.leafCharge

abbrev Tree.leafCharge (t : Tree nu) := ProofTree.leafCharge t

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose] def checkLeafWithCoins (reg : Registry nu)
    (verify : Packet P nu → Option (Claim GF192Word nu)) (l : Packet P nu) (ms : Receipt GF192Word) :
    Option (Checked GF192Word nu) :=
  if StrictlySortedRamSlots l.ram then
    (verify l).map fun c =>
      ⟨frontier reg.spec.semVk l.ram l.cost l.inputs [c],[],ms⟩
  else none

end Shared
abbrev checkLeafWithCoins (reg : Registry nu) := Shared.checkLeafWithCoins (P := LeafProof) reg

@[expose] def checkLeaf (reg : Registry nu) :=
  checkLeafWithCoins reg (fun l => Leaf.verify l reg)

@[expose] def Checked.numSameVkMerges (z : Checked R nu) : Nat := z.events.length

@[expose] def ProofTree.arity {nu : Nat} : ProofTree P nu → Nat
  | .leaf _ => 0
  | .join _ _ => 2

abbrev Tree.arity (t : Tree nu) := ProofTree.arity t

@[expose] def holoClaimWords {nu : Nat} (c : Claim GF192Word nu) : List UInt64 :=
  [c.vk.w0, c.vk.w1, c.vk.w2, c.vk.w3] ++
    (List.ofFn c.alpha).flatMap Scaled.limbs ++
    (List.ofFn c.beta).flatMap Scaled.limbs ++
    Scaled.limbs c.gamma

/-- Prefix-free word serialization of a Tree-PCD frontier, binding width `nu`, child arity
(`0` for leaf, `2` for binary join), ordered public `inputs`, sparse `ramBoundary` slots,
accumulated `rbrNum`, and every pending `HoloStructureClaim` `(vk, alpha, beta, gamma)`. -/
@[expose] def frontierFrame {nu : Nat} (arity : Nat) (f : Frontier GF192Word nu) : List UInt64 :=
  [f.semVk.w0,f.semVk.w1,f.semVk.w2,f.semVk.w3] ++
    natWords nu ++ natWords arity ++
    natWords f.inputs.length ++ f.inputs ++
    natWords f.acc.ramBoundary.length ++ f.acc.ramBoundary.flatMap ramSlotWords ++
    natWords f.acc.rbrNum ++
    natWords f.pending.length ++ f.pending.flatMap holoClaimWords

@[expose] def frontierDigest384 {nu : Nat} (arity : Nat) (f : Frontier GF192Word nu) : Digest384 :=
  CircuitFS.step default 0x5452454550434430 (frontierFrame arity f)

theorem holoClaimWords_length (a : Claim GF192Word nu) :
    (holoClaimWords a).length = 7 + 6 * nu := by
  simp only [holoClaimWords, List.length_append, Circuit384.flatMap_limbs_length,
    List.length_ofFn, Scaled.limbs, List.length_cons, List.length_nil]
  omega

theorem holoClaimWords_append_inj {nu : Nat} (a b : Claim GF192Word nu)
    (xs ys : List UInt64)
    (h : holoClaimWords a ++ xs = holoClaimWords b ++ ys) : a = b ∧ xs = ys := by
  rcases a with ⟨⟨a0, a1, a2, a3⟩, aα, aβ, aγ⟩
  rcases b with ⟨⟨b0, b1, b2, b3⟩, bα, bβ, bγ⟩
  simp only [holoClaimWords, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
  obtain ⟨hAlphaL, h⟩ := RootStatement.flatMap_append_inj Scaled.limbs RootStatement.limbs_append_inj
    (List.ofFn aα) (List.ofFn bα) _ _ (by rw [List.length_ofFn, List.length_ofFn]) h
  obtain ⟨hBetaL, h⟩ := RootStatement.flatMap_append_inj Scaled.limbs RootStatement.limbs_append_inj
    (List.ofFn aβ) (List.ofFn bβ) _ _ (by rw [List.length_ofFn, List.length_ofFn]) h
  obtain ⟨rfl, hRest⟩ := RootStatement.limbs_append_inj aγ bγ xs ys h
  have hα : aα = bα := by
    funext i
    have e := congrArg (fun l : List GF192Word => l[i.val]?) hAlphaL
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using e
  have hβ : aβ = bβ := by
    funext i
    have e := congrArg (fun l : List GF192Word => l[i.val]?) hBetaL
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using e
  subst hα hβ
  exact ⟨rfl, hRest⟩

/-- Full cross-width, cross-arity injectivity of `frontierFrame`: no prover can alter `nu`,
child `arity`, `inputs`, `ramBoundary`, `rbrNum`, or any pending `HoloStructureClaim`
without changing `frontierFrame`. -/
theorem frontierFrame_injective {nu₁ nu₂ : Nat} (arity₁ arity₂ : Nat)
    (f₁ : Frontier GF192Word nu₁) (f₂ : Frontier GF192Word nu₂)
    (h : frontierFrame arity₁ f₁ = frontierFrame arity₂ f₂) :
    nu₁ = nu₂ ∧ arity₁ = arity₂ ∧ f₁.inputs = f₂.inputs ∧
    f₁.acc.ramBoundary = f₂.acc.ramBoundary ∧ f₁.acc.rbrNum = f₂.acc.rbrNum ∧
    HEq f₁.pending f₂.pending ∧ f₁.semVk = f₂.semVk := by
  simp only [frontierFrame, List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq] at h
  obtain ⟨a,b,c,d,h⟩ := h
  have sem : f₁.semVk = f₂.semVk := congr (congr (congr (congrArg Hash256.mk a) b) c) d
  obtain ⟨hNu, h⟩ := natWords_append_inj nu₁ nu₂ _ _ h
  subst hNu
  obtain ⟨hAr, h⟩ := natWords_append_inj arity₁ arity₂ _ _ h
  obtain ⟨hInLen, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hIn, h⟩ := u64_list_append_inj f₁.inputs f₂.inputs _ _ hInLen h
  obtain ⟨hRamLen, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hRam, h⟩ := RootStatement.flatMap_append_inj ramSlotWords ramSlotWords_append_inj
    f₁.acc.ramBoundary f₂.acc.ramBoundary _ _ hRamLen h
  obtain ⟨hRbr, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hPendLen, h⟩ := natWords_append_inj _ _ _ _ h
  have hPendPad :
      f₁.pending.flatMap holoClaimWords ++ [] = f₂.pending.flatMap holoClaimWords ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  obtain ⟨hPend, _⟩ := RootStatement.flatMap_append_inj holoClaimWords holoClaimWords_append_inj
    f₁.pending f₂.pending [] [] hPendLen hPendPad
  exact ⟨rfl, hAr, hIn, hRam, hRbr, heq_of_eq hPend,sem⟩

/-- Join sponge seed binding both child frontier digests (including child arities) and width `nu`. -/
@[expose] def joinSeedFS384 (nu xArity yArity : Nat)
    (x y : Frontier GF192Word nu) : Digest384 :=
  CircuitFS.step (frontierDigest384 xArity x) 0x545245454a4f494e
    (CircuitFS.words (frontierDigest384 yArity y) ++ natWords nu)

/-- Equality of precisely the public fields serialized in a child frame. -/
@[expose] def SameFrontier {n m : Nat} (a b : Nat)
    (x : Frontier GF192Word n) (y : Frontier GF192Word m) : Prop :=
  n = m ∧ a = b ∧ x.inputs = y.inputs ∧ x.acc.ramBoundary = y.acc.ramBoundary ∧
    x.acc.rbrNum = y.acc.rbrNum ∧ HEq x.pending y.pending ∧ x.semVk = y.semVk

@[expose] def FrontierCollision {n m : Nat} (a b : Nat)
    (x : Frontier GF192Word n) (y : Frontier GF192Word m) : Prop :=
  frontierFrame a x ≠ frontierFrame b y ∧
    frontierDigest384 a x = frontierDigest384 b y

/-- Equal join seeds either identify both ordered child frames or give a
collision, located at a child digest or at the final duplex step. -/
theorem joinSeedFS384_binding {n m : Nat} (a b c d : Nat)
    (x y : Frontier GF192Word n) (u v : Frontier GF192Word m)
    (same : joinSeedFS384 n a b x y = joinSeedFS384 m c d u v) :
    (SameFrontier a c x u ∧ SameFrontier b d y v) ∨
    FrontierCollision a c x u ∨ FrontierCollision b d y v ∨
    ((frontierDigest384 a x, CircuitFS.words (frontierDigest384 b y) ++ natWords n) ≠
      (frontierDigest384 c u, CircuitFS.words (frontierDigest384 d v) ++ natWords m) ∧
      joinSeedFS384 n a b x y = joinSeedFS384 m c d u v) := by
  by_cases inputs : (frontierDigest384 a x, CircuitFS.words (frontierDigest384 b y) ++ natWords n) =
      (frontierDigest384 c u, CircuitFS.words (frontierDigest384 d v) ++ natWords m)
  · obtain ⟨left, rest⟩ := Prod.mk.inj inputs
    have right := (RootStatement.rootWords_append_inj _ _ _ _ rest).1
    by_cases hx : frontierFrame a x = frontierFrame c u
    · by_cases hy : frontierFrame b y = frontierFrame d v
      · exact .inl ⟨frontierFrame_injective _ _ _ _ hx, frontierFrame_injective _ _ _ _ hy⟩
      · exact .inr (.inr (.inl ⟨hy,right⟩))
    · exact .inr (.inl ⟨hx,left⟩)
  · exact .inr (.inr (.inr ⟨inputs,same⟩))

/-- The receipt suffix length indexes the next independent merge tape
in reverse postorder. The Fiat–Shamir instance uses the seed instead. -/
abbrev MergeDraw := NodePath → Nat → Digest384 → List (GF192Word × GF192Word) →
  GF192Word × Transcript GF192Word

@[expose] def fsDraw : MergeDraw := fun _ _ seed rounds =>
  (CircuitFS.sample seed, Aurora.Exec.JaggedOpening.replay seed rounds)

@[expose, specialize] def checkJobsWithCoins {nu : Nat} (draw : MergeDraw) (p : NodePath) (seed : Digest384) :
    List (Job GF192Word nu) → Receipt GF192Word → Option (Replay GF192Word nu)
  | [], ms => some ⟨[], [], ms⟩
  | (a, none) :: js, ms =>
    let seed' := CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)
    (checkJobsWithCoins draw p seed' js ms).map fun s => { s with pending := a :: s.pending }
  | (_, some _) :: _, [] => none
  | (a, some b) :: js, m :: ms =>
    if hash256EqB b.vk a.vk = true ∧ m.rounds.length = nu + nu then
      let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
      let (rho,tr) := draw p ms.length sRho m.rounds
      let e : Merge GF192Word nu := ⟨p, a, b, rho, tr, m.gamma⟩
      let sNext := CircuitFS.step (m.rounds.foldl Aurora.Exec.JaggedOpening.nextRound sRho)
        0x5452454547414d31 (Scaled.limbs m.gamma)
      (e.run gf192RingModel).bind fun o => (checkJobsWithCoins draw p sNext js ms).map fun s =>
        ⟨o.claim :: s.pending, e :: s.events, s.rest⟩
    else none

@[expose, specialize] def checkJoinWithCoins {nu : Nat} (draw : MergeDraw) (p : NodePath) (xArity yArity : Nat)
    (x y : Frontier GF192Word nu) (ms : Receipt GF192Word) : Option (Checked GF192Word nu) :=
  if !hash256EqB x.semVk y.semVk then none else
  (mergeSparseRamSlots x.acc.ramBoundary y.acc.ramBoundary).bind fun ram =>
    let seed := joinSeedFS384 nu xArity yArity x y
    (checkJobsWithCoins draw p seed (align x.pending y.pending) ms).map fun s =>
      let cost := x.acc.rbrNum + y.acc.rbrNum + (4 * nu + 1) * s.events.length
      ⟨frontier x.semVk ram cost (x.inputs ++ y.inputs) s.pending, s.events, s.rest⟩

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose, specialize] def replayTreeWithCoins {nu : Nat} (reg : Registry nu)
    (verify : Packet P nu → Option (Claim GF192Word nu)) (draw : MergeDraw) :
    NodePath → ProofTree P nu → Receipt GF192Word → Option (Checked GF192Word nu)
  | _, .leaf l, ms => checkLeafWithCoins reg verify l ms
  | path, .join l r, ms =>
    (replayTreeWithCoins reg verify draw (false :: path) l ms).bind fun x =>
      (replayTreeWithCoins reg verify draw (true :: path) r x.rest).bind fun y =>
        (checkJoinWithCoins draw path l.arity r.arity x.front y.front y.rest).map fun z =>
          { z with events := x.events ++ y.events ++ z.events }

end Shared
abbrev replayTreeWithCoins (reg : Registry nu) := Shared.replayTreeWithCoins (P := LeafProof) reg

/-- In the Fiat–Shamir instance the combiner follows both claims, and
each subsequent challenge follows its round message. -/
@[expose] def checkJobsFS384 {nu : Nat} (p : NodePath) (seed : Digest384) :=
  checkJobsWithCoins (nu := nu) fsDraw p seed

@[expose] def checkJoinFS384 {nu : Nat} (p : NodePath) (xArity yArity : Nat) :=
  checkJoinWithCoins (nu := nu) fsDraw p xArity yArity

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose] def replayTreeFS384 {nu : Nat} (reg : Registry nu) :
    NodePath → ProofTree P nu → Receipt GF192Word → Option (Checked GF192Word nu) :=
  replayTreeWithCoins reg (fun l => l.receive reg) fsDraw

end Shared
abbrev replayTreeFS384 (reg : Registry nu) := Shared.replayTreeFS384 (P := LeafProof) reg

/-- Honest Fiat–Shamir pair fold prover for `checkJobsFS384`. -/
@[expose] def honestPairFS384 {nu : Nat} (reg : Registry nu) (p : NodePath)
    (seed : Digest384) (a b : Claim GF192Word nu) : Merge GF192Word nu × Digest384 :=
  let F := gf192RingModel
  let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
  let rho := CircuitFS.sample sRho
  let k := ((reg.lookup a.vk).map Gear.key).getD default
  let cl := batch F a b rho
  let rounds := Aurora.Exec.JaggedOpening.sendRounds
    (honest F (flattenHoloMatrix k.matrix) (holoBatchEqWeight F a.vk cl)) (nu + nu) sRho []
  let tr := Aurora.Exec.JaggedOpening.replay sRho rounds
  let z := point F (m := nu + nu) tr
  let gamma := k.eval (splitHoloAlpha z) (splitHoloBeta z)
  let sNext := CircuitFS.step (rounds.foldl Aurora.Exec.JaggedOpening.nextRound sRho)
    0x5452454547414d31 (Scaled.limbs gamma)
  (⟨p, a, b, rho, tr, gamma⟩, sNext)

@[expose] def proposeJobsFS384 {nu : Nat} (reg : Registry nu) (p : NodePath)
    (seed : Digest384) : List (Job GF192Word nu) → Proposal GF192Word nu
  | [] => ⟨[], [], true⟩
  | (a, none) :: js =>
    let seed' := CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)
    let s := proposeJobsFS384 reg p seed' js
    { s with pending := a :: s.pending }
  | (a, some b) :: js =>
    let (e, sNext) := honestPairFS384 reg p seed a b
    let s := proposeJobsFS384 reg p sNext js
    ⟨e.output gf192RingModel :: s.pending, e.message :: s.messages,
      e.nonzero gf192RingModel && s.nonzero⟩

namespace Shared
variable {P : Type} [LeafFormat P]

/-- Track the exact frontier alongside messages so every parent join computes the identical
child `frontierDigest384` without re-running the verifier. -/
@[expose] def proposeTreeFS384 {nu : Nat} (reg : Registry nu) :
    NodePath → ProofTree P nu → Proposal GF192Word nu × Frontier GF192Word nu
  | _, .leaf l =>
    let cs := (l.receive reg).toList
    (⟨cs, [], true⟩, frontier reg.spec.semVk l.ram l.cost l.inputs cs)
  | path, .join l r =>
    let (px, fx) := proposeTreeFS384 reg (false :: path) l
    let (py, fy) := proposeTreeFS384 reg (true :: path) r
    let js := align px.pending py.pending
    let seed := joinSeedFS384 nu l.arity r.arity fx fy
    let pz := proposeJobsFS384 reg path seed js
    let ram := (mergeSparseRamSlots fx.acc.ramBoundary fy.acc.ramBoundary).getD []
    let numMerges := (js.filter fun j => j.2.isSome).length
    let cost := fx.acc.rbrNum + fy.acc.rbrNum + (4 * nu + 1) * numMerges
    (⟨pz.pending, px.messages ++ py.messages ++ pz.messages,
      px.nonzero && py.nonzero && pz.nonzero⟩,
     frontier fx.semVk ram cost (fx.inputs ++ fy.inputs) pz.pending)

end Shared
abbrev proposeTreeFS384 (reg : Registry nu) := Shared.proposeTreeFS384 (P := LeafProof) reg

/-- Every `Merge` event emitted by `replayTreeFS384` has its combiner `rho` and every sumcheck
challenge coin causally squeezed from the duplex sponge after absorbing both incoming claims and
preceding round messages. -/
@[expose] def FsMergeCausal {nu : Nat} (seed : Digest384) (e : Merge GF192Word nu) : Prop :=
    let sRho := CircuitFS.step seed 0x5452454552484f31
      (holoClaimWords e.left ++ holoClaimWords e.right)
    e.rho = CircuitFS.sample sRho ∧
    e.tr = Aurora.Exec.JaggedOpening.replay sRho (e.tr.map Prod.fst)

private theorem replay_map_fst (seed : Digest384) :
    (rs : List (GF192Word × GF192Word)) →
    (Aurora.Exec.JaggedOpening.replay seed rs).map Prod.fst = rs
  | [] => rfl
  | m :: ms => by
    simp only [Aurora.Exec.JaggedOpening.replay, List.map_cons]
    rw [replay_map_fst _ ms]

private theorem replay_len_fs (seed : Digest384) :
    (rs : List (GF192Word × GF192Word)) →
    (Aurora.Exec.JaggedOpening.replay seed rs).length = rs.length
  | [] => rfl
  | _ :: ms => by
    rw [Aurora.Exec.JaggedOpening.replay, List.length_cons, replay_len_fs _ ms, List.length_cons]

/-- Each job consumes exactly its segment of the event log. Passing a key
and completing a fold have different domains. In particular the seed of a
later job includes the preceding messages and terminal value. -/
@[expose] def FsJobsCausal (path : NodePath) : Digest384 → List (Job GF192Word nu) →
    List (Merge GF192Word nu) → Prop
  | _, [], es => es = []
  | seed, (a,none) :: js, es =>
    FsJobsCausal path (CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)) js es
  | _, (_,some _) :: _, [] => False
  | seed, (a,some b) :: js, e :: es =>
    let sr := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
    let sn := CircuitFS.step ((e.tr.map Prod.fst).foldl Aurora.Exec.JaggedOpening.nextRound sr)
      0x5452454547414d31 (Scaled.limbs e.gamma)
    e.path = path ∧ e.left = a ∧ e.right = b ∧ b.vk = a.vk ∧
    FsMergeCausal seed e ∧ FsJobsCausal path sn js es

namespace Shared
variable {P : Type} [LeafFormat P]

/-- The child replays fix both the starting seed and the ordered job list.
There is no free choice of a seed, a frontier, or a split of the message stream. -/
@[expose] def FsTreeCausal (reg : Registry nu) : NodePath → ProofTree P nu → Receipt GF192Word →
    List (Merge GF192Word nu) → Prop
  | _, .leaf _, _, es => es = []
  | p, .join l r, ms, es =>
    ∃ x y here, replayTreeFS384 reg (false :: p) l ms = some x ∧
      replayTreeFS384 reg (true :: p) r x.rest = some y ∧
      checkJoinFS384 p l.arity r.arity x.front y.front y.rest = some here ∧
      es = x.events ++ y.events ++ here.events ∧
      FsTreeCausal reg (false :: p) l ms x.events ∧
      FsTreeCausal reg (true :: p) r x.rest y.events ∧
      FsJobsCausal p (joinSeedFS384 nu l.arity r.arity x.front y.front)
        (align x.front.pending y.front.pending) here.events

end Shared
abbrev FsTreeCausal (reg : Registry nu) := Shared.FsTreeCausal (P := LeafProof) reg

/-- Transcript alignment with the verifier's challenge schedule.
A passing job consumes no receipt. Each pair uses one receipt and
advances the sponge on the transmitted rounds and terminal value. -/
@[expose] def CoinsJobsCausal (draw : MergeDraw) (path : NodePath) :
    Digest384 → List (Job GF192Word nu) → Receipt GF192Word → List (Merge GF192Word nu) → Prop
  | _, [], _, es => es = []
  | seed, (a,none) :: js, ms, es =>
    CoinsJobsCausal draw path (CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)) js ms es
  | _, (_,some _) :: _, [], _ => False
  | _, (_,some _) :: _, _ :: _, [] => False
  | seed, (a,some b) :: js, m :: ms, e :: es =>
    let sr := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
    let sn := CircuitFS.step (m.rounds.foldl Aurora.Exec.JaggedOpening.nextRound sr)
      0x5452454547414d31 (Scaled.limbs m.gamma)
    e.path = path ∧ e.left = a ∧ e.right = b ∧ b.vk = a.vk ∧
    (e.rho,e.tr) = draw path ms.length sr m.rounds ∧ e.gamma = m.gamma ∧
    CoinsJobsCausal draw path sn js ms es

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose] def CoinsTreeCausal (reg : Registry nu)
    (verify : Packet P nu → Option (Claim GF192Word nu)) (draw : MergeDraw) :
    NodePath → ProofTree P nu → Receipt GF192Word → List (Merge GF192Word nu) → Prop
  | _, .leaf _, _, es => es = []
  | p, .join l r, ms, es =>
    ∃ x y here, replayTreeWithCoins reg verify draw (false :: p) l ms = some x ∧
      replayTreeWithCoins reg verify draw (true :: p) r x.rest = some y ∧
      checkJoinWithCoins draw p l.arity r.arity x.front y.front y.rest = some here ∧
      es = x.events ++ y.events ++ here.events ∧
      CoinsTreeCausal reg verify draw (false :: p) l ms x.events ∧
      CoinsTreeCausal reg verify draw (true :: p) r x.rest y.events ∧
      CoinsJobsCausal draw p (joinSeedFS384 nu l.arity r.arity x.front y.front)
        (align x.front.pending y.front.pending) y.rest here.events

end Shared
abbrev CoinsTreeCausal (reg : Registry nu) := Shared.CoinsTreeCausal (P := LeafProof) reg

theorem checkJobsWithCoins_spec {nu : Nat} (reg : Registry nu) (draw : MergeDraw) (p : NodePath)
    (seed : Digest384) (js : List (Job GF192Word nu)) (ms : Receipt GF192Word)
    (res : Replay GF192Word nu)
    (ok : checkJobsWithCoins draw p seed js ms = some res) :
    res.pending.map HoloStructureClaim.vk = js.map (fun j => j.1.vk) ∧
    res.events.length = (js.filter fun j => j.2.isSome).length ∧
    CoinsJobsCausal draw p seed js ms res.events ∧
    (AllValid reg res.pending →
      (∀ e ∈ res.events, ¬ e.Bad reg) →
      ∀ j ∈ js, Holds reg j.1 ∧ ∀ b ∈ j.2, Holds reg b) := by
  induction js generalizing seed ms res with
  | nil =>
    rw [checkJobsWithCoins] at ok
    cases ok
    exact ⟨rfl, rfl, rfl, by simp⟩
  | cons j js ih =>
    obtain ⟨a, _ | b⟩ := j
    · rw [checkJobsWithCoins] at ok
      obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨keys, n, caus, back⟩ := ih _ _ _ ran
      refine ⟨by simp only [List.map_cons, keys], n, caus, ?_⟩
      intro valid clean
      rw [List.forall_mem_cons]
      exact ⟨⟨valid a (.head _), by simp⟩, back (fun _ h => valid _ (.tail _ h)) clean⟩
    · cases ms with
      | nil => simp [checkJobsWithCoins] at ok
      | cons m ms =>
        rw [checkJobsWithCoins] at ok
        split at ok
        · rename_i guarded
          have same := (hash256EqB_eq_true_iff _ _).mp guarded.1
          obtain ⟨out, run, next⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp next
          obtain ⟨keys, n, caus, back⟩ := ih _ _ _ ran
          let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
          let rho := (draw p ms.length sRho m.rounds).1
          let tr := (draw p ms.length sRho m.rounds).2
          let e : Merge GF192Word nu := ⟨p, a, b, rho, tr, m.gamma⟩
          have key : out.claim.vk = a.vk := by
            rw [(foldHoloStructureClaims_spec gf192RingModel a.vk
              (batch gf192RingModel a b rho) tr m.gamma out run).2.1]
          refine ⟨by simp only [List.map_cons, key, keys], by simp [n],
            ⟨rfl,rfl,rfl,same,rfl,rfl,caus⟩, ?_⟩
          intro valid clean
          have both := e.backward reg out same run (valid _ (.head _)) (clean _ (.head _))
          rw [List.forall_mem_cons]
          exact ⟨⟨both.1, by simp; exact both.2⟩,
            back (fun _ h => valid _ (.tail _ h)) (fun _ h => clean _ (.tail _ h))⟩
        · contradiction

namespace Shared
variable {P : Type} [LeafFormat P]

structure Invariant (reg : Registry nu) (verify : Packet P nu → Option (Claim GF192Word nu))
    (t : ProofTree P nu) (z : Checked GF192Word nu) : Prop where
  semantic : z.front.semVk = reg.spec.semVk
  distinct : (z.front.pending.map HoloStructureClaim.vk).Nodup
  inputs : z.front.inputs = t.span
  boundary : t.boundary = some z.front.acc.ramBoundary
  sorted : StrictlySortedRamSlots z.front.acc.ramBoundary = true
  count : z.events.length + z.front.pending.length = t.leaves.length
  charge : z.front.acc.rbrNum = t.leafCharge + (4 * nu + 1) * z.events.length
  back : AllValid reg z.front.pending → (∀ e ∈ z.events, ¬ e.Bad reg) →
    ∀ l ∈ t.leaves, ∃ c, verify l = some c ∧ Holds reg c

theorem replayTreeWithCoins_sound {nu : Nat} (reg : Registry nu)
    (verify : Packet P nu → Option (Claim GF192Word nu)) (draw : MergeDraw) (p : NodePath)
    (t : ProofTree P nu) (ms : Receipt GF192Word) (z : Checked GF192Word nu)
    (ok : replayTreeWithCoins reg verify draw p t ms = some z) :
    Invariant reg verify t z ∧
    CoinsTreeCausal reg verify draw p t ms z.events := by
  induction t generalizing p ms z with
  | leaf l =>
    rw [replayTreeWithCoins, checkLeafWithCoins] at ok
    split at ok
    · rename_i sort
      obtain ⟨c,verified,rfl⟩ := Option.map_eq_some_iff.mp ok
      refine ⟨⟨rfl, by simp [frontier], by simp [frontier, ProofTree.span, ProofTree.leaves],
        by rw [ProofTree.boundary, ite_eq_left sort]; rfl, sort, rfl, rfl, ?_⟩, rfl⟩
      intro valid _ a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨c,verified,valid _ (.head _)⟩
    · contradiction
  | join l r il ir =>
    rw [replayTreeWithCoins] at ok
    obtain ⟨x', hx', ok'⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y', hy', ok'⟩ := Option.bind_eq_some_iff.mp ok'
    obtain ⟨o, join, rfl⟩ := Option.map_eq_some_iff.mp ok'
    have replayed := join
    rw [checkJoinWithCoins] at join
    split at join
    · contradiction
    obtain ⟨ram, merged, join⟩ := Option.bind_eq_some_iff.mp join
    obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp join
    obtain ⟨left, causL⟩ := il _ _ _ hx'
    obtain ⟨right, causR⟩ := ir _ _ _ hy'
    obtain ⟨keys, cnt, causS, back⟩ :=
      checkJobsWithCoins_spec reg draw p (joinSeedFS384 nu l.arity r.arity x'.front y'.front)
        _ _ _ ran
    refine ⟨⟨left.semantic, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact keys.symm ▸ align_keys _ _ left.distinct right.distinct
    · change x'.front.inputs ++ y'.front.inputs = _
      rw [left.inputs, right.inputs, ProofTree.span, ProofTree.span, ProofTree.span, ProofTree.leaves, List.flatMap_append]
    · rw [ProofTree.boundary, left.boundary, right.boundary]
      exact merged
    · exact mergeSparseRamSlots_preserves_strictSort _ _ _ left.sorted right.sorted merged
    · change (x'.events ++ y'.events ++ s.events).length + s.pending.length = _
      have len := congrArg List.length keys
      rw [List.length_map, List.length_map] at len
      rw [List.length_append, List.length_append, ProofTree.leaves, List.length_append]
      have a := align_length x'.front.pending y'.front.pending
      have b := left.count
      have c := right.count
      omega
    · change x'.front.acc.rbrNum + y'.front.acc.rbrNum + (4 * nu + 1) * s.events.length =
        (l.leafCharge + r.leafCharge) + (4 * nu + 1) * (x'.events ++ y'.events ++ s.events).length
      rw [left.charge, right.charge, List.length_append, List.length_append, Nat.mul_add, Nat.mul_add]
      omega
    · intro valid clean
      change ∀ e ∈ x'.events ++ y'.events ++ s.events, ¬ e.Bad reg at clean
      rw [List.forall_mem_append, List.forall_mem_append] at clean
      obtain ⟨vl, vr⟩ := (align_all _ _ _).mp (back valid clean.2)
      rw [ProofTree.leaves, List.forall_mem_append]
      exact ⟨left.back vl clean.1.1, right.back vr clean.1.2⟩
    · exact ⟨x',y',_,hx',hy',replayed,rfl,causL,causR,causS⟩

end Shared
abbrev Invariant (reg : Registry nu) := Shared.Invariant (P := LeafProof) reg

theorem replayTreeWithCoins_sound {nu : Nat} (reg : Registry nu)
    (verify : Leaf nu → Option (Claim GF192Word nu)) (draw : MergeDraw) (p : NodePath)
    (t : Tree nu) (ms : Receipt GF192Word) (z : Checked GF192Word nu)
    (ok : replayTreeWithCoins reg verify draw p t ms = some z) :
    Invariant reg verify t z ∧
    CoinsTreeCausal reg verify draw p t ms z.events :=
  Shared.replayTreeWithCoins_sound reg verify draw p t ms z ok

private theorem CoinsJobsCausal.toFS (p : NodePath) (seed : Digest384)
    (js : List (Job GF192Word nu)) (ms : Receipt GF192Word) (es : List (Merge GF192Word nu))
    (ok : CoinsJobsCausal fsDraw p seed js ms es) : FsJobsCausal p seed js es := by
  induction js generalizing seed ms es with
  | nil => exact ok
  | cons j js ih =>
    obtain ⟨a, _ | b⟩ := j
    · exact ih (CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)) ms es ok
    · cases ms with
      | nil => contradiction
      | cons m ms =>
        cases es with
        | nil => contradiction
        | cons e es =>
          rw [CoinsJobsCausal] at ok
          obtain ⟨path, left, right, same, draw, gamma, rest⟩ := ok
          obtain ⟨rho, tr⟩ := Prod.mk.inj draw
          have fst := (congrArg (List.map Prod.fst) tr).trans (replay_map_fst _ _)
          rw [FsJobsCausal]
          refine ⟨path,left,right,same,?_,?_⟩
          · rw [FsMergeCausal,left,right,fst]
            exact ⟨rho,tr⟩
          · rw [fst,gamma]
            exact ih _ ms es rest

namespace Shared
variable {P : Type} [LeafFormat P]

private theorem CoinsTreeCausal.toFS (reg : Registry nu) (p : NodePath) (t : ProofTree P nu)
    (ms : Receipt GF192Word) (es : List (Merge GF192Word nu))
    (ok : CoinsTreeCausal reg (fun l => l.receive reg) fsDraw p t ms es) :
    FsTreeCausal reg p t ms es := by
  induction t generalizing p ms es with
  | leaf => exact ok
  | join l r il ir =>
    rw [CoinsTreeCausal] at ok
    obtain ⟨x,y,z,hx,hy,hz,events,left,right,jobs⟩ := ok
    exact ⟨x,y,z,hx,hy,hz,events,il _ _ _ left,ir _ _ _ right,jobs.toFS⟩

end Shared

theorem checkJobsFS384_spec {nu : Nat} (reg : Registry nu) (p : NodePath)
    (seed : Digest384) (js : List (Job GF192Word nu)) (ms : Receipt GF192Word)
    (res : Replay GF192Word nu)
    (ok : checkJobsFS384 p seed js ms = some res) :
    res.pending.map HoloStructureClaim.vk = js.map (fun j => j.1.vk) ∧
    res.events.length = (js.filter fun j => j.2.isSome).length ∧
    FsJobsCausal p seed js res.events ∧
    (AllValid reg res.pending →
      (∀ e ∈ res.events, ¬ e.Bad reg) →
      ∀ j ∈ js, Holds reg j.1 ∧ ∀ b ∈ j.2, Holds reg b) := by
  obtain ⟨keys,n,causal,back⟩ := checkJobsWithCoins_spec reg fsDraw p seed js ms res ok
  exact ⟨keys,n,causal.toFS,back⟩

namespace Shared
variable {P : Type} [LeafFormat P]

theorem replayTreeFS384_sound {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : ProofTree P nu) (ms : Receipt GF192Word) (z : Checked GF192Word nu)
    (ok : replayTreeFS384 reg p t ms = some z) :
    Invariant reg (fun l => l.receive reg) t z ∧
    FsTreeCausal reg p t ms z.events := by
  obtain ⟨inv,causal⟩ :=
    replayTreeWithCoins_sound reg (fun l => l.receive reg) fsDraw p t ms z ok
  exact ⟨inv,causal.toFS⟩

end Shared
theorem replayTreeFS384_sound {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : Tree nu) (ms : Receipt GF192Word) (z : Checked GF192Word nu)
    (ok : replayTreeFS384 reg p t ms = some z) :
    Invariant reg (fun l => Leaf.verify l reg) t z ∧
    FsTreeCausal reg p t ms z.events :=
  Shared.replayTreeFS384_sound reg p t ms z ok

private theorem honestPairFS384_spec {nu : Nat} (reg : Registry nu) (p : NodePath)
    (seed : Digest384) (a b : Claim GF192Word nu) (same : b.vk = a.vk)
    (ha : Holds reg a) (hb : Holds reg b)
    (nz : (honestPairFS384 reg p seed a b).1.nonzero gf192RingModel = true) :
    let e := (honestPairFS384 reg p seed a b).1
    e.message.rounds.length = nu + nu ∧
    ∃ o, e.run gf192RingModel = some o ∧
      o.claim = e.output gf192RingModel ∧
      Holds reg o.claim := by
  let F := gf192RingModel
  obtain ⟨k, hk, va⟩ := ha
  obtain ⟨k', hk', vb⟩ := hb
  rw [same, hk] at hk'
  cases hk'
  let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
  let rho := CircuitFS.sample sRho
  let cl := batch F a b rho
  let f := flattenHoloMatrix k.key.matrix
  let g := holoBatchEqWeight F a.vk cl
  let rounds := Aurora.Exec.JaggedOpening.sendRounds (honest F f g) (nu + nu) sRho []
  let tr := Aurora.Exec.JaggedOpening.replay sRho rounds
  have hSend : tr.length = nu + nu ∧ play (honest F f g) (tr.map Prod.snd) = tr :=
    Aurora.Exec.JaggedOpening.replay_send (honest F f g) (nu + nu) sRho []
  have hFst : tr.map Prod.fst = rounds := replay_map_fst sRho rounds
  have hRoundsLen : rounds.length = nu + nu := (replay_len_fs sRho rounds).symm.trans hSend.1
  let z := point F (m := nu + nu) tr
  let gamma := k.key.eval (splitHoloAlpha z) (splitHoloBeta z)
  have hGamma : gamma = mle2 F k.key.matrix (splitHoloAlpha z) (splitHoloBeta z) :=
    k.key.eval_eq _ _
  have hPairEq : (honestPairFS384 reg p seed a b).1 = ⟨p, a, b, rho, tr, gamma⟩ := by
    dsimp only [honestPairFS384]
    rw [hk]
    rfl
  have hValid : ∀ x ∈ cl, x.2.vk = a.vk → x.2.Holds F k.key.matrix := by
    intro x hx _
    rcases List.mem_cons.mp hx with rfl | h
    · exact va
    · obtain rfl := List.mem_singleton.mp h
      exact vb
  have hProveEq : proveHoloFold F a.vk k.key.matrix cl (tr.map Prod.snd) = (tr, gamma) := by
    dsimp only [proveHoloFold]
    rw [hSend.2, hGamma]
  rw [hPairEq, Merge.nonzero, decide_eq_true_eq] at nz
  have hNzProve :
      holoBatchEqFast F a.vk cl
        (point F (m := nu + nu) (proveHoloFold F a.vk k.key.matrix cl (tr.map Prod.snd)).1) ≠
      F.zero := by
    rw [hProveEq]
    exact nz
  obtain ⟨o, hRun, hVk, _, hHolds⟩ := foldHoloStructureClaims_complete F a.vk k.key.matrix cl
    hValid (tr.map Prod.snd) ((List.length_map _).trans hSend.1) hNzProve
  change foldHoloStructureClaims F a.vk cl
    (proveHoloFold F a.vk k.key.matrix cl (tr.map Prod.snd)).1
    (proveHoloFold F a.vk k.key.matrix cl (tr.map Prod.snd)).2 = some o at hRun
  rw [hProveEq] at hRun
  dsimp only
  rw [hPairEq]
  refine ⟨by dsimp only [Merge.message]; rw [hFst]; exact hRoundsLen, o, hRun, ?_,
    k, by rw [hVk, hk], hHolds⟩
  exact (foldHoloStructureClaims_spec F a.vk cl tr gamma o hRun).2.1

theorem checkJobsFS384_complete {nu : Nat} (reg : Registry nu) (p : NodePath)
    (seed : Digest384) (js : List (Job GF192Word nu)) (tail : Receipt GF192Word)
    (paired : ∀ a b, (a, some b) ∈ js → b.vk = a.vk)
    (valid : ∀ j ∈ js, Holds reg j.1 ∧ ∀ b ∈ j.2, Holds reg b)
    (nz : (proposeJobsFS384 reg p seed js).nonzero = true) :
    let s := proposeJobsFS384 reg p seed js
    AllValid reg s.pending ∧
    ∃ es, es.length = (js.filter fun j => j.2.isSome).length ∧
      checkJobsFS384 p seed js (s.messages ++ tail) = some ⟨s.pending, es, tail⟩ := by
  unfold checkJobsFS384
  induction js generalizing seed with
  | nil => exact ⟨by simp [proposeJobsFS384, AllValid], [], rfl, rfl⟩
  | cons j js ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp valid
    have pairs := fun a b h => paired a b (.tail _ h)
    obtain ⟨a, _ | b⟩ := j
    · let seed' := CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)
      obtain ⟨v, es, hLen, h⟩ := ih seed' pairs rest nz
      refine ⟨List.forall_mem_cons.mpr ⟨head.1, v⟩, es, hLen, ?_⟩
      dsimp only [proposeJobsFS384]
      rw [checkJobsWithCoins]
      dsimp only
      rw [h]
      rfl
    · simp only [proposeJobsFS384, Bool.and_eq_true] at nz
      let pair := honestPairFS384 reg p seed a b
      obtain ⟨v, es, hEsLen, h⟩ := ih pair.2 pairs rest nz.2
      obtain ⟨len, o, run, outEq, vo⟩ := honestPairFS384_spec reg p seed a b
        (paired a b (.head _)) head.1 (head.2 b rfl) nz.1
      rw [outEq] at vo
      refine ⟨List.forall_mem_cons.mpr ⟨vo, v⟩, pair.1 :: es,
        by simp [hEsLen], ?_⟩
      dsimp only [proposeJobsFS384]
      have eq := (hash256EqB_eq_true_iff _ _).mpr (paired a b (.head _))
      rw [List.cons_append, checkJobsWithCoins, ite_eq_left (And.intro eq len)]
      dsimp only [fsDraw]
      let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
      have hFst : pair.1.message.rounds = pair.1.tr.map Prod.fst := rfl
      have hReplay : Aurora.Exec.JaggedOpening.replay sRho pair.1.message.rounds = pair.1.tr := by
        dsimp only [pair, honestPairFS384, Merge.message]
        rw [replay_map_fst]
      have hPair1 : (⟨p, a, b, CircuitFS.sample sRho,
          Aurora.Exec.JaggedOpening.replay sRho pair.1.message.rounds, pair.1.message.gamma⟩ :
          Merge GF192Word nu) = pair.1 := by
        rw [hReplay]
        dsimp only [pair, honestPairFS384, Merge.message]
      have hSeedNext :
          CircuitFS.step (pair.1.message.rounds.foldl Aurora.Exec.JaggedOpening.nextRound sRho)
            0x5452454547414d31 (Scaled.limbs pair.1.message.gamma) = pair.2 := by
        dsimp only [pair, honestPairFS384, Merge.message]
        rw [replay_map_fst]
      rw [hPair1, hSeedNext, run, Option.bind_some, h, Option.map_some, outEq]

namespace Shared
variable {P : Type} [LeafFormat P]

theorem replayTreeFS384_complete {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : ProofTree P nu) (tail : Receipt GF192Word) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Settled reg)
    (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg p t).1.nonzero = true) :
    let (prop, front) := proposeTreeFS384 reg p t
    front.semVk = reg.spec.semVk ∧ AllValid reg prop.pending ∧
    front.inputs = t.span ∧
    front.acc.ramBoundary = ram ∧
    ∃ events, replayTreeFS384 reg p t (prop.messages ++ tail) =
      some ⟨front, events, tail⟩ := by
  unfold replayTreeFS384
  induction t generalizing p ram tail with
  | leaf l =>
    obtain ⟨c,hc,v⟩ := valid l (.head _)
    rw [ProofTree.boundary] at boundary
    split at boundary
    · rename_i sorted
      cases boundary
      refine ⟨rfl, by simpa [proposeTreeFS384, hc, AllValid] using v,
        by simp [frontier, ProofTree.span, ProofTree.leaves], rfl, [], ?_⟩
      simp only [replayTreeWithCoins, checkLeafWithCoins, sorted, hc, Option.map_some, Option.toList_some,
        ↓reduceIte, List.nil_append]
    · contradiction
  | join l r il ir =>
    rw [ProofTree.leaves, List.forall_mem_append] at valid
    rw [ProofTree.boundary] at boundary
    obtain ⟨u, bu, h⟩ := Option.bind_eq_some_iff.mp boundary
    obtain ⟨v, bv, merged⟩ := Option.bind_eq_some_iff.mp h
    let lx := proposeTreeFS384 reg (false :: p) l
    let ry := proposeTreeFS384 reg (true :: p) r
    let js := align lx.1.pending ry.1.pending
    let seed := joinSeedFS384 nu l.arity r.arity lx.2 ry.2
    let pz := proposeJobsFS384 reg p seed js
    change (lx.1.nonzero && ry.1.nonzero && pz.nonzero) = true at nz
    rw [Bool.and_eq_true, Bool.and_eq_true] at nz
    obtain ⟨semX, vx, inX, ramX, ex, hx⟩ := il (false :: p) (ry.1.messages ++ (pz.messages ++ tail))
      u valid.1 bu nz.1.1
    obtain ⟨semY, vy, inY, ramY, ey, hy⟩ := ir (true :: p) (pz.messages ++ tail)
      v valid.2 bv nz.1.2
    obtain ⟨vz, ez, ezLen, hz⟩ := checkJobsFS384_complete reg p seed js tail
      (align_match _ _) ((align_all _ _ _).mpr ⟨vx, vy⟩) nz.2
    have hMerged : mergeSparseRamSlots lx.2.acc.ramBoundary ry.2.acc.ramBoundary = some ram := by
      rw [ramX, ramY]; exact merged
    have hSpan : lx.2.inputs ++ ry.2.inputs = (l.join r).span := by
      rw [inX, inY, ProofTree.span, ProofTree.span, ProofTree.span, ProofTree.leaves, List.flatMap_append]
    refine ⟨semX, vz, ?_, ?_, ex ++ ey ++ ez, ?_⟩
    · dsimp only [proposeTreeFS384, frontier]
      exact hSpan
    · dsimp only [proposeTreeFS384, frontier]
      change (mergeSparseRamSlots lx.2.acc.ramBoundary ry.2.acc.ramBoundary).getD [] = ram
      rw [hMerged]; rfl
    · dsimp only [proposeTreeFS384]
      rw [List.append_assoc, List.append_assoc, replayTreeWithCoins, hx, Option.bind_some]
      dsimp only
      rw [hy, Option.bind_some]
      dsimp only [checkJoinWithCoins]
      have same := (hash256EqB_eq_true_iff _ _).mpr (semX.trans semY.symm)
      rw [same,Bool.not_true,ite_eq_right Bool.false_ne_true,hMerged,Option.bind_some]
      have pendingEq (q : NodePath) (u : ProofTree P nu) :
          (proposeTreeFS384 reg q u).2.pending = (proposeTreeFS384 reg q u).1.pending := by
        cases u <;> rfl
      rw [pendingEq, pendingEq]
      unfold checkJobsFS384 at hz
      rw [hz, Option.map_some, Option.map_some, ezLen]
      rfl

end Shared
theorem replayTreeFS384_complete {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : Tree nu) (tail : Receipt GF192Word) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, Leaf.Valid l reg)
    (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg p t).1.nonzero = true) :
    let (prop, front) := proposeTreeFS384 reg p t
    front.semVk = reg.spec.semVk ∧ AllValid reg prop.pending ∧
    front.inputs = t.span ∧
    front.acc.ramBoundary = ram ∧
    ∃ events, replayTreeFS384 reg p t (prop.messages ++ tail) =
      some ⟨front, events, tail⟩ :=
  Shared.replayTreeFS384_complete reg p t tail ram valid boundary nz

/-! ## One public root decision -/

/-- At the terminal the verifier computes one sparse linear combination.
All terms use identical row and column basis arrays. -/
@[expose] def sparseEntry (k : SparkKey nu) (c : Claim GF192Word nu) : MultiVk.Entry nu :=
  ⟨c,k.matrix,k.evalCached,fun x y => (k.evalCached_eq x y).trans (k.eval_eq x y)⟩

/-- Evaluate a single claim. This is the boundary API for single-key
consumers and the direct baseline. The tree uses the shared batch below. -/
@[expose] def discharge (reg : Registry nu) (c : Claim GF192Word nu) : Bool :=
  match reg.lookup c.vk with
  | none => false
  | some g => decide (g.key.eval c.alpha c.beta = c.gamma)

theorem discharge_iff (reg : Registry nu) (c : Claim GF192Word nu) :
    discharge reg c = true ↔ Holds reg c := by
  cases hit : reg.lookup c.vk <;>
    simp [discharge, Holds, hit, RouterKey.eval_eq, HoloStructureClaim.Holds]

/-- Tier zero is settled immediately. A sparse key contributes exactly
one term, retaining the original point and value in the transcript. -/
@[expose] def routeClaim (k : RouterKey nu) (c : Claim GF192Word nu) :
    Option (List (MultiVk.Entry nu)) :=
  match k with
  | .regular _ => if k.eval c.alpha c.beta = c.gamma then some [] else none
  | .spark s => some [sparseEntry s c]

@[expose] def prepare (reg : Registry nu) :
    PendingVkClaims GF192Word nu → Option (List (MultiVk.Entry nu))
  | [] => some []
  | c :: cs => (reg.lookup c.vk).bind fun g =>
    (routeClaim g.key c).bind fun xs => (prepare reg cs).map (xs ++ ·)

private def Prepared (xs : Option (List (MultiVk.Entry nu))) : Prop :=
  ∃ es, xs = some es ∧ ∀ e ∈ es, e.claim.Holds gf192RingModel e.matrix

private theorem routeClaim_iff (k : RouterKey nu) (c : Claim GF192Word nu) :
    Prepared (routeClaim k c) ↔ c.Holds gf192RingModel k.matrix := by
  cases k with
  | regular r =>
    rw [routeClaim, RouterKey.eval_eq]
    unfold HoloStructureClaim.Holds
    split <;> simp_all [Prepared]
  | spark s => simp [Prepared,routeClaim,sparseEntry,RouterKey.matrix]

private theorem prepare_iff (reg : Registry nu) (cs : PendingVkClaims GF192Word nu) :
    Prepared (prepare reg cs) ↔ AllValid reg cs := by
  induction cs with
  | nil => simp [Prepared,prepare,AllValid]
  | cons c cs ih =>
    rw [prepare, show AllValid reg (c :: cs) ↔ Holds reg c ∧ AllValid reg cs from
      List.forall_mem_cons, ← ih]
    cases hit : reg.lookup c.vk with
    | none => simp [Prepared,Holds,hit]
    | some g =>
      have head : Holds reg c ↔ Prepared (routeClaim g.key c) := by
        rw [routeClaim_iff]
        simp [Holds,hit]
      rw [head, Option.bind_some]
      cases routeClaim g.key c <;> cases prepare reg cs <;>
        simp [Prepared, or_imp, forall_and]

structure RootProof where
  merges : Receipt GF192Word
  rounds : MultiVk.Messages

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose] def proveTree (reg : Registry nu) (t : ProofTree P nu) : RootProof :=
  let (prop, f) := proposeTreeFS384 reg [] t
  let xs := (prepare reg f.pending).getD []
  ⟨prop.messages, MultiVk.prove (frontierDigest384 t.arity f) xs⟩

end Shared
abbrev proveTree (reg : Registry nu) := Shared.proveTree (P := LeafProof) reg

/-- Public random choices and interactive responses, separate from the
deterministic receipt format. The leaf receiver, job checks, registry and
sparse terminal equation are shared by both modes. -/
structure Schedule (nu : Nat) where
  leaf : Leaf nu → LeafTrace nu
  merge : MergeDraw
  root : Digest384 → List (MultiVk.Entry nu) → MultiVk.Messages →
    List GF192Word × Transcript GF192Word

@[expose] def fsSchedule (nu : Nat) : Schedule nu where
  leaf := Leaf.fs
  merge := fsDraw
  root seed xs ms := ((MultiVk.assign seed xs).map Prod.fst,
    JaggedOpening.replay (MultiVk.roundSeed seed xs) ms)

@[expose] def finishRoot (z : Checked GF192Word nu) (sparse : Nat) : Checked GF192Word nu :=
  {z with front := {z.front with pending := [], acc :=
      {z.front.acc with rbrNum := z.front.acc.rbrNum + (4 * nu + sparse)}}}

namespace Shared
variable {P : Type} [LeafFormat P]

@[expose] def totalRbrNum (t : ProofTree P nu) (merges sparse : Nat) :=
  t.leafCharge + (4 * nu + 1) * merges + (4 * nu + sparse)

@[expose] def decideWith (reg : Registry nu) (t : ProofTree P nu) (proof : RootProof)
    (verify : Packet P nu → Option (Claim GF192Word nu)) (draw : MergeDraw)
    (root : Digest384 → List (MultiVk.Entry nu) → MultiVk.Messages →
      List GF192Word × Transcript GF192Word) : Option (Checked GF192Word nu) :=
  (replayTreeWithCoins reg verify draw [] t proof.merges).bind fun z =>
    (prepare reg z.front.pending).bind fun xs =>
      let (etas,tr) := root (frontierDigest384 t.arity z.front) xs proof.rounds
      if z.rest.isEmpty && MultiVk.verifyTape xs etas tr then
        some (finishRoot z xs.length)
      else none

/-- The public verifier receives no challenges. Alignment can take
quadratic time in the number of keys. Sparse work is shared across the
remaining keys but still reads all their registered entries. -/
@[expose] def decideRoot (reg : Registry nu) (t : ProofTree P nu) (proof : RootProof) :=
  decideWith reg t proof (fun l => l.receive reg) fsDraw (fsSchedule nu).root

theorem decideRoot_fs (reg : Registry nu) (t : ProofTree P nu) (proof : RootProof) :
    decideRoot reg t proof =
      (replayTreeFS384 reg [] t proof.merges).bind fun z =>
        (prepare reg z.front.pending).bind fun xs =>
          if z.rest.isEmpty && MultiVk.verify (frontierDigest384 t.arity z.front) xs proof.rounds then
            some (finishRoot z xs.length)
          else none := by
  simp only [MultiVk.verify_eq_tape]
  rfl

/-- Only events on the actually replayed tree and its exact ordered
sparse sublist are charged. -/
@[expose] def TreeEvent (reg : Registry nu) (t : ProofTree P nu) (proof : RootProof)
    (z : Checked GF192Word nu) : Prop :=
  (∃ e ∈ z.events, e.Bad reg) ∨
    ∃ r xs, replayTreeFS384 reg [] t proof.merges = some r ∧
      prepare reg r.front.pending = some xs ∧
      MultiVk.Bad (frontierDigest384 t.arity r.front) xs proof.rounds

theorem tree_sound (reg : Registry nu) (t : ProofTree P nu) (proof : RootProof)
    (z : Checked GF192Word nu) (ok : decideRoot reg t proof = some z) :
    z.front.pending = [] ∧ z.rest = [] ∧ z.front.inputs = t.span ∧
    t.boundary = some z.front.acc.ramBoundary ∧
    StrictlySortedRamSlots z.front.acc.ramBoundary = true ∧
    z.front.semVk = reg.spec.semVk ∧
    (∃ r xs, replayTreeFS384 reg [] t proof.merges = some r ∧
      prepare reg r.front.pending = some xs ∧
      z.front.acc.rbrNum = totalRbrNum t z.numSameVkMerges xs.length) ∧
    ((∀ l ∈ t.leaves, l.Settled reg) ∨ TreeEvent reg t proof z) := by
  rw [decideRoot_fs] at ok
  obtain ⟨r,run,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,ready,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inv,_⟩ := replayTreeFS384_sound reg [] t _ _ run
  split at h
  · rename_i checked
    cases h
    obtain ⟨empty,verified⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨rfl,List.isEmpty_iff.mp empty,inv.inputs,inv.boundary,inv.sorted,inv.semantic,
      ⟨r,xs,run,ready,congrArg (· + (4 * nu + xs.length)) inv.charge⟩,?_⟩
    rcases MultiVk.sound _ xs proof.rounds verified with valid | bad
    · by_cases event : ∃ e ∈ r.events, e.Bad reg
      · exact .inr (.inl event)
      · exact .inl (inv.back ((prepare_iff reg _).mp ⟨xs,ready,valid⟩)
          (fun e he err => event ⟨e,he,err⟩))
    · exact .inr (.inr ⟨r,xs,run,ready,bad⟩)
  · contradiction

theorem tree_complete (reg : Registry nu) (t : ProofTree P nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Settled reg) (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg [] t).1.nonzero = true) :
    ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  obtain ⟨_,v,hIn,hRam,es,run⟩ := replayTreeFS384_complete reg [] t [] ram valid boundary nz
  rw [List.append_nil] at run
  have pend : (proposeTreeFS384 reg [] t).2.pending = (proposeTreeFS384 reg [] t).1.pending := by
    cases t <;> rfl
  obtain ⟨xs,prepared,holds⟩ := (prepare_iff reg _).mpr v
  rw [← pend] at prepared
  rw [decideRoot_fs]
  simp only [proveTree,run,Option.bind_some,prepared,Option.getD_some,
    List.isEmpty_nil,Bool.true_and,MultiVk.complete _ _ holds,↓reduceIte]
  exact ⟨_,rfl,hIn,hRam,rfl⟩

end Shared

abbrev totalRbrNum (t : Tree nu) := Shared.totalRbrNum t

@[expose] def decideRootWithCoins (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (coins : Schedule nu) : Option (Checked GF192Word nu) :=
  Shared.decideWith reg t proof (fun l => Leaf.verifyWith l reg (coins.leaf l)) coins.merge coins.root

abbrev decideRoot (reg : Registry nu) := Shared.decideRoot (P := LeafProof) reg

theorem decideRoot_fs (reg : Registry nu) (t : Tree nu) (proof : RootProof) :
    decideRoot reg t proof =
      (replayTreeFS384 reg [] t proof.merges).bind fun z =>
        (prepare reg z.front.pending).bind fun xs =>
          if z.rest.isEmpty && MultiVk.verify (frontierDigest384 t.arity z.front) xs proof.rounds then
            some (finishRoot z xs.length)
          else none :=
  Shared.decideRoot_fs reg t proof

abbrev TreeEvent (reg : Registry nu) := Shared.TreeEvent (P := LeafProof) reg

theorem tree_sound (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked GF192Word nu) (ok : decideRoot reg t proof = some z) :
    z.front.pending = [] ∧ z.rest = [] ∧ z.front.inputs = t.span ∧
    t.boundary = some z.front.acc.ramBoundary ∧
    StrictlySortedRamSlots z.front.acc.ramBoundary = true ∧
    z.front.semVk = reg.spec.semVk ∧
    (∃ r xs, replayTreeFS384 reg [] t proof.merges = some r ∧
      prepare reg r.front.pending = some xs ∧
      z.front.acc.rbrNum = totalRbrNum t z.numSameVkMerges xs.length) ∧
    ((∀ l ∈ t.leaves, Leaf.Valid l reg) ∨ TreeEvent reg t proof z) :=
  Shared.tree_sound reg t proof z ok

theorem tree_semantic_sound (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked GF192Word nu) (ok : decideRoot reg t proof = some z)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    (∀ l ∈ t.leaves, ∃ g, reg.lookup l.s.implVk = some g ∧
      g.key.vk = l.s.implVk ∧ g.cert.check l.ports l.s = true ∧
      ∀ tables salt, l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout tables) salt →
        (LocalSpartanSat l.s g.key.matrix l.ports tables ∧ l.ports.semVk = reg.spec.semVk ∧
          reg.spec.Holds l.ports tables) ∨
        LeafMosaicEvent l.s l.ports (Leaf.fs l) g.key.matrix tables salt decode decodeSalt) ∨
    TreeEvent reg t proof z := by
  obtain ⟨_,_,_,_,_,_,_,valid | event⟩ := tree_sound reg t proof z ok
  · exact .inl fun l member => (valid l member).sound decode decodeSalt
  · exact .inr event

theorem tree_complete (reg : Registry nu) (t : Tree nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, Leaf.Valid l reg) (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg [] t).1.nonzero = true) :
    ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] :=
  Shared.tree_complete reg t ram valid boundary nz

/-! ## Public-coin replay of matching jobs -/

section MergeTapes

local notation "D" => gf192RingModel
local notation "E" => GF192Word

/-- The pre-draw strategy sees exactly the preceding tapes. The field challenges,
messages, matrix and input claims are those of the matching job in the replay. -/
@[expose] def Follows (reg : Registry nu) (next : List (List E) → MergeStrategy E nu) :
    List (List E) → List (List E) → List (Merge E nu) → Prop
  | _, [], [] => True
  | past, (rho :: cs) :: ts, e :: es =>
    let s := next past
    s.left = e.left ∧ s.right = e.right ∧
    (∀ g, reg.lookup e.left.vk = some g → s.matrix = g.key.matrix) ∧
    e.rho = rho ∧ e.tr = play (s.send rho) cs ∧
    Follows reg next (past ++ [rho :: cs]) ts es
  | _, _, _ => False

theorem Follows.length (reg : Registry nu) (next : List (List E) → MergeStrategy E nu)
    (past tapes : List (List E)) (es : List (Merge E nu))
    (h : Follows reg next past tapes es) : es.length = tapes.length := by
  induction es generalizing past tapes with
  | nil => cases tapes <;> simp_all [Follows]
  | cons e es ih =>
    cases tapes with
    | nil => contradiction
    | cons t ts =>
      cases t with
      | nil => contradiction
      | cons rho cs =>
        rw [List.length_cons,List.length_cons,ih _ _ h.2.2.2.2.2]

theorem Follows.bad (reg : Registry nu) (next : List (List E) → MergeStrategy E nu)
    (past tapes : List (List E)) (es : List (Merge E nu))
    (h : Follows reg next past tapes es)
    (bad : ∃ e ∈ es, e.Bad reg) :
    anyBadMerge D gf192_cancel next past tapes = true := by
  induction es generalizing past tapes with
  | nil => simp at bad
  | cons e es ih =>
    cases tapes with
    | nil => contradiction
    | cons t ts =>
      cases t with
      | nil => contradiction
      | cons rho cs =>
        rw [Follows] at h
        obtain ⟨a,b,mat,r,tr,rest⟩ := h
        obtain ⟨v,m,ev⟩ := bad
        rcases List.mem_cons.mp m with rfl | hv
        · obtain ⟨g,hg,event⟩ := ev
          apply anyBadMerge_of_event D gf192_cancel next past _ [] rho cs ts rfl
          dsimp only
          rw [List.append_nil,a,b,mat g hg,← tr,← r]
          exact event
        · rw [anyBadMerge,Bool.or_eq_true]
          exact .inr (ih _ _ rest ⟨v,hv,ev⟩)

/-- Honest prover for a matching job on a verifier-supplied tape. -/
@[expose] def honestMergeAt (reg : Registry nu) (p : NodePath)
    (a b : Claim E nu) (rho : E) (cs : List E) : Merge E nu :=
  let k := ((reg.lookup a.vk).map Gear.key).getD default
  let (tr,gamma) := proveHoloFold D a.vk k.matrix (batch D a b rho) cs
  ⟨p,a,b,rho,tr,gamma⟩

theorem honestMergeAt_complete (reg : Registry nu) (p : NodePath) (a b : Claim E nu)
    (same : b.vk = a.vk) (ha : Holds reg a) (hb : Holds reg b)
    (rho : E) (cs : List E) (len : cs.length = nu + nu)
    (nz : (honestMergeAt reg p a b rho cs).nonzero D = true) :
    let e := honestMergeAt reg p a b rho cs
    e.tr.length = nu + nu ∧ ∃ o, e.run D = some o ∧ o.claim = e.output D ∧ Holds reg o.claim := by
  intro e
  obtain ⟨g,hg,va⟩ := ha
  obtain ⟨g',hg',vb⟩ := hb
  rw [same,hg] at hg'
  cases hg'
  let cl := batch D a b rho
  let v := proveHoloFold D a.vk g.key.matrix cl cs
  have h : e = ⟨p,a,b,rho,v.1,v.2⟩ := by
    dsimp only [e,honestMergeAt]
    rw [hg]
    rfl
  have valid : ∀ t ∈ cl, t.2.vk = a.vk → t.2.Holds D g.key.matrix := by
    intro t mem _
    rcases List.mem_cons.mp mem with rfl | m
    · exact va
    · obtain rfl := List.mem_singleton.mp m
      exact vb
  change e.nonzero D = true at nz
  rw [h,Merge.nonzero,decide_eq_true_eq] at nz
  obtain ⟨o,ran,key,_,out⟩ := foldHoloStructureClaims_complete D a.vk g.key.matrix cl
    valid cs len nz
  have spec := foldHoloStructureClaims_spec D a.vk cl v.1 v.2 o ran
  rw [h]
  exact ⟨spec.1,o,ran,spec.2.1,g,by rw [key,hg],out⟩

/-- At these two sumcheck coordinates and combiner, the surviving equality
weight is one. No claim about the sponge outputs is needed. -/
theorem honestMergeAt_zero (reg : Registry 1) (p : NodePath) (a b : Claim E 1)
    (same : b.vk = a.vk) (ha : Holds reg a) (hb : Holds reg b)
    (alpha : a.alpha = fun _ => gf192Zero) (beta : a.beta = fun _ => gf192Zero) :
    let e := honestMergeAt reg p a b gf192Zero [gf192Zero,gf192Zero]
    e.nonzero D = true ∧ e.tr.length = 2 ∧
      ∃ o, e.run D = some o ∧ o.claim = e.output D ∧ Holds reg o.claim := by
  intro e
  have zeros : point D (m := 2) e.tr = fun _ => gf192Zero := by
    funext ⟨i,hi⟩
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  have nz : e.nonzero D = true := by
    have key := (hash256EqB_eq_true_iff _ _).mpr (Eq.refl a.vk)
    change decide (holoBatchEqFast D a.vk (batch D a b gf192RingModel.zero) (point D e.tr) ≠ gf192RingModel.zero) = true
    rw [decide_eq_true_eq,zeros]
    simp only [batch,holoBatchEqFast,same,key,↓reduceIte,gf192RingModel.zero_mul,gf192RingModel.add_zero,gf192RingModel.one_mul,alpha,beta]
    exact gf192_ne_zero_of_w0 (by decide +kernel)
  exact ⟨nz,honestMergeAt_complete reg p a b same ha hb _ _ rfl nz⟩

/-- Test the actual acceptance and nonzero flag of the prover on one draw.
A malformed tape fails independently of the algebraic checks. -/
@[expose] def honestMergeReject (reg : Registry nu) (a b : Claim E nu) : List E → Bool
  | [] => true
  | rho :: cs =>
    let e := honestMergeAt reg [] a b rho cs
    !e.nonzero D || (e.run D).isNone

/-- For two true claims a rejection can only occur at a zero terminal
weight. The root count also pays for the single combiner minus one. -/
theorem honestMerge_rejection_bound (reg : Registry nu) (a b : Claim E nu)
    (same : b.vk = a.vk) (ha : Holds reg a) (hb : Holds reg b)
    (pool : List E) (nd : pool.Nodup) :
    let draws := coinDraws pool (nu + nu + 1)
    (draws.filter (honestMergeReject reg a b)).length * pool.length ≤
      (2 * nu + 1) * draws.length := by
  intro draws
  let k := ((reg.lookup a.vk).map Gear.key).getD default
  refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_)
    (honestMerge_zero_tapes_le D gf192_cancel k.matrix a b same pool nd)
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro tape mem reject
  have len := ((mem_coinDraws pool _ tape).mp mem).1
  cases tape with
  | nil => contradiction
  | cons rho cs =>
    rw [badHonestMergeTape,Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]
    apply Decidable.byContradiction
    intro nz
    have nonzero : (honestMergeAt reg [] a b rho cs).nonzero D = true := decide_eq_true nz
    obtain ⟨_,o,ran,_⟩ := honestMergeAt_complete reg [] a b same ha hb rho cs
      (Nat.succ.inj len) nonzero
    simp only [honestMergeReject,nonzero,ran] at reject
    contradiction

/-- Choose the next true pair after observing every preceding tape. -/
@[expose] def honestMergesReject (reg : Registry nu)
    (next : List (List E) → Claim E nu × Claim E nu) :
    List (List E) → List (List E) → Bool
  | _, [] => false
  | past, t :: ts =>
    let pair := next past
    honestMergeReject reg pair.1 pair.2 t || honestMergesReject reg next (past ++ [t]) ts

theorem honestMerges_rejection_bound (reg : Registry nu)
    (next : List (List E) → Claim E nu × Claim E nu)
    (valid : ∀ past, let pair := next past
      pair.2.vk = pair.1.vk ∧ Holds reg pair.1 ∧ Holds reg pair.2)
    (pool : List E) (nd : pool.Nodup) (n : Nat) (past : List (List E)) :
    let draws := coinDraws (coinDraws pool (nu + nu + 1)) n
    (draws.filter (honestMergesReject reg next past)).length * pool.length ≤
      (2 * nu + 1) * n * draws.length := by
  induction n generalizing past with
  | zero =>
    change (([[]] : List (List (List E))).filter (honestMergesReject reg next past)).length *
      pool.length ≤ _
    rw [List.filter_cons_of_neg (by simp [honestMergesReject]),List.filter_nil,
      List.length_nil,Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    intro draws
    obtain ⟨same,ha,hb⟩ := valid past
    rw [Nat.mul_succ, Nat.add_comm _ (2 * nu + 1)]
    refine chargeFirstDraw _ n _ _ _ _ _
      (honestMerge_rejection_bound reg _ _ same ha hb pool nd) ?_
    intro tape clean
    simp only [honestMergesReject, clean, Bool.false_or]
    exact ih _

end MergeTapes

section ReceiptStream

local notation "E" => GF192Word

/-- The receipt suffix length places each draw in reverse order.
A missing tape cannot supply an even-length merge transcript. -/
@[expose] def mergeDrawTapes (tapes : List (List E)) : MergeDraw := fun _ remaining _ rounds =>
  match tapes.reverse[remaining]? with
  | some (rho :: cs) => (rho, rounds.zip cs)
  | _ => (gf192Zero, [((gf192Zero,gf192Zero),gf192Zero)])

/-- The strategy determines the two inputs and the registered matrix
before the combiner, and each message before the corresponding coin.
This condition concerns the sender's messages only. Agreement of the
verifier's actual challenges with the tapes follows from replay. -/
@[expose] def Sends (reg : Registry nu) (next : List (List E) → MergeStrategy E nu) :
    List (List E) → List (List E) → Receipt E → List (Merge E nu) → Prop
  | _, [], [], [] => True
  | past, (rho :: cs) :: ts, m :: ms, e :: es =>
    let s := next past
    s.left = e.left ∧ s.right = e.right ∧
    (∀ g, reg.lookup e.left.vk = some g → s.matrix = g.key.matrix) ∧
    m.rounds = (play (s.send rho) cs).map Prod.fst ∧
    Sends reg next (past ++ [rho :: cs]) ts ms es
  | _, _, _, _ => False

private theorem Sends.length (reg : Registry nu) (next : List (List E) → MergeStrategy E nu)
    (past tapes : List (List E)) (ms : Receipt E) (es : List (Merge E nu))
    (h : Sends reg next past tapes ms es) : ms.length = tapes.length := by
  induction tapes generalizing past ms es with
  | nil => cases ms <;> cases es <;> first | rfl | contradiction
  | cons t ts ih =>
    cases t with
    | nil => contradiction
    | cons rho cs =>
      cases ms with
      | nil => contradiction
      | cons m ms =>
        cases es with
        | nil => contradiction
        | cons e es =>
          rw [List.length_cons, List.length_cons, ih _ _ _ h.2.2.2.2]

/-- The full receipt fixes the coin index at each event. Passing a key
and crossing a subtree boundary leave that index untouched. -/
private def MergeStream (draw : MergeDraw) :
    Receipt E → List (Merge E nu) → Receipt E → Prop
  | ms, [], tail => ms = tail
  | [], _ :: _, _ => False
  | m :: ms, e :: es, tail =>
    (∃ seed, (e.rho,e.tr) = draw e.path ms.length seed m.rounds) ∧
    MergeStream draw ms es tail

private theorem MergeStream.append {draw : MergeDraw} {ms rest tail : Receipt E}
    {xs ys : List (Merge E nu)} (hx : MergeStream draw ms xs rest)
    (hy : MergeStream draw rest ys tail) : MergeStream draw ms (xs ++ ys) tail := by
  induction xs generalizing ms with
  | nil =>
    rw [MergeStream] at hx
    rw [hx, List.nil_append]
    exact hy
  | cons x xs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms => exact ⟨hx.1, ih hx.2⟩

private theorem jobs_stream (draw : MergeDraw) (p : NodePath) (seed : Digest384)
    (js : List (Job E nu)) (ms : Receipt E) (res : Replay E nu)
    (ok : checkJobsWithCoins draw p seed js ms = some res) :
    MergeStream draw ms res.events res.rest := by
  induction js generalizing seed ms res with
  | nil =>
    rw [checkJobsWithCoins] at ok
    cases ok
    cases ms <;> rfl
  | cons j js ih =>
    obtain ⟨a, _ | b⟩ := j
    · rw [checkJobsWithCoins] at ok
      obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ih _ _ s ran
    · cases ms with
      | nil => contradiction
      | cons m ms =>
        rw [checkJobsWithCoins] at ok
        split at ok
        · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨s,ran,rfl⟩ := Option.map_eq_some_iff.mp next
          exact ⟨⟨CircuitFS.step seed 0x5452454552484f31
            (holoClaimWords a ++ holoClaimWords b),rfl⟩, ih _ _ _ ran⟩
        · contradiction

private theorem tree_stream (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (draw : MergeDraw) (p : NodePath) (t : Tree nu) (ms : Receipt E) (z : Checked E nu)
    (run : replayTreeWithCoins reg verify draw p t ms = some z) :
    MergeStream draw ms z.events z.rest := by
  induction t generalizing p ms z with
  | leaf l =>
    rw [replayTreeWithCoins, Shared.replayTreeWithCoins, Shared.checkLeafWithCoins] at run
    split at run
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp run
      cases ms <;> rfl
    · contradiction
  | join l r il ir =>
    rw [replayTreeWithCoins, Shared.replayTreeWithCoins] at run
    obtain ⟨x,hx,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y,hy,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨o,join,rfl⟩ := Option.map_eq_some_iff.mp run
    rw [checkJoinWithCoins] at join
    split at join
    · contradiction
    obtain ⟨_,_,join⟩ := Option.bind_eq_some_iff.mp join
    obtain ⟨s,hj,rfl⟩ := Option.map_eq_some_iff.mp join
    exact ((il _ _ _ hx).append (ir _ _ _ hy)).append (jobs_stream _ _ _ _ _ _ hj)

private theorem draw_current (past ts : List (List E)) (rho : E) (cs : List E)
    (p : NodePath) (seed : Digest384) (rounds : List (E × E)) :
    mergeDrawTapes (past ++ (rho :: cs) :: ts) p ts.length seed rounds = (rho, rounds.zip cs) := by
  rw [mergeDrawTapes, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.getElem?_append_right (by simp only [List.length_reverse, Nat.le_refl]), List.length_reverse, Nat.sub_self]
  rfl

private theorem MergeStream.follows (reg : Registry nu) (next : List (List E) → MergeStrategy E nu)
    (past tapes : List (List E)) (ms : Receipt E) (es : List (Merge E nu)) (tail : Receipt E)
    (stream : MergeStream (mergeDrawTapes (past ++ tapes)) ms es tail)
    (causal : Sends reg next past tapes ms es) : Follows reg next past tapes es := by
  induction es generalizing ms past tapes with
  | nil =>
    cases tapes with
    | nil => trivial
    | cons t => cases t <;> cases ms <;> contradiction
  | cons e es ih =>
    cases tapes with
    | nil => cases ms <;> contradiction
    | cons tape ts =>
      cases tape with
      | nil => contradiction
      | cons rho cs =>
        cases ms with
        | nil => contradiction
        | cons m ms =>
          rw [Sends] at causal
          obtain ⟨a,b,mat,msg,causal⟩ := causal
          rw [MergeStream] at stream
          obtain ⟨⟨seed,head⟩,rest⟩ := stream
          rw [causal.length, draw_current] at head
          obtain ⟨comb,tr⟩ := Prod.mk.inj head
          refine ⟨a,b,mat,comb,tr.trans ?_,ih _ _ _ ?_ causal⟩
          · have snd : (play ((next past).send rho) cs).map Prod.snd = cs :=
              playFrom_coins _ [] cs
            exact (List.zip_of_prod msg.symm snd).symm
          · rw [List.append_assoc,List.singleton_append]
            exact rest

/-- On every successful replay, causal messages imply causal events,
using exactly the challenges from the verifier's merge tapes. -/
theorem follows_of_replay (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (p : NodePath) (t : Tree nu) (ms : Receipt E) (z : Checked E nu)
    (next : List (List E) → MergeStrategy E nu) (tapes : List (List E))
    (run : replayTreeWithCoins reg verify (mergeDrawTapes tapes) p t ms = some z)
    (sends : Sends reg next [] tapes ms z.events) :
    Follows reg next [] tapes z.events :=
  MergeStream.follows reg next [] tapes ms z.events z.rest
    (tree_stream reg verify _ p t ms z run) sends

local notation "D" => gf192RingModel

/-- One registered key, two repeated valid claims and a real two-round
sumcheck. The zero combiner leaves the left claim's weight intact, while
the characteristic-two minus-one combiner makes this pair fail. -/
theorem honestMergeAt_witness :
    let k : RouterKey 1 := .regular ⟨0,0,2,1,1,false⟩
    let g : Gear pocketSpec 1 := ⟨k,pocketGear k,k.vk,rfl,by decide⟩
    let reg : Registry 1 := ⟨pocketSpec,[g]⟩
    let z : Fin 1 → E := fun _ => gf192Zero
    let a : Claim E 1 := ⟨k.vk,z,z,mle2 D k.matrix z z⟩
    let send := fun rho => honest D (flattenHoloMatrix k.matrix)
      (holoBatchEqWeight D a.vk (batch D a a rho))
    let next := fun _ : List (List E) => (⟨a,a,k.matrix,send⟩ : MergeStrategy E 1)
    let cs := [gf192Zero,gf192Zero]
    let e := honestMergeAt reg [] a a gf192Zero cs
    Holds reg a ∧ Sends reg next [] [gf192Zero :: cs] [e.message] [e] ∧
      Follows reg next [] [gf192Zero :: cs] [e] ∧
      e.nonzero D = true ∧ e.tr.length = 2 ∧
      (∃ o, e.run D = some o ∧ o.claim = e.output D ∧ Holds reg o.claim) ∧
      (honestMergeAt reg [] a a gf192One cs).run D = none := by
  intro k g reg z a send next cs e
  have hit : reg.lookup a.vk = some g := by
    change [g].find? (fun x => hash256EqB x.digest k.vk) = some g
    rw [List.find?_cons,(hash256EqB_eq_true_iff g.digest k.vk).mpr rfl]
  have ha : Holds reg a := ⟨g,hit,rfl⟩
  obtain ⟨nz,len,out⟩ := honestMergeAt_zero reg [] a a rfl ha ha rfl rfl
  have mat : ∀ g', reg.lookup a.vk = some g' → k.matrix = g'.key.matrix := by
    intro g' h
    rw [hit] at h
    cases h
    rfl
  have played : e.tr = play (send gf192Zero) cs := by
    dsimp only [e,honestMergeAt]
    rw [hit]
    rfl
  refine ⟨ha,⟨rfl,rfl,mat,congrArg (List.map Prod.fst) played,trivial⟩,
    ⟨rfl,rfl,mat,rfl,played,trivial⟩,nz,len,out,?_⟩
  · exact foldHoloStructureClaims_gf192_duplicate_annihilation_refused a.vk a a rfl rfl rfl rfl
      (honestMergeAt reg [] a a gf192One cs).tr (honestMergeAt reg [] a a gf192One cs).gamma

end ReceiptStream

section PairReplay

local notation "D" => gf192RingModel
local notation "E" => GF192Word

private theorem checkPair_complete (reg : Registry nu) (a b : Claim E nu)
    (same : b.vk = a.vk) (ha : Holds reg a) (hb : Holds reg b)
    (rho : E) (cs : List E) (len : cs.length = nu + nu)
    (nz : (honestMergeAt reg [] a b rho cs).nonzero D = true) (seed : Digest384) :
    let e := honestMergeAt reg [] a b rho cs
    checkJobsWithCoins (mergeDrawTapes [rho :: cs]) [] seed [(a,some b)] [e.message] =
      some ⟨[e.output D],[e],[]⟩ ∧ Holds reg (e.output D) := by
  intro e
  obtain ⟨n,o,ran,out,holds⟩ := honestMergeAt_complete reg [] a b same ha hb rho cs len nz
  refine ⟨?_, out ▸ holds⟩
  have key := (hash256EqB_eq_true_iff _ _).mpr same
  have size : e.message.rounds.length = nu + nu := (List.length_map _).trans n
  have snd : e.tr.map Prod.snd = cs := playFrom_coins _ [] cs
  have unfolded : e.message.rounds.zip cs = e.tr := (List.zip_of_prod rfl snd).symm
  have pair : (⟨[],a,b,rho,e.message.rounds.zip cs,e.message.gamma⟩ : Merge E nu) = e := by
    rw [unfolded]
    rfl
  rw [checkJobsWithCoins,ite_eq_left (And.intro key size)]
  change ((⟨[],a,b,rho,e.message.rounds.zip cs,e.message.gamma⟩ : Merge E nu).run D).bind
    (fun o => some (⟨[o.claim],[⟨[],a,b,rho,e.message.rounds.zip cs,e.message.gamma⟩],[]⟩ : Replay E nu)) = _
  change e.run D = some o at ran
  rw [pair,ran,Option.bind_some,out]

/-- Two verified leaves with matching keys and a compatible RAM boundary
produce one pending true claim, with no receipt suffix. The replay draws
its own tape and reads only the honest prover's messages. -/
theorem replayPair_complete (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (l r : Leaf nu) (a b : Claim E nu) (ram : List RamSlotVal)
    (hl : verify l = some a) (hr : verify r = some b) (same : b.vk = a.vk)
    (ha : Holds reg a) (hb : Holds reg b)
    (boundary : (Tree.join (.leaf l) (.leaf r)).boundary = some ram)
    (rho : E) (cs : List E) (len : cs.length = nu + nu)
    (nz : (honestMergeAt reg [] a b rho cs).nonzero D = true) :
    let e := honestMergeAt reg [] a b rho cs
    ∃ z, replayTreeWithCoins reg verify (mergeDrawTapes [rho :: cs]) []
        (.join (.leaf l) (.leaf r)) [e.message] = some z ∧
      z.rest = [] ∧ z.events = [e] ∧ z.front.pending = [e.output D] ∧ Holds reg (e.output D) := by
  intro e
  simp only [ProofTree.boundary] at boundary
  split at boundary
  · rename_i sl
    split at boundary
    · rename_i sr
      have merged : mergeSparseRamSlots l.ram r.ram = some ram := boundary
      let x := frontier reg.spec.semVk l.ram l.charge l.inputs [a]
      let y := frontier reg.spec.semVk r.ram r.charge r.inputs [b]
      have sem := (hash256EqB_eq_true_iff _ _).mpr (Eq.refl reg.spec.semVk)
      have key := (hash256EqB_eq_true_iff _ _).mpr same
      obtain ⟨ran,output⟩ := checkPair_complete reg a b same ha hb rho cs len nz
        (joinSeedFS384 nu 0 0 x y)
      have checked : ∃ z, checkJoinWithCoins (mergeDrawTapes [rho :: cs]) [] 0 0 x y
          [e.message] = some z ∧ z.rest = [] ∧ z.events = [e] ∧ z.front.pending = [e.output D] := by
        have aligned : align x.pending y.pending = [(a,some b)] := by
          change align [a] [b] = _
          rw [align,takeVk,ite_eq_left key]
          rfl
        have good : (!hash256EqB x.semVk y.semVk) ≠ true := by
          change (!hash256EqB reg.spec.semVk reg.spec.semVk) ≠ true
          rw [sem]; decide
        change mergeSparseRamSlots x.acc.ramBoundary y.acc.ramBoundary = some ram at merged
        rw [checkJoinWithCoins,ite_eq_right good,merged,Option.bind_some]
        dsimp only
        rw [aligned,ran]
        exact ⟨_,rfl,rfl,rfl,rfl⟩
      obtain ⟨z,joined,empty,events,pending⟩ := checked
      simp only [replayTreeWithCoins,Shared.replayTreeWithCoins,Shared.checkLeafWithCoins,sl,sr,hl,hr,↓reduceIte,
        Option.map_some,Option.bind_some,ProofTree.arity]
      erw [joined]
      exact ⟨_,rfl,empty,events,pending,output⟩
    · contradiction
  · contradiction

/-- Outside the charged event the registered pair passes the full
postorder verifier, so the output can feed either tier of the root. -/
theorem replayPair_clean (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (l r : Leaf nu) (a b : Claim E nu) (ram : List RamSlotVal)
    (hl : verify l = some a) (hr : verify r = some b) (same : b.vk = a.vk)
    (ha : Holds reg a) (hb : Holds reg b)
    (boundary : (Tree.join (.leaf l) (.leaf r)).boundary = some ram)
    (rho : E) (cs : List E) (len : cs.length = nu + nu)
    (clean : badHonestMergeTape D a.vk (((reg.lookup a.vk).map Gear.key).getD default).matrix
      a b (rho :: cs) = false) :
    let e := honestMergeAt reg [] a b rho cs
    ∃ z, replayTreeWithCoins reg verify (mergeDrawTapes [rho :: cs]) []
        (.join (.leaf l) (.leaf r)) [e.message] = some z ∧
      z.rest = [] ∧ z.events = [e] ∧ z.front.pending = [e.output D] ∧ Holds reg (e.output D) := by
  simp only [badHonestMergeTape,Bool.or_eq_false_iff,decide_eq_false_iff_not] at clean
  exact replayPair_complete reg verify l r a b ram hl hr same ha hb boundary rho cs len
    (decide_eq_true clean.2)

/-- Replay the honest two-leaf prover, counting all draws on which the
tree checker returns no result. -/
@[expose] def replayPairReject (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (l r : Leaf nu) (a b : Claim E nu) : List E → Bool
  | [] => true
  | rho :: cs =>
    let e := honestMergeAt reg [] a b rho cs
    (replayTreeWithCoins reg verify (mergeDrawTapes [rho :: cs]) []
      (.join (.leaf l) (.leaf r)) [e.message]).isNone

theorem replayPair_rejection_bound (reg : Registry nu) (verify : Leaf nu → Option (Claim E nu))
    (l r : Leaf nu) (a b : Claim E nu) (ram : List RamSlotVal)
    (hl : verify l = some a) (hr : verify r = some b) (same : b.vk = a.vk)
    (ha : Holds reg a) (hb : Holds reg b)
    (boundary : (Tree.join (.leaf l) (.leaf r)).boundary = some ram)
    (pool : List E) (nd : pool.Nodup) :
    let draws := coinDraws pool (nu + nu + 1)
    (draws.filter (replayPairReject reg verify l r a b)).length * pool.length ≤
      (2 * nu + 1) * draws.length := by
  intro draws
  refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_)
    (honestMerge_rejection_bound reg a b same ha hb pool nd)
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro tape mem reject
  have len := ((mem_coinDraws pool _ tape).mp mem).1
  cases tape with
  | nil => contradiction
  | cons rho cs =>
    cases nz : (honestMergeAt reg [] a b rho cs).nonzero D with
    | false => simp only [honestMergeReject,nz,Bool.not_false,Bool.true_or]
    | true =>
      obtain ⟨z,ok,_⟩ := replayPair_complete reg verify l r a b ram hl hr same ha hb boundary
        rho cs (Nat.succ.inj len) nz
      simp only [replayPairReject,ok] at reject
      contradiction

end PairReplay

/-! ## The public-coin experiment on the full verifier -/

section TreePool

local notation "E" => GF192Word
local notation "D" => gf192RingModel

abbrev LeafBlock := List E × LeafTape
abbrev MergeBlock := List (List E)
abbrev RootBlock := List E × List E
abbrev TreeTape := LeafBlock × MergeBlock × RootBlock

@[expose] def Tree.leafRounds : Tree nu → Nat
  | .leaf l => tapeLength nu l.layout.ambientVars
  | .join a b => a.leafRounds + b.leafRounds

theorem Tree.leaf_le (t : Tree nu) (l : Leaf nu) (mem : l ∈ t.leaves) :
    l.charge ≤ t.leafCharge ∧ tapeLength nu l.layout.ambientVars ≤ t.leafRounds := by
  induction t with
  | leaf a =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | join a b ia ib =>
    simp only [leafCharge,ProofTree.leafCharge,leafRounds] at ia ib ⊢
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨p,q⟩ := ia h
      omega
    · obtain ⟨p,q⟩ := ib h
      omega

/-- Condition on all leaf coins except those of the designated false
leaf. The other messages may even depend on its complete transcript. -/
@[expose] def leafDraws (pool : List E) (t : Tree nu) (l : Leaf nu) :=
  drawPairs (coinDraws pool (t.leafRounds - tapeLength nu l.layout.ambientVars))
    (draws pool nu l.layout.ambientVars)

@[expose] def mergeDraws (pool : List E) (n merges : Nat) :=
  coinDraws (coinDraws pool (n + n + 1)) merges

@[expose] def rootDraws (pool : List E) (n sparse : Nat) :=
  drawPairs (coinDraws pool sparse) (coinDraws pool (n + n))

@[expose] def treeDraws (pool : List E) (t : Tree nu) (l : Leaf nu) (merges sparse : Nat) :=
  drawPairs (leafDraws pool t l)
    (drawPairs (mergeDraws pool nu merges) (rootDraws pool nu sparse))

/-- The empty sparse batch has a padded, unused round tape. -/
@[expose] def treeRounds (t : Tree nu) (merges sparse : Nat) :=
  t.leafRounds + ((nu + nu + 1) * merges + (sparse + (nu + nu)))

theorem treeDraws_length (pool : List E) (t : Tree nu) (l : Leaf nu) (mem : l ∈ t.leaves)
    (merges sparse : Nat) :
    (treeDraws pool t l merges sparse).length = pool.length ^ treeRounds t merges sparse := by
  simp only [treeDraws,treeRounds,leafDraws,mergeDraws,rootDraws,length_drawPairs,
    length_draws,coinDraws_card,← Nat.pow_mul,← Nat.pow_add,
    Nat.sub_add_cancel (t.leaf_le l mem).2]

structure TreeSender (nu : Nat) where
  leaf : LeafBlock → Leaf nu → LeafTrace nu
  next : LeafBlock → MergeBlock → MergeStrategy E nu
  receipt : LeafBlock → MergeBlock → Receipt E
  root : LeafBlock → MergeBlock → List E → Transcript E → E × E

@[expose] def TreeSender.schedule (s : TreeSender nu) (x : LeafBlock) (ms : MergeBlock)
    (rs : RootBlock) : Schedule nu where
  leaf := s.leaf x
  merge := mergeDrawTapes ms
  root _ xs _ := (rs.1,if xs.isEmpty then [] else play (s.root x ms rs.1) rs.2)

@[expose] def trial (reg : Registry nu) (t : Tree nu) (s : TreeSender nu)
    (d : TreeTape) : Bool :=
  (decideRootWithCoins reg t ⟨s.receipt d.1 d.2.1,[]⟩
    (s.schedule d.1 d.2.1 d.2.2)).isSome

/-- Commitments are fixed in the tree. A strategy sends each round
before its draw. Only successful merge replays need a matching receipt. -/
structure CausalSender (reg : Registry nu) (t : Tree nu) (l : Leaf nu)
    (s : TreeSender nu) (pool : List E) (merges : Nat) : Prop where
  leaf : ∃ strategy : List E → LeafStrategy nu, ∀ x ∈ leafDraws pool t l,
    s.leaf x l = playLeaf (strategy x.1) x.2
  merge : ∀ x ∈ leafDraws pool t l, ∀ ms ∈ mergeDraws pool nu merges, ∀ z,
    replayTreeWithCoins reg (fun a => Leaf.verifyWith a reg (s.leaf x a))
      (mergeDrawTapes ms) [] t (s.receipt x ms) = some z → z.rest = [] →
      Sends reg (s.next x) [] ms (s.receipt x ms) z.events

/-- Diagnostic on the actual accepted openings against the committed
table. The verifier never needs the table to perform its checks. -/
@[expose] def Leaf.authenticated (l : Leaf nu) (tables : Tables E) (r : LeafTrace nu) : Bool :=
  decide (PortsBound l.layout l.s.start l.ports tables) &&
    match (l.s.inner r).run (mix r.hats r.eta) r.inner with
    | none => false
    | some o => decide (mle D (packMosaicTable D l.layout tables) o.pointG = o.valueG)

private def settled (reg : Registry nu) (l : Leaf nu) (tables : Tables E) (r : LeafTrace nu) :=
  l.authenticated tables r && ((l.verifyWith reg r).map (discharge reg)).getD false

private theorem settled_bad (reg : Registry nu) (l : Leaf nu) (tables : Tables E)
    (g : Gear reg.spec nu) (hit : reg.lookup l.s.implVk = some g)
    (wrong : ¬ LocalSpartanSat l.s g.key.matrix l.ports tables)
    (r : LeafTrace nu) (ok : settled reg l tables r = true) :
    (¬ rows (derived D l.s.segA tables g.key.matrix) (derived D l.s.segB tables g.key.matrix)
      (derived D l.s.segC tables g.key.matrix)) ∧ leafBad l.s tables g.key.matrix r := by
  obtain ⟨auth,h⟩ := Bool.and_eq_true_iff.mp ok
  cases hc : l.verifyWith reg r with
  | none => rw [hc] at h; contradiction
  | some c =>
    rw [hc] at h
    obtain ⟨g',a,hit',_,_,accept,_,holds⟩ := Leaf.replay (l := l) (reg := reg) (r := r)
      ⟨c,hc,(discharge_iff reg c).mp h⟩
    rw [hit] at hit'
    cases hit'
    obtain ⟨key,check,len,_,out,ran,rfl,_⟩ := verifyLeafMosaic384_replay _ _ _ _ _ accept
    rw [Leaf.authenticated,ran,Bool.and_eq_true] at auth
    have no := fun good => wrong ⟨good,of_decide_eq_true auth.1⟩
    exact ⟨no,(l.s.back r tables g.key.matrix out check len ran key holds
      (of_decide_eq_true auth.2)).resolve_left no⟩

private theorem settled_bound (reg : Registry nu) (t : Tree nu) (l : Leaf nu)
    (mem : l ∈ t.leaves) (tables : Tables E) (g : Gear reg.spec nu)
    (hit : reg.lookup l.s.implVk = some g)
    (wrong : ¬ LocalSpartanSat l.s g.key.matrix l.ports tables)
    (s : TreeSender nu) (pool : List E) (nd : pool.Nodup) (merges : Nat)
    (causal : CausalSender reg t l s pool merges) :
    let d := leafDraws pool t l
    (d.filter fun x => settled reg l tables (s.leaf x l)).length * pool.length ≤
      t.leafCharge * d.length := by
  intro d
  obtain ⟨strategy,plays⟩ := causal.leaf
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right d.length (t.leaf_le l mem).1)
  rw [← Nat.zero_add l.charge]
  refine drawPairs_bound _ _ (fun _ => false) _ _ _ _ ?_ ?_
  · rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true),List.length_nil,Nat.zero_mul]
    exact Nat.zero_le _
  intro other member _
  by_cases bad : ¬ rows (derived D l.s.segA tables g.key.matrix)
      (derived D l.s.segB tables g.key.matrix) (derived D l.s.segC tables g.key.matrix)
  · refine leafBad_bound l.s tables g.key.matrix bad (strategy other) pool nd _ ?_
    intro tape ht ok
    have h := (settled_bad reg l tables g hit wrong _ ok).2
    rw [plays (other,tape) (mem_drawPairs.mpr ⟨member,ht⟩)] at h
    exact h
  · rw [List.filter_eq_nil_iff.mpr ?_, List.length_nil, Nat.zero_mul]
    · exact Nat.zero_le _
    intro tape _ ok
    exact bad (settled_bad reg l tables g hit wrong _ ok).1

private theorem trial_iff (reg : Registry nu) (t : Tree nu) (s : TreeSender nu)
    (x : LeafBlock) (ms : MergeBlock) (rs : RootBlock) :
    trial reg t s (x,ms,rs) = true ↔
      ∃ z xs, replayTreeWithCoins reg (fun a => Leaf.verifyWith a reg (s.leaf x a))
          (mergeDrawTapes ms) [] t (s.receipt x ms) = some z ∧
        prepare reg z.front.pending = some xs ∧ z.rest = [] ∧
        MultiVk.verifyTape xs rs.1 (if xs.isEmpty then [] else play (s.root x ms rs.1) rs.2) =
          true := by
  simp only [trial,decideRootWithCoins,Shared.decideWith,replayTreeWithCoins,TreeSender.schedule,Option.isSome_iff_exists]
  constructor
  · rintro ⟨z',ok⟩
    obtain ⟨z,run,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,prep,ok⟩ := Option.bind_eq_some_iff.mp ok
    generalize eq : (if xs.isEmpty then [] else play (s.root x ms rs.1) rs.2) = tr at ok
    split at ok
    · rename_i h
      rw [Bool.and_eq_true,List.isEmpty_iff] at h
      exact ⟨z,xs,run,prep,eq.symm ▸ h⟩
    · contradiction
  · rintro ⟨z,xs,run,prep,rest,h⟩
    rw [run,Option.bind_some,prep,Option.bind_some,rest,h]
    exact ⟨_,rfl⟩

private theorem trial_root_bound (reg : Registry nu) (t : Tree nu) (l : Leaf nu)
    (mem : l ∈ t.leaves) (tables : Tables E) (s : TreeSender nu) (pool : List E)
    (nd : pool.Nodup) (merges sparse : Nat) (causal : CausalSender reg t l s pool merges)
    (x : LeafBlock) (hx : x ∈ leafDraws pool t l)
    (clean : settled reg l tables (s.leaf x l) = false)
    (ms : MergeBlock) (hm : ms ∈ mergeDraws pool nu merges)
    (good : anyBadMerge D gf192_cancel (s.next x) [] ms = false)
    (test : RootBlock → Bool)
    (covers : ∀ rs ∈ rootDraws pool nu sparse, test rs = true →
      trial reg t s (x,ms,rs) = true ∧ l.authenticated tables (s.leaf x l) = true) :
    let d := rootDraws pool nu sparse
    (d.filter test).length * pool.length ≤ (4 * nu + sparse) * d.length := by
  intro d
  by_cases any : ∃ rs ∈ d, test rs = true
  · obtain ⟨rs,hr,ok⟩ := any
    obtain ⟨accepted,auth⟩ := covers rs hr ok
    obtain ⟨z,xs,run,prep,rest,verified⟩ := (trial_iff _ _ _ _ _ _).mp accepted
    have follows := follows_of_replay _ _ _ _ _ _ _ _ run (causal.merge x hx ms hm z run rest)
    have wrong : ¬ ∀ e ∈ xs, e.claim.Holds D e.matrix := by
      intro valid
      have inv := (replayTreeWithCoins_sound _ _ _ _ _ _ _ run).1
      obtain ⟨c,hc,holds⟩ := inv.back ((prepare_iff reg _).mp ⟨xs,prep,valid⟩)
        (fun e he bad => Bool.false_ne_true (good.symm.trans
          (Follows.bad _ _ _ _ _ follows ⟨e,he,bad⟩))) l mem
      simp only [settled,auth,hc,Option.map_some,Option.getD_some,
        (discharge_iff reg c).mpr holds] at clean
      contradiction
    have nonempty : xs ≠ [] := by
      rintro rfl
      exact wrong (fun _ m => nomatch m)
    have len : sparse = xs.length := by
      have size := ((mem_coinDraws pool sparse rs.1).mp (mem_drawPairs.mp hr).1).1
      rw [MultiVk.verifyTape] at verified
      split at verified
      · exact size.symm.trans (by assumption)
      · contradiction
    subst sparse
    rw [Nat.add_comm]
    refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_)
      (MultiVk.verifyTape_bound xs wrong (s.root x ms) pool nd)
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro r m yes
    obtain ⟨z',xs',run',prep',_,h⟩ := (trial_iff _ _ _ _ _ _).mp (covers r m yes).1
    rw [run] at run'
    cases run'
    rw [prep] at prep'
    cases prep'
    rw [List.isEmpty_eq_false_iff.mpr nonempty,ite_eq_right Bool.false_ne_true] at h
    exact h
  · rw [List.filter_eq_nil_iff.mpr (fun r m h => any ⟨r,m,h⟩), List.length_nil,Nat.zero_mul]
    exact Nat.zero_le _

/-- Count any subset of the accepting tapes on which the designated
leaf's openings agree with its table. This form makes no computational
assumption on commitments or opening proofs. -/
theorem tree_authenticated_bound (reg : Registry nu) (t : Tree nu) (l : Leaf nu)
    (mem : l ∈ t.leaves) (tables : Tables E) (g : Gear reg.spec nu)
    (hit : reg.lookup l.s.implVk = some g)
    (wrong : ¬ LocalSpartanSat l.s g.key.matrix l.ports tables)
    (s : TreeSender nu) (pool : List E) (nd : pool.Nodup) (merges sparse : Nat)
    (causal : CausalSender reg t l s pool merges) (test : TreeTape → Bool)
    (covers : ∀ d ∈ treeDraws pool t l merges sparse, test d = true →
      trial reg t s d = true ∧ l.authenticated tables (s.leaf d.1 l) = true) :
    let ds := treeDraws pool t l merges sparse
    (ds.filter test).length * pool.length ≤ totalRbrNum t merges sparse * ds.length := by
  intro ds
  rw [totalRbrNum,Shared.totalRbrNum,Nat.add_assoc]
  refine drawPairs_bound _ _ _ _ _ _ _
    (settled_bound reg t l mem tables g hit wrong s pool nd merges causal) ?_
  intro x hx clean
  refine drawPairs_bound _ _ _ _ _ _ _
    (independent_merge_bound D gf192_cancel (s.next x) pool nd merges) ?_
  intro ms hm good
  exact trial_root_bound reg t l mem tables s pool nd merges sparse causal x hx clean ms hm
    good _ (fun rs hr => covers (x,ms,rs)
      (mem_drawPairs.mpr ⟨hx,mem_drawPairs.mpr ⟨hm,hr⟩⟩))

/-- Interactive soundness for the actual receiver, conditional only on
authentication of the chosen leaf's openings on accepting tapes. A false
public projection alone precludes any such acceptance. Multiplication
avoids division by the size of an empty challenge pool. -/
theorem tree_finite_pool_bound (reg : Registry nu) (t : Tree nu) (l : Leaf nu)
    (mem : l ∈ t.leaves) (tables : Tables E) (g : Gear reg.spec nu)
    (hit : reg.lookup l.s.implVk = some g)
    (wrong : ¬ LocalSpartanSat l.s g.key.matrix l.ports tables)
    (s : TreeSender nu) (pool : List E) (nd : pool.Nodup) (merges sparse : Nat)
    (causal : CausalSender reg t l s pool merges)
    (auth : ∀ d ∈ treeDraws pool t l merges sparse, trial reg t s d = true →
      l.authenticated tables (s.leaf d.1 l) = true) :
    ((treeDraws pool t l merges sparse).filter (trial reg t s)).length * pool.length ≤
      totalRbrNum t merges sparse * pool.length ^ treeRounds t merges sparse := by
  rw [← treeDraws_length pool t l mem]
  exact tree_authenticated_bound reg t l mem tables g hit wrong s pool nd merges sparse
    causal _ (fun d m h => ⟨h,auth d m h⟩)

/-- The opening condition in the count follows from the concrete verifier
except for an opening event at the designated leaf. This implication
requires no validity assumption on its deferred structure claim. -/
theorem trial_opening (reg : Registry nu) (t : Tree nu) (l : Leaf nu) (mem : l ∈ t.leaves)
    (tables : Tables E) (salt : Nat → Digest384)
    (committed : l.root = commitMosaic384 (packMosaicTable D l.layout tables) salt)
    (s : TreeSender nu) (d : TreeTape) (accepted : trial reg t s d = true)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    let r := s.leaf d.1 l
    let G := packMosaicTable D l.layout tables
    l.authenticated tables r = true ∨
      PortEvent l.layout l.s.start l.ports tables salt decode decodeSalt r.ports ∨
        ∃ out, (l.s.inner r).run (mix r.hats r.eta) r.inner = some out ∧
          (MosaicOpeningEvent false r.opening G salt out.pointG out.valueG decode decodeSalt ∨
            MosaicOpeningEvent true r.opening G salt out.pointG out.valueG decode decodeSalt) := by
  intro r G
  obtain ⟨z,xs,run,other⟩ := (trial_iff reg t s d.1 d.2.1 d.2.2).mp accepted
  have ok : ∃ c, l.verifyWith reg r = some c := by
    let verify := fun a => Leaf.verifyWith a reg (s.leaf d.1 a)
    generalize s.receipt d.1 d.2.1 = ms at run
    clear accepted
    change replayTreeWithCoins reg verify _ [] t ms = some z at run
    generalize ([] : NodePath) = p at run
    clear other
    induction t generalizing p ms z with
    | leaf a =>
      obtain rfl := List.mem_singleton.mp mem
      rw [replayTreeWithCoins,Shared.replayTreeWithCoins,Shared.checkLeafWithCoins] at run
      split at run
      · obtain ⟨c,hc,_⟩ := Option.map_eq_some_iff.mp run
        exact ⟨c,hc⟩
      · contradiction
    | join a b ia ib =>
      rw [replayTreeWithCoins, Shared.replayTreeWithCoins] at run
      obtain ⟨x,hx,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp run
      rcases List.mem_append.mp mem with left | right
      · exact ia left _ _ _ hx
      · exact ib right _ _ _ hy
  obtain ⟨c,hc⟩ := ok
  obtain ⟨g,_,hv⟩ := Option.bind_eq_some_iff.mp hc
  split at hv
  · rw [committed] at hv
    obtain ⟨_,_,_,ports,out,ran,_,opened⟩ := verifyLeafMosaic384_replay _ _ _ _ _ hv
    rcases verifyPorts_sound _ _ _ _ _ decode decodeSalt _ ports with hp | err
    · rcases verifyMosaicOpening384_sound _ _ _ _ _ decode decodeSalt opened with eq | err
      · left
        rw [Leaf.authenticated,ran,Bool.and_eq_true]
        exact ⟨decide_eq_true hp,decide_eq_true eq.symm⟩
      · exact .inr (.inr ⟨out,ran,err⟩)
    · exact .inr (.inl err)
  · contradiction

end TreePool

namespace Regression

open Aurora.Proof.VirtualSpartanMosaic Aurora.Proof.VirtualSpartanMosaic.Spartan
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.MBP Aurora.Proof.JaggedRound
open Aurora.Proof.MosaicHolography Aurora.Proof.PresSquares

local notation "W" => GF192Word
local notation "F" => gf192RingModel

private theorem zero_point {n : Nat} (tr : Transcript W)
    (coins : tr.map Prod.snd = List.replicate n gf192Zero) :
    point F (m := n) tr = fun _ => gf192Zero := by
  funext i
  have h := congrArg (fun xs => xs[i.val]?) coins
  simp only [List.getElem?_map, List.getElem?_replicate_of_lt i.isLt] at h
  simp only [point, List.getElem?_toArray]
  cases e : tr[i.val]? with
  | none => rfl
  | some mc =>
    rw [e] at h
    exact Option.some.inj h

private theorem play_zero_point {n : Nat} (send : Transcript W → W × W) :
    point F (m := n) (play send (List.replicate n gf192Zero)) = fun _ => gf192Zero := by
  apply zero_point
  rw [play, playFrom_coins]
  rfl

private theorem structure_zero {L : MosaicSubcubeLayout} (a : VirtualDerivedSegment W L 1)
    (dim : L.ambientVars = 3) (alpha : Fin 1 → W) (v : W) (tr : Transcript W)
    (out : VirtualOutput W L 1)
    (ran : (reduceVirtualToMosaicAndHolo F a alpha).run v tr = some out)
    (coins : tr.map Prod.snd = List.replicate 8 gf192Zero) :
    out.holo.alpha = (fun _ => gf192Zero) ∧ out.holo.beta = (fun _ => gf192Zero) := by
  dsimp only [reduceVirtualToMosaicAndHolo, Recv.comp] at ran
  split at ran
  · contradiction
  split at ran
  · contradiction
  obtain ⟨_,_,gamma,result,checked,claimed⟩ := fold_spec F a alpha _ _ _ ran
  have form := (foldHoloStructureClaims_spec F _ _ _ gamma result checked).2.1
  have hz : point F (m := 1+1) (((tr.drop (1+1)).drop L.ambientVars).take (1+1)) =
      fun _ => gf192Zero := by
    apply zero_point
    rw [List.map_take, List.map_drop, List.map_drop, coins, dim]
    rfl
  rw [← claimed,form]
  change HoloStructureClaim.alpha _ = _ ∧ HoloStructureClaim.beta _ = _
  simp only [show (splitReceiver F 1).N = 1+1 from rfl,
    show (batchReceiver F a).N = L.ambientVars from rfl, hz]
  exact ⟨rfl, rfl⟩

/-- Eight genuine receiver messages, including the two value messages.
The structure point is fixed by the two zero draws of the final fold. -/
theorem inner_zero_complete (vk : Hash256) (M : Matrix W 1) (tables : Tables W) :
    let L : MosaicSubcubeLayout := ⟨3, #[⟨1,#[false,false]⟩,⟨1,#[true,false]⟩,⟨1,#[false,true]⟩]⟩
    let a : VirtualDerivedSegment W L 1 := ⟨vk, by decide, [⟨⟨0,by decide⟩,rfl,gf192One⟩]⟩
    let alpha := fun _ : Fin 1 => gf192Zero
    let v := mle F (derived F a tables M) alpha
    ∃ tr out, tr.length = (reduceVirtualToMosaicAndHolo F a alpha).N ∧
      (reduceVirtualToMosaicAndHolo F a alpha).run v tr = some out ∧
      mle F (packMosaicTable F L tables) out.pointG = out.valueG ∧
      out.holo.vk = a.vk ∧ out.holo.Holds F M ∧ out.holo.alpha = (fun _ => gf192Zero) ∧
      out.holo.beta = (fun _ => gf192Zero) ∧ tr.map Prod.snd = List.replicate 8 gf192Zero := by
  intro L a alpha v
  let src : Source W L 1 := ⟨⟨0,by decide⟩,rfl,gf192One⟩
  let cs := fun n => List.replicate n gf192Zero
  let tr := proveVirtualReduction F a alpha tables M (cs 1) gf192Zero (cs 3) (cs 2) gf192Zero
  have coins : tr.map Prod.snd = List.replicate 8 gf192Zero := by
    simp only [tr, proveVirtualReduction, List.map_append, play, playFrom_coins]
    rfl
  have weights := combine_zero_weights a a a src rfl rfl rfl (mle2 F M alpha alpha)
  rw [combine_zero] at weights
  have comp := reduceVirtual_complete F a alpha tables M v rfl
    (cs 1) rfl gf192Zero (cs 3) rfl (cs 2) rfl gf192Zero
  obtain ⟨out,run,_,_,valid⟩ := comp.2.1 (by
    simp only [cs, play_zero_point]
    exact weights)
  obtain ⟨ha,hb⟩ := structure_zero a rfl alpha v tr out run coins
  exact ⟨tr,out,comp.1,run,valid.1,valid.2.1,valid.2.2,ha,hb,coins⟩

open Aurora.Exec Aurora.Proof.FoldCore
open Aurora.Proof.VirtualSpartanMosaic Aurora.Proof.VirtualSpartanMosaic.Spartan
open Aurora.Proof.ProvableCircuit (atColumns atPoint nextWords)

@[expose] def coldGear : Gear pocketSpec 1 :=
  ⟨cold, pocketGear cold, cold.vk, rfl, by decide⟩

@[expose] def coldRegistry : Registry 1 := ⟨pocketSpec, [coldGear]⟩

private theorem cold_lookup : coldRegistry.lookup cold.vk = some coldGear := by
  change [coldGear].find? (fun x => hash256EqB x.digest cold.vk) = some coldGear
  rw [List.find?_cons,(hash256EqB_eq_true_iff coldGear.digest cold.vk).mpr rfl]

@[expose] def coldTables (pre post : Nat) : Tables W :=
  pocketTables pre post gf192One ⟨UInt64.ofNat pre,0,0⟩

@[expose] def coldSalts (pre : Nat) : Scaled384.SaltSource :=
  fun st i => ⟨UInt64.ofNat pre, UInt64.ofNat st, UInt64.ofNat i, 4, 5, 6⟩

@[expose] def coldLeaf (pre post : Nat) : Leaf 1 :=
  makeLeaf (pocketStatement cold.vk) (pocketPorts pre post gf192One) cold
    (coldTables pre post) (coldSalts pre)

/-- The interactive witness fixes every challenge and authenticates under
the same root as the noninteractive sender. -/
@[expose] def ColdRun (pre post : Nat) (r : LeafTrace 1) (c : Claim W 1) : Prop :=
  let l := coldLeaf pre post
  l.verifyWith coldRegistry r = some c ∧ c.vk = cold.vk ∧ Holds coldRegistry c ∧
    c.alpha = (fun _ => gf192Zero) ∧ c.beta = (fun _ => gf192Zero) ∧
    r.tau = (fun _ => gf192Zero) ∧ r.tr.map Prod.snd = [gf192Zero] ∧
    r.eta = gf192Zero ∧ r.inner.map Prod.snd = List.replicate 8 gf192Zero ∧
    LocalSpartanSat l.s cold.matrix l.ports (coldTables pre post) ∧
    pocketSpec.Holds l.ports (coldTables pre post)

theorem cold_run (pre post : Nat) (bound : pre ≤ 100) (paid : post + 2 = pre) :
    ∃ r c, ColdRun pre post r c := by
  let s := pocketStatement cold.vk
  let tables := coldTables pre post
  let p := pocketPorts pre post gf192One
  let salts := coldSalts pre
  let G := packMosaicTable F pocketLayout tables
  let root := commitMosaic384 G (salts 0)
  have admissible : (pocketGear cold).check p s = true ∧ LocalSpartanSat s cold.matrix p tables :=
    pocketCold_valid pre post bound paid
  obtain ⟨checked,sat⟩ := admissible
  have step := ((pocketGear cold).sound p s tables checked rfl sat).2.2
  let z := fun _ : Fin 1 => gf192Zero
  let f := s.columns cold.matrix tables z
  let tr := play (nextWords F f) [gf192Zero]
  let hats := atColumns F f (atPoint F tr)
  have challenge : tr.map Prod.snd = [gf192Zero] := playFrom_coins _ [] _
  have pointEq : atPoint F (m := 1) tr = z := by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, atPoint, challenge]
    rfl
  have outer : Spartan.check z tr hats = true :=
    check_complete _ _ _ z sat.1 [gf192Zero] rfl
  have inner := inner_zero_complete cold.vk cold.matrix tables
  change ∃ t out, t.length = (reduceVirtualToMosaicAndHolo F s.segA z).N ∧
      (reduceVirtualToMosaicAndHolo F s.segA z).run
        (mle F (derived F s.segA tables cold.matrix) z) t = some out ∧
      mle F G out.pointG = out.valueG ∧ out.holo.vk = cold.vk ∧ out.holo.Holds F cold.matrix ∧
      out.holo.alpha = z ∧ out.holo.beta = z ∧ t.map Prod.snd = List.replicate 8 gf192Zero at inner
  obtain ⟨t,out,size,ran,value,key,holds,ha,hb,coins⟩ := inner
  let r : LeafTrace 1 := ⟨z,tr,hats,gf192Zero,t,proveMosaicOpening384 G salts out.pointG,
    provePorts s.start p G salts⟩
  have mixed : mix hats gf192Zero = mle F (derived F s.segA tables cold.matrix) z := by
    change mix (atColumns F f (atPoint F tr)) gf192RingModel.zero = _
    rw [mix, gf192RingModel.zero_mul, gf192RingModel.add_zero, pointEq]
    rfl
  have recv : s.inner r = reduceVirtualToMosaicAndHolo F s.segA z := by
    change reduceVirtualToMosaicAndHolo F (combine s.segA s.segB s.segC gf192Zero)
      (atPoint F tr) = _
    rw [combine_zero, pointEq]
  have len : r.inner.length = (s.inner r).N := by rw [recv]; exact size
  have execute : (s.inner r).run (mix r.hats r.eta) r.inner = some out := by
    change (s.inner r).run (mix hats gf192Zero) t = _
    rw [recv,mixed,ran]
  have ports : verifyPorts pocketLayout.ambientVars s.start p root r.ports = true :=
    verifyPorts_complete pocketLayout s.start p tables salts (by decide) (by decide) sat.2
  have opened := verifyMosaicOpening384_complete G salts out.pointG (by decide) (by decide)
  rw [value] at opened
  have accepts : verifyLeafMosaic384 s p root r = some out.holo := by
    rw [verifyLeafMosaic384, ite_eq_left ⟨by decide, by decide, by decide, outer, len⟩,
      execute, Option.bind_some]
    apply ite_eq_left
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact Bool.and_eq_true_iff.mpr ⟨(hash256EqB_eq_true_iff _ _).mpr key,ports⟩
    · dsimp only [r,root]
      exact opened
  refine ⟨r,out.holo,?_,key,⟨coldGear,by rw [key]; exact cold_lookup,holds⟩,
    ha,hb,rfl,challenge,rfl,coins,sat,step⟩
  dsimp only [Leaf.verifyWith, coldLeaf, makeLeaf]
  change (coldRegistry.lookup cold.vk).bind (fun g =>
    if g.cert.check p s then verifyLeafMosaic384 s p root r else none) = _
  erw [cold_lookup, Option.bind_some, ite_eq_left checked, accepts]

private theorem cold_prepare (c : Claim W 1) (vk : c.vk = cold.vk)
    (good : Holds coldRegistry c) : prepare coldRegistry [c] = some [] := by
  obtain ⟨g,lookup,correct⟩ := good
  rw [vk,cold_lookup] at lookup
  cases lookup
  have eq : cold.eval c.alpha c.beta = c.gamma := (cold.eval_eq _ _).trans correct
  have regular : routeClaim coldGear.key c = some [] := by
    change (if cold.eval c.alpha c.beta = c.gamma then some [] else none) = _
    rw [ite_eq_left eq]
  erw [prepare, vk, cold_lookup, Option.bind_some, regular]
  rfl

@[expose] def pairSchedule (x y : LeafTrace 1) : Schedule 1 where
  leaf l := if (pocketSlot l.ports).preVal = 100 then x else y
  merge := mergeDrawTapes [[gf192Zero,gf192Zero,gf192Zero]]
  root := (fsSchedule 1).root

/-- Two genuine withdrawals of two units, each at width one. The pair
consumes one combiner and two fold rounds. The regular-key decider
discharges the resulting claim without any sparse messages. -/
theorem pair_accepts :
    let t := Tree.join (.leaf (coldLeaf 100 98)) (.leaf (coldLeaf 98 96))
    ∃ x y a b z,
      let e := honestMergeAt coldRegistry [] a b gf192Zero [gf192Zero,gf192Zero]
      ColdRun 100 98 x a ∧ ColdRun 98 96 y b ∧
      e.nonzero F = true ∧ e.tr.length = 2 ∧ Holds coldRegistry (e.output F) ∧
      decideRootWithCoins coldRegistry t ⟨[e.message],[]⟩ (pairSchedule x y) = some z ∧
      z.events = [e] ∧ z.front.pending = [] ∧ z.rest = [] ∧
      z.front.acc.ramBoundary = [⟨0,100,96⟩] ∧ z.front.acc.rbrNum = 45 := by
  intro t
  obtain ⟨x,a,hx⟩ := cold_run 100 98 (Nat.le_refl _) rfl
  obtain ⟨y,b,hy⟩ := cold_run 98 96 (by decide) rfl
  let C := pairSchedule x y
  let verify := fun l : Leaf 1 => l.verifyWith coldRegistry (C.leaf l)
  let e := honestMergeAt coldRegistry [] a b gf192Zero [gf192Zero,gf192Zero]
  have first : verify (coldLeaf 100 98) = some a := hx.1
  have second : verify (coldLeaf 98 96) = some b := hy.1
  have same := hy.2.1.trans hx.2.1.symm
  have ha := hx.2.2.1
  have hb := hy.2.2.1
  obtain ⟨nz,len,_⟩ := honestMergeAt_zero coldRegistry [] a b same ha hb
    hx.2.2.2.1 hx.2.2.2.2.1
  have boundary : t.boundary = some [⟨0,100,96⟩] := rfl
  obtain ⟨r,ran,empty,events,pending,valid⟩ := replayPair_complete coldRegistry verify
    (coldLeaf 100 98) (coldLeaf 98 96) a b _ first second same ha hb boundary
    gf192Zero [gf192Zero,gf192Zero] rfl nz
  have replayed : replayTreeWithCoins coldRegistry verify C.merge [] t [e.message] = some r := ran
  have inv := (replayTreeWithCoins_sound coldRegistry verify C.merge [] t [e.message] r replayed).1
  have ram := Option.some.inj (inv.boundary.symm.trans boundary)
  have cost : r.front.acc.rbrNum = 41 := by rw [inv.charge, events]; rfl
  have prepared : prepare coldRegistry r.front.pending = some [] := by
    rw [pending]
    exact cold_prepare _ hx.2.1 valid
  refine ⟨x,y,a,b,finishRoot r 0,hx,hy,nz,len,valid,?_,events,rfl,empty,ram,?_⟩
  · change (replayTreeWithCoins coldRegistry verify C.merge [] t [e.message]).bind _ = _
    rw [replayed,Option.bind_some,prepared,Option.bind_some]
    change (if r.rest.isEmpty && MultiVk.verifyTape [] [] [] then some (finishRoot r 0) else none) = _
    rw [empty]
    rfl
  · change r.front.acc.rbrNum + (4 * 1 + 0) = 45
    rw [cost]

end Regression

namespace Regression
open Aurora.OS.Evolution
open Aurora.Exec.KeccakDuplexMerkle (keccakLeafHash256)

local notation "E" => GF192Word
local notation "D" => gf192RingModel

/-- A read-only transition exposes both scalar slots as public inputs.
Their sum is also the A projection. The two empty projections make the
rank-one condition automatic, so this case isolates authentication. -/
@[expose] def readSpec : SemanticSpec where
  semVk := keccakLeafHash256 #[0x52454144534c4f54]
  A := PocketVaultCat
  floor := pocketVaultSpec
  before _ := pocketState 100
  after _ := pocketState 100
  Step p tables := PortsBound scalarLayout 0 p tables
  step_run _ _ _ := ⟨rfl,⟨PocketVaultCat.id _⟩⟩
  PortMap := Unit
  checkPorts {L} {_} _ _ s := decide (L = scalarLayout ∧ s.start = 0)

@[expose] def scalarRouter : RouterKey 0 := .regular ⟨0,0,1,1,1,false⟩

@[expose] def readGear : Gear readSpec 0 :=
  ⟨scalarRouter,⟨(),by
    intro L p s tables _ _ check sat
    change decide (L = scalarLayout ∧ s.start = 0) = true at check
    obtain ⟨rfl,start⟩ := of_decide_eq_true check
    have h := sat.2
    rw [start] at h
    exact h⟩,scalarRouter.vk,rfl,by decide⟩

@[expose] def readStatement : LeafStatement scalarLayout 0 :=
  ⟨scalarRouter.vk,by decide,(scalarSegment scalarRouter.vk).sources,[],[],0⟩

@[expose] def readTables : Tables E :=
  fun i _ _ => if i = 0 then ⟨6,0,0⟩ else ⟨7,0,0⟩

private theorem read_weights (p : LeafPorts) (root : Digest384) :
    readStatement.Nondegenerate p scalarRouter.matrix readTables root := by
    let r := readStatement.sendOuter p root (readStatement.columns scalarRouter.matrix readTables)
    have eq : combine readStatement.segA readStatement.segB readStatement.segC r.eta =
        scalarSegment scalarRouter.vk := by
      simp only [combine,readStatement,LeafStatement.segA,LeafStatement.segB,LeafStatement.segC,
        scaleSources,List.map_nil,ite_self,List.append_nil]
      rfl
    change (readStatement.sendLeaf scalarRouter.matrix readTables r).Nondegenerate
      (combine readStatement.segA readStatement.segB readStatement.segC r.eta)
    rw [eq]
    exact scalar_nondegenerate _ _ rfl

private theorem read_rows :
    rows (derived D readStatement.segA readTables scalarRouter.matrix)
      (derived D readStatement.segB readTables scalarRouter.matrix)
      (derived D readStatement.segC readTables scalarRouter.matrix) := by
  intro x
  have b : derived D readStatement.segB readTables scalarRouter.matrix x = gf192Zero :=
    gf192RingModel.zero_mul (scalarRouter.matrix x emptyFinVec)
  have c : derived D readStatement.segC readTables scalarRouter.matrix x = gf192Zero :=
    gf192RingModel.zero_mul (scalarRouter.matrix x emptyFinVec)
  rw [b,c]
  exact gf192RingModel.mul_zero _

private theorem one_accepts (reg : Registry 0) (l : Leaf 0) (valid : l.Valid reg)
    (empty : l.ram = []) :
    let t := Tree.leaf l
    ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = l.inputs ∧ z.front.acc.ramBoundary = [] ∧ z.front.pending = [] := by
  intro t
  have boundary : t.boundary = some [] := by
    change (if StrictlySortedRamSlots l.ram then some l.ram else none) = _
    rw [empty]
    rfl
  obtain ⟨z,ok,span,ram,done⟩ := tree_complete reg t [] (by
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact valid) boundary rfl
  exact ⟨z,ok,span.trans (List.append_nil l.inputs),ram,done⟩

/-- A nonconstant packed witness with unconditional Fiat–Shamir
completeness. Both terminal weights are independent of the sponge. -/
theorem scalar_accepts :
    let reg : Registry 0 := ⟨readSpec,[readGear]⟩
    let p : LeafPorts := ⟨readSpec.semVk,[6,0,0,7,0,0],[]⟩
    let salts : Scaled384.SaltSource := fun s i => ⟨UInt64.ofNat s,UInt64.ofNat i,3,4,5,6⟩
    let root := commitMosaic384 (packMosaicTable D scalarLayout readTables) (salts 0)
    let l := makeLeaf readStatement p readGear.key readTables salts
    let t := Tree.leaf l
    readStatement.Nondegenerate p readGear.key.matrix readTables root ∧
      l.Valid reg ∧ ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
        z.front.inputs = l.inputs ∧ z.front.acc.ramBoundary = [] ∧ z.front.pending = [] := by
  intro reg p salts root l t
  have hit : reg.lookup readStatement.implVk = some readGear := by
    change [readGear].find? (fun a => hash256EqB a.digest scalarRouter.vk) = some readGear
    rw [List.find?_cons,(hash256EqB_eq_true_iff readGear.digest scalarRouter.vk).mpr rfl]
  have checked : readGear.cert.check p readStatement = true :=
    (readGear.cert.check_iff p readStatement).mpr ⟨rfl,by
      change decide (scalarLayout = scalarLayout ∧ readStatement.start = 0) = true
      exact decide_eq_true ⟨rfl,rfl⟩⟩
  have sat : LocalSpartanSat readStatement scalarRouter.matrix p readTables :=
    ⟨read_rows, Nat.le_refl _,rfl,rfl,trivial⟩
  have nz : readStatement.Nondegenerate p readGear.key.matrix readTables root := read_weights p root
  have valid : l.Valid reg := makeLeaf_valid readStatement p reg readGear readTables salts
    hit checked (by decide) (by decide) (by decide) sat nz
  exact ⟨nz,valid,one_accepts reg l valid rfl⟩

/-- Reuse a fixed wire proof against independent challenges. This
sender commits every message before any draw, even the opening bytes. -/
@[expose] def fixedSender (l : Leaf 1) : TreeSender 1 :=
  let strategy : LeafStrategy 1 := {
    outer := fun _ p => l.raw.outer[p.length]?.getD default
    hats := fun _ _ => l.raw.hats
    inner := fun _ _ _ p => l.raw.pairs[p.length]?.getD default
    opening := fun _ _ _ _ => l.raw.opening
    ports := fun _ _ _ _ => l.raw.ports }
  let z := fun _ : Fin 1 => gf192Zero
  let c : Claim E 1 := ⟨cold.vk,z,z,mle2 D cold.matrix z z⟩
  ⟨fun x _ => playLeaf strategy x.2,fun _ _ => ⟨c,c,cold.matrix,fun rho =>
      honest D (flattenHoloMatrix cold.matrix) (holoBatchEqWeight D c.vk (batch D c c rho))⟩,
    fun _ _ => [],fun _ _ _ _ => (gf192Zero,gf192Zero)⟩

/-- The width-one shape, registration and public slice still pass for
the false product. Instantiate the full conditional count at that leaf. -/
theorem wrong_product_bound :
    let p := pocketPorts 100 98 gf192One
    let tables := pocketTables 100 98 gf192One gf192Zero
    let l := makeLeaf (pocketStatement cold.vk) p cold tables (coldSalts 100)
    let t := Tree.leaf l
    let pool := (List.range 32).map fun i => (⟨UInt64.ofNat i,0,0⟩ : E)
    let s := fixedSender l
    let ds := treeDraws pool t l 0 0
    PocketShape l.s ∧ ¬ LocalSpartanSat l.s cold.matrix p tables ∧
      CausalSender coldRegistry t l s pool 0 ∧
      (ds.filter fun d => trial coldRegistry t s d &&
        l.authenticated tables (s.leaf d.1 l)).length * pool.length ≤ 22 * ds.length := by
  intro p tables l t pool s ds
  have causal : CausalSender coldRegistry t l s pool 0 := by
    constructor
    · refine ⟨fun _ => ⟨fun _ p => l.raw.outer[p.length]?.getD default,fun _ _ => l.raw.hats,
        fun _ _ _ p => l.raw.pairs[p.length]?.getD default,fun _ _ _ _ => l.raw.opening,
        fun _ _ _ _ => l.raw.ports⟩,fun _ _ => rfl⟩
    · intro x _ ms hm z run _
      obtain rfl := List.mem_singleton.mp hm
      rw [show t = Tree.leaf l from rfl,replayTreeWithCoins,Shared.replayTreeWithCoins,Shared.checkLeafWithCoins] at run
      rw [ite_eq_left (show StrictlySortedRamSlots l.ram = true from rfl)] at run
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp run
      exact True.intro
  have nd : pool.Nodup := by
    have uniq : (pool.map GF192Word.w0).Nodup := by decide +kernel
    rw [List.Nodup,List.pairwise_map] at uniq
    exact uniq.imp (fun h eq => h (congrArg GF192Word.w0 eq))
  have wrong := pocketCold_wrong_product.2.2
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,wrong,causal,?_⟩
  exact tree_authenticated_bound coldRegistry t l (List.Mem.head _) tables coldGear cold_lookup
    wrong s pool nd 0 0 causal _ (fun _ _ => Bool.and_eq_true_iff.mp)
end Regression

section ForestHiding
open Aurora.Prob.OwlAgility Aurora.Prob.FinProb
set_option exponentiation.threshold 384

/-- The positions, in leaf order, of unexposed Stage-0 payloads. One
occurrence of a leaf contributes one block, including repeated leaves. -/
@[expose] def Tree.hiddenRows (t : Tree nu) (qs : Leaf nu → Array Nat) :
    List (Leaf nu × Nat) :=
  t.leaves.flatMap fun l =>
    (mosaicUnopened l.layout.ambientVars (qs l)).map fun i => (l,i.val)

/-- A single budget covers the whole vector of salted leaves, even if
distinct witnesses generate repeated rows across different commitments.
The vector can be postprocessed by the observer, e.g. to compute Merkle
roots. The query sets are fixed independently of the sampled salts.
This statement concerns the commitment experiment, before conditioning
on acceptance. It does not hide opening payloads or sumcheck messages. -/
theorem Tree.stage0_hiding (t : Tree nu) (qs : Leaf nu → Array Nat)
    (tables : Leaf nu → Tables GF192Word)
    {d : Nat} (encode : Scaled.Payload → Fin d) (hd : 0 < d)
    (A : SaltedRows.Observer (t.hiddenRows qs).length (2^384) d (2^384))
    {q : Nat} (budget : ∀ v, WithinBudget ⟨0,q⟩ (A v)) :
    let positions := t.hiddenRows qs
    let n := positions.length
    let pos : 0 < 2^384 := Nat.pow_pos (by decide)
    let address := fun i : Fin n =>
      let (l,j) := positions.get i
      encode (mosaicStage0Rows (packMosaicTable gf192RingModel l.layout (tables l)) j)
    QProb.le (SampleDist.tv (SaltedRows.realAll pos pos address A)
        (SaltedRows.idealAll pos A))
      (roPrfAdvBound (n*q + n*(n-1)/2) (2^384) pos) := by
  intro positions n pos address
  exact SaltedRows.tv_le_untagged pos hd pos address A budget

/-- Specialization of `Tree.stage0_hiding` to the canonical universally-injective
`VirtualSpartanMosaic.encodeMosaicStage0Row`, eliminating the free `encode` parameter across
arbitrary (including heterogeneous-width) leaf layouts in a tree. -/
theorem Tree.stage0_hiding_canonical (t : Tree nu) (qs : Leaf nu → Array Nat)
    (tables : Leaf nu → Tables GF192Word)
    (A : SaltedRows.Observer (t.hiddenRows qs).length (2^384)
      VirtualSpartanMosaic.mosaicStage0RowCard (2^384))
    {q : Nat} (budget : ∀ v, WithinBudget ⟨0, q⟩ (A v)) :
    let positions := t.hiddenRows qs
    let n := positions.length
    let pos : 0 < 2^384 := Nat.pow_pos (by decide)
    let address := fun i : Fin n =>
      let (l, j) := positions.get i
      VirtualSpartanMosaic.encodeMosaicStage0Row
        (mosaicStage0Rows (packMosaicTable gf192RingModel l.layout (tables l)) j)
    QProb.le (SampleDist.tv (SaltedRows.realAll pos pos address A)
        (SaltedRows.idealAll pos A))
      (roPrfAdvBound (n * q + n * (n - 1) / 2) (2^384) pos) :=
  Tree.stage0_hiding t qs tables VirtualSpartanMosaic.encodeMosaicStage0Row
    VirtualSpartanMosaic.mosaicStage0RowCard_pos A budget

/-- Concrete non-vacuity witness for `Tree.stage0_hiding_canonical` on a heterogeneous-width
2-leaf tree (`ambientVars = 1` width-2 leaf joined with an `ambientVars = 2` width-4 leaf)
in the commitments-only regime (`qs := fun _ => #[]`, `n = 8` hidden Stage-0 rows total,
no query dependence on salted roots) with a 1-query ROM observer (`q = 1`), verifying that
rows from the two leaves receive distinct canonical keys. -/
theorem Tree.stage0_hiding_canonical_witness :
    let l1 : Leaf 0 := ⟨⟨1, #[⟨0, #[false]⟩, ⟨0, #[true]⟩]⟩,
      ⟨⟨1, 2, 3, 4⟩, by decide, [], [], [], 0⟩,
      ⟨⟨1, 2, 3, 4⟩, [], []⟩, default, default⟩
    let l2 : Leaf 0 := ⟨⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩,
      ⟨⟨5, 6, 7, 8⟩, by decide, [], [], [], 0⟩,
      ⟨⟨5, 6, 7, 8⟩, [], []⟩, default, default⟩
    let t : Tree 0 := Tree.join (Tree.leaf l1) (Tree.leaf l2)
    let qs : Leaf 0 → Array Nat := fun _ => #[]
    let tables : Leaf 0 → Tables GF192Word := fun _ _ _ _ => gf192One
    let positions := t.hiddenRows qs
    let n := positions.length
    let pos : 0 < 2^384 := Nat.pow_pos (by decide)
    let row1 := mosaicStage0Rows (packMosaicTable gf192RingModel l1.layout (tables l1)) 1
    let row2 := mosaicStage0Rows (packMosaicTable gf192RingModel l2.layout (tables l2)) 1
    let address : Fin n → Fin VirtualSpartanMosaic.mosaicStage0RowCard := fun i =>
      let (l, j) := positions.get i
      VirtualSpartanMosaic.encodeMosaicStage0Row
        (mosaicStage0Rows (packMosaicTable gf192RingModel l.layout (tables l)) j)
    let idx0 : Fin n := ⟨0, by
      simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves, ProofTree.leaves,
        List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_map]
      change 0 < (mosaicUnopened 1 #[]).length + (mosaicUnopened 2 #[]).length
      decide +kernel⟩
    let A : SaltedRows.Observer n (2^384) VirtualSpartanMosaic.mosaicStage0RowCard (2^384) :=
      fun v => .query (.inr (⟨0, pos⟩, VirtualSpartanMosaic.encodeMosaicStage0Row row1))
        (fun reply => .pure (reply.val == (v idx0).val))
    n = 8 ∧
    VirtualSpartanMosaic.encodeMosaicStage0Row row1 ≠
      VirtualSpartanMosaic.encodeMosaicStage0Row row2 ∧
    QProb.le (SampleDist.tv (SaltedRows.realAll pos pos address A)
        (SaltedRows.idealAll pos A))
      (roPrfAdvBound (8 * 1 + 8 * 7 / 2) (2^384) pos) := by
  intro l1 l2 t qs tables positions n pos row1 row2 address idx0 A
  have hN : n = 8 := by
    simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves, ProofTree.leaves,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map]
    change (mosaicUnopened 1 #[]).length + (mosaicUnopened 2 #[]).length = 8
    decide +kernel
  have rowHeadLen : ∀ {k : Nat} (r : Scaled.Payload),
      VirtualSpartanMosaic.IsMosaicStage0Row k r → (r[0]?.getD []).length = 2 ^ Scaled.width k := by
    intro k r ⟨hLen, hCols⟩
    match r, hLen with
    | [vs], _ => exact hCols vs (.head _)
  have hNe : VirtualSpartanMosaic.encodeMosaicStage0Row row1 ≠
      VirtualSpartanMosaic.encodeMosaicStage0Row row2 := by
    intro hEq
    have hRow := VirtualSpartanMosaic.encodeMosaicStage0Row_inj
      (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
      (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1) hEq
    have hL1 := rowHeadLen row1 (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
    have hL2 := rowHeadLen row2 (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
    have hEqLen := congrArg (fun r : Scaled.Payload => (r[0]?.getD []).length) hRow
    rw [hL1, hL2] at hEqLen
    exact (show (2 ^ Scaled.width 1 : Nat) ≠ 2 ^ Scaled.width 2 by decide) hEqLen
  have hBudget : ∀ v, WithinBudget ⟨0, 1⟩ (A v) := fun v => by
    dsimp only [A]
    exact WithinBudget.queryRight
      (I₁ := Fin 0) (I₂ := Fin (2^384) × Fin VirtualSpartanMosaic.mosaicStage0RowCard)
      (O₁ := fun _ => Fin (2^384)) (O₂ := fun _ => Fin (2^384))
      (qL := 0) (qR := 0)
      ((⟨0, pos⟩ : Fin (2^384)), VirtualSpartanMosaic.encodeMosaicStage0Row row1)
      (fun reply : Fin (2^384) => .pure (reply.val == (v idx0).val))
      (fun _ => .pure ⟨0, 0⟩ _)
  have hTv := Tree.stage0_hiding_canonical t qs tables A hBudget
  dsimp only at hTv
  have hLen : (t.hiddenRows qs).length = 8 := hN
  have hRhs :
      roPrfAdvBound ((t.hiddenRows qs).length * 1 +
        (t.hiddenRows qs).length * ((t.hiddenRows qs).length - 1) / 2) (2 ^ 384) pos =
      roPrfAdvBound (8 * 1 + 8 * 7 / 2) (2 ^ 384) pos := by
    rw [hLen]
  exact ⟨hN, hNe, hRhs ▸ hTv⟩

/-- Commitments-only Stage-0 hiding with explicit commitment tethering: every leaf's
published `l.root` is tethered to `commitMosaic384 (packMosaicTable gf192RingModel l.layout (tables l)) salt`
and no opening queries are issued (`qs := fun _ => #[]`), separating the commitments-only
hiding guarantee from adaptive opening queries while tying the hidden rows to `t.leaves`. -/
theorem Tree.stage0_commitments_hiding_tethered (t : Tree nu)
    (tables : Leaf nu → Tables GF192Word)
    (tethered : ∀ l ∈ t.leaves, ∃ salt,
      l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout (tables l)) salt)
    (A : SaltedRows.Observer (t.hiddenRows (fun _ => #[])).length (2^384)
      VirtualSpartanMosaic.mosaicStage0RowCard (2^384))
    {q : Nat} (budget : ∀ v, WithinBudget ⟨0, q⟩ (A v)) :
    let qs : Leaf nu → Array Nat := fun _ => #[]
    let positions := t.hiddenRows qs
    let n := positions.length
    let pos : 0 < 2^384 := Nat.pow_pos (by decide)
    let address := fun i : Fin n =>
      let (l, j) := positions.get i
      VirtualSpartanMosaic.encodeMosaicStage0Row
        (mosaicStage0Rows (packMosaicTable gf192RingModel l.layout (tables l)) j)
    (∀ l ∈ t.leaves, ∃ salt,
      l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout (tables l)) salt) ∧
    QProb.le (SampleDist.tv (SaltedRows.realAll pos pos address A)
        (SaltedRows.idealAll pos A))
      (roPrfAdvBound (n * q + n * (n - 1) / 2) (2^384) pos) :=
  ⟨tethered, Tree.stage0_hiding_canonical t (fun _ => #[]) tables A budget⟩

/-- Concrete non-vacuity witness for `Tree.stage0_commitments_hiding_tethered` on a
heterogeneous-width 2-leaf tree (`ambientVars = 1` joined with `ambientVars = 2`)
whose leaf roots are real `commitMosaic384` commitments to distinct per-leaf tables. -/
theorem Tree.stage0_commitments_hiding_tethered_witness :
    let L1 : MosaicSubcubeLayout := ⟨1, #[⟨0, #[false]⟩, ⟨0, #[true]⟩]⟩
    let L2 : MosaicSubcubeLayout := ⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩
    let t1 : Tables GF192Word := fun _ _ _ => gf192One
    let t2 : Tables GF192Word := fun _ _ _ => ⟨2, 0, 0⟩
    let salt1 : Nat → Digest384 := fun i => ⟨1, UInt64.ofNat i, 3, 4, 5, 6⟩
    let salt2 : Nat → Digest384 := fun i => ⟨2, UInt64.ofNat i, 3, 4, 5, 6⟩
    let r1 := commitMosaic384 (packMosaicTable gf192RingModel L1 t1) salt1
    let r2 := commitMosaic384 (packMosaicTable gf192RingModel L2 t2) salt2
    let l1 : Leaf 0 := ⟨L1, ⟨⟨1, 2, 3, 4⟩, by decide, [], [], [], 0⟩,
      ⟨⟨1, 2, 3, 4⟩, [], []⟩, r1, default⟩
    let l2 : Leaf 0 := ⟨L2, ⟨⟨5, 6, 7, 8⟩, by decide, [], [], [], 0⟩,
      ⟨⟨5, 6, 7, 8⟩, [], []⟩, r2, default⟩
    let t : Tree 0 := Tree.join (Tree.leaf l1) (Tree.leaf l2)
    let qs : Leaf 0 → Array Nat := fun _ => #[]
    let tables : Leaf 0 → Tables GF192Word := fun l => if l.layout.ambientVars = 1 then t1 else t2
    let positions := t.hiddenRows qs
    let n := positions.length
    let pos : 0 < 2^384 := Nat.pow_pos (by decide)
    let row1 := mosaicStage0Rows (packMosaicTable gf192RingModel l1.layout (tables l1)) 1
    let row2 := mosaicStage0Rows (packMosaicTable gf192RingModel l2.layout (tables l2)) 1
    let address : Fin n → Fin VirtualSpartanMosaic.mosaicStage0RowCard := fun i =>
      let (l, j) := positions.get i
      VirtualSpartanMosaic.encodeMosaicStage0Row
        (mosaicStage0Rows (packMosaicTable gf192RingModel l.layout (tables l)) j)
    let idx0 : Fin n := ⟨0, by
      simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves, ProofTree.leaves,
        List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_map]
      change 0 < (mosaicUnopened 1 #[]).length + (mosaicUnopened 2 #[]).length
      decide +kernel⟩
    let A : SaltedRows.Observer n (2^384) VirtualSpartanMosaic.mosaicStage0RowCard (2^384) :=
      fun v => .query (.inr (⟨0, pos⟩, VirtualSpartanMosaic.encodeMosaicStage0Row row1))
        (fun reply => .pure (reply.val == (v idx0).val))
    n = 8 ∧
    VirtualSpartanMosaic.encodeMosaicStage0Row row1 ≠
      VirtualSpartanMosaic.encodeMosaicStage0Row row2 ∧
    (∀ l ∈ t.leaves, ∃ salt,
      l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout (tables l)) salt) ∧
    QProb.le (SampleDist.tv (SaltedRows.realAll pos pos address A)
        (SaltedRows.idealAll pos A))
      (roPrfAdvBound (8 * 1 + 8 * 7 / 2) (2^384) pos) := by
  intro L1 L2 t1 t2 salt1 salt2 r1 r2 l1 l2 t qs tables positions n pos row1 row2 address idx0 A
  have hN : n = 8 := by
    simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves, ProofTree.leaves,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map]
    change (mosaicUnopened 1 #[]).length + (mosaicUnopened 2 #[]).length = 8
    decide +kernel
  have rowHeadLen : ∀ {k : Nat} (r : Scaled.Payload),
      VirtualSpartanMosaic.IsMosaicStage0Row k r → (r[0]?.getD []).length = 2 ^ Scaled.width k := by
    intro k r ⟨hLen, hCols⟩
    match r, hLen with
    | [vs], _ => exact hCols vs (.head _)
  have hNe : VirtualSpartanMosaic.encodeMosaicStage0Row row1 ≠
      VirtualSpartanMosaic.encodeMosaicStage0Row row2 := by
    intro hEq
    have hRow := VirtualSpartanMosaic.encodeMosaicStage0Row_inj
      (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
      (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1) hEq
    have hL1 := rowHeadLen row1 (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
    have hL2 := rowHeadLen row2 (VirtualSpartanMosaic.mosaicStage0Rows_isRow _ 1)
    have hEqLen := congrArg (fun r : Scaled.Payload => (r[0]?.getD []).length) hRow
    rw [hL1, hL2] at hEqLen
    exact (show (2 ^ Scaled.width 1 : Nat) ≠ 2 ^ Scaled.width 2 by decide) hEqLen
  have hTethered : ∀ l ∈ t.leaves, ∃ salt,
      l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout (tables l)) salt := by
    have ht1 : tables l1 = t1 := ite_eq_left rfl
    have ht2 : tables l2 = t2 := ite_eq_right (by decide)
    intro l hl
    simp only [t, Tree.leaves, ProofTree.leaves, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨salt1, by rw [ht1]⟩
    · exact ⟨salt2, by rw [ht2]⟩
  have hBudget : ∀ v, WithinBudget ⟨0, 1⟩ (A v) := fun v => by
    dsimp only [A]
    exact WithinBudget.queryRight
      (I₁ := Fin 0) (I₂ := Fin (2^384) × Fin VirtualSpartanMosaic.mosaicStage0RowCard)
      (O₁ := fun _ => Fin (2^384)) (O₂ := fun _ => Fin (2^384))
      (qL := 0) (qR := 0)
      ((⟨0, pos⟩ : Fin (2^384)), VirtualSpartanMosaic.encodeMosaicStage0Row row1)
      (fun reply : Fin (2^384) => .pure (reply.val == (v idx0).val))
      (fun _ => .pure ⟨0, 0⟩ _)
  obtain ⟨hTethOut, hTv⟩ := Tree.stage0_commitments_hiding_tethered t tables hTethered A hBudget
  dsimp only at hTv
  have hLen : (t.hiddenRows qs).length = 8 := hN
  have hRhs :
      roPrfAdvBound ((t.hiddenRows qs).length * 1 +
        (t.hiddenRows qs).length * ((t.hiddenRows qs).length - 1) / 2) (2 ^ 384) pos =
      roPrfAdvBound (8 * 1 + 8 * 7 / 2) (2 ^ 384) pos := by
    rw [hLen]
  exact ⟨hN, hNe, hTethOut, hRhs ▸ hTv⟩

end ForestHiding

namespace MultiVk

@[expose] def atSource (k : SparkKey nu) (a b : Fin nu → W) : Entry nu :=
  sparseEntry k ⟨k.vk,a,b,k.eval a b⟩

theorem atSource_holds (k : SparkKey nu) (a b : Fin nu → W) :
    (atSource k a b).claim.Holds F (atSource k a b).matrix :=
  (k.eval_eq a b).symm

/-- Two different sparse matrices and two different source points.
The real two-round sender keeps the equality true up to and including
the final common point, independently of the sponge outputs. -/
theorem two_key_witness :
    let z := fun _ : Fin 1 => gf192Zero
    let o := fun _ : Fin 1 => gf192One
    let xs := [atSource diagonalKey z z, atSource upperKey z o]
    let seed := frontierDigest384 2 (frontier pocketSpec.semVk [] 0 [3,2] (xs.map Entry.claim))
    let ts := assign seed xs
    let ms := prove seed xs
    let tr := Aurora.Exec.JaggedOpening.replay (roundSeed seed xs) ms
    Live ts [] ∧ tr.length = 2 ∧ Live ts tr ∧
      verify seed xs ms = true ∧ ¬ Bad seed xs ms := by
  intro z o xs seed ts ms tr
  have valid : ∀ e ∈ xs, e.claim.Holds F e.matrix := by
    intro e mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact atSource_holds diagonalKey z z
    · obtain rfl := List.mem_singleton.mp rest
      exact atSource_holds upperKey z o
  have start : Live ts [] := by
    rw [Live,initial_remaining]
    exact assign_eq seed xs valid
  have final := honest_run ts 2 (roundSeed seed xs) [] rfl start (noRbrRoundFlip_nil _)
  exact ⟨start,final.1,final.2.1,complete_clean seed xs valid⟩

end MultiVk

namespace Regression

@[expose] def withdrawalTables (key : RouterKey 1) (pre serial : Nat) (corrupt : Bool) :
    Tables GF192Word :=
  let F := gf192RingModel
  let v : GF192Word := ⟨UInt64.ofNat serial,1,0⟩
  let post := pre - pocketDebit v
  let x : GF192Word := ⟨UInt64.ofNat pre,0,0⟩
  let y : GF192Word := ⟨UInt64.ofNat post,0,0⟩
  let auth := F.mul v (if key = diagonal then F.mul ⟨3,0,0⟩ x
    else if key = upper then F.add x (F.mul ⟨2,0,0⟩ y) else x)
  pocketTables pre post v (if corrupt then F.add auth gf192One else auth)

@[expose] def withdrawal (key : RouterKey 1) (pre serial : Nat) (corrupt : Bool := false) : Leaf 1 :=
  let v : GF192Word := ⟨UInt64.ofNat serial,1,0⟩
  let post := pre - pocketDebit v
  let tables := withdrawalTables key pre serial corrupt
  let salts : Scaled384.SaltSource := fun st r =>
    ⟨UInt64.ofNat serial,UInt64.ofNat st,UInt64.ofNat r,4,5,6⟩
  makeLeaf (pocketStatement key.vk) (pocketPorts pre post v) key tables salts

set_option compiler.extract_closed false in
/-- The third leaf switches to the hot router. A repeated cold router
requires one merge. Two sparse keys still require just two root rounds. -/
@[noinline, expose] def runArbitraryVkTreePcd (initial : Nat) : Bool := Id.run do
  let gears := [cold,diagonal,hot,upper].filterMap fun k => registerGear pocketSpec k (pocketGear k)
  let reg : Registry 1 := ⟨pocketSpec,gears⟩
  let post := fun (l : Leaf 1) => (pocketSlot l.ports).postVal
  let a := withdrawal cold initial 1
  let b := withdrawal diagonal (post a) 2
  let c := withdrawal hot (post b) 3
  let d := withdrawal upper (post c) 4
  let e := withdrawal cold (post d) 5
  let tree := fun x =>
    ((Tree.leaf a).step b).join (((Tree.leaf x).step d).step e)
  let t := tree c
  let proof := proveTree reg t
  let some z := decideRoot reg t proof | return false
  let some event := z.events.head? | return false
  let tampered := withdrawal hot (post b) 3 true
  let badHat1 : GF192Word := { c.raw.hats.1 with w0 := c.raw.hats.1.w0 ^^^ 1 }
  let tamperedHats : Leaf 1 :=
    { c with raw := { c.raw with hats := (badHat1, c.raw.hats.2.1, c.raw.hats.2.2) } }
  let tamperedPortsDrop : Leaf 1 :=
    { c with raw := { c.raw with ports := c.raw.ports.drop 1 } }
  let tamperedPortsExtra : Leaf 1 :=
    { c with raw := { c.raw with ports := c.raw.ports ++ [ByteArray.empty] } }
  let swappedSources : Leaf 1 :=
    { c with s := { c.s with a := c.s.b, b := c.s.a } }
  let changed := {c with ports := {c.ports with inputs := [0,0,0,0]}}
  let broken := {c with ports := {c.ports with ram := [⟨0,101,post c⟩]}}
  let duplicate : RouterKey 1 := .regular ⟨0,0,2,2,0,false⟩
  let largeL : MosaicSubcubeLayout := ⟨3, #[⟨3, #[]⟩]⟩
  let largeP : LeafPorts := ⟨⟨1, 2, 3, 4⟩, [9, 3, 1], [⟨0, 2^63 + 19, 2^63 + 17⟩]⟩
  let largePLow : LeafPorts := { largeP with ram := [⟨0, 2^63 + 18, 2^63 + 17⟩] }
  let largePHigh : LeafPorts := { largeP with ram := [⟨0, 2 * 2^63 + 19, 2^63 + 17⟩] }
  let largeTables : Tables GF192Word := fun _ _ x =>
    match Aurora.Proof.MBP.toNatBits x with
    | 0 => ⟨9, 3, 1⟩
    | 1 => gf192Zero
    | 2 => ⟨UInt64.ofNat (2^63 + 19), 0, 0⟩
    | 3 => ⟨1, 0, 0⟩
    | 4 => ⟨UInt64.ofNat (2^63 + 17), 0, 0⟩
    | 5 => ⟨1, 0, 0⟩
    | _ => ⟨42, 0, 0⟩
  let largeSalts : Scaled384.SaltSource := fun s i => ⟨UInt64.ofNat s, UInt64.ofNat i, 3, 4, 5, 6⟩
  let largeG := packMosaicTable gf192RingModel largeL largeTables
  let largeRoot := commitMosaic384 largeG (largeSalts 0)
  let largeProofs := provePorts 0 largeP largeG largeSalts
  return gears.length == 4 && proof.merges.length == 1 && proof.rounds.length == 2 &&
    z.front.acc.rbrNum == 101 &&
    decide (tampered.ports.inputs = c.ports.inputs ∧ tampered.ram = c.ram) &&
    (tampered.verify reg).isNone && (decideRoot reg (tree tampered) proof).isNone &&
    (tamperedHats.verify reg).isNone && (decideRoot reg (tree tamperedHats) proof).isNone &&
    (tamperedPortsDrop.verify reg).isNone && (decideRoot reg (tree tamperedPortsDrop) proof).isNone &&
    (tamperedPortsExtra.verify reg).isNone && (decideRoot reg (tree tamperedPortsExtra) proof).isNone &&
    (swappedSources.verify reg).isNone && (decideRoot reg (tree swappedSources) proof).isNone &&
    verifyPorts 3 0 largeP largeRoot largeProofs &&
    !verifyPorts 3 0 largePLow largeRoot largeProofs &&
    !verifyPorts 3 0 largePHigh largeRoot largeProofs &&
    z.front.pending.isEmpty && z.rest.isEmpty && z.events.length == 1 &&
    hash256EqB z.front.semVk pocketSpec.semVk && !hash256EqB cold.vk hot.vk &&
    decide (gf192RingModel.add gf192One event.rho ≠ gf192Zero) &&
    z.front.inputs == t.span && z.front.acc.ramBoundary == [⟨0,initial,post e⟩] &&
    (registerGear pocketSpec duplicate (pocketGear duplicate)).isNone &&
    (checkJobsFS384 [] default [(event.left,some {event.right with vk := hot.vk})]
      proof.merges).isNone &&
    (decideRoot reg (tree changed) proof).isNone &&
    (decideRoot reg (tree broken) proof).isNone &&
    (decideRoot reg t {proof with rounds := proof.rounds.drop 1}).isNone &&
    (decideRoot reg t {proof with merges := proof.merges ++ proof.merges}).isNone

-- Importing the tree receiver in the verifier must not generate example proofs.
@[macro_inline, expose] def checkArbitraryVkTreePcd := runArbitraryVkTreePcd 100

#guard checkArbitraryVkTreePcd

end Regression

/- Preserve the original specialization's projection, recursion and
dependent pattern-matching interfaces for downstream proofs. -/
universe u
/-- Lean's generated course-of-values recursor has no native body.
The compatibility interface reduces to it in the kernel, and uses this
structural implementation at runtime. -/
@[expose] def ProofTree.visit {P : Type} {nu : Nat} {motive : ProofTree P nu → Sort u}
    (t : ProofTree P nu) (f : (x : ProofTree P nu) → ProofTree.below (motive := motive) x → motive x) :
    PProd (motive t) (ProofTree.below (motive := motive) t) :=
  match t with
  | .leaf l => ⟨f (.leaf l) PUnit.unit, PUnit.unit⟩
  | .join a b =>
    let children := PProd.mk (visit a f) (visit b f)
    ⟨f (.join a b) children, children⟩

@[csimp] theorem ProofTree.visit_eq : @ProofTree.brecOn.go = @ProofTree.visit := by
  funext P nu motive t f
  induction t with
  | leaf => rfl
  | join a b ia ib =>
    rw [ProofTree.visit, ← ia, ← ib]

namespace Tree
abbrev below {nu : Nat} {motive : Tree nu → Sort u} := @ProofTree.below LeafProof nu motive
abbrev brecOn.go {nu : Nat} {motive : Tree nu → Sort u} :=
  @ProofTree.brecOn.go LeafProof nu motive
abbrev brecOn {nu : Nat} {motive : Tree nu → Sort u} (t : Tree nu)
    (f : (x : Tree nu) → below (motive := motive) x → motive x) := (brecOn.go t f).1
theorem brecOn.eq {nu : Nat} {motive : Tree nu → Sort u} (t : Tree nu)
    (f : (x : Tree nu) → below (motive := motive) x → motive x) :
    brecOn t f = f t (brecOn.go t f).2 := ProofTree.brecOn.eq t f
end Tree

abbrev FsTreeCausal.match_1 {nu : Nat} := @Shared.FsTreeCausal.match_1 nu LeafProof
abbrev proposeTreeFS384.match_1 {nu : Nat} := @Shared.proposeTreeFS384.match_1 nu

namespace Leaf
@[match_pattern] abbrev mk {nu : Nat} := @Packet.mk LeafProof nu
abbrev layout (l : Leaf nu) := Packet.layout l
abbrev s (l : Leaf nu) := Packet.s l
abbrev ports (l : Leaf nu) := Packet.ports l
abbrev root (l : Leaf nu) := Packet.root l
abbrev raw (l : Leaf nu) := Packet.raw l
abbrev inputs (l : Leaf nu) := Packet.inputs l
abbrev ram (l : Leaf nu) := Packet.ram l
end Leaf

end Aurora.Proof.ArbitraryVkTreePcd
end
