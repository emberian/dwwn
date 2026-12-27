module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualSpartanMosaic
public import Aurora.Proof.SplitEqSvoSumcheck
public import Aurora.OS.Evolution.SkewRatchet
public import Aurora.Exec.FlatHeap256
meta import Aurora.Proof.VirtualSpartanMosaic
meta import Aurora.Proof.SplitEqSvoSumcheck
meta import Aurora.OS.Evolution.SkewRatchet
meta import Aurora.Exec.FlatHeap256
import all Aurora.Exec.JaggedOpening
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
open Aurora.Proof.MBP (mle)
open Aurora.Proof.VirtualSpartanMosaic (LeafPorts RootStatement Tables VirtualDerivedSegment derived)

variable {L : MosaicSubcubeLayout}

/-- The verifier resolves a semantic name once for the whole tree. Its contract
interprets the *computed* field value and the public ports independently of the
chosen router. The contract owns the interpreter for registered port maps. -/
structure SemanticSpec where
  semVk : Hash256
  A : CompCat
  floor : AbstractFloorSpec A
  before : LeafPorts → A.State
  after : LeafPorts → A.State
  Step : LeafPorts → GF192Word → Prop
  step_run : ∀ p v, Step p v →
    floor.FloorInv (before p) ∧ Nonempty (A.Hom (before p) (after p))
  PortMap : Type
  checkPorts : ∀ {layout : MosaicSubcubeLayout} {width : Nat},
    PortMap → LeafPorts → RootStatement layout width → Bool

/-- The registered map must work for every layout and every witness table.
Only its data is used during replay. The proof is supplied at registration. -/
structure GearRefinement (S : SemanticSpec) (k : RouterKey nu) where
  portMap : S.PortMap
  refines : ∀ {layout : MosaicSubcubeLayout} (p : LeafPorts)
      (s : RootStatement layout nu) (tables : Tables GF192Word),
    p.semVk = S.semVk → s.segment.vk = k.vk → S.checkPorts portMap p s = true →
    mle gf192RingModel (derived gf192RingModel s.segment tables k.matrix) s.α = s.value →
    S.Step p (mle gf192RingModel (derived gf192RingModel s.segment tables k.matrix) s.α)

structure SemanticSpec.Holds (S : SemanticSpec) (p : LeafPorts) (v : GF192Word) : Prop where
  step : S.Step p v
  floorBefore : S.floor.FloorInv (S.before p)
  run : Nonempty (S.A.Hom (S.before p) (S.after p))
  floorAfter : S.floor.FloorInv (S.after p)

variable {S : SemanticSpec} {k : RouterKey nu}

@[expose] def GearRefinement.check (g : GearRefinement S k)
    (p : LeafPorts) (s : RootStatement L nu) : Bool :=
  hash256EqB p.semVk S.semVk && S.checkPorts g.portMap p s

theorem GearRefinement.check_iff (g : GearRefinement S k)
    (p : LeafPorts) (s : RootStatement L nu) :
    g.check p s = true ↔ p.semVk = S.semVk ∧ S.checkPorts g.portMap p s = true := by
  simp only [check, Bool.and_eq_true, hash256EqB_eq_true_iff]

/-- Apply the registered refinement only after the deferred claim is settled.
The registry supplies the implementation key equality from its cached digest.
The abstract arrow carries the OS floor across the very same RAM boundary. -/
theorem GearRefinement.sound (g : GearRefinement S k)
    (p : LeafPorts) (s : RootStatement L nu) (tables : Tables GF192Word)
    (hc : g.check p s = true) (impl : s.segment.vk = k.vk)
    (he : mle gf192RingModel (derived gf192RingModel s.segment tables k.matrix) s.α = s.value) :
    p.semVk = S.semVk ∧ s.segment.vk = k.vk ∧
    S.Holds p (mle gf192RingModel (derived gf192RingModel s.segment tables k.matrix) s.α) := by
  obtain ⟨sem, hp⟩ := (g.check_iff p s).mp hc
  have step := g.refines p s tables sem impl hp he
  obtain ⟨start, ⟨run⟩⟩ := S.step_run p _ step
  exact ⟨sem, impl, step, start, ⟨run⟩, S.floor.floor_step start run⟩

/-- Transport the holder's witness along the accepted step, then use the OS
upgrade certificate to realize a concrete exit from the *post*-state. -/
theorem SemanticSpec.Holds.exit_after_upgrade {p : LeafPorts} {v : GF192Word}
    (ok : S.Holds p v) {C D : CompCat} {old : ConcreteSkewBundle S.A C}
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

/-! ### A withdrawal priced by the virtual output

Address zero records the locked balance. Public inputs specify the complete
routed value. Its low three bits select a withdrawal of one to eight units.
The OS vault accounts for every unit removed from the balance as withdrawn.
Both layouts below use the existing OS floor and witness transport. -/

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

@[expose] def pocketSpec : SemanticSpec where
  semVk := keccakLeafHash256 #[0x504f434b45543031, 0, 100, 8, 1]
  A := PocketVaultCat
  floor := pocketVaultSpec
  before p := pocketState (pocketSlot p).preVal
  after p := pocketState (pocketSlot p).postVal
  Step := PocketStep 0
  step_run p v h := by
    obtain ⟨_, _, bound, debit⟩ := h
    refine ⟨?_, ⟨⟨?_⟩⟩⟩
    · dsimp only [pocketVaultSpec, twoPocketSum, pocketState]
      omega
    · dsimp only [twoPocketSum, pocketState]
      exact ⟨by omega, by omega, by omega, Nat.le_refl _⟩
  PortMap := Nat
  checkPorts addr p s := decide (PocketStep addr p s.value)

@[expose] def pocketGear (k : RouterKey nu) : GearRefinement pocketSpec k where
  portMap := (0 : Nat)
  refines p s _ _ _ hp he := by
    rw [he]
    change PocketStep 0 p s.value
    exact of_decide_eq_true (show decide (PocketStep 0 p s.value) = true from hp)

@[expose] def pocketPorts (pre post : Nat) (v : GF192Word) : LeafPorts where
  semVk := pocketSpec.semVk
  inputs := [v.w0, v.w1, v.w2]
  ram := [⟨0, pre, post⟩]

/-- The same port map admits an actual withdrawal for every router and
table. The witness for all 100 units remains valid across the concrete
boxed-to-packed OS upgrade and the holder can exit after that withdrawal. -/
theorem pocketGear_witness (k : RouterKey nu) (s : RootStatement L nu)
    (tables : Tables GF192Word) :
    let seg := { s.segment with vk := k.vk }
    let v := mle gf192RingModel (derived gf192RingModel seg tables k.matrix) s.α
    let stmt := { s with segment := seg, value := v }
    let p := pocketPorts 100 (100 - pocketDebit v) v
    (pocketGear k).check p stmt = true ∧
    mle gf192RingModel (derived gf192RingModel stmt.segment tables k.matrix) stmt.α = stmt.value ∧
    (pocketSlot p).postVal < (pocketSlot p).preVal ∧
    pocketSpec.Holds p v ∧
    ∃ ex : ConcreteExitExecution pocketVaultSpec packedSoaFullBundle (pocketSpec.after p),
      packedSoaFullBundle.impl.oAbstractState ex.departObs = pocketSpec.after p ∧
      pocketVaultSpec.FloorInv (packedSoaFullBundle.impl.rAbstractState ex.arriveReal) ∧
      pocketVaultSpec.ExitTarget (packedSoaFullBundle.impl.rAbstractState ex.arriveReal) ∧
      packedSoaFullBundle.WitC.Valid (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)
        ex.concreteWit := by
  intro seg v stmt p
  have debit : 0 < pocketDebit v ∧ pocketDebit v ≤ 8 := by
    unfold pocketDebit
    omega
  have hc : (pocketGear k).check p stmt = true := by
    refine ((pocketGear k).check_iff p stmt).mpr ⟨rfl, ?_⟩
    change decide (PocketStep 0 p v) = true
    exact decide_eq_true ⟨rfl, rfl, Nat.le_refl 100,
      Nat.sub_add_cancel (Nat.le_trans debit.2 (by decide : 8 ≤ 100))⟩
  have ok : pocketSpec.Holds p v := ((pocketGear k).sound p stmt tables hc rfl rfl).2.2
  refine ⟨hc, rfl, ?_, ok, ?_⟩
  · change 100 - pocketDebit v < 100
    omega
  · obtain ⟨f, facts⟩ := ok.exit_after_upgrade boxedOldLive boxedToPackedSoaRatchet (100 : Nat)
      ⟨Nat.le_refl 100, rfl⟩
    exact ⟨executeRansomFreeExit (transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive)
      (pocketSpec.after p) ok.floorAfter (pocketSpec.floor.WitA.stepWit f (100 : Nat)), facts⟩

/-- A concrete copy router selects the first row of a nonconstant table.
Leaving the balance unchanged fails even with the correct public input. -/
theorem pocketGear_closed_witness :
    let layout : MosaicSubcubeLayout := ⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩
    let k : RouterKey 1 := .regular ⟨0, 0, 2, 1, 1, false⟩
    let seg : VirtualDerivedSegment GF192Word layout 1 :=
      ⟨k.vk, by decide, [⟨⟨0, by decide⟩, rfl, gf192One⟩]⟩
    let tables : Tables GF192Word := fun _ n y =>
      if h : 0 < n then
        if y ⟨0, h⟩ then ⟨5, 1, 0⟩ else ⟨3, 0, 1⟩
      else gf192Zero
    let α : Fin 1 → GF192Word := fun _ => gf192Zero
    let v := mle gf192RingModel (derived gf192RingModel seg tables k.matrix) α
    let s : RootStatement layout 1 := ⟨seg, 0, 0, 2, 1, 1, false, α, v⟩
    let p := pocketPorts 100 (100 - pocketDebit v) v
    k.admitted = true ∧
    v = ⟨3, 0, 1⟩ ∧
    (pocketGear k).check p s = true ∧
    s.segment.vk = k.vk ∧
    mle gf192RingModel (derived gf192RingModel s.segment tables k.matrix) s.α = s.value ∧
    pocketSpec.Holds p v ∧
    pocketSpec.floor.WitA.Valid (pocketSpec.before p) (100 : Nat) ∧
    (pocketGear k).check (pocketPorts 100 100 v) s = false := by
  intro layout k seg tables α v s p
  obtain ⟨hc, he, _, ok, _⟩ := pocketGear_witness k s tables
  refine ⟨by decide, (gf192EqB_eq_true_iff _ _).mp (by decide +kernel), hc, rfl, he, ok, ⟨Nat.le_refl 100, rfl⟩, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro accepted
  have hp := (((pocketGear k).check_iff _ _).mp accepted).2
  have step : PocketStep 0 (pocketPorts 100 100 v) v :=
    of_decide_eq_true (show decide (PocketStep 0 (pocketPorts 100 100 v) v) = true from hp)
  have charge : 100 + pocketDebit v = 100 := step.2.2.2
  unfold pocketDebit at charge
  omega

end SemanticKeys

/-! ## Verification keys for one abstract program -/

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

structure Leaf (nu : Nat) where
  layout : MosaicSubcubeLayout
  s : RootStatement layout nu
  ports : LeafPorts
  root : Digest384
  raw : ByteArray

@[expose] def Leaf.inputs (l : Leaf nu) := l.ports.inputs
@[expose] def Leaf.ram (l : Leaf nu) := l.ports.ram

/-- The registered port check and the Mosaic receiver consume identical parameters.
The claim is the receiver output. -/
@[expose] def Leaf.verify (l : Leaf nu) (reg : Registry nu) : Option (Claim GF192Word nu) :=
  (reg.lookup l.s.segment.vk).bind fun g =>
    if g.cert.check l.ports l.s then verifyLeafMosaic384 l.raw l.root l.s l.ports
    else none

@[expose] def Leaf.Valid (l : Leaf nu) (reg : Registry nu) : Prop :=
  ∃ c, l.verify reg = some c ∧ Holds reg c

@[expose] def makeLeaf {L : MosaicSubcubeLayout} (s : RootStatement L nu)
    (ports : LeafPorts) (k : RouterKey nu) (tables : Tables GF192Word)
    (salts : Scaled384.SaltSource) : Leaf nu :=
  let root := commitMosaic384 (packMosaicTable gf192RingModel L tables) (salts 0)
  ⟨L,s,ports,root,proveLeafMosaic384 s ports k.matrix tables salts⟩

theorem makeLeaf_valid {L : MosaicSubcubeLayout} (s : RootStatement L nu)
    (ports : LeafPorts) (reg : Registry nu) (g : Gear reg.spec nu) (tables : Tables GF192Word)
    (salts : Scaled384.SaltSource) (hit : reg.lookup s.segment.vk = some g)
    (checked : g.cert.check ports s = true) (hk : nu ≤ 18) (lo : 0 < L.ambientVars)
    (hi : L.ambientVars ≤ 18) (sx : s.strideX ≤ 32) (sy : s.strideY ≤ 32)
    (correct : s.value = mle gf192RingModel (derived gf192RingModel s.segment tables g.key.matrix) s.α)
    (weights : (s.sendLeaf ports g.key.matrix tables
      (commitMosaic384 (packMosaicTable gf192RingModel L tables) (salts 0))).Nondegenerate s.segment) :
    (makeLeaf s ports g.key tables salts).Valid reg := by
  obtain ⟨c,hc,hk',hm⟩ := verifyLeafMosaic384_complete s ports g.key.matrix tables salts
    hk lo hi sx sy correct weights
  refine ⟨c,?_,g,by rw [hk',hit],hm⟩
  simp only [Leaf.verify,makeLeaf,hit,Option.bind_some,checked,↓reduceIte,hc]

/-- Evidence available before choosing any preimage of the leaf commitment. -/
theorem Leaf.Valid.replay {l : Leaf nu} {reg : Registry nu} (valid : l.Valid reg) :
    ∃ (g : Gear reg.spec nu) (c : Claim GF192Word nu),
      reg.lookup l.s.segment.vk = some g ∧ g.key.vk = l.s.segment.vk ∧
      g.cert.check l.ports l.s = true ∧
      verifyLeafMosaic384 l.raw l.root l.s l.ports = some c ∧ c.vk = l.s.segment.vk ∧
      c.Holds gf192RingModel g.key.matrix := by
  obtain ⟨c,hc,g,hit,holds⟩ := valid
  rw [Leaf.verify] at hc
  obtain ⟨entry,found,run⟩ := Option.bind_eq_some_iff.mp hc
  split at run
  · rename_i checked
    have key := verifyLeafMosaic384_vk _ _ _ _ _ run
    rw [key,found] at hit
    have same := Option.some.inj hit
    subst g
    exact ⟨entry,c,found,reg.lookup_bound _ _ found,checked,run,key,holds⟩
  · contradiction

/-- The semantic consequence for every table and salt opening this root.
The decoder parameters are used only to locate the WHIR events. -/
theorem Leaf.Valid.sound {l : Leaf nu} {reg : Registry nu} (valid : l.Valid reg)
    (tables : Tables GF192Word) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (committed : l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout tables) salt) :
    ∃ g, reg.lookup l.s.segment.vk = some g ∧ g.key.vk = l.s.segment.vk ∧
      let v := mle gf192RingModel (derived gf192RingModel l.s.segment tables g.key.matrix) l.s.α
      (v = l.s.value ∧ l.ports.semVk = reg.spec.semVk ∧ reg.spec.Holds l.ports v) ∨
        LeafMosaicEvent l.raw l.s l.ports g.key.matrix tables salt decode decodeSalt := by
  obtain ⟨g,c,hit,key,checked,ok,_,holds⟩ := valid.replay
  rw [committed] at ok
  refine ⟨g,hit,key,?_⟩
  rcases verifyLeafMosaic384_sound l.raw l.s l.ports g.key.matrix tables salt
      decode decodeSalt c ok holds with exactValue | event
  · have step := g.cert.sound l.ports l.s tables checked key.symm exactValue
    exact .inl ⟨exactValue,step.1,step.2.2⟩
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

end MultiVk

inductive Tree (nu : Nat) where
  | leaf (l : Leaf nu)
  | join (left right : Tree nu)

/-- One recursive child and the current local statement. -/
@[expose] def Tree.step (child : Tree nu) (localStep : Leaf nu) : Tree nu :=
  .join child (.leaf localStep)

@[expose] def Tree.leaves : Tree nu → List (Leaf nu)
  | .leaf l => [l]
  | .join l r => l.leaves ++ r.leaves

@[expose] def Tree.span (t : Tree nu) := t.leaves.flatMap Leaf.inputs

theorem Tree.span_assoc (a b c : Tree nu) :
    ((a.join b).join c).span = (a.join (b.join c)).span := by
  simp only [span,leaves,List.append_assoc]

/-- Independent statement of the sparse RAM handoffs. -/
@[expose] def Tree.boundary : Tree nu → Option (List RamSlotVal)
  | .leaf l => if StrictlySortedRamSlots l.ram then some l.ram else none
  | .join l r => l.boundary.bind fun x => r.boundary.bind (mergeSparseRamSlots x)

structure Frontier (R : Type) (nu : Nat) where
  acc : FoldAcc R
  inputs : List UInt64
  pending : PendingVkClaims R nu
  semVk : Hash256

structure Checked (R : Type) (nu : Nat) where
  front : Frontier R nu
  events : List (Merge R nu)
  rest : Receipt R

/-- Only the sparse boundary and the `rbrNum` counter of FoldAcc are active
here. The counter charges `4ν+1` per same-key merge and nothing else: the
leaf rounds, the leaf WHIR openings and the root batch are not charged, so
it is not the numerator of the tree's error. No independent deferred
witness bank is admitted. -/
@[expose] def frontier (semVk : Hash256) (ram : List RamSlotVal) (cost : Nat) (span : List UInt64)
    (xs : PendingVkClaims R nu) : Frontier R nu :=
  ⟨{SkewPresBridge.emptyFoldAcc with ramBoundary := ram, rbrNum := cost},span,xs,semVk⟩

@[expose] def checkLeaf (reg : Registry nu) (l : Leaf nu) (ms : Receipt GF192Word) :
    Option (Checked GF192Word nu) :=
  if StrictlySortedRamSlots l.ram then
    (l.verify reg).map fun c =>
      ⟨frontier reg.spec.semVk l.ram 0 l.inputs [c],[],ms⟩
  else none

@[expose] def Checked.numSameVkMerges (z : Checked R nu) : Nat := z.events.length

@[expose] def Tree.arity {nu : Nat} : Tree nu → Nat
  | .leaf _ => 0
  | .join _ _ => 2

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

/-- Causal Fiat–Shamir job verifier: squeezes `rho` only after absorbing both incoming claims into
`seed`, and squeezes each of the `2 * nu` sumcheck round challenges only after absorbing that
round's prover message via `JaggedOpening.replay`. -/
@[expose] def checkJobsFS384 {nu : Nat} (p : NodePath) (seed : Digest384) :
    List (Job GF192Word nu) → Receipt GF192Word → Option (Replay GF192Word nu)
  | [], ms => some ⟨[], [], ms⟩
  | (a, none) :: js, ms =>
    let seed' := CircuitFS.step seed 0x5452454550415353 (holoClaimWords a)
    (checkJobsFS384 p seed' js ms).map fun s => { s with pending := a :: s.pending }
  | (_, some _) :: _, [] => none
  | (a, some b) :: js, m :: ms =>
    if hash256EqB b.vk a.vk = true ∧ m.rounds.length = nu + nu then
      let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
      let rho := CircuitFS.sample sRho
      let tr := Aurora.Exec.JaggedOpening.replay sRho m.rounds
      let e : Merge GF192Word nu := ⟨p, a, b, rho, tr, m.gamma⟩
      let sNext := CircuitFS.step (m.rounds.foldl Aurora.Exec.JaggedOpening.nextRound sRho)
        0x5452454547414d31 (Scaled.limbs m.gamma)
      (e.run gf192RingModel).bind fun o => (checkJobsFS384 p sNext js ms).map fun s =>
        ⟨o.claim :: s.pending, e :: s.events, s.rest⟩
    else none

@[expose] def checkJoinFS384 {nu : Nat} (p : NodePath) (xArity yArity : Nat)
    (x y : Frontier GF192Word nu) (ms : Receipt GF192Word) : Option (Checked GF192Word nu) :=
  if !hash256EqB x.semVk y.semVk then none else
  (mergeSparseRamSlots x.acc.ramBoundary y.acc.ramBoundary).bind fun ram =>
    let seed := joinSeedFS384 nu xArity yArity x y
    (checkJobsFS384 p seed (align x.pending y.pending) ms).map fun s =>
      let cost := x.acc.rbrNum + y.acc.rbrNum + (4 * nu + 1) * s.events.length
      ⟨frontier x.semVk ram cost (x.inputs ++ y.inputs) s.pending, s.events, s.rest⟩

@[expose] def replayTreeFS384 {nu : Nat} (reg : Registry nu) :
    NodePath → Tree nu → Receipt GF192Word → Option (Checked GF192Word nu)
  | _, .leaf l, ms => checkLeaf reg l ms
  | path, .join l r, ms =>
    (replayTreeFS384 reg (false :: path) l ms).bind fun x =>
      (replayTreeFS384 reg (true :: path) r x.rest).bind fun y =>
        (checkJoinFS384 path l.arity r.arity x.front y.front y.rest).map fun z =>
          { z with events := x.events ++ y.events ++ z.events }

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

/-- Track the exact frontier alongside messages so every parent join computes the identical
child `frontierDigest384` without re-running the verifier. -/
@[expose] def proposeTreeFS384 {nu : Nat} (reg : Registry nu) :
    NodePath → Tree nu → Proposal GF192Word nu × Frontier GF192Word nu
  | _, .leaf l =>
    let cs := (l.verify reg).toList
    (⟨cs, [], true⟩, frontier reg.spec.semVk l.ram 0 l.inputs cs)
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

/-- The child replays fix both the starting seed and the ordered job list.
There is no free choice of a seed, a frontier, or a split of the message stream. -/
@[expose] def FsTreeCausal (reg : Registry nu) : NodePath → Tree nu → Receipt GF192Word →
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
  induction js generalizing seed ms res with
  | nil =>
    rw [checkJobsFS384] at ok
    cases ok
    exact ⟨rfl, rfl, rfl, by simp⟩
  | cons j js ih =>
    obtain ⟨a, _ | b⟩ := j
    · rw [checkJobsFS384] at ok
      obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨keys, n, caus, back⟩ := ih _ _ _ ran
      refine ⟨by simp only [List.map_cons, keys], n, caus, ?_⟩
      intro valid clean
      rw [List.forall_mem_cons]
      exact ⟨⟨valid a (.head _), by simp⟩, back (fun _ h => valid _ (.tail _ h)) clean⟩
    · cases ms with
      | nil => simp [checkJobsFS384] at ok
      | cons m ms =>
        rw [checkJobsFS384] at ok
        split at ok
        · rename_i guarded
          have same := (hash256EqB_eq_true_iff _ _).mp guarded.1
          obtain ⟨out, run, next⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp next
          obtain ⟨keys, n, caus, back⟩ := ih _ _ _ ran
          let sRho := CircuitFS.step seed 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)
          let rho := CircuitFS.sample sRho
          let tr := Aurora.Exec.JaggedOpening.replay sRho m.rounds
          let e : Merge GF192Word nu := ⟨p, a, b, rho, tr, m.gamma⟩
          have key : out.claim.vk = a.vk := by
            rw [(foldHoloStructureClaims_spec gf192RingModel a.vk
              (batch gf192RingModel a b rho) tr m.gamma out run).2.1]
          have hCausE : FsMergeCausal seed e :=
            ⟨rfl, (congrArg (Aurora.Exec.JaggedOpening.replay sRho)
              (replay_map_fst sRho m.rounds)).symm⟩
          refine ⟨by simp only [List.map_cons, key, keys], by simp [n],
            ⟨rfl,rfl,rfl,same,hCausE,?_⟩, ?_⟩
          · dsimp only [e,tr]
            rw [replay_map_fst]
            exact caus
          intro valid clean
          have both := e.backward reg out same run (valid _ (.head _)) (clean _ (.head _))
          rw [List.forall_mem_cons]
          exact ⟨⟨both.1, by simp; exact both.2⟩,
            back (fun _ h => valid _ (.tail _ h)) (fun _ h => clean _ (.tail _ h))⟩
        · contradiction

structure Invariant (reg : Registry nu)
    (t : Tree nu) (z : Checked GF192Word nu) : Prop where
  semantic : z.front.semVk = reg.spec.semVk
  distinct : (z.front.pending.map HoloStructureClaim.vk).Nodup
  inputs : z.front.inputs = t.span
  boundary : t.boundary = some z.front.acc.ramBoundary
  sorted : StrictlySortedRamSlots z.front.acc.ramBoundary = true
  count : z.events.length + z.front.pending.length = t.leaves.length
  charge : z.front.acc.rbrNum = (4 * nu + 1) * z.events.length
  back : AllValid reg z.front.pending → (∀ e ∈ z.events, ¬ e.Bad reg) →
    ∀ l ∈ t.leaves, l.Valid reg

theorem replayTreeFS384_sound {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : Tree nu) (ms : Receipt GF192Word) (z : Checked GF192Word nu)
    (ok : replayTreeFS384 reg p t ms = some z) :
    Invariant reg t z ∧
    FsTreeCausal reg p t ms z.events := by
  induction t generalizing p ms z with
  | leaf l =>
    rw [replayTreeFS384, checkLeaf] at ok
    split at ok
    · rename_i sort
      obtain ⟨c,verified,rfl⟩ := Option.map_eq_some_iff.mp ok
      refine ⟨⟨rfl, by simp [frontier], by simp [frontier, Tree.span, Tree.leaves],
        by rw [Tree.boundary, ite_eq_left sort]; rfl, sort, rfl, rfl, ?_⟩, rfl⟩
      intro valid _ a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨c,verified,valid _ (.head _)⟩
    · contradiction
  | join l r il ir =>
    rw [replayTreeFS384] at ok
    obtain ⟨x', hx', ok'⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y', hy', ok'⟩ := Option.bind_eq_some_iff.mp ok'
    obtain ⟨o, join, rfl⟩ := Option.map_eq_some_iff.mp ok'
    have replayed := join
    rw [checkJoinFS384] at join
    split at join
    · contradiction
    obtain ⟨ram, merged, join⟩ := Option.bind_eq_some_iff.mp join
    obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp join
    obtain ⟨left, causL⟩ := il _ _ _ hx'
    obtain ⟨right, causR⟩ := ir _ _ _ hy'
    obtain ⟨keys, cnt, causS, back⟩ :=
      checkJobsFS384_spec reg p (joinSeedFS384 nu l.arity r.arity x'.front y'.front)
        _ _ _ ran
    refine ⟨⟨left.semantic, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact keys.symm ▸ align_keys _ _ left.distinct right.distinct
    · change x'.front.inputs ++ y'.front.inputs = _
      rw [left.inputs, right.inputs, Tree.span, Tree.span, Tree.span, Tree.leaves, List.flatMap_append]
    · rw [Tree.boundary, left.boundary, right.boundary]
      exact merged
    · exact mergeSparseRamSlots_preserves_strictSort _ _ _ left.sorted right.sorted merged
    · change (x'.events ++ y'.events ++ s.events).length + s.pending.length = _
      have len := congrArg List.length keys
      rw [List.length_map, List.length_map] at len
      rw [List.length_append, List.length_append, Tree.leaves, List.length_append]
      have a := align_length x'.front.pending y'.front.pending
      have b := left.count
      have c := right.count
      omega
    · change x'.front.acc.rbrNum + y'.front.acc.rbrNum + (4 * nu + 1) * s.events.length =
        _ * (x'.events ++ y'.events ++ s.events).length
      rw [left.charge, right.charge, List.length_append, List.length_append, Nat.mul_add, Nat.mul_add]
    · intro valid clean
      change ∀ e ∈ x'.events ++ y'.events ++ s.events, ¬ e.Bad reg at clean
      rw [List.forall_mem_append, List.forall_mem_append] at clean
      obtain ⟨vl, vr⟩ := (align_all _ _ _).mp (back valid clean.2)
      rw [Tree.leaves, List.forall_mem_append]
      exact ⟨left.back vl clean.1.1, right.back vr clean.1.2⟩
    · exact ⟨x',y',_,hx',hy',replayed,rfl,causL,causR,causS⟩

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
      rw [checkJobsFS384]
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
      rw [List.cons_append, checkJobsFS384, ite_eq_left (And.intro eq len)]
      dsimp only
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

theorem replayTreeFS384_complete {nu : Nat} (reg : Registry nu) (p : NodePath)
    (t : Tree nu) (tail : Receipt GF192Word) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Valid reg)
    (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg p t).1.nonzero = true) :
    let (prop, front) := proposeTreeFS384 reg p t
    front.semVk = reg.spec.semVk ∧ AllValid reg prop.pending ∧
    front.inputs = t.span ∧
    front.acc.ramBoundary = ram ∧
    ∃ events, replayTreeFS384 reg p t (prop.messages ++ tail) =
      some ⟨front, events, tail⟩ := by
  induction t generalizing p ram tail with
  | leaf l =>
    obtain ⟨c,hc,v⟩ := valid l (.head _)
    rw [Tree.boundary] at boundary
    split at boundary
    · rename_i sorted
      cases boundary
      refine ⟨rfl, by simpa [proposeTreeFS384, hc, AllValid] using v,
        by simp [frontier, Tree.span, Tree.leaves], rfl, [], ?_⟩
      simp only [replayTreeFS384, checkLeaf, sorted, hc, Option.map_some, Option.toList_some,
        ↓reduceIte, List.nil_append]
    · contradiction
  | join l r il ir =>
    rw [Tree.leaves, List.forall_mem_append] at valid
    rw [Tree.boundary] at boundary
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
      rw [inX, inY, Tree.span, Tree.span, Tree.span, Tree.leaves, List.flatMap_append]
    refine ⟨semX, vz, ?_, ?_, ex ++ ey ++ ez, ?_⟩
    · dsimp only [proposeTreeFS384, frontier]
      exact hSpan
    · dsimp only [proposeTreeFS384, frontier]
      change (mergeSparseRamSlots lx.2.acc.ramBoundary ry.2.acc.ramBoundary).getD [] = ram
      rw [hMerged]; rfl
    · dsimp only [proposeTreeFS384]
      rw [List.append_assoc, List.append_assoc, replayTreeFS384, hx, Option.bind_some]
      dsimp only
      rw [hy, Option.bind_some]
      dsimp only [checkJoinFS384]
      have same := (hash256EqB_eq_true_iff _ _).mpr (semX.trans semY.symm)
      rw [same,Bool.not_true,ite_eq_right Bool.false_ne_true,hMerged,Option.bind_some]
      have pendingEq (q : NodePath) (u : Tree nu) :
          (proposeTreeFS384 reg q u).2.pending = (proposeTreeFS384 reg q u).1.pending := by
        cases u <;> rfl
      rw [pendingEq, pendingEq]
      rw [hz, Option.map_some, Option.map_some, ezLen]
      rfl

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

@[expose] def proveTree (reg : Registry nu) (t : Tree nu) : RootProof :=
  let (prop, f) := proposeTreeFS384 reg [] t
  let xs := (prepare reg f.pending).getD []
  ⟨prop.messages, MultiVk.prove (frontierDigest384 t.arity f) xs⟩

/-- The root receives no coins, private tables or per-key claims from the
sender. It reconstructs the pending list. The replay visits each node once,
but aligning the pending claims of two children costs the product of their
lengths, each registry lookup scans the key list, and the terminal costs
O(2^ν + ΣK) for the registered nonzeros. -/
@[expose] def decideRoot (reg : Registry nu) (t : Tree nu) (proof : RootProof) :
    Option (Checked GF192Word nu) :=
  (replayTreeFS384 reg [] t proof.merges).bind fun z =>
    (prepare reg z.front.pending).bind fun xs =>
      if z.rest.isEmpty &&
          MultiVk.verify (frontierDigest384 t.arity z.front) xs proof.rounds then
        some { z with front := {z.front with pending := []} }
      else none

/-- Only events on the actually replayed tree and its exact ordered
sparse sublist are charged. -/
@[expose] def TreeEvent (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked GF192Word nu) : Prop :=
  (∃ e ∈ z.events, e.Bad reg) ∨
    ∃ r xs, replayTreeFS384 reg [] t proof.merges = some r ∧
      prepare reg r.front.pending = some xs ∧
      MultiVk.Bad (frontierDigest384 t.arity r.front) xs proof.rounds
theorem tree_sound (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked GF192Word nu) (ok : decideRoot reg t proof = some z) :
    z.front.pending = [] ∧ z.rest = [] ∧ z.front.inputs = t.span ∧
    t.boundary = some z.front.acc.ramBoundary ∧
    StrictlySortedRamSlots z.front.acc.ramBoundary = true ∧
    z.front.semVk = reg.spec.semVk ∧
    z.front.acc.rbrNum = (4 * nu + 1) * z.numSameVkMerges ∧
    FsTreeCausal reg [] t proof.merges z.events ∧
    ((∀ l ∈ t.leaves, l.Valid reg) ∨ TreeEvent reg t proof z) := by
  rw [decideRoot] at ok
  obtain ⟨r,run,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,ready,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inv,causal⟩ := replayTreeFS384_sound reg [] t _ _ run
  split at h
  · rename_i checked
    cases h
    obtain ⟨empty,verified⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨rfl,List.isEmpty_iff.mp empty,inv.inputs,inv.boundary,inv.sorted,inv.semantic,
      inv.charge,causal,?_⟩
    rcases MultiVk.sound _ xs proof.rounds verified with valid | bad
    · by_cases event : ∃ e ∈ r.events, e.Bad reg
      · exact .inr (.inl event)
      · exact .inl (inv.back ((prepare_iff reg _).mp ⟨xs,ready,valid⟩)
          (fun e he err => event ⟨e,he,err⟩))
    · exact .inr (.inr ⟨r,xs,run,ready,bad⟩)
  · contradiction

/-- For each committed witness, acceptance gives the exact virtual evaluation
and a floor-preserving abstract step at its public ports. Any proposed key
for the leaf digest is the registered implementation or exhibits a collision.
Decoders and tables are arguments of this theorem only. -/
theorem tree_semantic_sound (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked GF192Word nu) (ok : decideRoot reg t proof = some z)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    (∀ l ∈ t.leaves, ∃ g, reg.lookup l.s.segment.vk = some g ∧
      g.key.vk = l.s.segment.vk ∧ g.cert.check l.ports l.s = true ∧
      (∀ k : RouterKey nu, k.vk = l.s.segment.vk → k = g.key ∨ k.Collision g.key) ∧
      ∀ tables salt, l.root = commitMosaic384 (packMosaicTable gf192RingModel l.layout tables) salt →
        let v := mle gf192RingModel (derived gf192RingModel l.s.segment tables g.key.matrix) l.s.α
        (v = l.s.value ∧ l.ports.semVk = reg.spec.semVk ∧ reg.spec.Holds l.ports v) ∨
        LeafMosaicEvent l.raw l.s l.ports g.key.matrix tables salt decode decodeSalt) ∨
    TreeEvent reg t proof z := by
  obtain ⟨_,_,_,_,_,_,_,_,valid | event⟩ := tree_sound reg t proof z ok
  · left
    intro l member
    have h := valid l member
    obtain ⟨g,_,hit,key,checked,_⟩ := h.replay
    refine ⟨g,hit,key,checked,fun k hk => k.recover g.key (hk.trans key.symm),?_⟩
    intro tables salt committed
    obtain ⟨g',hit',_,result⟩ := h.sound tables salt decode decodeSalt committed
    rw [hit] at hit'
    cases hit'
    exact result
  · exact .inr event

theorem tree_complete (reg : Registry nu) (t : Tree nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Valid reg) (boundary : t.boundary = some ram)
    (nz : (proposeTreeFS384 reg [] t).1.nonzero = true) :
    ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  obtain ⟨_,v,hIn,hRam,es,run⟩ := replayTreeFS384_complete reg [] t [] ram valid boundary nz
  rw [List.append_nil] at run
  have pend : (proposeTreeFS384 reg [] t).2.pending = (proposeTreeFS384 reg [] t).1.pending := by
    cases t <;> rfl
  obtain ⟨xs,prepared,holds⟩ := (prepare_iff reg _).mpr v
  rw [← pend] at prepared
  simp only [decideRoot,proveTree,run,Option.bind_some,prepared,Option.getD_some,
    List.isEmpty_nil,Bool.true_and,MultiVk.complete _ _ holds,↓reduceIte]
  exact ⟨_,rfl,hIn,hRam,rfl⟩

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
      ⟨⟨⟨1, 2, 3, 4⟩, by decide, []⟩, 0, 0, 0, 0, 0, false, Fin.elim0, gf192Zero⟩,
      ⟨⟨1, 2, 3, 4⟩, [], []⟩, default, ByteArray.empty⟩
    let l2 : Leaf 0 := ⟨⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩,
      ⟨⟨⟨5, 6, 7, 8⟩, by decide, []⟩, 0, 0, 0, 0, 0, false, Fin.elim0, gf192Zero⟩,
      ⟨⟨5, 6, 7, 8⟩, [], []⟩, default, ByteArray.empty⟩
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
      simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves,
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
    simp only [n, positions, Tree.hiddenRows, t, qs, Tree.leaves,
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

end ForestHiding

namespace MultiVk

@[expose] def diagonalKey : SparkKey 1 := ⟨[⟨0,0,⟨3,0,0⟩⟩,⟨1,1,⟨5,0,0⟩⟩]⟩

@[expose] def upperKey : SparkKey 1 :=
  ⟨[⟨0,0,gf192One⟩,⟨0,1,⟨2,0,0⟩⟩,⟨1,1,⟨7,0,0⟩⟩]⟩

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

/-- A complete accepted root on a nonconstant witness table. Both
subcubes contribute to the single output. This construction also permits
a consumer to attach a different certified interpretation of the ports. -/
@[expose] def scalarRouter : RouterKey 0 := .regular ⟨0,0,1,1,1,false⟩

@[expose] def scalarStatement : RootStatement scalarLayout 0 :=
  ⟨scalarSegment scalarRouter.vk,0,0,1,1,1,false,Fin.elim0,gf192One⟩

@[expose] def scalarTables : Tables GF192Word :=
  fun i _ _ => if i = 0 then ⟨6,0,0⟩ else ⟨7,0,0⟩

@[expose] def scalarSalts : Scaled384.SaltSource :=
  fun s i => ⟨UInt64.ofNat s,UInt64.ofNat i,3,4,5,6⟩

@[expose] def scalarRegistry (S : SemanticSpec) (cert : GearRefinement S scalarRouter) :
    Registry 0 :=
  ⟨S,[⟨scalarRouter,cert,scalarRouter.vk,rfl,by decide⟩]⟩

@[expose] def scalarLeaf (ports : LeafPorts) : Leaf 0 :=
  makeLeaf scalarStatement ports scalarRouter scalarTables scalarSalts

theorem scalar_accepts (S : SemanticSpec) (cert : GearRefinement S scalarRouter)
    (ports : LeafPorts) (checked : cert.check ports scalarStatement = true)
    (sorted : StrictlySortedRamSlots ports.ram = true) :
    let reg := scalarRegistry S cert
    let t := Tree.leaf (scalarLeaf ports)
    (scalarLeaf ports).Valid reg ∧ ∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = ports.inputs ∧ z.front.acc.ramBoundary = ports.ram ∧ z.front.pending = [] := by
  intro reg t
  let g : Gear S 0 := ⟨scalarRouter,cert,scalarRouter.vk,rfl,by decide⟩
  have hit : reg.lookup scalarStatement.segment.vk = some g := by
    change [g].find? (fun a => hash256EqB a.digest scalarRouter.vk) = some g
    rw [List.find?_cons,(hash256EqB_eq_true_iff g.digest scalarRouter.vk).mpr rfl]
  have value : scalarStatement.value = mle gf192RingModel
      (derived gf192RingModel scalarStatement.segment scalarTables g.key.matrix) scalarStatement.α := by
    change gf192One = mle gf192RingModel
      (derived gf192RingModel (scalarSegment scalarRouter.vk) scalarTables scalarRouter.matrix) Fin.elim0
    exact (gf192EqB_eq_true_iff _ _).mp (by decide +kernel)
  have valid : (scalarLeaf ports).Valid reg :=
    makeLeaf_valid scalarStatement ports reg g scalarTables scalarSalts hit checked
      (by decide) (by decide) (by decide) (by decide) (by decide) value
      (scalar_nondegenerate scalarRouter.vk _ rfl)
  have boundary : t.boundary = some ports.ram := by
    change (if StrictlySortedRamSlots ports.ram then some ports.ram else none) = _
    rw [ite_eq_left sorted]
  obtain ⟨z,ok,span,ram,empty⟩ := tree_complete reg t _ (by
    intro l mem
    obtain rfl := List.mem_singleton.mp mem
    exact valid) boundary rfl
  exact ⟨valid,z,ok,span.trans (List.append_nil ports.inputs),ram,empty⟩

theorem tree_semantic_witness :
    let p := pocketPorts 100 98 gf192One
    let reg := scalarRegistry pocketSpec (pocketGear scalarRouter)
    let t := Tree.leaf (scalarLeaf p)
    (scalarLeaf p).Valid reg ∧
    (∃ z, decideRoot reg t (proveTree reg t) = some z ∧
      z.front.inputs = [1,0,0] ∧ z.front.acc.ramBoundary = [⟨0,100,98⟩] ∧ z.front.pending = []) ∧
    pocketSpec.Holds p gf192One ∧
    gf192RingModel.add gf192One ⟨2,0,0⟩ ≠ gf192Zero := by
  intro p reg t
  have checked : (pocketGear scalarRouter).check p scalarStatement = true := by
    refine ((pocketGear scalarRouter).check_iff _ _).mpr ⟨rfl,?_⟩
    change decide (PocketStep 0 p gf192One) = true
    exact decide_eq_true ⟨rfl,rfl,Nat.le_refl _,rfl⟩
  obtain ⟨valid,accept⟩ := scalar_accepts _ _ _ checked rfl
  have value : mle gf192RingModel
      (derived gf192RingModel scalarStatement.segment scalarTables scalarRouter.matrix) scalarStatement.α =
      scalarStatement.value := (gf192EqB_eq_true_iff _ _).mp (by decide +kernel)
  have h := (pocketGear scalarRouter).sound p scalarStatement scalarTables checked rfl value
  rw [value] at h
  exact ⟨valid,accept,h.2.2,gf192_ne_zero_of_w0 (by decide)⟩

/-! ## A cold and a hot implementation and two independent sparse keys -/

namespace Regression

@[expose] def cold : RouterKey 1 := .regular ⟨0,0,2,1,1,false⟩
@[expose] def hot : RouterKey 1 := .regular ⟨0,1,2,1,1,false⟩
@[expose] def diagonal : RouterKey 1 := .spark MultiVk.diagonalKey
@[expose] def upper : RouterKey 1 := .spark MultiVk.upperKey

@[expose] def withdrawal (key : RouterKey 1) (pre serial : Nat) : Leaf 1 :=
  let L : MosaicSubcubeLayout := ⟨2,#[⟨1,#[false]⟩,⟨1,#[true]⟩]⟩
  let seg : VirtualDerivedSegment GF192Word L 1 :=
    ⟨key.vk, by decide, [⟨⟨0,by decide⟩,rfl,gf192One⟩,⟨⟨1,by decide⟩,rfl,⟨3,0,0⟩⟩]⟩
  let tables : Tables GF192Word := fun i n x =>
    if h : 0 < n then
      ⟨UInt64.ofNat (serial + 3*i + if x ⟨0,h⟩ then 1 else 7),0,0⟩
    else gf192Zero
  let α := fun _ : Fin 1 => (⟨UInt64.ofNat (serial + 2),1,0⟩ : GF192Word)
  let v := mle gf192RingModel (derived gf192RingModel seg tables key.matrix) α
  let ports := pocketPorts pre (pre - pocketDebit v) v
  let salts : Scaled384.SaltSource := fun st r =>
    ⟨UInt64.ofNat serial,UInt64.ofNat st,UInt64.ofNat r,4,5,6⟩
  let k := match key with
    | .regular a => a
    | .spark _ => (default : ProgressionKey 1)
  makeLeaf ⟨seg,k.off,k.base,k.count,k.strideX,k.strideY,k.mono,α,v⟩ ports key tables salts

/-- The third leaf switches to the hot router. A repeated cold router
requires one merge. Two sparse keys still require just two root rounds. -/
@[expose] def checkArbitraryVkTreePcd : Bool := Id.run do
  let gears := [cold,diagonal,hot,upper].filterMap fun k => registerGear pocketSpec k (pocketGear k)
  let reg : Registry 1 := ⟨pocketSpec,gears⟩
  let post := fun (l : Leaf 1) => (pocketSlot l.ports).postVal
  let a := withdrawal cold 100 1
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
  let changed := {c with ports := {c.ports with inputs := [0,0,0,0]}}
  let broken := {c with ports := {c.ports with ram := [⟨0,101,post c⟩]}}
  let duplicate : RouterKey 1 := .regular ⟨0,0,2,2,0,false⟩
  return gears.length == 4 && proof.merges.length == 1 && proof.rounds.length == 2 &&
    z.front.pending.isEmpty && z.rest.isEmpty && z.events.length == 1 &&
    hash256EqB z.front.semVk pocketSpec.semVk && !hash256EqB cold.vk hot.vk &&
    decide (gf192RingModel.add gf192One event.rho ≠ gf192Zero) &&
    z.front.inputs == t.span && z.front.acc.ramBoundary == [⟨0,100,post e⟩] &&
    (registerGear pocketSpec duplicate (pocketGear duplicate)).isNone &&
    (checkJobsFS384 [] default [(event.left,some {event.right with vk := hot.vk})]
      proof.merges).isNone &&
    (decideRoot reg (tree changed) proof).isNone &&
    (decideRoot reg (tree broken) proof).isNone &&
    (decideRoot reg t {proof with rounds := proof.rounds.drop 1}).isNone &&
    (decideRoot reg t {proof with merges := proof.merges ++ proof.merges}).isNone

#guard checkArbitraryVkTreePcd

end Regression

end Aurora.Proof.ArbitraryVkTreePcd
end
