module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.OcpMxfp4AndTopK
public import Aurora.Proof.FoldCore
public import Aurora.Proof.JaggedLayout
public import Init.Data.Nat.Fold

/-!
# Packed sumcheck with split equality (2025/1117, 2026/587)

Index bit zero is bound first. All mantissas are doubled, so these identities
need no inverse of two. A nonconstant scale must be a separate factor.
-/
public section
namespace Aurora.Proof.SplitEqSvoSumcheck

open Aurora.Prelude Aurora.Proof.MoeFold Aurora.Proof.JaggedLayout
variable {R : Type} (C : CommRingModel R)

structure SevenBinAcc (R : Type) where
  b1 : R
  b2 : R
  b3 : R
  b4 : R
  b6 : R
  b8 : R
  b12 : R

open Aurora.Proof.OcpMxfp4AndTopK

@[expose] def decodeE2M1 (d : Fin 16) : R := e2m1Val C (ocpRecodeToPalette d)

@[inline, expose] def emptyBins : SevenBinAcc R :=
  ⟨C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero⟩

@[inline, expose] def pushBin (a : SevenBinAcc R) (d : Fin 16) (w : R) : SevenBinAcc R :=
  match d.val with
  | 1  => { a with b1 := C.add a.b1 w }
  | 2  => { a with b2 := C.add a.b2 w }
  | 3  => { a with b3 := C.add a.b3 w }
  | 4  => { a with b4 := C.add a.b4 w }
  | 5  => { a with b6 := C.add a.b6 w }
  | 6  => { a with b8 := C.add a.b8 w }
  | 7  => { a with b12 := C.add a.b12 w }
  | 9  => { a with b1 := C.ringSub a.b1 w }
  | 10 => { a with b2 := C.ringSub a.b2 w }
  | 11 => { a with b3 := C.ringSub a.b3 w }
  | 12 => { a with b4 := C.ringSub a.b4 w }
  | 13 => { a with b6 := C.ringSub a.b6 w }
  | 14 => { a with b8 := C.ringSub a.b8 w }
  | 15 => { a with b12 := C.ringSub a.b12 w }
  | _  => a

@[inline, expose] def sevenBinAccum1Pass (n : Nat) (d : Nat → Fin 16) (v : Nat → R) :=
  n.fold (fun i _ a => pushBin C a (d i) (v i)) (emptyBins C)

/-- Horner form in base two. -/
@[inline, expose] def sevenBinCombine (a : SevenBinAcc R) : R :=
  let twice := fun x => C.add x x
  let three := fun x => C.add x (twice x)
  let hi := C.add (C.add a.b4 (three a.b12)) (twice a.b8)
  let mid := C.add (C.add a.b2 (three a.b6)) (twice hi)
  C.add (C.add a.b1 (three a.b3)) (twice mid)

private theorem decode_cases (d : Fin 16) :
    decodeE2M1 C d =
      match d.val with
      | 1 => ofNatRing C 1
      | 2 => ofNatRing C 2
      | 3 => ofNatRing C 3
      | 4 => ofNatRing C 4
      | 5 => ofNatRing C 6
      | 6 => ofNatRing C 8
      | 7 => ofNatRing C 12
      | 9 => C.neg (ofNatRing C 1)
      | 10 => C.neg (ofNatRing C 2)
      | 11 => C.neg (ofNatRing C 3)
      | 12 => C.neg (ofNatRing C 4)
      | 13 => C.neg (ofNatRing C 6)
      | 14 => C.neg (ofNatRing C 8)
      | 15 => C.neg (ofNatRing C 12)
      | _ => C.zero := by
  rcases d with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, h⟩ <;>
    first | rfl | omega

private def mergeBins (a b : SevenBinAcc R) : SevenBinAcc R :=
  ⟨C.add a.b1 b.b1, C.add a.b2 b.b2, C.add a.b3 b.b3, C.add a.b4 b.b4,
    C.add a.b6 b.b6, C.add a.b8 b.b8, C.add a.b12 b.b12⟩

private theorem combine_merge (a b : SevenBinAcc R) :
    sevenBinCombine C (mergeBins C a b) = C.add (sevenBinCombine C a) (sevenBinCombine C b) := by
  have pair {x y a b c d : R} (h : x = C.add a c) (g : y = C.add b d) :
      C.add x y = C.add (C.add a b) (C.add c d) := by
    rw [h, g, C.add_four_interchange]
  simp only [sevenBinCombine, mergeBins]
  repeat' first | rfl | apply pair

private theorem push_merge (a : SevenBinAcc R) (d : Fin 16) (w : R) :
    pushBin C a d w = mergeBins C a (pushBin C (emptyBins C) d w) := by
  unfold pushBin
  split <;> simp only [mergeBins, emptyBins, CommRingModel.ringSub, C.zero_add, C.add_zero]

private theorem combine_single (d : Fin 16) (w : R) :
    sevenBinCombine C (pushBin C (emptyBins C) d w) = C.mul (decodeE2M1 C d) w := by
  rw [decode_cases]
  unfold pushBin
  split <;> simp only [emptyBins, sevenBinCombine, ofNatRing, CommRingModel.ringSub,
    C.right_distrib, C.ringMul_neg_left, C.zero_mul, C.one_mul,
    C.add_zero, C.zero_add, C.ringNeg_add_distrib, C.add_assoc]

theorem combine_push (a : SevenBinAcc R) (d : Fin 16) (w : R) :
    sevenBinCombine C (pushBin C a d w) =
      C.add (sevenBinCombine C a) (C.mul (decodeE2M1 C d) w) := by
  rw [push_merge, combine_merge, combine_single]

theorem sevenBin1Pass_eq_directDot (n : Nat) (d : Nat → Fin 16) (v : Nat → R) :
    sevenBinCombine C (sevenBinAccum1Pass C n d v) =
      sumRange C (fun i => C.mul (decodeE2M1 C (d i)) (v i)) n := by
  induction n with
  | zero => simp only [sevenBinAccum1Pass, Nat.fold_zero, emptyBins, sevenBinCombine,
      C.add_zero, sumRange]
  | succ n ih =>
    unfold sevenBinAccum1Pass at *
    rw [Nat.fold_succ, combine_push, ih, sumRange]

/-- Tail-recursive implementation of the shared finite-range sum. -/
@[specialize, expose] def reduceLoop (f : Nat → R) : Nat → Nat → R → R
  | 0, _, s => s
  | n+1, i, s => reduceLoop f n (i+1) (C.add s (f i))

private theorem reduceLoop_last (f : Nat → R) (n i : Nat) (s : R) :
    reduceLoop C f (n+1) i s = C.add (reduceLoop C f n i s) (f (i+n)) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [reduceLoop, ih, reduceLoop, Nat.add_assoc i 1, Nat.one_add]

@[inline, expose] def reduceN (n : Nat) (f : Nat → R) : R :=
  reduceLoop C f n 0 C.zero

theorem reduceN_eq (n : Nat) (f : Nat → R) : reduceN C n f = sumRange C f n := by
  unfold reduceN
  induction n with
  | zero => rfl
  | succ n ih => rw [reduceLoop_last, ih, Nat.zero_add, sumRange]

@[expose] def eqLoop : List R → Nat → R → R
  | [], _, p => p
  | w :: ws, i, p => eqLoop ws (i / 2) (C.mul (C.eq1 w (decide (i % 2 = 1))) p)

/-- Equality basis in increasing bit order. -/
@[expose] def fullEq (ws : List R) (i : Nat) : R := eqLoop C ws i C.one

private theorem eqLoop_mul (ws : List R) (i : Nat) (a b : R) :
    eqLoop C ws i (C.mul a b) = C.mul (eqLoop C ws i a) b := by
  induction ws generalizing i a with
  | nil => rfl
  | cons w ws ih => rw [eqLoop, ← C.mul_assoc, ih, eqLoop]

theorem fullEq_nil (i : Nat) : fullEq C [] i = C.one := rfl

theorem fullEq_cons (w : R) (ws : List R) (i : Nat) :
    fullEq C (w :: ws) i = C.mul (fullEq C ws (i / 2)) (C.eq1 w (decide (i % 2 = 1))) := by
  unfold fullEq
  rw [eqLoop, ← eqLoop_mul, C.one_mul, C.mul_one]

/-- Append the two children of each parent. Exactly one multiply per parent. -/
@[expose] def expandEq (w : R) (a : Array R) (n : Nat) : Array R :=
  n.fold (fun i _ (out : Array R) =>
    let p := a.getD i C.zero
    let hi := C.mul p w
    (out.push (C.ringSub p hi)).push hi) (Array.emptyWithCapacity (2 * a.size))

/-- Grow the table from the high end of an already reversed prefix. -/
@[expose] def reversedTable (past : List R) : Array R :=
  past.foldl (fun a w => expandEq C w a a.size) #[C.one]

@[expose] def eqTable (ws : List R) : Array R :=
  ws.foldr (fun w a => expandEq C w a a.size) #[C.one]

theorem reversedTable_eq (past : List R) :
    reversedTable C past = eqTable C past.reverse := by
  simp only [eqTable, List.foldr_reverse, reversedTable]

theorem eqTable_cons (w : R) (ws : List R) :
    eqTable C (w :: ws) = expandEq C w (eqTable C ws) (eqTable C ws).size := by
  rw [eqTable, List.foldr_cons]; rfl

theorem expandEq_size (w : R) (a : Array R) (n : Nat) :
    (expandEq C w a n).size = n * 2 := by
  induction n with
  | zero => rw [expandEq, Nat.fold_zero]; rfl
  | succ n ih =>
    unfold expandEq at *
    rw [Nat.fold_succ, Array.size_push, Array.size_push, ih, Nat.succ_mul]

theorem eqTable_size (ws : List R) : (eqTable C ws).size = 2 ^ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [eqTable_cons, expandEq_size, ih, List.length_cons, Nat.pow_succ]

theorem expandEq_get (w : R) (a : Array R) (n i : Nat) (h : i < n * 2) :
    (expandEq C w a n).getD i C.zero =
      C.mul (a.getD (i / 2) C.zero) (C.eq1 w (decide (i % 2 = 1))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let p := a.getD n C.zero
    let hi := C.mul p w
    let b := expandEq C w a n
    have sz : b.size = n * 2 := expandEq_size C w a n
    rw [expandEq, Nat.fold_succ]
    change ((b.push (C.ringSub p hi)).push hi).getD i C.zero = _
    by_cases lt : i < n * 2
    · rw [← ih lt]
      have u : i < b.size := by omega
      have v : i < (b.push (C.ringSub p hi)).size := by rw [Array.size_push]; omega
      have t : i < ((b.push (C.ringSub p hi)).push hi).size := by rw [Array.size_push]; omega
      rw [← Array.getElem_eq_getD (h := t), Array.getElem_push_lt v, Array.getElem_push_lt u,
        Array.getElem_eq_getD C.zero]
    · rw [show i / 2 = n by omega]
      rcases (show i = b.size ∨ i = b.size + 1 by omega) with e | e
      · rw [show i % 2 = 0 by omega, e]
        have v : b.size < (b.push (C.ringSub p hi)).size := by simp
        have t : b.size < ((b.push (C.ringSub p hi)).push hi).size := by rw [Array.size_push]; omega
        rw [← Array.getElem_eq_getD (h := t), Array.getElem_push_lt v, Array.getElem_push_eq]
        change C.ringSub p hi = C.mul p (C.eq1 w false)
        rw [CommRingModel.eq1, C.left_distrib, C.mul_one, C.ringMul_neg_right]; rfl
      · rw [show i % 2 = 1 by omega, e, ← Array.size_push (xs := b) (v := C.ringSub p hi)]
        rw [← Array.getElem_eq_getD (h := by simp), Array.getElem_push_eq]
        rfl

theorem eqTable_get (ws : List R) (i : Nat) (hi : i < 2 ^ ws.length) :
    (eqTable C ws).getD i C.zero = fullEq C ws i := by
  induction ws generalizing i with
  | nil =>
    rw [show i = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
    rfl
  | cons w ws ih =>
    rw [List.length_cons, Nat.pow_succ] at hi
    simp only [eqTable_cons, eqTable_size, expandEq_get C w _ _ _ hi, ih (i / 2) (by omega), fullEq_cons]

theorem fullEq_split (l r : List R) (i j : Nat) (hj : j < 2 ^ r.length) :
    fullEq C (r ++ l) (i * 2 ^ r.length + j) =
      C.mul (fullEq C l i) (fullEq C r j) := by
  induction r generalizing j with
  | nil =>
    rw [show j = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero,
      fullEq_nil, C.mul_one]
  | cons w r ih =>
    rw [List.length_cons, Nat.pow_succ] at hj ⊢
    rw [← Nat.mul_assoc, List.cons_append, fullEq_cons, fullEq_cons,
      show (i * 2 ^ r.length * 2 + j) / 2 = i * 2 ^ r.length + j / 2 by omega,
      show (i * 2 ^ r.length * 2 + j) % 2 = j % 2 by omega,
      ih (j / 2) (by omega), C.mul_assoc]

/-- Right coordinates occupy the low bits. The list order is the binding order. -/
theorem splitEqTable_mul_eq_fullEq (l r : List R) (i j : Nat)
    (hi : i < 2 ^ l.length) (hj : j < 2 ^ r.length) :
    C.mul ((eqTable C l).getD i C.zero) ((eqTable C r).getD j C.zero) =
      fullEq C (r ++ l) (i * 2 ^ r.length + j) := by
  rw [eqTable_get C l i hi, eqTable_get C r j hj, fullEq_split C l r i j hj]


/-! ## From contiguous Boolean folds to tensor contractions -/

theorem sum_blocks (m n : Nat) (f : Nat → R) :
    sumRange C f (m * n) =
      sumRange C (fun i => sumRange C (fun j => f (i * n + j)) n) m := by
  induction m with
  | zero => rw [Nat.zero_mul, sumRange, sumRange]
  | succ m ih => rw [Nat.succ_mul, sumRange_add_split, ih, sumRange]

theorem sum_scale (a : R) (n : Nat) (f : Nat → R) :
    C.mul a (sumRange C f n) = sumRange C (fun i => C.mul a (f i)) n := by
  induction n with
  | zero => exact C.mul_zero a
  | succ n ih => rw [sumRange, C.left_distrib, ih, sumRange]

private theorem sum_add (n : Nat) (f g : Nat → R) :
    sumRange C (fun i => C.add (f i) (g i)) n = C.add (sumRange C f n) (sumRange C g n) := by
  induction n with
  | zero => exact (C.zero_add _).symm
  | succ n ih =>
    simp only [sumRange, ih, C.add_four_interchange (sumRange C f n) (f n)]

theorem sum_swap (m n : Nat) (f : Nat → Nat → R) :
    sumRange C (fun i => sumRange C (f i) n) m =
      sumRange C (fun j => sumRange C (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ n ih => rw [sumRange, ← ih, C.add_zero]
  | succ m ih =>
    rw [sumRange, ih]
    simp only [sumRange, sum_add]

/-- The ordinary restriction by an arbitrary prefix of independent challenges. -/
@[expose] def bound (cs : List R) (q : Nat → R) (s : Nat) : R :=
  reduceN C (2 ^ cs.length) (fun i => C.mul (fullEq C cs i) (q (s * 2 ^ cs.length + i)))

theorem bound_nil (q : Nat → R) (s : Nat) : bound C [] q s = q s := by
  simp only [bound, reduceN_eq, List.length_nil, Nat.pow_zero, sumRange, Nat.mul_one, Nat.add_zero,
    fullEq_nil, C.one_mul, C.zero_add]

/-- Evaluation form, with one multiplication for two successive entries. -/
@[inline, expose] def interpolate (c a b : R) : R := C.add a (C.mul c (C.ringSub b a))

theorem interpolate_eq (c a b : R) :
    interpolate C c a b = C.add (C.mul (C.eq1 c false) a) (C.mul (C.eq1 c true) b) := by
  simp only [interpolate, CommRingModel.eq1, CommRingModel.ringSub, C.left_distrib,
    C.right_distrib, C.one_mul, C.ringMul_neg_left, C.ringMul_neg_right,
    C.add_assoc, C.add_comm (C.mul c b) (C.neg (C.mul c a))]

theorem bound_snoc (cs : List R) (q : Nat → R) (c : R) (s : Nat) :
    bound C (cs ++ [c]) q s =
      interpolate C c (bound C cs q (2*s)) (bound C cs q (2*s+1)) := by
  rw [interpolate_eq]
  unfold bound
  simp only [reduceN_eq, List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]
  let n := 2 ^ cs.length
  rw [Nat.mul_two n, sumRange_add_split, sum_scale, sum_scale]
  have hs : (2*s)*n = s*n + s*n := by rw [Nat.mul_assoc, Nat.two_mul]
  congr 1
  · apply sumRange_congr C
    intro j hj
    have h := fullEq_split C [c] cs 0 j hj
    simp only [Nat.zero_mul, Nat.zero_add, fullEq_cons, fullEq_nil, Nat.zero_mod, show decide (0 = (1 : Nat)) = false by decide, C.one_mul] at h
    rw [h, C.mul_assoc, Nat.mul_add, hs]
  · apply sumRange_congr C
    intro j hj
    have h := fullEq_split C [c] cs 1 j hj
    simp only [Nat.one_mul, fullEq_cons, fullEq_nil, C.one_mul, Nat.mod_eq_of_lt (by decide : 1 < 2),
      decide_true] at h
    rw [h, C.mul_assoc, Nat.mul_add, Nat.succ_mul, hs, Nat.add_assoc (s*n + s*n)]

/-- The executable instantiates this contraction with a scalar-register loop. -/
abbrev BlockKernel (R : Type) := Array R → Nat → (Nat → Fin 16) → Nat → R

/-- Each suffix reads its own disjoint contiguous challenge block. -/
@[expose] def blockAt (weights : Array R) (n : Nat) (d : Nat → Fin 16) (s : Nat) : R :=
  sevenBinCombine C (sevenBinAccum1Pass C n
    (fun i => d (s*n+i)) (fun i => weights.getD i C.zero))

@[expose] def packedAt (cs : List R) (d : Nat → Fin 16) : Nat → R :=
  blockAt C (eqTable C cs) (2 ^ cs.length) d

theorem packedAt_eq (cs : List R) (d : Nat → Fin 16) :
    packedAt C cs d = bound C cs (decodeE2M1 C ∘ d) := by
  funext s
  unfold packedAt blockAt bound
  rw [sevenBin1Pass_eq_directDot, reduceN_eq]
  apply sumRange_congr C
  intro i hi
  rw [eqTable_get C _ i hi, C.mul_comm]
  rfl

/-- Materialize the first live Q array at precisely the requested switch point. -/
@[expose] def continuationWith (kernel : BlockKernel R) (remaining : Nat)
    (cs : List R) (d : Nat → Fin 16) : Array R :=
  let q := kernel (eqTable C cs) (2 ^ cs.length) d
  Array.ofFn (fun i : Fin (2 ^ remaining) => q i.val)

@[expose] def continuation (remaining : Nat) (cs : List R) (d : Nat → Fin 16) :=
  continuationWith C (blockAt C) remaining cs d

theorem continuation_eq (m : Nat) (cs : List R) (d : Nat → Fin 16) :
    continuation C m cs d = Array.ofFn (fun i : Fin (2 ^ m) =>
      bound C cs (decodeE2M1 C ∘ d) i.val) := by
  rw [← packedAt_eq]; rfl

theorem continuation_size (m : Nat) (cs : List R) (d : Nat → Fin 16) (h : cs.length ≤ m) :
    (continuation C (m - cs.length) cs d).size = 2 ^ (m - cs.length) ∧
    (continuation C (m - cs.length) cs d).size * 2 ^ cs.length = 2 ^ m := by
  simp only [continuation, continuationWith, Array.size_ofFn, ← Nat.pow_add, Nat.sub_add_cancel h, and_self]

/-- Per low-coordinate contraction. The weight in the inner loop is just
the right table entry. One left weight is applied per complete row. -/
@[expose] def rowDotWith (kernel : BlockKernel R) (a b : Array R) (m n : Nat) (d : Nat → Fin 16) : R :=
  reduceN C m (fun i => C.mul (a.getD i C.zero) (kernel b n d i))

@[expose] def splitDot (l r : List R) : (Nat → Fin 16) → R :=
  rowDotWith C (blockAt C) (eqTable C l) (eqTable C r) (2 ^ l.length) (2 ^ r.length)

theorem splitDot_eq (l r : List R) (d : Nat → Fin 16) :
    splitDot C l r d =
      sumRange C (fun s => C.mul (fullEq C (r ++ l) s) (decodeE2M1 C (d s)))
        (2 ^ (r ++ l).length) := by
  simp only [splitDot, rowDotWith, blockAt, reduceN_eq, List.length_append, Nat.pow_add,
    Nat.mul_comm (2 ^ r.length) (2 ^ l.length)]
  rw [sum_blocks]
  apply sumRange_congr C
  intro i hi
  rw [sevenBin1Pass_eq_directDot, sum_scale]
  apply sumRange_congr C
  intro j hj
  rw [← splitEqTable_mul_eq_fullEq C l r i j hi hj, C.mul_assoc,
    C.mul_comm (decodeE2M1 C _)]

/-- Interchange the two contractions *before* applying the current line.
This commutation is specific to the linear case. -/
@[expose] def endpoint (dot : (Nat → Fin 16) → R) (a : Array R) (k : Nat)
    (d : Nat → Fin 16) (bit : Nat) : R :=
  reduceN C k (fun i => C.mul (a.getD i C.zero) (dot (fun s => d ((2*s+bit)*k+i))))

@[expose] def packedEndpoint (cs l r : List R) (d : Nat → Fin 16) (bit : Nat) : R :=
  endpoint C (splitDot C l r) (eqTable C cs) (2 ^ cs.length) d bit

theorem packedEndpoint_eq (cs l r : List R) (d : Nat → Fin 16) (bit : Nat) :
    packedEndpoint C cs l r d bit =
      sumRange C (fun s => C.mul (fullEq C (r ++ l) s)
        (bound C cs (decodeE2M1 C ∘ d) (2*s+bit))) (2 ^ (r ++ l).length) := by
  simp only [packedEndpoint, endpoint, reduceN_eq, splitDot_eq, bound, sum_scale, Function.comp_apply]
  rw [sum_swap]
  apply sumRange_congr C
  intro s _
  apply sumRange_congr C
  intro i hi
  rw [eqTable_get C _ i hi, ← C.mul_assoc, C.mul_comm (fullEq C cs i), C.mul_assoc]


/-! ## Round messages in the power basis

With the prefix equality factored out, Q alone gives a line. For Q·X,
interpolate each factor independently, then multiply their two lines.
Multiplying either result by the current equality line gives a cubic
(with a zero high coefficient in the linear case).
-/

structure RoundPoly (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving Repr, DecidableEq

@[expose] def RoundPoly.eval (g : RoundPoly R) (t : R) : R :=
  FoldCore.evalCubic C g.c0 g.c1 g.c2 g.c3 t

abbrev Quad (R : Type) := R × R × R

@[inline, expose] def withEquality (gain w : R) (q : Quad R) : RoundPoly R :=
  let a := C.mul gain (C.eq1 w false)
  let b := C.mul gain (C.ringSub w (C.eq1 w false))
  ⟨C.mul a q.1, C.add (C.mul b q.1) (C.mul a q.2.1),
    C.add (C.mul b q.2.1) (C.mul a q.2.2), C.mul b q.2.2⟩

@[inline, expose] def line (lo hi : R) : Quad R := (lo, C.ringSub hi lo, C.zero)

@[expose] def productSum (n : Nat) (e q x : Nat → R) : Quad R :=
  n.fold (fun i _ (acc : Quad R) =>
    let a := q (2*i)
    let b := C.ringSub (q (2*i+1)) a
    let u := x (2*i)
    let v := C.ringSub (x (2*i+1)) u
    let wt := e i
    (C.add acc.1 (C.mul wt (C.mul a u)),
     C.add acc.2.1 (C.mul wt (C.add (C.mul a v) (C.mul b u))),
     C.add acc.2.2 (C.mul wt (C.mul b v)))) (C.zero, C.zero, C.zero)

theorem productSum_congr (n : Nat) (e e' q q' x x' : Nat → R)
    (he : ∀ i < n, e i = e' i) (hq : ∀ i < n*2, q i = q' i)
    (hx : ∀ i < n*2, x i = x' i) :
    productSum C n e q x = productSum C n e' q' x' := by
  induction n with
  | zero => simp only [productSum, Nat.fold_zero]
  | succ n ih =>
    have h := ih (fun i hi => he i (by omega)) (fun i hi => hq i (by omega))
      (fun i hi => hx i (by omega))
    unfold productSum at *
    rw [Nat.fold_succ, Nat.fold_succ, h, he n (by omega), hq (2*n) (by omega),
      hq (2*n+1) (by omega), hx (2*n) (by omega), hx (2*n+1) (by omega)]

@[expose] def denseEndpoint (n : Nat) (e q : Nat → R) (bit : Nat) :=
  reduceN C n (fun s => C.mul (e s) (q (2*s + bit)))

@[expose] def roundPolyMaterialized (gain w : R) (ws : List R) (q : Nat → R)
    (x : Option (Nat → R)) : RoundPoly R :=
  let weights := eqTable C ws
  let e := fun s => weights.getD s C.zero
  let n := 2 ^ ws.length
  withEquality C gain w (match x with
    | none => line C (denseEndpoint C n e q 0) (denseEndpoint C n e q 1)
    | some xs => productSum C n e q xs)

theorem materialized_congr (gain w : R) (ws : List R) (q q' : Nat → R)
    (x : Option (Nat → R)) (hq : ∀ i < 2 ^ ws.length * 2, q i = q' i) :
    roundPolyMaterialized C gain w ws q x = roundPolyMaterialized C gain w ws q' x := by
  have h (e : Nat → R) (bit : Nat) (hb : bit < 2) :
      denseEndpoint C (2 ^ ws.length) e q bit = denseEndpoint C (2 ^ ws.length) e q' bit := by
    simp only [denseEndpoint, reduceN_eq]
    apply sumRange_congr C
    intro i hi
    rw [hq (2*i+bit) (by omega)]
  cases x with
  | none => simp only [roundPolyMaterialized, h _ 0 (by decide), h _ 1 (by decide)]
  | some xs =>
    simp only [roundPolyMaterialized]
    exact congrArg (withEquality C gain w) (productSum_congr C _ _ _ q q' xs xs
      (fun _ _ => rfl) hq (fun _ _ => rfl))

/-- For a product only the Q factor is small. Preserve its blockwise
prefix contraction and stream the other factor at its current restriction. -/
@[inline, expose] def weightAt (a b : Array R) (n i : Nat) : R :=
  C.mul (a.getD (i/n) C.zero) (b.getD (i%n) C.zero)

@[expose] def splitWeight (l r : List R) : Nat → R :=
  weightAt C (eqTable C l) (eqTable C r) (2 ^ r.length)

theorem splitWeight_eq (l r : List R) (i : Nat) (hi : i < 2 ^ (r ++ l).length) :
    splitWeight C l r i = (eqTable C (r ++ l)).getD i C.zero := by
  rw [eqTable_get C _ _ hi]
  have hn := Nat.two_pow_pos r.length
  have h : i / 2 ^ r.length < 2 ^ l.length := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm]
    rwa [List.length_append, Nat.pow_add] at hi
  unfold splitWeight weightAt
  rw [splitEqTable_mul_eq_fullEq C _ _ _ _ h (Nat.mod_lt i hn), Nat.div_add_mod' i _]

@[expose] def packedRoundWith (kernel : BlockKernel R) (gain w : R) (p : Array R) (k : Nat)
    (l r : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) : RoundPoly R :=
  -- Supply concrete tables to the closures. Partial application of a
  -- function taking lists can make the compiler rebuild tables per index.
  let a := eqTable C l
  let b := eqTable C r
  let n := 2 ^ r.length
  withEquality C gain w (match x with
    | none =>
      let endAt := endpoint C (rowDotWith C kernel a b (2 ^ l.length) n) p k d
      line C (endAt 0) (endAt 1)
    | some xs => productSum C (2 ^ (r ++ l).length) (weightAt C a b n) (kernel p k d) xs)

@[expose] def roundPolyPackedSplitEqSvo (gain w : R) (cs l r : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) : RoundPoly R :=
  packedRoundWith C (blockAt C) gain w (eqTable C cs) (2 ^ cs.length) l r d x

/-- Coefficient equality for every prefix, split and tensor. The arbitrary
gain includes the product of past equality evaluations. For a product take
`x = some (bound C cs X)` for any second multilinear table X. -/
theorem splitEqSvo_rounds_eq_materialized (gain w : R) (cs l r : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) :
    roundPolyPackedSplitEqSvo C gain w cs l r d x =
      roundPolyMaterialized C gain w (r ++ l) (bound C cs (decodeE2M1 C ∘ d)) x := by
  cases x with
  | none =>
    change withEquality C gain w
      (line C (packedEndpoint C cs l r d 0) (packedEndpoint C cs l r d 1)) = _
    simp only [roundPolyMaterialized, packedEndpoint_eq,
      denseEndpoint, reduceN_eq]
    congr 2 <;> apply sumRange_congr C <;> intro i hi <;> rw [eqTable_get C _ i hi]
  | some xs =>
    change withEquality C gain w
      (productSum C (2 ^ (r ++ l).length) (splitWeight C l r) (packedAt C cs d) xs) = _
    simp only [roundPolyMaterialized, packedAt_eq]
    exact congrArg (withEquality C gain w)
      (productSum_congr C _ _ _ _ _ xs xs (splitWeight_eq C l r)
        (fun _ _ => rfl) (fun _ _ => rfl))


/-! ## Independent evaluation law for every challenge, without interpolation inverses -/

@[expose] def evalQuad (q : Quad R) (t : R) : R :=
  C.add q.1 (C.add (C.mul q.2.1 t) (C.mul q.2.2 (C.mul t t)))

theorem withEquality_eval (gain w : R) (q : Quad R) (t : R) :
    let g := withEquality C gain w q
    FoldCore.evalCubic C g.c0 g.c1 g.c2 g.c3 t =
      C.mul (C.mul gain (interpolate C t (C.eq1 w false) w)) (evalQuad C q t) := by
  haveI : Std.Associative C.add := ⟨C.add_assoc⟩
  haveI : Std.Commutative C.add := ⟨C.add_comm⟩
  haveI : Std.Associative C.mul := ⟨C.mul_assoc⟩
  haveI : Std.Commutative C.mul := ⟨C.mul_comm⟩
  simp only [withEquality, FoldCore.evalCubic, evalQuad, interpolate, C.left_distrib, C.right_distrib]
  ac_rfl

theorem eval_line (a b t : R) : evalQuad C (line C a b) t = interpolate C t a b := by
  simp only [evalQuad, line, C.zero_mul, C.add_zero, interpolate, C.mul_comm t]

private theorem productStep_eval (p : Quad R) (a b u v wt t : R) :
    evalQuad C (C.add p.1 (C.mul wt (C.mul a u)),
        C.add p.2.1 (C.mul wt (C.add (C.mul a v) (C.mul b u))),
        C.add p.2.2 (C.mul wt (C.mul b v))) t =
      C.add (evalQuad C p t)
        (C.mul wt (C.mul (C.add a (C.mul t b)) (C.add u (C.mul t v)))) := by
  haveI : Std.Associative C.add := ⟨C.add_assoc⟩
  haveI : Std.Commutative C.add := ⟨C.add_comm⟩
  haveI : Std.Associative C.mul := ⟨C.mul_assoc⟩
  haveI : Std.Commutative C.mul := ⟨C.mul_comm⟩
  simp only [evalQuad, C.left_distrib, C.right_distrib]
  ac_rfl

theorem productSum_eval (n : Nat) (e q x : Nat → R) (t : R) :
    evalQuad C (productSum C n e q x) t =
      sumRange C (fun i => C.mul (e i)
        (C.mul (interpolate C t (q (2*i)) (q (2*i+1)))
               (interpolate C t (x (2*i)) (x (2*i+1))))) n := by
  induction n with
  | zero => simp only [productSum, Nat.fold_zero, evalQuad, C.zero_mul, C.add_zero, sumRange]
  | succ n ih =>
    unfold productSum at *
    rw [Nat.fold_succ, productStep_eval, ih, sumRange]
    rfl

private theorem interpolate_sum (n : Nat) (e q : Nat → R) (t : R) :
    interpolate C t (denseEndpoint C n e q 0) (denseEndpoint C n e q 1) =
      sumRange C (fun i => C.mul (e i) (interpolate C t (q (2*i)) (q (2*i+1)))) n := by
  simp only [denseEndpoint, reduceN_eq, interpolate_eq, sum_scale, Nat.add_zero]
  rw [← sum_add]
  apply sumRange_congr C
  intro i _
  rw [C.left_distrib (e i), ← C.mul_assoc, C.mul_comm (C.eq1 t false), C.mul_assoc,
    ← C.mul_assoc (C.eq1 t true), C.mul_comm (C.eq1 t true), C.mul_assoc (e i)]

/-- Sum of the honest rows at t, with the two factors evaluated independently. -/
@[expose] def suffixValue (ws : List R) (q : Nat → R) (x : Option (Nat → R)) (t : R) : R :=
  sumRange C (fun i =>
    let a := interpolate C t (q (2*i)) (q (2*i+1))
    C.mul (fullEq C ws i) (match x with
      | none => a
      | some f => C.mul a (interpolate C t (f (2*i)) (f (2*i+1))))) (2 ^ ws.length)

theorem materialized_eval (gain w : R) (ws : List R) (q : Nat → R)
    (x : Option (Nat → R)) (t : R) :
    (roundPolyMaterialized C gain w ws q x).eval C t =
      C.mul (C.mul gain (interpolate C t (C.eq1 w false) w)) (suffixValue C ws q x t) := by
  cases x <;>
    simp only [RoundPoly.eval, roundPolyMaterialized, withEquality_eval, eval_line,
      interpolate_sum, productSum_eval, suffixValue] <;>
    apply congrArg (C.mul _) <;> apply sumRange_congr C <;> intro i hi <;> rw [eqTable_get C ws i hi]

theorem packed_eval (gain w : R) (cs l r : List R) (d : Nat → Fin 16)
    (x : Option (Nat → R)) (t : R) :
    (roundPolyPackedSplitEqSvo C gain w cs l r d x).eval C t =
      C.mul (C.mul gain (interpolate C t (C.eq1 w false) w))
        (suffixValue C (r ++ l) (bound C cs (decodeE2M1 C ∘ d)) x t) := by
  rw [splitEqSvo_rounds_eq_materialized, materialized_eval]

theorem continuation_get (m : Nat) (cs : List R) (d : Nat → Fin 16) (i : Nat)
    (hi : i < 2 ^ m) :
    (continuation C m cs d).getD i C.zero = bound C cs (decodeE2M1 C ∘ d) i := by
  simp [continuation_eq, Array.getD, hi]

/-- Bridge the original sorted-palette block API, applying its scale once. -/
@[expose] def sevenBinBlock (blk : Mxfp4Block32 R) (v : Fin 32 → R) : R :=
  C.mul blk.scale (sevenBinCombine C (sevenBinAccum1Pass C 32
    (fun i => if h : i < 32 then paletteToOcp (blk.nibs ⟨i,h⟩) else 0)
    (fun i => if h : i < 32 then v ⟨i,h⟩ else C.zero)))

theorem sevenBinBlock_eq (blk : Mxfp4Block32 R) (v : Fin 32 → R) :
    sevenBinBlock C blk v = mxfp4SvoDot C blk v := by
  rw [sevenBinBlock, sevenBin1Pass_eq_directDot, mxfp4_block32_svo_exact,
    mxfp4UnpackedDot, finSum_eq_sumRange, sum_scale]
  apply sumRange_congr C
  intro i hi
  simp only [hi, ↓reduceDIte, decodeE2M1, ocpRecodeToPalette_bijective.2, C.mul_assoc]

end Aurora.Proof.SplitEqSvoSumcheck
