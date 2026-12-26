module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.SparseFold
public import Aurora.Lithium.BasicJudges

/-! # Polynomial and congruence checkers with typed certificate dispatch -/

public section

namespace Aurora.Lithium

open Aurora.Core
open Aurora.Prelude (CommRingModel)
open Aurora.Core.Judge

/-! ## 4. Reflective `CertCut` Judge (iii): `grobnerIdealJudgeSpec` (`R_grobner`) -/

/-- Multivariate monomial represented as a sorted list of variable indices (`[0, 0, 1]` = $x_0^2 x_1$). -/
abbrev Monom := List Nat

/-- Sparse multivariate polynomial over `Int` as a list of `(coeff, monom)` terms. -/
abbrev Poly := List (Int × Monom)

@[expose] def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | v :: vs => env v * evalMonom env vs

@[expose] def insertSortedNat (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

@[expose] def mergeSortedNat : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertSortedNat x (mergeSortedNat xs ys)

@[expose] def sortMonom : Monom → Monom
  | [] => []
  | x :: xs => insertSortedNat x (sortMonom xs)

private theorem insertSortedNat_comm (x y : Nat) (zs : Monom) :
    insertSortedNat x (insertSortedNat y zs) = insertSortedNat y (insertSortedNat x zs) := by
  by_cases he : x = y
  · rw [he]
  induction zs with
  | nil =>
    simp only [insertSortedNat]
    split <;> split <;> first | rfl | omega
  | cons z zs ih =>
    by_cases hx : x ≤ z <;> by_cases hy : y ≤ z
    · simp only [insertSortedNat, hx, hy, ↓reduceIte]
      split <;> split <;> first | rfl | omega
    · simp only [insertSortedNat, hx, hy, show ¬y ≤ x by omega, ↓reduceIte]
    · simp only [insertSortedNat, hx, hy, show ¬x ≤ y by omega, ↓reduceIte]
    · simp only [insertSortedNat, hx, hy, ↓reduceIte, ih]

@[expose] def monomVarLe (x y : Nat) : Bool := decide (x ≤ y)

/-- Compare adjacent variables once, keeping sorted inputs unchanged. -/
@[expose] def monomInOrder : Monom → Bool
  | x :: y :: xs => monomVarLe x y && monomInOrder (y :: xs)
  | _ => true

private theorem monomInOrder_sorted (xs : Monom) (h : monomInOrder xs) : xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [monomInOrder, Bool.and_eq_true] at h
      have xy := of_decide_eq_true h.1
      have tail := ih h.2
      exact .cons (List.forall_mem_cons.mpr ⟨xy, fun z hz =>
        Nat.le_trans xy ((List.pairwise_cons.mp tail).1 z hz)⟩) tail

@[expose] def sortMonomFast (xs : Monom) : Monom :=
  if monomInOrder xs then xs else xs.mergeSort monomVarLe

private theorem sortMonomFast_perm (xs : Monom) : (sortMonomFast xs).Perm xs := by
  unfold sortMonomFast
  split
  · exact .refl _
  · exact List.mergeSort_perm ..

private theorem sortMonomFast_sorted (xs : Monom) : (sortMonomFast xs).Pairwise (· ≤ ·) := by
  unfold sortMonomFast
  split
  · exact monomInOrder_sorted xs ‹_›
  · have sorted := List.pairwise_mergeSort (le := monomVarLe)
      (by simp only [monomVarLe, decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
      (by simp only [monomVarLe, Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total) xs
    simpa only [monomVarLe, decide_eq_true_eq] using sorted

private theorem mergeCons (x : Nat) (xs ys : Monom) (bound : ∀ y ∈ xs, x ≤ y) :
    (x :: xs).merge ys monomVarLe = insertSortedNat x (xs.merge ys monomVarLe) := by
  induction ys with
  | nil =>
    simp only [List.merge_right]
    cases xs with
    | nil => rfl
    | cons z zs => rw [insertSortedNat, ite_eq_left (bound z List.mem_cons_self)]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · rw [List.cons_merge_cons_pos monomVarLe xs ys (a := x) (b := y) (decide_eq_true h)]
      cases xs with
      | nil => simp only [List.nil_merge, insertSortedNat, h, ↓reduceIte]
      | cons z zs =>
        have xz := bound z List.mem_cons_self
        rw [List.cons_merge_cons]
        split <;> simp only [insertSortedNat, h, xz, ↓reduceIte]
    · have hy : xs.merge (y :: ys) monomVarLe = y :: xs.merge ys monomVarLe := by
        cases xs with
        | nil => simp only [List.nil_merge]
        | cons z zs =>
          apply List.cons_merge_cons_neg
          exact fun hz => h (Nat.le_trans (bound z List.mem_cons_self) (of_decide_eq_true hz))
      rw [List.cons_merge_cons_neg monomVarLe xs ys (a := x) (b := y)
        (fun e => h (of_decide_eq_true e)), hy,
        insertSortedNat, ite_eq_right h, ih]

/-- The reference inserts the entire left input into the right one.
Only the left needs sorting, even when the right input is out of order. -/
@[expose] def mergeSortedNatFast (xs ys : Monom) : Monom :=
  (sortMonomFast xs).merge ys monomVarLe

@[csimp] theorem mergeSortedNat_csimp : @mergeSortedNat = @mergeSortedNatFast := by
  funext xs ys
  have fold : mergeSortedNat xs ys = xs.foldr insertSortedNat ys := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [mergeSortedNat, ih, List.foldr_cons]
  have sorted (zs : Monom) (h : zs.Pairwise (· ≤ ·)) :
      zs.foldr insertSortedNat ys = zs.merge ys monomVarLe := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.pairwise_cons] at h
      rw [List.foldr_cons, ih h.2, mergeCons z zs ys h.1]
  rw [fold, (sortMonomFast_perm xs).symm.foldr_eq' (f := insertSortedNat)
    (fun x _ y _ => insertSortedNat_comm y x), sorted _ (sortMonomFast_sorted xs)]
  rfl

@[csimp] theorem sortMonom_csimp : @sortMonom = @sortMonomFast := by
  funext xs
  have e : sortMonom xs = mergeSortedNat xs [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [sortMonom, mergeSortedNat, ih]
  rw [e, mergeSortedNat_csimp, mergeSortedNatFast, List.merge_right]

@[expose] def monomLexLt : Monom → Monom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then monomLexLt xs ys else decide (x < y)

/-- Graded lexicographic strict order on sorted monomials. -/
@[expose] def monomLt (m₁ m₂ : Monom) : Bool :=
  if m₁.length == m₂.length then monomLexLt m₁ m₂ else decide (m₁.length < m₂.length)

@[expose] def polyEval (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMonom env m + polyEval env rest

/-- Insert `(c, m)` into a `monomLt`-canonical polynomial, combining like monomials and cancelling zeros. -/
@[expose] def insertTerm (c : Int) (m : Monom) : Poly → Poly
  | [] => if c = 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    if c = 0 then
      (c', m') :: rest
    else if m == m' then
      let s := c + c'
      if s = 0 then rest else (s, m') :: rest
    else if monomLt m m' then
      (c, m) :: (c', m') :: rest
    else
      (c', m') :: insertTerm c m rest

/-- Exact canonical sparse polynomial normalizer (sorts every monomial, combines like terms, cancels zeros). -/
@[expose] def polyNorm : Poly → Poly
  | [] => []
  | (c, m) :: rest => insertTerm c (sortMonom m) (polyNorm rest)

section SparseNormalization

attribute [local instance] lexOrd

private theorem monomLex_compare (a b : Monom) :
    monomLexLt a b = true ↔ compare a b = .lt := by
  induction a generalizing b with
  | nil => cases b <;> simp [monomLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [monomLexLt]
    | cons y ys =>
      rw [monomLexLt, List.compare_cons_cons, Ordering.then_eq_lt,
        Nat.compare_eq_lt, Nat.compare_eq_eq]
      by_cases h : x = y
      · subst y; simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_irrefl,
          false_or, true_and, ih]
      · simp [h]

private theorem monom_compare (a b : Monom) :
    monomLt a b = true ↔ compare (a.length, a) (b.length, b) = .lt := by
  change _ ↔ (compare a.length b.length).then (compare a b) = .lt
  rw [monomLt, Ordering.then_eq_lt, Nat.compare_eq_lt, Nat.compare_eq_eq]
  by_cases h : a.length = b.length <;> simp [h, monomLex_compare]

/-- Cache degrees during the stable sort. The right fold sees the smallest
remaining key first and visits just the head of each partial result. -/
@[expose] def polyNormFast (p : Poly) : Poly :=
  let rows := p.map fun t => (t.1, sortMonom t.2)
  let graded := rows.map fun t => (t.2.length, t)
  Aurora.Prelude.sparseFold (fun t => (t.1,t.2.2)) (fun t => insertTerm t.2.1 t.2.2) graded

@[csimp] theorem polyNorm_csimp : @polyNorm = @polyNormFast := by
  funext p
  let key := fun t : Int × Monom => (t.2.length, t.2)
  let ins := fun t : Int × Monom => insertTerm t.1 t.2
  let rows := p.map fun t => (t.1, sortMonom t.2)
  have spec : polyNorm p = rows.foldr ins [] := by
    unfold rows
    induction p with
    | nil => rfl
    | cons t p ih =>
      rcases t with ⟨c, m⟩
      rw [polyNorm, List.map_cons, List.foldr_cons, ih]
  have sorted := Aurora.Prelude.sparseFold_sort key (fun t => decide (t.1 = 0))
    (fun a b => (a.1 + b.1, b.2)) ins (by intros; rfl)
    (by intro a; simp only [ins, insertTerm, decide_eq_true_eq])
    (by
      rintro ⟨c,m⟩ ⟨d,n⟩ bs
      simp only [ins, insertTerm, decide_eq_true_eq, key, Std.LawfulEqOrd.compare_eq_iff_eq,
        Prod.mk.injEq, beq_iff_eq, monom_compare]
      simp only [and_iff_right_of_imp (show m = n → m.length = n.length from congrArg List.length)]) rows
  have decorate := List.map_mergeSort
    (l := rows) (r := fun a b => (compare (key a) (key b)).isLE)
    (f := fun t => (t.2.length,t))
    (s := fun a b => (compare (a.1,a.2.2) (b.1,b.2.2)).isLE) (by intros; rfl)
  rw [spec, sorted]
  have eq := congrArg (List.map Prod.snd) decorate
  simp only [List.map_map, Function.comp_def, List.map_id_fun', id_eq] at eq
  have fold := congrArg (List.foldr ins []) eq
  rw [List.foldr_map] at fold
  simp only [polyNormFast, Aurora.Prelude.sparseFold, ← Array.foldr_toList, Array.toList_mergeSort]
  exact fold

end SparseNormalization

@[expose] def polyNeg (p : Poly) : Poly :=
  p.map fun (c, m) => (-c, m)

@[expose] def polySub (p q : Poly) : Poly :=
  p ++ polyNeg q

@[expose] def polyMulTerm (c : Int) (m : Monom) (q : Poly) : Poly :=
  q.map fun (c', m') => (c * c', mergeSortedNat m m')

/-- The executable flat-map and flatten traversals use Lean's tail-recursive
array builders. Both retain the factor order used by the ring proof. -/
@[expose] def polyMul (p q : Poly) : Poly :=
  p.flatMap (fun cm => polyMulTerm cm.1 cm.2 q)

@[expose] def polyLinComb (qs gs : List Poly) : Poly :=
  (qs.zipWith polyMul gs).flatten

section RingEvaluation

variable {R : Type} (C : CommRingModel R)

/-- The canonical map from the integers, with no characteristic assumption. -/
@[expose] def natCoeff : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (natCoeff n) C.one

@[expose] def intCoeff : Int → R
  | .ofNat n => natCoeff C n
  | .negSucc n => C.neg (natCoeff C (n+1))

theorem intCoeff_succ (a : Int) : intCoeff C (a + 1) = C.add (intCoeff C a) C.one := by
  cases a with
  | ofNat => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change C.zero = C.add (C.neg (C.add C.zero C.one)) C.one
      rw [C.zero_add, C.add_left_neg]
    | succ k =>
      rw [show Int.negSucc (k+1) + 1 = Int.negSucc k from Int.negSucc_add_one_eq_neg_ofNat_iff.mpr rfl]
      change C.neg (natCoeff C (k+1)) =
        C.add (C.neg (C.add (natCoeff C (k+1)) C.one)) C.one
      rw [C.ringNeg_add_distrib, C.add_assoc, C.add_left_neg, C.add_zero]

private theorem intCoeff_add_nat (a : Int) (n : Nat) :
    intCoeff C (a + (n : Int)) = C.add (intCoeff C a) (natCoeff C n) := by
  induction n with
  | zero => rw [Int.natCast_zero, Int.add_zero, natCoeff, C.add_zero]
  | succ n ih =>
    rw [Int.natCast_succ, ← Int.add_assoc, intCoeff_succ, ih, C.add_assoc, natCoeff]

theorem intCoeff_add (a b : Int) :
    intCoeff C (a + b) = C.add (intCoeff C a) (intCoeff C b) := by
  cases b with
  | ofNat n => exact intCoeff_add_nat C a n
  | negSucc n =>
    have h := intCoeff_add_nat C (a + Int.negSucc n) (n+1)
    rw [Int.add_assoc, show Int.negSucc n = -((n+1 : Nat) : Int) from rfl,
      Int.add_left_neg, Int.add_zero] at h
    change _ = C.add (intCoeff C a) (C.neg (natCoeff C (n+1)))
    rw [h, C.add_assoc, C.add_right_neg, C.add_zero]
    rfl

theorem intCoeff_neg (a : Int) : intCoeff C (-a) = C.neg (intCoeff C a) := by
  apply C.neg_unique
  rw [← intCoeff_add, Int.add_left_neg]
  rfl

theorem intCoeff_mul (a b : Int) :
    intCoeff C (a * b) = C.mul (intCoeff C a) (intCoeff C b) := by
  have hn : ∀ n : Nat, intCoeff C (a * (n : Int)) = C.mul (intCoeff C a) (natCoeff C n) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, Int.mul_zero, natCoeff, C.mul_zero]
      rfl
    | succ n ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, intCoeff_add, ih, natCoeff,
        C.left_distrib, C.mul_one]
  cases b with
  | ofNat n => exact hn n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : Nat) : Int) from rfl, Int.mul_neg,
      intCoeff_neg, intCoeff_neg, hn, C.ringMul_neg_right]
    rfl

variable (ρ : Nat → R)

@[expose] def evalMonomInRing : Monom → R
  | [] => C.one
  | x :: xs => C.mul (ρ x) (evalMonomInRing xs)

@[expose] def evalPolyInRing : Poly → R
  | [] => C.zero
  | (c, m) :: p => C.add (C.mul (intCoeff C c) (evalMonomInRing C ρ m)) (evalPolyInRing p)

private theorem evalInsertVar (x : Nat) :
    (m : Monom) → evalMonomInRing C ρ (insertSortedNat x m) = C.mul (ρ x) (evalMonomInRing C ρ m)
  | [] => rfl
  | y :: ys => by
    unfold insertSortedNat
    split
    · rfl
    · rw [evalMonomInRing, evalInsertVar x ys, ← C.mul_assoc, C.mul_comm (ρ y) (ρ x), C.mul_assoc]
      rfl

private theorem evalMergeVars :
    (m n : Monom) → evalMonomInRing C ρ (mergeSortedNat m n) =
      C.mul (evalMonomInRing C ρ m) (evalMonomInRing C ρ n)
  | [], _ => (C.one_mul _).symm
  | x :: xs, n => by
    rw [mergeSortedNat, evalInsertVar, evalMergeVars xs n, evalMonomInRing, C.mul_assoc]

private theorem evalSortVars :
    (m : Monom) → evalMonomInRing C ρ (sortMonom m) = evalMonomInRing C ρ m
  | [] => rfl
  | x :: xs => by rw [sortMonom, evalInsertVar, evalSortVars xs, evalMonomInRing]

private theorem evalAppend :
    (p q : Poly) → evalPolyInRing C ρ (p ++ q) = C.add (evalPolyInRing C ρ p) (evalPolyInRing C ρ q)
  | [], _ => (C.zero_add _).symm
  | (_, _) :: ps, q => by
    rw [List.cons_append, evalPolyInRing, evalAppend ps q, evalPolyInRing, C.add_assoc]

private theorem evalInsertTerm (c : Int) (m : Monom) :
    (p : Poly) → evalPolyInRing C ρ (insertTerm c m p) =
      C.add (C.mul (intCoeff C c) (evalMonomInRing C ρ m)) (evalPolyInRing C ρ p)
  | [] => by
    by_cases hz : c = 0
    · subst c
      simp [insertTerm, evalPolyInRing, show intCoeff C 0 = C.zero from rfl, C.zero_mul, C.zero_add]
    · simp [insertTerm, hz, evalPolyInRing]
  | (d, n) :: ps => by
    have h0 : intCoeff C 0 = C.zero := rfl
    simp only [insertTerm, beq_iff_eq]
    split
    · subst c; rw [h0, C.zero_mul, C.zero_add]
    split
    · subst n
      simp only [evalPolyInRing, ← C.add_assoc, ← C.right_distrib, ← intCoeff_add]
      split
      · rename_i h; rw [h, h0, C.zero_mul, C.zero_add]
      · rfl
    split
    · rfl
    · rw [evalPolyInRing, evalInsertTerm c m ps, ← C.add_assoc, C.add_comm (C.mul (intCoeff C d) _),
        C.add_assoc]
      rfl

theorem evalPolyInRing_norm :
    (p : Poly) → evalPolyInRing C ρ (polyNorm p) = evalPolyInRing C ρ p
  | [] => rfl
  | (c, m) :: ps => by
    rw [polyNorm, evalInsertTerm, evalSortVars, evalPolyInRing_norm ps, evalPolyInRing]

private theorem evalNeg :
    (p : Poly) → evalPolyInRing C ρ (polyNeg p) = C.neg (evalPolyInRing C ρ p)
  | [] => C.neg_zero.symm
  | (c, m) :: ps => by
    change evalPolyInRing C ρ ((-c, m) :: polyNeg ps) = _
    rw [evalPolyInRing, intCoeff_neg, C.ringMul_neg_left, evalNeg ps, evalPolyInRing,
      C.ringNeg_add_distrib]

private theorem evalMulTerm (c : Int) (m : Monom) :
    (q : Poly) → evalPolyInRing C ρ (polyMulTerm c m q) =
      C.mul (C.mul (intCoeff C c) (evalMonomInRing C ρ m)) (evalPolyInRing C ρ q)
  | [] => (C.mul_zero _).symm
  | (d, n) :: qs => by
    change evalPolyInRing C ρ ((c*d, mergeSortedNat m n) :: polyMulTerm c m qs) = _
    simp only [evalPolyInRing, evalMulTerm c m qs, intCoeff_mul, evalMergeVars, C.left_distrib]
    rw [C.mul_four_interchange]

theorem evalPolyInRing_mul :
    (p q : Poly) → evalPolyInRing C ρ (polyMul p q) =
      C.mul (evalPolyInRing C ρ p) (evalPolyInRing C ρ q)
  | [], _ => (C.zero_mul _).symm
  | (c, m) :: ps, q => by
    change evalPolyInRing C ρ (polyMulTerm c m q ++ polyMul ps q) = _
    rw [evalAppend, evalMulTerm, evalPolyInRing_mul ps q, evalPolyInRing, C.right_distrib]

private theorem evalCombination_zero :
    (qs gs : List Poly) → (∀ g ∈ gs, evalPolyInRing C ρ g = C.zero) →
    evalPolyInRing C ρ (polyLinComb qs gs) = C.zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | q :: qs, g :: gs, h => by
    change evalPolyInRing C ρ (polyMul q g ++ polyLinComb qs gs) = _
    rw [evalAppend, evalPolyInRing_mul, h g (.head _), C.mul_zero, C.zero_add]
    exact evalCombination_zero qs gs (fun x hx => h x (.tail _ hx))

end RingEvaluation

open Aurora.Proof.MBP (intRingModel)

private theorem intCoeff_int (z : Int) : intCoeff intRingModel z = z := by
  have hn : ∀ n : Nat, natCoeff intRingModel n = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [natCoeff, ih, Int.natCast_succ]; rfl
  cases z with
  | ofNat n => exact hn n
  | negSucc n => rw [intCoeff, hn]; rfl

private theorem evalMonom_int (ρ : Nat → Int) :
    (m : Monom) → evalMonomInRing intRingModel ρ m = evalMonom ρ m
  | [] => rfl
  | x :: xs => by rw [evalMonomInRing, evalMonom_int ρ xs]; rfl

/-- The universal semantics specializes to the original fast integer evaluator. -/
theorem evalPolyInRing_int (ρ : Nat → Int) :
    (p : Poly) → evalPolyInRing intRingModel ρ p = polyEval ρ p
  | [] => rfl
  | (c, m) :: ps => by
    rw [evalPolyInRing, intCoeff_int, evalMonom_int, evalPolyInRing_int ρ ps]
    rfl

theorem polyEval_polyNorm (env : Nat → Int) (p : Poly) :
    polyEval env (polyNorm p) = polyEval env p := by
  rw [← evalPolyInRing_int, evalPolyInRing_norm, evalPolyInRing_int]

theorem polyEval_polyMul (env : Nat → Int) (p q : Poly) :
    polyEval env (polyMul p q) = polyEval env p * polyEval env q := by
  rw [← evalPolyInRing_int, evalPolyInRing_mul, evalPolyInRing_int, evalPolyInRing_int]
  rfl

@[expose] public section
structure GrobnerClaim where
  claimId : Nat
  gens    : List Poly
  target  : Poly
  deriving DecidableEq, Repr

structure GrobnerCert where
  claimId   : Nat
  cofactors : List Poly
  deriving DecidableEq, Repr
end

inductive GrobnerErr where
  | claimIdMismatch
  | lengthMismatch
  | budgetExceeded
  | nonzeroRemainder
  deriving DecidableEq, Repr

/-- One unit per coefficient and per variable occurrence, before cancellation. -/
@[expose] def polyTermWork (p : Poly) : Nat :=
  p.foldl (fun n term => n + 1 + term.2.length) 0

/-- Charge each pair, both inputs and their Cartesian product. Even an
empty factor leaves the cost of reading its partner. No expansion is built. -/
@[expose] def grobnerWork (gens cofactors : List Poly) : Nat :=
  go gens cofactors 0
where
  go : List Poly → List Poly → Nat → Nat
    | g :: gs, q :: qs, n => go gs qs (n + (1 + polyTermWork g) * (1 + polyTermWork q))
    | [], ps, n | ps, [], n => ps.foldl (fun k p => k + 1 + polyTermWork p) n

/-- The target also goes through normalization, even for an empty ideal. -/
@[expose] def grobnerCheckWork (claim : GrobnerClaim) (cert : GrobnerCert) : Nat :=
  grobnerWork claim.gens cert.cofactors + polyTermWork claim.target

/-- Total multivariate polynomial ideal-membership cofactor checker. -/
@[expose] def checkGrobner (_ : ExecModel) (budget : Nat) (claim : GrobnerClaim) (cert : GrobnerCert) :
    JudgeVerdict GrobnerErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if cert.cofactors.length != claim.gens.length then
    .refused .lengthMismatch
  else if !(decide (grobnerCheckWork claim cert ≤ budget)) then
    .refused .budgetExceeded
  else
    let rem := polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens))
    if rem.isEmpty then .ok else .refused .nonzeroRemainder

theorem checkGrobner_budget (m : ExecModel) (b : Nat) (claim : GrobnerClaim) (cert : GrobnerCert)
    (h : checkGrobner m b claim cert = .ok) : grobnerCheckWork claim cert ≤ b := by
  unfold checkGrobner at h
  split at h
  · cases h
  split at h
  · cases h
  cases he : decide (grobnerCheckWork claim cert ≤ b) with
  | false => rw [he] at h; cases h
  | true => exact of_decide_eq_true he

/-- **Gröbner Ideal-Membership Soundness (`checkGrobner_sound`):**
If `checkGrobner` accepts `(claim, cert)`, then `claim.target` vanishes at every common zero of
the ideal generators `claim.gens` over each commutative ring, in any characteristic. -/
theorem checkGrobner_sound (m : ExecModel) (b : Nat) (claim : GrobnerClaim) (cert : GrobnerCert)
    (hOk : checkGrobner m b claim cert = .ok) :
    ∀ {R : Type} (C : CommRingModel R) (ρ : Nat → R),
      (∀ g ∈ claim.gens, evalPolyInRing C ρ g = C.zero) → evalPolyInRing C ρ claim.target = C.zero := by
  unfold checkGrobner at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hLen : (cert.cofactors.length != claim.gens.length) with
    | true => rw [hLen] at hOk; cases hOk
    | false =>
      rw [hLen] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hBud : decide (grobnerCheckWork claim cert ≤ b) with
      | false => rw [hBud] at hOk; cases hOk
      | true =>
        rw [hBud] at hOk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hRem : (polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens))).isEmpty with
        | false => rw [hRem] at hOk; cases hOk
        | true =>
          intro R C ρ hGens
          have hNormNil : polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens)) = [] :=
            List.isEmpty_iff.mp hRem
          have hEvalZero : evalPolyInRing C ρ
              (polySub claim.target (polyLinComb cert.cofactors claim.gens)) = C.zero := by
            rw [← evalPolyInRing_norm C ρ, hNormNil]; rfl
          rw [polySub, evalAppend, evalNeg,
            evalCombination_zero C ρ cert.cofactors claim.gens hGens, C.neg_zero, C.add_zero] at hEvalZero
          exact hEvalZero

/-- Multivariate ideal witness: $x_0^2 - 1 = (x_0 + x_1)(x_0 - x_1) + (x_1 + 1)(x_1 - 1) \in \langle x_0 - x_1, x_1 - 1 \rangle$. -/
@[expose] def sampleGrobnerClaim : GrobnerClaim :=
  { claimId := 1
    gens    := [[(1, [0]), (-1, [1])], [(1, [1]), (-1, [])]]
    target  := [(1, [0, 0]), (-1, [])] }

@[expose] def sampleGrobnerCert : GrobnerCert :=
  { claimId   := 1
    cofactors := [[(1, [0]), (1, [1])], [(1, [1]), (1, [])]] }

@[expose] def changedGrobner : GrobnerClaim :=
  { claimId := 1, gens := sampleGrobnerClaim.gens, target := [(1, [0, 0]), (1, [])] }

theorem grobner_same_id_refused (m : ExecModel) (b : Nat) :
    checkGrobner m b changedGrobner sampleGrobnerCert ≠ .ok := by
  unfold checkGrobner
  cases decide (grobnerCheckWork changedGrobner sampleGrobnerCert ≤ b) <;> intro h <;> cases h

/-- **Registered Reflective `JudgeSpec` (iii): `grobnerIdealJudgeSpec` (`R_grobner`).** -/
@[expose] def grobnerIdealJudgeSpec : JudgeSpec GrobnerClaim GrobnerCert GrobnerErr :=
  registerKernelJudge (checkGrobner .kernelOnly)
    (fun claim =>
      ∀ {R : Type} (C : CommRingModel R) (ρ : Nat → R),
        (∀ g ∈ claim.gens, evalPolyInRing C ρ g = C.zero) → evalPolyInRing C ρ claim.target = C.zero)
    (checkGrobner_sound .kernelOnly)
    (by
      intro b₁ b₂ claim cert hLe hOk
      have hB1 := checkGrobner_budget .kernelOnly b₁ claim cert hOk
      have hB2 := Nat.le_trans hB1 hLe
      simp only [checkGrobner, hB1, hB2, decide_true] at hOk ⊢
      exact hOk)
    sampleGrobnerClaim changedGrobner sampleGrobnerCert 45 .nonzeroRemainder
    rfl rfl (grobner_same_id_refused .kernelOnly)

/-- The single cofactor in (x + 1)x = x² + x costs more than one tick. -/
theorem grobnerCheck_large_cofactor_insufficient_fuel_rejected :
    let c : GrobnerClaim := ⟨1, [[(1, [0])]], [(1, [0, 0]), (1, [0])]⟩
    let p : GrobnerCert := ⟨1, [[(1, [0]), (1, [])]]⟩
    grobnerIdealJudgeSpec.check .kernelOnly 1 c p = .refused .budgetExceeded ∧
    grobnerIdealJudgeSpec.check .kernelOnly 16 c p = .refused .budgetExceeded ∧
    grobnerIdealJudgeSpec.check .kernelOnly 17 c p = .ok :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. Reflective `CertCut` Judge (iv): `ccEqSatJudgeSpec` (`R_cc`) -/

/-- First-order algebraic model for `Aurora.Core.Judge.GroundTerm`. -/
structure GroundModel where
  carrier : Type
  interp  : Nat → List carrier → carrier

mutual
  @[expose] def GroundModel.eval (M : GroundModel) : GroundTerm → M.carrier
    | .sym tag args => M.interp tag (M.evalList args)

  @[expose] def GroundModel.evalList (M : GroundModel) : List GroundTerm → List M.carrier
    | [] => []
    | t :: ts => M.eval t :: M.evalList ts
end

/-- Semantic satisfaction of a list of ground equational hypotheses in model `M`. -/
@[expose] def GroundModel.SatHyps (M : GroundModel) (eqs : List (GroundTerm × GroundTerm)) : Prop :=
  ∀ p, p ∈ eqs → M.eval p.1 = M.eval p.2

/-- Concrete model over `Nat` interpreting `sym tag args` as `tag + sum(args)`. -/
@[expose] def sampleNatGroundModel : GroundModel where
  carrier := Nat
  interp  := fun tag args => args.foldl (· + ·) tag

/-- Closed non-empty witness for `GroundModel.SatHyps`. -/
theorem groundModel_satHyps_witness :
    sampleNatGroundModel.SatHyps
      [(GroundTerm.sym 1 [GroundTerm.sym 2 []], GroundTerm.sym 2 [GroundTerm.sym 1 []])] := by
  intro p hMem
  cases List.mem_singleton.mp hMem
  rfl

@[expose] public section
structure CcClaim where
  claimId : Nat
  hyps    : List (GroundTerm × GroundTerm)
  lhs     : GroundTerm
  rhs     : GroundTerm
  deriving DecidableEq, Repr

/-- Proof-DAG node for congruence-closure / E-graph equality saturation (`R_cc`). -/
inductive CcStep where
  | hyp     (hypIdx : Nat)
  | refl    (t : GroundTerm)
  | symm    (subIdx : Nat)
  | trans   (leftIdx rightIdx : Nat)
  | congSym (tag : Nat) (argStepIdxs : List Nat)
  deriving DecidableEq, Repr

structure CcCert where
  claimId : Nat
  dag     : List CcStep
  rootIdx : Nat
  deriving DecidableEq, Repr
end

inductive CcErr where
  | claimIdMismatch
  | budgetExceeded
  | dagCheckFailed
  | conclusionMismatch
  deriving DecidableEq, Repr

@[expose] def checkCcArgs (checkOne : Nat → Option (GroundTerm × GroundTerm)) :
    List Nat → Option (List GroundTerm × List GroundTerm)
  | [] => some ([], [])
  | idx :: rest =>
    match checkOne idx, checkCcArgs checkOne rest with
    | some (a, b), some (as, bs) => some (a :: as, b :: bs)
    | _, _ => none

/-- Replay a single proof node against its actual dependency resolver. -/
@[expose] def CcStep.replay (hyps : List (GroundTerm × GroundTerm))
    (resolve : Nat → Option (GroundTerm × GroundTerm)) :
    CcStep → Option (GroundTerm × GroundTerm)
  | .hyp hIdx => nthStep? hyps hIdx
  | .refl t => some (t, t)
  | .symm subIdx =>
    match resolve subIdx with
    | some (a, b) => some (b, a)
    | none => none
  | .trans lIdx rIdx =>
    match resolve lIdx, resolve rIdx with
    | some (a, b₁), some (b₂, c) =>
      if groundTermEq b₁ b₂ then some (a, c) else none
    | _, _ => none
  | .congSym tag argIdxs =>
    match checkCcArgs resolve argIdxs with
    | some (as, bs) => some (.sym tag as, .sym tag bs)
    | none => none

/-- Structural replay for the bounded checker below. Its argument limits depth only.
Use `checkCcDag` for a total work budget. -/
@[expose] def replayCcDag (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep) :
    Nat → Nat → Option (GroundTerm × GroundTerm)
  | 0, _ => none
  | fuel + 1, idx =>
    match nthStep? dag idx with
    | none => none
    | some step => step.replay hyps (replayCcDag hyps dag fuel)

private theorem mem_of_nthStep {α : Type} :
    (xs : List α) → (i : Nat) → {x : α} → nthStep? xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by injection h with hx; subst hx; exact .head _
  | _ :: xs, i + 1, _, h => .tail _ (mem_of_nthStep xs i h)

private theorem checkCcArgs_sound (M : GroundModel)
    (checkOne : Nat → Option (GroundTerm × GroundTerm))
    (ih : ∀ idx a b, checkOne idx = some (a, b) → M.eval a = M.eval b) :
    (idxs : List Nat) → {as bs : List GroundTerm} →
    checkCcArgs checkOne idxs = some (as, bs) →
    M.evalList as = M.evalList bs
  | [], _, _, h => by
    injection h with hp; injection hp with h1 h2; subst h1; subst h2; rfl
  | idx :: rest, _, _, h => by
    unfold checkCcArgs at h
    cases hH : checkOne idx with
    | none => rw [hH] at h; cases h
    | some pH =>
      rcases pH with ⟨a, b⟩
      rw [hH] at h
      cases hT : checkCcArgs checkOne rest with
      | none => rw [hT] at h; cases h
      | some pT =>
        rcases pT with ⟨as, bs⟩
        rw [hT] at h
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        simp only [GroundModel.evalList, ih idx a b hH, checkCcArgs_sound M checkOne ih rest hT]

/-- A step is sound whenever the hypotheses hold and each successful dependency
lookup returns a true equation. This is independent of the DAG traversal strategy. -/
theorem CcStep.replay_sound (step : CcStep) (M : GroundModel)
    (hyps : List (GroundTerm × GroundTerm)) (hHyps : M.SatHyps hyps)
    (resolve : Nat → Option (GroundTerm × GroundTerm))
    (ih : ∀ i x y, resolve i = some (x, y) → M.eval x = M.eval y)
    {a b : GroundTerm} (h : step.replay hyps resolve = some (a, b)) :
    M.eval a = M.eval b := by
  cases step with
  | hyp hIdx => exact hHyps (a, b) (mem_of_nthStep hyps hIdx h)
  | refl t =>
    injection h with hp
    injection hp with h1 h2
    subst h1
    subst h2
    rfl
  | symm subIdx =>
    rw [CcStep.replay] at h
    cases hSub : resolve subIdx with
    | none => rw [hSub] at h; cases h
    | some p =>
      rcases p with ⟨x, y⟩
      rw [hSub] at h
      injection h with hp; injection hp with h1 h2; subst h1; subst h2
      exact (ih subIdx x y hSub).symm
  | trans lIdx rIdx =>
    rw [CcStep.replay] at h
    cases hL : resolve lIdx with
    | none => rw [hL] at h; cases h
    | some pL =>
      rcases pL with ⟨x, y₁⟩
      rw [hL] at h
      cases hR : resolve rIdx with
      | none => rw [hR] at h; cases h
      | some pR =>
        rcases pR with ⟨y₂, z⟩
        rw [hR] at h
        dsimp only at h
        cases hEq : groundTermEq y₁ y₂ with
        | false => rw [hEq] at h; cases h
        | true =>
          rw [hEq] at h
          simp only [↓reduceIte] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          have hy : y₁ = y₂ := eq_of_groundTermEq hEq
          subst hy
          exact (ih lIdx _ _ hL).trans (ih rIdx _ _ hR)
  | congSym tag argIdxs =>
    rw [CcStep.replay] at h
    cases hA : checkCcArgs resolve argIdxs with
    | none => rw [hA] at h; cases h
    | some pA =>
      rcases pA with ⟨as, bs⟩
      rw [hA] at h
      injection h with hp; injection hp with h1 h2; subst h1; subst h2
      simp only [GroundModel.eval]
      exact congrArg (M.interp tag) (checkCcArgs_sound M resolve ih argIdxs hA)

/-- **Congruence-Closure DAG Soundness (`replayCcDag_sound`):**
Every equation derived by `replayCcDag` holds in every first-order `GroundModel` satisfying `hyps`. -/
private theorem replayCcDag_sound (M : GroundModel) (hyps : List (GroundTerm × GroundTerm))
    (hHyps : M.SatHyps hyps) (dag : List CcStep) :
    (budget idx : Nat) → {a b : GroundTerm} →
    replayCcDag hyps dag budget idx = some (a, b) →
    M.eval a = M.eval b
  | 0, _, _, _, h => by cases h
  | fuel + 1, idx, a, b, h => by
    unfold replayCcDag at h
    cases hStep : nthStep? dag idx with
    | none => rw [hStep] at h; cases h
    | some step =>
      rw [hStep] at h
      exact step.replay_sound M hyps hHyps (replayCcDag hyps dag fuel)
        (fun i _ _ hi => replayCcDag_sound M hyps hHyps dag fuel i hi) h

mutual
  @[expose] def groundScan : GroundTerm → WorkScan
    | .sym _ args => .tick fun _ => groundListScan args

  @[expose] def groundListScan : List GroundTerm → WorkScan
    | [] => .done
    | t :: ts => (groundScan t).seq fun _ => groundListScan ts
end

/-- Charge the unfolding before materializing any equations. Both branches
draw from one counter. Each visited reference costs at least one tick,
including repeated references. The depth cap makes cycles fail replay. -/
@[expose] def ccVisit (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep) :
    Nat → Nat → WorkScan
  | 0, _ => .done
  | d+1, i => .tick fun _ =>
    match nthStep? dag i with
    | none => .done
    | some (.hyp j) =>
      match nthStep? hyps j with
      | none => .done
      | some (x,y) => (groundScan x).seq fun _ => groundScan y
    | some (.refl t) => groundScan t
    | some (.symm j) => ccVisit hyps dag d j
    | some (.trans j k) => (ccVisit hyps dag d j).seq fun _ => ccVisit hyps dag d k
    | some (.congSym _ js) => .cells (ccVisit hyps dag d) js

/-- Bound table lookups first, then the complete root traversal. A replay
does at most b lookups of length ≤ b and compares terms of size O(b). -/
@[expose] def ccWork (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep)
    (idx : Nat) : WorkScan :=
  (WorkScan.cells (fun _ => .done) hyps).seq fun _ =>
    (WorkScan.cells (fun _ => .done) dag).seq fun _ => ccVisit hyps dag dag.length idx

@[expose] def checkCcDag (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep)
    (budget idx : Nat) : Option (GroundTerm × GroundTerm) :=
  if (ccWork hyps dag idx).fits budget then replayCcDag hyps dag dag.length idx else none

theorem checkCcDag_sound (M : GroundModel) (hyps : List (GroundTerm × GroundTerm))
    (hHyps : M.SatHyps hyps) (dag : List CcStep) (budget idx : Nat) {a b : GroundTerm}
    (h : checkCcDag hyps dag budget idx = some (a,b)) : M.eval a = M.eval b := by
  unfold checkCcDag at h
  split at h
  · exact replayCcDag_sound M hyps hHyps dag dag.length idx h
  · cases h

theorem checkCcDag_mono_budget (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep)
    (b₁ b₂ : Nat) (le : b₁ ≤ b₂) (idx : Nat) {p : GroundTerm × GroundTerm}
    (h : checkCcDag hyps dag b₁ idx = some p) : checkCcDag hyps dag b₂ idx = some p := by
  unfold checkCcDag at h ⊢
  split at h
  · rename_i hFits
    simp only [WorkScan.fits_mono hFits le, ↓reduceIte]
    exact h
  · cases h

@[expose] def checkCc (_ : ExecModel) (budget : Nat) (claim : CcClaim) (cert : CcCert) :
    JudgeVerdict CcErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else
    match checkCcDag claim.hyps cert.dag budget cert.rootIdx with
    | none => .refused (if (ccWork claim.hyps cert.dag cert.rootIdx).fits budget then
        .dagCheckFailed else .budgetExceeded)
    | some (a, b) =>
      if groundTermEq a claim.lhs && groundTermEq b claim.rhs then .ok
      else .refused .conclusionMismatch

@[expose] def sampleCcClaim : CcClaim :=
  let a := GroundTerm.sym 1 []
  let b := GroundTerm.sym 2 []
  { claimId := 1, hyps := [(a, b)], lhs := .sym 10 [b], rhs := .sym 10 [a] }

@[expose] def sampleCcCert : CcCert :=
  { claimId := 1
    dag     := [.hyp 0, .symm 0, .congSym 10 [1]]
    rootIdx := 2 }

@[expose] def changedCc : CcClaim :=
  let b := GroundTerm.sym 2 []
  { claimId := 1, hyps := sampleCcClaim.hyps, lhs := sampleCcClaim.lhs, rhs := .sym 10 [b] }

theorem cc_same_id_refused (m : ExecModel) (b : Nat) :
    checkCc m b changedCc sampleCcCert ≠ .ok := by
  unfold checkCc checkCcDag
  cases (ccWork changedCc.hyps sampleCcCert.dag sampleCcCert.rootIdx).fits b <;>
    intro h <;> cases h

theorem cc_shared_budget_witness :
    let c : CcCert := ⟨1, [.refl (.sym 1 []), .trans 0 0, .trans 1 1], 2⟩
    let a : CcClaim := ⟨1, [], .sym 1 [], .sym 1 []⟩
    checkCc .kernelOnly 13 a c = .refused .budgetExceeded ∧ checkCc .kernelOnly 14 a c = .ok :=
  ⟨rfl, rfl⟩

/-- **Registered Reflective `JudgeSpec` (iv): `ccEqSatJudgeSpec` (`R_cc`).** -/
@[expose] def ccEqSatJudgeSpec : JudgeSpec CcClaim CcCert CcErr :=
  registerKernelJudge (checkCc .kernelOnly)
    (fun claim => ∀ M : GroundModel, M.SatHyps claim.hyps → M.eval claim.lhs = M.eval claim.rhs)
    (by
      intro b claim cert hOk M hSat
      unfold checkCc at hOk
      cases hId : (cert.claimId != claim.claimId) with
      | true => rw [hId] at hOk; cases hOk
      | false =>
        rw [hId] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        cases hChk : checkCcDag claim.hyps cert.dag b cert.rootIdx with
        | none => rw [hChk] at hOk; cases hOk
        | some p =>
          rcases p with ⟨a, c⟩
          rw [hChk] at hOk
          dsimp only at hOk
          cases hEq : (groundTermEq a claim.lhs && groundTermEq c claim.rhs) with
          | false => rw [hEq] at hOk; cases hOk
          | true =>
            simp only [Bool.and_eq_true] at hEq
            rw [← eq_of_groundTermEq hEq.1, ← eq_of_groundTermEq hEq.2]
            exact checkCcDag_sound M claim.hyps hSat cert.dag b cert.rootIdx hChk)
    (by
      intro b₁ b₂ claim cert hLe hOk
      unfold checkCc at hOk ⊢
      cases hId : (cert.claimId != claim.claimId) with
      | true => rw [hId] at hOk; cases hOk
      | false =>
        rw [hId] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hChk : checkCcDag claim.hyps cert.dag b₁ cert.rootIdx with
        | none => rw [hChk] at hOk; cases hOk
        | some p =>
          rw [hChk] at hOk
          rw [checkCcDag_mono_budget claim.hyps cert.dag b₁ b₂ hLe cert.rootIdx hChk]
          exact hOk)
    sampleCcClaim changedCc sampleCcCert 10 .conclusionMismatch
    rfl rfl (cc_same_id_refused .kernelOnly)

@[expose] public section
/-- Unified reflective `CertCut` payload dispatched by `aurorac-micro` and `ZkAurora` regions `r6..r9`. -/
inductive CertCutPayload where
  | lrat    (claim : LratClaim) (cert : LratCert)
  | farkas  (claim : FarkasClaim) (cert : FarkasCert)
  | grobner (claim : GrobnerClaim) (cert : GrobnerCert)
  | cc      (claim : CcClaim) (cert : CcCert)
  deriving DecidableEq, Repr
end

/-- Exact semantic meaning of a dispatched `CertCutPayload`. -/
@[expose] def CertCutMeaning : CertCutPayload → Prop
  | .lrat claim _    => lratRupJudgeSpec.Meaning claim
  | .farkas claim _  => farkasJudgeSpec.Meaning claim
  | .grobner claim _ => grobnerIdealJudgeSpec.Meaning claim
  | .cc claim _      => ccEqSatJudgeSpec.Meaning claim

/-- Exposed Boolean test for `JudgeVerdict.ok` (avoids cross-module `DecidableEq` opacity). -/
@[expose] def isJudgeOk {Err : Type} : JudgeVerdict Err → Bool
  | .ok => true
  | .refused _ => false

private theorem eq_ok_of_isJudgeOk {Err : Type} :
    {v : JudgeVerdict Err} → isJudgeOk v = true → v = .ok
  | .ok, _ => rfl
  | .refused _, h => by cases h

/-- Dispatch a `CertCutPayload` to its registered `JudgeSpec` checker. -/
@[expose] def checkCertCutPayload (m : ExecModel) (budget : Nat) : CertCutPayload → Bool
  | .lrat claim cert    => isJudgeOk (checkLrat m budget claim cert)
  | .farkas claim cert  => isJudgeOk (checkFarkas m budget claim cert)
  | .grobner claim cert => isJudgeOk (checkGrobner m budget claim cert)
  | .cc claim cert      => isJudgeOk (checkCc m budget claim cert)

theorem checkCertCutPayload_sound (m : ExecModel) (budget : Nat) (payload : CertCutPayload)
    (hOk : checkCertCutPayload m budget payload = true) :
    CertCutMeaning payload := by
  cases payload with
  | lrat claim cert =>
    exact lratRupJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | farkas claim cert =>
    exact farkasJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | grobner claim cert =>
    exact grobnerIdealJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | cc claim cert =>
    exact ccEqSatJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)

end Aurora.Lithium
