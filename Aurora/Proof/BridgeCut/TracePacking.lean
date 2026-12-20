module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore.StateRestorationAndSumcheck
public import Aurora.Proof.LatticeBackends.FiniteSums

public section

namespace Aurora.Proof.BridgeCut

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## 1. Finite Sums (Reusing `Aurora.Proof.MBP.finSum`) & XOR Folds -/

/-- Structural XOR fold over `Fin n → Bool`. -/
@[expose] def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (headFin f) (finXor (tailFin f))

theorem finSum_zero {R : Type} (C : CommRingModel R) :
    {n : Nat} → finSum C (fun _ : Fin n => C.zero) = C.zero :=
  fun {n} => Aurora.Proof.LatticeBackends.finSum_zero C n

theorem finSum_mul {R : Type} (C : CommRingModel R) (c : R) :
    {n : Nat} → (f : Fin n → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c) :=
  fun {n} => Aurora.Proof.LatticeBackends.finSum_mul_right C c (w := n)

theorem finSum_swap {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j)) :=
  fun {m n} => Aurora.Proof.LatticeBackends.finSum_swap C (m := m) (n := n)

private theorem finXor_false : {n : Nat} → finXor (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by
    unfold finXor headFin tailFin
    rw [finXor_false (n := n)]
    rfl

private theorem finXor_single :
    {n : Nat} → (k : Fin n) → (g : Fin n → Bool) →
      finXor (fun j => if j == k then g j else false) = g k
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, g => by
    unfold finXor headFin tailFin
    have hEq0 : (⟨0, Nat.zero_lt_succ n⟩ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = true := rfl
    have hTail : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) =
        (fun _ : Fin n => false) := by
      funext j
      simp [BEq.beq]
    simp only [hEq0, ↓reduceIte, hTail, finXor_false, Bool.xor_false]
  | n + 1, ⟨k' + 1, hk⟩, g => by
    unfold finXor headFin tailFin
    have hNe0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩) = false := by
      simp [BEq.beq]
    have hTail : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) =
        (fun j : Fin n =>
          if j == ⟨k', Nat.lt_of_succ_lt_succ hk⟩
          then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) := by
      funext j
      have hBeq : ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩) =
          (j == ⟨k', Nat.lt_of_succ_lt_succ hk⟩) := by
        simp only [BEq.beq]
        by_cases h : j.val = k'
        · have hFin : j = ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := Fin.ext h
          simp [hFin]
        · have hFin : j ≠ ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := fun e => h (congrArg Fin.val e)
          simp [h, hFin]
      rw [hBeq]
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, hTail]
    exact finXor_single ⟨k', Nat.lt_of_succ_lt_succ hk⟩ (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-! ## 3. Frigo–Shelat Dual-Basis Trace Bit-Plucking (`dualBasis_bit_pluck_exact`) -/

/-- Characteristic-2 dual-basis trace bridge enabling zero-gate bit-plucking and linear bit claims. -/
structure DualBasisBridge (E : Type) (m : Nat) where
  C       : CommRingModel E
  char2   : ∀ x : E, C.add x x = C.zero
  tr      : E → Bool
  tr_zero : tr C.zero = false
  tr_add  : ∀ x y : E, tr (C.add x y) = xor (tr x) (tr y)
  primal  : Fin m → E
  dual    : Fin m → E
  /-- Use decidable equality on indices so the data does not depend on an order package. -/
  biorthVal : ∀ j k : Fin m, tr (C.mul (primal j) (dual k)) = decide (j.val = k.val)

/-- Public Boolean formulation of the Kronecker pairing. -/
theorem DualBasisBridge.biorth {E : Type} {m : Nat} (self : DualBasisBridge E m) (j k : Fin m) :
    self.tr (self.C.mul (self.primal j) (self.dual k)) = (j == k) :=
  self.biorthVal j k

/-- Pack `m` bits `bs : Fin m → Bool` into one extension element `∑_j bs(j) · primal(j)`. -/
@[expose] def packBits {E : Type} {m : Nat} (B : DualBasisBridge E m) (bs : Fin m → Bool) : E :=
  finSum B.C (fun j => if bs j then B.primal j else B.C.zero)

/-- Dual linear-combination mask `∑_{k : coeffs k} dual(k)` for testing an $\mathbb{F}_2$-linear
relation on packed bits in a single field multiplication + trace. -/
@[expose] def dualMask {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs : Fin m → Bool) : E :=
  finSum B.C (fun k => if coeffs k then B.dual k else B.C.zero)

/-- $\mathbb{F}_2$-linear combination `∑_{k < m} coeffs(k) · bs(k)` over `Bool`. -/
@[expose] def linearBitEval {m : Nat} (coeffs bs : Fin m → Bool) : Bool :=
  finXor (fun k => coeffs k && bs k)

private theorem tr_finSum {E : Type} {m : Nat} (B : DualBasisBridge E m) :
    {n : Nat} → (f : Fin n → E) → B.tr (finSum B.C f) = finXor (fun i => B.tr (f i))
  | 0, _ => B.tr_zero
  | _ + 1, f => by
    unfold finSum finXor
    rw [B.tr_add, tr_finSum B (tailFin f)]
    rfl

/-- **Frigo–Shelat Dual-Basis Bit-Plucking (`dualBasis_bit_pluck_exact`):**
Multiplying `packBits B bs` by `B.dual k` and applying `B.tr` extracts exact bit `bs k` with
**zero bit-constraint gates**. -/
theorem dualBasis_bit_pluck_exact {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (bs : Fin m → Bool) (k : Fin m) :
    B.tr (B.C.mul (packBits B bs) (B.dual k)) = bs k := by
  unfold packBits
  rw [finSum_mul B.C (B.dual k), tr_finSum B]
  have hTerm :
      (fun j : Fin m => B.tr (B.C.mul (if bs j then B.primal j else B.C.zero) (B.dual k))) =
      (fun j : Fin m => if j == k then bs j else false) := by
    funext j
    cases hbj : bs j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, B.C.zero_mul, B.tr_zero]
      split <;> rfl
    | true =>
      simp only [↓reduceIte, B.biorth j k]
      cases hjk : (j == k) <;> rfl
  rw [hTerm]
  exact finXor_single k bs

/-- Single-multiplication evaluation of an arbitrary $\mathbb{F}_2$-linear bit relation via `dualMask`. -/
theorem dualBasis_linear_trace_exact {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs bs : Fin m → Bool) :
    B.tr (B.C.mul (packBits B bs) (dualMask B coeffs)) = linearBitEval coeffs bs := by
  unfold dualMask linearBitEval
  rw [mul_finSum B.C (packBits B bs), tr_finSum B]
  congr 1
  funext k
  cases hck : coeffs k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, B.C.mul_zero, B.tr_zero, Bool.false_and]
  | true =>
    simp only [↓reduceIte, Bool.true_and, dualBasis_bit_pluck_exact B bs k]

/-- **Dual-Basis Linear Bit-Claim Characterization (`dualBasis_linear_bitClaim_iff_traceZero`):**
A bit-linear relation `∑_{k < m} coeffs(k) · bs(k) = rhsBit` over $\mathbb{F}_2$ holds iff
`B.tr (packBits B bs * dualMask B coeffs) == rhsBit` (equivalently XOR with `rhsBit` is `false`). -/
theorem dualBasis_linear_bitClaim_iff_traceZero {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs bs : Fin m → Bool) (rhsBit : Bool) :
    linearBitEval coeffs bs = rhsBit ↔
      (B.tr (B.C.mul (packBits B bs) (dualMask B coeffs)) == rhsBit) = true := by
  rw [dualBasis_linear_trace_exact B coeffs bs]
  cases linearBitEval coeffs bs <;> cases rhsBit <;> decide

/-- Concrete closed `DualBasisBridge` on `GF2_64` (`m = 4`) using MSB bit-coordinate linear trace
`x ↦ x.val.getLsbD 63`, primal monomials `1, X, X^2, X^3`, and dual basis `X^63, X^62, X^61, X^60`. -/
@[expose] def gf2_64_dualBasis4 : DualBasisBridge GF2_64 4 where
  C       := GF2_64.ringModel
  char2   := GF2_64.char2_add_self
  tr      := fun x => x.val.getLsbD 63
  tr_zero := rfl
  tr_add  := fun x y => by
    cases x; cases y
    change (BitVec.xor _ _).getLsbD 63 = xor _ _
    simp
  primal  := fun j => ⟨1#64 <<< j.val⟩
  dual    := fun k => ⟨1#64 <<< (63 - k.val)⟩
  biorthVal := by decide

/-- Closed concrete witness exercising `dualBasis_bit_pluck_exact` and
`dualBasis_linear_bitClaim_iff_traceZero` on `GF2_64`. -/
theorem gf2_64_dualBasis4_witness :
    let bs : Fin 4 → Bool := fun k => decide (k.val = 0 ∨ k.val = 2)
    let coeffs : Fin 4 → Bool := fun k => decide (k.val = 0 ∨ k.val = 1 ∨ k.val = 2)
    gf2_64_dualBasis4.tr (GF2_64.mul (packBits gf2_64_dualBasis4 bs)
      (gf2_64_dualBasis4.dual ⟨2, by decide⟩)) = true ∧
    (gf2_64_dualBasis4.tr (GF2_64.mul (packBits gf2_64_dualBasis4 bs)
      (dualMask gf2_64_dualBasis4 coeffs)) == false) = true := by
  constructor
  · exact dualBasis_bit_pluck_exact gf2_64_dualBasis4 _ ⟨2, by decide⟩
  · exact (dualBasis_linear_bitClaim_iff_traceZero gf2_64_dualBasis4 _ _ false).mp (by decide)

/-! ### Full trace bases and finite binary fields

The four-bit projection above only spans a subspace. Soundness for an arbitrary
committed field element requires reconstruction on the entire carrier. -/

open Aurora.Proof.FoldCore (hilbert90Mask hilbert90_char2_one_square_collapse char2_frobenius_add)

section TraceCoordinates

variable {F : Type} {m : Nat} (B : DualBasisBridge F m)

@[expose] def traceBits (x : F) : Fin m → Bool :=
  fun k => B.tr (B.C.mul x (B.dual k))

/-- Lemmas 2.2 and 3.2. All coordinates vanish only on zero. -/
theorem dualBasis_trace_nondegenerate
    (spans : ∀ x, packBits B (traceBits B x) = x) (z : F)
    (hz : ∀ k, traceBits B z k = false) : z = B.C.zero := by
  calc
    z = packBits B (traceBits B z) := (spans z).symm
    _ = B.C.zero := by
      simp only [packBits, hz, Bool.false_eq_true, ↓reduceIte, finSum_zero]

theorem dualBasis_nonzero_coordinate
    (spans : ∀ x, packBits B (traceBits B x) = x) (z : F) (hz : z ≠ B.C.zero) :
    ∃ k, traceBits B z k = true := by
  apply Decidable.byContradiction
  intro hn
  apply hz
  apply dualBasis_trace_nondegenerate B spans
  intro k
  cases h : traceBits B z k with
  | false => rfl
  | true => exact False.elim (hn ⟨k, h⟩)

end TraceCoordinates

/-- A finite domain in characteristic two with a full trace basis.
The field operations used below only require cancellation of nonzero factors. -/
structure FiniteChar2FieldModel (F : Type) [DecidableEq F] where
  dim : Nat
  basis : DualBasisBridge F dim
  spans : ∀ x, packBits basis (traceBits basis x) = x
  elems : List F
  nodup : elems.Nodup
  cover : ∀ x, x ∈ elems
  domain : ∀ x y, basis.C.mul x y = basis.C.zero → x = basis.C.zero ∨ y = basis.C.zero
  tr_sq : ∀ t, basis.tr (basis.C.mul t t) = basis.tr t
  c1 : F
  tr_c1 : basis.tr c1 = true

private theorem add_eq_zero_iff {F : Type} (C : CommRingModel F)
    (char2 : ∀ x, C.add x x = C.zero) (x y : F) : C.add x y = C.zero ↔ x = y :=
  ⟨fun h => (C.neg_unique h).trans (C.neg_unique (char2 y)).symm, fun h => h ▸ char2 y⟩

private theorem add_cancel_right {F : Type} (C : CommRingModel F) (x y z : F)
    (h : C.add x z = C.add y z) : x = y := by
  have hh := congrArg (fun a => C.add a (C.neg z)) h
  rwa [C.add_assoc, C.add_assoc, C.add_right_neg, C.add_zero, C.add_zero] at hh

section FiniteField

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

theorem artinSchreier_kernel (t : F) :
    hilbert90Mask K.basis.C t = K.basis.C.zero ↔ t = K.basis.C.zero ∨ t = K.basis.C.one := by
  have factor : hilbert90Mask K.basis.C t = K.basis.C.mul t (K.basis.C.add t K.basis.C.one) := by
    rw [K.basis.C.left_distrib, K.basis.C.mul_one]
    rfl
  rw [factor]
  constructor
  · intro h
    exact (K.domain _ _ h).imp_right (add_eq_zero_iff K.basis.C K.basis.char2 t K.basis.C.one).mp
  · rintro (rfl | rfl)
    · exact K.basis.C.zero_mul _
    · rw [K.basis.char2, K.basis.C.mul_zero]

theorem artinSchreier_trace_zero (t : F) : K.basis.tr (hilbert90Mask K.basis.C t) = false := by
  rw [hilbert90Mask, K.basis.tr_add, K.tr_sq]
  cases K.basis.tr t <;> rfl

private theorem square_injective (x y : F) (h : K.basis.C.mul x x = K.basis.C.mul y y) : x = y := by
  have hs := char2_frobenius_add K.basis.C K.basis.char2 x y
  rw [h, K.basis.char2] at hs
  exact (add_eq_zero_iff K.basis.C K.basis.char2 x y).mp ((K.domain _ _ hs).elim id id)

private theorem cancel_nonzero (x y z : F) (hz : z ≠ K.basis.C.zero)
    (h : K.basis.C.mul x z = K.basis.C.mul y z) : x = y := by
  have hm : K.basis.C.mul (K.basis.C.add x y) z = K.basis.C.zero := by
    rw [K.basis.C.right_distrib, h, K.basis.char2]
  exact (add_eq_zero_iff K.basis.C K.basis.char2 x y).mp ((K.domain _ _ hm).resolve_right hz)

end FiniteField

private theorem nodup_map_on {α β : Type} {xs : List α} (nd : xs.Nodup) (f : α → β)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun ha hb ne h => ne (inj _ ha _ hb h)) nd)

/-- Remove each member once without choosing an equality oracle for functions. -/
private theorem subset_length {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self (a := x)))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have incl : xs ⊆ l ++ r := by
      intro y hy
      have h := List.mem_append.mp (sub (.tail _ hy))
      apply List.mem_append.mpr
      rcases h with left | right
      · exact Or.inl left
      · rcases List.mem_cons.mp right with rfl | mem
        · exact False.elim (fresh hy)
        · exact Or.inr mem
    have bound := ih tail incl
    rw [List.length_append] at bound
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ bound

private theorem full_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) : ys ⊆ xs := by
  intro x hx
  apply Decidable.byContradiction
  intro hn
  have big := List.nodup_cons.mpr (And.intro hn nd)
  have h := subset_length big (ys := ys) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact hx
    · exact sub hm)
  rw [List.length_cons, len] at h
  exact Nat.not_succ_le_self _ h

/-- Count either side of a partition by an involution interchanging its sides. -/
private theorem half_of_flip {α : Type} (xs : List α) (nd : xs.Nodup)
    (p : α → Bool) (flip : α → α) (closed : ∀ x ∈ xs, flip x ∈ xs)
    (inv : ∀ x, flip (flip x) = x) (swap : ∀ x, p (flip x) = !p x) :
    2 * (xs.filter (fun x => !p x)).length = xs.length := by
  have le : ∀ q r : α → Bool, (∀ x, r (flip x) = q x) →
      (xs.filter q).length ≤ (xs.filter r).length := by
    intro q r eq
    have d := nodup_map_on (nd.sublist (List.filter_sublist (p := q))) flip (by
      intro x hx y hy h
      exact (inv x).symm.trans ((congrArg flip h).trans (inv y)))
    rw [← List.length_map (f := flip)]
    apply subset_length d
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hm, hq⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨closed x hm, (eq x).trans hq⟩
  have eq := Nat.le_antisymm (le (fun x => !p x) p swap)
    (le p (fun x => !p x) (fun x => by rw [swap, Bool.not_not]))
  have split := (List.filter_append_perm p xs).length_eq
  rw [List.length_append, ← eq, ← Nat.two_mul] at split
  exact split

section Hilbert90

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

private theorem trace_half (p : F → Bool) (a : F) (swap : ∀ x, p (K.basis.C.add x a) = !p x) :
    2 * (K.elems.filter (fun x => !p x)).length = K.elems.length :=
  half_of_flip K.elems K.nodup p (fun x => K.basis.C.add x a) (fun _ _ => K.cover _)
    (fun x => by rw [K.basis.C.add_assoc, K.basis.char2, K.basis.C.add_zero]) swap

@[expose] def traceKernel : List F := K.elems.filter fun z => !K.basis.tr z

/-- One input per pair {t, t+1}, also when the trace of 1 is zero. -/
@[expose] def artinSchreierReps : List F :=
  K.elems.filter fun t => !K.basis.tr (K.basis.C.mul t K.c1)

@[expose] def artinSchreierImage : List F :=
  (artinSchreierReps K).map (hilbert90Mask K.basis.C)

theorem trace_kernel_card : 2 * (traceKernel K).length = K.elems.length := by
  apply trace_half K K.basis.tr K.c1
  intro x
  rw [K.basis.tr_add, K.tr_c1, Bool.xor_true]

theorem artinSchreier_image_card :
    (artinSchreierImage K).Nodup ∧ 2 * (artinSchreierImage K).length = K.elems.length := by
  constructor
  · apply nodup_map_on (K.nodup.sublist List.filter_sublist)
    intro x hx y hy eq
    have h := (hilbert90_char2_one_square_collapse K.basis.C K.basis.char2 x y).1
    rw [eq, K.basis.char2] at h
    rcases (artinSchreier_kernel K _).mp h with hz | ho
    · exact (add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp hz
    · have tx := Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hx).2
      have ty := Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hy).2
      have bad := congrArg (fun a => K.basis.tr (K.basis.C.mul a K.c1)) ho
      rw [K.basis.C.right_distrib, K.basis.tr_add, tx, ty, K.basis.C.one_mul, K.tr_c1] at bad
      contradiction
  · rw [artinSchreierImage, List.length_map]
    apply trace_half K (fun t => K.basis.tr (K.basis.C.mul t K.c1)) K.basis.C.one
    intro t
    rw [K.basis.C.right_distrib, K.basis.C.one_mul, K.basis.tr_add, K.tr_c1, Bool.xor_true]

/-- Additive Hilbert 90 (Lemma 4.1). The image injects into the kernel,
and the two independent counts force it to fill the kernel. -/
theorem char2_trace_zero_iff_artin_schreier (z : F) :
    K.basis.tr z = false ↔ ∃ t : F, K.basis.C.add (K.basis.C.mul t t) t = z := by
  constructor
  · intro hz
    have sub : artinSchreierImage K ⊆ traceKernel K := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact List.mem_filter.mpr ⟨K.cover _, by rw [artinSchreier_trace_zero]; rfl⟩
    obtain ⟨nd, card⟩ := artinSchreier_image_card K
    have len := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (card.trans (trace_kernel_card K).symm)
    have mem : z ∈ traceKernel K := List.mem_filter.mpr ⟨K.cover _, by rw [hz]; rfl⟩
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp (full_subset nd sub len mem)
    exact ⟨t, eq⟩
  · rintro ⟨t, rfl⟩
    exact artinSchreier_trace_zero K t

end Hilbert90

/-! ### Counting independent challenges -/

private theorem grid_length {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

private theorem grid_nodup {α β γ : Type} {xs : List α} {ys : List β}
    (dx : xs.Nodup) (dy : ys.Nodup) (f : α → β → γ)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, ∀ u ∈ xs, ∀ v ∈ ys, f x y = f u v → x = u ∧ y = v) :
    (xs.flatMap fun x => ys.map (f x)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, dt⟩ := List.nodup_cons.mp dx
    rw [List.flatMap_cons, List.nodup_append]
    have here : x ∈ x :: xs := List.mem_cons_self
    refine ⟨nodup_map_on dy _ ?_, ih dt ?_, ?_⟩
    · exact fun y hy v hv e => (inj x here y hy x here v hv e).2
    · exact fun a ha y hy b hb => inj a (.tail _ ha) y hy b (.tail _ hb)
    · intro a ha b hb e
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact hx ((inj x here y hy u (.tail _ hu) v hv e).1.symm ▸ hu)

/-- Cartesian power in draw order. Each entry is a complete challenge vector. -/
@[expose] def challengeSpace {α : Type} (S : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [emptyFinVec]
  | n+1 => S.flatMap fun x => (challengeSpace S n).map (consFin x)

theorem challengeSpace_length {α : Type} (S : List α) (n : Nat) :
    (challengeSpace S n).length = S.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [challengeSpace, grid_length, ih, Nat.pow_succ, Nat.mul_comm]

theorem challengeSpace_nodup {α : Type} {S : List α} (nd : S.Nodup) (n : Nat) :
    (challengeSpace S n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    rw [challengeSpace]
    apply grid_nodup nd ih consFin
    intro x hx t ht y hy u hu eq
    exact ⟨congrArg headFin eq, congrArg tailFin eq⟩

theorem mem_challengeSpace {α : Type} (S : List α) {n : Nat} (r : Fin n → α) :
    r ∈ challengeSpace S n ↔ ∀ i, r i ∈ S := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro h
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [challengeSpace, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      rintro ⟨i, hi⟩
      cases i with
      | zero => exact hx
      | succ j => exact (ih t).mp ht ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨headFin r, h ⟨0, Nat.zero_lt_succ n⟩, List.mem_map.mpr
        ⟨tailFin r, (ih _).mpr (fun j => h j.succ), consFin_eta r⟩⟩

/-- For each accepting vector, varying its pivot over S gives |S| distinct vectors.
Uniqueness on each line through the pivot makes these sets disjoint. -/
private theorem count_by_pivot {α : Type} {n : Nat} (S : List α) (nd : S.Nodup)
    (p : (Fin n → α) → Bool) (k : Fin n)
    (unique : ∀ r s, p r = true → p s = true → (∀ j, j ≠ k → r j = s j) → r k = s k) :
    ((challengeSpace S n).filter p).length ≤ S.length ^ (n - 1) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    cases S with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      let S := x :: xs
      let good := (challengeSpace S (n + 1)).filter p
      let vary := fun (r : Fin (n + 1) → α) a => setFin r k a
      have d : (good.flatMap fun r => S.map (vary r)).Nodup := by
        apply grid_nodup ((challengeSpace_nodup nd _).sublist List.filter_sublist) nd (fun r => setFin r k)
        intro r hr a ha s hs b hb e
        have rest : ∀ j, j ≠ k → r j = s j := by
          intro j hj
          have ej := congrFun e j
          rwa [setFin_ne _ _ hj, setFin_ne _ _ hj] at ej
        have pivot := unique r s (List.mem_filter.mp hr).2 (List.mem_filter.mp hs).2 rest
        constructor
        · funext j
          exact if h : j = k then by rw [h, pivot] else rest j h
        · have ek := congrFun e k
          rwa [setFin_self, setFin_self] at ek
      have sub : (good.flatMap fun r => S.map (vary r)) ⊆ challengeSpace S (n + 1) := by
        intro v hv
        obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        apply (mem_challengeSpace _ _).mpr
        intro j
        unfold vary setFin
        split
        · exact ha
        · exact (mem_challengeSpace _ r).mp (List.mem_filter.mp hr).1 j
      have bound := subset_length d sub
      rw [grid_length, challengeSpace_length, Nat.pow_succ] at bound
      exact Nat.le_of_mul_le_mul_right bound (Nat.zero_lt_succ _)

private theorem finSum_cancel_at {F : Type} (C : CommRingModel F) {n : Nat}
    (k : Fin n) (f g : Fin n → F) (agree : ∀ i, i ≠ k → f i = g i)
    (eq : finSum C f = finSum C g) : f k = g k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [finSum, finSum] at eq
    rcases k with ⟨i, hi⟩
    cases i with
    | zero =>
      have t : tailFin f = tailFin g := by
        funext j
        exact agree j.succ (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h))
      rw [t] at eq
      exact add_cancel_right C _ _ _ eq
    | succ i =>
      have hh : headFin f = headFin g :=
        agree ⟨0, Nat.zero_lt_succ n⟩ (fun h => Nat.succ_ne_zero i (congrArg Fin.val h.symm))
      rw [hh, C.add_comm (headFin g), C.add_comm (headFin g)] at eq
      apply ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (tailFin f) (tailFin g) _ (add_cancel_right C _ _ _ eq)
      intro j ne
      exact agree j.succ (fun h => ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

private theorem xor_is_sum {n : Nat} (v : Fin n → Bool) :
    finXor v = finSum gf2RingModel v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finXor, finSum, ih]; rfl

/-- A single uniform bit-vector test accepts exactly half the draws. -/
theorem bit_batch_exact_half {n : Nat} (v : Fin n → Bool) (k : Fin n) (hk : v k = true) :
    ((challengeSpace [false, true] n).filter (fun r => !linearBitEval r v)).length =
      2 ^ (n - 1) := by
  let flip := fun r : Fin n → Bool => setFin r k (!r k)
  have closed : ∀ r ∈ challengeSpace [false, true] n, flip r ∈ challengeSpace [false, true] n := by
    intro r hr
    apply (mem_challengeSpace _ _).mpr
    intro i
    cases flip r i <;> decide
  have inv : ∀ r, flip (flip r) = r := by
    intro r
    funext i
    by_cases e : i = k
    · subst i
      simp only [flip, setFin_self, Bool.not_not]
    · exact (setFin_ne (flip r) _ e).trans (setFin_ne r _ e)
  have swap : ∀ r, linearBitEval (flip r) v = !linearBitEval r v := by
    intro r
    have ne : linearBitEval (flip r) v ≠ linearBitEval r v := by
      intro h
      rw [linearBitEval, linearBitEval, xor_is_sum, xor_is_sum] at h
      have diff := finSum_cancel_at gf2RingModel k _ _ (by
        intro j ej
        rw [show flip r j = r j from setFin_ne _ _ ej]) h
      simp only [flip, setFin_self, hk, Bool.and_true] at diff
      cases e : r k <;> rw [e] at diff <;> contradiction
    revert ne
    cases linearBitEval (flip r) v <;> cases linearBitEval r v <;> decide
  have count := half_of_flip _ (challengeSpace_nodup (by decide : [false, true].Nodup) n)
    (fun r => linearBitEval r v) flip closed inv swap
  rw [challengeSpace_length] at count
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    rw [Nat.pow_succ'] at count
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) count

section Batching

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Linear and squared challenge weights share this pivot argument. -/
private theorem batch_pivot {n : Nat} (w : F → F) (inj : ∀ a b, w a = w b → a = b)
    (e : Fin n → F) (k : Fin n) (hk : e k ≠ K.basis.C.zero) (r s : Fin n → F)
    (rest : ∀ j, j ≠ k → r j = s j)
    (eq : vecDot K.basis.C (fun j => w (r j)) e = vecDot K.basis.C (fun j => w (s j)) e) :
    r k = s k := by
  unfold vecDot at eq
  have pivot := finSum_cancel_at K.basis.C k _ _ (by intro j hj; simp only [rest j hj]) eq
  exact inj _ _ (cancel_nonzero K _ _ _ hk pivot)

/-- Weighted trace bits, with challenges drawn independently from an arbitrary
duplicate-free subset S. At most |S|^(m−1) of |S|^m vectors pass. -/
theorem frigo_shelat_bitpack_soundness (S : List F) (nd : S.Nodup)
    (Δ : F) (bad : Δ ≠ K.basis.C.zero) :
    ((challengeSpace S K.dim).filter (fun r =>
      decide (vecDot K.basis.C r (K.basis.C.ofBoolVec (traceBits K.basis Δ)) = K.basis.C.zero))).length ≤
      S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans Δ bad
  have nz : K.basis.C.ofBoolVec (traceBits K.basis Δ) k ≠ K.basis.C.zero := by
    change (if traceBits K.basis Δ k then K.basis.C.one else K.basis.C.zero) ≠ K.basis.C.zero
    simp only [hk, ↓reduceIte]
    intro eq
    have h := K.basis.C.one_mul Δ
    rw [eq, K.basis.C.zero_mul] at h
    exact bad h.symm
  apply count_by_pivot S nd _ k
  intro r s hr hs rest
  exact batch_pivot K id (fun a b e => e) _ k nz r s rest
    ((of_decide_eq_true hr).trans (of_decide_eq_true hs).symm)

end Batching

/-! ### Frigo–Shelat, equation (5) and Figure 1 -/

section Packing

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Right hand side of (3), with bits extracted from the committed words. -/
@[expose] def unpackedEvaluation {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F) : F :=
  finSum K.basis.C fun i => finSum K.basis.C fun j => if traceBits K.basis (X i) j then R i j else K.basis.C.zero

/-- The true Z values in (5). Only the packed words enter the linear relation. -/
@[expose] def packedClaims {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F)
    (Y : F) (k : Fin K.dim) : F :=
  K.basis.C.add (finSum K.basis.C fun i => K.basis.C.mul (X i) (dualMask K.basis fun j => traceBits K.basis (R i j) k))
    (if traceBits K.basis Y k then K.c1 else K.basis.C.zero)

/-- Lemma 3.3 applied to every coordinate, including the public target bit. -/
theorem packedClaims_trace {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F)
    (Y : F) (k : Fin K.dim) :
    K.basis.tr (packedClaims K R X Y k) =
      traceBits K.basis (K.basis.C.add (unpackedEvaluation K R X) Y) k := by
  have target : K.basis.tr (if traceBits K.basis Y k then K.c1 else K.basis.C.zero) = traceBits K.basis Y k := by
    cases traceBits K.basis Y k
    · exact K.basis.tr_zero
    · exact K.tr_c1
  rw [packedClaims, K.basis.tr_add, target, tr_finSum K.basis]
  conv => rhs; unfold traceBits; rw [K.basis.C.right_distrib, K.basis.tr_add, unpackedEvaluation,
    finSum_mul, tr_finSum K.basis]
  apply congrArg (fun t => xor t (traceBits K.basis Y k))
  apply congrArg finXor
  funext i
  have lin := dualBasis_linear_trace_exact K.basis (fun j => traceBits K.basis (R i j) k) (traceBits K.basis (X i))
  rw [K.spans] at lin
  rw [lin, linearBitEval, finSum_mul, tr_finSum K.basis]
  apply congrArg finXor
  funext j
  cases traceBits K.basis (X i) j with
  | false => rw [Bool.and_false]; exact (congrArg K.basis.tr (K.basis.C.zero_mul _ ) |>.trans K.basis.tr_zero).symm
  | true => rw [Bool.and_true]; rfl

theorem false_packing_has_trace_one {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X) :
    ∃ k, K.basis.tr (packedClaims K R X Y k) = true := by
  have nz : K.basis.C.add (unpackedEvaluation K R X) Y ≠ K.basis.C.zero :=
    fun h => bad ((add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp h).symm
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans _ nz
  exact ⟨k, (packedClaims_trace K R X Y k).trans hk⟩

/-- Figure 1, steps 2 and 4, moving the two sides of the linear check to the left. -/
@[expose] def bitpackAccept {n : Nat} (Z sent γ : Fin n → F) : Bool :=
  decide ((∀ i, K.basis.tr (sent i) = false) ∧
    vecDot K.basis.C γ (fun i => K.basis.C.add (sent i) (Z i)) = K.basis.C.zero)

/-- Theorem 3.4 with the prover's actual, possibly dishonest message fixed before γ.
The dot product here uses the full field discrepancies. -/
theorem frigo_shelat_figure1_soundness {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X)
    (sent : Fin K.dim → F) (S : List F) (nd : S.Nodup) :
    ((challengeSpace S K.dim).filter (bitpackAccept K (packedClaims K R X Y) sent)).length ≤
      S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := false_packing_has_trace_one K R X Y bad
  apply count_by_pivot S nd _ k
  intro r s hr hs rest
  obtain ⟨ht, er⟩ := of_decide_eq_true hr
  have es := (of_decide_eq_true hs).2
  have nz : K.basis.C.add (sent k) (packedClaims K R X Y k) ≠ K.basis.C.zero := by
    intro e
    have h := congrArg K.basis.tr e
    rw [K.basis.tr_add, ht, hk, K.basis.tr_zero] at h
    contradiction
  exact batch_pivot K id (fun _ _ h => h) (fun i => K.basis.C.add (sent i) (packedClaims K R X Y i))
    k nz r s rest (er.trans es.symm)

end Packing

/-! ### Frigo–Shelat, Figure 2 with separate linear checks -/

section Blinded

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

@[expose] def squareWeights {n : Nat} (δ : Fin n → F) : Fin n → F :=
  fun j => K.basis.C.mul (δ j) (δ j)

private theorem square_dot {n : Nat} (δ t : Fin n → F) :
    K.basis.C.mul (vecDot K.basis.C δ t) (vecDot K.basis.C δ t) =
      vecDot K.basis.C (squareWeights K δ) (squareWeights K t) := by
  induction n with
  | zero => exact K.basis.C.zero_mul _
  | succ n ih =>
    change K.basis.C.mul (K.basis.C.add (K.basis.C.mul (headFin δ) (headFin t)) (vecDot K.basis.C (tailFin δ) (tailFin t)))
      (K.basis.C.add (K.basis.C.mul (headFin δ) (headFin t)) (vecDot K.basis.C (tailFin δ) (tailFin t))) = _
    rw [char2_frobenius_add K.basis.C K.basis.char2, ih, K.basis.C.mul_four_interchange]
    rfl

/-- The challenge-dependent response A is checked separately. Equation (9)
uses the linear term t and the trace-checked message U in addition to Z.
Writing the implicit first pad explicitly also allows arbitrary fixed pads. -/
@[expose] def blindedAccept {n : Nat} (Z U t : Fin n → F) (r b : F)
    (δ : Fin n → F) (A : F) : Bool :=
  decide ((∀ i, K.basis.tr (U i) = false) ∧ A = K.basis.C.add r (vecDot K.basis.C δ t) ∧
    K.basis.C.add (K.basis.C.mul A A) (K.basis.C.add b (vecDot K.basis.C (squareWeights K δ)
      (fun j => K.basis.C.add (K.basis.C.add (U j) (Z j)) (t j)))) = K.basis.C.zero)

@[expose] def blindedErrors {n : Nat} (Z U t : Fin n → F) (j : Fin n) : F :=
  K.basis.C.add (K.basis.C.add (U j) (Z j)) (hilbert90Mask K.basis.C (t j))

/-- Substituting (8) into (9) leaves a fixed affine target r² + b. -/
theorem blindedAccept_batch {n : Nat} (Z U t : Fin n → F) (r b : F)
    (δ : Fin n → F) (A : F) (accept : blindedAccept K Z U t r b δ A = true) :
    vecDot K.basis.C (squareWeights K δ) (blindedErrors K Z U t) = K.basis.C.add (K.basis.C.mul r r) b := by
  obtain ⟨ht, e8, e9⟩ := of_decide_eq_true accept
  rw [e8, char2_frobenius_add K.basis.C K.basis.char2, square_dot K, K.basis.C.add_four_interchange] at e9
  have result := ((add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp e9).symm
  rw [← result]
  unfold vecDot
  rw [← finSum_add]
  apply congrArg (finSum K.basis.C)
  funext j
  rw [← K.basis.C.left_distrib]
  dsimp only [blindedErrors, hilbert90Mask, squareWeights]
  rw [← K.basis.C.add_assoc, K.basis.C.add_comm (K.basis.C.add (U j) (Z j)) (K.basis.C.mul (t j) (t j)),
    K.basis.C.add_assoc]

private theorem blinded_nonzero {n : Nat} (Z U t : Fin n → F) (k : Fin n)
    (bad : K.basis.tr (Z k) = true) (ht : K.basis.tr (U k) = false) :
    blindedErrors K Z U t k ≠ K.basis.C.zero := by
  intro h
  have ht' := congrArg K.basis.tr h
  rw [blindedErrors, K.basis.tr_add, K.basis.tr_add, ht, bad, artinSchreier_trace_zero,
    K.basis.tr_zero] at ht'
  contradiction

/-- Fix the commitment, claim and trace messages before the challenge. Even
two different strategies for A cannot make two distinct pivot values pass. -/
theorem frigo_shelat_blinded_hilbert90_soundness {n : Nat} (Z U t : Fin n → F) (r b : F)
    (k : Fin n) (bad : K.basis.tr (Z k) = true)
    (δ δ' : Fin n → F) (rest : ∀ j, j ≠ k → δ j = δ' j) (A A' : F)
    (ha : blindedAccept K Z U t r b δ A = true)
    (ha' : blindedAccept K Z U t r b δ' A' = true) : δ k = δ' k := by
  have nz := blinded_nonzero K Z U t k bad ((of_decide_eq_true ha).1 k)
  exact batch_pivot K (fun x => K.basis.C.mul x x) (square_injective K) _ k nz δ δ' rest
    ((blindedAccept_batch K Z U t r b δ A ha).trans
      (blindedAccept_batch K Z U t r b δ' A' ha').symm)

/-- Theorem 4.3 for arbitrary response functions on all independent field draws. -/
theorem frigo_shelat_figure2_soundness {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X)
    (U t : Fin K.dim → F) (r b : F) (answer : (Fin K.dim → F) → F) :
    ((challengeSpace K.elems K.dim).filter (fun δ =>
      blindedAccept K (packedClaims K R X Y) U t r b δ (answer δ))).length ≤
        K.elems.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := false_packing_has_trace_one K R X Y bad
  apply count_by_pivot K.elems K.nodup _ k
  intro δ δ' ha ha' rest
  exact frigo_shelat_blinded_hilbert90_soundness K _ U t r b k hk δ δ' rest _ _ ha ha'

end Blinded

section TraceCounts

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Explicit conversion of cardinalities to powers of two using the two inverses. -/
theorem binary_field_card : K.elems.length = 2 ^ K.dim := by
  let words := challengeSpace [false, true] K.dim
  have roundtrip : ∀ v, traceBits K.basis (packBits K.basis v) = v :=
    fun v => funext (dualBasis_bit_pluck_exact K.basis v)
  have enc := nodup_map_on (challengeSpace_nodup (by decide : [false, true].Nodup) K.dim)
    (packBits K.basis) (fun x hx y hy e => (roundtrip x).symm.trans
      ((congrArg (traceBits K.basis) e).trans (roundtrip y)))
  have dec := nodup_map_on K.nodup (traceBits K.basis) (fun x hx y hy e =>
    (K.spans x).symm.trans ((congrArg (packBits K.basis) e).trans (K.spans y)))
  have bits : K.elems.map (traceBits K.basis) ⊆ words := by
    intro v hv
    apply (mem_challengeSpace _ _).mpr
    intro i
    cases v i <;> decide
  have lower := subset_length enc (ys := K.elems) (fun {x} _ => K.cover x)
  have upper := subset_length dec bits
  unfold words at upper
  rw [List.length_map, challengeSpace_length] at upper lower
  exact Nat.le_antisymm upper lower

/-- Independent repeats use a fresh entire bit vector each time. -/
theorem frigo_shelat_repeated_bits (Δ : F) (bad : Δ ≠ K.basis.C.zero) (repeats : Nat) :
    let draws := challengeSpace [false, true] K.dim
    let good := draws.filter fun r => !linearBitEval r (traceBits K.basis Δ)
    (challengeSpace good repeats).length * 2 ^ repeats = (challengeSpace draws repeats).length := by
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans _ bad
  have half := bit_batch_exact_half _ k hk
  have dim : (K.dim - 1).succ = K.dim := Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ
    (Nat.zero_le k.val)) k.isLt)
  intro draws good
  rw [challengeSpace_length, challengeSpace_length, ← Nat.mul_pow]
  apply congrArg (fun a : Nat => a ^ repeats)
  unfold good draws
  rw [half, ← Nat.pow_succ, dim, challengeSpace_length]
  rfl

/-- The trace of the pivot contribution is linear in δ. This identity alone
gives a bit test. The full field equation supplies the sharper bound above. -/
theorem trace_squared_challenge (z : F) : ∃ root : F,
    K.basis.C.mul root root = z ∧ ∀ δ rest,
    K.basis.tr (K.basis.C.add (K.basis.C.mul (K.basis.C.mul δ δ) z) rest) =
      xor (K.basis.tr (K.basis.C.mul δ root)) (K.basis.tr rest) := by
  let sq := fun x => K.basis.C.mul x x
  have d := nodup_map_on K.nodup sq (fun x hx y hy => square_injective K x y)
  have sub : K.elems.map sq ⊆ K.elems := fun {x} _ => K.cover x
  obtain ⟨root, hm, e⟩ := List.mem_map.mp (full_subset d sub (List.length_map sq) (K.cover z))
  refine ⟨root, e, ?_⟩
  intro δ rest
  rw [K.basis.tr_add, ← e]
  unfold sq
  rw [K.basis.C.mul_four_interchange, K.tr_sq]

end TraceCounts

end Aurora.Proof.BridgeCut

end
