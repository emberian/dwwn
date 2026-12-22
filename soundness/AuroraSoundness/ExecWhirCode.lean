module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ConcreteFields
public import Aurora.Exec.WhirInverse384
public import Aurora.Exec.CircuitField

/-!
# The executable WHIR code is a Reed–Solomon code

`Aurora.Exec.Scaled384.oracle` commits to the words
`i ↦ mle (cosetPoint n rate i) g` for Boolean tables `g`. The verifier reads
its query coordinates from `Scaled.Lch.pointFrom`, which looks up normalized
subspace-polynomial images in the 64-layer table `Scaled.Lch.basis`.

This module proves, for the definitions that run:

* `cosetPoint_eq_deepPoint`: the `l`-th coordinate of the code point with index
  `i` is the `l`-th normalized subspace polynomial evaluated at the field
  element `rsPoint (i + 2^(n+rate))`. The executable benchmark only tested this
  on six indices per size.
* `exec_code_eq_reedSolomon`: the committed words are exactly the evaluations of
  the polynomials of degree below `2^n` on the `2^(n+rate)` pairwise distinct
  points `rsPoint (i + 2^(n+rate))`.

The argument is the Lin–Chung–Han one. Layer `l` of the table holds
`q̂_l(v_t)` for the single-bit words `v_t`. An induction on `l` shows that
`q̂_l` kills `v_0, …, v_{l-1}` and sends `v_l` to one. The inductive step
counts roots: `q̂_l` has degree at most `2^l` and already vanishes on the `2^l`
elements of the span, so it cannot vanish on `v_{l+1}` or on `v_{l+1} + v_l`,
and the next normalizing constant is a genuine inverse.
-/

public section
noncomputable section

namespace AuroraSoundness.ExecWhir

open Polynomial
open Aurora.Core.Syntax (GF2_192)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.FieldsSoA.Additive (scalar)
open Aurora.Exec.Scaled (W Tab mle mix atRow codePoint deepPoint)
open Aurora.Exec.Scaled.Lch (basis factors twiddle coordinate pointFrom deepFrom)
open Aurora.Exec.Scaled384 (cosetPoint cosetIndex inverseCoset inverseCoset_of_agreement)

/-! ## The field structure of the executable `GF192Word` -/

instance : Fintype GF192Word :=
  Fintype.ofEquiv GF2_192
    ⟨ofSyntaxGF192, toSyntaxGF192, toSyntaxGF192_ofSyntaxGF192, ofSyntaxGF192_toSyntaxGF192⟩

theorem gf192Zero_ne_one : gf192Zero ≠ gf192One :=
  fun h => absurd (congrArg GF192Word.w0 h) (by decide : (0 : UInt64) ≠ 1)

/-- The only algebraic instance on the executable carrier. Its ring operations
are those of `gf192RingModel`; cancellation is `gf192_cancel`. -/
instance instFieldGF192Word : Field GF192Word :=
  letI : CommRing GF192Word := commRingOfModel gf192RingModel
  letI : Nontrivial GF192Word := ⟨⟨gf192Zero, gf192One, gf192Zero_ne_one⟩⟩
  letI : NoZeroDivisors GF192Word :=
    ⟨fun {a b} h => by
      by_cases hb : b = 0
      · exact Or.inr hb
      · exact Or.inl
          (Aurora.Exec.Circuit384.gf192_cancel a 0 b hb (h.trans (zero_mul b).symm))⟩
  letI : IsDomain GF192Word := NoZeroDivisors.to_isDomain _
  Fintype.fieldOfDomain GF192Word

theorem card_gf192Word : Fintype.card GF192Word = 2 ^ 192 :=
  (Fintype.ofEquiv_card _).trans card_gf2_192

theorem add_self_W (x : W) : x + x = 0 := gf192RingModel.add_left_neg x

theorem two_eq_zero_W : (2 : W) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self_W 1

theorem sq_add_W (a b : W) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a * b) * two_eq_zero_W

theorem mix_def (x a b : W) : mix x a b = a + x * (a + b) := rfl

/-! ## The embedded binary subfield -/

theorem scalar_add (x y : UInt64) : scalar (x ^^^ y) = scalar x + scalar y :=
  Additive.scalar_xor x y

theorem scalar_mul' (x y : UInt64) : scalar (gf64MulExec x y) = scalar x * scalar y :=
  Additive.scalar_mul x y

theorem scalar_sq (x : UInt64) : scalar (gf64SqExec x) = scalar x ^ 2 := by
  rw [gf64SqExec_eq_mul_self, scalar_mul', sq]

theorem scalar_zero : scalar 0 = (0 : W) := rfl
theorem scalar_one : scalar 1 = (1 : W) := rfl

theorem scalar_injective : Function.Injective scalar :=
  fun _ _ h => congrArg GF192Word.w0 h

theorem scalar_inv {x : UInt64} (hx : x ≠ 0) : scalar x * scalar (gf64InvExec x) = 1 := by
  rw [← scalar_mul', gf64MulExec_inv_right x hx]
  rfl

/-! ## What the table builder stores -/

private theorem getD_map_range' {α : Type} (a : Array α) (s n : ℕ) (f : ℕ → α)
    (h : a.toList = (List.range' s n).map f) (i : ℕ) (hi : i < n) (d : α) :
    a.getD i d = f (s + i) := by
  have e : a.getD i d = (a.toList[i]?).getD d := by
    simp [Array.getD_eq_getD_getElem?]
  rw [e, h]
  simp [hi]

private theorem size_of_toList {α : Type} (a : Array α) (s n : ℕ) (f : ℕ → α)
    (h : a.toList = (List.range' s n).map f) : a.size = n := by
  simpa using congrArg List.length h

private theorem getD_default {α : Type} (a : Array α) (i : ℕ) (h : i < a.size) (d d' : α) :
    a.getD i d = a.getD i d' := by
  simp [Array.getD_eq_getD_getElem?, h]

private theorem empty_toList {α : Type} (n : ℕ) :
    (Array.emptyWithCapacity n : Array α).toList = [] := rfl

private theorem normalizeLoop_toList (cur : Array UInt64) (norm : UInt64) (rem : ℕ) :
    ∀ (idx : ℕ) (out : Array UInt64),
    (lchNormalizeLoop cur norm rem idx out).toList =
      out.toList ++ (List.range' idx rem).map (fun t => gf64MulExec (cur.getD t 0) norm) := by
  induction rem with
  | zero => intro idx out; simp [lchNormalizeLoop]
  | succ rem ih =>
    intro idx out
    rw [lchNormalizeLoop, ih]
    simp [List.range'_succ]

private theorem squareLoop_toList (nrm : Array UInt64) (rem : ℕ) :
    ∀ (idx : ℕ) (out : Array UInt64),
    (lchSquareMapLoop nrm rem idx out).toList =
      out.toList ++ (List.range' idx rem).map
        (fun t => gf64SqExec (nrm.getD t 0) ^^^ nrm.getD t 0) := by
  induction rem with
  | zero => intro idx out; simp [lchSquareMapLoop]
  | succ rem ih =>
    intro idx out
    rw [lchSquareMapLoop]
    dsimp only
    rw [ih]
    simp [List.range'_succ]

private theorem initLoop_toList (rem : ℕ) : ∀ (i : ℕ) (acc : Array UInt64),
    (lchInitBasisLoop rem i acc).toList =
      acc.toList ++ (List.range' i rem).map (fun t => (1 : UInt64) <<< UInt64.ofNat t) := by
  induction rem with
  | zero => intro i acc; simp [lchInitBasisLoop]
  | succ rem ih =>
    intro i acc
    rw [lchInitBasisLoop, ih]
    simp [List.range'_succ]

/-- The unnormalized images `s_j(v_i)` computed by the builder, as a function. -/
@[expose] def curM : ℕ → ℕ → UInt64
  | 0, i => (1 : UInt64) <<< UInt64.ofNat i
  | j + 1, i =>
    gf64SqExec (gf64MulExec (curM j i) (gf64InvExec (curM j j))) ^^^
      gf64MulExec (curM j i) (gf64InvExec (curM j j))

/-- The normalized images `q̂_j(v_i)` stored in layer `j`. -/
@[expose] def nrmM (j i : ℕ) : UInt64 := gf64MulExec (curM j i) (gf64InvExec (curM j j))

theorem curM_succ (j i : ℕ) : curM (j + 1) i = gf64SqExec (nrmM j i) ^^^ nrmM j i := rfl

private theorem buildLoop_get (logN rem : ℕ) :
    ∀ (layer : ℕ) (cur : Array UInt64) (acc : Array (Array UInt64)),
    layer + rem ≤ logN → acc.size = layer → cur.size = logN →
    (∀ i < logN, cur.getD i 0 = curM layer i) →
    (∀ j < layer, ∀ i < logN, (acc.getD j #[]).getD i 0 = nrmM j i) →
    ∀ j < layer + rem, ∀ i < logN,
      ((lchBuildLayerBasesLoop logN rem layer cur acc).getD j #[]).getD i 0 = nrmM j i := by
  induction rem with
  | zero =>
    intro layer cur acc _ _ _ _ hacc j hj i hi
    rw [lchBuildLayerBasesLoop]
    exact hacc j hj i hi
  | succ rem ih =>
    intro layer cur acc hle hsz hcur hc hacc j hj i hi
    have hlay : layer < logN := by omega
    let normalized := lchNormalizeLoop cur (gf64InvExec (cur.getD layer 1)) logN 0
      (Array.emptyWithCapacity logN)
    let nextCur := lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)
    have hnl : normalized.toList = (List.range' 0 logN).map
        (fun t => gf64MulExec (cur.getD t 0) (gf64InvExec (cur.getD layer 1))) := by
      show (lchNormalizeLoop cur _ logN 0 (Array.emptyWithCapacity logN)).toList = _
      rw [normalizeLoop_toList, empty_toList, List.nil_append]
    have hnget : ∀ t < logN, normalized.getD t 0 = nrmM layer t := by
      intro t ht
      rw [getD_map_range' _ _ _ _ hnl t ht, Nat.zero_add, hc t ht,
        getD_default cur layer (hcur ▸ hlay) 1 0, hc layer hlay]
      rfl
    have hnsize : normalized.size = logN := size_of_toList _ _ _ _ hnl
    have hcl : nextCur.toList = (List.range' 0 logN).map
        (fun t => gf64SqExec (normalized.getD t 0) ^^^ normalized.getD t 0) := by
      show (lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)).toList = _
      rw [squareLoop_toList, empty_toList, List.nil_append]
    have hcget : ∀ t < logN, nextCur.getD t 0 = curM (layer + 1) t := by
      intro t ht
      rw [getD_map_range' _ _ _ _ hcl t ht, Nat.zero_add, hnget t ht]
      rfl
    have hcsize : nextCur.size = logN := size_of_toList _ _ _ _ hcl
    have hpush : ∀ j' < layer + 1, ∀ i' < logN,
        ((acc.push normalized).getD j' #[]).getD i' 0 = nrmM j' i' := by
      intro j' hj' i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · have e : (acc.push normalized).getD j' #[] = acc.getD j' #[] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, Nat.ne_of_lt h]
        rw [e]
        exact hacc j' h i' hi'
      · have e : (acc.push normalized).getD j' #[] = normalized := by
          rw [h, ← hsz]
          simp [Array.getD_eq_getD_getElem?]
        rw [e, h]
        exact hnget i' hi'
    rw [lchBuildLayerBasesLoop]
    exact ih (layer + 1) nextCur (acc.push normalized) (by omega) (by simp [hsz]) hcsize hcget
      hpush j (by omega) i hi

theorem buildLayerBases_get (logN j i : ℕ) (hj : j < logN) (hi : i < logN) :
    ((lchBuildLayerBases logN).getD j #[]).getD i 0 = nrmM j i := by
  have hinit : (lchInitBasisLoop logN 0 (Array.emptyWithCapacity logN)).toList =
      (List.range' 0 logN).map (fun t => (1 : UInt64) <<< UInt64.ofNat t) := by
    rw [initLoop_toList, empty_toList, List.nil_append]
  have h := buildLoop_get logN logN 0 (lchInitBasisLoop logN 0 (Array.emptyWithCapacity logN))
    (Array.emptyWithCapacity logN) (by omega) rfl (size_of_toList _ _ _ _ hinit)
    (fun t ht => by rw [getD_map_range' _ _ _ _ hinit t ht, Nat.zero_add]; rfl)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) j (by omega) i hi
  exact h

/-- Entry `t` of layer `j` of the shared 64-layer table. -/
@[expose] def B (j t : ℕ) : UInt64 := (basis.getD j #[]).getD t 0

theorem B_eq (j t : ℕ) (hj : j < 64) (ht : t < 64) : B j t = nrmM j t :=
  buildLayerBases_get 64 j t hj ht

theorem factors_eq (j : ℕ) (hj : j < 63) :
    factors.getD j 0 = gf64InvExec (gf64SqExec (B j (j + 1)) ^^^ B j (j + 1)) := by
  unfold factors B
  simp [Array.getD_eq_getD_getElem?, hj]

theorem beta_zero (t : ℕ) (ht : t < 64) :
    scalar (B 0 t) = scalar ((1 : UInt64) <<< UInt64.ofNat t) := by
  have h1 : scalar (gf64InvExec 1) = 1 := by
    have h := scalar_inv (x := 1) (by decide)
    rwa [scalar_one, one_mul] at h
  have h0 : curM 0 0 = 1 := by decide
  rw [B_eq 0 t (by omega) ht, nrmM, scalar_mul', h0, h1, mul_one]
  rfl

theorem beta_succ (j t : ℕ) (hj : j < 63) (ht : t < 64) :
    scalar (B (j + 1) t) =
      (scalar (B j t) ^ 2 + scalar (B j t)) * scalar (factors.getD j 0) := by
  rw [factors_eq j hj, B_eq (j + 1) t (by omega) ht, B_eq j t (by omega) ht,
    B_eq j (j + 1) (by omega) (by omega), nrmM, curM_succ j t, curM_succ j (j + 1), scalar_mul',
    scalar_add, scalar_sq]

/-! ## Twiddles and coordinates as sums over index bits -/

private theorem twiddleLoop_scalar (Bs : Array UInt64) (rem : ℕ) : ∀ (idx m : ℕ) (w : UInt64),
    scalar (lchCosetTwiddleLoop Bs rem idx m w) =
      scalar w + ∑ u ∈ Finset.range rem,
        if m.testBit u then scalar (Bs.getD (idx + u) 0) else 0 := by
  induction rem with
  | zero => intro idx m w; simp [lchCosetTwiddleLoop]
  | succ rem ih =>
    intro idx m w
    have hw : scalar (if (m % 2 == 1) = true then w ^^^ Bs.getD idx 0 else w) =
        scalar w + (if m.testBit 0 then scalar (Bs.getD idx 0) else 0) := by
      by_cases h : m % 2 = 1
      · simp [h, Nat.testBit_zero, scalar_add]
      · simp [h, Nat.testBit_zero]
    have hs : ∀ u ∈ Finset.range rem,
        (if (m / 2).testBit u then scalar (Bs.getD (idx + 1 + u) 0) else (0 : W)) =
          if m.testBit (u + 1) then scalar (Bs.getD (idx + (u + 1)) 0) else 0 := by
      intro u _
      rw [Nat.testBit_succ, show idx + 1 + u = idx + (u + 1) by omega]
    rw [lchCosetTwiddleLoop]
    dsimp only
    rw [ih, hw, Finset.sum_range_succ', Finset.sum_congr rfl hs, Nat.add_zero]
    abel

theorem twiddle_scalar (logN j b : ℕ) :
    scalar (twiddle logN j b) = ∑ u ∈ Finset.range (logN - (j + 1)),
      if b.testBit u then scalar (B j (j + 1 + u)) else 0 := by
  have h := twiddleLoop_scalar (basis.getD j #[]) (logN - (j + 1)) (j + 1) b 0
  rw [scalar_zero, zero_add] at h
  exact h

theorem coordinate_eq (w : UInt64) (x : ℕ) :
    coordinate w x = scalar w + (if x.testBit 0 then 1 else 0) := by
  unfold coordinate
  by_cases h : x % 2 = 0
  · have hb : x.testBit 0 = false := by simp [Nat.testBit_zero, h]
    rw [ite_eq_left h, hb, ite_eq_right Bool.false_ne_true, add_zero]
    rfl
  · have hb : x.testBit 0 = true := by
      have h1 : x % 2 = 1 := by omega
      simp [Nat.testBit_zero, h1]
    rw [ite_eq_right h, hb, ite_eq_left rfl]
    rfl

/-! ## The normalized subspace polynomials -/

/-- `q̂_0 = X` and `q̂_{j+1} = c_j (q̂_j² + q̂_j)` with the executable constants. -/
def G : ℕ → W[X]
  | 0 => X
  | j + 1 => C (scalar (factors.getD j 0)) * (G j ^ 2 + G j)

theorem G_natDegree_le (j : ℕ) : (G j).natDegree ≤ 2 ^ j := by
  induction j with
  | zero => simp [G]
  | succ j ih =>
    have h1 : (G j ^ 2).natDegree ≤ 2 * 2 ^ j :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ih)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have h2 : (G j ^ 2 + G j).natDegree ≤ 2 ^ (j + 1) :=
      (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    show (C (scalar (factors.getD j 0)) * (G j ^ 2 + G j)).natDegree ≤ 2 ^ (j + 1)
    exact (natDegree_C_mul_le _ _).trans h2

theorem G_eval_zero (j : ℕ) : (G j).eval 0 = 0 := by
  induction j with
  | zero => simp [G]
  | succ j ih => simp [G, ih]

theorem G_eval_add (j : ℕ) (x y : W) : (G j).eval (x + y) = (G j).eval x + (G j).eval y := by
  induction j with
  | zero => simp [G]
  | succ j ih =>
    simp only [G, eval_mul, eval_C, eval_add, eval_pow, ih]
    rw [sq_add_W]
    ring

/-- Evaluation of `q̂_l` as an additive map. -/
def GAdd (l : ℕ) : W →+ W where
  toFun x := (G l).eval x
  map_zero' := G_eval_zero l
  map_add' := G_eval_add l

theorem G_eval_sum (l : ℕ) (s : Finset ℕ) (f : ℕ → W) :
    (G l).eval (∑ t ∈ s, f t) = ∑ t ∈ s, (G l).eval (f t) :=
  map_sum (GAdd l) f s

theorem G_eval_beta (j t : ℕ) (hj : j ≤ 63) (ht : t < 64) :
    (G j).eval (scalar (B 0 t)) = scalar (B j t) := by
  induction j with
  | zero => simp [G]
  | succ j ih =>
    simp only [G, eval_mul, eval_C, eval_add, eval_pow]
    rw [ih (by omega), beta_succ j t (by omega) ht]
    ring

/-! ## Single-bit words are linearly independent -/

/-- The XOR of the single-bit words selected by the low `r` bits of `x`. -/
@[expose] def xorSel (x : ℕ) : ℕ → UInt64
  | 0 => 0
  | r + 1 => if x.testBit r then xorSel x r ^^^ ((1 : UInt64) <<< UInt64.ofNat r) else xorSel x r

theorem bit_toNat : ∀ t : Fin 64, ((1 : UInt64) <<< UInt64.ofNat t.val).toNat = 2 ^ t.val := by
  decide +kernel

private theorem mod_two_pow_succ_xor (x r : ℕ) :
    x % 2 ^ (r + 1) = (x % 2 ^ r) ^^^ (if x.testBit r then 2 ^ r else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : x.testBit r
  · rw [ite_eq_left hb, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i r with h | h | h
    · have h1 : i < r + 1 := by omega
      have h2 : ¬ r = i := by omega
      simp [h, h1, h2]
    · subst h
      simp [hb]
    · have h1 : ¬ i < r + 1 := by omega
      have h2 : ¬ i < r := by omega
      have h3 : ¬ r = i := by omega
      simp [h1, h2, h3]
  · rw [ite_eq_right hb, Nat.zero_testBit, Bool.xor_false]
    rcases Nat.lt_trichotomy i r with h | h | h
    · have h1 : i < r + 1 := by omega
      simp [h, h1]
    · subst h
      simp [hb]
    · have h1 : ¬ i < r + 1 := by omega
      have h2 : ¬ i < r := by omega
      simp [h1, h2]

theorem xorSel_toNat (x r : ℕ) (hr : r ≤ 64) : (xorSel x r).toNat = x % 2 ^ r := by
  induction r with
  | zero => simp [xorSel, Nat.mod_one]
  | succ r ih =>
    have hbit : ((1 : UInt64) <<< UInt64.ofNat r).toNat = 2 ^ r := bit_toNat ⟨r, by omega⟩
    rw [xorSel, mod_two_pow_succ_xor]
    by_cases hb : x.testBit r
    · rw [ite_eq_left hb, ite_eq_left hb, UInt64.toNat_xor, ih (by omega), hbit]
    · rw [ite_eq_right hb, ite_eq_right hb, ih (by omega), Nat.xor_zero]

theorem scalar_xorSel (x r : ℕ) :
    scalar (xorSel x r) = ∑ t ∈ Finset.range r,
      if x.testBit t then scalar ((1 : UInt64) <<< UInt64.ofNat t) else 0 := by
  induction r with
  | zero => simp [xorSel, scalar_zero]
  | succ r ih =>
    rw [xorSel, Finset.sum_range_succ, ← ih]
    by_cases hb : x.testBit r
    · rw [ite_eq_left hb, ite_eq_left hb, scalar_add]
    · rw [ite_eq_right hb, ite_eq_right hb, add_zero]

/-- The low `r` index bits select entries of layer `l`. -/
def lam (l r x : ℕ) : W := ∑ t ∈ Finset.range r, if x.testBit t then scalar (B l t) else 0

theorem lam_zero_eq (x r : ℕ) (hr : r ≤ 64) : lam 0 r x = scalar (xorSel x r) := by
  rw [scalar_xorSel, lam]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [beta_zero t (by have := Finset.mem_range.mp ht; omega)]

theorem G_eval_lam (l r x : ℕ) (hl : l ≤ 63) (hr : r ≤ 64) :
    (G l).eval (lam 0 r x) = lam l r x := by
  unfold lam
  rw [G_eval_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht' : t < 64 := by have := Finset.mem_range.mp ht; omega
  by_cases hb : x.testBit t
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact G_eval_beta l t hl ht'
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact G_eval_zero l

/-- Layer `l` of the table is triangular: `q̂_l` kills the first `l` single-bit
words and sends the next one to one. This is what makes every normalizing
constant an inverse and every stored twiddle a value of one polynomial. -/
theorem triangular : ∀ l : ℕ, l < 64 →
    (∀ t < l, scalar (B l t) = 0) ∧ scalar (B l l) = 1 := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
    rw [beta_zero 0 (by omega), show (1 : UInt64) <<< UInt64.ofNat 0 = 1 from by decide]
    rfl
  | succ l ih =>
    intro hl
    obtain ⟨ha, hb⟩ := ih (by omega)
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
    have hGne : G l ≠ 0 := by
      intro h0
      have h := G_eval_beta l l (by omega) (by omega)
      rw [h0, eval_zero, hb] at h
      exact zero_ne_one h
    let Z : Finset W := (Finset.range (2 ^ l)).image (fun x => scalar (xorSel x l))
    have hZcard : Z.card = 2 ^ l := by
      show ((Finset.range (2 ^ l)).image (fun x => scalar (xorSel x l))).card = 2 ^ l
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro x hx x' hx' h
      have hx1 : x < 2 ^ l := Finset.mem_range.mp hx
      have hx2 : x' < 2 ^ l := Finset.mem_range.mp hx'
      have e := congrArg UInt64.toNat (scalar_injective h)
      rwa [xorSel_toNat _ _ (by omega), xorSel_toNat _ _ (by omega), Nat.mod_eq_of_lt hx1,
        Nat.mod_eq_of_lt hx2] at e
    have hZroot : ∀ z ∈ Z, (G l).eval z = 0 := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      rw [← lam_zero_eq x l (by omega), G_eval_lam l l x (by omega) (by omega), lam]
      refine Finset.sum_eq_zero (fun t ht => ?_)
      rw [ha t (Finset.mem_range.mp ht)]
      exact ite_self 0
    have hroots : ∀ w : W, (G l).eval w = 0 → w ∈ Z := by
      intro w hw
      by_contra hwZ
      have hsub : (insert w Z).val ⊆ (G l).roots := by
        intro a ha'
        rw [Polynomial.mem_roots hGne, Polynomial.IsRoot.def]
        rcases Finset.mem_insert.mp (Finset.mem_val.mp ha') with h | h
        · rw [h]; exact hw
        · exact hZroot a h
      have hc := Polynomial.card_le_degree_of_subset_roots hsub
      rw [Finset.card_insert_of_notMem hwZ, hZcard] at hc
      have hd := G_natDegree_le l
      omega
    have hbitS : ((1 : UInt64) <<< UInt64.ofNat (l + 1)).toNat = 2 ^ (l + 1) :=
      bit_toNat ⟨l + 1, hl⟩
    have hbitL : ((1 : UInt64) <<< UInt64.ofNat l).toNat = 2 ^ l := bit_toNat ⟨l, by omega⟩
    have hyeq : scalar (B l (l + 1)) =
        (G l).eval (scalar ((1 : UInt64) <<< UInt64.ofNat (l + 1))) := by
      rw [← beta_zero (l + 1) hl, G_eval_beta l (l + 1) (by omega) hl]
    have hy0 : scalar (B l (l + 1)) ≠ 0 := by
      intro h0
      rw [hyeq] at h0
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hroots _ h0)
      have hx1 : x < 2 ^ l := Finset.mem_range.mp hx
      have e := congrArg UInt64.toNat (scalar_injective hxe)
      rw [xorSel_toNat _ _ (by omega), hbitS, Nat.mod_eq_of_lt hx1] at e
      omega
    have hy1 : scalar (B l (l + 1)) ≠ 1 := by
      intro h1
      have hw : (G l).eval (scalar (((1 : UInt64) <<< UInt64.ofNat (l + 1)) ^^^
          ((1 : UInt64) <<< UInt64.ofNat l))) = 0 := by
        rw [scalar_add, G_eval_add, ← hyeq, h1, ← beta_zero l (by omega),
          G_eval_beta l l (by omega) (by omega), hb]
        exact add_self_W 1
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hroots _ hw)
      have hx1 : x < 2 ^ l := Finset.mem_range.mp hx
      have e := congrArg UInt64.toNat (scalar_injective hxe)
      rw [xorSel_toNat _ _ (by omega), UInt64.toNat_xor, hbitS, hbitL, Nat.mod_eq_of_lt hx1] at e
      have e' := congrArg (fun v : ℕ => v.testBit (l + 1)) e
      have hlow : x.testBit (l + 1) = false :=
        Nat.testBit_lt_two_pow (by omega)
      simp [hlow, Nat.testBit_xor] at e'
    -- the next normalizing constant is a genuine inverse
    have hdne : gf64SqExec (B l (l + 1)) ^^^ B l (l + 1) ≠ 0 := by
      intro h0
      have h := congrArg scalar h0
      rw [scalar_add, scalar_sq, scalar_zero] at h
      have hfac : scalar (B l (l + 1)) * (scalar (B l (l + 1)) + 1) = 0 := by
        rw [← h]; ring
      rcases mul_eq_zero.mp hfac with h2 | h2
      · exact hy0 h2
      · apply hy1
        calc scalar (B l (l + 1)) = scalar (B l (l + 1)) + 1 + 1 := by
              rw [add_assoc, add_self_W, add_zero]
          _ = 1 := by rw [h2, zero_add]
    have hinv := scalar_inv hdne
    rw [scalar_add, scalar_sq, ← factors_eq l (by omega)] at hinv
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [beta_succ l t (by omega) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · rw [ha t h]; ring
      · rw [h, hb]
        have h2 : (1 : W) ^ 2 + 1 = 0 := by rw [one_pow]; exact add_self_W 1
        rw [h2, zero_mul]
    · rw [beta_succ l (l + 1) (by omega) hl]
      exact hinv

/-! ## Code points are subspace-polynomial images of one field element -/

theorem coordinate_eq_G (logN l x : ℕ) (hlog : logN ≤ 64) (hl : l < logN) :
    coordinate (twiddle logN l (x / 2 ^ l / 2)) (x / 2 ^ l) = (G l).eval (lam 0 logN x) := by
  obtain ⟨ha, hb⟩ := triangular l (by omega)
  have e := Finset.sum_range_add (fun t => if x.testBit t then scalar (B l t) else (0 : W))
    (l + 1) (logN - (l + 1))
  rw [Nat.add_sub_cancel' (by omega : l + 1 ≤ logN)] at e
  have h0 : (x / 2 ^ l).testBit 0 = x.testBit l := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero]
  have hu : ∀ u, (x / 2 ^ l / 2).testBit u = x.testBit (l + 1 + u) := by
    intro u
    rw [Nat.div_div_eq_div_mul, ← pow_succ, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hz : ∑ t ∈ Finset.range l, (if x.testBit t then scalar (B l t) else (0 : W)) = 0 := by
    refine Finset.sum_eq_zero (fun t ht => ?_)
    rw [ha t (Finset.mem_range.mp ht)]
    exact ite_self 0
  rw [G_eval_lam l logN x (by omega) hlog, coordinate_eq, twiddle_scalar, lam, e,
    Finset.sum_range_succ, hz, zero_add, hb]
  simp only [h0, hu]
  rw [add_comm]

theorem pointFrom_eq_G (logN x : ℕ) (hlog : logN ≤ 64) : ∀ n j, j + n ≤ logN →
    pointFrom logN n j (x / 2 ^ j) =
      (List.range' j n).map (fun l => (G l).eval (lam 0 logN x)) := by
  intro n
  induction n with
  | zero => intro j _; rfl
  | succ n ih =>
    intro j hj
    have hd : x / 2 ^ j / 2 = x / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [pointFrom, List.range'_succ, List.map_cons, coordinate_eq_G logN j x hlog (by omega),
      hd, ih (j + 1) (by omega)]

theorem deepFrom_eq_G (z : W) : ∀ n j,
    deepFrom n j ((G j).eval z) = (List.range' j n).map (fun l => (G l).eval z) := by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    have e : gf192ScaleGF64Exec (factors.getD j 0)
        (gf192AddExec (gf192SqExec ((G j).eval z)) ((G j).eval z)) = (G (j + 1)).eval z := by
      rw [Additive.scale_mul, gf192SqExec_eq_mul_self]
      simp only [G, eval_mul, eval_C, eval_add, sq]
      rfl
    rw [Aurora.Exec.Scaled.Lch.deepFrom_step, List.range'_succ, List.map_cons, e, ih (j + 1)]

/-- Every code point is the list of normalized subspace-polynomial values at
the field element with the same index. -/
theorem codePoint_eq_deepPoint (m rate i : ℕ) (cap : m + rate ≤ 64) (hi : i < 2 ^ (m + rate)) :
    codePoint m rate i = deepPoint m (rsPoint i) := by
  have h1 := pointFrom_eq_G (m + rate) i cap m 0 (by omega)
  rw [pow_zero, Nat.div_one] at h1
  have hz : lam 0 (m + rate) i = rsPoint i := by
    rw [lam_zero_eq i (m + rate) cap]
    have hx : xorSel i (m + rate) = UInt64.ofNat i := by
      apply UInt64.toNat_inj.mp
      rw [xorSel_toNat _ _ cap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) cap))]
    rw [hx]
    rfl
  have h2 := deepFrom_eq_G (rsPoint i) m 0
  rw [show (G 0).eval (rsPoint i) = rsPoint i from by simp [G]] at h2
  rw [codePoint, h1, hz, deepPoint, h2]

/-- The shifted coset read by the WHIR oracle. `Aurora.BenchMain` tested this
identity at six indices per size. -/
theorem cosetPoint_eq_deepPoint (n rate i : ℕ) (cap : n + rate + 1 ≤ 64)
    (hi : i < 2 ^ (n + rate)) :
    cosetPoint n rate i = deepPoint n (rsPoint (i + 2 ^ (n + rate))) := by
  have hlt : i + 2 ^ (n + rate) < 2 ^ (n + (rate + 1)) := by
    rw [← Nat.add_assoc, pow_succ]; omega
  exact codePoint_eq_deepPoint n (rate + 1) (i + 2 ^ (n + rate)) (by omega) hlt

/-! ## The polynomial of a Boolean table -/

/-- `mle` with polynomial coordinates. -/
def mleP : List W[X] → Tab → W[X]
  | [], f => C (f 0)
  | q :: qs, f =>
    mleP qs (fun i => f (2 * i)) +
      q * (mleP qs (fun i => f (2 * i)) + mleP qs (fun i => f (2 * i + 1)))

theorem mleP_eval (qs : List W[X]) (z : W) : ∀ f : Tab,
    (mleP qs f).eval z = mle (qs.map (fun q => q.eval z)) f := by
  induction qs with
  | nil => intro f; simp [mleP, mle]
  | cons q qs ih =>
    intro f
    simp only [mleP, List.map_cons, mle, eval_add, eval_mul, ih]
    rfl

theorem mleP_add (qs : List W[X]) : ∀ f g : Tab,
    mleP qs (fun i => f i + g i) = mleP qs f + mleP qs g := by
  induction qs with
  | nil => intro f g; simp [mleP]
  | cons q qs ih =>
    intro f g
    simp only [mleP, ih]
    ring

theorem mleP_smul (qs : List W[X]) (c : W) : ∀ f : Tab,
    mleP qs (fun i => c * f i) = C c * mleP qs f := by
  induction qs with
  | nil => intro f; simp [mleP]
  | cons q qs ih =>
    intro f
    simp only [mleP, ih]
    ring

theorem mleP_congr (qs : List W[X]) : ∀ f g : Tab, (∀ i < 2 ^ qs.length, f i = g i) →
    mleP qs f = mleP qs g := by
  induction qs with
  | nil => intro f g h; simp [mleP, h 0 (by simp)]
  | cons q qs ih =>
    intro f g h
    rw [List.length_cons, pow_succ] at h
    simp only [mleP]
    rw [ih (fun i => f (2 * i)) (fun i => g (2 * i)) (fun i hi => h (2 * i) (by omega)),
      ih (fun i => f (2 * i + 1)) (fun i => g (2 * i + 1)) (fun i hi => h (2 * i + 1) (by omega))]

/-- The polynomial whose values on the code domain are the codeword of `f`. -/
def codePoly (n : ℕ) (f : Tab) : W[X] := mleP ((List.range' 0 n).map G) f

theorem codePoly_eval (n : ℕ) (f : Tab) (z : W) :
    (codePoly n f).eval z = mle (deepPoint n z) f := by
  have h := deepFrom_eq_G z n 0
  rw [show (G 0).eval z = z from by simp [G]] at h
  rw [codePoly, mleP_eval, List.map_map, deepPoint, h]
  rfl

/-- The committed symbol at index `i` is a polynomial evaluation. -/
theorem codePoly_eval_coset (n rate i : ℕ) (f : Tab) (cap : n + rate + 1 ≤ 64)
    (hi : i < 2 ^ (n + rate)) :
    (codePoly n f).eval (rsPoint (i + 2 ^ (n + rate))) = mle (cosetPoint n rate i) f := by
  rw [codePoly_eval, cosetPoint_eq_deepPoint n rate i cap hi]

private theorem mleP_natDegree (n : ℕ) : ∀ (j : ℕ) (f : Tab),
    (mleP ((List.range' j n).map G) f).natDegree + 2 ^ j ≤ 2 ^ (j + n) := by
  induction n with
  | zero => intro j f; simp [mleP]
  | succ n ih =>
    intro j f
    have ha := ih (j + 1) (fun i => f (2 * i))
    have hb := ih (j + 1) (fun i => f (2 * i + 1))
    have hq : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have e : j + (n + 1) = j + 1 + n := by omega
    rw [List.range'_succ, List.map_cons, mleP, e]
    have h1 := natDegree_add_le (mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i)))
      (G j * (mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i)) +
        mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i + 1))))
    have h2 := natDegree_mul_le (p := G j)
      (q := mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i)) +
        mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i + 1)))
    have h3 := natDegree_add_le (mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i)))
      (mleP ((List.range' (j + 1) n).map G) (fun i => f (2 * i + 1)))
    have h4 := G_natDegree_le j
    omega

theorem codePoly_natDegree_lt (n : ℕ) (f : Tab) : (codePoly n f).natDegree < 2 ^ n := by
  have h := mleP_natDegree n 0 f
  rw [pow_zero, Nat.zero_add] at h
  exact h

theorem codePoly_zero (n : ℕ) : codePoly n (fun _ => 0) = 0 := by
  have h := mleP_smul ((List.range' 0 n).map G) 0 (fun _ => 0)
  simpa [codePoly] using h

/-- Tables as vectors: the encoding is linear. -/
def codeLin (n : ℕ) : (Fin (2 ^ n) → W) →ₗ[W] W[X] where
  toFun v := codePoly n (fun i => if h : i < 2 ^ n then v ⟨i, h⟩ else 0)
  map_add' v w := by
    unfold codePoly
    rw [← mleP_add]
    congr 1
    funext i
    by_cases h : i < 2 ^ n <;> simp [h]
  map_smul' c v := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul]
    unfold codePoly
    rw [← mleP_smul]
    congr 1
    funext i
    by_cases h : i < 2 ^ n <;> simp [h]

theorem codePoly_eq_codeLin (n : ℕ) (f : Tab) :
    codePoly n f = codeLin n (fun i => f i.val) := by
  show codePoly n f = codePoly n _
  unfold codePoly
  apply mleP_congr
  intro i hi
  have hi' : i < 2 ^ n := by simpa using hi
  simp [hi']

/-- A table is determined by its polynomial. The proof inverts the first
aligned block of the rate-one coset with the executable `inverseCoset`. -/
theorem codeLin_injective (n : ℕ) (hn : n ≤ 63) : Function.Injective (codeLin n) := by
  intro v w h
  have hsub : codeLin n (v - w) = 0 := by rw [map_sub, h, sub_self]
  suffices hz : ∀ u : Fin (2 ^ n) → W, codeLin n u = 0 → u = 0 by
    exact sub_eq_zero.mp (hz _ hsub)
  intro u hu
  let f : Tab := fun i => if h : i < 2 ^ n then u ⟨i, h⟩ else 0
  have hpoly : codePoly n f = 0 := hu
  have hval : ∀ j < 2 ^ n, mle (cosetPoint n 0 j) f = 0 := by
    intro j hj
    rw [← codePoly_eval_coset n 0 j f (by omega) (by simpa using hj), hpoly, eval_zero]
  have hzero : ∀ j < 2 ^ n, mle (cosetPoint n 0 j) (fun _ => (0 : W)) = 0 := by
    intro j hj
    rw [← codePoly_eval_coset n 0 j _ (by omega) (by simpa using hj), codePoly_zero, eval_zero]
  funext i
  have h1 := inverseCoset_of_agreement n 0 0 (fun _ => (0 : W)) f
    (fun j hj => by rw [Nat.mul_zero, Nat.add_zero]; exact (hval j hj).symm) i.val i.isLt
  have h2 := inverseCoset_of_agreement n 0 0 (fun _ => (0 : W)) (fun _ => (0 : W))
    (fun j hj => by rw [Nat.mul_zero, Nat.add_zero]; exact (hzero j hj).symm) i.val i.isLt
  have h3 : f i.val = 0 := h1.symm.trans h2
  simpa [f, i.isLt] using h3

theorem codePoly_injective (n : ℕ) (hn : n ≤ 63) (f g : Tab) (h : codePoly n f = codePoly n g) :
    ∀ j < 2 ^ n, f j = g j := by
  intro j hj
  rw [codePoly_eq_codeLin, codePoly_eq_codeLin] at h
  exact congrFun (codeLin_injective n hn h) ⟨j, hj⟩

/-- Every polynomial of degree below `2^n` is the polynomial of a table. -/
theorem codePoly_surjective (n : ℕ) (hn : n ≤ 63) (P : W[X]) (hP : P.natDegree < 2 ^ n) :
    ∃ f : Tab, codePoly n f = P := by
  have hmem : ∀ v, codeLin n v ∈ Polynomial.degreeLT W (2 ^ n) := by
    intro v
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (Nat.cast_lt.mpr (codePoly_natDegree_lt n _))
  let T' : (Fin (2 ^ n) → W) →ₗ[W] Polynomial.degreeLT W (2 ^ n) :=
    (codeLin n).codRestrict _ hmem
  let T'' : (Fin (2 ^ n) → W) →ₗ[W] (Fin (2 ^ n) → W) :=
    (Polynomial.degreeLTEquiv W (2 ^ n)).toLinearMap ∘ₗ T'
  have hinj : Function.Injective T'' := by
    intro v w h
    have h' : T' v = T' w := (Polynomial.degreeLTEquiv W (2 ^ n)).injective h
    exact codeLin_injective n hn (congrArg Subtype.val h')
  have hsurj : Function.Surjective T'' := LinearMap.surjective_of_injective hinj
  have hPmem : P ∈ Polynomial.degreeLT W (2 ^ n) := by
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr hP)
  obtain ⟨v, hv⟩ := hsurj (Polynomial.degreeLTEquiv W (2 ^ n) ⟨P, hPmem⟩)
  have hT : T' v = ⟨P, hPmem⟩ := (Polynomial.degreeLTEquiv W (2 ^ n)).injective hv
  exact ⟨_, congrArg Subtype.val hT⟩

/-! ## The executable code is the Reed–Solomon code on its domain -/

/-- The evaluation domain of the committed coset. -/
@[expose] def cosetDomain (n rate : ℕ) (i : Fin (2 ^ (n + rate))) : W := rsPoint (i.val + 2 ^ (n + rate))

theorem cosetDomain_apply (n rate : ℕ) (i : Fin (2 ^ (n + rate))) :
    cosetDomain n rate i = rsPoint (i.val + 2 ^ (n + rate)) := rfl

theorem cosetDomain_injective (n rate : ℕ) (cap : n + rate + 1 ≤ 64) :
    Function.Injective (cosetDomain n rate) := by
  intro i j h
  have hb : 2 ^ (n + rate) + 2 ^ (n + rate) ≤ 2 ^ 64 := by
    have h1 : 2 ^ (n + rate + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) cap
    rw [pow_succ] at h1
    omega
  have hi := i.isLt
  have hj := j.isLt
  have e := rsPoint_injective _ _ (by omega) (by omega) h
  exact Fin.ext (by omega)

/-- **The committed words are exactly the Reed–Solomon codewords.** For every
stage geometry the verifier can reach, the set of words
`i ↦ mle (cosetPoint n rate i) g` over all tables `g` equals the set of
evaluations of polynomials of degree below `2^n` on the injective domain
`cosetDomain n rate`. Rate `2^n / 2^(n+rate)`. -/
theorem exec_code_eq_reedSolomon (n rate : ℕ) (cap : n + rate + 1 ≤ 64) :
    Function.Injective (cosetDomain n rate) ∧
    {w : Fin (2 ^ (n + rate)) → W | ∃ g : Tab, ∀ i, w i = mle (cosetPoint n rate i.val) g} =
    {w : Fin (2 ^ (n + rate)) → W | ∃ P : W[X], P.natDegree < 2 ^ n ∧
      ∀ i, w i = P.eval (cosetDomain n rate i)} := by
  refine ⟨cosetDomain_injective n rate cap, ?_⟩
  ext w
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨codePoly n g, codePoly_natDegree_lt n g, fun i => ?_⟩
    rw [hg i, cosetDomain, codePoly_eval_coset n rate i.val g cap i.isLt]
  · rintro ⟨P, hP, hw⟩
    obtain ⟨f, hf⟩ := codePoly_surjective n (by omega) P hP
    refine ⟨f, fun i => ?_⟩
    rw [hw i, ← hf, cosetDomain, codePoly_eval_coset n rate i.val f cap i.isLt]

end AuroraSoundness.ExecWhir

end
end
