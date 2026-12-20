module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.LatticeBackends.FiniteSums

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Proof.MBP

universe u

private theorem finSumInt_natAbs_le :
    {n : Nat} → (f : Fin n → Int) → (finSum intRingModel f).natAbs ≤ finSumNat (fun i => (f i).natAbs)
  | 0, _ => by simp only [finSum, intRingModel, finSumNat, Int.natAbs_zero, Nat.le_refl]
  | n + 1, f => by
    change (f ⟨0, Nat.zero_lt_succ n⟩ + finSum intRingModel (tailFin f)).natAbs ≤
      (f ⟨0, Nat.zero_lt_succ n⟩).natAbs + finSumNat (fun j => (tailFin f j).natAbs)
    have h1 := Int.natAbs_add_le (f ⟨0, Nat.zero_lt_succ n⟩) (finSum intRingModel (tailFin f))
    have h2 := finSumInt_natAbs_le (tailFin f)
    omega

private theorem exists_ne_of_fun_ne {α : Type} [DecidableEq α] :
    {n : Nat} → {f g : Fin n → α} → f ≠ g → ∃ i : Fin n, f i ≠ g i
  | 0, f, g, hne => by
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | n + 1, f, g, hne => by
    if h0 : headFin f = headFin g then
      have htlNe : tailFin f ≠ tailFin g := by
        intro htl
        apply hne
        rw [← consFin_eta f, ← consFin_eta g, h0, htl]
      obtain ⟨j, hj⟩ := exists_ne_of_fun_ne htlNe
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    else
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

/-! ## 1. Rank-`κ ≥ 2` `Module-SIS`, `[LS18]` Gaussian-Norm Invertibility, & Norm-Graded Folding -/

/-- Element of the negacyclic polynomial ring $\mathbb{Z}[X]/(X^d + 1)$ stored as `Fin d → Int`. -/
@[expose] def NegacyclicElem (d : Nat) : Type := Fin d → Int

/-- $\ell_\infty$ coefficient norm $\|a\|_\infty = \max_{i < d} |a_i|$. -/
@[expose] def infNorm {d : Nat} (a : NegacyclicElem d) : Nat :=
  finMaxNat (fun i => (a i).natAbs)

/-- Squared $\ell_2$ Euclidean norm $\|a\|_2^2 = \sum_{i < d} a_i^2$. -/
@[expose] def sqNorm {d : Nat} (a : NegacyclicElem d) : Nat :=
  finSumNat (fun i => (a i).natAbs * (a i).natAbs)

/-- Zero element of $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicZero (d : Nat) : NegacyclicElem d := fun _ => 0

/-- Coefficient-wise addition in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicAdd {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun i => a i + b i

/-- Coefficient-wise subtraction in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicSub {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun i => a i - b i

/-- Integer scalar multiplication in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicScale {d : Nat} (c : Int) (a : NegacyclicElem d) : NegacyclicElem d :=
  fun i => c * a i

/-- Exact negacyclic convolution $(a \cdot b) \bmod (X^d + 1)$:
coefficient $k$ sums $+a_i b_{k-i}$ for $i \le k$ and $-a_i b_{d+k-i}$ for $i > k$. -/
@[expose] def negacyclicMul {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun k =>
    finSum intRingModel (fun i : Fin d =>
      if h : i.val ≤ k.val then
        a i * b ⟨k.val - i.val, Nat.sub_lt_of_lt k.isLt⟩
      else
        -(a i * b ⟨d + k.val - i.val, Nat.sub_lt_right_of_lt_add
          (Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right _ _))
          (Nat.add_lt_add_left (Nat.lt_of_not_ge h) _)⟩))

theorem negacyclicAdd_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicAdd a b) ≤ infNorm a + infNorm b := by
  unfold infNorm negacyclicAdd
  rw [finMaxNat_le_iff]
  intro i
  have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
  have hb : (b i).natAbs ≤ finMaxNat (fun j => (b j).natAbs) := le_finMaxNat (fun j => (b j).natAbs) i
  have hab := Int.natAbs_add_le (a i) (b i)
  omega

theorem negacyclicSub_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicSub a b) ≤ infNorm a + infNorm b := by
  unfold infNorm negacyclicSub
  rw [finMaxNat_le_iff]
  intro i
  have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
  have hb : (b i).natAbs ≤ finMaxNat (fun j => (b j).natAbs) := le_finMaxNat (fun j => (b j).natAbs) i
  have hsub : (a i - b i).natAbs ≤ (a i).natAbs + (b i).natAbs := by
    have h1 := Int.natAbs_add_le (a i) (-b i)
    rw [Int.natAbs_neg] at h1
    exact h1
  omega

theorem negacyclicMul_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicMul a b) ≤ d * (infNorm a * infNorm b) := by
  unfold infNorm negacyclicMul
  rw [finMaxNat_le_iff]
  intro k
  refine Nat.le_trans (finSumInt_natAbs_le _) ?_
  refine finSumNat_le_mul_bound _ ?_
  intro i
  by_cases h : i.val ≤ k.val
  · simp only [h, ↓reduceDIte, Int.natAbs_mul]
    have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
    have hb : (b ⟨k.val - i.val, by omega⟩).natAbs ≤ finMaxNat (fun j => (b j).natAbs) :=
      le_finMaxNat (fun j => (b j).natAbs) ⟨k.val - i.val, by omega⟩
    exact Nat.mul_le_mul ha hb
  · simp only [h, ↓reduceDIte, Int.natAbs_neg, Int.natAbs_mul]
    have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
    have hb : (b ⟨d + k.val - i.val, by omega⟩).natAbs ≤ finMaxNat (fun j => (b j).natAbs) :=
      le_finMaxNat (fun j => (b j).natAbs) ⟨d + k.val - i.val, by omega⟩
    exact Nat.mul_le_mul ha hb

theorem negacyclicMul_sub_right {d : Nat} (a u v : NegacyclicElem d) (k : Fin d) :
    negacyclicMul a (negacyclicSub u v) k = negacyclicMul a u k - negacyclicMul a v k := by
  unfold negacyclicMul negacyclicSub
  refine Eq.trans ?_ (finSum_sub intRingModel _ _)
  apply congrArg (finSum intRingModel)
  funext i
  split
  · exact Int.mul_sub _ _ _
  · dsimp only [ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
    rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_add]

/-- Vector $\ell_\infty$ norm over a module vector `Fin n → NegacyclicElem d`. -/
@[expose] def vecInfNorm {n d : Nat} (w : Fin n → NegacyclicElem d) : Nat :=
  finMaxNat (fun j => infNorm (w j))

/-- Vector addition of module vectors over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def vecAdd {n d : Nat} (u v : Fin n → NegacyclicElem d) : Fin n → NegacyclicElem d :=
  fun j => negacyclicAdd (u j) (v j)

/-- Vector subtraction of module vectors over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def vecSub {n d : Nat} (u v : Fin n → NegacyclicElem d) : Fin n → NegacyclicElem d :=
  fun j => negacyclicSub (u j) (v j)

/-- Left ring-scalar multiplication on a module vector `c · w`. -/
@[expose] def vecRingScale {n d : Nat} (c : NegacyclicElem d) (w : Fin n → NegacyclicElem d) :
    Fin n → NegacyclicElem d :=
  fun j => negacyclicMul c (w j)

/-- Centered modular reduction into $(-q/2, q/2]$ (identity when `q = 0`). -/
@[expose] def centerMod (q : Nat) (z : Int) : Int :=
  if q == 0 then z
  else
    let r := z % (q : Int)
    if 2 * r > (q : Int) then r - (q : Int) else r

theorem centerMod_dvd_diff (q : Nat) (z : Int) : (q : Int) ∣ (z - centerMod q z) := by
  unfold centerMod
  split
  · rw [Int.sub_self]
    exact ⟨0, (Int.mul_zero _).symm⟩
  · have hDiv : (q : Int) * (z / (q : Int)) + z % (q : Int) = z := by
      rw [Int.mul_comm]
      exact Int.ediv_mul_add_emod z (q : Int)
    dsimp only
    split
    · refine ⟨z / (q : Int) + 1, ?_⟩
      rw [Int.mul_add, Int.mul_one, Int.sub_eq_iff_eq_add, Int.add_assoc,
        Int.add_comm (q : Int), Int.sub_add_cancel, hDiv]
    · exact ⟨z / (q : Int), Int.sub_eq_iff_eq_add.mpr hDiv.symm⟩

theorem dvd_sub_of_centerMod_eq {q : Nat} {x y : Int} (h : centerMod q x = centerMod q y) :
    (q : Int) ∣ (x - y) := by
  have hx := centerMod_dvd_diff q x
  rw [h] at hx
  have d := Int.dvd_sub hx (centerMod_dvd_diff q y)
  rw [Int.sub_sub, Int.add_comm (centerMod q y), Int.sub_add_cancel] at d
  exact d

/-- Rank-$\kappa \times n$ `Module-SIS` commitment matrix over $\mathbb{Z}[X]/(X^d + 1)$. -/
structure ModuleSisMatrix (κ n d : Nat) where
  entry : Fin κ → Fin n → NegacyclicElem d

/-- Unreduced `Module-SIS` matrix-vector product `A · w` over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def rawSis {κ n d : Nat} (A : ModuleSisMatrix κ n d) (w : Fin n → NegacyclicElem d) :
    Fin κ → NegacyclicElem d :=
  fun row coeff => finSum intRingModel (fun col : Fin n => negacyclicMul (A.entry row col) (w col) coeff)

/-- Centered mod-`q` `Module-SIS` commitment `commitSis q A w`. -/
@[expose] def commitSis (q : Nat) {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (w : Fin n → NegacyclicElem d) : Fin κ → NegacyclicElem d :=
  fun row coeff => centerMod q (rawSis A w row coeff)

theorem rawSis_vecSub {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (w₁ w₂ : Fin n → NegacyclicElem d) (row : Fin κ) (coeff : Fin d) :
    rawSis A (vecSub w₁ w₂) row coeff = rawSis A w₁ row coeff - rawSis A w₂ row coeff := by
  unfold rawSis vecSub
  refine Eq.trans ?_ (finSum_sub intRingModel _ _)
  apply congrArg (finSum intRingModel)
  funext col
  exact negacyclicMul_sub_right _ _ _ _

/-- Rank safety predicate `ModuleRankSafe κ := 2 ≤ κ`, forbidding rank-1 Ring-SIS smooth-conductor
filtration attacks. -/
@[expose] def ModuleRankSafe (κ : Nat) : Prop := 2 ≤ κ

/-- Closed non-schematic witness inhabiting `ModuleRankSafe`. -/
theorem moduleRankSafe_witness : ModuleRankSafe 2 := Nat.le_refl 2

/-- Gaussian norm squared `y₀² + y₁²` in $\mathbb{Z}[i]$ (`[LS18]` invertibility carrier). -/
@[expose] def gaussianNormSq (y0 y1 : Int) : Int := y0 * y0 + y1 * y1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- **`[LS18]` / `PikkuFold` Gaussian-Norm Invertibility Mod Prime (`gaussian_norm_unit_mod_prime`):**
If `p > 0`, `p ∣ (r² + 1)`, `p` divides either `y₀ + r·y₁` or `y₀ - r·y₁`, and
`y₀² + y₁² < p`, then `y₀ = 0 ∧ y₁ = 0` (`0` Mathlib, `0 Classical.choice`). -/
theorem gaussian_norm_unit_mod_prime (p : Nat) (hp : 0 < p) (r y0 y1 : Int)
    (hr : (p : Int) ∣ (r * r + 1))
    (hdiv : (p : Int) ∣ (y0 + r * y1) ∨ (p : Int) ∣ (y0 - r * y1))
    (hnorm : gaussianNormSq y0 y1 < (p : Int)) :
    y0 = 0 ∧ y1 = 0 := by
  have hProdDvd : (p : Int) ∣ ((y0 + r * y1) * (y0 - r * y1)) := by
    cases hdiv with
    | inl h1 =>
      obtain ⟨k, hk⟩ := h1
      exact ⟨k * (y0 - r * y1), by rw [hk, Int.mul_assoc]⟩
    | inr h2 =>
      obtain ⟨k, hk⟩ := h2
      exact ⟨(y0 + r * y1) * k, by rw [hk, ← Int.mul_assoc, Int.mul_comm (y0 + r * y1) (p : Int), Int.mul_assoc]⟩
  have hQuadId :
      (y0 + r * y1) * (y0 - r * y1) + (r * r + 1) * (y1 * y1) = gaussianNormSq y0 y1 := by
    unfold gaussianNormSq
    have h1 : (y0 + r * y1) * (y0 - r * y1) = y0 * y0 - (r * r) * (y1 * y1) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have hCross : r * y1 * y0 = y0 * (r * y1) := Int.mul_comm (r * y1) y0
      have hSq : r * y1 * (r * y1) = (r * r) * (y1 * y1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc y1 r y1, Int.mul_comm y1 r, Int.mul_assoc r y1 y1, ← Int.mul_assoc]
      omega
    have h2 : (r * r + 1) * (y1 * y1) = (r * r) * (y1 * y1) + y1 * y1 := by
      rw [Int.add_mul, Int.one_mul]
    omega
  have hNormDvd : (p : Int) ∣ gaussianNormSq y0 y1 := by
    obtain ⟨k1, hk1⟩ := hProdDvd
    obtain ⟨k2, hk2⟩ := hr
    refine ⟨k1 + k2 * (y1 * y1), ?_⟩
    rw [Int.mul_add, ← hk1, ← Int.mul_assoc, ← hk2]
    exact hQuadId.symm
  have hSq0 : 0 ≤ y0 * y0 := int_sq_nonneg y0
  have hSq1 : 0 ≤ y1 * y1 := int_sq_nonneg y1
  have hNormNonneg : 0 ≤ gaussianNormSq y0 y1 := by
    unfold gaussianNormSq; omega
  obtain ⟨k, hk⟩ := hNormDvd
  have hkZero : k = 0 := by
    by_cases hkz : k = 0
    · exact hkz
    · by_cases hkpos : 1 ≤ k
      · have hge : (p : Int) * 1 ≤ (p : Int) * k :=
          Int.mul_le_mul_of_nonneg_left hkpos (by omega)
        omega
      · have hkneg : k ≤ -1 := by omega
        have hle : (p : Int) * k ≤ (p : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hkneg (by omega)
        omega
  have hNormZero : y0 * y0 + y1 * y1 = 0 := by
    unfold gaussianNormSq at hk
    rw [hkZero, Int.mul_zero] at hk
    exact hk
  have hy0Sq : y0 * y0 = 0 := by omega
  have hy1Sq : y1 * y1 = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp hy0Sq).elim id id, (Int.mul_eq_zero.mp hy1Sq).elim id id⟩

/-- Concrete `Q_6^*` prime `(229, 107)` instantiation of `[LS18]` invertibility for `|y₀|, |y₁| ≤ 8`. -/
theorem gaussian_norm_unit_q6_star (y0 y1 : Int)
    (hdiv : (229 : Int) ∣ (y0 + 107 * y1) ∨ (229 : Int) ∣ (y0 - 107 * y1))
    (hy0 : y0.natAbs ≤ 8) (hy1 : y1.natAbs ≤ 8) :
    y0 = 0 ∧ y1 = 0 ∧ gaussianNormSq y0 y1 = 0 := by
  have hr : (229 : Int) ∣ (107 * 107 + 1) := ⟨50, by decide⟩
  have hSq0 : y0 * y0 ≤ 64 := by
    have hAbs : (y0 * y0).natAbs = y0.natAbs * y0.natAbs := Int.natAbs_mul y0 y0
    have hLe : y0.natAbs * y0.natAbs ≤ 64 := Nat.mul_le_mul hy0 hy0
    have hNonneg : 0 ≤ y0 * y0 := int_sq_nonneg y0
    omega
  have hSq1 : y1 * y1 ≤ 64 := by
    have hAbs : (y1 * y1).natAbs = y1.natAbs * y1.natAbs := Int.natAbs_mul y1 y1
    have hLe : y1.natAbs * y1.natAbs ≤ 64 := Nat.mul_le_mul hy1 hy1
    have hNonneg : 0 ≤ y1 * y1 := int_sq_nonneg y1
    omega
  have ⟨h0, h1⟩ := gaussian_norm_unit_mod_prime 229 (by decide) 107 y0 y1 hr hdiv
    (by unfold gaussianNormSq; omega)
  exact ⟨h0, h1, by unfold gaussianNormSq; rw [h0, h1]; rfl⟩

/-- Iterative `K`-term linear witness fold $w_0 + \sum_{j=0}^{m-1} c_j \cdot w_j$. -/
@[expose] def foldWitnessVec {n d : Nat} (w0 : Fin n → NegacyclicElem d) :
    (m : Nat) → (Fin m → NegacyclicElem d) → (Fin m → (Fin n → NegacyclicElem d)) →
    (Fin n → NegacyclicElem d)
  | 0, _, _ => w0
  | m + 1, cs, ws =>
    vecAdd (foldWitnessVec w0 m (tailFin cs) (tailFin ws))
           (vecRingScale (headFin cs) (headFin ws))

private theorem vecAdd_infNorm_le {n d : Nat} (u v : Fin n → NegacyclicElem d) :
    vecInfNorm (vecAdd u v) ≤ vecInfNorm u + vecInfNorm v := by
  unfold vecInfNorm vecAdd
  rw [finMaxNat_le_iff]
  intro j
  have hu : infNorm (u j) ≤ finMaxNat (fun i => infNorm (u i)) := le_finMaxNat (fun i => infNorm (u i)) j
  have hv : infNorm (v j) ≤ finMaxNat (fun i => infNorm (v i)) := le_finMaxNat (fun i => infNorm (v i)) j
  have hsum := negacyclicAdd_infNorm_le (u j) (v j)
  omega

private theorem vecSub_infNorm_le {n d : Nat} (u v : Fin n → NegacyclicElem d) :
    vecInfNorm (vecSub u v) ≤ vecInfNorm u + vecInfNorm v := by
  unfold vecInfNorm vecSub
  rw [finMaxNat_le_iff]
  intro j
  have hu : infNorm (u j) ≤ finMaxNat (fun i => infNorm (u i)) := le_finMaxNat (fun i => infNorm (u i)) j
  have hv : infNorm (v j) ≤ finMaxNat (fun i => infNorm (v i)) := le_finMaxNat (fun i => infNorm (v i)) j
  have hsub := negacyclicSub_infNorm_le (u j) (v j)
  omega

private theorem foldWitnessVec_bound_aux {n d B_in B_op : Nat}
    (w0 : Fin n → NegacyclicElem d) (hw0 : vecInfNorm w0 ≤ B_in) :
    (m : Nat) →
    (cs : Fin m → NegacyclicElem d) →
    (ws : Fin m → (Fin n → NegacyclicElem d)) →
    (hws : ∀ j : Fin m, vecInfNorm (ws j) ≤ B_in) →
    (hop : ∀ (j : Fin m) (i : Fin n), infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) →
    vecInfNorm (foldWitnessVec w0 m cs ws) ≤ B_in + m * (B_op * B_in)
  | 0, _, _, _, _ => by
    unfold foldWitnessVec
    omega
  | m + 1, cs, ws, hws, hop => by
    unfold foldWitnessVec
    have hTail := foldWitnessVec_bound_aux w0 hw0 m (tailFin cs) (tailFin ws)
      (fun j => hws ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j i => hop ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i)
    have hHead : vecInfNorm (vecRingScale (headFin cs) (headFin ws)) ≤ B_op * B_in := by
      unfold vecInfNorm vecRingScale headFin
      rw [finMaxNat_le_iff]
      intro i
      have h1 := hop ⟨0, Nat.zero_lt_succ m⟩ i
      have h2 : infNorm (ws ⟨0, Nat.zero_lt_succ m⟩ i) ≤ vecInfNorm (ws ⟨0, Nat.zero_lt_succ m⟩) :=
        le_finMaxNat (fun l => infNorm (ws ⟨0, Nat.zero_lt_succ m⟩ l)) i
      have h3 := hws ⟨0, Nat.zero_lt_succ m⟩
      exact Nat.le_trans h1 (Nat.mul_le_mul_left B_op (Nat.le_trans h2 h3))
    have hSum := vecAdd_infNorm_le (foldWitnessVec w0 m (tailFin cs) (tailFin ws))
      (vecRingScale (headFin cs) (headFin ws))
    have hStep : (m + 1) * (B_op * B_in) = m * (B_op * B_in) + B_op * B_in := Nat.succ_mul m (B_op * B_in)
    omega

/-- **Norm-Graded `K`-Fold Bound (`normGraded_k_fold_bound`):**
Across `K ≥ 1` linear folds $w_{\text{acc}} = w_0 + \sum_{j=1}^{K-1} c_j \cdot w_j$ with input norm
`≤ B_in` and challenge-operator expansion `≤ B_op`, the accumulated witness satisfies
`‖w_acc‖_∞ ≤ B_in + (K - 1) * B_op * B_in`. -/
theorem normGraded_k_fold_bound {n d K B_in B_op : Nat}
    (w0 : Fin n → NegacyclicElem d)
    (cs : Fin (K - 1) → NegacyclicElem d)
    (ws : Fin (K - 1) → (Fin n → NegacyclicElem d))
    (hw0 : vecInfNorm w0 ≤ B_in)
    (hws : ∀ j : Fin (K - 1), vecInfNorm (ws j) ≤ B_in)
    (hop : ∀ (j : Fin (K - 1)) (i : Fin n),
      infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) :
    vecInfNorm (foldWitnessVec w0 (K - 1) cs ws) ≤ B_in + (K - 1) * (B_op * B_in) :=
  foldWitnessVec_bound_aux w0 hw0 (K - 1) cs ws hws hop

/-- Non-trivial short mod-`q` `Module-SIS` kernel solution predicate:
rank `κ ≥ 2`, norm `≤ B`, genuinely **nonzero mod `q`**, and `A · Δw ≡ 0 (mod q)`. -/
@[expose] def IsModuleSisKernelSol (q : Nat) {κ n d : Nat}
    (A : ModuleSisMatrix κ n d) (B : Nat) (Δw : Fin n → NegacyclicElem d) : Prop :=
  ModuleRankSafe κ ∧
  vecInfNorm Δw ≤ B ∧
  (∃ j : Fin n, ∃ t : Fin d, ¬ ((q : Int) ∣ Δw j t)) ∧
  (∀ row : Fin κ, ∀ t : Fin d, (q : Int) ∣ rawSis A Δw row t)

/-- Closed non-schematic witness inhabiting `IsModuleSisKernelSol` at `κ = 2, n = 2, d = 1, q = 17`. -/
theorem isModuleSisKernelSol_witness :
    IsModuleSisKernelSol 17
      ({ entry := fun (row : Fin 2) (col : Fin 2) (_ : Fin 1) =>
           if col.val = 0 then (row.val + 1 : Int) else -((row.val + 1 : Int)) } : ModuleSisMatrix 2 2 1)
      1 (fun _ _ => 1) := by
  refine ⟨moduleRankSafe_witness, ?_, ?_, ?_⟩
  · decide
  · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    intro ⟨k, hk⟩
    dsimp only at hk
    omega
  · intro row t
    have ht : t = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst ht
    have hrow : row = ⟨0, by decide⟩ ∨ row = ⟨1, by decide⟩ := by
      rcases row with ⟨r, hr⟩
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hrow with rfl | rfl <;> exact ⟨0, by decide⟩

/-- **Two-Transcript `Module-SIS` Extraction / Collision Theorem (`two_transcript_moduleSis_extract_or_collision`):**
When `2 * B_acc < q` and `ModuleRankSafe κ`, any two distinct short openings `w₁ ≠ w₂`
(`‖wᵢ‖_∞ ≤ B_acc`) of the same centered mod-`q` commitment yield a genuinely **nonzero-mod-`q`**
short `Module-SIS` kernel solution `Δw = w₁ - w₂` with `‖Δw‖_∞ ≤ 2 * B_acc < q`. -/
theorem two_transcript_moduleSis_extract_or_collision
    {q κ n d B_acc : Nat}
    (A : ModuleSisMatrix κ n d)
    (hRank : ModuleRankSafe κ)
    (hBound : 2 * B_acc < q)
    (w₁ w₂ : Fin n → NegacyclicElem d)
    (hShort1 : vecInfNorm w₁ ≤ B_acc)
    (hShort2 : vecInfNorm w₂ ≤ B_acc)
    (hDiff : w₁ ≠ w₂)
    (hColl : commitSis q A w₁ = commitSis q A w₂) :
    IsModuleSisKernelSol q A (2 * B_acc) (vecSub w₁ w₂) := by
  have hNorm : vecInfNorm (vecSub w₁ w₂) ≤ 2 * B_acc := by
    have hSub := vecSub_infNorm_le w₁ w₂
    omega
  have hNonZeroModQ : ∃ j : Fin n, ∃ t : Fin d, ¬ ((q : Int) ∣ vecSub w₁ w₂ j t) := by
    have hPairNe : (fun (p : Fin n) => w₁ p) ≠ (fun (p : Fin n) => w₂ p) := hDiff
    -- Constructively locate a differing coordinate `(j, t)` using decidable equality on `Int`.
    have hEx : ∃ j : Fin n, w₁ j ≠ w₂ j := by
      -- Induct on `n` via `Decidable` coordinate scan:
      let rec findJ : {m : Nat} → (u v : Fin m → NegacyclicElem d) → u ≠ v → ∃ j : Fin m, u j ≠ v j
        | 0, u, v, h => by exfalso; apply h; funext j; exact Fin.elim0 j
        | m + 1, u, v, h => by
          by_cases h0 : headFin u = headFin v
          · have htl : tailFin u ≠ tailFin v := by
              intro hEq
              apply h
              rw [← consFin_eta u, ← consFin_eta v, h0, hEq]
            obtain ⟨j, hj⟩ := findJ (tailFin u) (tailFin v) htl
            exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
          · exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
      exact findJ w₁ w₂ hPairNe
    obtain ⟨j, hj⟩ := hEx
    obtain ⟨t, ht⟩ := exists_ne_of_fun_ne hj
    refine ⟨j, t, ?_⟩
    intro ⟨k, hk⟩
    have hDeltaAbs : (vecSub w₁ w₂ j t).natAbs ≤ 2 * B_acc := by
      have h1 : (vecSub w₁ w₂ j t).natAbs ≤ infNorm (vecSub w₁ w₂ j) :=
        le_finMaxNat (fun l => (vecSub w₁ w₂ j l).natAbs) t
      have h2 : infNorm (vecSub w₁ w₂ j) ≤ vecInfNorm (vecSub w₁ w₂) :=
        le_finMaxNat (fun l => infNorm (vecSub w₁ w₂ l)) j
      omega
    have hMulAbs : (vecSub w₁ w₂ j t).natAbs = q * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    cases hkAbs : k.natAbs with
    | zero =>
      have hz : (vecSub w₁ w₂ j t).natAbs = 0 := by rw [hMulAbs, hkAbs, Nat.mul_zero]
      have hEq0 : w₁ j t - w₂ j t = 0 := Int.natAbs_eq_zero.mp hz
      exact ht (by omega)
    | succ k' =>
      have hGe : q ≤ (vecSub w₁ w₂ j t).natAbs := by
        rw [hMulAbs, hkAbs, Nat.mul_succ]
        omega
      omega
  have hKernel : ∀ row : Fin κ, ∀ t : Fin d, (q : Int) ∣ rawSis A (vecSub w₁ w₂) row t := by
    intro row t
    rw [rawSis_vecSub]
    have hRowEq : commitSis q A w₁ row t = commitSis q A w₂ row t :=
      congrFun (congrFun hColl row) t
    exact dvd_sub_of_centerMod_eq hRowEq
  exact ⟨hRank, hNorm, hNonZeroModQ, hKernel⟩

/- Multiplication by two ring elements commutes as an action on coefficients.
   Expanding signed shifts avoids any assumption of scalar linearity for A. -/
private def shiftIndex {d : Nat} (k i : Fin d) : Fin d :=
  if h : i.val ≤ k.val then ⟨k.val - i.val, Nat.sub_lt_of_lt k.isLt⟩
  else ⟨d + k.val - i.val, Nat.sub_lt_right_of_lt_add
    (Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right _ _))
    (Nat.add_lt_add_left (Nat.lt_of_not_ge h) _)⟩

private def shiftFactor {d : Nat} (a : NegacyclicElem d) (k i : Fin d) : Int :=
  if i.val ≤ k.val then a i else -(a i)

private theorem asShiftSum {d : Nat} (a v : NegacyclicElem d) (k : Fin d) :
    negacyclicMul a v k =
      finSum intRingModel (fun i => shiftFactor a k i * v (shiftIndex k i)) := by
  unfold negacyclicMul
  apply congrArg (finSum intRingModel)
  funext i
  by_cases h : i.val ≤ k.val <;> simp only [shiftIndex, shiftFactor, h, ↓reduceDIte,
    ↓reduceIte, Int.neg_mul]

private theorem shiftComm {d : Nat} (a b v : NegacyclicElem d) (k i j : Fin d) :
    shiftFactor a k i * (shiftFactor b (shiftIndex k i) j *
      v (shiftIndex (shiftIndex k i) j)) =
    shiftFactor b k j * (shiftFactor a (shiftIndex k j) i *
      v (shiftIndex (shiftIndex k j) i)) := by
  have val (l r : Fin d) : (shiftIndex l r).val =
      if r.val ≤ l.val then l.val - r.val else d + l.val - r.val := by
    unfold shiftIndex
    split <;> rfl
  have idx : shiftIndex (shiftIndex k i) j = shiftIndex (shiftIndex k j) i := by
    apply Fin.ext
    simp only [val]
    split <;> split <;> split <;> split <;> omega
  rw [idx, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (shiftFactor b k j)]
  apply congrArg (· * v (shiftIndex (shiftIndex k j) i))
  simp only [shiftFactor, val]
  split <;> split <;> split <;> split <;>
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> first | rfl | omega

private theorem mulIntSum (c : Int) {n : Nat} (v : Fin n → Int) :
    c * finSum intRingModel v = finSum intRingModel (fun j => c * v j) :=
  mul_finSum intRingModel c v

theorem negacyclicMul_left_comm {d : Nat} (a b v : NegacyclicElem d) :
    negacyclicMul a (negacyclicMul b v) = negacyclicMul b (negacyclicMul a v) := by
  funext k
  simp only [asShiftSum, mulIntSum]
  rw [finSum_swap intRingModel]
  exact congrArg (finSum intRingModel) (funext fun j =>
    congrArg (finSum intRingModel) (funext fun i => shiftComm a b v k i j))

theorem rawSis_vecRingScale {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (ρ : NegacyclicElem d) (w : Fin n → NegacyclicElem d) :
    rawSis A (vecRingScale ρ w) = vecRingScale ρ (rawSis A w) := by
  funext row k
  unfold vecRingScale
  rw [asShiftSum ρ (rawSis A w row) k]
  unfold rawSis
  simp only [negacyclicMul_left_comm (A.entry row _) ρ, mulIntSum]
  rw [finSum_swap intRingModel (fun i j =>
    shiftFactor ρ k i * negacyclicMul (A.entry row j) (w j) (shiftIndex k i))]
  exact congrArg (finSum intRingModel) (funext fun j => asShiftSum ρ
    (negacyclicMul (A.entry row j) (w j)) k)

private theorem dvd_intSum (q : Int) : {n : Nat} → (v : Fin n → Int) →
    (∀ i, q ∣ v i) → q ∣ finSum intRingModel v
  | 0, _, _ => Int.dvd_zero _
  | n + 1, v, h => Int.dvd_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (dvd_intSum q (tailFin v) (fun i => h i.succ))

private theorem negacyclicMul_congr_mod {d : Nat} {q : Int} (ρ u v : NegacyclicElem d)
    (h : ∀ k, q ∣ u k - v k) (k : Fin d) :
    q ∣ negacyclicMul ρ u k - negacyclicMul ρ v k := by
  rw [← negacyclicMul_sub_right, asShiftSum]
  exact dvd_intSum q _ fun i => Int.dvd_mul_of_dvd_right (h (shiftIndex k i))

/-- Scaled variant of the depth-zero binding reduction in Akita Lemma 4.3.
Only the two actual applications of the operator bound are needed. No
division by either challenge is required, even over a composite modulus. -/
theorem akita_lemma43_crossMul_extract_sound {q κ n d B_op B_w : Nat}
    (A : ModuleSisMatrix κ n d) (hRank : ModuleRankSafe κ)
    (y : Fin κ → NegacyclicElem d) (ρ₁ ρ₂ : NegacyclicElem d)
    (w₁ w₂ : Fin n → NegacyclicElem d)
    (hOpen₁ : ∀ row k, (q : Int) ∣ rawSis A w₁ row k - negacyclicMul ρ₁ (y row) k)
    (hOpen₂ : ∀ row k, (q : Int) ∣ rawSis A w₂ row k - negacyclicMul ρ₂ (y row) k)
    (hw₁ : vecInfNorm w₁ ≤ B_w) (hw₂ : vecInfNorm w₂ ≤ B_w)
    (hop₂ : vecInfNorm (vecRingScale ρ₂ w₁) ≤ B_op * vecInfNorm w₁)
    (hop₁ : vecInfNorm (vecRingScale ρ₁ w₂) ≤ B_op * vecInfNorm w₂)
    (hBound : 2 * (B_op * B_w) < q)
    (hne : vecSub (vecRingScale ρ₂ w₁) (vecRingScale ρ₁ w₂) ≠ fun _ => negacyclicZero d) :
    IsModuleSisKernelSol q A (2 * (B_op * B_w))
      (vecSub (vecRingScale ρ₂ w₁) (vecRingScale ρ₁ w₂)) := by
  apply two_transcript_moduleSis_extract_or_collision A hRank hBound _ _
    (Nat.le_trans hop₂ (Nat.mul_le_mul_left _ hw₁))
    (Nat.le_trans hop₁ (Nat.mul_le_mul_left _ hw₂))
  · intro he
    apply hne
    rw [he]
    funext j t
    exact Int.sub_self _
  · funext row k
    unfold commitSis
    rw [rawSis_vecRingScale, rawSis_vecRingScale]
    have h₁ := negacyclicMul_congr_mod ρ₂ _ _ (hOpen₁ row) k
    have h₂ := negacyclicMul_congr_mod ρ₁ _ _ (hOpen₂ row) k
    rw [negacyclicMul_left_comm ρ₂ ρ₁] at h₁
    have h := Int.dvd_sub h₁ h₂
    have cancel (a b c : Int) : a - c - (b - c) = a - b := by omega
    rw [cancel] at h
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    have hq : (q == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    unfold vecRingScale centerMod
    simp only [hq, Bool.false_eq_true, ↓reduceIte, he]

/-- Rank two over Z[X]/(X²+1), with challenges 1 and X and nonzero target. -/
theorem akita_crossMul_rank2_witness :
    let one : NegacyclicElem 2 := fun t => if t.val = 0 then 1 else 0
    let x : NegacyclicElem 2 := fun t => if t.val = 0 then 0 else 1
    let y : Fin 2 → NegacyclicElem 2 := fun r => negacyclicScale (r.val + 1 : Int) one
    let A : ModuleSisMatrix 2 2 2 := ⟨fun r j => if j.val = 0 then y r else negacyclicScale (-1) (y r)⟩
    let w₁ : Fin 2 → NegacyclicElem 2 := fun j => if j.val = 0 then one else negacyclicZero 2
    let w₂ : Fin 2 → NegacyclicElem 2 := fun j => if j.val = 0 then negacyclicAdd x one else one
    IsModuleSisKernelSol 17 A 2 (vecSub (vecRingScale x w₁) (vecRingScale one w₂)) := by
  intro one x y A w₁ w₂
  apply akita_lemma43_crossMul_extract_sound (B_op := 1) (B_w := 1)
    A moduleRankSafe_witness y one x w₁ w₂
  all_goals first | decide +revert | (intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide))

/-- **Wraparound Forgery Counterexample (`moduleSis_wraparound_forgery_counterexample`):**
When the slack condition `2 * B_acc < q` is violated (`B_acc = q`, so `2 * B_acc ≥ q`),
`w₁ = (q, …)` and `w₂ = 0` are distinct openings within `B_acc` that collide mod `q` for **every**
matrix `A`, yet `Δw = w₁ - w₂ ≡ 0 (mod q)` fails to produce a non-trivial mod-`q` kernel vector. -/
theorem moduleSis_wraparound_forgery_counterexample (q : Nat) (hq : 0 < q) (κ : Nat)
    (A : ModuleSisMatrix κ 1 1) :
    let w₁ : Fin 1 → NegacyclicElem 1 := fun _ _ => (q : Int)
    let w₂ : Fin 1 → NegacyclicElem 1 := fun _ _ => 0
    vecInfNorm w₁ ≤ q ∧
    vecInfNorm w₂ ≤ q ∧
    w₁ ≠ w₂ ∧
    commitSis q A w₁ = commitSis q A w₂ ∧
    ¬ IsModuleSisKernelSol q A (2 * q) (vecSub w₁ w₂) := by
  intro w₁ w₂
  have hw1Norm : vecInfNorm w₁ ≤ q := by
    unfold vecInfNorm
    rw [finMaxNat_le_iff]
    intro _
    unfold infNorm
    rw [finMaxNat_le_iff]
    intro _
    dsimp only [w₁]
    rw [Int.natAbs_natCast]
    exact Nat.le_refl q
  have hw2Norm : vecInfNorm w₂ ≤ q := by
    unfold vecInfNorm
    rw [finMaxNat_le_iff]
    intro _
    unfold infNorm
    rw [finMaxNat_le_iff]
    intro _
    exact Nat.zero_le q
  have hNe : w₁ ≠ w₂ := by
    intro h
    have hv : (q : Int) = 0 := congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
    omega
  have hColl : commitSis q A w₁ = commitSis q A w₂ := by
    funext row coeff
    have hc0 : coeff = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hc0
    have hRaw1 : rawSis A w₁ row ⟨0, Nat.zero_lt_one⟩ = A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) := by
      change (A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) + 0) + 0 = _
      omega
    have hRaw2 : rawSis A w₂ row ⟨0, Nat.zero_lt_one⟩ = 0 := by
      change (A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * 0 + 0) + 0 = 0
      rw [Int.mul_zero]
      rfl
    unfold commitSis
    rw [hRaw1, hRaw2]
    unfold centerMod
    have hqNe : (q == 0) = false := by
      cases q with
      | zero => omega
      | succ _ => rfl
    simp only [hqNe, Bool.false_eq_true, ↓reduceIte]
    have hMod0 : A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) % (q : Int) = 0 :=
      Int.mul_emod_left _ _
    rw [hMod0, Int.zero_emod]
  have hNotSol : ¬ IsModuleSisKernelSol q A (2 * q) (vecSub w₁ w₂) := by
    intro ⟨_, _, ⟨j, t, hNotDvd⟩, _⟩
    exact hNotDvd ⟨1, by
      unfold vecSub negacyclicSub w₁ w₂
      rw [Int.mul_one, Int.sub_zero]⟩
  exact ⟨hw1Norm, hw2Norm, hNe, hColl, hNotSol⟩

end Aurora.Proof.LatticeBackends

end
