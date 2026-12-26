module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.CyclotomicPhases

/-!
# Threshold rounding in the negacyclic ring

A seat returns the centered product of its key share and the input, with a
bounded additive perturbation. The client combines only these replies. The
reconstruction law is on the keys, before multiplication by the input.
Correctness requires a rounding margin on the noiseless phase. In particular
the half-spacing budget applies at a codeword. This is an arithmetic contract
and leaves input blinding and pseudorandomness to the choice of protocol.
-/

public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.LatticeBackends

set_option autoImplicit false

variable {t N d p Bcoeff Berr : Nat}

@[expose] def coefficientOneNorm (a : NegacyclicElem d) : Nat :=
  finSumNat fun i => (a i).natAbs

private theorem weighted_sum_le (B : Nat) :
    {n : Nat} → (f w : Fin n → Nat) → (∀ i, f i ≤ w i * B) →
      finSumNat f ≤ finSumNat w * B
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, w, h => by
    change headFin f + finSumNat (tailFin f) ≤ (headFin w + finSumNat (tailFin w)) * B
    rw [Nat.add_mul]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (weighted_sum_le B (tailFin f) (tailFin w) fun i => h i.succ)

/-- A signed shift preserves the absolute coefficient bound. Sparse weights
therefore cost their one-norm without an extra degree factor. -/
theorem negacyclicMul_oneNorm_infNorm (a b : NegacyclicElem d) :
    infNorm (negacyclicMul a b) ≤ coefficientOneNorm a * infNorm b := by
  apply (finMaxNat_le_iff _).mpr
  intro k
  have term (i j : Fin d) : (a i * b j).natAbs ≤ (a i).natAbs * infNorm b := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (le_finMaxNat (fun l => (b l).natAbs) j)
  unfold negacyclicMul
  refine Nat.le_trans (finSumInt_natAbs_le _) (weighted_sum_le (infNorm b) _
    (fun i => (a i).natAbs) ?_)
  intro i
  by_cases h : i.val ≤ k.val
  · simp only [h, ↓reduceDIte]
    exact term i _
  · simp only [h, ↓reduceDIte, Int.natAbs_neg]
    exact term i _

/-- A qualified subset of an N-seat committee and its public ring weights.
The enumeration determines which share is paired with each coefficient. -/
structure ToprfQuorum (t N d : Nat) where
  size : Nat
  positive : 0 < t
  threshold : t ≤ size
  fits : size ≤ N
  cyclotomic : ∃ r : Nat, d = 2 ^ r
  seat : Fin size → Fin N
  distinct : ∀ i j, seat i = seat j → i = j
  coeff : Fin size → NegacyclicElem d

namespace ToprfQuorum

variable (T : ToprfQuorum t N d)

/-- A single row represents the weighted sum in the polynomial ring. -/
@[expose] def weights : ModuleSisMatrix 1 T.size d := ⟨fun _ => T.coeff⟩

@[expose] def combine (v : Fin T.size → NegacyclicElem d) : NegacyclicElem d :=
  rawSis T.weights v 0

@[expose] def select (v : Fin N → NegacyclicElem d) : Fin T.size → NegacyclicElem d :=
  fun i => v (T.seat i)

/-- Conditions on the sharing polynomial, the weights, and the permitted
perturbations. This predicate does not inspect a rounded output. -/
structure Admissible (p Bcoeff Berr : Nat) (shares : Fin N → NegacyclicElem d)
    (secret : NegacyclicElem d) (noise : Fin N → NegacyclicElem d) : Prop where
  reconstruct : ∀ k, (fp61Mod : Int) ∣ T.combine (T.select shares) k - secret k
  short : ∀ i, coefficientOneNorm (T.coeff i) ≤ Bcoeff
  bounded : ∀ i, infNorm (T.select noise i) ≤ Berr
  budget : T.size * Bcoeff * Berr < fp61Mod / (2 * p)

theorem combine_error_le (noise : Fin N → NegacyclicElem d)
    (short : ∀ i, coefficientOneNorm (T.coeff i) ≤ Bcoeff)
    (bounded : ∀ i, infNorm (T.select noise i) ≤ Berr) :
    infNorm (T.combine (T.select noise)) ≤ T.size * Bcoeff * Berr := by
  rw [Nat.mul_assoc]
  apply (finMaxNat_le_iff _).mpr
  intro k
  unfold combine rawSis
  refine Nat.le_trans (finSumInt_natAbs_le _) (finSumNat_le_mul_bound _ ?_)
  intro i
  let product := negacyclicMul (T.coeff i) (T.select noise i)
  exact Nat.le_trans (le_finMaxNat (fun l => (product l).natAbs) k)
    (Nat.le_trans (negacyclicMul_oneNorm_infNorm _ _) (Nat.mul_le_mul (short i) (bounded i)))

private theorem combine_sub (a b : Fin T.size → NegacyclicElem d) (k : Fin d) :
    T.combine (vecSub a b) k = T.combine a k - T.combine b k :=
  rawSis_vecSub T.weights a b 0 k

private theorem combine_scale (u : NegacyclicElem d) (a : Fin T.size → NegacyclicElem d) :
    T.combine (vecRingScale u a) = negacyclicMul u (T.combine a) :=
  congrFun (rawSis_vecRingScale T.weights u a) 0

private theorem combine_congr (a b : Fin T.size → NegacyclicElem d)
    (h : ∀ i k, (fp61Mod : Int) ∣ a i k - b i k) (k : Fin d) :
    (fp61Mod : Int) ∣ T.combine a k - T.combine b k := by
  rw [← T.combine_sub]
  unfold combine rawSis
  apply dvd_intSum
  intro i
  unfold vecSub
  rw [negacyclicMul_sub_right]
  exact negacyclicMul_congr_mod _ _ _ (h i) k

end ToprfQuorum

/-- Individual seat operation on a supplied ring input. -/
@[expose] def toprfReply (u keyShare error : NegacyclicElem d) : NegacyclicElem d :=
  fun k => centerMod fp61Mod (negacyclicMul u keyShare k + error k)

@[expose] def toprfReplies (T : ToprfQuorum t N d) (u : NegacyclicElem d)
    (shares noise : Fin N → NegacyclicElem d) : Fin T.size → NegacyclicElem d :=
  fun i => toprfReply u (T.select shares i) (T.select noise i)

@[expose] def toprfEval (T : ToprfQuorum t N d) (p : Nat)
    (replies : Fin T.size → NegacyclicElem d) : Fin d → Nat :=
  fun k => roundFp61 p (T.combine replies k)

@[expose] def toprfIdeal (p : Nat) (u secret : NegacyclicElem d) : Fin d → Nat :=
  fun k => roundFp61 p (negacyclicMul u secret k)

/-- The noiseless inner product is a codeword modulo q. -/
@[expose] def ToprfAligned (p : Nat) (u secret : NegacyclicElem d)
    (msg : Fin d → Fin p) : Prop :=
  ∀ k, (fp61Mod : Int) ∣ negacyclicMul u secret k -
    (((fp61Mod / p : Nat) : Int) * ((msg k).val : Int))

/-- Centering each response makes no change to the combined phase modulo q. -/
theorem toprf_combined_phase (T : ToprfQuorum t N d) (u secret : NegacyclicElem d)
    (shares noise : Fin N → NegacyclicElem d)
    (reconstruct : ∀ k, (fp61Mod : Int) ∣ T.combine (T.select shares) k - secret k)
    (k : Fin d) :
    (fp61Mod : Int) ∣ T.combine (toprfReplies T u shares noise) k -
      (negacyclicMul u secret k + T.combine (T.select noise) k) := by
  have hseat : ∀ i j, (fp61Mod : Int) ∣
      vecSub (toprfReplies T u shares noise) (T.select noise) i j -
        vecRingScale u (T.select shares) i j := by
    intro i j
    let z := negacyclicMul u (T.select shares i) j
    let e := T.select noise i j
    change (fp61Mod : Int) ∣ centerMod fp61Mod (z + e) - e - z
    rw [show centerMod fp61Mod (z + e) - e - z =
      0 - (z + e - centerMod fp61Mod (z + e)) by omega]
    exact Int.dvd_sub (Int.dvd_zero _) (centerMod_dvd_diff _ _)
  have h := T.combine_congr _ _ hseat k
  rw [T.combine_sub, T.combine_scale] at h
  have total := Int.dvd_add h (negacyclicMul_congr_mod u _ _ reconstruct k)
  have cancel (a b c e : Int) : a - b - c + (c - e) = a - (e + b) := by omega
  rw [cancel] at total
  exact total

/-- Off-center noiseless phases are admissible when the distance to the
codeword plus the full quorum error fits inside the rounding cell. -/
theorem toprfEval_exact_with_margin (T : ToprfQuorum t N d)
    (u secret : NegacyclicElem d) (shares noise : Fin N → NegacyclicElem d)
    (msg : Fin d → Fin p)
    (ok : T.Admissible p Bcoeff Berr shares secret noise)
    (margin : ∀ k, ∃ δ : Int,
      (fp61Mod : Int) ∣ negacyclicMul u secret k -
        (((fp61Mod / p : Nat) : Int) * ((msg k).val : Int) + δ) ∧
      δ.natAbs + T.size * Bcoeff * Berr < fp61Mod / (2 * p)) :
    toprfEval T p (toprfReplies T u shares noise) = toprfIdeal p u secret ∧
    toprfIdeal p u secret = (fun k => (msg k).val) := by
  have ideal : toprfIdeal p u secret = (fun k => (msg k).val) := by
    funext k
    obtain ⟨δ,phase,room⟩ := margin k
    exact roundFp61_exact (msg k).isLt phase (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room)
  refine ⟨Eq.trans ?_ ideal.symm, ideal⟩
  funext k
  obtain ⟨δ,clean,room⟩ := margin k
  have phase := Int.dvd_add (toprf_combined_phase T u secret shares noise ok.reconstruct k) clean
  have cancel (a b c e z : Int) :
      a - (b + c) + (b - (e + z)) = a - (e + (z + c)) := by omega
  rw [cancel] at phase
  have bound := Nat.le_trans (le_finMaxNat
    (fun j => (T.combine (T.select noise) j).natAbs) k)
    (T.combine_error_le noise ok.short ok.bounded)
  exact roundFp61_exact (msg k).isLt phase
    (Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left bound _)) room)

theorem short_coeff_cyclotomic_toprf_exact_round (T : ToprfQuorum t N d)
    (u secret : NegacyclicElem d) (shares noise : Fin N → NegacyclicElem d)
    (msg : Fin d → Fin p) (align : ToprfAligned p u secret msg)
    (ok : T.Admissible p Bcoeff Berr shares secret noise) :
    toprfEval T p (toprfReplies T u shares noise) = toprfIdeal p u secret ∧
    toprfIdeal p u secret = (fun k => (msg k).val) := by
  apply toprfEval_exact_with_margin T u secret shares noise msg ok
  intro k
  refine ⟨0, ?_, ?_⟩
  · rw [Int.add_zero]
    exact align k
  · simpa only [Int.natAbs_zero, Nat.zero_add] using ok.budget

/-- The participating subsets, their sizes, reconstruction weights and
individual perturbations can all differ. -/
theorem toprfEval_quorum_independent (T₁ T₂ : ToprfQuorum t N d)
    (u secret : NegacyclicElem d) (shares noise₁ noise₂ : Fin N → NegacyclicElem d)
    (msg : Fin d → Fin p) (align : ToprfAligned p u secret msg)
    (h₁ : T₁.Admissible p Bcoeff Berr shares secret noise₁)
    (h₂ : T₂.Admissible p Bcoeff Berr shares secret noise₂) :
    toprfEval T₁ p (toprfReplies T₁ u shares noise₁) =
      toprfEval T₂ p (toprfReplies T₂ u shares noise₂) :=
  (short_coeff_cyclotomic_toprf_exact_round T₁ u secret shares noise₁ msg align h₁).1.trans
    (short_coeff_cyclotomic_toprf_exact_round T₂ u secret shares noise₂ msg align h₂).1.symm

/-- At the last point of the nodes 1,...,n+1, the unscaled denominator
in Lagrange interpolation is the product of all n positive differences. -/
@[expose] def shamirEndpointDenominator (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc * (n + 1 - (j + 1))) 1

theorem shamir_unreduced_denominator_wraps :
    shamirEndpointDenominator 19 < fp61Mod ∧
    fp61Mod < shamirEndpointDenominator 20 ∧
    shamirEndpointDenominator 20 = 2432902008176640000 ∧
    shamirEndpointDenominator 20 % fp61Mod = 145073397472428031 := by decide

set_option maxRecDepth 4096 in
/-- Two distinct 2-of-3 quorums use the weights (-2X,X) and (-3X,2X).
The seat keys are X times the evaluations of Δ + i(1+X), with X² = -1.
The two weighted errors are distinct and the decoded X coefficient is one. -/
theorem toprf_two_quorums_witness :
    ∃ (T U : ToprfQuorum 2 3 2) (u s : NegacyclicElem 2)
      (shares noise : Fin 3 → NegacyclicElem 2) (msg : Fin 2 → Fin 4),
      ToprfAligned 4 u s msg ∧ T.Admissible 4 3 1 shares s noise ∧
      U.Admissible 4 3 1 shares s noise ∧
      T.combine (T.select noise) 0 ≠ U.combine (U.select noise) 0 ∧
      toprfEval T 4 (toprfReplies T u shares noise) 1 = 1 ∧
      toprfEval T 4 (toprfReplies T u shares noise) =
        toprfEval U 4 (toprfReplies U u shares noise) := by
  let T : ToprfQuorum 2 3 2 :=
    ⟨2, by decide, by decide, by decide, ⟨1, rfl⟩,
      fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h),
      fun i k => if k.val = 0 then 0 else if i.val = 0 then -2 else 1⟩
  let U : ToprfQuorum 2 3 2 :=
    ⟨2, by decide, by decide, by decide, ⟨1, rfl⟩,
      fun i => i.succ, fun i j h => Fin.ext (Nat.succ.inj (congrArg (fun x : Fin 3 => x.val) h)),
      fun i k => if k.val = 0 then 0 else if i.val = 0 then -3 else 2⟩
  let u : NegacyclicElem 2 := fun k => if k.val = 0 then 0 else 1
  let s : NegacyclicElem 2 := fun k => if k.val = 0 then ((fp61Mod / 4 : Nat) : Int) else 0
  let shares : Fin 3 → NegacyclicElem 2 := fun i k =>
    let j : Int := i.val + 1
    if k.val = 0 then -j else ((fp61Mod / 4 : Nat) : Int) + j
  let noise : Fin 3 → NegacyclicElem 2 := fun i k =>
    if k.val = 0 then 0 else if i.val = 1 then -1 else 1
  let msg : Fin 2 → Fin 4 := fun k => if k.val = 0 then 0 else 1
  have align : ToprfAligned 4 u s msg := by
    intro k
    refine ⟨0, ?_⟩
    decide +revert
  have hT : T.Admissible 4 3 1 shares s noise := by
    clear align
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨0, ?_⟩
      decide +revert
    all_goals decide +revert
  have hU : U.Admissible 4 3 1 shares s noise := by
    clear align hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨0, ?_⟩
      decide +revert
    all_goals decide +revert
  have exactT := short_coeff_cyclotomic_toprf_exact_round T u s shares noise msg align hT
  exact ⟨T, U, u, s, shares, noise, msg, align, hT, hU,
    by clear exactT hT hU align; decide +revert,
    by rw [exactT.1, exactT.2]; rfl,
    toprfEval_quorum_independent T U u s shares noise noise msg align hT hU⟩

end Aurora.Protocol.Naming

end
