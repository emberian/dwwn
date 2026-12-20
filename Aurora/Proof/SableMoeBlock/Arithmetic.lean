module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.SableMoeBlock.Field

/-! # Nearest-even arithmetic and certified reciprocal square roots

Sable §6.2 fixes the shift and range-checks both the quotient and remainder.
We use the nearest-even convention of `MoeFold.RoundHalfToEven`. A public
integer gain absorbs the normalization constant, including the factor √d.
The energy is 1 + the sum of squares as in NormScale. All checks are over
integers, including the two widened midpoint comparisons.
-/

public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.MoeFold

/-- Euclidean quotient gives the left neighbor even for negative inputs. -/
@[expose] def roundDiv (x den : Int) : Int :=
  let q := x / den
  let r := x % den
  if 2 * r > den ∨ (2 * r = den ∧ q % 2 ≠ 0) then q + 1 else q

theorem roundDiv_spec (x den : Int) (h : 0 < den) :
    RoundHalfToEven x den (roundDiv x den) (x - roundDiv x den * den) := by
  have hlo := Int.emod_nonneg x (Int.ne_of_gt h)
  have hhi := Int.emod_lt_of_pos x h
  have heq := Int.ediv_mul_add_emod x den
  refine ⟨h, by omega, ?_⟩
  unfold roundDiv
  dsimp only
  split
  · rw [Int.add_mul, Int.one_mul]
    omega
  · omega

@[expose] def shiftRound (x : Int) (s : Nat) : Int := roundDiv x (2^s)

structure SableShiftRoundCert where
  quot : Int
  rem : Int
  deriving DecidableEq, Repr

@[expose] def proveShiftRound (x : Int) (s : Nat) : SableShiftRoundCert :=
  let q := shiftRound x s
  ⟨q, x - q * 2^s⟩

/-- Field equation plus ranges on both sides, the product, and the doubled
remainder. Checking `q * den` alone would miss a wrap in the final addition. -/
@[expose] def verifyShiftRound (x : Int) (s : Nat) (c : SableShiftRoundCert) : Bool :=
  let den : Int := 2^s
  let y := c.quot * den + c.rem
  fitsFp61 x && fitsFp61 den && fitsFp61 c.quot && fitsFp61 (c.quot * den) &&
    fitsFp61 (2 * c.rem) && fitsFp61 y &&
    decide (toFp61Signed x = Fp61.add (Fp61.mul (toFp61Signed c.quot)
      (toFp61Signed den)) (toFp61Signed c.rem)) &&
    decide (2 * c.rem ≤ den ∧ -den ≤ 2 * c.rem ∧
      ((2 * c.rem = den ∨ 2 * c.rem = -den) → c.quot % 2 = 0))

theorem verifyShiftRound_spec (x : Int) (s : Nat) (c : SableShiftRoundCert)
    (h : verifyShiftRound x s c = true) :
    RoundHalfToEven x (2^s) c.quot c.rem := by
  simp only [verifyShiftRound, Bool.and_eq_true, fitsFp61, decide_eq_true_eq,
    ← toFp61Signed_mul, ← toFp61Signed_add] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx, _⟩, _⟩, _⟩, _⟩, hy⟩, heq⟩, hr⟩ := h
  exact ⟨Int.pow_pos (by decide), (toFp61Signed_inj_of_abs_lt hx hy).mp heq, by omega⟩

theorem verifyShiftRound_sound (x : Int) (s : Nat) (c : SableShiftRoundCert)
    (h : verifyShiftRound x s c = true) : c.quot = shiftRound x s :=
  (roundHalfToEven_unique (verifyShiftRound_spec x s c h)
    (roundDiv_spec x (2^s) (Int.pow_pos (by decide)))).1

/-- A conservative input-only budget covers the worst possible rounding
carry. The producer's quotient and signed remainder are unconstrained by
the caller. -/
theorem proveShiftRound_complete (x : Int) (s : Nat)
    (h : 2 * (x.natAbs + (2^s : Int).natAbs) < fp61Mod) :
    verifyShiftRound x s (proveShiftRound x s) = true := by
  let den : Int := 2^s
  let q := shiftRound x s
  let r := x - q * den
  have hp : 0 < den := Int.pow_pos (by decide)
  have hv : RoundHalfToEven x den q r := roundDiv_spec _ _ hp
  have he := hv.2.1
  have hr : -den ≤ 2*r ∧ 2*r ≤ den ∧ ((2*r = den ∨ 2*r = -den) → q%2 = 0) := by
    have := hv.2.2
    omega
  have habs : q.natAbs ≤ (q*den).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change 2 * (x.natAbs + den.natAbs) < fp61Mod at h
  change verifyShiftRound x s ⟨q, r⟩ = true
  simp only [verifyShiftRound, Bool.and_eq_true, fitsFp61,
    decide_eq_true_eq, ← toFp61Signed_mul, ← toFp61Signed_add]
  refine ⟨⟨?_, congrArg toFp61Signed he⟩, hr.2.1, hr.1, hr.2.2⟩
  simp only [den] at *
  omega

theorem shiftRound_witness :
    verifyShiftRound (-5) 1 ⟨-2, -1⟩ = true ∧
    verifyShiftRound 7 1 ⟨4, -1⟩ = true ∧
    verifyShiftRound 7 1 ⟨3, 1⟩ = false ∧
    verifyShiftRound 1 0 ⟨2287828610704211970, 0⟩ = false := by decide

/-! ## Midpoints, scaled by two to stay integral -/

structure SableRmsNormBracketCert where
  scale : Nat
  deriving DecidableEq, Repr

@[expose] def edge (S i : Nat) : Nat := i * i * S

/-- Integer square root is used only by the forward function and producer. -/
@[expose] def rmsScale (f S : Nat) : Nat :=
  let z := 2^(2*f)
  let t := Nat.sqrt (z / S)
  let m := edge S (2*t+1)
  if m < 4*z ∨ (m = 4*z ∧ t % 2 ≠ 0) then t+1 else t

/-- Lower midpoint is clamped to zero at the bottom bin. At a common
boundary the even bin owns the tie. -/
@[expose] def bracket (f S r : Nat) : Bool :=
  let a := edge S (2*r-1)
  let b := edge S (2*r+1)
  let t := 4*2^(2*f)
  decide (0 < S ∧ a ≤ t ∧ t ≤ b ∧ ((a = t ∨ t = b) → r % 2 = 0))

@[expose] def verifyRmsNormBracket (f S : Nat) (c : SableRmsNormBracketCert) : Bool :=
  let r := c.scale
  fitsFp61 S && fitsFp61 (4*2^(2*f)) && fitsFp61 ↑(edge S (2*r+1)) &&
    bracket f S r

private theorem edge_lt {S i j : Nat} (hs : 0 < S) (h : i < j) :
    edge S i < edge S j :=
  Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self h) hs

private theorem edge_double (S i : Nat) : edge S (2*i) = 4 * (i*i*S) := by
  unfold edge
  rw [Nat.mul_mul_mul_comm 2 i 2 i, Nat.mul_assoc (2*2)]

private theorem bracket_le {f S a b : Nat} (ha : bracket f S a = true)
    (hb : bracket f S b = true) : a ≤ b := by
  simp only [bracket, decide_eq_true_eq] at ha hb
  by_cases h : 2*b + 1 < 2*a - 1
  · have := edge_lt ha.1 h
    omega
  · by_cases h' : 2*b + 1 = 2*a - 1
    · rw [h'] at hb
      omega
    · omega

theorem bracket_unique {f S a b : Nat} (ha : bracket f S a = true)
    (hb : bracket f S b = true) : a = b :=
  Nat.le_antisymm (bracket_le ha hb) (bracket_le hb ha)

theorem rmsScale_bracket (f S : Nat) (hs : 0 < S) :
    bracket f S (rmsScale f S) = true := by
  let z := 2^(2*f)
  let t := Nat.sqrt (z / S)
  have h0 : edge S (2*t-1) < 4*z := by
    by_cases h : t = 0
    · rw [h]
      change 0 * S < 4*z
      rw [Nat.zero_mul]
      exact Nat.mul_pos (by decide : 0 < 4) (Nat.pow_pos (by decide : 0 < 2))
    · apply Nat.lt_of_lt_of_le (edge_lt hs (show 2*t-1 < 2*t by omega))
      rw [edge_double]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_of_le_div _ _ _ (Nat.sqrt_le _))
  have h1 : 4*z < edge S (2*(t+1)+1) := by
    apply Nat.lt_trans _ (edge_lt hs (Nat.lt_succ_self _))
    rw [edge_double]
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_sqrt _)) (by decide)
  unfold rmsScale
  change bracket f S
    (if edge S (2*t+1) < 4*z ∨ (edge S (2*t+1) = 4*z ∧ t%2 ≠ 0)
     then t+1 else t) = true
  split
  · simp only [bracket, decide_eq_true_eq, show 2*(t+1)-1 = 2*t+1 by omega]
    omega
  · simp only [bracket, decide_eq_true_eq]
    omega

theorem verifyRmsNormBracket_sound (f S : Nat) (c : SableRmsNormBracketCert)
    (h : verifyRmsNormBracket f S c = true) : c.scale = rmsScale f S := by
  have hb := (Bool.and_eq_true _ _ |>.mp h).2
  have hp := hb
  simp only [bracket, decide_eq_true_eq] at hp
  exact bracket_unique hb (rmsScale_bracket f S hp.1)

/-! ## Whole row -/

@[expose] def rmsEnergy {d : Nat} (x : Fin d → Int) : Nat := 1 + (sableDot x x).toNat

private theorem norm_square_nonneg {d : Nat} (x : Fin d → Int) :
    0 ≤ innerVec intRingModel x x := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ d ih =>
    change 0 ≤ x 0 * x 0 + innerVec intRingModel (tailFin x) (tailFin x)
    apply Int.add_nonneg _ (ih _)
    rw [← Int.natAbs_mul_self]
    exact Int.natCast_nonneg _

theorem rmsEnergy_exact {d : Nat} (x : Fin d → Int) :
    (rmsEnergy x : Int) = 1 + sableDot x x := by
  rw [rmsEnergy, Int.natCast_add, sableDot_innerVec, Int.toNat_of_nonneg (norm_square_nonneg x)]
  rfl

@[expose] def rmsNorm {d : Nat} (f s : Nat) (x gain : Fin d → Int) : Fin d → Int :=
  let r := rmsScale f (rmsEnergy x)
  fun i => shiftRound (x i * gain i * r) s

structure SableRmsNormCert (d : Nat) where
  scale : Nat
  quot : Fin d → Int
  rem : Fin d → Int

@[expose] def proveRmsNorm {d : Nat} (f s : Nat) (x gain : Fin d → Int) :
    SableRmsNormCert d :=
  let r := rmsScale f (rmsEnergy x)
  let cell := fun i => proveShiftRound (x i * gain i * r) s
  ⟨r, fun i => (cell i).quot, fun i => (cell i).rem⟩

@[expose] def verifyRmsNorm {d : Nat} (f s : Nat) (x gain : Fin d → Int)
    (c : SableRmsNormCert d) : Bool :=
  verifyRmsNormBracket f (rmsEnergy x) ⟨c.scale⟩ &&
    (List.finRange d).all fun i =>
      fitsFp61 (x i) && fitsFp61 (gain i) && fitsFp61 (x i * gain i) &&
      verifyShiftRound (x i * gain i * c.scale) s ⟨c.quot i, c.rem i⟩

theorem verifyRmsNorm_sound {d : Nat} (f s : Nat) (x gain : Fin d → Int)
    (c : SableRmsNormCert d) (h : verifyRmsNorm f s x gain c = true) :
    c.quot = rmsNorm f s x gain ∧ c.scale = rmsScale f (rmsEnergy x) := by
  simp only [verifyRmsNorm, Bool.and_eq_true, List.all_eq_true] at h
  have he : c.scale = rmsScale f (rmsEnergy x) :=
    verifyRmsNormBracket_sound _ _ ⟨c.scale⟩ h.1
  refine ⟨?_, he⟩
  funext i
  unfold rmsNorm
  rw [← he]
  exact verifyShiftRound_sound _ _ ⟨c.quot i, c.rem i⟩ (h.2 i (List.mem_finRange i)).2

theorem verifyRmsNorm_unique {d : Nat} (f s : Nat) (x gain : Fin d → Int)
    (c c' : SableRmsNormCert d) (h : verifyRmsNorm f s x gain c = true)
    (h' : verifyRmsNorm f s x gain c' = true) : c.quot = c'.quot :=
  (verifyRmsNorm_sound f s x gain c h).1.trans (verifyRmsNorm_sound f s x gain c' h').1.symm

/-- Honest construction in the signed interval. The upper midpoint
dominates the lower midpoint, and a pointwise carry budget suffices
for each final shift. -/
theorem proveRmsNorm_complete {d : Nat} (f s : Nat) (x gain : Fin d → Int)
    (hS : fitsFp61 (rmsEnergy x) = true)
    (ht : fitsFp61 (4*2^(2*f)) = true)
    (hb : fitsFp61 ↑(edge (rmsEnergy x) (2*rmsScale f (rmsEnergy x)+1)) = true)
    (hx : ∀ i, fitsFp61 (x i) = true)
    (hg : ∀ i, fitsFp61 (gain i) = true)
    (hp : ∀ i, fitsFp61 (x i * gain i) = true)
    (hc : ∀ i, 2 * ((x i * gain i * rmsScale f (rmsEnergy x)).natAbs +
      (2^s : Int).natAbs) < fp61Mod) :
    verifyRmsNorm f s x gain (proveRmsNorm f s x gain) = true := by
  have he : 0 < rmsEnergy x := Nat.add_pos_left Nat.zero_lt_one _
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_, List.all_eq_true.mpr fun i _ => ?_⟩
  · simp only [verifyRmsNormBracket, proveRmsNorm, hS, ht, hb,
      rmsScale_bracket f (rmsEnergy x) he, Bool.true_and]
  · rw [hx, hg, hp]
    exact proveShiftRound_complete _ s (hc i)

/-- The tie 1/√4 = 1/2 belongs to zero. The row has energy nine and
reciprocal scale 5, giving opposite signed outputs. -/
theorem rmsNorm_witness :
    verifyRmsNormBracket 0 4 ⟨0⟩ = true ∧ verifyRmsNormBracket 0 4 ⟨1⟩ = false ∧
    verifyRmsNorm 4 1 (fun i : Fin 2 => if i.val = 0 then 2 else -2) (fun _ => 1)
      ⟨5, fun i => if i.val = 0 then 5 else -5, fun _ => 0⟩ = true := by
  decide

end Aurora.Proof.SableMoeBlock
