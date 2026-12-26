module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.ObliviousDirectoryAndProfiles

/-!
# Bounded phases in the split cyclotomic subring

A switch column's phase error is multiplied by the corresponding input
coordinate. At a giant step this input is the actual weighted row of baby
ciphertexts. The budget uses these public coordinates and public bounds on
each column, including a zero bound for a transparent affine column when
available. All phase residuals are measured in the centered residue metric.
-/

public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.LatticeBackends

set_option autoImplicit false

/-- Round codewords with spacing ⌊q/p⌋. Apply the half-step before modular
reduction so negative perturbations of the zero word round back to zero. -/
@[expose] def roundFp61 (p : Nat) (z : Int) : Nat :=
  (((z + ((fp61Mod / (2 * p) : Nat) : Int)) % (fp61Mod : Int)).toNat / (fp61Mod / p)) % p

theorem roundFp61_exact {p m : Nat} {z e : Int} (hm : m < p)
    (h : (fp61Mod : Int) ∣ z - (((fp61Mod / p : Nat) : Int) * (m : Int) + e))
    (he : e.natAbs < fp61Mod / (2 * p)) : roundFp61 p z = m := by
  let step := fp61Mod / p
  let half := fp61Mod / (2 * p)
  have hh : half = step / 2 := by
    unfold step half
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p 2]
  have cap : m * step + step ≤ fp61Mod := by
    rw [← Nat.succ_mul, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left step hm) (Nat.div_mul_le_self _ _)
  have modEq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  let u : Int := ↑(m * step) + e + ↑half
  have shifted : (z + (half : Int)) % (fp61Mod : Int) = u % (fp61Mod : Int) := by
    unfold u
    rw [Nat.mul_comm m step, Int.natCast_mul, ← Int.emod_add_emod z, modEq, Int.emod_add_emod]
  change e.natAbs < half at he
  have interval : (↑(m * step) : Int) ≤ u ∧ u < (↑(m * step + step) : Int) := by
    unfold u
    omega
  have canonical : u % (fp61Mod : Int) = u := Int.emod_eq_of_lt (by omega) (by omega)
  have q : u.toNat / step = m := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  change ((z + (half : Int)) % (fp61Mod : Int)).toNat / step % p = m
  rw [shifted, canonical, q, Nat.mod_eq_of_lt hm]

namespace BsgsSubringEngine

variable {κ d w : Nat}
local notation "F" => Fp61.ringModel

private theorem minAsIf (x y : Nat) : Nat.min x y = if x ≤ y then x else y := rfl

private theorem absAdd (a b : Fp61) :
    (Fp61.ringModel.add a b).centeredAbs ≤ a.centeredAbs + b.centeredAbs := by
  have ha := a.lt
  have hb := b.lt
  change (Fp61.add a b).centeredAbs ≤ _
  simp only [ModRing.centeredAbs, Fp61.add, ModRing.add, ModRing.ofNat, fp61Mod, minAsIf] at *
  split <;> split <;> split <;> omega

private theorem absNeg (a : Fp61) : (Fp61.ringModel.neg a).centeredAbs = a.centeredAbs := by
  have ha := a.lt
  change (Fp61.neg a).centeredAbs = _
  simp only [ModRing.centeredAbs, Fp61.neg, ModRing.neg, ModRing.ofNat, fp61Mod, minAsIf] at *
  split <;> split <;> omega

private theorem signCases (a : Fp61) :
    a = Fp61.ofNat a.centeredAbs ∨ a = Fp61.ringModel.neg (Fp61.ofNat a.centeredAbs) := by
  have ha := a.lt
  by_cases h : a.val ≤ fp61Mod - a.val
  · left
    apply ModRing.mk_eq
    simp only [ModRing.centeredAbs, Nat.min_eq_left h, Fp61.ofNat, ModRing.ofNat,
      Nat.mod_eq_of_lt ha]
  · right
    apply ModRing.mk_eq
    change a.val = (fp61Mod - (a.centeredAbs % fp61Mod)) % fp61Mod
    rw [ModRing.centeredAbs, minAsIf, ite_eq_right h,
      Nat.mod_eq_of_lt (show fp61Mod - a.val < fp61Mod by omega),
      show fp61Mod - (fp61Mod - a.val) = a.val by omega, Nat.mod_eq_of_lt ha]

private theorem absMul (a b : Fp61) :
    (Fp61.ringModel.mul a b).centeredAbs ≤ a.centeredAbs * b.centeredAbs := by
  have pos (x y : Nat) : (Fp61.ringModel.mul (Fp61.ofNat x) (Fp61.ofNat y)).centeredAbs ≤ x * y := by
    apply Nat.le_trans (Nat.min_le_left _ _)
    change ((x % fp61Mod) * (y % fp61Mod)) % fp61Mod ≤ x * y
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
    exact Nat.mod_le _ _
  have aux (x y : Fp61) (i j : Nat)
      (hx : x = Fp61.ofNat i ∨ x = Fp61.ringModel.neg (Fp61.ofNat i))
      (hy : y = Fp61.ofNat j ∨ y = Fp61.ringModel.neg (Fp61.ofNat j)) :
      (Fp61.ringModel.mul x y).centeredAbs ≤ i * j := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact pos i j
    · rw [Fp61.ringModel.ringMul_neg_right, absNeg]
      exact pos i j
    · rw [Fp61.ringModel.ringMul_neg_left, absNeg]
      exact pos i j
    · rw [Fp61.ringModel.ringMul_neg_left, absNeg, Fp61.ringModel.ringMul_neg_right, absNeg]
      exact pos i j
  exact aux a b _ _ (signCases a) (signCases b)

private theorem absSum : {n : Nat} → (x : Fin n → Fp61) → (b : Fin n → Nat) →
    (∀ i, (x i).centeredAbs ≤ b i) → (finSum F x).centeredAbs ≤ finSumNat b
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, x, b, h =>
    Nat.le_trans (absAdd (headFin x) (finSum F (tailFin x)))
      (Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
        (absSum (tailFin x) (tailFin b) (fun i => h i.succ)))

private theorem addResidual (a b : Fp61) : Fp61.ringModel.add b (Aurora.Proof.LatticeBackends.ringSub F a b) = a := by
  unfold Aurora.Proof.LatticeBackends.ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [Fp61.ringModel.add_comm, Fp61.ringModel.add_assoc, Fp61.ringModel.add_left_neg, Fp61.ringModel.add_zero]

/-- The scaled selector is encoded in the query before the server takes
its weighted sum against the unscaled directory coefficients. -/
@[expose] def selector (p : Nat) (t i : Slot d) : Fp61 :=
  if i = t then Fp61.ofNat (fp61Mod / p) else Fp61.ringModel.zero

@[expose] def keyError (e : BsgsSubringEngine κ d) (s : Packed κ d)
    (h : Slot d) (j : Fin (κ + 1)) (i : Slot d) : Fp61 :=
  Aurora.Proof.LatticeBackends.ringSub F (phase s (e.switchKey h j) i) (s (galois i h) j)

structure BoundedPhases (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (p : Nat) (t : Slot d) (Bks : Fin (κ + 1) → Nat) (Bq : Nat) : Prop where
  affine : ∀ i, s i (Fin.last κ) = Fp61.ringModel.one
  keys : ∀ h j i, (e.keyError s h j i).centeredAbs ≤ Bks j
  input : ∀ i, (Aurora.Proof.LatticeBackends.ringSub F (phase s q i) (selector p t i)).centeredAbs ≤ Bq

@[expose] def switchError (e : BsgsSubringEngine κ d) (s : Packed κ d)
    (h : Slot d) (x : Packed κ d) (i : Slot d) : Fp61 :=
  finSum F fun j => Fp61.ringModel.mul (e.keyError s h j i) (x (galois i h) j)

@[expose] def switchBudget (Bks : Fin (κ + 1) → Nat)
    (h : Slot d) (x : Packed κ d) (i : Slot d) : Nat :=
  finSumNat fun j => Bks j * (x (galois i h) j).centeredAbs

theorem phase_rotate_noisy (e : BsgsSubringEngine κ d) (s : Packed κ d)
    (h : Slot d) (x : Packed κ d) (i : Slot d) :
    phase s (e.rotate h x) i =
      Fp61.ringModel.add (phase s x (galois i h)) (e.switchError s h x i) := by
  have same (a b : Packed κ d) (he : a i = b i) : phase s a i = phase s b i := by
    unfold phase
    rw [he]
  rw [same (e.rotate h x) (combine (e.switchKey h) (x (galois i h))) rfl, phase_combine]
  change _ = Fp61.ringModel.add (finSum F fun j => Fp61.ringModel.mul (x (galois i h) j) (s (galois i h) j))
    (e.switchError s h x i)
  unfold switchError
  rw [← finSum_add]
  apply congrArg (finSum F)
  funext j
  rw [Fp61.ringModel.mul_comm (x (galois i h) j), ← Fp61.ringModel.right_distrib, keyError, addResidual]

@[expose] def pirRow (e : BsgsSubringEngine κ d) (q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (l : Fin w) (g : Fin d) : Packed κ d :=
  combine (fun b => e.rotate (e.zeroIndex, b) q) (fun b => db (g,b) l)

@[expose] def rowSlot (e : BsgsSubringEngine κ d) (g : Fin d) : Slot d :=
  galois (e.zeroIndex, e.zeroIndex) (g, e.zeroIndex)

@[expose] def epochPirError (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (t : Slot d) (l : Fin w) : Fp61 :=
  finSum F fun g => Fp61.ringModel.add
    (finSum F fun b => Fp61.ringModel.mul
      (Fp61.ringModel.add (Aurora.Proof.LatticeBackends.ringSub F (phase s q (g,b)) (selector p t (g,b)))
        (e.switchError s (e.zeroIndex,b) q (e.rowSlot g))) (db (g,b) l))
    (e.switchError s (g,e.zeroIndex) (e.pirRow q db l g) (e.zeroIndex,e.zeroIndex))

@[expose] def epochPirBudget (e : BsgsSubringEngine κ d) (q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (Bks : Fin (κ + 1) → Nat) (Bq : Nat) (l : Fin w) : Nat :=
  finSumNat fun g =>
    (finSumNat fun b => (Bq + switchBudget Bks (e.zeroIndex,b) q (e.rowSlot g)) *
      (db (g,b) l).centeredAbs) +
    switchBudget Bks (g,e.zeroIndex) (e.pirRow q db l g) (e.zeroIndex,e.zeroIndex)

private theorem selectorSum (p : Nat) (t : Slot d) (db : Slot d → Fin w → Fp61)
    (l : Fin w) :
    finSum F (fun g => finSum F (fun b => Fp61.ringModel.mul (selector p t (g,b)) (db (g,b) l))) =
      Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) (db t l) := by
  obtain ⟨x,y⟩ := t
  refine Eq.trans ?_ (finSum_delta F x (fun g => Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) (db (g,y) l)))
  apply congrArg (finSum F)
  funext g
  by_cases hg : g = x
  · subst g
    rw [ite_eq_left rfl]
    refine Eq.trans ?_ (finSum_delta F y (fun b => Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) (db (x,b) l)))
    apply congrArg (finSum F)
    funext b
    by_cases hb : b = y <;> simp only [selector, Prod.mk.injEq, true_and, hb, ↓reduceIte,
      Fp61.ringModel.zero_mul]
  · simp only [selector, Prod.mk.injEq, hg, false_and, ↓reduceIte, Fp61.ringModel.zero_mul,
      finSum_zero]

/-- Exact residual identity at the decoding slot, before any norm estimate.
The giant term uses the actual row, so it includes the interaction of both
switches. -/
theorem epochPir_phase_error (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (t : Slot d) (l : Fin w) :
    phase s (e.epochPir q db l) (e.zeroIndex,e.zeroIndex) =
      Fp61.ringModel.add (Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) (db t l)) (e.epochPirError s q db p t l) := by
  have row (g : Fin d) :
      phase s (e.pirRow q db l g) (e.rowSlot g) =
        Fp61.ringModel.add (finSum F (fun b => Fp61.ringModel.mul (selector p t (g,b)) (db (g,b) l)))
          (finSum F fun b => Fp61.ringModel.mul
            (Fp61.ringModel.add (Aurora.Proof.LatticeBackends.ringSub F (phase s q (g,b)) (selector p t (g,b)))
              (e.switchError s (e.zeroIndex,b) q (e.rowSlot g))) (db (g,b) l)) := by
    rw [pirRow, phase_combine, ← finSum_add]
    apply congrArg (finSum F)
    funext b
    unfold rowSlot
    rw [phase_rotate_noisy, shift, ← Fp61.ringModel.right_distrib, ← Fp61.ringModel.add_assoc,
      addResidual]
  have unfoldEpoch : e.epochPir q db l = combine
      (fun g => e.rotate (g,e.zeroIndex) (e.pirRow q db l g)) (fun _ => Fp61.ringModel.one) := by
    simp only [epochPir, Vector.getElem_ofFn, Fin.eta, pirRow]
  rw [unfoldEpoch, phase_combine, ← selectorSum p t db l, epochPirError, ← finSum_add]
  apply congrArg (finSum F)
  funext g
  rw [Fp61.ringModel.mul_one, phase_rotate_noisy, ← rowSlot, row g, Fp61.ringModel.add_assoc]

theorem epochPirError_le (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (t : Slot d) (Bks : Fin (κ + 1) → Nat) (Bq : Nat)
    (ok : e.BoundedPhases s q p t Bks Bq) (l : Fin w) :
    (e.epochPirError s q db p t l).centeredAbs ≤ e.epochPirBudget q db Bks Bq l := by
  have one (h : Slot d) (x : Packed κ d) (i : Slot d) :
      (e.switchError s h x i).centeredAbs ≤ switchBudget Bks h x i := by
    unfold switchError switchBudget
    apply absSum
    intro j
    exact Nat.le_trans (absMul _ _) (Nat.mul_le_mul_right _ (ok.keys h j i))
  unfold epochPirError epochPirBudget
  apply absSum
  intro g
  refine Nat.le_trans (absAdd _ _) (Nat.add_le_add ?_ (one _ _ _))
  apply absSum
  intro b
  exact Nat.le_trans (absMul _ _) (Nat.mul_le_mul_right _
    (Nat.le_trans (absAdd _ _) (Nat.add_le_add (ok.input _) (one _ _ _))))

/-- Infinity norm over every returned limb. The final strict comparison
in the premise depends only on the public bounds, query and database. -/
theorem epochPir_noise_le (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (t : Slot d) (Bks : Fin (κ + 1) → Nat) (Bq : Nat)
    (ok : e.BoundedPhases s q p t Bks Bq)
    (budget : finMaxNat (e.epochPirBudget q db Bks Bq) < fp61Mod / (2 * p)) :
    finMaxNat (fun l => (e.epochPirError s q db p t l).centeredAbs) < fp61Mod / (2 * p) := by
  apply Nat.lt_of_le_of_lt _ budget
  apply (finMaxNat_le_iff _).mpr
  intro l
  exact Nat.le_trans (e.epochPirError_le s q db p t Bks Bq ok l) (le_finMaxNat _ l)

private theorem centeredError (a : Fp61) :
    (centerMod fp61Mod a.val).natAbs = a.centeredAbs := by
  have ha := a.lt
  have h : (a.val : Int) % fp61Mod = a.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [centerMod, show (fp61Mod == 0) = false by decide, Bool.false_eq_true,
    ↓reduceIte, h, ModRing.centeredAbs, minAsIf]
  split <;> split <;> omega

private theorem congruentPhase (p : Nat) (a u : Fp61) :
    (fp61Mod : Int) ∣ (↑(Fp61.ringModel.add (Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) a) u).val -
      (((fp61Mod / p : Nat) : Int) * (a.val : Int) + centerMod fp61Mod u.val)) := by
  have h : (fp61Mod : Int) ∣ (↑(Fp61.ringModel.add (Fp61.ringModel.mul (Fp61.ofNat (fp61Mod / p)) a) u).val -
      (((fp61Mod / p : Nat) : Int) * (a.val : Int) + u.val)) := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    change (↑(((((fp61Mod / p) % fp61Mod) * a.val) % fp61Mod + u.val) % fp61Mod) : Int) %
      fp61Mod = _
    rw [Nat.mod_mul_mod, Nat.mod_add_mod, Int.natCast_emod, Int.natCast_add, Int.natCast_mul,
      Int.emod_emod]
  have h' := Int.dvd_add h (centerMod_dvd_diff fp61Mod u.val)
  rw [show ∀ x y z w : Int, x - (y + z) + (z - w) = x - (y + w) from by intros; omega] at h'
  exact h'

@[expose] def decodeLimbs (e : BsgsSubringEngine κ d) (s : Packed κ d) (p : Nat)
    (response : Fin w → Packed κ d) : Fin w → Nat :=
  fun l => roundFp61 p (phase s (response l) (e.zeroIndex,e.zeroIndex)).val

theorem epochPir_round_exact (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (t : Slot d) (Bks : Fin (κ + 1) → Nat) (Bq : Nat)
    (ok : e.BoundedPhases s q p t Bks Bq) (plain : ∀ i l, (db i l).val < p)
    (budget : finMaxNat (e.epochPirBudget q db Bks Bq) < fp61Mod / (2 * p)) :
    e.decodeLimbs s p (e.epochPir q db) = fun l => (db t l).val := by
  funext l
  unfold decodeLimbs
  rw [epochPir_phase_error e s q db p t l]
  apply roundFp61_exact (plain t l) (congruentPhase p _ _)
  rw [centeredError]
  exact Nat.lt_of_le_of_lt
    (le_finMaxNat (fun j => (e.epochPirError s q db p t j).centeredAbs) l)
    (e.epochPir_noise_le s q db p t Bks Bq ok budget)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- Four records with query error one and switch errors (1,0,0).
The query, baby switches and giant switches each contribute six. -/
theorem noisy_phase_inhabited :
    ∃ (e : BsgsSubringEngine 2 2) (s q : Packed 2 2) (db : Slot 2 → Fin 1 → Fp61)
      (Bks : Fin 3 → Nat),
      e.BoundedPhases s q 4 (1,1) Bks 1 ∧
      (∀ i l, (db i l).val < 4) ∧
      finMaxNat (e.epochPirBudget q db Bks 1) = 18 ∧
      (e.epochPirError s q db 4 (1,1) 0).centeredAbs = 18 ∧
      e.decodeLimbs s 4 (e.epochPir q db) 0 = 3 := by
  let s : Packed 2 2 := fun _ _ => Fp61.one
  let q : Packed 2 2 := fun i j => if j = 0 then Fp61.one else
    if j = 2 then selector 4 (1,1) i else Fp61.zero
  let e : BsgsSubringEngine 2 2 :=
    ⟨Nat.le_refl 2, 1, rfl, by decide, fun _ j _ k =>
      if k = 2 ∨ (j = 0 ∧ k = 0) then Fp61.one else Fp61.zero⟩
  let db : Slot 2 → Fin 1 → Fp61 := fun i _ => Fp61.ofNat (2 * i.1.val + i.2.val)
  let Bks : Fin 3 → Nat := fun j => if j = 0 then 1 else 0
  have ok : e.BoundedPhases s q 4 (1,1) Bks 1 := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · have column (j : Fin 3) :
          (e.keyError s (0,0) j (0,0)).centeredAbs ≤ Bks j := by
        decide +revert
      exact fun _ j _ => column j
    · rintro ⟨a,b⟩
      decide +revert
  have plain : ∀ i l, (db i l).val < 4 := by
    rintro ⟨a,b⟩ l
    decide +revert
  have budget : finMaxNat (e.epochPirBudget q db Bks 1) = 18 := by decide
  have residual : (e.epochPirError s q db 4 (1,1) 0).centeredAbs = 18 := by
    unfold db q s e
    decide_cbv
  refine ⟨e,s,q,db,Bks,ok,plain,budget,residual,?_⟩
  rw [epochPir_round_exact e s q db 4 (1,1) Bks 1 ok plain (by rw [budget]; decide)]
  rfl

end BsgsSubringEngine
end Aurora.Protocol.Naming
end
