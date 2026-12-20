module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.JaggedRound
public import Aurora.Core.Syntax

/-!
# Cancellation for the executable Fp61 model

The NTT seed 3^127 has order 2^54 modulo every nontrivial divisor of p.
The first 2^54 powers must therefore occupy different residues. Two proper
factors would multiply to at least 2^108. All large computations in the
certificate are modular squarings.
-/

public section

namespace Aurora.Proof.JaggedRound

open Aurora.Core.Syntax

private theorem even_period (w d k i : Nat) (hd : 1 < d)
    (full : w ^ (2^(k+1)) % d = 1) (half : w ^ (2^k) % d ≠ 1)
    (period : w ^ i % d = 1) : i = 2 * (i / 2) := by
  by_cases h : i = 2 * (i / 2)
  · exact h
  · have eq : i * 2^k = 2^(k+1) * (i / 2) + 2^k := by
      calc
        _ = (2 * (i / 2) + 1) * 2^k := by exact congrArg (· * 2^k) (by omega)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2^k),
          ← Nat.mul_assoc, Nat.pow_succ]
    have h1 : w ^ (i * 2^k) % d = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod, period, Nat.one_pow, Nat.mod_eq_of_lt hd]
    rw [eq, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (w ^ (2^(k+1))),
      full, Nat.one_pow, Nat.mod_eq_of_lt hd, Nat.one_mul, Nat.mod_mod] at h1
    exact False.elim (half h1)

private theorem min_period (w d k i : Nat) (hd : 1 < d)
    (full : w ^ (2^(k+1)) % d = 1) (half : w ^ (2^k) % d ≠ 1)
    (hi : 0 < i) (period : w ^ i % d = 1) : 2^(k+1) ≤ i := by
  induction k generalizing w i with
  | zero =>
    have e := even_period w d 0 i hd full half period
    omega
  | succ k ih =>
    have e := even_period w d (k+1) i hd full half period
    have small := ih (w^2) (i / 2)
      (by rw [← Nat.pow_mul, ← Nat.pow_succ']; exact full)
      (by rw [← Nat.pow_mul, ← Nat.pow_succ']; exact half)
      (by omega) (by rw [← Nat.pow_mul, ← e]; exact period)
    rw [Nat.pow_succ]
    omega

private theorem period_le_mod (w d k : Nat) (hd : 1 < d)
    (full : w ^ (2^(k+1)) % d = 1) (half : w ^ (2^k) % d ≠ 1) :
    2^(k+1) ≤ d := by
  let n := 2^(k+1)
  let powers := (List.range n).map (fun i => w^i % d)
  have sub : powers ⊆ List.range d := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have nd : powers.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [powers, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range] at hi hj ⊢
    intro eq
    have period : w^(j-i) % d = 1 := by
      have e : w^(n-i+i) % d = w^(n-i+j) % d := by
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, Nat.mul_mod (w^(n-i)) (w^j), eq]
      rw [Nat.sub_add_cancel (Nat.le_of_lt hi), show n-i+j = n+(j-i) by omega,
        Nat.pow_add, Nat.mul_mod, full, Nat.one_mul, Nat.mod_mod] at e
      exact e.symm
    have h : n ≤ j-i := min_period w d k (j-i) hd full half (by omega) period
    omega
  simpa only [powers, List.length_map, List.length_range] using nd.length_le_of_subset sub

private def seed61 : Nat := 878887558841786394

private def square61 (n : Nat) : Nat :=
  Nat.repeat (fun x => x^2 % fp61Mod) n seed61

private theorem square61_eq (k : Nat) :
    seed61 ^ (2^k) % fp61Mod = square61 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mod, ih]
    rfl

private theorem square_order (k d : Nat) (hd : 1 < d) (dv : d ∣ fp61Mod)
    (full : square61 (k+1) % d = 1) (half : square61 k % d ≠ 1) : 2^(k+1) ≤ d := by
  have lift (n : Nat) : seed61 ^ (2^n) % d = square61 n % d := by
    rw [← square61_eq, Nat.mod_mod_of_dvd _ dv]
  exact period_le_mod seed61 d k hd ((lift _).trans full) fun h =>
    half ((lift _).symm.trans h)

private theorem large_divisor (d : Nat) (hd : 1 < d) (dv : d ∣ fp61Mod) : 2^54 ≤ d := by
  have ne2 : d ≠ 2 := by
    intro e
    rw [e] at dv
    exact (show ¬ 2 ∣ fp61Mod by decide) dv
  apply square_order 53 d hd dv
  · rw [show square61 (53+1) = 1 by decide, Nat.mod_eq_of_lt hd]
  · intro h
    rw [show square61 53 = fp61Mod - 1 by decide] at h
    have e := Nat.mod_eq_zero_of_dvd dv
    have t : (fp61Mod - 1 + 1) % d = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt fp61Mod_gt_one)]
      exact e
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (show 1+1 < d by omega)] at t
    exact absurd t (by decide)

local notation "F" => Fp61.ringModel

theorem fp61_mul_ne_zero {a b : Fp61} (ha : a ≠ (F).zero) (hb : b ≠ (F).zero) :
    (F).mul a b ≠ (F).zero := by
  intro h
  have dvd : fp61Mod ∣ a.val * b.val :=
    Nat.dvd_of_mod_eq_zero (congrArg ModRing.val h)
  obtain ⟨d, e, da, eb, de⟩ := Nat.dvd_mul.mp dvd
  have hd : d < fp61Mod := Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => ha (ModRing.mk_eq h0)) da) a.lt
  have he : e < fp61Mod := Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hb (ModRing.mk_eq h0)) eb) b.lt
  have hd1 : 1 < d := by
    match d with
    | 0 => rw [Nat.zero_mul] at de; exact False.elim ((show 0 ≠ fp61Mod by decide) de)
    | 1 => rw [Nat.one_mul] at de; exact False.elim ((Nat.ne_of_lt he) de)
    | _+2 => omega
  have he1 : 1 < e := by
    match e with
    | 0 => rw [Nat.mul_zero] at de; exact False.elim ((show 0 ≠ fp61Mod by decide) de)
    | 1 => rw [Nat.mul_one] at de; exact False.elim ((Nat.ne_of_lt hd) de)
    | _+2 => omega
  have hle := Nat.mul_le_mul (large_divisor d hd1 ⟨e,de.symm⟩)
    (large_divisor e he1 ⟨d, de.symm.trans (Nat.mul_comm d e)⟩)
  rw [de] at hle
  exact (show ¬ 2^54 * 2^54 ≤ fp61Mod by decide) hle

theorem cancel_fp61 : Cancel Fp61.ringModel := by
  intro a b c hc h
  by_cases eq : (F).add a ((F).neg b) = (F).zero
  · exact ((F).neg_unique eq).trans ((F).neg_neg b)
  · apply False.elim (fp61_mul_ne_zero eq hc _)
    rw [(F).right_distrib, (F).ringMul_neg_left, h, (F).add_right_neg]

/-- A product crossing the modulus has a nonzero residue. -/
theorem fp61_mul_ne_zero_witness :
    (F).mul (Fp61.ofNat (fp61Mod - 1)) (Fp61.ofNat 2) ≠ (F).zero :=
  fp61_mul_ne_zero (by decide) (by decide)

end Aurora.Proof.JaggedRound
