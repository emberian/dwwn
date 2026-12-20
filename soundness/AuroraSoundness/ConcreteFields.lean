module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.MutualCorrelatedAgreement
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Aurora.Proof.FoldCore
public import Aurora.Proof.LatticeBackends
public import Aurora.Protocol.DreggFi.VaultAndBdlop
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Primality

/-! # Finite fields for the executable rings

A finite commutative ring is a field if a residue field already needs its whole
cardinality. We force the residue degree with Frobenius periods, so the only
large binary computation is a trace in the shipped carryless multiplier.
-/

public section
noncomputable section
namespace AuroraSoundness

open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Proof.BridgeCut Aurora.Proof.LatticeBackends

theorem p61NttMod_prime : Nat.Prime p61NttMod := by
  change Nat.Prime 2287828610704211969
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 127] }])

section Bdlop
open Aurora.Protocol.DreggFiSpine

/-- The first balance limb is precisely the arithmetic backend's NTT prime. -/
theorem p61First_prime : Nat.Prime p61First := p61NttMod_prime

/-- Complete factorization of the multiplicative group order is
`2^49 * 5 * 19 * 43`. The certificate uses generator 3. -/
theorem p61Second_prime : Nat.Prime p61Second := by
  change Nat.Prime 2299650559726059521
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 43] }])

private theorem root_of_divisor {p k : ℕ} (hp : Nat.Prime p) (hk : 2^k ∣ p-1) :
    ∃ g : (ZMod p)ˣ, orderOf g = 2^k := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hg
  have nz : orderOf g ≠ 0 := hg.symm ▸ Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  exact ⟨_, orderOf_pow_orderOf_div (x := g) nz (hg.symm ▸ hk)⟩

/-- A true two-field CRT and a root of exact order in each limb for every
common radix-2 transform length up to and including `2^49`. -/
theorem bdlop_crt_ntt (k : ℕ) (hk : k ≤ 49) :
    Nonempty (ZMod qBdlop ≃+* ZMod p61First × ZMod p61Second) ∧
    (∃ x : (ZMod p61First)ˣ, orderOf x = 2^k) ∧
    (∃ y : (ZMod p61Second)ˣ, orderOf y = 2^k) := by
  have cop := (Nat.coprime_primes p61First_prime p61Second_prime).mpr (by decide)
  have divides := pow_dvd_pow (2 : ℕ) hk
  exact ⟨⟨ZMod.chineseRemainder cop⟩,
    root_of_divisor p61First_prime (divides.trans (by decide)),
    root_of_divisor p61Second_prime (divides.trans (by decide))⟩

end Bdlop

theorem goldilocksPrime_prime : Nat.Prime goldilocksPrime := by
  change Nat.Prime 18446744069414584321
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 17, 257, 65537] },
    .lucas { root := 3, primeFactors := [2] }])

def fpEquiv : Fp61 ≃ Fin fp61Mod :=
  ⟨fun a => ⟨a.val, a.lt⟩, fun a => ⟨a.val, a.isLt⟩, fun _ => rfl, fun _ => rfl⟩
def binEquiv : GF2_64 ≃ Fin (2^64) :=
  ⟨fun a => a.val.toFin, fun a => ⟨⟨a⟩⟩, fun _ => rfl, fun _ => rfl⟩
def cubicEquiv : GF2_192 ≃ GF2_64 × GF2_64 × GF2_64 :=
  ⟨fun a => (a.c0,a.c1,a.c2), fun a => ⟨a.1,a.2.1,a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
def quadEquiv : GF2_128 ≃ GF2_64 × GF2_64 :=
  ⟨fun a => (a.lo,a.hi), fun a => ⟨a.1,a.2⟩, fun _ => rfl, fun _ => rfl⟩
def towerEquiv : GF2_256 ≃ GF2_128 × GF2_128 :=
  ⟨fun a => (a.lo,a.hi), fun a => ⟨a.1,a.2⟩, fun _ => rfl, fun _ => rfl⟩

-- Lean also links this module into the checker. Keep finite enumerations in proofs.
noncomputable instance : Fintype Fp61 := by
  let _ : Finite Fp61 := Finite.of_equiv _ fpEquiv.symm
  exact Fintype.ofFinite _
noncomputable instance : Fintype GF2_64 := by
  let _ : Finite GF2_64 := Finite.of_equiv _ binEquiv.symm
  exact Fintype.ofFinite _
noncomputable instance : Fintype GF2_192 := by
  let _ : Finite GF2_192 := Finite.of_equiv _ cubicEquiv.symm
  exact Fintype.ofFinite _
noncomputable instance : Fintype GF2_128 := by
  let _ : Finite GF2_128 := Finite.of_equiv _ quadEquiv.symm
  exact Fintype.ofFinite _
noncomputable instance : Fintype GF2_256 := by
  let _ : Finite GF2_256 := Finite.of_equiv _ towerEquiv.symm
  exact Fintype.ofFinite _

theorem card_fp61 : Fintype.card Fp61 = 2^61 - 2^54 + 1 :=
  (Fintype.card_congr fpEquiv).trans ((Fintype.card_fin _).trans fp61Mod_eq)
theorem card_gf2_64 : Fintype.card GF2_64 = 2^64 :=
  (Fintype.card_congr binEquiv).trans (Fintype.card_fin _)
theorem card_gf2_192 : Fintype.card GF2_192 = 2^192 := by
  rw [Fintype.card_congr cubicEquiv, Fintype.card_prod, Fintype.card_prod, card_gf2_64]
  decide
theorem card_gf2_128 : Fintype.card GF2_128 = 2^128 := by
  rw [Fintype.card_congr quadEquiv, Fintype.card_prod, card_gf2_64]
  decide
theorem card_gf2_256 : Fintype.card GF2_256 = 2^256 := by
  rw [Fintype.card_congr towerEquiv, Fintype.card_prod, card_gf2_128]
  decide

attribute [instance] commRingFp61 commRingGF2_64 commRingGF2_192
@[instance_reducible] instance commRingGF2_128 : CommRing GF2_128 :=
  commRingOfModel GF2_128.ringModel
@[instance_reducible] instance commRingGF2_256 : CommRing GF2_256 :=
  commRingOfModel GF2_256.ringModel

noncomputable instance : Field Fp61 := by
  letI : Fact (Nat.Prime fp61Mod) := ⟨p61NttMod_prime⟩
  let f : Fp61 →+* ZMod fp61Mod :=
    { toFun := fun a => ↑a.val
      map_zero' := Nat.cast_zero
      map_one' := Nat.cast_one
      map_add' := fun a b => by
        change (((a.val + b.val) % fp61Mod : ℕ) : ZMod fp61Mod) = _
        rw [ZMod.natCast_mod, Nat.cast_add]
      map_mul' := fun a b => by
        change (((a.val * b.val) % fp61Mod : ℕ) : ZMod fp61Mod) = _
        rw [ZMod.natCast_mod, Nat.cast_mul] }
  have hi : Function.Injective f := by
    intro a b h
    apply ModRing.mk_eq
    have e := congrArg ZMod.val h
    change (a.val : ZMod fp61Mod).val = (b.val : ZMod fp61Mod).val at e
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.lt,
      Nat.mod_eq_of_lt b.lt] at e
  letI := Function.Injective.isDomain f hi
  exact Fintype.fieldOfDomain _

theorem fp61_two_ne_zero : (2 : Fp61) ≠ 0 := by
  rw [← one_add_one_eq_two]
  change Fp61.add Fp61.one Fp61.one ≠ Fp61.zero
  decide

theorem domain_of_residue_degree {R : Type} [CommRing R] [Fintype R]
    [Nontrivial R] [CharP R 2] {d : ℕ} (hc : Fintype.card R = 2^d)
    (h : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], (R →+* K) →
      ∀ n : ℕ, 0 < n → Fintype.card K = 2^n → d ≤ n) : IsDomain R := by
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  let : Fintype (R ⧸ I) := Fintype.ofSurjective f hs
  let : CharP (R ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast f, CharP.cast_eq_zero R 2, map_zero])
  obtain ⟨n, _, hn⟩ := FiniteField.card (R ⧸ I) 2
  have hle : Fintype.card R ≤ Fintype.card (R ⧸ I) := by
    rw [hc, hn]
    exact Nat.pow_le_pow_right (by decide) (h _ f n n.pos hn)
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs, le_antisymm hle (Fintype.card_le_of_surjective f hs)⟩
  exact Function.Injective.isDomain f hb.1

private theorem add_self_two {R : Type} [CommRing R] [CharP R 2] (x : R) : x+x = 0 := by
  have h : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  rw [← two_mul, h, zero_mul]

@[expose] def traceStep (a : GF2_64) : ℕ → GF2_64
  | 0 => GF2_64.zero
  | n+1 => let t := traceStep a n; GF2_64.add (GF2_64.mul t t) a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cX63_trace : traceStep cX63 64 = GF2_64.one := by
  have h : (traceStep cX63 64).val.toNat = 1 := by decide +kernel
  exact congrArg GF2_64.mk (BitVec.eq_of_toNat_eq h)

private theorem trace_translate (a : GF2_64) (i j : ℕ) :
    traceStep a (i+j) = traceStep a i ^ (2^j) + traceStep a j := by
  induction j with
  | zero => exact (by rw [Nat.add_zero, pow_zero, pow_one]; exact (add_zero _).symm)
  | succ j ih =>
    change traceStep a (i+j) * traceStep a (i+j) + a =
      traceStep a i ^ (2^(j+1)) + (traceStep a j * traceStep a j + a)
    rw [ih, pow_succ, pow_mul, ← sq, gf2_64_frobenius_sq, add_assoc, sq (traceStep a j)]

theorem charTwo {R : Type} [CommRing R] [Nontrivial R]
    (h : ∀ a : R, a+a = 0) : CharP R 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa [← one_add_one_eq_two] using h 1)

instance : Nontrivial GF2_64 := ⟨0,1,fun e => Nat.zero_ne_one (congrArg (fun x : GF2_64 => x.val.toNat) e)⟩
instance : CharP GF2_64 2 := charTwo GF2_64.char2_add_self

open Function in
theorem degree_multiple {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (hn : Fintype.card K = 2^n)
    (f : GF2_64 →+* K) : 64 ∣ n := by
  let t := traceStep cX63 32
  have h : t^(2^32) = t + 1 := by
    have e : t^(2^32) + t = 1 := (trace_translate cX63 32 32).symm.trans cX63_trace
    calc
      _ = t ^ (2^32) + t + t := by rw [add_assoc, add_self_two, add_zero]
      _ = t + 1 := by rw [e, add_comm]
  let x := f t
  let F := ⇑(frobenius K 2)
  have shift : F^[32] x = x + 1 := by
    change (frobenius K 2)^[32] (f t) = f t + 1
    rw [iterate_frobenius, ← map_pow, h, map_add, map_one]
  have full : IsPeriodicPt F 64 x := by
    change F^[32+32] x = x
    rw [iterate_add_apply, shift]
    change (frobenius K 2)^[32] (x+1) = x
    rw [iterate_frobenius, ← iterateFrobenius_def]
    rw [map_add, map_one]
    have e : iterateFrobenius K 2 32 x = x+1 := by
      rw [iterateFrobenius_def, ← iterate_frobenius]; exact shift
    rw [e, add_assoc, add_self_two, add_zero]
  have half : ¬ minimalPeriod F x ∣ 32 := by
    intro hd
    have e : F^[32] x = x := isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
    exact one_ne_zero (add_left_cancel (shift.symm.trans (e.trans (add_zero x).symm)))
  have eq : minimalPeriod F x = 64 :=
    Nat.eq_prime_pow_of_dvd_least_prime_pow (k := 5) Nat.prime_two half full.minimalPeriod_dvd
  rw [← eq, ← isPeriodicPt_iff_minimalPeriod_dvd]
  change (frobenius K 2)^[n] x = x
  rw [iterate_frobenius, ← hn, FiniteField.pow_card]

noncomputable instance : Field GF2_64 := by
  letI : IsDomain GF2_64 := domain_of_residue_degree card_gf2_64 fun _ _ _ _ f _ hn hc =>
    Nat.le_of_dvd hn (degree_multiple hc f)
  exact Fintype.fieldOfDomain _

instance : Nontrivial GF2_192 := ⟨0,1,fun e => zero_ne_one (congrArg GF2_192.c0 e : (0 : GF2_64) = 1)⟩
instance : CharP GF2_192 2 := charTwo GF2_192.char2_add_self

def embedCubic : GF2_64 →+* GF2_192 where
  toFun a := ⟨a,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    change GF2_192.mk _ 0 0 = GF2_192.add _ _
    simp [GF2_192.add, show (0 : GF2_64) = GF2_64.zero from rfl, GF2_64.zero_add]
    rfl
  map_mul' a b := by
    change GF2_192.mk _ 0 0 = GF2_192.mul _ _
    simp [GF2_192.mul, show (0 : GF2_64) = GF2_64.zero from rfl,
      GF2_64.mul_zero, GF2_64.zero_mul, GF2_64.add_zero]
    rfl

open Function in
theorem domain_gf2_192 : IsDomain GF2_192 := by
    apply domain_of_residue_degree card_gf2_192
    intro K _ _ _ f n hn hc
    have h64 := degree_multiple hc (f.comp embedCubic)
    let z : GF2_192 := ⟨0,1,0⟩
    let y := f z
    have e3 : y^2*y = y+1 := by
      change f z ^ 2 * f z = f z + 1
      rw [← map_pow, ← map_mul, ← map_one f, ← map_add]
      apply congrArg f
      rw [sq]
      change GF2_192.mul (GF2_192.mul z z) z = GF2_192.add z GF2_192.one
      simp only [z, GF2_192.mul, GF2_192.add, GF2_192.one,
        show (0 : GF2_64) = GF2_64.zero from rfl, show (1 : GF2_64) = GF2_64.one from rfl,
        GF2_64.mul_zero, GF2_64.zero_mul, GF2_64.one_mul, GF2_64.zero_add, GF2_64.add_zero]
    have e8 : y^8 = y := by
      have e4 : y^4 = y^2+y := by
        calc
          _ = y^2*y*y := by ring
          _ = _ := by rw [e3]; ring
      rw [show (8 : ℕ) = 4*2 by decide, pow_mul, e4, add_sq,
        show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2, zero_mul, zero_mul,
        add_zero, ← pow_mul, show (2 : ℕ)*2 = 4 by decide, e4]
      rw [add_comm _ y, add_assoc, add_self_two, add_zero]
    let F := ⇑(frobenius K 2)
    have p3 : IsPeriodicPt F 3 y := by
      change (frobenius K 2)^[3] y = y
      rw [iterate_frobenius]; exact e8
    have hn' : IsPeriodicPt F n y := by
      change (frobenius K 2)^[n] y = y
      rw [iterate_frobenius, ← hc, FiniteField.pow_card]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp p3.minimalPeriod_dvd with e|e
    · have ey : y^2 = y := (isPeriodicPt_iff_minimalPeriod_dvd (f := F) (x := y) (n := 1)).mpr
        (by rw [e])
      rw [ey, ← sq, ey] at e3
      exact False.elim (one_ne_zero (add_left_cancel (e3.symm.trans (add_zero y).symm)))
    · have h3 : 3 ∣ n := e ▸ hn'.minimalPeriod_dvd
      exact Nat.le_of_dvd hn ((by decide : Nat.Coprime 64 3).mul_dvd_of_dvd_of_dvd h64 h3)

noncomputable instance : Field GF2_192 := by
  letI := domain_gf2_192
  exact Fintype.fieldOfDomain _

/-- The norm is nonzero because a zero with nonzero high limb
would give an Artin–Schreier root after division by that limb. -/
private theorem quadratic_inverse {K : Type} [Field K] [CharP K 2]
    (a : K) (ha : ∀ z : K, z*z + z ≠ a)
    (x y : K) (h : x = 0 → y = 0 → False) :
    ∃ u v : K, x*u + a*(y*v) = 1 ∧ (x*v + y*u) + y*v = 0 := by
  let d := x*(x+y) + a*(y*y)
  have hd : d ≠ 0 := by
    by_cases hy : y = 0
    · simpa [d, hy] using (show x ≠ 0 from fun hx => h hx hy)
    intro he
    apply ha (x/y)
    field_simp
    unfold d at he
    have hz := add_self_two (a*y^2)
    linear_combination he - hz
  refine ⟨(x+y)/d,y/d,?_,?_⟩
  · field_simp
    unfold d
    ring
  · rw [show x*(y/d) + y*((x+y)/d) + y*(y/d) =
        (x*y/d+x*y/d) + (y*y/d+y*y/d) by ring, add_self_two, add_self_two, add_zero]

theorem cX63_no_root (z : GF2_64) : z*z + z ≠ cX63 := by
  intro e
  have step : ∀ j : ℕ, traceStep cX63 j = z^(2^j) + z := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one, add_self_two]; rfl
    | succ j ih =>
      change traceStep cX63 j * traceStep cX63 j + cX63 = _
      rw [ih, ← sq, gf2_64_frobenius_sq, ← e, ← sq z, add_assoc, ← add_assoc (z^2),
        add_self_two, zero_add, pow_succ (2 : ℕ) j, pow_mul]
  have he := step 64
  rw [cX63_trace, ← card_gf2_64, FiniteField.pow_card, add_self_two] at he
  exact one_ne_zero he

theorem quadratic_isField : IsField GF2_128 where
  exists_pair_ne := ⟨0,1,fun e => zero_ne_one (congrArg GF2_128.lo e : (0 : GF2_64) = 1)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,e₀,e₁⟩ := quadratic_inverse cX63 cX63_no_root x y
      (by rintro rfl rfl; exact h rfl)
    exact ⟨⟨u,v⟩, congrArg₂ GF2_128.mk e₀ e₁⟩

noncomputable instance : Field GF2_128 := quadratic_isField.toField
instance : CharP GF2_128 2 := charTwo GF2_128.char2_add_self

theorem betaX63U_no_root (z : GF2_128) : z*z + z ≠ GF2_256.betaX63U := by
  intro e
  have hi := congrArg GF2_128.hi e
  change z.lo*z.hi + z.hi*z.lo + z.hi*z.hi + z.hi = cX63 at hi
  rw [mul_comm z.lo z.hi, add_self_two, zero_add] at hi
  exact cX63_no_root z.hi hi

theorem tower_isField : IsField GF2_256 where
  exists_pair_ne := ⟨0,1,fun e => zero_ne_one (congrArg GF2_256.lo e : (0 : GF2_128) = 1)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,e₀,e₁⟩ := quadratic_inverse GF2_256.betaX63U betaX63U_no_root x y
      (by rintro rfl rfl; exact h rfl)
    exact ⟨⟨u,v⟩, congrArg₂ GF2_256.mk e₀ e₁⟩

noncomputable instance : Field GF2_256 := tower_isField.toField
instance : CharP GF2_256 2 := charTwo GF2_256.char2_add_self

theorem exists_goldilocks_order_unit_gf2_192 :
    ∃ g : GF2_192ˣ, orderOf g = goldilocksPrime := by
  let : Fact (Nat.Prime goldilocksPrime) := ⟨goldilocksPrime_prime⟩
  apply exists_prime_orderOf_dvd_card
  rw [Fintype.card_units, card_gf2_192]
  exact ⟨goldilocksCofactor, goldilocks_divides_gf2_192_unit_order.2.symm.trans (Nat.mul_comm _ _)⟩

theorem goldilocks_bridgeCut_gf2_192 :
    ∃ g : GF2_192ˣ, rpow GF2_192.ringModel g goldilocksPrime = GF2_192.one ∧
      HasOrderAtLeast GF2_192.ringModel g goldilocksPrime ∧
      goldilocksCofactor * goldilocksPrime = gf2_192UnitOrder := by
  obtain ⟨g, hg⟩ := exists_goldilocks_order_unit_gf2_192
  exact ⟨g, goldilocks_unit_discharges_bridgeCut GF2_192.ringModel g hg⟩

open Polynomial Aurora.Proof.MoeFold

theorem reedSolomon_unique_decoding_recovery_gf2_192
    (n k : Nat) (domain : Fin n → GF2_192) (hInj : Function.Injective domain)
    (obs : Fin n → Option GF2_192) (errBound : Nat)
    (hRadius : 2 * errBound < n - (k - 1))
    (P₁ P₂ : { P : GF2_192[X] // P.natDegree < k })
    (hView₁ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₁ obs errBound)
    (hView₂ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₂ obs errBound) :
    P₁ = P₂ := by
  exact reedSolomon_unique_decoding_recovery n k domain hInj obs errBound hRadius P₁ P₂ hView₁ hView₂

theorem reedSolomon_unique_decoding_recovery_fp61
    (n k : Nat) (domain : Fin n → Fp61) (hInj : Function.Injective domain)
    (obs : Fin n → Option Fp61) (errBound : Nat)
    (hRadius : 2 * errBound < n - (k - 1))
    (P₁ P₂ : { P : Fp61[X] // P.natDegree < k })
    (hView₁ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₁ obs errBound)
    (hView₂ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₂ obs errBound) :
    P₁ = P₂ := by
  exact reedSolomon_unique_decoding_recovery n k domain hInj obs errBound hRadius P₁ P₂ hView₁ hView₂

theorem interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho_gf2_192
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m₀ k A : ℕ} {dom : ι → GF2_192} (hInj : Function.Injective dom)
    (f : Fin m₀ → ι → GF2_192) (Cand : Finset (Fin m₀ → GF2_192[X]))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hRate : ((k - 1 : ℕ) : ℝ) ≤ ρ * Fintype.card ι)
    (hAgreeReal : (Real.sqrt ρ + η) * Fintype.card ι ≤ A)
    (hDeg : ∀ U ∈ Cand, ∀ r : Fin m₀, (U r).natDegree < k)
    (hAgree : ∀ U ∈ Cand, A ≤ (rsInterleavedAgreeSet dom f U).card) :
    Cand.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊ := by
  exact interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho hInj f Cand ρ η hρ hη hRate hAgreeReal hDeg hAgree

theorem interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho_fp61
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m₀ k A : ℕ} {dom : ι → Fp61} (hInj : Function.Injective dom)
    (f : Fin m₀ → ι → Fp61) (Cand : Finset (Fin m₀ → Fp61[X]))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hRate : ((k - 1 : ℕ) : ℝ) ≤ ρ * Fintype.card ι)
    (hAgreeReal : (Real.sqrt ρ + η) * Fintype.card ι ≤ A)
    (hDeg : ∀ U ∈ Cand, ∀ r : Fin m₀, (U r).natDegree < k)
    (hAgree : ∀ U ∈ Cand, A ≤ (rsInterleavedAgreeSet dom f U).card) :
    Cand.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊ := by
  exact interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho hInj f Cand ρ η hρ hη hRate hAgreeReal hDeg hAgree

end AuroraSoundness
