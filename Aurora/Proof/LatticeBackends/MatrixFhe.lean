module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Proof.LatticeBackends.FiniteSums

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

universe u

/-! ## Multi-limb RNS matrix FHE and linear projection secrecy -/

/-- Tropical max-plus noise budget tracker (`level` = $\lceil \log_2 \|e\|_\infty \rceil$) for
$C_{127}^{(7)}$ 30-bit RNS Matrix-FHE LoRA evaluation. -/
structure TropicalNoise where
  level : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Tropical addition (ciphertext addition noise growth: $\max(e_1, e_2)$). -/
@[expose] def tropAdd (a b : TropicalNoise) : TropicalNoise :=
  ⟨Nat.max a.level b.level⟩

/-- Tropical multiplication (ciphertext multiplication noise growth: $e_1 + e_2$). -/
@[expose] def tropMul (a b : TropicalNoise) : TropicalNoise :=
  ⟨a.level + b.level⟩

theorem tropAdd_comm (a b : TropicalNoise) : tropAdd a b = tropAdd b a := by
  cases a; cases b
  unfold tropAdd
  exact congrArg TropicalNoise.mk (Nat.max_comm _ _)

theorem tropAdd_assoc (a b c : TropicalNoise) :
    tropAdd (tropAdd a b) c = tropAdd a (tropAdd b c) := by
  cases a; cases b; cases c
  unfold tropAdd
  exact congrArg TropicalNoise.mk (Nat.max_assoc _ _ _)

theorem tropMul_distrib_tropAdd (a b c : TropicalNoise) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  cases a with | mk la =>
  cases b with | mk lb =>
  cases c with | mk lc =>
  dsimp only [tropMul, tropAdd]
  refine congrArg TropicalNoise.mk ?_
  by_cases h : lb ≤ lc
  · have h1 : Nat.max lb lc = lc := Nat.max_eq_right h
    have h2 : Nat.max (la + lb) (la + lc) = la + lc := Nat.max_eq_right (by omega)
    rw [h1, h2]
  · have h1 : Nat.max lb lc = lb := Nat.max_eq_left (by omega)
    have h2 : Nat.max (la + lb) (la + lc) = la + lb := Nat.max_eq_left (by omega)
    rw [h1, h2]

/-- Pre-decryption `vCKKS` integrity receipt carrying a full-width 256-bit commitment digest
(`Aurora.Core.Syntax.Hash256`) and certified round-by-round soundness floor (`≥ 128` bits). -/
structure VCkksIntegrityReceipt where
  commitmentDigest : Aurora.Core.Syntax.Hash256
  rbrSoundnessBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Decidable check that a `VCkksIntegrityReceipt` meets the `128`-bit RBR soundness floor. -/
@[expose] def VCkksIntegrityReceipt.isValid (rcpt : VCkksIntegrityReceipt) : Bool :=
  decide (128 ≤ rcpt.rbrSoundnessBits)

/-- Decidable guard checking that an optional `vCKKS` receipt is present with `128 ≤ rbrSoundnessBits`. -/
@[expose] def hasValidVCkksReceipt (receipt : Option VCkksIntegrityReceipt) : Bool :=
  match receipt with
  | none      => false
  | some rcpt => rcpt.isValid

/-- Multi-limb RNS Matrix-FHE ciphertext carrying `rnsLimbs` residue channels (`Fin rnsLimbs → Nat`),
its tracked tropical noise level, and an optional pre-decryption `vCKKS` integrity receipt. -/
structure FheCiphertext (rnsLimbs : Nat) where
  residues : Fin rnsLimbs → Nat
  noise    : TropicalNoise
  receipt  : Option VCkksIntegrityReceipt

/-- CRT/RNS linear recombination of `rnsLimbs` residue channels modulo `plainMod`. -/
@[expose] def rnsRecombineMod {rnsLimbs : Nat} (plainMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (residues : Fin rnsLimbs → Nat) : Nat :=
  finSumNat (fun i => crtWeights i * residues i) % plainMod

/-- Decidable noise-budget safety guard `2 * plainMod * 2^noise.level < qMod`. -/
@[expose] def fheNoiseSafe (plainMod qMod : Nat) (noise : TropicalNoise) : Bool :=
  decide (2 * plainMod * Nat.pow 2 noise.level < qMod)

/-- Guarded `C_{127}^{(7)}` multi-limb RNS Matrix-FHE LoRA decryption: refuses decryption unless
**both** a valid `≥ 128`-bit `vCKKS` integrity receipt is attached AND the tropical noise bound
`2 * plainMod * 2^noise.level < qMod` holds, blocking malformed-ciphertext reaction-oracle attacks. -/
@[expose] def decryptMatrixFheLora {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs) : Option Nat :=
  if hasValidVCkksReceipt ct.receipt && fheNoiseSafe plainMod qMod ct.noise then
    some (rnsRecombineMod plainMod crtWeights ct.residues)
  else
    none

theorem decryptMatrixFheLora_rejects_unverified {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hUnver : hasValidVCkksReceipt ct.receipt = false) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  unfold decryptMatrixFheLora
  simp only [hUnver, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem decryptMatrixFheLora_rejects_missing_receipt {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hNone : ct.receipt = none) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none :=
  decryptMatrixFheLora_rejects_unverified plainMod qMod crtWeights ct (by simp [hasValidVCkksReceipt, hNone])

theorem decryptMatrixFheLora_rejects_weak_receipt {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (rcpt : VCkksIntegrityReceipt) (hSome : ct.receipt = some rcpt)
    (hWeak : rcpt.rbrSoundnessBits < 128) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  apply decryptMatrixFheLora_rejects_unverified plainMod qMod crtWeights ct
  unfold hasValidVCkksReceipt VCkksIntegrityReceipt.isValid
  rw [hSome]
  simp only [decide_eq_false_iff_not]
  omega

theorem decryptMatrixFheLora_rejects_noise_overflow {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hOver : qMod ≤ 2 * plainMod * Nat.pow 2 ct.noise.level) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  unfold decryptMatrixFheLora fheNoiseSafe
  have hf : decide (2 * plainMod * Nat.pow 2 ct.noise.level < qMod) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem decryptMatrixFheLora_some_iff {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs) (v : Nat) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = some v ↔
      (∃ rcpt : VCkksIntegrityReceipt, ct.receipt = some rcpt ∧ 128 ≤ rcpt.rbrSoundnessBits) ∧
      2 * plainMod * Nat.pow 2 ct.noise.level < qMod ∧
      v = rnsRecombineMod plainMod crtWeights ct.residues := by
  unfold decryptMatrixFheLora fheNoiseSafe
  cases hRcpt : ct.receipt with
  | none =>
    simp only [hasValidVCkksReceipt, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq, false_iff]
    rintro ⟨⟨rcpt, hEq, _⟩, _, _⟩
    cases hEq
  | some rcpt =>
    unfold hasValidVCkksReceipt VCkksIntegrityReceipt.isValid
    by_cases hBits : 128 ≤ rcpt.rbrSoundnessBits
    · simp only [hBits, decide_true, Bool.true_and]
      by_cases hB : 2 * plainMod * Nat.pow 2 ct.noise.level < qMod
      · simp only [hB, decide_true, ↓reduceIte, Option.some.injEq, true_and, eq_comm]
        constructor
        · intro hv; exact ⟨⟨rcpt, rfl, hBits⟩, hv⟩
        · intro ⟨_, hv⟩; exact hv
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
          false_iff, not_and]
        intro _ hContra
        exact hContra
    · simp only [hBits, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq, false_iff]
      rintro ⟨⟨rcpt', hEq, hB'⟩, _, _⟩
      injection hEq with hEq'
      subst hEq'
      exact hBits hB'

/-- Concrete $C_{127}^{(7)}$ 7-limb 30-bit RNS LoRA decrypt witness (`2^210` modulus, `16`-bit
plaintext, noise level `32`, 7 RNS residue limbs, and valid `128`-bit `VCkksIntegrityReceipt`
with full-width 256-bit `Hash256` commitment digest). -/
theorem c127_rns30_lora_decrypt_witness :
    let crtWeights : Fin 7 → Nat := fun _ => 1
    let residues : Fin 7 → Nat := fun i => i.val + 3
    let digest : Aurora.Core.Syntax.Hash256 :=
      { w0 := 0x243f6a8885a308d3, w1 := 0x13198a2e03707344,
        w2 := 0xa4093822299f31d0, w3 := 0x082efa98ec4e6c89 }
    let ct : FheCiphertext 7 :=
      { residues := residues
        noise    := ⟨32⟩
        receipt  := some { commitmentDigest := digest, rbrSoundnessBits := 128 } }
    decryptMatrixFheLora (Nat.pow 2 16) (Nat.pow 2 210) crtWeights ct = some 42 := by
  decide

/-- Retained RNS limbs for one coefficient of a standard rescaling gate.
The level parameters and input residues are public inputs to the check. -/
structure VCkksRescaleRelation (rnsLimbs : Nat) where
  qMod : Fin rnsLimbs → Nat
  qPos : ∀ i, 0 < qMod i
  pDrop : Nat
  pPos : 0 < pDrop
  cIn : Fin rnsLimbs → Int
  cOut : Fin rnsLimbs → Int
  rRound : Fin rnsLimbs → Int
  bRound : Nat

/-- Retained-limb gate equation and centered range check. -/
@[expose] def checkVCkksRescaleCongruence {n : Nat} (R : VCkksRescaleRelation n) : Bool :=
  decide (∀ i, (R.cIn i - (R.pDrop : Int) * R.cOut i - R.rRound i) % (R.qMod i : Int) = 0 ∧
    (R.rRound i).natAbs ≤ R.bRound ∧ 2 * R.bRound < R.qMod i)

theorem verifyVCkksRescaleCongruence_sound {n : Nat} (R : VCkksRescaleRelation n)
    (h : checkVCkksRescaleCongruence R = true) (i : Fin n) :
    (R.qMod i : Int) ∣ R.cIn i - (R.pDrop : Int) * R.cOut i - R.rRound i ∧
      (R.rRound i).natAbs ≤ R.bRound ∧ 2 * R.bRound < R.qMod i := by
  unfold checkVCkksRescaleCongruence at h
  obtain ⟨hc, hb⟩ := of_decide_eq_true h i
  exact ⟨Int.dvd_of_emod_eq_zero hc, hb⟩

/-- Certificates for cancellation of the dropped prime on the retained limbs. -/
structure VCkksRescaleProof (n : Nat) where
  invDrop : Fin n → Int

/-- Standard rescaling with the dropped-limb side check of vCKKS Eq. (7).
The verifier supplies the original ciphertext's dropped residue independently.
The strict half-width gives a unique representative of that residue. -/
@[expose] def verifyVCkksRescale {n : Nat} (R : VCkksRescaleRelation n)
    (droppedInput : Int) (pf : VCkksRescaleProof n) : Bool :=
  checkVCkksRescaleCongruence R && decide (2 * R.bRound < R.pDrop ∧
    ∀ i, (droppedInput - R.rRound i) % (R.pDrop : Int) = 0 ∧
      (pf.invDrop i * (R.pDrop : Int) - 1) % (R.qMod i : Int) = 0)

private theorem smallResidue_unique {p B : Nat} {x y : Int} (hx : x.natAbs ≤ B)
    (hy : y.natAbs ≤ B) (hp : 2 * B < p) (h : (p : Int) ∣ x - y) : x = y := by
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hd
  by_cases he : x = y
  · exact he
  · have := Nat.le_of_dvd (show 0 < (x - y).natAbs by omega) hd
    omega

private theorem cancelDrop {q p x y inv : Int} (hi : q ∣ inv * p - 1)
    (h : q ∣ p * (x - y)) : x % q = y % q := by
  have hm : q ∣ inv * (p * (x - y)) := Int.dvd_mul_of_dvd_right h
  have hn : q ∣ (inv * p - 1) * (x - y) := Int.dvd_mul_of_dvd_left hi
  rw [Int.sub_mul, Int.one_mul, Int.mul_assoc] at hn
  have hd := Int.dvd_sub hm hn
  have sub (a b : Int) : a - (a - b) = b := by omega
  rw [sub] at hd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)

/-- Accepted proofs for the same input and level parameters agree on
the entire output residue and the signed rounding witness. -/
theorem verifyVCkksRescale_unique {n : Nat} (R S : VCkksRescaleRelation n)
    (drop : Int) (pf pf' : VCkksRescaleProof n)
    (hr : verifyVCkksRescale R drop pf = true)
    (hs : verifyVCkksRescale S drop pf' = true)
    (hp : S.pDrop = R.pDrop) (hq : S.qMod = R.qMod) (hi : S.cIn = R.cIn)
    (hb : S.bRound = R.bRound) (i : Fin n) :
    (R.cOut i % (R.qMod i : Int), R.rRound i) =
      (S.cOut i % (S.qMod i : Int), S.rRound i) := by
  simp only [verifyVCkksRescale, Bool.and_eq_true, decide_eq_true_eq] at hr hs
  obtain ⟨hrq, hbr, _⟩ := verifyVCkksRescaleCongruence_sound R hr.1 i
  obtain ⟨hsq, hbs, _⟩ := verifyVCkksRescaleCongruence_sound S hs.1 i
  have hd₁ := Int.dvd_of_emod_eq_zero (hr.2.2 i).1
  have hd₂ := Int.dvd_of_emod_eq_zero (hs.2.2 i).1
  rw [hp] at hd₂
  rw [hb] at hbs
  have he : R.rRound i = S.rRound i := by
    apply smallResidue_unique hbr hbs hr.2.1
    have hd := Int.dvd_sub hd₂ hd₁
    rwa [show drop - S.rRound i - (drop - R.rRound i) = R.rRound i - S.rRound i by omega] at hd
  rw [hp, hq, hi, ← he] at hsq
  rw [hq, ← he]
  refine Prod.ext (cancelDrop (Int.dvd_of_emod_eq_zero (hr.2.2 i).2) ?_) rfl
  rw [Int.mul_sub]
  have hd := Int.dvd_sub hsq hrq
  have sub (a b c r : Int) : a - b - r - (a - c - r) = c - b := by omega
  rwa [sub] at hd

/-- Opt-in rescale gate. The existing receipt and noise checks still run.
Every output must equal the actual canonical ciphertext residue. -/
@[expose] def decryptMatrixFheLoraWithRescale {n : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin n → Nat) (ct : FheCiphertext n) (R : VCkksRescaleRelation n)
    (drop : Int) (proof : Option (VCkksRescaleProof n)) : Option Nat :=
  match proof with
  | none => none
  | some pf =>
    if verifyVCkksRescale R drop pf &&
      decide (∀ i, (ct.residues i : Int) = R.cOut i % (R.qMod i : Int)) then
      decryptMatrixFheLora plainMod qMod crtWeights ct
    else none

theorem decryptMatrixFheLoraWithRescale_sound {n : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin n → Nat) (ct : FheCiphertext n) (R : VCkksRescaleRelation n)
    (drop : Int) (proof : Option (VCkksRescaleProof n)) (v : Nat)
    (h : decryptMatrixFheLoraWithRescale plainMod qMod crtWeights ct R drop proof = some v) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = some v ∧
    (∃ pf, proof = some pf ∧ verifyVCkksRescale R drop pf = true) ∧
    ∀ i, (ct.residues i : Int) = R.cOut i % (R.qMod i : Int) := by
  cases proof with
  | none => cases h
  | some pf =>
    simp only [decryptMatrixFheLoraWithRescale, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i ok
      exact ⟨h, ⟨pf, rfl, ok.1⟩, ok.2⟩
    · cases h

/-- Two retained limbs, input 34, dropped prime 5 and centered remainder -1. -/
theorem vckks_rescale_decrypt_witness :
    let R : VCkksRescaleRelation 2 :=
      ⟨(fun i => if i.val = 0 then 11 else 13), by decide, 5, by decide,
       (fun i => if i.val = 0 then 1 else 8), (fun _ => 7), (fun _ => -1), 2⟩
    let pf : VCkksRescaleProof 2 := ⟨fun i => if i.val = 0 then 9 else 8⟩
    let ct : FheCiphertext 2 := ⟨fun _ => 7, ⟨0⟩, some ⟨⟨1, 2, 3, 4⟩, 128⟩⟩
    checkVCkksRescaleCongruence R = true ∧
    verifyVCkksRescale R 4 pf = true ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1) ct R 4 (some pf) = some 6 ∧
    checkVCkksRescaleCongruence { R with cOut := fun _ => 8 } = false ∧
    checkVCkksRescaleCongruence { R with bRound := 0 } = false ∧
    checkVCkksRescaleCongruence { R with bRound := 6 } = false ∧
    verifyVCkksRescale { R with bRound := 3 } 4 pf = false ∧
    verifyVCkksRescale R 3 pf = false ∧
    verifyVCkksRescale R 4 ⟨fun _ => 1⟩ = false ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1)
      { ct with residues := fun _ => 8 } R 4 (some pf) = none ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1) ct R 4 none = none := by decide

/-- Linear projection secrecy descriptor (`AUDIT_W5_01 C-04`): tracks secrecy label (`pub` vs `hid`),
rank of the revealed linear projection `projRank`, and independent blinding-mask nullity `maskNullity`. -/
structure LinearProjectionSpec where
  sec         : SecrecyLabel
  projRank    : Nat
  maskNullity : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **`AUDIT_W5_01 C-04` `@Hid` Linear-Projection Secrecy Guard (`checkLinearProjectionSecrecy`):**
Rejects any `.hid` linear projection whose blinding nullity is strictly smaller than its rank
(`maskNullity < projRank`). -/
@[expose] def checkLinearProjectionSecrecy (spec : LinearProjectionSpec) : Bool :=
  match spec.sec with
  | .pub => true
  | .hid => decide (spec.projRank ≤ spec.maskNullity)

theorem checkLinearProjectionSecrecy_rejects_underblinded_hid (spec : LinearProjectionSpec)
    (hHid : spec.sec = .hid) (hUnder : spec.maskNullity < spec.projRank) :
    checkLinearProjectionSecrecy spec = false := by
  unfold checkLinearProjectionSecrecy
  rw [hHid]
  simp only [decide_eq_false_iff_not]
  omega

theorem checkLinearProjectionSecrecy_hid_iff (spec : LinearProjectionSpec)
    (hHid : spec.sec = .hid) :
    checkLinearProjectionSecrecy spec = true ↔ spec.projRank ≤ spec.maskNullity := by
  unfold checkLinearProjectionSecrecy
  rw [hHid]
  simp only [decide_eq_true_eq]

/-- Unmasked rank-`n` identity projection matrix applied to witness `w : Fin n → R`. -/
@[expose] def identityProjection {R : Type u} (C : CommRingModel R) {n : Nat}
    (w : Fin n → R) : Fin n → R :=
  fun i => finSum C (fun j : Fin n => C.mul (if i = j then C.one else C.zero) (w j))

theorem identityProjection_eq_self {R : Type u} (C : CommRingModel R) {n : Nat}
    (w : Fin n → R) :
    identityProjection C w = w := by
  funext i
  unfold identityProjection
  have hPt : (fun j : Fin n => C.mul (if i = j then C.one else C.zero) (w j)) =
      (fun j : Fin n => if j = i then w j else C.zero) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, C.one_mul]
    · have hij : i ≠ j := fun h => hji h.symm
      simp only [hji, hij, ↓reduceIte, C.zero_mul]
  rw [hPt, finSum_delta C i w]

/-- **Unblinded Identity Projection Witness-Leakage Theorem (`unblinded_identity_projection_leaks_hid_witness`):**
An unmasked (`maskNullity = 0`) rank-`n` (`n > 0`) linear projection uniquely reveals every distinct
secret witness `w₁ ≠ w₂` (`identityProjection C w₁ ≠ identityProjection C w₂`), and is statically
rejected by `checkLinearProjectionSecrecy` whenever `sec = .hid`. -/
theorem unblinded_identity_projection_leaks_hid_witness {R : Type u} (C : CommRingModel R)
    {n : Nat} (hn : 0 < n) (w₁ w₂ : Fin n → R) (hDiff : w₁ ≠ w₂) :
    identityProjection C w₁ ≠ identityProjection C w₂ ∧
    checkLinearProjectionSecrecy { sec := .hid, projRank := n, maskNullity := 0 } = false := by
  refine ⟨?_, ?_⟩
  · rw [identityProjection_eq_self C w₁, identityProjection_eq_self C w₂]
    exact hDiff
  · exact checkLinearProjectionSecrecy_rejects_underblinded_hid
      { sec := .hid, projRank := n, maskNullity := 0 } rfl hn

end Aurora.Proof.LatticeBackends

end
