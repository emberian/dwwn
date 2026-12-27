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

/-- Pre-phase RNS residue record carrying `rnsLimbs` already-computed residue channels
(`Fin rnsLimbs → Nat`), its tracked tropical noise level, and an optional pre-decryption `vCKKS`
integrity receipt. `decryptMatrixFheLora` below models only the CRT recombination after the
phase `(b - a * s) mod q_i` has been reduced to `residues`. Decryption with the secret key, from
mask and body, is `decryptRnsMlweLoraKeyed` in the keyed section at the end of this file. -/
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

/-! ## Keyed RNS-MLWE decryption

Two different attacks on approximate decryption are kept apart here.

- Passive (Li and Micciancio, ePrint 2020/1533, Definition 2, `IND-CPA^D`): the adversary sees
  decryptions of honestly computed ciphertexts. Unrounded decryption returns `m + e`, which gives
  the key equation `b - m' = a * s` (`approxDecrypt_reveals_key_equation`). Rounding at scale
  `2 * half` returns `m` itself when `|e| < half` (`decryptRnsMlweLoraKeyed_correct`).
- Active: the adversary submits a ciphertext it changed. A shift of `half - 1` turns rounded
  decryption into a one-bit test of the noise (`roundNearestScale_shifted_query_reveals_noise_bit`).
  `verifyRnsMlweBeforeDecrypt` checks, before the key is used, a receipt bound to mask and body and
  a rescaling certificate that fixes the body as a function of the declared pre-rescale input
  (`verifyThenDecryptRnsMlweLora_gate`). What authenticates that pre-rescale input is not modelled:
  a caller that declares a shifted input passes the gate. -/

section KeyedMatrixFhe

/-- Centered modular representative modulo `q ≥ 2` in `[-(q - 1) / 2, q / 2]`. -/
@[expose] def centeredMod (q : Nat) (x : Int) : Int :=
  let r := x % (q : Int)
  if r > (q : Int) / 2 then r - (q : Int) else r

/-- Whenever `z ≡ y (mod q)` (`2 ≤ q`) and `y ∈ [-(q - 1) / 2, q / 2]`, `centeredMod q z = y`. -/
theorem centeredMod_eq_of_no_wrap (q : Nat) (hq : 2 ≤ q) (z y : Int)
    (hcong : (q : Int) ∣ z - y)
    (hlo : -(((q - 1) / 2 : Nat) : Int) ≤ y)
    (hhi : y ≤ ((q / 2 : Nat) : Int)) :
    centeredMod q z = y := by
  rcases hcong with ⟨k, hk⟩
  have hz : z = y + (q : Int) * k := by omega
  unfold centeredMod
  dsimp only
  rw [hz, Int.add_mul_emod_self_left]
  by_cases hnonneg : 0 ≤ y
  · have hmod : y % (q : Int) = y := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod]
    have hnotgt : ¬ (y > (q : Int) / 2) := by omega
    simp [hnotgt]
  · have hpos : 0 ≤ y + (q : Int) := by omega
    have hlt : y + (q : Int) < (q : Int) := by omega
    have hrew : y = (y + (q : Int)) + (q : Int) * (-1) := by omega
    have hmod : y % (q : Int) = y + (q : Int) := by
      conv => lhs; rw [hrew]
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hpos hlt
    rw [hmod]
    have hgt : y + (q : Int) > (q : Int) / 2 := by omega
    simp only [hgt, ↓reduceIte]
    omega

/-- Nearest-integer scale rounding `⌊(x + half) / (2 * half)⌋` at even plaintext scale `Δ = 2 * half`. -/
@[expose] def roundNearestScale (half x : Int) : Int :=
  (x + half) / (2 * half)

/-- Rounding at scale `2 * half` returns `m` for every noise `e ∈ [-half, half)`, and `m + 1` at
the boundary `e = half`. -/
theorem roundNearestScale_removes_bounded_noise (half m e : Int)
    (hhalf : 1 ≤ half) (hlo : -half ≤ e) (hhi : e < half) :
    roundNearestScale half ((2 * half) * m + e) = m ∧
    roundNearestScale half ((2 * half) * m + half) = m + 1 := by
  unfold roundNearestScale
  have hne : (2 * half : Int) ≠ 0 := by omega
  have h1 : (2 * half) * m + e + half = (e + half) + m * (2 * half) := by
    rw [Int.mul_comm (2 * half) m]; omega
  have h2 : (2 * half) * m + half + half = 0 + (m + 1) * (2 * half) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (2 * half) m]; omega
  refine ⟨?_, ?_⟩
  · rw [h1, Int.add_mul_ediv_right _ _ hne,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
  · rw [h2, Int.add_mul_ediv_right _ _ hne,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

/-- Scalar / ring-element RLWE ciphertext `(a, b)` with `b = a * s + m + e` over any `CommRingModel R`. -/
@[expose] def rlweEncrypt {R : Type u} (C : CommRingModel R) (a s m e : R) : R × R :=
  (a, C.add (C.add (C.mul a s) m) e)

/-- Unrounded approximate RLWE decryption `b - a * s`: the CKKS phase without rounding or noise
flooding, the decryption attacked in Li and Micciancio (ePrint 2020/1533). -/
@[expose] def rlweApproxDecrypt {R : Type u} (C : CommRingModel R) (ct : R × R) (s : R) : R :=
  ringSub C ct.2 (C.mul ct.1 s)

/-- Dense matrix carrier `Fin m → Fin n → R` for rank-`d` MLWE key-recovery and LoRA FHE. -/
abbrev FheMat (R : Type u) (m n : Nat) := Fin m → Fin n → R

@[expose] def fheMatAdd {R : Type u} (C : CommRingModel R) {m n : Nat}
    (A B : FheMat R m n) : FheMat R m n :=
  fun i j => C.add (A i j) (B i j)

@[expose] def fheMatSub {R : Type u} (C : CommRingModel R) {m n : Nat}
    (A B : FheMat R m n) : FheMat R m n :=
  fun i j => ringSub C (A i j) (B i j)

@[expose] def fheMatMul {R : Type u} (C : CommRingModel R) {m d n : Nat}
    (A : FheMat R m d) (B : FheMat R d n) : FheMat R m n :=
  fun i j => finSum C (fun t => C.mul (A i t) (B t j))

@[expose] def fheMatId {R : Type u} (C : CommRingModel R) (d : Nat) : FheMat R d d :=
  fun i j => if i = j then C.one else C.zero

/-- Matrix MLWE ciphertext body `B = A * S + M + E` over `CommRingModel R`. -/
@[expose] def mlweEncryptBody {R : Type u} (C : CommRingModel R) {qDec d n : Nat}
    (A : FheMat R qDec d) (S : FheMat R d n) (M E : FheMat R qDec n) : FheMat R qDec n :=
  fheMatAdd C (fheMatAdd C (fheMatMul C A S) M) E

/-- Unrounded matrix MLWE decryption `Dec_approx(A, B, S) = B - A * S`. -/
@[expose] def mlweApproxDecrypt {R : Type u} (C : CommRingModel R) {qDec d n : Nat}
    (A : FheMat R qDec d) (B : FheMat R qDec n) (S : FheMat R d n) : FheMat R qDec n :=
  fheMatSub C B (fheMatMul C A S)

private theorem finSum_mul_left {R : Type u} (C : CommRingModel R) (c : R) :
    {w : Nat} → (f : Fin w → R) →
      C.mul c (finSum C f) = finSum C (fun i => C.mul c (f i))
  | 0, _ => C.mul_zero c
  | _ + 1, f => by
    unfold finSum
    rw [C.left_distrib, finSum_mul_left C c (tailFin f)]
    rfl

private theorem fheMatMul_assoc {R : Type u} (C : CommRingModel R) {m k d n : Nat}
    (P : FheMat R m k) (Q : FheMat R k d) (S : FheMat R d n) :
    fheMatMul C (fheMatMul C P Q) S = fheMatMul C P (fheMatMul C Q S) := by
  funext i j
  unfold fheMatMul
  have hL : (fun t : Fin d => C.mul (finSum C (fun u : Fin k => C.mul (P i u) (Q u t))) (S t j)) =
      (fun t : Fin d => finSum C (fun u : Fin k => C.mul (P i u) (C.mul (Q u t) (S t j)))) := by
    funext t
    rw [finSum_mul_right]
    refine congrArg (finSum C) (funext fun u => C.mul_assoc _ _ _)
  rw [hL, finSum_swap]
  refine congrArg (finSum C) (funext fun u => (finSum_mul_left C (P i u) _).symm)

private theorem fheMatId_mul {R : Type u} (C : CommRingModel R) {d n : Nat}
    (S : FheMat R d n) :
    fheMatMul C (fheMatId C d) S = S := by
  funext i j
  change identityProjection C (fun t => S t j) i = S i j
  exact congrFun (identityProjection_eq_self C (fun t => S t j)) i

private theorem ring_add_add_sub_left {R : Type u} (C : CommRingModel R) (x m e : R) :
    ringSub C (C.add (C.add x m) e) x = C.add m e := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.add_assoc x m e, C.add_comm x (C.add m e), C.add_assoc (C.add m e) x (C.neg x),
      C.add_right_neg, C.add_zero]

private theorem ring_add_sub_right {R : Type u} (C : CommRingModel R) (x y : R) :
    ringSub C (C.add x y) y = x := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.add_assoc, C.add_right_neg, C.add_zero]

/-- Unrounded decryption of an honest ciphertext returns `m + e`. Whoever knows `m` learns `e` and
the noiseless equation `b - m' = a * s`: over any ring, and over `Z_q` with centred decryption when
`m + e` does not wrap. -/
theorem approxDecrypt_reveals_key_equation :
    (∀ {R : Type u} (C : CommRingModel R) (a s m e : R),
      let ct := rlweEncrypt C a s m e
      let m' := rlweApproxDecrypt C ct s
      m' = C.add m e ∧ ringSub C m' m = e ∧ ringSub C ct.2 m' = C.mul a s) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ (a s b m e : Int),
      (q : Int) ∣ b - (a * s + m + e) →
      -(((q - 1) / 2 : Nat) : Int) ≤ m + e →
      m + e ≤ ((q / 2 : Nat) : Int) →
      let m' := centeredMod q (b - a * s)
      m' = m + e ∧ m' - m = e ∧ (q : Int) ∣ (b - m') - a * s) := by
  refine ⟨?_, ?_⟩
  · intro R C a s m e
    dsimp only [rlweEncrypt, rlweApproxDecrypt]
    have hm' : ringSub C (C.add (C.add (C.mul a s) m) e) (C.mul a s) = C.add m e :=
      ring_add_add_sub_left C (C.mul a s) m e
    rw [hm']
    refine ⟨rfl, ?_, ?_⟩
    · rw [C.add_comm m e]; exact ring_add_sub_right C e m
    · rw [C.add_assoc (C.mul a s) m e]; exact ring_add_sub_right C (C.mul a s) (C.add m e)
  · intro q hq a s b m e hcong hlo hhi
    dsimp only
    have hdiff : (q : Int) ∣ (b - a * s) - (m + e) := by
      have heq : (b - a * s) - (m + e) = b - (a * s + m + e) := by omega
      rw [heq]; exact hcong
    have hm' := centeredMod_eq_of_no_wrap q hq (b - a * s) (m + e) hdiff hlo hhi
    rw [hm']
    refine ⟨rfl, by omega, ?_⟩
    have heq2 : (b - (m + e)) - a * s = b - (a * s + m + e) := by omega
    rw [heq2]; exact hcong

/-- With an invertible mask `a`, one unrounded decryption gives the key: `s = aInv * (b - m')`
over any ring, and modulo `q` over `Z_q` when `m + e` does not wrap. -/
theorem approxDecrypt_one_query_recovers_key :
    (∀ {R : Type u} (C : CommRingModel R) (a aInv s m e : R),
      C.mul aInv a = C.one →
      let ct := rlweEncrypt C a s m e
      let m' := rlweApproxDecrypt C ct s
      C.mul aInv (ringSub C ct.2 m') = s) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ (a aInv s b m e : Int),
      (q : Int) ∣ aInv * a - 1 →
      (q : Int) ∣ b - (a * s + m + e) →
      -(((q - 1) / 2 : Nat) : Int) ≤ m + e →
      m + e ≤ ((q / 2 : Nat) : Int) →
      let m' := centeredMod q (b - a * s)
      (q : Int) ∣ aInv * (b - m') - s) := by
  refine ⟨?_, ?_⟩
  · intro R C a aInv s m e hinv
    dsimp only
    rw [(approxDecrypt_reveals_key_equation.1 C a s m e).2.2,
        ← C.mul_assoc, hinv, C.one_mul]
  · intro q hq a aInv s b m e hinv hcong hlo hhi
    dsimp only
    have hbm := (approxDecrypt_reveals_key_equation.{u}.2 q hq a s b m e hcong hlo hhi).2.2
    rcases hinv with ⟨k1, hk1⟩
    rcases hbm with ⟨k2, hk2⟩
    refine ⟨aInv * k2 + k1 * s, ?_⟩
    have h1 : aInv * a = (q : Int) * k1 + 1 := by omega
    have h2 : b - centeredMod q (b - a * s) = a * s + (q : Int) * k2 := by omega
    rw [h2, Int.mul_add, ← Int.mul_assoc, h1, Int.add_mul, Int.one_mul]
    grind

/-- The matrix form: `d` unrounded MLWE decryptions under a left-invertible mask `A` give
`M' = M + E`, `B - M' = A * S` and `AInv * (B - M') = S`. -/
theorem mlweApproxDecrypt_recovers_key {R : Type u} (C : CommRingModel R) {d n : Nat}
    (A AInv : FheMat R d d) (S M E : FheMat R d n)
    (hinv : fheMatMul C AInv A = fheMatId C d) :
    let B := mlweEncryptBody C A S M E
    let M' := mlweApproxDecrypt C A B S
    M' = fheMatAdd C M E ∧
    fheMatSub C B M' = fheMatMul C A S ∧
    fheMatMul C AInv (fheMatSub C B M') = S := by
  dsimp only [mlweEncryptBody, mlweApproxDecrypt]
  have hM' : fheMatSub C (fheMatAdd C (fheMatAdd C (fheMatMul C A S) M) E) (fheMatMul C A S) =
      fheMatAdd C M E := by
    funext i j
    exact ring_add_add_sub_left C (fheMatMul C A S i j) (M i j) (E i j)
  have hBM : fheMatSub C (fheMatAdd C (fheMatAdd C (fheMatMul C A S) M) E) (fheMatAdd C M E) =
      fheMatMul C A S := by
    funext i j
    show ringSub C (C.add (C.add (fheMatMul C A S i j) (M i j)) (E i j)) (C.add (M i j) (E i j)) = _
    rw [C.add_assoc (fheMatMul C A S i j) (M i j) (E i j)]
    exact ring_add_sub_right C _ _
  rw [hM', hBM]
  refine ⟨rfl, rfl, ?_⟩
  rw [← fheMatMul_assoc, hinv, fheMatId_mul]

/-- Multi-limb RNS-MLWE ciphertext `(A_k, B_k)_{k < rnsLimbs}`: public masks `aMask`, bodies
`bBody`, the tracked noise level and an optional `vCKKS` integrity receipt. -/
structure RnsMlweLoraCiphertext (rnsLimbs rows rank cols : Nat) where
  aMask   : Fin rnsLimbs → Fin rows → Fin rank → Int
  bBody   : Fin rnsLimbs → Fin rows → Fin cols → Int
  noise   : TropicalNoise
  receipt : Option VCkksIntegrityReceipt

/-- Secret-key RNS limb phase `(B_k(i, j) - ∑_t A_k(i, t) * S(t, j)) % q_k`. -/
@[expose] def rnsMlwePhaseResidue {rnsLimbs rows rank cols : Nat}
    (qLimb : Fin rnsLimbs → Nat)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (sk : FheMat Int rank cols)
    (k : Fin rnsLimbs) (i : Fin rows) (j : Fin cols) : Int :=
  let aDotS := finSum intRingModel (fun t : Fin rank => ct.aMask k i t * sk t j)
  (ct.bBody k i j - aDotS) % (qLimb k : Int)

/-- Centered CRT lift of the `rnsLimbs` secret-key phase residues into `[-(qTotal - 1)/2, qTotal/2]`. -/
@[expose] def rnsMlweCenteredPhase {rnsLimbs rows rank cols : Nat}
    (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int) (qTotal : Nat)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (sk : FheMat Int rank cols) (i : Fin rows) (j : Fin cols) : Int :=
  let lifted := finSum intRingModel (fun k : Fin rnsLimbs =>
    crtWeights k * rnsMlwePhaseResidue qLimb ct sk k i j)
  centeredMod qTotal lifted

/-- Decryption with the secret key at scale `2 * half`: subtract `A_k * sk` on every limb, lift by
CRT to the centred range modulo `qTotal`, round. -/
@[expose] def decryptRnsMlweLoraKeyed {rnsLimbs rows rank cols : Nat}
    (half : Int) (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int) (qTotal : Nat)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (sk : FheMat Int rank cols) : FheMat Int rows cols :=
  fun i j => roundNearestScale half (rnsMlweCenteredPhase qLimb crtWeights qTotal ct sk i j)

private theorem rns_crt_congr {rnsLimbs : Nat}
    (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int) (qTotal : Nat)
    (res : Fin rnsLimbs → Int) (x : Int)
    (hRes : ∀ k, res k = x % (qLimb k : Int))
    (hCrt : (qTotal : Int) ∣
      finSum intRingModel (fun k => crtWeights k * (x % (qLimb k : Int))) - x) :
    (qTotal : Int) ∣ finSum intRingModel (fun k => crtWeights k * res k) - x := by
  have hEq : (fun k => crtWeights k * res k) =
      (fun k => crtWeights k * (x % (qLimb k : Int))) := by
    funext k; rw [hRes k]
  rw [hEq]; exact hCrt

/-- Correctness of keyed decryption: if every limb body is `A_k * sk + 2 * half * M + E` modulo
`q_k`, the CRT weights recombine modulo `qTotal`, `-half ≤ E < half` and `2 * half * M + E` does not
wrap, then decryption returns `M`. The output does not depend on `E`, which is what the passive
attack on unrounded decryption needs. -/
theorem decryptRnsMlweLoraKeyed_correct {rnsLimbs rows rank cols : Nat}
    (half : Int) (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int) (qTotal : Nat)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (sk : FheMat Int rank cols) (M E : FheMat Int rows cols)
    (hq : 2 ≤ qTotal) (hhalf : 1 ≤ half)
    (hBody : ∀ k i j, (qLimb k : Int) ∣
      ct.bBody k i j - (finSum intRingModel (fun t => ct.aMask k i t * sk t j) +
        (2 * half) * M i j + E i j))
    (hCrt : ∀ i j,
      let y := (2 * half) * M i j + E i j
      (qTotal : Int) ∣
        finSum intRingModel (fun k => crtWeights k * (y % (qLimb k : Int))) - y)
    (hNoise : ∀ i j, -half ≤ E i j ∧ E i j < half)
    (hNoWrap : ∀ i j,
      -(((qTotal - 1) / 2 : Nat) : Int) ≤ (2 * half) * M i j + E i j ∧
      (2 * half) * M i j + E i j ≤ ((qTotal / 2 : Nat) : Int)) :
    decryptRnsMlweLoraKeyed half qLimb crtWeights qTotal ct sk = M := by
  funext i j
  unfold decryptRnsMlweLoraKeyed rnsMlweCenteredPhase
  let y := (2 * half) * M i j + E i j
  have hLimb : ∀ k : Fin rnsLimbs, rnsMlwePhaseResidue qLimb ct sk k i j = y % (qLimb k : Int) := by
    intro k
    unfold rnsMlwePhaseResidue
    dsimp only
    rcases hBody k i j with ⟨u, hu⟩
    have hEq : ct.bBody k i j - finSum intRingModel (fun t => ct.aMask k i t * sk t j) =
        y + (qLimb k : Int) * u := by
      dsimp only [y]; omega
    rw [hEq, Int.add_mul_emod_self_left]
  have hDiv := rns_crt_congr qLimb crtWeights qTotal
    (fun k => rnsMlwePhaseResidue qLimb ct sk k i j) y hLimb (hCrt i j)
  have hCent := centeredMod_eq_of_no_wrap qTotal hq _ y hDiv (hNoWrap i j).1 (hNoWrap i j).2
  rw [hCent]
  exact (roundNearestScale_removes_bounded_noise half (M i j) (E i j) hhalf
    (hNoise i j).1 (hNoise i j).2).1

/-- Rounding does not stop an active adversary. Honest decryption returns `m` for both `e = 0` and
`e = 1`, but the same ciphertexts shifted by `half - 1` decrypt to `m` and `m + 1`: one bit of the
noise per query. -/
theorem roundNearestScale_shifted_query_reveals_noise_bit (half m : Int) (hhalf : 2 ≤ half) :
    let honest (e : Int) := (2 * half) * m + e
    let shifted (e : Int) := honest e + (half - 1)
    roundNearestScale half (honest 0) = m ∧
    roundNearestScale half (honest 1) = m ∧
    roundNearestScale half (shifted 0) = m ∧
    roundNearestScale half (shifted 1) = m + 1 := by
  dsimp only
  have h0 := (roundNearestScale_removes_bounded_noise half m 0 (by omega) (by omega) (by omega)).1
  have h1 := (roundNearestScale_removes_bounded_noise half m 1 (by omega) (by omega) (by omega)).1
  have hs0 : (2 * half) * m + 0 + (half - 1) = (2 * half) * m + (half - 1) := by omega
  have hs1 : (2 * half) * m + 1 + (half - 1) = (2 * half) * m + half := by omega
  have hSh0 := (roundNearestScale_removes_bounded_noise half m (half - 1) (by omega) (by omega) (by omega)).1
  have hSh1 := (roundNearestScale_removes_bounded_noise half m 0 (by omega) (by omega) (by omega)).2
  rw [hs0, hs1]
  exact ⟨h0, h1, hSh0, hSh1⟩

/-- The check run on public data before the key is used:
1. a receipt of at least 128 bits is present and its digest equals `commitCt ct.aMask ct.bBody`;
2. `fheNoiseSafe plainMod qTotal ct.noise`;
3. every coordinate `(i, j)` has an accepted `vCKKS` rescaling certificate over `qLimb`, and each
   limb of the body is that certificate's output residue.
`commitCt` is the caller's commitment function; nothing here assumes it is binding. -/
@[expose] def verifyRnsMlweBeforeDecrypt {rnsLimbs rows rank cols : Nat}
    (plainMod qTotal : Nat) (qLimb : Fin rnsLimbs → Nat)
    (commitCt : (Fin rnsLimbs → Fin rows → Fin rank → Int) →
                (Fin rnsLimbs → Fin rows → Fin cols → Int) → Hash256)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (rescaleRel : Fin rows → Fin cols → VCkksRescaleRelation rnsLimbs)
    (droppedInput : Fin rows → Fin cols → Int)
    (rescalePf : Fin rows → Fin cols → VCkksRescaleProof rnsLimbs) : Bool :=
  match ct.receipt with
  | none => false
  | some rcpt =>
    rcpt.isValid &&
    (rcpt.commitmentDigest.w0 == (commitCt ct.aMask ct.bBody).w0 &&
      rcpt.commitmentDigest.w1 == (commitCt ct.aMask ct.bBody).w1 &&
      rcpt.commitmentDigest.w2 == (commitCt ct.aMask ct.bBody).w2 &&
      rcpt.commitmentDigest.w3 == (commitCt ct.aMask ct.bBody).w3) &&
    fheNoiseSafe plainMod qTotal ct.noise &&
    decide (∀ i j,
      (∀ k, (rescaleRel i j).qMod k = qLimb k) ∧
      verifyVCkksRescale (rescaleRel i j) (droppedInput i j) (rescalePf i j) = true ∧
      ∀ k, ct.bBody k i j = (rescaleRel i j).cOut k % (qLimb k : Int))

/-- Decrypt only what `verifyRnsMlweBeforeDecrypt` accepts. -/
@[expose] def verifyThenDecryptRnsMlweLora {rnsLimbs rows rank cols : Nat}
    (half : Int) (plainMod qTotal : Nat)
    (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int)
    (commitCt : (Fin rnsLimbs → Fin rows → Fin rank → Int) →
                (Fin rnsLimbs → Fin rows → Fin cols → Int) → Hash256)
    (ct : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (rescaleRel : Fin rows → Fin cols → VCkksRescaleRelation rnsLimbs)
    (droppedInput : Fin rows → Fin cols → Int)
    (rescalePf : Fin rows → Fin cols → VCkksRescaleProof rnsLimbs)
    (sk : FheMat Int rank cols) : Option (FheMat Int rows cols) :=
  if verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct rescaleRel droppedInput rescalePf then
    some (decryptRnsMlweLoraKeyed half qLimb crtWeights qTotal ct sk)
  else
    none

/-- What the gate gives.
1. Whether it accepts does not depend on the key (by construction: the check reads public data).
2. If `ct` passes, any `ct'` whose body differs from `ct`'s on some limb is refused, whatever
   rescaling certificates come with it, as long as they declare the same pre-rescale input
   (`pDrop`, `qMod`, `cIn`, `bRound`) as `ct`'s. A fresh receipt for `ct'` does not help. A `ct'`
   with a different declared `cIn` is not covered.
3. If `ct'` keeps `ct`'s receipt, it is refused unless `commitCt` takes the same value on both. -/
theorem verifyThenDecryptRnsMlweLora_gate
    {rnsLimbs rows rank cols : Nat}
    (half : Int) (plainMod qTotal : Nat)
    (qLimb : Fin rnsLimbs → Nat) (crtWeights : Fin rnsLimbs → Int)
    (commitCt : (Fin rnsLimbs → Fin rows → Fin rank → Int) →
                (Fin rnsLimbs → Fin rows → Fin cols → Int) → Hash256)
    (ct ct' : RnsMlweLoraCiphertext rnsLimbs rows rank cols)
    (rescaleRel rescaleRel' : Fin rows → Fin cols → VCkksRescaleRelation rnsLimbs)
    (droppedInput : Fin rows → Fin cols → Int)
    (rescalePf rescalePf' : Fin rows → Fin cols → VCkksRescaleProof rnsLimbs) :
    -- (1) Secret-key independence of gate acceptance
    (∀ sk₁ sk₂ : FheMat Int rank cols,
      (verifyThenDecryptRnsMlweLora half plainMod qTotal qLimb crtWeights commitCt
        ct' rescaleRel' droppedInput rescalePf' sk₁).isSome =
      (verifyThenDecryptRnsMlweLora half plainMod qTotal qLimb crtWeights commitCt
        ct' rescaleRel' droppedInput rescalePf' sk₂).isSome) ∧
    -- (2) Any body mutation `ct'.bBody k₀ i₀ j₀ ≠ ct.bBody k₀ i₀ j₀` is rejected before `sk` runs
    (verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct rescaleRel droppedInput rescalePf = true →
      (∀ i j, (rescaleRel' i j).pDrop = (rescaleRel i j).pDrop ∧
              (rescaleRel' i j).qMod = (rescaleRel i j).qMod ∧
              (rescaleRel' i j).cIn = (rescaleRel i j).cIn ∧
              (rescaleRel' i j).bRound = (rescaleRel i j).bRound) →
      (∃ k₀ i₀ j₀, ct'.bBody k₀ i₀ j₀ ≠ ct.bBody k₀ i₀ j₀) →
      ∀ sk : FheMat Int rank cols,
        verifyThenDecryptRnsMlweLora half plainMod qTotal qLimb crtWeights commitCt
          ct' rescaleRel' droppedInput rescalePf' sk = none) ∧
    -- (3) Keeping the authenticated receipt digest rejects any body/mask change unless `commitCt` collides
    (ct'.receipt = ct.receipt →
      verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct rescaleRel droppedInput rescalePf = true →
      commitCt ct'.aMask ct'.bBody ≠ commitCt ct.aMask ct.bBody →
      ∀ sk : FheMat Int rank cols,
        verifyThenDecryptRnsMlweLora half plainMod qTotal qLimb crtWeights commitCt
          ct' rescaleRel' droppedInput rescalePf' sk = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sk₁ sk₂
    unfold verifyThenDecryptRnsMlweLora
    cases verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct' rescaleRel' droppedInput rescalePf' <;> rfl
  · intro hOk hSame ⟨k₀, i₀, j₀, hDiff⟩ sk
    unfold verifyThenDecryptRnsMlweLora
    suffices hRej : verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct' rescaleRel' droppedInput rescalePf' = false by
      rw [hRej]; simp
    apply Bool.eq_false_iff.mpr
    intro hOk'
    unfold verifyRnsMlweBeforeDecrypt at hOk hOk'
    cases hR1 : ct.receipt with
    | none => rw [hR1] at hOk; cases hOk
    | some rcpt1 =>
      rw [hR1] at hOk
      cases hR2 : ct'.receipt with
      | none => rw [hR2] at hOk'; cases hOk'
      | some rcpt2 =>
        rw [hR2] at hOk'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk hOk'
        obtain ⟨hq1, hv1, hb1⟩ := hOk.2 i₀ j₀
        obtain ⟨hq2, hv2, hb2⟩ := hOk'.2 i₀ j₀
        obtain ⟨hpS, hqS, hcS, hbS⟩ := hSame i₀ j₀
        have hUniq := verifyVCkksRescale_unique (rescaleRel i₀ j₀) (rescaleRel' i₀ j₀)
          (droppedInput i₀ j₀) (rescalePf i₀ j₀) (rescalePf' i₀ j₀) hv1 hv2 hpS hqS hcS hbS k₀
        have hModEq : (rescaleRel i₀ j₀).cOut k₀ % (qLimb k₀ : Int) =
            (rescaleRel' i₀ j₀).cOut k₀ % (qLimb k₀ : Int) := by
          have h1 := congrArg Prod.fst hUniq
          rwa [hq1 k₀, hq2 k₀] at h1
        apply hDiff
        rw [hb2 k₀, ← hModEq, ← hb1 k₀]
  · intro hRcptEq hOk hNeCommit sk
    unfold verifyThenDecryptRnsMlweLora
    suffices hRej : verifyRnsMlweBeforeDecrypt plainMod qTotal qLimb commitCt ct' rescaleRel' droppedInput rescalePf' = false by
      rw [hRej]; simp
    apply Bool.eq_false_iff.mpr
    intro hOk'
    unfold verifyRnsMlweBeforeDecrypt at hOk hOk'
    cases hR : ct.receipt with
    | none => rw [hR] at hOk; cases hOk
    | some rcpt =>
      rw [hR] at hOk
      rw [hRcptEq, hR] at hOk'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOk hOk'
      obtain ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ := hOk.1.1.2
      obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := hOk'.1.1.2
      apply hNeCommit
      rcases hA : commitCt ct.aMask ct.bBody with ⟨c0, c1, c2, c3⟩
      rcases hB : commitCt ct'.aMask ct'.bBody with ⟨d0, d1, d2, d3⟩
      rw [hA] at a0 a1 a2 a3
      rw [hB] at b0 b1 b2 b3
      dsimp only at a0 a1 a2 a3 b0 b1 b2 b3
      rw [← b0, ← b1, ← b2, ← b3, ← a0, ← a1, ← a2, ← a3]

/-- Two limbs (`11`, `13`, `qTotal = 143`, CRT weights `78`, `66`), rank 2, `half = 4`, `m = 2`,
dropped prime `5`; `commitCt` is a stand-in that copies three entries. It shows:
1. one unrounded decryption over `Z_143` gives the key (`a = 2`, `aInv = 72`, `s = 3`);
2. the gate accepts the honest ciphertext and decrypts it to `2` under `sk0` (noise `0`) and under
   `sk1` (noise `1`);
3. without the gate, the body shifted by `3` decrypts to `2` and `3` under the two keys, so it
   tells the noise apart, and the gate refuses that shifted body, also with the honest receipt. -/
theorem keyed_rns_mlwe_decrypt_witness :
    let qLimb : Fin 2 → Nat := fun k => if k.val = 0 then 11 else 13
    let crtW : Fin 2 → Int := fun k => if k.val = 0 then 78 else 66
    let sk0 : FheMat Int 2 1 := fun t _ => if t.val = 0 then 3 else -2
    let sk1 : FheMat Int 2 1 := fun t _ => if t.val = 0 then 3 else -1
    -- For `e = 0` (`sk = sk0`, `A = [[2, -1]]`): `A*sk0 = 8`, `8 + 8*2 + 0 = 24` (`24 % 11 = 2`, `24 % 13 = 11`).
    -- Rescale from `cIn = 5 * 24 - 1 = 119` (`119 % 11 = 9`, `119 % 13 = 2`, `119 % 5 = 4`, `rRound = -1`).
    -- Under `sk1` (`A*sk1 = 7`), `24 = 7 + 8*2 + 1`: the same ciphertext is `(sk0, m = 2, e = 0)`
    -- and `(sk1, m = 2, e = 1)`.
    let aMask : Fin 2 → Fin 1 → Fin 2 → Int := fun _ _ t => if t.val = 0 then 2 else -1
    let bHonest : Fin 2 → Fin 1 → Fin 1 → Int := fun k _ _ => if k.val = 0 then 2 else 11
    let bShift3 : Fin 2 → Fin 1 → Fin 1 → Int := fun k _ _ => if k.val = 0 then 5 else 1
    let commitCt := fun (a : Fin 2 → Fin 1 → Fin 2 → Int) (b : Fin 2 → Fin 1 → Fin 1 → Int) =>
      ({ w0 := Int.natAbs (a 0 0 0) |>.toUInt64
         w1 := Int.natAbs (b 0 0 0) |>.toUInt64
         w2 := Int.natAbs (b 1 0 0) |>.toUInt64
         w3 := 0x4d464845 } : Hash256)
    let rcptHonest : VCkksIntegrityReceipt := ⟨commitCt aMask bHonest, 128⟩
    let rcptShift3 : VCkksIntegrityReceipt := ⟨commitCt aMask bShift3, 128⟩
    let ctHonest : RnsMlweLoraCiphertext 2 1 2 1 := ⟨aMask, bHonest, ⟨1⟩, some rcptHonest⟩
    let ctShift3 : RnsMlweLoraCiphertext 2 1 2 1 := ⟨aMask, bShift3, ⟨1⟩, some rcptShift3⟩
    let R : Fin 1 → Fin 1 → VCkksRescaleRelation 2 := fun _ _ =>
      ⟨qLimb, by decide, 5, by decide,
       (fun k => if k.val = 0 then 9 else 2),
       (fun k => if k.val = 0 then 2 else 11),
       (fun _ => -1), 2⟩
    let Rbad : Fin 1 → Fin 1 → VCkksRescaleRelation 2 := fun _ _ =>
      { R 0 0 with cOut := fun k => if k.val = 0 then 5 else 1 }
    let pf : Fin 1 → Fin 1 → VCkksRescaleProof 2 := fun _ _ =>
      ⟨fun k => if k.val = 0 then 9 else 8⟩
    let drop : Fin 1 → Fin 1 → Int := fun _ _ => 4
    -- (1) Single-query Z_143 unrounded RLWE key recovery (`a = 2, aInv = 72, s = 3, m = 16, e = 1, b = 23`)
    (143 : Int) ∣ 72 * (23 - centeredMod 143 (23 - 2 * 3)) - 3 ∧
    -- (2) Honest `verifyThenDecryptRnsMlweLora` succeeds and returns `m = 2` for both `(sk0, e=0)` and `(sk1, e=1)`
    (verifyThenDecryptRnsMlweLora 4 8 143 qLimb crtW commitCt ctHonest R drop pf sk0).map (fun M => M 0 0) = some 2 ∧
    (verifyThenDecryptRnsMlweLora 4 8 143 qLimb crtW commitCt ctHonest R drop pf sk1).map (fun M => M 0 0) = some 2 ∧
    -- (3) Unverified `decryptRnsMlweLoraKeyed` on `+3`-shifted body leaks `e = 0` (`2`) vs `e = 1` (`3`)
    decryptRnsMlweLoraKeyed 4 qLimb crtW 143 ctShift3 sk0 0 0 = 2 ∧
    decryptRnsMlweLoraKeyed 4 qLimb crtW 143 ctShift3 sk1 0 0 = 3 ∧
    -- (4) `verifyThenDecryptRnsMlweLora` blocks the `+3` shift before the key is used (`none` under both keys)
    verifyThenDecryptRnsMlweLora 4 8 143 qLimb crtW commitCt ctShift3 Rbad drop pf sk0 = none ∧
    verifyThenDecryptRnsMlweLora 4 8 143 qLimb crtW commitCt ctShift3 Rbad drop pf sk1 = none ∧
    verifyThenDecryptRnsMlweLora 4 8 143 qLimb crtW commitCt { ctShift3 with receipt := some rcptHonest } R drop pf sk0 = none := by
  intro qLimb crtW sk0 sk1 aMask bHonest bShift3 commitCt rcptHonest rcptShift3 ctHonest ctShift3 R Rbad pf drop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end KeyedMatrixFhe

end Aurora.Proof.LatticeBackends

end
