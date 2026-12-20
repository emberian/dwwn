module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.LatticeBackends.ModuleSis
public import Aurora.Proof.LatticeBackends.SetupAndCommitments

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Proof.MBP

universe u

/-! ## 5. Gadget-Decomposition Guard, Zero-MPC-Keccak Encoding, & 60 Hz Ajtai Delta Accumulator -/

/-- 2-adic NTT prime modulus $p_{61,\mathrm{NTT}} = 2^{61} - 2^{54} + 1$ used in `WHIR`/`Ring71`
(2-adicity $2^{54}$, strictly distinct from Mersenne $M_{61} = 2^{61} - 1$). -/
@[expose] def p61NttMod : Nat := Nat.pow 2 61 - Nat.pow 2 54 + 1

/-- Mersenne prime modulus $M_{61} = 2^{61} - 1$ (non-NTT Mersenne reference). -/
@[expose] def m61Mod : Nat := Nat.pow 2 61 - 1

/-- Default 61-bit NTT modulus alias (`p61Mod := p61NttMod`). -/
abbrev p61Mod : Nat := p61NttMod

/-- Exact 2-adicity and separation of `p61NttMod` from Mersenne `m61Mod`. -/
theorem p61NttMod_two_adicity_54 :
    (p61NttMod - 1) % Nat.pow 2 54 = 0 ∧ p61NttMod < m61Mod := by
  decide

/-- Worst-case undecomposed multi-round folding norm growth `B_in * (2 * B_op)^R` across `R`
folding rounds without base-`b` gadget decomposition. -/
@[expose] def undecomposedFoldingNorm (bIn bOp R : Nat) : Nat :=
  bIn * Nat.pow (2 * bOp) R

/-- **`PikkuFold` Undecomposed Norm-Overflow Guard (`pikku_undecomposed_norm_overflow_at_r8`):**
At operator expansion `B_op = 24` and 16-bit initial witness norm `B_in = 2^16`:
- Through `R = 4` rounds, `2 * B_in * 48^4 < p_61` stays within the extraction slack;
- By `R = 8` rounds, `2 * B_in * 48^8 > p_61` overflows `p_61` (and even starting from `B_in = 1`,
  `48^11 > p_61`), mandating base-`b` gadget decomposition past `R = 4` rounds. -/
theorem pikku_undecomposed_norm_overflow_at_r8 :
    2 * undecomposedFoldingNorm (Nat.pow 2 16) 24 4 < p61Mod ∧
    p61Mod < 2 * undecomposedFoldingNorm (Nat.pow 2 16) 24 8 ∧
    p61Mod < undecomposedFoldingNorm 1 24 11 := by
  decide

/-- Base-`b` unsigned `ℓ`-limb gadget decomposition (`[x mod b, (x / b) mod b, ...]`). -/
@[expose] def gadgetDecomposeNat (b : Nat) : (ℓ : Nat) → Nat → (Fin ℓ → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | ℓ + 1, x => consFin (x % b) (gadgetDecomposeNat b ℓ (x / b))

/-- Reconstruct a natural number from its `ℓ` base-`b` gadget limbs `∑_{i < ℓ} limbs i * b^i`. -/
@[expose] def gadgetReconstructNat (b : Nat) : {ℓ : Nat} → (Fin ℓ → Nat) → Nat
  | 0, _ => 0
  | _ + 1, limbs => headFin limbs + b * gadgetReconstructNat b (tailFin limbs)

theorem gadgetDecomposeNat_reconstruct (b : Nat) (hb : 0 < b) :
    (ℓ : Nat) → (x : Nat) → x < Nat.pow b ℓ →
      gadgetReconstructNat b (gadgetDecomposeNat b ℓ x) = x
  | 0, x, hx => by
    have h1 : Nat.pow b 0 = 1 := rfl
    rw [h1] at hx
    unfold gadgetReconstructNat
    omega
  | ℓ + 1, x, hx => by
    unfold gadgetDecomposeNat gadgetReconstructNat
    change x % b + b * gadgetReconstructNat b (gadgetDecomposeNat b ℓ (x / b)) = x
    have hDivLt : x / b < Nat.pow b ℓ := by
      rw [Nat.div_lt_iff_lt_mul hb]
      have hPow : Nat.pow b (ℓ + 1) = Nat.pow b ℓ * b := Nat.pow_succ b ℓ
      omega
    rw [gadgetDecomposeNat_reconstruct b hb ℓ (x / b) hDivLt]
    have hMod := Nat.div_add_mod x b
    omega

theorem gadgetDecomposeNat_limb_lt (b : Nat) (hb : 0 < b) :
    (ℓ : Nat) → (x : Nat) → (i : Fin ℓ) → gadgetDecomposeNat b ℓ x i < b
  | 0, _, i => Fin.elim0 i
  | _ + 1, x, ⟨0, _⟩ => Nat.mod_lt x hb
  | ℓ + 1, x, ⟨k + 1, hk⟩ =>
    gadgetDecomposeNat_limb_lt b hb ℓ (x / b) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- **Base-`b` Gadget Decomposition Linear Norm Reset (`gadgetDecompose_resets_norm_linear`):**
When each folding round decomposes witnesses into balanced base-`b` limbs bounded by `b / 2`
(`vecInfNorm ≤ b / 2`), folding `K` decomposed limbs with operator expansion `B_op` keeps the
per-round norm bounded linearly by `b / 2 + (K - 1) * (B_op * (b / 2))`—independent of the total
round count `R`, eliminating exponential `(2 * B_op)^R` blowup. -/
theorem gadgetDecompose_resets_norm_linear {n d b K B_op : Nat}
    (w0 : Fin n → NegacyclicElem d)
    (cs : Fin (K - 1) → NegacyclicElem d)
    (ws : Fin (K - 1) → (Fin n → NegacyclicElem d))
    (hw0 : vecInfNorm w0 ≤ b / 2)
    (hws : ∀ j : Fin (K - 1), vecInfNorm (ws j) ≤ b / 2)
    (hop : ∀ (j : Fin (K - 1)) (i : Fin n),
      infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) :
    vecInfNorm (foldWitnessVec w0 (K - 1) cs ws) ≤ (b / 2) + (K - 1) * (B_op * (b / 2)) :=
  normGraded_k_fold_bound w0 cs ws hw0 hws hop

/-- Pointwise vector addition over any `CommRingModel R`. -/
@[expose] def vecAddR {R : Type u} (C : CommRingModel R) {n : Nat}
    (u v : Fin n → R) : Fin n → R :=
  fun i => C.add (u i) (v i)

/-- Linear error-correcting code encoder `G · v` (e.g. LCH Reed–Solomon over `GF(2^64)`). -/
@[expose] def encodeLinear {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  matVecMul C G v

theorem encodeLinear_add {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (u v : Fin n → R) :
    encodeLinear C G (vecAddR C u v) = vecAddR C (encodeLinear C G u) (encodeLinear C G v) := by
  funext row
  unfold encodeLinear matVecMul vecAddR
  have hPt : (fun j : Fin n => C.mul (G row j) (C.add (u j) (v j))) =
      (fun j : Fin n => C.add (C.mul (G row j) (u j)) (C.mul (G row j) (v j))) := by
    funext j
    exact C.left_distrib (G row j) (u j) (v j)
  rw [hPt, finSum_add C]

/-- **Zero-MPC-Keccak Collaborative Linear Encoding (`zeroMpcKeccak_f2_linear_share_encode`):**
Over any `CommRingModel R` (in particular char-2 `GF(2^64)` / `GF(2^192)`), encoding the combined
masked shares `(w₁ + r₁) + (w₂ + r₂)` equals adding each MPC seat's locally encoded masked share
`encodeLinear G (w₁ + r₁) + encodeLinear G (w₂ + r₂)` (`0` MPC gates for RS/Merkle encoding!). -/
theorem zeroMpcKeccak_f2_linear_share_encode {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (w₁ r₁ w₂ r₂ : Fin n → R) :
    encodeLinear C G (vecAddR C (vecAddR C w₁ r₁) (vecAddR C w₂ r₂)) =
      vecAddR C (encodeLinear C G (vecAddR C w₁ r₁)) (encodeLinear C G (vecAddR C w₂ r₂)) :=
  encodeLinear_add C G (vecAddR C w₁ r₁) (vecAddR C w₂ r₂)

/-- Characteristic-2 predicate `IsCharTwo C := ∀ x, x + x = 0`. -/
@[expose] def IsCharTwo {R : Type u} (C : CommRingModel R) : Prop :=
  ∀ x : R, C.add x x = C.zero

/-- Closed non-schematic witness inhabiting `IsCharTwo` on `GF(2)`. -/
theorem isCharTwo_gf2_witness : IsCharTwo gf2RingModel := by
  intro x
  cases x <;> rfl

/-- Over any characteristic-2 ring, a shared PRSS/VOLE mask `r` cancels identically after local
share encoding (`encode(w₁ ⊕ r) ⊕ encode(w₂ ⊕ r) = encode(w₁ ⊕ w₂)`). -/
theorem zeroMpcKeccak_f2_shared_mask_cancels {R : Type u} (C : CommRingModel R) {n m : Nat}
    (hChar2 : IsCharTwo C) (G : Fin m → Fin n → R) (w₁ w₂ r : Fin n → R) :
    vecAddR C (encodeLinear C G (vecAddR C w₁ r)) (encodeLinear C G (vecAddR C w₂ r)) =
      encodeLinear C G (vecAddR C w₁ w₂) := by
  rw [← encodeLinear_add C G (vecAddR C w₁ r) (vecAddR C w₂ r)]
  refine congrArg (encodeLinear C G) ?_
  funext j
  unfold vecAddR
  rw [C.add_four_interchange (w₁ j) (w₂ j) (r j) (r j), hChar2 (r j), C.add_zero]

/-- Frame-delta Ajtai accumulator: sum of `F` reactive frames of `payPerSupportAjtai` updates
over `Int`, returning the running commitment state. -/
@[expose] def ajtaiDeltaAccum {m : Nat} (cols : Nat → Fin m → Int) :
    List (List Nat) → Fin m → Int
  | [] => fun _ => 0
  | frame :: rest => fun i =>
      payPerSupportAjtai intRingModel cols frame i + ajtaiDeltaAccum cols rest i

private theorem payPerSupportAjtai_int_norm_le {m B_col : Nat}
    (cols : Nat → Fin m → Int)
    (hCol : ∀ idx : Nat, ∀ i : Fin m, (cols idx i).natAbs ≤ B_col) :
    (support : List Nat) → (i : Fin m) →
      (payPerSupportAjtai intRingModel cols support i).natAbs ≤ support.length * B_col
  | [], _ => by simp only [payPerSupportAjtai, intRingModel, List.length_nil, Nat.zero_mul, Int.natAbs_zero, Nat.le_refl]
  | idx :: rest, i => by
    change (cols idx i + payPerSupportAjtai intRingModel cols rest i).natAbs ≤
      (rest.length + 1) * B_col
    have h1 := Int.natAbs_add_le (cols idx i) (payPerSupportAjtai intRingModel cols rest i)
    have h2 := hCol idx i
    have h3 := payPerSupportAjtai_int_norm_le cols hCol rest i
    have h4 : (rest.length + 1) * B_col = rest.length * B_col + B_col := Nat.succ_mul rest.length B_col
    omega

/-- **Multi-Frame `payPerSupportAjtai` Delta Accumulator Norm Bound (`ajtai_delta_accum_norm_bound`):**
Across `frames` reactive frames each touching at most `W` scattered `Umem` words with per-update
column norm `≤ B_word`, every accumulated commitment coordinate satisfies
`|acc(i)| ≤ frames.length * W * B_word`. -/
theorem ajtai_delta_accum_norm_bound {m W B_word : Nat}
    (cols : Nat → Fin m → Int)
    (hCol : ∀ idx : Nat, ∀ i : Fin m, (cols idx i).natAbs ≤ B_word) :
    (frames : List (List Nat)) →
    (hFrameLen : ∀ f ∈ frames, f.length ≤ W) →
    (i : Fin m) →
      (ajtaiDeltaAccum cols frames i).natAbs ≤ frames.length * (W * B_word)
  | [], _, _ => by simp only [ajtaiDeltaAccum, List.length_nil, Nat.zero_mul, Int.natAbs_zero, Nat.le_refl]
  | frame :: rest, hLen, i => by
    change (payPerSupportAjtai intRingModel cols frame i + ajtaiDeltaAccum cols rest i).natAbs ≤
      (rest.length + 1) * (W * B_word)
    have hF := payPerSupportAjtai_int_norm_le cols hCol frame i
    have hFLen : frame.length ≤ W := hLen frame (.head _)
    have hFBound : frame.length * B_word ≤ W * B_word := Nat.mul_le_mul_right B_word hFLen
    have hRest := ajtai_delta_accum_norm_bound cols hCol rest (fun f hf => hLen f (.tail _ hf)) i
    have hAdd := Int.natAbs_add_le (payPerSupportAjtai intRingModel cols frame i) (ajtaiDeltaAccum cols rest i)
    have hSucc : (rest.length + 1) * (W * B_word) = rest.length * (W * B_word) + W * B_word :=
      Nat.succ_mul rest.length (W * B_word)
    omega

/-- **60 Hz 10-Minute (`36,000` Frames × `64` Words) Ajtai Delta Safety (`ajtai_60hz_delta_accum_safe_36000_frames`):**
At `60 Hz` for `10` full minutes (`36,000` frames) updating `64` scattered 32-bit `Umem` word limbs
per frame (`B_word = 2^32`), the accumulated `payPerSupportAjtai` delta norm stays strictly below
`p61NttMod / 2` with zero wraparound (more than `100×` slack before epoch `BinPcs` flush). -/
theorem ajtai_60hz_delta_accum_safe_36000_frames :
    36000 * (64 * Nat.pow 2 32) < p61NttMod / 2 := by
  decide

/-! ## 6. Folded 88-Ring Leftover-Hash `Whiteout` Dual-Anchor Privacy -/

/-- Configuration for folded 88-ring leftover-hash `Whiteout` dual-anchor privacy. -/
structure WhiteoutDualAnchorConfig where
  saltRings      : Nat := 88
  ringBits       : Nat := 61
  targetStatBits : Nat := 128
  commitBits     : Nat := 256
  deriving DecidableEq, Repr, Inhabited

/-- Total min-entropy bits supplied by `saltRings` independent `ringBits`-bit salt rings. -/
@[expose] def WhiteoutDualAnchorConfig.totalSaltBits (cfg : WhiteoutDualAnchorConfig) : Nat :=
  cfg.saltRings * cfg.ringBits

/-- Folded inner-product salt blinding `∑_{j < m} h_j * salts_j` over any `CommRingModel R`. -/
@[expose] def foldSaltRings {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (salts : Fin m → R) : R :=
  finSum C (fun j : Fin m => C.mul (h j) (salts j))

/-- Linearity of `foldSaltRings` with respect to additive salt shifts. -/
theorem foldSaltRings_add {R : Type u} (C : CommRingModel R) {m : Nat}
    (h s₁ s₂ : Fin m → R) :
    foldSaltRings C h (fun j => C.add (s₁ j) (s₂ j)) =
      C.add (foldSaltRings C h s₁) (foldSaltRings C h s₂) := by
  unfold foldSaltRings
  have hPt : (fun j : Fin m => C.mul (h j) (C.add (s₁ j) (s₂ j))) =
      (fun j : Fin m => C.add (C.mul (h j) (s₁ j)) (C.mul (h j) (s₂ j))) := by
    funext j; exact C.left_distrib (h j) (s₁ j) (s₂ j)
  rw [hPt, finSum_add C]

/-- Homogeneity of `foldSaltRings` under scalar multiplication. -/
theorem foldSaltRings_scale {R : Type u} (C : CommRingModel R) {m : Nat}
    (c : R) (h s : Fin m → R) :
    foldSaltRings C h (fun j => C.mul c (s j)) = C.mul c (foldSaltRings C h s) := by
  unfold foldSaltRings
  rw [mul_finSum C c]
  refine congrArg (finSum C) ?_
  funext j
  rw [← C.mul_assoc (h j) c (s j), C.mul_comm (h j) c, C.mul_assoc c (h j) (s j)]

/-- Dual-anchor blinded response `w + foldSaltRings C h salts`. -/
@[expose] def dualAnchorBlind {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (w : R) (salts : Fin m → R) : R :=
  C.add w (foldSaltRings C h salts)

/-- Single-anchor Toeplitz/inner-product salt shift at an invertible coordinate `k : Fin m`
mapping `salts ↦ salts + (h_k^{-1} (w₁ - w₂)) · e_k`. -/
@[expose] def dualAnchorShift {R : Type u} (C : CommRingModel R) {m : Nat}
    (k : Fin m) (hInv w₁ w₂ : R) (salts : Fin m → R) : Fin m → R :=
  fun j => if j = k then C.add (salts j) (C.mul hInv (ringSub C w₁ w₂)) else salts j

private theorem ringSub_add_rev {R : Type u} (C : CommRingModel R) (a b : R) :
    C.add (ringSub C a b) (ringSub C b a) = C.zero := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.add_assoc a (C.neg b), ← C.add_assoc (C.neg b) b (C.neg a),
      C.add_left_neg b, C.zero_add, C.add_right_neg a]

/-- **Folded `Whiteout` Dual-Anchor Shift Bijection (`whiteout_dualAnchor_shift_bijection`):**
Whenever any ring coordinate `h k` is invertible (`h k * hInv = 1`), the coordinate salt shift
`dualAnchorShift C k hInv w₁ w₂` is an exact two-sided bijection on salt vectors that cancels the
witness difference `w₁ - w₂` identically:
`dualAnchorBlind C h w₂ (shift salts) = dualAnchorBlind C h w₁ salts`. -/
theorem whiteout_dualAnchor_shift_bijection {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (k : Fin m) (hInv : R) (hUnit : C.mul (h k) hInv = C.one)
    (w₁ w₂ : R) :
    let fwd := dualAnchorShift C k hInv w₁ w₂
    let bwd := dualAnchorShift C k hInv w₂ w₁
    (∀ salts : Fin m → R, dualAnchorBlind C h w₂ (fwd salts) = dualAnchorBlind C h w₁ salts) ∧
    (∀ salts : Fin m → R, bwd (fwd salts) = salts ∧ fwd (bwd salts) = salts) := by
  intro fwd bwd
  have hShiftFold : ∀ (a b : R) (salts : Fin m → R),
      foldSaltRings C h (dualAnchorShift C k hInv a b salts) =
        C.add (foldSaltRings C h salts) (ringSub C a b) := by
    intro a b salts
    have hDecomp : dualAnchorShift C k hInv a b salts =
        fun j => C.add (salts j) (if j = k then C.mul hInv (ringSub C a b) else C.zero) := by
      funext j
      unfold dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, C.add_zero]
    rw [hDecomp, foldSaltRings_add C h]
    congr 1
    unfold foldSaltRings
    have hDelta : (fun j : Fin m =>
        C.mul (h j) (if j = k then C.mul hInv (ringSub C a b) else C.zero)) =
        (fun j : Fin m => if j = k then ringSub C a b else C.zero) := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte, ← C.mul_assoc, hUnit, C.one_mul]
      · simp only [hj, ↓reduceIte, C.mul_zero]
    rw [hDelta, finSum_delta C k (fun _ => ringSub C a b)]
  refine ⟨?_, ?_⟩
  · intro salts
    unfold dualAnchorBlind fwd
    rw [hShiftFold w₁ w₂ salts, ← C.add_assoc, C.add_comm w₂ (foldSaltRings C h salts),
        C.add_assoc (foldSaltRings C h salts) w₂ (ringSub C w₁ w₂)]
    have hCancel : C.add w₂ (ringSub C w₁ w₂) = w₁ := by
      unfold ringSub Aurora.Prelude.CommRingModel.ringSub
      rw [C.add_comm w₂ _, C.add_assoc, C.add_left_neg, C.add_zero]
    rw [hCancel, C.add_comm]
  · intro salts
    constructor
    · funext j
      unfold bwd fwd dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, C.add_assoc, ← C.left_distrib, ringSub_add_rev, C.mul_zero, C.add_zero]
      · simp only [hj, ↓reduceIte]
    · funext j
      unfold bwd fwd dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, C.add_assoc, ← C.left_distrib, ringSub_add_rev, C.mul_zero, C.add_zero]
      · simp only [hj, ↓reduceIte]

/-- **88-Ring Leftover-Hash Entropy Surplus (`whiteout_88ring_leftover_entropy_surplus`):**
With `88` independent `61`-bit salt rings (`5,368` bits of min-entropy), the leftover-hash
entropy budget strictly clears `2 * 128 + 256 = 512` bits (`88 * 61 ≥ 2 * 128 + 256`) with
`4,856` bits of surplus headroom for `Whiteout` dual-anchor statistical hiding. -/
theorem whiteout_88ring_leftover_entropy_surplus :
    let cfg : WhiteoutDualAnchorConfig :=
      { saltRings := 88, ringBits := 61, targetStatBits := 128, commitBits := 256 }
    2 * cfg.targetStatBits + cfg.commitBits ≤ cfg.totalSaltBits ∧
    cfg.totalSaltBits = 5368 ∧
    88 * 61 ≥ 2 * 128 + 256 := by
  decide

/-- Closed concrete dual-anchor shift-bijection witness over `zmod4RingModel` (`m = 2`, invertible
anchor `h 0 = 3`, inverse `3`, cancelling witness difference `2 - 1`). -/
theorem whiteout_dualAnchor_zmod4_witness :
    let h : Fin 2 → Fin 4 := fun i => if i.val = 0 then ⟨3, by decide⟩ else 2
    let salts : Fin 2 → Fin 4 := fun i => if i.val = 0 then 1 else ⟨3, by decide⟩
    let shifted := dualAnchorShift zmod4RingModel ⟨0, by decide⟩ ⟨3, by decide⟩
      2 1 salts
    dualAnchorBlind zmod4RingModel h 1 shifted =
      dualAnchorBlind zmod4RingModel h 2 salts :=
  (whiteout_dualAnchor_shift_bijection zmod4RingModel
    (fun i => if i.val = 0 then ⟨3, by decide⟩ else 2)
    ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) 2 1).1 _

end Aurora.Proof.LatticeBackends

end
