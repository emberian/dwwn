module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP
public import Aurora.Proof.JaggedLayout
public import Aurora.Proof.JaggedRound
public import Aurora.Exec.FieldsSoA.GF64AndGF192
public import Aurora.Exec.FieldsSoA.GF256Tower
import all Aurora.Exec.Clmul64
public import Aurora.Exec.CircuitField

/-!
# `Aurora.Proof.MosaicHolography` — Zero-Adapter Mosaic Subcube Lifting & Commitment-Free $\Pi_{\text{GBF2}}$ Holography Accumulation

Mechanizes two complementary polynomial commitment & holographic verification reductions over
arbitrary `CommRingModel R`, instantiated constructively on `GF192Word` ($\mathbb{F}_{2^{192}}$) and
`GF256Word` ($\mathbb{F}_{2^{256}}$):

1. **Zero-Adapter `MosaicSubcubeLayout` Evaluation Lifting & Multi-Segment Batching
   (Setty et al., Magnetar 2026, §5.2 Eq. (4))**:
   - Places $N$ heterogeneous polynomials $p_i : \{0,1\}^{v_i} \to R$ onto pairwise suffix-disjoint
     Boolean subcubes $\{x \parallel s_i : x \in \{0,1\}^{v_i}\}$ of a single $\ell$-variable table
     $G : \{0,1\}^\ell \to R$ (`packMosaicTable`), zero outside all subcubes;
   - **`mosaic_subcube_lift_exact`**: proves that when `checkDisjointMosaic L = true`, fixing the
     suffix coordinates of $\widetilde{G}$ to $s_i$ restricts $\widetilde{G}$ to $p_i$'s subcube
     exactly:
     $$\widetilde{G}(r_i \parallel s_i.\text{map } \text{ofBool}) \;=\; \widetilde{p}_i(r_i)$$
     with **zero adapter sumcheck rounds** (eliminating JaggedPCS's per-component interval adapter);
   - **`mosaic_batch_rbrGhost`**: batches $N$ lifted claims $\widetilde{G}(r_i \parallel s_i) = v_i$
     with verifier scalars $\alpha_i$ into one $\ell$-round degree-2 sumcheck
     $\sum_{x \in \{0,1\}^\ell} G(x) \cdot (\sum_i \alpha_i \mathrm{eq}(r_i \parallel s_i, x)) = \sum_i \alpha_i v_i$
     with per-round `badCard ≤ 2` and straightline `pullWit`, using $O(1)$ `Array` segment/point
     indexing and tail-recursive `evalPointEqFast` without `tailFin` closures.

2. **Commitment-Free $\Pi_{\text{GBF2}}$ Holographic Structure Accumulation (ePrint 2026/538)**:
   - For any circuit structure / wiring matrix $M_{\text{vk}} : \{0,1\}^\nu \times \{0,1\}^\nu \to R$
     identified by its commitment `vk : Hash256`, `HoloStructureClaim` $(vk, \alpha, \beta, \gamma)$
     asserts $\widetilde{M}_{\text{vk}}(\alpha, \beta) = \gamma$;
   - `foldHoloStructureClaims` folds $K$ structure claims $\{(vk, \alpha^{(j)}, \beta^{(j)}, \gamma^{(j)})\}_{j < K}$
     sharing `vk` via the $2\nu$-round degree-2 commitment-free sumcheck
     $$\sum_{X, Y \in \{0,1\}^\nu} M_{\text{vk}}(X, Y) \Big(\sum_{j < K} \rho_j\,\mathrm{eq}(\alpha^{(j)}, X)\,\mathrm{eq}(\beta^{(j)}, Y)\Big) \;=\; \sum_{j < K} \rho_j \gamma^{(j)}$$
     into **one** folded claim $(vk, \alpha', \beta', \gamma')$ with **0 intermediate commitments**
     and **0 degree-81 line evaluations**;
   - **`holoFold_rbrGhost`**: proves round-by-round soundness (`badCard _ := 2`) with straightline
     `pullWit` over any cancellative `CommRingModel R`, including both `gf192RingModel` and
     `gf256RingModel` (`gf256_cancel`).
-/

public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Proof.MosaicHolography

open Aurora.Prelude
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1 mul_cubeSum1)
open Aurora.Proof.PresSquares
open Aurora.Proof.JaggedRound
open Aurora.Exec.FieldsSoA

universe u

/-- Transparent word-by-word `Hash256` equality for computable holographic `vk` matching. -/
@[expose] def hash256EqB (a b : Hash256) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2) && (a.w3 == b.w3)

theorem hash256EqB_eq_true_iff (a b : Hash256) : hash256EqB a b = true ↔ a = b := by
  cases a; cases b
  simp only [hash256EqB, Bool.and_eq_true, beq_iff_eq, Hash256.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

/-! ## 1. Constructive Cancellation (`Cancel gf256RingModel`) for Artin–Schreier `GF256Word` -/

section GF256Cancel

private def gf128AsSq (x : GF128AS) : GF128AS := gf128AsMulExec x x

private def gf256Sq (x : GF256Word) : GF256Word := gf256MulExec x x

private theorem gf128AsSq_add (a b : GF128AS) :
    gf128AsSq (gf128AsAddExec a b) = gf128AsAddExec (gf128AsSq a) (gf128AsSq b) := by
  unfold gf128AsSq
  rw [gf128As_right_distrib, gf128As_left_distrib, gf128As_left_distrib,
      gf128As_mul_comm b a, gf128As_add_assoc,
      ← gf128As_add_assoc (gf128AsMulExec a b), gf128As_char2_add_self, gf128As_zero_add]

private theorem gf128AsSq_mul (a b : GF128AS) :
    gf128AsSq (gf128AsMulExec a b) = gf128AsMulExec (gf128AsSq a) (gf128AsSq b) := by
  unfold gf128AsSq
  exact gf128AsRingModel.mul_four_interchange a b a b

/-- Explicit Artin–Schreier Frobenius action on `GF128AS` ($U^2 = U + \beta$):
$(a_0 + a_1 U)^2 = (a_0^2 + \beta a_1^2) + a_1^2 U$. -/
private theorem gf128AsSq_coords (a : GF128AS) :
    gf128AsSq a = ⟨gf64SqExec a.w0 ^^^ mulX63Exec (gf64SqExec a.w1), gf64SqExec a.w1⟩ := by
  apply gf128As_ext
  · rw [gf128AsSq, (gf128AsMulExec_coords a a).1]
    have hAdd : ∀ x y : UInt64,
        (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
      intro x y; simp [GF2_64.add]
    rw [hAdd, mulX63Exec_eq_syntax, gf64SqExec_eq_mul_self, gf64SqExec_eq_mul_self,
        gf64MulExec_eq_syntax, gf64MulExec_eq_syntax]
  · rw [gf128AsSq, (gf128AsMulExec_coords a a).2]
    change GF2_64.add
      (GF2_64.add (GF2_64.mul ⟨a.w0.toBitVec⟩ ⟨a.w1.toBitVec⟩)
                  (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨a.w0.toBitVec⟩))
      (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨a.w1.toBitVec⟩) = ⟨(gf64SqExec a.w1).toBitVec⟩
    rw [GF2_64.mul_comm ⟨a.w1.toBitVec⟩ ⟨a.w0.toBitVec⟩,
        GF2_64.char2_add_self, GF2_64.zero_add, gf64SqExec_eq_mul_self, gf64MulExec_eq_syntax]

private theorem gf64SqN_add (m n : Nat) (x : UInt64) :
    gf64SqN (m + n) x = gf64SqN m (gf64SqN n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, gf64SqN, ih, gf64SqN]

private theorem frobenius_iter_add {R : Type} (add : R → R → R) (sq : R → R)
    (hAdd : ∀ x y, sq (add x y) = add (sq x) (sq y)) :
    (k : Nat) → (x y : R) →
    Aurora.Exec.Circuit384.Frobenius.iterate sq k (add x y) =
      add (Aurora.Exec.Circuit384.Frobenius.iterate sq k x)
          (Aurora.Exec.Circuit384.Frobenius.iterate sq k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [Aurora.Exec.Circuit384.Frobenius.iterate, hAdd, frobenius_iter_add add sq hAdd k,
        Aurora.Exec.Circuit384.Frobenius.iterate, Aurora.Exec.Circuit384.Frobenius.iterate]

private theorem frobenius_iter_mul {R : Type} (mul : R → R → R) (sq : R → R)
    (hMul : ∀ x y, sq (mul x y) = mul (sq x) (sq y)) :
    (k : Nat) → (x y : R) →
    Aurora.Exec.Circuit384.Frobenius.iterate sq k (mul x y) =
      mul (Aurora.Exec.Circuit384.Frobenius.iterate sq k x)
          (Aurora.Exec.Circuit384.Frobenius.iterate sq k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [Aurora.Exec.Circuit384.Frobenius.iterate, hMul, frobenius_iter_mul mul sq hMul k,
        Aurora.Exec.Circuit384.Frobenius.iterate, Aurora.Exec.Circuit384.Frobenius.iterate]

private theorem frobenius_iter_comp {R : Type} (sq : R → R) :
    (m n : Nat) → (x : R) →
    Aurora.Exec.Circuit384.Frobenius.iterate sq (m + n) x =
      Aurora.Exec.Circuit384.Frobenius.iterate sq m
        (Aurora.Exec.Circuit384.Frobenius.iterate sq n x)
  | _, 0, _ => rfl
  | m, n + 1, x => by
    rw [Nat.add_succ, Aurora.Exec.Circuit384.Frobenius.iterate,
        frobenius_iter_comp sq m n (sq x), Aurora.Exec.Circuit384.Frobenius.iterate]

private theorem gf128As_iter_subfield :
    (k : Nat) → (x : UInt64) →
    Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq k (⟨x, 0⟩ : GF128AS) = ⟨gf64SqN k x, 0⟩
  | 0, _ => rfl
  | k + 1, x => by
    have h0 : gf64SqExec 0 = 0 := by decide +kernel
    have hM0 : mulX63Exec 0 = 0 := by decide +kernel
    rw [Aurora.Exec.Circuit384.Frobenius.iterate, gf128AsSq_coords]
    dsimp only
    rw [h0, hM0, UInt64.xor_zero, gf128As_iter_subfield k (gf64SqExec x)]
    have hSq1 : gf64SqN k (gf64SqExec x) = gf64SqN (k + 1) x := by
      change gf64SqN k (gf64SqN 1 x) = gf64SqN (k + 1) x
      exact (gf64SqN_add k 1 x).symm
    rw [hSq1]

private theorem gf128As_iter64_U :
    Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq 64 (⟨0, 1⟩ : GF128AS) = ⟨1, 1⟩ := by
  have hStep : ∀ (k : Nat) (c : UInt64),
      Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq k ⟨c, 1⟩ =
      ⟨Aurora.Exec.Circuit384.Frobenius.iterate (fun w => gf64SqExec w ^^^ asBeta64) k c, 1⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro c
      have hSq1 : gf64SqExec 1 = 1 := by decide +kernel
      have hM1 : mulX63Exec 1 = asBeta64 := by decide +kernel
      rw [Aurora.Exec.Circuit384.Frobenius.iterate, gf128AsSq_coords]
      dsimp only
      rw [hSq1, hM1, ih (gf64SqExec c ^^^ asBeta64), Aurora.Exec.Circuit384.Frobenius.iterate]
  have h64 : Aurora.Exec.Circuit384.Frobenius.iterate
      (fun w => gf64SqExec w ^^^ asBeta64) 64 0 = 1 := by decide +kernel
  rw [hStep 64 0, h64]

private theorem gf128As_decomp (a : GF128AS) :
    a = gf128AsAddExec ⟨a.w0, 0⟩ (gf128AsMulExec ⟨a.w1, 0⟩ ⟨0, 1⟩) := by
  have hMul : gf128AsMulExec ⟨a.w1, 0⟩ ⟨0, 1⟩ = ⟨0, a.w1⟩ := by
    apply gf128As_ext
    · rw [(gf128AsMulExec_coords ⟨a.w1, 0⟩ ⟨0, 1⟩).1]
      dsimp only
      have hZ : (⟨UInt64.toBitVec 0⟩ : GF2_64) = GF2_64.zero := rfl
      rw [hZ, GF2_64.mul_zero, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
    · rw [(gf128AsMulExec_coords ⟨a.w1, 0⟩ ⟨0, 1⟩).2]
      dsimp only
      have hZ : (⟨UInt64.toBitVec 0⟩ : GF2_64) = GF2_64.zero := rfl
      have hO : (⟨UInt64.toBitVec 1⟩ : GF2_64) = GF2_64.one := rfl
      rw [hZ, hO, GF2_64.mul_one, GF2_64.zero_mul, GF2_64.zero_mul,
          GF2_64.add_zero, GF2_64.add_zero]
  rw [hMul]
  rcases a with ⟨w0, w1⟩
  dsimp only [gf128AsAddExec]
  rw [UInt64.xor_zero, UInt64.zero_xor]

private theorem gf128As_mul_one_one (w : UInt64) :
    gf128AsMulExec ⟨w, 0⟩ ⟨1, 1⟩ = ⟨w, w⟩ := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords ⟨w, 0⟩ ⟨1, 1⟩).1]
    dsimp only
    have hZ : (⟨UInt64.toBitVec 0⟩ : GF2_64) = GF2_64.zero := rfl
    have hO : (⟨UInt64.toBitVec 1⟩ : GF2_64) = GF2_64.one := rfl
    rw [hZ, hO, GF2_64.mul_one, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
  · rw [(gf128AsMulExec_coords ⟨w, 0⟩ ⟨1, 1⟩).2]
    dsimp only
    have hZ : (⟨UInt64.toBitVec 0⟩ : GF2_64) = GF2_64.zero := rfl
    have hO : (⟨UInt64.toBitVec 1⟩ : GF2_64) = GF2_64.one := rfl
    rw [hZ, hO, GF2_64.mul_one, GF2_64.zero_mul, GF2_64.add_zero, GF2_64.add_zero]

/-- $64$ Frobenius steps on `GF128AS` shift the low limb by the high limb:
$(a_0 + a_1 U)^{2^{64}} = (a_0 + a_1) + a_1 U$. -/
private theorem gf128As_iter64 (a : GF128AS) :
    Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq 64 a = ⟨a.w0 ^^^ a.w1, a.w1⟩ := by
  conv => lhs; rw [gf128As_decomp a]
  rw [frobenius_iter_add gf128AsAddExec gf128AsSq gf128AsSq_add 64,
      frobenius_iter_mul gf128AsMulExec gf128AsSq gf128AsSq_mul 64,
      gf128As_iter_subfield 64 a.w0, gf128As_iter_subfield 64 a.w1,
      gf64SqN_64 a.w0, gf64SqN_64 a.w1, gf128As_iter64_U, gf128As_mul_one_one]
  dsimp only [gf128AsAddExec]
  rw [UInt64.zero_xor]

private theorem gf128As_period (a : GF128AS) :
    Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq 128 a = a := by
  rw [show (128 : Nat) = 64 + 64 from rfl, frobenius_iter_comp gf128AsSq 64 64 a,
      gf128As_iter64 a, gf128As_iter64]
  rcases a with ⟨w0, w1⟩
  dsimp only
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

private theorem u64_zero_of_xor_eq_left {x y : UInt64} (h : x ^^^ y = x) : y = 0 := by
  have e : x ^^^ (x ^^^ y) = x ^^^ x := congrArg (x ^^^ ·) h
  have hL : x ^^^ (x ^^^ y) = y := by
    rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  have hR : x ^^^ x = 0 := UInt64.xor_self
  exact hL.symm.trans (e.trans hR)

private theorem gf128As_fixed (a : GF128AS) (h : gf128AsSq a = a) :
    a = gf128AsZero ∨ a = gf128AsOne := by
  have hIter : ∀ k, Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq k a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Aurora.Exec.Circuit384.Frobenius.iterate, h, ih]
  have h64 := (gf128As_iter64 a).symm.trans (hIter 64)
  have hw1 : a.w1 = 0 := u64_zero_of_xor_eq_left (congrArg GF128AS.w0 h64)
  have hCoords := (gf128AsSq_coords a).symm.trans h
  have hSq0 : gf64SqExec a.w0 = a.w0 := by
    have e := congrArg GF128AS.w0 hCoords
    dsimp only at e
    have h0 : gf64SqExec 0 = 0 := by decide +kernel
    have hM0 : mulX63Exec 0 = 0 := by decide +kernel
    rw [hw1, h0, hM0, UInt64.xor_zero] at e
    exact e
  rcases gf64SqExec_fixed a.w0 hSq0 with h0 | h1
  · left; rcases a with ⟨w0, w1⟩; dsimp only at hw1 h0; subst hw1 h0; rfl
  · right; rcases a with ⟨w0, w1⟩; dsimp only at hw1 h1; subst hw1 h1; rfl

/-- Constructive `Cancel` witness for `gf128AsRingModel` ($\mathbb{F}_{2^{128}}$). -/
theorem gf128As_cancel : Cancel gf128AsRingModel :=
  Aurora.Exec.Circuit384.Frobenius.cancel gf128AsRingModel gf128AsSq (fun _ => rfl) 127
    gf128As_period gf128As_fixed

private theorem gf256Sq_add (a b : GF256Word) :
    gf256Sq (gf256AddExec a b) = gf256AddExec (gf256Sq a) (gf256Sq b) := by
  unfold gf256Sq
  let C := gf256RingModel
  have hSelf : ∀ z : GF256Word, C.add z z = C.zero := gf256_char2_add_self
  change C.mul (C.add a b) (C.add a b) = C.add (C.mul a a) (C.mul b b)
  rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_comm b a, C.add_assoc,
      ← C.add_assoc (C.mul a b), hSelf (C.mul a b), C.zero_add]

private theorem gf256Sq_mul (a b : GF256Word) :
    gf256Sq (gf256MulExec a b) = gf256MulExec (gf256Sq a) (gf256Sq b) := by
  unfold gf256Sq
  exact gf256RingModel.mul_four_interchange a b a b

private theorem gf256Sq_halves (a : GF256Word) :
    gf256Lo (gf256Sq a) =
      gf128AsAddExec (gf128AsSq (gf256Lo a))
        (gf128AsMulExec gf128AsBetaU (gf128AsSq (gf256Hi a))) ∧
    gf256Hi (gf256Sq a) = gf128AsSq (gf256Hi a) := by
  unfold gf256Sq
  obtain ⟨hLo, hHi⟩ := gf256MulExec_halves a a
  refine ⟨hLo, ?_⟩
  rw [hHi, gf128As_mul_comm (gf256Hi a) (gf256Lo a), gf128As_char2_add_self, gf128As_zero_add]
  rfl

private theorem gf256_iter_subfield :
    (k : Nat) → (x : GF128AS) →
    Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq k (⟨x.w0, x.w1, 0, 0⟩ : GF256Word) =
      ⟨(Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq k x).w0,
       (Aurora.Exec.Circuit384.Frobenius.iterate gf128AsSq k x).w1, 0, 0⟩
  | 0, _ => rfl
  | k + 1, x => by
    have hStep : gf256Sq ⟨x.w0, x.w1, 0, 0⟩ = ⟨(gf128AsSq x).w0, (gf128AsSq x).w1, 0, 0⟩ := by
      apply gf256_ext
      · rw [(gf256Sq_halves ⟨x.w0, x.w1, 0, 0⟩).1]
        change gf128AsAddExec (gf128AsSq x)
          (gf128AsMulExec gf128AsBetaU (gf128AsSq gf128AsZero)) = gf128AsSq x
        have hZ : gf128AsSq gf128AsZero = gf128AsZero := gf128As_zero_mul gf128AsZero
        rw [hZ, gf128As_mul_zero, gf128As_add_zero]
      · rw [(gf256Sq_halves ⟨x.w0, x.w1, 0, 0⟩).2]
        exact gf128As_zero_mul gf128AsZero
    rw [Aurora.Exec.Circuit384.Frobenius.iterate, hStep, gf256_iter_subfield k (gf128AsSq x),
        Aurora.Exec.Circuit384.Frobenius.iterate]

private theorem gf256_iter128_V :
    Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq 128 (⟨0, 0, 1, 0⟩ : GF256Word) =
      ⟨1, 0, 1, 0⟩ := by
  have hStep : ∀ (k : Nat) (c : GF128AS),
      Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq k ⟨c.w0, c.w1, 1, 0⟩ =
      ⟨(Aurora.Exec.Circuit384.Frobenius.iterate
          (fun z => gf128AsAddExec (gf128AsSq z) gf128AsBetaU) k c).w0,
       (Aurora.Exec.Circuit384.Frobenius.iterate
          (fun z => gf128AsAddExec (gf128AsSq z) gf128AsBetaU) k c).w1,
       1, 0⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro c
      have hOne : gf256Sq ⟨c.w0, c.w1, 1, 0⟩ =
          ⟨(gf128AsAddExec (gf128AsSq c) gf128AsBetaU).w0,
           (gf128AsAddExec (gf128AsSq c) gf128AsBetaU).w1, 1, 0⟩ := by
        apply gf256_ext
        · rw [(gf256Sq_halves ⟨c.w0, c.w1, 1, 0⟩).1]
          change gf128AsAddExec (gf128AsSq c)
            (gf128AsMulExec gf128AsBetaU (gf128AsSq gf128AsOne)) =
            gf128AsAddExec (gf128AsSq c) gf128AsBetaU
          have hSq1 : gf128AsSq gf128AsOne = gf128AsOne := gf128As_one_mul gf128AsOne
          rw [hSq1, gf128As_mul_one]
        · rw [(gf256Sq_halves ⟨c.w0, c.w1, 1, 0⟩).2]
          exact gf128As_one_mul gf128AsOne
      rw [Aurora.Exec.Circuit384.Frobenius.iterate, hOne, ih,
          Aurora.Exec.Circuit384.Frobenius.iterate]
  let fAff := fun z => gf128AsAddExec (gf128AsSq z) gf128AsBetaU
  have hAffW : ∀ (k : Nat) (a0 a1 : UInt64),
      Aurora.Exec.Circuit384.Frobenius.iterate fAff k ⟨a0, a1⟩ =
      ⟨(Aurora.Exec.Circuit384.Frobenius.iterate
          (fun p : UInt64 × UInt64 =>
            (gf64SqExec p.1 ^^^ mulX63Exec (gf64SqExec p.2), gf64SqExec p.2 ^^^ asBeta64))
          k (a0, a1)).1,
       (Aurora.Exec.Circuit384.Frobenius.iterate
          (fun p : UInt64 × UInt64 =>
            (gf64SqExec p.1 ^^^ mulX63Exec (gf64SqExec p.2), gf64SqExec p.2 ^^^ asBeta64))
          k (a0, a1)).2⟩ := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro a0 a1
      have h1 : fAff ⟨a0, a1⟩ =
          ⟨gf64SqExec a0 ^^^ mulX63Exec (gf64SqExec a1), gf64SqExec a1 ^^^ asBeta64⟩ := by
        dsimp only [fAff]
        rw [gf128AsSq_coords]
        dsimp only [gf128AsAddExec, gf128AsBetaU]
        rw [UInt64.xor_zero]
      rw [Aurora.Exec.Circuit384.Frobenius.iterate, h1, ih,
          Aurora.Exec.Circuit384.Frobenius.iterate]
  set_option maxRecDepth 32768 in
  have h128Fst :
      (Aurora.Exec.Circuit384.Frobenius.iterate
        (fun p : UInt64 × UInt64 =>
          (gf64SqExec p.1 ^^^ mulX63Exec (gf64SqExec p.2), gf64SqExec p.2 ^^^ asBeta64))
        128 (0, 0)).1 = 1 := by decide +kernel
  set_option maxRecDepth 32768 in
  have h128Snd :
      (Aurora.Exec.Circuit384.Frobenius.iterate
        (fun p : UInt64 × UInt64 =>
          (gf64SqExec p.1 ^^^ mulX63Exec (gf64SqExec p.2), gf64SqExec p.2 ^^^ asBeta64))
        128 (0, 0)).2 = 0 := by decide +kernel
  have h128 : Aurora.Exec.Circuit384.Frobenius.iterate fAff 128 gf128AsZero = ⟨1, 0⟩ := by
    change Aurora.Exec.Circuit384.Frobenius.iterate fAff 128 ⟨0, 0⟩ = ⟨1, 0⟩
    rw [hAffW 128 0 0, h128Fst, h128Snd]
  have hGoal := hStep 128 gf128AsZero
  rw [h128] at hGoal
  exact hGoal

private theorem gf256_decomp (a : GF256Word) :
    a = gf256AddExec ⟨a.w0, a.w1, 0, 0⟩
          (gf256MulExec ⟨a.w2, a.w3, 0, 0⟩ ⟨0, 0, 1, 0⟩) := by
  have hMul : gf256MulExec ⟨a.w2, a.w3, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, a.w2, a.w3⟩ := by
    apply gf256_ext
    · rw [(gf256MulExec_halves ⟨a.w2, a.w3, 0, 0⟩ ⟨0, 0, 1, 0⟩).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Hi a) gf128AsZero)
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero gf128AsOne)) = gf128AsZero
      rw [gf128As_mul_zero, gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves ⟨a.w2, a.w3, 0, 0⟩ ⟨0, 0, 1, 0⟩).2]
      change gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf256Hi a) gf128AsOne)
          (gf128AsMulExec gf128AsZero gf128AsZero))
        (gf128AsMulExec gf128AsZero gf128AsOne) = gf256Hi a
      rw [gf128As_mul_one, gf128As_zero_mul, gf128As_zero_mul, gf128As_add_zero, gf128As_add_zero]
  rw [hMul]
  rcases a with ⟨w0, w1, w2, w3⟩
  dsimp only [gf256AddExec]
  rw [UInt64.xor_zero, UInt64.xor_zero, UInt64.zero_xor, UInt64.zero_xor]

private theorem gf256_mul_one_one (h : GF128AS) :
    gf256MulExec ⟨h.w0, h.w1, 0, 0⟩ ⟨1, 0, 1, 0⟩ = ⟨h.w0, h.w1, h.w0, h.w1⟩ := by
  apply gf256_ext
  · rw [(gf256MulExec_halves ⟨h.w0, h.w1, 0, 0⟩ ⟨1, 0, 1, 0⟩).1]
    change gf128AsAddExec (gf128AsMulExec h gf128AsOne)
      (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero gf128AsOne)) = h
    rw [gf128As_mul_one, gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
  · rw [(gf256MulExec_halves ⟨h.w0, h.w1, 0, 0⟩ ⟨1, 0, 1, 0⟩).2]
    change gf128AsAddExec
      (gf128AsAddExec (gf128AsMulExec h gf128AsOne) (gf128AsMulExec gf128AsZero gf128AsOne))
      (gf128AsMulExec gf128AsZero gf128AsOne) = h
    rw [gf128As_mul_one, gf128As_zero_mul, gf128As_add_zero, gf128As_add_zero]

/-- $128$ Frobenius steps on `GF256Word` shift the low `GF128AS` half by the high half:
$(A_0 + A_1 V)^{2^{128}} = (A_0 + A_1) + A_1 V$. -/
private theorem gf256_iter128 (a : GF256Word) :
    Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq 128 a =
      ⟨a.w0 ^^^ a.w2, a.w1 ^^^ a.w3, a.w2, a.w3⟩ := by
  conv => lhs; rw [gf256_decomp a]
  rw [frobenius_iter_add gf256AddExec gf256Sq gf256Sq_add 128,
      frobenius_iter_mul gf256MulExec gf256Sq gf256Sq_mul 128,
      gf256_iter_subfield 128 ⟨a.w0, a.w1⟩, gf256_iter_subfield 128 ⟨a.w2, a.w3⟩,
      gf128As_period ⟨a.w0, a.w1⟩, gf128As_period ⟨a.w2, a.w3⟩,
      gf256_iter128_V, gf256_mul_one_one ⟨a.w2, a.w3⟩]
  dsimp only [gf256AddExec]
  rw [UInt64.zero_xor, UInt64.zero_xor]

private theorem gf256_period (a : GF256Word) :
    Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq 256 a = a := by
  rw [show (256 : Nat) = 128 + 128 from rfl, frobenius_iter_comp gf256Sq 128 128 a,
      gf256_iter128 a, gf256_iter128]
  rcases a with ⟨w0, w1, w2, w3⟩
  dsimp only
  rw [UInt64.xor_assoc w0, UInt64.xor_self, UInt64.xor_zero,
      UInt64.xor_assoc w1, UInt64.xor_self, UInt64.xor_zero]

private theorem gf256_fixed (a : GF256Word) (h : gf256Sq a = a) :
    a = gf256Zero ∨ a = gf256One := by
  have hIter : ∀ k, Aurora.Exec.Circuit384.Frobenius.iterate gf256Sq k a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Aurora.Exec.Circuit384.Frobenius.iterate, h, ih]
  have h128 := (gf256_iter128 a).symm.trans (hIter 128)
  have hw2 : a.w2 = 0 := u64_zero_of_xor_eq_left (congrArg GF256Word.w0 h128)
  have hw3 : a.w3 = 0 := u64_zero_of_xor_eq_left (congrArg GF256Word.w1 h128)
  have hHiZero : gf256Hi a = gf128AsZero := by
    unfold gf256Hi gf128AsZero; rw [hw2, hw3]
  have hLoSq : gf128AsSq (gf256Lo a) = gf256Lo a := by
    have hLo := (gf256Sq_halves a).1.symm.trans (congrArg gf256Lo h)
    rw [hHiZero] at hLo
    have hZ : gf128AsSq gf128AsZero = gf128AsZero := gf128As_zero_mul gf128AsZero
    rw [hZ, gf128As_mul_zero, gf128As_add_zero] at hLo
    exact hLo
  rcases gf128As_fixed (gf256Lo a) hLoSq with h0 | h1
  · left; exact gf256_ext h0 hHiZero
  · right; exact gf256_ext h1 hHiZero

/-- Constructive `Cancel` witness for `gf256RingModel` ($\mathbb{F}_{2^{256}}$). -/
theorem gf256_cancel : Cancel gf256RingModel :=
  Aurora.Exec.Circuit384.Frobenius.cancel gf256RingModel gf256Sq (fun _ => rfl) 255
    gf256_period gf256_fixed

end GF256Cancel

/-! ## 2. `MosaicSubcubeLayout` & Zero-Adapter Evaluation Lifting (Magnetar §5.2 Eq. (4)) -/

/-- One polynomial segment placed on a Boolean subcube `{x ∥ suffix : x ∈ {0,1}^numVars}` of `{0,1}^ℓ`,
storing `suffix : Array Bool` for $O(1)$ coordinate lookup. -/
structure MosaicSegmentSpec where
  numVars : Nat
  suffix  : Array Bool
  deriving DecidableEq, Repr

/-- Mosaic subcube layout placing `segments.size` heterogeneous tables inside `{0,1}^ambientVars`,
storing `segments : Array MosaicSegmentSpec` for $O(1)$ segment lookup. -/
structure MosaicSubcubeLayout where
  ambientVars : Nat
  segments    : Array MosaicSegmentSpec
  deriving DecidableEq, Repr

/-- Two Boolean suffixes `s₁, s₂` define disjoint subcubes `{x ∥ s₁}` and `{y ∥ s₂}` of `{0,1}^ℓ`
(when `v₁ + |s₁| = v₂ + |s₂| = ℓ`) iff their reversed suffixes (read from the highest coordinate
`ℓ - 1` downward) diverge at some position before either suffix ends. -/
@[expose] def revSuffixesDiverge : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | b₁ :: r₁, b₂ :: r₂ => (b₁ != b₂) || revSuffixesDiverge r₁ r₂

@[expose] def suffixesDisjoint (s₁ s₂ : Array Bool) : Bool :=
  revSuffixesDiverge s₁.toList.reverse s₂.toList.reverse

private theorem suffixesDisjoint_symm (s₁ s₂ : Array Bool) :
    suffixesDisjoint s₁ s₂ = suffixesDisjoint s₂ s₁ := by
  unfold suffixesDisjoint
  generalize s₁.toList.reverse = a
  generalize s₂.toList.reverse = b
  induction a generalizing b with
  | nil =>
    cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      dsimp only [revSuffixesDiverge]
      have hBne : (x != y) = (y != x) := by cases x <;> cases y <;> rfl
      rw [hBne, ih ys]

@[expose] def pairwiseSuffixDisjoint : List MosaicSegmentSpec → Bool
  | [] => true
  | seg :: rest =>
    rest.all (fun other => suffixesDisjoint seg.suffix other.suffix) &&
    pairwiseSuffixDisjoint rest

/-- Executable layout well-formedness & pairwise subcube disjointness check:
1. Every segment satisfies `seg.numVars + seg.suffix.size = L.ambientVars`;
2. Every pair of distinct segments has suffix-disjoint Boolean subcubes (`suffixesDisjoint`). -/
@[expose] def checkDisjointMosaic (L : MosaicSubcubeLayout) : Bool :=
  L.segments.toList.all (fun seg => decide (seg.numVars + seg.suffix.size = L.ambientVars)) &&
  pairwiseSuffixDisjoint L.segments.toList

/-- Tail-recursive $O(|s|)$ suffix match loop using $O(1)$ `Array.getD` without list allocation. -/
@[expose] def matchesSuffixLoop (ℓ : Nat) (seg : MosaicSegmentSpec) (x : Fin ℓ → Bool) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    (if hk : seg.numVars + k < ℓ then
       x ⟨seg.numVars + k, hk⟩ == seg.suffix.getD k false
     else
       false) &&
    matchesSuffixLoop ℓ seg x rem (k + 1)

/-- Check whether `x : Fin ℓ → Bool` lies on `seg`'s Boolean subcube `{y ∥ seg.suffix}`. -/
@[expose] def matchesSuffix {ℓ : Nat} (seg : MosaicSegmentSpec) (x : Fin ℓ → Bool) : Bool :=
  matchesSuffixLoop ℓ seg x seg.suffix.size 0

private theorem matchesSuffixLoop_at (ℓ : Nat) (seg : MosaicSegmentSpec) (x : Fin ℓ → Bool) :
    (rem start idx : Nat) →
    matchesSuffixLoop ℓ seg x rem start = true →
    start ≤ idx → idx < start + rem →
    (if hk : seg.numVars + idx < ℓ then
       x ⟨seg.numVars + idx, hk⟩ == seg.suffix.getD idx false
     else
       false) = true
  | 0, _, _, _, _, hLt => absurd hLt (Nat.not_lt_of_ge (by omega))
  | rem + 1, start, idx, hOk, _, hLt => by
    dsimp only [matchesSuffixLoop] at hOk
    obtain ⟨hHere, hRest⟩ := Bool.and_eq_true_iff.mp hOk
    by_cases hEq : idx = start
    · subst hEq; exact hHere
    · exact matchesSuffixLoop_at ℓ seg x rem (start + 1) idx hRest (by omega) (by omega)

private theorem matchesSuffixLoop_of_all (ℓ : Nat) (seg : MosaicSegmentSpec) (x : Fin ℓ → Bool)
    (hAll : ∀ idx, idx < seg.suffix.size →
      (if hk : seg.numVars + idx < ℓ then
         x ⟨seg.numVars + idx, hk⟩ == seg.suffix.getD idx false
       else
         false) = true) :
    (rem start : Nat) → start + rem ≤ seg.suffix.size →
    matchesSuffixLoop ℓ seg x rem start = true
  | 0, _, _ => rfl
  | rem + 1, start, hBnd => by
    dsimp only [matchesSuffixLoop]
    rw [hAll start (by omega), Bool.true_and]
    exact matchesSuffixLoop_of_all ℓ seg x hAll rem (start + 1) (by omega)

/-- Project the low `seg.numVars` coordinates of `x : Fin ℓ → Bool`. -/
@[expose] def projectSubcubePrefix {ℓ : Nat} (v : Nat) (x : Fin ℓ → Bool) : Fin v → Bool :=
  fun i =>
    if h : i.val < ℓ then x ⟨i.val, h⟩ else false

/-- Embed a `v`-variable point `x : Fin v → α` followed by `s : Array α` into `Fin ℓ → α`
via $O(1)$ `Array.getD` indexing. -/
@[expose] def liftPointWithSuffix {α : Type u} (defaultVal : α) (ℓ : Nat)
    (v : Nat) (x : Fin v → α) (s : Array α) : Fin ℓ → α :=
  fun j =>
    if hj : j.val < v then
      x ⟨j.val, hj⟩
    else
      s.getD (j.val - v) defaultVal

/-- Convert an `Array R` of size `v` into `Fin v → R` via $O(1)$ `Array.getD`. -/
@[expose] def vecOfArray {R : Type u} (C : CommRingModel R) (v : Nat) (r : Array R) : Fin v → R :=
  fun i => r.getD i.val C.zero

/-- Lift a segment evaluation point `ri : Array R` (`ri.size = seg.numVars`) to `Fin ℓ → R` by
appending the public Boolean suffix `seg.suffix.map C.ofBool` (`r_i ∥ s_i.map C.ofBool` in
Magnetar §5.2 Eq. (4)) with $O(1)$ array lookup! -/
@[expose] def liftMosaicEvalPoint {R : Type u} (C : CommRingModel R) (ℓ : Nat)
    (seg : MosaicSegmentSpec) (ri : Array R) : Fin ℓ → R :=
  fun j =>
    if j.val < ri.size then
      ri.getD j.val C.zero
    else
      C.ofBool (seg.suffix.getD (j.val - ri.size) false)

private theorem getD_append_left {α : Type u} (d : α) :
    (xs ys : List α) → (i : Nat) → i < xs.length →
    (xs ++ ys).getD i d = xs.getD i d
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => getD_append_left d xs ys i (Nat.lt_of_succ_lt_succ h)

private theorem getD_append_right {α : Type u} (d : α) :
    (xs ys : List α) → (i : Nat) → xs.length ≤ i →
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d
  | [], ys, i, _ => by rw [List.nil_append, List.length_nil, Nat.sub_zero]
  | _ :: _, _, 0, h => absurd h (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ :: xs, ys, i + 1, h => by
    change (xs ++ ys).getD i d = ys.getD (i + 1 - (xs.length + 1)) d
    rw [Nat.succ_sub_succ]
    exact getD_append_right d xs ys i (Nat.le_of_succ_le_succ h)

private theorem array_getD_eq_toList_getD {α : Type u} (arr : Array α) (i : Nat) (d : α) :
    arr.getD i d = arr.toList.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

private theorem revSuffixesDiverge_spec :
    (a b : List Bool) →
    revSuffixesDiverge a b = true →
    ∃ d : Nat, d < a.length ∧ d < b.length ∧ a.getD d false ≠ b.getD d false
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    dsimp only [revSuffixesDiverge] at h
    cases hNe : (x != y) with
    | true =>
      refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
      change x ≠ y
      cases x <;> cases y <;> simp at hNe ⊢
    | false =>
      rw [hNe, Bool.false_or] at h
      obtain ⟨d, ha, hb, hDiff⟩ := revSuffixesDiverge_spec xs ys h
      exact ⟨d + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, hDiff⟩

private theorem getD_reverse :
    (bs : List Bool) → (d : Nat) → (hd : d < bs.length) →
    bs.reverse.getD d false = bs.getD (bs.length - 1 - d) false
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, d, hd => by
    have hRev : (b :: bs).reverse = bs.reverse ++ [b] := List.reverse_cons
    rw [hRev]
    have hLenRev : bs.reverse.length = bs.length := List.length_reverse
    by_cases hLt : d < bs.length
    · rw [getD_append_left false bs.reverse [b] d (hLenRev.symm ▸ hLt),
          getD_reverse bs d hLt]
      have hPos : bs.length + 1 - 1 - d = (bs.length - 1 - d) + 1 := by omega
      change _ = (b :: bs).getD (bs.length + 1 - 1 - d) false
      rw [hPos]
      rfl
    · have hdEq : d = bs.length := by
        simp only [List.length_cons] at hd
        omega
      subst hdEq
      rw [getD_append_right false bs.reverse [b] bs.length (Nat.le_of_eq hLenRev),
          hLenRev, Nat.sub_self]
      have hZero : (b :: bs).length - 1 - bs.length = 0 := by
        simp only [List.length_cons]; omega
      rw [hZero]
      rfl

/-- Two suffix-disjoint segments in `{0,1}^ℓ` cannot both match the same Boolean vertex `x`. -/
theorem matchesSuffix_disjoint {ℓ : Nat} (s₁ s₂ : MosaicSegmentSpec)
    (hFit₁ : s₁.numVars + s₁.suffix.size = ℓ)
    (hFit₂ : s₂.numVars + s₂.suffix.size = ℓ)
    (hDisj : suffixesDisjoint s₁.suffix s₂.suffix = true)
    (x : Fin ℓ → Bool)
    (hM₁ : matchesSuffix s₁ x = true) :
    matchesSuffix s₂ x = false := by
  cases hM₂ : matchesSuffix s₂ x with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨d, hd₁, hd₂, hNe⟩ := revSuffixesDiverge_spec _ _ hDisj
    rw [List.length_reverse, Array.length_toList] at hd₁ hd₂
    rw [getD_reverse s₁.suffix.toList d (by rw [Array.length_toList]; exact hd₁),
        getD_reverse s₂.suffix.toList d (by rw [Array.length_toList]; exact hd₂),
        Array.length_toList, Array.length_toList,
        ← array_getD_eq_toList_getD, ← array_getD_eq_toList_getD] at hNe
    let k₁ := s₁.suffix.size - 1 - d
    let k₂ := s₂.suffix.size - 1 - d
    have hk₁ : k₁ < s₁.suffix.size := by omega
    have hk₂ : k₂ < s₂.suffix.size := by omega
    have hCoordEq : s₁.numVars + k₁ = s₂.numVars + k₂ := by omega
    have hAt₁ := matchesSuffixLoop_at ℓ s₁ x s₁.suffix.size 0 k₁ hM₁ (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact hk₁)
    have hAt₂ := matchesSuffixLoop_at ℓ s₂ x s₂.suffix.size 0 k₂ hM₂ (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact hk₂)
    have hLt₁ : s₁.numVars + k₁ < ℓ := by omega
    have hLt₂ : s₂.numVars + k₂ < ℓ := by omega
    rw [dite_eq_left hLt₁, beq_iff_eq] at hAt₁
    rw [dite_eq_left hLt₂, beq_iff_eq] at hAt₂
    have hFinEq : (⟨s₁.numVars + k₁, hLt₁⟩ : Fin ℓ) = ⟨s₂.numVars + k₂, hLt₂⟩ :=
      Fin.ext hCoordEq
    apply hNe
    rw [← hAt₁, ← hAt₂, hFinEq]

/-- Heterogeneous family of segment tables `(i : Nat) → (v : Nat) → (Fin v → Bool) → R` packed onto
`G : (Fin L.ambientVars → Bool) → R` (`0` outside all subcubes). -/
@[expose] def packMosaicSegmentsAux {R : Type u} (C : CommRingModel R) (ℓ : Nat)
    (tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → R) :
    Nat → List MosaicSegmentSpec → (Fin ℓ → Bool) → R
  | _, [], _ => C.zero
  | idx, seg :: rest, x =>
    if matchesSuffix seg x then
      tables idx seg.numVars (projectSubcubePrefix seg.numVars x)
    else
      packMosaicSegmentsAux C ℓ tables (idx + 1) rest x

@[expose] def packMosaicTable {R : Type u} (C : CommRingModel R)
    (L : MosaicSubcubeLayout)
    (tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → R) :
    (Fin L.ambientVars → Bool) → R :=
  packMosaicSegmentsAux C L.ambientVars tables 0 L.segments.toList

private theorem matchesSuffix_lift (ℓ : Nat) (seg : MosaicSegmentSpec)
    (hFit : seg.numVars + seg.suffix.size = ℓ)
    (y : Fin seg.numVars → Bool) :
    matchesSuffix seg (liftPointWithSuffix false ℓ seg.numVars y seg.suffix) = true := by
  unfold matchesSuffix
  refine matchesSuffixLoop_of_all ℓ seg _ (fun k hk => ?_) seg.suffix.size 0
    (by rw [Nat.zero_add]; exact Nat.le_refl _)
  have hLt : seg.numVars + k < ℓ := by omega
  rw [dite_eq_left hLt]
  unfold liftPointWithSuffix
  dsimp only
  have hNot : ¬ (seg.numVars + k < seg.numVars) := by omega
  rw [dite_eq_right hNot, Nat.add_sub_cancel_left]
  exact beq_self_eq_true _

private theorem project_lift_self (ℓ : Nat) (seg : MosaicSegmentSpec)
    (hFit : seg.numVars + seg.suffix.size = ℓ)
    (y : Fin seg.numVars → Bool) :
    projectSubcubePrefix seg.numVars
      (liftPointWithSuffix false ℓ seg.numVars y seg.suffix) = y := by
  funext i
  unfold projectSubcubePrefix liftPointWithSuffix
  have hiℓ : i.val < ℓ := by omega
  rw [dite_eq_left hiℓ]
  dsimp only
  rw [dite_eq_left i.isLt]

private theorem packMosaicSegmentsAux_on_subcube {R : Type u} (C : CommRingModel R) (ℓ : Nat)
    (tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → R) :
    (baseIdx : Nat) → (segs : List MosaicSegmentSpec) →
    (hAllFit : ∀ s ∈ segs, s.numVars + s.suffix.size = ℓ) →
    (hDisj : pairwiseSuffixDisjoint segs = true) →
    (k : Nat) → (hk : k < segs.length) →
    (y : Fin (segs[k]'hk).numVars → Bool) →
    packMosaicSegmentsAux C ℓ tables baseIdx segs
      (liftPointWithSuffix false ℓ (segs[k]'hk).numVars y (segs[k]'hk).suffix) =
      tables (baseIdx + k) (segs[k]'hk).numVars y
  | _, [], _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | baseIdx, seg :: rest, hAllFit, _, 0, _, y => by
    dsimp only [packMosaicSegmentsAux, List.getElem_cons_zero]
    have hFit0 : seg.numVars + seg.suffix.size = ℓ := hAllFit seg (.head _)
    rw [matchesSuffix_lift ℓ seg hFit0 y, ite_eq_left rfl, project_lift_self ℓ seg hFit0 y, Nat.add_zero]
  | baseIdx, seg :: rest, hAllFit, hDisj, k + 1, hk, y => by
    dsimp only [packMosaicSegmentsAux, List.getElem_cons_succ]
    simp only [pairwiseSuffixDisjoint, Bool.and_eq_true] at hDisj
    let target := rest[k]'(Nat.lt_of_succ_lt_succ hk)
    have hTargetMem : target ∈ rest := List.getElem_mem _
    have hPairDisj : suffixesDisjoint target.suffix seg.suffix = true := by
      rw [suffixesDisjoint_symm]
      exact List.all_eq_true.mp hDisj.1 target hTargetMem
    have hFitSeg : seg.numVars + seg.suffix.size = ℓ := hAllFit seg (.head _)
    have hFitTgt : target.numVars + target.suffix.size = ℓ := hAllFit target (.tail _ hTargetMem)
    have hMatchTgt :
        matchesSuffix target (liftPointWithSuffix false ℓ target.numVars y target.suffix) = true :=
      matchesSuffix_lift ℓ target hFitTgt y
    have hMissSeg :
        matchesSuffix seg (liftPointWithSuffix false ℓ target.numVars y target.suffix) = false :=
      matchesSuffix_disjoint target seg hFitTgt hFitSeg hPairDisj _ hMatchTgt
    rw [hMissSeg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := packMosaicSegmentsAux_on_subcube C ℓ tables (baseIdx + 1) rest
      (fun s hs => hAllFit s (.tail _ hs)) hDisj.2 k (Nat.lt_of_succ_lt_succ hk) y
    rwa [show baseIdx + 1 + k = baseIdx + (k + 1) by omega] at ih

private theorem mle_step_coord0 {R : Type u} (C : CommRingModel R)
    {n : Nat} (f : (Fin (n + 1) → Bool) → R) (pt : Fin (n + 1) → R) :
    mle C f pt =
      C.add (C.mul (C.eq1 (headFin pt) false) (mle C (fun x => f (consFin false x)) (tailFin pt)))
            (C.mul (C.eq1 (headFin pt) true) (mle C (fun x => f (consFin true x)) (tailFin pt))) := by
  rw [mle_eq_cubeSum1, mle_eq_cubeSum1, mle_eq_cubeSum1, cubeSum1, mul_cubeSum1, mul_cubeSum1]
  congr 1
  · refine congrArg (cubeSum1 C) ?_
    funext x
    change C.mul (C.mul (C.eq1 (headFin pt) false) (eqBasis C (tailFin pt) x)) (f (consFin false x)) = _
    rw [C.mul_assoc]
  · refine congrArg (cubeSum1 C) ?_
    funext x
    change C.mul (C.mul (C.eq1 (headFin pt) true) (eqBasis C (tailFin pt) x)) (f (consFin true x)) = _
    rw [C.mul_assoc]

/-- Auxiliary coordinate restriction lemma along a suffix list `s : List Bool`: evaluating `mle C G`
when the upper coordinates `v .. ℓ - 1` are fixed to Boolean constants `C.ofBool (s[j - v])`
collapses every term outside `{y ∥ s}` to `0` (`eq1 (ofBool b) b' = 0` for `b ≠ b'`) and equals the
`v`-variable MLE of `y ↦ G (y ∥ s)`! -/
private theorem mle_restrict_boolean_suffix_list {R : Type u} (C : CommRingModel R) :
    {v : Nat} → (s : List Bool) → {ℓ : Nat} → (hFit : v + s.length = ℓ) →
    (G : (Fin ℓ → Bool) → R) → (r : Fin v → R) →
    mle C G (fun j =>
      if hj : j.val < v then r ⟨j.val, hj⟩ else C.ofBool (s.getD (j.val - v) false)) =
    mle C (fun y : Fin v → Bool =>
      G (fun j => if hj : j.val < v then y ⟨j.val, hj⟩ else s.getD (j.val - v) false)) r
  | 0, [], 0, _, G, _ => by
    rw [mle_eq_cubeSum1, mle_eq_cubeSum1, cubeSum1, cubeSum1, eqBasis, eqBasis,
        C.one_mul, C.one_mul]
    refine congrArg G ?_
    funext i
    exact Fin.elim0 i
  | 0, b :: bs, ℓ' + 1, hFit, G, r => by
    have hFit' : 0 + bs.length = ℓ' := by
      simp only [List.length_cons, Nat.zero_add] at hFit ⊢
      exact Nat.succ.inj hFit
    let z : Fin (ℓ' + 1) → R := fun j =>
      if hj : j.val < 0 then r ⟨j.val, hj⟩ else C.ofBool ((b :: bs).getD (j.val - 0) false)
    change mle C G z = _
    rw [mle_step_coord0 C G z]
    have hHead : headFin z = C.ofBool b := rfl
    have hTail : tailFin z = fun j : Fin ℓ' =>
        if hj : j.val < 0 then r ⟨j.val, hj⟩ else C.ofBool (bs.getD (j.val - 0) false) := by
      funext ⟨j, _⟩
      unfold tailFin z
      have h1 : ¬ (j + 1 < 0) := Nat.not_lt_zero _
      have h2 : ¬ (j < 0) := Nat.not_lt_zero _
      simp only [h1, h2, ↓reduceDIte, Nat.sub_zero]
      rfl
    rw [hHead, hTail]
    cases b with
    | false =>
      rw [C.eq1_ofBool false false, C.eq1_ofBool false true]
      simp only [↓reduceIte, Bool.false_eq_true, C.one_mul, C.zero_mul, C.add_zero]
      rw [mle_restrict_boolean_suffix_list C bs hFit' (fun x => G (consFin false x)) r]
      refine congrArg (fun fn => mle C fn r) ?_
      funext y
      refine congrArg G ?_
      funext ⟨j, _⟩
      cases j <;> rfl
    | true =>
      rw [C.eq1_ofBool true false, C.eq1_ofBool true true]
      simp only [Bool.true_eq_false, ↓reduceIte, C.zero_mul, C.one_mul, C.zero_add]
      rw [mle_restrict_boolean_suffix_list C bs hFit' (fun x => G (consFin true x)) r]
      refine congrArg (fun fn => mle C fn r) ?_
      funext y
      refine congrArg G ?_
      funext ⟨j, _⟩
      cases j <;> rfl
  | v + 1, s, ℓ' + 1, hFit, G, r => by
    have hFit' : v + s.length = ℓ' := by omega
    let z : Fin (ℓ' + 1) → R := fun j =>
      if hj : j.val < v + 1 then r ⟨j.val, hj⟩ else C.ofBool (s.getD (j.val - (v + 1)) false)
    change mle C G z = _
    rw [mle_step_coord0 C G z]
    have hHead : headFin z = headFin r := by
      unfold headFin z
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
    have hTail : tailFin z = fun j : Fin ℓ' =>
        if hj : j.val < v then (tailFin r) ⟨j.val, hj⟩ else C.ofBool (s.getD (j.val - v) false) := by
      funext ⟨j, _⟩
      unfold tailFin z
      by_cases hlt : j < v
      · have hlt1 : j + 1 < v + 1 := Nat.succ_lt_succ hlt
        simp only [hlt, hlt1, ↓reduceDIte]
      · have hlt1 : ¬ (j + 1 < v + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        simp only [hlt, hlt1, ↓reduceDIte, Nat.succ_sub_succ]
    rw [hHead, hTail,
        mle_restrict_boolean_suffix_list C s hFit' (fun x => G (consFin false x)) (tailFin r),
        mle_restrict_boolean_suffix_list C s hFit' (fun x => G (consFin true x)) (tailFin r),
        mle_step_coord0 C (fun y : Fin (v + 1) → Bool =>
          G (fun j => if hj : j.val < v + 1 then y ⟨j.val, hj⟩ else s.getD (j.val - (v + 1)) false)) r]
    have hCons : ∀ (α : Bool) (y : Fin v → Bool),
        (consFin α (fun j : Fin ℓ' =>
          if hj : j.val < v then y ⟨j.val, hj⟩ else s.getD (j.val - v) false)) =
        (fun j : Fin (ℓ' + 1) =>
          if hj : j.val < v + 1 then (consFin α y) ⟨j.val, hj⟩ else s.getD (j.val - (v + 1)) false) := by
      intro α y
      funext ⟨j, _⟩
      cases j with
      | zero =>
        unfold consFin
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
      | succ j' =>
        unfold consFin
        by_cases hlt : j' < v
        · have hlt1 : j' + 1 < v + 1 := Nat.succ_lt_succ hlt
          simp only [hlt, hlt1, ↓reduceDIte]
        · have hlt1 : ¬ (j' + 1 < v + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
          simp only [hlt, hlt1, ↓reduceDIte, Nat.succ_sub_succ]
    simp only [hCons]
  | 0, _ :: _, 0, hFit, _, _ => by simp only [List.length_cons] at hFit; omega
  | _ + 1, _, 0, hFit, _, _ => by omega

/-- **Zero-Adapter Mosaic Subcube Evaluation Lifting (`mosaic_subcube_lift_exact`, Magnetar §5.2 Eq. (4)):**
Whenever `checkDisjointMosaic L = true`, for **every** segment `i < L.segments.size`, **every**
family of tables `tables`, and **every** multilinear evaluation point `ri : Array R` of size
`vars_i = (L.segments[i]).numVars`, evaluating $\widetilde{G}$ at `ri ∥ s_i.map C.ofBool` equals
$\widetilde{p}_i(r_i)$ identically — requiring **zero** adapter sumcheck rounds! -/
theorem mosaic_subcube_lift_exact {R : Type u} (C : CommRingModel R)
    (L : MosaicSubcubeLayout)
    (hValid : checkDisjointMosaic L = true)
    (tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → R)
    (i : Nat) (hi : i < L.segments.size)
    (ri : Array R) (hLen : ri.size = (L.segments[i]'hi).numVars) :
    let seg := L.segments[i]'hi
    let G := packMosaicTable C L tables
    mle C G (liftMosaicEvalPoint C L.ambientVars seg ri) =
      mle C (tables i seg.numVars) (vecOfArray C seg.numVars ri) := by
  intro seg G
  simp only [checkDisjointMosaic, Bool.and_eq_true] at hValid
  have hAllFit : ∀ s ∈ L.segments.toList, s.numVars + s.suffix.size = L.ambientVars :=
    fun s hs => of_decide_eq_true (List.all_eq_true.mp hValid.1 s hs)
  have hiList : i < L.segments.toList.length := by rw [Array.length_toList]; exact hi
  have hSegList : L.segments.toList[i]'hiList = seg := Array.getElem_toList hi
  have hFitSeg : seg.numVars + seg.suffix.toList.length = L.ambientVars := by
    rw [Array.length_toList]
    exact hAllFit seg (hSegList ▸ List.getElem_mem hiList)
  have hLenSeg : ri.size = seg.numVars := hLen
  have hLiftPt :
      liftMosaicEvalPoint C L.ambientVars seg ri =
      (fun j : Fin L.ambientVars =>
        if hj : j.val < seg.numVars then
          (vecOfArray C seg.numVars ri) ⟨j.val, hj⟩
        else
          C.ofBool (seg.suffix.toList.getD (j.val - seg.numVars) false)) := by
    funext j
    unfold liftMosaicEvalPoint vecOfArray
    rw [hLenSeg, ← array_getD_eq_toList_getD]
    by_cases hj : j.val < seg.numVars
    · rw [ite_eq_left hj, dite_eq_left hj]
    · rw [ite_eq_right hj, dite_eq_right hj]
  rw [hLiftPt, mle_restrict_boolean_suffix_list C seg.suffix.toList hFitSeg G (vecOfArray C seg.numVars ri)]
  refine congrArg (fun fn => mle C fn (vecOfArray C seg.numVars ri)) ?_
  funext y
  have hPtEq :
      (fun j : Fin L.ambientVars =>
        if hj : j.val < seg.numVars then y ⟨j.val, hj⟩
        else seg.suffix.toList.getD (j.val - seg.numVars) false) =
      liftPointWithSuffix false L.ambientVars seg.numVars y seg.suffix := by
    funext j
    unfold liftPointWithSuffix
    rw [← array_getD_eq_toList_getD]
  rw [hPtEq]
  have hSub := packMosaicSegmentsAux_on_subcube C L.ambientVars tables 0 L.segments.toList
    hAllFit hValid.2 i hiList
  rw [Nat.zero_add] at hSub
  have hCast :
      ∀ (s' : MosaicSegmentSpec) (hs' : s' = seg),
        (∀ y' : Fin s'.numVars → Bool,
          G (liftPointWithSuffix false L.ambientVars s'.numVars y' s'.suffix) =
            tables i s'.numVars y') →
        G (liftPointWithSuffix false L.ambientVars seg.numVars y seg.suffix) =
          tables i seg.numVars y := by
    intro s' hs' hFn
    subst hs'
    exact hFn y
  exact hCast (L.segments.toList[i]'hiList) hSegList hSub

/-! ### 2.1 Multi-Segment Mosaic Claim Batching (`batchMosaicClaims` & `mosaic_batch_rbrGhost`) -/

/-- One segment evaluation claim $\widetilde{p}_i(r_i) = v_i$ paired with its batching scalar $\alpha_i$,
storing `point : Array R` for $O(1)$ coordinate lookup. -/
structure MosaicSegmentClaim (R : Type) where
  segIdx : Nat
  point  : Array R
  value  : R
  alpha  : R
  deriving DecidableEq, Repr

/-- Verifier's public batched equality weight at Boolean vertex `x ∈ {0,1}^ℓ`:
$W(x) = \sum_{c \in \text{claims}} \alpha_c \cdot \mathrm{eq}(r_c \parallel s_c, x)$. -/
@[expose] def mosaicBatchEqWeight {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (claims : List (MosaicSegmentClaim R))
    (x : Fin L.ambientVars → Bool) : R :=
  match claims with
  | [] => C.zero
  | cl :: rest =>
    let tail := mosaicBatchEqWeight C L rest x
    match L.segments[cl.segIdx]? with
    | none => tail
    | some seg =>
      C.add (C.mul cl.alpha (eqBasis C (liftMosaicEvalPoint C L.ambientVars seg cl.point) x)) tail

/-- 1-coordinate multilinear equality factor `eq_1(a, false)*eq_1(b, false) + eq_1(a, true)*eq_1(b, true)`. -/
@[inline, expose] def eqCoordFactor {R : Type} (C : CommRingModel R) (a b : R) : R :=
  C.add (C.mul (C.eq1 a false) (C.eq1 b false))
        (C.mul (C.eq1 a true) (C.eq1 b true))

/-- Tail-recursive $O(n)$ multilinear equality evaluator avoiding `tailFin` function wrappers. -/
@[expose] def evalPointEqLoop {R : Type} (C : CommRingModel R) (n : Nat)
    (a b : Fin n → R) : Nat → Nat → R → R
  | 0, _, acc => acc
  | rem + 1, idx, acc =>
    if h : idx < n then
      evalPointEqLoop C n a b rem (idx + 1)
        (C.mul acc (eqCoordFactor C (a ⟨idx, h⟩) (b ⟨idx, h⟩)))
    else
      acc

@[expose] def evalPointEqFast {R : Type} (C : CommRingModel R) {n : Nat}
    (a b : Fin n → R) : R :=
  evalPointEqLoop C n a b n 0 C.one

/-- Reference recursive equality polynomial $\prod_{k < n} \mathrm{eqCoordFactor}(a_k, b_k)$ for proofs. -/
@[expose] def evalPointEq {R : Type} (C : CommRingModel R) :
    {n : Nat} → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => C.one
  | _ + 1, a, b =>
    C.mul (eqCoordFactor C (headFin a) (headFin b))
          (evalPointEq C (tailFin a) (tailFin b))

private theorem evalPointEqLoop_shift {R : Type} (C : CommRingModel R) (n : Nat)
    (a b : Fin n → R) :
    (rem idx : Nat) → (acc : R) →
    evalPointEqLoop C n a b rem idx acc =
      C.mul acc (evalPointEqLoop C n a b rem idx C.one)
  | 0, _, acc => (C.mul_one acc).symm
  | rem + 1, idx, acc => by
    dsimp only [evalPointEqLoop]
    by_cases h : idx < n
    · rw [dite_eq_left h, dite_eq_left h,
          evalPointEqLoop_shift C n a b rem (idx + 1) (C.mul acc _),
          evalPointEqLoop_shift C n a b rem (idx + 1) (C.mul C.one _),
          C.one_mul, C.mul_assoc]
    · rw [dite_eq_right h, dite_eq_right h, C.mul_one]

private theorem evalPointEqFast_eq_evalPointEq {R : Type} (C : CommRingModel R) :
    {n : Nat} → (a b : Fin n → R) →
    evalPointEqFast C a b = evalPointEq C a b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    unfold evalPointEqFast evalPointEq
    dsimp only [evalPointEqLoop]
    rw [dite_eq_left (Nat.zero_lt_succ n), C.one_mul, evalPointEqLoop_shift]
    refine congrArg (C.mul (eqCoordFactor C (headFin a) (headFin b))) ?_
    have hTailLoop :
        ∀ (rem idx : Nat) (hBnd : idx + rem ≤ n) (acc : R),
          evalPointEqLoop C (n + 1) a b rem (idx + 1) acc =
          evalPointEqLoop C n (tailFin a) (tailFin b) rem idx acc := by
      intro rem
      induction rem with
      | zero => intros; rfl
      | succ rem ih =>
        intro idx hBnd acc
        dsimp only [evalPointEqLoop]
        have hLt1 : idx + 1 < n + 1 := by omega
        have hLt0 : idx < n := by omega
        rw [dite_eq_left hLt1, dite_eq_left hLt0]
        exact ih (idx + 1) (by omega) _
    rw [hTailLoop n 0 (by omega) C.one]
    exact evalPointEqFast_eq_evalPointEq C (tailFin a) (tailFin b)

private theorem mle_eqBasis_eq_evalPointEq {R : Type} (C : CommRingModel R) :
    {n : Nat} → (a z : Fin n → R) →
    mle C (fun x => eqBasis C a x) z = evalPointEq C a z
  | 0, _, _ => by
    rw [mle_eq_cubeSum1, cubeSum1, eqBasis, eqBasis, evalPointEq, C.one_mul]
  | n + 1, a, z => by
    rw [mle_step_coord0 C (fun x => eqBasis C a x) z]
    have hScale : ∀ (α : Bool),
        mle C (fun x => eqBasis C a (consFin α x)) (tailFin z) =
        C.mul (C.eq1 (headFin a) α) (mle C (fun x => eqBasis C (tailFin a) x) (tailFin z)) := by
      intro α
      rw [mle_eq_cubeSum1, mle_eq_cubeSum1, mul_cubeSum1]
      refine congrArg (cubeSum1 C) ?_
      funext x
      have hBasisCons : eqBasis C a (consFin α x) =
          C.mul (C.eq1 (headFin a) α) (eqBasis C (tailFin a) x) := rfl
      rw [hBasisCons, ← C.mul_assoc, C.mul_comm (eqBasis C (tailFin z) x) (C.eq1 (headFin a) α),
          C.mul_assoc]
    rw [hScale false, hScale true, mle_eqBasis_eq_evalPointEq C (tailFin a) (tailFin z)]
    dsimp only [evalPointEq, eqCoordFactor]
    rw [← C.mul_assoc, ← C.mul_assoc, ← C.right_distrib,
        C.mul_comm (C.eq1 (headFin z) false) (C.eq1 (headFin a) false),
        C.mul_comm (C.eq1 (headFin z) true) (C.eq1 (headFin a) true)]

/-- Fast $O(N \cdot \ell)$ verifier evaluator for $\widetilde{W}(z)$ at terminal point `z`,
using $O(1)$ `Array` indexing and tail-recursive `evalPointEqFast`. -/
@[expose] def mosaicBatchEqFast {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (claims : List (MosaicSegmentClaim R))
    (z : Fin L.ambientVars → R) : R :=
  match claims with
  | [] => C.zero
  | cl :: rest =>
    let tail := mosaicBatchEqFast C L rest z
    match L.segments[cl.segIdx]? with
    | none => tail
    | some seg =>
      C.add (C.mul cl.alpha (evalPointEqFast C (liftMosaicEvalPoint C L.ambientVars seg cl.point) z)) tail

theorem mosaicBatchEqFast_eq_mle {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (claims : List (MosaicSegmentClaim R))
    (z : Fin L.ambientVars → R) :
    mosaicBatchEqFast C L claims z = mle C (mosaicBatchEqWeight C L claims) z := by
  induction claims with
  | nil =>
    dsimp only [mosaicBatchEqFast, mosaicBatchEqWeight]
    rw [mle_eq_cubeSum1]
    have hZero : ∀ {n : Nat}, cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ih => simp only [cubeSum1, ih, C.add_zero]
    have hEq : (fun x => C.mul (eqBasis C z x) C.zero) = fun _ => C.zero := by
      funext x; exact C.mul_zero _
    rw [hEq, hZero]
  | cons cl rest ih =>
    dsimp only [mosaicBatchEqFast, mosaicBatchEqWeight]
    cases L.segments[cl.segIdx]? with
    | none => exact ih
    | some seg =>
      dsimp only
      rw [evalPointEqFast_eq_evalPointEq, ih,
          ← mle_eqBasis_eq_evalPointEq C (liftMosaicEvalPoint C L.ambientVars seg cl.point) z]
      rw [mle_eq_cubeSum1, mle_eq_cubeSum1, mle_eq_cubeSum1, mul_cubeSum1, ← cube_add]
      refine congrArg (cubeSum1 C) ?_
      funext x
      rw [C.left_distrib, ← C.mul_assoc, C.mul_comm cl.alpha (eqBasis C z x), C.mul_assoc]

/-- Batched target scalar $\sum_{c \in \text{claims}} \alpha_c \cdot v_c$. -/
@[expose] def batchMosaicTarget {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (claims : List (MosaicSegmentClaim R)) : R :=
  match claims with
  | [] => C.zero
  | cl :: rest =>
    let tail := batchMosaicTarget C L rest
    match L.segments[cl.segIdx]? with
    | none => tail
    | some _ => C.add (C.mul cl.alpha cl.value) tail

/-- **Mosaic Multi-Segment Batching Sum Identity (`batchMosaicClaims_eq_productSum`):**
If every claim `cl ∈ claims` satisfies $\widetilde{p}_{\text{segIdx}}(r_i) = v_i$ on a valid
disjoint `MosaicSubcubeLayout`, then the degree-2 hypercube product sum
$\sum_{x \in \{0,1\}^\ell} G(x) \cdot W(x)$ equals `batchMosaicTarget C L claims` with zero adapter! -/
theorem batchMosaicClaims_eq_productSum {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (hValid : checkDisjointMosaic L = true)
    (tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → R)
    (claims : List (MosaicSegmentClaim R))
    (hClaims : ∀ cl ∈ claims,
      ∃ hi : cl.segIdx < L.segments.size,
        cl.point.size = (L.segments[cl.segIdx]'hi).numVars ∧
        mle C (tables cl.segIdx (L.segments[cl.segIdx]'hi).numVars)
          (vecOfArray C (L.segments[cl.segIdx]'hi).numVars cl.point) = cl.value) :
    productSum C (packMosaicTable C L tables) (mosaicBatchEqWeight C L claims) =
      batchMosaicTarget C L claims := by
  let G := packMosaicTable C L tables
  induction claims with
  | nil =>
    unfold productSum mosaicBatchEqWeight batchMosaicTarget
    have hEq : (fun y => C.mul (G y) C.zero) = fun _ => C.zero := by
      funext y; exact C.mul_zero _
    rw [hEq]
    induction L.ambientVars with
    | zero => rfl
    | succ _ ih => simp only [cubeSum1, ih, C.add_zero]
  | cons cl rest ih =>
    obtain ⟨hi, hLen, hEval⟩ := hClaims cl (.head _)
    have hGet : L.segments[cl.segIdx]? = some (L.segments[cl.segIdx]'hi) :=
      Array.getElem?_eq_getElem hi
    change cubeSum1 C (fun y => C.mul (G y) (mosaicBatchEqWeight C L (cl :: rest) y)) =
      batchMosaicTarget C L (cl :: rest)
    have hW : ∀ y, mosaicBatchEqWeight C L (cl :: rest) y =
        C.add (C.mul cl.alpha (eqBasis C (liftMosaicEvalPoint C L.ambientVars (L.segments[cl.segIdx]'hi) cl.point) y))
              (mosaicBatchEqWeight C L rest y) := by
      intro y
      dsimp only [mosaicBatchEqWeight]
      rw [hGet]
    have hT : batchMosaicTarget C L (cl :: rest) =
        C.add (C.mul cl.alpha cl.value) (batchMosaicTarget C L rest) := by
      dsimp only [batchMosaicTarget]
      rw [hGet]
    rw [hT]
    have hSplit :
        (fun y => C.mul (G y) (mosaicBatchEqWeight C L (cl :: rest) y)) =
        (fun y => C.add
          (C.mul cl.alpha (C.mul (eqBasis C (liftMosaicEvalPoint C L.ambientVars (L.segments[cl.segIdx]'hi) cl.point) y) (G y)))
          (C.mul (G y) (mosaicBatchEqWeight C L rest y))) := by
      funext y
      rw [hW y, C.left_distrib, ← C.mul_assoc, C.mul_comm (G y) cl.alpha,
          C.mul_assoc cl.alpha (G y), C.mul_comm (G y)]
    rw [hSplit, cube_add, ← mul_cubeSum1, ← mle_eq_cubeSum1]
    have hLift := mosaic_subcube_lift_exact C L hValid tables cl.segIdx hi cl.point hLen
    change C.add (C.mul cl.alpha (mle C G (liftMosaicEvalPoint C L.ambientVars (L.segments[cl.segIdx]'hi) cl.point)))
      (productSum C G (mosaicBatchEqWeight C L rest)) = _
    rw [hLift, hEval, ih (fun c hc => hClaims c (.tail _ hc))]

/-- Computable $\ell$-round sumcheck receiver `batchMosaicClaims` reducing $N$ lifted subcube claims
to a single evaluation of the packed table `G` at `(r_G, W(r_G), v_G)`. -/
@[expose] def batchMosaicClaims {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (claims : List (MosaicSegmentClaim R)) :
    Recv R (R × R) R ((Fin L.ambientVars → R) × R × R) :=
  productReceiver C (mosaicBatchEqFast C L claims)

/-- **`RbrGhost` for Multi-Segment Mosaic Claim Batching (`mosaic_batch_rbrGhost`):**
Over any cancellative `CommRingModel R` (`dom : Cancel C`), `batchMosaicClaims` has per-round
`badCard _ = 2` (`≤ 2`) and straightline `pullWit`. -/
@[expose] def mosaic_batch_rbrGhost {R : Type} [DecidableEq R]
    (C : CommRingModel R) (dom : Cancel C)
    (L : MosaicSubcubeLayout)
    (G : Table R L.ambientVars)
    (claims : List (MosaicSegmentClaim R)) :
    RbrGhost
      (productStatement C G (mosaicBatchEqWeight C L claims))
      (weightedEvaluation C G)
      (batchMosaicClaims C L claims) :=
  productGhost C dom G (mosaicBatchEqWeight C L claims)
    (mosaicBatchEqFast C L claims) (mosaicBatchEqFast_eq_mle C L claims)

/-! ## 3. Commitment-Free $\Pi_{\text{GBF2}}$ Holographic Structure Accumulation (ePrint 2026/538) -/

/-- Holographic structure-matrix evaluation claim $(vk, \alpha, \beta, \gamma)$ asserting
$\widetilde{M}_{\text{vk}}(\alpha, \beta) = \gamma$ for a $2\nu$-variate public circuit-structure
matrix $M_{\text{vk}} : \{0,1\}^\nu \times \{0,1\}^\nu \to R$ identified by `vk : Hash256`. -/
structure HoloStructureClaim (R : Type) (nu : Nat) where
  vk    : Hash256
  alpha : Fin nu → R
  beta  : Fin nu → R
  gamma : R

/-- Ground-truth satisfaction of a `HoloStructureClaim` against matrix $M : \{0,1\}^\nu \times \{0,1\}^\nu \to R$. -/
@[expose] def HoloStructureClaim.Holds {R : Type} {nu : Nat} (C : CommRingModel R)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R) (cl : HoloStructureClaim R nu) : Prop :=
  mle2 C M cl.alpha cl.beta = cl.gamma

instance {R : Type} [DecidableEq R] {nu : Nat} (C : CommRingModel R)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R) (cl : HoloStructureClaim R nu) :
    Decidable (cl.Holds C M) := by
  unfold HoloStructureClaim.Holds
  infer_instance

/-- Flatten a $2\nu$-variate structure matrix $M : \{0,1\}^\nu \times \{0,1\}^\nu \to R$ onto `{0,1}^{ν+ν}`. -/
@[expose] def flattenHoloMatrix {R : Type} {nu : Nat}
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R) : Table R (nu + nu) :=
  fun xy => M (fun t => xy (leftCoord t)) (fun t => xy (rightCoord t))

/-- Extract the left $\nu$ coordinates (`alpha'`) of a `Fin (nu + nu) → R` challenge point. -/
@[expose] def splitHoloAlpha {R : Type} {nu : Nat} (z : Fin (nu + nu) → R) : Fin nu → R :=
  fun t => z (leftCoord t)

/-- Extract the right $\nu$ coordinates (`beta'`) of a `Fin (nu + nu) → R` challenge point. -/
@[expose] def splitHoloBeta {R : Type} {nu : Nat} (z : Fin (nu + nu) → R) : Fin nu → R :=
  fun t => z (rightCoord t)

private theorem packPairVec_splitHolo {R : Type} {nu : Nat} (z : Fin (nu + nu) → R) :
    packPairVec (splitHoloAlpha z) (splitHoloBeta z) = z := by
  funext ⟨i, _⟩
  unfold packPairVec splitHoloAlpha splitHoloBeta leftCoord rightCoord
  if hlt : i < nu then
    simp only [hlt, ↓reduceDIte]
  else
    simp only [hlt, ↓reduceDIte]
    have hEq : nu + (i - nu) = i := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
    exact congrArg z (Fin.ext hEq)

theorem mle_flattenHoloMatrix {R : Type} {nu : Nat} (C : CommRingModel R)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R) (z : Fin (nu + nu) → R) :
    mle C (flattenHoloMatrix M) z = mle2 C M (splitHoloAlpha z) (splitHoloBeta z) := by
  unfold mle2 flattenHoloMatrix
  rw [packPairVec_splitHolo z]

/-- Weighted commitment-free $\Pi_{\text{GBF2}}$ batching kernel at Boolean vertex `xy ∈ {0,1}^{2ν}`:
$K_{\text{GBF2}}(X, Y) = \sum_{j < K} \rho_j \cdot \mathrm{eq}(\alpha^{(j)} \parallel \beta^{(j)}, X \parallel Y)$. -/
@[expose] def holoBatchEqWeight {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu))
    (xy : Fin (nu + nu) → Bool) : R :=
  match claims with
  | [] => C.zero
  | rcl :: rest =>
    let tail := holoBatchEqWeight C vk rest xy
    if hash256EqB rcl.2.vk vk then
      C.add (C.mul rcl.1 (eqBasis C (packPairVec rcl.2.alpha rcl.2.beta) xy)) tail
    else
      tail

/-- Verifier's $O(K \cdot \nu)$ evaluator for $\widetilde{K}_{\text{GBF2}}(\alpha', \beta')$ at the
end of the $2\nu$-round sumcheck using tail-recursive `evalPointEqFast` (0 commitments, 0 oracle
queries to $M_{\text{vk}}$!). -/
@[expose] def holoBatchEqFast {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu))
    (z : Fin (nu + nu) → R) : R :=
  match claims with
  | [] => C.zero
  | rcl :: rest =>
    let tail := holoBatchEqFast C vk rest z
    if hash256EqB rcl.2.vk vk then
      C.add (C.mul rcl.1 (evalPointEqFast C (packPairVec rcl.2.alpha rcl.2.beta) z)) tail
    else
      tail

theorem holoBatchEqFast_eq_mle {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu))
    (z : Fin (nu + nu) → R) :
    holoBatchEqFast C vk claims z = mle C (holoBatchEqWeight C vk claims) z := by
  induction claims with
  | nil =>
    dsimp only [holoBatchEqFast, holoBatchEqWeight]
    rw [mle_eq_cubeSum1]
    have hEq : (fun x => C.mul (eqBasis C z x) C.zero) = fun _ => C.zero := by
      funext x; exact C.mul_zero _
    rw [hEq]
    have hZero : ∀ (n : Nat), cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ih => simp only [cubeSum1, ih, C.add_zero]
    exact (hZero (nu + nu)).symm
  | cons rcl rest ih =>
    cases hVk : hash256EqB rcl.2.vk vk with
    | false =>
      have hFast : holoBatchEqFast C vk (rcl :: rest) z = holoBatchEqFast C vk rest z := by
        dsimp only [holoBatchEqFast]; rw [hVk]; rfl
      have hW : holoBatchEqWeight C vk (rcl :: rest) = holoBatchEqWeight C vk rest := by
        funext xy; dsimp only [holoBatchEqWeight]; rw [hVk]; rfl
      rw [hFast, hW]
      exact ih
    | true =>
      have hFast : holoBatchEqFast C vk (rcl :: rest) z =
          C.add (C.mul rcl.1 (evalPointEqFast C (packPairVec rcl.2.alpha rcl.2.beta) z))
                (holoBatchEqFast C vk rest z) := by
        dsimp only [holoBatchEqFast]; rw [hVk]; rfl
      have hW : holoBatchEqWeight C vk (rcl :: rest) =
          (fun xy => C.add (C.mul rcl.1 (eqBasis C (packPairVec rcl.2.alpha rcl.2.beta) xy))
                           (holoBatchEqWeight C vk rest xy)) := by
        funext xy; dsimp only [holoBatchEqWeight]; rw [hVk]; rfl
      rw [hFast, hW, evalPointEqFast_eq_evalPointEq, ih,
          ← mle_eqBasis_eq_evalPointEq C (packPairVec rcl.2.alpha rcl.2.beta) z,
          mle_eq_cubeSum1, mle_eq_cubeSum1, mle_eq_cubeSum1, mul_cubeSum1, ← cube_add]
      refine congrArg (cubeSum1 C) ?_
      funext x
      rw [C.left_distrib, ← C.mul_assoc, C.mul_comm rcl.1 (eqBasis C z x), C.mul_assoc]

/-- Folded target sum $\sum_{j < K} \rho_j \gamma^{(j)}$ for matching `vk` structure claims. -/
@[expose] def holoBatchTarget {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu)) : R :=
  match claims with
  | [] => C.zero
  | rcl :: rest =>
    let tail := holoBatchTarget C vk rest
    if hash256EqB rcl.2.vk vk then
      C.add (C.mul rcl.1 rcl.2.gamma) tail
    else
      tail

/-- **$\Pi_{\text{GBF2}}$ Holographic Sumcheck Identity (`holoBatchTarget_eq_productSum`):**
Whenever every `(ρ_j, cl_j) ∈ claims` with `cl_j.vk = vk` satisfies $\widetilde{M}_{\text{vk}}(\alpha^{(j)}, \beta^{(j)}) = \gamma^{(j)}$,
the $2\nu$-variate Boolean product sum equals `holoBatchTarget C vk claims`! -/
theorem holoBatchTarget_eq_productSum {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (hValid : ∀ rcl ∈ claims, rcl.2.vk = vk → rcl.2.Holds C M) :
    productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) =
      holoBatchTarget C vk claims := by
  induction claims with
  | nil =>
    unfold productSum holoBatchEqWeight holoBatchTarget
    have hEq : (fun y => C.mul (flattenHoloMatrix M y) C.zero) = fun _ => C.zero := by
      funext y; exact C.mul_zero _
    rw [hEq]
    have hZero : ∀ (n : Nat), cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ih => simp only [cubeSum1, ih, C.add_zero]
    exact hZero (nu + nu)
  | cons rcl rest ih =>
    cases hVk : hash256EqB rcl.2.vk vk with
    | false =>
      have hW : holoBatchEqWeight C vk (rcl :: rest) = holoBatchEqWeight C vk rest := by
        funext xy; dsimp only [holoBatchEqWeight]; rw [hVk]; rfl
      have hT : holoBatchTarget C vk (rcl :: rest) = holoBatchTarget C vk rest := by
        dsimp only [holoBatchTarget]; rw [hVk]; rfl
      rw [hW, hT]
      exact ih (fun x hx => hValid x (.tail _ hx))
    | true =>
      have hEqVk : rcl.2.vk = vk := (hash256EqB_eq_true_iff _ _).mp hVk
      have hHolds : mle2 C M rcl.2.alpha rcl.2.beta = rcl.2.gamma :=
        hValid rcl (.head _) hEqVk
      have hW : ∀ y, holoBatchEqWeight C vk (rcl :: rest) y =
          C.add (C.mul rcl.1 (eqBasis C (packPairVec rcl.2.alpha rcl.2.beta) y))
                (holoBatchEqWeight C vk rest y) := by
        intro y; dsimp only [holoBatchEqWeight]; rw [hVk]; rfl
      have hT : holoBatchTarget C vk (rcl :: rest) =
          C.add (C.mul rcl.1 rcl.2.gamma) (holoBatchTarget C vk rest) := by
        dsimp only [holoBatchTarget]; rw [hVk]; rfl
      rw [hT]
      change cubeSum1 C (fun y => C.mul (flattenHoloMatrix M y) (holoBatchEqWeight C vk (rcl :: rest) y)) = _
      have hSplit :
          (fun y => C.mul (flattenHoloMatrix M y) (holoBatchEqWeight C vk (rcl :: rest) y)) =
          (fun y => C.add
            (C.mul rcl.1 (C.mul (eqBasis C (packPairVec rcl.2.alpha rcl.2.beta) y) (flattenHoloMatrix M y)))
            (C.mul (flattenHoloMatrix M y) (holoBatchEqWeight C vk rest y))) := by
        funext y
        rw [hW y, C.left_distrib, ← C.mul_assoc, C.mul_comm (flattenHoloMatrix M y) rcl.1,
            C.mul_assoc rcl.1, C.mul_comm (flattenHoloMatrix M y)]
      rw [hSplit, cube_add, ← mul_cubeSum1, ← mle_eq_cubeSum1]
      change C.add (C.mul rcl.1 (mle2 C M rcl.2.alpha rcl.2.beta))
        (productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk rest)) = _
      rw [hHolds, ih (fun x hx => hValid x (.tail _ hx))]

/-- Output of the commitment-free $\Pi_{\text{GBF2}}$ accumulator:
**one** folded structure claim $(vk, \alpha', \beta', \gamma')$ paired with the verifier's public
kernel weight $w_{\text{eq}} = \widetilde{K}_{\text{GBF2}}(\alpha', \beta')$ and terminal sumcheck
claim $c_{\text{end}}$ (satisfying $\gamma' \cdot w_{\text{eq}} = c_{\text{end}}$). -/
structure FoldedHoloClaim (R : Type) (nu : Nat) where
  claim      : HoloStructureClaim R nu
  eqWeight   : R
  terminalEq : R

/-- Executable commitment-free $\Pi_{\text{GBF2}}$ holographic structure accumulator
(`foldHoloStructureClaims`):
folds $K$ structure claims on `vk` over `2 * nu` degree-2 sumcheck rounds (plus the prover's
purported merged matrix evaluation `gamma' : R`) into **one** `HoloStructureClaim R nu` with
**0 intermediate commitments** and **0 degree-81 line evaluations**!
Explicitly rejects zero-weight kernel evaluations (`wEq == C.zero`), preventing zero-weight
annihilation forgeries (`gamma' * 0 = 0 = cEnd`). -/
@[expose] def foldHoloStructureClaims {R : Type} [DecidableEq R] {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu))
    (tr : Transcript R) (gamma' : R) : Option (FoldedHoloClaim R nu) :=
  match (productReceiver C (m := nu + nu) (holoBatchEqFast C vk claims)).run
      (holoBatchTarget C vk claims) tr with
  | none => none
  | some (z, wEq, cEnd) =>
    if wEq != C.zero && C.mul gamma' wEq == cEnd then
      some
        { claim      := { vk := vk, alpha := splitHoloAlpha z, beta := splitHoloBeta z, gamma := gamma' }
          eqWeight   := wEq
          terminalEq := cEnd }
    else
      none

theorem foldHoloStructureClaims_spec {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (claims : List (R × HoloStructureClaim R nu))
    (tr : Transcript R) (gamma' : R) (out : FoldedHoloClaim R nu)
    (hOk : foldHoloStructureClaims C vk claims tr gamma' = some out) :
    let z := point C (m := nu + nu) tr
    tr.length = nu + nu ∧
    out.claim = { vk := vk, alpha := splitHoloAlpha z, beta := splitHoloBeta z, gamma := gamma' } ∧
    out.eqWeight = holoBatchEqFast C vk claims z ∧
    out.terminalEq = claim C (holoBatchTarget C vk claims) tr ∧
    out.eqWeight ≠ C.zero ∧
    C.mul gamma' out.eqWeight = out.terminalEq := by
  intro z
  dsimp only [foldHoloStructureClaims, productReceiver] at hOk
  by_cases hLen : tr.length = nu + nu
  · rw [ite_eq_left hLen] at hOk
    dsimp only at hOk
    split at hOk
    · rename_i hCond
      cases hOk
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCond
      exact ⟨hLen, rfl, rfl, rfl, hCond.1, hCond.2⟩
    · cases hOk
  · rw [ite_eq_right hLen] at hOk
    cases hOk

/-- **Unconditional Zero-Weight Annihilation Refusal (`foldHoloStructureClaims_zero_weight_refused`):**
Whenever `holoBatchEqFast C vk claims (point C tr) = C.zero`, `foldHoloStructureClaims`
unconditionally rejects (`= none`) for **every** purported `gamma' : R`. -/
theorem foldHoloStructureClaims_zero_weight_refused {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (claims : List (R × HoloStructureClaim R nu))
    (tr : Transcript R) (gamma' : R)
    (hZeroW : holoBatchEqFast C vk claims (point C (m := nu + nu) tr) = C.zero) :
    foldHoloStructureClaims C vk claims tr gamma' = none := by
  cases h : foldHoloStructureClaims C vk claims tr gamma' with
  | none => rfl
  | some out =>
    have hSpec := foldHoloStructureClaims_spec C vk claims tr gamma' out h
    exact False.elim (hSpec.2.2.2.2.1 (hSpec.2.2.1.trans hZeroW))

/-- Folding two claims at the same evaluation point `(α, β)` with `ρ = -1` (`ρ = 1` in char 2)
annihilates `holoBatchEqFast` identically and is unconditionally rejected for all `tr` and `gamma'`. -/
theorem foldHoloStructureClaims_duplicate_negOne_refused {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (cl₁ cl₂ : HoloStructureClaim R nu)
    (hVk₁ : cl₁.vk = vk) (hVk₂ : cl₂.vk = vk)
    (hAlpha : cl₁.alpha = cl₂.alpha) (hBeta : cl₁.beta = cl₂.beta)
    (tr : Transcript R) (gamma' : R) :
    foldHoloStructureClaims C vk [(C.one, cl₁), (C.neg C.one, cl₂)] tr gamma' = none := by
  apply foldHoloStructureClaims_zero_weight_refused
  dsimp only [holoBatchEqFast]
  rw [(hash256EqB_eq_true_iff _ _).mpr hVk₁, (hash256EqB_eq_true_iff _ _).mpr hVk₂,
      hAlpha, hBeta]
  simp only [↓reduceIte, C.add_zero, ← C.right_distrib, C.add_right_neg, C.zero_mul]

/-- **Characteristic-2 Duplicate-Point `ρ = 1` Forgery Regression (`foldHoloStructureClaims_gf192_duplicate_annihilation_refused`):**
On `GF192Word` ($\mathbb{F}_{2^{192}}$), folding two matching-`(α, β)` structure claims with `ρ = 1`
causes `eq + eq = 0` and is unconditionally rejected (`= none`) for **every** transcript `tr`
and **every** forged `gamma' : GF192Word`! -/
theorem foldHoloStructureClaims_gf192_duplicate_annihilation_refused
    (vk : Hash256) (cl₁ cl₂ : HoloStructureClaim GF192Word 1)
    (hVk₁ : cl₁.vk = vk) (hVk₂ : cl₂.vk = vk)
    (hAlpha : cl₁.alpha = cl₂.alpha) (hBeta : cl₁.beta = cl₂.beta)
    (tr : Transcript GF192Word) (forgedGamma' : GF192Word) :
    foldHoloStructureClaims gf192RingModel vk
      [(gf192RingModel.one, cl₁), (gf192RingModel.one, cl₂)] tr forgedGamma' = none :=
  foldHoloStructureClaims_duplicate_negOne_refused gf192RingModel vk cl₁ cl₂
    hVk₁ hVk₂ hAlpha hBeta tr forgedGamma'

/-- Honest prover for `foldHoloStructureClaims`: generates the `2 * nu`-round degree-2 sumcheck
transcript and the single terminal matrix evaluation $\gamma' = \widetilde{M}_{\text{vk}}(\alpha', \beta')$
from challenge coins `cs` (`|cs| = 2 * nu`). -/
@[expose] def proveHoloFold {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (cs : List R) : Transcript R × R :=
  let tr := play (honest C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims)) cs
  let z := point C (m := nu + nu) tr
  (tr, mle2 C M (splitHoloAlpha z) (splitHoloBeta z))

/-- **Completeness of Commitment-Free $\Pi_{\text{GBF2}}$ Structure Folding (`foldHoloStructureClaims_complete`):**
For any $K$ valid structure claims on `vk` and any challenge vector `cs` of length `nu + nu`
outside the zero locus of `holoBatchEqFast` (`wEq ≠ 0`), `foldHoloStructureClaims` succeeds and
outputs **one** valid `HoloStructureClaim` $(vk, \alpha', \beta', \gamma')$ satisfying
`out.eqWeight ≠ C.zero` and `out.claim.Holds C M`! -/
theorem foldHoloStructureClaims_complete {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (hValid : ∀ rcl ∈ claims, rcl.2.vk = vk → rcl.2.Holds C M)
    (cs : List R) (hLen : cs.length = nu + nu)
    (hWeightNe : holoBatchEqFast C vk claims
      (point C (m := nu + nu) (proveHoloFold C vk M claims cs).1) ≠ C.zero) :
    let (tr, gamma') := proveHoloFold C vk M claims cs
    ∃ out : FoldedHoloClaim R nu,
      foldHoloStructureClaims C vk claims tr gamma' = some out ∧
      out.claim.vk = vk ∧
      out.eqWeight ≠ C.zero ∧
      out.claim.Holds C M := by
  dsimp only [proveHoloFold] at hWeightNe ⊢
  let f := flattenHoloMatrix M
  let g := holoBatchEqWeight C vk claims
  let tr := play (honest C f g) cs
  let z := point C (m := nu + nu) tr
  have hComp := jaggedPcs_sumcheck_complete C f g
    (holoBatchEqFast C vk claims) (holoBatchEqFast_eq_mle C vk claims) cs hLen
  change checkProduct C (productSum C f g) (holoBatchEqFast C vk claims) tr (mle C f z) = true at hComp
  rw [holoBatchTarget_eq_productSum C vk M claims hValid] at hComp
  obtain ⟨hTrLen, hProdEq⟩ := of_decide_eq_true hComp
  rw [mle_flattenHoloMatrix C M z] at hProdEq
  have hWNeB : (holoBatchEqFast C vk claims z != C.zero) = true := bne_iff_ne.mpr hWeightNe
  have hBeq : (C.mul (mle2 C M (splitHoloAlpha z) (splitHoloBeta z))
      (holoBatchEqFast C vk claims z) ==
      claim C (holoBatchTarget C vk claims) tr) = true := beq_iff_eq.mpr hProdEq
  refine ⟨{ claim := { vk := vk, alpha := splitHoloAlpha z, beta := splitHoloBeta z,
                       gamma := mle2 C M (splitHoloAlpha z) (splitHoloBeta z) }
            eqWeight := holoBatchEqFast C vk claims z
            terminalEq := claim C (holoBatchTarget C vk claims) tr }, ?_, rfl, hWeightNe, rfl⟩
  unfold foldHoloStructureClaims productReceiver
  dsimp only
  rw [ite_eq_left hTrLen]
  dsimp only
  rw [hWNeB, hBeq]
  rfl

/-- Computable $2\nu$-round `Recv` for $\Pi_{\text{GBF2}}$ holographic structure folding. -/
@[expose] def holoFoldRecv {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu)) :
    Recv R (R × R) R ((Fin (nu + nu) → R) × R × R) :=
  productReceiver C (holoBatchEqFast C vk claims)

/-- **Round-by-Round Soundness & Straightline `pullWit` for $\Pi_{\text{GBF2}}$ Structure Folding
(`holoFold_rbrGhost`):**
Over any cancellative `CommRingModel R` (`dom : Cancel C`), the $2\nu$-round commitment-free
$\Pi_{\text{GBF2}}$ folding receiver has per-round `badCard _ = 2` (`sumBadCard = 4 * nu`) and
straightline `pullWit`. -/
@[expose] def holoFold_rbrGhost {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu)) :
    RbrGhost
      (productStatement C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims))
      (weightedEvaluation C (flattenHoloMatrix M))
      (holoFoldRecv C vk claims) :=
  productGhost C dom (flattenHoloMatrix M) (holoBatchEqWeight C vk claims)
    (holoBatchEqFast C vk claims) (holoBatchEqFast_eq_mle C vk claims)

/-- Accumulated sumcheck RBR bad-coin count across `2 * nu` rounds of `holoFold_rbrGhost` is `4 * nu`. -/
theorem holoFold_sumBadCard {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu)) :
    Aurora.Proof.BridgeCut.sumBadCard
      (holoFold_rbrGhost C dom vk M claims).badCard (nu + nu) = 4 * nu := by
  have h2 : ∀ n : Nat, Aurora.Proof.BridgeCut.sumBadCard (fun _ => 2) n = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Aurora.Proof.BridgeCut.sumBadCard, ih, Nat.mul_succ]
  change Aurora.Proof.BridgeCut.sumBadCard (fun _ => 2) (nu + nu) = 4 * nu
  rw [h2 (nu + nu)]
  omega

/-- Terminal cancellation under `Cancel C`: whenever `foldHoloStructureClaims` accepts `out`
(`out.eqWeight ≠ 0`) and the sumcheck transcript `tr` is terminal-live, `out.claim.Holds C M`. -/
theorem foldHoloStructureClaims_terminal_cancel {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (tr : Transcript R) (gamma' : R) (out : FoldedHoloClaim R nu)
    (hOk : foldHoloStructureClaims C vk claims tr gamma' = some out)
    (hLive : (holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims) tr) :
    out.claim.Holds C M := by
  obtain ⟨hLen, hClaim, hW, hTerm, hWNe, hMul⟩ :=
    foldHoloStructureClaims_spec C vk claims tr gamma' out hOk
  change residual C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) tr =
    claim C (holoBatchTarget C vk claims) tr at hLive
  rw [residual_final C _ _ tr hLen, ← holoBatchEqFast_eq_mle C vk claims,
      mle_flattenHoloMatrix C M] at hLive
  rw [hClaim]
  change mle2 C M (splitHoloAlpha (point C tr)) (splitHoloBeta (point C tr)) = gamma'
  rw [← hW, ← hTerm] at hLive
  exact dom _ _ _ hWNe (hLive.trans hMul.symm)

/-- Prefix-by-prefix absence of a dead-to-live round flip along `tr`: whenever the prefix
extended by one round is live, the prefix was already live. `rbrGhost_flip_tapes_le` bounds the
challenge tapes on which this fails by `sumBadCard badCard N / |coins|` for every adaptive sender;
`honest_playFrom_noRbrRoundFlip` shows it holds on every honest run from a true statement. -/
@[expose] def NoRbrRoundFlip {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (tr : List (M₀ × C₀)) : Prop :=
  ∀ (pref : List (M₀ × C₀)) (mc : M₀ × C₀) (suf : List (M₀ × C₀)),
    tr = pref ++ mc :: suf →
    Live (pref ++ [mc]) →
    Live pref

theorem noRbrRoundFlip_nil {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop) :
    NoRbrRoundFlip Live [] := by
  intro pref mc suf hEq _
  cases pref <;> cases hEq

/-- One more round keeps a transcript flip-free exactly when the new round is not itself a
dead-to-live flip. -/
theorem noRbrRoundFlip_snoc {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (p : List (M₀ × C₀)) (mc : M₀ × C₀)
    (hPrev : NoRbrRoundFlip Live p)
    (hStep : Live (p ++ [mc]) → Live p) :
    NoRbrRoundFlip Live (p ++ [mc]) := by
  intro pref x suf hEq hLive
  rcases List.append_eq_append_iff.mp hEq with ⟨a', hPref, hTail⟩ | ⟨c', hP, hTail⟩
  · cases a' with
    | nil =>
      rw [List.append_nil] at hPref
      rw [List.nil_append] at hTail
      injection hTail with hmc _
      subst hPref
      subst hmc
      exact hStep hLive
    | cons y a'' =>
      rw [List.cons_append] at hTail
      injection hTail with _ hNil
      cases a'' <;> cases hNil
  · cases c' with
    | nil =>
      rw [List.append_nil] at hP
      rw [List.nil_append] at hTail
      injection hTail with hx _
      subst hP
      subst hx
      exact hStep hLive
    | cons y c'' =>
      rw [List.cons_append] at hTail
      injection hTail with hx _
      subst hx
      exact hPrev pref x c'' hP hLive

/-- On a flip-free transcript that ends live, every prefix is live. -/
theorem live_prefix_of_noRbrRoundFlip {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (tr : List (M₀ × C₀))
    (hNoFlip : NoRbrRoundFlip Live tr)
    (hEnd : Live tr) :
    ∀ (pref suf : List (M₀ × C₀)), tr = pref ++ suf → Live pref := by
  have aux : ∀ (pref suf : List (M₀ × C₀)),
      tr = pref ++ suf → Live (pref ++ suf) → Live pref := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro _ hL
      simpa only [List.append_nil] using hL
    | cons mc rest ih =>
      intro hEq hL
      have hStep : Live (pref ++ [mc]) :=
        ih (pref ++ [mc])
          (by simpa only [List.append_assoc, List.singleton_append] using hEq)
          (by simpa only [List.append_assoc, List.singleton_append] using hL)
      exact hNoFlip pref mc rest hEq hStep
  intro pref suf hEq
  exact aux pref suf hEq (hEq ▸ hEnd)

theorem live_nil_of_noRbrRoundFlip {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (tr : List (M₀ × C₀))
    (hNoFlip : NoRbrRoundFlip Live tr)
    (hEnd : Live tr) :
    Live [] :=
  live_prefix_of_noRbrRoundFlip Live tr hNoFlip hEnd [] tr (List.nil_append tr).symm

/-- Converse of `live_prefix_of_noRbrRoundFlip`: a transcript all of whose prefixes are live has
no flip. -/
theorem noRbrRoundFlip_of_prefixes_live {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (tr : List (M₀ × C₀))
    (hAll : ∀ (pref suf : List (M₀ × C₀)), tr = pref ++ suf → Live pref) :
    NoRbrRoundFlip Live tr :=
  fun pref mc suf hEq _ => hAll pref (mc :: suf) hEq

/-- Left-to-right scan for a dead-to-live flip in `suf`, read after the prefix `pref`. -/
@[expose] def rbrFlipFreeFrom {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    [DecidablePred Live] : List (M₀ × C₀) → List (M₀ × C₀) → Bool
  | _, [] => true
  | pref, mc :: suf =>
    (!decide (Live (pref ++ [mc])) || decide (Live pref)) &&
      rbrFlipFreeFrom Live (pref ++ [mc]) suf

theorem rbrFlipFreeFrom_sound {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    [DecidablePred Live] :
    (suf pref : List (M₀ × C₀)) → NoRbrRoundFlip Live pref →
    rbrFlipFreeFrom Live pref suf = true → NoRbrRoundFlip Live (pref ++ suf)
  | [], pref, h, _ => by rw [List.append_nil]; exact h
  | mc :: suf, pref, h, hScan => by
    simp only [rbrFlipFreeFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hScan
    have hStep : Live (pref ++ [mc]) → Live pref :=
      fun hl => hScan.1.elim (fun hn => absurd hl hn) id
    have hRec := rbrFlipFreeFrom_sound Live suf (pref ++ [mc])
      (noRbrRoundFlip_snoc Live pref mc h hStep) hScan.2
    simpa only [List.append_assoc, List.singleton_append] using hRec

theorem rbrFlipFreeFrom_complete {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    [DecidablePred Live] :
    (suf pref : List (M₀ × C₀)) → NoRbrRoundFlip Live (pref ++ suf) →
    rbrFlipFreeFrom Live pref suf = true
  | [], _, _ => rfl
  | mc :: suf, pref, h => by
    have hStep : Live (pref ++ [mc]) → Live pref := h pref mc suf rfl
    have hRec := rbrFlipFreeFrom_complete Live suf (pref ++ [mc])
      (by simpa only [List.append_assoc, List.singleton_append] using h)
    simp only [rbrFlipFreeFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨?_, hRec⟩
    by_cases hl : Live (pref ++ [mc])
    · exact Or.inr (hStep hl)
    · exact Or.inl hl

instance decidableNoRbrRoundFlip {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    [DecidablePred Live] (tr : List (M₀ × C₀)) : Decidable (NoRbrRoundFlip Live tr) :=
  decidable_of_iff (rbrFlipFreeFrom Live [] tr = true)
    ⟨fun h => by
        simpa only [List.nil_append] using
          rbrFlipFreeFrom_sound Live tr [] (noRbrRoundFlip_nil Live) h,
     fun h => rbrFlipFreeFrom_complete Live tr [] (by simpa only [List.nil_append] using h)⟩

theorem noRbrRoundFlip_congr {C₀ M₀ : Type} (Live Live' : List (M₀ × C₀) → Prop)
    (h : ∀ p, Live p ↔ Live' p) (tr : List (M₀ × C₀))
    (hNo : NoRbrRoundFlip Live tr) : NoRbrRoundFlip Live' tr :=
  fun pref mc suf hEq hL => (h pref).mp (hNo pref mc suf hEq ((h _).mpr hL))

/-- The scan run on a Boolean liveness test. Closed instances use this with a test whose body the
kernel can evaluate, so that they do not depend on how an equality instance was derived. -/
theorem noRbrRoundFlip_of_boolScan {C₀ M₀ : Type} (Live : List (M₀ × C₀) → Prop)
    (liveB : List (M₀ × C₀) → Bool) (hB : ∀ p, liveB p = true ↔ Live p)
    (tr : List (M₀ × C₀))
    (hScan : rbrFlipFreeFrom (fun p => liveB p = true) [] tr = true) :
    NoRbrRoundFlip Live tr :=
  noRbrRoundFlip_congr _ _ hB tr (by
    simpa only [List.nil_append] using
      rbrFlipFreeFrom_sound (fun p => liveB p = true) tr [] (noRbrRoundFlip_nil _) hScan)

/-- Count of challenge tapes with a dead-to-live flip. For any sender, adaptive or not, and any
test `viol` that is true only on transcripts with a flip, the tapes passing `viol` number at most
`sumBadCard bad N / |coins|` of all tapes. `Live` need not be decidable. The per-round hypothesis
`flips` is the one `adaptive_tape_bound` takes: from a dead prefix, at most `bad` coins lead to a
live extension. -/
theorem noRbrRoundFlip_violation_tapes_le {C₀ M₀ : Type} (N : Nat) (bad : Nat → Nat)
    (Live : List (M₀ × C₀) → Prop) (send : List (M₀ × C₀) → M₀)
    (coins : List C₀) (viol : List (M₀ × C₀) → Bool)
    (hViol : ∀ p, p.length = N → viol p = true → ¬ NoRbrRoundFlip Live p)
    (flips : ∀ p, p.length < N → ¬ Live p → ∀ test : C₀ → Bool,
      (∀ c, test c = true → ¬¬ Live (p ++ [(send p, c)])) →
      (coins.filter test).length ≤ bad p.length) :
    ((coinDraws coins N).filter (fun cs => viol (play send cs))).length * coins.length ≤
      Aurora.Proof.BridgeCut.sumBadCard bad N * (coinDraws coins N).length := by
  have hBad : (fun j => bad (([] : List (M₀ × C₀)).length + j)) = bad :=
    funext fun j => by rw [List.length_nil, Nat.zero_add]
  have key := adaptive_tape_bound N bad (fun p => ¬ NoRbrRoundFlip Live p) send coins viol
    hViol
    (by
      intro p lt dead test good
      cases hF : coins.filter test with
      | nil => exact Nat.zero_le _
      | cons c₀ rest =>
        rw [← hF]
        have hc₀ : test c₀ = true :=
          (List.mem_filter.mp (by rw [hF]; exact List.mem_cons_self)).2
        have notStep : ∀ c, test c = true → ¬ (Live (p ++ [(send p, c)]) → Live p) := by
          intro c hc hImp
          exact dead (fun hNo => good c hc (fun hn => hn (noRbrRoundFlip_snoc Live p _ hNo hImp)))
        have deadP : ¬ Live p := fun hl => notStep c₀ hc₀ (fun _ => hl)
        exact flips p lt deadP test (fun c hc hn => notStep c hc (fun hl => absurd hl hn)))
    N [] (Nat.zero_add N) (fun h => h (noRbrRoundFlip_nil Live))
  rw [hBad] at key
  exact key

/-- The flip-tape bound for any round-by-round ghost: the clean event `NoRbrRoundFlip` fails on
at most `sumBadCard ghost.badCard r.N / |coins|` of the challenge tapes, whatever the sender. -/
theorem rbrGhost_flip_tapes_le {Coin Msg : Type} [DecidableEq Coin] {P Q : PresObj}
    {r : Recv Coin Msg P.Stmt Q.Stmt} (ghost : RbrGhost P Q r) (a : P.Stmt)
    (send : List (Msg × Coin) → Msg) (coins : List Coin) (nd : coins.Nodup)
    (viol : List (Msg × Coin) → Bool)
    (hViol : ∀ p, p.length = r.N → viol p = true → ¬ NoRbrRoundFlip (ghost.Live a) p) :
    ((coinDraws coins r.N).filter (fun cs => viol (play send cs))).length * coins.length ≤
      Aurora.Proof.BridgeCut.sumBadCard ghost.badCard r.N * (coinDraws coins r.N).length :=
  noRbrRoundFlip_violation_tapes_le r.N ghost.badCard (ghost.Live a) send coins viol hViol
    (fun p lt dead test good =>
      ghost.flip_bound a p (send p) lt dead (coins.filter test)
        ((nodup_iff _).mpr (nd.filter _)) (fun x hx => good x (List.mem_filter.mp hx).2))

instance holoFoldLiveDecidable {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu)) (s : R) :
    DecidablePred ((holoFold_rbrGhost C dom vk M claims).Live s) :=
  fun p => inferInstanceAs (Decidable
    (residual C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) p = claim C s p))

/-- For the `2 * nu`-round structure fold, a dead-to-live flip occurs on at most
`4 * nu / |coins|` of the challenge tapes, for every adaptive sender and every claim list. -/
theorem holoFold_rbrFlip_tapes_le {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (send : Transcript R → R × R) (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins (nu + nu)).filter (fun cs =>
      decide (¬ NoRbrRoundFlip
        ((holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims))
        (play send cs)))).length * coins.length ≤
      4 * nu * (coinDraws coins (nu + nu)).length := by
  have h : ((coinDraws coins (nu + nu)).filter (fun cs =>
      decide (¬ NoRbrRoundFlip
        ((holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims))
        (play send cs)))).length * coins.length ≤
      Aurora.Proof.BridgeCut.sumBadCard (holoFold_rbrGhost C dom vk M claims).badCard (nu + nu) *
        (coinDraws coins (nu + nu)).length :=
    rbrGhost_flip_tapes_le (holoFold_rbrGhost C dom vk M claims) (holoBatchTarget C vk claims)
      send coins nd
      (fun tr => decide (¬ NoRbrRoundFlip
        ((holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims)) tr))
      (fun _ _ hv => of_decide_eq_true hv)
  rw [holoFold_sumBadCard] at h
  exact h

/-- The honest product-sumcheck prover keeps a live prefix live and never flips, from any live
flip-free prefix and for any continuation of the challenge tape. -/
theorem honest_playFrom_noRbrRoundFlip {R : Type} (C : CommRingModel R) {m : Nat}
    (f g : Table R m) (s₀ : R) :
    (cs : List R) → (p : Transcript R) → p.length + cs.length ≤ m →
    residual C f g p = claim C s₀ p →
    NoRbrRoundFlip (fun q => residual C f g q = claim C s₀ q) p →
    residual C f g (playFrom (honest C f g) p cs) = claim C s₀ (playFrom (honest C f g) p cs) ∧
    NoRbrRoundFlip (fun q => residual C f g q = claim C s₀ q) (playFrom (honest C f g) p cs)
  | [], p, _, hInv, hNo => by rw [playFrom_nil]; exact ⟨hInv, hNo⟩
  | x :: cs, p, hLen, hInv, hNo => by
    rw [playFrom_cons]
    have lt : p.length < m := by
      rw [List.length_cons] at hLen
      omega
    have hNext : residual C f g (p ++ [(honest C f g p, x)]) =
        claim C s₀ (p ++ [(honest C f g p, x)]) := by
      rw [claim_append, ← hInv]
      exact (honest_next C f g p lt x).symm
    refine honest_playFrom_noRbrRoundFlip C f g s₀ cs (p ++ [(honest C f g p, x)]) ?_ hNext
      (noRbrRoundFlip_snoc _ p _ hNo (fun _ => hInv))
    rw [List.length_append, List.length_singleton]
    rw [List.length_cons] at hLen
    omega

/-- Honest structure folding of valid claims is flip-free on every challenge tape. -/
theorem holoFold_honest_noRbrRoundFlip {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (hValid : ∀ rcl ∈ claims, rcl.2.vk = vk → rcl.2.Holds C M)
    (cs : List R) (hLen : cs.length ≤ nu + nu) :
    NoRbrRoundFlip ((holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims))
      (proveHoloFold C vk M claims cs).1 :=
  (honest_playFrom_noRbrRoundFlip C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims)
    (holoBatchTarget C vk claims) cs [] (by rw [List.length_nil, Nat.zero_add]; exact hLen)
    (by rw [residual]; exact holoBatchTarget_eq_productSum C vk M claims hValid)
    (noRbrRoundFlip_nil _)).2

/-- Exact 2-claim batched product-sum and target evaluation without validity assumptions. -/
theorem holoTwoClaim_productSum_eq {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu) (rho : R)
    (hVk₁ : cl₁.vk = vk) (hVk₂ : cl₂.vk = vk) :
    productSum C (flattenHoloMatrix M)
      (holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)]) =
      C.add (mle2 C M cl₁.alpha cl₁.beta) (C.mul rho (mle2 C M cl₂.alpha cl₂.beta)) ∧
    holoBatchTarget C vk [(C.one, cl₁), (rho, cl₂)] =
      C.add cl₁.gamma (C.mul rho cl₂.gamma) := by
  have b₁ : hash256EqB cl₁.vk vk = true := (hash256EqB_eq_true_iff _ _).mpr hVk₁
  have b₂ : hash256EqB cl₂.vk vk = true := (hash256EqB_eq_true_iff _ _).mpr hVk₂
  refine ⟨?_, ?_⟩
  · change cubeSum1 C (fun y => C.mul (flattenHoloMatrix M y)
      (holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] y)) = _
    have hW : ∀ y, holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] y =
        C.add (eqBasis C (packPairVec cl₁.alpha cl₁.beta) y)
              (C.mul rho (eqBasis C (packPairVec cl₂.alpha cl₂.beta) y)) := by
      intro y
      dsimp only [holoBatchEqWeight]
      rw [b₁, b₂]
      simp only [↓reduceIte, C.one_mul, C.add_zero]
    have hSplit :
        (fun y => C.mul (flattenHoloMatrix M y)
          (holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] y)) =
        (fun y => C.add
          (C.mul (eqBasis C (packPairVec cl₁.alpha cl₁.beta) y) (flattenHoloMatrix M y))
          (C.mul rho (C.mul (eqBasis C (packPairVec cl₂.alpha cl₂.beta) y) (flattenHoloMatrix M y)))) := by
      funext y
      rw [hW y, C.left_distrib, C.mul_comm (flattenHoloMatrix M y) (eqBasis C _ y),
          ← C.mul_assoc, C.mul_comm (flattenHoloMatrix M y) rho,
          C.mul_assoc rho, C.mul_comm (flattenHoloMatrix M y)]
    rw [hSplit, cube_add, ← mul_cubeSum1, ← mle_eq_cubeSum1, ← mle_eq_cubeSum1]
    rfl
  · dsimp only [holoBatchTarget]
    rw [b₁, b₂]
    simp only [↓reduceIte, C.one_mul, C.add_zero]

/-- Good linear-combiner challenge condition for 2-claim $\Pi_{\text{GBF2}}$ folding (`≤ 1` bad `rho`!). -/
@[expose] def GoodHoloRho {R : Type} {nu : Nat} (C : CommRingModel R)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu) (rho : R) : Prop :=
  C.add (mle2 C M cl₁.alpha cl₁.beta) (C.mul rho (mle2 C M cl₂.alpha cl₂.beta)) =
    C.add cl₁.gamma (C.mul rho cl₂.gamma) →
  cl₁.Holds C M ∧ cl₂.Holds C M

/-- **At Most `1` Bad Linear-Combiner `rho` (`holoTwoClaim_bad_rho_le_one`):**
Over any cancellative `CommRingModel R` (`dom : Cancel C`), if `¬ (cl₁.Holds C M ∧ cl₂.Holds C M)`,
at most **`1`** challenge `rho` in any duplicate-free pool `coins` can make the batched initial sum
collide with `holoBatchTarget`! -/
theorem holoTwoClaim_bad_rho_le_one {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu)
    (hInvalid : ¬ (cl₁.Holds C M ∧ cl₂.Holds C M))
    (coins : List R) (nd : coins.Nodup) :
    (coins.filter fun rho =>
      decide (C.add (mle2 C M cl₁.alpha cl₁.beta) (C.mul rho (mle2 C M cl₂.alpha cl₂.beta)) =
        C.add cl₁.gamma (C.mul rho cl₂.gamma))).length ≤ 1 := by
  let m₁ := mle2 C M cl₁.alpha cl₁.beta
  let m₂ := mle2 C M cl₂.alpha cl₂.beta
  let p : R → R := fun x => C.add m₁ (C.mul m₂ x)
  let q : R → R := fun x => C.add cl₁.gamma (C.mul cl₂.gamma x)
  have hp : DegreeAtMost C 1 p := ⟨m₁, fun _ => m₂, fun _ _ => rfl, fun _ => rfl⟩
  have hq : DegreeAtMost C 1 q := ⟨cl₁.gamma, fun _ => cl₂.gamma, fun _ _ => rfl, fun _ => rfl⟩
  have hNe : p ≠ q := by
    intro hEq
    have h0 := congrFun hEq C.zero
    dsimp only [p, q] at h0
    rw [C.mul_zero, C.mul_zero, C.add_zero, C.add_zero] at h0
    have h1 := congrFun hEq C.one
    dsimp only [p, q] at h1
    rw [C.mul_one, C.mul_one, h0] at h1
    have h1' : m₂ = cl₂.gamma := by
      have eq := congrArg (C.add (C.neg cl₁.gamma)) h1
      rwa [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at eq
    exact hInvalid ⟨h0, h1'⟩
  refine agreement_le C dom hp hq hNe _ (nd.filter _) ?_
  intro x hx
  have hDec := of_decide_eq_true (List.mem_filter.mp hx).2
  dsimp only [p, q]
  rw [C.mul_comm m₂ x, C.mul_comm cl₂.gamma x]
  exact hDec

instance goodHoloRhoDecidable {R : Type} [DecidableEq R] {nu : Nat} (C : CommRingModel R)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu) (rho : R) : Decidable (GoodHoloRho C M cl₁ cl₂ rho) := by
  unfold GoodHoloRho
  exact inferInstance

/-- `GoodHoloRho` fails for at most one combiner `rho` in any duplicate-free pool, whether or not
the two claims hold. -/
theorem holoTwoClaim_notGoodRho_le_one {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu)
    (coins : List R) (nd : coins.Nodup) :
    (coins.filter fun rho => decide (¬ GoodHoloRho C M cl₁ cl₂ rho)).length ≤ 1 := by
  by_cases hBoth : cl₁.Holds C M ∧ cl₂.Holds C M
  · have hNone : (coins.filter fun rho => decide (¬ GoodHoloRho C M cl₁ cl₂ rho)) = [] :=
      List.filter_eq_nil_iff.mpr fun rho _ hBad => of_decide_eq_true hBad (fun _ => hBoth)
    rw [hNone]
    exact Nat.zero_le 1
  · refine Nat.le_trans ?_ (holoTwoClaim_bad_rho_le_one C dom M cl₁ cl₂ hBoth coins nd)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    intro rho _ hBad
    apply decide_eq_true
    apply Decidable.byContradiction
    intro hNe
    exact of_decide_eq_true hBad (fun hEq => absurd hEq hNe)

/-- **End-to-End Converse Knowledge/Soundness Reduction for `foldHoloStructureClaims`
(`foldHoloStructureClaims_converse_sound`):**
Whenever `foldHoloStructureClaims C vk claims tr gamma' = some out` AND the single folded output
claim holds at the decider (`out.claim.Holds C M`):
1. `out.claim.vk = vk`, `out.eqWeight ≠ C.zero`, and `tr.length = nu + nu`;
2. Terminal sumcheck liveness `(holoFold_rbrGhost C dom vk M claims).Live (holoBatchTarget C vk claims) tr`
   and `checkProduct` hold unconditionally;
3. Walking backward across the `2 * nu` sumcheck rounds: if `tr` had no dead-to-live round flip
   (`NoRbrRoundFlip`, violated by `≤ 2` coins per round, `4 * nu` total), then
   `productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) = holoBatchTarget C vk claims`;
4. Specializing to `claims = [(C.one, cl₁), (rho, cl₂)]` with `cl₁.vk = vk`, `cl₂.vk = vk`, and
   `GoodHoloRho C M cl₁ cl₂ rho` (`≤ 1` bad `rho`), **both input claims `cl₁.Holds C M` and
   `cl₂.Holds C M` hold**! -/
theorem foldHoloStructureClaims_converse_sound {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (tr : Transcript R) (gamma' : R) (out : FoldedHoloClaim R nu)
    (hOk : foldHoloStructureClaims C vk claims tr gamma' = some out)
    (hOutHolds : out.claim.Holds C M) :
    let ghost := holoFold_rbrGhost C dom vk M claims
    let target := holoBatchTarget C vk claims
    let z := point C (m := nu + nu) tr
    (out.claim.vk = vk ∧ out.eqWeight ≠ C.zero ∧ tr.length = nu + nu) ∧
    ghost.Live target tr ∧
    checkProduct C target (holoBatchEqFast C vk claims) tr (mle C (flattenHoloMatrix M) z) = true ∧
    (NoRbrRoundFlip (ghost.Live target) tr →
      productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) = target) ∧
    (∀ (cl₁ cl₂ : HoloStructureClaim R nu) (rho : R),
      claims = [(C.one, cl₁), (rho, cl₂)] →
      cl₁.vk = vk → cl₂.vk = vk →
      NoRbrRoundFlip (ghost.Live target) tr →
      GoodHoloRho C M cl₁ cl₂ rho →
      cl₁.Holds C M ∧ cl₂.Holds C M) := by
  intro ghost target z
  obtain ⟨hLen, hClaim, hW, hTerm, hWNe, hMul⟩ :=
    foldHoloStructureClaims_spec C vk claims tr gamma' out hOk
  rw [hClaim] at hOutHolds
  change mle2 C M (splitHoloAlpha z) (splitHoloBeta z) = gamma' at hOutHolds
  have hMleEq : mle C (flattenHoloMatrix M) z = gamma' :=
    (mle_flattenHoloMatrix C M z).trans hOutHolds
  have hProdCheckEq :
      C.mul (mle C (flattenHoloMatrix M) z) (holoBatchEqFast C vk claims z) =
        claim C target tr := by
    rw [hMleEq, ← hW, hMul, hTerm]
  have hLiveEnd : ghost.Live target tr := by
    change residual C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) tr =
      claim C target tr
    rw [residual_final C _ _ tr hLen, ← holoBatchEqFast_eq_mle C vk claims z]
    exact hProdCheckEq
  have hCheck :
      checkProduct C target (holoBatchEqFast C vk claims) tr (mle C (flattenHoloMatrix M) z) = true :=
    decide_eq_true ⟨hLen, hProdCheckEq⟩
  have hBack : NoRbrRoundFlip (ghost.Live target) tr →
      productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) = target := by
    intro hNoFlip
    have hNil : ghost.Live target [] :=
      live_nil_of_noRbrRoundFlip (ghost.Live target) tr hNoFlip hLiveEnd
    change residual C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) [] = target at hNil
    rwa [residual] at hNil
  refine ⟨⟨by rw [hClaim], hWNe, hLen⟩, hLiveEnd, hCheck, hBack, ?_⟩
  intro cl₁ cl₂ rho hClaimsEq hVk₁ hVk₂ hNoFlip hGoodRho
  have hInit := hBack hNoFlip
  subst hClaimsEq
  obtain ⟨hPS, hBT⟩ := holoTwoClaim_productSum_eq C vk M cl₁ cl₂ rho hVk₁ hVk₂
  rw [hPS] at hInit
  dsimp only [target] at hInit
  rw [hBT] at hInit
  exact hGoodRho hInit

/-- **Adaptive Multi-Round RBR Tape Soundness Bound (`foldHoloStructureClaims_adaptive_rbr_bound`):**
Whenever `productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) ≠ holoBatchTarget C vk claims`,
for **any** adaptive prover `(send, gammaFn)` and duplicate-free challenge pool `coins`, the fraction
of `2 * nu`-round challenge tapes on which `foldHoloStructureClaims` returns `some out` with
`out.claim.Holds C M` is at most `(4 * nu) / |coins|`. -/
theorem foldHoloStructureClaims_adaptive_rbr_bound {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (claims : List (R × HoloStructureClaim R nu))
    (hWrong : productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims) ≠
      holoBatchTarget C vk claims)
    (send : Transcript R → R × R)
    (gammaFn : Transcript R → R)
    (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins (nu + nu)).filter (fun cs =>
      let tr := play send cs
      match foldHoloStructureClaims C vk claims tr (gammaFn tr) with
      | none => false
      | some out => decide (out.claim.Holds C M))).length * coins.length ≤
      4 * nu * (coinDraws coins (nu + nu)).length := by
  have hSub :
      ((coinDraws coins (nu + nu)).filter (fun cs =>
        let tr := play send cs
        match foldHoloStructureClaims C vk claims tr (gammaFn tr) with
        | none => false
        | some out => decide (out.claim.Holds C M))).length ≤
      ((coinDraws coins (nu + nu)).filter (fun cs =>
        checkProduct C (holoBatchTarget C vk claims) (holoBatchEqFast C vk claims)
          (play send cs)
          (mle C (flattenHoloMatrix M) (point C (m := nu + nu) (play send cs))))).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    intro cs _ hAcc
    dsimp only at hAcc
    cases hFold : foldHoloStructureClaims C vk claims (play send cs) (gammaFn (play send cs)) with
    | none => rw [hFold] at hAcc; cases hAcc
    | some out =>
      rw [hFold] at hAcc
      exact (foldHoloStructureClaims_converse_sound C dom vk M claims
        (play send cs) (gammaFn (play send cs)) out hFold (of_decide_eq_true hAcc)).2.2.1
  have hJagged := jaggedPcs_sumcheck_sound C dom
    (flattenHoloMatrix M) (holoBatchEqWeight C vk claims)
    (holoBatchEqFast C vk claims) (holoBatchEqFast_eq_mle C vk claims)
    (holoBatchTarget C vk claims) hWrong send coins nd
  have h4 : 2 * (nu + nu) = 4 * nu := by omega
  rw [h4] at hJagged
  exact Nat.le_trans (Nat.mul_le_mul_right coins.length hSub) hJagged

/-- The event a cheating prover is after in a two-claim fold. The tape is the combiner `rho`
followed by the `2 * nu` sumcheck challenges; the prover's round messages and terminal evaluation
may depend on `rho` and on every earlier challenge. The event is: the fold accepts and its single
output claim is true of `M`. -/
@[expose] def holoTwoClaimAdversaryWins {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu)
    (send : R → Transcript R → R × R) (gammaFn : R → Transcript R → R) : List R → Bool
  | [] => false
  | rho :: cs =>
    match foldHoloStructureClaims C vk [(C.one, cl₁), (rho, cl₂)] (play (send rho) cs)
        (gammaFn rho (play (send rho) cs)) with
    | none => false
    | some out => decide (out.claim.Holds C M)

/-- Public-coin soundness of one two-claim structure fold, with the combiner drawn by the
verifier. If the two input claims do not both hold of `M`, then for every prover strategy the
tapes `rho :: cs` on which the fold accepts with a true output claim are at most
`(4 * nu + 1) / |coins|` of all tapes: one combiner at which the batched sum collides
(`holoTwoClaim_bad_rho_le_one`), and `4 * nu / |coins|` of the sumcheck tapes at every other
combiner (`foldHoloStructureClaims_adaptive_rbr_bound`). -/
theorem holoTwoClaim_fold_soundness_tapes_le {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (vk : Hash256)
    (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (cl₁ cl₂ : HoloStructureClaim R nu)
    (hVk₁ : cl₁.vk = vk) (hVk₂ : cl₂.vk = vk)
    (hInvalid : ¬ (cl₁.Holds C M ∧ cl₂.Holds C M))
    (send : R → Transcript R → R × R) (gammaFn : R → Transcript R → R)
    (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins (nu + nu + 1)).filter
      (holoTwoClaimAdversaryWins C vk M cl₁ cl₂ send gammaFn)).length * coins.length ≤
      (4 * nu + 1) * (coinDraws coins (nu + nu + 1)).length := by
  let d := coinDraws coins (nu + nu)
  let test := holoTwoClaimAdversaryWins C vk M cl₁ cl₂ send gammaFn
  have hCheap : ∀ rho,
      ¬ (C.add (mle2 C M cl₁.alpha cl₁.beta) (C.mul rho (mle2 C M cl₂.alpha cl₂.beta)) =
          C.add cl₁.gamma (C.mul rho cl₂.gamma)) →
      (d.filter fun cs => test (rho :: cs)).length * coins.length ≤ 4 * nu * d.length := by
    intro rho hNe
    obtain ⟨hPS, hBT⟩ := holoTwoClaim_productSum_eq C vk M cl₁ cl₂ rho hVk₁ hVk₂
    exact foldHoloStructureClaims_adaptive_rbr_bound C dom vk M [(C.one, cl₁), (rho, cl₂)]
      (by rw [hPS, hBT]; exact hNe) (send rho) (gammaFn rho) coins nd
  have hExp : (coins.filter (fun c => decide (4 * nu * d.length <
      (d.filter fun cs => test (c :: cs)).length * coins.length))).length ≤ 1 := by
    refine Nat.le_trans ?_ (holoTwoClaim_bad_rho_le_one C dom M cl₁ cl₂ hInvalid coins nd)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    intro rho _ hE
    apply decide_eq_true
    apply Decidable.byContradiction
    intro hNe
    exact Nat.not_lt_of_ge (hCheap rho hNe) (of_decide_eq_true hE)
  have hCount := coinDraws_first_coin_count coins (nu + nu) test (4 * nu * d.length)
  rw [length_coinDraws_succ]
  refine Nat.le_trans hCount ?_
  have h1 := Nat.mul_le_mul_right (coins.length * d.length) hExp
  rw [Nat.one_mul] at h1
  have h2 : coins.length * (4 * nu * d.length) = 4 * nu * (coins.length * d.length) :=
    Nat.mul_left_comm _ _ _
  rw [h2, Nat.add_mul, Nat.one_mul, Nat.add_comm (4 * nu * (coins.length * d.length))]
  exact Nat.add_le_add_right h1 _

/-- Prefix predicate for multilinear Schwartz–Zippel: `true` iff the partially evaluated table
after binding `p`'s challenge coordinates is identically `C.zero`. -/
@[expose] def tableAllZeroPrefix {R : Type} (C : CommRingModel R) :
    {n : Nat} → Table R n → Transcript R → Prop
  | _, g, [] => ∀ y, g y = C.zero
  | 0, g, _ :: _ => ∀ y, g y = C.zero
  | _ + 1, g, mc :: p => tableAllZeroPrefix C (bindFirst C g mc.2) p

private theorem consFin_head_tail {n : Nat} (z : Fin (n + 1) → Bool) :
    consFin (headFin z) (tailFin z) = z := by
  funext ⟨i, hi⟩
  cases i <;> rfl

private theorem tableAllZeroPrefix_final {R : Type} (C : CommRingModel R) :
    {n : Nat} → (g : Table R n) → (p : Transcript R) → (len : p.length = n) →
    mle C g (point C p) = C.zero → tableAllZeroPrefix C g p
  | 0, g, p, len, hMle => by
    have hp : p = [] := List.length_eq_zero_iff.mp len
    subst hp
    intro y
    have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hy
    rw [mle_eq_cubeSum1, cubeSum1, eqBasis, C.one_mul] at hMle
    exact hMle
  | m + 1, g, p, len, hMle => by
    cases p with
    | nil => cases len
    | cons mc rest =>
      have hPt : point C (m := m + 1) (mc :: rest) = consFin mc.2 (point C rest) := by
        funext ⟨i, _⟩
        simp only [point, List.getElem?_toArray]
        cases i <;> rfl
      rw [hPt, ← mle_bindFirst C g mc.2 (point C rest)] at hMle
      exact tableAllZeroPrefix_final C (bindFirst C g mc.2) rest (Nat.succ.inj len) hMle

private theorem tableAllZeroPrefix_flip_le_one {R : Type} [DecidableEq R]
    (C : CommRingModel R) (dom : Cancel C) :
    {n : Nat} → (g : Table R n) → (p : Transcript R) → (lt : p.length < n) →
    (msg : R × R) → (¬ tableAllZeroPrefix C g p) →
    (xs : List R) → xs.Nodup →
    (∀ x ∈ xs, ¬¬ tableAllZeroPrefix C g (p ++ [(msg, x)])) →
    xs.length ≤ 1
  | 0, _, _, lt, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ lt)
  | m + 1, g, [], _, msg, hNotZero, xs, nd, hAll => by
    cases xs with
    | nil => exact Nat.zero_le 1
    | cons x₁ rest =>
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons x₂ _ =>
        exfalso
        have hNe : x₁ ≠ x₂ := fun hEq => (List.nodup_cons.mp nd).1 (hEq ▸ .head _)
        apply hNotZero
        intro z
        have hAt : ∀ y : Fin m → Bool, g (consFin false y) = C.zero ∧ g (consFin true y) = C.zero := by
          intro y
          have h1 : bindFirst C g x₁ y = C.zero :=
            Decidable.of_not_not fun hn => hAll x₁ (.head _) fun hz => by
              simp only [List.nil_append, tableAllZeroPrefix] at hz
              exact hn (hz y)
          have h2 : bindFirst C g x₂ y = C.zero :=
            Decidable.of_not_not fun hn => hAll x₂ (.tail _ (.head _)) fun hz => by
              simp only [List.nil_append, tableAllZeroPrefix] at hz
              exact hn (hz y)
          rw [affine C g x₁ y] at h1
          rw [affine C g x₂ y] at h2
          let q : R → R := fun x => C.add (g (consFin false y)) (C.mul (slope C g y) x)
          have hq : DegreeAtMost C 1 q :=
            ⟨g (consFin false y), fun _ => slope C g y, fun _ _ => rfl, fun _ => rfl⟩
          have hz0 : DegreeAtMost C 1 (fun _ => C.zero) :=
            ⟨C.zero, fun _ => C.zero, fun _ _ => rfl,
             fun _ => by rw [C.zero_mul, C.add_zero]⟩
          have hEqFn : q = fun _ => C.zero := by
            cases hDecFn : decide (g (consFin false y) = C.zero ∧ slope C g y = C.zero) with
            | true =>
              obtain ⟨hf0, hs0⟩ := of_decide_eq_true hDecFn
              funext x
              dsimp only [q]
              rw [hf0, hs0, C.zero_mul, C.add_zero]
            | false =>
              exfalso
              have hNeFn : q ≠ fun _ => C.zero := by
                intro e
                have e0 := congrFun e C.zero
                dsimp only [q] at e0
                rw [C.mul_zero, C.add_zero] at e0
                have e1 := congrFun e C.one
                dsimp only [q] at e1
                rw [e0, C.zero_add, C.mul_one] at e1
                exact of_decide_eq_false hDecFn ⟨e0, e1⟩
              have hNd2 : ([x₁, x₂] : List R).Nodup :=
                List.nodup_cons.mpr ⟨by simp [hNe], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
              have hLenLe := agreement_le C dom hq hz0 hNeFn [x₁, x₂] hNd2
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hTl
                  · exact h1
                  · rcases List.mem_singleton.mp hTl with rfl
                    exact h2)
              change 2 ≤ 1 at hLenLe
              exact absurd hLenLe (by decide)
          have hf0 : g (consFin false y) = C.zero := by
            have e0 := congrFun hEqFn C.zero
            dsimp only [q] at e0
            rwa [C.mul_zero, C.add_zero] at e0
          have hs0 : slope C g y = C.zero := by
            have e1 := congrFun hEqFn C.one
            dsimp only [q] at e1
            rwa [hf0, C.zero_add, C.mul_one] at e1
          have ht0 : g (consFin true y) = C.zero := by
            unfold slope Aurora.Prelude.CommRingModel.ringSub at hs0
            rw [hf0, C.neg_zero, C.add_zero] at hs0
            exact hs0
          exact ⟨hf0, ht0⟩
        rw [← consFin_head_tail z]
        cases headFin z with
        | false => exact (hAt (tailFin z)).1
        | true => exact (hAt (tailFin z)).2
  | m + 1, g, mc :: p, lt, msg, hNotZero, xs, nd, hAll =>
    tableAllZeroPrefix_flip_le_one C dom (bindFirst C g mc.2) p
      (Nat.lt_of_succ_lt_succ lt) msg hNotZero xs nd hAll

/-- **Multilinear Zero-Weight Root Bound (`holoBatchEqFast_zero_tapes_le`):**
Whenever `holoBatchEqWeight C vk claims` is not identically zero (`¬ ∀ xy, holoBatchEqWeight ... xy = 0`),
the fraction of `2 * nu`-round challenge tapes on which `wEq = holoBatchEqFast C vk claims z = 0`
is bounded by `(2 * nu) / |coins|`. -/
theorem holoBatchEqFast_zero_tapes_le {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C)
    (vk : Hash256) (claims : List (R × HoloStructureClaim R nu))
    (hNonZero : ¬ (∀ xy, holoBatchEqWeight C vk claims xy = C.zero))
    (send : Transcript R → R × R)
    (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins (nu + nu)).filter (fun cs =>
      decide (holoBatchEqFast C vk claims (point C (m := nu + nu) (play send cs)) = C.zero))).length *
      coins.length ≤ 2 * nu * (coinDraws coins (nu + nu)).length := by
  let g := holoBatchEqWeight C vk claims
  have h1 : Aurora.Proof.BridgeCut.sumBadCard (fun _ => 1) (nu + nu) = 2 * nu := by
    have aux : ∀ n : Nat, Aurora.Proof.BridgeCut.sumBadCard (fun _ => 1) n = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Aurora.Proof.BridgeCut.sumBadCard, ih]
    rw [aux (nu + nu)]
    omega
  rw [← h1]
  refine adaptive_tape_bound (nu + nu) (fun _ => 1) (tableAllZeroPrefix C g) send coins
    (fun p => decide (holoBatchEqFast C vk claims (point C (m := nu + nu) p) = C.zero))
    ?_ ?_ (nu + nu) [] (Nat.zero_add (nu + nu)) (by rw [tableAllZeroPrefix]; exact hNonZero)
  · intro p len hDec
    have hEq0 := of_decide_eq_true hDec
    rw [holoBatchEqFast_eq_mle C vk claims] at hEq0
    exact tableAllZeroPrefix_final C g p len hEq0
  · intro p lt dead test good
    exact tableAllZeroPrefix_flip_le_one C dom g p lt (send p) dead (coins.filter test)
      (nd.filter test) (fun c hc => good c (List.mem_filter.mp hc).2)

private theorem cubeSum1_eqBasis_eq_one {R : Type} (C : CommRingModel R) :
    {m : Nat} → (p : Fin m → R) → cubeSum1 C (fun x => eqBasis C p x) = C.one
  | 0, _ => rfl
  | n + 1, p => by
    rw [cubeSum1]
    have hBranch : ∀ b : Bool,
        cubeSum1 C (fun y => eqBasis C p (consFin b y)) =
          C.mul (C.eq1 (headFin p) b) (cubeSum1 C (fun y => eqBasis C (tailFin p) y)) := by
      intro b
      rw [mul_cubeSum1]
      rfl
    rw [hBranch false, hBranch true, cubeSum1_eqBasis_eq_one C (tailFin p),
        C.mul_one, C.mul_one]
    dsimp only [Aurora.Prelude.CommRingModel.eq1]
    rw [C.add_assoc, C.add_left_neg, C.add_zero]

/-- Whenever `1 + rho ≠ 0` (`rho ≠ -1`), the 2-claim batching kernel `holoBatchEqWeight` has cube sum
`1 + rho ≠ 0` and is therefore **never** identically zero — even when `(α₁, β₁) = (α₂, β₂)`! -/
theorem holoTwoClaim_eqWeight_nonzero {R : Type} {nu : Nat} (C : CommRingModel R)
    (vk : Hash256) (cl₁ cl₂ : HoloStructureClaim R nu) (rho : R)
    (hVk₁ : cl₁.vk = vk) (hVk₂ : cl₂.vk = vk)
    (hSumNe : C.add C.one rho ≠ C.zero) :
    ¬ (∀ xy, holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] xy = C.zero) := by
  intro hAllZero
  have hZeroCube : ∀ n : Nat, cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
    intro n
    induction n with
    | zero => rfl
    | succ _ ih => simp only [cubeSum1, ih, C.add_zero]
  have h1 : cubeSum1 C (holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)]) = C.zero := by
    rw [show holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] = fun _ => C.zero from
      funext hAllZero]
    exact hZeroCube (nu + nu)
  have b₁ : hash256EqB cl₁.vk vk = true := (hash256EqB_eq_true_iff _ _).mpr hVk₁
  have b₂ : hash256EqB cl₂.vk vk = true := (hash256EqB_eq_true_iff _ _).mpr hVk₂
  have hW : holoBatchEqWeight C vk [(C.one, cl₁), (rho, cl₂)] =
      fun y => C.add (eqBasis C (packPairVec cl₁.alpha cl₁.beta) y)
                     (C.mul rho (eqBasis C (packPairVec cl₂.alpha cl₂.beta) y)) := by
    funext y
    dsimp only [holoBatchEqWeight]
    rw [b₁, b₂]
    simp only [↓reduceIte, C.one_mul, C.add_zero]
  rw [hW, cube_add, ← mul_cubeSum1, cubeSum1_eqBasis_eq_one, cubeSum1_eqBasis_eq_one,
      C.mul_one] at h1
  exact hSumNe h1

/-! ## 4. Closed Concrete Witnesses on `GF192Word` ($\mathbb{F}_{2^{192}}$) & `GF256Word` ($\mathbb{F}_{2^{256}}$) -/

theorem gf192_ne_zero_of_w0 {x : GF192Word} (h : (x.w0 != 0) = true) :
    x ≠ gf192RingModel.zero := by
  intro hEq
  rw [hEq] at h
  cases h

theorem gf256_ne_zero_of_w0 {x : GF256Word} (h : (x.w0 != 0) = true) :
    x ≠ gf256RingModel.zero := by
  intro hEq
  rw [hEq] at h
  cases h

/-- Limb-by-limb equality test on `GF192Word`. -/
@[expose] def gf192EqB (a b : GF192Word) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2)

theorem gf192EqB_eq_true_iff (a b : GF192Word) : gf192EqB a b = true ↔ a = b := by
  cases a; cases b
  simp only [gf192EqB, Bool.and_eq_true, beq_iff_eq, GF192Word.mk.injEq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩

/-- Closed 2-segment disjoint Mosaic layout in `{0,1}^3`:
- Segment 0: `numVars = 2`, `suffix = #[false]` (`4` rows at `{x ∥ [0]}`);
- Segment 1: `numVars = 1`, `suffix = #[false, true]` (`2` rows at `{x ∥ [0, 1]}`). -/
@[expose] def sampleMosaicLayout : MosaicSubcubeLayout where
  ambientVars := 3
  segments    := #[⟨2, #[false]⟩, ⟨1, #[false, true]⟩]

/-- Closed witness verifying `MosaicSubcubeLayout` zero-adapter lifting, multi-segment batching,
commitment-free $\Pi_{\text{GBF2}}$ structure folding, and duplicate-point zero-weight forgery
refusal instantiated on **`GF192Word`**! -/
theorem mosaic_and_holoFold_gf192_witness :
    let C := gf192RingModel
    let tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → GF192Word :=
      fun i v x =>
        if i = 0 then
          if h0 : 0 < v then (if x ⟨0, h0⟩ then ⟨7, 1, 0⟩ else ⟨3, 0, 0⟩) else C.zero
        else
          if h0 : 0 < v then (if x ⟨0, h0⟩ then ⟨11, 2, 0⟩ else ⟨5, 0, 0⟩) else C.zero
    let r0 : Array GF192Word := #[⟨2, 0, 0⟩, ⟨9, 0, 0⟩]
    let r1 : Array GF192Word := #[⟨4, 1, 0⟩]
    let vkA : Hash256 := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
    let M : (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ && y ⟨0, Nat.zero_lt_one⟩ then ⟨13, 3, 1⟩ else ⟨1, 0, 0⟩
    let a1 : Fin 1 → GF192Word := fun _ => ⟨2, 1, 0⟩
    let b1 : Fin 1 → GF192Word := fun _ => ⟨5, 0, 1⟩
    let a2 : Fin 1 → GF192Word := fun _ => ⟨9, 2, 0⟩
    let b2 : Fin 1 → GF192Word := fun _ => ⟨3, 1, 1⟩
    let cl1 : HoloStructureClaim GF192Word 1 := ⟨vkA, a1, b1, mle2 C M a1 b1⟩
    let cl2 : HoloStructureClaim GF192Word 1 := ⟨vkA, a2, b2, mle2 C M a2 b2⟩
    let forgedCl : HoloStructureClaim GF192Word 1 := ⟨vkA, a1, b1, ⟨999, 77, 13⟩⟩
    let batch : List (GF192Word × HoloStructureClaim GF192Word 1) :=
      [(⟨3, 0, 0⟩, cl1), (⟨7, 1, 0⟩, cl2)]
    let coins : List GF192Word := [⟨17, 1, 0⟩, ⟨29, 0, 1⟩]
    let (tr, g') := proveHoloFold C vkA M batch coins
    checkDisjointMosaic sampleMosaicLayout = true ∧
    mle C (packMosaicTable C sampleMosaicLayout tables)
      (liftMosaicEvalPoint C 3 ⟨2, #[false]⟩ r0) =
      mle C (tables 0 2) (vecOfArray C 2 r0) ∧
    mle C (packMosaicTable C sampleMosaicLayout tables)
      (liftMosaicEvalPoint C 3 ⟨1, #[false, true]⟩ r1) =
      mle C (tables 1 1) (vecOfArray C 1 r1) ∧
    (mosaic_batch_rbrGhost C Aurora.Exec.Circuit384.gf192_cancel sampleMosaicLayout
      (packMosaicTable C sampleMosaicLayout tables) []).badCard 0 = 2 ∧
    (holoFold_rbrGhost C Aurora.Exec.Circuit384.gf192_cancel vkA M batch).badCard 0 = 2 ∧
    foldHoloStructureClaims C vkA [(C.one, cl1), (C.one, forgedCl)] tr ⟨999, 77, 13⟩ = none ∧
    ∃ out, foldHoloStructureClaims C vkA batch tr g' = some out ∧
      out.claim.vk = vkA ∧ out.eqWeight ≠ C.zero ∧ out.claim.Holds C M := by
  intro C tables r0 r1 vkA M a1 b1 a2 b2 cl1 cl2 forgedCl batch coins
  have hDisj : checkDisjointMosaic sampleMosaicLayout = true := by decide
  have hLift0 := mosaic_subcube_lift_exact C sampleMosaicLayout hDisj tables 0 (by decide) r0 rfl
  have hLift1 := mosaic_subcube_lift_exact C sampleMosaicLayout hDisj tables 1 (by decide) r1 rfl
  have hRefused := foldHoloStructureClaims_gf192_duplicate_annihilation_refused
    vkA cl1 forgedCl rfl rfl rfl rfl
    (proveHoloFold C vkA M batch coins).1 ⟨999, 77, 13⟩
  have hFold := foldHoloStructureClaims_complete C vkA M batch
    (fun rcl hMem _ => by
      rcases List.mem_cons.mp hMem with rfl | hTl
      · rfl
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · rfl
        · cases hNil)
    coins rfl (gf192_ne_zero_of_w0 (by decide +kernel))
  exact ⟨hDisj, hLift0, hLift1, rfl, rfl, hRefused, hFold⟩

/-- Closed witness verifying `MosaicSubcubeLayout` zero-adapter lifting, `Cancel gf256RingModel`,
and commitment-free $\Pi_{\text{GBF2}}$ structure folding instantiated on **`GF256Word`**! -/
theorem mosaic_and_holoFold_gf256_witness :
    let C := gf256RingModel
    let tables : (i : Nat) → (v : Nat) → (Fin v → Bool) → GF256Word :=
      fun i v x =>
        if i = 0 then
          if h0 : 0 < v then (if x ⟨0, h0⟩ then ⟨7, 1, 0, 5⟩ else ⟨3, 0, 0, 1⟩) else C.zero
        else
          if h0 : 0 < v then (if x ⟨0, h0⟩ then ⟨11, 2, 1, 0⟩ else ⟨5, 0, 2, 0⟩) else C.zero
    let r0 : Array GF256Word := #[⟨2, 0, 1, 0⟩, ⟨9, 0, 0, 3⟩]
    let vkB : Hash256 := ⟨0xaaaa, 0xbbbb, 0xcccc, 0xdddd⟩
    let M : (Fin 1 → Bool) → (Fin 1 → Bool) → GF256Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ || y ⟨0, Nat.zero_lt_one⟩ then ⟨19, 4, 2, 1⟩ else ⟨2, 0, 0, 0⟩
    let a1 : Fin 1 → GF256Word := fun _ => ⟨6, 1, 0, 2⟩
    let b1 : Fin 1 → GF256Word := fun _ => ⟨15, 0, 3, 1⟩
    let a2 : Fin 1 → GF256Word := fun _ => ⟨8, 2, 1, 0⟩
    let b2 : Fin 1 → GF256Word := fun _ => ⟨4, 1, 1, 9⟩
    let cl1 : HoloStructureClaim GF256Word 1 := ⟨vkB, a1, b1, mle2 C M a1 b1⟩
    let cl2 : HoloStructureClaim GF256Word 1 := ⟨vkB, a2, b2, mle2 C M a2 b2⟩
    let batch : List (GF256Word × HoloStructureClaim GF256Word 1) :=
      [(⟨5, 0, 0, 1⟩, cl1), (⟨12, 1, 2, 0⟩, cl2)]
    let coins : List GF256Word := [⟨23, 1, 0, 4⟩, ⟨31, 0, 2, 1⟩]
    let (tr, g') := proveHoloFold C vkB M batch coins
    Cancel gf256RingModel ∧
    mle C (packMosaicTable C sampleMosaicLayout tables)
      (liftMosaicEvalPoint C 3 ⟨2, #[false]⟩ r0) =
      mle C (tables 0 2) (vecOfArray C 2 r0) ∧
    (mosaic_batch_rbrGhost C gf256_cancel sampleMosaicLayout
      (packMosaicTable C sampleMosaicLayout tables) []).badCard 0 = 2 ∧
    (holoFold_rbrGhost C gf256_cancel vkB M batch).badCard 0 = 2 ∧
    ∃ out, foldHoloStructureClaims C vkB batch tr g' = some out ∧
      out.claim.vk = vkB ∧ out.eqWeight ≠ C.zero ∧ out.claim.Holds C M := by
  intro C tables r0 vkB M a1 b1 a2 b2 cl1 cl2 batch coins
  have hDisj : checkDisjointMosaic sampleMosaicLayout = true := by decide
  have hLift0 := mosaic_subcube_lift_exact C sampleMosaicLayout hDisj tables 0 (by decide) r0 rfl
  have hFold := foldHoloStructureClaims_complete C vkB M batch
    (fun rcl hMem _ => by
      rcases List.mem_cons.mp hMem with rfl | hTl
      · rfl
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · rfl
        · cases hNil)
    coins rfl (gf256_ne_zero_of_w0 (by decide +kernel))
  exact ⟨gf256_cancel, hLift0, rfl, rfl, hFold⟩

/-- A forged second claim on `GF192Word`, attacked by replaying the honest prover's messages for
the true tables against the false batched target. On this tape the transcript has no dead-to-live
flip and the combiner is good, so `foldHoloStructureClaims_converse_sound` applies with both of its
side conditions proved: no terminal evaluation the prover could send is both accepted by the fold
and true of `M`. -/
theorem holoFold_gf192_forged_claim_clean_tape_witness :
    let C := gf192RingModel
    let vkA : Hash256 := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
    let M : (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ && y ⟨0, Nat.zero_lt_one⟩ then ⟨13, 3, 1⟩ else ⟨1, 0, 0⟩
    let a1 : Fin 1 → GF192Word := fun _ => ⟨2, 1, 0⟩
    let b1 : Fin 1 → GF192Word := fun _ => ⟨5, 0, 1⟩
    let a2 : Fin 1 → GF192Word := fun _ => ⟨9, 2, 0⟩
    let b2 : Fin 1 → GF192Word := fun _ => ⟨3, 1, 1⟩
    let cl1 : HoloStructureClaim GF192Word 1 := ⟨vkA, a1, b1, mle2 C M a1 b1⟩
    let forged : HoloStructureClaim GF192Word 1 := ⟨vkA, a2, b2, ⟨999, 77, 13⟩⟩
    let rho : GF192Word := ⟨7, 1, 0⟩
    let claims : List (GF192Word × HoloStructureClaim GF192Word 1) := [(C.one, cl1), (rho, forged)]
    let coins : List GF192Word := [⟨17, 1, 0⟩, ⟨29, 0, 1⟩]
    let tr := (proveHoloFold C vkA M claims coins).1
    ¬ forged.Holds C M ∧
    NoRbrRoundFlip ((holoFold_rbrGhost C Aurora.Exec.Circuit384.gf192_cancel vkA M claims).Live
      (holoBatchTarget C vkA claims)) tr ∧
    GoodHoloRho C M cl1 forged rho ∧
    ∀ (gamma' : GF192Word) (out : FoldedHoloClaim GF192Word 1),
      foldHoloStructureClaims C vkA claims tr gamma' = some out → ¬ out.claim.Holds C M := by
  intro C vkA M a1 b1 a2 b2 cl1 forged rho claims coins tr
  have hFalse : ¬ forged.Holds C M := fun h =>
    absurd ((gf192EqB_eq_true_iff _ _).mpr h) (by decide +kernel)
  have hClean : NoRbrRoundFlip
      ((holoFold_rbrGhost C Aurora.Exec.Circuit384.gf192_cancel vkA M claims).Live
        (holoBatchTarget C vkA claims)) tr :=
    noRbrRoundFlip_of_boolScan _
      (fun p => gf192EqB (residual C (flattenHoloMatrix M) (holoBatchEqWeight C vkA claims) p)
        (claim C (holoBatchTarget C vkA claims) p))
      (fun _ => gf192EqB_eq_true_iff _ _) tr (by decide +kernel)
  have hRho : GoodHoloRho C M cl1 forged rho := fun hEq =>
    absurd ((gf192EqB_eq_true_iff _ _).mpr hEq) (by decide +kernel)
  refine ⟨hFalse, hClean, hRho, ?_⟩
  intro gamma' out hOk hHolds
  exact hFalse ((foldHoloStructureClaims_converse_sound C Aurora.Exec.Circuit384.gf192_cancel
    vkA M claims tr gamma' out hOk hHolds).2.2.2.2 cl1 forged rho rfl rfl rfl hClean hRho).2

end Aurora.Proof.MosaicHolography

end
