module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ExactBindings
public import Aurora.Proof.SableMoeBlock.Field

/-! # Private Sable residual claims

One independent uniform field element per claim. The randomness stays with the
prover. The TV theorem covers the joint vector and any deterministic observation
of it with fixed public context. Binding the underlying claims is a separate
obligation of the opening protocol.
-/

public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Core Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.MoeFold
open Aurora.Prob.FinProb

/-- The claim is a hidden input. Only the right operand can read the fresh pad. -/
@[expose] def residualMaskExpr {Sig : AlgSig} (r : Sig.Regime) :
    Expr Sig [(.alg r, .hid)] [⟨.alg r, .linExact, .hid⟩] (.alg r) .hid :=
  .algBin .add (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) (by decide) .nil)
    (.phiVar (.here rfl) (.cons rfl .nil))
    (.deltaVar (.here (by decide) rfl .nil))

theorem residualMaskExpr_once {Sig : AlgSig} (r : Sig.Regime) :
    (residualMaskExpr (Sig := Sig) r).deltaReads 0 = 1 :=
  (residualMaskExpr (Sig := Sig) r).deltaReads_linear (e := ⟨.alg r, .linExact, .hid⟩) rfl (.inr rfl)

variable {n : Nat}

/-- Executable column operation. Each slot is paired with the same index of
the pad bank, with no replication even when two claims happen to agree. -/
@[expose] def maskResidual (pads claims : Fin n → Fp61) : Fin n → Fp61 :=
  fun i => otpBlind Fp61.ringModel .hid (claims i) (pads i)

theorem maskResidual_eval (pads claims : Fin n → Fp61) (i : Fin n) :
    maskResidual pads claims i =
      evalExpr (Sig := stdAlgSig) (Φ := [(.alg .fp61, .hid)])
        (Δ := [⟨.alg .fp61, .linExact, .hid⟩])
        (.cons (claims i) .nil) (.cons (pads i) .nil) (residualMaskExpr (Sig := stdAlgSig) .fp61) := rfl

/-- With the pad fixed, the masked vector has a unique opening. -/
theorem maskResidual_injective (pads a b : Fin n → Fp61) :
    maskResidual pads a = maskResidual pads b ↔ a = b := by
  refine ⟨fun h => ?_, congrArg (maskResidual pads)⟩
  funext i
  let C := Fp61.ringModel
  have hi : C.add (a i) (pads i) = C.add (b i) (pads i) := congrFun h i
  have eq := congrArg (fun z => C.add z (C.neg (pads i))) hi
  simpa only [C.add_assoc, C.add_right_neg, C.add_zero] using eq

local notation "F" => Fp61.ringModel

theorem maskResidual_dot (pads claims v : Fin n → Fp61) :
    rowDot F (maskResidual pads claims) v = (F).add (rowDot F claims v) (rowDot F pads v) := by
  simp only [rowDot_innerVec]
  exact vecDot_add_left F claims pads v

/-- The verifier needs an authenticated evaluation of the pad column,
never the full pad. This operation reveals the requested projection. -/
@[expose] def openResidualDot (masked v : Fin n → Fp61) (padAtV : Fp61) : Fp61 :=
  (F).ringSub (rowDot F masked v) padAtV

theorem openResidualDot_maskResidual (pads claims v : Fin n → Fp61) :
    openResidualDot (maskResidual pads claims) v (rowDot F pads v) = rowDot F claims v := by
  rw [openResidualDot, maskResidual_dot, Aurora.Prelude.CommRingModel.ringSub,
    (F).add_assoc, (F).add_right_neg, (F).add_zero]

theorem residualModulus_pos : 0 < fp61Mod := Nat.lt_trans Nat.zero_lt_one fp61Mod_gt_one

/-- Radix-p digits of a uniform index. The two inverse laws ensure that
every pad vector occurs exactly once, including when the column is empty. -/
@[expose] def residualPads : (n : Nat) → Fin (fp61Mod ^ n) → Fin n → Fp61
  | 0, _ => Fin.elim0
  | n + 1, j =>
    consFin ⟨j.val % fp61Mod, Nat.mod_lt _ residualModulus_pos⟩
      (residualPads n ⟨j.val / fp61Mod,
        (Nat.div_lt_iff_lt_mul residualModulus_pos).mpr (by rw [← Nat.pow_succ]; exact j.isLt)⟩)

private def padRank : {n : Nat} → (Fin n → Fp61) → Fin (fp61Mod ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, pads =>
    let j := padRank (tailFin pads)
    ⟨(headFin pads).val + j.val * fp61Mod, by
      rw [Nat.pow_succ, Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (headFin pads).lt _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right fp61Mod j.isLt)⟩

private theorem padRank_decode (j : Fin (fp61Mod ^ n)) :
    padRank (residualPads n j) = j := by
  induction n with
  | zero => apply Fin.ext; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm
  | succ n ih =>
    let k : Fin (fp61Mod ^ n) := ⟨j.val / fp61Mod,
      (Nat.div_lt_iff_lt_mul residualModulus_pos).mpr (by rw [← Nat.pow_succ]; exact j.isLt)⟩
    apply Fin.ext
    change j.val % fp61Mod + (padRank (residualPads n k)).val * fp61Mod = j.val
    rw [ih k]
    exact Nat.mod_add_div' _ _

private theorem decode_padRank (pads : Fin n → Fp61) :
    residualPads n (padRank pads) = pads := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [residualPads]
    refine Eq.trans ?_ (consFin_eta pads)
    congr 1
    · apply ModRing.mk_eq
      change ((headFin pads).val + (padRank (tailFin pads)).val * fp61Mod) % fp61Mod = _
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (headFin pads).lt]
    · refine Eq.trans ?_ (ih (tailFin pads))
      apply congrArg (residualPads n)
      apply Fin.ext
      change ((headFin pads).val + (padRank (tailFin pads)).val * fp61Mod) / fp61Mod = _
      rw [Nat.add_mul_div_right _ _ residualModulus_pos, Nat.div_eq_of_lt (headFin pads).lt, Nat.zero_add]

/-- Uniform private prover coins, with any fixed public post-processing.
This finite distribution is for reasoning. Execution only uses the supplied pads. -/
@[expose] def maskedResidualView {α : Type} (observe : (Fin n → Fp61) → α)
    (claims : Fin n → Fp61) : SampleDist α :=
  ⟨fp61Mod ^ n, Nat.pow_pos residualModulus_pos,
    fun j => observe (maskResidual (residualPads n j) claims)⟩

private def shiftPadIndex (a b : Fin n → Fp61) (j : Fin (fp61Mod ^ n)) : Fin (fp61Mod ^ n) :=
  padRank fun i => padTransport Fp61.ringModel (a i) (b i) (residualPads n j i)

private theorem shiftPadIndex_inv (a b : Fin n → Fp61) (j : Fin (fp61Mod ^ n)) :
    shiftPadIndex b a (shiftPadIndex a b j) = j := by
  unfold shiftPadIndex
  simp only [decode_padRank]
  refine Eq.trans ?_ (padRank_decode j)
  apply congrArg padRank
  funext i
  exact (hidScale_otp_blinded_indistinguishable Fp61.ringModel (a i) (b i)).2.1 _

/-- Perfect hiding for the entire observable masked column under independent
uniform pads. The observer can include transcript absorption and challenge draws. -/
theorem maskedResidualView_tv_zero {α : Type} [DecidableEq α]
    (observe : (Fin n → Fp61) → α) (a b : Fin n → Fp61) :
    QProb.eq (SampleDist.tv (maskedResidualView observe a)
      (maskedResidualView observe b)) QProb.zero := by
  apply tv_zero_exact
  refine sampleDist_tv_zero_of_bijection _ _ rfl (shiftPadIndex a b) (shiftPadIndex b a)
    (shiftPadIndex_inv a b) (shiftPadIndex_inv b a) ?_
  intro j
  change observe (maskResidual (residualPads n (shiftPadIndex a b j)) b) =
    observe (maskResidual (residualPads n j) a)
  simp only [shiftPadIndex, decode_padRank]
  apply congrArg observe
  funext i
  exact (hidScale_otp_blinded_indistinguishable Fp61.ringModel (a i) (b i)).1 _

section Opening
variable {α : Type} (observe : (Fin n → Fp61) → Fp61 → α)
    (challenge : (Fin n → Fp61) → Fin n → Fp61)

/-- The verifier can derive the challenge from the entire masked column.
All other public context is fixed, including any independently hidden roots. -/
@[expose] def adaptiveOpeningView (claims : Fin n → Fp61) : SampleDist α :=
  ⟨fp61Mod ^ n, Nat.pow_pos residualModulus_pos, fun j =>
    let pads := residualPads n j
    let m := maskResidual pads claims
    observe m (rowDot F pads (challenge m))⟩

/-- Simulate the view from a uniform column and one query to the public
projection oracle. The simulator has no access to the secret vector. -/
@[expose] def simulateResidualOpening (project : (Fin n → Fp61) → Fp61) : SampleDist α :=
  maskedResidualView (fun m =>
    let v := challenge m
    observe m (openResidualDot m v (project v))) (fun _ => Fp61.zero)

private theorem adaptiveOpeningView_eq (claims : Fin n → Fp61) :
    adaptiveOpeningView observe challenge claims =
      maskedResidualView (fun m =>
        let v := challenge m
        observe m (openResidualDot m v (rowDot F claims v))) claims := by
  unfold adaptiveOpeningView maskedResidualView
  congr 1
  funext j
  dsimp only
  rw [openResidualDot, maskResidual_dot, (F).add_comm (rowDot F claims _),
    Aurora.Prelude.CommRingModel.ringSub, (F).add_assoc, (F).add_right_neg, (F).add_zero]

/-- Exact simulation even for adaptive challenges. Publishing the pad
evaluation reveals the requested projection of the residual. -/
theorem adaptiveOpeningView_sim [DecidableEq α] (claims : Fin n → Fp61) :
    QProb.eq (SampleDist.tv (adaptiveOpeningView observe challenge claims)
      (simulateResidualOpening observe challenge (rowDot F claims))) QProb.zero := by
  rw [adaptiveOpeningView_eq, simulateResidualOpening]
  exact maskedResidualView_tv_zero _ _ _

@[expose] def residualOpeningView (v claims : Fin n → Fp61) : SampleDist α :=
  adaptiveOpeningView observe (fun _ => v) claims

theorem residualOpeningView_sim (v claims : Fin n → Fp61) :
    residualOpeningView observe v claims =
      maskedResidualView (fun m => observe m (openResidualDot m v (rowDot F claims v))) claims :=
  adaptiveOpeningView_eq observe (fun _ => v) claims

/-- For a fixed challenge the only public leakage is the selected scalar. -/
theorem residualOpeningView_tv_zero [DecidableEq α] (v a b : Fin n → Fp61)
    (same : rowDot F a v = rowDot F b v) :
    QProb.eq (SampleDist.tv (residualOpeningView observe v a)
      (residualOpeningView observe v b)) QProb.zero := by
  rw [residualOpeningView_sim, residualOpeningView_sim, same]
  exact maskedResidualView_tv_zero _ _ _

end Opening
end Aurora.Proof.SableMoeBlock
end
