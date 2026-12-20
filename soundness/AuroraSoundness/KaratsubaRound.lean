module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import AuroraSoundness.ConcreteFields
public import Aurora.Meta.Karatsuba

/-!
# Uniform challenge bound for the two staged cubic multipliers

Restrict both inputs to affine lines in the extension field. The honest
round polynomial is their product. At a fixed prefix the competing
polynomial is fixed before the uniform challenge. Count exactly the
challenges for which evaluating the generated program agrees with that
polynomial. This is a single round bound, with no composition or Fiat–Shamir
assumption.
-/

public section
noncomputable section
namespace AuroraSoundness.KaratsubaRound

open Aurora.Core.Syntax Aurora.Meta.HigherOrderNbe Aurora.Proof.Soundcalc Polynomial

@[expose] def productLine (a da b db : GF2_192) : GF2_192[X] :=
  (C a + C da * X) * (C b + C db * X)

theorem productLine_degree (a da b db : GF2_192) :
    (productLine a da b db).natDegree ≤ 2 := by
  have affine (x dx : GF2_192) : (C x + C dx * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  exact natDegree_mul_le.trans (Nat.add_le_add (affine a da) (affine b db))

/-- Uniform mass on an explicit challenge set. A trapped computation
does not agree with any polynomial evaluation. -/
@[expose] def agreementMass (S : Finset GF2_192) (hS : S.Nonempty)
    {s : SecrecyLabel} (t : Ext3Term s) (st : MachineState)
    (a da b db : GF2_192) (q : GF2_192[X]) : ExactRat :=
  let good := S.filter fun x => runExt3 t (a + da * x) (b + db * x) st = some (q.eval x)
  ExactRat.mkPos good.card S.card (Finset.card_pos.mpr hS)

private theorem agreementMass_bound (S : Finset GF2_192) (hS : S.Nonempty)
    (bits : Nat) (card : S.card = 2 ^ bits)
    {s : SecrecyLabel} (t : Ext3Term s) (st : MachineState)
    (correct : ∀ u v, runExt3 t u v st = some (GF2_192.mul u v))
    (a da b db : GF2_192) (q : GF2_192[X])
    (wrong : productLine a da b db ≠ q) (deg : q.natDegree ≤ 2) :
    (agreementMass S hS t st a da b db q).le ((ExactRat.ofNat 2).divPow2 bits) := by
  have h := sumcheck_round_bad_challenges_le_degree_of_deg_le
    _ q 2 wrong (productLine_degree a da b db) deg S
  have agree :
      (S.filter fun x => runExt3 t (a + da * x) (b + db * x) st = some (q.eval x)) =
      (S.filter fun x => (productLine a da b db).eval x = q.eval x) := by
    apply Finset.filter_congr
    intro x _
    simp only [correct, Option.some.injEq, productLine, eval_mul, eval_add, eval_C, eval_X]
    rfl
  simp only [agreementMass, agree, ExactRat.le, ExactRat.mkPos, ExactRat.ofNat, ExactRat.divPow2,
    Nat.one_mul, card]
  exact Nat.mul_le_mul_right _ h

/-- An arbitrary distinct degree-two candidate fixed before the challenge.
Both programs agree with it with the same probability. Each probability
is bounded by the charge computed from its own residual circuit. -/
@[expose] def RoundBound (S : Finset GF2_192) (bits : Nat) (s : SecrecyLabel) (st : MachineState)
    (a da b db : GF2_192) (q : GF2_192[X]) : Prop :=
  ∃ hS : S.Nonempty,
    let k := gf192PolyDTermAt s
    let f := gf192Aff1TermAt s
    agreementMass S hS k st a da b db q = agreementMass S hS f st a da b db q ∧
    (agreementMass S hS k st a da b db q).le (roundDegreeCharge bits k) ∧
    (agreementMass S hS f st a da b db q).le (roundDegreeCharge bits f) ∧
    roundDegreeCharge bits k = ExactRat.mkPos 2 S.card (Finset.card_pos.mpr hS) ∧
    roundDegreeCharge bits f = ExactRat.mkPos 2 S.card (Finset.card_pos.mpr hS)

theorem staged_product_round_no_rbr_loss (S : Finset GF2_192) (bits : Nat)
    (card : S.card = 2 ^ bits) (s : SecrecyLabel) (st : MachineState)
    (a da b db : GF2_192) (q : GF2_192[X])
    (wrong : productLine a da b db ≠ q) (deg : q.natDegree ≤ 2) :
    RoundBound S bits s st a da b db q := by
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [card]
    exact Nat.pow_pos (by decide)
  obtain ⟨hk,hf⟩ := gf192_round_charges s bits
  have charge : (ExactRat.ofNat 2).divPow2 bits =
      ExactRat.mkPos 2 S.card (Finset.card_pos.mpr hS) := by
    simp only [ExactRat.divPow2, ExactRat.ofNat, ExactRat.mkPos, Nat.one_mul, card]
  refine ⟨hS, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, hk.trans charge, hf.trans charge⟩
  · simp only [agreementMass, karatsuba_polyD_eval_at, schoolbook_aff1_eval_at]
  · rw [hk]
    exact agreementMass_bound S hS bits card _ st (fun u v => karatsuba_polyD_eval_at s u v st)
      a da b db q wrong deg
  · rw [hf]
    exact agreementMass_bound S hS bits card _ st (fun u v => schoolbook_aff1_eval_at s u v st)
      a da b db q wrong deg

/-- The challenge field matters. Sampling in the full extension charges
2 / 2^192. Sampling in the embedded base field charges 2 / 2^64. -/
theorem gf192_product_round_fields (s : SecrecyLabel) (st : MachineState)
    (a da b db : GF2_192) (q : GF2_192[X])
    (wrong : productLine a da b db ≠ q) (deg : q.natDegree ≤ 2) :
    RoundBound Finset.univ 192 s st a da b db q ∧
    RoundBound (Finset.univ.image embedCubic) 64 s st a da b db q := by
  constructor
  · exact staged_product_round_no_rbr_loss _ _ (Finset.card_univ.trans card_gf2_192)
      s st a da b db q wrong deg
  · refine staged_product_round_no_rbr_loss _ _ ?_ s st a da b db q wrong deg
    rw [Finset.card_image_of_injective _ embedCubic.injective, Finset.card_univ, card_gf2_64]

end AuroraSoundness.KaratsubaRound
end
end
