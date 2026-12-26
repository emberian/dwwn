module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb

set_option autoImplicit false

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Proof.Soundcalc Aurora.Prob.FinProb

/-- Convert pointwise completeness, extraction off an exceptional event, and its
probability bound into a knowledge guarantee. The same extractor is fixed for every
strategy, and an extraction returning `none` counts as a failure on acceptance. -/
theorem acceptance_to_knowledge {X W T A : Type} (R : X → W → Bool)
    (check : X → T → Bool) (extract : X → T → Option W)
    (honest : X → W → SampleDist T) (run : A → X → SampleDist T)
    (bad : X → T → Bool) (ε : ExactRat)
    (complete : ∀ x w, R x w = true → ∀ i, check x ((honest x w).sample i) = true)
    (safe : ∀ x t, check x t = true → bad x t = false →
      ∃ w, extract x t = some w ∧ R x w = true)
    (charge : ∀ a x, ((run a x).probOf (bad x)).le ε) :
    (∀ x w, R x w = true → ((honest x w).probOf (check x)).eq ExactRat.one) ∧
    ∀ a x, ((run a x).probOf (fun t =>
      check x t && !(Option.getD ((extract x t).map (R x)) false))).le ε := by
  constructor
  · intro x w hw
    exact SampleDist.probOf_eq_one _ _ (complete x w hw)
  · intro a x
    refine ExactRat.le_trans (SampleDist.probOf_mono (run a x) ?_) (charge a x)
    intro t ht
    cases hb : bad x t with
    | true => rfl
    | false =>
      obtain ⟨hc, hf⟩ := Bool.and_eq_true_iff.mp ht
      obtain ⟨w, he, hw⟩ := safe x t hc hb
      rw [he, Option.map_some, Option.getD_some, hw] at hf
      contradiction

/-- Charge extraction failure on a transcript split into a prefix and a
continuation. The second bound is required only for clean prefixes. The
samplers may depend on the strategy, including the continuation cardinality,
but the checker and extractor only see the statement and the realized pair. -/
theorem adaptive_acceptance_to_knowledge {X W U V A : Type} (R : X → W → Bool)
    (check : X → U × V → Bool) (extract : X → U × V → Option W)
    (honest : X → W → SampleDist (U × V))
    (draw : A → X → SampleDist U) (next : A → X → U → SampleDist V)
    (bad : X → U → Bool) (later : X → U → V → Bool) (a b : ExactRat)
    (complete : ∀ x w, R x w = true → ∀ i, check x ((honest x w).sample i) = true)
    (safe : ∀ x u v, check x (u, v) = true → bad x u = false → later x u v = false →
      ∃ w, extract x (u, v) = some w ∧ R x w = true)
    (first : ∀ s x, ((draw s x).probOf (bad x)).le a)
    (rest : ∀ s x u, bad x u = false → ((next s x u).probOf (later x u)).le b) :
    let run := fun s x => (draw s x).bind fun u => (next s x u).map (u, ·)
    (∀ x w, R x w = true → ((honest x w).probOf (check x)).eq ExactRat.one) ∧
    ∀ s x, ((run s x).probOf (fun t =>
      check x t && !(Option.getD ((extract x t).map (R x)) false))).le (a.add b) := by
  intro run
  refine acceptance_to_knowledge R check extract honest run
    (fun x t => bad x t.1 || later x t.1 t.2) (a.add b) complete ?_ ?_
  · intro x t hc hclean
    obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp hclean
    exact safe x t.1 t.2 hc h₁ h₂
  · intro s x
    have hAu := adaptive_union (draw s x) (next s x) (bad x) (later x) a b (first s x) (rest s x)
    dsimp only [run]
    rw [SampleDist.bind_def] at hAu ⊢
    exact hAu

/-- A sender proposes a bit. A mismatched bit is rejected. A matching
one is accepted, but either missing log entry prevents extraction. The
two conditional sample spaces have cardinalities one and three. -/
theorem acceptance_to_knowledge_witness :
    let secondLoss := fun (lost : Bool) =>
      if lost then SampleDist.pure true else (⟨3, by decide, fun i => i.val == 0⟩ : SampleDist Bool)
    let check := fun (x : Bool) (t : (Bool × Bool) × Bool) => x == t.1.1
    let extract := fun (_ : Bool) (t : (Bool × Bool) × Bool) =>
      if t.1.2 || t.2 then none else some t.1.1
    let honest := fun (_ w : Bool) => SampleDist.pure ((w, false), false)
    let draw := fun (a _ : Bool) => (otpBit false).map (a, ·)
    let next := fun (_ _ : Bool) (p : Bool × Bool) => secondLoss p.2
    let run := fun s x => (draw s x).bind fun u => (next s x u).map (u, ·)
    (∀ x w : Bool, (x == w) = true → ((honest x w).probOf (check x)).eq ExactRat.one) ∧
    ∀ a x, ((run a x).probOf (fun t =>
      check x t && !(Option.getD ((extract x t).map (x == ·)) false))).le
        ((ExactRat.mkPos 1 2).add (ExactRat.mkPos 1 3)) := by
  dsimp only
  refine adaptive_acceptance_to_knowledge (fun x w : Bool => x == w) _ _ _ _ _
    (fun _ (p : Bool × Bool) => p.2) (fun _ _ (lost : Bool) => lost) (ExactRat.mkPos 1 2) (ExactRat.mkPos 1 3)
    (fun _ _ hw _ => hw) ?_ ?_ ?_
  · intro x u v hcheck hu hv
    refine ⟨u.1, ?_, hcheck⟩
    change u.2 = false at hu
    change v = false at hv
    simp only [hu, hv, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · intro s x
    change ((otpBit false).probOf id).le (ExactRat.mkPos 1 2)
    decide
  · intro s x u hu
    change u.2 = false at hu
    rw [hu]
    decide

/-- A wrong extracted value, even when the extractor always returns `some`,
counts exactly as a missing witness. The first draw is fair. Only clean
prefixes require a second draw, whose event has probability one third. -/
theorem wrong_value_extraction_witness :
    let run := fun (_ : Unit) (_ : Bool) => (otpBit false).bind fun lost =>
      (if lost then SampleDist.pure true else
        (⟨3, by decide, fun i => i.val == 0⟩ : SampleDist Bool)).map fun v => lost || v
    let check := fun (x t : Bool) => !t || x
    let extract := fun (x t : Bool) => some (xor x t)
    let honest := fun (x w : Bool) => SampleDist.pure (xor x w)
    (∀ x w : Bool, (x == w) = true → ((honest x w).probOf (check x)).eq ExactRat.one) ∧
    ∀ s x, ((run s x).probOf (fun t =>
      check x t && !(Option.getD ((extract x t).map (x == ·)) false))).le
        ((ExactRat.mkPos 1 2).add (ExactRat.mkPos 1 3)) := by
  dsimp only
  refine acceptance_to_knowledge (fun x w : Bool => x == w) _ _ _ _ (fun _ => id)
    ((ExactRat.mkPos 1 2).add (ExactRat.mkPos 1 3)) ?_ ?_ ?_
  · intro x w hw i
    have eq : x = w := eq_of_beq hw
    subst w
    cases x <;> rfl
  · intro x t _ ht
    change t = false at ht
    subst t
    exact ⟨x, by cases x <;> rfl, by cases x <;> rfl⟩
  · intro _ _
    exact adaptive_union (otpBit false)
      (fun lost => if lost then SampleDist.pure true else ⟨3, by decide, fun i => i.val == 0⟩)
      id (fun _ => id) (ExactRat.mkPos 1 2) (ExactRat.mkPos 1 3) (by decide)
      (by intro b hb; change b = false at hb; subst b; decide)

end Aurora.Proof.QromDuplex

end
