module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.LinearFrame

/-!
# Scaling and splitting open linear frames
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

/-! ## 5. Strict Graded Left-Module Substitution Metatheory (`UsageGrade ↷ FIPGrade`) Over `(Φ ; Δ)` -/

/-- Lift the strict 4-point `UsageGrade` left-module action (`UsageGrade.act`) pointwise to
substructural contexts `Δ : List (BindEntry Sig)`. -/
@[expose] def scaleDeltaCtx {Sig : AlgSig} (u : UsageGrade)
    (Δ : List (BindEntry Sig)) : List (BindEntry Sig) :=
  Δ.map fun e => { e with grade := u.act e.grade }

/-- **Left-Module Identity (`scaleDeltaCtx_one`):** `1 • Δ = Δ` across every context `Δ`. -/
theorem scaleDeltaCtx_one {Sig : AlgSig} :
    (Δ : List (BindEntry Sig)) → scaleDeltaCtx .one Δ = Δ
  | [] => rfl
  | ⟨_, _, _⟩ :: rest => by
    simp only [scaleDeltaCtx, List.map, UsageGrade.act]
    exact congrArg _ (scaleDeltaCtx_one rest)
termination_by structural Δ => Δ

/-- **Strict Left-Module Associativity (`scaleDeltaCtx_comp`, 0 exceptions):**
`u • (v • Δ) = (u * v) • Δ` across all `(u, v, Δ)` — completely eliminating the `(.omega, .uniq, .omega)`
skew anomaly of raw `FIPGrade.mul`! -/
theorem scaleDeltaCtx_comp {Sig : AlgSig} (u v : UsageGrade) :
    (Δ : List (BindEntry Sig)) →
    scaleDeltaCtx u (scaleDeltaCtx v Δ) = scaleDeltaCtx (u.mul v) Δ
  | [] => rfl
  | ⟨_, g, _⟩ :: rest => by
    simp only [scaleDeltaCtx, List.map, List.cons.injEq]
    refine ⟨?_, scaleDeltaCtx_comp u v rest⟩
    have hAct : (u.mul v).act g = u.act (v.act g) := UsageGrade.act_assoc u v g
    rw [hAct]
termination_by structural Δ => Δ

/-- **Zero-Scaling Unused Witness (`scaleDeltaCtx_unused_of_zero`):**
Scaling any context `Δ` by `UsageGrade.zero` produces a context satisfying `Syntax.UnusedCtx`. -/
@[expose] def scaleDeltaCtx_unused_of_zero {Sig : AlgSig} :
    (Δ : List (BindEntry Sig)) → UnusedCtx (scaleDeltaCtx .zero Δ)
  | [] => .nil
  | ⟨_, _, _⟩ :: rest => .cons rfl (scaleDeltaCtx_unused_of_zero rest)
termination_by structural Δ => Δ

/-- Decidable check that every entry in `Δ` remains non-`.bot` after scaling by `u : UsageGrade`. -/
@[expose] def allScaledNonBot {Sig : AlgSig} (u : UsageGrade) (Δ : List (BindEntry Sig)) : Bool :=
  Δ.all fun e => decide (u.act e.grade ≠ .bot)

theorem act_preserves_split_grade (u : UsageGrade) {g₁ g₂ g : FIPGrade}
    (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (hScaledNb : u.act g ≠ .bot) :
    (u.act g₁).add (u.act g₂) ≠ .bot ∧
    FIPGrade.SubFIP ((u.act g₁).add (u.act g₂)) (u.act g) := by
  rw [← UsageGrade.act_distrib_grade_add u g₁ g₂]
  have hMono : FIPGrade.SkewLe (u.act g) (u.act (g₁.add g₂)) :=
    UsageGrade.act_bimonotone (UsageGrade.usageLe_refl u) (Or.inr hSub)
  have hSubU : FIPGrade.SubFIP (u.act (g₁.add g₂)) (u.act g) :=
    match hMono with
    | .inl hBot => absurd hBot hScaledNb
    | .inr h => h
  have hActNb : u.act (g₁.add g₂) ≠ .bot := by
    intro hBot
    rw [hBot] at hSubU
    revert hSubU hScaledNb
    cases u.act g <;> decide
  exact ⟨hActNb, hSubU⟩

/-- **Left-Module `SplitCtx` Preservation (`scaleDeltaCtx_splitCtx`):**
Whenever `Δ ↝ Δ₁ ⋈ Δ₂` and scaling `Δ` by `u` respects the closure lock (`allScaledNonBot u Δ = true`),
scaling preserves the 3-index context split `(u • Δ) ↝ (u • Δ₁) ⋈ (u • Δ₂)`. -/
@[expose] def scaleDeltaCtx_splitCtx {Sig : AlgSig} (u : UsageGrade) :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} →
    SplitCtx Δ₁ Δ₂ Δ → allScaledNonBot u Δ = true →
    SplitCtx (scaleDeltaCtx u Δ₁) (scaleDeltaCtx u Δ₂) (scaleDeltaCtx u Δ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons _ hSub rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    let hScaledNb : u.act _ ≠ .bot := of_decide_eq_true hPair.1
    let hAct := act_preserves_split_grade u hSub hScaledNb
    .cons hAct.1 hAct.2 (scaleDeltaCtx_splitCtx u rest hPair.2)
termination_by structural _ _ _ sp _ => sp

/-- Concrete positive witness exercising `scaleDeltaCtx_splitCtx` under `.omega`-scaling on a
shared/linear split. -/
theorem scaleDeltaCtx_splitCtx_witness :
    let Δ₁ : List (BindEntry stdAlgSig) := [⟨.word 64, .lin, .pub⟩]
    let Δ₂ : List (BindEntry stdAlgSig) := [⟨.word 64, .lin, .pub⟩]
    let Δ  : List (BindEntry stdAlgSig) := [⟨.word 64, .omega, .pub⟩]
    let _sp : SplitCtx Δ₁ Δ₂ Δ := .cons (by decide) (by decide) .nil
    Nonempty (SplitCtx (scaleDeltaCtx .omega Δ₁) (scaleDeltaCtx .omega Δ₂) (scaleDeltaCtx .omega Δ)) :=
  by intro _ _ _ sp; exact ⟨scaleDeltaCtx_splitCtx .omega sp rfl⟩

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D L R F T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}

@[expose] def zeroSupply : {F : List (BindEntry S)} → UnusedCtx F → SubCtx (zeroizeCtx F) F
  | [], .nil => .nil
  | ⟨_,_,_⟩ :: _, .cons h rest => .cons h (zeroSupply rest)
termination_by structural _ h => h

@[expose] def frameSub (u : UnusedCtx F) :
    (Δ : List (BindEntry S)) → SubCtx (Δ ++ zeroizeCtx F) (Δ ++ F)
  | [] => zeroSupply u
  | ⟨_,g,_⟩ :: ds => .cons (FIPGrade.sub_refl g) (frameSub u ds)
termination_by structural Δ => Δ

open Aurora.Meta.ContextualDeLaM

@[expose] def frameUnusedDeltaExpr (u : UnusedCtx F) (e : Expr S Φ D a s) :
    Expr S Φ (D ++ F) a s :=
  coerceExpr (frameSub u D) (frameExpr F e)

@[expose] def appendDeltaEnv {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → DeltaEnv Δ₁ → DeltaEnv Δ₂ → DeltaEnv (Δ₁ ++ Δ₂)
  | _, _, .nil, δ₂ => δ₂
  | _, _, .cons v rest, δ₂ => .cons v (appendDeltaEnv rest δ₂)
termination_by structural _ _ δ _ => δ

theorem restrict_frame (ρ : Valuation S) (D F : List (BindEntry S)) :
    frameEnv (Δ := D) F (restrictEnv ρ (D ++ zeroizeCtx F)) = restrictEnv ρ D := by
  induction D generalizing ρ with
  | nil => rfl
  | cons e ds ih => cases e; simp only [List.cons_append, restrictEnv, frameEnv_cons, ih]

theorem restrict_append_left (ρ : Valuation S) (δ : DeltaEnv D) (δ' : DeltaEnv F)
    (h : restrictEnv ρ (D ++ F) = appendDeltaEnv δ δ') :
    restrictEnv ρ D = δ := by
  induction δ generalizing ρ with
  | nil => rfl
  | @cons e _ _ _ ih =>
    cases e
    simp only [List.cons_append, restrictEnv, appendDeltaEnv, DeltaEnv.cons.injEq] at h
    simp only [restrictEnv, h.1, ih _ h.2]

theorem frameUnusedDeltaExpr_eval_eq (u : UnusedCtx F) (φ : PhiEnv Φ)
    (δ : DeltaEnv D) (δ' : DeltaEnv F) (e : Expr S Φ D a s) :
    evalExpr φ (appendDeltaEnv δ δ') (frameUnusedDeltaExpr u e) = evalExpr φ δ e := by
  have h := restrict_complete (appendDeltaEnv δ δ')
  rw [← h, frameUnusedDeltaExpr, eval_coerce, eval_frameExpr, restrict_frame,
    restrict_append_left _ δ δ' h]
end

end Aurora.Meta.PolarizedMetatheory
end
