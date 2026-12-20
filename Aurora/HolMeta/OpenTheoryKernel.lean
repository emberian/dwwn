module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.Contract
public import Aurora.HolMeta.OpenTheoryMachine
public import Aurora.HolMeta.OpenTheoryText

/-!
Check OpenTheory articles from their byte representation. Article imports are explicit
sequents, including their hypotheses. Linking passes only checked exports forward,
leaving the caller responsible solely for the initial theory. The registered judge
requires an exact goal sequent and charges the total encoded article length in bytes.
-/

public section

namespace Aurora.HolMeta

open Aurora.Core.Judge

set_option backward.match.sparseCases false

@[expose] def checkOpenTheoryArticle (imports : List Sequent) (raw : List UInt8) :
    Option (List Sequent) :=
  (parseArticle raw imports).bind (replay imports)

theorem checkOpenTheoryArticle_sound {imports raw exports}
    (h : checkOpenTheoryArticle imports raw = some exports)
    (M : HolModel) (hi : ∀ q ∈ imports, Valid M q) :
    ∀ q ∈ exports, Valid M q := by
  obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp h
  exact replay_sound hr M hi

/-- Cut an article into the following one. Exports retain their full term provenance. -/
@[expose] def semLink (imports : List Sequent) (left right : List UInt8) :
    Option (List Sequent) :=
  (checkOpenTheoryArticle imports left).bind fun lemmas =>
    checkOpenTheoryArticle (lemmas ++ imports) right

theorem semLink_sound {imports left right exports}
    (h : semLink imports left right = some exports)
    (M : HolModel) (hi : ∀ q ∈ imports, Valid M q) :
    ∀ q ∈ exports, Valid M q := by
  obtain ⟨_, hl, hr⟩ := Option.bind_eq_some_iff.mp h
  apply checkOpenTheoryArticle_sound hr M
  intro q hq
  exact (List.mem_append.mp hq).elim (checkOpenTheoryArticle_sound hl M hi q) (hi q)

structure ArticleClaim where
  imports : List Sequent
  goal : Sequent

inductive ArticleCert where
  | single (raw : List UInt8)
  | linked (left right : List UInt8)

inductive ArticleError where
  | overBudget
  | invalidArticle
  | missingGoal

@[expose] def ArticleCert.byteCount : ArticleCert → Nat
  | .single raw => raw.length
  | .linked left right => left.length + right.length

@[expose] def ArticleCert.check (imports : List Sequent) : ArticleCert → Option (List Sequent)
  | .single raw => checkOpenTheoryArticle imports raw
  | .linked left right => semLink imports left right

theorem ArticleCert.check_sound {imports cert exports}
    (h : ArticleCert.check imports cert = some exports)
    (M : HolModel) (hi : ∀ q ∈ imports, Valid M q) :
    ∀ q ∈ exports, Valid M q := by
  cases cert with
  | single raw => exact checkOpenTheoryArticle_sound h M hi
  | linked left right => exact semLink_sound h M hi

@[expose] def judgeArticle (_ : ExecModel) (budget : Nat) (claim : ArticleClaim)
    (cert : ArticleCert) : JudgeVerdict ArticleError :=
  if cert.byteCount ≤ budget then
    match cert.check claim.imports with
    | none => .refused .invalidArticle
    | some exports => if exports.any (fun q => decide (q = claim.goal)) then .ok else .refused .missingGoal
  else .refused .overBudget

theorem judgeArticle_ok {m b claim cert} :
    judgeArticle m b claim cert = .ok ↔
      cert.byteCount ≤ b ∧ ∃ exports, cert.check claim.imports = some exports ∧
        claim.goal ∈ exports := by
  unfold judgeArticle
  split
  · rename_i hb
    cases cert.check claim.imports <;> simp [hb, List.any_eq_true]
  · rename_i hb
    simp [hb]

namespace ArticleExamples

@[expose] def p := Term.var (ArticleText.bytes "p") .bool
@[expose] def assumed : Sequent := ⟨[p], p⟩
@[expose] def unconditional : Sequent := ⟨[], p⟩

/-- Derive p ⊢ p by applying equality modus ponens to ⊢ p = p and p ⊢ p. -/
@[expose] def eqMpArticle : List UInt8 :=
  ArticleText.bytes "6\nversion\n\"p\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n0\ndef\nrefl\n0\nref\nassume\neqMp\n0\nref\nnil\ncons\n0\nremove\nthm\n"

/-- Same derivation but claims ⊢ p, silently dropping the assumption. -/
@[expose] def droppedHypArticle : List UInt8 :=
  ArticleText.bytes "6\nversion\n\"p\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n0\ndef\nrefl\n0\nref\nassume\neqMp\nnil\n0\nremove\nthm\n"

/-- Use p ⊢ p twice as an imported theorem. Discharge the hypothesis on both sides
by deduction antisymmetry to obtain the unconditional equality ⊢ p = p. -/
@[expose] def cutArticle : List UInt8 :=
  ArticleText.bytes "6\nversion\n\"p\"\n\"bool\"\ntypeOp\nnil\nopType\n1\ndef\nvar\nvarTerm\n0\ndef\nnil\ncons\n0\nref\naxiom\n2\ndef\n2\nremove\ndeductAntisym\nnil\n\"=\"\nconst\n\"->\"\ntypeOp\n3\ndef\n1\nref\n3\nremove\n1\nref\n1\nremove\nnil\ncons\ncons\nopType\nnil\ncons\ncons\nopType\nconstTerm\n0\nref\nappTerm\n0\nremove\nappTerm\nthm\n"

theorem eqMp_checked : checkOpenTheoryArticle [] eqMpArticle = some [assumed] := by
  rfl

theorem droppedHyp_rejected : checkOpenTheoryArticle [] droppedHypArticle = none := by
  rfl

set_option maxRecDepth 4096 in
theorem cut_requires_import : checkOpenTheoryArticle [] cutArticle = none := by
  rfl

set_option maxRecDepth 4096 in
theorem cut_linked : semLink [] eqMpArticle cutArticle = some [⟨[], equation p p⟩] := by
  rfl

/-- Export a closed definition D = B and use it in a second article via the
ordinary constant name D. The latter's premise is resolved before replay. -/
@[expose] def defineArticle : List UInt8 :=
  ArticleText.bytes "6\nversion\n\"D\"\n\"B\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\n1\ndef\nconstTerm\n0\ndef\ndefineConst\n2\ndef\npop\n1\nref\nconstTerm\n4\ndef\npop\n2\nremove\nnil\n\"=\"\nconst\n\"->\"\ntypeOp\n3\ndef\n1\nref\n3\nremove\n1\nref\n1\nremove\nnil\ncons\ncons\nopType\nnil\ncons\ncons\nopType\nconstTerm\n4\nremove\nappTerm\n0\nremove\nappTerm\nthm\n"

@[expose] def useDefinition : List UInt8 :=
  ArticleText.bytes "6\nversion\nnil\n\"=\"\nconst\n\"->\"\ntypeOp\n3\ndef\n\"bool\"\ntypeOp\nnil\nopType\n1\ndef\n3\nremove\n1\nref\n1\nref\nnil\ncons\ncons\nopType\nnil\ncons\ncons\nopType\nconstTerm\n\"D\"\nconst\n1\nref\nconstTerm\n4\ndef\nappTerm\n\"B\"\nconst\n1\nremove\nconstTerm\n0\ndef\nappTerm\naxiom\n4\nref\nassume\neqMp\n4\nremove\nnil\ncons\n0\nremove\nthm\n"

set_option maxRecDepth 4096 in
theorem linked_definition :
    let b := Term.const (ArticleText.bytes "B") .bool
    semLink [] defineArticle useDefinition =
      some [⟨[.defined (ArticleText.bytes "D") b], b⟩] := by
  rfl

end ArticleExamples

open ArticleExamples in
@[expose] def holOpenTheoryJudgeSpec : JudgeSpec ArticleClaim ArticleCert ArticleError where
  check := judgeArticle
  Meaning claim := Entails claim.imports claim.goal
  sound _ _ _ _ h := by
    obtain ⟨_, _, he, hg⟩ := judgeArticle_ok.mp h
    exact fun M hi => ArticleCert.check_sound he M hi _ hg
  mono_budget _ _ _ _ _ le h := by
    obtain ⟨hb, hexp⟩ := judgeArticle_ok.mp h
    exact judgeArticle_ok.mpr ⟨Nat.le_trans hb le, hexp⟩
  mono_trust _ _ _ _ _ _ h := h
  bindsClaim := by
    refine ⟨⟨[], assumed⟩, ⟨[], unconditional⟩, .single eqMpArticle,
      fun h => ?_, ⟨.kernelOnly, eqMpArticle.length, ?_⟩, ?_⟩
    · have := congrArg (fun c : ArticleClaim => c.goal.hyps) h
      exact List.cons_ne_nil _ _ this
    · exact judgeArticle_ok.mpr ⟨Nat.le_refl _, _, eqMp_checked, List.mem_cons_self⟩
    · intro m b hok
      obtain ⟨_, exports, he, hg⟩ := judgeArticle_ok.mp hok
      change checkOpenTheoryArticle [] eqMpArticle = some exports at he
      rw [eqMp_checked] at he
      cases he
      change unconditional ∈ [assumed] at hg
      simp [unconditional, assumed] at hg
  inhabited_good := by
    refine ⟨.kernelOnly, eqMpArticle.length + cutArticle.length, ⟨[], ⟨[], equation p p⟩⟩,
      .linked eqMpArticle cutArticle, ?_⟩
    exact judgeArticle_ok.mpr ⟨Nat.le_refl _, _, cut_linked, List.mem_cons_self⟩
  planted_bad := by
    refine ⟨.kernelOnly, droppedHypArticle.length, ⟨[], unconditional⟩,
      .single droppedHypArticle, .invalidArticle, ?_⟩
    simp only [judgeArticle, ArticleCert.byteCount, Nat.le_refl, ↓reduceIte,
      ArticleCert.check, droppedHyp_rejected]

theorem judgeArticle_sound {m budget claim cert}
    (h : judgeArticle m budget claim cert = .ok) : Entails claim.imports claim.goal :=
  holOpenTheoryJudgeSpec.sound m budget claim cert h

open ArticleExamples in
/-- The linked proof establishes D ⊢ B in every model with no imported axioms. -/
theorem linked_definition_valid (M : HolModel) :
    let b := Term.const (ArticleText.bytes "B") .bool
    Valid M ⟨[.defined (ArticleText.bytes "D") b], b⟩ := by
  intro b
  let c : ArticleClaim := ⟨[], ⟨[.defined (ArticleText.bytes "D") b], b⟩⟩
  let cert := ArticleCert.linked defineArticle useDefinition
  have h : judgeArticle .kernelOnly cert.byteCount c cert = .ok :=
    judgeArticle_ok.mpr ⟨Nat.le_refl _, _, linked_definition, List.mem_cons_self⟩
  have sound : Entails [] c.goal := judgeArticle_sound h
  exact sound M (fun _ e => nomatch e)

/-- A full function-space model with natural-number individuals. Boolean
constants are false, so dropping the premise of the linked article changes
its validity in this particular model. -/
@[expose] def ArticleExamples.zeroValue : (t : HolType) → t.den Nat
  | .bool => False
  | .ind => Nat.zero
  | .arr _ b => fun _ => zeroValue b

@[expose] def ArticleExamples.natModel : HolModel :=
  ⟨Nat, 0, fun k => zeroValue k.2⟩

open ArticleExamples in
theorem linked_definition_countermodel :
    let b := Term.const (ArticleText.bytes "B") .bool
    Valid natModel ⟨[.defined (ArticleText.bytes "D") b], b⟩ ∧
    ¬ Valid natModel ⟨[], b⟩ := by
  intro b
  refine ⟨linked_definition_valid natModel, ?_⟩
  intro h
  exact h (fun _ => ⟨.ind, Nat.zero⟩) (fun _ mem => nomatch mem)

end Aurora.HolMeta
end
