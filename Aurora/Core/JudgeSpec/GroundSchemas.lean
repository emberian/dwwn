module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.JudgeSpec.ArenaJudge

public section

namespace Aurora.Core.Judge.ObjectRules

/-- A registry entry carries a proof for every substitution, erased before execution. -/
abbrev CheckedEntry (Sem : GroundTerm → Prop) := { r : RuleSchema //
  ∀ σ ps g, instSchemaList σ r.premises = some ps → instSchema σ r.conclusion = some g →
    (∀ p ∈ ps, Sem p) → Sem g }

@[expose] def checkedRuleSet {Sem : GroundTerm → Prop} (entries : List (CheckedEntry Sem)) : List RuleSchema :=
  entries.map Subtype.val

theorem checkedRuleSet_sound {Sem : GroundTerm → Prop} (entries : List (CheckedEntry Sem)) (m : ExecModel) :
    SoundRules (Sem) (checkedRuleSet entries) m := by
  intro i r σ ps g found trust prem concl sem
  induction entries generalizing i with
  | nil => cases i <;> cases found
  | cons e es ih =>
    cases i with
    | zero =>
      change some e.val = some r at found
      cases found
      exact e.property σ ps g prem concl sem
    | succ i => exact ih i found

mutual
  @[expose] def pattern : GroundTerm → SchemaTerm
    | .sym tag args => .sym tag (patterns args)
  @[expose] def patterns : List GroundTerm → List SchemaTerm
    | [] => []
    | p :: ps => pattern p :: patterns ps
end

mutual
  theorem pattern_exact (σ : List (Nat × GroundTerm)) : ∀ g, instSchema σ (pattern g) = some g
    | .sym tag args => by simp only [pattern, instSchema, patterns_exact σ args]
  theorem patterns_exact (σ : List (Nat × GroundTerm)) :
      ∀ ps, instSchemaList σ (patterns ps) = some ps
    | [] => rfl
    | p :: ps => by simp only [patterns, instSchemaList, pattern_exact σ p, patterns_exact σ ps]
end

@[expose] def groundRule (Sem : GroundTerm → Prop) (id cost : Nat) (ps : List GroundTerm) (g : GroundTerm)
    (sound : (∀ p ∈ ps, Sem p) → Sem g) : CheckedEntry Sem :=
  ⟨⟨id, .kernelOnly, cost, patterns ps, pattern g⟩, by
    intro σ terms out hp hg hs
    cases Option.some.inj ((patterns_exact σ ps).symm.trans hp)
    cases Option.some.inj ((pattern_exact σ g).symm.trans hg)
    exact sound hs⟩

end Aurora.Core.Judge.ObjectRules
end
