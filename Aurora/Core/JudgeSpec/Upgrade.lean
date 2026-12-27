module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ArenaJudge

public section

namespace Aurora.Core.Judge

/-- For one fixed judge (including its environment), the same proof cannot
justify two targets, even at different trust ceilings and budgets. -/
structure GoalBoundJudgeSpec (Obj Cert Err : Type) extends JudgeSpec Obj Cert Err where
  decodeClaim : Cert → Option Obj
  decode_ok : ∀ m b o c, check m b o c = .ok → decodeClaim c = some o

variable {O C E O' C' E' O'' C'' E'' : Type}

theorem GoalBoundJudgeSpec.unique (J : GoalBoundJudgeSpec O C E)
    {m n : ExecModel} {b d : Nat} {o p : O} {c : C}
    (h : J.check m b o c = .ok) (k : J.check n d p c = .ok) : o = p :=
  Option.some.inj ((J.decode_ok m b o c h).symm.trans (J.decode_ok n d p c k))

theorem positive_countermodel_excluded (J : GoalBoundJudgeSpec Nat Unit E)
    (h : ∀ n, 0 < n → J.check .kernelOnly 0 n () = .ok) : False :=
  Nat.noConfusion (Nat.succ.inj (J.unique (h 1 (by decide)) (h 2 (by decide))))

/-- Recover the claim by replay, never by projecting a caller-supplied target. -/
@[expose] def mkGoalBoundArenaJudge (Sem : GroundTerm → Prop) (rules : List RuleSchema)
    (hRules : ∀ trust, SoundRules Sem rules trust) (refuteSem : GroundTerm → Bool)
    (hRefute : ∀ g, refuteSem g = true → ¬ Sem g)
    (hLive : ∃ (cert : ArenaDerivCert) (g : GroundTerm), cert.conclusionWith? rules = some g) :
    GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr where
  toJudgeSpec := mkArenaDerivTapeJudgeSpec Sem rules hRules refuteSem hRefute hLive
  decodeClaim c := c.conclusionWith? rules
  decode_ok m b o c h := ((runArenaDerivJudgeWith_ok rules refuteSem m b o c).mp h).2.2.2

/-- Simulation on success. A timeout makes no assertion about the new solver.
Reflection of meaning licenses answers discovered by the upgrade. -/
structure JudgeUpgrade (J : JudgeSpec O C E) (K : JudgeSpec O' C' E') where
  mapObj : O → O'
  mapCert : C → C'
  mapBudget : Nat → Nat
  monotone : ∀ {a b}, a ≤ b → mapBudget a ≤ mapBudget b
  accepts : ∀ m b o c, J.check m b o c = .ok →
    K.check m (mapBudget b) (mapObj o) (mapCert c) = .ok
  meaning_reflect : ∀ o, K.Meaning (mapObj o) → J.Meaning o

namespace JudgeUpgrade

variable {J : JudgeSpec O C E} {K : JudgeSpec O' C' E'} {L : JudgeSpec O'' C'' E''}

@[expose] def comp (u : JudgeUpgrade J K) (v : JudgeUpgrade K L) : JudgeUpgrade J L where
  mapObj o := v.mapObj (u.mapObj o)
  mapCert c := v.mapCert (u.mapCert c)
  mapBudget b := v.mapBudget (u.mapBudget b)
  monotone h := v.monotone (u.monotone h)
  accepts m b o c h := v.accepts m _ _ _ (u.accepts m b o c h)
  meaning_reflect o h := u.meaning_reflect o (v.meaning_reflect _ h)

theorem reflect_target (u : JudgeUpgrade J K) {m b o c}
    (h : K.check m b (u.mapObj o) c = .ok) : J.Meaning o :=
  u.meaning_reflect o (K.sound m b _ c h)

/-- Transport the submitted certificate at its translated budget, and
recover source truth from the target's accepted judgment. -/
theorem sound (u : JudgeUpgrade J K) {m b o c} (h : J.check m b o c = .ok) :
    K.check m (u.mapBudget b) (u.mapObj o) (u.mapCert c) = .ok ∧
    K.Meaning (u.mapObj o) ∧ J.Meaning o := by
  have accepted := u.accepts m b o c h
  exact ⟨accepted, K.sound _ _ _ _ accepted, u.reflect_target accepted⟩

/-- Only semantic refutations are reflected. Diagnostic tags and timeouts
are local to each solver. This extra direction needs preservation of truth. -/
def ReflectsRefutations (u : JudgeUpgrade J K) : Prop :=
  ∀ m b o c e, K.check m b (u.mapObj o) c = .refused e →
    K.refutes e = true → ¬ J.Meaning o

theorem reflects_of_preserves (u : JudgeUpgrade J K)
    (preserves : ∀ o, J.Meaning o → K.Meaning (u.mapObj o)) : u.ReflectsRefutations :=
  fun m b o c e h r ho => K.refuted m b _ c e h r (preserves o ho)

@[expose] def extendBudget (J : JudgeSpec O C E) (extra : Nat) : JudgeUpgrade J J where
  mapObj := id
  mapCert := id
  mapBudget b := b + extra
  monotone h := Nat.add_le_add_right h _
  accepts m b o c h := J.mono_budget m b _ o c (Nat.le_add_right b extra) h
  meaning_reflect _ h := h

/-- The actual conversion tape costs three. The original refusal at two
cannot be transported as a refusal under this budget map. -/
theorem timeout_recovers :
    let u := extendBudget diamondConvJudgeSpec 1
    diamondConvJudgeSpec.check .leanKernel 2 (convEq 4 2) diamondReverseCert =
      .refused .derivationFailed ∧
    diamondConvJudgeSpec.check .leanKernel (u.mapBudget 2)
      (u.mapObj (convEq 4 2)) (u.mapCert diamondReverseCert) = .ok ∧
    u.ReflectsRefutations :=
  ⟨rfl, diamondConvJudgeSpec_witness.1, reflects_of_preserves _ (fun _ h => h)⟩

end JudgeUpgrade

@[expose] def JudgeTranslation.toUpgrade {J : JudgeSpec O C E} {K : JudgeSpec O' C' E'}
    (t : JudgeTranslation J K) : JudgeUpgrade J K where
  mapObj := t.mapObj
  mapCert := t.mapCert
  mapBudget b := b
  monotone h := h
  accepts := t.ok_sim
  meaning_reflect := t.meaning_reflect

end Aurora.Core.Judge
