module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ArenaTape
public import Aurora.Core.JudgeSpec.ConvWitnesses
public import Aurora.Core.JudgeSpec.ConvModel

public section

-- Avoid compiler-generated bit masks on the executable replay path.
set_option backward.match.sparseCases false

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-- A replay request declares its own trust and Löb limits. The caller bounds both.
The tape length is charged separately against the caller's step limit. -/
structure ArenaDerivCert where
  arena : GroundArena
  tape : Array DerivTapeEntry
  trust : ExecModel
  lobBudget : Nat

/-- Replay the certificate with the rule table fixed by the judge's caller. -/
@[expose] def ArenaDerivCert.conclusionWith? (c : ArenaDerivCert)
    (rules : List RuleSchema) : Option GroundTerm :=
  (checkArenaDerivTape c.arena rules c.trust c.lobBudget c.tape).bind (groundArenaDecode c.arena)

@[expose] def ArenaDerivCert.conclusion? (c : ArenaDerivCert) : Option GroundTerm :=
  c.conclusionWith? eqRuleSet

theorem ArenaDerivCert.conclusionWith?_sound (c : ArenaDerivCert)
    {Sem : GroundTerm → Prop} {rules : List RuleSchema} (hRules : SoundRules Sem rules c.trust)
    {g : GroundTerm} (h : c.conclusionWith? rules = some g) : Sem g := by
  unfold ArenaDerivCert.conclusionWith? at h
  cases hd : checkArenaDerivTape c.arena rules c.trust c.lobBudget c.tape with
  | none => rw [hd] at h; cases h
  | some i =>
    obtain ⟨t, ht, hs⟩ := checkArenaDerivTape_sound Sem c.arena rules c.trust hRules
      c.lobBudget c.tape hd
    rw [hd] at h
    change groundArenaDecode c.arena i = some g at h
    rw [ht] at h
    cases h
    exact hs

@[expose] def runArenaDerivJudgeWith (rules : List RuleSchema) (refuteSem : GroundTerm → Bool)
    (m : ExecModel) (budget : Nat) (claim : GroundTerm) (cert : ArenaDerivCert) :
    JudgeVerdict DerivJudgeErr :=
  if refuteSem claim then .refused .claimRefuted
  else if cert.trust.le m && decide (cert.tape.size + cert.lobBudget ≤ budget) then
    match cert.conclusionWith? rules with
    | none => .refused .derivationFailed
    | some g => if groundTermEq g claim then .ok else .refused .conclusionMismatch
  else .refused .derivationFailed

@[expose] def runArenaDerivJudge (m : ExecModel) (budget : Nat)
    (claim : GroundTerm) (cert : ArenaDerivCert) : JudgeVerdict DerivJudgeErr :=
  runArenaDerivJudgeWith eqRuleSet refuteEqGroundSem m budget claim cert

/-- Acceptance pins the exact decoded conclusion, independently of caller limits. -/
theorem runArenaDerivJudgeWith_ok (rules : List RuleSchema) (refuteSem : GroundTerm → Bool)
    (m : ExecModel) (b : Nat) (g : GroundTerm) (c : ArenaDerivCert) :
    runArenaDerivJudgeWith rules refuteSem m b g c = .ok ↔
      refuteSem g = false ∧ c.trust.le m = true ∧ c.tape.size + c.lobBudget ≤ b ∧
        c.conclusionWith? rules = some g := by
  have he : ∀ t, groundTermEq t g = true ↔ t = g := fun t =>
    ⟨eq_of_groundTermEq, fun h => by subst t; exact groundTermEq_refl g⟩
  unfold runArenaDerivJudgeWith
  cases c.conclusionWith? rules <;> cases refuteSem g <;>
    cases c.trust.le m <;> by_cases hb : c.tape.size + c.lobBudget ≤ b <;> simp [hb, he]

/-- Register any verified ground theory with at least one replayable proof.
Soundness alone permits an empty rule table. One live replay suffices to derive
acceptance, claim binding and a refusal, even for an incomplete refuter. -/
@[expose] def mkArenaDerivTapeJudgeSpec (Sem : GroundTerm → Prop) (rules : List RuleSchema)
    (hRules : ∀ trust, SoundRules Sem rules trust) (refuteSem : GroundTerm → Bool)
    (hRefute : ∀ g, refuteSem g = true → ¬ Sem g)
    (hLive : ∃ (cert : ArenaDerivCert) (g : GroundTerm), cert.conclusionWith? rules = some g) :
    JudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr :=
  let check := runArenaDerivJudgeWith rules refuteSem
  have ok := runArenaDerivJudgeWith_ok rules refuteSem
  have binding : ∃ g other cert, g ≠ other ∧ (∃ m b, check m b g cert = .ok) ∧
      ∀ m b, check m b other cert ≠ .ok := by
    obtain ⟨c, ⟨tag, args⟩, replay⟩ := hLive
    let g := GroundTerm.sym tag args
    let other := GroundTerm.sym (tag + 1) args
    have ne : g ≠ other := by
      intro h
      have he : tag = tag + 1 := congrArg (fun | GroundTerm.sym t _ => t) h
      exact Nat.ne_of_lt (Nat.lt_succ_self tag) he
    have valid : Sem g := c.conclusionWith?_sound (hRules c.trust) replay
    have passes : refuteSem g = false := by
      cases hr : refuteSem g with
      | false => rfl
      | true => exact absurd valid (hRefute g hr)
    refine ⟨g, other, c, ne, ⟨c.trust, c.tape.size + c.lobBudget, ?_⟩, ?_⟩
    · exact (ok _ _ _ _).mpr ⟨passes, ExecModel.le_refl _, Nat.le_refl _, replay⟩
    · intro m b ha
      have h := (ok m b other c).mp ha
      exact ne (Option.some.inj (replay.symm.trans h.2.2.2))
  { check := check
    Meaning := Sem
    sound := by
      intro m b g c h
      exact c.conclusionWith?_sound (hRules c.trust) ((ok m b g c).mp h).2.2.2
    mono_budget := by
      intro m b b' g c h ha
      obtain ⟨r, t, l, e⟩ := (ok m b g c).mp ha
      exact (ok m b' g c).mpr ⟨r, t, Nat.le_trans l h, e⟩
    mono_trust := by
      intro m m' b g c h ha
      obtain ⟨r, t, l, e⟩ := (ok m b g c).mp ha
      exact (ok m' b g c).mpr ⟨r, ExecModel.le_trans t h, l, e⟩
    bindsClaim := binding
    inhabited_good := by
      obtain ⟨g, _, c, _, ⟨m, b, h⟩, _⟩ := binding
      exact ⟨m, b, g, c, h⟩
    planted_bad := by
      obtain ⟨_, other, c, _, ⟨m, b, _⟩, fails⟩ := binding
      cases h : check m b other c with
      | ok => exact absurd h (fails m b)
      | refused err => exact ⟨m, b, other, c, err, h⟩
    refutes := fun | .claimRefuted => true | _ => false
    refuted := by
      intro m b g c err h flag
      cases err with
      | claimRefuted =>
        apply hRefute
        unfold check runArenaDerivJudgeWith at h
        split at h
        · assumption
        · split at h
          · split at h
            · cases h
            · split at h <;> cases h
          · cases h
      | derivationFailed | conclusionMismatch => cases flag }

@[expose] def eqArenaCert : ArenaDerivCert :=
  ⟨eqSampleGroundArena, #[⟨0, [], [], 3⟩, ⟨1, [], [], 4⟩,
    ⟨2, [(0, 0), (1, 1), (2, 2)], [0, 1], 5⟩], .kernelOnly, 0⟩

/-- Registered handle-based transitivity judge, including a semantic refutation clause. -/
@[expose] def arenaDerivTapeJudgeSpec : JudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr :=
  mkArenaDerivTapeJudgeSpec eqGroundSem eqRuleSet eqRuleSet_soundRules_all
    refuteEqGroundSem refuteEqGroundSem_sound
    ⟨eqArenaCert, .sym eqJudgTag [.sym 1 [], .sym 9 []], rfl⟩

/-- A different true claim mismatches this particular tape. A false claim is refuted. -/
theorem arenaDerivTapeJudgeSpec_witness :
    arenaDerivTapeJudgeSpec.check .kernelOnly 3
      (.sym eqJudgTag [.sym 1 [], .sym 9 []]) eqArenaCert = .ok ∧
    arenaDerivTapeJudgeSpec.check .kernelOnly 3
      (.sym eqJudgTag [.sym 1 [], .sym 5 []]) eqArenaCert = .refused .conclusionMismatch ∧
    arenaDerivTapeJudgeSpec.check .kernelOnly 3
      (.sym eqJudgTag [.sym 1 [], .sym 2 []]) eqArenaCert = .refused .claimRefuted :=
  ⟨rfl, rfl, rfl⟩

/-! ## Conversion facts for the handle-based derivation judge -/

mutual
  @[expose] def schemaEq : SchemaTerm → SchemaTerm → Bool
    | .mvar i, .mvar j => i == j
    | .sym t xs, .sym u ys => t == u && schemaListEq xs ys
    | _, _ => false

  @[expose] def schemaListEq : List SchemaTerm → List SchemaTerm → Bool
    | [], [] => true
    | a :: xs, b :: ys => schemaEq a b && schemaListEq xs ys
    | _, _ => false
end

mutual
  theorem eq_of_schemaEq : {x y : SchemaTerm} → schemaEq x y = true → x = y
    | .mvar i, .mvar j, h => congrArg SchemaTerm.mvar (Nat.eq_of_beq_eq_true h)
    | .sym t xs, .sym u ys, h => by
      simp only [schemaEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, eq_of_schemaListEq h.2]
    | .sym .., .mvar _, h | .mvar _, .sym .., h => by cases h

  theorem eq_of_schemaListEq : {xs ys : List SchemaTerm} →
      schemaListEq xs ys = true → xs = ys
    | [], [], _ => rfl
    | _ :: _, [], h | [], _ :: _, h => by cases h
    | a :: xs, b :: ys, h => by
      simp only [schemaListEq, Bool.and_eq_true] at h
      rw [eq_of_schemaEq h.1, eq_of_schemaListEq h.2]
end

/-- Structural comparison of all fields, including costs, trust and variable identities. -/
@[expose] def ruleTableEq : List RuleSchema → List RuleSchema → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    x.ruleId == y.ruleId && x.minTrust.rank == y.minTrust.rank &&
    x.lobStepCost == y.lobStepCost && schemaListEq x.premises y.premises &&
    schemaEq x.conclusion y.conclusion && ruleTableEq xs ys
  | _, _ => false

theorem eq_of_ruleTableEq : {xs ys : List RuleSchema} → ruleTableEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by cases h
  | ⟨i, m, c, ps, p⟩ :: xs, ⟨j, n, d, qs, q⟩ :: ys, h => by
    simp only [ruleTableEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hi, hm⟩, hc⟩, hp⟩, hq⟩, hs⟩ := h
    have hm' : m = n := by cases m <;> cases n <;> first | rfl | cases hm
    rw [hi, hm', hc, eq_of_schemaListEq hp, eq_of_schemaEq hq, eq_of_ruleTableEq hs]

@[expose] def convEqTag : Nat := 101

@[expose] def convEq (l r : Nat) : GroundTerm :=
  .sym convEqTag [.sym l [], .sym r []]

/-- The sole ground fact is instantiated at the pair returned by conversion
replay. The second entry lets an explicit, costed step reverse any such fact. -/
@[expose] def trustedKernelRules (l r : Nat) : List RuleSchema :=
  [⟨0, .kernelOnly, 0, [], .sym convEqTag [.sym l [], .sym r []]⟩,
   ⟨1, .leanKernel, 1, [.sym convEqTag [.mvar 0, .mvar 1]],
    .sym convEqTag [.mvar 1, .mvar 0]⟩]

/-- The leaves name handles in the same arena, interpreted by the same environment
and unfolding policy as the conversion tape. -/
inductive ConvEqSem (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) : GroundTerm → Prop where
  | intro {l r : Nat} {x y : ABT} :
      arenaGet? A l = some x → arenaGet? A r = some y → ConvRel E U x y →
      ConvEqSem A E U (convEq l r)

/-- One distinguishing assignment suffices. Missing handles and unrelated
judgments yield no verdict from this conversion test. -/
@[expose] def refuteConversion (A : CamArena) (M : WordModel) : GroundTerm → Bool
  | .sym tag [.sym i [], .sym j []] =>
    if tag = convEqTag then
      match arenaGet? A i, arenaGet? A j with
      | some x, some y => decide (M.den x (fun _ => 0) ≠ M.den y (fun _ => 0))
      | _, _ => false
    else false
  | _ => false

theorem refuteConversion_sound {A : CamArena} {M : WordModel} {E : GlobalEnv}
    {U : UnfoldSet} (sat : M.Satisfies E U) {g : GroundTerm}
    (flag : refuteConversion A M g = true) : ¬ ConvEqSem A E U g := by
  intro h
  cases h with
  | intro hx hy conv =>
    simp only [convEq, refuteConversion, ↓reduceIte, hx, hy, decide_eq_true_eq] at flag
    exact not_convRelIn_of_separated M sat (fun _ => 0) flag conv

theorem convEqSem_witness :
    ConvEqSem diamondConvArena (fun _ => none) (fun _ => false) (convEq 2 4) :=
  .intro (x := diamondConvArena.nodeAt ⟨2, by decide⟩)
    (y := diamondConvArena.nodeAt ⟨4, by decide⟩) rfl rfl convTape_diamond_sharing_witness.2

private theorem convEq_reverse {A : CamArena} {E : GlobalEnv} {U : UnfoldSet}
    {x y : GroundTerm} (h : ConvEqSem A E U (.sym convEqTag [x, y])) :
    ConvEqSem A E U (.sym convEqTag [y, x]) := by
  cases h with
  | intro hl hr hc => exact .intro hr hl (.symm hc)

/-- Soundness of the pinned registry depends on a proof of the exact conversion
fact. No ground assumption is imported from the bytes. -/
theorem trustedKernelRules_sound {A : CamArena} {E : GlobalEnv} {U : UnfoldSet}
    {l r : Nat} (hConv : ConvEqSem A E U (convEq l r)) (m : ExecModel) :
    SoundRules (ConvEqSem A E U) (trustedKernelRules l r) m := by
  intro i rule σ prems g hRule _ hp hg hs
  match i with
  | 0 =>
    simp only [trustedKernelRules, nthStep?, Option.some.injEq] at hRule
    subst rule
    simp only [instSchema, instSchemaList, Option.some.injEq] at hg
    subst g
    exact hConv
  | 1 =>
    simp only [trustedKernelRules, nthStep?, Option.some.injEq] at hRule
    subst rule
    cases h0 : lookupBinding σ 0 with
    | none => simp [instSchema, instSchemaList, h0] at hp
    | some a =>
      cases h1 : lookupBinding σ 1 with
      | none => simp [instSchema, instSchemaList, h0, h1] at hp
      | some b =>
        simp only [instSchema, instSchemaList, h0, h1, Option.some.injEq] at hp hg
        subst prems
        subst g
        exact convEq_reverse (hs _ (.head _))
  | _ + 2 => cases hRule

/-- The second instance replays the diamond conversion as a ground fact and
spends one Löb step reversing its endpoints. The two arena handles are data. -/
@[expose] def diamondReverseCert : ArenaDerivCert :=
  ⟨⟨#[⟨2, #[]⟩, ⟨4, #[]⟩, ⟨convEqTag, #[0, 1]⟩, ⟨convEqTag, #[1, 0]⟩]⟩,
    #[⟨0, [], [], 2⟩, ⟨1, [(0, 0), (1, 1)], [0], 3⟩], .leanKernel, 1⟩

/-- The registry takes its endpoints from arithmetic replay. Handle 2
is (2 + 3) + (2 + 3) and handle 4 is the literal 10. -/
@[expose] def diamondRules : List RuleSchema :=
  match checkConvTape diamondConvArena (fun _ => none) (fun _ => false) diamondTape with
  | some (l, r) => trustedKernelRules l r
  | none => []

theorem diamondRules_eq : diamondRules = trustedKernelRules 2 4 := by
  unfold diamondRules
  rw [convTape_diamond_sharing_witness.1]

@[expose] def diamondConvJudgeSpec : JudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr :=
  mkArenaDerivTapeJudgeSpec
    (ConvEqSem diamondConvArena (fun _ => none) (fun _ => false))
    diamondRules (by rw [diamondRules_eq]; exact trustedKernelRules_sound convEqSem_witness)
    (refuteConversion diamondConvArena WordModel.zero)
    (fun _ flag => refuteConversion_sound
      (WordModel.zero.satisfies_of_undefined _ (fun _ => rfl)) flag)
    ⟨diamondReverseCert, convEq 4 2, by rw [diamondRules_eq]; rfl⟩

/-- Handles 5 and 1 read back as literals 2 and 5. The refusal is
semantic even for an unrelated tape and an arbitrary budget. -/
theorem diamond_refutes_literals (m : ExecModel) (b : Nat) (c : ArenaDerivCert) :
    arenaGet? diamondConvArena 5 = some (mkPrimLit 2) ∧
    arenaGet? diamondConvArena 1 = some (mkPrimLit 5) ∧
    diamondConvJudgeSpec.check m b (convEq 5 1) c = .refused .claimRefuted ∧
    ¬ diamondConvJudgeSpec.Meaning (convEq 5 1) :=
  ⟨rfl, rfl, rfl, diamondConvJudgeSpec.refuted m b _ c .claimRefuted rfl rfl⟩

theorem diamond_check (m : ExecModel) (b : Nat) (g : GroundTerm) (c : ArenaDerivCert) :
    diamondConvJudgeSpec.check m b g c =
      runArenaDerivJudgeWith (trustedKernelRules 2 4)
        (refuteConversion diamondConvArena WordModel.zero) m b g c := by
  change runArenaDerivJudgeWith diamondRules _ m b g c = _
  rw [diamondRules_eq]

theorem diamondConvJudgeSpec_witness :
    diamondConvJudgeSpec.check .leanKernel 3 (convEq 4 2) diamondReverseCert = .ok ∧
    diamondConvJudgeSpec.Meaning (convEq 4 2) ∧
    diamondConvJudgeSpec.check .kernelOnly 3 (convEq 4 2) diamondReverseCert =
      .refused .derivationFailed ∧
    diamondConvJudgeSpec.check .leanKernel 2 (convEq 4 2) diamondReverseCert =
      .refused .derivationFailed ∧
    diamondConvJudgeSpec.check .leanKernel 3 (convEq 4 2) { diamondReverseCert with lobBudget := 0 } =
      .refused .derivationFailed ∧
    diamondConvJudgeSpec.check .leanKernel 3 (convEq 2 4) diamondReverseCert =
      .refused .conclusionMismatch :=
  by
    have accepted : diamondConvJudgeSpec.check .leanKernel 3 (convEq 4 2) diamondReverseCert = .ok := by
      rw [diamond_check]; rfl
    refine ⟨accepted, diamondConvJudgeSpec.sound _ _ _ _ accepted, ?_, ?_, ?_, ?_⟩ <;>
      rw [diamond_check] <;> rfl

end Aurora.Core.Judge

end
