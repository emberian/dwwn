module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.GroundSchemas
public import Aurora.Lithium.ZkBook.Base
public import Aurora.MicroKernel.AuroracMicro

/-!
# One derivation root over AURM and a reflective cut

The first two rows of the derivation are typed leaves. Row zero names the
last conversion instruction and its two CAM endpoints. Row one names a cut
in the singleton table supplied by the caller. The final rule must consume
both rows in order. Extra premises, rules and intermediate rows are allowed.
Replay charges the entire tape, including rows outside the dependency cone.

Only the nodes and the environment carry semantic data. The public arena's
summary and digest caches are checked before use. The ground arena's indices
live in a separate address space from CAM indices and instruction indices.
-/

public section

namespace Aurora.Lithium

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Proof.PresSquares
open Aurora.MicroKernel.AuroracMicro
open Aurora.Core.Judge.ObjectRules

/-- The caller fixes the entire cut table entry, even for claims sharing an
identifier. The table is borrowed, just like the public rule registry. -/
structure RootedGoal where
  arena : HomoiconicArena
  env : Array AurmEnvEntry
  lhs : Nat
  rhs : Nat
  convRoot : Nat
  payload : CertCutPayload
  conclusion : GroundTerm
  trust : ExecModel
  rules : List RuleSchema
  fuel : Nat
  lobCap : Nat

structure RootedZkAuroraBundle where
  bytes : ByteArray
  payload : CertCutPayload

/-- A cut reference carries the judge family and the key in the public
table. Structural equality of the table entry is checked in the header. -/
@[expose] def cutReference : CertCutPayload → Nat × Nat
  | .lrat c _ => (6, c.claimId)
  | .farkas c _ => (7, c.claimId)
  | .grobner c _ => (8, c.claimId)
  | .cc c _ => (9, c.claimId)

@[expose] def RootedGoal.convFact (g : RootedGoal) : GroundTerm :=
  .sym 107 [.sym g.convRoot [], convEq g.lhs g.rhs]

@[expose] def RootedGoal.cutFact (g : RootedGoal) : GroundTerm :=
  .sym 108 [.sym (cutReference g.payload).1 [], .sym (cutReference g.payload).2 []]

/-- Reserve two rule indices for checked facts. All other indices refer to
the caller's registry. A reflective cut costs one step, once per replay. -/
@[expose] def RootedGoal.registry (g : RootedGoal) : List RuleSchema :=
  ⟨0, .kernelOnly, 0, [], pattern g.convFact⟩ ::
  ⟨1, .kernelOnly, 1, [], pattern g.cutFact⟩ :: g.rules

/-- Premise references are instruction numbers, never ground handles. -/
@[expose] def RootedCitations (b : AurmBundle) : Prop :=
  3 ≤ b.derivSteps.size ∧
  (b.derivSteps[0]?).map DerivTapeEntry.ruleIdx = some 0 ∧
  (b.derivSteps[1]?).map DerivTapeEntry.ruleIdx = some 1 ∧
  b.derivSteps.back?.map (fun e => e.premIndices.take 2) = some [0, 1] ∧
  b.derivSteps.back?.map DerivTapeEntry.conclHandle = some b.targetConclH

instance (b : AurmBundle) : Decidable (RootedCitations b) := by
  unfold RootedCitations
  infer_instance

@[expose] def rootedHeader (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (b : AurmBundle) : Bool :=
  decide (bundle.payload = g.payload ∧ b.envEntries = g.env ∧ b.maxTrust = g.trust ∧
    b.targetConvLhsH = g.lhs ∧ b.targetConvRhsH = g.rhs ∧
    b.convSteps.size = g.convRoot + 1)

@[expose] def rootedCam (g : RootedGoal) (b : AurmBundle) : Bool :=
  decide (b.camNodes = g.arena.nodes) && g.arena.checkHomoiconicArenaValid

@[expose] def rootedConv (g : RootedGoal) (b : AurmBundle) : Bool :=
  checkAurmConvTape b == some (g.lhs, g.rhs)

@[expose] def rootedDeriv (g : RootedGoal) (b : AurmBundle) : Bool :=
  ruleTableEq b.rules g.registry && decide (RootedCitations b) &&
  (checkArenaDerivTape b.groundArena g.registry g.trust b.lobBudget b.derivSteps ==
    some b.targetConclH) &&
  decide (groundArenaDecode b.groundArena b.targetConclH = some g.conclusion)

/-- Conservative packed SpaceBank charge. Both AURM and the entire cut
remain resident and scratch reservations are summed. Public inputs are
borrowed. The bound concerns this layout, not Lean runtime allocation. -/
@[expose] def rootedBytesFor (payload : CertCutPayload) (n : Nat) (b : AurmBundle) : Nat :=
  b.usedArenaBytes n +
    8 * (certCutWords payload + certScratchWords payload + b.derivSteps.size)

@[expose] def rootedBytes (bundle : RootedZkAuroraBundle) (b : AurmBundle) : Nat :=
  rootedBytesFor bundle.payload bundle.bytes.size b

@[expose] def rootedSpace (bundle : RootedZkAuroraBundle) (b : AurmBundle) : Bool :=
  decide (rootedBytes bundle b ≤ b.maxArenaBytes ∧ b.maxArenaBytes ≤ AURORAC_MICRO_MAX_BYTES)

/-- Missing rules are rejected by replay. The cost calculation also charges
them beyond the representable budget. -/
@[expose] def rootedSpend (b : AurmBundle) : Nat :=
  ((ReplayCosts.scan b.rules b.derivSteps.toList .start).map ReplayCosts.tapeWork).getD 4294967296

@[expose] def rootedLob (g : RootedGoal) (b : AurmBundle) : Bool :=
  decide (rootedSpend b = b.lobBudget ∧ b.lobBudget ≤ g.lobCap)

@[expose] def checkRooted (g : RootedGoal) (bundle : RootedZkAuroraBundle) : Bool :=
  match decodeAurm bundle.bytes with
  | none => false
  | some b =>
    rootedHeader g bundle b && rootedCam g b && b.reflectionContextOk &&
    rootedConv g b && rootedDeriv g b &&
    checkCertCutPayload g.trust g.fuel bundle.payload && rootedSpace bundle b && rootedLob g b

/-- Public conversion statement in the exact environment that was replayed. -/
@[expose] def RootedConversion (g : RootedGoal) (b : AurmBundle) : Prop :=
  ∃ a, toCamArena? g.arena.nodes = some a ∧
    ConvEqSem a b.toGlobalEnv b.toUnfoldSet (convEq g.lhs g.rhs)

/-- Interpretation of the two fact constructors and ordinary user rules.
No assumption about successful replay or the final conclusion is needed. -/
structure RootedRulesSound (g : RootedGoal) (Sem : GroundTerm → Prop) : Prop where
  ordinary : SoundRules Sem g.rules g.trust
  conv : ∀ b : AurmBundle, b.envEntries = g.env → b.camNodes = g.arena.nodes →
    b.convSteps.size = g.convRoot + 1 → RootedConversion g b → Sem g.convFact
  cut : CertCutMeaning g.payload → Sem g.cutFact

theorem RootedRulesSound.extend {g : RootedGoal} {Sem : GroundTerm → Prop}
    (hs : RootedRulesSound g Sem) (hc : Sem g.convFact) (hk : Sem g.cutFact) :
    SoundRules Sem g.registry g.trust := by
  intro i r σ ps t hr ht hp hg hps
  match i with
  | 0 =>
    simp only [RootedGoal.registry, nthStep?, Option.some.injEq] at hr
    subst r
    simp only [pattern_exact, Option.some.injEq] at hg
    subst t
    exact hc
  | 1 =>
    simp only [RootedGoal.registry, nthStep?, Option.some.injEq] at hr
    subst r
    simp only [pattern_exact, Option.some.injEq] at hg
    subst t
    exact hk
  | i + 2 => exact hs.ordinary i r σ ps t hr ht hp hg hps

structure RootedReplay (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (Sem : GroundTerm → Prop) (b : AurmBundle) : Prop where
  decoded : decodeAurm bundle.bytes = some b
  space : rootedBytes bundle b ≤ AURORAC_MICRO_MAX_BYTES
  lob : rootedSpend b = b.lobBudget ∧ b.lobBudget ≤ g.lobCap
  arena : g.arena.Valid
  cam : b.camNodes = g.arena.nodes
  env : b.envEntries = g.env
  trust : b.maxTrust = g.trust
  last : b.convSteps.size = g.convRoot + 1
  conversion : checkAurmConvTape b = some (g.lhs, g.rhs)
  conv : RootedConversion g b
  convLeaf : Sem g.convFact
  cutLeaf : Sem g.cutFact
  pinned : bundle.payload = g.payload
  cut : CertCutMeaning bundle.payload
  citations : RootedCitations b
  registry : b.rules = g.registry
  rules : SoundRules Sem b.rules b.maxTrust
  replay : checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
    some b.targetConclH
  goal : groundArenaDecode b.groundArena b.targetConclH = some g.conclusion
  sem : Sem g.conclusion

@[expose] def RootedMeaning (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (Sem : GroundTerm → Prop) : Prop := ∃ b, RootedReplay g bundle Sem b

theorem checkRooted_sound (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (Sem : GroundTerm → Prop) (sound : RootedRulesSound g Sem)
    (ok : checkRooted g bundle = true) : RootedMeaning g bundle Sem := by
  unfold checkRooted at ok
  cases hd : decodeAurm bundle.bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hh, ha⟩, _⟩, hc⟩, hr⟩, hk⟩, hw⟩, hl⟩ := ok
    simp only [rootedHeader, rootedConv, rootedSpace, rootedLob, decide_eq_true_eq,
      beq_iff_eq] at hh hc hw hl
    obtain ⟨pin, env, trust, _, _, last⟩ := hh
    simp only [rootedCam, Bool.and_eq_true, decide_eq_true_eq,
      HomoiconicArena.checkHomoiconicArenaValid_iff] at ha
    have conv : checkAurmConvTape b = some (g.lhs, g.rhs) := hc
    obtain ⟨a, lowered, _, x, y, left, right, rel⟩ := checkAurmConvTape_sound b conv
    have cv : RootedConversion g b :=
      ⟨a, ha.1 ▸ lowered, .intro left right rel⟩
    have cut := checkCertCutPayload_sound g.trust g.fuel bundle.payload hk
    have convLeaf := sound.conv b env ha.1 last cv
    have cutLeaf := sound.cut (pin ▸ cut)
    have hs := sound.extend convLeaf cutLeaf
    simp only [rootedDeriv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨table, cites⟩, tape⟩, goal⟩ := hr
    have rules := eq_of_ruleTableEq table
    obtain ⟨t, readback, valid⟩ := checkArenaDerivTape_sound Sem b.groundArena
      g.registry g.trust hs b.lobBudget b.derivSteps tape
    rw [goal] at readback
    obtain ⟨w, cap⟩ := hw
    refine ⟨b, ⟨hd, Nat.le_trans w cap, hl, ha.2, ha.1, env,
      trust, last, conv, cv, convLeaf, cutLeaf, pin, cut, cites, rules, ?_, ?_, goal, ?_⟩⟩
    · rw [rules, trust]
      exact hs
    · rw [rules, trust]
      exact tape
    · rw [Option.some.inj readback]
      exact valid

/-- Neither rule soundness nor a particular fuel supply is needed for
statement uniqueness. The same proof cannot be moved to another CAM,
environment, endpoint pair, cut, conclusion, trust ceiling, or registry. -/
theorem checkRooted_unique {g h : RootedGoal} {bundle : RootedZkAuroraBundle}
    (hg : checkRooted g bundle = true) (hh : checkRooted h bundle = true) :
    g.arena.nodes = h.arena.nodes ∧ g.env = h.env ∧ g.lhs = h.lhs ∧ g.rhs = h.rhs ∧
    g.convRoot = h.convRoot ∧ g.payload = h.payload ∧ g.conclusion = h.conclusion ∧
    g.trust = h.trust ∧ g.rules = h.rules := by
  unfold checkRooted at hg hh
  cases hd : decodeAurm bundle.bytes with
  | none => rw [hd] at hg; cases hg
  | some b =>
    rw [hd] at hg hh
    simp only [rootedHeader, rootedCam, rootedDeriv, Bool.and_eq_true,
      decide_eq_true_eq] at hg hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨pg, eg, tg, lg, rg, cg⟩, ⟨ag, _⟩⟩, _⟩, _⟩,
      ⟨⟨⟨sg, _⟩, _⟩, gg⟩⟩, _⟩, _⟩, _⟩ := hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ph, eh, th, lh, rh, ch⟩, ⟨ah, _⟩⟩, _⟩, _⟩,
      ⟨⟨⟨sh, _⟩, _⟩, gh⟩⟩, _⟩, _⟩, _⟩ := hh
    exact ⟨ag.symm.trans ah, eg.symm.trans eh, lg.symm.trans lh, rg.symm.trans rh,
      Nat.succ.inj (cg.symm.trans ch), pg.symm.trans ph, Option.some.inj (gg.symm.trans gh),
      tg.symm.trans th, congrArg (List.drop 2)
        ((eq_of_ruleTableEq sg).symm.trans (eq_of_ruleTableEq sh))⟩

/-- Structural pinning excludes even a replacement accepted independently
by the same judge and carrying the same user-chosen identifier. -/
theorem swappedCut_rejected (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (swapped : bundle.payload ≠ g.payload) : checkRooted g bundle = false := by
  unfold checkRooted
  split
  · rfl
  · simp [rootedHeader, swapped]

/-- No issue of semantic interpretation arises if the root omits a leaf.
Reject the tape before asking for a rule soundness proof. -/
theorem unusedCut_rejected (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    {b : AurmBundle} (hd : decodeAurm bundle.bytes = some b)
    (unused : b.derivSteps.back?.map (fun e => e.premIndices.take 2) ≠ some [0, 1]) :
    checkRooted g bundle = false := by
  have bad : ¬ RootedCitations b := fun h => unused h.2.2.2.1
  simp [checkRooted, hd, rootedDeriv, bad]

/-! ## A checked join and a reusable producer for circuit fixtures -/

mutual
  /-- Append the children before the parent. The returned handle is local to
  the resulting ground arena, independent of the instruction indices. -/
  @[expose] def appendGround (ns : Array GroundNode) : GroundTerm → Array GroundNode × Nat
    | .sym tag args =>
      let (next, children) := appendGroundList ns args
      (next.push ⟨tag, children.toArray⟩, next.size)

  @[expose] def appendGroundList (ns : Array GroundNode) :
      List GroundTerm → Array GroundNode × List Nat
    | [] => (ns, [])
    | x :: xs =>
      let (next, i) := appendGround ns x
      let (out, is) := appendGroundList next xs
      (out, i :: is)
end

/-- A fixture registry with one closed join rule. For arbitrary statements
this is only a test producer. Semantic use always requires a proof for that
particular rule. -/
@[expose] def sampleRootedGoalFor (conclusion : GroundTerm) : RootedGoal :=
  let g : RootedGoal :=
    ⟨(HomoiconicArena.empty.internNode24 (.bvar 0 false)).1, #[], 0, 0, 0,
      .lrat sampleLratClaim sampleLratCert, conclusion, .kernelOnly, [], 45, 1⟩
  { g with rules := [⟨2, .kernelOnly, 0, patterns [g.convFact, g.cutFact], pattern conclusion⟩] }

@[expose] def sampleRootedWireFor (conclusion : GroundTerm) : AurmBundle :=
  let g := sampleRootedGoalFor conclusion
  let (xs, conv) := appendGround #[] g.convFact
  let (ys, cut) := appendGround xs g.cutFact
  let (zs, goal) := appendGround ys conclusion
  { maxTrust := g.trust, maxArenaBytes := 65536, lobBudget := 1,
    camNodes := g.arena.nodes, envEntries := g.env, targetConvLhsH := 0, targetConvRhsH := 0,
    convSteps := #[.refl 0], groundArena := ⟨zs⟩, rules := g.registry, targetConclH := goal,
    derivSteps := #[⟨0, [], [], conv⟩, ⟨1, [], [], cut⟩, ⟨2, [], [0, 1], goal⟩] }

@[expose] def sampleRootedBundleFor (conclusion : GroundTerm) : RootedZkAuroraBundle :=
  ⟨encodeAurm (sampleRootedWireFor conclusion), (sampleRootedGoalFor conclusion).payload⟩

@[expose] def sampleRootedGoal := sampleRootedGoalFor (.sym 106 [])
@[expose] def sampleRootedWire := sampleRootedWireFor (.sym 106 [])
@[expose] def sampleRootedBundle := sampleRootedBundleFor (.sym 106 [])

/-- The join in this example asserts precisely that both leaves hold. -/
inductive SampleRootedSem : GroundTerm → Prop where
  | conversion (b : AurmBundle) : RootedConversion sampleRootedGoal b →
      SampleRootedSem sampleRootedGoal.convFact
  | discharge : CertCutMeaning sampleRootedGoal.payload → SampleRootedSem sampleRootedGoal.cutFact
  | join : SampleRootedSem sampleRootedGoal.convFact → SampleRootedSem sampleRootedGoal.cutFact →
      SampleRootedSem (.sym 106 [])

theorem sampleRooted_rules : RootedRulesSound sampleRootedGoal SampleRootedSem := by
  refine ⟨?_, fun b _ _ _ cv => .conversion b cv, .discharge⟩
  let join := groundRule SampleRootedSem 2 0
    [sampleRootedGoal.convFact, sampleRootedGoal.cutFact] (.sym 106 [])
    (fun hs => .join (hs _ (.head _)) (hs _ (.tail _ (.head _))))
  exact checkedRuleSet_sound [join] .kernelOnly

/-- Read back the wire symbolically before checking a packed fixture. This
avoids reducing serialized byte arrays during kernel replay. -/
theorem checkRooted_encode (g : RootedGoal) (b : AurmBundle) (good : ValidAurmBundle b)
    (header : rootedHeader g ⟨encodeAurm b, g.payload⟩ b = true)
    (cam : rootedCam g b = true)
    (body : (b.reflectionContextOk && rootedConv g b && rootedDeriv g b &&
      checkCertCutPayload g.trust g.fuel g.payload &&
      decide (rootedBytesFor g.payload b.encodedSize b ≤ b.maxArenaBytes ∧
        b.maxArenaBytes ≤ AURORAC_MICRO_MAX_BYTES) && rootedLob g b) = true) :
    checkRooted g ⟨encodeAurm b, g.payload⟩ = true := by
  simp only [checkRooted, decodeAurm_encodeAurm b good, header, cam, Bool.true_and,
    rootedSpace, rootedBytes]
  simp only [encodeAurm, encodeAurmWithFlags_size 0 b good.1.1]
  exact body

theorem sampleRooted_accept : checkRooted sampleRootedGoal sampleRootedBundle = true := by
  apply checkRooted_encode sampleRootedGoal sampleRootedWire
  · decide +kernel
  · rw [rootedHeader, decide_eq_true_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [rootedCam, Bool.and_eq_true, decide_eq_true_eq, HomoiconicArena.checkHomoiconicArenaValid_iff]
    exact ⟨rfl, (HomoiconicArena.empty.internNode24_spec HomoiconicArena.empty_valid
      (.bvar 0 false) (by trivial) (by decide)).1⟩
  · decide +kernel

theorem sampleRooted_meaning : RootedMeaning sampleRootedGoal sampleRootedBundle SampleRootedSem :=
  checkRooted_sound _ _ _ sampleRooted_rules sampleRooted_accept

end Aurora.Lithium

end
