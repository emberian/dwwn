module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

-- Reduce generated structural equality definitions during kernel replay.
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmRing
public import Aurora.MicroKernel.AurmArenaView
public import Aurora.Exec.KeccakBytes

/-!
# AURM v2 binary verifier

The CAM section carries ArenaNode24 directly. Each operator uses the canonical
AuroraOp fields and valence. The remaining sections use little-endian v1
layouts with two new conversion opcodes. The conversion tape is replayed on
handles, as the C implementation does. The derivation tape uses the core checker.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

open Aurora.Proof.PresSquares

/-- Resolve public word aliases through the authoritative environment. The
least fixed point starts with no trusted definitions. One pass resolves each
layer of aliases. A cycle never becomes pure, even if its call sites claim
to be unsealed. Undefined public word constants remain indeterminates. -/
@[expose] def resolveWordAliases (nodes : Array AurmCamNode)
    (env : Array AurmEnvEntry) : Nat → Array Bool → Array Bool
  | 0, prior => prior
  | fuel + 1, prior =>
    let next := nodes.foldl (fun (ps : Array Bool) nd =>
      let ok := match nd with
        | .opNode (.kernel (.Const ⟨id, false, .L⟩)) [] 1 false =>
          match findEnvEntry env id with
          | none => true
          | some e => !e.envSealed && prior[e.bodyH]? == some true
        | _ => isPurePrim64ArenaNode ps nd
      ps.push ok) #[]
    resolveWordAliases nodes env fuel next

/-- Does the public variable bound by a cut occur in its body? Start inside a
word context to count all occurrences, outside for arithmetic only. In a mixed
tape a reflected word variable may not be instantiated by an effect in a
primitive expression via beta followed by congruence. The search runs under
the allowance of one step and answers `none` when that is exhausted. -/
@[expose] def usesBoundWord (nodes : Array AurmCamNode) (body : Nat) (inside : Bool) : Option Bool :=
  let r := usesBound nodes (boundNodes nodes) (leastNodes nodes (boundNodes nodes))
    (stepWork nodes + 1) body 0 inside (.init nodes.size (stepWork nodes))
  if r.2.spent then none else some r.1

/-- The entry a node names: a plain constant whose symbol the environment defines. -/
@[expose] def constRef (env : Array AurmEnvEntry) : AurmCamNode → Option Nat
  | .opNode (.kernel (.Const sym)) _ w hid =>
    if w = 1 ∧ hid = false then env.toList.findIdx? (·.symId == sym.id) else none
  | _ => none

/-- A node is settled when every constant below it is undefined or names a
settled entry. -/
@[expose] def settledNodes (nodes : Array AurmCamNode) (env : Array AurmEnvEntry)
    (settled : Array Bool) : Array Bool :=
  nodes.foldl (fun oks nd => oks.push
    ((match constRef env nd with
      | none => true
      | some j => settled[j]? == some true) &&
     (camKids nd).all fun e => oks[e.2]? == some true)) #[]

@[expose] def settleRound (nodes : Array AurmCamNode) (env : Array AurmEnvEntry)
    (settled : Array Bool) : Array Bool :=
  let ok := settledNodes nodes env settled
  ((List.range env.size).map fun j =>
    settled[j]? == some true ||
      (match env[j]? with
       | some e => ok[e.bodyH]? == some true
       | none => false)).toArray

@[expose] def envGroundedLoop (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) :
    Nat → Array Bool → Bool
  | 0, settled => settled.toList.all id
  | fuel + 1, settled =>
    if settled.toList.all id then true
    else
      let next := settleRound nodes env settled
      if next.toList == settled.toList then false else envGroundedLoop nodes env fuel next

/-- Every definition the tape could unfold bottoms out: starting from the
entries that cannot be unfolded, each round settles the entries whose bodies
mention only settled or undefined constants, and every entry is reached. The
ring laws are sound for words, and a definition that unfolds to itself plus
one would make every pair of literals convertible under them. -/
@[expose] def envGrounded (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) : Bool :=
  envGroundedLoop nodes env (env.size + 1)
    (env.toList.map fun e => e.envSealed && !e.unfoldAllowed).toArray

/-- Shared by the tape checker and the substitution region of the circuit.
A ring step needs both endpoints to be public words and the environment to be
grounded. A cut may not substitute an effect for a variable under arithmetic. -/
@[expose] def reflectionStepOkWith (b : AurmBundle) (trusted : Array Bool)
    (grounded : Bool) (step : AurmConvStep) : Bool :=
  match step with
  | .normPolyEq l r =>
    trusted[l]? == some true && trusted[r]? == some true && grounded
  | .betaCut l _ =>
    match b.camNodes[l]? with
    | some (.opNode (.kernel (.Cut _)) [(_, p), _, (_, body)] 1 false) =>
      trusted[p]? == some true || usesBoundWord b.camNodes body false == some false
    | _ => false
  | _ => true

/-- The single-step specification, including the bundle's grounding policy. -/
@[expose] def reflectionStepOk (b : AurmBundle) (trusted : Array Bool)
    (step : AurmConvStep) : Bool :=
  reflectionStepOkWith b trusted (envGrounded b.camNodes b.envEntries) step

/-- Keep the fixed point outside the loop even when the compiler specializes
the traversal. Tapes without polynomial reflection skip both passes. -/
@[noinline, expose] def AurmBundle.checkReflectionSteps (b : AurmBundle)
    (trusted : Array Bool) (grounded : Bool) : Bool :=
  b.convSteps.toList.all (reflectionStepOkWith b trusted grounded)

@[expose] def AurmBundle.reflectionContextOk (b : AurmBundle) : Bool :=
  if !b.hasPoly then true else
  let trusted := resolveWordAliases b.camNodes b.envEntries (b.envEntries.size + 1) #[]
  b.checkReflectionSteps trusted (envGrounded b.camNodes b.envEntries)

theorem AurmBundle.reflectionContextOk_eq (b : AurmBundle) :
    b.reflectionContextOk =
      if !b.hasPoly then true else
      let trusted := resolveWordAliases b.camNodes b.envEntries (b.envEntries.size + 1) #[]
      b.convSteps.toList.all (reflectionStepOk b trusted) := rfl

/-- The cut itself disappears on contraction. The wire policy also checks
that discarding its type or an unused producer cannot erase secret data. -/
@[expose] def hiddenNodes (nodes : Array AurmCamNode) : Array Bool :=
  nodes.foldl (fun hs nd => hs.push (match nd with
    | .bvar _ hid => hid
    | .opNode op kids _ hid =>
      hid || op.hasHidHead || kids.any (fun e => hs[e.2]? == some true))) #[]

/-- Per-arena tables shared by every step of one replay. Each is one pass over
the node array. -/
structure ReplayTables where
  bound : Array Nat
  least : Array Nat
  values : Array Bool
  hidden : Array Bool
  trusted : Array Bool
  evals : Array (Nat × UInt64)
  work : Nat

@[expose] def AurmBundle.tables (b : AurmBundle) : ReplayTables :=
  ⟨boundNodes b.camNodes, leastNodes b.camNodes (boundNodes b.camNodes), valueNodes b.camNodes,
   hiddenNodes b.camNodes,
   resolveWordAliases b.camNodes b.envEntries (b.envEntries.size + 1) #[],
   evalNodes b.camNodes, stepWork b.camNodes⟩

/-- A dispatch is charged even when it refuses. Calls count paid recursive
visits and probes count top-level sweep queries. For congruence we charge
the entire left arity even on early exit. Terms sum the scratch high-water
marks, charging a full pool on a failed polynomial traversal. -/
structure ReplayCost where
  calls : Nat
  probes : Nat
  kids : Nat
  terms : Nat
  steps : Nat

@[expose] def ReplayCost.zero : ReplayCost := ⟨0, 0, 0, 0, 0⟩
@[expose] def ReplayCost.single : ReplayCost := ⟨0, 0, 0, 0, 1⟩

@[expose] def ReplayCost.add (c d : ReplayCost) : ReplayCost :=
  ⟨c.calls + d.calls, c.probes + d.probes, c.kids + d.kids, c.terms + d.terms, c.steps + d.steps⟩

@[expose] def kidCharge (nodes : Array AurmCamNode) (l : Nat) : Nat :=
  match nodes[l]? with
  | none => 0
  | some n => (camKids n).length

/-- A dispatch without recursive visits, child comparisons or polynomial scratch. -/
@[expose] def unpaid (ok : Bool) (l r : Nat) : Option (Nat × Nat) × ReplayCost :=
  (if ok then some (l, r) else none, .single)

/-- One instruction against the pairs verified so far. Every instruction reads
nodes and tables by handle and none reads a term. Cut contraction and the
congruence sweep walk the node graph under the allowance of one step and
report what they spent. Symmetry and transitivity look up earlier pairs.
Literal folding and unfolding inspect a constant number of nodes and the
environment. Congruence from earlier pairs scans one list of children.
Evaluation reads two cached entries. The ring step makes two passes over the
node array with its polynomials confined to the pool. -/
@[expose] def AurmBundle.convStep (b : AurmBundle) (T : ReplayTables)
    (verified : Array (Nat × Nat)) (step : AurmConvStep) : Option (Nat × Nat) × ReplayCost :=
  match step with
  | .refl h => unpaid (decide (h < b.camNodes.size)) h h
  | .symm i => ((verified[i]?).map fun p => (p.2, p.1), .single)
  | .trans i j =>
    ((match verified[i]?, verified[j]? with
      | some (x, m), some (m', y) => if m == m' then some (x, y) else none
      | _, _ => none), .single)
  | .prim64Bin op l r => unpaid (checkPrim64Bin b.camNodes op l r) l r
  | .deltaUnfold l r => unpaid (checkDelta b.camNodes b.envEntries l r) l r
  | .betaCut l r =>
    let run := betaRun b.camNodes T.bound T.least T.values T.hidden T.trusted T.work l r
    (run.1.map fun _ => (l, r), ⟨run.2.calls, 0, 0, 0, 1⟩)
  | .sweepCong l r =>
    let run := sweepRun b.camNodes verified T.work l r
    (if run.1 then some (l, r) else none, ⟨run.2.calls, run.2.probes, 0, 0, 1⟩)
  | .normEval l r fuel => unpaid (checkNormEval T.evals l r fuel) l r
  | .congKids l r idxs =>
    (if checkCongKids b.camNodes verified l r idxs then some (l, r) else none,
      ⟨0, 0, kidCharge b.camNodes l, 0, 1⟩)
  | .normPolyEq l r =>
    let run := ringRun b.camNodes l r
    (if run.1 then some (l, r) else none, ⟨0, 0, 0, run.2, 1⟩)

/-- Replay the remaining instructions in order. The cost is returned for every
verdict, including a refusal part of the way through. -/
@[expose] def AurmBundle.runConv (b : AurmBundle) (T : ReplayTables) :
    Nat → Array (Nat × Nat) → ReplayCost → Option (Array (Nat × Nat)) × ReplayCost
  | 0, out, c => (some out, c)
  | remaining + 1, out, c =>
    match b.convSteps[b.convSteps.size - (remaining + 1)]? with
    | none => (none, c)
    | some step =>
      match b.convStep T out step with
      | (none, d) => (none, c.add d)
      | (some pair, d) => b.runConv T remaining (out.push pair) (c.add d)

@[expose] def AurmBundle.replayRun (b : AurmBundle) : Option (Array (Nat × Nat)) × ReplayCost :=
  b.runConv b.tables b.convSteps.size #[] .zero

@[expose] def AurmBundle.replay (b : AurmBundle) : Option (Nat × Nat) :=
  b.replayRun.1.bind (·.back?)

/-- The node array must denote an arena. The replay itself runs on the nodes. -/
@[expose] def checkAurmConvTape (b : AurmBundle) : Option (Nat × Nat) :=
  if isCamArenaNodes b.camNodes then b.replay else none

theorem checkAurmConvTape_eq_bind (b : AurmBundle) :
    checkAurmConvTape b = ((toCamArena? b.camNodes).bind fun _ => b.replay) := by
  unfold checkAurmConvTape
  rw [isCamArenaNodes_eq_isSome]
  cases toCamArena? b.camNodes <;> rfl

/-- An accepted instruction relates the terms read back at its two handles,
for every environment that agrees with the bundle's entries on those terms. -/
theorem convStep_rel (b : AurmBundle) {ts : Array ABT} (rb : Readback b.camNodes ts)
    {E : Judge.GlobalEnv} {U : UnfoldSet} (envAt : EnvAt ts b.envEntries E U)
    (verified : Array (Nat × Nat))
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → Rel ts E U p.1 p.2)
    (step : AurmConvStep) {p : Nat × Nat}
    (ok : (b.convStep b.tables verified step).1 = some p) : Rel ts E U p.1 p.2 := by
  cases step with
  | refl h =>
    simp only [AurmBundle.convStep, unpaid] at ok
    split at ok
    · rename_i lt
      cases ok
      exact Rel.refl (by rw [rb.size]; exact of_decide_eq_true lt)
    · cases ok
  | symm i =>
    simp only [AurmBundle.convStep] at ok
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    exact (valid i q hq).symm
  | trans i j =>
    simp only [AurmBundle.convStep] at ok
    split at ok
    · rename_i x m m' y hi hj
      split at ok
      · rename_i e
        cases ok
        cases beq_iff_eq.mp e
        exact (valid i _ hi).trans (valid j _ hj)
      · cases ok
    · cases ok
  | prim64Bin op l r =>
    simp only [AurmBundle.convStep, unpaid] at ok
    split at ok
    · rename_i h
      cases ok
      exact checkPrim64Bin_sound rb E U h
    · cases ok
  | deltaUnfold l r =>
    simp only [AurmBundle.convStep, unpaid] at ok
    split at ok
    · rename_i h
      cases ok
      exact checkDelta_sound rb envAt h
    · cases ok
  | betaCut l r =>
    simp only [AurmBundle.convStep] at ok
    obtain ⟨flag, hflag, e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    exact (betaRun_sound rb (boundNodes_spec rb).2 (leastNodes_spec rb) (valueNodes_spec rb).2
      E U hflag).1
  | sweepCong l r =>
    simp only [AurmBundle.convStep] at ok
    split at ok
    · rename_i h
      cases ok
      exact (sweepRun_sound rb E U valid _ l r).2 h
    · cases ok
  | normEval l r fuel =>
    simp only [AurmBundle.convStep, unpaid] at ok
    split at ok
    · rename_i h
      cases ok
      exact checkNormEval_sound (evalNodes_spec rb).2 E U h
    · cases ok
  | congKids l r idxs =>
    simp only [AurmBundle.convStep] at ok
    split at ok
    · rename_i h
      cases ok
      exact checkCongKids_sound rb E U valid h
    · cases ok
  | normPolyEq l r =>
    simp only [AurmBundle.convStep] at ok
    split at ok
    · rename_i h
      cases ok
      exact checkHandlePoly_sound rb E U h
    · cases ok

theorem runConv_rel (b : AurmBundle) {ts : Array ABT} (rb : Readback b.camNodes ts)
    {E : Judge.GlobalEnv} {U : UnfoldSet} (envAt : EnvAt ts b.envEntries E U) :
    ∀ (remaining : Nat) (out : Array (Nat × Nat)) (c : ReplayCost) (out' : Array (Nat × Nat)),
      (∀ (i : Nat) (p : Nat × Nat), out[i]? = some p → Rel ts E U p.1 p.2) →
      (b.runConv b.tables remaining out c).1 = some out' →
      ∀ (i : Nat) (p : Nat × Nat), out'[i]? = some p → Rel ts E U p.1 p.2
  | 0, out, c, out', valid, h => by
    cases Option.some.inj h
    exact valid
  | remaining + 1, out, c, out', valid, h => by
    simp only [AurmBundle.runConv] at h
    cases hs : b.convSteps[b.convSteps.size - (remaining + 1)]? with
    | none => rw [hs] at h; cases h
    | some step =>
      rw [hs] at h
      simp only at h
      cases hp : b.convStep b.tables out step with
      | mk verdict d =>
        rw [hp] at h
        cases verdict with
        | none => cases h
        | some pair =>
          simp only at h
          refine runConv_rel b rb envAt remaining _ _ out' ?_ h
          intro i p hi
          rw [Array.getElem?_push] at hi
          split at hi
          · cases Option.some.inj hi
            exact convStep_rel b rb envAt out valid step (by rw [hp])
          · exact valid i p hi

/-- A pair of handles whose terms are convertible in the bundle's environment. -/
@[expose] def ValidPair (b : AurmBundle) (a : CamArena) (p : Nat × Nat) : Prop :=
  ∃ l r, arenaGet? a p.1 = some l ∧ arenaGet? a p.2 = some r ∧
    ConvRel (b.envAt a) b.toUnfoldSet l r

/-- The bundle's environment over an arena is the one its entries denote. -/
theorem envAt_arena (b : AurmBundle) {a : CamArena} {ts : Array ABT}
    (hget : ∀ i, arenaGet? a i = ts[i]?) : EnvAt ts b.envEntries (b.envAt a) b.toUnfoldSet := by
  intro id e he
  refine ⟨by simp [AurmBundle.toUnfoldSet, he], ?_⟩
  intro body hb
  simp [AurmBundle.envAt, he, hget, hb]

theorem convStep_sound (b : AurmBundle) {a : CamArena} (ha : toCamArena? b.camNodes = some a)
    (verified : Array (Nat × Nat))
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → ValidPair b a p)
    (step : AurmConvStep) {p : Nat × Nat}
    (ok : (b.convStep b.tables verified step).1 = some p) : ValidPair b a p := by
  obtain ⟨ts, rb, _, hget⟩ := toCamArena?_readback ha
  obtain ⟨x, y, hx, hy, rel⟩ := convStep_rel b rb (envAt_arena b hget) verified
    (fun i q hq => by
      obtain ⟨x, y, hx, hy, rel⟩ := valid i q hq
      exact ⟨x, y, (hget q.1).symm.trans hx, (hget q.2).symm.trans hy, rel⟩) step ok
  exact ⟨x, y, (hget p.1).trans hx, (hget p.2).trans hy, rel⟩

/-- Every successful conversion, independently of the choice of theory,
has witnesses in the actual lowered arena and the declared environment. -/
theorem checkAurmConvTape_sound (b : AurmBundle) {l r : Nat}
    (hc : checkAurmConvTape b = some (l, r)) :
    ∃ a : CamArena, toCamArena? b.camNodes = some a ∧ a.size = b.camNodes.size ∧
      ∃ lhs rhs, arenaGet? a l = some lhs ∧ arenaGet? a r = some rhs ∧
        ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs := by
  rw [checkAurmConvTape_eq_bind] at hc
  cases ha : toCamArena? b.camNodes with
  | none => rw [ha] at hc; cases hc
  | some a =>
    rw [ha] at hc
    change b.replay = _ at hc
    obtain ⟨ts, rb, size, hget⟩ := toCamArena?_readback ha
    refine ⟨a, rfl, size, ?_⟩
    have henv : b.toGlobalEnv = b.envAt a := by
      funext id
      unfold AurmBundle.toGlobalEnv
      rw [ha]
      rfl
    rw [henv]
    unfold AurmBundle.replay AurmBundle.replayRun at hc
    obtain ⟨out, hrun, hback⟩ := Option.bind_eq_some_iff.mp hc
    have valid := runConv_rel b rb (envAt_arena b hget) b.convSteps.size #[] .zero out
      (by intro i p h; simp at h) hrun
    rw [Array.back?] at hback
    obtain ⟨x, y, hx, hy, rel⟩ := valid _ _ hback
    exact ⟨x, y, (hget l).trans hx, (hget r).trans hy, rel⟩

/-- Always replay the conversion, then use the externally selected rule table.
Structural equality also binds the wire copy to this exact trust policy. -/
@[expose] def verifyDecoded (b : AurmBundle) (size : Nat) (rules : List RuleSchema) : Bool :=
  b.reflectionContextOk && ruleTableEq b.rules rules &&
  decide (b.usedArenaBytes size ≤ b.maxArenaBytes) &&
  decide (b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES) &&
  decide (∀ i : Fin b.camNodes.size, camNodeChildrenLt i.val (b.camNodes[i]'i.isLt) = true) &&
  (checkAurmConvTape b == some (b.targetConvLhsH, b.targetConvRhsH)) &&
  (checkArenaDerivTape b.groundArena rules b.maxTrust b.lobBudget b.derivSteps ==
    some b.targetConclH)

open Aurora.Prelude (Digest384 digest384Eq digest384Eq_eq_true_iff)

/-- Domain-separated Keccak-384 over the exact v2 rule section, including its
u16 count, prefixed by ASCII "AURMRUL2" and its u32 little-endian byte length.
An out-of-range caller table must never pin the truncated wire table. -/
@[expose] def computeRulesDigest384 (rules : List RuleSchema) : Digest384 :=
  let hash := Aurora.Exec.KeccakDuplexMerkle.keccak384Bytes
  if !ruleTableFits rules then hash "AURM-invalid".toUTF8 else
  let sectionBytes := rules.foldl encodeRule (wrU16 .empty rules.length)
  if sectionBytes.size > 16384 then hash "AURM-invalid".toUTF8 else
  hash (wrU32 "AURMRUL2".toUTF8 sectionBytes.size ++ sectionBytes)

/-- Select the caller-pinned wire mode. The pin is supplied independently
to the verifier and is never read from the certificate. -/
@[expose] def encodeAurmWithRuleDigest (b : AurmBundle) : ByteArray :=
  encodeAurmWithFlags 1 b

/-- The rule pin authenticates the ordered table, including trust levels
and Löb costs. The conversion and derivation must still replay in full. -/
@[expose] def verifyAurmBundleWithRuleDigest (expectedRuleDigest : Digest384)
    (bs : ByteArray) : Bool :=
  match decodeAurmWithFlags 1 bs with
  | none => false
  | some b => digest384Eq (computeRulesDigest384 b.rules) expectedRuleDigest &&
      verifyDecoded b bs.size b.rules

/-- Pinning authenticates a theory by digest. Semantic validity follows
from the soundness of the decoded rules at the declared trust ceiling. -/
theorem verifyAurmBundleWithRuleDigest_sound (pin : Digest384) (bs : ByteArray)
    (ok : verifyAurmBundleWithRuleDigest pin bs = true) :
    ∃ b, decodeAurmWithFlags 1 bs = some b ∧ computeRulesDigest384 b.rules = pin ∧
      checkAurmConvTape b = some (b.targetConvLhsH, b.targetConvRhsH) ∧
      (∃ a : CamArena, toCamArena? b.camNodes = some a ∧ a.size = b.camNodes.size ∧
        ∃ lhs rhs, arenaGet? a b.targetConvLhsH = some lhs ∧
          arenaGet? a b.targetConvRhsH = some rhs ∧ ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs) ∧
      checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
        some b.targetConclH ∧
      ∀ Sem, SoundRules Sem b.rules b.maxTrust →
        ∃ g, groundArenaDecode b.groundArena b.targetConclH = some g ∧ Sem g := by
  unfold verifyAurmBundleWithRuleDigest at ok
  cases hd : decodeAurmWithFlags 1 bs with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [verifyDecoded, Bool.and_eq_true, digest384Eq_eq_true_iff, beq_iff_eq] at ok
    obtain ⟨hp, ⟨⟨_, hc⟩, hr⟩⟩ := ok
    exact ⟨b, rfl, hp, hc, checkAurmConvTape_sound b hc, hr, fun Sem sound =>
      checkArenaDerivTape_sound Sem b.groundArena b.rules b.maxTrust sound
        b.lobBudget b.derivSteps hr⟩

/-- Custom interpretations require a caller-pinned table and its soundness
proof. The certificate cannot choose a higher trust ceiling. -/
@[expose] def verifyAurmBundleWithRules (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (m : ExecModel) (_sound : SoundRules Sem rules m)
    (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b => b.maxTrust.le m && verifyDecoded b bytes.size rules

theorem verifyAurmBundleWithRules_sound (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (m : ExecModel) (sound : SoundRules Sem rules m)
    (bytes : ByteArray) (ok : verifyAurmBundleWithRules Sem rules m sound bytes = true) :
    ∃ b, decodeAurm bytes = some b ∧ b.rules = rules ∧ b.maxTrust.le m = true ∧
      checkAurmConvTape b = some (b.targetConvLhsH, b.targetConvRhsH) ∧
      ∃ g, groundArenaDecode b.groundArena b.targetConclH = some g ∧ Sem g := by
  unfold verifyAurmBundleWithRules at ok
  cases hd : decodeAurm bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [verifyDecoded, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨hm, ⟨⟨⟨⟨⟨⟨_, pin⟩, _⟩, _⟩, _⟩, hc⟩, hr⟩⟩ := ok
    have hs : SoundRules Sem rules b.maxTrust := by
      intro i rule σ prems g hRule ht
      exact sound i rule σ prems g hRule (ExecModel.le_trans ht hm)
    exact ⟨b, rfl, eq_of_ruleTableEq pin, hm, hc,
      checkArenaDerivTape_sound Sem b.groundArena rules b.maxTrust hs b.lobBudget b.derivSteps hr⟩

@[expose] def verifyAurmBundle (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b => verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH)

/-- Conversion replay supplies the only leaf rule of the default theory.
The target derivation therefore has a concrete ConvRel interpretation without
requiring the sender to supply or justify any rules. -/
theorem verifyAurmBundle_sound (Sem : GroundTerm → Prop) (bytes : ByteArray)
    (hOk : verifyAurmBundle bytes = true) :
    ∃ b : AurmBundle,
      decodeAurm bytes = some b ∧
      b.usedArenaBytes bytes.size ≤ b.maxArenaBytes ∧
      b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES ∧
      (∀ i : Fin b.camNodes.size, ∀ e ∈ camKids b.camNodes[i], e.2 < i.val) ∧
      b.rules = trustedKernelRules b.targetConvLhsH b.targetConvRhsH ∧
      (∃ a : CamArena, toCamArena? b.camNodes = some a ∧ a.size = b.camNodes.size ∧
        (∃ lhs rhs, arenaGet? a b.targetConvLhsH = some lhs ∧
          arenaGet? a b.targetConvRhsH = some rhs ∧
          ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs) ∧
        ∃ g, groundArenaDecode b.groundArena b.targetConclH = some g ∧
          ConvEqSem a b.toGlobalEnv b.toUnfoldSet g) ∧
      checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
        some b.targetConclH ∧
      (SoundRules Sem b.rules b.maxTrust →
        ∃ concl, groundArenaDecode b.groundArena b.targetConclH = some concl ∧ Sem concl) := by
  unfold verifyAurmBundle at hOk
  cases hd : decodeAurm bytes with
  | none => rw [hd] at hOk; cases hOk
  | some b =>
    rw [hd] at hOk
    simp only [verifyDecoded, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOk
    obtain ⟨⟨⟨⟨⟨⟨_, hp⟩, hu⟩, hm⟩, ht⟩, hc⟩, hr⟩ := hOk
    have pin := eq_of_ruleTableEq hp
    have hr' := hr
    rw [← pin] at hr'
    refine ⟨b, rfl, hu, hm, ?_, pin, ?_, hr', fun rules =>
      checkArenaDerivTape_sound Sem b.groundArena b.rules b.maxTrust rules
        b.lobBudget b.derivSteps hr'⟩
    · intro i
      simpa only [camNodeChildrenLt, List.all_eq_true, decide_eq_true_eq] using ht i
    · obtain ⟨a, ha, sz, h⟩ := checkAurmConvTape_sound b hc
      refine ⟨a, ha, sz, h, ?_⟩
      obtain ⟨_, _, hx, hy, hrel⟩ := h
      exact checkArenaDerivTape_sound _ b.groundArena _ b.maxTrust
        (trustedKernelRules_sound (.intro hx hy hrel) b.maxTrust) b.lobBudget b.derivSteps hr

/-- The default codec preserves every section of every source-valid bundle.
Validity does not presuppose replay or any restrictions on the chosen theory. -/
theorem decodeAurm_encodeAurm (b : AurmBundle) (valid : ValidAurmBundle b) :
    decodeAurm (encodeAurm b) = some b :=
  decodeAurmWithFlags_encodeAurmWithFlags 0 b valid

theorem verifyAurmBundle_encodeAurm (b : AurmBundle) (valid : ValidAurmBundle b) :
    verifyAurmBundle (encodeAurm b) =
      verifyDecoded b b.encodedSize (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) := by
  unfold verifyAurmBundle
  rw [decodeAurm_encodeAurm b valid, encodeAurm, encodeAurmWithFlags_size 0 b valid.1.1]

theorem verifyAurmBundleWithRuleDigest_encode (b : AurmBundle) (pin : Digest384)
    (valid : ValidAurmBundle b) :
    verifyAurmBundleWithRuleDigest pin (encodeAurmWithRuleDigest b) =
      (digest384Eq (computeRulesDigest384 b.rules) pin &&
        verifyDecoded b b.encodedSize b.rules) := by
  unfold verifyAurmBundleWithRuleDigest encodeAurmWithRuleDigest
  rw [decodeAurmWithFlags_encodeAurmWithFlags 1 b valid, encodeAurmWithFlags_size 1 b valid.1.1]

/-- Only a matching external pin and a successful independent replay suffice.
This makes no injectivity assumption about the digest. -/
theorem verifyAurmBundleWithRuleDigest_encode_iff (b : AurmBundle) (pin : Digest384)
    (valid : ValidAurmBundle b) :
    verifyAurmBundleWithRuleDigest pin (encodeAurmWithRuleDigest b) = true ↔
      computeRulesDigest384 b.rules = pin ∧ verifyDecoded b b.encodedSize b.rules = true := by
  rw [verifyAurmBundleWithRuleDigest_encode b pin valid, Bool.and_eq_true,
    digest384Eq_eq_true_iff]

/-! ## Golden binary fixtures -/

@[expose] def auroracMicroC99Path : String := "c99/aurorac_micro.c"

@[expose] def appNode (op : AuroraOp) (args : List Nat)
    (weight : UInt64 := 1) (hidden : Bool := false) : AurmCamNode :=
  .opNode op (op.valence.zip args) weight hidden

@[expose] def lit (v : UInt64) : AurmCamNode := appNode (.kernel (.Prim64 (.lit v))) []
@[expose] def bin (op : BinPrim64) (x y : Nat) : AurmCamNode :=
  appNode (.kernel (.Prim64 (.bin op))) [x, y]

/-- A ground conversion fact names the very handles checked in section 4.
The last node is its converse, available only through a symmetry step. -/
@[expose] def convGround (l r : Nat) : GroundArena :=
  ⟨#[⟨l, #[]⟩, ⟨r, #[]⟩, ⟨convEqTag, #[0, 1]⟩, ⟨convEqTag, #[1, 0]⟩]⟩

@[expose] def sampleDerivTape : Array DerivTapeEntry := #[⟨0, [], [], 2⟩]

@[expose] def sample (camNodes : Array AurmCamNode) (targetConvLhsH targetConvRhsH : Nat)
    (convSteps : Array AurmConvStep) : AurmBundle :=
  { maxTrust := .kernelOnly, maxArenaBytes := 65536, lobBudget := 0,
    camNodes, envEntries := #[], targetConvLhsH, targetConvRhsH, convSteps,
    groundArena := convGround targetConvLhsH targetConvRhsH,
    rules := trustedKernelRules targetConvLhsH targetConvRhsH, targetConclH := 2,
    derivSteps := sampleDerivTape }

@[expose] def diamondFlatCam : Array AurmCamNode :=
  #[lit 2, lit 3, bin .add 0 1, lit 5, bin .add 2 2, bin .add 3 3, lit 10]

@[expose] def diamondBundle : AurmBundle :=
  sample diamondFlatCam 4 6
    #[.prim64Bin .add 2 3, .sweepCong 4 5, .prim64Bin .add 5 6, .trans 1 2]

/-- (x+3)(x+5) = x*x + 8*x + c precisely for c = 15. -/
@[expose] def polynomialBundle (c : UInt64) : AurmBundle :=
  sample #[.bvar 0 false, lit 3, lit 5, bin .add 0 1, bin .add 0 2, bin .mul 3 4,
    bin .mul 0 0, lit 8, bin .mul 7 0, bin .add 6 8, lit c, bin .add 9 10]
    5 11 #[.normPolyEq 5 11]

/-- The call site cannot authorize unfolding. The environment may do so. -/
@[expose] def cutBundle (allowed : Bool) : AurmBundle :=
  let nodes := #[lit 10, lit 5, .bvar 0 false, bin .add 2 1,
    appNode (.kernel (.Cut .pos)) [0, 0, 3], bin .add 0 1, lit 15,
    appNode (.kernel (.Const ⟨42, false, .M0⟩)) []]
  { sample nodes 7 6 #[.deltaUnfold 7 4, .betaCut 4 5, .normEval 5 6 2, .trans 0 1, .trans 3 2]
    with envEntries := #[⟨42, 4, true, allowed⟩] }

/-- One real operator of each family. The mux congruence transports the
literal computation through a weighted, hidden extension with three children. -/
@[expose] def allTags : Array AurmCamNode :=
  #[.bvar 0 false, lit 2, lit 3, bin .add 1 2, lit 5,
    appNode (.kernel (.Univ 1 true)) [],
    appNode (.kernel .Hom) [5, 0, 1],
    appNode (.kernel (.Coh 2)) [0, 1],
    appNode (.kernel (.Data 42 1)) [5],
    appNode (.kernel (.Con 6 2)) [1, 2],
    appNode (.kernel (.ElimPos .need [2])) [9, 5, 0],
    appNode (.kernel (.Codata 99 1)) [5],
    appNode (.kernel (.Cocase [2, 1])) [1, 0],
    appNode (.kernel (.Obs 3 1)) [12, 1],
    appNode (.kernel (.Isect .ipair)) [7, 8],
    appNode (.kernel (.Shift .upNeg)) [14],
    appNode (.kernel (.Cut .neg)) [1, 5, 0],
    appNode (.kernel (.Const ⟨7, true, .G⟩)) [],
    appNode (.kernel (.CertCut 17)) [16, 17],
    appNode (.readReg 7) [],
    appNode (.memLoad 4 8) [19, 0],
    appNode (.shiftCommit 9 0xfedcba9876543210 true) [20, 0],
    appNode (.squeezeChal .gf2_192 3) [0],
    appNode (.bridgeCut .intRing .fp61 61) [22, 0],
    appNode (.thetaLoop 42 7) [23, 0, 1],
    appNode (.parCommit [4, 7] true) [24, 21, 2, 0],
    appNode (.coSubCut 9 42 77 true) [25, 24, 0],
    appNode (.gammaMux true) [26, 3, 3] 17 true,
    appNode (.gammaMux true) [26, 4, 4] 17 true,
    appNode (.bridgeCut .gf2 .intRing 32) [27, 0],
    appNode (.bridgeCut .gf2 .intRing 32) [28, 0]]

@[expose] def allTagsBundle : AurmBundle :=
  sample allTags 29 30 #[.prim64Bin .add 3 4, .refl 26, .congKids 27 28 [1, 0, 0],
    .refl 0, .congKids 29 30 [2, 3]]

@[expose] def chargedBundle (budget : Nat) : AurmBundle :=
  { diamondBundle with
    maxTrust := .leanKernel
    lobBudget := budget
    derivSteps := #[⟨0, [], [], 2⟩, ⟨1, [(0, 0), (1, 1)], [0], 3⟩,
                   ⟨1, [(0, 1), (1, 0)], [1], 2⟩] }

@[expose] def testBundle1_validDiamondSweep := encodeAurm diamondBundle
@[expose] def testBundle2_validNormEvalAndDeriv := encodeAurm (cutBundle true)
@[expose] def testBundle3_badSealSpoof := encodeAurm (cutBundle false)
@[expose] def testBundle4_badTransMismatch := encodeAurm
  (sample diamondFlatCam 2 6 #[.prim64Bin .add 2 3, .prim64Bin .add 5 6, .trans 0 1])
@[expose] def testBundle5_badForwardCycle := encodeAurm (sample diamondFlatCam 0 0 #[.symm 0])
@[expose] def testBundle6_badForgedConcl := encodeAurm { diamondBundle with targetConclH := 3 }
@[expose] def validPoly := encodeAurm (polynomialBundle 15)
@[expose] def validTags := encodeAurm allTagsBundle
@[expose] def badQuota := encodeAurm { diamondBundle with maxArenaBytes := 128 }
@[expose] def badLob := encodeAurm (chargedBundle 1)
@[expose] def badPoly := encodeAurm (polynomialBundle 16)

@[expose] def goldenVectors : List (String × ByteArray × Bool) :=
  [("valid_0.aurm", testBundle1_validDiamondSweep, true),
   ("valid_1.aurm", validPoly, true),
   ("valid_2.aurm", testBundle2_validNormEvalAndDeriv, true),
   ("valid_3.aurm", validTags, true),
   ("bad_4.aurm", testBundle3_badSealSpoof, false),
   ("bad_5.aurm", badQuota, false),
   ("bad_6.aurm", badLob, false),
   ("bad_7.aurm", badPoly, false)]

theorem wireWidth_boundary :
    ({ diamondBundle with targetConclH := 65535, lobBudget := 4294967295 } : AurmBundle).wireFits = true ∧
    encodeAurm { diamondBundle with targetConclH := 65538 } = .empty ∧
    encodeAurm { diamondBundle with lobBudget := 4294967296 } = .empty := by decide +kernel

/-- Compute the local verifier once per fixture. The wire roundtrip and the
final byte cursor follow symbolically for every bundle. -/
private theorem verifyFixture (b : AurmBundle) (expected : Bool)
    (checked : ValidAurmBundle b ∧
      verifyDecoded b b.encodedSize (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) = expected) :
    verifyAurmBundle (encodeAurm b) = expected :=
  (verifyAurmBundle_encodeAurm b checked.1).trans checked.2

theorem testBundle1_accepted : verifyAurmBundle testBundle1_validDiamondSweep = true := by
  unfold testBundle1_validDiamondSweep
  apply verifyFixture
  decide +kernel

theorem testBundle2_accepted : verifyAurmBundle testBundle2_validNormEvalAndDeriv = true := by
  unfold testBundle2_validNormEvalAndDeriv
  apply verifyFixture
  decide +kernel

theorem testBundle3_rejected : verifyAurmBundle testBundle3_badSealSpoof = false := by
  unfold testBundle3_badSealSpoof
  apply verifyFixture
  decide +kernel

theorem testBundle4_rejected : verifyAurmBundle testBundle4_badTransMismatch = false := by
  unfold testBundle4_badTransMismatch
  apply verifyFixture
  decide +kernel

theorem testBundle5_rejected : verifyAurmBundle testBundle5_badForwardCycle = false := by
  unfold testBundle5_badForwardCycle
  apply verifyFixture
  decide +kernel

theorem testBundle6_rejected : verifyAurmBundle testBundle6_badForgedConcl = false := by
  unfold testBundle6_badForgedConcl
  apply verifyFixture
  decide +kernel

theorem polynomial_accepted : verifyAurmBundle validPoly = true := by
  unfold validPoly
  apply verifyFixture
  decide +kernel

theorem allTags_valid : ValidAurmBundle allTagsBundle := by decide +kernel

theorem allTags_wire : FitsAurmWire allTagsBundle := allTags_valid.1

theorem allTags_accepted : verifyAurmBundle validTags = true := by
  rw [validTags, verifyAurmBundle_encodeAurm allTagsBundle allTags_valid]
  decide +kernel

theorem quota_rejected : verifyAurmBundle badQuota = false := by
  unfold badQuota verifyAurmBundle decodeAurm encodeAurm
  rw [decodeAurmWithFlags_quota _ _ (by decide +kernel), ite_eq_right (by decide +kernel)]

theorem lob_rejected : verifyAurmBundle badLob = false := by
  unfold badLob
  apply verifyFixture
  decide +kernel

theorem lob_exact_accepted : verifyAurmBundle (encodeAurm (chargedBundle 2)) = true := by
  apply verifyFixture
  decide +kernel

theorem polynomial_rejected : verifyAurmBundle badPoly = false := by
  unfold badPoly
  apply verifyFixture
  decide +kernel

theorem testBundles_kernel_verdicts :
    goldenVectors.all (fun (_, bs, expected) => verifyAurmBundle bs == expected) = true := by
  simp only [goldenVectors, List.all_cons, List.all_nil, testBundle1_accepted, polynomial_accepted,
    testBundle2_accepted, allTags_accepted, testBundle3_rejected, quota_rejected, lob_rejected,
    polynomial_rejected]
  rfl

theorem allTags_roundtrip : (decodeAurm validTags).map AurmBundle.camNodes = some allTags := by
  rw [validTags, decodeAurm_encodeAurm _ allTags_valid]
  rfl

theorem testBundle1_end_to_end_sound :
    ∃ b : AurmBundle, decodeAurm testBundle1_validDiamondSweep = some b ∧
      b.usedArenaBytes testBundle1_validDiamondSweep.size ≤ b.maxArenaBytes ∧
      b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES ∧
      b.rules = trustedKernelRules b.targetConvLhsH b.targetConvRhsH ∧
      (∃ lhs rhs, decodeCamAt b.camNodes b.targetConvLhsH = some lhs ∧
        decodeCamAt b.camNodes b.targetConvRhsH = some rhs ∧
        ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs) ∧
      ∃ a g, toCamArena? b.camNodes = some a ∧
        groundArenaDecode b.groundArena b.targetConclH = some g ∧
        ConvEqSem a b.toGlobalEnv b.toUnfoldSet g := by
  obtain ⟨b, hd, hu, hm, _, pin, ⟨a, ha, _, ⟨l, r, hl, hr, hc⟩, g, hg, sem⟩, _, _⟩ :=
    verifyAurmBundle_sound eqGroundSem _ testBundle1_accepted
  refine ⟨b, hd, hu, hm, pin, ⟨l, r, ?_, ?_, hc⟩, a, g, ha, hg, sem⟩
  · unfold decodeCamAt
    rw [ha]
    exact hl
  · unfold decodeCamAt
    rw [ha]
    exact hr

theorem diamondBundle_validPair_witness :
    ∃ (b : AurmBundle) (a : CamArena),
      decodeAurm testBundle1_validDiamondSweep = some b ∧
      toCamArena? b.camNodes = some a ∧
      ValidPair b a (b.targetConvLhsH, b.targetConvRhsH) := by
  obtain ⟨b, hd, _, _, _, ⟨l, r, hl, hr, hc⟩, a, _, ha, _, _⟩ := testBundle1_end_to_end_sound
  unfold decodeCamAt at hl hr
  rw [ha] at hl hr
  have hEnv : b.toGlobalEnv = b.envAt a := by
    funext id; simp [AurmBundle.toGlobalEnv, ha]
  rw [hEnv] at hc
  exact ⟨b, a, hd, ha, l, r, hl, hr, hc⟩

end Aurora.MicroKernel.AuroracMicro

end
