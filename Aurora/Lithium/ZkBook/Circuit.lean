module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Regions
public import Aurora.Exec.CircuitKnowledgeWire
public import Aurora.OS.Kernel.Ratchet
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.MicroKernel.AurmHead
import all Aurora.MicroKernel.AurmWire

/-! # The book receiver and upgrade claims

`BookStatement.verify` is the whole receiver: the public check of the
statement, the 256-query profile, and the byte verifier of the dynamic
circuit proof. It never sees a private wire.

`zkBook_accepts` says what acceptance gives. Either the extractor returns
wires that carry a valid book, or the accepted transcript contains one of the
named algebraic or recursive collisions. The theorem does not bound how often
an adversary finds such a collision. That bound is the soundness budget of
the proof system, see `Aurora.Exec.CircuitSecurity` for its present state.

An upgrade claim ties the conclusion of a book to a cost ratchet. The cost
check reads only public data and is made by the receiver directly.
-/

set_option autoImplicit false

public section
namespace Aurora.Lithium

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.OS
open Aurora.Exec.Circuit384
open ZkCircuit

namespace ZkCircuit.BookStatement

/-- Accept proof bytes for a book. -/
@[expose] def verify (S : BookStatement) (raw : ByteArray) : Bool :=
  S.publicOk && S.statement.shipped && verifyCircuitBytes384 S.statement raw

/-- The accepted transcript hides a false opening or a false assignment
behind one of the collisions located by the proof system's own analysis. -/
@[expose] def Collision (S : BookStatement) (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder) : Prop :=
  ∃ p, decodeCircuit384 S.statement raw = some p ∧
    (AlgebraicCharge S.statement p log ∨ RecursiveCharge S.statement p log decoder)

end ZkCircuit.BookStatement

/-- **An accepted book proof carries a valid book**, or exhibits a collision.
The wires are the ones the extractor reads from `log`. The statement holds for
every log, but it says something only for the log of compression calls made
before the commitment: a log that does not open the committed table counts as
a collision. -/
theorem zkBook_accepts (S : BookStatement) (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder) (ok : S.verify raw = true) :
    (∃ p w, decodeCircuit384 S.statement raw = some p ∧
      extractCircuitWitness384 S.statement p.root log = some w ∧ S.Valid w.privWires ∧
      S.circuit.evalClear F S.inputs w.privWires = true) ∨ S.Collision raw log decoder := by
  simp only [BookStatement.verify, Bool.and_eq_true] at ok
  obtain ⟨⟨pub, _⟩, bytes⟩ := ok
  obtain ⟨p, parsed, found | bad⟩ := verifyCircuitBytes384_cover S.statement raw log decoder bytes
  · obtain ⟨w, extracted, valid⟩ := found
    simp only [ValidCircuitWitness, Bool.and_eq_true] at valid
    exact .inl ⟨p, w, parsed, extracted, zkBookCircuit_sat_implies_valid S _ pub valid.2, valid.2⟩
  · exact .inr ⟨p, parsed, bad⟩

/-- The same statement about the goal: its conclusion is true under every
interpretation for which its rules are sound. -/
theorem zkBook_true (S : BookStatement) (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder) (ok : S.verify raw = true)
    (Sem : GroundTerm → Prop) (sound : RootedRulesSound S.goal Sem) :
    Sem S.goal.conclusion ∨ S.Collision raw log decoder := by
  have pub : S.publicOk = true := by
    simp only [BookStatement.verify, Bool.and_eq_true] at ok
    exact ok.1.1
  rcases zkBook_accepts S raw log decoder ok with ⟨_, w, _, _, _, sat⟩ | bad
  · exact .inl (book_sound S w.privWires pub sat Sem sound)
  · exact .inr bad

/-! ## Upgrades -/

structure UpgradeClaim where
  book : BookStatement
  cost : RatchetCostClaim

@[expose] def digestWordFact (w : UInt64) : GroundTerm :=
  .sym 105 [.sym (w.toNat % 4294967296) [], .sym (w.toNat / 4294967296) []]

/-- All four words survive the 32-bit atom width of the proof format. -/
@[expose] def upgradeConclusion (c : RatchetCostClaim) : GroundTerm :=
  .sym 104 [.sym c.oldCost [], .sym c.requiredDrop [], .sym c.maxAstNodes [],
    digestWordFact c.claimedDigest.w0, digestWordFact c.claimedDigest.w1,
    digestWordFact c.claimedDigest.w2, digestWordFact c.claimedDigest.w3]

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
  (sub : RatchetSubmission FloorInv old) (c : UpgradeClaim)

/-- The part of an upgrade the receiver decides on public data: the book
concludes exactly this cost claim, and the claim passes the cost ratchet. -/
@[expose] def UpgradeClaim.costOk : Bool :=
  decide (c.book.goal.conclusion = upgradeConclusion c.cost) &&
  isJudgeOk (checkRatchetBundleCost old c.book.goal.trust c.book.goal.fuel c.cost sub)

/-- The receiver of an upgrade proof. -/
@[expose] def UpgradeClaim.verify (raw : ByteArray) : Bool :=
  c.costOk old sub && c.book.verify raw

private theorem ok_of_isJudgeOk {Err : Type} {v : JudgeVerdict Err} (h : isJudgeOk v = true) :
    v = .ok := by
  cases v with
  | ok => rfl
  | refused e => cases h

theorem UpgradeClaim.costOk_spec (ok : c.costOk old sub = true) :
    c.book.goal.conclusion = upgradeConclusion c.cost ∧
    checkRatchetBundleCost old c.book.goal.trust c.book.goal.fuel c.cost sub = .ok := by
  simp only [UpgradeClaim.costOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, ok_of_isJudgeOk ok.2⟩

/-- The cost drop and the floor need no assumption about the proof system.
The truth of the claim's book holds up to a collision. -/
theorem zkBook_upgrade_sound (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder) (Sem : GroundTerm → Prop)
    (sound : RootedRulesSound c.book.goal Sem) (ok : c.verify old sub raw = true) :
    (Sem (upgradeConclusion c.cost) ∨ c.book.Collision raw log decoder) ∧
    bundleMeasure canonicalCostWeights sub.candidate < bundleMeasure canonicalCostWeights old ∧
    ∀ φ δ initial v final obs, bundleExec sub.candidate φ δ initial = (.ok v final, obs) →
      FloorInv v (obsProj final) := by
  simp only [UpgradeClaim.verify, Bool.and_eq_true] at ok
  obtain ⟨bound, accepted⟩ := c.costOk_spec old sub ok.1
  obtain ⟨_, _, _, _, cert, _, _, positive, drop⟩ :=
    checkRatchetBundleCost_sound old c.book.goal.trust c.book.goal.fuel c.cost sub accepted
  refine ⟨bound ▸ zkBook_true c.book raw log decoder ok.2 Sem sound,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) drop, ?_⟩
  intro φ δ initial v final obs exec
  obtain ⟨prev, seen, runOld, proj⟩ := cert.forward_sim φ δ initial v final obs exec
  rw [proj]
  exact cert.floor_sound φ δ initial v prev seen runOld

/-! ## Finder-Bound, Version-Pinned, Private-Candidate Upgrade Claims (`FinderUpgradeCostClaim`) -/

/-- Encode every bit of a 256-bit `Hash256` into a 4-child `GroundTerm` (arity `4 ≤ MAX_ARITY = 8`),
where each 64-bit limb is split into two 32-bit atoms via `digestWordFact`. -/
@[expose] def digest256Fact (d : Aurora.Prelude.Hash256) : GroundTerm :=
  .sym 110 [digestWordFact d.w0, digestWordFact d.w1, digestWordFact d.w2, digestWordFact d.w3]

theorem digestWordFact_injective {w₁ w₂ : UInt64}
    (h : digestWordFact w₁ = digestWordFact w₂) : w₁ = w₂ := by
  unfold digestWordFact at h
  injection h with _ hArgs
  injection hArgs with hLo hRest
  injection hRest with hHi _
  injection hLo with eLo _
  injection hHi with eHi _
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show w₁.toNat = w₂.toNat
  calc w₁.toNat
      = w₁.toNat % 4294967296 + 4294967296 * (w₁.toNat / 4294967296) :=
        (Nat.mod_add_div w₁.toNat 4294967296).symm
    _ = w₂.toNat % 4294967296 + 4294967296 * (w₂.toNat / 4294967296) := by rw [eLo, eHi]
    _ = w₂.toNat := Nat.mod_add_div w₂.toNat 4294967296

theorem digest256Fact_injective {d₁ d₂ : Aurora.Prelude.Hash256}
    (h : digest256Fact d₁ = digest256Fact d₂) : d₁ = d₂ := by
  unfold digest256Fact at h
  injection h with _ hArgs
  injection hArgs with h0 r0
  injection r0 with h1 r1
  injection r1 with h2 r2
  injection r2 with h3 _
  rcases d₁ with ⟨a0, a1, a2, a3⟩
  rcases d₂ with ⟨b0, b1, b2, b3⟩
  dsimp only at h0 h1 h2 h3
  rw [digestWordFact_injective h0, digestWordFact_injective h1,
      digestWordFact_injective h2, digestWordFact_injective h3]

/-- Finder-bound, version-pinned upgrade cost claim binding:
- `finder`: bounty hunter's 256-bit payout/identity digest (defeating mempool MEV front-running);
- `oldCodeDigest`: 256-bit digest of the installed baseline code (defeating cross-version replay);
- `newCodeDigest`: 256-bit digest of the private candidate code;
- `oldCost`, `requiredDrop`, `maxAstNodes`: public cost baseline, strict drop, and AST ceiling. -/
structure FinderUpgradeCostClaim where
  finder        : Aurora.Prelude.Hash256
  oldCodeDigest : Aurora.Prelude.Hash256
  newCodeDigest : Aurora.Prelude.Hash256
  oldCost       : Nat
  requiredDrop  : Nat
  maxAstNodes   : Nat
  deriving DecidableEq, Repr

/-- Ground conclusion `.sym 111 [...]` (arity `6 ≤ MAX_ARITY = 8`) pinning all 256 bits of
`finder`, `oldCodeDigest`, and `newCodeDigest` via `digest256Fact`, together with `oldCost`,
`requiredDrop`, and `maxAstNodes`. -/
@[expose] def finderUpgradeConclusion (c : FinderUpgradeCostClaim) : GroundTerm :=
  .sym 111 [digest256Fact c.finder, digest256Fact c.oldCodeDigest, digest256Fact c.newCodeDigest,
    .sym c.oldCost [], .sym c.requiredDrop [], .sym c.maxAstNodes []]

theorem finderUpgradeConclusion_injective {c₁ c₂ : FinderUpgradeCostClaim}
    (h : finderUpgradeConclusion c₁ = finderUpgradeConclusion c₂) : c₁ = c₂ := by
  unfold finderUpgradeConclusion at h
  injection h with _ a0
  injection a0 with hf a1
  injection a1 with ho a2
  injection a2 with hn a3
  injection a3 with hc a4
  injection a4 with hd a5
  injection a5 with hm _
  injection hc with ec _
  injection hd with ed _
  injection hm with em _
  rcases c₁ with ⟨f1, o1, n1, c1, d1, m1⟩
  rcases c₂ with ⟨f2, o2, n2, c2, d2, m2⟩
  dsimp only at hf ho hn ec ed em
  rw [digest256Fact_injective hf, digest256Fact_injective ho, digest256Fact_injective hn,
      ec, ed, em]

/-- Witness-private upgrade claim pairing a `BookStatement` with its public `FinderUpgradeCostClaim`.
Carries **zero** plaintext `RatchetSubmission` or `UpgradeBundle` on the wire! -/
structure PrivateUpgradeClaim where
  book : BookStatement
  cost : FinderUpgradeCostClaim

mutual
  private theorem schemaEq_refl : (s : SchemaTerm) → schemaEq s s = true
    | .mvar i => beq_self_eq_true i
    | .sym _ xs => by
      simp only [schemaEq, beq_self_eq_true, Bool.true_and]
      exact schemaListEq_refl xs

  private theorem schemaListEq_refl : (xs : List SchemaTerm) → schemaListEq xs xs = true
    | [] => rfl
    | x :: xs => by
      simp only [schemaListEq, schemaEq_refl x, Bool.true_and]
      exact schemaListEq_refl xs
end

theorem ruleTableEq_refl : (rs : List RuleSchema) → ruleTableEq rs rs = true
  | [] => rfl
  | ⟨_, _, _, ps, p⟩ :: rs => by
    simp only [ruleTableEq, beq_self_eq_true, schemaListEq_refl ps, schemaEq_refl p,
      ruleTableEq_refl rs, Bool.and_self]

theorem ruleTableEq_iff {xs ys : List RuleSchema} :
    ruleTableEq xs ys = true ↔ xs = ys :=
  ⟨eq_of_ruleTableEq, fun h => h ▸ ruleTableEq_refl xs⟩

/-- Computable prefix check on CAM arena node lists (`xs <+: ys`). -/
@[expose] def isArenaPrefix :
    List Aurora.Core.ABT.ArenaNode24 → List Aurora.Core.ABT.ArenaNode24 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && isArenaPrefix xs ys

theorem isArenaPrefix_iff {xs ys : List Aurora.Core.ABT.ArenaNode24} :
    isArenaPrefix xs ys = true ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp [isArenaPrefix]
  | cons x xs ih => cases ys <;> simp [isArenaPrefix, ih]

/-- For a reflective upgrade the receiver also fixes the public conversion
endpoints, integer sums and settlement coefficients. Private tape entries,
hidden nodes and derivation choices remain unconstrained here. -/
structure PinnedBookProjection where
  lhs : Nat
  rhs : Nat
  convRoot : Nat
  settlement : FinderUpgradeCostClaim
  exactSums : List (UInt64 × UInt64 × UInt64)
  bindings : Array W

/-- Verifier-owned kernel policy for witness-private upgrades (`PinnedUpgradePolicy`):
pins the installed baseline (`expectedOldDigest`, `expectedOldCost`), the AST node ceiling
(`maxAstNodes`), the `.kernelOnly` trust tier (enforced directly in `publicCostOk`), the exact
kernel rule registry (`pinnedRules`), the public global environment (`pinnedEnv`), the public CAM
arena prefix (`pinnedArenaPrefix`), and the allowed public cut table entries (`pinnedPayloads`). -/
structure PinnedUpgradePolicy where
  expectedOldDigest : Aurora.Prelude.Hash256
  expectedOldCost   : Nat
  maxAstNodes       : Nat
  pinnedRules       : List RuleSchema
  pinnedEnv         : List Aurora.MicroKernel.AuroracMicro.AurmEnvEntry
  pinnedArenaPrefix : Array Aurora.Core.ABT.ArenaNode24
  pinnedPayloads    : List CertCutPayload
  projection : Option PinnedBookProjection := none

/-- A projection describes the entire public prefix. In particular the
submitter cannot omit the sums or replace the optimized root by a reflexivity. -/
@[expose] def PinnedUpgradePolicy.checkProjection (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) : Bool :=
  match policy.projection with
  | none => true
  | some p =>
    decide (u.book.goal.arena.nodes = policy.pinnedArenaPrefix ∧
      u.book.goal.lhs = p.lhs ∧ u.book.goal.rhs = p.rhs ∧ u.book.goal.convRoot = p.convRoot ∧
      u.cost = p.settlement ∧ u.book.exactSums = p.exactSums ∧ u.book.bindings = p.bindings)

/-- Verifier-owned public policy, cost, and attribution check on a `PrivateUpgradeClaim`:
enforces `.kernelOnly` trust, exact `pinnedRules` & `pinnedEnv` equality, `pinnedArenaPrefix`
prefix inclusion, `payload ∈ pinnedPayloads`, `u.cost.maxAstNodes ≤ policy.maxAstNodes`, strict
positive drop within `expectedOldCost`, exact 256-bit `oldCodeDigest` & `finder` match, and exact
`finderUpgradeConclusion` binding. -/
@[expose] def PrivateUpgradeClaim.publicCostOk (u : PrivateUpgradeClaim)
    (policy : PinnedUpgradePolicy)
    (expectedFinder : Aurora.Prelude.Hash256) : Bool :=
  decide (u.book.goal.trust = .kernelOnly) &&
  ruleTableEq u.book.goal.rules policy.pinnedRules &&
  decide (u.book.goal.env.toList = policy.pinnedEnv) &&
  isArenaPrefix policy.pinnedArenaPrefix.toList u.book.goal.arena.nodes.toList &&
  decide (u.book.goal.payload ∈ policy.pinnedPayloads) &&
  decide (u.cost.maxAstNodes ≤ policy.maxAstNodes) &&
  decide (0 < u.cost.requiredDrop) &&
  decide (u.cost.requiredDrop ≤ policy.expectedOldCost) &&
  Aurora.OS.digest256Eq u.cost.oldCodeDigest policy.expectedOldDigest &&
  decide (u.cost.oldCost = policy.expectedOldCost) &&
  Aurora.OS.digest256Eq u.cost.finder expectedFinder &&
  decide (u.book.goal.conclusion = finderUpgradeConclusion u.cost)

/-- **Witness-Private Upgrade Receiver (`verifyPrivateUpgrade`):**
Verifies a `PrivateUpgradeClaim` and raw ZK circuit proof bytes `raw` against the verifier's
pinned `PinnedUpgradePolicy` and `expectedFinder` — taking **zero** plaintext `RatchetSubmission`,
`UpgradeBundle`, or intermediate conversion tape on the wire! -/
@[expose] def verifyPrivateUpgrade (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (expectedFinder : Aurora.Prelude.Hash256)
    (raw : ByteArray) : Bool :=
  u.publicCostOk policy expectedFinder && (policy.checkProjection u && u.book.verify raw)

/-- Verifier-side soundness of a `PinnedUpgradePolicy` under ground interpretation `Sem`:
depends **exclusively** on the verifier's `policy.{pinnedRules, pinnedEnv, pinnedArenaPrefix, pinnedPayloads}`
at `.kernelOnly` trust — **never** on any untrusted prover `PrivateUpgradeClaim`! -/
structure PinnedPolicySound (policy : PinnedUpgradePolicy) (Sem : GroundTerm → Prop) : Prop where
  ordinary : SoundRules Sem policy.pinnedRules .kernelOnly
  conv : ∀ (arena : Aurora.Core.ABT.HomoiconicArena) (convRoot lhs rhs : Nat)
      (b : Aurora.MicroKernel.AuroracMicro.AurmBundle),
    policy.pinnedArenaPrefix.toList <+: arena.nodes.toList →
    b.envEntries.toList = policy.pinnedEnv →
    b.camNodes = arena.nodes →
    b.convSteps.size = convRoot + 1 →
    (∃ a, Aurora.MicroKernel.AuroracMicro.toCamArena? arena.nodes = some a ∧
      ConvEqSem a b.toGlobalEnv b.toUnfoldSet (convEq lhs rhs)) →
    Sem (.sym 107 [.sym convRoot [], convEq lhs rhs])
  cut : ∀ payload ∈ policy.pinnedPayloads,
    CertCutMeaning payload →
    Sem (.sym 108 [.sym (cutReference payload).1 [], .sym (cutReference payload).2 []])

/-- Any `u` passing `u.publicCostOk policy expectedFinder` inherits `RootedRulesSound u.book.goal Sem`
directly from the verifier's `PinnedPolicySound policy Sem`. -/
theorem PinnedPolicySound.toRootedRulesSound {policy : PinnedUpgradePolicy}
    {Sem : GroundTerm → Prop} (hs : PinnedPolicySound policy Sem)
    {u : PrivateUpgradeClaim} {expectedFinder : Aurora.Prelude.Hash256}
    (hPol : u.publicCostOk policy expectedFinder = true) :
    RootedRulesSound u.book.goal Sem := by
  unfold PrivateUpgradeClaim.publicCostOk at hPol
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPol
  rcases hPol with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTrust, hRulesB⟩, hEnv⟩, hPrefB⟩, hPayMem⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hRules : u.book.goal.rules = policy.pinnedRules := eq_of_ruleTableEq hRulesB
  have hPref : policy.pinnedArenaPrefix.toList <+: u.book.goal.arena.nodes.toList :=
    isArenaPrefix_iff.mp hPrefB
  refine
    { ordinary := by
        rw [hRules, hTrust]
        exact hs.ordinary
      conv := by
        intro b hbEnv hbCam hbLen hConv
        exact hs.conv u.book.goal.arena u.book.goal.convRoot u.book.goal.lhs u.book.goal.rhs b
          hPref ((congrArg Array.toList hbEnv).trans hEnv) hbCam hbLen hConv
      cut := hs.cut u.book.goal.payload hPayMem }

/-- Genuine candidate-backed semantic contract (`FinderUpgradeSem FloorInv old Sem`) for
witness-private upgrades of installed baseline `old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec`:
ties `Sem (finderUpgradeConclusion cl)` to an actual private candidate `cand` and
`ParetoRatchetCert FloorInv old cand` with matching `newCodeDigest = termStructuralDigest cand.term`,
`termNodeCount cand.term ≤ cl.maxAstNodes`, and genuine `bundleMeasure` cost drop (never a dummy
`newCost := 0` scalar). -/
@[expose] def FinderUpgradeSem
    {Sig : AlgSig} [DigestRegime Sig]
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (Sem : GroundTerm → Prop) : Prop :=
  ∀ cl : FinderUpgradeCostClaim,
    Sem (finderUpgradeConclusion cl) →
    cl.oldCodeDigest = old.codeDigest →
    cl.oldCost = bundleMeasure canonicalCostWeights old →
    ∃ (cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
      (_cert : ParetoRatchetCert FloorInv old cand),
      cand.codeDigest = cl.newCodeDigest ∧
      cand.codeDigest = termStructuralDigest cand.term ∧
      termNodeCount cand.term ≤ cl.maxAstNodes ∧
      bundleMeasure canonicalCostWeights cand + cl.requiredDrop ≤
        bundleMeasure canonicalCostWeights old

/-- Canonical ground interpretation for witness-private upgrades of an installed `old` bundle:
interprets `.sym 107` as valid CAM conversions, `.sym 108` as valid cut refutations, and
`finderUpgradeConclusion cl` as existence of a genuine `ParetoRatchetCert`-backed candidate `cand`. -/
@[expose] def canonicalPrivateUpgradeSem
    {Sig : AlgSig} [DigestRegime Sig]
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (policy : PinnedUpgradePolicy) : GroundTerm → Prop :=
  fun t =>
    (∃ (arena : Aurora.Core.ABT.HomoiconicArena) (convRoot lhs rhs : Nat)
        (b : Aurora.MicroKernel.AuroracMicro.AurmBundle),
      t = .sym 107 [.sym convRoot [], convEq lhs rhs] ∧
      policy.pinnedArenaPrefix.toList <+: arena.nodes.toList ∧
      b.envEntries.toList = policy.pinnedEnv ∧
      b.camNodes = arena.nodes ∧
      b.convSteps.size = convRoot + 1 ∧
      ∃ a, Aurora.MicroKernel.AuroracMicro.toCamArena? arena.nodes = some a ∧
        ConvEqSem a b.toGlobalEnv b.toUnfoldSet (convEq lhs rhs)) ∨
    (∃ payload ∈ policy.pinnedPayloads,
      t = .sym 108 [.sym (cutReference payload).1 [], .sym (cutReference payload).2 []] ∧
      CertCutMeaning payload) ∨
    (∃ (cl : FinderUpgradeCostClaim)
        (cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
        (_cert : ParetoRatchetCert FloorInv old cand),
      t = finderUpgradeConclusion cl ∧
      cl.oldCodeDigest = old.codeDigest ∧
      cl.oldCost = bundleMeasure canonicalCostWeights old ∧
      cand.codeDigest = cl.newCodeDigest ∧
      cand.codeDigest = termStructuralDigest cand.term ∧
      termNodeCount cand.term ≤ cl.maxAstNodes ∧
      bundleMeasure canonicalCostWeights cand + cl.requiredDrop ≤
        bundleMeasure canonicalCostWeights old)

theorem canonicalPrivateUpgradeSem_sound
    {Sig : AlgSig} [DigestRegime Sig]
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (policy : PinnedUpgradePolicy)
    (hEmptyRules : policy.pinnedRules = []) :
    PinnedPolicySound policy (canonicalPrivateUpgradeSem FloorInv old policy) ∧
    FinderUpgradeSem FloorInv old (canonicalPrivateUpgradeSem FloorInv old policy) := by
  refine ⟨?_, ?_⟩
  · refine
      { ordinary := by
          rw [hEmptyRules]
          intro idx r _ _ _ hNth
          cases idx <;> cases hNth
        conv := fun arena convRoot lhs rhs b hPref hEnv hCam hLen hConv =>
          Or.inl ⟨arena, convRoot, lhs, rhs, b, rfl, hPref, hEnv, hCam, hLen, hConv⟩
        cut := fun payload hMem hMean =>
          Or.inr (Or.inl ⟨payload, hMem, rfl, hMean⟩) }
  · intro cl hSem _ _
    rcases hSem with ⟨_, _, _, _, _, hEq, _⟩ | ⟨_, _, hEq, _⟩ |
      ⟨cl', cand, cert, hEq, _, _, hDig, hCanon, hNodes, hDrop⟩
    · cases hEq
    · cases hEq
    · have hSame := finderUpgradeConclusion_injective hEq
      subst hSame
      exact ⟨cand, cert, hDig, hCanon, hNodes, hDrop⟩

/-- Closed non-vacuous witness inhabiting `PinnedPolicySound` and `FinderUpgradeSem` on
`witnessOldBundle` (`bundleMeasure = 6`) ↝ `witnessNewBundle` (`bundleMeasure = 1 > 0`,
`requiredDrop = 5`, `paretoRatchetCert_nontrivial_witness`). -/
theorem finderUpgradeSem_nontrivial_witness :
    let finder : Aurora.Prelude.Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
    let policy : PinnedUpgradePolicy :=
      { expectedOldDigest := witnessOldBundle.codeDigest
        expectedOldCost   := bundleMeasure canonicalCostWeights witnessOldBundle
        maxAstNodes       := 10
        pinnedRules       := []
        pinnedEnv         := []
        pinnedArenaPrefix := #[]
        pinnedPayloads    := [] }
    let Sem := canonicalPrivateUpgradeSem witnessFloorInv witnessOldBundle policy
    let cl : FinderUpgradeCostClaim :=
      { finder        := finder
        oldCodeDigest := witnessOldBundle.codeDigest
        newCodeDigest := witnessNewBundle.codeDigest
        oldCost       := bundleMeasure canonicalCostWeights witnessOldBundle
        requiredDrop  := 5
        maxAstNodes   := 10 }
    PinnedPolicySound policy Sem ∧
    FinderUpgradeSem witnessFloorInv witnessOldBundle Sem ∧
    Sem (finderUpgradeConclusion cl) ∧
    bundleMeasure canonicalCostWeights witnessNewBundle = 1 ∧
    bundleMeasure canonicalCostWeights witnessOldBundle = 6 := by
  intro finder policy Sem cl
  obtain ⟨hPol, hSem⟩ :=
    canonicalPrivateUpgradeSem_sound witnessFloorInv witnessOldBundle policy rfl
  have hInhab : Sem (finderUpgradeConclusion cl) :=
    Or.inr (Or.inr ⟨cl, witnessNewBundle, paretoRatchetCert_nontrivial_witness,
      rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩)
  exact ⟨hPol, hSem, hInhab, by decide, by decide⟩

/-- **Soundness of Witness-Private Upgrade Verification (`privateUpgrade_sound`):**
Requires `PinnedPolicySound policy Sem` **only on the verifier's `PinnedUpgradePolicy`** (never on
the untrusted prover's `u.book.goal`!). Every `(u, raw)` accepted by `verifyPrivateUpgrade` either
exhibits a named proof-system collision `u.book.Collision raw log decoder` or establishes existence
of a genuine private candidate `cand` and `ParetoRatchetCert FloorInv old cand` satisfying:
- `cand.codeDigest = u.cost.newCodeDigest = termStructuralDigest cand.term`,
- `termNodeCount cand.term ≤ u.cost.maxAstNodes ≤ policy.maxAstNodes`,
- strict cost drop `bundleMeasure canonicalCostWeights cand + u.cost.requiredDrop ≤ bundleMeasure canonicalCostWeights old`,
- Pareto `wcetSteps` / `memAccesses` non-regression, and `FloorInv` preservation on every run! -/
theorem privateUpgrade_sound
    {Sig : AlgSig} [DigestRegime Sig]
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (policy : PinnedUpgradePolicy)
    (hPolDig : policy.expectedOldDigest = old.codeDigest)
    (hPolCost : policy.expectedOldCost = bundleMeasure canonicalCostWeights old)
    (u : PrivateUpgradeClaim)
    (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Aurora.Exec.Scaled384.Decoder)
    (Sem : GroundTerm → Prop)
    (sound : PinnedPolicySound policy Sem)
    (hSem : FinderUpgradeSem FloorInv old Sem)
    (ok : verifyPrivateUpgrade policy u expectedFinder raw = true) :
    u.book.goal.trust = .kernelOnly ∧
    u.book.goal.rules = policy.pinnedRules ∧
    u.book.goal.env.toList = policy.pinnedEnv ∧
    policy.pinnedArenaPrefix.toList <+: u.book.goal.arena.nodes.toList ∧
    u.book.goal.payload ∈ policy.pinnedPayloads ∧
    u.cost.maxAstNodes ≤ policy.maxAstNodes ∧
    u.cost.finder = expectedFinder ∧
    u.cost.oldCodeDigest = old.codeDigest ∧
    u.cost.oldCost = bundleMeasure canonicalCostWeights old ∧
    0 < u.cost.requiredDrop ∧
    u.cost.requiredDrop ≤ bundleMeasure canonicalCostWeights old ∧
    u.book.goal.conclusion = finderUpgradeConclusion u.cost ∧
    ((Sem (finderUpgradeConclusion u.cost) ∧
      ∃ (cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
        (_cert : ParetoRatchetCert FloorInv old cand),
        cand.codeDigest = u.cost.newCodeDigest ∧
        cand.codeDigest = termStructuralDigest cand.term ∧
        termNodeCount cand.term ≤ u.cost.maxAstNodes ∧
        termNodeCount cand.term ≤ policy.maxAstNodes ∧
        bundleMeasure canonicalCostWeights cand + u.cost.requiredDrop ≤
          bundleMeasure canonicalCostWeights old ∧
        bundleMeasure canonicalCostWeights cand < bundleMeasure canonicalCostWeights old ∧
        (dynamicCostProfile cand.term).wcetSteps ≤ (dynamicCostProfile old.term).wcetSteps ∧
        (dynamicCostProfile cand.term).memAccesses ≤ (dynamicCostProfile old.term).memAccesses ∧
        (∀ φ δ st v stNew obsNew,
          bundleExec cand φ δ st = (.ok v stNew, obsNew) → FloorInv v (obsProj stNew))) ∨
     u.book.Collision raw log decoder) := by
  have hSplit := Bool.and_eq_true_iff.mp ok
  have hPolOk : u.publicCostOk policy expectedFinder = true := hSplit.1
  have hBook : u.book.verify raw = true := (Bool.and_eq_true_iff.mp hSplit.2).2
  have hRootedSound : RootedRulesSound u.book.goal Sem := sound.toRootedRulesSound hPolOk
  unfold PrivateUpgradeClaim.publicCostOk at hPolOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPolOk
  rcases hPolOk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTrust, hRulesB⟩, hEnv⟩, hPrefB⟩, hPayMem⟩, hAstLe⟩, hPos⟩, hLe⟩, hOldDig⟩,
      hOldCost⟩, hFinder⟩, hConcl⟩
  have hRules : u.book.goal.rules = policy.pinnedRules := eq_of_ruleTableEq hRulesB
  have hPref : policy.pinnedArenaPrefix.toList <+: u.book.goal.arena.nodes.toList :=
    isArenaPrefix_iff.mp hPrefB
  have hEqOld : u.cost.oldCodeDigest = old.codeDigest :=
    ((Aurora.OS.digest256Eq_eq_true_iff _ _).mp hOldDig).trans hPolDig
  have hEqCost : u.cost.oldCost = bundleMeasure canonicalCostWeights old :=
    hOldCost.trans hPolCost
  have hEqFinder : u.cost.finder = expectedFinder :=
    (Aurora.OS.digest256Eq_eq_true_iff _ _).mp hFinder
  have hLeMeasure : u.cost.requiredDrop ≤ bundleMeasure canonicalCostWeights old :=
    hPolCost ▸ hLe
  refine ⟨hTrust, hRules, hEnv, hPref, hPayMem, hAstLe, hEqFinder, hEqOld, hEqCost,
    hPos, hLeMeasure, hConcl, ?_⟩
  rcases zkBook_true u.book raw log decoder hBook Sem hRootedSound with hTrue | hCol
  · rw [hConcl] at hTrue
    obtain ⟨cand, cert, hNewDig, hCanon, hCandNodes, hDrop⟩ :=
      hSem u.cost hTrue hEqOld hEqCost
    refine .inl ⟨hTrue, cand, cert, hNewDig, hCanon, hCandNodes,
      Nat.le_trans hCandNodes hAstLe, hDrop, by omega,
      cert.wcet_noninc, cert.mem_noninc, ?_⟩
    intro φ δ st v stNew obsNew hExec
    exact (pareto_ratchet_sandwiches_semantics cert φ δ st).2.2.2.2 v stNew obsNew hExec
  · exact .inr hCol

/-- **Unconditional Injected-Rule Refusal (`privateUpgrade_injected_rule_refused`):**
Any prover submission `u` whose `u.book.goal.rules` differs from the verifier's `policy.pinnedRules`
(for example by injecting a fabricated rule not in `policy.pinnedRules`) is unconditionally
rejected (`verifyPrivateUpgrade policy u expectedFinder raw = false`), regardless of `raw`! -/
theorem privateUpgrade_injected_rule_refused (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hInjected : u.book.goal.rules ≠ policy.pinnedRules) :
    verifyPrivateUpgrade policy u expectedFinder raw = false := by
  cases h : verifyPrivateUpgrade policy u expectedFinder raw with
  | false => rfl
  | true =>
    have hPol := (Bool.and_eq_true_iff.mp h).1
    unfold PrivateUpgradeClaim.publicCostOk at hPol
    simp only [Bool.and_eq_true] at hPol
    have hEq : u.book.goal.rules = policy.pinnedRules :=
      eq_of_ruleTableEq hPol.1.1.1.1.1.1.1.1.1.1.2
    exact False.elim (hInjected hEq)

/-- **Unconditional Elevated-Trust Refusal (`privateUpgrade_elevated_trust_refused`):**
Any prover submission requesting trust above `.kernelOnly` (`u.book.goal.trust ≠ .kernelOnly`)
is unconditionally rejected (`= false`). -/
theorem privateUpgrade_elevated_trust_refused (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hTrust : u.book.goal.trust ≠ .kernelOnly) :
    verifyPrivateUpgrade policy u expectedFinder raw = false := by
  cases h : verifyPrivateUpgrade policy u expectedFinder raw with
  | false => rfl
  | true =>
    have hPol := (Bool.and_eq_true_iff.mp h).1
    unfold PrivateUpgradeClaim.publicCostOk at hPol
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPol
    exact False.elim (hTrust hPol.1.1.1.1.1.1.1.1.1.1.1)

/-- **Unconditional Excess-AST-Ceiling Refusal (`privateUpgrade_excess_astNodes_refused`):**
Any prover submission claiming `u.cost.maxAstNodes > policy.maxAstNodes` is rejected (`= false`). -/
theorem privateUpgrade_excess_astNodes_refused (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hOver : policy.maxAstNodes < u.cost.maxAstNodes) :
    verifyPrivateUpgrade policy u expectedFinder raw = false := by
  cases h : verifyPrivateUpgrade policy u expectedFinder raw with
  | false => rfl
  | true =>
    have hPol := (Bool.and_eq_true_iff.mp h).1
    unfold PrivateUpgradeClaim.publicCostOk at hPol
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPol
    have hLe : u.cost.maxAstNodes ≤ policy.maxAstNodes := hPol.1.1.1.1.1.1.2
    omega

/-- **Unconditional Mempool Front-Running Refusal (`privateUpgrade_front_run_refused`):**
Any thief `finder₂ ≠ u.cost.finder` attempting to submit `(u, raw)` under their own payout digest
is unconditionally rejected (`verifyPrivateUpgrade policy u finder₂ raw = false`), regardless of `raw`! -/
theorem privateUpgrade_front_run_refused (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (finder₂ : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hThief : finder₂ ≠ u.cost.finder) :
    verifyPrivateUpgrade policy u finder₂ raw = false := by
  cases h : verifyPrivateUpgrade policy u finder₂ raw with
  | false => rfl
  | true =>
    have hPol := (Bool.and_eq_true_iff.mp h).1
    unfold PrivateUpgradeClaim.publicCostOk at hPol
    simp only [Bool.and_eq_true] at hPol
    have hEq : u.cost.finder = finder₂ :=
      (Aurora.OS.digest256Eq_eq_true_iff _ _).mp hPol.1.2
    exact False.elim (hThief hEq.symm)

/-- **Unconditional Cross-Version / Stale-Baseline Replay Refusal (`privateUpgrade_stale_oldDigest_refused`):**
Whenever the installed code digest in `policy` has advanced (`policy.expectedOldDigest ≠ u.cost.oldCodeDigest`),
`verifyPrivateUpgrade` unconditionally returns `false`! -/
theorem privateUpgrade_stale_oldDigest_refused (policy : PinnedUpgradePolicy)
    (u : PrivateUpgradeClaim) (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hStale : policy.expectedOldDigest ≠ u.cost.oldCodeDigest) :
    verifyPrivateUpgrade policy u expectedFinder raw = false := by
  cases h : verifyPrivateUpgrade policy u expectedFinder raw with
  | false => rfl
  | true =>
    have hPol := (Bool.and_eq_true_iff.mp h).1
    unfold PrivateUpgradeClaim.publicCostOk at hPol
    simp only [Bool.and_eq_true] at hPol
    have hEq : u.cost.oldCodeDigest = policy.expectedOldDigest :=
      (Aurora.OS.digest256Eq_eq_true_iff _ _).mp hPol.1.1.1.2
    exact False.elim (hStale hEq.symm)

/-- Minimal self-contained `BookStatement` concluding `conclusion` (carrying a fabricated rule
`convFact ∧ cutFact ⊢ conclusion`, used to verify `privateUpgrade_injected_rule_refused`!). -/
@[expose] def samplePrivateBook (conclusion : GroundTerm) : BookStatement :=
  let bare : RootedGoal :=
    { arena := { nodes := #[.opNode (.kernel (.Prim64 (.lit 0))) [] 1 false]
                 summaries := #[], digests := #[] }
      env := #[]
      lhs := 0
      rhs := 0
      convRoot := 1
      payload := .lrat ⟨11, [[⟨0, true⟩], [⟨0, false⟩]]⟩ ⟨11, []⟩
      conclusion := conclusion
      trust := .kernelOnly
      rules := []
      fuel := 45
      lobCap := 3 }
  let g : RootedGoal :=
    { bare with
      rules := [⟨2, .kernelOnly, 0,
        ObjectRules.patterns [bare.convFact, bare.cutFact],
        ObjectRules.pattern conclusion⟩] }
  let (xs, conv) := appendGround #[] g.convFact
  let (ys, cut) := appendGround xs g.cutFact
  let (zs, target) := appendGround ys conclusion
  { goal := g, vars := 1, rupSteps := 1, rupHints := 2, hidden := 0, hbits := 1,
    prims := [], convSteps := 1, ground := ⟨zs⟩,
    insts := [⟨0, [], [], conv⟩, ⟨1, [], [], cut⟩, ⟨2, [], [conv, cut], target⟩],
    stepCost := 1, target := target, derivSteps := 3, logQueries := shippedLogQueries }

/-- **`samplePrivateBook` Backdoor Rule Rejection (`privateUpgrade_sampleBook_injected_rule_refused`):**
Whenever the verifier's `policy.pinnedRules` does not contain `samplePrivateBook`'s fabricated rule
`0 ≡ 0 ∧ cutFact ⊢ finderUpgradeConclusion fc` (e.g. `policy.pinnedRules = []`),
`verifyPrivateUpgrade` unconditionally rejects `samplePrivateBook` (`= false`) for every `raw`! -/
theorem privateUpgrade_sampleBook_injected_rule_refused
    (policy : PinnedUpgradePolicy) (fc : FinderUpgradeCostClaim)
    (expectedFinder : Aurora.Prelude.Hash256) (raw : ByteArray)
    (hNotPinned : ∀ r ∈ (samplePrivateBook (finderUpgradeConclusion fc)).goal.rules,
      r ∉ policy.pinnedRules) :
    verifyPrivateUpgrade policy ⟨samplePrivateBook (finderUpgradeConclusion fc), fc⟩
      expectedFinder raw = false := by
  apply privateUpgrade_injected_rule_refused
  intro hEq
  let sb := samplePrivateBook (finderUpgradeConclusion fc)
  have hMem : ∀ r ∈ sb.goal.rules, r ∈ policy.pinnedRules := fun r hr => hEq ▸ hr
  rcases hHead : sb.goal.rules with _ | ⟨r₀, _⟩
  · cases hHead
  · exact hNotPinned r₀ (hHead ▸ .head _) (hMem r₀ (hHead ▸ .head _))

/-- Closed Gate-4 witness exercising `PinnedUpgradePolicy`, `privateUpgrade_injected_rule_refused`
(showing `samplePrivateBook` is rejected by a clean `pinnedRules := []` kernel policy!),
`privateUpgrade_front_run_refused`, and `privateUpgrade_stale_oldDigest_refused`! -/
theorem privateUpgrade_sample_witness :
    let finder₁ : Aurora.Prelude.Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
    let finder₂ : Aurora.Prelude.Hash256 := ⟨0x99, 0x22, 0x33, 0x44⟩
    let oldDig  : Aurora.Prelude.Hash256 := ⟨0x01, 0x02, 0x03, 0x04⟩
    let newDig  : Aurora.Prelude.Hash256 := ⟨0x05, 0x06, 0x07, 0x08⟩
    let staleDig : Aurora.Prelude.Hash256 := ⟨oldDig.w0 + 1, oldDig.w1, oldDig.w2, oldDig.w3⟩
    let fc : FinderUpgradeCostClaim := ⟨finder₁, oldDig, newDig, 6, 5, 10⟩
    let sb := samplePrivateBook (finderUpgradeConclusion fc)
    let u : PrivateUpgradeClaim := ⟨sb, fc⟩
    let cleanPolicy : PinnedUpgradePolicy :=
      { expectedOldDigest := oldDig
        expectedOldCost   := 6
        maxAstNodes       := 10
        pinnedRules       := []
        pinnedEnv         := []
        pinnedArenaPrefix := sb.goal.arena.nodes
        pinnedPayloads    := [sb.goal.payload] }
    let matchingPolicy : PinnedUpgradePolicy := { cleanPolicy with pinnedRules := sb.goal.rules }
    let stalePolicy : PinnedUpgradePolicy := { matchingPolicy with expectedOldDigest := staleDig }
    u.book.publicOk = true ∧
    verifyPrivateUpgrade cleanPolicy u finder₁ ByteArray.empty = false ∧
    u.publicCostOk matchingPolicy finder₁ = true ∧
    verifyPrivateUpgrade matchingPolicy u finder₂ ByteArray.empty = false ∧
    verifyPrivateUpgrade stalePolicy u finder₁ ByteArray.empty = false := by
  intro finder₁ finder₂ oldDig newDig staleDig fc sb u cleanPolicy matchingPolicy stalePolicy
  have hPub : u.book.publicOk = true := by decide
  have hInjRefused : verifyPrivateUpgrade cleanPolicy u finder₁ ByteArray.empty = false :=
    privateUpgrade_sampleBook_injected_rule_refused cleanPolicy fc finder₁ ByteArray.empty
      (fun _ _ hIn => by cases hIn)
  have hMatchOk : u.publicCostOk matchingPolicy finder₁ = true := by
    unfold PrivateUpgradeClaim.publicCostOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, ruleTableEq_refl _⟩, rfl⟩,
      isArenaPrefix_iff.mpr ⟨[], List.append_nil _⟩⟩, .head _⟩,
      Nat.le_refl 10⟩, by decide⟩, by decide⟩,
      (Aurora.OS.digest256Eq_eq_true_iff _ _).mpr rfl⟩, rfl⟩,
      (Aurora.OS.digest256Eq_eq_true_iff _ _).mpr rfl⟩, rfl⟩
  have hNeF : finder₂ ≠ u.cost.finder := by
    intro h; exact absurd (congrArg Aurora.Prelude.Hash256.w0 h) (by decide)
  have hNeD : stalePolicy.expectedOldDigest ≠ u.cost.oldCodeDigest := by
    intro h
    have hw := congrArg Aurora.Prelude.Hash256.w0 h
    dsimp only [stalePolicy, staleDig, u, fc] at hw
    have hNat := congrArg UInt64.toNat hw
    rw [UInt64.toNat_add] at hNat
    have hLt : oldDig.w0.toNat < UInt64.size := oldDig.w0.toBitVec.isLt
    have hSz : UInt64.size = 18446744073709551616 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1] at hNat
    omega
  exact ⟨hPub, hInjRefused, hMatchOk,
    privateUpgrade_front_run_refused matchingPolicy u finder₂ ByteArray.empty hNeF,
    privateUpgrade_stale_oldDigest_refused stalePolicy u finder₁ ByteArray.empty hNeD⟩

end Aurora.Lithium
end
