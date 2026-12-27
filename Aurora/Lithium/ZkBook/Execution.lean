module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Circuit

public section
namespace Aurora.Lithium

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.OS
open Aurora.Exec.Circuit384

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
  (sub : RatchetSubmission FloorInv old) (c : UpgradeClaim)

/-- Run the receiver of an upgrade proof under an executor. The executor is
an assumption only because its answer is believed. The party that produced the
proof bytes is not one. -/
@[expose] def UpgradeClaim.runUnder (X : Runner ByteArray) (executor : ExecModel) (raw : ByteArray) : Bool :=
  X.runs executor c.book.goal.fuel (c.verify old sub) raw

/-- An accepted upgrade adds one execution assumption, the executor that ran
the receiver. It lowers the measured cost and carries the installed floor
certificate, with its unilateral exit, to the candidate. The claim its book
concludes is true, up to a collision in the proof system. -/
theorem zkBook_install (Sem : GroundTerm → Prop) (sound : RootedRulesSound c.book.goal Sem)
    (live : FloorLiveCert FloorInv old) (X : Runner ByteArray) (basis : List ExecModel)
    (executor : ExecModel) (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder)
    (initial : LobCost X basis) (paid : LobCost X [executor])
    (ok : c.runUnder old sub X executor raw = true) :
    LobCost X (basis ++ [executor]) ∧
    (Sem (upgradeConclusion c.cost) ∨ c.book.Collision raw log decoder) ∧
    bundleMeasure canonicalCostWeights sub.candidate < bundleMeasure canonicalCostWeights old ∧
    ∃ next : FloorLiveCert FloorInv sub.candidate,
      next.exitPhi = live.exitPhi ∧ next.exitDelta = live.exitDelta ∧
      next.exitState = live.exitState ∧ next.exitValue = live.exitValue ∧
      next.exitObs = live.exitObs := by
  have accepted : c.verify old sub raw = true :=
    paid executor List.mem_cons_self c.book.goal.fuel (c.verify old sub) raw ok
  obtain ⟨truth, strict, _⟩ := zkBook_upgrade_sound old sub c raw log decoder Sem sound accepted
  simp only [UpgradeClaim.verify, Bool.and_eq_true] at accepted
  obtain ⟨_, checked⟩ := c.costOk_spec old sub accepted.1
  obtain ⟨_, _, _, _, cert, _⟩ :=
    checkRatchetBundleCost_sound old c.book.goal.trust c.book.goal.fuel c.cost sub checked
  exact ⟨(lobCost_union X basis [executor]).mpr ⟨initial, paid⟩, truth, strict,
    transportFloorLiveCert cert live, rfl, rfl, rfl, rfl, rfl⟩

/-- Execute the witness-private, policy-pinned, finder-bound upgrade receiver under `X`
(taking **zero** plaintext `RatchetSubmission` or `UpgradeBundle` on the wire!). -/
@[expose] def PrivateUpgradeClaim.runUnder (u : PrivateUpgradeClaim)
    (policy : PinnedUpgradePolicy)
    (expectedFinder : Aurora.Prelude.Hash256)
    (X : Runner ByteArray) (executor : ExecModel) (raw : ByteArray) : Bool :=
  X.runs executor u.book.goal.fuel
    (verifyPrivateUpgrade policy u expectedFinder) raw

/-- **Witness-Private Upgrade Installation Under `LobCost` (`zkBook_private_install`):**
Requires `PinnedPolicySound policy Sem` **exclusively** on the verifier's `PinnedUpgradePolicy`
(never on the untrusted wire `u.book.goal`!). Accepting `u.runUnder` under a trusted `executor`
adds `[executor]` to the `LobCost` basis, pins `.kernelOnly` trust and `policy.pinnedRules`, and
guarantees (up to a named proof-system collision `u.book.Collision`) existence of a genuine
private candidate `cand` with `cand.codeDigest = u.cost.newCodeDigest = termStructuralDigest cand.term`,
strict `bundleMeasure` cost drop `bundleMeasure cand + u.cost.requiredDrop ≤ bundleMeasure old`,
and a constructive **`FloorLiveCert FloorInv cand`** preserving `(exitPhi, exitDelta, exitState, exitValue, exitObs)`! -/
theorem zkBook_private_install
    (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
    (live : FloorLiveCert FloorInv old)
    (policy : PinnedUpgradePolicy)
    (hPolDig : policy.expectedOldDigest = old.codeDigest)
    (hPolCost : policy.expectedOldCost = bundleMeasure canonicalCostWeights old)
    (u : PrivateUpgradeClaim)
    (expectedFinder : Aurora.Prelude.Hash256)
    (Sem : GroundTerm → Prop)
    (sound : PinnedPolicySound policy Sem)
    (hSem : FinderUpgradeSem FloorInv old Sem)
    (X : Runner ByteArray) (basis : List ExecModel) (executor : ExecModel)
    (raw : ByteArray) (log : PreChallenge384) (decoder : Aurora.Exec.Scaled384.Decoder)
    (initial : LobCost X basis) (paid : LobCost X [executor])
    (ok : u.runUnder policy expectedFinder X executor raw = true) :
    LobCost X (basis ++ [executor]) ∧
    u.book.goal.trust = .kernelOnly ∧
    u.book.goal.rules = policy.pinnedRules ∧
    u.book.goal.env.toList = policy.pinnedEnv ∧
    policy.pinnedArenaPrefix.toList <+: u.book.goal.arena.nodes.toList ∧
    u.cost.maxAstNodes ≤ policy.maxAstNodes ∧
    u.cost.finder = expectedFinder ∧
    u.cost.oldCodeDigest = old.codeDigest ∧
    u.cost.oldCost = bundleMeasure canonicalCostWeights old ∧
    0 < u.cost.requiredDrop ∧
    ((Sem (finderUpgradeConclusion u.cost) ∧
      ∃ (cand : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
        (next : FloorLiveCert FloorInv cand),
        cand.codeDigest = u.cost.newCodeDigest ∧
        cand.codeDigest = termStructuralDigest cand.term ∧
        termNodeCount cand.term ≤ policy.maxAstNodes ∧
        bundleMeasure canonicalCostWeights cand + u.cost.requiredDrop ≤
          bundleMeasure canonicalCostWeights old ∧
        bundleMeasure canonicalCostWeights cand < bundleMeasure canonicalCostWeights old ∧
        next.exitPhi = live.exitPhi ∧
        next.exitDelta = live.exitDelta ∧
        next.exitState = live.exitState ∧
        next.exitValue = live.exitValue ∧
        next.exitObs = live.exitObs) ∨
     u.book.Collision raw log decoder) := by
  have accepted : verifyPrivateUpgrade policy u expectedFinder raw = true :=
    paid executor List.mem_cons_self u.book.goal.fuel (verifyPrivateUpgrade policy u expectedFinder) raw ok
  obtain ⟨hTrust, hRules, hEnv, hPref, _, hAstLe, hf, ho, hc, hp, _, _, hOut⟩ :=
    privateUpgrade_sound (FloorInv := FloorInv) old policy hPolDig hPolCost u expectedFinder
      raw log decoder Sem sound hSem accepted
  refine ⟨(lobCost_union X basis [executor]).mpr ⟨initial, paid⟩,
    hTrust, hRules, hEnv, hPref, hAstLe, hf, ho, hc, hp, ?_⟩
  rcases hOut with ⟨hSemTrue, cand, cert, hDig, hCanon, _, hMaxNodes, hDrop, hLt, _, _, _⟩ | hCol
  · exact .inl ⟨hSemTrue, cand, transportFloorLiveCert cert live,
      hDig, hCanon, hMaxNodes, hDrop, hLt, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inr hCol

theorem privateUpgrade_runUnder_front_run_refused (u : PrivateUpgradeClaim)
    (policy : PinnedUpgradePolicy)
    (finder₂ : Aurora.Prelude.Hash256)
    (X : Runner ByteArray) (executor : ExecModel) (raw : ByteArray)
    (paid : LobCost X [executor])
    (hThief : finder₂ ≠ u.cost.finder) :
    u.runUnder policy finder₂ X executor raw = false := by
  cases h : u.runUnder policy finder₂ X executor raw with
  | false => rfl
  | true =>
    have acc := paid executor List.mem_cons_self u.book.goal.fuel
      (verifyPrivateUpgrade policy u finder₂) raw h
    rw [privateUpgrade_front_run_refused policy u finder₂ raw hThief] at acc
    cases acc

theorem privateUpgrade_runUnder_injected_rule_refused (u : PrivateUpgradeClaim)
    (policy : PinnedUpgradePolicy)
    (expectedFinder : Aurora.Prelude.Hash256)
    (X : Runner ByteArray) (executor : ExecModel) (raw : ByteArray)
    (paid : LobCost X [executor])
    (hInjected : u.book.goal.rules ≠ policy.pinnedRules) :
    u.runUnder policy expectedFinder X executor raw = false := by
  cases h : u.runUnder policy expectedFinder X executor raw with
  | false => rfl
  | true =>
    have acc := paid executor List.mem_cons_self u.book.goal.fuel
      (verifyPrivateUpgrade policy u expectedFinder) raw h
    rw [privateUpgrade_injected_rule_refused policy u expectedFinder raw hInjected] at acc
    cases acc

end Aurora.Lithium
end
