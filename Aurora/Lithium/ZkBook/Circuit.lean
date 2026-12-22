module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Regions
public import Aurora.Exec.CircuitKnowledgeWire
public import Aurora.OS.Kernel.Ratchet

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

end Aurora.Lithium
end
