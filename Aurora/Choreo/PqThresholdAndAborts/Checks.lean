module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.PqThresholdAndAborts

set_option autoImplicit false

public section
namespace Aurora.Choreo

/-! ### Rank two over ℤ[X]/(X² + 1), with nonadjacent signers

Seats 0 and 2 contribute public shares (1, 0) and (0, X). The first
response coordinate comes directly from the rejection sampler. -/
namespace PqExample

open Aurora.Proof.LatticeBackends Aurora.Proof.MBP Aurora.Prob.FinProb

@[expose] def poly (a b : Int) : NegacyclicElem 2 :=
  fun k => if k.val = 0 then a else b

@[expose] def pair (a b : NegacyclicElem 2) : Fin 2 → NegacyclicElem 2 :=
  fun i => if i.val = 0 then a else b

@[expose] def matrix : ModuleSisMatrix 2 2 2 where
  entry i j := if i = j then poly 1 0 else negacyclicZero 2

@[expose] def quorum : Quorum 2 4 where
  seats := [0, 2]
  nodup := by decide
  positive := by decide
  enough := by decide
  capacity := by decide

@[expose] def shift := negacyclicMul (poly 1 0) (poly 1 0)

theorem sampling_witness :
    (SampleDist.tv (pqAccepted 3 1 shift (by decide) (by decide))
      (pqUniformBox 2 2)).num = 0 ∧
    (pqAttempt 3 1 shift).card = 49 ∧
    ((pqAttempt 3 1 shift).probOf Option.isNone).num = 24 ∧
    pqResponse 3 1 shift (poly 1 (-1)) = some (poly 2 (-1)) ∧
    pqResponse 3 1 shift (poly 2 0) = none := by
  have h := rejectionSample_uniform_on_accept_box (γ := 3) (β := 1)
    (poly 1 0) (poly 1 0) (by decide) (by decide)
  refine ⟨h.1, pqAttempt_card 3 1 shift, h.2, ?_, rfl⟩
  change some (negacyclicAdd (poly 1 (-1)) shift) = _
  apply congrArg some
  funext k
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> decide

/-- The second seat also contributes `overlap` in the first coordinate. -/
@[expose] def attempt (mask overlap : NegacyclicElem 2) : PqRound 2 4 2 2 2 where
  Q := quorum
  q := 17
  γ := 3
  β := 1
  positive := by decide
  margin := by decide
  A := matrix
  key i := if i = 0 then pair (poly 1 0) (negacyclicZero 2)
           else pair (negacyclicZero 2) (poly 0 1)
  commit i := if i = 0 then pair mask (negacyclicZero 2)
              else pair overlap (poly 1 0)
  hash w := if w 1 0 = 1 then poly 1 0 else poly (-1) 0
  reply i := if i = 0 then
               (pqResponse 3 1 shift mask).map fun z => pair z (negacyclicZero 2)
             else if i = 2 then some (pair overlap (poly 1 1)) else none

@[expose] def accepted := attempt (poly 1 (-1)) (negacyclicZero 2)

@[expose] def malformed : PqRound 2 4 2 2 2 :=
  { accepted with reply := fun i =>
      if i = 2 then some (pair (negacyclicZero 2) (poly 1 (-1))) else accepted.reply i }

/-- Honest individual rejection, aggregate overflow and a failed equation have
distinct explanations. Only the failed equation supports a fault report. -/
theorem outcomes_witness :
    accepted.result = .signed ∧
    (attempt (poly 2 0) (negacyclicZero 2)).result = .retry ∧
    (attempt (poly 1 (-1)) (poly 1 0)).result = .retry ∧
    vecInfNorm (pair (negacyclicZero 2) (poly 1 (-1))) ≤ 2 ∧
    malformed.result = .fault 2 := by
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

/-- Both seats answer and seat 2 adds `1` to the first coordinate. -/
@[expose] def overflowed := attempt (poly 1 (-1)) (poly 1 0)

/-- The overflow retry sits in its window. Both shares pass at radius two, the aggregate
has norm above two and at most four, and it satisfies the verification equation at radius
four. No seat is named. -/
theorem overflow_window_witness :
    overflowed.result = .retry ∧ (∀ j ∈ overflowed.Q.seats, overflowed.responds j = true) ∧
    (∀ j ∈ overflowed.Q.seats, ¬ overflowed.Evidence j) ∧
    2 < vecInfNorm overflowed.response ∧ vecInfNorm overflowed.response ≤ 4 ∧
    PqValid 17 4 matrix overflowed.publicKey overflowed.commitment overflowed.challenge
      overflowed.response := by
  have again : overflowed.result = .retry := rfl
  have sent : ∀ j ∈ overflowed.Q.seats, overflowed.responds j = true := by decide
  obtain ⟨_, over, bound, _, valid⟩ := overflowed.retry_overflow_window again sent
  exact ⟨again, sent, (overflowed.retry_iff.mp again).1, over, bound, valid⟩

/-- Seat 0 applies the divided-radius rule to the mask of `overflowed` and sends nothing. -/
@[expose] def quiet : PqRound 2 4 2 2 2 :=
  { overflowed with reply := fun i => if i = 0 then none else overflowed.reply i }

/-- The first response has norm one and stays inside the divided box. -/
@[expose] def kept := attempt (poly 0 (-1)) (negacyclicZero 2)

/-- Two seats divide the verifier radius two into share radius one. The overflow of
`overflowed` now names seat 0, whose share of norm two passed the verifier-radius check.
A seat following the divided rule sends nothing instead and the retry shows its silence.
Shares of norm one sign, and the aggregate verifies at radius two. -/
theorem griefFree_witness :
    overflowed.shareRadius = 1 ∧
    overflowed.result = .retry ∧ overflowed.griefFreeResult = .fault 0 ∧
    quiet.griefFreeResult = .retry ∧ quiet.responds 0 = false ∧
    kept.griefFreeResult = .signed ∧
    PqValid 17 2 matrix kept.publicKey kept.commitment kept.challenge kept.response := by
  have signed : kept.griefFreeResult = .signed := rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, signed, kept.griefFreeSigned_valid signed⟩

/-- The second challenge is the alternative verifier coin at the same
commitment. It does not assert that a deterministic hash takes two values. -/
@[expose] def alternate := pair (poly 0 (-1)) (poly 1 (-1))

theorem transcript_witness :
    ModuleRankSafe 2 ∧
    PqValid 17 2 matrix accepted.publicKey accepted.commitment accepted.challenge accepted.response ∧
    PqValid 17 2 matrix accepted.publicKey accepted.commitment (poly (-1) 0) alternate := by
  exact ⟨moduleRankSafe_witness, by decide, by decide⟩

theorem relation_witness :
    IsModuleSisKernelSol 17 (pqAugmentedMatrix matrix accepted.publicKey) 4
      (vecSub (consFin accepted.challenge accepted.response) (consFin (poly (-1) 0) alternate)) := by
  obtain ⟨rank, h₁, h₂⟩ := transcript_witness
  have ne : accepted.challenge ≠ poly (-1) 0 := by
    intro h
    exact absurd (congrFun h 0) (by decide)
  have slack : 2 * max 2 1 < 17 := by decide
  obtain ⟨ran, eq⟩ := pqRbrGhost_extracts_pair (C := 1) rank slack
    (by decide) (by decide) ne h₁ h₂
  rw [← eq]
  exact ((pqRbrGhost matrix rank slack).pullWit _ _ _ ran ⟨alternate, h₂⟩).property

/-- The two signers submit responses. The first public check passes, the
second fails and the aggregator records the fault label of seat 2. -/
theorem projection_witness :
    malformed.tape = [true, true, false, true] ∧
    malformed.events.getLast? = some (.act 0 8) ∧
    ∃ net, eppBranching malformed.Q.choreo = some net ∧ DeadlockFree net ∧
      (∀ i, i ∈ net.support.keys ↔ i ≤ 4) ∧
      ∀ i, i ≤ 4 → replayBranch i malformed.events (net.endpoint i) = true := by
  obtain ⟨net, proj, free, support, replay, _⟩ :=
    thresholdMlDsaChoreo_epp_sound_and_blame_exact malformed
  exact ⟨rfl, rfl, net, proj, free, support, replay⟩

/-- Execute the finite oracle, field equations and endpoint interpreter together. -/
@[expose] def check : Bool :=
  let p := accepted.toPqSetup
  let masks := fun j : Fin 4 =>
    if j = 0 then pair (poly 1 (-1)) (negacyclicZero 2)
    else pair (negacyclicZero 2) (poly 1 0)
  let s := p.signer p.key masks
  let retry := p.signer p.key (fun j =>
    if j = 0 then pair (poly 2 0) (negacyclicZero 2) else masks j)
  let streams : AlgebraicStreams Int := ⟨fun _ _ => 0, fun b x y => if b = 0 then y else x,
    fun _ _ => true⟩
  let silent := p.signerGriefFree p.key masks
  let inside := p.signerGriefFree p.key (fun j =>
    if j = 0 then pair (poly 0 (-1)) (negacyclicZero 2) else masks j)
  let sampler := pqAttempt 3 1 shift
  let overflow := attempt (poly 1 (-1)) (poly 1 0)
  let rejected := attempt (poly 2 0) (negacyclicZero 2)
  match quorum.network with
  | none => false
  | some net =>
    let protocol := p.protocol Int net
    let endpoints := Choreo.runEndpoints intRingModel streams
      (protocol.toProver intRingModel streams s ()) protocol.toPublic () p.coins
    let wrong := protocol.toPublic.verify intRingModel streams ()
      ⟨s.commit, poly (-1) 0, s.respond (poly (-1) 0), ()⟩
    let divided := p.protocol Int net true
    let dividedRun := fun signer => (Choreo.runEndpoints intRingModel streams
      (divided.toProver intRingModel streams signer ()) divided.toPublic () p.coins).verdict
    net.support.keys == [0,1,2,3,4] &&
      [overflow, quiet, kept].all (fun r =>
        net.support.keys.all fun i => replayBranch i r.griefFreeEvents (net.endpoint i)) &&
      decide (overflow.griefFreeResult = .fault 0) &&
      (dividedRun s).any (fun out => decide (out.1.1 = .fault 0) && out.1.2.isNone) &&
      (dividedRun silent).any (fun out => decide (out.1.1 = .retry) && out.1.2.isNone) &&
      !(p.play silent).responds 0 &&
      (dividedRun inside).any (fun out => decide (out.1.1 = .signed) &&
        out.1.2.any fun sig => decide (PqValid 17 2 matrix accepted.publicKey
          sig.1 sig.2.1 sig.2.2)) &&
      (p.griefFreeAttempts [silent]).isNone &&
      (p.griefFreeAttempts [silent,inside]).any (fun r => r.griefFreeSignature.isSome) &&
      [accepted, rejected, overflow, malformed].all (fun r =>
        net.support.keys.all fun i => replayBranch i r.events (net.endpoint i)) &&
      endpoints.verdict.any (fun out => decide (out.1.1 = .signed) &&
        out.1.2.any fun sig => decide (PqValid 17 2 matrix accepted.publicKey
          sig.1 sig.2.1 sig.2.2)) &&
      wrong.isNone && (p.attempts [retry]).isNone &&
      (p.attempts [retry,s]).any (fun r => r.signature.isSome) &&
      decide (rejected.result = .retry) &&
      decide (overflow.result = .retry) && decide (malformed.result = .fault 2) &&
      sampler.card == 49 && (sampler.probOf Option.isNone).num == 24 &&
      (SampleDist.tv (pqAccepted 3 1 shift (by decide) (by decide)) (pqUniformBox 2 2)).num == 0

end PqExample
end Aurora.Choreo

end
