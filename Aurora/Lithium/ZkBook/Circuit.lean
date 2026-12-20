module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Regions
public import Aurora.Lithium.ZkBook.NetEval
public import Aurora.OS.Kernel.Ratchet

/-! # The twelve-region upgrade book

The entry region checks the cost ratchet and binds the candidate digest and
cost claim to the conclusion of the cited derivation. Its calls are the
schedule actually inlined by the compiler. Only the selected domain is run.
The caller supplies a typed ratchet submission with the installed floor,
a goal and an untrusted proof. A missing floor certificate fails closed.
The memory bound is on replay's packed arena, excluding the public inputs,
generated term, and host storage used for producing its operands. -/

public section
namespace Aurora.Lithium

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.OS
open Aurora.MicroKernel.AuroracMicro ZkCircuit

structure UpgradeClaim where
  goal : RootedGoal
  cost : RatchetCostClaim

@[expose] def digestWordFact (w : UInt64) : GroundTerm :=
  .sym 105 [.sym (w.toNat % 4294967296) [], .sym (w.toNat / 4294967296) []]

/-- All four words survive the 32-bit atom width of the proof format. -/
@[expose] def upgradeConclusion (c : RatchetCostClaim) : GroundTerm :=
  .sym 104 [.sym c.oldCost [], .sym c.requiredDrop [], .sym c.maxAstNodes [],
    digestWordFact c.claimedDigest.w0, digestWordFact c.claimedDigest.w1,
    digestWordFact c.claimedDigest.w2, digestWordFact c.claimedDigest.w3]

namespace ZkCircuit

@[expose] def digestRows (a b : Digest256) : List Row :=
  [eqRow a.w0.toNat b.w0.toNat, eqRow a.w1.toNat b.w1.toNat,
   eqRow a.w2.toNat b.w2.toNat, eqRow a.w3.toNat b.w3.toNat]

theorem digest_iff (a b : Digest256) :
    Valid (digestRows a b) ↔ digest256Eq a b = true := by
  simp [digestRows, digest256Eq, UInt64.toNat_inj, and_assoc]

end ZkCircuit

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
  (sub : RatchetSubmission FloorInv old) (c : UpgradeClaim) (p : RootedZkAuroraBundle)

@[expose] def ratchetRows : List Row :=
  let cand := sub.candidate
  [requireRow (decide (c.goal.conclusion = upgradeConclusion c.cost)),
   leRow (termNodeCount cand.term) c.goal.fuel,
   leRow (termNodeCount cand.term) c.cost.maxAstNodes,
   eqRow c.cost.oldCost (bundleMeasure canonicalCostWeights old)] ++
  digestRows cand.codeDigest (termStructuralDigest cand.term) ++
  digestRows cand.codeDigest c.cost.claimedDigest ++
  match sub.evidence with
  | none => [eqRow 0 1]
  | some cert =>
    [eqRow cert.requiredDrop c.cost.requiredDrop,
     leRow (bundleMeasure canonicalCostWeights cand + c.cost.requiredDrop) c.cost.oldCost]

private theorem refusal_iff (p : Prop) [Decidable p] (e : RatchetJudgeErr)
    (v : JudgeVerdict RatchetJudgeErr) :
    (if p then .refused e else v) = .ok ↔ ¬p ∧ v = .ok := by
  by_cases h : p <;> simp [h]

theorem ratchetRows_iff :
    Valid (ratchetRows old sub c) ↔
    c.goal.conclusion = upgradeConclusion c.cost ∧
    checkRatchetBundleCost old c.goal.trust c.goal.fuel c.cost sub = .ok := by
  simp only [ratchetRows, valid_append, valid_cons, valid_nil, and_true, eqRow_valid,
    leRow_valid, digest_iff, requireRow_valid, decide_eq_true_eq, checkRatchetBundleCost]
  simp only [refusal_iff, Nat.not_lt, Decidable.not_not]
  cases sub.evidence <;> simp [and_assoc]

/-- A region template is instantiated with its actual operand rows.
A malformed byte string or an invocation of a judge with the wrong payload
generates an unsatisfiable equality. -/
@[expose] def verifierRows (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (entry : List Row) (b : AurmBundle) : ZkAuroraRegionId → List Row
  | .r0Entry => entry
  | .r1ArenaHeader => headerRows g bundle b
  | .r2CamSummary => camRows g b
  | .r3SubstBypass => substRows b
  | .r4ConvDag => convRows g b
  | .r5DerivDag => derivRows g b
  | .r6LratRup => match bundle.payload with
    | .lrat cl cert => lratRows g.fuel cl cert
    | _ => [eqRow 0 1]
  | .r7Farkas => match bundle.payload with
    | .farkas cl cert => farkasRows g.fuel cl cert
    | _ => [eqRow 0 1]
  | .r8Grobner => match bundle.payload with
    | .grobner cl cert => grobnerRows g.fuel cl cert
    | _ => [eqRow 0 1]
  | .r9CcEqSat => match bundle.payload with
    | .cc cl cert => ccRows g.fuel cl cert
    | _ => [eqRow 0 1]
  | .r10SpaceBank => spaceRows bundle b
  | .r11LobBudget => lobRows g b

theorem selectedJudge_iff (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (entry : List Row) (b : AurmBundle) :
    Valid (verifierRows g bundle entry b bundle.payload.region) ↔
      checkCertCutPayload g.trust g.fuel bundle.payload = true := by
  rcases bundle with ⟨bs, cl⟩
  cases cl with
  | lrat c p => exact lrat_iff g.trust g.fuel c p
  | farkas c p => exact farkas_iff g.trust g.fuel c p
  | grobner c p => exact grobner_iff g.trust g.fuel c p
  | cc c p => exact cc_iff g.trust g.fuel c p

/-- All calls go from the entry to distinct leaves. A successful invocation
has a single root and exactly one incoming edge per non-entry activation. -/
structure ZkAuroraCircuitBook where
  region : ZkAuroraRegionId → List Row
  calls : List ZkAuroraRegionId

namespace ZkAuroraCircuitBook

variable (book : ZkAuroraCircuitBook)

@[expose] def activations : List ZkAuroraRegionId := .r0Entry :: book.calls
@[expose] def links : List (ZkAuroraRegionId × ZkAuroraRegionId) :=
  book.calls.map fun r => (.r0Entry, r)

@[expose] def regionTerm (r : ZkAuroraRegionId) : Program (ports (book.region r)) :=
  compile (book.region r)

@[expose] def regionNet (r : ZkAuroraRegionId) : OpenHypergraph.HNet stdAlgSig :=
  net (book.region r)

@[expose] def regionCsr (r : ZkAuroraRegionId) : OpenHypergraph.HHg stdAlgSig :=
  csr (book.region r)

@[expose] def rows : List Row := book.activations.flatMap book.region
@[expose] def term : Program (ports book.rows) := compile book.rows
@[expose] def inputs : PhiEnv (ports book.rows) := serialize book.rows

@[expose] def accepts (st : MachineState) : Prop :=
  (evalSem book.inputs .nil st book.term).1 = .ok true st

@[expose] def run (st : MachineState) : Bool :=
  match (evalSem book.inputs .nil st book.term).1 with
  | .ok result _ => result
  | .trapped .. => false

theorem run_iff (st : MachineState) : book.run st = true ↔ book.accepts st := by
  obtain ⟨v, hv⟩ := compileAt_pure book.rows book.inputs (fun x => x) st
  change (evalSem book.inputs .nil st book.term).1 = .ok v st at hv
  unfold run accepts
  rw [hv]
  cases v with
  | true => exact iff_of_true rfl rfl
  | false => constructor <;> intro h <;> cases h

theorem accepts_witness :
    (ZkAuroraCircuitBook.mk (fun _ => [⟨2, 3, 5⟩]) []).accepts
      witnessGenesisFloorLive.exitState :=
  (evalSem_iff [⟨2, 3, 5⟩] _).mpr ((valid_cons _ []).mpr ⟨rfl, valid_nil⟩)

/-- A second executable view uses the generated CSR directly. -/
@[expose] def runGraph : Bool := runCsr (csr book.rows) (serializeWords book.rows)

theorem runGraph_iff (st : MachineState) : book.runGraph = true ↔ book.accepts st :=
  runCsr_iff book.rows st

/-- The inlined acceptance test implies a successful run of every activated
region against that region's exact slice of inputs. -/
theorem activates (st : MachineState) (ok : book.accepts st) :
    ∀ r ∈ book.activations,
      (evalSem (serialize (book.region r)) .nil st (book.regionTerm r)).1 = .ok true st := by
  have all := (evalSem_iff book.rows st).mp ok
  intro r hr
  apply (evalSem_iff (book.region r) st).mpr
  intro row hm
  exact all row (List.mem_flatMap.mpr ⟨r, hr, hm⟩)

@[expose] def RootedExecution (st : MachineState) : Prop :=
  book.activations.Nodup ∧
  (∀ r ∈ book.activations, r = .r0Entry ∨ (.r0Entry, r) ∈ book.links) ∧
  (∀ r ∈ book.activations,
    (evalSem (serialize (book.region r)) .nil st (book.regionTerm r)).1 = .ok true st ∧
    runCsr (book.regionCsr r) (serializeWords (book.region r)) = true)

end ZkAuroraCircuitBook

@[expose] def regionCalls (payload : CertCutPayload) : List ZkAuroraRegionId :=
  [.r1ArenaHeader, .r2CamSummary, .r3SubstBypass, .r4ConvDag, .r5DerivDag,
   payload.region, .r10SpaceBank, .r11LobBudget]

@[expose] def compileBook (g : RootedGoal) (bundle : RootedZkAuroraBundle)
    (entry : List Row) : ZkAuroraCircuitBook :=
  ⟨match decodeAurm bundle.bytes with
    | none => fun _ => [eqRow 0 1]
    | some b => verifierRows g bundle entry b,
   regionCalls bundle.payload⟩

@[expose] def zkAurora12RegionBook : ZkAuroraCircuitBook :=
  compileBook c.goal p (ratchetRows old sub c)

theorem compileBook_iff (g : RootedGoal) (bundle : RootedZkAuroraBundle) (entry : List Row)
    (st : MachineState) :
    (compileBook g bundle entry).accepts st ↔ checkRooted g bundle = true ∧ Valid entry := by
  rw [show (compileBook g bundle entry).accepts st ↔ Valid (compileBook g bundle entry).rows
      from evalSem_iff _ st, and_comm]
  unfold ZkAuroraCircuitBook.rows ZkAuroraCircuitBook.activations compileBook checkRooted
  cases decodeAurm bundle.bytes with
  | none => simp [List.flatMap_cons]
  | some b =>
    have hk := selectedJudge_iff g bundle entry b
    simp only [regionCalls, List.flatMap_cons, List.flatMap_nil, valid_append, valid_nil,
      and_true, hk, Bool.and_eq_true]
    simp only [verifierRows, header_iff, cam_iff, subst_iff, conv_iff, deriv_iff,
      space_iff, lob_iff, and_assoc]

theorem zkAurora12RegionBook_accepts_iff (st : MachineState) :
    (zkAurora12RegionBook old sub c p).accepts st ↔
      checkRooted c.goal p = true ∧ c.goal.conclusion = upgradeConclusion c.cost ∧
        checkRatchetBundleCost old c.goal.trust c.goal.fuel c.cost sub = .ok := by
  rw [zkAurora12RegionBook, compileBook_iff, ratchetRows_iff]

theorem zkAurora12RegionBook_evalSem_sound (Sem : GroundTerm → Prop)
    (sound : RootedRulesSound c.goal Sem) (st : MachineState)
    (ok : (zkAurora12RegionBook old sub c p).accepts st) :
    (zkAurora12RegionBook old sub c p).RootedExecution st ∧
    c.goal.conclusion = upgradeConclusion c.cost ∧
    (∃ b, RootedReplay c.goal p Sem b ∧ rootedBytes p b ≤ 153600 ∧
      rootedSpend b = b.lobBudget ∧ b.lobBudget ≤ c.goal.lobCap) ∧
    (bundleMeasure canonicalCostWeights sub.candidate < bundleMeasure canonicalCostWeights old ∧
      ∀ φ δ initial v final obs, bundleExec sub.candidate φ δ initial = (.ok v final, obs) →
        FloorInv v (obsProj final)) := by
  obtain ⟨root, bound, accepted⟩ := (zkAurora12RegionBook_accepts_iff old sub c p st).mp ok
  obtain ⟨b, replay⟩ := checkRooted_sound c.goal p Sem sound root
  obtain ⟨_, _, _, _, cert, _, _, positive, drop⟩ :=
    checkRatchetBundleCost_sound old c.goal.trust c.goal.fuel c.cost sub accepted
  refine ⟨⟨?_, ?_, ?_⟩, bound,
    ⟨b, replay, replay.space, replay.lob⟩, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) drop, ?_⟩
  · change (ZkAuroraRegionId.r0Entry :: regionCalls p.payload).Nodup
    cases p.payload <;> simp only [regionCalls, CertCutPayload.region] <;> decide
  · intro r hr
    rcases List.mem_cons.mp hr with same | called
    · exact .inl same
    · exact .inr (List.mem_map.mpr ⟨r, called, rfl⟩)
  · intro r hr
    have active := ZkAuroraCircuitBook.activates _ st ok r hr
    exact ⟨active, (runCsr_iff _ st).mpr active⟩
  · intro φ δ initial v final obs exec
    obtain ⟨prev, seen, runOld, proj⟩ := cert.forward_sim φ δ initial v final obs exec
    rw [proj]
    exact cert.floor_sound φ δ initial v prev seen runOld

end Aurora.Lithium
end
