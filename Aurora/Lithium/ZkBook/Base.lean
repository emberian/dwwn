module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Space

/-! # The 150 KiB checker and the rooted 12-region activation book -/

public section

namespace Aurora.Lithium

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge
open Aurora.Proof.PresSquares

/-- All 12 canonical regions of the `ZkAurora` self-verifier activation book. -/
inductive ZkAuroraRegionId where
  | r0Entry
  | r1ArenaHeader
  | r2CamSummary
  | r3SubstBypass
  | r4ConvDag
  | r5DerivDag
  | r6LratRup
  | r7Farkas
  | r8Grobner
  | r9CcEqSat
  | r10SpaceBank
  | r11LobBudget
  deriving DecidableEq, Repr, Inhabited

/-- Canonical enumeration of all 12 `ZkAurora` regions. -/
@[expose] def allZkAuroraRegions : List ZkAuroraRegionId :=
  [ .r0Entry, .r1ArenaHeader, .r2CamSummary, .r3SubstBypass,
    .r4ConvDag, .r5DerivDag, .r6LratRup, .r7Farkas,
    .r8Grobner, .r9CcEqSat, .r10SpaceBank, .r11LobBudget ]

/-- Directed inter-region call record with strict fuel descent and `LobCost` accounting. -/
structure PointerLink where
  caller     : ZkAuroraRegionId
  callee     : ZkAuroraRegionId
  callerFuel : Nat
  calleeFuel : Nat
  lobSpent   : Nat
  arenaWords : Nat
  exitStatus : Nat
  deriving DecidableEq, Repr

/-- One region activation record in a `ZkAurora` multi-region book trace. -/
structure ZkAuroraActivation where
  region         : ZkAuroraRegionId
  entryFuel      : Nat
  lobIn          : Nat
  lobOut         : Nat
  arenaPeakWords : Nat
  status         : Nat
  deriving DecidableEq, Repr

/-- Multi-region `ZkAurora` activation trace binding all 12 regions, inter-region `PointerLink`s,
`LobCost` budget cap, `≤ 150 KiB` `SpaceBank` cap, and the checked `AuroracMicroTask`. -/
structure ZkAuroraTrace where
  activations   : List ZkAuroraActivation
  links         : List PointerLink
  entryStatus   : Nat
  entryFuel     : Nat
  totalLobCap   : Nat
  maxArenaWords : Nat
  microTask     : AuroracMicroTask

@[expose] def sumLobSpent (links : List PointerLink) : Nat :=
  links.foldl (fun n l => n + l.lobSpent) 0

@[expose] def linkValid (maxArenaWords : Nat) (l : PointerLink) : Bool :=
  decide (l.calleeFuel < l.callerFuel) &&
    (l.exitStatus == 0) &&
    decide (l.arenaWords ≤ maxArenaWords)

@[expose] def activationValid (maxArenaWords : Nat) (a : ZkAuroraActivation) : Bool :=
  (a.status == 0) &&
    decide (a.lobOut ≤ a.lobIn) &&
    decide (a.arenaPeakWords ≤ maxArenaWords)

theorem activationValid_iff (cap : Nat) (a : ZkAuroraActivation) :
    activationValid cap a = true ↔
      (a.status = 0 ∧ a.lobOut ≤ a.lobIn) ∧ a.arenaPeakWords ≤ cap := by
  simp only [activationValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem activationValid_witness :
    activationValid 8 ⟨.r8Grobner, 2, 1, 1, 8, 0⟩ = true ∧
    activationValid 8 ⟨.r8Grobner, 2, 1, 2, 8, 0⟩ = false ∧
    activationValid 8 ⟨.r8Grobner, 2, 1, 1, 9, 0⟩ = false ∧
    activationValid 8 ⟨.r8Grobner, 2, 1, 1, 8, 1⟩ = false :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] def hasRegionActivation (acts : List ZkAuroraActivation) (r : ZkAuroraRegionId) : Bool :=
  acts.any (fun a => a.region == r && a.status == 0)

@[expose] def isJudgeRegion (r : ZkAuroraRegionId) : Bool :=
  r == .r6LratRup || r == .r7Farkas || r == .r8Grobner || r == .r9CcEqSat

@[expose] def CertCutPayload.region : CertCutPayload → ZkAuroraRegionId
  | .lrat .. => .r6LratRup
  | .farkas .. => .r7Farkas
  | .grobner .. => .r8Grobner
  | .cc .. => .r9CcEqSat

/-- Eight common regions run for every bundle. The four judge bits are
one-hot, derived from the same payload that the micro checker dispatches. -/
@[expose] def regionEnabled (payload : CertCutPayload) (r : ZkAuroraRegionId) : Bool :=
  !isJudgeRegion r || r == payload.region

@[expose] def regionMaskMatches (trace : ZkAuroraTrace) : Bool :=
  allZkAuroraRegions.all fun r =>
    hasRegionActivation trace.activations r == regionEnabled trace.microTask.certCut r

theorem regionMaskMatches_iff (trace : ZkAuroraTrace) :
    regionMaskMatches trace = true ↔
    ∀ r, hasRegionActivation trace.activations r = regionEnabled trace.microTask.certCut r := by
  constructor
  · intro h r
    have hmem : r ∈ allZkAuroraRegions := by cases r <;> decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h r hmem)
  · intro h
    exact List.all_eq_true.mpr (fun r _ => beq_iff_eq.mpr (h r))

/-- A non-entry activation accounts for the local cost of its incoming call.
Only the derivation checker consumes Löb steps. The entry instead reports
the total cost, so its delta is never charged twice. -/
@[expose] def acceptsIncoming (a : ZkAuroraActivation) (l : PointerLink) : Bool :=
  decide (l.callee = a.region ∧ a.entryFuel ≤ l.calleeFuel ∧
    a.lobIn - a.lobOut = l.lobSpent ∧ (a.region = .r5DerivDag ∨ l.lobSpent = 0))

@[expose] def activationBound (t : ZkAuroraTrace) (a : ZkAuroraActivation) : Bool :=
  activationValid t.maxArenaWords a &&
  decide (a.entryFuel ≤ t.entryFuel ∧ a.lobIn ≤ t.totalLobCap) &&
  if a.region = .r0Entry then
    decide (a.entryFuel = t.entryFuel ∧ a.lobIn = t.totalLobCap ∧
      a.lobIn - a.lobOut = sumLobSpent t.links)
  else
    t.links.any (acceptsIncoming a)

/-- Both endpoints must be real activations. A subcall can draw on its
parent's available budget, excluding any local charge at the parent. -/
@[expose] def linkBound (t : ZkAuroraTrace) (l : PointerLink) : Bool :=
  linkValid t.maxArenaWords l &&
  decide (l.callee ≠ .r0Entry) &&
  t.activations.any fun caller =>
    decide (caller.region = l.caller ∧ l.callerFuel ≤ caller.entryFuel) &&
    t.activations.any fun callee =>
      acceptsIncoming callee l &&
      decide (callee.lobIn ≤ if caller.region = .r0Entry then caller.lobIn else caller.lobOut)

/-- Region IDs identify activations. Reject ambiguous duplicates and parallel
incoming edges before following links. Link order has no significance. -/
@[expose] def activationBookValid (t : ZkAuroraTrace) : Bool :=
  decide (t.activations.length ≤ allZkAuroraRegions.length ∧
    t.links.length + 1 = t.activations.length) &&
  decide ((t.activations.map (·.region)).Nodup ∧ (t.links.map (·.callee)).Nodup) &&
  regionMaskMatches t &&
  t.activations.all (activationBound t) &&
  t.links.all (linkBound t)

/-- The micro checker shares one fuel bound across conversion, derivation
and the selected judge. Use the largest bound granted by all three calls.
Replay with the reported spend, so unused headroom cannot hide undercharging. -/
@[expose] def ZkAuroraTrace.microInit (t : ZkAuroraTrace) (m : ExecModel) : AuroracMicroState :=
  let fuel := t.activations.foldl (fun b a =>
    if a.region == .r4ConvDag || a.region == .r5DerivDag || isJudgeRegion a.region then
      Nat.min b a.entryFuel
    else b) t.entryFuel
  ⟨m, fuel, sumLobSpent t.links, t.maxArenaWords, 0, 1⟩

/-- A successful replay at the reported spend is exact if one fewer step
fails. Derivation budget is per path, as in `checkDerivDag`. -/
@[expose] def lobSpendTight (rules : List RuleSchema) (st : AuroracMicroState)
    (task : AuroracMicroTask) : Bool :=
  match st.lobBudget with
  | 0 => true
  | n + 1 => (checkDerivDag rules st.execModel task.derivDag st.fuelBudget n task.derivRoot).isNone

/-- Total 12-region `ZkAurora` activation-book verifier checking:
- entry status, payload mask, activation tree and strict fuel descent,
- caller policy (one reflective step by default) and exact Löb consumption,
- the arena ceiling and semantic replay of the micro task. -/
@[expose] def verifyZkAuroraTrace (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace) (maxLobCap : Nat := 1) : Bool :=
  let st := trace.microInit execModel
  (trace.entryStatus == 0) &&
  decide (trace.totalLobCap ≤ maxLobCap) &&
  activationBookValid trace &&
  decide (sumLobSpent trace.links ≤ trace.totalLobCap) &&
  decide (trace.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES) &&
  (runAuroracMicro E U rules st trace.microTask).isSome &&
  lobSpendTight rules st trace.microTask

/-- The original checker uses the default single-step policy. Call
`verifyZkAuroraTrace` directly to select another cap. -/
@[expose] def checkZkAuroraTrace (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace) : Bool :=
  verifyZkAuroraTrace E U rules execModel trace

/-- A path from the entry using only the submitted links. -/
inductive ZkAuroraReachable (t : ZkAuroraTrace) : ZkAuroraRegionId → Prop where
  | entry : ZkAuroraReachable t .r0Entry
  | call (l : PointerLink) (h : l ∈ t.links) (parent : ZkAuroraReachable t l.caller) :
      ZkAuroraReachable t l.callee

/-- A client can recover the final call and its reachable parent without
assuming an ordering of the submitted links. -/
theorem zkAuroraReachable_iff (t : ZkAuroraTrace) (r : ZkAuroraRegionId) :
    ZkAuroraReachable t r ↔ r = .r0Entry ∨
      ∃ l ∈ t.links, l.callee = r ∧ ZkAuroraReachable t l.caller := by
  constructor
  · intro h
    cases h with
    | entry => exact .inl rfl
    | call l hl parent => exact .inr ⟨l, hl, rfl, parent⟩
  · rintro (rfl | ⟨l, hl, rfl, parent⟩)
    · exact .entry
    · exact .call l hl parent

/-- Following parents strictly decreases the gap to entry fuel. Thus the
local checks imply a global path even for an unordered activation book. -/
theorem activationBookValid_rooted (t : ZkAuroraTrace) (h : activationBookValid t = true) :
    ∀ a ∈ t.activations, ZkAuroraReachable t a.region := by
  simp only [activationBookValid, Bool.and_eq_true, List.all_eq_true] at h
  have ha := h.1.2
  have hl := h.2
  have go : ∀ n, ∀ a ∈ t.activations, t.entryFuel - a.entryFuel ≤ n →
      ZkAuroraReachable t a.region := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hmem hn
      have hb := ha a hmem
      simp only [activationBound, Bool.and_eq_true] at hb
      split at hb
      · rename_i he
        rw [he]
        exact .entry
      obtain ⟨l, hm, hin⟩ := List.any_eq_true.mp hb.2
      obtain ⟨he, hf, _⟩ := of_decide_eq_true hin
      have hlink := hl l hm
      simp only [linkBound, linkValid, Bool.and_eq_true, decide_eq_true_eq] at hlink
      obtain ⟨p, hp, hcaller⟩ := List.any_eq_true.mp hlink.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaller
      obtain ⟨hr, hpf⟩ := hcaller.1
      have hlt := Nat.lt_of_le_of_lt hf (Nat.lt_of_lt_of_le hlink.1.1.1.1 hpf)
      have hbound := ha p hp
      simp only [activationBound, Bool.and_eq_true, decide_eq_true_eq] at hbound
      have hgap := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hbound.1.2.1) hlt
      refine (zkAuroraReachable_iff t a.region).mpr (.inr ⟨l, hm, he, ?_⟩)
      rw [← hr]
      exact ih _ (Nat.lt_of_lt_of_le hgap hn) p hp (Nat.le_refl _)
  exact fun a ha => go _ a ha (Nat.le_refl _)

/-- **12-Region `ZkAurora` Self-Verifier Book Soundness (`verifyZkAuroraTrace_sound`):**
Any accepted 12-region `ZkAuroraTrace` with valid inter-region `PointerLink`s and `r0Entry`
status `0` guarantees:
1. `trace.entryStatus = 0` and reachability of exactly the regions for this payload;
2. Every `PointerLink` is strictly fuel-descending (`l.calleeFuel < l.callerFuel`) with `exitStatus = 0`;
3. `LobCost` is conserved under the caller’s cap;
4. Arena memory stays within `≤ 150 KiB` (`trace.maxArenaWords * 8 ≤ 153600`);
5. The checked `ConvDag`, `DerivDag`, and `CertCut` bundle is semantically valid! -/
theorem verifyZkAuroraTrace_sound (Sem : GroundTerm → Prop)
    (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace)
    (hRules : SoundRules Sem rules execModel)
    (maxLobCap : Nat) (hAcc : verifyZkAuroraTrace E U rules execModel trace maxLobCap = true) :
    trace.entryStatus = 0 ∧
    (∀ r, hasRegionActivation trace.activations r = regionEnabled trace.microTask.certCut r) ∧
    (∀ l ∈ trace.links, l.calleeFuel < l.callerFuel ∧ l.exitStatus = 0 ∧
      ∃ caller ∈ trace.activations, ∃ callee ∈ trace.activations,
        caller.region = l.caller ∧ callee.region = l.callee ∧
        l.callerFuel ≤ caller.entryFuel ∧ callee.entryFuel ≤ l.calleeFuel ∧
        callee.lobIn - callee.lobOut = l.lobSpent) ∧
    (∀ a ∈ trace.activations, ZkAuroraReachable trace a.region) ∧
    trace.totalLobCap ≤ maxLobCap ∧
    sumLobSpent trace.links ≤ trace.totalLobCap ∧
    trace.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
    ConvRel E U trace.microTask.convLhs trace.microTask.convRhs ∧
    Sem trace.microTask.expectedConcl ∧
    CertCutMeaning trace.microTask.certCut := by
  unfold verifyZkAuroraTrace at hAcc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAcc
  obtain ⟨⟨⟨⟨⟨⟨hEntry, hPolicy⟩, hBook⟩, hLob⟩, hMem⟩, hMicroSome⟩, _⟩ := hAcc
  have hReach := activationBookValid_rooted trace hBook
  simp only [activationBookValid, Bool.and_eq_true] at hBook
  cases hMicro : runAuroracMicro E U rules (trace.microInit execModel) trace.microTask with
  | none => rw [hMicro] at hMicroSome; cases hMicroSome
  | some stOut =>
    obtain ⟨_, _, _, _, _, hConv, hSem, hCert⟩ :=
      auroracMicro_sound_and_within_150kb Sem E U rules (trace.microInit execModel)
        stOut trace.microTask hRules hMicro
    refine ⟨hEntry, (regionMaskMatches_iff trace).mp hBook.1.1.2, ?_, hReach, hPolicy,
      hLob, hMem, hConv, hSem, hCert⟩
    intro l hMemL
    have hLv := List.all_eq_true.mp hBook.2 l hMemL
    simp only [linkBound, linkValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLv
    obtain ⟨caller, hc, hcall⟩ := List.any_eq_true.mp hLv.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcall
    obtain ⟨callee, hd, hdest⟩ := List.any_eq_true.mp hcall.2
    simp only [Bool.and_eq_true, acceptsIncoming, decide_eq_true_eq] at hdest
    exact ⟨hLv.1.1.1.1, hLv.1.1.1.2, caller, hc, callee, hd,
      hcall.1.1, hdest.1.1.symm, hcall.1.2, hdest.1.2.1, hdest.1.2.2.1⟩

/-- Original book contract at the default cap, obtained from the stronger
endpoint and reachability guarantees. -/
theorem zkAuroraBook_trace_sound (Sem : GroundTerm → Prop)
    (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace)
    (hRules : SoundRules Sem rules execModel)
    (hAcc : checkZkAuroraTrace E U rules execModel trace = true) :
    trace.entryStatus = 0 ∧
    (∀ r, hasRegionActivation trace.activations r = regionEnabled trace.microTask.certCut r) ∧
    (∀ l : PointerLink, l ∈ trace.links → l.calleeFuel < l.callerFuel ∧ l.exitStatus = 0) ∧
    sumLobSpent trace.links ≤ trace.totalLobCap ∧
    trace.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
    ConvRel E U trace.microTask.convLhs trace.microTask.convRhs ∧
    Sem trace.microTask.expectedConcl ∧
    CertCutMeaning trace.microTask.certCut := by
  obtain ⟨hEntry, hMask, hLinks, _, _, hRest⟩ :=
    verifyZkAuroraTrace_sound Sem E U rules execModel trace hRules 1 hAcc
  exact ⟨hEntry, hMask, fun l hl => ⟨(hLinks l hl).1, (hLinks l hl).2.1⟩, hRest⟩

/-! ## 7. Closed Concrete Witnesses (`SoundRules`, `aurorac-micro`, & 12-Region `ZkAurora`) -/

/-- Sample semantic interpretation for `sampleVerifiedRules`. -/
@[expose] def sampleSoundSem : GroundTerm → Prop
  | .sym tag _ => tag = 1 ∨ tag = 10

/-- Concrete base and reflective rules satisfying `SoundRules` unconditionally. -/
@[expose] def sampleVerifiedRules : List RuleSchema :=
  [ { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
      premises := [], conclusion := .sym 1 [] },
    { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
      premises := [.sym 1 []], conclusion := .sym 10 [.sym 1 []] } ]

/-- Closed non-schematic witness establishing `SoundRules sampleSoundSem sampleVerifiedRules .kernelOnly`. -/
theorem soundRules_verified_witness :
    SoundRules sampleSoundSem sampleVerifiedRules .kernelOnly := by
  intro ruleIdx rule σ premTerms concl hRule _ _ hConcl _
  cases ruleIdx with
  | zero =>
    injection hRule with hEq; subst hEq
    simp only [instSchema, instSchemaList] at hConcl
    injection hConcl with hC; subst hC
    exact Or.inl rfl
  | succ n =>
    cases n with
    | zero =>
      injection hRule with hEq; subst hEq
      simp only [instSchema, instSchemaList] at hConcl
      injection hConcl with hC; subst hC
      exact Or.inr rfl
    | succ _ => cases hRule

@[expose] def sampleMicroTask : AuroracMicroTask where
  convArena     := singletonCamArena (.bvar 0)
  convDag       := [.prim64Bin .add 2 3]
  convRoot      := 0
  convLhs       := .node (.Prim64 (.bin .add))
                     (.cons 0 (.node (.Prim64 (.lit 2)) .nil)
                       (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))
  convRhs       := .node (.Prim64 (.lit 5)) .nil
  derivDag      := [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
                     { ruleIdx := 1, bindings := [], premiseNodes := [0] } ]
  derivRoot     := 1
  expectedConcl := .sym 10 [.sym 1 []]
  certCut       := .grobner sampleGrobnerClaim sampleGrobnerCert

@[expose] def sampleMicroInitState : AuroracMicroState :=
  { execModel := .kernelOnly, fuelBudget := 45, lobBudget := 1,
    maxArenaWords := 1024, peakArenaWords := 0, status := 1 }

/-- Helper lemma: `runAuroracMicro` accepts `sampleMicroTask` under `sampleVerifiedRules`. -/
private theorem runAuroracMicro_sample_isSome :
    (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules sampleMicroInitState sampleMicroTask).isSome = true := by
  have hConv :
      checkConvDag sampleMicroTask.convArena (fun _ => none) (fun _ => false)
        sampleMicroTask.convDag sampleMicroInitState.fuelBudget sampleMicroTask.convRoot =
      some (sampleMicroTask.convLhs, sampleMicroTask.convRhs) := rfl
  have hDeriv :
      checkDerivDag sampleVerifiedRules sampleMicroInitState.execModel
        sampleMicroTask.derivDag sampleMicroInitState.fuelBudget sampleMicroInitState.lobBudget
        sampleMicroTask.derivRoot =
      some sampleMicroTask.expectedConcl := rfl
  have hCert :
      checkCertCutPayload sampleMicroInitState.execModel sampleMicroInitState.fuelBudget
        sampleMicroTask.certCut = true := rfl
  unfold runAuroracMicro
  dsimp only
  rw [hConv, hDeriv, hCert]
  simp only [abtEq_refl, groundTermEq_refl, Bool.and_self]
  decide +kernel

/-- Closed witness demonstrating `runAuroracMicro` succeeding within `≤ 150 KiB` (`153,600` bytes). -/
theorem auroracMicro_concrete_witness :
    (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules sampleMicroInitState sampleMicroTask).isSome = true ∧
    sampleMicroInitState.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES :=
  ⟨runAuroracMicro_sample_isSome, by decide⟩

/-- Concrete 12-region `ZkAuroraTrace` activating the common regions and only the Gröbner judge with
strictly fuel-descending `PointerLink`s, conserved `LobCost`, and `≤ 150 KiB` arena footprint. -/
@[expose] def sampleZkAuroraTrace : ZkAuroraTrace where
  activations :=
    [ ⟨.r0Entry,       50, 1, 0, 1024, 0⟩,
      ⟨.r1ArenaHeader, 49, 1, 1, 1024, 0⟩,
      ⟨.r2CamSummary,  48, 1, 1, 1024, 0⟩,
      ⟨.r3SubstBypass, 48, 1, 1, 1024, 0⟩,
      ⟨.r4ConvDag,     47, 1, 1, 1024, 0⟩,
      ⟨.r5DerivDag,    46, 1, 0, 1024, 0⟩,
      ⟨.r8Grobner,     45, 0, 0, 1024, 0⟩,
      ⟨.r10SpaceBank,  44, 0, 0, 1024, 0⟩,
      ⟨.r11LobBudget,  43, 0, 0, 1024, 0⟩ ]
  links :=
    [ ⟨.r0Entry,       .r1ArenaHeader, 50, 49, 0, 1024, 0⟩,
      ⟨.r1ArenaHeader, .r2CamSummary,  49, 48, 0, 1024, 0⟩,
      ⟨.r1ArenaHeader, .r3SubstBypass, 49, 48, 0, 1024, 0⟩,
      ⟨.r1ArenaHeader, .r4ConvDag,     49, 47, 0, 1024, 0⟩,
      ⟨.r4ConvDag,     .r5DerivDag,    47, 46, 1, 1024, 0⟩,
      ⟨.r5DerivDag,    .r8Grobner,     46, 45, 0, 1024, 0⟩,
      ⟨.r8Grobner,     .r10SpaceBank,  45, 44, 0, 1024, 0⟩,
      ⟨.r10SpaceBank,  .r11LobBudget,  44, 43, 0, 1024, 0⟩ ]
  entryStatus   := 0
  entryFuel     := 50
  totalLobCap   := 1
  maxArenaWords := 1024
  microTask     := sampleMicroTask

/-- **Closed 12-Region `ZkAurora` Witness (`zkAuroraBook_concrete_witness`):**
Verifies `checkZkAuroraTrace = true` with exactly one active CertCut judge. -/
theorem zkAuroraBook_concrete_witness :
    checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly sampleZkAuroraTrace = true := by
  have hMicro :
      (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules
        (sampleZkAuroraTrace.microInit .kernelOnly) sampleZkAuroraTrace.microTask).isSome = true :=
    runAuroracMicro_sample_isSome
  unfold checkZkAuroraTrace verifyZkAuroraTrace
  dsimp only
  rw [hMicro]
  decide +kernel

/-- Remove all edges from the accepted task while keeping its full mask. -/
theorem verifyZkAuroraTrace_empty_links_rejected :
    checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly
      { sampleZkAuroraTrace with links := [] } = false := rfl

/-- Vary the root fuel or either endpoint of the first grant. Both
modified edges still descend when checked in isolation. -/
theorem verifyZkAuroraTrace_fuel_mismatch_rejected :
    let check := checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly
    let t := sampleZkAuroraTrace
    check { t with entryFuel := 51 } = false ∧
    check { t with links := ⟨.r0Entry, .r1ArenaHeader, 50, 48, 0, 1024, 0⟩ :: t.links.tail } = false ∧
    check { t with links := ⟨.r0Entry, .r1ArenaHeader, 51, 49, 0, 1024, 0⟩ :: t.links.tail } = false :=
  ⟨rfl, rfl, rfl⟩

/-- Keep the same mask, number of edges and local edge descent. Redirecting
the first edge into a cycle disconnects every other activation from entry. -/
theorem verifyZkAuroraTrace_disconnected_rejected :
    let t := sampleZkAuroraTrace
    checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly
      { t with links := ⟨.r2CamSummary, .r1ArenaHeader, 50, 49, 0, 1024, 0⟩ :: t.links.tail } = false := by
  decide +kernel

/-- The caller may prohibit reflection. Making every reported delta zero
cannot bypass the cost of the actual derivation. -/
theorem verifyZkAuroraTrace_lob_mismatch_rejected :
    let check := checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly
    let t := sampleZkAuroraTrace
    let free := { t with
      activations := t.activations.map fun a => { a with lobOut := a.lobIn },
      links := t.links.map fun l => { l with lobSpent := 0 } }
    verifyZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly t 0 = false ∧
    check free = false := by
  intro check t free
  refine ⟨rfl, ?_⟩
  have hDeriv : checkDerivDag sampleVerifiedRules .kernelOnly sampleMicroTask.derivDag
      45 0 sampleMicroTask.derivRoot = none := rfl
  have hMicro : runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules
      (free.microInit .kernelOnly) free.microTask = none := by
    change runAuroracMicro _ _ _ { sampleMicroInitState with lobBudget := 0 } sampleMicroTask = none
    simp only [runAuroracMicro, sampleMicroInitState, hDeriv, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
  simp only [check, checkZkAuroraTrace, verifyZkAuroraTrace, hMicro, Option.isSome_none,
    Bool.and_false, Bool.false_and]

/-- Keep the accepted bundle and all links unchanged. A spurious LRAT
activation or a missing Gröbner activation suffices for rejection. -/
theorem zkAurora_mismatched_region_rejected :
    let check := checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly
    let t := sampleZkAuroraTrace
    check { t with activations := ⟨.r6LratRup, 10, 0, 0, 1024, 0⟩ :: t.activations } = false ∧
    check { t with activations := t.activations.filter (fun a => a.region != .r8Grobner) } = false :=
  ⟨rfl, rfl⟩

/-- The million-literal regression uses the symbolic length bound to avoid
materializing the clause inside the kernel. -/
theorem oversized_clause_rejected_witness :
    let cl : CnfClause := List.replicate 1000000 ⟨0, true⟩
    let task := { sampleMicroTask with certCut := .lrat ⟨1, [cl, []]⟩ ⟨1, []⟩ }
    runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules
      { sampleMicroInitState with maxArenaWords := 19200, fuelBudget := 1000010 } task = none := by
  intro cl task
  exact oversized_clause_rejected _ _ _ _ task 1 cl [[]] ⟨1, []⟩ rfl
    (by dsimp only [cl]; rw [List.length_replicate]; decide)

/-- The accepted example simultaneously proves the selected and excluded
judge bits and the meaning of its actual certificate. -/
theorem zkAuroraBook_trace_sound_witness :
    hasRegionActivation sampleZkAuroraTrace.activations .r6LratRup = false ∧
    hasRegionActivation sampleZkAuroraTrace.activations .r8Grobner = true ∧
    CertCutMeaning sampleMicroTask.certCut := by
  obtain ⟨_, mask, _, _, _, _, _, meaning⟩ :=
    zkAuroraBook_trace_sound sampleSoundSem (fun _ => none) (fun _ => false)
      sampleVerifiedRules .kernelOnly sampleZkAuroraTrace soundRules_verified_witness
      zkAuroraBook_concrete_witness
  exact ⟨mask .r6LratRup, mask .r8Grobner, meaning⟩

end Aurora.Lithium
