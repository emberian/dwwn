module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.Ratchet
public import Aurora.OS.Evolution.SkewRatchet

/-! # Atomic upgrade of a parked slot, from bytes

A pending resumption remains present during DMA cancellation. Only a matching
in-flight lease with no deferred response authorizes replacement. The kernel
supplies the installed code, the current cell, the bank table and the payload
adapter. The proposer supplies two byte strings, the offered code and a
conversion certificate, and nothing else. The only admission test is the byte
judgment `checkWordUpgrade`; there is no second path that installs code.
-/

set_option autoImplicit false
public section
namespace Aurora.OS

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.Core.Umem

section Inventory

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {i o : Nat} {ty a b : Ty stdAlgSig}

/-- Exact inventory of a live slot, including the already-released view.
It retains lease and scheduling state across replacement of the code. -/
@[expose] def slotInventory (s : SoonSlotCell stdAlgSig Φ i o ty a) :=
  (s.lease, s.schedule, s.lastRun, s.pending.map fun k =>
    (k.slotIdx, k.gen, k.ownerBank, k.ownerGeneration, k.continuationBudget,
      k.hasDmaInFlight, k.pReleased, k.pHeld))

theorem migration_preserves_inventory
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ i o ty ty a b)
    (r : DelimitedResumption stdAlgSig Φ i o ty a)
    (next : DelimitedResumption stdAlgSig Φ i o ty b)
    (ok : migrateResumption adapter r = some next) :
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    resumptionGrade next.pHeld = resumptionGrade r.pHeld ∧
    (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget := by
  have budget := migrateResumption_preserves_grade_and_gen adapter r next ok
  refine ⟨?_, ?_, ?_, budget.1, budget.2.2.2.2.2.2.2⟩ <;>
    unfold migrateResumption at ok <;> split at ok <;> cases ok <;> intros <;> rfl

end Inventory

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {a b : Ty stdAlgSig}

/-- A parked continuation of word code. -/
abbrev WordResumption (Φ : List (Ty stdAlgSig × SecrecyLabel)) (a : Ty stdAlgSig) :=
  DelimitedResumption stdAlgSig Φ 0 0 (.word 64) a

/-- Admit a byte submission and migrate the parked continuation together.
Failure of either publishes neither. -/
@[expose] def admitSlotUpgrade (old : WordCode Φ) (sub : UpgradeBytes)
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b)
    (r : WordResumption Φ a) : Option (WordCode Φ × WordResumption Φ b) :=
  match checkWordUpgrade old sub, migrateResumption adapter r with
  | some new, some next => some (new, next)
  | _, _ => none

theorem admitSlotUpgrade_sound {old new : WordCode Φ} {sub : UpgradeBytes}
    {adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b}
    {r : WordResumption Φ a} {next : WordResumption Φ b}
    (ok : admitSlotUpgrade old sub adapter r = some (new, next)) :
    checkWordUpgrade old sub = some new ∧ migrateResumption adapter r = some next ∧
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) := by
  unfold admitSlotUpgrade at ok
  split at ok
  · rename_i new' next' hc hm
    cases ok
    have inv := migration_preserves_inventory adapter r _ hm
    exact ⟨hc, hm, inv.2.1, inv.2.2.1, inv.1⟩
  · cases ok

/-- A refused byte submission installs nothing, whatever the adapter. -/
theorem admitSlotUpgrade_refused {old : WordCode Φ} {sub : UpgradeBytes}
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b)
    (r : WordResumption Φ a) (bad : checkWordUpgrade old sub = none) :
    admitSlotUpgrade old sub adapter r = none := by
  unfold admitSlotUpgrade
  rw [bad]

/-- Success returns the decoded code and one replacement cell, with the
original replenishment queue and clock. Neither migration nor refusal
releases any held view. -/
@[expose] def installLiveSlot (old : WordCode Φ) (sub : UpgradeBytes)
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b)
    (banks : SpaceBankTable) (idx gen : Nat)
    (slot : SoonSlotCell stdAlgSig Φ 0 0 (.word 64) a) :
    Option (WordCode Φ × SoonSlotCell stdAlgSig Φ 0 0 (.word 64) b) :=
  match slot.pending, slot.deferred with
  | some r, none =>
    if slotInFlightAt slot.lease r.gen = true ∧ slot.lease.needsDrainFence = r.hasDmaInFlight ∧
       r.slotIdx = idx ∧ r.gen = gen ∧ isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
       SchedCtxWellFormed slot.schedule ∧ 0 < r.continuationBudget ∧
       r.continuationBudget ≤ slot.schedule.budgetB then
      (admitSlotUpgrade old sub adapter r).map
        fun (new, next) => (new, next.liveSlot slot.schedule slot.lastRun)
    else none
  | _, _ => none

/-- A correctly parked cell is installable as soon as its byte submission
passes, provided its owner remains live and the server can pay. -/
theorem installLiveSlot_of_accepted {old new : WordCode Φ} {sub : UpgradeBytes}
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b)
    (banks : SpaceBankTable)
    (r : WordResumption Φ a) (sc : SchedCtx) (tick : Nat) (next : WordResumption Φ b)
    (owner : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (wf : SchedCtxWellFormed sc) (pos : 0 < r.continuationBudget)
    (budget : r.continuationBudget ≤ sc.budgetB)
    (ok : admitSlotUpgrade old sub adapter r = some (new, next)) :
    installLiveSlot old sub adapter banks r.slotIdx r.gen (r.liveSlot sc tick) =
      some (new, next.liveSlot sc tick) := by
  simp only [installLiveSlot, DelimitedResumption.liveSlot, slotInFlightAt, beq_self_eq_true,
    owner, wf, pos, budget, and_true, ↓reduceIte, ok, Option.map_some]

/-- What an installation implies. The first line is the byte judgment
itself; `checkWordUpgrade_sound` then gives equal outcomes on every input
and state for the two programs. -/
theorem installLiveSlot_sound {old new : WordCode Φ} {sub : UpgradeBytes}
    {adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b}
    {banks : SpaceBankTable} {idx gen : Nat}
    {slot : SoonSlotCell stdAlgSig Φ 0 0 (.word 64) a}
    {out : SoonSlotCell stdAlgSig Φ 0 0 (.word 64) b}
    (ok : installLiveSlot old sub adapter banks idx gen slot = some (new, out)) :
    checkWordUpgrade old sub = some new ∧
    slotInventory out = slotInventory slot ∧ slot.deferred = none ∧ out.deferred = none ∧
    ∃ r next, slot.pending = some r ∧ out.pending = some next ∧
      slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ ∧ r.slotIdx = idx ∧ r.gen = gen ∧
      isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
      migrateResumption adapter r = some next ∧ next.pHeld = r.pHeld ∧
      next.pReleased = r.pReleased ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget ∧
      next.continuationBudget ≤ out.schedule.budgetB := by
  unfold installLiveSlot at ok
  split at ok
  · rename_i r pending noResult
    split at ok
    · rename_i ready
      obtain ⟨active, dma, atIdx, atGen, owner, _, _, budget⟩ := ready
      have lease : slot.lease = ⟨r.hasDmaInFlight, .inFlight r.gen⟩ := by
        generalize slot.lease = l at active dma ⊢
        cases l with
        | mk flag state =>
          cases state <;> simp only [slotInFlightAt, Bool.false_eq_true, beq_iff_eq] at active
          simp only [active, ← dma]
      obtain ⟨⟨_, next⟩, accepted, pair⟩ := Option.map_eq_some_iff.mp ok
      cases pair
      obtain ⟨checked, moved, held, rel, inv⟩ := admitSlotUpgrade_sound accepted
      obtain ⟨_, _, _, _, _, _, same, bounded⟩ :=
        migrateResumption_preserves_grade_and_gen adapter r next moved
      refine ⟨checked, ?_, noResult, rfl, r, next, pending, rfl, ?_, atIdx, atGen, owner, moved,
        held, rel, bounded, same.symm ▸ budget⟩
      · rw [inv]
        simp only [slotInventory, DelimitedResumption.liveSlot, pending, lease]
      · rw [← atGen, lease]
    · cases ok
  · cases ok

/-- A deferred response cannot be overwritten even if its lease still
appears live. A stale capability cannot revive an old generation. -/
theorem installLiveSlot_refuses_unavailable (old : WordCode Φ) (sub : UpgradeBytes)
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) a b)
    (banks : SpaceBankTable) (idx gen : Nat)
    (slot : SoonSlotCell stdAlgSig Φ 0 0 (.word 64) a)
    (bad : slot.deferred.isSome = true ∨ slotInFlightAt slot.lease gen = false) :
    installLiveSlot old sub adapter banks idx gen slot = none := by
  unfold installLiveSlot
  split
  · rename_i r _ noResult
    apply ite_eq_right
    rintro ⟨active, _, _, atGen, _⟩
    rcases bad with late | stale
    · rw [noResult] at late
      cases late
    · rw [← atGen, active] at stale
      cases stale
  · rfl

/-- Replace the installed code repeatedly. Each edge is a byte submission
accepted against the code the previous edges produced. -/
inductive LiveUpgradePath :
    {x y : Ty stdAlgSig} → WordCode Φ → WordResumption Φ x →
    WordCode Φ → WordResumption Φ y → Prop where
  | refl {x : Ty stdAlgSig} (code : WordCode Φ) (k : WordResumption Φ x) :
      LiveUpgradePath code k code k
  | step {x y z : Ty stdAlgSig} {src mid dst : WordCode Φ} {k : WordResumption Φ x}
      {pending : WordResumption Φ y} {next : WordResumption Φ z}
      (prev : LiveUpgradePath src k mid pending) (sub : UpgradeBytes)
      (ad : SyntacticMigrationAdapter stdAlgSig Φ 0 0 (.word 64) (.word 64) y z)
      (ok : admitSlotUpgrade mid sub ad pending = some (dst, next)) :
      LiveUpgradePath src k dst next

/-- Along any accepted path the held and released views and the slot
inventory are conserved, and the current code has the outcome of the first
code on every input, binding environment and state. -/
theorem liveUpgradePath_conserves_holds {src dst : WordCode Φ}
    {r : WordResumption Φ a} {next : WordResumption Φ b}
    (path : LiveUpgradePath src r dst next) :
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
    (∀ (φ : PhiEnv Φ) (δ : DeltaEnv ([] : List (BindEntry stdAlgSig))) (st : MachineState),
      (bundleExec (wordBundle dst) φ δ st).1 = (bundleExec (wordBundle src) φ δ st).1) := by
  induction path with
  | refl => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | step prev sub ad ok ih =>
    obtain ⟨checked, _, held, rel, inv⟩ := admitSlotUpgrade_sound ok
    exact ⟨held.trans ih.1, rel.trans ih.2.1,
      fun sc tick => (inv sc tick).trans (ih.2.2.1 sc tick),
      fun φ δ st => (checkWordUpgrade_same_outcome checked φ δ st).trans (ih.2.2.2 φ δ st)⟩

/-- The genesis exit of the first code is still callable on the current code. -/
theorem liveUpgradePath_keeps_exit {src dst : WordCode Φ}
    {floorSpec : (Ty.word (Sig := stdAlgSig) 64).denote → ObsState → Prop}
    {r : WordResumption Φ a} {next : WordResumption Φ b}
    (live : FloorLiveCert floorSpec (wordBundle src))
    (path : LiveUpgradePath src r dst next) :
    ∃ last obs, bundleExec (wordBundle dst) live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue last, obs) ∧ obsProj last = live.exitObs := by
  obtain ⟨st', obs, run, eq⟩ := live.exit_callable
  have fst : (bundleExec (wordBundle dst) live.exitPhi live.exitDelta live.exitState).1 =
      .ok live.exitValue st' :=
    ((liveUpgradePath_conserves_holds path).2.2.2 _ _ _).trans (congrArg Prod.fst run)
  exact ⟨st', (bundleExec (wordBundle dst) live.exitPhi live.exitDelta live.exitState).2,
    Prod.ext fst rfl, eq⟩

/-! ## The witness slot -/

@[expose] def upgradeLease :=
  { soonSlotExampleResumption true (.exclLeaf (.inFlightLease 5 7)) with
    continuationBudget := 3 }

@[expose] def upgradeServer : SchedCtx := ⟨3, 10, 1, [⟨3, 0⟩], 0⟩

/-- The witness bytes are admitted against the witness code and the parked
continuation moves with its lease. -/
theorem slotUpgrade_witness :
    ∃ next, admitSlotUpgrade witnessOldTerm witnessUpgradeBytes .identity upgradeLease =
        some (witnessNewTerm, next) ∧
      next.pHeld = .exclLeaf (.inFlightLease 5 7) ∧ next.gen = 7 ∧
      resumptionGrade next.pHeld = .linExact := by
  unfold admitSlotUpgrade
  rw [witnessUpgrade_checked]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem liveUpgradePath_witness :
    ∃ next : WordResumption [] (.word 64),
      LiveUpgradePath witnessOldTerm upgradeLease witnessNewTerm next ∧
      next.pHeld = .exclLeaf (.inFlightLease 5 7) := by
  obtain ⟨next, ok, held, _⟩ := slotUpgrade_witness
  exact ⟨next, .step (.refl _ _) witnessUpgradeBytes .identity ok, held⟩

/-- A real park, upgrade from bytes, abort and matching fence. The old fence
cannot collect the exclusive lease. A second reap cannot transfer it twice. -/
theorem liveSlot_upgrade_dma :
    let slot := upgradeLease.liveSlot upgradeServer 0
    let banks := soonSlotExampleBanks 3
    let st := witnessGenesisFloorLive.exitState
    let held := UmemView.exclLeaf (.inFlightLease 5 7)
    parkSoonSlot banks
      ({ lease := ⟨false, .idle 7⟩, pending := none, schedule := upgradeServer } :
        SoonSlotCell stdAlgSig [] 0 0 (.word 64) (.word 64))
      5 0 3 3 true .hole held held rfl upgradeLease.resumeTerm upgradeLease.abortState =
        some (slot, 7) ∧
    ∃ out draining freed response,
      installLiveSlot witnessOldTerm witnessUpgradeBytes .identity banks 5 7 slot =
        some (witnessNewTerm, out) ∧
      slotInventory out = slotInventory slot ∧
      abortSoonSlot out 7 st = .cancelingDrain draining ∧
      reapSoonSlotDrain draining 6 = .staleGeneration ∧
      reapSoonSlotDrain draining 7 = .finished freed held response ∧
      reapSoonSlotDrain freed 7 = .staleGeneration := by
  intro slot banks st held
  obtain ⟨next, accepted, hHeld, hGen, _⟩ := slotUpgrade_witness
  have installed : installLiveSlot witnessOldTerm witnessUpgradeBytes .identity banks 5 7 slot =
      some (witnessNewTerm, next.liveSlot upgradeServer 0) :=
    installLiveSlot_of_accepted _ banks upgradeLease upgradeServer 0 next rfl
      (by decide) (by decide) (by decide) accepted
  have inv := (installLiveSlot_sound installed).2.1
  have moved := (admitSlotUpgrade_sound accepted).2.1
  have dma : next.hasDmaInFlight = true :=
    (migrateResumption_preserves_grade_and_gen _ _ _ moved).2.2.2.2.2.1
  obtain ⟨abort, _, _, reap⟩ :=
    soonSlot_abort_dma_enters_cancelingDrain next upgradeServer 0 dma st
  rw [hGen] at abort reap
  rw [hHeld] at reap
  exact ⟨rfl, _, _, _, _, installed, inv, abort, rfl, reap, rfl⟩

theorem liveSlot_refusal_controls :
    let slot := upgradeLease.liveSlot upgradeServer 0
    let st := witnessGenesisFloorLive.exitState
    let result : Option (StepOutcome (BitVec 64) × StepObs) :=
      some (.ok upgradeLease.abortState st, StepObs.empty)
    let run := installLiveSlot witnessOldTerm witnessUpgradeBytes
      (.identity : SyntacticMigrationAdapter stdAlgSig [] 0 0 (.word 64) (.word 64)
        (.word 64) (.word 64))
    run (soonSlotExampleBanks 3) 5 6 slot = none ∧
    run (soonSlotExampleBanks 3) 6 7 slot = none ∧
    run (soonSlotExampleBanks 4) 5 7 slot = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with deferred := result } = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with lease := ⟨true, .canceling 7⟩ } = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with pending := none } = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Tampered bytes install nothing in the witness slot. -/
theorem liveSlot_refuses_tampered_bytes :
    installLiveSlot witnessOldTerm
      ⟨witnessUpgradeBytes.code, ByteArray.empty⟩
      (.identity : SyntacticMigrationAdapter stdAlgSig [] 0 0 (.word 64) (.word 64)
        (.word 64) (.word 64))
      (soonSlotExampleBanks 3) 5 7 (upgradeLease.liveSlot upgradeServer 0) = none := by
  have refused := admitSlotUpgrade_refused
    (.identity : SyntacticMigrationAdapter stdAlgSig [] 0 0 (.word 64) (.word 64)
      (.word 64) (.word 64)) upgradeLease witnessUpgrade_tamper_refused.2.2
  unfold installLiveSlot
  split
  · rename_i r pending _
    split
    · have same : r = upgradeLease := (Option.some.inj pending).symm
      rw [same, refused]
      rfl
    · rfl
  · rfl

/-! ## Cross-layout skew live-slot installation (`Aurora.OS.Evolution.SkewRatchet`) -/

section SkewLiveSlot

open Aurora.Meta.SkewTower
open Aurora.OS.Evolution

/-- Installing any `ReifiedSkewRatchetCert` across distinct concrete layout types
`OldStateTy ↝ NewStateTy` conserves the exact `slotInventory` (lease, schedule, replenishment
clock, slot index, generation, owner bank, continuation budget, DMA drain-fence flag, `pReleased`,
and `pHeld`) while coupling `next.abortState = out.migratedWords` directly to
`execDirectWordMigration`'s `StepObsSilent` output! -/
theorem installReifiedSkewLiveSlot_preserves_inventory
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {oldPayTy newPayTy : Ty stdAlgSig}
    (cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy)
    (pullPayload : Term stdAlgSig ((newPayTy, .pub) :: Φ) [] 0 0 oldPayTy .pub)
    (banks : SpaceBankTable) (idx gen : Nat)
    (slot : SoonSlotCell stdAlgSig Φ 0 0 OldStateTy oldPayTy)
    (cOld : OldStateTy.denote) (st : MachineState)
    (out : InstalledReifiedSkewSlot (Φ := Φ) NewStateTy newPayTy)
    (ok : installReifiedSkewLiveSlot cert pullPayload banks idx gen slot cOld st = some out) :
    slotInventory out.slot = slotInventory slot ∧
    StepObsSilent (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).2 ∧
    E_new.measureCost < E_old.measureCost ∧
    ∃ r next,
      slot.pending = some r ∧
      out.slot.pending = some next ∧
      next.abortState = out.migratedWords ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget := by
  have hC := installReifiedSkewLiveSlot_couples_state_and_leases
    cert pullPayload banks idx gen slot cOld st out ok
  rcases hC with ⟨_, hSil, hCost, _, _, _, _, r, next, hPend, _, hSlotEq, hAb, hLease,
    _, hGen, _, hIdx, hGn, hBk, hBkG, hBud, hDma, hHeld, hRel, _, hWcet, _⟩
  refine ⟨?_, hSil, hCost, r, next, hPend, by rw [hSlotEq]; rfl, hAb, hWcet⟩
  rw [hSlotEq]
  dsimp only [slotInventory, DelimitedResumption.liveSlot]
  rw [hPend]
  dsimp only [Option.map]
  rw [hLease, ← hGen, hGn, hIdx, hBk, hBkG, hBud, hDma, hRel, hHeld]

/-- Installing a `SkewParetoRatchet` upgrade with `installSkewLiveSlot` conserves the exact
`slotInventory` of the parked slot: lease, schedule, replenishment clock, slot index, generation,
owner bank and generation, continuation budget, DMA drain-fence flag, `pReleased` and `pHeld`. -/
theorem installSkewLiveSlot_preserves_inventory
    {A C_old C_new : CompCat} {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} {pIn pOut : Nat}
    {oldStTy newStTy oldPayTy newPayTy : Ty stdAlgSig}
    (liveOld : SkewFloorLiveCert spec B_old)
    (cert : SkewParetoRatchet spec B_old B_new)
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ pIn pOut oldStTy newStTy oldPayTy newPayTy)
    (banks : SpaceBankTable) (idx gen : Nat)
    (slot : SoonSlotCell stdAlgSig Φ pIn pOut oldStTy oldPayTy)
    (rOld : B_old.impl.RealizationPoint) {cOld : C_old.State}
    (fOld : C_old.Hom (B_old.impl.rConcreteState rOld) cOld)
    (wcOld : B_old.WitC.Wit cOld)
    (mig : MigratedSkewState spec B_old B_new rOld cOld)
    (outSlot : SoonSlotCell stdAlgSig Φ pIn pOut newStTy newPayTy)
    (ok : installSkewLiveSlot liveOld cert adapter banks idx gen slot rOld fOld wcOld =
            some (mig, outSlot)) :
    slotInventory outSlot = slotInventory slot := by
  obtain ⟨_, _, _, _, _, _, _, r, next, hPend, _, hSlotEq, hLease, _, hGen, _,
    hIdx, hGn, hBk, hBkG, hBud, hDma, hHeld, hRel, _, _, _⟩ :=
    installSkewLiveSlot_preserves_leases_and_budget liveOld cert adapter banks idx gen slot
      rOld fOld wcOld mig outSlot ok
  rw [hSlotEq]
  dsimp only [slotInventory, DelimitedResumption.liveSlot]
  rw [hPend]
  dsimp only [Option.map]
  rw [hLease, ← hGen, hGn, hIdx, hBk, hBkG, hBud, hDma, hRel, hHeld]

/-- Parked DMA-fenced `BoxedWordsTy` continuation (`continuationBudget = 12`, `gen = 7`). -/
@[expose] def skewBoxedResumption :
    DelimitedResumption stdAlgSig [] 0 0 BoxedWordsTy (.word 64) where
  slotIdx            := 5
  gen                := 7
  ownerBank          := 0
  ownerGeneration    := 3
  continuationBudget := 12
  hasDmaInFlight     := true
  pReleased          := .hole
  pHeld              := .exclLeaf (.inFlightLease 5 7)
  resumeTerm         :=
    .ret (Nat.le_refl 0)
      (.pair .nil
        (.pair .nil (.phiVar (.here rfl) .nil) (.litWord 60#64 .nil))
        (.pair .nil (.pair .nil (.litWord 0#64 .nil) (.litWord 0#64 .nil)) (.litWord 0#64 .nil)))
  abortState         := ((30#64, 70#64), ((0#64, 0#64), 0#64))

@[expose] def skewUpgradeServer : SchedCtx := ⟨12, 20, 1, [⟨12, 0⟩], 0⟩

/-- End-to-end cross-layout `LiveSlot` witness:
1. Parks `skewBoxedResumption` (`BoxedWordsTy`) with exclusive DMA lease `.inFlightLease 5 7`;
2. Admits & installs `reifiedBoxedToSoaCandidate` (`BoxedWordsTy ↝ PackedSoaWordsTy`) on an
   in-flight state with un-flushed `pendingDelta0 = 10#64`;
3. Conserves `slotInventory`, binds `abortState = (0x0000003c00000028#64, 0#64)`, fences DMA abort
   through `cancelingDrain` (rejecting stale fence `6`, reaping `(0x0000003c00000028#64, 0#64)` and
   exclusive lease on fence `7`), and executes holder-0 unilateral pocket exit via
   `execDirectReifiedExit` to `(0x0000003c00000000#64, 0x0000000000000028#64)`! -/
theorem liveSlot_skew_boxedToSoa_dma_and_exit_witness :
    let slot := skewBoxedResumption.liveSlot skewUpgradeServer 0
    let banks := soonSlotExampleBanks 3
    let st := witnessGenesisFloorLive.exitState
    let held := UmemView.exclLeaf (.inFlightLease 5 7)
    let idPay : Term stdAlgSig [(.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)
    let cInFlight : BoxedWordsTy.denote := ((30#64, 60#64), ((0#64, 0#64), 10#64))
    parkSoonSlot banks
      ({ lease := ⟨false, .idle 7⟩, pending := none, schedule := skewUpgradeServer } :
        SoonSlotCell stdAlgSig [] 0 0 BoxedWordsTy (.word 64))
      5 0 3 12 true .hole held held rfl skewBoxedResumption.resumeTerm
      skewBoxedResumption.abortState = some (slot, 7) ∧
    ∃ out draining freed,
      admitAndInstallReifiedSkewLiveSlot reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate
        idPay banks 5 7 slot cInFlight st = some out ∧
      out.migratedWords = (0x0000003c00000028#64, 0x0000000000000000#64) ∧
      slotInventory out.slot = slotInventory slot ∧
      abortSoonSlot out.slot 7 st = .cancelingDrain draining ∧
      reapSoonSlotDrain draining 6 = .staleGeneration ∧
      reapSoonSlotDrain draining 7 =
        .finished freed held (.ok (0x0000003c00000028#64, 0x0000000000000000#64) st, Syntax.StepObs.empty) ∧
      (execDirectReifiedExit reifiedSoaRealizerTerm reifiedSoaExitTerm out.migratedWords 40#32 st).1 =
        .ok (40#32, (0x0000003c00000000#64, 0x0000000000000028#64)) st := by
  intro slot banks st held idPay cInFlight
  have hAdmitted :=
    (admitReifiedSkewRatchet?_isSome_iff reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate).mpr
      reifiedBoxedToSoaCandidate_syntax_ok
  cases hCert : admitReifiedSkewRatchet? reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate with
  | none =>
    rw [hCert] at hAdmitted
    cases hAdmitted
  | some cert =>
    have hHdr : cert.header = reifiedBoxedToSoaCandidate.header :=
      admitReifiedSkewRatchet?_header hCert
    have hWits := boxedToPackedSoa_reified_direct_migration_witness st Syntax.StepObs.empty
    have hMig1 :
        (execDirectWordMigration reifiedBoxedFlushTerm reifiedBoxedToSoaMigrateTerm cInFlight st).1 =
          .ok (0x0000003c00000028#64, 0x0000000000000000#64) st :=
      hWits.2.2.2.2.2.2.2.2.2.1
    have hExit1 :
        (execDirectReifiedExit reifiedSoaRealizerTerm reifiedSoaExitTerm
          (0x0000003c00000028#64, 0x0000000000000000#64) 40#32 st).1 =
          .ok (40#32, (0x0000003c00000000#64, 0x0000000000000028#64)) st :=
      hWits.2.2.2.2.2.2.2.2.2.2.2.2.1
    let packedTarget : PackedSoaWordsTy.denote :=
      (0x0000003c00000028#64, 0x0000000000000000#64)
    have hResMig :
        ∃ nextRes,
          migrateSkewResumption idPay reifiedBoxedFlushTerm reifiedBoxedToSoaMigrateTerm
            packedTarget skewBoxedResumption = some nextRes ∧
          nextRes.gen = 7 ∧ nextRes.hasDmaInFlight = true ∧
          nextRes.pHeld = held ∧ nextRes.abortState = packedTarget :=
      ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨nextRes, hNextEq, hGen7, hDmaTrue, hHeldEq, hAbortEq⟩ := hResMig
    let out₀ : InstalledReifiedSkewSlot (Φ := []) PackedSoaWordsTy (.word 64) :=
      ⟨packedTarget, st, nextRes.liveSlot skewUpgradeServer 0⟩
    have hInstallCert :
        installReifiedSkewLiveSlot cert idPay banks 5 7 slot cInFlight st = some out₀ := by
      unfold installReifiedSkewLiveSlot
      split
      · rename_i r hPend _
        have hREq : r = skewBoxedResumption := (Option.some.inj hPend).symm
        subst hREq
        split
        · rw [hHdr]
          dsimp only [reifiedBoxedToSoaCandidate, reifiedBoxedToSoaHeader]
          rw [hMig1]
          dsimp only [Option.map]
          rw [hNextEq]
          rfl
        · rename_i hNotReady
          exact False.elim (hNotReady ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩)
      · rename_i _ _ hBad
        exact False.elim (hBad skewBoxedResumption rfl rfl)
    have hAdmitInstall :
        admitAndInstallReifiedSkewLiveSlot reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate
          idPay banks 5 7 slot cInFlight st = some out₀ := by
      unfold admitAndInstallReifiedSkewLiveSlot
      rw [hCert]
      exact hInstallCert
    have hInv := (installReifiedSkewLiveSlot_preserves_inventory
      cert idPay banks 5 7 slot cInFlight st out₀ hInstallCert).1
    obtain ⟨hAbort, _, _, hReap7⟩ :=
      soonSlot_abort_dma_enters_cancelingDrain nextRes skewUpgradeServer 0 hDmaTrue st
    rw [hGen7, hAbortEq] at hAbort hReap7
    rw [hHeldEq] at hReap7
    exact ⟨rfl, out₀, _, _, hAdmitInstall, rfl, hInv, hAbort, rfl, hReap7, hExit1⟩

end SkewLiveSlot

end Aurora.OS
end
