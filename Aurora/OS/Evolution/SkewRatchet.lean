module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Base
public import Aurora.Proof.SkewPresBridge
public import Aurora.OS.Kernel.Ratchet
public import Aurora.Lithium.ZkBook.Circuit
public import Aurora.Meta.TowerMigration
public import Aurora.Core.BunchedUmem
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node

/-!
# `Aurora.OS.Evolution.SkewRatchet` — Ransom-Free Representation-Changing `SkewParetoRatchet` & Framed Pocket-Exit Migration

Upgrades `Aurora.OS`'s live upgrade and Pareto-ratchet architecture (`Aurora/OS/Kernel/Ratchet.lean`,
`Aurora/OS/Evolution/LiveSlot.lean`) from raw-`obsProj` representation lock-in to **ransom-free,
representation-changing `SkewParetoRatchet`** (`Observe_old ≫ Realize_new` preserving unilateral
holder pocket exit):

1. **Why `ParetoRatchetCert` Locked Representation & Commitments, and How `SkewParetoRatchet` Frees Them**:
   - `ParetoRatchetCert` required `oldB` and `newB` to inhabit the exact same syntactic signature
     `(Φ, Δ, pIn, pOut)` and satisfy `obsProj stNew = obsProj stOld` (`mem`, `regs`, `pc`, and
     `transcript` word-for-word identical), rejecting every data-layout upgrade (boxed multi-cell
     heap $\leadsto$ packed SoA words) and every commitment-reducing upgrade;
   - `SkewParetoRatchet spec B_old B_new` anchors both `B_old : ConcreteSkewBundle A C_old` and
     `B_new : ConcreteSkewBundle A C_new` to a shared abstract contract category `A : CompCat`,
     allowing `C_old` and `C_new` to have **completely distinct state types, memory layouts,
     witness types `WitC`, and commitment counts** while strictly dropping `measureCost` and
     never increasing `wcetCeiling` or `obsSlackWcet`.

2. **Ransom-Free Constructive Synthesis (`Type`-Valued `Realizability` + Total Witness Synthesizer)**:
   - Carries `realizeNew : B_new.impl.Realizability allowA` in `Type` together with a computable
     `SkewWitnessBridge` (`realizeWit : ∀ r, WitA (rAbstractState r) → WitC_new (rConcreteState r)`);
   - `executeRansomFreeExit` deterministically extracts a valid concrete exit run and valid concrete
     witness directly from the public certificate + holder's own abstract witness (`0 Classical.choice`),
     departing from the certificate's seed representative; `executeLiveExit` does the same from the
     holder's own concrete state in flight;
   - `no_valid_reachable_exit_refutes_ratchet` and `ransom_lockedPay_refuted`: when no valid
     concrete witness exists at any exit the holder can reach (`lockedPay(p * q = 7)`: the witness
     set is empty), `SkewParetoRatchet` is uninhabited (`→ False`); when valid witnesses exist
     (`p * q = 15`), the seeded exit on balance 50 returns a valid pair for every certificate.
     Section 7.1 separately checks the cost of one particular reified term.
   - `embedSameObsParetoRatchet` embeds existing `ParetoRatchetCert` upgrades into `SkewParetoRatchet`
     via `SkewImpl.fromStraight`.

3. **Live Cross-Representation Migration (`migrateAcrossSkew`), `SoonSlotCell` Integration, &
   Parallel/Bunched Pocket Framing (`Towers.Experiments.Parallel` × `BunchedUmem`)**:
   - `migrateAcrossSkew` flushes any mid-flight `c_old` (with un-flushed local slack!) via
     `Observe_old` to `o_old`, recovers `a : A.State`, and enters `C_new` via `Realize_new`;
   - `installSkewLiveSlot` atomically pairs `migrateAcrossSkew` with `SoonSlotCell` syntactic
     continuation migration (`SyntacticMigrationAdapter`), preserving `slotInventory`, `pHeld`,
     `pReleased`, `resumptionGrade`, and DMA drain fences;
   - `parallelStackCommutes` solves Faré's `Parallel.agda` TODO constructively (stacking commutes
     with arbitrary indexed parallel products even when opposite layers lead in different pockets),
     and `selectivePocketBarrier` flushes holder `h`'s pocket while every other holder `j ≠ h`
     takes the identity step (`SelectivePocketFlush.frameIdle`), so any state-indexed frame view
     that does not read pocket `h` is unchanged;
   - `SkewRatchetChain` threads a concrete state in flight and its witness through arbitrarily
     long chains of heterogeneous representation upgrades `C₀ ↝ C₁ ↝ ⋯ ↝ Cₖ`
     (`migrateAlongChain`), and the holder exits from the state the chain ends in.
-/

public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.OS.Evolution

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.OS
open Aurora.Meta.SkewTower
open Aurora.Proof.PresSquares
open Aurora.Proof.SkewPresBridge

/-! ## 1. Abstract Floor Contract, Concrete Skew Bundles, `SkewFloorLiveCert`, & `SkewParetoRatchet` -/

/-- Shared abstract contract specification over `A : CompCat`:
- `FloorInv`: abstract conservation/safety invariant preserved along abstract transitions;
- `WitA`: user-held abstract authorization/witness fiber (capabilities, pocket keys, balances);
- `ExitTarget`: post-condition of unilateral pocket exit;
- `exitStep`: constructive unilateral exit transition available from every `FloorInv` state. -/
structure AbstractFloorSpec (A : CompCat) where
  FloorInv   : A.State → Prop
  WitA       : WitnessFiber A
  ExitTarget : A.State → Prop
  floor_step : ∀ {a₁ a₂ : A.State}, FloorInv a₁ → A.Hom a₁ a₂ → FloorInv a₂
  exitStep   : ∀ (a : A.State), FloorInv a →
                 Σ (aExit : A.State) (_f : A.Hom a aExit),
                   PLift (FloorInv aExit ∧ ExitTarget aExit)

/-- Concrete implementation bundle implementing abstract contract `A` in concrete machine/layout
category `C`, with concrete witness requirement `WitC` and recovery-slack test `allowC`.

`measureCost`, `wcetCeiling` and `obsSlackWcet` are numbers the bundle *declares*. Nothing in this
record ties them to runs of `C`, and `SkewParetoRatchet` compares the declared numbers of two
bundles. `ObsSlackBoundedBy` is the law under which `obsSlackWcet` is a proved bound on recovery
slack, and the reified endpoints of §7 get proved per-term step and node budgets from
`checkReifiedSkewSyntax`. -/
structure ConcreteSkewBundle (A C : CompCat) where
  impl         : SkewImpl A C
  measureCost  : Nat
  wcetCeiling  : Nat
  obsSlackWcet : Nat
  WitC         : WitnessFiber C
  allowC       : Test C

/-- `B.obsSlackWcet` is a proved bound in the cost model `cost`: every recovery slack admitted by
`B.allowC` costs at most `B.obsSlackWcet`. -/
@[expose] def ConcreteSkewBundle.ObsSlackBoundedBy {A C : CompCat} (B : ConcreteSkewBundle A C)
    (cost : ∀ {x y : C.State}, C.Hom x y → Nat) : Prop :=
  ∀ {x y : C.State} (k : C.Hom x y), B.allowC k → cost k ≤ B.obsSlackWcet

/-- **Ransom-Free Skew Floor Liveness Certificate (`SkewFloorLiveCert`):**
Certifies in `Type` (`0 Classical.choice`) that `B` is observable within `B.allowC`, interpretable,
realizable within exit-preserving `allowA`, seeded at every abstract state, and equipped with a
computable `SkewWitnessBridge` synthesizing valid concrete witnesses from `spec.WitA`. -/
structure SkewFloorLiveCert {A C : CompCat}
    (spec : AbstractFloorSpec A) (B : ConcreteSkewBundle A C) where
  allowA                : Test A
  allowA_preserves_exit : ∀ {x y : A.State} (k : A.Hom x y),
                            allowA k → spec.ExitTarget x → spec.ExitTarget y
  observe               : B.impl.Observability B.allowC
  interp                : B.impl.SplitInterpretability
  realize               : B.impl.Realizability allowA
  seedObs               : ∀ (a : A.State),
                            Σ (o : B.impl.ObservationPoint), PLift (B.impl.oAbstractState o = a)
  witBridge             : SkewWitnessBridge B.impl spec.WitA B.WitC

/-- **Representation-Changing Ransom-Free Pareto Ratchet Certificate (`SkewParetoRatchet`):**
Upgrades `B_old : ConcreteSkewBundle A C_old` to `B_new : ConcreteSkewBundle A C_new` across
**distinct concrete categories `C_old` and `C_new`** (different memory layouts, state types,
witness types, and commitment counts) strictly when:
1. The declared cost strictly drops (`0 < requiredDrop`,
   `B_new.measureCost + requiredDrop ≤ B_old.measureCost`);
2. The declared `wcetCeiling` and `obsSlackWcet` never regress;
3. `B_new` supplies `Type`-valued `Observability`, `SplitInterpretability`, exit-preserving
   `Realizability`, and a computable `SkewWitnessBridge` (`realizeWit` + `observeWit`).

Clauses 1 and 2 compare declared numbers. `ConcreteSkewBundle.ObsSlackBoundedBy` turns
`obsSlackWcet` into a bound on recovery alone (`skewRatchetChain_exit_recovery_within_initial_ceiling`).
The reified gate `checkReifiedSkewSyntax` separately checks four per-term budgets.
Neither law identifies `measureCost` or `wcetCeiling` with the cost of a run. -/
structure SkewParetoRatchet {A C_old C_new : CompCat}
    (spec : AbstractFloorSpec A)
    (B_old : ConcreteSkewBundle A C_old)
    (B_new : ConcreteSkewBundle A C_new) where
  requiredDrop          : Nat
  drop_pos              : 0 < requiredDrop
  cost_strict           : B_new.measureCost + requiredDrop ≤ B_old.measureCost
  wcet_noninc           : B_new.wcetCeiling ≤ B_old.wcetCeiling
  obsSlack_noninc       : B_new.obsSlackWcet ≤ B_old.obsSlackWcet
  allowA                : Test A
  allowA_preserves_exit : ∀ {x y : A.State} (k : A.Hom x y),
                            allowA k → spec.ExitTarget x → spec.ExitTarget y
  observeNew            : B_new.impl.Observability B_new.allowC
  interpNew             : B_new.impl.SplitInterpretability
  realizeNew            : B_new.impl.Realizability allowA
  seedObsNew            : ∀ (a : A.State),
                            Σ (o : B_new.impl.ObservationPoint),
                              PLift (B_new.impl.oAbstractState o = a)
  witBridgeNew          : SkewWitnessBridge B_new.impl spec.WitA B_new.WitC

/-- Transport `SkewFloorLiveCert` across any representation-changing `SkewParetoRatchet`. -/
@[expose] def transportSkewFloorLive {A C_old C_new : CompCat}
    {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    (cert : SkewParetoRatchet spec B_old B_new)
    (_liveOld : SkewFloorLiveCert spec B_old) :
    SkewFloorLiveCert spec B_new where
  allowA                := cert.allowA
  allowA_preserves_exit := cert.allowA_preserves_exit
  observe               := cert.observeNew
  interp                := cert.interpNew
  realize               := cert.realizeNew
  seedObs               := cert.seedObsNew
  witBridge             := cert.witBridgeNew

/-- Publicly synthesized concrete exit package produced deterministically from `SkewFloorLiveCert`
and the holder's own abstract witness (`0` proposer secrets, `0 Classical.choice`). -/
structure ConcreteExitExecution {A C : CompCat}
    (spec : AbstractFloorSpec A) (B : ConcreteSkewBundle A C) (a : A.State) : Type where
  departObs   : B.impl.ObservationPoint
  arriveReal  : B.impl.RealizationPoint
  concreteRun : C.Hom (B.impl.oConcreteState departObs) (B.impl.rConcreteState arriveReal)
  concreteWit : B.WitC.Wit (B.impl.rConcreteState arriveReal)

/-- **Deterministic Public Exit Synthesis (`executeRansomFreeExit`):**
Anyone holding `live : SkewFloorLiveCert spec B` and their own abstract witness `wa : spec.WitA.Wit a`
deterministically computes both the concrete exit transition in `C` and a valid concrete witness
`wc : B.WitC.Wit (B.impl.rConcreteState arriveReal)` without consulting the upgrade proposer.

The run departs from `live.seedObs a`, the certificate's chosen representative of the abstract
state `a`. A holder who sits at a particular concrete state exits with `executeLiveExit`, whose
run starts at that state. -/
@[expose] def executeRansomFreeExit {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (a : A.State) (hFloor : spec.FloorInv a)
    (wa : spec.WitA.Wit a) :
    ConcreteExitExecution spec B a :=
  let ⟨oSeed, hSeed⟩ := live.seedObs a
  let ⟨_aExit, fExit, _⟩ := spec.exitStep a hFloor
  let fFromSeed := hSeed.down.symm ▸ fExit
  let waSeed : spec.WitA.Wit (B.impl.oAbstractState oSeed) := hSeed.down.symm ▸ wa
  let pushed := live.witBridge.pushWit live.realize oSeed fFromSeed waSeed
  { departObs   := oSeed
    arriveReal  := pushed.target
    concreteRun := pushed.concreteRun
    concreteWit := pushed.concreteWit }

theorem executeRansomFreeExit_sound {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (a : A.State) (hFloor : spec.FloorInv a)
    (wa : spec.WitA.Wit a) (hWa : spec.WitA.Valid a wa) :
    let ex := executeRansomFreeExit live a hFloor wa
    B.impl.oAbstractState ex.departObs = a ∧
    spec.FloorInv (B.impl.rAbstractState ex.arriveReal) ∧
    spec.ExitTarget (B.impl.rAbstractState ex.arriveReal) ∧
    B.WitC.Valid (B.impl.rConcreteState ex.arriveReal) ex.concreteWit := by
  intro ex
  let oSeed := (live.seedObs a).1
  have hSeed : B.impl.oAbstractState oSeed = a := (live.seedObs a).2.down
  let aExit := (spec.exitStep a hFloor).1
  let fExit := (spec.exitStep a hFloor).2.1
  have hTargetExit : spec.ExitTarget aExit := (spec.exitStep a hFloor).2.2.down.2
  let fFromSeed : A.Hom (B.impl.oAbstractState oSeed) aExit := hSeed.symm ▸ fExit
  let waSeed : spec.WitA.Wit (B.impl.oAbstractState oSeed) := hSeed.symm ▸ wa
  have hWaSeed : spec.WitA.Valid (B.impl.oAbstractState oSeed) waSeed := by
    have aux : ∀ (x : A.State) (p : x = a),
        spec.WitA.Valid x (p.symm ▸ wa) := by
      intro x p; subst p; exact hWa
    exact aux (B.impl.oAbstractState oSeed) hSeed
  let t := live.realize oSeed fFromSeed
  have hValidC := live.witBridge.pushWit_valid live.realize oSeed fFromSeed waSeed hWaSeed
  have hFloorStart : spec.FloorInv (B.impl.oAbstractState oSeed) := by
    rw [hSeed]; exact hFloor
  have hFloorEnd : spec.FloorInv (B.impl.rAbstractState t.target) :=
    spec.floor_step hFloorStart (B.impl.bridge.abstractHom t.bridgeRun)
  have hExitEnd : spec.ExitTarget (B.impl.rAbstractState t.target) :=
    live.allowA_preserves_exit t.slack t.slackOk hTargetExit
  exact ⟨hSeed, hFloorEnd, hExitEnd, hValidC⟩

/-- The exit follows one bridge arrow. Its concrete projection is the executed run.
Its abstract projection accounts for the requested exit and the allowed overshoot,
and transports the holder's own witness to the very input of `realizeWit`. -/
theorem executeRansomFreeExit_witness_path {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (a : A.State) (hFloor : spec.FloorInv a)
    (wa : spec.WitA.Wit a) :
    let ex := executeRansomFreeExit live a hFloor wa
    let plan := spec.exitStep a hFloor
    ∃ (p : B.impl.oAbstractState ex.departObs = a)
      (g : B.impl.bridge.B.Hom (B.impl.observeAt ex.departObs) (B.impl.realizeAt ex.arriveReal))
      (k : A.Hom plan.1 (B.impl.rAbstractState ex.arriveReal)),
      Nonempty (live.allowA k) ∧
      B.impl.bridge.abstractHom g = A.comp (Bridge.transportHom A p.symm rfl plan.2.1) k ∧
      ex.concreteRun = B.impl.bridge.concreteHom g ∧
      ex.concreteWit = live.witBridge.realizeWit ex.arriveReal
        (spec.WitA.stepWit (B.impl.bridge.abstractHom g)
          (p.symm ▸ wa : spec.WitA.Wit (B.impl.oAbstractState ex.departObs))) := by
  intro ex plan
  let o := (live.seedObs a).1
  have p : B.impl.oAbstractState o = a := (live.seedObs a).2.down
  let f : A.Hom (B.impl.oAbstractState o) plan.1 := p.symm ▸ plan.2.1
  let t := live.realize o f
  exact ⟨p, t.bridgeRun, t.slack, ⟨t.slackOk⟩, t.accountsEq, rfl, rfl⟩

/-- The exit's arrival state is reachable in `A` from the holder's own state `a`: the abstract
exit step followed by the realization overshoot. -/
theorem executeRansomFreeExit_reachable {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (a : A.State) (hFloor : spec.FloorInv a)
    (wa : spec.WitA.Wit a) :
    Nonempty (A.Hom a
      (B.impl.rAbstractState (executeRansomFreeExit live a hFloor wa).arriveReal)) := by
  obtain ⟨_, _, k, _⟩ := executeRansomFreeExit_witness_path live a hFloor wa
  exact ⟨A.comp (spec.exitStep a hFloor).2.1 k⟩

/-- A concrete state in flight: `cur` was reached by `run` from the realization point `origin`,
and `wit` is the holder's concrete witness at `cur`. Realization points are the states with
`run = id` (`InFlightSkewState.atRealization`). -/
structure InFlightSkewState {A C : CompCat} (B : ConcreteSkewBundle A C) : Type where
  origin : B.impl.RealizationPoint
  cur    : C.State
  run    : C.Hom (B.impl.rConcreteState origin) cur
  wit    : B.WitC.Wit cur

/-- The state in flight that sits at the realization point `r` itself. -/
abbrev InFlightSkewState.atRealization {A C : CompCat} (B : ConcreteSkewBundle A C)
    (r : B.impl.RealizationPoint) (w : B.WitC.Wit (B.impl.rConcreteState r)) :
    InFlightSkewState B :=
  ⟨r, B.impl.rConcreteState r, C.id (B.impl.rConcreteState r), w⟩

/-- The floor holds where the run started and the holder's witness is valid where it now is. -/
@[expose] def InFlightSkewState.Sound {A C : CompCat} (spec : AbstractFloorSpec A)
    {B : ConcreteSkewBundle A C} (s : InFlightSkewState B) : Prop :=
  spec.FloorInv (B.impl.rAbstractState s.origin) ∧ B.WitC.Valid s.cur s.wit

/-- Exit package for a holder whose concrete state is `c`. The types of `recovery` and `exitRun`
make the run start at `c`: an `allowC`-admissible recovery from `c` to the observation point
`departObs`, then the exit run from there to the realization point `arriveReal`. -/
structure LiveExitExecution {A C : CompCat} (B : ConcreteSkewBundle A C) (c : C.State) :
    Type where
  departObs   : B.impl.ObservationPoint
  recovery    : C.Hom c (B.impl.oConcreteState departObs)
  recoveryOk  : B.allowC recovery
  arriveReal  : B.impl.RealizationPoint
  exitRun     : C.Hom (B.impl.oConcreteState departObs) (B.impl.rConcreteState arriveReal)
  concreteWit : B.WitC.Wit (B.impl.rConcreteState arriveReal)

/-- The whole concrete exit run from the holder's state `c`. -/
@[expose] def LiveExitExecution.liveRun {A C : CompCat} {B : ConcreteSkewBundle A C}
    {c : C.State} (ex : LiveExitExecution B c) :
    C.Hom c (B.impl.rConcreteState ex.arriveReal) :=
  C.comp ex.recovery ex.exitRun

/-- **Unilateral exit from the holder's own concrete state (`executeLiveExit`):**
recovers `s.cur` to an observation point with `live.observe` (`pullWit`), extracts the abstract
witness there, takes the abstract exit step from that observation point and realizes it
(`pushWit`). No seed is consulted, so the run starts at `s.cur`. The result is `none` only when
the witness bridge extracts no abstract witness from `s.wit`, which `executeLiveExit_sound`
excludes for a valid witness. -/
@[expose] def executeLiveExit {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (s : InFlightSkewState B)
    (hFloor : spec.FloorInv (B.impl.rAbstractState s.origin)) :
    Option (LiveExitExecution B s.cur) :=
  let pulled := live.witBridge.pullWit live.observe live.interp s.origin s.run s.wit
  pulled.extractedWit.map fun waObs =>
    let fExit := (spec.exitStep (B.impl.oAbstractState pulled.target)
      (spec.floor_step hFloor pulled.abstractRun)).2.1
    let pushed := live.witBridge.pushWit live.realize pulled.target fExit waObs
    { departObs   := pulled.target
      recovery    := pulled.recovery
      recoveryOk  := pulled.recoveryOk
      arriveReal  := pushed.target
      exitRun     := pushed.concreteRun
      concreteWit := pushed.concreteWit }

/-- **Soundness of the live exit (`executeLiveExit_sound`):**
from every sound state in flight the exit exists, keeps the floor at its observation point,
arrives at a realization point satisfying `FloorInv ∧ ExitTarget` with a valid concrete witness,
and the concrete history `s.run ≫ recovery ≫ exitRun` from the origin is the concrete leg of
one bridge run. -/
theorem executeLiveExit_sound {A C : CompCat}
    {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}
    (live : SkewFloorLiveCert spec B) (s : InFlightSkewState B)
    (hSound : s.Sound spec) :
    ∃ ex : LiveExitExecution B s.cur,
      executeLiveExit live s hSound.1 = some ex ∧
      spec.FloorInv (B.impl.oAbstractState ex.departObs) ∧
      spec.FloorInv (B.impl.rAbstractState ex.arriveReal) ∧
      spec.ExitTarget (B.impl.rAbstractState ex.arriveReal) ∧
      B.WitC.Valid (B.impl.rConcreteState ex.arriveReal) ex.concreteWit ∧
      ∃ bridgeRun : B.impl.bridge.B.Hom (B.impl.realizeAt s.origin)
          (B.impl.realizeAt ex.arriveReal),
        B.impl.bridge.concreteHom bridgeRun = C.comp s.run ex.liveRun := by
  obtain ⟨hFloor, hWit⟩ := hSound
  obtain ⟨waObs, hExt, hWaObs⟩ :=
    live.witBridge.pullWit_sound live.observe live.interp s.origin s.run s.wit hWit
  let pulled := live.witBridge.pullWit live.observe live.interp s.origin s.run s.wit
  have hFloorObs : spec.FloorInv (B.impl.oAbstractState pulled.target) :=
    spec.floor_step hFloor pulled.abstractRun
  let fExit := (spec.exitStep (B.impl.oAbstractState pulled.target) hFloorObs).2.1
  have hExitTarget :
      spec.ExitTarget (spec.exitStep (B.impl.oAbstractState pulled.target) hFloorObs).1 :=
    (spec.exitStep (B.impl.oAbstractState pulled.target) hFloorObs).2.2.down.2
  let tObs := live.observe s.origin s.run
  let tReal := live.realize pulled.target fExit
  let pushed := live.witBridge.pushWit live.realize pulled.target fExit waObs
  let ex : LiveExitExecution B s.cur :=
    { departObs   := pulled.target
      recovery    := pulled.recovery
      recoveryOk  := pulled.recoveryOk
      arriveReal  := pushed.target
      exitRun     := pushed.concreteRun
      concreteWit := pushed.concreteWit }
  have hEq : executeLiveExit live s hFloor = some ex := by
    dsimp only [executeLiveExit]
    rw [hExt]
    rfl
  have hValidC := live.witBridge.pushWit_valid live.realize pulled.target fExit waObs hWaObs
  have hFloorEnd : spec.FloorInv (B.impl.rAbstractState tReal.target) :=
    spec.floor_step hFloorObs (B.impl.bridge.abstractHom tReal.bridgeRun)
  have hExitEnd : spec.ExitTarget (B.impl.rAbstractState tReal.target) :=
    live.allowA_preserves_exit tReal.slack tReal.slackOk hExitTarget
  have hAcc : B.impl.bridge.concreteHom tObs.bridgeRun = C.comp s.run tObs.slack :=
    tObs.accountsEq
  refine ⟨ex, hEq, hFloorObs, hFloorEnd, hExitEnd, hValidC,
    B.impl.bridge.B.comp tObs.bridgeRun tReal.bridgeRun, ?_⟩
  exact (B.impl.bridge.concreteHom_comp tObs.bridgeRun tReal.bridgeRun).trans
    ((congrArg (fun g => C.comp g (B.impl.bridge.concreteHom tReal.bridgeRun)) hAcc).trans
      (C.assoc s.run tObs.slack (B.impl.bridge.concreteHom tReal.bridgeRun)))

/-! ## 2. Anti-Ransom Refutation (`lockedPay(p * q = N)`) & Embedding of `ParetoRatchetCert` -/

/-- Refute an upgrade when every proposed witness map fails on this holder's input.
The map has no assumed correctness law. Only outputs obtained by transporting `wa₀`
along a bridge run realizing this particular exit request are tested. The maps
include constant maps whenever the witness fibers permit them. This gives no
lower bound on the work of computing a witness. -/
theorem ransom_without_synthesizer_refuted {A C_old C_ransom : CompCat}
    (spec : AbstractFloorSpec A)
    (B_old : ConcreteSkewBundle A C_old)
    (B_ransom : ConcreteSkewBundle A C_ransom)
    (liveOld : SkewFloorLiveCert spec B_old)
    (a₀ : A.State) (hFloor₀ : spec.FloorInv a₀)
    (wa₀ : spec.WitA.Wit a₀) (hWa₀ : spec.WitA.Valid a₀ wa₀)
    (hNo :
      let I := B_ransom.impl
      let plan := spec.exitStep a₀ hFloor₀
      ∀ (synth : ∀ r : I.RealizationPoint,
          spec.WitA.Wit (I.rAbstractState r) → B_ransom.WitC.Wit (I.rConcreteState r))
        (o : I.ObservationPoint) (p : I.oAbstractState o = a₀)
        (r : I.RealizationPoint) (g : I.bridge.B.Hom (I.observeAt o) (I.realizeAt r))
        (k : A.Hom plan.1 (I.rAbstractState r)),
        I.bridge.abstractHom g = A.comp (Bridge.transportHom A p.symm rfl plan.2.1) k →
        spec.ExitTarget (I.rAbstractState r) →
        ¬ B_ransom.WitC.Valid (I.rConcreteState r)
          (synth r (spec.WitA.stepWit (I.bridge.abstractHom g)
            (p.symm ▸ wa₀ : spec.WitA.Wit (I.oAbstractState o))))) :
    SkewParetoRatchet spec B_old B_ransom → False := by
  intro cert
  let live := transportSkewFloorLive cert liveOld
  let ex := executeRansomFreeExit live a₀ hFloor₀ wa₀
  obtain ⟨_, _, hTarget, hValid⟩ := executeRansomFreeExit_sound live a₀ hFloor₀ wa₀ hWa₀
  obtain ⟨p, g, k, _, hAcc, _, hWit⟩ := executeRansomFreeExit_witness_path live a₀ hFloor₀ wa₀
  exact hNo live.witBridge.realizeWit ex.departObs p ex.arriveReal g k hAcc hTarget
    (Eq.mp (congrArg (B_ransom.WitC.Valid (B_ransom.impl.rConcreteState ex.arriveReal)) hWit)
      hValid)

/-- **No valid witness at any reachable exit refutes the ratchet
(`no_valid_reachable_exit_refutes_ratchet`):**
if no realization point that is reachable in `A` from the holder's state `a₀` and satisfies
`spec.ExitTarget` carries a valid concrete witness of `B_ransom`, then
`SkewParetoRatchet spec B_old B_ransom` is uninhabited, however far `B_ransom` lowers its
declared cost. The premise is about the absence of valid witnesses at the holder's reachable
exits. It does not cover an upgrade whose valid witnesses exist and are only hard to compute:
the reified gate of §7.1 bounds that case by term budgets. -/
theorem no_valid_reachable_exit_refutes_ratchet {A C_old C_ransom : CompCat}
    (spec : AbstractFloorSpec A)
    (B_old : ConcreteSkewBundle A C_old)
    (B_ransom : ConcreteSkewBundle A C_ransom)
    (liveOld : SkewFloorLiveCert spec B_old)
    (a₀ : A.State) (hFloor₀ : spec.FloorInv a₀)
    (wa₀ : spec.WitA.Wit a₀) (hWa₀ : spec.WitA.Valid a₀ wa₀)
    (hNoValidExitWit : ∀ (r : B_ransom.impl.RealizationPoint),
      A.Hom a₀ (B_ransom.impl.rAbstractState r) →
      spec.ExitTarget (B_ransom.impl.rAbstractState r) →
      ∀ wc : B_ransom.WitC.Wit (B_ransom.impl.rConcreteState r),
        ¬ B_ransom.WitC.Valid (B_ransom.impl.rConcreteState r) wc) :
    SkewParetoRatchet spec B_old B_ransom → False := by
  refine ransom_without_synthesizer_refuted spec B_old B_ransom liveOld a₀ hFloor₀ wa₀ hWa₀ ?_
  dsimp only
  intro _ _ _ r _ k _ hExit
  exact hNoValidExitWit r (A.comp (spec.exitStep a₀ hFloor₀).2.1 k) hExit _

/-- Simple 1-pocket balance contract `Nat`: state is current locked balance (`0` = exited). -/
abbrev SinglePocketCat : CompCat where
  State := Nat
  Hom bal₁ bal₂ := PLift (bal₂ ≤ bal₁)
  id _ := ⟨Nat.le_refl _⟩
  comp f g := ⟨Nat.le_trans g.down f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev singlePocketSpec : AbstractFloorSpec SinglePocketCat where
  FloorInv bal := bal ≤ 100
  WitA := WitnessFiber.unitFiber SinglePocketCat (fun bal => bal ≤ 100)
            (fun f h => Nat.le_trans f.down h)
  ExitTarget bal := bal = 0
  floor_step h f := Nat.le_trans f.down h
  exitStep bal _ := ⟨0, ⟨Nat.zero_le bal⟩, ⟨⟨Nat.zero_le 100, rfl⟩⟩⟩

/-- Honest baseline bundle (`measureCost = 20`, `wcetCeiling = 4`, witness-free exit). -/
abbrev honestBaselineBundle : ConcreteSkewBundle SinglePocketCat SinglePocketCat where
  impl         := SkewImpl.fromStraight (Bridge.idBridge SinglePocketCat)
  measureCost  := 20
  wcetCeiling  := 4
  obsSlackWcet := 0
  WitC         := singlePocketSpec.WitA
  allowC       := noSlack SinglePocketCat

@[expose] def honestBaselineLive : SkewFloorLiveCert singlePocketSpec honestBaselineBundle where
  allowA := noSlack SinglePocketCat
  allowA_preserves_exit _ hk hEx := hk.stateEq ▸ hEx
  observe _ {_z} f := ⟨_z, f, SinglePocketCat.id _z, ⟨rfl, rfl⟩, (SinglePocketCat.comp_id f).symm⟩
  interp := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun _ _ h => h }
  realize _ {_z} f := ⟨_z, f, SinglePocketCat.id _z, ⟨rfl, rfl⟩, (SinglePocketCat.comp_id f).symm⟩
  seedObs a := ⟨a, ⟨rfl⟩⟩
  witBridge := SkewWitnessBridge.ofTotal (fun _ w => w) (fun _ _ h => h)
                 (fun _ w => w) (fun _ _ h => h)

/-- `lockedPay(modulusN)` ransom bundle: strictly lowers `measureCost` (`20 → 8`) and `wcetCeiling`
(`4 → 2`) while preserving safety (`bal₂ ≤ bal₁`), but gates concrete validity on supplying
nontrivial factors `1 < p ∧ 1 < q ∧ p * q = modulusN`. -/
abbrev ransomFactorGateBundle (modulusN : Nat) :
    ConcreteSkewBundle SinglePocketCat SinglePocketCat where
  impl         := SkewImpl.fromStraight (Bridge.idBridge SinglePocketCat)
  measureCost  := 8
  wcetCeiling  := 2
  obsSlackWcet := 0
  WitC := {
    Wit := fun _ => Nat × Nat
    Valid := fun bal pq => bal ≤ 100 ∧ 1 < pq.1 ∧ 1 < pq.2 ∧ pq.1 * pq.2 = modulusN
    stepWit := fun _ pq => pq
    stepWit_valid := fun f _ h => ⟨Nat.le_trans f.down h.1, h.2⟩
  }
  allowC := noSlack SinglePocketCat

private theorem no_nontrivial_factors_of_7 (p q : Nat)
    (hp : 1 < p) (hq : 1 < q) (hProd : p * q = 7) : False := by
  have hp7 : p ≤ 7 := by
    have h1 : p * 1 ≤ p * q := Nat.mul_le_mul_left p (by omega)
    omega
  have hq7 : q ≤ 7 := by
    have h1 : 1 * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    omega
  match p, q with
  | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7
  | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7
  | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7
  | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 =>
    revert hProd; decide
  | 0, _ | 1, _ | _, 0 | _, 1 => omega
  | _ + 8, _ => omega
  | _, _ + 8 => omega

/-- The bundle for 7 lowers the declared cost and ceiling but has no ratchet
certificate. For 15 the seeded exit of any such certificate at balance 50
returns a witness satisfying both strict lower bounds and the product equation. -/
theorem ransom_lockedPay_refuted :
    (ransomFactorGateBundle 7).measureCost < honestBaselineBundle.measureCost ∧
    (ransomFactorGateBundle 7).wcetCeiling ≤ honestBaselineBundle.wcetCeiling ∧
    (SkewParetoRatchet singlePocketSpec honestBaselineBundle (ransomFactorGateBundle 7) → False) ∧
    (∀ cert : SkewParetoRatchet singlePocketSpec honestBaselineBundle (ransomFactorGateBundle 15),
      let pq := (executeRansomFreeExit (transportSkewFloorLive cert honestBaselineLive)
        50 (by decide) PUnit.unit).concreteWit
      1 < pq.1 ∧ 1 < pq.2 ∧ pq.1 * pq.2 = 15) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine no_valid_reachable_exit_refutes_ratchet singlePocketSpec
      honestBaselineBundle (ransomFactorGateBundle 7) honestBaselineLive
      50 (by decide) PUnit.unit (show (50 : Nat) ≤ 100 by decide) ?_
    intro _ _ _ pq hVal
    exact no_nontrivial_factors_of_7 pq.1 pq.2 hVal.2.1 hVal.2.2.1 hVal.2.2.2
  · intro cert
    have ⟨_, _, _, hVal⟩ := executeRansomFreeExit_sound
      (transportSkewFloorLive cert honestBaselineLive) 50 (by decide)
      PUnit.unit (show (50 : Nat) ≤ 100 by decide)
    exact hVal.2

/-! ### 2.1 Embedding Existing Same-`obsProj` `ParetoRatchetCert` Into `SkewParetoRatchet` -/

/-- `CompCat` over `Option (retTy.denote × ObsState)` modelling genesis-exit + floor-preserving runs
of `UpgradeBundle` from `Aurora/OS/Kernel/Ratchet.lean`. -/
abbrev BundleObsCat {Sig : AlgSig} {retTy : Ty Sig}
    (FloorInv : retTy.denote → ObsState → Prop) : CompCat where
  State := Option (retTy.denote × ObsState)
  Hom s₁ s₂ := PLift (∀ v o, s₂ = some (v, o) →
    (s₁ = some (v, o)) ∨ FloorInv v o)
  id _ := ⟨fun _ _ h => Or.inl h⟩
  comp {_ _ _} f g := ⟨fun v o hz => by
    cases g.down v o hz with
    | inl hy => exact f.down v o hy
    | inr hFl => exact Or.inr hFl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev bundleObsSpec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (fl₀ : FloorLiveCert FloorInv b₀) :
    AbstractFloorSpec (BundleObsCat FloorInv) where
  FloorInv s := match s with | none => True | some (v, o) => FloorInv v o
  WitA := WitnessFiber.unitFiber (BundleObsCat FloorInv)
            (fun s => match s with | none => True | some (v, o) => FloorInv v o)
            (fun {_ y} f h => by
              cases y with
              | none => exact trivial
              | some p =>
                cases f.down p.1 p.2 rfl with
                | inl hx => rw [hx] at h; exact h
                | inr hFl => exact hFl)
  ExitTarget s := s = some (fl₀.exitValue, fl₀.exitObs)
  floor_step {_ a₂} h f := by
    cases a₂ with
    | none => exact trivial
    | some p =>
      cases f.down p.1 p.2 rfl with
      | inl hx => rw [hx] at h; exact h
      | inr hFl => exact hFl
  exitStep _ _ := by
    have hExitFloor : FloorInv fl₀.exitValue fl₀.exitObs := by
      obtain ⟨st', obs', hRun, hObs⟩ := fl₀.exit_callable
      rw [← hObs]
      exact fl₀.floor_preserved fl₀.exitPhi fl₀.exitDelta fl₀.exitState fl₀.exitValue st' obs' hRun
    exact ⟨some (fl₀.exitValue, fl₀.exitObs),
      ⟨fun v o hEq => by
        injection hEq with hPair
        injection hPair with hv ho
        subst hv; subst ho
        exact Or.inr hExitFloor⟩,
      ⟨⟨hExitFloor, rfl⟩⟩⟩

abbrev bundleToConcreteSkew {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (fl₀ : FloorLiveCert FloorInv b₀)
    (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) :
    ConcreteSkewBundle (BundleObsCat FloorInv) (BundleObsCat FloorInv) where
  impl         := SkewImpl.fromStraight (Bridge.idBridge (BundleObsCat FloorInv))
  measureCost  := bundleMeasure canonicalCostWeights b
  wcetCeiling  := (dynamicCostProfile b.term).wcetSteps
  obsSlackWcet := 0
  WitC         := (bundleObsSpec fl₀).WitA
  allowC       := noSlack (BundleObsCat FloorInv)

/-- **Canonical Embedding of `ParetoRatchetCert` Into `SkewParetoRatchet` (`embedSameObsParetoRatchet`):**
Every existing same-`obsProj` `ParetoRatchetCert` embeds into `SkewParetoRatchet` via
`SkewImpl.fromStraight`, preserving exact `requiredDrop` and `wcetSteps` non-regression. -/
@[expose] def embedSameObsParetoRatchet {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (flOld : FloorLiveCert FloorInv oldB)
    (cert : ParetoRatchetCert FloorInv oldB newB) :
    SkewParetoRatchet (bundleObsSpec flOld)
      (bundleToConcreteSkew flOld oldB)
      (bundleToConcreteSkew flOld newB) where
  requiredDrop := cert.requiredDrop
  drop_pos := cert.drop_pos
  cost_strict := cert.cost_strict
  wcet_noninc := cert.wcet_noninc
  obsSlack_noninc := Nat.le_refl 0
  allowA := noSlack (BundleObsCat FloorInv)
  allowA_preserves_exit _ hk hEx := hk.stateEq ▸ hEx
  observeNew _ {_z} f :=
    ⟨_z, f, (BundleObsCat FloorInv).id _z, ⟨rfl, rfl⟩, ((BundleObsCat FloorInv).comp_id f).symm⟩
  interpNew := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun _ _ h => h }
  realizeNew _ {_z} f :=
    ⟨_z, f, (BundleObsCat FloorInv).id _z, ⟨rfl, rfl⟩, ((BundleObsCat FloorInv).comp_id f).symm⟩
  seedObsNew a := ⟨a, ⟨rfl⟩⟩
  witBridgeNew := SkewWitnessBridge.ofTotal (fun _ w => w) (fun _ _ h => h)
                    (fun _ w => w) (fun _ _ h => h)

/-! ## 3. Live Cross-Representation Migration (`migrateAcrossSkew := Observe_old ≫ Realize_new`) & `SoonSlotCell` -/

/-- Runtime record produced by `migrateAcrossSkew`:
1. Flushes `cOld` via `B_old`'s bounded recovery slack `oldFlushSlack` to `oOld : ObservationPoint`;
2. Extracts the exact abstract state `abstractMid = B_old.impl.oAbstractState oOld` and abstract
   prefix run `abstractPrefixRun`;
3. Enters `B_new` at `oNew` and realizes `A.id abstractMid` to obtain a live `rNew : RealizationPoint`
   with concrete state `cNew : C_new.State` and migrated concrete witness `wcNew?`. -/
structure MigratedSkewState {A C_old C_new : CompCat}
    (spec : AbstractFloorSpec A)
    (B_old : ConcreteSkewBundle A C_old)
    (B_new : ConcreteSkewBundle A C_new)
    (rOld : B_old.impl.RealizationPoint) (cOld : C_old.State) : Type where
  oOld              : B_old.impl.ObservationPoint
  oldFlushSlack     : C_old.Hom cOld (B_old.impl.oConcreteState oOld)
  oldFlushOk        : B_old.allowC oldFlushSlack
  abstractPrefixRun : A.Hom (B_old.impl.rAbstractState rOld) (B_old.impl.oAbstractState oOld)
  rNew              : B_new.impl.RealizationPoint
  newEntryOvershoot : A.Hom (B_old.impl.oAbstractState oOld) (B_new.impl.rAbstractState rNew)
  wcNew?            : Option (B_new.WitC.Wit (B_new.impl.rConcreteState rNew))

/-- **Executable Live Cross-Representation Migration (`migrateAcrossSkew := Observe_old ≫ Realize_new`):**
Migrates any mid-flight concrete state `cOld : C_old.State` (even with un-flushed local buffers or
deferred proof accumulators!) into a live `RealizationPoint` `rNew` in `C_new`. -/
@[expose] def migrateAcrossSkew {A C_old C_new : CompCat}
    {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    (liveOld : SkewFloorLiveCert spec B_old)
    (cert : SkewParetoRatchet spec B_old B_new)
    (rOld : B_old.impl.RealizationPoint) {cOld : C_old.State}
    (fOld : C_old.Hom (B_old.impl.rConcreteState rOld) cOld)
    (wcOld : B_old.WitC.Wit cOld) :
    MigratedSkewState spec B_old B_new rOld cOld :=
  let pulled := liveOld.witBridge.pullWit liveOld.observe liveOld.interp rOld fOld wcOld
  let aMid := B_old.impl.oAbstractState pulled.target
  let oNew := (cert.seedObsNew aMid).1
  let hSeed : B_new.impl.oAbstractState oNew = aMid := (cert.seedObsNew aMid).2.down
  let tReal := cert.realizeNew oNew (A.id (B_new.impl.oAbstractState oNew))
  let overMid : A.Hom aMid (B_new.impl.rAbstractState tReal.target) :=
    Eq.rec (motive := fun x _ => A.Hom x (B_new.impl.rAbstractState tReal.target))
      (B_new.impl.bridge.abstractHom tReal.bridgeRun) hSeed
  let wcNew? : Option (B_new.WitC.Wit (B_new.impl.rConcreteState tReal.target)) :=
    pulled.extractedWit.map fun waMid =>
      cert.witBridgeNew.realizeWit tReal.target (spec.WitA.stepWit overMid waMid)
  { oOld              := pulled.target
    oldFlushSlack     := pulled.recovery
    oldFlushOk        := pulled.recoveryOk
    abstractPrefixRun := pulled.abstractRun
    rNew              := tReal.target
    newEntryOvershoot := overMid
    wcNew?            := wcNew? }

/-- **Live Migration + Post-Migration Unilateral Exit Soundness (`migrateAcrossSkew_sound`):**
Starting from any `FloorInv`-valid `rOld` and mid-flight `(cOld, wcOld)` in `C_old`,
`migrateAcrossSkew` produces a live `rNew` in `C_new` with a valid `C_new` witness and preserves
`FloorInv`. The holder then exits from the migrated state itself: `ex` has type
`LiveExitExecution B_new (B_new.impl.rConcreteState mig.rNew)`, so its run is an
`allowC`-admissible recovery from the concrete state of `mig.rNew` to an observation point
followed by the exit run from there, and it arrives at `FloorInv ∧ ExitTarget` with a valid
concrete witness. -/
theorem migrateAcrossSkew_sound {A C_old C_new : CompCat}
    {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    (liveOld : SkewFloorLiveCert spec B_old)
    (cert : SkewParetoRatchet spec B_old B_new)
    (rOld : B_old.impl.RealizationPoint) {cOld : C_old.State}
    (fOld : C_old.Hom (B_old.impl.rConcreteState rOld) cOld)
    (wcOld : B_old.WitC.Wit cOld)
    (hFloor₀ : spec.FloorInv (B_old.impl.rAbstractState rOld))
    (hWcOld : B_old.WitC.Valid cOld wcOld) :
    let mig := migrateAcrossSkew liveOld cert rOld fOld wcOld
    let liveNew := transportSkewFloorLive cert liveOld
    spec.FloorInv (B_old.impl.oAbstractState mig.oOld) ∧
    spec.FloorInv (B_new.impl.rAbstractState mig.rNew) ∧
    (∃ wcNew : B_new.WitC.Wit (B_new.impl.rConcreteState mig.rNew),
      mig.wcNew? = some wcNew ∧
      B_new.WitC.Valid (B_new.impl.rConcreteState mig.rNew) wcNew ∧
      ∃ ex : LiveExitExecution B_new (B_new.impl.rConcreteState mig.rNew),
        executeLiveExit liveNew (InFlightSkewState.atRealization B_new mig.rNew wcNew)
          (spec.floor_step (spec.floor_step hFloor₀ mig.abstractPrefixRun)
            mig.newEntryOvershoot) = some ex ∧
        spec.FloorInv (B_new.impl.rAbstractState ex.arriveReal) ∧
        spec.ExitTarget (B_new.impl.rAbstractState ex.arriveReal) ∧
        B_new.WitC.Valid (B_new.impl.rConcreteState ex.arriveReal) ex.concreteWit) := by
  intro mig liveNew
  have hFloorMid : spec.FloorInv (B_old.impl.oAbstractState mig.oOld) :=
    spec.floor_step hFloor₀ mig.abstractPrefixRun
  have hFloorNew : spec.FloorInv (B_new.impl.rAbstractState mig.rNew) :=
    spec.floor_step hFloorMid mig.newEntryOvershoot
  obtain ⟨waMid, hExtEq, hWaMid⟩ :=
    liveOld.witBridge.pullWit_sound liveOld.observe liveOld.interp rOld fOld wcOld hWcOld
  let waNew := spec.WitA.stepWit mig.newEntryOvershoot waMid
  have hWaNew : spec.WitA.Valid (B_new.impl.rAbstractState mig.rNew) waNew :=
    spec.WitA.stepWit_valid mig.newEntryOvershoot waMid hWaMid
  let wcNew := cert.witBridgeNew.realizeWit mig.rNew waNew
  have hWcNew : B_new.WitC.Valid (B_new.impl.rConcreteState mig.rNew) wcNew :=
    cert.witBridgeNew.realizeWit_valid mig.rNew waNew hWaNew
  have hMapEq : mig.wcNew? = some wcNew := by
    dsimp only [mig, migrateAcrossSkew]
    rw [hExtEq]
    rfl
  obtain ⟨ex, hEx, _, hFl, hTg, hVal, _⟩ := executeLiveExit_sound liveNew
    (InFlightSkewState.atRealization B_new mig.rNew wcNew) ⟨hFloorNew, hWcNew⟩
  exact ⟨hFloorMid, hFloorNew, wcNew, hMapEq, hWcNew, ex, hEx, hFl, hTg, hVal⟩

/-- One ratchet step on a state in flight: `migrateAcrossSkew` from where the holder is, landing
on the new realization point with the migrated concrete witness. -/
@[expose] def migrateInFlight {A C_old C_new : CompCat}
    {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    (liveOld : SkewFloorLiveCert spec B_old)
    (cert : SkewParetoRatchet spec B_old B_new)
    (s : InFlightSkewState B_old) : Option (InFlightSkewState B_new) :=
  let mig := migrateAcrossSkew liveOld cert s.origin s.run s.wit
  mig.wcNew?.map fun wcNew => InFlightSkewState.atRealization B_new mig.rNew wcNew

/-- A sound state in flight migrates to a sound state sitting at `migrateAcrossSkew`'s `rNew`. -/
theorem migrateInFlight_sound {A C_old C_new : CompCat}
    {spec : AbstractFloorSpec A}
    {B_old : ConcreteSkewBundle A C_old} {B_new : ConcreteSkewBundle A C_new}
    (liveOld : SkewFloorLiveCert spec B_old)
    (cert : SkewParetoRatchet spec B_old B_new)
    (s : InFlightSkewState B_old) (hSound : s.Sound spec) :
    ∃ s' : InFlightSkewState B_new,
      migrateInFlight liveOld cert s = some s' ∧
      s'.origin = (migrateAcrossSkew liveOld cert s.origin s.run s.wit).rNew ∧
      s'.cur = B_new.impl.rConcreteState s'.origin ∧
      s'.Sound spec := by
  obtain ⟨_, hFloorNew, wcNew, hEq, hValid, _⟩ :=
    migrateAcrossSkew_sound liveOld cert s.origin s.run s.wit hSound.1 hSound.2
  refine ⟨InFlightSkewState.atRealization B_new
    (migrateAcrossSkew liveOld cert s.origin s.run s.wit).rNew wcNew,
    ?_, rfl, rfl, hFloorNew, hValid⟩
  dsimp only [migrateInFlight]
  rw [hEq]
  rfl

/-- Atomic live upgrade of both an in-flight skew representation `(cOld ↦ rNew)` AND a parked
`SoonSlotCell` continuation (`oldStateTy / oldPayloadTy ↦ newStateTy / newPayloadTy`), enforcing
generational lease validity, DMA drain-fence preservation, SpaceBank liveness, and WCET budget! -/
@[expose] def installSkewLiveSlot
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
    (wcOld : B_old.WitC.Wit cOld) :
    Option (MigratedSkewState spec B_old B_new rOld cOld ×
            SoonSlotCell stdAlgSig Φ pIn pOut newStTy newPayTy) :=
  match slot.pending, slot.deferred with
  | some r, none =>
    if slotInFlightAt slot.lease r.gen = true ∧ slot.lease.needsDrainFence = r.hasDmaInFlight ∧
       r.slotIdx = idx ∧ r.gen = gen ∧
       isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
       SchedCtxWellFormed slot.schedule ∧ 0 < r.continuationBudget ∧
       r.continuationBudget ≤ slot.schedule.budgetB then
      (migrateResumption adapter r).map fun next =>
        (migrateAcrossSkew liveOld cert rOld fOld wcOld,
         next.liveSlot slot.schedule slot.lastRun)
    else none
  | _, _ => none

/-- **Lease inventory, generation and budget across `installSkewLiveSlot`:**
a successful installation runs `migrateAcrossSkew`, lowers the declared cost, and the new cell is
`next.liveSlot` on the old schedule and clock, where `next` is `migrateResumption adapter r`.
The lease, slot index, generation, owner bank and generation, continuation budget, DMA flag and
both views of `next` equal those of the parked resumption `r`, and the migrated continuation
fits the unchanged budget. -/
theorem installSkewLiveSlot_preserves_leases_and_budget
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
    mig = migrateAcrossSkew liveOld cert rOld fOld wcOld ∧
    B_new.measureCost < B_old.measureCost ∧
    slot.deferred = none ∧ outSlot.deferred = none ∧
    outSlot.schedule = slot.schedule ∧ outSlot.lastRun = slot.lastRun ∧
    outSlot.lease = slot.lease ∧
    ∃ r next, slot.pending = some r ∧
      migrateResumption adapter r = some next ∧
      outSlot = next.liveSlot slot.schedule slot.lastRun ∧
      slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ ∧
      r.slotIdx = idx ∧ r.gen = gen ∧
      isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
      next.slotIdx = r.slotIdx ∧ next.gen = r.gen ∧
      next.ownerBank = r.ownerBank ∧ next.ownerGeneration = r.ownerGeneration ∧
      next.continuationBudget = r.continuationBudget ∧
      next.hasDmaInFlight = r.hasDmaInFlight ∧
      next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
      resumptionGrade next.pHeld = resumptionGrade r.pHeld ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget ∧
      next.continuationBudget ≤ outSlot.schedule.budgetB := by
  unfold installSkewLiveSlot at ok
  split at ok
  · rename_i r pending noDef
    split at ok
    · rename_i ready
      obtain ⟨active, dma, atIdx, atGen, owner, _, _, budgetLe⟩ := ready
      have hLease : slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ := by
        rw [← atGen]
        generalize slot.lease = l at active dma ⊢
        cases l with
        | mk flag state =>
          cases state <;> simp only [slotInFlightAt, Bool.false_eq_true, beq_iff_eq] at active
          simp only [active, ← dma]
      obtain ⟨next, hMig, hPair⟩ := Option.map_eq_some_iff.mp ok
      injection hPair with hM hS
      subst hM; subst hS
      obtain ⟨hGr, hIdx, hGn, hBk, hBkG, hDma, hBud, hWcet⟩ :=
        migrateResumption_preserves_grade_and_gen adapter r next hMig
      have hHeldRel : next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased := by
        unfold migrateResumption at hMig
        split at hMig
        · injection hMig with hEq; subst hEq; exact ⟨rfl, rfl⟩
        · cases hMig
      have hDrop := cert.drop_pos
      have hCost := cert.cost_strict
      have hLeaseOut :
          (next.liveSlot slot.schedule slot.lastRun).lease = slot.lease := by
        rw [hLease]
        change (⟨next.hasDmaInFlight, .inFlight next.gen⟩ : GenLeaseSlot) = _
        rw [hDma, hGn, atGen]
      exact ⟨rfl, by omega, noDef, rfl, rfl, rfl, hLeaseOut, r, next, pending, hMig, rfl,
        hLease, atIdx, atGen, owner, hIdx, hGn, hBk, hBkG, hBud, hDma,
        hHeldRel.1, hHeldRel.2, hGr, hWcet, hBud.symm ▸ budgetLe⟩
    · cases ok
  · cases ok

/-! ## 4. Parallel / Bunched Component Skew (`Towers.Experiments.Parallel` × `BunchedUmem`) -/

/-- Indexed parallel product of computation categories (`Parallel.agda` `Components.product`). -/
abbrev prodCompCat {ι : Type} (X : ι → CompCat) : CompCat where
  State := ∀ i : ι, (X i).State
  Hom x y := ∀ i : ι, (X i).Hom (x i) (y i)
  id x i := (X i).id (x i)
  comp f g i := (X i).comp (f i) (g i)
  id_comp f := funext fun i => (X i).id_comp (f i)
  comp_id f := funext fun i => (X i).comp_id (f i)
  assoc f g h := funext fun i => (X i).assoc (f i) (g i) (h i)

/-- Pointwise slack test across parallel components (`Parallel.agda` `Components.pointwise`). -/
abbrev pointwiseTest {ι : Type} {X : ι → CompCat}
    (T : ∀ i : ι, Test (X i)) : Test (prodCompCat X) :=
  fun f => ∀ i : ι, T i (f i)

abbrev prodFunctor {ι : Type} {X Y : ι → CompCat}
    (F : ∀ i : ι, CompFunctor (X i) (Y i)) : CompFunctor (prodCompCat X) (prodCompCat Y) where
  mapState x i := (F i).mapState (x i)
  mapHom f i := (F i).mapHom (f i)
  map_id x := funext fun i => (F i).map_id (x i)
  map_comp f g := funext fun i => (F i).map_comp (f i) (g i)

abbrev prodBridge {ι : Type} {A C : ι → CompCat}
    (I : ∀ i : ι, Bridge (A i) (C i)) : Bridge (prodCompCat A) (prodCompCat C) where
  B := prodCompCat (fun i => (I i).B)
  abstractLeg := prodFunctor (fun i => (I i).abstractLeg)
  concreteLeg := prodFunctor (fun i => (I i).concreteLeg)

/-- Indexed parallel product of skew implementations. -/
abbrev prodSkewImpl {ι : Type} {A C : ι → CompCat}
    (I : ∀ i : ι, SkewImpl (A i) (C i)) : SkewImpl (prodCompCat A) (prodCompCat C) where
  bridge := prodBridge (fun i => (I i).bridge)
  RealizationPoint := ∀ i : ι, (I i).RealizationPoint
  ObservationPoint := ∀ i : ι, (I i).ObservationPoint
  realizeAt r i := (I i).realizeAt (r i)
  observeAt o i := (I i).observeAt (o i)

/-- Forward functor `(∏ U) ⊙ (∏ L) → ∏ (U_i ⊙ L_i)` pairing common futures componentwise
(solving Faré's `Towers/Experiments/Parallel.agda` lines 15–21 TODO!). -/
@[expose] def stackOfProdToProdOfStack {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i)) :
    CompFunctor
      ((prodSkewImpl U).stack (prodSkewImpl L) (pointwiseTest toObs) (pointwiseTest toReal)).bridge.B
      (prodSkewImpl (fun i => (U i).stack (L i) (toObs i) (toReal i))).bridge.B where
  mapState s i := {
    upper  := s.upper i
    lower  := s.lower i
    cospan := {
      vertex := s.cospan.vertex i
      left   := s.cospan.left i
      right  := s.cospan.right i
    }
  }
  mapHom f i := {
    upperHom := f.upperHom i
    lowerHom := f.lowerHom i
    cell     := {
      advance := f.cell.advance i
      leftSq  := congrFun f.cell.leftSq i
      rightSq := congrFun f.cell.rightSq i
    }
  }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor `∏ (U_i ⊙ L_i) → (∏ U) ⊙ (∏ L)` assembling componentwise common futures
even when `U_i` leads `L_i` in component `i` while `L_j` leads `U_j` in component `j`! -/
@[expose] def prodOfStackToStackOfProd {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i)) :
    CompFunctor
      (prodSkewImpl (fun i => (U i).stack (L i) (toObs i) (toReal i))).bridge.B
      ((prodSkewImpl U).stack (prodSkewImpl L) (pointwiseTest toObs) (pointwiseTest toReal)).bridge.B where
  mapState s := {
    upper  := fun i => (s i).upper
    lower  := fun i => (s i).lower
    cospan := {
      vertex := fun i => (s i).cospan.vertex
      left   := fun i => (s i).cospan.left
      right  := fun i => (s i).cospan.right
    }
  }
  mapHom f := {
    upperHom := fun i => (f i).upperHom
    lowerHom := fun i => (f i).lowerHom
    cell     := {
      advance := fun i => (f i).cell.advance
      leftSq  := funext fun i => (f i).cell.leftSq
      rightSq := funext fun i => (f i).cell.rightSq
    }
  }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Stack of the parallel products of `U` and `L` under pointwise slack tests. -/
abbrev stackOfProdSkew {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i)) : SkewImpl (prodCompCat A) (prodCompCat C) :=
  (prodSkewImpl U).stack (prodSkewImpl L) (pointwiseTest toObs) (pointwiseTest toReal)

/-- Parallel product of the componentwise stacks of `U i` over `L i`. -/
abbrev prodOfStackSkew {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i)) : SkewImpl (prodCompCat A) (prodCompCat C) :=
  prodSkewImpl (fun i => (U i).stack (L i) (toObs i) (toReal i))

/-- A realization point of the stacked product, read componentwise. -/
@[expose] def stackRealizationToProd {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i))
    (r : (stackOfProdSkew U L toObs toReal).RealizationPoint) :
    (prodOfStackSkew U L toObs toReal).RealizationPoint :=
  fun i => ⟨r.lowerPt i, r.upperPt i, r.slack i, r.ok i⟩

/-- A family of componentwise stacked realization points, assembled into one. -/
@[expose] def prodRealizationToStack {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i))
    (p : (prodOfStackSkew U L toObs toReal).RealizationPoint) :
    (stackOfProdSkew U L toObs toReal).RealizationPoint :=
  ⟨fun i => (p i).lowerPt, fun i => (p i).upperPt, fun i => (p i).slack, fun i => (p i).ok⟩

/-- An observation point of the stacked product, read componentwise. -/
@[expose] def stackObservationToProd {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i))
    (o : (stackOfProdSkew U L toObs toReal).ObservationPoint) :
    (prodOfStackSkew U L toObs toReal).ObservationPoint :=
  fun i => ⟨o.lowerPt i, o.upperPt i, o.slack i, o.ok i⟩

/-- A family of componentwise stacked observation points, assembled into one. -/
@[expose] def prodObservationToStack {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i))
    (p : (prodOfStackSkew U L toObs toReal).ObservationPoint) :
    (stackOfProdSkew U L toObs toReal).ObservationPoint :=
  ⟨fun i => (p i).lowerPt, fun i => (p i).upperPt, fun i => (p i).slack, fun i => (p i).ok⟩

/-- **Stacking Commutes With Independent Parallel Products (`parallelStackCommutes`,
solves Faré's `Parallel.agda` TODO):**
with `F := stackOfProdToProdOfStack` and `G := prodOfStackToStackOfProd`,
1. `F` and `G` are mutually inverse on bridge states and on bridge morphisms;
2. `F` commutes with the abstract and the concrete leg, on states and on morphisms;
3. `stackRealizationToProd` / `prodRealizationToStack` and `stackObservationToProd` /
   `prodObservationToStack` are mutually inverse bijections of crossing points, and `F` carries
   `realizeAt` and `observeAt` of the stacked product to those of the product of stacks. -/
theorem parallelStackCommutes {ι : Type} {A M C : ι → CompCat}
    (U : ∀ i : ι, SkewImpl (A i) (M i)) (L : ∀ i : ι, SkewImpl (M i) (C i))
    (toObs toReal : ∀ i : ι, Test (M i)) :
    let SP := stackOfProdSkew U L toObs toReal
    let PS := prodOfStackSkew U L toObs toReal
    let F := stackOfProdToProdOfStack U L toObs toReal
    let G := prodOfStackToStackOfProd U L toObs toReal
    (∀ s, G.mapState (F.mapState s) = s) ∧
    (∀ t, F.mapState (G.mapState t) = t) ∧
    (∀ {s s' : SP.bridge.B.State} (f : SP.bridge.B.Hom s s'), G.mapHom (F.mapHom f) = f) ∧
    (∀ {t t' : PS.bridge.B.State} (g : PS.bridge.B.Hom t t'), F.mapHom (G.mapHom g) = g) ∧
    (∀ s, PS.bridge.abstractState (F.mapState s) = SP.bridge.abstractState s) ∧
    (∀ s, PS.bridge.concreteState (F.mapState s) = SP.bridge.concreteState s) ∧
    (∀ {s s' : SP.bridge.B.State} (f : SP.bridge.B.Hom s s'),
      PS.bridge.abstractHom (F.mapHom f) = SP.bridge.abstractHom f) ∧
    (∀ {s s' : SP.bridge.B.State} (f : SP.bridge.B.Hom s s'),
      PS.bridge.concreteHom (F.mapHom f) = SP.bridge.concreteHom f) ∧
    (∀ r : SP.RealizationPoint,
      prodRealizationToStack U L toObs toReal (stackRealizationToProd U L toObs toReal r) = r) ∧
    (∀ p : PS.RealizationPoint,
      stackRealizationToProd U L toObs toReal (prodRealizationToStack U L toObs toReal p) = p) ∧
    (∀ o : SP.ObservationPoint,
      prodObservationToStack U L toObs toReal (stackObservationToProd U L toObs toReal o) = o) ∧
    (∀ p : PS.ObservationPoint,
      stackObservationToProd U L toObs toReal (prodObservationToStack U L toObs toReal p) = p) ∧
    (∀ r : SP.RealizationPoint,
      F.mapState (SP.realizeAt r) = PS.realizeAt (stackRealizationToProd U L toObs toReal r)) ∧
    (∀ o : SP.ObservationPoint,
      F.mapState (SP.observeAt o) = PS.observeAt (stackObservationToProd U L toObs toReal o)) := by
  intro SP PS F G
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- Result of a selective single-holder `Barrier` flush across `ι`-indexed parallel pockets:
pocket `h` recovers by `S`-admissible slack to the observation point `pocketObs`, and every
other pocket takes exactly the identity step (`frameIdle`), so its state is unchanged
(`SelectivePocketFlush.offHolder_eq`) and any view that does not read pocket `h` is preserved
(`SelectivePocketFlush.frame_preserved`). -/
structure SelectivePocketFlush {ι : Type} {A C : ι → CompCat}
    (I : ∀ i : ι, SkewImpl (A i) (C i)) (S : ∀ i : ι, Test (C i))
    (h : ι) (y : (prodCompCat C).State) : Type where
  postState     : (prodCompCat C).State
  recoverySlack : (prodCompCat C).Hom y postState
  pocketObs     : (I h).ObservationPoint
  pocketEq      : postState h = (I h).oConcreteState pocketObs
  slackOk       : pointwiseTest S recoverySlack
  frameIdle     : ∀ j : ι, j ≠ h → NoSlack (C j) (recoverySlack j)

/-- Every pocket other than `h` is where it was. -/
theorem SelectivePocketFlush.offHolder_eq {ι : Type} {A C : ι → CompCat}
    {I : ∀ i : ι, SkewImpl (A i) (C i)} {S : ∀ i : ι, Test (C i)}
    {h : ι} {y : (prodCompCat C).State} (fl : SelectivePocketFlush I S h y)
    (j : ι) (hNe : j ≠ h) : fl.postState j = y j :=
  (fl.frameIdle j hNe).stateEq.symm

/-- **Frame rule for a selective pocket flush (`SelectivePocketFlush.frame_preserved`):**
let `pocketView` read holder `h`'s view off its own pocket state, and let `frameView` and
`totalView` read the frame and the whole off the product state, where `frameView` does not
depend on pocket `h` (`hFrameLocal`) and the whole splits into pocket and frame at every state
(`hSplit`). Then the frame view of the flushed state is the frame view of the input state, and
the flushed whole splits into the view of the observed pocket and that same input frame. -/
theorem SelectivePocketFlush.frame_preserved {ι : Type} {A C : ι → CompCat}
    {I : ∀ i : ι, SkewImpl (A i) (C i)} {S : ∀ i : ι, Test (C i)}
    {h : ι} {y : (prodCompCat C).State} (fl : SelectivePocketFlush I S h y)
    (pocketView : (C h).State → UmemView)
    (frameView totalView : (prodCompCat C).State → UmemView)
    (hFrameLocal : ∀ s s' : (prodCompCat C).State,
      (∀ j : ι, j ≠ h → s j = s' j) → frameView s = frameView s')
    (hSplit : ∀ s : (prodCompCat C).State,
      SplitView (totalView s) (pocketView (s h)) (frameView s)) :
    frameView fl.postState = frameView y ∧
    SplitView (totalView fl.postState)
      (pocketView ((I h).oConcreteState fl.pocketObs)) (frameView y) := by
  have hFrame : frameView fl.postState = frameView y :=
    hFrameLocal fl.postState y (fun j hNe => fl.offHolder_eq j hNe)
  have hPost := hSplit fl.postState
  rw [fl.pocketEq, hFrame] at hPost
  exact ⟨hFrame, hPost⟩

/-- The selected pocket takes the recovery step. Every other component takes
its identity. `SelectivePocketFlush.frame_preserved` gives the spatial consequence. -/
@[expose] def selectivePocketTriple {ι : Type}
    {A C : ι → CompCat} (I : ∀ i : ι, SkewImpl (A i) (C i))
    (S : ∀ i : ι, Test (C i))
    (idOk : ∀ (i : ι) (z : (C i).State), S i ((C i).id z))
    (h : ι) (oH : (I h).ObservationPoint) (y : (prodCompCat C).State)
    (kH : (C h).Hom (y h) ((I h).oConcreteState oH)) (hkH : S h kH)
    (i : ι) (d : Decidable (h = i)) :
    Σ (zi : (C i).State) (gi : (C i).Hom (y i) zi), S i gi :=
  match d with
  | isTrue hEq =>
    Eq.rec (motive := fun j _ => Σ (zj : (C j).State) (gj : (C j).Hom (y j) zj), S j gj)
      ⟨(I h).oConcreteState oH, kH, hkH⟩ hEq
  | isFalse _ =>
    ⟨y i, (C i).id (y i), idOk i (y i)⟩

@[expose] def selectivePocketBarrier {ι : Type} [DecidableEq ι]
    {A C : ι → CompCat} (I : ∀ i : ι, SkewImpl (A i) (C i))
    (S : ∀ i : ι, Test (C i))
    (idOk : ∀ (i : ι) (z : (C i).State), S i ((C i).id z))
    (h : ι) (obsH : (I h).Observability (S h))
    (rH : (I h).RealizationPoint)
    (y : (prodCompCat C).State)
    (fH : (C h).Hom ((I h).rConcreteState rH) (y h)) :
    SelectivePocketFlush I S h y :=
  let tH := obsH rH fH
  let step := fun i => selectivePocketTriple I S idOk h tH.target y tH.slack tH.slackOk i (decEq h i)
  { postState     := fun i => (step i).1
    recoverySlack := fun i => (step i).2.1
    pocketObs     := tH.target
    pocketEq      := by
      dsimp only [step, selectivePocketTriple]
      cases decEq h h with
      | isFalse fn => exact False.elim (fn rfl)
      | isTrue p =>
        have hp : p = rfl := Subsingleton.elim p rfl
        rw [hp]
    slackOk       := fun i => (step i).2.2
    frameIdle     := fun j hNe => by
      dsimp only [step, selectivePocketTriple]
      cases decEq h j with
      | isTrue p => exact False.elim (hNe p.symm)
      | isFalse _ => exact ⟨rfl, rfl⟩ }

/-- **The selective barrier leaves the frame idle (`selectivePocketBarrier_leaves_frame_idle`):**
the barrier brings pocket `h` to its observation point, every other pocket keeps its state and
takes the identity step, and for views read off the states as in
`SelectivePocketFlush.frame_preserved` the frame view is unchanged and the flushed whole splits
into the observed pocket's view and the input frame. -/
theorem selectivePocketBarrier_leaves_frame_idle {ι : Type} [DecidableEq ι]
    {A C : ι → CompCat} (I : ∀ i : ι, SkewImpl (A i) (C i))
    (S : ∀ i : ι, Test (C i))
    (idOk : ∀ (i : ι) (z : (C i).State), S i ((C i).id z))
    (h : ι) (obsH : (I h).Observability (S h))
    (rH : (I h).RealizationPoint) (y : (prodCompCat C).State)
    (fH : (C h).Hom ((I h).rConcreteState rH) (y h))
    (pocketView : (C h).State → UmemView)
    (frameView totalView : (prodCompCat C).State → UmemView)
    (hFrameLocal : ∀ s s' : (prodCompCat C).State,
      (∀ j : ι, j ≠ h → s j = s' j) → frameView s = frameView s')
    (hSplit : ∀ s : (prodCompCat C).State,
      SplitView (totalView s) (pocketView (s h)) (frameView s)) :
    let fl := selectivePocketBarrier I S idOk h obsH rH y fH
    fl.postState h = (I h).oConcreteState fl.pocketObs ∧
    (∀ j : ι, j ≠ h → fl.postState j = y j) ∧
    frameView fl.postState = frameView y ∧
    SplitView (totalView fl.postState)
      (pocketView ((I h).oConcreteState fl.pocketObs)) (frameView y) := by
  intro fl
  have hFrame := fl.frame_preserved pocketView frameView totalView hFrameLocal hSplit
  exact ⟨fl.pocketEq, fun j hNe => fl.offHolder_eq j hNe, hFrame.1, hFrame.2⟩

/-! ## 5. Heterogeneous Multi-Step `SkewRatchetChain` Preserving Unilateral Pocket Exit -/

/-- Arbitrarily long upgrade chain across **heterogeneous concrete categories**
`C₀ ↝ C₁ ↝ C₂ ↝ ⋯ ↝ Cₖ` sharing abstract contract `spec : AbstractFloorSpec A`! -/
inductive SkewRatchetChain {A : CompCat} (spec : AbstractFloorSpec A) :
    {C₀ : CompCat} → ConcreteSkewBundle A C₀ →
    {Cₖ : CompCat} → ConcreteSkewBundle A Cₖ → Type 1 where
  | refl {C₀ : CompCat} (B : ConcreteSkewBundle A C₀) : SkewRatchetChain spec B B
  | step {C₀ C₁ C₂ : CompCat}
      {B₀ : ConcreteSkewBundle A C₀}
      {B₁ : ConcreteSkewBundle A C₁}
      {B₂ : ConcreteSkewBundle A C₂}
      (prev : SkewRatchetChain spec B₀ B₁)
      (cert : SkewParetoRatchet spec B₁ B₂) :
      SkewRatchetChain spec B₀ B₂

@[expose] def totalSkewChainDrop {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ} :
    SkewRatchetChain spec B₀ Bₖ → Nat
  | .refl _ => 0
  | .step prev cert => totalSkewChainDrop prev + cert.requiredDrop

@[expose] def transportChainSkewFloorLive {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ)
    (live₀ : SkewFloorLiveCert spec B₀) :
    SkewFloorLiveCert spec Bₖ :=
  match chain with
  | .refl _ => live₀
  | .step prev cert => transportSkewFloorLive cert (transportChainSkewFloorLive prev live₀)

theorem skewRatchetChain_cost_bounds
    {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ) :
    Bₖ.measureCost + totalSkewChainDrop chain ≤ B₀.measureCost ∧
    Bₖ.wcetCeiling ≤ B₀.wcetCeiling ∧
    Bₖ.obsSlackWcet ≤ B₀.obsSlackWcet := by
  induction chain with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | step _ cert ih =>
    obtain ⟨hC, hW, hO⟩ := ih
    have hStep := cert.cost_strict
    refine ⟨by dsimp only [totalSkewChainDrop]; omega,
      Nat.le_trans cert.wcet_noninc hW,
      Nat.le_trans cert.obsSlack_noninc hO⟩

/-- Thread a state in flight through every link of the chain: each `step` migrates the state the
previous links produced with `migrateInFlight`, under the certificate transported that far. -/
@[expose] def migrateAlongChain {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ)
    (live₀ : SkewFloorLiveCert spec B₀)
    (s₀ : InFlightSkewState B₀) : Option (InFlightSkewState Bₖ) :=
  match chain with
  | .refl _ => some s₀
  | .step prev cert =>
    (migrateAlongChain prev live₀ s₀).bind
      (migrateInFlight (transportChainSkewFloorLive prev live₀) cert)

/-- A sound state in flight comes out of every chain as a sound state in flight. -/
theorem migrateAlongChain_sound {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ) :
    ∀ (live₀ : SkewFloorLiveCert spec B₀) (s₀ : InFlightSkewState B₀), s₀.Sound spec →
      ∃ sₖ : InFlightSkewState Bₖ,
        migrateAlongChain chain live₀ s₀ = some sₖ ∧ sₖ.Sound spec := by
  induction chain with
  | refl =>
    intro live₀ s₀ hSound
    exact ⟨s₀, by dsimp only [migrateAlongChain], hSound⟩
  | step prev cert ih =>
    intro live₀ s₀ hSound
    obtain ⟨s₁, hMig₁, hSound₁⟩ := ih live₀ s₀ hSound
    obtain ⟨s₂, hMig₂, _, _, hSound₂⟩ :=
      migrateInFlight_sound (transportChainSkewFloorLive prev live₀) cert s₁ hSound₁
    refine ⟨s₂, ?_, hSound₂⟩
    dsimp only [migrateAlongChain]
    rw [hMig₁]
    exact hMig₂

/-- **Multi-Representation Ratchet Chain Soundness & Unilateral Pocket-Exit Survival
(`skewRatchetChain_preserves_floor_and_exit`):**
Across any heterogeneous sequence of layout/commitment-changing upgrades `B₀ ↝* Bₖ`:
1. The declared `measureCost` drops by at least `totalSkewChainDrop chain`;
2. The declared `wcetCeiling` and `obsSlackWcet` never regress (`Bₖ ≤ B₀`);
3. Every sound state in flight `s₀` of `B₀` is carried by `migrateAlongChain` through every link
   to a sound state in flight `sₖ` of `Bₖ`;
4. From that `sₖ` the holder exits: `ex : LiveExitExecution Bₖ sₖ.cur` is a recovery from
   `sₖ.cur` followed by the exit run, arriving at `FloorInv ∧ ExitTarget` with a valid concrete
   witness. -/
theorem skewRatchetChain_preserves_floor_and_exit
    {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ)
    (live₀ : SkewFloorLiveCert spec B₀)
    (s₀ : InFlightSkewState B₀) (hSound₀ : s₀.Sound spec) :
    Bₖ.measureCost + totalSkewChainDrop chain ≤ B₀.measureCost ∧
    Bₖ.wcetCeiling ≤ B₀.wcetCeiling ∧
    Bₖ.obsSlackWcet ≤ B₀.obsSlackWcet ∧
    ∃ (sₖ : InFlightSkewState Bₖ) (hSoundₖ : sₖ.Sound spec)
      (ex : LiveExitExecution Bₖ sₖ.cur),
      migrateAlongChain chain live₀ s₀ = some sₖ ∧
      executeLiveExit (transportChainSkewFloorLive chain live₀) sₖ hSoundₖ.1 = some ex ∧
      spec.FloorInv (Bₖ.impl.rAbstractState ex.arriveReal) ∧
      spec.ExitTarget (Bₖ.impl.rAbstractState ex.arriveReal) ∧
      Bₖ.WitC.Valid (Bₖ.impl.rConcreteState ex.arriveReal) ex.concreteWit := by
  have hCostBounds := skewRatchetChain_cost_bounds chain
  obtain ⟨sₖ, hMig, hSoundₖ⟩ := migrateAlongChain_sound chain live₀ s₀ hSound₀
  obtain ⟨ex, hEx, _, hFl, hTg, hVal, _⟩ :=
    executeLiveExit_sound (transportChainSkewFloorLive chain live₀) sₖ hSoundₖ
  exact ⟨hCostBounds.1, hCostBounds.2.1, hCostBounds.2.2,
    sₖ, hSoundₖ, ex, hMig, hEx, hFl, hTg, hVal⟩

/-- The seed-based exit also survives the chain: from any abstract state on the floor, the exit
departing from the final certificate's seed representative is sound. -/
theorem skewRatchetChain_seeded_exit_sound
    {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ)
    (live₀ : SkewFloorLiveCert spec B₀)
    (a : A.State) (hFloor : spec.FloorInv a)
    (wa : spec.WitA.Wit a) (hWa : spec.WitA.Valid a wa) :
    let ex := executeRansomFreeExit (transportChainSkewFloorLive chain live₀) a hFloor wa
    Bₖ.impl.oAbstractState ex.departObs = a ∧
    spec.FloorInv (Bₖ.impl.rAbstractState ex.arriveReal) ∧
    spec.ExitTarget (Bₖ.impl.rAbstractState ex.arriveReal) ∧
    Bₖ.WitC.Valid (Bₖ.impl.rConcreteState ex.arriveReal) ex.concreteWit :=
  executeRansomFreeExit_sound (transportChainSkewFloorLive chain live₀) a hFloor wa hWa

/-- **Declared recovery ceiling as a proved bound across a chain:**
when `Bₖ.obsSlackWcet` bounds admissible recovery in the cost model `cost`
(`ObsSlackBoundedBy`), the recovery leg of every live exit on `Bₖ` costs at most the ceiling
`B₀` declared before the chain. -/
theorem skewRatchetChain_exit_recovery_within_initial_ceiling
    {A C₀ Cₖ : CompCat} {spec : AbstractFloorSpec A}
    {B₀ : ConcreteSkewBundle A C₀} {Bₖ : ConcreteSkewBundle A Cₖ}
    (chain : SkewRatchetChain spec B₀ Bₖ)
    (cost : ∀ {x y : Cₖ.State}, Cₖ.Hom x y → Nat)
    (hBound : Bₖ.ObsSlackBoundedBy cost)
    {c : Cₖ.State} (ex : LiveExitExecution Bₖ c) :
    cost ex.recovery ≤ B₀.obsSlackWcet :=
  Nat.le_trans (hBound ex.recovery ex.recoveryOk) (skewRatchetChain_cost_bounds chain).2.2

/-! ## 6. Concrete Non-Vacuous Cross-Layout Live Migration & Pocket-Exit Witness
(Boxed Multi-Cell + Un-Flushed Write Buffer `C_old` ↝ Packed Single-Word SoA `C_new`) -/

/-- Abstract 2-holder pocket ledger conserving `100` total units across `(pocket0, pocket1, withdrawn0, withdrawn1)`. -/
structure TwoPocketAbstract where
  pocket0    : Nat
  pocket1    : Nat
  withdrawn0 : Nat
  withdrawn1 : Nat
  deriving DecidableEq, Repr

@[expose] def twoPocketSum (s : TwoPocketAbstract) : Nat :=
  s.pocket0 + s.pocket1 + s.withdrawn0 + s.withdrawn1

/-- Abstract 2-holder pocket vault category: transitions conserve total balance and protect
holder 0's unilateral entitlement `pocket0 + withdrawn0` from being raided. -/
abbrev PocketVaultCat : CompCat where
  State := TwoPocketAbstract
  Hom s t := PLift (twoPocketSum t = twoPocketSum s ∧
    s.pocket0 + s.withdrawn0 ≤ t.pocket0 + t.withdrawn0 ∧
    s.withdrawn0 ≤ t.withdrawn0 ∧
    s.withdrawn1 ≤ t.withdrawn1)
  id _ := ⟨⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
  comp f g := ⟨⟨g.down.1.trans f.down.1,
    Nat.le_trans f.down.2.1 g.down.2.1,
    Nat.le_trans f.down.2.2.1 g.down.2.2.1,
    Nat.le_trans f.down.2.2.2 g.down.2.2.2⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev pocketVaultWitFiber : WitnessFiber PocketVaultCat where
  Wit _ := Nat
  Valid s minClaim0 := minClaim0 ≤ s.pocket0 + s.withdrawn0 ∧ twoPocketSum s = 100
  stepWit _ minClaim0 := minClaim0
  stepWit_valid f _ h := ⟨Nat.le_trans h.1 f.down.2.1, f.down.1.trans h.2⟩

/-- Abstract contract spec: `FloorInv` enforces total conservation `= 100`; `ExitTarget` enforces
that holder 0's locked pocket has been completely drained into `withdrawn0` (`pocket0 = 0`)! -/
abbrev pocketVaultSpec : AbstractFloorSpec PocketVaultCat where
  FloorInv s := twoPocketSum s = 100
  WitA := pocketVaultWitFiber
  ExitTarget s := s.pocket0 = 0
  floor_step h f := f.down.1.trans h
  exitStep s hFloor :=
    let sExit : TwoPocketAbstract :=
      { pocket0    := 0
        pocket1    := s.pocket1
        withdrawn0 := s.withdrawn0 + s.pocket0
        withdrawn1 := s.withdrawn1 }
    ⟨sExit,
     ⟨⟨by dsimp only [twoPocketSum, sExit]; omega,
       by dsimp only [sExit]; omega,
       by dsimp only [sExit]; omega,
       Nat.le_refl _⟩⟩,
     ⟨⟨by dsimp only [twoPocketSum, sExit] at hFloor ⊢; omega, rfl⟩⟩⟩

/-- **Old Concrete Layout `BoxedPocketState` (`C_old`):**
Stores four separate 64-bit words at addresses `0x100, 0x108, 0x110, 0x118` PLUS an un-flushed
write-back delta `pendingDelta0` (`pendingDelta0 > 0` means `C_old` is in-flight with skew slack!). -/
structure BoxedPocketState where
  cell0x100_p0  : Nat
  cell0x108_p1  : Nat
  cell0x110_w0  : Nat
  cell0x118_w1  : Nat
  pendingDelta0 : Nat
  flushSteps    : Nat
  deriving DecidableEq, Repr

@[expose] def boxedToAbstract (b : BoxedPocketState) : TwoPocketAbstract :=
  { pocket0    := b.cell0x100_p0 + b.pendingDelta0
    pocket1    := b.cell0x108_p1
    withdrawn0 := b.cell0x110_w0
    withdrawn1 := b.cell0x118_w1 }

/-- Observable `ObsState` memory projection of `BoxedPocketState` (addresses `0x100..0x118`). -/
@[expose] def boxedObsState (b : BoxedPocketState) : ObsState where
  pc := 0
  regs := fun _ => 0
  mem := fun spc adr =>
    if spc == 0 then
      if adr == 0x100#64 then BitVec.ofNat 64 b.cell0x100_p0
      else if adr == 0x108#64 then BitVec.ofNat 64 b.cell0x108_p1
      else if adr == 0x110#64 then BitVec.ofNat 64 b.cell0x110_w0
      else if adr == 0x118#64 then BitVec.ofNat 64 b.cell0x118_w1
      else 0#64
    else 0#64
  transcript := [0xB0, UInt64.ofNat b.cell0x100_p0, UInt64.ofNat b.cell0x108_p1]

abbrev BoxedPocketCat : CompCat where
  State := BoxedPocketState
  Hom b₁ b₂ :=
    { flushCost : Nat //
      b₂.flushSteps = b₁.flushSteps + flushCost ∧
      twoPocketSum (boxedToAbstract b₂) = twoPocketSum (boxedToAbstract b₁) ∧
      (boxedToAbstract b₁).pocket0 + (boxedToAbstract b₁).withdrawn0 ≤
        (boxedToAbstract b₂).pocket0 + (boxedToAbstract b₂).withdrawn0 ∧
      (boxedToAbstract b₁).withdrawn0 ≤ (boxedToAbstract b₂).withdrawn0 ∧
      (boxedToAbstract b₁).withdrawn1 ≤ (boxedToAbstract b₂).withdrawn1 }
  id _ := ⟨0, Nat.add_zero _ |>.symm, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  comp f g :=
    ⟨f.1 + g.1,
     g.2.1.trans ((congrArg (· + g.1) f.2.1).trans (Nat.add_assoc _ f.1 g.1)),
     g.2.2.1.trans f.2.2.1,
     Nat.le_trans f.2.2.2.1 g.2.2.2.1,
     Nat.le_trans f.2.2.2.2.1 g.2.2.2.2.1,
     Nat.le_trans f.2.2.2.2.2 g.2.2.2.2.2⟩
  id_comp f := Subtype.ext (Nat.zero_add f.1)
  comp_id f := Subtype.ext (Nat.add_zero f.1)
  assoc f g h := Subtype.ext (Nat.add_assoc f.1 g.1 h.1)

@[expose] def boxedFlushCost {x y : BoxedPocketCat.State} (f : BoxedPocketCat.Hom x y) : Nat :=
  f.1

abbrev boxedBridge : Bridge PocketVaultCat BoxedPocketCat where
  B := BoxedPocketCat
  abstractLeg := {
    mapState := boxedToAbstract
    mapHom := fun f => ⟨f.2.2⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  concreteLeg := CompFunctor.id BoxedPocketCat

/-- `BoxedPocketSkew`: `ObservationPoint` requires `pendingDelta0 = 0` (flushed heap cells!),
whereas in-flight states have `pendingDelta0 > 0` and need a 1-step write-back flush! -/
abbrev boxedPocketSkew : SkewImpl PocketVaultCat BoxedPocketCat where
  bridge := boxedBridge
  RealizationPoint := TwoPocketAbstract × Nat
  ObservationPoint := TwoPocketAbstract × Nat
  realizeAt p := ⟨p.1.pocket0, p.1.pocket1, p.1.withdrawn0, p.1.withdrawn1, 0, p.2⟩
  observeAt p := ⟨p.1.pocket0, p.1.pocket1, p.1.withdrawn0, p.1.withdrawn1, 0, p.2⟩

abbrev boxedWitFiber : WitnessFiber BoxedPocketCat where
  Wit _ := Nat
  Valid b minClaim0 := pocketVaultWitFiber.Valid (boxedToAbstract b) minClaim0
  stepWit _ minClaim0 := minClaim0
  stepWit_valid f _ h := ⟨Nat.le_trans h.1 f.2.2.2.1, f.2.2.1.trans h.2⟩

abbrev boxedOldBundle : ConcreteSkewBundle PocketVaultCat BoxedPocketCat where
  impl         := boxedPocketSkew
  measureCost  := 24
  wcetCeiling  := 8
  obsSlackWcet := 1
  WitC         := boxedWitFiber
  allowC       := within boxedFlushCost 1

@[expose] def boxedOldLive : SkewFloorLiveCert pocketVaultSpec boxedOldBundle where
  allowA := noSlack PocketVaultCat
  allowA_preserves_exit _ hk hEx := hk.stateEq ▸ hEx
  observe _ {z} f :=
    let flushed : TwoPocketAbstract := boxedToAbstract z
    let kFlush : BoxedPocketCat.Hom z
        ⟨flushed.pocket0, flushed.pocket1, flushed.withdrawn0, flushed.withdrawn1,
         0, z.flushSteps + 1⟩ :=
      ⟨1, rfl,
       by dsimp only [boxedToAbstract, flushed, twoPocketSum]; omega,
       by dsimp only [boxedToAbstract, flushed]; omega,
       Nat.le_refl _, Nat.le_refl _⟩
    { target     := (flushed, z.flushSteps + 1)
      bridgeRun  := BoxedPocketCat.comp f kFlush
      slack      := kFlush
      slackOk    := ⟨Nat.le_refl 1⟩
      accountsEq := rfl }
  interp := {
    lift := fun _ _ f => ⟨f, rfl⟩
    agree := fun _ _ h => by
      dsimp only [boxedPocketSkew, Bridge.concreteHom, boxedBridge, CompFunctor.id] at h
      rw [h]
  }
  realize o {z} f :=
    have hzEq : boxedToAbstract ⟨z.pocket0, z.pocket1, z.withdrawn0, z.withdrawn1, 0, o.2⟩ = z := by
      cases z
      simp only [boxedToAbstract, Nat.add_zero]
    let g : BoxedPocketCat.Hom (boxedPocketSkew.oConcreteState o)
        ⟨z.pocket0, z.pocket1, z.withdrawn0, z.withdrawn1, 0, o.2⟩ :=
      ⟨0, (Nat.add_zero o.2).symm,
       by rw [hzEq]; exact f.down.1,
       by rw [hzEq]; exact f.down.2.1,
       by rw [hzEq]; exact f.down.2.2.1,
       by rw [hzEq]; exact f.down.2.2.2⟩
    { target     := (z, o.2)
      bridgeRun  := g
      slack      := PocketVaultCat.id z
      slackOk    := ⟨rfl, rfl⟩
      accountsEq := rfl }
  seedObs a :=
    ⟨(a, 0), ⟨by
      cases a
      dsimp only [SkewImpl.oAbstractState, boxedPocketSkew, Bridge.abstractState,
        boxedBridge, boxedToAbstract]
      rw [Nat.add_zero]⟩⟩
  witBridge := SkewWitnessBridge.ofTotal
    (fun _ w => w)
    (fun _ _ h => h)
    (fun _ w => w)
    (fun _ _ h => h)

/-- **New Concrete Layout `PackedSoaFullState` (`C_new`):**
Eliminates the boxed 4-cell layout (`0x100..0x118`) and eliminates intermediate transcript
commitments, packing BOTH `(pocket0, pocket1)` into a **single 64-bit SoA machine word** at
`0x200` (`(p1 <<< 32) + p0`) and `(withdrawn0, withdrawn1)` into a single 64-bit word at `0x208`! -/
@[expose] def packPair32 (lo hi : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (4294967296 * (hi % 4294967296) + (lo % 4294967296))

@[expose] def unpackLo32 (w : BitVec 64) : Nat :=
  w.toNat % 4294967296

@[expose] def unpackHi32 (w : BitVec 64) : Nat :=
  w.toNat / 4294967296

private theorem unpack_packPair32_small (lo hi : Nat) (hlo : lo ≤ 100) (hhi : hi ≤ 100) :
    unpackLo32 (packPair32 lo hi) = lo ∧ unpackHi32 (packPair32 lo hi) = hi := by
  have hModLo : lo % 4294967296 = lo := Nat.mod_eq_of_lt (by omega)
  have hModHi : hi % 4294967296 = hi := Nat.mod_eq_of_lt (by omega)
  unfold packPair32 unpackLo32 unpackHi32
  rw [hModLo, hModHi, BitVec.toNat_ofNat]
  have hSmall64 : (4294967296 * hi + lo) % 2 ^ 64 = 4294967296 * hi + lo :=
    Nat.mod_eq_of_lt (by omega)
  rw [hSmall64, Nat.mul_comm 4294967296 hi, Nat.add_comm]
  have hPos : 0 < 4294967296 := by decide
  have hLoLt : lo < 4294967296 := by omega
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLoLt],
         by rw [Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hLoLt, Nat.zero_add]⟩

structure PackedSoaFullState where
  packedPockets0x200   : BitVec 64
  packedWithdrawn0x208 : BitVec 64
  hugeFallback         : Option TwoPocketAbstract := none
  deriving DecidableEq, Repr

@[expose] def encodeSoaFull (a : TwoPocketAbstract) : PackedSoaFullState :=
  if a.pocket0 ≤ 100 ∧ a.pocket1 ≤ 100 ∧ a.withdrawn0 ≤ 100 ∧ a.withdrawn1 ≤ 100 then
    ⟨packPair32 a.pocket0 a.pocket1, packPair32 a.withdrawn0 a.withdrawn1, none⟩
  else
    ⟨0#64, 0#64, some a⟩

@[expose] def decodeSoaFull (s : PackedSoaFullState) : TwoPocketAbstract :=
  match s.hugeFallback with
  | some a => a
  | none =>
    { pocket0    := unpackLo32 s.packedPockets0x200
      pocket1    := unpackHi32 s.packedPockets0x200
      withdrawn0 := unpackLo32 s.packedWithdrawn0x208
      withdrawn1 := unpackHi32 s.packedWithdrawn0x208 }

theorem decodeSoaFull_encodeSoaFull (a : TwoPocketAbstract) :
    decodeSoaFull (encodeSoaFull a) = a := by
  unfold encodeSoaFull
  by_cases h : a.pocket0 ≤ 100 ∧ a.pocket1 ≤ 100 ∧ a.withdrawn0 ≤ 100 ∧ a.withdrawn1 ≤ 100
  · simp only [h, and_self, ↓reduceIte, decodeSoaFull]
    obtain ⟨hP0, hP1⟩ := unpack_packPair32_small a.pocket0 a.pocket1 h.1 h.2.1
    obtain ⟨hW0, hW1⟩ := unpack_packPair32_small a.withdrawn0 a.withdrawn1 h.2.2.1 h.2.2.2
    cases a
    dsimp only at hP0 hP1 hW0 hW1 ⊢
    rw [hP0, hP1, hW0, hW1]
  · simp only [h, ↓reduceIte, decodeSoaFull]

@[expose] def PackedSoaFullObsState (s : PackedSoaFullState) : ObsState where
  pc := 0
  regs := fun _ => 0
  mem := fun spc adr =>
    if spc == 0 then
      if adr == 0x200#64 then s.packedPockets0x200
      else if adr == 0x208#64 then s.packedWithdrawn0x208
      else 0#64
    else 0#64
  transcript := []

abbrev PackedSoaFullCat : CompCat where
  State := PackedSoaFullState
  Hom s₁ s₂ := PocketVaultCat.Hom (decodeSoaFull s₁) (decodeSoaFull s₂)
  id s := PocketVaultCat.id (decodeSoaFull s)
  comp f g := PocketVaultCat.comp f g
  id_comp f := PocketVaultCat.id_comp f
  comp_id f := PocketVaultCat.comp_id f
  assoc f g h := PocketVaultCat.assoc f g h

abbrev packedSoaFullBridge : Bridge PocketVaultCat PackedSoaFullCat where
  B := PackedSoaFullCat
  abstractLeg := {
    mapState := decodeSoaFull
    mapHom := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  concreteLeg := CompFunctor.id PackedSoaFullCat

abbrev packedSoaFullSkew : SkewImpl PocketVaultCat PackedSoaFullCat :=
  SkewImpl.fromStraight packedSoaFullBridge

abbrev packedSoaFullWitFiber : WitnessFiber PackedSoaFullCat where
  Wit _ := BitVec 32
  Valid s claim32 := pocketVaultWitFiber.Valid (decodeSoaFull s) claim32.toNat
  stepWit _ claim32 := claim32
  stepWit_valid f _ h := ⟨Nat.le_trans h.1 f.down.2.1, f.down.1.trans h.2⟩

abbrev packedSoaFullBundle : ConcreteSkewBundle PocketVaultCat PackedSoaFullCat where
  impl         := packedSoaFullSkew
  measureCost  := 10
  wcetCeiling  := 4
  obsSlackWcet := 0
  WitC         := packedSoaFullWitFiber
  allowC       := noSlack PackedSoaFullCat

@[expose] def soaSlackHom (z : TwoPocketAbstract) :
    PocketVaultCat.Hom z (decodeSoaFull (encodeSoaFull z)) :=
  Eq.rec (motive := fun x _ => PocketVaultCat.Hom z x)
    (PocketVaultCat.id z) (decodeSoaFull_encodeSoaFull z).symm

@[expose] def soaNoSlack (z : TwoPocketAbstract) :
    NoSlack PocketVaultCat (soaSlackHom z) :=
  let aux : ∀ (x : TwoPocketAbstract) (p : z = x),
      NoSlack PocketVaultCat (Eq.rec (motive := fun y _ => PocketVaultCat.Hom z y)
        (PocketVaultCat.id z) p) := by
    intro x p
    subst p
    exact ⟨rfl, rfl⟩
  aux (decodeSoaFull (encodeSoaFull z)) (decodeSoaFull_encodeSoaFull z).symm

/-- **Certified Representation- & Commitment-Changing `SkewParetoRatchet`
(`boxedToPackedSoaRatchet`):**
Upgrades `boxedOldBundle` (`measureCost = 24`, `wcetCeiling = 8`, `obsSlackWcet = 1`, 4 heap cells
at `0x100..0x118`, 3 transcript words, `Nat` witness) to `packedSoaFullBundle` (`measureCost = 10`,
`requiredDrop = 14`, `wcetCeiling = 4`, `obsSlackWcet = 0`, 2 packed 64-bit SoA words at `0x200..0x208`,
`0` transcript words, `BitVec 32` witness)! -/
@[expose] def boxedToPackedSoaRatchet :
    SkewParetoRatchet pocketVaultSpec boxedOldBundle packedSoaFullBundle where
  requiredDrop := 14
  drop_pos := by decide
  cost_strict := by decide
  wcet_noninc := by decide
  obsSlack_noninc := by decide
  allowA := noSlack PocketVaultCat
  allowA_preserves_exit _ hk hEx := hk.stateEq ▸ hEx
  observeNew _ {_z} f :=
    ⟨_z, f, PackedSoaFullCat.id _z, ⟨rfl, rfl⟩, (PackedSoaFullCat.comp_id f).symm⟩
  interpNew := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun _ _ h => h }
  realizeNew _ {_z} f :=
    ⟨encodeSoaFull _z,
     PocketVaultCat.comp f (soaSlackHom _z),
     soaSlackHom _z,
     soaNoSlack _z,
     rfl⟩
  seedObsNew a := ⟨encodeSoaFull a, ⟨decodeSoaFull_encodeSoaFull a⟩⟩
  witBridgeNew := SkewWitnessBridge.ofTotal
    (fun _ minClaim => BitVec.ofNat 32 minClaim)
    (fun r minClaim hVal => by
      let s := packedSoaFullBundle.impl.rAbstractState r
      have h1 : minClaim ≤ s.pocket0 + s.withdrawn0 := hVal.1
      have h2 : twoPocketSum s = 100 := hVal.2
      have hSub : s.pocket0 + s.withdrawn0 ≤ twoPocketSum s := by
        unfold twoPocketSum
        have a1 : s.pocket0 ≤ s.pocket0 + s.pocket1 := Nat.le_add_right _ _
        have a2 : s.pocket0 + s.withdrawn0 ≤ s.pocket0 + s.pocket1 + s.withdrawn0 :=
          Nat.add_le_add_right a1 _
        exact Nat.le_trans a2 (Nat.le_add_right _ _)
      have hLe100 : minClaim ≤ 100 := h2 ▸ Nat.le_trans h1 hSub
      have hLt : minClaim < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hLe100 (by decide : 100 < 2 ^ 32)
      have hBv : (BitVec.ofNat 32 minClaim).toNat = minClaim := Nat.mod_eq_of_lt hLt
      exact ⟨by rw [hBv]; exact h1, hVal.2⟩)
    (fun _ claim32 => claim32.toNat)
    (fun _ _ hVal => hVal)

private theorem rConcreteState_packedSoa (r : PackedSoaFullState) :
    packedSoaFullBundle.impl.rConcreteState r = r := rfl

private theorem rAbstractState_packedSoa (r : PackedSoaFullState) :
    packedSoaFullBundle.impl.rAbstractState r = decodeSoaFull r := rfl

private theorem boxedToSoa_mig_rNew (rOld : boxedOldBundle.impl.RealizationPoint)
    {cOld : BoxedPocketState}
    (fOld : BoxedPocketCat.Hom (boxedOldBundle.impl.rConcreteState rOld) cOld)
    (wcOld : Nat) :
    let mig := migrateAcrossSkew boxedOldLive boxedToPackedSoaRatchet rOld fOld wcOld
    mig.rNew = encodeSoaFull (boxedOldBundle.impl.oAbstractState mig.oOld) ∧
    mig.wcNew? = some (BitVec.ofNat 32 wcOld) := by
  intro mig
  exact ⟨congrArg encodeSoaFull
    (decodeSoaFull_encodeSoaFull (boxedOldBundle.impl.oAbstractState mig.oOld)), rfl⟩

private theorem soa_exit_arriveReal (a : TwoPocketAbstract)
    (hFloor : pocketVaultSpec.FloorInv a) (wa : Nat) :
    let liveNew := transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive
    (executeRansomFreeExit liveNew a hFloor wa).arriveReal =
      encodeSoaFull ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩ := rfl

private theorem packPair32_40_60 : packPair32 40 60 = 0x0000003c00000028#64 := by
  apply BitVec.eq_of_toNat_eq
  decide

private theorem packPair32_0_0 : packPair32 0 0 = 0x0000000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  decide

private theorem packPair32_0_60 : packPair32 0 60 = 0x0000003c00000000#64 := by
  apply BitVec.eq_of_toNat_eq
  decide

private theorem packPair32_40_0 : packPair32 40 0 = 0x0000000000000028#64 := by
  apply BitVec.eq_of_toNat_eq
  decide

private theorem encodeSoaFull_40_60 :
    encodeSoaFull ⟨40, 60, 0, 0⟩ = ⟨0x0000003c00000028#64, 0x0000000000000000#64, none⟩ := by
  unfold encodeSoaFull
  have hBnd : (40 ≤ 100 ∧ 60 ≤ 100 ∧ 0 ≤ 100 ∧ 0 ≤ 100) :=
    ⟨by decide, by decide, by decide, by decide⟩
  simp only [hBnd, and_self, ↓reduceIte]
  rw [packPair32_40_60, packPair32_0_0]

private theorem encodeSoaFull_0_60_40_0 :
    encodeSoaFull ⟨0, 60, 40, 0⟩ = ⟨0x0000003c00000000#64, 0x0000000000000028#64, none⟩ := by
  unfold encodeSoaFull
  have hBnd : (0 ≤ 100 ∧ 60 ≤ 100 ∧ 40 ≤ 100 ∧ 0 ≤ 100) :=
    ⟨by decide, by decide, by decide, by decide⟩
  simp only [hBnd, and_self, ↓reduceIte]
  rw [packPair32_0_60, packPair32_40_0]

private theorem splitView_two_slots (k0 k1 : ExclKind) :
    SplitView
      (UmemView.capNode 0 0 0
        (fun i => if i.val == 0 then .exclLeaf k0
                  else if i.val == 1 then .exclLeaf k1 else .hole))
      (UmemView.capNode 0 0 0
        (fun i => if i.val == 0 then .exclLeaf k0 else .hole))
      (UmemView.capNode 0 0 0
        (fun i => if i.val == 1 then .exclLeaf k1 else .hole)) := by
  apply viewOp_capNode_of_slots
  intro i
  by_cases h0 : (i.val == 0) = true
  · have h1 : (i.val == 1) = false := by
      have hv : i.val = 0 := beq_iff_eq.mp h0
      rw [hv]; rfl
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, viewOp_hole_right]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, viewOp_hole_left]

/-- Anchor bytes of one holder's ledger entry `(pocket, withdrawn)`: two little-endian 32-bit
lanes, the lane width of the packed SoA layout. -/
@[expose] def holderAnchor (pocket withdrawn : Nat) : ByteArray :=
  ⟨#[pocket.toUInt8, (pocket / 256).toUInt8, (pocket / 65536).toUInt8,
     (pocket / 16777216).toUInt8,
     withdrawn.toUInt8, (withdrawn / 256).toUInt8, (withdrawn / 65536).toUInt8,
     (withdrawn / 16777216).toUInt8]⟩

/-- Holder 0's exclusive view of a ledger state: slot 0 anchors `(pocket0, withdrawn0)`. -/
@[expose] def holder0View (a : TwoPocketAbstract) : UmemView :=
  .capNode 0 0 0
    (fun i => if i.val == 0 then .exclLeaf (.anchoredCell (holderAnchor a.pocket0 a.withdrawn0))
              else .hole)

/-- Holder 1's exclusive view of a ledger state: slot 1 anchors `(pocket1, withdrawn1)`. -/
@[expose] def holder1View (a : TwoPocketAbstract) : UmemView :=
  .capNode 0 0 0
    (fun i => if i.val == 1 then .exclLeaf (.anchoredCell (holderAnchor a.pocket1 a.withdrawn1))
              else .hole)

/-- The whole vault view of a ledger state: both holders' anchored entries. -/
@[expose] def vaultView (a : TwoPocketAbstract) : UmemView :=
  .capNode 0 0 0
    (fun i => if i.val == 0 then .exclLeaf (.anchoredCell (holderAnchor a.pocket0 a.withdrawn0))
              else if i.val == 1 then
                .exclLeaf (.anchoredCell (holderAnchor a.pocket1 a.withdrawn1))
              else .hole)

/-- At every ledger state the vault view splits into holder 0's view and holder 1's view. -/
theorem vaultView_split (a : TwoPocketAbstract) :
    SplitView (vaultView a) (holder0View a) (holder1View a) :=
  splitView_two_slots _ _

/-- `boxedOldBundle.obsSlackWcet = 1` is a proved bound on recovery in the flush-step cost
model: `allowC` admits only slack of at most one flush step. -/
theorem boxedOldBundle_obsSlackBounded :
    boxedOldBundle.ObsSlackBoundedBy boxedFlushCost := by
  intro x y k hk
  exact hk.down

/-- **Frame rule for holder 0's live exit on the packed layout (`packedSoa_liveExit_frame`):**
from every sound packed state in flight, with `a` the ledger it decodes to, the live exit
1. departs from the state itself (the packed bundle admits no recovery slack);
2. arrives at the packing of `⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩`;
3. leaves holder 1's view, read off the arrival state, equal to holder 1's view read off the
   departure state, so the arrival's vault view splits into holder 0's new view and that same
   frame. -/
theorem packedSoa_liveExit_frame (s : InFlightSkewState packedSoaFullBundle)
    (hSound : s.Sound pocketVaultSpec) :
    let liveNew := transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive
    let a := decodeSoaFull s.cur
    ∃ ex : LiveExitExecution packedSoaFullBundle s.cur,
      executeLiveExit liveNew s hSound.1 = some ex ∧
      packedSoaFullBundle.impl.oConcreteState ex.departObs = s.cur ∧
      packedSoaFullBundle.impl.rConcreteState ex.arriveReal =
        encodeSoaFull ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩ ∧
      holder1View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)) =
        holder1View a ∧
      SplitView (vaultView a) (holder0View a) (holder1View a) ∧
      SplitView
        (vaultView (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)))
        (holder0View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)))
        (holder1View a) := by
  intro liveNew a
  obtain ⟨ex, hEx, _, _, _, _, _⟩ := executeLiveExit_sound liveNew s hSound
  have hDep : (executeLiveExit liveNew s hSound.1).map
      (fun e => packedSoaFullBundle.impl.oConcreteState e.departObs) = some s.cur := rfl
  have hArr : (executeLiveExit liveNew s hSound.1).map
      (fun e => packedSoaFullBundle.impl.rConcreteState e.arriveReal) =
      some (encodeSoaFull ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩) := rfl
  rw [hEx] at hDep hArr
  have hDep' : packedSoaFullBundle.impl.oConcreteState ex.departObs = s.cur :=
    Option.some.inj hDep
  have hArr' : packedSoaFullBundle.impl.rConcreteState ex.arriveReal =
      encodeSoaFull ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩ :=
    Option.some.inj hArr
  have hDec : decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal) =
      ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩ := by
    rw [hArr', decodeSoaFull_encodeSoaFull]
  refine ⟨ex, hEx, hDep', hArr', ?_, vaultView_split a, ?_⟩
  · rw [hDec]; rfl
  · rw [hDec]
    exact vaultView_split ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩

@[expose] def boxedWitnessROld : boxedOldBundle.impl.RealizationPoint :=
  (⟨30, 70, 0, 0⟩, 0)

@[expose] def boxedWitnessInFlight : BoxedPocketState :=
  ⟨30, 60, 0, 0, 10, 0⟩

@[expose] def boxedWitnessHom :
    BoxedPocketCat.Hom (boxedOldBundle.impl.rConcreteState boxedWitnessROld) boxedWitnessInFlight :=
  ⟨0, rfl, rfl, by decide, Nat.le_refl 0, Nat.le_refl 0⟩

@[expose] def boxedWitnessMig :=
  migrateAcrossSkew boxedOldLive boxedToPackedSoaRatchet boxedWitnessROld boxedWitnessHom 40

/-- The witness state in flight: `boxedWitnessInFlight`, reached from `boxedWitnessROld`, with
holder 0's claim `40`. -/
@[expose] def boxedWitnessState : InFlightSkewState boxedOldBundle :=
  ⟨boxedWitnessROld, boxedWitnessInFlight, boxedWitnessHom, (40 : Nat)⟩

theorem boxedWitnessState_sound : boxedWitnessState.Sound pocketVaultSpec :=
  ⟨rfl, by decide, rfl⟩

/-- At the same nonzero balance, the selected realization point is independent
of the claim while the concrete witness depends on the holder's input. -/
theorem boxed_exit_distinct_holder_inputs :
    let a : TwoPocketAbstract := ⟨40, 60, 0, 0⟩
    let first := executeRansomFreeExit boxedOldLive a rfl 20
    let second := executeRansomFreeExit boxedOldLive a rfl 40
    first.arriveReal = second.arriveReal ∧
    first.concreteWit ≠ second.concreteWit ∧
    boxedWitFiber.Valid (boxedPocketSkew.rConcreteState first.arriveReal) first.concreteWit ∧
    boxedWitFiber.Valid (boxedPocketSkew.rConcreteState second.arriveReal) second.concreteWit := by
  intro a first second
  have h₁ := executeRansomFreeExit_sound boxedOldLive a rfl 20 ⟨show 20 ≤ 40 by decide, rfl⟩
  have h₂ := executeRansomFreeExit_sound boxedOldLive a rfl 40 ⟨Nat.le_refl 40, rfl⟩
  exact ⟨rfl, show (20 : Nat) ≠ 40 by decide, h₁.2.2.2, h₂.2.2.2⟩

/-- The materialized entries of two independent boxed components. The first
entry excludes its buffered delta until the barrier writes that delta back. -/
@[expose] def boxedBarrierLedger (s : Bool → BoxedPocketState) : TwoPocketAbstract :=
  ⟨(s false).cell0x100_p0, (s true).cell0x108_p1,
    (s false).cell0x110_w0, (s true).cell0x118_w1⟩

/-- A barrier writes back 10 to the first component while the second component
keeps its own pending delta and takes the identity arrow. The frame is exclusive,
so it cannot be merged with itself. Both splits use that same frame. -/
theorem selectivePocketBarrier_boxed_witness :
    let I := fun _ : Bool => boxedPocketSkew
    let S : Bool → Test BoxedPocketCat := fun _ => boxedOldBundle.allowC
    let idOk : ∀ (i : Bool) (z : BoxedPocketCat.State), S i (BoxedPocketCat.id z) :=
      fun _ _ => ⟨Nat.zero_le 1⟩
    let y : Bool → BoxedPocketState := fun i =>
      if i then ⟨35, 60, 0, 0, 5, 2⟩ else boxedWitnessInFlight
    let fl := selectivePocketBarrier (A := fun _ : Bool => PocketVaultCat)
      (C := fun _ => BoxedPocketCat) I S idOk false boxedOldLive.observe boxedWitnessROld y boxedWitnessHom
    let before := boxedBarrierLedger y
    let after := boxedBarrierLedger fl.postState
    before.pocket0 = 30 ∧ after.pocket0 = 40 ∧
    (fl.postState false).pendingDelta0 = 0 ∧ boxedFlushCost (fl.recoverySlack false) = 1 ∧
    fl.postState true = y true ∧ (fl.postState true).pendingDelta0 = 5 ∧
    Nonempty (NoSlack BoxedPocketCat (fl.recoverySlack true)) ∧
    holder0View after ≠ holder0View before ∧
    viewOp (holder1View before) (holder1View before) = none ∧
    holder1View after = holder1View before ∧
    SplitView (vaultView before) (holder0View before) (holder1View before) ∧
    SplitView (vaultView after) (holder0View after) (holder1View before) := by
  intro I S idOk y fl before after
  have h := selectivePocketBarrier_leaves_frame_idle (A := fun _ : Bool => PocketVaultCat)
    (C := fun _ => BoxedPocketCat) I S idOk false boxedOldLive.observe boxedWitnessROld y boxedWitnessHom
    (fun b => holder0View (boxedBarrierLedger (fun _ => b)))
    (fun s => holder1View (boxedBarrierLedger s))
    (fun s => vaultView (boxedBarrierLedger s))
    (by
      intro s t eq
      simp only [holder1View, boxedBarrierLedger, eq true (by decide)])
    (fun s => vaultView_split (boxedBarrierLedger s))
  obtain ⟨hSelected, hIdle, hFrame, hSplit⟩ := h
  have hOther := hIdle true (by decide)
  refine ⟨rfl, rfl, rfl, rfl, hOther, ?_, ⟨fl.frameIdle true (by decide)⟩, ?_,
    rfl, hFrame, vaultView_split before, ?_⟩
  · exact congrArg BoxedPocketState.pendingDelta0 hOther
  · change holder0View ⟨40, 60, 0, 0⟩ ≠ holder0View ⟨30, 60, 0, 0⟩
    intro hEq
    injection hEq with _ _ _ hSlots
    have hSlot := congrFun hSlots (0 : Fin 16)
    injection hSlot with hKind
    injection hKind with hBytes
    exact absurd hBytes (by decide)
  · rw [← hSelected] at hSplit
    exact hSplit

/-- A live DMA lease survives the actual boxed migration. The parked word
continuation uses its two spare steps for the adapter. The very same
installation is refused with the preceding generation number. -/
theorem installSkewLiveSlot_boxed_witness :
    let r := { soonSlotExampleResumption true (.exclLeaf (.inFlightLease 5 7)) with
      continuationBudget := 3 }
    let server : SchedCtx := ⟨3, 10, 1, [⟨3, 0⟩], 0⟩
    let slot := r.liveSlot server 0
    let install := fun gen => installSkewLiveSlot boxedOldLive boxedToPackedSoaRatchet
      .identity (soonSlotExampleBanks 3) 5 gen slot boxedWitnessROld boxedWitnessHom 40
    install 6 = none ∧
    ∃ out next, install 7 = some (boxedWitnessMig, out) ∧
      out.lease = slot.lease ∧ out.pending = some next ∧
      next.gen = 7 ∧ next.hasDmaInFlight = true ∧
      next.pHeld = .exclLeaf (.inFlightLease 5 7) ∧
      next.continuationBudget = 3 ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps = 3 := by
  intro r server slot install
  obtain ⟨next, migrated, _⟩ := migrateResumption_identity r (by decide)
  have ok : install 7 = some (boxedWitnessMig, next.liveSlot server 0) := by
    dsimp only [install, installSkewLiveSlot, slot, DelimitedResumption.liveSlot]
    rw [ite_eq_left (by decide), migrated]
    rfl
  obtain ⟨_, _, _, _, _, _, lease, old, new, pending, moved, _, _, _, _, _,
      _, gen, _, _, budget, dma, held, _⟩ :=
    installSkewLiveSlot_preserves_leases_and_budget boxedOldLive boxedToPackedSoaRatchet
      .identity (soonSlotExampleBanks 3) 5 7 slot boxedWitnessROld boxedWitnessHom 40 _ _ ok
  have oldEq : r = old := Option.some.inj pending
  subst old
  have same : new = next := Option.some.inj (moved.symm.trans migrated)
  subst new
  refine ⟨rfl, _, next, ok, lease, rfl, gen, dma, held, budget, ?_⟩
  unfold migrateResumption at migrated
  split at migrated
  · cases migrated
    rfl
  · cases migrated

theorem boxedWitnessFloorNew :
    pocketVaultSpec.FloorInv (packedSoaFullBundle.impl.rAbstractState boxedWitnessMig.rNew) :=
  (migrateAcrossSkew_sound boxedOldLive boxedToPackedSoaRatchet
    boxedWitnessROld boxedWitnessHom 40 rfl ⟨by decide, rfl⟩).2.1

private theorem boxedWitness_memOld100 :
    (boxedObsState (boxedOldBundle.impl.oConcreteState boxedWitnessMig.oOld)).mem 0 0x100#64 = 40#64 :=
  rfl

private theorem packedSoa_mem100_200 :
    (PackedSoaFullObsState ⟨0x0000003c00000028#64, 0x0000000000000000#64, none⟩).mem 0 0x100#64 = 0#64 ∧
    (PackedSoaFullObsState ⟨0x0000003c00000028#64, 0x0000000000000000#64, none⟩).mem 0 0x200#64 =
      0x0000003c00000028#64 :=
  ⟨rfl, rfl⟩

/-- **Closed End-to-End Cross-Layout Live Migration + Framed Unilateral Pocket-Exit Witness
(`boxedToPackedSoa_live_migration_and_exit_witness`):**
1. Starts in `boxedOldBundle` at `(30, 70, 0, 0)` and runs an in-flight step buffering
   `pendingDelta0 = 10` (`cOld = ⟨30, 60, 0, 0, 10, 0⟩`, NOT at an `ObservationPoint`!);
2. `migrateAcrossSkew` flushes `pendingDelta0 = 10` (one flush step, the declared
   `obsSlackWcet` of the old bundle), recovers `(40, 60, 0, 0)`, and packs it into a single
   64-bit SoA word `0x0000003c00000028#64` at `0x200` (`hugeFallback = none`) with synthesized
   `BitVec 32` witness `40#32`; the one-link chain `migrateAlongChain` lands on that same state;
3. `obsProj.mem` and `obsProj.transcript` each differ between `C_old` and `C_new` (so the
   same-`obsProj` `ParetoRatchetCert` would reject this upgrade);
4. Holder 0 exits by `executeLiveExit` from the migrated state `cNew` itself: the exit departs
   at `cNew`, drains `pocket0 = 0` and credits `withdrawn0 = 40` (`0x0000000000000028#64` at
   `0x208`), and holder 1's view, read off the states by `holder1View`, is the same before and
   after while holder 0's view changes; the vault view of the exited state splits into
   holder 0's new view and holder 1's unchanged frame. -/
theorem boxedToPackedSoa_live_migration_and_exit_witness :
    let mig := boxedWitnessMig
    let cNew := packedSoaFullBundle.impl.rConcreteState mig.rNew
    let liveNew := transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive
    let chain : SkewRatchetChain pocketVaultSpec boxedOldBundle packedSoaFullBundle :=
      .step (.refl boxedOldBundle) boxedToPackedSoaRatchet
    let sNew : InFlightSkewState packedSoaFullBundle :=
      InFlightSkewState.atRealization packedSoaFullBundle mig.rNew 40#32
    boxedWitnessInFlight.pendingDelta0 = 10 ∧
    boxedFlushCost mig.oldFlushSlack = 1 ∧
    mig.wcNew? = some 40#32 ∧
    migrateAlongChain chain boxedOldLive boxedWitnessState = some sNew ∧
    cNew = ⟨0x0000003c00000028#64, 0x0000000000000000#64, none⟩ ∧
    (boxedObsState (boxedOldBundle.impl.oConcreteState mig.oOld)).mem 0 0x100#64 = 40#64 ∧
    (PackedSoaFullObsState cNew).mem 0 0x100#64 = 0#64 ∧
    (PackedSoaFullObsState cNew).mem 0 0x200#64 = 0x0000003c00000028#64 ∧
    (boxedObsState (boxedOldBundle.impl.oConcreteState mig.oOld) = PackedSoaFullObsState cNew → False) ∧
    ((boxedObsState (boxedOldBundle.impl.oConcreteState mig.oOld)).transcript =
      (PackedSoaFullObsState cNew).transcript → False) ∧
    ∃ (hSoundNew : sNew.Sound pocketVaultSpec)
      (ex : LiveExitExecution packedSoaFullBundle cNew),
      executeLiveExit liveNew sNew hSoundNew.1 = some ex ∧
      packedSoaFullBundle.impl.oConcreteState ex.departObs = cNew ∧
      packedSoaFullBundle.impl.rConcreteState ex.arriveReal =
        ⟨0x0000003c00000000#64, 0x0000000000000028#64, none⟩ ∧
      decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal) = ⟨0, 60, 40, 0⟩ ∧
      pocketVaultSpec.FloorInv
        (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)) ∧
      pocketVaultSpec.ExitTarget
        (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)) ∧
      packedSoaFullBundle.WitC.Valid
        (packedSoaFullBundle.impl.rConcreteState ex.arriveReal) ex.concreteWit ∧
      holder1View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)) =
        holder1View (decodeSoaFull cNew) ∧
      (holder0View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)) =
        holder0View (decodeSoaFull cNew) → False) ∧
      SplitView (vaultView (decodeSoaFull cNew)) (holder0View (decodeSoaFull cNew))
        (holder1View (decodeSoaFull cNew)) ∧
      SplitView
        (vaultView (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)))
        (holder0View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex.arriveReal)))
        (holder1View (decodeSoaFull cNew)) := by
  intro mig cNew liveNew chain sNew
  have hMigPair := boxedToSoa_mig_rNew boxedWitnessROld boxedWitnessHom 40
  have haMidEq : boxedOldBundle.impl.oAbstractState mig.oOld = ⟨40, 60, 0, 0⟩ := rfl
  have hmigrNew : mig.rNew = encodeSoaFull ⟨40, 60, 0, 0⟩ :=
    hMigPair.1.trans (congrArg encodeSoaFull haMidEq)
  have hcNewEq : cNew = encodeSoaFull ⟨40, 60, 0, 0⟩ :=
    (rConcreteState_packedSoa mig.rNew).trans hmigrNew
  have hcNewFull : cNew = ⟨0x0000003c00000028#64, 0x0000000000000000#64, none⟩ :=
    hcNewEq.trans encodeSoaFull_40_60
  have hDecNew : decodeSoaFull cNew = ⟨40, 60, 0, 0⟩ :=
    (congrArg decodeSoaFull hcNewEq).trans (decodeSoaFull_encodeSoaFull ⟨40, 60, 0, 0⟩)
  have hMemNew100 : (PackedSoaFullObsState cNew).mem 0 0x100#64 = 0#64 :=
    (congrArg (fun s => (PackedSoaFullObsState s).mem 0 0x100#64) hcNewFull).trans packedSoa_mem100_200.1
  have hMemNew200 : (PackedSoaFullObsState cNew).mem 0 0x200#64 = 0x0000003c00000028#64 :=
    (congrArg (fun s => (PackedSoaFullObsState s).mem 0 0x200#64) hcNewFull).trans packedSoa_mem100_200.2
  have hObsNe :
      boxedObsState (boxedOldBundle.impl.oConcreteState mig.oOld) ≠ PackedSoaFullObsState cNew := by
    intro hEq
    have hMem := congrArg (fun o : ObsState => o.mem 0 0x100#64) hEq
    have h40_eq_0 : (40#64 : BitVec 64) = 0#64 := (boxedWitness_memOld100.symm.trans hMem).trans hMemNew100
    exact absurd (congrArg BitVec.toNat h40_eq_0) (by decide)
  have hTransNe :
      (boxedObsState (boxedOldBundle.impl.oConcreteState mig.oOld)).transcript ≠
        (PackedSoaFullObsState cNew).transcript := by
    intro hEq
    exact absurd (congrArg List.length hEq) (by decide)
  have hSoundNew : sNew.Sound pocketVaultSpec := by
    refine ⟨boxedWitnessFloorNew, ?_⟩
    change pocketVaultWitFiber.Valid (decodeSoaFull cNew) (40#32 : BitVec 32).toNat
    rw [hDecNew]
    exact ⟨by decide, rfl⟩
  obtain ⟨ex, hEx, hDep, hArr, hFrame, hSplitNew, hSplitExit⟩ :=
    packedSoa_liveExit_frame sNew hSoundNew
  obtain ⟨ex', hEx', _, hFl, hTg, hVal, _⟩ := executeLiveExit_sound liveNew sNew hSoundNew
  have hSame : ex' = ex := Option.some.inj (hEx'.symm.trans hEx)
  subst hSame
  have hTargetTuple :
      (⟨0, (decodeSoaFull cNew).pocket1,
        (decodeSoaFull cNew).withdrawn0 + (decodeSoaFull cNew).pocket0,
        (decodeSoaFull cNew).withdrawn1⟩ : TwoPocketAbstract) = ⟨0, 60, 40, 0⟩ :=
    (congrArg (fun s : TwoPocketAbstract =>
      (⟨0, s.pocket1, s.withdrawn0 + s.pocket0, s.withdrawn1⟩ : TwoPocketAbstract)) hDecNew).trans rfl
  have hArrEnc : packedSoaFullBundle.impl.rConcreteState ex'.arriveReal =
      encodeSoaFull ⟨0, 60, 40, 0⟩ := hArr.trans (congrArg encodeSoaFull hTargetTuple)
  have hDecExited :
      decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex'.arriveReal) = ⟨0, 60, 40, 0⟩ :=
    (congrArg decodeSoaFull hArrEnc).trans (decodeSoaFull_encodeSoaFull ⟨0, 60, 40, 0⟩)
  have hExitFloor : pocketVaultSpec.FloorInv
      (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex'.arriveReal)) :=
    (congrArg twoPocketSum hDecExited).trans rfl
  have hExitTarget : pocketVaultSpec.ExitTarget
      (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex'.arriveReal)) :=
    congrArg TwoPocketAbstract.pocket0 hDecExited
  have hHolder0Ne :
      holder0View (decodeSoaFull (packedSoaFullBundle.impl.rConcreteState ex'.arriveReal)) ≠
        holder0View (decodeSoaFull cNew) := by
    rw [hDecExited, hDecNew]
    intro hEq
    injection hEq with _ _ _ hSlots
    have hSlot0 := congrFun hSlots (0 : Fin 16)
    injection hSlot0 with hKind
    injection hKind with hBytes
    exact absurd hBytes (by decide)
  exact ⟨rfl, rfl, hMigPair.2, rfl, hcNewFull, boxedWitness_memOld100, hMemNew100, hMemNew200,
    hObsNe, hTransNe, hSoundNew, ex', hEx, hDep, hArrEnc.trans encodeSoaFull_0_60_40_0,
    hDecExited, hExitFloor, hExitTarget, hVal, hFrame, hHolder0Ne, hSplitNew, hSplitExit⟩

/-! ## 7. Reified First-Order `ReifiedSkewRatchetCert` (`private mk ::`), `StepObsSilent` Flush,
Direct `C_old → C_new` Migration (`A` Ghost/Erased at Runtime), & Composite Semiprime Trial-Division Rejection -/

/-- A step observation record is silent (`StepObsSilent`) iff it emits zero memory accesses,
zero PC-trace events, zero blinded/public transcript commitment words, and zero secret-dependent
branch flags (`obs = StepObs.empty`). -/
abbrev StepObsSilent (obs : StepObs) : Prop :=
  obs = Syntax.StepObs.empty

/-- Closed Gate-4 witness establishing `StepObsSilent`. -/
theorem stepObsSilent_empty_witness : StepObsSilent Syntax.StepObs.empty := rfl

theorem stepObs_append_silent (prefixObs obs : StepObs) (hSilent : StepObsSilent obs) :
    Syntax.StepObs.append prefixObs obs = prefixObs := by
  rw [hSilent]
  rcases prefixObs with ⟨m, p, t, s⟩
  change StepObs.mk (m ++ []) (p ++ []) t (s || false) = StepObs.mk m p t s
  rw [List.append_nil, List.append_nil, Bool.or_false]

theorem stepObs_silent_append (obs suffixObs : StepObs) (hSilent : StepObsSilent obs) :
    Syntax.StepObs.append obs suffixObs = suffixObs := by
  rw [hSilent]
  rcases suffixObs with ⟨m, p, t, s⟩
  change StepObs.mk m p (0 + t) s = StepObs.mk m p t s
  rw [Nat.zero_add]

private theorem silent_of_append {o₁ o₂ : StepObs}
    (h₁ : StepObsSilent o₁) (h₂ : StepObsSilent o₂) :
    StepObsSilent (Aurora.Prelude.StepObs.append o₁ o₂) := by
  rw [h₁, h₂]; rfl

/-- Syntactic first-order check certifying that `t` emits `StepObs.empty` on every execution path
(rejecting `shiftCommit`, `squeezeChallenge`, `memLoad`, `memStore`, `parCommit`, and `.hid`
branches while admitting pure first-order arithmetic, `letPhi`, `letPair`, public `gammaMux`/`caseSum`,
and `thetaLoop`s over silent bodies). -/
@[expose] def isObsSilentTerm {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {p q : Nat} {a : Ty Sig} {s : SecrecyLabel} :
    Term Sig Φ Δ p q a s → Bool
  | .ret _ _ | .parkCut _ _ _ _ _ _ _ _ => true
  | .letNeed _ _ _ _ body | .letPair _ _ _ _ _ _ body
  | .readReg _ _ _ body | .readPc _ _ body
  | .specCapCheck _ _ _ _ body | .bridgeCut _ _ _ _ _ _ _ _ body
  | .fillCut _ _ _ _ _ _ _ _ body => isObsSilentTerm body
  | .letPhi _ rhs body => isObsSilentTerm rhs && isObsSilentTerm body
  | .gammaMux (secCond := l) _ _ thenBr elseBr =>
    (l == .pub) && isObsSilentTerm thenBr && isObsSilentTerm elseBr
  | .caseSum (secP := l) _ _ _ _ _ _ left right =>
    (l == .pub) && isObsSilentTerm left && isObsSilentTerm right
  | .thetaLoop _ _ _ step cont =>
    isObsSilentTerm step && isObsSilentTerm cont
  | .shiftCommit _ _ _ _ _ _ _ | .squeezeChallenge _ _ _ _
  | .memLoad _ _ _ _ _ _ _ | .memStore _ _ _ _ _ _ _ | .parCommit _ _ _ _ _ _ => false

private theorem runThetaLoop_obs_empty {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs)
    (hs : ∀ x st, StepObsSilent (stepFn x st).2)
    (hk : ∀ y st, StepObsSilent (contFn y st).2) :
    ∀ (fuel : Nat) (x : A) (st : MachineState),
      StepObsSilent (runThetaLoop stepFn contFn fuel x st).2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ _ ih =>
    intro x st
    have hStep := hs x st
    rw [runThetaLoop]
    cases hr : stepFn x st with
    | mk out obs =>
      rw [hr] at hStep
      cases out with
      | trapped _ _ => exact hStep
      | ok v sNext =>
        have hObs : StepObsSilent obs := hStep
        cases v with
        | inl next =>
          dsimp only
          rw [stepObs_silent_append obs _ hObs]
          exact ih next sNext
        | inr done =>
          dsimp only
          rw [stepObs_silent_append obs _ hObs]
          exact hk done sNext

private theorem runThetaPhases_obs_empty {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs)
    (stride base : Nat)
    (hs : ∀ x st, StepObsSilent (stepFn x st).2)
    (hk : ∀ y st, StepObsSilent (contFn y st).2) :
    ∀ (fuel i : Nat) (x : A) (st : MachineState),
      StepObsSilent (runThetaPhases stepFn contFn stride base fuel i x st).2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ _ ih =>
    intro i x st
    have hStep := hs x { st with phaseOffset := base + i * stride }
    rw [runThetaPhases]
    cases hr : stepFn x { st with phaseOffset := base + i * stride } with
    | mk out obs =>
      rw [hr] at hStep
      cases out with
      | trapped _ _ => exact hStep
      | ok v sNext =>
        have hObs : StepObsSilent obs := hStep
        cases v with
        | inl next =>
          exact silent_of_append hObs (ih (i + 1) next sNext)
        | inr done =>
          exact silent_of_append hObs (hk done { sNext with phaseOffset := base })

/-- Every term passing `isObsSilentTerm` is guaranteed to emit `StepObs.empty` (`StepObsSilent`),
whether it returns `.ok` or `.trapped`. -/
theorem isObsSilentTerm_sound {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {p q : Nat} {a : Ty Sig} {s : SecrecyLabel}
    (t : Term Sig Φ Δ p q a s) (hSilent : isObsSilentTerm t = true) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState),
      StepObsSilent (evalSem φ δ st t).2 := by
  induction t with
  | ret _ _ | parkCut _ _ _ _ _ _ _ _ =>
    intro _ _ _; rfl
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih
  | readReg _ _ _ _ ih | readPc _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    exact ih hSilent φ _ st
  | letPhi sp rhs body ihr ihb =>
    intro φ δ st
    obtain ⟨hr, hb⟩ := Bool.and_eq_true_iff.mp
      (show (isObsSilentTerm rhs && isObsSilentTerm body) = true from hSilent)
    have h1 := ihr hr φ (splitDeltaEnv sp δ).1 st
    simp only [evalSem]
    cases hRun : evalSem φ (splitDeltaEnv sp δ).1 st rhs with
    | mk out obs =>
      rw [hRun] at h1
      cases out with
      | trapped _ _ => exact h1
      | ok v mid =>
        have hObs1 : StepObsSilent obs := h1
        dsimp only
        rw [stepObs_silent_append obs _ hObs1]
        exact ihb hb (.cons v φ) (splitDeltaEnv sp δ).2 mid
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact ih hSilent φ _ st
    · rfl
  | @gammaMux _ _ _ _ _ _ _ secCond _ sp _ thenBr elseBr iy ino =>
    intro φ δ st
    obtain ⟨h12, hn⟩ := Bool.and_eq_true_iff.mp
      (show (((secCond == .pub) && isObsSilentTerm thenBr) && isObsSilentTerm elseBr) = true from hSilent)
    obtain ⟨hPub, hy⟩ := Bool.and_eq_true_iff.mp h12
    have hSec : secCond = .pub := beq_iff_eq.mp hPub
    subst hSec
    dsimp only [evalSem]
    refine silent_of_append rfl ?_
    split
    · exact iy hy φ (splitDeltaEnv sp δ).2 st
    · exact ino hn φ (splitDeltaEnv sp δ).2 st
  | @caseSum _ _ _ _ _ _ _ _ _ secP _ _ _ _ _ sp x left right il ir =>
    intro φ δ st
    obtain ⟨h12, hr⟩ := Bool.and_eq_true_iff.mp
      (show (((secP == .pub) && isObsSilentTerm left) && isObsSilentTerm right) = true from hSilent)
    obtain ⟨hPub, hl⟩ := Bool.and_eq_true_iff.mp h12
    have hSec : secP = .pub := beq_iff_eq.mp hPub
    subst hSec
    dsimp only [evalSem]
    refine silent_of_append rfl ?_
    cases evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl _ => exact il hl φ _ st
    | inr _ => exact ir hr φ _ st
  | @thetaLoop _ _ _ _ _ _ _ _ _ _ stride fuel sp x step cont ist ik =>
    intro φ δ st
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp
      (show (isObsSilentTerm step && isObsSilentTerm cont) = true from hSilent)
    simp only [evalSem, runStridedThetaLoop]
    cases stride with
    | zero =>
      exact runThetaLoop_obs_empty _ _
        (fun _ cur => ist hs φ _ cur) (fun _ cur => ik hk φ _ cur)
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st
    | succ m =>
      exact runThetaPhases_obs_empty _ _ (m + 1) st.phaseOffset
        (fun _ cur => ist hs φ _ cur) (fun _ cur => ik hk φ _ cur)
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st
  | shiftCommit _ _ _ _ _ _ _ | squeezeChallenge _ _ _ _
  | memLoad _ _ _ _ _ _ _ | memStore _ _ _ _ _ _ _ | parCommit _ _ _ _ _ _ =>
    cases hSilent

/-- Computation category with fixed concrete state carrier `S` (`toCompCat.State = S` by `rfl`),
eliminating host CIC codec closures at reified upgrade boundaries. -/
structure CompCatOn (S : Type) where
  Hom     : S → S → Type
  id      : ∀ (x : S), Hom x x
  comp    : ∀ {x y z : S}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : S} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : S} (f : Hom x y), comp f (id y) = f
  assoc   : ∀ {w x y z : S} (f : Hom w x) (g : Hom x y) (h : Hom y z),
              comp (comp f g) h = comp f (comp g h)

abbrev CompCatOn.toCompCat {S : Type} (C : CompCatOn S) : CompCat where
  State   := S
  Hom     := C.Hom
  id      := C.id
  comp    := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc   := C.assoc

/-- Shared abstract floor contract with a fixed first-order holder witness type `UserWitTy`
(so holder witness inputs at runtime are pure `UserWitTy.denote` values with zero `A.State` runtime arguments!). -/
structure FirstOrderFloorSpec (A : CompCat) (UserWitTy : Ty stdAlgSig) where
  FloorInv     : A.State → Prop
  ExitTarget   : A.State → Prop
  userWitValid : A.State → UserWitTy.denote → Prop
  floor_step   : ∀ {a₁ a₂ : A.State}, FloorInv a₁ → A.Hom a₁ a₂ → FloorInv a₂
  userWit_step : ∀ {a₁ a₂ : A.State}, A.Hom a₁ a₂ →
                   ∀ u : UserWitTy.denote, userWitValid a₁ u → userWitValid a₂ u
  exitStep     : ∀ (a : A.State), FloorInv a →
                   Σ (aExit : A.State) (_f : A.Hom a aExit),
                     PLift (FloorInv aExit ∧ ExitTarget aExit)

/-- First-order concrete skew endpoint whose runtime state carrier IS `StateTy.denote` (`rfl`)
and whose runtime concrete witness carrier IS `WitTy.denote` (`rfl`), with zero host codec closures. -/
structure FirstOrderSkewEndpoint (A : CompCat) (StateTy WitTy : Ty stdAlgSig) where
  catOn        : CompCatOn StateTy.denote
  impl         : SkewImpl A catOn.toCompCat
  measureCost  : Nat
  wcetCeiling  : Nat
  obsSlackWcet : Nat
  witValid     : StateTy.denote → WitTy.denote → Prop
  wit_step     : ∀ {x y : StateTy.denote}, catOn.Hom x y →
                   ∀ w : WitTy.denote, witValid x w → witValid y w
  allowC       : Test catOn.toCompCat

abbrev FirstOrderSkewEndpoint.toBundle {A : CompCat} {StateTy WitTy : Ty stdAlgSig}
    (E : FirstOrderSkewEndpoint A StateTy WitTy) :
    ConcreteSkewBundle A E.catOn.toCompCat where
  impl         := E.impl
  measureCost  := E.measureCost
  wcetCeiling  := E.wcetCeiling
  obsSlackWcet := E.obsSlackWcet
  WitC         := {
    Wit           := fun _ => WitTy.denote
    Valid         := E.witValid
    stepWit       := fun _ w => w
    stepWit_valid := fun f w h => E.wit_step f w h
  }
  allowC       := E.allowC

/-- Explicit worst-case step AND full AST/expression node-count budgets enforced syntactically
on all four reified first-order upgrade terms (`flushTerm`, `migrateTerm`, `realizerTerm`, `exitTerm`). -/
structure ReifiedSkewBudgets where
  flushBudget   : Nat
  migrateBudget : Nat
  realizeBudget : Nat
  exitBudget    : Nat
  maxAstNodes   : Nat
  deriving DecidableEq, Repr

/-- Pure first-order syntactic submission header (zero host CIC closures, zero `A.State` mentions):
bundles `flushTerm`, `migrateTerm`, `realizerTerm`, and `exitTerm` together with their structural
256-bit AST digests and claimed `requiredDrop`. -/
structure ReifiedSkewCodeHeader
    (OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig) where
  requiredDrop   : Nat
  flushDigest    : Digest256
  migrateDigest  : Digest256
  realizerDigest : Digest256
  exitDigest     : Digest256
  flushTerm      : Term stdAlgSig [(OldStateTy, .pub)] [] 0 0 FlushedTy .pub
  migrateTerm    : Term stdAlgSig [(FlushedTy, .pub)] [] 0 0 NewStateTy .pub
  realizerTerm   : Term stdAlgSig [(NewStateTy, .pub), (UserWitTy, .pub)] [] 0 0 WitTy .pub
  exitTerm       : Term stdAlgSig [(NewStateTy, .pub), (WitTy, .pub)] [] 0 0 NewStateTy .pub

/-- Computable syntactic admission gate verifying:
1. Strict `measureCost` drop and non-regression of `wcetCeiling` and `obsSlackWcet`;
2. Exact `termStructuralDigest` binding on all 4 `Term`s;
3. `isObsSilentTerm` (`StepObs.empty`) on all 4 `Term`s;
4. Dynamic `wcetSteps` ceilings on all 4 `Term`s;
5. Full syntactic `termNodeCount` (counting every `Term` AND `Expr` node!) `≤ budgets.maxAstNodes`
   on all 4 `Term`s, blocking $O(2^{|n|})$ unrolled `Expr` trees inside `.ret _ bigExpr`! -/
@[expose] def checkReifiedSkewSyntax
    (oldMeasure oldWcet oldObsSlack newMeasure newWcet newObsSlack : Nat)
    (budgets : ReifiedSkewBudgets)
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) : Bool :=
  decide (0 < hdr.requiredDrop) &&
  decide (newMeasure + hdr.requiredDrop ≤ oldMeasure) &&
  decide (newWcet ≤ oldWcet) &&
  decide (newObsSlack ≤ oldObsSlack) &&
  digest256Eq hdr.flushDigest (termStructuralDigest hdr.flushTerm) &&
  digest256Eq hdr.migrateDigest (termStructuralDigest hdr.migrateTerm) &&
  digest256Eq hdr.realizerDigest (termStructuralDigest hdr.realizerTerm) &&
  digest256Eq hdr.exitDigest (termStructuralDigest hdr.exitTerm) &&
  isObsSilentTerm hdr.flushTerm &&
  isObsSilentTerm hdr.migrateTerm &&
  isObsSilentTerm hdr.realizerTerm &&
  isObsSilentTerm hdr.exitTerm &&
  decide ((dynamicCostProfile hdr.flushTerm).wcetSteps ≤ budgets.flushBudget) &&
  decide ((dynamicCostProfile hdr.migrateTerm).wcetSteps ≤ budgets.migrateBudget) &&
  decide ((dynamicCostProfile hdr.realizerTerm).wcetSteps ≤ budgets.realizeBudget) &&
  decide ((dynamicCostProfile hdr.exitTerm).wcetSteps ≤ budgets.exitBudget) &&
  decide (termNodeCount hdr.flushTerm ≤ budgets.maxAstNodes) &&
  decide (termNodeCount hdr.migrateTerm ≤ budgets.maxAstNodes) &&
  decide (termNodeCount hdr.realizerTerm ≤ budgets.maxAstNodes) &&
  decide (termNodeCount hdr.exitTerm ≤ budgets.maxAstNodes)

private theorem checkReifiedSkewSyntax_false_of_realizeWcet
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (oldM oldW oldS newM newW newS : Nat)
    (budgets : ReifiedSkewBudgets)
    (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy)
    (hOver : ¬ ((dynamicCostProfile hdr.realizerTerm).wcetSteps ≤ budgets.realizeBudget)) :
    checkReifiedSkewSyntax oldM oldW oldS newM newW newS budgets hdr = false := by
  cases h : checkReifiedSkewSyntax oldM oldW oldS newM newW newS budgets hdr
  · rfl
  · unfold checkReifiedSkewSyntax at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact False.elim (hOver h.1.1.1.1.1.2)

private theorem checkReifiedSkewSyntax_false_of_realizeNodes
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (oldM oldW oldS newM newW newS : Nat)
    (budgets : ReifiedSkewBudgets)
    (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy)
    (hOver : ¬ (termNodeCount hdr.realizerTerm ≤ budgets.maxAstNodes)) :
    checkReifiedSkewSyntax oldM oldW oldS newM newW newS budgets hdr = false := by
  cases h : checkReifiedSkewSyntax oldM oldW oldS newM newW newS budgets hdr
  · rfl
  · unfold checkReifiedSkewSyntax at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact False.elim (hOver h.1.2)

/-- **Closure-Free `ReifiedSkewCandidate`:**
Contains **zero** host CIC `Type` codec closures (`encodeOldEnv`, `decodeNewState`, `encodeRealEnv`,
and `decodeNewWit` do not exist!): its sole computational payload is `header : ReifiedSkewCodeHeader`,
paired with erased `Prop`-only ghost correspondence proofs for direct migration AND direct holder exit! -/
structure ReifiedSkewCandidate
    {A : CompCat} {OldStateTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    (spec : FirstOrderFloorSpec A UserWitTy)
    (E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy)
    (E_new : FirstOrderSkewEndpoint A NewStateTy WitTy)
    (FlushedTy : Ty stdAlgSig) where
  header : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy
  direct_mig_ghost_sound :
    ∀ (rOld : E_old.impl.RealizationPoint) (cOld : OldStateTy.denote)
      (_fOld : E_old.catOn.Hom (E_old.impl.rConcreteState rOld) cOld) (st : MachineState),
      spec.FloorInv (E_old.impl.rAbstractState rOld) →
      ∃ (flushed : FlushedTy.denote) (st₁ : MachineState)
        (newWords : NewStateTy.denote) (st₂ : MachineState)
        (rNew : E_new.impl.RealizationPoint),
        (evalSem (.cons cOld .nil) .nil st header.flushTerm).1 = .ok flushed st₁ ∧
        (evalSem (.cons flushed .nil) .nil st₁ header.migrateTerm).1 = .ok newWords st₂ ∧
        newWords = E_new.impl.rConcreteState rNew ∧
        spec.FloorInv (E_new.impl.rAbstractState rNew) ∧
        (∀ u : UserWitTy.denote,
          spec.userWitValid (E_old.impl.rAbstractState rOld) u →
          spec.userWitValid (E_new.impl.rAbstractState rNew) u)
  direct_exit_ghost_sound :
    ∀ (rNew : E_new.impl.RealizationPoint) (userWit : UserWitTy.denote) (st : MachineState),
      spec.FloorInv (E_new.impl.rAbstractState rNew) →
      spec.userWitValid (E_new.impl.rAbstractState rNew) userWit →
      ∃ (witWords : WitTy.denote) (st₁ : MachineState)
        (exitedWords : NewStateTy.denote) (st₂ : MachineState)
        (rExit : E_new.impl.RealizationPoint),
        (evalSem (.cons (E_new.impl.rConcreteState rNew) (.cons userWit .nil)) .nil st
          header.realizerTerm).1 = .ok witWords st₁ ∧
        (evalSem (.cons (E_new.impl.rConcreteState rNew) (.cons witWords .nil)) .nil st₁
          header.exitTerm).1 = .ok exitedWords st₂ ∧
        E_new.witValid (E_new.impl.rConcreteState rNew) witWords ∧
        E_new.witValid exitedWords witWords ∧
        exitedWords = E_new.impl.rConcreteState rExit ∧
        spec.FloorInv (E_new.impl.rAbstractState rExit) ∧
        spec.ExitTarget (E_new.impl.rAbstractState rExit)

/-- **Syntactically Gated Closure-Free Reified Skew Ratchet Certificate (`ReifiedSkewRatchetCert`):**
Has `private mk ::` (mirroring `Aurora/OS/Kernel/Ratchet.lean:101`) so no caller can bypass
`admitReifiedSkewRatchet?`, smuggle host codec closures, or exceed `wcetSteps` / `maxAstNodes`. -/
structure ReifiedSkewRatchetCert
    {A : CompCat} {OldStateTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    (spec : FirstOrderFloorSpec A UserWitTy)
    (E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy)
    (E_new : FirstOrderSkewEndpoint A NewStateTy WitTy)
    (budgets : ReifiedSkewBudgets)
    (FlushedTy : Ty stdAlgSig) where
  private mk ::
  cand      : ReifiedSkewCandidate spec E_old E_new FlushedTy
  syntax_ok : checkReifiedSkewSyntax
                E_old.measureCost E_old.wcetCeiling E_old.obsSlackWcet
                E_new.measureCost E_new.wcetCeiling E_new.obsSlackWcet
                budgets cand.header = true

/-- The sole admission entry point constructing a `ReifiedSkewRatchetCert`. -/
def admitReifiedSkewRatchet?
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (cand : ReifiedSkewCandidate spec E_old E_new FlushedTy) :
    Option (ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy) :=
  if h : checkReifiedSkewSyntax
      E_old.measureCost E_old.wcetCeiling E_old.obsSlackWcet
      E_new.measureCost E_new.wcetCeiling E_new.obsSlackWcet
      budgets cand.header = true then
    some { cand := cand, syntax_ok := h }
  else
    none

theorem admitReifiedSkewRatchet?_isSome_iff
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (cand : ReifiedSkewCandidate spec E_old E_new FlushedTy) :
    (admitReifiedSkewRatchet? budgets cand).isSome = true ↔
      checkReifiedSkewSyntax
        E_old.measureCost E_old.wcetCeiling E_old.obsSlackWcet
        E_new.measureCost E_new.wcetCeiling E_new.obsSlackWcet
        budgets cand.header = true := by
  unfold admitReifiedSkewRatchet?
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨(fun hs => by cases hs), fun hOk => False.elim (h hOk)⟩

/-- Extracted header projection of an admitted `ReifiedSkewRatchetCert`. -/
@[expose] def ReifiedSkewRatchetCert.header
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    (cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy) :
    ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy :=
  cert.cand.header

theorem admitReifiedSkewRatchet?_header
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    {cand : ReifiedSkewCandidate spec E_old E_new FlushedTy}
    {cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy}
    (h : admitReifiedSkewRatchet? budgets cand = some cert) :
    cert.header = cand.header := by
  unfold admitReifiedSkewRatchet? at h
  split at h
  · injection h with hEq; subst hEq; rfl
  · cases h

/-- **Direct Runtime Word-to-Word Migration (`execDirectWordMigration`):**
Flushes `OldStateTy.denote` concrete words via `flushTerm` and maps them directly to
`NewStateTy.denote` concrete words via `migrateTerm`. The function takes concrete words and a
machine state; no state of `A : CompCat` is among its arguments. -/
@[expose] def execDirectWordMigration
    {OldStateTy FlushedTy NewStateTy : Ty stdAlgSig}
    (flushTerm : Term stdAlgSig [(OldStateTy, .pub)] [] 0 0 FlushedTy .pub)
    (migrateTerm : Term stdAlgSig [(FlushedTy, .pub)] [] 0 0 NewStateTy .pub)
    (oldWords : OldStateTy.denote) (st : MachineState) :
    StepOutcome NewStateTy.denote × StepObs :=
  let (outFlush, obsFlush) := evalSem (.cons oldWords .nil) .nil st flushTerm
  match outFlush with
  | .trapped reason stTr => (.trapped reason stTr, obsFlush)
  | .ok flushedWords st₁ =>
    let (outMig, obsMig) := evalSem (.cons flushedWords .nil) .nil st₁ migrateTerm
    (outMig, Syntax.StepObs.append obsFlush obsMig)

/-- **Direct Runtime Reified Witness Synthesis & Pocket Exit (`execDirectReifiedExit`):**
Synthesizes concrete witness `witWords : WitTy.denote` from `(newWords, userWit)` via `realizerTerm`
and executes concrete unilateral exit `exitTerm` on `(newWords, witWords)` to produce
`(witWords, exitedWords : NewStateTy.denote)`. No state of `A : CompCat` is among its arguments. -/
@[expose] def execDirectReifiedExit
    {NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (realizerTerm : Term stdAlgSig [(NewStateTy, .pub), (UserWitTy, .pub)] [] 0 0 WitTy .pub)
    (exitTerm : Term stdAlgSig [(NewStateTy, .pub), (WitTy, .pub)] [] 0 0 NewStateTy .pub)
    (newWords : NewStateTy.denote) (userWit : UserWitTy.denote) (st : MachineState) :
    StepOutcome (WitTy.denote × NewStateTy.denote) × StepObs :=
  let (outReal, obsReal) := evalSem (.cons newWords (.cons userWit .nil)) .nil st realizerTerm
  match outReal with
  | .trapped reason stTr => (.trapped reason stTr, obsReal)
  | .ok witWords st₁ =>
    let (outExit, obsExit) := evalSem (.cons newWords (.cons witWords .nil)) .nil st₁ exitTerm
    match outExit with
    | .trapped reason stTr => (.trapped reason stTr, Syntax.StepObs.append obsReal obsExit)
    | .ok exitedWords st₂ =>
      (.ok (witWords, exitedWords) st₂, Syntax.StepObs.append obsReal obsExit)

/-- **Certificate composition for direct migration and direct exit
(`reifiedSkewRatchet_direct_migrate_and_exit_sound`):**
an admitted `cert` holds two kinds of evidence, and this theorem composes them.
- From the Boolean gate `checkReifiedSkewSyntax` (`cert.syntax_ok`): the four `wcetSteps`
  budgets, the four `termNodeCount ≤ budgets.maxAstNodes` bounds, and `StepObsSilent` of both
  runs (through `isObsSilentTerm_sound`).
- From the candidate's semantic laws `direct_mig_ghost_sound` and `direct_exit_ghost_sound`,
  which its author proves and the gate does not check: `execDirectWordMigration` succeeds at a
  realization point that keeps `FloorInv`, and `execDirectReifiedExit` on the migrated words
  succeeds with a valid concrete witness and reaches `spec.FloorInv ∧ spec.ExitTarget`.
The theorem identifies the two executable runs with the runs those laws speak of and threads
the machine state of the migration into the exit. The gate alone does not give the semantic
conjuncts. -/
theorem reifiedSkewRatchet_direct_migrate_and_exit_sound
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    (cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy)
    (rOld : E_old.impl.RealizationPoint) (cOld : OldStateTy.denote)
    (fOld : E_old.catOn.Hom (E_old.impl.rConcreteState rOld) cOld)
    (userWit : UserWitTy.denote)
    (hFloor₀ : spec.FloorInv (E_old.impl.rAbstractState rOld))
    (hUserWit₀ : spec.userWitValid (E_old.impl.rAbstractState rOld) userWit)
    (st : MachineState) (prefixObs : StepObs) :
    let hdr := cert.header
    let migRes := execDirectWordMigration hdr.flushTerm hdr.migrateTerm cOld st
    (dynamicCostProfile hdr.flushTerm).wcetSteps ≤ budgets.flushBudget ∧
    (dynamicCostProfile hdr.migrateTerm).wcetSteps ≤ budgets.migrateBudget ∧
    (dynamicCostProfile hdr.realizerTerm).wcetSteps ≤ budgets.realizeBudget ∧
    (dynamicCostProfile hdr.exitTerm).wcetSteps ≤ budgets.exitBudget ∧
    termNodeCount hdr.flushTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.migrateTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.realizerTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.exitTerm ≤ budgets.maxAstNodes ∧
    StepObsSilent migRes.2 ∧
    Syntax.StepObs.append prefixObs migRes.2 = prefixObs ∧
    ∃ (newWords : NewStateTy.denote) (st₂ : MachineState) (rNew : E_new.impl.RealizationPoint),
      migRes.1 = .ok newWords st₂ ∧
      newWords = E_new.impl.rConcreteState rNew ∧
      spec.FloorInv (E_new.impl.rAbstractState rNew) ∧
      let exitRes := execDirectReifiedExit hdr.realizerTerm hdr.exitTerm newWords userWit st₂
      StepObsSilent exitRes.2 ∧
      Syntax.StepObs.append prefixObs exitRes.2 = prefixObs ∧
      ∃ (witWords : WitTy.denote) (exitedWords : NewStateTy.denote)
        (st₄ : MachineState) (rExit : E_new.impl.RealizationPoint),
        exitRes.1 = .ok (witWords, exitedWords) st₄ ∧
        E_new.witValid newWords witWords ∧
        E_new.witValid exitedWords witWords ∧
        exitedWords = E_new.impl.rConcreteState rExit ∧
        spec.FloorInv (E_new.impl.rAbstractState rExit) ∧
        spec.ExitTarget (E_new.impl.rAbstractState rExit) := by
  intro hdr migRes
  have hSyn := cert.syntax_ok
  unfold checkReifiedSkewSyntax at hSyn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSyn
  rcases hSyn with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hFlSil⟩, hMgSil⟩, hRlSil⟩, hExSil⟩,
      hFlW⟩, hMgW⟩, hRlW⟩, hExW⟩, hFlN⟩, hMgN⟩, hRlN⟩, hExN⟩
  have hSilentMig : StepObsSilent migRes.2 := by
    dsimp only [migRes, execDirectWordMigration]
    have h1 := isObsSilentTerm_sound hdr.flushTerm hFlSil (.cons cOld .nil) .nil st
    cases hOut : evalSem (.cons cOld .nil) .nil st hdr.flushTerm with
    | mk o obs₁ =>
      rw [hOut] at h1
      cases o with
      | trapped _ _ => exact h1
      | ok fl st₁ =>
        exact silent_of_append h1
          (isObsSilentTerm_sound hdr.migrateTerm hMgSil (.cons fl .nil) .nil st₁)
  obtain ⟨flushed, st₁, newWords, st₂, rNew, hFlOk, hMgOk, hNewEq, hFloorNew, hUwStep⟩ :=
    cert.cand.direct_mig_ghost_sound rOld cOld fOld st hFloor₀
  have hMigOk : migRes.1 = .ok newWords st₂ := by
    dsimp only [migRes, execDirectWordMigration, hdr, ReifiedSkewRatchetCert.header]
    cases hPair : evalSem (.cons cOld .nil) .nil st cert.cand.header.flushTerm with
    | mk outF _ =>
      have hFst : outF = .ok flushed st₁ := by rw [← hFlOk, hPair]
      subst hFst
      exact hMgOk
  have hUserWitNew : spec.userWitValid (E_new.impl.rAbstractState rNew) userWit :=
    hUwStep userWit hUserWit₀
  obtain ⟨witWords, st₃, exitedWords, st₄, rExit, hRlOk, hExOk,
          hWitNew, hWitExit, hExitEq, hFloorExit, hTargetExit⟩ :=
    cert.cand.direct_exit_ghost_sound rNew userWit st₂ hFloorNew hUserWitNew
  have hSilentExit :
      StepObsSilent (execDirectReifiedExit hdr.realizerTerm hdr.exitTerm newWords userWit st₂).2 := by
    dsimp only [execDirectReifiedExit]
    have h1 := isObsSilentTerm_sound hdr.realizerTerm hRlSil
      (.cons newWords (.cons userWit .nil)) .nil st₂
    cases hR : evalSem (.cons newWords (.cons userWit .nil)) .nil st₂ hdr.realizerTerm with
    | mk o₁ obs₁ =>
      rw [hR] at h1
      cases o₁ with
      | trapped _ _ => exact h1
      | ok w st₃' =>
        dsimp only
        have h2 := isObsSilentTerm_sound hdr.exitTerm hExSil
          (.cons newWords (.cons w .nil)) .nil st₃'
        cases hE : evalSem (.cons newWords (.cons w .nil)) .nil st₃' hdr.exitTerm with
        | mk o₂ obs₂ =>
          rw [hE] at h2
          cases o₂ <;> exact silent_of_append h1 h2
  have hExitRunOk :
      (execDirectReifiedExit hdr.realizerTerm hdr.exitTerm newWords userWit st₂).1 =
        .ok (witWords, exitedWords) st₄ := by
    dsimp only [execDirectReifiedExit, hdr, ReifiedSkewRatchetCert.header]
    rw [hNewEq]
    cases hPR : evalSem (.cons (E_new.impl.rConcreteState rNew) (.cons userWit .nil)) .nil st₂
        cert.cand.header.realizerTerm with
    | mk outR _ =>
      have hFstR : outR = .ok witWords st₃ := by rw [← hRlOk, hPR]
      subst hFstR
      dsimp only
      cases hPE : evalSem (.cons (E_new.impl.rConcreteState rNew) (.cons witWords .nil)) .nil st₃
          cert.cand.header.exitTerm with
      | mk outE _ =>
        have hFstE : outE = .ok exitedWords st₄ := by rw [← hExOk, hPE]
        subst hFstE
        rfl
  exact ⟨hFlW, hMgW, hRlW, hExW, hFlN, hMgN, hRlN, hExN,
    hSilentMig, stepObs_append_silent prefixObs migRes.2 hSilentMig,
    newWords, st₂, rNew, hMigOk, hNewEq, hFloorNew,
    hSilentExit, stepObs_append_silent prefixObs _ hSilentExit,
    witWords, exitedWords, st₄, rExit, hExitRunOk,
    hNewEq ▸ hWitNew, hWitExit, hExitEq, hFloorExit, hTargetExit⟩

/-! ### 7.1 Anti-Ransom Rejections: Composite Semiprime Trial Division (`fuel` WCET) & Unrolled `Expr` Trees (`termNodeCount`) -/

/-- First-order 1-pocket contract over `BitVec 64` words for reified anti-ransom rejection checks. -/
abbrev wordSinglePocketSpec : FirstOrderFloorSpec SinglePocketCat .unit where
  FloorInv bal := bal ≤ 100
  ExitTarget bal := bal = 0
  userWitValid bal _ := bal ≤ 100
  floor_step h f := Nat.le_trans f.down h
  userWit_step f _ h := Nat.le_trans f.down h
  exitStep bal _ := ⟨0, ⟨Nat.zero_le bal⟩, ⟨⟨Nat.zero_le 100, rfl⟩⟩⟩

abbrev wordSingleCatOn : CompCatOn ((Ty.word (Sig := stdAlgSig) 64).denote) where
  Hom b₁ b₂ := PLift (b₂.toNat ≤ b₁.toNat)
  id _ := ⟨Nat.le_refl _⟩
  comp f g := ⟨Nat.le_trans g.down f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev wordSingleBridge : Bridge SinglePocketCat wordSingleCatOn.toCompCat where
  B := wordSingleCatOn.toCompCat
  abstractLeg := {
    mapState := fun w => w.toNat
    mapHom := fun f => ⟨f.down⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  concreteLeg := CompFunctor.id wordSingleCatOn.toCompCat

abbrev wordHonestEndpoint : FirstOrderSkewEndpoint SinglePocketCat (.word 64) .unit where
  catOn        := wordSingleCatOn
  impl         := SkewImpl.fromStraight wordSingleBridge
  measureCost  := 20
  wcetCeiling  := 4
  obsSlackWcet := 0
  witValid w _ := w.toNat ≤ 100
  wit_step f _ h := Nat.le_trans f.down h
  allowC       := noSlack wordSingleCatOn.toCompCat

abbrev wordRansomFactorEndpoint (modulusN : Nat) :
    FirstOrderSkewEndpoint SinglePocketCat (.word 64) (.prod (.word 8) (.word 8)) where
  catOn        := wordSingleCatOn
  impl         := SkewImpl.fromStraight wordSingleBridge
  measureCost  := 8
  wcetCeiling  := 2
  obsSlackWcet := 0
  witValid w pq := w.toNat ≤ 100 ∧ 1 < pq.1.toNat ∧ 1 < pq.2.toNat ∧ pq.1.toNat * pq.2.toNat = modulusN
  wit_step f _ h := ⟨Nat.le_trans f.down h.1, h.2⟩
  allowC       := noSlack wordSingleCatOn.toCompCat

abbrev wordUnrolledEndpoint : FirstOrderSkewEndpoint SinglePocketCat (.word 64) (.word 64) where
  catOn        := wordSingleCatOn
  impl         := SkewImpl.fromStraight wordSingleBridge
  measureCost  := 8
  wcetCeiling  := 2
  obsSlackWcet := 0
  witValid w _ := w.toNat ≤ 100
  wit_step f _ h := Nat.le_trans f.down h
  allowC       := noSlack wordSingleCatOn.toCompCat

/-- Loop state and result of the trial-division realizer: a candidate pair `(d, q)` of 8-bit words. -/
abbrev TrialPairTy : Ty stdAlgSig := .prod (.word 8) (.word 8)

/-- One step of trial division on the candidate pair `(d, q)`, testing divisibility by
multiplication: `d * q < N` advances the cofactor to `(d, q + 1)`, `N < d * q` rules the divisor
out and moves to `(d + 1, 2)`, and otherwise `d * q = N` and the step returns the factors. -/
@[expose] def trialDivStepTerm (modulusN : BitVec 8) :
    Term stdAlgSig [(.word 64, .pub), (.unit, .pub)] [⟨TrialPairTy, .lin, .pub⟩] 0 0
      (.sum TrialPairTy TrialPairTy) .pub :=
  let Φ₀ : List (Ty stdAlgSig × SecrecyLabel) := [(.word 64, .pub), (.unit, .pub)]
  let Φ₁ : List (Ty stdAlgSig × SecrecyLabel) := (TrialPairTy, .pub) :: Φ₀
  let W : Ty stdAlgSig := .word 8
  let z1 : List (BindEntry stdAlgSig) := [⟨TrialPairTy, .zero, .pub⟩]
  let u1 : UnusedCtx z1 := .cons rfl .nil
  let sp0 : SplitCtx z1 z1 z1 := .cons (by decide) (by decide) .nil
  let d3 : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨TrialPairTy, .zero, .pub⟩]
  let sp3 : SplitCtx d3 d3 d3 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide)
      (.cons (by decide) (by decide) .nil))
  let u3 : UnusedCtx d3 := .cons (by decide) (.cons (by decide) (.cons rfl .nil))
  let dVar : Expr stdAlgSig Φ₁ d3 W .pub :=
    .deltaVar (.here (by decide) rfl (.cons (by decide) (.cons rfl .nil)))
  let qVar : Expr stdAlgSig Φ₁ d3 W .pub :=
    .deltaVar (.there (by decide) (.here (by decide) rfl (.cons rfl .nil)))
  let prodDQ : Expr stdAlgSig Φ₁ d3 W .pub := .bvBin .mul sp3 dVar qVar
  let below : Expr stdAlgSig Φ₁ d3 .bool .pub := .bvUlt sp3 prodDQ (.litWord modulusN u3)
  let above : Expr stdAlgSig Φ₁ d3 .bool .pub := .bvUlt sp3 (.litWord modulusN u3) prodDQ
  let stepBody :
      Term stdAlgSig Φ₁ d3 0 0 (.sum TrialPairTy TrialPairTy) .pub :=
    .gammaMux sp3 below
      (.ret (Nat.le_refl 0)
        (.inl (.pair sp3 dVar (.bvBin .add sp3 qVar (.litWord 1#8 u3)))))
      (.gammaMux sp3 above
        (.ret (Nat.le_refl 0)
          (.inl (.pair sp3 (.bvBin .add sp3 dVar (.litWord 1#8 u3)) (.litWord 2#8 u3))))
        (.ret (Nat.le_refl 0) (.inr (.pair sp3 dVar qVar))))
  .letPhi (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil)))
    (.letPair .omega .omega (by decide) (by decide) sp0
      (.phiVar (sec := .pub) (.here rfl) u1) stepBody)

@[expose] def trialDivContTerm :
    Term stdAlgSig [(.word 64, .pub), (.unit, .pub)] [⟨.prod (.word 8) (.word 8), .lin, .pub⟩] 0 0
      (.prod (.word 8) (.word 8)) .pub :=
  .ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))

/-- Reified first-order `Term.thetaLoop` trial-division factorizer over 8-bit words in the exact
`realizerTerm` context `Φ = [(.word 64, .pub), (.unit, .pub)]`: starting at `(2, 2)` it searches
divisors `d = 2, 3, ...` and cofactors `q = 2, 3, ...` for `d * q = modulusN`. -/
@[expose] def trialDivTerm (fuel : Nat) (modulusN : BitVec 8) :
    Term stdAlgSig [(.word 64, .pub), (.unit, .pub)] [] 0 0 TrialPairTy .pub :=
  .thetaLoop (phaseStride := 0) fuel .nil
    (.pair .nil (.litWord 2#8 .nil) (.litWord 2#8 .nil))
    (trialDivStepTerm modulusN) trialDivContTerm

private abbrev TrialPhiCtx : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.word 64, .pub), (.unit, .pub)]

private def trialStepFn (φ : PhiEnv TrialPhiCtx)
    (acc : TrialPairTy.denote) (curSt : MachineState) :
    StepOutcome ((Ty.sum (Sig := stdAlgSig) TrialPairTy TrialPairTy).denote) × StepObs :=
  evalSem φ (.cons (mkEntryVal (ty := TrialPairTy) (sec := .pub) .lin acc) .nil) curSt
    (trialDivStepTerm 15#8)

private def trialContFn (φ : PhiEnv TrialPhiCtx)
    (doneVal : TrialPairTy.denote) (sDone : MachineState) :
    StepOutcome (TrialPairTy.denote) × StepObs :=
  evalSem φ (.cons (mkEntryVal (ty := TrialPairTy) (sec := .pub) .lin doneVal) .nil)
    sDone trialDivContTerm

private theorem trialStepFn_eq (φ : PhiEnv TrialPhiCtx) (d q : BitVec 8) (curSt : MachineState) :
    trialStepFn φ (d, q) curSt =
      let branchObs : StepObs := { Syntax.StepObs.empty with secretDepBranch := false }
      let (out, obs) :=
        if BitVec.ult (d * q) 15#8 then
          (StepOutcome.ok (Sum.inl (d, q + 1#8) :
            (Ty.sum (Sig := stdAlgSig) TrialPairTy TrialPairTy).denote) curSt,
           Syntax.StepObs.empty)
        else
          let (out2, obs2) :=
            if BitVec.ult 15#8 (d * q) then
              (StepOutcome.ok (Sum.inl (d + 1#8, 2#8) :
                (Ty.sum (Sig := stdAlgSig) TrialPairTy TrialPairTy).denote) curSt,
               Syntax.StepObs.empty)
            else
              (StepOutcome.ok (Sum.inr (d, q) :
                (Ty.sum (Sig := stdAlgSig) TrialPairTy TrialPairTy).denote) curSt,
               Syntax.StepObs.empty)
          (out2, Syntax.StepObs.append branchObs obs2)
      (out, Syntax.StepObs.append Syntax.StepObs.empty
        (Syntax.StepObs.append branchObs obs)) := rfl

private theorem runThetaLoop_trial_below (φ : PhiEnv TrialPhiCtx) (k : Nat) (d q : BitVec 8)
    (hBelow : BitVec.ult (d * q) 15#8 = true) (st : MachineState) :
    (runThetaLoop (trialStepFn φ) (trialContFn φ) (k + 1) (d, q) st).1 =
      (runThetaLoop (trialStepFn φ) (trialContFn φ) k (d, q + 1#8) st).1 := by
  dsimp only [runThetaLoop]
  rw [trialStepFn_eq φ d q st]
  dsimp only
  rw [ite_eq_left hBelow]

private theorem runThetaLoop_trial_above (φ : PhiEnv TrialPhiCtx) (k : Nat) (d q : BitVec 8)
    (hNotBelow : ¬ (BitVec.ult (d * q) 15#8 = true))
    (hAbove : BitVec.ult 15#8 (d * q) = true) (st : MachineState) :
    (runThetaLoop (trialStepFn φ) (trialContFn φ) (k + 1) (d, q) st).1 =
      (runThetaLoop (trialStepFn φ) (trialContFn φ) k (d + 1#8, 2#8) st).1 := by
  dsimp only [runThetaLoop]
  rw [trialStepFn_eq φ d q st]
  dsimp only
  rw [ite_eq_right hNotBelow, ite_eq_left hAbove]

private theorem runThetaLoop_trial_hit (φ : PhiEnv TrialPhiCtx) (k : Nat) (d q : BitVec 8)
    (hNotBelow : ¬ (BitVec.ult (d * q) 15#8 = true))
    (hNotAbove : ¬ (BitVec.ult 15#8 (d * q) = true)) (st : MachineState) :
    (runThetaLoop (trialStepFn φ) (trialContFn φ) (k + 1) (d, q) st).1 =
      .ok (d, q) st := by
  dsimp only [runThetaLoop]
  rw [trialStepFn_eq φ d q st]
  dsimp only
  rw [ite_eq_right hNotBelow, ite_eq_right hNotAbove]
  rfl

/-- **Composite Semiprime Trial-Division Ransom Rejection (`composite_trial_division_ransom_rejected`):**
`trialDivTerm fuel 15#8` is a genuine trial-division factorizer (its step tests `d * q` against
the modulus), and on the composite semiprime `N = 15 = 3 * 5`:
1. with `fuel = 11` it computes `.ok (3#8, 5#8)`, a valid witness of
   `wordRansomFactorEndpoint 15`, passes `isObsSilentTerm` and fits `maxAstNodes = 64`;
2. for every modulus its `wcetSteps` is `5 * fuel + 1`, so every `fuel ≥ 5` exceeds
   `realizeBudget = 24`: `checkReifiedSkewSyntax` returns `false` and
   `admitReifiedSkewRatchet?` rejects every candidate carrying such a header;
3. every `fuel` that fits the budget (`fuel ≤ 4`) traps with `.trapped .outOfFuel`.
The result is about this term and this modulus; it bounds one honest factoring loop by the
gate's step budget and is no statement about all realizers. -/
theorem composite_trial_division_ransom_rejected (st : MachineState) :
    let budgets : ReifiedSkewBudgets := ⟨4, 4, 24, 4, 64⟩
    let idTerm : Term stdAlgSig [(.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (sec := .pub) (.here rfl) .nil)
    let zeroExit :
        Term stdAlgSig [(.word 64, .pub), (.prod (.word 8) (.word 8), .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.litWord 0#64 .nil)
    let mkHdr (fuel : Nat) :
        ReifiedSkewCodeHeader (.word 64) (.word 64) (.word 64) .unit (.prod (.word 8) (.word 8)) :=
      let rTerm := trialDivTerm fuel 15#8
      { requiredDrop   := 12
        flushDigest    := termStructuralDigest idTerm
        migrateDigest  := termStructuralDigest idTerm
        realizerDigest := termStructuralDigest rTerm
        exitDigest     := termStructuralDigest zeroExit
        flushTerm      := idTerm
        migrateTerm    := idTerm
        realizerTerm   := rTerm
        exitTerm       := zeroExit }
    let φReal : PhiEnv [(.word (Sig := stdAlgSig) 64, .pub), (.unit, .pub)] :=
      .cons 50#64 (.cons () .nil)
    isObsSilentTerm (trialDivTerm 11 15#8) = true ∧
    termNodeCount (trialDivTerm 11 15#8) ≤ budgets.maxAstNodes ∧
    (evalSem φReal .nil st (trialDivTerm 11 15#8)).1 = .ok (3#8, 5#8) st ∧
    (wordRansomFactorEndpoint 15).witValid 50#64 (3#8, 5#8) ∧
    (∀ (fuel : Nat) (modulusN : BitVec 8),
      (dynamicCostProfile (trialDivTerm fuel modulusN)).wcetSteps = 5 * fuel + 1) ∧
    (∀ fuel : Nat, 5 ≤ fuel →
      checkReifiedSkewSyntax 20 4 0 8 2 0 budgets (mkHdr fuel) = false) ∧
    (∀ fuel : Nat, 5 ≤ fuel →
      ∀ cand : ReifiedSkewCandidate wordSinglePocketSpec
        wordHonestEndpoint (wordRansomFactorEndpoint 15) (.word 64),
      cand.header = mkHdr fuel →
      admitReifiedSkewRatchet? budgets cand = none) ∧
    (∀ fuel : Nat,
      (dynamicCostProfile (trialDivTerm fuel 15#8)).wcetSteps ≤ budgets.realizeBudget →
      (evalSem φReal .nil st (trialDivTerm fuel 15#8)).1 = .trapped .outOfFuel st) := by
  intro budgets idTerm zeroExit mkHdr φReal
  have hWcet : ∀ (fuel : Nat) (modulusN : BitVec 8),
      (dynamicCostProfile (trialDivTerm fuel modulusN)).wcetSteps = 5 * fuel + 1 := by
    intro fuel modulusN
    change fuel * 5 + 1 = 5 * fuel + 1
    omega
  have hEval11 : (evalSem φReal .nil st (trialDivTerm 11 15#8)).1 = .ok (3#8, 5#8) st := by
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 11 (2#8, 2#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 10 2#8 2#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 10 (2#8, 3#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 9 2#8 3#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 9 (2#8, 4#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 8 2#8 4#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 8 (2#8, 5#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 7 2#8 5#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 7 (2#8, 6#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 6 2#8 6#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 6 (2#8, 7#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 5 2#8 7#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 5 (2#8, 8#8) st).1 = _
    rw [runThetaLoop_trial_above φReal 4 2#8 8#8 (by decide) (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 4 (3#8, 2#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 3 3#8 2#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 3 (3#8, 3#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 2 3#8 3#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 2 (3#8, 4#8) st).1 = _
    rw [runThetaLoop_trial_below φReal 1 3#8 4#8 (by decide) st]
    change (runThetaLoop (trialStepFn φReal) (trialContFn φReal) 1 (3#8, 5#8) st).1 = _
    exact runThetaLoop_trial_hit φReal 0 3#8 5#8 (by decide) (by decide) st
  have hFalseFuel : ∀ fuel : Nat, 5 ≤ fuel →
      checkReifiedSkewSyntax 20 4 0 8 2 0 budgets (mkHdr fuel) = false := by
    intro fuel hGe
    apply checkReifiedSkewSyntax_false_of_realizeWcet
    dsimp only [mkHdr, budgets]
    rw [hWcet fuel 15#8]
    omega
  refine ⟨rfl, by decide, hEval11, ⟨by decide, by decide, by decide, by decide⟩, hWcet,
    hFalseFuel, ?_, ?_⟩
  · intro fuel hGe cand hHdr
    have hFalse : checkReifiedSkewSyntax 20 4 0 8 2 0 budgets cand.header = false := by
      rw [hHdr]
      exact hFalseFuel fuel hGe
    unfold admitReifiedSkewRatchet?
    dsimp only [wordHonestEndpoint, wordRansomFactorEndpoint]
    simp only [hFalse, Bool.false_eq_true, ↓reduceDIte]
  · intro fuel hFit
    rw [hWcet fuel 15#8] at hFit
    have hLe4 : fuel ≤ 4 := by dsimp only [budgets] at hFit; omega
    have hFrom : ∀ (k : Nat) (q : Nat), q ≥ 2 → q + k ≤ 7 →
        (runThetaLoop (trialStepFn φReal) (trialContFn φReal) k (2#8, BitVec.ofNat 8 q) st).1 =
          .trapped .outOfFuel st := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro q hq hqk
        have hBelowQ : BitVec.ult (2#8 * BitVec.ofNat 8 q) 15#8 = true := by
          match q with
          | 2 | 3 | 4 | 5 | 6 => decide
          | 0 | 1 => omega
          | _ + 7 => omega
        rw [runThetaLoop_trial_below φReal k 2#8 (BitVec.ofNat 8 q) hBelowQ st]
        have hNext : BitVec.ofNat 8 q + 1#8 = BitVec.ofNat 8 (q + 1) := by
          match q with
          | 2 | 3 | 4 | 5 | 6 => decide
          | 0 | 1 => omega
          | _ + 7 => omega
        rw [hNext]
        exact ih (q + 1) (by omega) (by omega)
    exact hFrom fuel 2 (by omega) (by omega)

/-- Unrolled `depth`-step expression chain embedded inside a single `.ret` (`wcetSteps = 1`!). -/
@[expose] def unrolledXorExpr :
    Nat → Expr stdAlgSig [(.word 64, .pub), (.unit, .pub)] [] (.word 64) .pub
  | 0 => .phiVar (sec := .pub) (.here rfl) .nil
  | n + 1 => .bvBin .bitXor .nil (unrolledXorExpr n) (.litWord 1#64 .nil)

@[expose] def unrolledXorRealizerTerm (depth : Nat) :
    Term stdAlgSig [(.word 64, .pub), (.unit, .pub)] [] 0 0 (.word 64) .pub :=
  .ret (Nat.le_refl 0) (unrolledXorExpr depth)

private theorem exprNodeCount_unrolledXorExpr :
    (depth : Nat) → exprNodeCount (unrolledXorExpr depth) = 2 * depth + 1
  | 0 => rfl
  | n + 1 => by
    change 1 + exprNodeCount (unrolledXorExpr n) + 1 = 2 * (n + 1) + 1
    rw [exprNodeCount_unrolledXorExpr n]
    omega

/-- **Unrolled `Expr`-Tree Ransom Rejection (`unrolled_expr_tree_ransom_rejected`):**
Even though `.ret _ (unrolledXorExpr depth)` has **`wcetSteps = 1 ≤ realizeBudget`** and
`isObsSilentTerm = true` for *every* `depth`, its full AST node count is `2 * depth + 2`, so every
`depth` with `maxAstNodes < 2 * depth + 2` (e.g. `depth = 32` under `maxAstNodes = 64`) is
syntactically rejected (`checkReifiedSkewSyntax = false`, `admitReifiedSkewRatchet? = none`)! -/
theorem unrolled_expr_tree_ransom_rejected :
    let budgets : ReifiedSkewBudgets := ⟨4, 4, 24, 4, 64⟩
    let idTerm : Term stdAlgSig [(.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (sec := .pub) (.here rfl) .nil)
    let zeroExit :
        Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.litWord 0#64 .nil)
    let mkHdr (depth : Nat) :
        ReifiedSkewCodeHeader (.word 64) (.word 64) (.word 64) .unit (.word 64) :=
      let rTerm := unrolledXorRealizerTerm depth
      { requiredDrop   := 12
        flushDigest    := termStructuralDigest idTerm
        migrateDigest  := termStructuralDigest idTerm
        realizerDigest := termStructuralDigest rTerm
        exitDigest     := termStructuralDigest zeroExit
        flushTerm      := idTerm
        migrateTerm    := idTerm
        realizerTerm   := rTerm
        exitTerm       := zeroExit }
    (∀ depth : Nat, isObsSilentTerm (unrolledXorRealizerTerm depth) = true) ∧
    (∀ depth : Nat, (dynamicCostProfile (unrolledXorRealizerTerm depth)).wcetSteps = 1) ∧
    (∀ depth : Nat, termNodeCount (unrolledXorRealizerTerm depth) = 2 * depth + 2) ∧
    (∀ depth : Nat, 32 ≤ depth →
      checkReifiedSkewSyntax 20 4 0 8 2 0 budgets (mkHdr depth) = false) ∧
    (∀ cand : ReifiedSkewCandidate wordSinglePocketSpec
        wordHonestEndpoint wordUnrolledEndpoint (.word 64),
      cand.header = mkHdr 32 →
      admitReifiedSkewRatchet? budgets cand = none) := by
  intro budgets idTerm zeroExit mkHdr
  have hNodes : ∀ depth : Nat, termNodeCount (unrolledXorRealizerTerm depth) = 2 * depth + 2 := by
    intro depth
    change 1 + exprNodeCount (unrolledXorExpr depth) = 2 * depth + 2
    rw [exprNodeCount_unrolledXorExpr depth]
    omega
  have hFalseDepth : ∀ depth : Nat, 32 ≤ depth →
      checkReifiedSkewSyntax 20 4 0 8 2 0 budgets (mkHdr depth) = false := by
    intro depth hGe32
    apply checkReifiedSkewSyntax_false_of_realizeNodes
    dsimp only [mkHdr, budgets]
    rw [hNodes depth]
    omega
  refine ⟨fun _ => rfl, fun _ => rfl, hNodes, hFalseDepth, ?_⟩
  · intro cand hHdr
    have hFalse : checkReifiedSkewSyntax 20 4 0 8 2 0 budgets cand.header = false := by
      rw [hHdr]
      exact hFalseDepth 32 (by omega)
    unfold admitReifiedSkewRatchet?
    dsimp only [wordHonestEndpoint, wordUnrolledEndpoint]
    simp only [hFalse, Bool.false_eq_true, ↓reduceDIte]

/-! ### 7.2 Coupled `installReifiedSkewLiveSlot` Composing `flushTerm ≫ migrateTerm` Into `SoonSlotCell` -/

/-- Weaken a single-parameter `Term Sig [x] [] pIn pOut ty sec` beneath an arbitrary ambient
context tail `rest` (`[x] ↦ x :: rest`), preserving exact `costDynamicWcet`. -/
@[expose] def weakenPhiSingleToRest {Sig : AlgSig} {x : Ty Sig × SecrecyLabel}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    (rest : List (Ty Sig × SecrecyLabel)) →
    Term Sig [x] [] pIn pOut ty sec →
    Term Sig (x :: rest) [] pIn pOut ty sec
  | [], t => t
  | h :: tl, t => weakenPhiTermAt [x] h (weakenPhiSingleToRest tl t)

theorem costDynamicWcet_weakenPhiSingleToRest {Sig : AlgSig} {x : Ty Sig × SecrecyLabel}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (rest : List (Ty Sig × SecrecyLabel)) (t : Term Sig [x] [] pIn pOut ty sec) :
    costDynamicWcet (weakenPhiSingleToRest rest t) = costDynamicWcet t := by
  induction rest with
  | nil => rfl
  | cons h tl ih =>
    dsimp only [weakenPhiSingleToRest]
    rw [costDynamicWcet_weakenPhiTermAt h [x] (weakenPhiSingleToRest tl t), ih]

/-- First-order continuation migration coupled directly to `cert.header.flushTerm` and
`cert.header.migrateTerm` + `newWords : NewStateTy.denote` (requiring zero `Expr` product
destructors!):
1. Checks `costDynamicWcet pullPayload + costDynamicWcet r.resumeTerm +
   costDynamicWcet flushTerm + costDynamicWcet migrateTerm ≤ r.continuationBudget`;
2. Composes `pullPayload ≫ r.resumeTerm ≫ flushTerm ≫ migrateTerm` via `Term.letPhi`;
3. Binds `abortState := newWords` directly into the migrated `DelimitedResumption`! -/
@[expose] def migrateSkewResumption
    {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {OldStateTy FlushedTy NewStateTy oldPayTy newPayTy : Ty stdAlgSig}
    (pullPayload : Term stdAlgSig ((newPayTy, .pub) :: Φ) [] 0 0 oldPayTy .pub)
    (flushTerm : Term stdAlgSig [(OldStateTy, .pub)] [] 0 0 FlushedTy .pub)
    (migrateTerm : Term stdAlgSig [(FlushedTy, .pub)] [] 0 0 NewStateTy .pub)
    (newWords : NewStateTy.denote)
    (r : DelimitedResumption stdAlgSig Φ 0 0 OldStateTy oldPayTy) :
    Option (DelimitedResumption stdAlgSig Φ 0 0 NewStateTy newPayTy) :=
  if decide (costDynamicWcet pullPayload + costDynamicWcet r.resumeTerm +
      costDynamicWcet flushTerm + costDynamicWcet migrateTerm ≤ r.continuationBudget) then
    let rWeak := weakenPhiTermAt [(oldPayTy, .pub)] (newPayTy, .pub) r.resumeTerm
    let flushWeak :=
      weakenPhiSingleToRest ((oldPayTy, .pub) :: (newPayTy, .pub) :: Φ) flushTerm
    let migWeak :=
      weakenPhiSingleToRest
        ((OldStateTy, .pub) :: (oldPayTy, .pub) :: (newPayTy, .pub) :: Φ)
        migrateTerm
    some
      { slotIdx            := r.slotIdx
        gen                := r.gen
        ownerBank          := r.ownerBank
        ownerGeneration    := r.ownerGeneration
        continuationBudget := r.continuationBudget
        hasDmaInFlight     := r.hasDmaInFlight
        pReleased          := r.pReleased
        pHeld              := r.pHeld
        resumeTerm         := .letPhi .nil pullPayload (.letPhi .nil rWeak (.letPhi .nil flushWeak migWeak))
        abortState         := newWords }
  else
    none

/-- A successful `migrateSkewResumption` binds `abortState` to the new words, keeps the grade,
slot index, generation, owner, DMA flag, both views and the continuation budget of the parked
resumption, and the composed continuation `pullPayload ≫ r.resumeTerm ≫ flushTerm ≫ migrateTerm`
fits that unchanged budget. The step count of the continuation itself grows by the three added
terms. -/
theorem migrateSkewResumption_preserves_grade_and_fits_budget
    {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {OldStateTy FlushedTy NewStateTy oldPayTy newPayTy : Ty stdAlgSig}
    (pullPayload : Term stdAlgSig ((newPayTy, .pub) :: Φ) [] 0 0 oldPayTy .pub)
    (flushTerm : Term stdAlgSig [(OldStateTy, .pub)] [] 0 0 FlushedTy .pub)
    (migrateTerm : Term stdAlgSig [(FlushedTy, .pub)] [] 0 0 NewStateTy .pub)
    (newWords : NewStateTy.denote)
    (r : DelimitedResumption stdAlgSig Φ 0 0 OldStateTy oldPayTy)
    (next : DelimitedResumption stdAlgSig Φ 0 0 NewStateTy newPayTy)
    (ok : migrateSkewResumption pullPayload flushTerm migrateTerm newWords r = some next) :
    next.abortState = newWords ∧
    resumptionGrade next.pHeld = resumptionGrade r.pHeld ∧
    next.slotIdx = r.slotIdx ∧ next.gen = r.gen ∧
    next.ownerBank = r.ownerBank ∧ next.ownerGeneration = r.ownerGeneration ∧
    next.hasDmaInFlight = r.hasDmaInFlight ∧
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    next.continuationBudget = r.continuationBudget ∧
    (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget := by
  unfold migrateSkewResumption at ok
  split at ok
  · rename_i hFit
    have hBound :
        costDynamicWcet pullPayload + costDynamicWcet r.resumeTerm +
        costDynamicWcet flushTerm + costDynamicWcet migrateTerm ≤ r.continuationBudget :=
      of_decide_eq_true hFit
    injection ok with hEq
    subst hEq
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [dynamicCostProfile, costDynamicWcet]
    rw [costDynamicWcet_weakenPhiTermAt (newPayTy, .pub) [(oldPayTy, .pub)] r.resumeTerm,
        costDynamicWcet_weakenPhiSingleToRest ((oldPayTy, .pub) :: (newPayTy, .pub) :: Φ) flushTerm,
        costDynamicWcet_weakenPhiSingleToRest
          ((OldStateTy, .pub) :: (oldPayTy, .pub) :: (newPayTy, .pub) :: Φ) migrateTerm]
    omega
  · cases ok

/-- Coupled result of installing a `ReifiedSkewRatchetCert` upgrade onto a live parked `SoonSlotCell`:
binds `migratedWords : NewStateTy.denote` directly into `next.abortState = migratedWords` and
composes `flushTerm ≫ migrateTerm` into `next.resumeTerm`! -/
structure InstalledReifiedSkewSlot
    {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (NewStateTy newPayTy : Ty stdAlgSig) where
  migratedWords : NewStateTy.denote
  postState     : MachineState
  slot          : SoonSlotCell stdAlgSig Φ 0 0 NewStateTy newPayTy

@[expose] def installReifiedSkewLiveSlot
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
    (cOld : OldStateTy.denote) (st : MachineState) :
    Option (InstalledReifiedSkewSlot (Φ := Φ) NewStateTy newPayTy) :=
  match slot.pending, slot.deferred with
  | some r, none =>
    if slotInFlightAt slot.lease r.gen = true ∧ slot.lease.needsDrainFence = r.hasDmaInFlight ∧
       r.slotIdx = idx ∧ r.gen = gen ∧
       isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
       SchedCtxWellFormed slot.schedule ∧ 0 < r.continuationBudget ∧
       r.continuationBudget ≤ slot.schedule.budgetB then
      match (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).1 with
      | .trapped _ _ => none
      | .ok newWords st' =>
        (migrateSkewResumption pullPayload cert.header.flushTerm cert.header.migrateTerm
          newWords r).map fun next =>
          ⟨newWords, st', next.liveSlot slot.schedule slot.lastRun⟩
    else none
  | _, _ => none

/-- Atomic syntactic admission + live-slot skew migration (`admitReifiedSkewRatchet?` ≫ `installReifiedSkewLiveSlot`). -/
@[expose] def admitAndInstallReifiedSkewLiveSlot
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (cand : ReifiedSkewCandidate spec E_old E_new FlushedTy)
    {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {oldPayTy newPayTy : Ty stdAlgSig}
    (pullPayload : Term stdAlgSig ((newPayTy, .pub) :: Φ) [] 0 0 oldPayTy .pub)
    (banks : SpaceBankTable) (idx gen : Nat)
    (slot : SoonSlotCell stdAlgSig Φ 0 0 OldStateTy oldPayTy)
    (cOld : OldStateTy.denote) (st : MachineState) :
    Option (InstalledReifiedSkewSlot (Φ := Φ) NewStateTy newPayTy) :=
  (admitReifiedSkewRatchet? budgets cand).bind fun cert =>
    installReifiedSkewLiveSlot cert pullPayload banks idx gen slot cOld st

theorem installReifiedSkewLiveSlot_couples_state_and_leases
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
    (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).1 =
      .ok out.migratedWords out.postState ∧
    StepObsSilent (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).2 ∧
    E_new.measureCost < E_old.measureCost ∧
    slot.deferred = none ∧ out.slot.deferred = none ∧
    out.slot.schedule = slot.schedule ∧ out.slot.lastRun = slot.lastRun ∧
    ∃ r next,
      slot.pending = some r ∧
      migrateSkewResumption pullPayload cert.header.flushTerm cert.header.migrateTerm
        out.migratedWords r = some next ∧
      out.slot = next.liveSlot slot.schedule slot.lastRun ∧
      next.abortState = out.migratedWords ∧
      slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ ∧
      r.slotIdx = idx ∧ r.gen = gen ∧
      isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
      next.slotIdx = r.slotIdx ∧ next.gen = r.gen ∧
      next.ownerBank = r.ownerBank ∧ next.ownerGeneration = r.ownerGeneration ∧
      next.continuationBudget = r.continuationBudget ∧
      next.hasDmaInFlight = r.hasDmaInFlight ∧
      next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
      resumptionGrade next.pHeld = resumptionGrade r.pHeld ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget ∧
      next.continuationBudget ≤ out.slot.schedule.budgetB := by
  have hSyn := cert.syntax_ok
  unfold checkReifiedSkewSyntax at hSyn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSyn
  rcases hSyn with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDropPos, hCostLe⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hFlSil⟩, hMgSil⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hSilMig :
      StepObsSilent (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).2 := by
    dsimp only [execDirectWordMigration]
    have h1 := isObsSilentTerm_sound cert.header.flushTerm hFlSil (.cons cOld .nil) .nil st
    cases hOut : evalSem (.cons cOld .nil) .nil st cert.header.flushTerm with
    | mk o obs₁ =>
      rw [hOut] at h1
      cases o with
      | trapped _ _ => exact h1
      | ok fl st₁ =>
        exact silent_of_append h1
          (isObsSilentTerm_sound cert.header.migrateTerm hMgSil (.cons fl .nil) .nil st₁)
  unfold installReifiedSkewLiveSlot at ok
  split at ok
  · rename_i r pending noDef
    split at ok
    · rename_i ready
      obtain ⟨active, dma, atIdx, atGen, owner, _, _, budgetLe⟩ := ready
      have hLease : slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ := by
        rw [← atGen]
        generalize slot.lease = l at active dma ⊢
        cases l with
        | mk flag state =>
          cases state <;> simp only [slotInFlightAt, Bool.false_eq_true, beq_iff_eq] at active
          simp only [active, ← dma]
      cases hExec : (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).1 with
      | trapped _ _ =>
        rw [hExec] at ok
        cases ok
      | ok newWords st' =>
        rw [hExec] at ok
        obtain ⟨next, hMig, hOutEq⟩ := Option.map_eq_some_iff.mp ok
        subst hOutEq
        have hProps := migrateSkewResumption_preserves_grade_and_fits_budget
          pullPayload cert.header.flushTerm cert.header.migrateTerm newWords r next hMig
        rcases hProps with
          ⟨hAb, hGr, hIdx, hGn, hBk, hBkG, hDma, hHeld, hRel, hBudEq, hWcetLe⟩
        exact ⟨rfl, hSilMig, by omega, noDef, rfl, rfl, rfl, r, next, pending, hMig, rfl,
          hAb, hLease, atIdx, atGen, owner, hIdx, hGn, hBk, hBkG, hBudEq, hDma, hHeld, hRel,
          hGr, hWcetLe, hBudEq.symm ▸ budgetLe⟩
    · cases ok
  · cases ok

/-! ### 7.3 Closure-Free Cross-Layout Direct Migration + Direct Unilateral Exit Witness
(`BoxedWordsTy` ↝ `PackedSoaWordsTy` + `execDirectReifiedExit`) -/

/-- First-order 5-word concrete `C_old` type `((p0, p1), ((w0, w1), pendingDelta0))`. -/
abbrev BoxedWordsTy : Ty stdAlgSig :=
  .prod (.prod (.word 64) (.word 64)) (.prod (.prod (.word 64) (.word 64)) (.word 64))

/-- Flushed `C_old` 4-word tuple `((p0_flushed, p1), (w0, w1))`. -/
abbrev FlushedQuadTy : Ty stdAlgSig :=
  .prod (.prod (.word 64) (.word 64)) (.prod (.word 64) (.word 64))

/-- Packed `C_new` 2-word SoA layout `(packedPockets0x200, packedWithdrawn0x208)`. -/
abbrev PackedSoaWordsTy : Ty stdAlgSig :=
  .prod (.word 64) (.word 64)

/-- First-order 2-holder pocket contract with `UserWitTy = .word 32` (`0` `A.State` runtime arguments!). -/
abbrev wordPocketVaultSpec : FirstOrderFloorSpec PocketVaultCat (.word 32) where
  FloorInv s := twoPocketSum s = 100
  ExitTarget s := s.pocket0 = 0
  userWitValid s claim32 := claim32.toNat ≤ s.pocket0 + s.withdrawn0 ∧ twoPocketSum s = 100
  floor_step h f := f.down.1.trans h
  userWit_step f _ h := ⟨Nat.le_trans h.1 f.down.2.1, f.down.1.trans h.2⟩
  exitStep := pocketVaultSpec.exitStep

@[expose] def wordBoxedToAbstract (w : BoxedWordsTy.denote) : TwoPocketAbstract where
  pocket0    := w.1.1.toNat + w.2.2.toNat
  pocket1    := w.1.2.toNat
  withdrawn0 := w.2.1.1.toNat
  withdrawn1 := w.2.1.2.toNat

abbrev wordBoxedCatOn : CompCatOn BoxedWordsTy.denote where
  Hom x y := PocketVaultCat.Hom (wordBoxedToAbstract x) (wordBoxedToAbstract y)
  id x := PocketVaultCat.id (wordBoxedToAbstract x)
  comp f g := PocketVaultCat.comp f g
  id_comp f := PocketVaultCat.id_comp f
  comp_id f := PocketVaultCat.comp_id f
  assoc f g h := PocketVaultCat.assoc f g h

abbrev wordBoxedBridge : Bridge PocketVaultCat wordBoxedCatOn.toCompCat where
  B := wordBoxedCatOn.toCompCat
  abstractLeg := {
    mapState := wordBoxedToAbstract
    mapHom := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  concreteLeg := CompFunctor.id wordBoxedCatOn.toCompCat

/-- Bounded 2-pocket states fitting in 32-bit SoA lanes (`sum = 100 ⟹ all ≤ 100`). -/
abbrev BoundedTwoPocket :=
  { a : TwoPocketAbstract // a.pocket0 ≤ 100 ∧ a.pocket1 ≤ 100 ∧ a.withdrawn0 ≤ 100 ∧ a.withdrawn1 ≤ 100 }

@[expose] def encodeWordBoxed (a : BoundedTwoPocket) : BoxedWordsTy.denote :=
  ((BitVec.ofNat 64 a.1.pocket0, BitVec.ofNat 64 a.1.pocket1),
   ((BitVec.ofNat 64 a.1.withdrawn0, BitVec.ofNat 64 a.1.withdrawn1), 0#64))

abbrev wordBoxedSkew : SkewImpl PocketVaultCat wordBoxedCatOn.toCompCat where
  bridge := wordBoxedBridge
  RealizationPoint := BoundedTwoPocket
  ObservationPoint := BoundedTwoPocket
  realizeAt := encodeWordBoxed
  observeAt := encodeWordBoxed

abbrev wordBoxedOldEndpoint : FirstOrderSkewEndpoint PocketVaultCat BoxedWordsTy (.word 32) where
  catOn        := wordBoxedCatOn
  impl         := wordBoxedSkew
  measureCost  := 24
  wcetCeiling  := 8
  obsSlackWcet := 1
  witValid w c := wordPocketVaultSpec.userWitValid (wordBoxedToAbstract w) c
  wit_step f c h := wordPocketVaultSpec.userWit_step f c h
  allowC       := anySlack wordBoxedCatOn.toCompCat

@[expose] def wordSoaToAbstract (p : PackedSoaWordsTy.denote) : TwoPocketAbstract where
  pocket0    := unpackLo32 p.1
  pocket1    := unpackHi32 p.1
  withdrawn0 := unpackLo32 p.2
  withdrawn1 := unpackHi32 p.2

@[expose] def encodeWordSoa (a : BoundedTwoPocket) : PackedSoaWordsTy.denote :=
  (packPair32 a.1.pocket0 a.1.pocket1, packPair32 a.1.withdrawn0 a.1.withdrawn1)

private theorem wordSoaToAbstract_encodeWordSoa (a : BoundedTwoPocket) :
    wordSoaToAbstract (encodeWordSoa a) = a.1 := by
  rcases a with ⟨⟨p0, p1, w0, w1⟩, hp0, hp1, hw0, hw1⟩
  obtain ⟨hL1, hH1⟩ := unpack_packPair32_small p0 p1 hp0 hp1
  obtain ⟨hL2, hH2⟩ := unpack_packPair32_small w0 w1 hw0 hw1
  unfold wordSoaToAbstract encodeWordSoa
  dsimp only at hL1 hH1 hL2 hH2 ⊢
  rw [hL1, hH1, hL2, hH2]

abbrev wordSoaCatOn : CompCatOn PackedSoaWordsTy.denote where
  Hom x y := PocketVaultCat.Hom (wordSoaToAbstract x) (wordSoaToAbstract y)
  id x := PocketVaultCat.id (wordSoaToAbstract x)
  comp f g := PocketVaultCat.comp f g
  id_comp f := PocketVaultCat.id_comp f
  comp_id f := PocketVaultCat.comp_id f
  assoc f g h := PocketVaultCat.assoc f g h

abbrev wordSoaBridge : Bridge PocketVaultCat wordSoaCatOn.toCompCat where
  B := wordSoaCatOn.toCompCat
  abstractLeg := {
    mapState := wordSoaToAbstract
    mapHom := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  concreteLeg := CompFunctor.id wordSoaCatOn.toCompCat

abbrev wordPackedSoaSkew : SkewImpl PocketVaultCat wordSoaCatOn.toCompCat where
  bridge := wordSoaBridge
  RealizationPoint := BoundedTwoPocket
  ObservationPoint := BoundedTwoPocket
  realizeAt := encodeWordSoa
  observeAt := encodeWordSoa

abbrev wordPackedSoaNewEndpoint :
    FirstOrderSkewEndpoint PocketVaultCat PackedSoaWordsTy (.word 32) where
  catOn        := wordSoaCatOn
  impl         := wordPackedSoaSkew
  measureCost  := 10
  wcetCeiling  := 4
  obsSlackWcet := 0
  witValid p c := wordPocketVaultSpec.userWitValid (wordSoaToAbstract p) c
  wit_step f c h := wordPocketVaultSpec.userWit_step f c h
  allowC       := noSlack wordSoaCatOn.toCompCat

/-- Reified first-order flush term (`[(BoxedWordsTy, .pub)] → FlushedQuadTy`,
`wcetSteps = 4`, `termNodeCount = 14 ≤ 64`, `isObsSilentTerm = true`):
unpacks `((p0, p1), ((w0, w1), pend))` and folds `p0 + pend` with `StepObs.empty`. -/
@[expose] def reifiedBoxedFlushTerm :
    Term stdAlgSig [(BoxedWordsTy, .pub)] [] 0 0 FlushedQuadTy .pub :=
  let W : Ty stdAlgSig := .word 64
  let PW : Ty stdAlgSig := .prod W W
  let PWW : Ty stdAlgSig := .prod PW W
  let d1 : List (BindEntry stdAlgSig) := [⟨PW, .omega, .pub⟩, ⟨PWW, .omega, .pub⟩]
  let d1L : List (BindEntry stdAlgSig) := [⟨PW, .omega, .pub⟩, ⟨PWW, .zero, .pub⟩]
  let d1R : List (BindEntry stdAlgSig) := [⟨PW, .zero, .pub⟩, ⟨PWW, .omega, .pub⟩]
  let sp1 : SplitCtx d1L d1R d1 := .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)
  let d2 : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PWW, .omega, .pub⟩]
  let d2L : List (BindEntry stdAlgSig) :=
    [⟨W, .zero, .pub⟩, ⟨W, .zero, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PWW, .omega, .pub⟩]
  let d2R : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PWW, .zero, .pub⟩]
  let sp2 : SplitCtx d2L d2R d2 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide)
      (.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)))
  let d3 : List (BindEntry stdAlgSig) :=
    [⟨PW, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩,
     ⟨PW, .zero, .pub⟩, ⟨PWW, .zero, .pub⟩]
  let sp3 : SplitCtx d3 d3 d3 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide)
      (.cons (by decide) (by decide) (.cons (by decide) (by decide)
        (.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)))))
  let uTail2 : UnusedCtx [⟨PW, .zero, .pub⟩, ⟨PWW, .zero, .pub⟩] := .cons rfl (.cons rfl .nil)
  let wPairVar : Expr stdAlgSig [(BoxedWordsTy, .pub)] d3 PW .pub :=
    .deltaVar (.here (by decide) rfl
      (.cons (by decide) (.cons (by decide) (.cons (by decide) uTail2))))
  let pendVar : Expr stdAlgSig [(BoxedWordsTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.here (by decide) rfl
      (.cons (by decide) (.cons (by decide) uTail2))))
  let p0Var : Expr stdAlgSig [(BoxedWordsTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.there (by decide) (.here (by decide) rfl
      (.cons (by decide) uTail2))))
  let p1Var : Expr stdAlgSig [(BoxedWordsTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.there (by decide) (.there (by decide)
      (.here (by decide) rfl uTail2))))
  .letPair .omega .omega (by decide) (by decide) .nil
    (.phiVar (sec := .pub) (.here rfl) .nil)
    (.letPair .omega .omega (by decide) (by decide) sp1
      (.deltaVar (.here (by decide) rfl (.cons rfl .nil)))
      (.letPair .omega .omega (by decide) (by decide) sp2
        (.deltaVar (.there rfl (.there rfl (.there rfl (.here (by decide) rfl .nil)))))
        (.ret (Nat.le_refl 0)
          (.pair sp3 (.pair sp3 (.bvBin .add sp3 p0Var pendVar) p1Var) wPairVar))))

/-- Reified first-order direct migrator `FlushedQuadTy → PackedSoaWordsTy` (`wcetSteps = 4`,
`termNodeCount = 17 ≤ 64`, `isObsSilentTerm = true`): packs `(0x100000000 * p1 + p0, 0x100000000 * w1 + w0)`
directly in 64-bit word arithmetic; the term mentions no `TwoPocketAbstract` value. -/
@[expose] def reifiedBoxedToSoaMigrateTerm :
    Term stdAlgSig [(FlushedQuadTy, .pub)] [] 0 0 PackedSoaWordsTy .pub :=
  let W : Ty stdAlgSig := .word 64
  let PW : Ty stdAlgSig := .prod W W
  let d1 : List (BindEntry stdAlgSig) := [⟨PW, .omega, .pub⟩, ⟨PW, .omega, .pub⟩]
  let d1L : List (BindEntry stdAlgSig) := [⟨PW, .omega, .pub⟩, ⟨PW, .zero, .pub⟩]
  let d1R : List (BindEntry stdAlgSig) := [⟨PW, .zero, .pub⟩, ⟨PW, .omega, .pub⟩]
  let sp1 : SplitCtx d1L d1R d1 := .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)
  let d2 : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PW, .omega, .pub⟩]
  let d2L : List (BindEntry stdAlgSig) :=
    [⟨W, .zero, .pub⟩, ⟨W, .zero, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PW, .omega, .pub⟩]
  let d2R : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨PW, .zero, .pub⟩, ⟨PW, .zero, .pub⟩]
  let sp2 : SplitCtx d2L d2R d2 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide)
      (.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)))
  let d3 : List (BindEntry stdAlgSig) :=
    [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩,
     ⟨PW, .zero, .pub⟩, ⟨PW, .zero, .pub⟩]
  let sp3 : SplitCtx d3 d3 d3 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide)
      (.cons (by decide) (by decide) (.cons (by decide) (by decide)
        (.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)))))
  let u3 : UnusedCtx d3 :=
    .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
      (.cons rfl (.cons rfl .nil)))))
  let uTail2 : UnusedCtx [⟨PW, .zero, .pub⟩, ⟨PW, .zero, .pub⟩] := .cons rfl (.cons rfl .nil)
  let w0Var : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .deltaVar (.here (by decide) rfl
      (.cons (by decide) (.cons (by decide) (.cons (by decide) uTail2))))
  let w1Var : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.here (by decide) rfl
      (.cons (by decide) (.cons (by decide) uTail2))))
  let p0Var : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.there (by decide) (.here (by decide) rfl
      (.cons (by decide) uTail2))))
  let p1Var : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .deltaVar (.there (by decide) (.there (by decide) (.there (by decide)
      (.here (by decide) rfl uTail2))))
  let shift32 : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .litWord 0x100000000#64 u3
  let packedP : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .bvBin .add sp3 (.bvBin .mul sp3 shift32 p1Var) p0Var
  let packedW : Expr stdAlgSig [(FlushedQuadTy, .pub)] d3 W .pub :=
    .bvBin .add sp3 (.bvBin .mul sp3 shift32 w1Var) w0Var
  .letPair .omega .omega (by decide) (by decide) .nil
    (.phiVar (sec := .pub) (.here rfl) .nil)
    (.letPair .omega .omega (by decide) (by decide) sp1
      (.deltaVar (.here (by decide) rfl (.cons rfl .nil)))
      (.letPair .omega .omega (by decide) (by decide) sp2
        (.deltaVar (.there rfl (.there rfl (.there rfl (.here (by decide) rfl .nil)))))
        (.ret (Nat.le_refl 0) (.pair sp3 packedP packedW))))

/-- Reified `O(1)` witness realizer (`[(PackedSoaWordsTy, .pub), (.word 32, .pub)] → .word 32`,
`wcetSteps = 1`, `termNodeCount = 2 ≤ 64`, `isObsSilentTerm = true`). -/
@[expose] def reifiedSoaRealizerTerm :
    Term stdAlgSig [(PackedSoaWordsTy, .pub), (.word 32, .pub)] [] 0 0 (.word 32) .pub :=
  .ret (Nat.le_refl 0) (.phiVar (sec := .pub) (.there (.here rfl)) .nil)

/-- Reified first-order unilateral holder-0 pocket exit term on packed SoA words
(`[(PackedSoaWordsTy, .pub), (.word 32, .pub)] → PackedSoaWordsTy`,
`wcetSteps = 2`, `termNodeCount = 13 ≤ 64`, `isObsSilentTerm = true`):
extracts `p0 := packedP &&& 0xffffffff#64`, clears holder 0's pocket (`packedP - p0`), and credits
`packedW + p0` while preserving holder 1's upper 32-bit lanes! -/
@[expose] def reifiedSoaExitTerm :
    Term stdAlgSig [(PackedSoaWordsTy, .pub), (.word 32, .pub)] [] 0 0 PackedSoaWordsTy .pub :=
  let Φ_ex : List (Ty stdAlgSig × SecrecyLabel) := [(PackedSoaWordsTy, .pub), (.word 32, .pub)]
  let W : Ty stdAlgSig := .word 64
  let d1 : List (BindEntry stdAlgSig) := [⟨W, .omega, .pub⟩, ⟨W, .omega, .pub⟩]
  let sp1 : SplitCtx d1 d1 d1 :=
    .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)
  let u1 : UnusedCtx d1 := .cons (by decide) (.cons (by decide) .nil)
  let packedPVar : Expr stdAlgSig Φ_ex d1 W .pub :=
    .deltaVar (.here (by decide) rfl (.cons (by decide) .nil))
  let packedWVar : Expr stdAlgSig Φ_ex d1 W .pub :=
    .deltaVar (.there (by decide) (.here (by decide) rfl .nil))
  let p0Expr : Expr stdAlgSig Φ_ex d1 W .pub :=
    .bvBin .bitAnd sp1 packedPVar (.litWord 0x00000000ffffffff#64 u1)
  let exitedP : Expr stdAlgSig Φ_ex d1 W .pub := .bvBin .sub sp1 packedPVar p0Expr
  let exitedW : Expr stdAlgSig Φ_ex d1 W .pub := .bvBin .add sp1 packedWVar p0Expr
  .letPair .omega .omega (by decide) (by decide) .nil
    (.phiVar (sec := .pub) (.here rfl) .nil)
    (.ret (Nat.le_refl 0) (.pair sp1 exitedP exitedW))

private theorem eval_reifiedBoxedFlushTerm
    (p0 p1 w0 w1 pend : BitVec 64) (st : MachineState) :
    evalSem (PhiEnv.cons (ty := BoxedWordsTy) (sec := .pub) ((p0, p1), ((w0, w1), pend)) .nil)
      .nil st reifiedBoxedFlushTerm =
      (.ok ((p0 + pend, p1), (w0, w1)) st, Syntax.StepObs.empty) := rfl

private theorem eval_reifiedBoxedToSoaMigrateTerm
    (fp0 p1 w0 w1 : BitVec 64) (st : MachineState) :
    evalSem (PhiEnv.cons (ty := FlushedQuadTy) (sec := .pub) ((fp0, p1), (w0, w1)) .nil)
      .nil st reifiedBoxedToSoaMigrateTerm =
      (.ok (0x100000000#64 * p1 + fp0, 0x100000000#64 * w1 + w0) st, Syntax.StepObs.empty) := rfl

private theorem eval_reifiedSoaRealizerTerm
    (packedP packedW : BitVec 64) (wit : BitVec 32) (st : MachineState) :
    evalSem
      (PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub) (packedP, packedW)
        (PhiEnv.cons (ty := .word 32) (sec := .pub) wit .nil))
      .nil st reifiedSoaRealizerTerm =
      (.ok wit st, Syntax.StepObs.empty) := rfl

private theorem eval_reifiedSoaExitTerm_raw
    (packedP packedW : BitVec 64) (wit : BitVec 32) (st : MachineState) :
    evalSem
      (PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub) (packedP, packedW)
        (PhiEnv.cons (ty := .word 32) (sec := .pub) wit .nil))
      .nil st reifiedSoaExitTerm =
      (.ok (packedP - Aurora.Prelude.boundedAnd packedP 0x00000000ffffffff#64,
            packedW + Aurora.Prelude.boundedAnd packedP 0x00000000ffffffff#64) st,
       Syntax.StepObs.empty) := rfl

private theorem eval_reifiedSoaExitTerm
    (packedP packedW : BitVec 64) (wit : BitVec 32) (st : MachineState) :
    evalSem
      (PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub) (packedP, packedW)
        (PhiEnv.cons (ty := .word 32) (sec := .pub) wit .nil))
      .nil st reifiedSoaExitTerm =
      (.ok (packedP - (packedP &&& 0x00000000ffffffff#64),
            packedW + (packedP &&& 0x00000000ffffffff#64)) st,
       Syntax.StepObs.empty) := by
  rw [eval_reifiedSoaExitTerm_raw packedP packedW wit st, Aurora.Prelude.boundedAnd_eq_native]

private theorem bv64_pack_eq_packPair32 (lo hi : Nat) (hlo : lo ≤ 100) (hhi : hi ≤ 100) :
    0x100000000#64 * BitVec.ofNat 64 hi + BitVec.ofNat 64 lo = packPair32 lo hi := by
  apply BitVec.eq_of_toNat_eq
  unfold packPair32
  have hModLo : lo % 4294967296 = lo :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlo (by decide))
  have hModHi : hi % 4294967296 = hi :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hhi (by decide))
  rw [hModLo, hModHi]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h1 : hi % 2 ^ 64 = hi :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hhi (by decide))
  have h2 : lo % 2 ^ 64 = lo :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlo (by decide))
  have h3 : (4294967296 : Nat) % 2 ^ 64 = 4294967296 :=
    Nat.mod_eq_of_lt (by decide)
  rw [h1, h2, h3]
  have hHiMul : 4294967296 * hi ≤ 4294967296 * 100 :=
    Nat.mul_le_mul_left 4294967296 hhi
  have h4 : (4294967296 * hi) % 2 ^ 64 = 4294967296 * hi :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hHiMul (by decide))
  rw [h4]

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem soa_exit_words_algebra (p0 p1 w0 w1 : Nat)
    (hp0 : p0 ≤ 100) (hp1 : p1 ≤ 100) (hw0 : w0 ≤ 100) (hw1 : w1 ≤ 100)
    (hSum : p0 + p1 + w0 + w1 = 100) :
    let packedP := packPair32 p0 p1
    let packedW := packPair32 w0 w1
    let p0Word := packedP &&& 0x00000000ffffffff#64
    packedP - p0Word = packPair32 0 p1 ∧
    packedW + p0Word = packPair32 (w0 + p0) w1 := by
  intro packedP packedW p0Word
  have hp0Word : p0Word = BitVec.ofNat 64 p0 := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [p0Word]
    have hMask : (0x00000000ffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    rw [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
    have hUnp := (unpack_packPair32_small p0 p1 hp0 hp1).1
    unfold unpackLo32 at hUnp
    change packedP.toNat % 4294967296 = (BitVec.ofNat 64 p0).toNat
    rw [hUnp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp0 (by decide))]
  have hSub : packedP - BitVec.ofNat 64 p0 = packPair32 0 p1 := by
    apply BitVec.eq_of_toNat_eq
    unfold packedP packPair32
    have hModP0 : p0 % 4294967296 = p0 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp0 (by decide))
    have hModP1 : p1 % 4294967296 = p1 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp1 (by decide))
    have hMod0 : 0 % 4294967296 = 0 := rfl
    rw [hModP0, hModP1, hMod0, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hP1Mul : 4294967296 * p1 ≤ 4294967296 * 100 := Nat.mul_le_mul_left 4294967296 hp1
    have hLtA : 4294967296 * p1 + p0 < 2 ^ 64 := by omega
    have hLtB : p0 < 2 ^ 64 := Nat.lt_of_le_of_lt hp0 (by decide)
    have hLtC : 4294967296 * p1 < 2 ^ 64 := Nat.lt_of_le_of_lt hP1Mul (by decide)
    rw [Nat.mod_eq_of_lt hLtA, Nat.mod_eq_of_lt hLtB, Nat.mod_eq_of_lt hLtC]
    have hRew : 2 ^ 64 - p0 + (4294967296 * p1 + p0) = 4294967296 * p1 + 2 ^ 64 * 1 := by omega
    rw [hRew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLtC]
  have hAdd : packedW + BitVec.ofNat 64 p0 = packPair32 (w0 + p0) w1 := by
    have hw0p0 : w0 + p0 ≤ 100 := by omega
    dsimp only [packedW]
    rw [← bv64_pack_eq_packPair32 w0 w1 hw0 hw1,
        ← bv64_pack_eq_packPair32 (w0 + p0) w1 hw0p0 hw1,
        BitVec.add_assoc]
    refine congrArg (0x100000000#64 * BitVec.ofNat 64 w1 + ·) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [hp0Word]
  exact ⟨hSub, hAdd⟩

/-- Reified code header for the boxed-to-packed-SoA direct migration + direct holder-0 exit upgrade. -/
@[expose] def reifiedBoxedToSoaHeader :
    ReifiedSkewCodeHeader BoxedWordsTy FlushedQuadTy PackedSoaWordsTy (.word 32) (.word 32) where
  requiredDrop   := 14
  flushDigest    := termStructuralDigest reifiedBoxedFlushTerm
  migrateDigest  := termStructuralDigest reifiedBoxedToSoaMigrateTerm
  realizerDigest := termStructuralDigest reifiedSoaRealizerTerm
  exitDigest     := termStructuralDigest reifiedSoaExitTerm
  flushTerm      := reifiedBoxedFlushTerm
  migrateTerm    := reifiedBoxedToSoaMigrateTerm
  realizerTerm   := reifiedSoaRealizerTerm
  exitTerm       := reifiedSoaExitTerm

/-- Closure-free `ReifiedSkewCandidate` upgrading `wordBoxedOldEndpoint` (`BoxedWordsTy`) to
`wordPackedSoaNewEndpoint` (`PackedSoaWordsTy`) with direct word-to-word migration AND direct
word-to-word unilateral holder-0 pocket exit! -/
@[expose] def reifiedBoxedToSoaCandidate :
    ReifiedSkewCandidate wordPocketVaultSpec
      wordBoxedOldEndpoint wordPackedSoaNewEndpoint FlushedQuadTy where
  header := reifiedBoxedToSoaHeader
  direct_mig_ghost_sound rOld cOld fOld st hFloor₀ := by
    rcases cOld with ⟨⟨p0w, p1w⟩, ⟨⟨w0w, w1w⟩, pendw⟩⟩
    change BitVec 64 at p0w p1w w0w w1w pendw
    let cOldVal : BoxedWordsTy.denote := ((p0w, p1w), ((w0w, w1w), pendw))
    let aMid := wordBoxedToAbstract cOldVal
    have hSum : twoPocketSum aMid = 100 := fOld.down.1.trans hFloor₀
    have hBnds : aMid.pocket0 ≤ 100 ∧ aMid.pocket1 ≤ 100 ∧
        aMid.withdrawn0 ≤ 100 ∧ aMid.withdrawn1 ≤ 100 := by
      dsimp only [twoPocketSum] at hSum
      exact ⟨by omega, by omega, by omega, by omega⟩
    let rNew : BoundedTwoPocket := ⟨aMid, hBnds⟩
    let fl : FlushedQuadTy.denote := ((p0w + pendw, p1w), (w0w, w1w))
    let nw : PackedSoaWordsTy.denote :=
      (0x100000000#64 * p1w + (p0w + pendw),
       0x100000000#64 * w1w + w0w)
    have hNewAbstract : wordPackedSoaNewEndpoint.impl.rAbstractState rNew = aMid :=
      wordSoaToAbstract_encodeWordSoa rNew
    have hFlEval :
        (evalSem (.cons cOldVal .nil) .nil st reifiedBoxedFlushTerm).1 = .ok fl st :=
      congrArg Prod.fst (eval_reifiedBoxedFlushTerm p0w p1w w0w w1w pendw st)
    have hMgEval :
        (evalSem (.cons fl .nil) .nil st reifiedBoxedToSoaMigrateTerm).1 = .ok nw st :=
      congrArg Prod.fst (eval_reifiedBoxedToSoaMigrateTerm (p0w + pendw) p1w w0w w1w st)
    refine ⟨fl, st, nw, st, rNew, hFlEval, hMgEval, ?_, ?_, ?_⟩
    · have hAddP0 : p0w + pendw = BitVec.ofNat 64 aMid.pocket0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rfl
      have hP1Eq : p1w = BitVec.ofNat 64 aMid.pocket1 := (bv64_ofNat_toNat p1w).symm
      have hW0Eq : w0w = BitVec.ofNat 64 aMid.withdrawn0 := (bv64_ofNat_toNat w0w).symm
      have hW1Eq : w1w = BitVec.ofNat 64 aMid.withdrawn1 := (bv64_ofNat_toNat w1w).symm
      have hFst : nw.1 = packPair32 aMid.pocket0 aMid.pocket1 := by
        change 0x100000000#64 * p1w + (p0w + pendw) = packPair32 aMid.pocket0 aMid.pocket1
        rw [hAddP0, hP1Eq]
        exact bv64_pack_eq_packPair32 aMid.pocket0 aMid.pocket1 hBnds.1 hBnds.2.1
      have hSnd : nw.2 = packPair32 aMid.withdrawn0 aMid.withdrawn1 := by
        change 0x100000000#64 * w1w + w0w = packPair32 aMid.withdrawn0 aMid.withdrawn1
        rw [hW0Eq, hW1Eq]
        exact bv64_pack_eq_packPair32 aMid.withdrawn0 aMid.withdrawn1 hBnds.2.2.1 hBnds.2.2.2
      exact Prod.ext hFst hSnd
    · rw [hNewAbstract]; exact hSum
    · intro u hu
      rw [hNewAbstract]
      exact wordPocketVaultSpec.userWit_step fOld u hu
  direct_exit_ghost_sound rNew userWit st hFloorNew hUwNew := by
    change BitVec 32 at userWit
    have hAbsNew : wordPackedSoaNewEndpoint.impl.rAbstractState rNew = rNew.1 :=
      wordSoaToAbstract_encodeWordSoa rNew
    rw [hAbsNew] at hFloorNew hUwNew
    rcases rNew with ⟨⟨p0, p1, w0, w1⟩, hp0, hp1, hw0, hw1⟩
    dsimp only [twoPocketSum, wordPocketVaultSpec] at hFloorNew hUwNew
    have hw0p0 : w0 + p0 ≤ 100 := by omega
    let rExit : BoundedTwoPocket := ⟨⟨0, p1, w0 + p0, w1⟩, Nat.zero_le 100, hp1, hw0p0, hw1⟩
    have hAlg := soa_exit_words_algebra p0 p1 w0 w1 hp0 hp1 hw0 hw1 hFloorNew
    let exitedWords : PackedSoaWordsTy.denote :=
      ((packPair32 p0 p1) - ((packPair32 p0 p1) &&& 0x00000000ffffffff#64),
       (packPair32 w0 w1) + ((packPair32 p0 p1) &&& 0x00000000ffffffff#64))
    have hExEq : exitedWords = encodeWordSoa rExit := Prod.ext hAlg.1 hAlg.2
    have hAbsExit : wordSoaToAbstract (encodeWordSoa rExit) = rExit.1 :=
      wordSoaToAbstract_encodeWordSoa rExit
    have hRlEval :
        (evalSem
          (PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub)
            (encodeWordSoa ⟨⟨p0, p1, w0, w1⟩, hp0, hp1, hw0, hw1⟩)
            (PhiEnv.cons (ty := .word 32) (sec := .pub) userWit .nil))
          .nil st reifiedSoaRealizerTerm).1 = .ok userWit st :=
      congrArg Prod.fst (eval_reifiedSoaRealizerTerm (packPair32 p0 p1) (packPair32 w0 w1) userWit st)
    have hExEval :
        (evalSem
          (PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub)
            (encodeWordSoa ⟨⟨p0, p1, w0, w1⟩, hp0, hp1, hw0, hw1⟩)
            (PhiEnv.cons (ty := .word 32) (sec := .pub) userWit .nil))
          .nil st reifiedSoaExitTerm).1 = .ok exitedWords st :=
      congrArg Prod.fst (eval_reifiedSoaExitTerm (packPair32 p0 p1) (packPair32 w0 w1) userWit st)
    refine ⟨userWit, st, exitedWords, st, rExit, hRlEval, hExEval, ?_, ?_, hExEq, ?_, ?_⟩
    · change wordPocketVaultSpec.userWitValid
        (wordSoaToAbstract (encodeWordSoa ⟨⟨p0, p1, w0, w1⟩, hp0, hp1, hw0, hw1⟩)) userWit
      rw [wordSoaToAbstract_encodeWordSoa]
      exact hUwNew
    · change wordPocketVaultSpec.userWitValid (wordSoaToAbstract exitedWords) userWit
      rw [hExEq, hAbsExit]
      dsimp only [rExit, wordPocketVaultSpec, twoPocketSum]
      exact ⟨by omega, by omega⟩
    · change twoPocketSum (wordSoaToAbstract (encodeWordSoa rExit)) = 100
      rw [hAbsExit]
      dsimp only [rExit, twoPocketSum]
      omega
    · change (wordSoaToAbstract (encodeWordSoa rExit)).pocket0 = 0
      rw [hAbsExit]

/-- Default tight syntactic budgets admitting `reifiedBoxedToSoaCandidate` (`wcet ≤ 4`, `nodes ≤ 32`). -/
@[expose] def reifiedBoxedToSoaBudgets : ReifiedSkewBudgets := ⟨4, 4, 4, 4, 32⟩

theorem reifiedBoxedToSoaCandidate_syntax_ok :
    checkReifiedSkewSyntax
      wordBoxedOldEndpoint.measureCost wordBoxedOldEndpoint.wcetCeiling wordBoxedOldEndpoint.obsSlackWcet
      wordPackedSoaNewEndpoint.measureCost wordPackedSoaNewEndpoint.wcetCeiling
      wordPackedSoaNewEndpoint.obsSlackWcet
      reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate.header = true := by
  have hD1 : digest256Eq (termStructuralDigest reifiedBoxedFlushTerm)
      (termStructuralDigest reifiedBoxedFlushTerm) = true :=
    (digest256Eq_eq_true_iff _ _).mpr rfl
  have hD2 : digest256Eq (termStructuralDigest reifiedBoxedToSoaMigrateTerm)
      (termStructuralDigest reifiedBoxedToSoaMigrateTerm) = true :=
    (digest256Eq_eq_true_iff _ _).mpr rfl
  have hD3 : digest256Eq (termStructuralDigest reifiedSoaRealizerTerm)
      (termStructuralDigest reifiedSoaRealizerTerm) = true :=
    (digest256Eq_eq_true_iff _ _).mpr rfl
  have hD4 : digest256Eq (termStructuralDigest reifiedSoaExitTerm)
      (termStructuralDigest reifiedSoaExitTerm) = true :=
    (digest256Eq_eq_true_iff _ _).mpr rfl
  unfold checkReifiedSkewSyntax
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩,
    hD1⟩, hD2⟩, hD3⟩, hD4⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    by decide⟩, by decide⟩, by decide⟩, by decide⟩

/-- Closed end-to-end witness verifying:
1. `admitReifiedSkewRatchet?` accepts `reifiedBoxedToSoaCandidate` (checking BOTH `wcetSteps ≤ 4`
   AND `termNodeCount ≤ 32` across all 4 terms with zero host codec closures!);
2. `execDirectWordMigration` flushes `pendingDelta0 = 10#64` into `30#64` and directly outputs
   `(0x0000003c00000028#64, 0#64)` with **`StepObs.empty` (`StepObsSilent`)**;
3. `execDirectReifiedExit` synthesizes witness `40#32` and executes holder-0 unilateral pocket exit
   directly on `(0x0000003c00000028#64, 0#64)` to reach `(0x0000003c00000000#64, 0x0000000000000028#64)`
   (`pocket0 = 0`, `withdrawn0 = 40`, `pocket1 = 60` untouched) with **`StepObs.empty`**.

Both functions run on words alone. `StepObsSilent` says the observation record is empty (no
memory access, PC-trace, transcript or secret-branch event); it does not count allocations. -/
theorem boxedToPackedSoa_reified_direct_migration_witness (st : MachineState) (prefixObs : StepObs) :
    let admitted := admitReifiedSkewRatchet? reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate
    let cOld : BoxedWordsTy.denote := ((30#64, 60#64), ((0#64, 0#64), 10#64))
    let migRes := execDirectWordMigration reifiedBoxedFlushTerm reifiedBoxedToSoaMigrateTerm cOld st
    let exitRes := execDirectReifiedExit reifiedSoaRealizerTerm reifiedSoaExitTerm
      (0x0000003c00000028#64, 0x0000000000000000#64) 40#32 st
    admitted.isSome = true ∧
    (dynamicCostProfile reifiedBoxedFlushTerm).wcetSteps = 4 ∧
    (dynamicCostProfile reifiedBoxedToSoaMigrateTerm).wcetSteps = 4 ∧
    (dynamicCostProfile reifiedSoaRealizerTerm).wcetSteps = 1 ∧
    (dynamicCostProfile reifiedSoaExitTerm).wcetSteps = 2 ∧
    termNodeCount reifiedBoxedFlushTerm ≤ 32 ∧
    termNodeCount reifiedBoxedToSoaMigrateTerm ≤ 32 ∧
    termNodeCount reifiedSoaRealizerTerm ≤ 32 ∧
    termNodeCount reifiedSoaExitTerm ≤ 32 ∧
    migRes.1 = .ok (0x0000003c00000028#64, 0x0000000000000000#64) st ∧
    StepObsSilent migRes.2 ∧
    Syntax.StepObs.append prefixObs migRes.2 = prefixObs ∧
    exitRes.1 = .ok (40#32, (0x0000003c00000000#64, 0x0000000000000028#64)) st ∧
    StepObsSilent exitRes.2 ∧
    Syntax.StepObs.append prefixObs exitRes.2 = prefixObs ∧
    wordPocketVaultSpec.FloorInv (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)) ∧
    wordPocketVaultSpec.ExitTarget (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)) := by
  intro admitted cOld migRes exitRes
  have hSome : admitted.isSome = true :=
    (admitReifiedSkewRatchet?_isSome_iff reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate).mpr
      reifiedBoxedToSoaCandidate_syntax_ok
  have h30_10 : (30#64 : BitVec 64) + 10#64 = BitVec.ofNat 64 40 := by
    apply BitVec.eq_of_toNat_eq
    decide
  have hMigEq : migRes.1 = .ok (0x0000003c00000028#64, 0x0000000000000000#64) st := by
    dsimp only [migRes, execDirectWordMigration, cOld]
    rw [eval_reifiedBoxedFlushTerm 30#64 60#64 0#64 0#64 10#64 st]
    dsimp only
    rw [eval_reifiedBoxedToSoaMigrateTerm (30#64 + 10#64) 60#64 0#64 0#64 st]
    dsimp only
    rw [h30_10,
        show (60#64 : BitVec 64) = BitVec.ofNat 64 60 from rfl,
        show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        bv64_pack_eq_packPair32 40 60 (by decide) (by decide),
        bv64_pack_eq_packPair32 0 0 (by decide) (by decide),
        packPair32_40_60, packPair32_0_0]
  have hAlg40_60 := soa_exit_words_algebra 40 60 0 0 (by decide) (by decide) (by decide) (by decide) rfl
  have hExitEq : exitRes.1 = .ok (40#32, (0x0000003c00000000#64, 0x0000000000000028#64)) st := by
    dsimp only [exitRes, execDirectReifiedExit]
    rw [eval_reifiedSoaRealizerTerm 0x0000003c00000028#64 0x0000000000000000#64 40#32 st]
    dsimp only
    rw [eval_reifiedSoaExitTerm 0x0000003c00000028#64 0x0000000000000000#64 40#32 st]
    dsimp only
    rw [← packPair32_40_60, ← packPair32_0_0, hAlg40_60.1, hAlg40_60.2,
        show 0 + 40 = 40 from rfl, packPair32_0_60, packPair32_40_0]
  have hDecExited :
      wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64) = ⟨0, 60, 40, 0⟩ := by
    rw [← packPair32_0_60, ← packPair32_40_0]
    exact wordSoaToAbstract_encodeWordSoa ⟨⟨0, 60, 40, 0⟩, by decide, by decide, by decide, by decide⟩
  have hFloorEx :
      wordPocketVaultSpec.FloorInv (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)) := by
    change twoPocketSum (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)) = 100
    rw [hDecExited]
    rfl
  have hTargetEx :
      wordPocketVaultSpec.ExitTarget (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)) := by
    change (wordSoaToAbstract (0x0000003c00000000#64, 0x0000000000000028#64)).pocket0 = 0
    rw [hDecExited]
  have hSilMig : StepObsSilent migRes.2 := rfl
  have hSilEx : StepObsSilent exitRes.2 := rfl
  exact ⟨hSome, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    hMigEq, hSilMig, stepObs_append_silent prefixObs migRes.2 hSilMig,
    hExitEq, hSilEx, stepObs_append_silent prefixObs exitRes.2 hSilEx,
    hFloorEx, hTargetEx⟩

/-- Semireducible first-order pocket-vault specification instance for closed joint premise checks. -/
@[expose] def closedWordPocketVaultSpec : FirstOrderFloorSpec PocketVaultCat (.word 32) :=
  wordPocketVaultSpec

/-! ### 7.4 Byte-Decoded Wire Admission (`decodeAndAdmitReifiedSkewBytes?` via `Aurora.Core.ArenaDecoder`) -/

section WireAdmission

open Aurora.Core.ABT
open Aurora.Core.ArenaDecoder
open Aurora.MicroKernel.AuroracMicro
  (decodeArena? encodeArena encodeArena? MAX_CAM_NODES camFits camNodeChildrenLt
   encodeArena_roundtrip encodeArena?_complete)

@[expose] def reifiedFlushScope (OldStateTy FlushedTy : Ty stdAlgSig) : Scope stdAlgSig :=
  ⟨[(OldStateTy, .pub)], [], 0, 0, FlushedTy, .pub⟩

@[expose] def reifiedMigrateScope (FlushedTy NewStateTy : Ty stdAlgSig) : Scope stdAlgSig :=
  ⟨[(FlushedTy, .pub)], [], 0, 0, NewStateTy, .pub⟩

@[expose] def reifiedRealizerScope (NewStateTy UserWitTy WitTy : Ty stdAlgSig) : Scope stdAlgSig :=
  ⟨[(NewStateTy, .pub), (UserWitTy, .pub)], [], 0, 0, WitTy, .pub⟩

@[expose] def reifiedExitScope (NewStateTy WitTy : Ty stdAlgSig) : Scope stdAlgSig :=
  ⟨[(NewStateTy, .pub), (WitTy, .pub)], [], 0, 0, NewStateTy, .pub⟩

/-- Canonical syntactic equality check on two `Body j` terms via `ArenaDecoder.quoteTree`
(proven exact via `candidate_quoteTree`!). -/
@[expose] def sameScopedBody (j : Scope stdAlgSig) (t u : Body j) : Bool :=
  ArenaDecoder.sameTree (ArenaDecoder.quoteTree j t).val (ArenaDecoder.quoteTree j u).val

theorem sameScopedBody_iff (j : Scope stdAlgSig) (t u : Body j) :
    sameScopedBody j t u = true ↔ t = u := by
  unfold sameScopedBody
  rw [ArenaDecoder.sameTree_iff]
  constructor
  · intro h
    apply Option.some.inj
    rw [← ArenaDecoder.candidate_quoteTree j t, ← ArenaDecoder.candidate_quoteTree j u, h]
  · intro h; subst h; rfl

/-- Computable exact structural equality on `ReifiedSkewCodeHeader` (comparing `requiredDrop`,
all 4 256-bit structural digests, and all 4 reified `Term`s via `sameScopedBody`). -/
@[expose] def sameReifiedSkewHeader
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (a b : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) : Bool :=
  decide (a.requiredDrop = b.requiredDrop) &&
  digest256Eq a.flushDigest b.flushDigest &&
  digest256Eq a.migrateDigest b.migrateDigest &&
  digest256Eq a.realizerDigest b.realizerDigest &&
  digest256Eq a.exitDigest b.exitDigest &&
  sameScopedBody (reifiedFlushScope OldStateTy FlushedTy) a.flushTerm b.flushTerm &&
  sameScopedBody (reifiedMigrateScope FlushedTy NewStateTy) a.migrateTerm b.migrateTerm &&
  sameScopedBody (reifiedRealizerScope NewStateTy UserWitTy WitTy) a.realizerTerm b.realizerTerm &&
  sameScopedBody (reifiedExitScope NewStateTy WitTy) a.exitTerm b.exitTerm

theorem sameReifiedSkewHeader_iff
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (a b : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) :
    sameReifiedSkewHeader a b = true ↔ a = b := by
  rcases a with ⟨dr1, fd1, md1, rd1, ed1, ft1, mt1, rt1, et1⟩
  rcases b with ⟨dr2, fd2, md2, rd2, ed2, ft2, mt2, rt2, et2⟩
  unfold sameReifiedSkewHeader
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, digest256Eq_eq_true_iff,
    sameScopedBody_iff (reifiedFlushScope OldStateTy FlushedTy) ft1 ft2,
    sameScopedBody_iff (reifiedMigrateScope FlushedTy NewStateTy) mt1 mt2,
    sameScopedBody_iff (reifiedRealizerScope NewStateTy UserWitTy WitTy) rt1 rt2,
    sameScopedBody_iff (reifiedExitScope NewStateTy WitTy) et1 et2]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; injection h with e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩

/-- Decode a canonical `ArenaDecoder` quotation of a `Body j` from standalone CAM wire bytes. -/
@[expose] def decodeScopedTermBytes? (j : Scope stdAlgSig) (bytes : ByteArray) :
    Option (Body j) :=
  (wordCodeTree? bytes).bind (ArenaDecoder.readTree j)

/-- Pure post-order node index lookup on `List ArenaNode24` (digest-free for fast wire emission). -/
@[expose] def findNodeIdx? : List ArenaNode24 → ArenaNode24 → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, nd, i => if x == nd then some i else findNodeIdx? xs nd (i + 1)

mutual
  /-- Flatten an `UnfoldedNode24` into a deduplicated post-order `List ArenaNode24` without
  recomputing per-node 384-bit Merkle digests (`encodeArena` serializes `.nodes` alone). -/
  @[expose] def flattenUnfoldedList24 (acc : List ArenaNode24) :
      UnfoldedNode24 → List ArenaNode24 × Nat
    | .bvar i b =>
      let nd : ArenaNode24 := .bvar i b
      match findNodeIdx? acc nd 0 with
      | some idx => (acc, idx)
      | none => (acc ++ [nd], acc.length)
    | .opNode op ts w b =>
      let (acc', refs) := flattenUnfoldedKidsList24 acc ts
      let nd : ArenaNode24 := .opNode op refs w b
      match findNodeIdx? acc' nd 0 with
      | some idx => (acc', idx)
      | none => (acc' ++ [nd], acc'.length)

  @[expose] def flattenUnfoldedKidsList24 (acc : List ArenaNode24) :
      List (Nat × UnfoldedNode24) → List ArenaNode24 × List (Nat × Nat)
    | [] => (acc, [])
    | (k, t) :: ts =>
      let (acc1, idx) := flattenUnfoldedList24 acc t
      let (acc2, rest) := flattenUnfoldedKidsList24 acc1 ts
      (acc2, (k, idx) :: rest)
end

@[expose] def bareNodesArena (ns : Array ArenaNode24) : HomoiconicArena :=
  { nodes := ns, summaries := #[], digests := #[] }

/-- Encode a `Body j` into standalone CAM wire bytes whose root is the final node of the arena. -/
@[expose] def encodeScopedTermBytes? (j : Scope stdAlgSig) (t : Body j) :
    Option ByteArray :=
  let res := flattenUnfoldedList24 [] (ArenaDecoder.quoteTree j t).val
  let ns := res.1.toArray
  if res.2 + 1 = ns.size then encodeArena? (bareNodesArena ns) else none

theorem decodeScopedTermBytes?_iff (j : Scope stdAlgSig) (bytes : ByteArray) (t : Body j) :
    decodeScopedTermBytes? j bytes = some t ↔
      wordCodeTree? bytes = some (ArenaDecoder.quoteTree j t).val ∧
      ArenaDecoder.Admit j t := by
  unfold decodeScopedTermBytes?
  constructor
  · intro h
    obtain ⟨x, hx, hRead⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, hAdm⟩ := (ArenaDecoder.readTree_iff x).mp hRead
    exact ⟨hx, hAdm⟩
  · rintro ⟨hx, hAdm⟩
    rw [hx, Option.bind_some]
    exact (ArenaDecoder.readTree_iff _).mpr ⟨rfl, hAdm⟩

/-- Raw wire payload carrying the bounty claimant `finder`, baseline `oldCodeDigest`, claimed
cost drop, structural digests, and raw CAM arena byte streams for all four reified first-order
upgrade terms (`flush`, `migrate`, `realizer`, `exit`). -/
structure ReifiedSkewWirePayload where
  finder         : Aurora.Prelude.Hash256
  oldCodeDigest  : Digest256
  requiredDrop   : Nat
  flushDigest    : Digest256
  migrateDigest  : Digest256
  realizerDigest : Digest256
  exitDigest     : Digest256
  flushBytes     : ByteArray
  migrateBytes   : ByteArray
  realizerBytes  : ByteArray
  exitBytes      : ByteArray

/-- Domain-separated 256-bit Merkle digest combining the four structural term digests of a
`ReifiedSkewCodeHeader` via `defaultCompress256`. -/
@[expose] def reifiedSkewCombinedDigest
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) : Digest256 :=
  Aurora.Prelude.defaultCompress256
    (Aurora.Prelude.defaultCompress256 hdr.flushDigest hdr.migrateDigest)
    (Aurora.Prelude.defaultCompress256 hdr.realizerDigest hdr.exitDigest)

/-- Project any admitted `ReifiedSkewRatchetCert` directly into a `Aurora.Lithium.FinderUpgradeCostClaim`
binding `finder`, `oldCodeDigest`, `newCodeDigest := reifiedSkewCombinedDigest cert.header`,
`oldCost := E_old.measureCost`, `requiredDrop := cert.header.requiredDrop`, and
`maxAstNodes := budgets.maxAstNodes`. -/
@[expose] def _root_.Aurora.OS.Evolution.ReifiedSkewRatchetCert.toFinderUpgradeCostClaim
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    (cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy)
    (finder : Aurora.Prelude.Hash256)
    (oldCodeDigest : Digest256) : Aurora.Lithium.FinderUpgradeCostClaim where
  finder        := finder
  oldCodeDigest := oldCodeDigest
  newCodeDigest := reifiedSkewCombinedDigest cert.header
  oldCost       := E_old.measureCost
  requiredDrop  := cert.header.requiredDrop
  maxAstNodes   := budgets.maxAstNodes

theorem ReifiedSkewRatchetCert.toFinderUpgradeCostClaim_sound
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    (cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy)
    (finder : Aurora.Prelude.Hash256)
    (oldCodeDigest : Digest256) :
    let cl := cert.toFinderUpgradeCostClaim finder oldCodeDigest
    cl.finder = finder ∧
    cl.oldCodeDigest = oldCodeDigest ∧
    cl.newCodeDigest = reifiedSkewCombinedDigest cert.header ∧
    0 < cl.requiredDrop ∧
    E_new.measureCost + cl.requiredDrop ≤ cl.oldCost ∧
    termNodeCount cert.header.flushTerm ≤ cl.maxAstNodes ∧
    termNodeCount cert.header.migrateTerm ≤ cl.maxAstNodes ∧
    termNodeCount cert.header.realizerTerm ≤ cl.maxAstNodes ∧
    termNodeCount cert.header.exitTerm ≤ cl.maxAstNodes := by
  intro cl
  have hSyn := cert.syntax_ok
  change checkReifiedSkewSyntax
    E_old.measureCost E_old.wcetCeiling E_old.obsSlackWcet
    E_new.measureCost E_new.wcetCeiling E_new.obsSlackWcet
    budgets cert.header = true at hSyn
  unfold checkReifiedSkewSyntax at hSyn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSyn
  rcases hSyn with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPos, hDropLe⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩, hN1⟩, hN2⟩, hN3⟩, hN4⟩
  exact ⟨rfl, rfl, rfl, hPos, hDropLe, hN1, hN2, hN3, hN4⟩

/-- Serialize a `ReifiedSkewCodeHeader` together with `(finder, oldCodeDigest)` into a
`ReifiedSkewWirePayload` via `ArenaDecoder.quoteTree` and `encodeArena?`. -/
@[expose] def encodeReifiedSkewHeaderBytes?
    {OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig}
    (finder : Aurora.Prelude.Hash256)
    (oldCodeDigest : Digest256)
    (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) :
    Option ReifiedSkewWirePayload := do
  let fl ← encodeScopedTermBytes? (reifiedFlushScope OldStateTy FlushedTy) hdr.flushTerm
  let mg ← encodeScopedTermBytes? (reifiedMigrateScope FlushedTy NewStateTy) hdr.migrateTerm
  let rl ← encodeScopedTermBytes?
    (reifiedRealizerScope NewStateTy UserWitTy WitTy) hdr.realizerTerm
  let ex ← encodeScopedTermBytes? (reifiedExitScope NewStateTy WitTy) hdr.exitTerm
  return
    { finder         := finder
      oldCodeDigest  := oldCodeDigest
      requiredDrop   := hdr.requiredDrop
      flushDigest    := hdr.flushDigest
      migrateDigest  := hdr.migrateDigest
      realizerDigest := hdr.realizerDigest
      exitDigest     := hdr.exitDigest
      flushBytes     := fl
      migrateBytes   := mg
      realizerBytes  := rl
      exitBytes      := ex }

/-- Decode a `ReifiedSkewCodeHeader` from raw CAM arena wire bytes via `ArenaDecoder.readTree`,
verifying canonical `quoteTree` roundtrip and `ArenaDecoder.Admit` (`isIfcSafe`, `exactBindings`,
`unitSqueezes`) on all four decoded terms! -/
@[expose] def decodeReifiedSkewHeaderBytes?
    (OldStateTy FlushedTy NewStateTy UserWitTy WitTy : Ty stdAlgSig)
    (wire : ReifiedSkewWirePayload) :
    Option (ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) := do
  let fl ← decodeScopedTermBytes? (reifiedFlushScope OldStateTy FlushedTy) wire.flushBytes
  let mg ← decodeScopedTermBytes? (reifiedMigrateScope FlushedTy NewStateTy) wire.migrateBytes
  let rl ← decodeScopedTermBytes?
    (reifiedRealizerScope NewStateTy UserWitTy WitTy) wire.realizerBytes
  let ex ← decodeScopedTermBytes? (reifiedExitScope NewStateTy WitTy) wire.exitBytes
  return
    { requiredDrop   := wire.requiredDrop
      flushDigest    := wire.flushDigest
      migrateDigest  := wire.migrateDigest
      realizerDigest := wire.realizerDigest
      exitDigest     := wire.exitDigest
      flushTerm      := fl
      migrateTerm    := mg
      realizerTerm   := rl
      exitTerm       := ex }

/-- **Byte-Decoded Wire Admission for `ReifiedSkewRatchetCert` (`decodeAndAdmitReifiedSkewBytes?`):**
1. Authenticates `digest256Eq wire.oldCodeDigest expectedOldDigest && (wire.finder == expectedFinder)`
   (defeating mempool front-running and cross-version replay before decoding!);
2. Decodes all 4 reified first-order terms (`flushTerm`, `migrateTerm`, `realizerTerm`, `exitTerm`)
   from raw wire bytes via `Aurora.Core.ArenaDecoder` (`decodeReifiedSkewHeaderBytes?`);
3. Runs `admitReifiedSkewRatchet?` — enforcing strict `measureCost` drop, `wcetSteps` ceilings,
   `termNodeCount ≤ budgets.maxAstNodes`, `isObsSilentTerm`, and exact `termStructuralDigest`
   binding on every decoded term — and constructs `ReifiedSkewRatchetCert` strictly on success! -/
def decodeAndAdmitReifiedSkewBytes?
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (expectedOldDigest : Digest256)
    (expectedFinder : Aurora.Prelude.Hash256)
    (wire : ReifiedSkewWirePayload)
    (mkCand :
      (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) →
      Option (ReifiedSkewCandidate spec E_old E_new FlushedTy)) :
    Option (ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy) :=
  if digest256Eq wire.oldCodeDigest expectedOldDigest && (wire.finder == expectedFinder) then do
    let hdr ← decodeReifiedSkewHeaderBytes? OldStateTy FlushedTy NewStateTy UserWitTy WitTy wire
    let cand ← mkCand hdr
    if sameReifiedSkewHeader cand.header hdr then
      admitReifiedSkewRatchet? budgets cand
    else
      none
  else
    none

/-- **Unconditional Mempool Front-Running Refusal on `SkewRatchet` Wire Submissions:** -/
theorem decodeAndAdmitReifiedSkewBytes?_front_run_refused
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (expectedOldDigest : Digest256)
    (finder₂ : Aurora.Prelude.Hash256)
    (wire : ReifiedSkewWirePayload)
    (mkCand :
      (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) →
      Option (ReifiedSkewCandidate spec E_old E_new FlushedTy))
    (hThief : finder₂ ≠ wire.finder) :
    decodeAndAdmitReifiedSkewBytes? budgets expectedOldDigest finder₂ wire mkCand = none := by
  unfold decodeAndAdmitReifiedSkewBytes?
  have hBeq : (wire.finder == finder₂) = false :=
    Bool.eq_false_iff.mpr fun h => hThief (beq_iff_eq.mp h).symm
  rw [hBeq, Bool.and_false]
  rfl

/-- **Unconditional Stale-Baseline Replay Refusal on `SkewRatchet` Wire Submissions:** -/
theorem decodeAndAdmitReifiedSkewBytes?_stale_oldDigest_refused
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    (budgets : ReifiedSkewBudgets)
    (liveOldDigest : Digest256)
    (expectedFinder : Aurora.Prelude.Hash256)
    (wire : ReifiedSkewWirePayload)
    (mkCand :
      (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) →
      Option (ReifiedSkewCandidate spec E_old E_new FlushedTy))
    (hStale : liveOldDigest ≠ wire.oldCodeDigest) :
    decodeAndAdmitReifiedSkewBytes? budgets liveOldDigest expectedFinder wire mkCand = none := by
  unfold decodeAndAdmitReifiedSkewBytes?
  have hDig : digest256Eq wire.oldCodeDigest liveOldDigest = false :=
    Bool.eq_false_iff.mpr fun h => hStale ((digest256Eq_eq_true_iff _ _).mp h).symm
  rw [hDig, Bool.false_and]
  rfl

/-- **Soundness of Byte-Decoded Wire Admission (`decodeAndAdmitReifiedSkewBytes?_sound`):**
Whenever `decodeAndAdmitReifiedSkewBytes?` admits `cert` from `wire`:
0. `wire.oldCodeDigest = expectedOldDigest` and `wire.finder = expectedFinder`;
1. All 4 raw byte arrays canonically decode via `ArenaDecoder` (`decodeScopedTermBytes?`) to
   `cert.header.{flushTerm, migrateTerm, realizerTerm, exitTerm}` and satisfy `ArenaDecoder.Admit`;
2. All 4 decoded terms satisfy `wcetSteps` budgets, `termNodeCount ≤ budgets.maxAstNodes`,
   `isObsSilentTerm = true`, and exact 256-bit `termStructuralDigest` equality against `wire`;
3. `E_new.measureCost + wire.requiredDrop ≤ E_old.measureCost` with `0 < wire.requiredDrop`,
   and both direct word-to-word migration (`execDirectWordMigration`) and direct unilateral holder
   pocket exit (`execDirectReifiedExit`) preserve `spec.FloorInv` and reach `spec.ExitTarget` with
   `StepObsSilent`! -/
theorem decodeAndAdmitReifiedSkewBytes?_sound
    {A : CompCat} {OldStateTy FlushedTy NewStateTy UserWitTy WitTy OldWitTy : Ty stdAlgSig}
    {spec : FirstOrderFloorSpec A UserWitTy}
    {E_old : FirstOrderSkewEndpoint A OldStateTy OldWitTy}
    {E_new : FirstOrderSkewEndpoint A NewStateTy WitTy}
    {budgets : ReifiedSkewBudgets}
    {expectedOldDigest : Digest256}
    {expectedFinder : Aurora.Prelude.Hash256}
    {wire : ReifiedSkewWirePayload}
    {mkCand :
      (hdr : ReifiedSkewCodeHeader OldStateTy FlushedTy NewStateTy UserWitTy WitTy) →
      Option (ReifiedSkewCandidate spec E_old E_new FlushedTy)}
    {cert : ReifiedSkewRatchetCert spec E_old E_new budgets FlushedTy}
    (hAdmit : decodeAndAdmitReifiedSkewBytes? budgets expectedOldDigest expectedFinder wire mkCand =
      some cert) :
    let hdr := cert.header
    wire.oldCodeDigest = expectedOldDigest ∧
    wire.finder = expectedFinder ∧
    decodeScopedTermBytes? (reifiedFlushScope OldStateTy FlushedTy) wire.flushBytes =
      some hdr.flushTerm ∧
    decodeScopedTermBytes? (reifiedMigrateScope FlushedTy NewStateTy) wire.migrateBytes =
      some hdr.migrateTerm ∧
    decodeScopedTermBytes? (reifiedRealizerScope NewStateTy UserWitTy WitTy) wire.realizerBytes =
      some hdr.realizerTerm ∧
    decodeScopedTermBytes? (reifiedExitScope NewStateTy WitTy) wire.exitBytes =
      some hdr.exitTerm ∧
    ArenaDecoder.Admit (reifiedFlushScope OldStateTy FlushedTy) hdr.flushTerm ∧
    ArenaDecoder.Admit (reifiedMigrateScope FlushedTy NewStateTy) hdr.migrateTerm ∧
    ArenaDecoder.Admit (reifiedRealizerScope NewStateTy UserWitTy WitTy) hdr.realizerTerm ∧
    ArenaDecoder.Admit (reifiedExitScope NewStateTy WitTy) hdr.exitTerm ∧
    hdr.requiredDrop = wire.requiredDrop ∧
    0 < wire.requiredDrop ∧
    E_new.measureCost + wire.requiredDrop ≤ E_old.measureCost ∧
    termStructuralDigest hdr.flushTerm = wire.flushDigest ∧
    termStructuralDigest hdr.migrateTerm = wire.migrateDigest ∧
    termStructuralDigest hdr.realizerTerm = wire.realizerDigest ∧
    termStructuralDigest hdr.exitTerm = wire.exitDigest ∧
    isObsSilentTerm hdr.flushTerm = true ∧
    isObsSilentTerm hdr.migrateTerm = true ∧
    isObsSilentTerm hdr.realizerTerm = true ∧
    isObsSilentTerm hdr.exitTerm = true ∧
    (dynamicCostProfile hdr.flushTerm).wcetSteps ≤ budgets.flushBudget ∧
    (dynamicCostProfile hdr.migrateTerm).wcetSteps ≤ budgets.migrateBudget ∧
    (dynamicCostProfile hdr.realizerTerm).wcetSteps ≤ budgets.realizeBudget ∧
    (dynamicCostProfile hdr.exitTerm).wcetSteps ≤ budgets.exitBudget ∧
    termNodeCount hdr.flushTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.migrateTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.realizerTerm ≤ budgets.maxAstNodes ∧
    termNodeCount hdr.exitTerm ≤ budgets.maxAstNodes := by
  intro hdr
  unfold decodeAndAdmitReifiedSkewBytes? at hAdmit
  split at hAdmit
  · rename_i hBindOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hBindOk
    have hOldDigEq : wire.oldCodeDigest = expectedOldDigest :=
      (digest256Eq_eq_true_iff _ _).mp hBindOk.1
    have hFinderEq : wire.finder = expectedFinder := hBindOk.2
    obtain ⟨hdrDec, hDec, hRest1⟩ := Option.bind_eq_some_iff.mp hAdmit
    obtain ⟨cand, hCand, hRest2⟩ := Option.bind_eq_some_iff.mp hRest1
    split at hRest2
    · rename_i hHdrSame
      have hHdrEq : cand.header = hdrDec := (sameReifiedSkewHeader_iff _ _).mp hHdrSame
      have hCertHdr : cert.header = hdrDec :=
        (admitReifiedSkewRatchet?_header hRest2).trans hHdrEq
      unfold decodeReifiedSkewHeaderBytes? at hDec
      obtain ⟨fl, hFl, r1⟩ := Option.bind_eq_some_iff.mp hDec
      obtain ⟨mg, hMg, r2⟩ := Option.bind_eq_some_iff.mp r1
      obtain ⟨rl, hRl, r3⟩ := Option.bind_eq_some_iff.mp r2
      obtain ⟨ex, hEx, r4⟩ := Option.bind_eq_some_iff.mp r3
      injection r4 with hHdrStruct
      have hHdrEqFull : hdr = hdrDec := hCertHdr
      rw [← hHdrStruct] at hHdrEqFull
      have hAdmFl := ((decodeScopedTermBytes?_iff _ _ _).mp hFl).2
      have hAdmMg := ((decodeScopedTermBytes?_iff _ _ _).mp hMg).2
      have hAdmRl := ((decodeScopedTermBytes?_iff _ _ _).mp hRl).2
      have hAdmEx := ((decodeScopedTermBytes?_iff _ _ _).mp hEx).2
      have hSyn := cert.syntax_ok
      change checkReifiedSkewSyntax
        E_old.measureCost E_old.wcetCeiling E_old.obsSlackWcet
        E_new.measureCost E_new.wcetCeiling E_new.obsSlackWcet
        budgets hdr = true at hSyn
      unfold checkReifiedSkewSyntax at hSyn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSyn
      rcases hSyn with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPos, hDropLe⟩, _⟩, _⟩,
          hD1⟩, hD2⟩, hD3⟩, hD4⟩,
          hS1⟩, hS2⟩, hS3⟩, hS4⟩,
          hW1⟩, hW2⟩, hW3⟩, hW4⟩,
          hN1⟩, hN2⟩, hN3⟩, hN4⟩
      have eFl : hdr.flushTerm = fl := congrArg ReifiedSkewCodeHeader.flushTerm hHdrEqFull
      have eMg : hdr.migrateTerm = mg := congrArg ReifiedSkewCodeHeader.migrateTerm hHdrEqFull
      have eRl : hdr.realizerTerm = rl := congrArg ReifiedSkewCodeHeader.realizerTerm hHdrEqFull
      have eEx : hdr.exitTerm = ex := congrArg ReifiedSkewCodeHeader.exitTerm hHdrEqFull
      have eDr : hdr.requiredDrop = wire.requiredDrop :=
        congrArg ReifiedSkewCodeHeader.requiredDrop hHdrEqFull
      have eDf : hdr.flushDigest = wire.flushDigest :=
        congrArg ReifiedSkewCodeHeader.flushDigest hHdrEqFull
      have eDm : hdr.migrateDigest = wire.migrateDigest :=
        congrArg ReifiedSkewCodeHeader.migrateDigest hHdrEqFull
      have eDrz : hdr.realizerDigest = wire.realizerDigest :=
        congrArg ReifiedSkewCodeHeader.realizerDigest hHdrEqFull
      have eDe : hdr.exitDigest = wire.exitDigest :=
        congrArg ReifiedSkewCodeHeader.exitDigest hHdrEqFull
      rw [eDr] at hPos hDropLe
      exact ⟨hOldDigEq, hFinderEq,
        eFl.symm ▸ hFl, eMg.symm ▸ hMg, eRl.symm ▸ hRl, eEx.symm ▸ hEx,
        eFl.symm ▸ hAdmFl, eMg.symm ▸ hAdmMg, eRl.symm ▸ hAdmRl, eEx.symm ▸ hAdmEx,
        eDr, hPos, hDropLe,
        ((digest256Eq_eq_true_iff _ _).mp hD1).symm.trans eDf,
        ((digest256Eq_eq_true_iff _ _).mp hD2).symm.trans eDm,
        ((digest256Eq_eq_true_iff _ _).mp hD3).symm.trans eDrz,
        ((digest256Eq_eq_true_iff _ _).mp hD4).symm.trans eDe,
        hS1, hS2, hS3, hS4,
        hW1, hW2, hW3, hW4,
        hN1, hN2, hN3, hN4⟩
    · cases hRest2
  · cases hAdmit

/-- Checked source-side condition certifying `encodeScopedTermBytes? j t = some bs` and exact
roundtrip `decodeScopedTermBytes? j bs = some t` via `encodeArena_roundtrip` and `sameTree_iff`! -/
@[expose] def checkScopedTermWireReady (j : Scope stdAlgSig) (t : Body j) : Bool :=
  let tree := (ArenaDecoder.quoteTree j t).val
  let res := flattenUnfoldedList24 [] tree
  let ns := res.1.toArray
  let a := bareNodesArena ns
  ArenaDecoder.checkAdmit j t &&
  decide (res.2 + 1 = ns.size) &&
  decide (ns.size ≤ MAX_CAM_NODES) &&
  ns.toList.all camFits &&
  ((List.range ns.size).all fun i =>
    match ns[i]? with
    | none => false
    | some nd => camNodeChildrenLt i nd) &&
  match a.unfoldNode24 ns.size (ns.size - 1) with
  | none => false
  | some unfolded => ArenaDecoder.sameTree unfolded tree

theorem encodeScopedTermBytes?_roundtrip (j : Scope stdAlgSig) (t : Body j)
    (hReady : checkScopedTermWireReady j t = true) :
    ∃ bs : ByteArray,
      encodeScopedTermBytes? j t = some bs ∧
      decodeScopedTermBytes? j bs = some t := by
  unfold checkScopedTermWireReady at hReady
  let tree := (ArenaDecoder.quoteTree j t).val
  let ns := (flattenUnfoldedList24 [] tree).1.toArray
  let root := (flattenUnfoldedList24 [] tree).2
  let a := bareNodesArena ns
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReady
  rcases hReady with ⟨⟨⟨⟨⟨hAdmB, hLast⟩, hBnd⟩, hFit⟩, hEdgesAll⟩, hUnfOk⟩
  have hAdm : ArenaDecoder.Admit j t := (ArenaDecoder.checkAdmit_iff j t).mp hAdmB
  have hEdges : ∀ i : Fin a.nodes.size, camNodeChildrenLt i.val a.nodes[i] = true := by
    intro i
    have hIn : i.val ∈ List.range ns.size := List.mem_range.mpr i.isLt
    have hAt := List.all_eq_true.mp hEdgesAll i.val hIn
    have hGet : ns[i.val]? = some a.nodes[i] := Array.getElem?_eq_getElem i.isLt
    rw [hGet] at hAt
    exact hAt
  have hEncA : encodeArena? a = some (encodeArena a) :=
    encodeArena?_complete a hBnd hFit hEdges
  have hDecA : decodeArena? (encodeArena a) = some a.nodes :=
    encodeArena_roundtrip a hBnd hFit hEdges
  refine ⟨encodeArena a, ?_, ?_⟩
  · unfold encodeScopedTermBytes?
    rw [ite_eq_left hLast, hEncA]
  · apply (decodeScopedTermBytes?_iff j (encodeArena a) t).mpr
    refine ⟨?_, hAdm⟩
    unfold wordCodeTree?
    rw [hDecA, Option.bind_some]
    change a.unfoldNode24 ns.size (ns.size - 1) = some tree
    cases hU : a.unfoldNode24 ns.size (ns.size - 1) with
    | none => rw [hU] at hUnfOk; cases hUnfOk
    | some unfolded =>
      rw [hU] at hUnfOk
      exact congrArg some ((ArenaDecoder.sameTree_iff unfolded tree).mp hUnfOk)

/-- Candidate matching witness for `Boxed → PackedSoA` wire admission: pairs a decoded header
matching `reifiedBoxedToSoaHeader` with `reifiedBoxedToSoaCandidate`'s ghost correspondence proof. -/
@[expose] def matchBoxedToSoaDecodedHeader
    (hdr : ReifiedSkewCodeHeader BoxedWordsTy FlushedQuadTy PackedSoaWordsTy (.word 32) (.word 32)) :
    Option (ReifiedSkewCandidate wordPocketVaultSpec
      wordBoxedOldEndpoint wordPackedSoaNewEndpoint FlushedQuadTy) :=
  if sameReifiedSkewHeader hdr reifiedBoxedToSoaHeader then
    some reifiedBoxedToSoaCandidate
  else
    none

private theorem boxedToSoa_wire_encode_decode_ok
    (finder : Aurora.Prelude.Hash256) (oldCodeDigest : Digest256) :
    ∃ wire : ReifiedSkewWirePayload,
      encodeReifiedSkewHeaderBytes? finder oldCodeDigest reifiedBoxedToSoaHeader = some wire ∧
      wire.finder = finder ∧
      wire.oldCodeDigest = oldCodeDigest ∧
      decodeReifiedSkewHeaderBytes?
        BoxedWordsTy FlushedQuadTy PackedSoaWordsTy (.word 32) (.word 32) wire =
        some reifiedBoxedToSoaHeader := by
  obtain ⟨flBs, hFlE, hFlD⟩ := encodeScopedTermBytes?_roundtrip
    (reifiedFlushScope BoxedWordsTy FlushedQuadTy) reifiedBoxedFlushTerm (by decide +kernel)
  obtain ⟨mgBs, hMgE, hMgD⟩ := encodeScopedTermBytes?_roundtrip
    (reifiedMigrateScope FlushedQuadTy PackedSoaWordsTy) reifiedBoxedToSoaMigrateTerm (by decide +kernel)
  obtain ⟨rlBs, hRlE, hRlD⟩ := encodeScopedTermBytes?_roundtrip
    (reifiedRealizerScope PackedSoaWordsTy (.word 32) (.word 32)) reifiedSoaRealizerTerm (by decide +kernel)
  obtain ⟨exBs, hExE, hExD⟩ := encodeScopedTermBytes?_roundtrip
    (reifiedExitScope PackedSoaWordsTy (.word 32)) reifiedSoaExitTerm (by decide +kernel)
  refine ⟨{ finder         := finder
            oldCodeDigest  := oldCodeDigest
            requiredDrop   := reifiedBoxedToSoaHeader.requiredDrop
            flushDigest    := reifiedBoxedToSoaHeader.flushDigest
            migrateDigest  := reifiedBoxedToSoaHeader.migrateDigest
            realizerDigest := reifiedBoxedToSoaHeader.realizerDigest
            exitDigest     := reifiedBoxedToSoaHeader.exitDigest
            flushBytes     := flBs
            migrateBytes   := mgBs
            realizerBytes  := rlBs
            exitBytes      := exBs }, ?_, rfl, rfl, ?_⟩
  · unfold encodeReifiedSkewHeaderBytes?
    dsimp only [reifiedBoxedToSoaHeader]
    simp only [Option.bind_eq_bind, hFlE, hMgE, hRlE, hExE, Option.pure_def]
    rfl
  · unfold decodeReifiedSkewHeaderBytes?
    dsimp only
    simp only [Option.bind_eq_bind, hFlD, hMgD, hRlD, hExD, Option.pure_def]
    rfl

/-- **Closed `Boxed → PackedSoA` Wire Roundtrip, Finder/Digest Authentication, & `FinderUpgradeCostClaim`
Bridge Witness (`boxedToPackedSoa_wire_roundtrip_admitted_witness`):**
Encodes all 4 first-order terms (`reifiedBoxedFlushTerm`, `reifiedBoxedToSoaMigrateTerm`,
`reifiedSoaRealizerTerm`, `reifiedSoaExitTerm`) with `(finder₁, oldDig)` into raw CAM arena byte
streams via `encodeReifiedSkewHeaderBytes?`, verifies front-running and stale-baseline rejection,
admits `cert : ReifiedSkewRatchetCert`, projects `cert.toFinderUpgradeCostClaim finder₁ oldDig`,
and executes both direct word migration and unilateral pocket exit! -/
theorem boxedToPackedSoa_wire_roundtrip_admitted_witness (st : MachineState) :
    let finder₁ : Aurora.Prelude.Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
    let finder₂ : Aurora.Prelude.Hash256 := ⟨0x99, 0x22, 0x33, 0x44⟩
    let oldDig  : Digest256 := ⟨0xa1, 0xb2, 0xc3, 0xd4⟩
    let staleDig : Digest256 := ⟨0xa2, 0xb2, 0xc3, 0xd4⟩
    ∃ (wire : ReifiedSkewWirePayload)
      (cert : ReifiedSkewRatchetCert wordPocketVaultSpec
        wordBoxedOldEndpoint wordPackedSoaNewEndpoint reifiedBoxedToSoaBudgets FlushedQuadTy),
      encodeReifiedSkewHeaderBytes? finder₁ oldDig reifiedBoxedToSoaHeader = some wire ∧
      decodeAndAdmitReifiedSkewBytes?
        reifiedBoxedToSoaBudgets oldDig finder₁ wire matchBoxedToSoaDecodedHeader = some cert ∧
      decodeAndAdmitReifiedSkewBytes?
        reifiedBoxedToSoaBudgets oldDig finder₂ wire matchBoxedToSoaDecodedHeader = none ∧
      decodeAndAdmitReifiedSkewBytes?
        reifiedBoxedToSoaBudgets staleDig finder₁ wire matchBoxedToSoaDecodedHeader = none ∧
      (cert.toFinderUpgradeCostClaim finder₁ oldDig).requiredDrop = 14 ∧
      (cert.toFinderUpgradeCostClaim finder₁ oldDig).oldCost = 24 ∧
      cert.header = reifiedBoxedToSoaHeader ∧
      0 < wire.flushBytes.size ∧
      0 < wire.migrateBytes.size ∧
      0 < wire.realizerBytes.size ∧
      0 < wire.exitBytes.size ∧
      (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm
        ((30#64, 60#64), ((0#64, 0#64), 10#64)) st).1 =
        .ok (0x0000003c00000028#64, 0x0000000000000000#64) st ∧
      (execDirectReifiedExit cert.header.realizerTerm cert.header.exitTerm
        (0x0000003c00000028#64, 0x0000000000000000#64) 40#32 st).1 =
        .ok (40#32, (0x0000003c00000000#64, 0x0000000000000028#64)) st := by
  intro finder₁ finder₂ oldDig staleDig
  obtain ⟨wire, hEnc, hWFinder, hWOldDig, hDec⟩ := boxedToSoa_wire_encode_decode_ok finder₁ oldDig
  have hAdmSome :
      (admitReifiedSkewRatchet? reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate).isSome = true :=
    (admitReifiedSkewRatchet?_isSome_iff reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate).mpr
      reifiedBoxedToSoaCandidate_syntax_ok
  cases hCert : admitReifiedSkewRatchet? reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate with
  | none => rw [hCert] at hAdmSome; cases hAdmSome
  | some cert =>
    have hHdr : cert.header = reifiedBoxedToSoaHeader := admitReifiedSkewRatchet?_header hCert
    have hSameSelf : sameReifiedSkewHeader reifiedBoxedToSoaHeader reifiedBoxedToSoaHeader = true :=
      (sameReifiedSkewHeader_iff _ _).mpr rfl
    have hDigEq : digest256Eq wire.oldCodeDigest oldDig = true :=
      (digest256Eq_eq_true_iff _ _).mpr hWOldDig
    have hFndEq : (wire.finder == finder₁) = true := beq_iff_eq.mpr hWFinder
    have hWireAdm :
        decodeAndAdmitReifiedSkewBytes?
          reifiedBoxedToSoaBudgets oldDig finder₁ wire matchBoxedToSoaDecodedHeader = some cert := by
      unfold decodeAndAdmitReifiedSkewBytes?
      rw [hDigEq, hFndEq]
      simp only [Bool.and_self, ↓reduceIte, Option.bind_eq_bind, hDec, Option.bind_some]
      unfold matchBoxedToSoaDecodedHeader
      rw [hSameSelf]
      simp only [↓reduceIte, Option.bind_some]
      have hCandSame :
          sameReifiedSkewHeader reifiedBoxedToSoaCandidate.header reifiedBoxedToSoaHeader = true :=
        hSameSelf
      rw [ite_eq_left hCandSame, hCert]
    have hFrontRun := decodeAndAdmitReifiedSkewBytes?_front_run_refused
      reifiedBoxedToSoaBudgets oldDig finder₂ wire matchBoxedToSoaDecodedHeader
      (by rw [hWFinder]; intro h; exact absurd (congrArg Aurora.Prelude.Hash256.w0 h) (by decide))
    have hStale := decodeAndAdmitReifiedSkewBytes?_stale_oldDigest_refused
      reifiedBoxedToSoaBudgets staleDig finder₁ wire matchBoxedToSoaDecodedHeader
      (by rw [hWOldDig]; intro h; exact absurd (congrArg Aurora.Prelude.Hash256.w0 h) (by decide))
    have hSound := decodeAndAdmitReifiedSkewBytes?_sound hWireAdm
    have hNonEmpty : ∀ {j : Scope stdAlgSig} {b : ByteArray} {t : Body j},
        decodeScopedTermBytes? j b = some t → 0 < b.size := by
      intro j b t hd
      unfold decodeScopedTermBytes? wordCodeTree? at hd
      obtain ⟨tree, hTree, _⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨ns, hNs, _⟩ := Option.bind_eq_some_iff.mp hTree
      unfold decodeArena? at hNs
      cases b with
      | mk arr =>
        cases hb : arr.size with
        | zero =>
          obtain rfl : arr = #[] := Array.eq_empty_of_size_eq_zero hb
          have hRd0 : Aurora.MicroKernel.AuroracMicro.rdU16 ⟨#[]⟩ 0 = none := rfl
          rw [hRd0] at hNs
          cases hNs
        | succ k =>
          show 0 < arr.size
          rw [hb]
          exact Nat.zero_lt_succ k
    have hW := boxedToPackedSoa_reified_direct_migration_witness st Syntax.StepObs.empty
    refine ⟨wire, cert, hEnc, hWireAdm, hFrontRun, hStale,
      by dsimp only [ReifiedSkewRatchetCert.toFinderUpgradeCostClaim]; rw [hHdr]; rfl,
      rfl, hHdr,
      hNonEmpty hSound.2.2.1, hNonEmpty hSound.2.2.2.1,
      hNonEmpty hSound.2.2.2.2.1, hNonEmpty hSound.2.2.2.2.2.1,
      ?_, ?_⟩
    · rw [hHdr]; exact hW.2.2.2.2.2.2.2.2.2.1
    · rw [hHdr]; exact hW.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Closed 0-binder witness jointly establishing `FirstOrderFloorSpec.FloorInv` and
`FirstOrderFloorSpec.userWitValid` on `⟨40, 60, 0, 0⟩` with holder-0 claim `40#32`, and applying
`reifiedSkewRatchet_direct_migrate_and_exit_sound` end to end on the certificate that
`decodeAndAdmitReifiedSkewBytes?` admits from the encoded wire payload:
1. the in-flight boxed words `cOld` denote `⟨40, 60, 0, 0⟩`;
2. `execDirectWordMigration` on `cOld` returns the named packed words `migrated`, which also
   denote `⟨40, 60, 0, 0⟩`;
3. `execDirectReifiedExit` runs on those same words `migrated` and reaches words satisfying
   `FloorInv ∧ ExitTarget` with a valid concrete witness. -/
theorem reifiedSkewRatchet_boxedToSoa_closed_witness :
    let finder : Aurora.Prelude.Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
    let oldDig : Digest256 := ⟨0xa1, 0xb2, 0xc3, 0xd4⟩
    let st := Aurora.OS.witnessGenesisFloorLive.exitState
    let cOld : BoxedWordsTy.denote := ((30#64, 60#64), ((0#64, 0#64), 10#64))
    let migrated : PackedSoaWordsTy.denote :=
      (0x0000003c00000028#64, 0x0000000000000000#64)
    closedWordPocketVaultSpec.FloorInv ⟨40, 60, 0, 0⟩ ∧
    closedWordPocketVaultSpec.userWitValid ⟨40, 60, 0, 0⟩
      (40#32 : (Ty.word (Sig := stdAlgSig) 32).denote) ∧
    wordBoxedToAbstract cOld = ⟨40, 60, 0, 0⟩ ∧
    wordSoaToAbstract migrated = ⟨40, 60, 0, 0⟩ ∧
    ∃ (wire : ReifiedSkewWirePayload)
      (cert : ReifiedSkewRatchetCert wordPocketVaultSpec
        wordBoxedOldEndpoint wordPackedSoaNewEndpoint reifiedBoxedToSoaBudgets FlushedQuadTy)
      (witWords : (Ty.word (Sig := stdAlgSig) 32).denote)
      (exitedWords : PackedSoaWordsTy.denote) (st₄ : MachineState),
      encodeReifiedSkewHeaderBytes? finder oldDig reifiedBoxedToSoaHeader = some wire ∧
      decodeAndAdmitReifiedSkewBytes?
        reifiedBoxedToSoaBudgets oldDig finder wire matchBoxedToSoaDecodedHeader = some cert ∧
      (execDirectWordMigration cert.header.flushTerm cert.header.migrateTerm cOld st).1 =
        .ok migrated st ∧
      (execDirectReifiedExit cert.header.realizerTerm cert.header.exitTerm migrated 40#32 st).1 =
        .ok (witWords, exitedWords) st₄ ∧
      wordPackedSoaNewEndpoint.witValid exitedWords witWords ∧
      closedWordPocketVaultSpec.FloorInv (wordSoaToAbstract exitedWords) ∧
      closedWordPocketVaultSpec.ExitTarget (wordSoaToAbstract exitedWords) := by
  intro finder oldDig st cOld migrated
  have hFloor₀ : wordPocketVaultSpec.FloorInv ⟨40, 60, 0, 0⟩ := rfl
  have hUw₀ : wordPocketVaultSpec.userWitValid ⟨40, 60, 0, 0⟩ 40#32 := ⟨by decide, rfl⟩
  have hDecMig : wordSoaToAbstract migrated = ⟨40, 60, 0, 0⟩ := by
    change wordSoaToAbstract (0x0000003c00000028#64, 0x0000000000000000#64) = _
    rw [← packPair32_40_60, ← packPair32_0_0]
    exact wordSoaToAbstract_encodeWordSoa
      ⟨⟨40, 60, 0, 0⟩, by decide, by decide, by decide, by decide⟩
  obtain ⟨wire, cert, hEnc, hAdm, _, _, _, _, _, _, _, _, _, hMigW, _⟩ :=
    boxedToPackedSoa_wire_roundtrip_admitted_witness st
  let rOld₀ : BoundedTwoPocket := ⟨⟨40, 60, 0, 0⟩, by decide, by decide, by decide, by decide⟩
  have hfOld :
      wordBoxedOldEndpoint.catOn.Hom (wordBoxedOldEndpoint.impl.rConcreteState rOld₀) cOld :=
    ⟨⟨rfl, by decide, by decide⟩⟩
  have hSound := reifiedSkewRatchet_direct_migrate_and_exit_sound cert rOld₀ cOld hfOld 40#32
    hFloor₀ hUw₀ st Syntax.StepObs.empty
  obtain ⟨newWords, st₂, rNew, hMigOk, _, _, _, _, witWords, exitedWords, st₄, rExit,
          hExitOk, _, hWitEx, hExEq, hFlEx, hTgEx⟩ :=
    hSound.2.2.2.2.2.2.2.2.2.2
  have hPair : (StepOutcome.ok newWords st₂ : StepOutcome PackedSoaWordsTy.denote) =
      .ok migrated st := hMigOk.symm.trans hMigW
  injection hPair with hNW hS
  subst hNW; subst hS
  have hAbsEx :
      wordSoaToAbstract exitedWords = wordPackedSoaNewEndpoint.impl.rAbstractState rExit := by
    rw [hExEq]; rfl
  refine ⟨hFloor₀, hUw₀, rfl, hDecMig, wire, cert, witWords, exitedWords, st₄,
    hEnc, hAdm, hMigW, hExitOk, hWitEx, ?_, ?_⟩
  · change wordPocketVaultSpec.FloorInv (wordSoaToAbstract exitedWords)
    rw [hAbsEx]; exact hFlEx
  · change wordPocketVaultSpec.ExitTarget (wordSoaToAbstract exitedWords)
    rw [hAbsEx]; exact hTgEx

end WireAdmission

end Aurora.OS.Evolution

end
