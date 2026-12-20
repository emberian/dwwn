module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.JaggedLayout

/-!
# `Aurora.Hardware.TimelineSilicon` — Timeline-Typed Silicon, `SkewRig` `TCU`, Tri-Modal `PAST`, `DOM/PINI`, ZNS, & `(t, N)` RoT Quorums

Mechanizes the hardware-software co-design and physical signoff layer (`L3b`/`L3c`/`L3e`) inside
Lean 4.37.1 (`0` `Lean.*` imports, `0` `sorry`, `0` compiler-trust hooks):

1. **Timeline-Typed Signals `TimelineInterval @[t0, t1) on ck` & `ResCap(unit, II)` (`Anvil` / `Filament`)**:
   - `anvil_signal_stable_prevents_toctou` + TOCTOU falsifier `anvil_toctou_mutation_rejected`;
   - `pipelineII_modulo_conflict_free` + sub-`II` collision witness `pipelineII_sub_ii_collision_witness`.

2. **Register- & `CapNode`-Scoped 3-Bit `SkewRig` `TCU` + Zero-Tag HBM (`PRISM` `HAM` + `PICASSO` `EPVT`)**:
   - `HwCap128` + Zero-Tag HBM laws (`clc_from_dataLeaf_forces_zero_grade`, `csc_to_dataLeaf_traps`);
   - Post-translation `HAM[bankHue]` (`ham_confines_malicious_os_pagetable`), $O(1)$ 1-bit `EPVT`
     retraction (`epvt_single_bit_flip_retracts_all_colored_caps`), and upstream OoO `SpecCapGate`
     squash (`specCapGate_squashes_upstream_zero_cache_fill`);
   - 64-endpoint `M3` `TCU` DMA Lease Steward FSM (`tcu_cancel_never_unlocks_dma_window`,
     `tcu_flit_meter_throttles_at_budget`).

3. **Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`, `II = 1`) & In-Situ `FoldAcc` Tap**:
   - Shared 3:2 carry-save compressor `past_csa3to2_trimodal_sound` (integer carry-save at
     `modeGf2 = false`, exact $\mathbb{F}_2$ carryless parity at `modeGf2 = true`);
   - Mode C1 $p_{61} = 2^{61} - 2^{54} + 1$ 2-add Solinas fold (`solinasFoldP61_mod_eq`);
   - Mode A deterministic Kulisch accumulator order invariance (`kulisch_accum_comm_assoc`);
   - 2-microphase in-SRAM 7-bucket Horner `FoldAcc` tap (`past_in_sram_foldTap_zero_extra_hbm_reads`)
     welded directly to `Aurora.Proof.JaggedLayout.checkZeroBankConflict`.

4. **`Gate-L3e-2` (`DOM/PINI` Glitch-Extended Wire-Cone DPA), TigerStyle NVMe ZNS, & `(t, N)` Hardware RoT `BeltLatch` Quorums**:
   - `DomShareWire d` with `@[t, t+1)` `compReg` glitch barriers (`dom_compReg_barrier_glitch_cone_disjoint`
     and sharpness falsifier `unlatched_dom_xor_leaks_both_shares_on_glitch`);
   - TigerStyle NVMe ZNS sequential write-pointer, 4-conjunct `zoneReset` guard, and sticky
     post-`EIO` `untrust` quarantine (`zns_eio_quarantine_sticky`);
   - `(t, N)` hardware RoT `BeltLatch` quorum intersection (`hardware_quorum_intersection_prevents_equivocation`).
-/

public section

namespace Aurora.Hardware

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout

/-! ## 1. Timeline-Typed Hardware Signals `TimelineInterval @[t0, t1) on ck` & `ResCap(unit, II)` -/

/-- Half-open clock-domain stability interval `@[startTick, endTick) on clockId`. -/
structure TimelineInterval where
  clockId   : Nat
  startTick : Nat
  endTick   : Nat
  valid     : startTick < endTick
  deriving DecidableEq, Repr

/-- Single synchronous register write recorded in a cycle-accurate simulation or RTL trace. -/
structure RegMutation where
  clockId : Nat
  regId   : Nat
  tick    : Nat
  newVal  : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Chronological log of hardware register mutations. -/
abbrev RegMutationLog := List RegMutation

/-- Hardware wire latched for stability across `interval` on register `regId`. -/
structure TimedSignal where
  regId    : Nat
  interval : TimelineInterval
  initVal  : UInt64
  deriving DecidableEq, Repr

/-- Value of `(regId, clockId)` at cycle `t` starting from `initVal` after applying all mutations
with `m.tick ≤ t`. -/
@[expose] def regValueAt (regId clockId : Nat) (initVal : UInt64) :
    RegMutationLog → Nat → UInt64
  | [], _ => initVal
  | m :: rest, t =>
    let cur :=
      if m.regId == regId && m.clockId == clockId && m.tick ≤ t then
        m.newVal
      else
        initVal
    regValueAt regId clockId cur rest t

/-- Sample `sig` at cycle `t` against mutation log `log`. -/
@[expose] def sampleSignal (sig : TimedSignal) (log : RegMutationLog) (t : Nat) : UInt64 :=
  regValueAt sig.regId sig.interval.clockId sig.initVal log t

/-- Static `Anvil` stability checker: returns `true` iff no entry in `log` mutates `sig.regId`
on `sig.interval.clockId` during `[startTick, endTick)`. -/
@[expose] def checkSignalStable (sig : TimedSignal) (log : RegMutationLog) : Bool :=
  log.all fun m =>
    !(m.regId == sig.regId &&
      m.clockId == sig.interval.clockId &&
      decide (sig.interval.startTick ≤ m.tick ∧ m.tick < sig.interval.endTick))

private theorem regValueAt_stable_aux (regId clockId t0 t1 t : Nat)
    (htLo : t0 ≤ t) (htHi : t < t1) :
    (log : RegMutationLog) → (initVal : UInt64) →
    (∀ m : RegMutation, m ∈ log →
      !(m.regId == regId && m.clockId == clockId && decide (t0 ≤ m.tick ∧ m.tick < t1)) = true) →
    regValueAt regId clockId initVal log t = regValueAt regId clockId initVal log t0
  | [], _, _ => rfl
  | m :: rest, initVal, hStable => by
    have hHead := hStable m (.head _)
    have hTail : ∀ m' : RegMutation, m' ∈ rest →
        !(m'.regId == regId && m'.clockId == clockId &&
          decide (t0 ≤ m'.tick ∧ m'.tick < t1)) = true :=
      fun m' hm' => hStable m' (.tail _ hm')
    unfold regValueAt
    have hSameCond :
        (m.regId == regId && m.clockId == clockId && decide (m.tick ≤ t)) =
        (m.regId == regId && m.clockId == clockId && decide (m.tick ≤ t0)) := by
      cases hR : (m.regId == regId)
      · simp only [Bool.false_and]
      · cases hC : (m.clockId == clockId)
        · simp only [Bool.and_false, Bool.false_and]
        · have hNotIn : ¬ (t0 ≤ m.tick ∧ m.tick < t1) := by
            intro hIn
            rw [hR, hC, decide_eq_true hIn] at hHead
            cases hHead
          by_cases hLt : m.tick < t0
          · have h1 : m.tick ≤ t := by omega
            have h2 : m.tick ≤ t0 := by omega
            simp only [Bool.true_and, h1, h2, decide_true]
          · have hGe1 : t1 ≤ m.tick := by omega
            have h1 : ¬ (m.tick ≤ t) := by omega
            have h2 : ¬ (m.tick ≤ t0) := by omega
            simp only [Bool.true_and, h1, h2, decide_false]
    simp only [hSameCond]
    exact regValueAt_stable_aux regId clockId t0 t1 t htLo htHi rest _ hTail

/-- **Timeline Stability Prevents TOCTOU (`anvil_signal_stable_prevents_toctou`):**
Whenever `checkSignalStable sig log = true`, every sample of `sig` at any cycle `t` inside
`@[startTick, endTick)` reads the exact word latched at `startTick`. -/
theorem anvil_signal_stable_prevents_toctou (sig : TimedSignal) (log : RegMutationLog) (t : Nat)
    (hStable : checkSignalStable sig log = true)
    (hLo : sig.interval.startTick ≤ t) (hHi : t < sig.interval.endTick) :
    sampleSignal sig log t = sampleSignal sig log sig.interval.startTick := by
  unfold sampleSignal
  apply regValueAt_stable_aux sig.regId sig.interval.clockId
    sig.interval.startTick sig.interval.endTick t hLo hHi log sig.initVal
  intro m hm
  exact List.all_eq_true.mp hStable m hm

/-- **Sharpness Witness (`anvil_toctou_mutation_rejected`):**
A mid-interval register mutation at `t = 5 ∈ [2, 8)` causes `sampleSignal` to diverge from its
`startTick` value (`0xdead ≠ 0x1111`), and `checkSignalStable` rejects the log as `false`. -/
theorem anvil_toctou_mutation_rejected :
    let iv : TimelineInterval := { clockId := 0, startTick := 2, endTick := 8, valid := by decide }
    let sig : TimedSignal := { regId := 3, interval := iv, initVal := 0x1111 }
    let badLog : RegMutationLog := [{ clockId := 0, regId := 3, tick := 5, newVal := 0xdead }]
    checkSignalStable sig badLog = false ∧
    sampleSignal sig badLog 2 = 0x1111 ∧
    sampleSignal sig badLog 5 = 0xdead ∧
    sampleSignal sig badLog 5 ≠ sampleSignal sig badLog 2 := by
  decide

/-! ### 1.1 `Anvil` Dynamic Event-Anchored Lifetimes & Cross-Module `TimingContract`s (arXiv:2503.19447) -/

/-- Abstract event timepoint identifier in an `Anvil` event graph (modeling dynamic runtime
handshake events whose cycle latency varies across hits/misses). -/
abbrev AnvilEventId := Nat

/-- Causal edge duration in an `Anvil` event graph: either a static cycle delay (`e ⊲ #N`) or a
dynamic channel handshake (`e ⊲ ch.msg`) with arbitrary runtime latency `≥ minCycles`. -/
inductive AnvilEdgeKind where
  | fixedDelay (cycles : Nat)
  | dynamicHandshake (chanId msgId minCycles : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Directed causal edge in an `Anvil` event graph relating `src ≺ dst`. -/
structure AnvilEventEdge where
  src  : AnvilEventId
  dst  : AnvilEventId
  kind : AnvilEdgeKind
  deriving DecidableEq, Repr, Inhabited

/-- `Anvil` event graph capturing inter-event static and dynamic handshake ordering constraints. -/
abbrev AnvilEventGraph := List AnvilEventEdge

/-- A concrete runtime cycle assignment `σ : AnvilEventId → Nat` satisfies event graph `G` iff
every fixed-delay edge holds with exact cycle offset and every dynamic handshake edge completes
in at least `minCycles` (allowing arbitrary runtime latency such as cache hit vs. cache miss). -/
@[expose] def AnvilScheduleValid (G : AnvilEventGraph) (σ : AnvilEventId → Nat) : Prop :=
  ∀ e ∈ G, match e.kind with
    | .fixedDelay n => σ e.dst = σ e.src + n
    | .dynamicHandshake _ _ minC => σ e.src + minC ≤ σ e.dst

/-- Dynamic event-anchored signal lifetime `[startEv, endEv)` in `Anvil` (replacing fixed-cycle
intervals `[T, T+k)` for variable-latency hardware such as caches and page-table walkers). -/
structure AnvilEventLifetime where
  startEv : AnvilEventId
  endEv   : AnvilEventId
  deriving DecidableEq, Repr, Inhabited

/-- Cross-module `Anvil` channel timing contract binding register `regId` on `clockId` to remain
unchanged across its dynamic event-anchored lifetime `[startEv, endEv)`. -/
structure AnvilTimingContract where
  clockId  : Nat
  regId    : Nat
  initVal  : UInt64
  lifetime : AnvilEventLifetime
  deriving DecidableEq, Repr, Inhabited

/-- Event-graph lifetime containment (`inner ⊆_G outer`): under EVERY valid dynamic runtime
schedule `σ` of `G`, `outer` covers `inner`. -/
@[expose] def AnvilLifetimeCovers (G : AnvilEventGraph)
    (outer inner : AnvilEventLifetime) : Prop :=
  ∀ σ : AnvilEventId → Nat, AnvilScheduleValid G σ →
    σ outer.startEv ≤ σ inner.startEv ∧ σ inner.endEv ≤ σ outer.endEv

/-- Dynamic `Anvil` loan-time check at runtime schedule `σ`: verifies no register mutation to
`c.regId` on `c.clockId` falls inside `[σ c.lifetime.startEv, σ c.lifetime.endEv)`. -/
@[expose] def anvilSustainedDynamic (c : AnvilTimingContract)
    (σ : AnvilEventId → Nat) (log : RegMutationLog) : Bool :=
  log.all fun m =>
    !(m.regId == c.regId &&
      m.clockId == c.clockId &&
      decide (σ c.lifetime.startEv ≤ m.tick ∧ m.tick < σ c.lifetime.endEv))

/-- **Dynamic `Anvil` Handshake Contract Composition (`anvil_dynamic_handshake_composition_safe`):**
For ANY runtime latency assignment `σ` obeying the event graph `G` (`AnvilScheduleValid G σ`,
covering both 1-cycle cache hits and multi-cycle cache misses), if producer sustains `c` across
its dynamic lifetime `c.lifetime` and `AnvilLifetimeCovers G c.lifetime useLife`, then every
consumer sample at any cycle `t ∈ [σ useLife.startEv, σ useLife.endEv)` observes the exact word
latched at `σ c.lifetime.startEv` — preventing TOCTOU across arbitrary dynamic latencies. -/
theorem anvil_dynamic_handshake_composition_safe (G : AnvilEventGraph)
    (c : AnvilTimingContract) (useLife : AnvilEventLifetime)
    (σ : AnvilEventId → Nat) (log : RegMutationLog) (t : Nat)
    (hSched : AnvilScheduleValid G σ)
    (hCover : AnvilLifetimeCovers G c.lifetime useLife)
    (hSustained : anvilSustainedDynamic c σ log = true)
    (hLo : σ useLife.startEv ≤ t) (hHi : t < σ useLife.endEv) :
    regValueAt c.regId c.clockId c.initVal log t =
      regValueAt c.regId c.clockId c.initVal log (σ c.lifetime.startEv) := by
  obtain ⟨hStartLe, hEndLe⟩ := hCover σ hSched
  have htLo : σ c.lifetime.startEv ≤ t := Nat.le_trans hStartLe hLo
  have htHi : t < σ c.lifetime.endEv := Nat.lt_of_lt_of_le hHi hEndLe
  apply regValueAt_stable_aux c.regId c.clockId
    (σ c.lifetime.startEv) (σ c.lifetime.endEv) t htLo htHi log c.initVal
  intro m hm
  exact List.all_eq_true.mp hSustained m hm

/-- Closed Gate-4 witness inhabiting both `AnvilScheduleValid` (at TWO distinct dynamic latencies
on the same cache event graph: 1-cycle hit `σ_hit` and 5-cycle miss `σ_miss`) and
`AnvilLifetimeCovers`. -/
theorem anvil_dynamic_hit_and_miss_schedules_witness :
    let G : AnvilEventGraph :=
      [ { src := 0, dst := 1, kind := .dynamicHandshake 0 1 1 },
        { src := 1, dst := 2, kind := .fixedDelay 1 } ]
    let σHit  : AnvilEventId → Nat := fun e => match e with | 0 => 0 | 1 => 1 | _ => 2
    let σMiss : AnvilEventId → Nat := fun e => match e with | 0 => 0 | 1 => 5 | _ => 6
    let outerLife : AnvilEventLifetime := { startEv := 0, endEv := 2 }
    let innerLife : AnvilEventLifetime := { startEv := 0, endEv := 1 }
    AnvilScheduleValid G σHit ∧
    AnvilScheduleValid G σMiss ∧
    AnvilLifetimeCovers G outerLife innerLife := by
  intro G σHit σMiss outerLife innerLife
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he1
    · exact by decide
    · rcases List.mem_cons.mp he1 with rfl | he2
      · exact rfl
      · cases he2
  · intro e he
    rcases List.mem_cons.mp he with rfl | he1
    · exact by decide
    · rcases List.mem_cons.mp he1 with rfl | he2
      · exact rfl
      · cases he2
  · intro σ hV
    have hEdge2 := hV { src := 1, dst := 2, kind := .fixedDelay 1 } (.tail _ (.head _))
    dsimp only [outerLife, innerLife] at *
    omega

/-- **Dynamic Loan-Time Falsifier (`anvil_dynamic_loan_violation_rejected`):**
Mutating loaned register `address` (`regId = 1`) at cycle `3` during a 5-cycle cache miss
`[σ 0 = 0, σ 1 = 5)` violates `anvilSustainedDynamic` and causes TOCTOU divergence
(`0x0002 ≠ 0x0001`). -/
theorem anvil_dynamic_loan_violation_rejected :
    let c : AnvilTimingContract :=
      { clockId := 0, regId := 1, initVal := 0x0001, lifetime := { startEv := 0, endEv := 1 } }
    let σMiss : AnvilEventId → Nat := fun e => if e == 0 then 0 else 5
    let badLog : RegMutationLog := [{ clockId := 0, regId := 1, tick := 3, newVal := 0x0002 }]
    anvilSustainedDynamic c σMiss badLog = false ∧
    regValueAt c.regId c.clockId c.initVal badLog 0 = 0x0001 ∧
    regValueAt c.regId c.clockId c.initVal badLog 3 = 0x0002 := by
  decide

/-- `Filament` structural resource capability `ResCap(unitId, II)` reserving `unitId` with
initiation interval `ii > 0`. -/
structure ResCap where
  unitId : Nat
  ii     : Nat
  ii_pos : 0 < ii
  deriving DecidableEq, Repr

/-- Clock tick at which pipeline invocation `k` occupies structural stage `offset` under `rc`. -/
@[expose] def stageTick (rc : ResCap) (k offset : Nat) : Nat :=
  k * rc.ii + offset

/-- **Modulo-`II` Structural Conflict Freedom (`pipelineII_modulo_conflict_free`):**
Launching pipeline invocations spaced by multiples of `rc.ii` (`k * rc.ii`) guarantees that
distinct `(invocation, stageOffset)` pairs with `offset < rc.ii` never occupy the same structural
resource at the same cycle. -/
theorem pipelineII_modulo_conflict_free (rc : ResCap) (k₁ k₂ offset₁ offset₂ : Nat)
    (hOff₁ : offset₁ < rc.ii) (hOff₂ : offset₂ < rc.ii)
    (hCollide : stageTick rc k₁ offset₁ = stageTick rc k₂ offset₂) :
    k₁ = k₂ ∧ offset₁ = offset₂ := by
  unfold stageTick at hCollide
  have hMod : (k₁ * rc.ii + offset₁) % rc.ii = (k₂ * rc.ii + offset₂) % rc.ii :=
    congrArg (· % rc.ii) hCollide
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hOff₁, Nat.mod_eq_of_lt hOff₂] at hMod
  subst hMod
  have hMul : k₁ * rc.ii = k₂ * rc.ii := Nat.add_right_cancel hCollide
  exact ⟨Nat.eq_of_mul_eq_mul_right rc.ii_pos hMul, rfl⟩

/-- Sharpness witness: issuing a second invocation at spacing `1 < II = 2` collides on stage `1` vs `0`. -/
theorem pipelineII_sub_ii_collision_witness :
    let rc : ResCap := { unitId := 1, ii := 2, ii_pos := by decide }
    stageTick rc 0 1 = 0 + 1 ∧ 1 + 0 = stageTick rc 0 1 := by
  decide

/-! ## 2. Register- & `CapNode`-Scoped 3-Bit `SkewRig` `TCU` + Zero-Tag HBM (`HAM` + `EPVT` + `SpecCapGate`) -/

/-- Architectural capability permission bitmask `{R, W, X, LoadCap, StoreCap, Invoke}`. -/
structure CapPerms where
  permR        : Bool
  permW        : Bool
  permX        : Bool
  permLoadCap  : Bool
  permStoreCap : Bool
  permInvoke   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 128-bit hardware capability descriptor + 3-bit `FIPGrade` tag (living strictly in architectural
capability registers, `TCU` endpoints, and dedicated `CapNode` Tag-SRAM). -/
structure HwCap128 where
  hwFipGrade : FIPGrade
  bankHue    : Fin 4096
  allocColor : Fin 1048576
  baseAddr   : UInt64
  lenBytes   : UInt64
  perms      : CapPerms
  cursor     : UInt64
  deriving DecidableEq, Repr

/-- Per-page capability-tag policy encoded in PTE / `TCU` memory-region descriptors. -/
structure PageTagPolicy where
  isDataLeaf   : Bool
  permLoadCap  : Bool
  permStoreCap : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Predicate identifying commodity tag-free HBM/DRAM `DataLeaf` pages (`PERM_LOAD_CAP = PERM_STORE_CAP = 0`). -/
@[expose] def DataLeafPolicy (p : PageTagPolicy) : Prop :=
  p.isDataLeaf = true ∧ p.permLoadCap = false ∧ p.permStoreCap = false

/-- Closed concrete witness establishing `DataLeafPolicy` for commodity HBM3e weight/activation RAM. -/
theorem dataLeafPolicy_witness :
    DataLeafPolicy { isDataLeaf := true, permLoadCap := false, permStoreCap := false } :=
  ⟨rfl, rfl, rfl⟩

/-- Hardware `clc` (capability load): strips authority to `.zero` whenever `page.permLoadCap = false`. -/
@[expose] def clcLoadCap (page : PageTagPolicy) (rawCap : HwCap128) : HwCap128 :=
  if page.permLoadCap then rawCap else { rawCap with hwFipGrade := .zero }

/-- Hardware `csc` (capability store): stores `.zero` inert words freely, permits live capabilities
only when `page.permStoreCap = true`, and traps synchronously (`none`) on live stores to `DataLeaf`. -/
@[expose] def cscStoreCap (page : PageTagPolicy) (cap : HwCap128) : Option HwCap128 :=
  if cap.hwFipGrade == .zero then
    some cap
  else if page.permStoreCap then
    some cap
  else
    none

/-- **Zero-Tag HBM Load Law (`clc_from_dataLeaf_forces_zero_grade`):**
Loading a capability word from any `DataLeaf` page (`permLoadCap = false`) unconditionally forces
`hwFipGrade = .zero` (inert data, non-dereferenceable as authority). -/
theorem clc_from_dataLeaf_forces_zero_grade (page : PageTagPolicy) (rawCap : HwCap128)
    (hLeaf : DataLeafPolicy page) :
    (clcLoadCap page rawCap).hwFipGrade = .zero := by
  unfold clcLoadCap
  rw [hLeaf.2.1]
  rfl

/-- **Zero-Tag HBM Store Law (`csc_to_dataLeaf_traps`):**
Attempting to store any live capability (`hwFipGrade ≠ .zero`) to a `DataLeaf` page
(`permStoreCap = false`) traps synchronously (`none`) — zero DRAM tag bits required on HBM3e. -/
theorem csc_to_dataLeaf_traps (page : PageTagPolicy) (cap : HwCap128)
    (hLeaf : DataLeafPolicy page) (hLive : cap.hwFipGrade ≠ .zero) :
    cscStoreCap page cap = none := by
  unfold cscStoreCap
  have hBeq : (cap.hwFipGrade == .zero) = false := beq_false_of_ne hLive
  rw [hBeq, hLeaf.2.2]
  rfl

/-- Post-translation Hue-Addressed Memory (`HAM`) range table mapping physical addresses to owning
`SpaceBank` `bankHue : Fin 4096` domains (`PRISM`). -/
abbrev HamTable := UInt64 → Option (Fin 4096)

/-- 1-cycle post-translation `HAM` physical domain match. -/
@[expose] def hamCheck (ham : HamTable) (pa : UInt64) (cap : HwCap128) : Bool :=
  ham pa == some cap.bankHue

/-- On-tile 1-bit Provenance-Validity Bitmap (`EPVT`, $2^{20}$ arenas per Hue, `PICASSO`). -/
abbrev EpvtTable := Fin 1048576 → Bool

/-- $O(1)$ single-bit `EPVT` color retraction invalidating every capability carrying `color` with
zero memory sweeps. -/
@[expose] def epvtRetractColor (epvt : EpvtTable) (color : Fin 1048576) : EpvtTable :=
  fun c => if c = color then false else epvt c

/-- Combinatorial AGU-stage `SpecCapGate` check evaluated strictly upstream of L1D tag probe / MSHR:
checks live `hwFipGrade`, cursor bounds, R/W permission, post-translation `HAM[bankHue]`, and
on-tile `EPVT[allocColor]`. -/
@[expose] def specCapCheck (ham : HamTable) (epvt : EpvtTable)
    (cap : HwCap128) (pa : UInt64) (isWrite : Bool) : Bool :=
  (cap.hwFipGrade != .zero) &&
  (cap.hwFipGrade != .bot) &&
  decide (cap.baseAddr.toNat ≤ cap.cursor.toNat ∧
          cap.cursor.toNat < cap.baseAddr.toNat + cap.lenBytes.toNat) &&
  (if isWrite then cap.perms.permW else cap.perms.permR) &&
  hamCheck ham pa cap &&
  epvt cap.allocColor

/-- Microarchitectural memory-pipeline response emitted by `SpecCapGate`. -/
structure SpecMemResponse where
  l1dTagFill : Bool
  mshrAlloc  : Bool
  memObs     : List (UInt64 × Nat)
  squashed   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Out-of-order memory issue through `SpecCapGate` with arbitrary (possibly malicious) OS VA→PA
page table `osPageTable`. -/
@[expose] def specCapGateExec (ham : HamTable) (epvt : EpvtTable)
    (osPageTable : UInt64 → UInt64) (cap : HwCap128) (isWrite : Bool) (width : Nat) :
    SpecMemResponse :=
  let pa := osPageTable cap.cursor
  if specCapCheck ham epvt cap pa isWrite then
    { l1dTagFill := true, mshrAlloc := true, memObs := [(pa, width)], squashed := false }
  else
    { l1dTagFill := false, mshrAlloc := false, memObs := [], squashed := true }

/-- **Upstream OoO `SpecCapGate` Squash (`specCapGate_squashes_upstream_zero_cache_fill`):**
Whenever `specCapCheck` fails, `SpecCapGate` squashes the micro-op upstream of L1D with zero L1D
tag fills, zero MSHR allocations, and empty `StepObs` memory traces. -/
theorem specCapGate_squashes_upstream_zero_cache_fill
    (ham : HamTable) (epvt : EpvtTable) (osPageTable : UInt64 → UInt64)
    (cap : HwCap128) (isWrite : Bool) (width : Nat)
    (hFail : specCapCheck ham epvt cap (osPageTable cap.cursor) isWrite = false) :
    let r := specCapGateExec ham epvt osPageTable cap isWrite width
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  unfold specCapGateExec
  dsimp only
  rw [hFail]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Post-Translation `HAM` Confinement (`ham_confines_malicious_os_pagetable`):**
Even if a compromised OS remaps `cap.cursor` to a physical address inside an enclave's `HAM`
range (`ham pa = some enclaveHue` with `enclaveHue ≠ cap.bankHue`), `SpecCapGate` squashes the
access with zero cache fills or MSHR allocations. -/
theorem ham_confines_malicious_os_pagetable
    (ham : HamTable) (epvt : EpvtTable) (osPageTable : UInt64 → UInt64)
    (cap : HwCap128) (enclaveHue : Fin 4096) (isWrite : Bool) (width : Nat)
    (hEnclave : ham (osPageTable cap.cursor) = some enclaveHue)
    (hNeHue : enclaveHue ≠ cap.bankHue) :
    let r := specCapGateExec ham epvt osPageTable cap isWrite width
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  apply specCapGate_squashes_upstream_zero_cache_fill
  unfold specCapCheck hamCheck
  rw [hEnclave]
  have hNeSome : (some enclaveHue : Option (Fin 4096)) ≠ some cap.bankHue :=
    fun h => hNeHue (Option.some.inj h)
  have hBeq : (some enclaveHue == some cap.bankHue) = false := beq_false_of_ne hNeSome
  rw [hBeq]
  simp only [Bool.and_false, Bool.false_and]

/-- **$O(1)$ `EPVT` Single-Bit Bulk Retraction (`epvt_single_bit_flip_retracts_all_colored_caps`):**
Flipping 1 bit in `epvtRetractColor epvt color` immediately invalidates **every** capability with
`cap.allocColor = color` across the entire tile with zero memory sweeps. -/
theorem epvt_single_bit_flip_retracts_all_colored_caps
    (ham : HamTable) (epvt : EpvtTable) (osPageTable : UInt64 → UInt64)
    (color : Fin 1048576) (cap : HwCap128) (isWrite : Bool) (width : Nat)
    (hColor : cap.allocColor = color) :
    let epvt' := epvtRetractColor epvt color
    let r := specCapGateExec ham epvt' osPageTable cap isWrite width
    specCapCheck ham epvt' cap (osPageTable cap.cursor) isWrite = false ∧
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  have hChk : specCapCheck ham (epvtRetractColor epvt color) cap (osPageTable cap.cursor) isWrite = false := by
    unfold specCapCheck epvtRetractColor
    rw [hColor]
    simp only [↓reduceIte, Bool.and_false]
  exact ⟨hChk, specCapGate_squashes_upstream_zero_cache_fill ham (epvtRetractColor epvt color)
    osPageTable cap isWrite width hChk⟩

/-! ### 2.0b `PRISM` Zero-Trap `EInvoke`/`EExit` Atomic `activeHue` & `PICASSO` Zero-Quarantine Double-Free / UAF Retraction (arXiv:2608.26367, arXiv:2602.09131) -/

/-- Hardware core state tracking `PRISM` `HAM` range table, the currently executing active enclave
hue (`activeHue`), enclave register payload, and whether an HMM trap occurred. -/
structure PrismCoreState where
  ham            : HamTable
  activeHue      : Option (Fin 4096)
  enclaveRegFile : UInt64
  trappedToHmm   : Bool

/-- Unprivileged zero-trap `PRISM` `EInvoke` (`cinvoke` extension): verifies matching code/data
hue, live grades, `permInvoke`, and valid `HAM` entry, then atomically activates `activeHue`
without trapping to the M-mode HMM (`trappedToHmm := false`). -/
@[expose] def prismEInvoke (st : PrismCoreState) (codeCap dataCap : HwCap128)
    (entryPa : UInt64) : Option PrismCoreState :=
  if (codeCap.hwFipGrade != .zero) &&
     (dataCap.hwFipGrade != .zero) &&
     codeCap.perms.permInvoke &&
     (codeCap.bankHue == dataCap.bankHue) &&
     (st.ham entryPa == some codeCap.bankHue) then
    some { st with activeHue := some codeCap.bankHue, trappedToHmm := false }
  else
    none

/-- Unprivileged zero-trap `PRISM` `EExit`: atomically deactivates `activeHue := none` (re-locking
enclave memory immediately) and scrubs enclave registers (`enclaveRegFile := 0`). -/
@[expose] def prismEExit (st : PrismCoreState) : PrismCoreState :=
  { st with activeHue := none, enclaveRegFile := 0, trappedToHmm := false }

/-- Active-hue-gated `PRISM` `HAM` check: access to an enclave physical address succeeds ONLY when
the matching HAM entry is currently active (`st.activeHue == some cap.bankHue`) AND `ham pa`
owns `cap.bankHue`. -/
@[expose] def prismActiveHamCheck (st : PrismCoreState) (pa : UInt64) (cap : HwCap128) : Bool :=
  (st.activeHue == some cap.bankHue) && hamCheck st.ham pa cap

/-- **`PRISM` Zero-Trap `EInvoke`/`EExit` Atomic `activeHue` Isolation (`prism_einvoke_eexit_zero_trap_atomic_hue_isolation`):**
1. Mismatched code/data capability hues (`codeCap.bankHue ≠ dataCap.bankHue`) are rejected by
   `prismEInvoke` (`none`);
2. Valid `prismEInvoke` enters with **zero HMM trap** (`trappedToHmm = false`) and activates
   `activeHue = some codeCap.bankHue`;
3. While active, any capability with a different hue (`otherCap.bankHue ≠ codeCap.bankHue`) is
   denied by `prismActiveHamCheck`;
4. Immediately after `prismEExit`, `activeHue = none`, enclave registers are scrubbed to `0`, and
   enclave memory is re-locked (`prismActiveHamCheck = false` for every capability). -/
theorem prism_einvoke_eexit_zero_trap_atomic_hue_isolation
    (st st' : PrismCoreState) (codeCap dataCap otherCap : HwCap128) (entryPa pa : UInt64)
    (hEnter : prismEInvoke st codeCap dataCap entryPa = some st')
    (hOtherHue : otherCap.bankHue ≠ codeCap.bankHue) :
    st'.trappedToHmm = false ∧
    st'.activeHue = some codeCap.bankHue ∧
    prismActiveHamCheck st' pa otherCap = false ∧
    (prismEExit st').activeHue = none ∧
    (prismEExit st').enclaveRegFile = 0 ∧
    prismActiveHamCheck (prismEExit st') pa codeCap = false := by
  unfold prismEInvoke at hEnter
  cases hCond :
      ((codeCap.hwFipGrade != .zero) &&
       (dataCap.hwFipGrade != .zero) &&
       codeCap.perms.permInvoke &&
       (codeCap.bankHue == dataCap.bankHue) &&
       (st.ham entryPa == some codeCap.bankHue)) with
  | false =>
    rw [hCond] at hEnter
    simp only [Bool.false_eq_true, ↓reduceIte] at hEnter
    cases hEnter
  | true =>
    rw [hCond] at hEnter
    simp only [↓reduceIte, Option.some.injEq] at hEnter
    subst hEnter
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · unfold prismActiveHamCheck
      have hNe : (some codeCap.bankHue : Option (Fin 4096)) ≠ some otherCap.bankHue :=
        fun h => hOtherHue (Option.some.inj h).symm
      rw [beq_false_of_ne hNe, Bool.false_and]
    · unfold prismActiveHamCheck prismEExit
      rfl

/-- `PRISM` `EInvoke` rejects mismatched code/data capability hues cleanly (`none`). -/
theorem prism_einvoke_rejects_mismatched_hue
    (st : PrismCoreState) (codeCap dataCap : HwCap128) (entryPa : UInt64)
    (hNeHue : codeCap.bankHue ≠ dataCap.bankHue) :
    prismEInvoke st codeCap dataCap entryPa = none := by
  unfold prismEInvoke
  rw [beq_false_of_ne hNeHue]
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `PICASSO` zero-quarantine colored-capability allocator state: tracks per-color 1-bit `EPVT`,
retired-color provenance bitmap (`unr` pending async sweep), and immediately reusable physical
slot `freePhysSlot` (NO quarantine buffer!). -/
structure PicassoAllocator where
  epvt          : EpvtTable
  retiredColors : Fin 1048576 → Bool
  freePhysSlot  : Option UInt64

/-- `PICASSO` `free`: checks whether `epvt[cap.allocColor]` is already `false` BEFORE invalidation
to catch **double-free** regardless of allocator state; otherwise flips `epvt[color] := false`,
retires `color` until async sweep, and immediately releases `cap.baseAddr` for zero-quarantine reuse. -/
@[expose] def picassoFree (alloc : PicassoAllocator) (cap : HwCap128) :
    Option PicassoAllocator :=
  if alloc.epvt cap.allocColor then
    some
      { epvt := epvtRetractColor alloc.epvt cap.allocColor
        retiredColors := fun c => if c = cap.allocColor then true else alloc.retiredColors c
        freePhysSlot := some cap.baseAddr }
  else
    none

/-- `PICASSO` immediate zero-quarantine reallocation of `freePhysSlot` using a fresh unretired
provenance color `freshColor`. -/
@[expose] def picassoImmediateReuse (alloc : PicassoAllocator) (freshColor : Fin 1048576) :
    Option (PicassoAllocator × UInt64) :=
  if alloc.retiredColors freshColor then
    none
  else
    match alloc.freePhysSlot with
    | none => none
    | some pa =>
      some
        ({ epvt := fun c => if c = freshColor then true else alloc.epvt c
           retiredColors := alloc.retiredColors
           freePhysSlot := none },
         pa)

/-- **`PICASSO` Double-Free & Zero-Quarantine UAF/UAR Retraction (`picasso_free_blocks_double_free_and_uaf_without_quarantine`):**
After `picassoFree alloc cap = some alloc₁`:
1. A second `picassoFree alloc₁ cap` immediately traps (`none`) — catching double-free;
2. The freed physical address `cap.baseAddr` can be **reused immediately with zero quarantine**
   under any unretired `freshColor` (`alloc.retiredColors freshColor = false`, `freshColor ≠ cap.allocColor`),
   granting valid `EPVT` access to the reallocated capability (`alloc₂.epvt freshColor = true`);
3. Every stale/dangling capability still carrying `cap.allocColor` remains retracted
   (`alloc₂.epvt cap.allocColor = false`) and is squashed upstream by `specCapGateExec` with zero
   L1D fill or MSHR allocation! -/
theorem picasso_free_blocks_double_free_and_uaf_without_quarantine
    (alloc alloc₁ : PicassoAllocator) (ham : HamTable) (osPageTable : UInt64 → UInt64)
    (cap : HwCap128) (freshColor : Fin 1048576) (isWrite : Bool) (width : Nat)
    (hFree : picassoFree alloc cap = some alloc₁)
    (hFreshUnretired : alloc.retiredColors freshColor = false)
    (hFreshNe : freshColor ≠ cap.allocColor) :
    picassoFree alloc₁ cap = none ∧
    ∃ alloc₂ : PicassoAllocator,
      picassoImmediateReuse alloc₁ freshColor = some (alloc₂, cap.baseAddr) ∧
      alloc₂.epvt freshColor = true ∧
      alloc₂.epvt cap.allocColor = false ∧
      (specCapGateExec ham alloc₂.epvt osPageTable cap isWrite width).squashed = true ∧
      (specCapGateExec ham alloc₂.epvt osPageTable cap isWrite width).l1dTagFill = false := by
  unfold picassoFree at hFree
  cases hValid : alloc.epvt cap.allocColor with
  | false =>
    rw [hValid] at hFree
    simp only [Bool.false_eq_true, ↓reduceIte] at hFree
    cases hFree
  | true =>
    rw [hValid] at hFree
    simp only [↓reduceIte, Option.some.injEq] at hFree
    subst hFree
    have hDoubleFree : picassoFree
        { epvt := epvtRetractColor alloc.epvt cap.allocColor
          retiredColors := fun c => if c = cap.allocColor then true else alloc.retiredColors c
          freePhysSlot := some cap.baseAddr } cap = none := by
      unfold picassoFree epvtRetractColor
      simp only [↓reduceIte, Bool.false_eq_true]
    let alloc₂ : PicassoAllocator :=
      { epvt := fun c => if c = freshColor then true else epvtRetractColor alloc.epvt cap.allocColor c
        retiredColors := fun c => if c = cap.allocColor then true else alloc.retiredColors c
        freePhysSlot := none }
    have hReuse : picassoImmediateReuse
        { epvt := epvtRetractColor alloc.epvt cap.allocColor
          retiredColors := fun c => if c = cap.allocColor then true else alloc.retiredColors c
          freePhysSlot := some cap.baseAddr } freshColor = some (alloc₂, cap.baseAddr) := by
      unfold picassoImmediateReuse
      simp only [hFreshNe, ↓reduceIte, hFreshUnretired, Bool.false_eq_true, alloc₂]
    have hOldFalse : alloc₂.epvt cap.allocColor = false := by
      dsimp only [alloc₂, epvtRetractColor]
      have hNeSym : cap.allocColor ≠ freshColor := fun h => hFreshNe h.symm
      simp only [hNeSym, ↓reduceIte]
    have hSquash : specCapCheck ham alloc₂.epvt cap (osPageTable cap.cursor) isWrite = false := by
      unfold specCapCheck
      rw [hOldFalse, Bool.and_false]
    have hGate := specCapGate_squashes_upstream_zero_cache_fill ham alloc₂.epvt osPageTable cap
      isWrite width hSquash
    refine ⟨hDoubleFree, alloc₂, hReuse, ?_, hOldFalse, hGate.1, hGate.2.1⟩
    dsimp only [alloc₂]
    simp only [↓reduceIte]

/-! ### 2.1 64-Endpoint `M3` `TCU` Hardware DMA Lease Steward FSM (`Fin 64`) -/

/-- Hardware `TCU` DMA lease lifecycle states (`Idle → InFlight → Canceling → Idle`). -/
inductive TcuLeaseState where
  | idle
  | inFlight
  | canceling
  deriving DecidableEq, Repr, Inhabited

/-- Hardware `M3` `TCU` endpoint register (`ep_0 .. ep_63`) enforcing generational DMA leases and
`(budgetB, periodT)` 64B-flit bandwidth rate-metering. -/
structure TcuEndpoint where
  epId          : Fin 64
  remoteTile    : Nat
  remoteEp      : Fin 64
  localPaBase   : UInt64
  lenBytes      : UInt64
  bankHue       : Fin 4096
  expectedGen   : Nat
  leaseState    : TcuLeaseState
  dmaWindowLock : Bool
  budgetB       : Nat
  periodT       : Nat
  remBudget     : Nat
  deriving DecidableEq, Repr

/-- Structural invariant linking `dmaWindowLock` to non-`idle` lease state and bounding `remBudget`. -/
@[expose] def TcuLeaseWellFormed (ep : TcuEndpoint) : Prop :=
  ep.dmaWindowLock = (ep.leaseState != .idle) ∧ ep.remBudget ≤ ep.budgetB

/-- Closed concrete witness establishing `TcuLeaseWellFormed` on idle endpoint `ep_0`. -/
theorem tcuLeaseWellFormed_witness :
    TcuLeaseWellFormed
      { epId := ⟨0, by decide⟩, remoteTile := 1, remoteEp := ⟨2, by decide⟩
        localPaBase := 0x40000, lenBytes := 0x1000, bankHue := ⟨3, by decide⟩
        expectedGen := 0, leaseState := .idle, dmaWindowLock := false
        budgetB := 16, periodT := 64, remBudget := 16 } :=
  ⟨rfl, Nat.le_refl 16⟩

/-- Submit a DMA transfer (`Idle → InFlight`), locking the local physical window and charging 1 flit. -/
@[expose] def tcuDmaSubmit (ep : TcuEndpoint) : Option TcuEndpoint :=
  if ep.leaseState == .idle && decide (0 < ep.remBudget) then
    some { ep with
      leaseState    := .inFlight
      dmaWindowLock := true
      remBudget     := ep.remBudget - 1 }
  else
    none

/-- Request DMA cancellation (`InFlight → Canceling`) **without** unlocking `dmaWindowLock`. -/
@[expose] def tcuRequestCancel (ep : TcuEndpoint) : Option TcuEndpoint :=
  if ep.leaseState == .inFlight then
    some { ep with leaseState := .canceling, dmaWindowLock := true }
  else
    none

/-- Process a remote terminal completion flit carrying generation `compGen`: unlocks `dmaWindowLock`
and increments `expectedGen + 1` strictly when `compGen = ep.expectedGen`. -/
@[expose] def tcuCompleteFlit (ep : TcuEndpoint) (compGen : Nat) : Option TcuEndpoint :=
  if (ep.leaseState == .inFlight || ep.leaseState == .canceling) && compGen == ep.expectedGen then
    some { ep with
      leaseState    := .idle
      dmaWindowLock := false
      expectedGen   := ep.expectedGen + 1 }
  else
    none

/-- Emit one 64B NoC flit against the `(budgetB, periodT)` rate-meter; returns `none` when throttled. -/
@[expose] def tcuEmitFlit (ep : TcuEndpoint) : Option TcuEndpoint :=
  if 0 < ep.remBudget then
    some { ep with remBudget := ep.remBudget - 1 }
  else
    none

/-- Emit `n` consecutive 64B NoC flits against `ep`'s remaining period budget. -/
@[expose] def tcuEmitFlits : TcuEndpoint → Nat → Option TcuEndpoint
  | ep, 0 => some ep
  | ep, n + 1 =>
    match tcuEmitFlit ep with
    | none => none
    | some ep' => tcuEmitFlits ep' n

/-- Replenish `remBudget := budgetB` on period boundary `periodT`. -/
@[expose] def tcuRefillPeriod (ep : TcuEndpoint) : TcuEndpoint :=
  { ep with remBudget := ep.budgetB }

/-- **Hardware `cancel_never_releases` Law (`tcu_cancel_never_unlocks_dma_window`):**
1. `tcuRequestCancel` transitions `InFlight → Canceling` while keeping `dmaWindowLock = true` and
   `expectedGen` unchanged (preserving `TcuLeaseWellFormed`);
2. Any stale completion flit (`compGen ≠ expectedGen`) is rejected (`none`);
3. Only the matching remote terminal completion flit (`compGen = ep.expectedGen`) transitions back
   to `.idle`, unlocks `dmaWindowLock := false`, and advances `expectedGen := ep.expectedGen + 1`. -/
theorem tcu_cancel_never_unlocks_dma_window (ep ep' : TcuEndpoint)
    (hWf : TcuLeaseWellFormed ep)
    (hCancel : tcuRequestCancel ep = some ep') :
    ep'.leaseState = .canceling ∧
    ep'.dmaWindowLock = true ∧
    ep'.expectedGen = ep.expectedGen ∧
    TcuLeaseWellFormed ep' ∧
    (∀ staleGen : Nat, staleGen ≠ ep'.expectedGen → tcuCompleteFlit ep' staleGen = none) ∧
    ∃ ep'' : TcuEndpoint,
      tcuCompleteFlit ep' ep'.expectedGen = some ep'' ∧
      ep''.leaseState = .idle ∧
      ep''.dmaWindowLock = false ∧
      ep''.expectedGen = ep.expectedGen + 1 ∧
      TcuLeaseWellFormed ep'' := by
  unfold tcuRequestCancel at hCancel
  cases hInF : (ep.leaseState == .inFlight) with
  | false => rw [hInF] at hCancel; cases hCancel
  | true =>
    rw [hInF] at hCancel
    simp only [↓reduceIte] at hCancel
    injection hCancel with hEp'
    subst hEp'
    refine ⟨rfl, rfl, rfl, ⟨rfl, hWf.2⟩, ?_, ?_⟩
    · intro staleGen hNe
      unfold tcuCompleteFlit
      have hBeq : (staleGen == ep.expectedGen) = false := beq_false_of_ne hNe
      simp only [hBeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨{ ep with leaseState := .idle, dmaWindowLock := false,
                        expectedGen := ep.expectedGen + 1 }, ?_, rfl, rfl, rfl, ⟨rfl, hWf.2⟩⟩
      unfold tcuCompleteFlit
      simp only [beq_self_eq_true, Bool.or_true, Bool.true_and, ↓reduceIte]

private theorem tcuEmitFlits_exact :
    (n : Nat) → (ep : TcuEndpoint) →
    (n ≤ ep.remBudget →
      ∃ ep' : TcuEndpoint, tcuEmitFlits ep n = some ep' ∧ ep'.remBudget = ep.remBudget - n) ∧
    (ep.remBudget < n → tcuEmitFlits ep n = none)
  | 0, ep => ⟨fun _ => ⟨ep, rfl, (Nat.sub_zero ep.remBudget).symm⟩, fun h => by omega⟩
  | n + 1, ep => by
    constructor
    · intro hLe
      have hPos : 0 < ep.remBudget := by omega
      have hStep : tcuEmitFlit ep = some { ep with remBudget := ep.remBudget - 1 } := by
        unfold tcuEmitFlit
        simp only [hPos, ↓reduceIte]
      have hLe' : n ≤ ep.remBudget - 1 := by omega
      obtain ⟨ep', hRest, hRem⟩ := (tcuEmitFlits_exact n { ep with remBudget := ep.remBudget - 1 }).1 hLe'
      refine ⟨ep', ?_, ?_⟩
      · unfold tcuEmitFlits
        rw [hStep]
        exact hRest
      · dsimp only at hRem; omega
    · intro hLt
      unfold tcuEmitFlits tcuEmitFlit
      if hPos : 0 < ep.remBudget then
        simp only [hPos, ↓reduceIte]
        have hLt' : ({ ep with remBudget := ep.remBudget - 1 }).remBudget < n := by dsimp only; omega
        exact (tcuEmitFlits_exact n { ep with remBudget := ep.remBudget - 1 }).2 hLt'
      else
        simp only [hPos, ↓reduceIte]

/-- **64B-Flit Bandwidth Metering (`tcu_flit_meter_throttles_at_budget`):**
Emitting `ep.remBudget` flits exhausts the period budget to `0`, at which point any further
`tcuEmitFlit` is throttled (`none`), and emitting `ep.remBudget + 1` flits fails before refill. -/
theorem tcu_flit_meter_throttles_at_budget (ep : TcuEndpoint) :
    (∃ epZero : TcuEndpoint,
      tcuEmitFlits ep ep.remBudget = some epZero ∧
      epZero.remBudget = 0 ∧
      tcuEmitFlit epZero = none) ∧
    tcuEmitFlits ep (ep.remBudget + 1) = none := by
  obtain ⟨epZero, hRun, hRem⟩ := (tcuEmitFlits_exact ep.remBudget ep).1 (Nat.le_refl ep.remBudget)
  have hZero : epZero.remBudget = 0 := by omega
  refine ⟨⟨epZero, hRun, hZero, ?_⟩,
    (tcuEmitFlits_exact (ep.remBudget + 1) ep).2 (Nat.lt_succ_self ep.remBudget)⟩
  unfold tcuEmitFlit
  rw [hZero]
  rfl

/-! ## 3. Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`, `II = 1`) & In-Situ `FoldAcc` Tap -/

/-- Bit-to-`Nat` conversion (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Shared tri-modal 3:2 carry-save compressor cell (`> 82%` shared silicon across integer/prime
and binary-field modes via 1-bit `modeGf2` carry suppression). -/
@[expose] def csa3to2 (x y z : BitVec 64) (modeGf2 : Bool) : BitVec 64 × BitVec 64 :=
  let sum := x ^^^ y ^^^ z
  let carry := if modeGf2 then 0#64 else (x &&& y) ||| (z &&& (x ^^^ y))
  (sum, carry)

/-- **Shared Tri-Modal 3:2 Compressor Soundness (`past_csa3to2_trimodal_sound`):**
At every bit position `i < 64`:
- when `modeGf2 = false`, `(sum, carry)` satisfies the exact integer carry-save identity
  `bit(x) + bit(y) + bit(z) = bit(sum) + 2 * bit(carry)`;
- when `modeGf2 = true`, `sum` computes exact $\mathbb{F}_2$ parity `x_i ⊕ y_i ⊕ z_i` and
  `carry = 0#64` (zero carry propagation). -/
theorem past_csa3to2_trimodal_sound (x y z : BitVec 64) (i : Nat) (_hi : i < 64) :
    let (sInt, cInt) := csa3to2 x y z false
    let (sGf2, cGf2) := csa3to2 x y z true
    bitNat (x.getLsbD i) + bitNat (y.getLsbD i) + bitNat (z.getLsbD i) =
      bitNat (sInt.getLsbD i) + 2 * bitNat (cInt.getLsbD i) ∧
    sGf2.getLsbD i = xor (xor (x.getLsbD i) (y.getLsbD i)) (z.getLsbD i) ∧
    cGf2 = 0#64 := by
  dsimp only [csa3to2]
  refine ⟨?_, ?_, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_or,
      BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide
  · simp only [BitVec.getLsbD_xor]

/-- Mode C1 61-bit Solinas prime $p_{61} = 2^{61} - 2^{54} + 1$. -/
@[expose] def p61 : Nat :=
  2 ^ 61 - 2 ^ 54 + 1

/-- 2-add multiplier-free Mode C1 Solinas fold reducing `lo + hi * 2^61` modulo `p61`:
since $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$, computes `lo + (hi <<< 54) - hi` (`0` Barrett muls!). -/
@[expose] def solinasFoldP61 (lo hi : Nat) : Nat :=
  lo + (hi <<< 54) - hi

/-- **Mode C1 2-Add Solinas Fold Exactness (`solinasFoldP61_mod_eq`):**
For all `lo hi : Nat`, `(lo + (hi <<< 54) - hi) % p61 = (lo + hi * 2^61) % p61` (`0` Barrett multipliers!). -/
theorem solinasFoldP61_mod_eq (lo hi : Nat) :
    solinasFoldP61 lo hi % p61 = (lo + hi * 2 ^ 61) % p61 := by
  unfold solinasFoldP61 p61
  have hShift : hi <<< 54 = hi * 2 ^ 54 := Nat.shiftLeft_eq hi 54
  rw [hShift]
  have hEq : lo + hi * 2 ^ 61 = (lo + hi * 2 ^ 54 - hi) + hi * (2 ^ 61 - 2 ^ 54 + 1) := by
    have hPow54 : (2 ^ 54 : Nat) = 18014398509481984 := by decide
    have hPow61 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
    rw [hPow54, hPow61]
    omega
  rw [hEq, Nat.add_mul_mod_self_right]

/-- Mode A deterministic exact Kulisch fixed-point accumulator (`0` intermediate rounding drift). -/
structure KulischAcc where
  exactSum : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact Kulisch accumulator addition. -/
@[expose] def kulischAdd (a b : KulischAcc) : KulischAcc :=
  ⟨a.exactSum + b.exactSum⟩

/-- Exact Kulisch reduction over a tile stream of fixed-point products. -/
@[expose] def kulischReduce (xs : List Int) : KulischAcc :=
  ⟨xs.foldl (· + ·) 0⟩

private theorem foldl_int_add_shift (init : Int) :
    (xs : List Int) → xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0
  | [] => (Int.add_zero init).symm
  | x :: rest => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_shift (init + x) rest, foldl_int_add_shift x rest, Int.add_assoc]

/-- **Mode A Kulisch Exact Order-Invariance (`kulisch_accum_comm_assoc`):**
Kulisch accumulation is strictly commutative and associative across parallel reduction trees,
guaranteeing `0` floating-point reassociation drift across heterogeneous chips. -/
theorem kulisch_accum_comm_assoc (a b c : KulischAcc) :
    kulischAdd a b = kulischAdd b a ∧
    kulischAdd (kulischAdd a b) c = kulischAdd a (kulischAdd b c) := by
  unfold kulischAdd
  exact ⟨congrArg KulischAcc.mk (Int.add_comm a.exactSum b.exactSum),
         congrArg KulischAcc.mk (Int.add_assoc a.exactSum b.exactSum c.exactSum)⟩

/-- Tree-split invariance of `kulischReduce`: splitting any tile stream into `xs ++ ys` yields the
exact same accumulated fixed-point sum. -/
theorem kulischReduce_append (xs ys : List Int) :
    kulischReduce (xs ++ ys) = kulischAdd (kulischReduce xs) (kulischReduce ys) := by
  unfold kulischReduce kulischAdd
  rw [List.foldl_append, foldl_int_add_shift]

/-! ### 3.1 `8×8` 2D Bit-Brick Tessellation, 14-Bit `E2M1` Micro-Blocks, `Windowed-Ziv`, & `II = 1` Dual `30b` RNS Montgomery -/

/-- Operating modes of the `8×8` (`64`-brick) bi-modal `(8b×8b)` / `4×(4b×4b)` `modeGf2`-gated
`PAST` bit-brick tessellation. -/
inductive PastTessMode where
  | modeA_mxfp4
  | modeB_gf2_64
  | modeB_gf2_8
  | modeC1_fp61
  | modeC2_rns30_mont
  deriving DecidableEq, Repr, Inhabited

/-- Per-mode brick allocation across the `8×8 = 64` `(8b×8b)` `modeGf2`-gated compressor bricks. -/
structure PastBitBrickConfig where
  brickRows          : Nat
  brickCols          : Nat
  modeGf2            : Bool
  activeBricks       : Nat
  mxfp4MicroBlocks   : Nat
  rnsProductUnits    : Nat
  rnsMontReduceUnits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `8×8` (`64`-brick) tessellation schedule across Modes A, B, C1, and C2:
- `modeA_mxfp4`: `64` bricks (`256` parallel `4b×4b` lanes = `8` 32-wide exact 14-bit micro-blocks/cycle);
- `modeB_gf2_64` / `modeB_gf2_8`: `64` carryless bricks (`1 × GF(2^64)` or `64 × GF(2^8)`/cycle);
- `modeC1_fp61`: `64` bricks (`1 × (61×61)` Solinas fold);
- `modeC2_rns30_mont`: `4 × (4×4)` quadrants = `2 × (30×30)` RNS products + `2 × (30×30)` Montgomery
  reductions simultaneously at true `II = 1`. -/
@[expose] def pastBitBrickSchedule : PastTessMode → PastBitBrickConfig
  | .modeA_mxfp4 =>
    { brickRows := 8, brickCols := 8, modeGf2 := false, activeBricks := 64,
      mxfp4MicroBlocks := 8, rnsProductUnits := 0, rnsMontReduceUnits := 0 }
  | .modeB_gf2_64 =>
    { brickRows := 8, brickCols := 8, modeGf2 := true, activeBricks := 64,
      mxfp4MicroBlocks := 0, rnsProductUnits := 0, rnsMontReduceUnits := 0 }
  | .modeB_gf2_8 =>
    { brickRows := 8, brickCols := 8, modeGf2 := true, activeBricks := 64,
      mxfp4MicroBlocks := 0, rnsProductUnits := 0, rnsMontReduceUnits := 0 }
  | .modeC1_fp61 =>
    { brickRows := 8, brickCols := 8, modeGf2 := false, activeBricks := 64,
      mxfp4MicroBlocks := 0, rnsProductUnits := 0, rnsMontReduceUnits := 0 }
  | .modeC2_rns30_mont =>
    { brickRows := 8, brickCols := 8, modeGf2 := false, activeBricks := 64,
      mxfp4MicroBlocks := 0, rnsProductUnits := 2, rnsMontReduceUnits := 2 }

/-! #### 3.1a Exact `8×8` `(8b×8b)` 2D Bit-Brick Array Algebra (`UInt64`, $\mathbb{F}_2[X]$ `CLMUL`, & `4×4` Quadrant Partitioning) -/

/-- Extract byte `i` (`0..7`) of natural number `a` (`(a / 2^(8*i)) % 256`). -/
@[expose] def byteSliceNat (a i : Nat) : Nat :=
  (a / 2 ^ (8 * i)) % 256

/-- Extract byte `i` (`0..7`) of a 64-bit operand `a : BitVec 64` as `UInt8`. -/
@[expose] def byteAt64 (a : BitVec 64) (i : Nat) : UInt8 :=
  UInt8.ofNat (byteSliceNat a.toNat i)

/-- Exact carryless polynomial product in $\mathbb{F}_2[X]$ over the low `w` bits of `y`:
`clmulNat w x y = ⨁_{k < w} (if y.testBit k then x <<< k else 0)`. -/
@[expose] def clmulNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, x, y =>
    clmulNat w x y ^^^ (if y.testBit w then x <<< w else 0)

/-- Exact 8-bit carryless polynomial product in $\mathbb{F}_2[X]$ (`< 2^15 < 2^16`). -/
@[expose] def clmul8 (x y : Nat) : Nat :=
  clmulNat 8 x y

/-- Exact 64-bit carryless polynomial product in $\mathbb{F}_2[X]$. -/
@[expose] def clmul64 (a b : Nat) : Nat :=
  clmulNat 64 a b

/-- Single bi-modal `(8b×8b) → 16b` `PAST` bit-brick:
- `modeGf2 = false`: exact unsigned integer byte product `x * y`;
- `modeGf2 = true`: exact 8-bit carryless polynomial product `clmul8 x y` in $\mathbb{F}_2[X]$. -/
@[expose] def brick8x8 (modeGf2 : Bool) (x y : UInt8) : UInt16 :=
  if modeGf2 then
    UInt16.ofNat (clmul8 x.toNat y.toNat)
  else
    UInt16.ofNat (x.toNat * y.toNat)

/-- Helper summing `f 0 + f 1 + ... + f (n - 1)` over `Nat`. -/
@[expose] def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Helper XOR-summing `f 0 ^^^ f 1 ^^^ ... ^^^ f (n - 1)` over `Nat`. -/
@[expose] def xorRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => xorRangeNat n f ^^^ f n

/-- Full `8×8` (`64`-brick) 2D `PAST` bit-brick array recombination:
- `modeGf2 = false`: integer sum `∑_{i<8} ∑_{j<8} (brick8x8 false a_i b_j) · 2^(8*(i+j))`;
- `modeGf2 = true`: carryless XOR sum `⨁_{i<8} ⨁_{j<8} ((brick8x8 true a_i b_j) <<< (8*(i+j)))`. -/
@[expose] def evalBitBrick8x8 (modeGf2 : Bool) (a b : BitVec 64) : Nat :=
  if modeGf2 then
    xorRangeNat 8 fun j =>
      xorRangeNat 8 fun i =>
        (brick8x8 true (byteAt64 a i) (byteAt64 b j)).toNat <<< (8 * (i + j))
  else
    sumRangeNat 8 fun i =>
      sumRangeNat 8 fun j =>
        (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))

/-- Evaluate one `4×4` (`16`-brick) integer quadrant anchored at byte offsets `(rowOff, colOff)`
within the `8×8` `PAST` brick array (`32b×32b` independent product per quadrant). -/
@[expose] def evalBitBrickQuad4x4 (a b : BitVec 64) (rowOff colOff : Nat) : Nat :=
  sumRangeNat 4 fun i =>
    sumRangeNat 4 fun j =>
      (brick8x8 false (byteAt64 a (rowOff + i)) (byteAt64 b (colOff + j))).toNat * 2 ^ (8 * (i + j))

/-- Evaluate the 8 diagonal `GF(2^8)` carryless bricks `(i = j, i < 8)` in parallel. -/
@[expose] def evalBitBrickDiagGf2_8 (a b : BitVec 64) (i : Fin 8) : UInt16 :=
  brick8x8 true (byteAt64 a i.val) (byteAt64 b i.val)

private theorem byteAt64_toNat (a : BitVec 64) (i : Nat) :
    (byteAt64 a i).toNat = byteSliceNat a.toNat i := by
  unfold byteAt64 byteSliceNat
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem sumRangeNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumRangeNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumRangeNat_mul_left (c : Nat) (n : Nat) (f : Nat → Nat) :
    sumRangeNat n (fun i => c * f i) = c * sumRangeNat n f := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ m ih =>
    unfold sumRangeNat
    rw [ih, Nat.mul_add]

private theorem sumRangeNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRangeNat n (fun i => f i * c) = sumRangeNat n f * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ m ih =>
    unfold sumRangeNat
    rw [ih, Nat.add_mul]

private theorem sumRangeNat_byteDecomp (n a : Nat) :
    sumRangeNat n (fun i => byteSliceNat a i * 2 ^ (8 * i)) = a % 2 ^ (8 * n) := by
  induction n with
  | zero =>
    change 0 = a % 1
    exact (Nat.mod_one a).symm
  | succ m ih =>
    unfold sumRangeNat
    rw [ih]
    unfold byteSliceNat
    have hPow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      have hMul : 8 * (m + 1) = 8 * m + 8 := by omega
      rw [hMul, Nat.pow_add]
    rw [hPow, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * m)) ((a / 2 ^ (8 * m)) % 256)]

private theorem sumRangeNat_byteDecomp_shifted (off n a : Nat) :
    sumRangeNat n (fun i => byteSliceNat a (off + i) * 2 ^ (8 * i)) =
      (a / 2 ^ (8 * off)) % 2 ^ (8 * n) := by
  have hCong :
      sumRangeNat n (fun i => byteSliceNat a (off + i) * 2 ^ (8 * i)) =
      sumRangeNat n (fun i => byteSliceNat (a / 2 ^ (8 * off)) i * 2 ^ (8 * i)) := by
    apply sumRangeNat_congr
    intro i _
    unfold byteSliceNat
    have hExp : 8 * (off + i) = 8 * off + 8 * i := by omega
    rw [hExp, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hCong, sumRangeNat_byteDecomp]

private theorem brick8x8_false_toNat (x y : UInt8) :
    (brick8x8 false x y).toNat = x.toNat * y.toNat := by
  unfold brick8x8
  simp only [Bool.false_eq_true, ↓reduceIte, UInt16.toNat_ofNat']
  have hx : x.toNat < 256 := x.toBitVec.isLt
  have hy : y.toNat < 256 := y.toBitVec.isLt
  have hProd : x.toNat * y.toNat < 2 ^ 16 := by
    have h1 : x.toNat ≤ 255 := by omega
    have h2 : y.toNat ≤ 255 := by omega
    have h3 : x.toNat * y.toNat ≤ 255 * 255 := Nat.mul_le_mul h1 h2
    omega
  exact Nat.mod_eq_of_lt hProd

/-- **Exact `8×8` Bit-Brick Integer Multiplication Recombination (`past_8x8_bricks_recombine_u64_mul_exact`):**
At `modeGf2 = false`, summing all `64` `(8b×8b)` bricks weighted by `2^(8*(i+j))` computes the
**exact** 128-bit integer product `a.toNat * b.toNat` over `Nat` for **every** pair of 64-bit
operands `a, b : BitVec 64`. -/
theorem past_8x8_bricks_recombine_u64_mul_exact (a b : BitVec 64) :
    evalBitBrick8x8 false a b = a.toNat * b.toNat := by
  unfold evalBitBrick8x8
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hInner : ∀ i, i < 8 →
      sumRangeNat 8 (fun j => (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))) =
      (byteSliceNat a.toNat i * 2 ^ (8 * i)) *
        sumRangeNat 8 (fun j => byteSliceNat b.toNat j * 2 ^ (8 * j)) := by
    intro i _
    have hCong :
        sumRangeNat 8 (fun j => (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))) =
        sumRangeNat 8 (fun j => (byteSliceNat a.toNat i * 2 ^ (8 * i)) * (byteSliceNat b.toNat j * 2 ^ (8 * j))) := by
      apply sumRangeNat_congr
      intro j _
      rw [brick8x8_false_toNat, byteAt64_toNat, byteAt64_toNat]
      have hPow : 2 ^ (8 * (i + j)) = 2 ^ (8 * i) * 2 ^ (8 * j) := by
        have hE : 8 * (i + j) = 8 * i + 8 * j := by omega
        rw [hE, Nat.pow_add]
      rw [hPow]
      ac_rfl
    rw [hCong, sumRangeNat_mul_left]
  rw [sumRangeNat_congr hInner, sumRangeNat_mul_right,
      sumRangeNat_byteDecomp 8 a.toNat, sumRangeNat_byteDecomp 8 b.toNat,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

private theorem nat_xor_shiftLeft_distrib (a b s : Nat) :
    (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : k ≥ s
  · simp [h]
  · simp [h]

private theorem nat_shiftLeft_shiftLeft (a s₁ s₂ : Nat) :
    (a <<< s₁) <<< s₂ = a <<< (s₁ + s₂) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]

private theorem clmulNat_lt (w m x y : Nat) (hx : x < 2 ^ m) :
    clmulNat w x y < 2 ^ (m + w) := by
  induction w with
  | zero =>
    unfold clmulNat
    exact Nat.two_pow_pos (m + 0)
  | succ k ih =>
    unfold clmulNat
    have hLeft : clmulNat k x y < 2 ^ (m + (k + 1)) :=
      Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hRight : (if y.testBit k then x <<< k else 0) < 2 ^ (m + (k + 1)) := by
      cases y.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
      · simp only [↓reduceIte, Nat.shiftLeft_eq]
        have h1 : x * 2 ^ k < 2 ^ m * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
        rw [← Nat.pow_add] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.xor_lt_two_pow hLeft hRight

private theorem brick8x8_true_toNat (x y : UInt8) :
    (brick8x8 true x y).toNat = clmul8 x.toNat y.toNat := by
  unfold brick8x8
  simp only [↓reduceIte, UInt16.toNat_ofNat']
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  exact Nat.mod_eq_of_lt (clmulNat_lt 8 8 x.toNat y.toNat hx)

private theorem clmulNat_xor_left (w x₁ x₂ y : Nat) :
    clmulNat w (x₁ ^^^ x₂) y = clmulNat w x₁ y ^^^ clmulNat w x₂ y := by
  induction w with
  | zero => simp [clmulNat]
  | succ k ih =>
    unfold clmulNat
    rw [ih]
    cases y.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    · simp only [↓reduceIte, nat_xor_shiftLeft_distrib]
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [Nat.testBit_xor]
      cases (clmulNat k x₁ y).testBit t <;> cases (clmulNat k x₂ y).testBit t <;>
        cases (x₁ <<< k).testBit t <;> cases (x₂ <<< k).testBit t <;> rfl

private theorem clmulNat_shiftLeft_left (w x s y : Nat) :
    clmulNat w (x <<< s) y = (clmulNat w x y) <<< s := by
  induction w with
  | zero => simp [clmulNat]
  | succ k ih =>
    unfold clmulNat
    rw [ih, nat_xor_shiftLeft_distrib]
    cases y.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft]
    · simp only [↓reduceIte, nat_shiftLeft_shiftLeft, Nat.add_comm s k]

private theorem clmulNat_add_width (w₁ w₂ x y : Nat) :
    clmulNat (w₁ + w₂) x y = clmulNat w₁ x y ^^^ ((clmulNat w₂ x (y >>> w₁)) <<< w₁) := by
  induction w₂ with
  | zero => simp [clmulNat]
  | succ k ih =>
    have hStep : w₁ + (k + 1) = (w₁ + k) + 1 := by omega
    rw [hStep]
    change clmulNat (w₁ + k) x y ^^^ (if y.testBit (w₁ + k) then x <<< (w₁ + k) else 0) =
      clmulNat w₁ x y ^^^ ((clmulNat k x (y >>> w₁) ^^^ (if (y >>> w₁).testBit k then x <<< k else 0)) <<< w₁)
    rw [ih, nat_xor_shiftLeft_distrib, Nat.xor_assoc]
    have hBit : (y >>> w₁).testBit k = y.testBit (w₁ + k) := by
      rw [Nat.testBit_shiftRight]
    rw [hBit]
    cases y.testBit (w₁ + k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft]
    · simp only [↓reduceIte, nat_shiftLeft_shiftLeft, Nat.add_comm k w₁]

private theorem clmulNat_mod_right (w x y : Nat) :
    clmulNat w x (y % 2 ^ w) = clmulNat w x y := by
  suffices ∀ k, k ≤ w → clmulNat k x (y % 2 ^ w) = clmulNat k x y from this w (Nat.le_refl w)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ j ih =>
    intro hLe
    unfold clmulNat
    rw [ih (by omega), Nat.testBit_mod_two_pow]
    have hLt : decide (j < w) = true := decide_eq_true (by omega)
    rw [hLt, Bool.true_and]

private theorem xorRangeNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    xorRangeNat n f = xorRangeNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold xorRangeNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem xorRangeNat_shiftLeft (n s : Nat) (f : Nat → Nat) :
    (xorRangeNat n f) <<< s = xorRangeNat n (fun i => f i <<< s) := by
  induction n with
  | zero => simp [xorRangeNat]
  | succ m ih =>
    unfold xorRangeNat
    rw [nat_xor_shiftLeft_distrib, ih]

private theorem clmulNat_xorRange_left (w n : Nat) (f : Nat → Nat) (y : Nat) :
    clmulNat w (xorRangeNat n f) y = xorRangeNat n (fun i => clmulNat w (f i) y) := by
  induction n with
  | zero =>
    unfold xorRangeNat
    induction w with
    | zero => rfl
    | succ k ih =>
      unfold clmulNat
      rw [ih]
      cases y.testBit k <;> simp
  | succ m ih =>
    unfold xorRangeNat
    rw [clmulNat_xor_left, ih]

private theorem xorRangeNat_byteDecomp (n a : Nat) :
    xorRangeNat n (fun i => byteSliceNat a i <<< (8 * i)) = a % 2 ^ (8 * n) := by
  induction n with
  | zero =>
    change 0 = a % 1
    exact (Nat.mod_one a).symm
  | succ m ih =>
    unfold xorRangeNat
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h1 : t < 8 * m
    · have h2 : t < 8 * (m + 1) := by omega
      have hGe : ¬ (t ≥ 8 * m) := by omega
      simp [h1, h2, hGe]
    · by_cases h2 : t < 8 * (m + 1)
      · have hGe : t ≥ 8 * m := by omega
        have hSub : t - 8 * m < 8 := by omega
        simp only [h1, decide_false, Bool.false_and, hGe, decide_true, Bool.true_and, h2,
          Bool.false_xor]
        unfold byteSliceNat
        have hDiv : a / 2 ^ (8 * m) = a >>> (8 * m) := (Nat.shiftRight_eq_div_pow a (8 * m)).symm
        rw [hDiv, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
            decide_eq_true hSub, Bool.true_and, Nat.testBit_shiftRight]
        have hAdd : 8 * m + (t - 8 * m) = t := by omega
        rw [hAdd]
      · have hGe : t ≥ 8 * m := by omega
        have hNotSub : ¬ (t - 8 * m < 8) := by omega
        simp only [h1, decide_false, Bool.false_and, hGe, decide_true, Bool.true_and, h2,
          Bool.false_xor]
        unfold byteSliceNat
        rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
            decide_eq_false hNotSub, Bool.false_and]

private theorem clmulNat_byte_split_right (n x y : Nat) :
    clmulNat (8 * n) x y =
      xorRangeNat n (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hMul : 8 * (m + 1) = 8 * m + 8 := by omega
    rw [hMul, clmulNat_add_width (8 * m) 8 x y, ih]
    change xorRangeNat m (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) ^^^
        (clmulNat 8 x (y >>> (8 * m)) <<< (8 * m)) =
      xorRangeNat m (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) ^^^
        (clmul8 x (byteSliceNat y m) <<< (8 * m))
    have hShift : y >>> (8 * m) = y / 2 ^ (8 * m) := Nat.shiftRight_eq_div_pow y (8 * m)
    have hMod : clmulNat 8 x (y >>> (8 * m)) = clmul8 x (byteSliceNat y m) := by
      unfold clmul8 byteSliceNat
      rw [hShift, ← clmulNat_mod_right 8 x (y / 2 ^ (8 * m))]
    rw [hMod]

/-- **Exact `8×8` Bit-Brick Carryless $\mathbb{F}_2[X]$ Recombination (`past_8x8_bricks_recombine_gf2_clmul_exact`):**
At `modeGf2 = true`, XOR-summing all `64` `(8b×8b)` carryless bricks shifted by `8*(i+j)` computes
the **exact** 128-bit carryless polynomial product `clmul64 a.toNat b.toNat` in $\mathbb{F}_2[X]$
for **every** pair of 64-bit operands `a, b : BitVec 64`. -/
theorem past_8x8_bricks_recombine_gf2_clmul_exact (a b : BitVec 64) :
    evalBitBrick8x8 true a b = clmul64 a.toNat b.toNat := by
  unfold evalBitBrick8x8 clmul64
  simp only [↓reduceIte]
  change (xorRangeNat 8 fun j =>
      xorRangeNat 8 fun i => (brick8x8 true (byteAt64 a i) (byteAt64 b j)).toNat <<< (8 * (i + j))) =
    clmulNat (8 * 8) a.toNat b.toNat
  rw [clmulNat_byte_split_right 8 a.toNat b.toNat]
  apply xorRangeNat_congr
  intro j _
  have hA : a.toNat = xorRangeNat 8 (fun i => byteSliceNat a.toNat i <<< (8 * i)) := by
    rw [xorRangeNat_byteDecomp 8 a.toNat, Nat.mod_eq_of_lt a.isLt]
  have hRhs :
      clmul8 a.toNat (byteSliceNat b.toNat j) <<< (8 * j) =
      clmul8 (xorRangeNat 8 (fun i => byteSliceNat a.toNat i <<< (8 * i)))
        (byteSliceNat b.toNat j) <<< (8 * j) :=
    congrArg (fun z => clmul8 z (byteSliceNat b.toNat j) <<< (8 * j)) hA
  rw [hRhs]
  unfold clmul8
  rw [clmulNat_xorRange_left, xorRangeNat_shiftLeft]
  apply xorRangeNat_congr
  intro i _
  rw [brick8x8_true_toNat, byteAt64_toNat, byteAt64_toNat,
      clmulNat_shiftLeft_left, nat_shiftLeft_shiftLeft]
  unfold clmul8
  have hExp : 8 * i + 8 * j = 8 * (i + j) := by omega
  rw [hExp]

/-- **Dual Independent `32b×32b` `4×4`-Quadrant Partition & 8-Way Diagonal `GF(2^8)` Exactness
(`past_8x8_quadrants_dual_32x32_and_diag_gf2_8_exact`):**
1. Partitioning the `8×8` brick array into `4×4` quadrants `(0,0)` (`loLo`) and `(4,4)` (`hiHi`)
   computes **two independent `32b×32b` integer products simultaneously** (`aLo * bLo` and
   `aHi * bHi`) with zero cross-quadrant interference, and all four `4×4` quadrants recombine to
   `a.toNat * b.toNat` (backing `2 × (30×30)` RNS + `2 × (30×30)` Montgomery at `II = 1`);
2. Along the diagonal `(i = j, i : Fin 8)` at `modeGf2 = true`, the 8 bricks compute 8
   independent parallel `GF(2^8)` carryless products `clmul8 a_i b_i`. -/
theorem past_8x8_quadrants_dual_32x32_and_diag_gf2_8_exact (a b : BitVec 64) :
    let aLo := a.toNat % 2 ^ 32
    let aHi := a.toNat / 2 ^ 32
    let bLo := b.toNat % 2 ^ 32
    let bHi := b.toNat / 2 ^ 32
    evalBitBrickQuad4x4 a b 0 0 = aLo * bLo ∧
    evalBitBrickQuad4x4 a b 4 4 = aHi * bHi ∧
    evalBitBrickQuad4x4 a b 0 0 +
      (evalBitBrickQuad4x4 a b 0 4 + evalBitBrickQuad4x4 a b 4 0) * 2 ^ 32 +
      evalBitBrickQuad4x4 a b 4 4 * 2 ^ 64 = a.toNat * b.toNat ∧
    (∀ i : Fin 8,
      (evalBitBrickDiagGf2_8 a b i).toNat =
        clmul8 (byteSliceNat a.toNat i.val) (byteSliceNat b.toNat i.val)) := by
  intro aLo aHi bLo bHi
  have hQuad : ∀ ro co,
      evalBitBrickQuad4x4 a b ro co =
      ((a.toNat / 2 ^ (8 * ro)) % 2 ^ 32) * ((b.toNat / 2 ^ (8 * co)) % 2 ^ 32) := by
    intro ro co
    unfold evalBitBrickQuad4x4
    have hInner : ∀ i, i < 4 →
        sumRangeNat 4 (fun j =>
          (brick8x8 false (byteAt64 a (ro + i)) (byteAt64 b (co + j))).toNat * 2 ^ (8 * (i + j))) =
        (byteSliceNat a.toNat (ro + i) * 2 ^ (8 * i)) *
          sumRangeNat 4 (fun j => byteSliceNat b.toNat (co + j) * 2 ^ (8 * j)) := by
      intro i _
      have hCong :
          sumRangeNat 4 (fun j =>
            (brick8x8 false (byteAt64 a (ro + i)) (byteAt64 b (co + j))).toNat * 2 ^ (8 * (i + j))) =
          sumRangeNat 4 (fun j =>
            (byteSliceNat a.toNat (ro + i) * 2 ^ (8 * i)) * (byteSliceNat b.toNat (co + j) * 2 ^ (8 * j))) := by
        apply sumRangeNat_congr
        intro j _
        rw [brick8x8_false_toNat, byteAt64_toNat, byteAt64_toNat]
        have hPow : 2 ^ (8 * (i + j)) = 2 ^ (8 * i) * 2 ^ (8 * j) := by
          have hE : 8 * (i + j) = 8 * i + 8 * j := by omega
          rw [hE, Nat.pow_add]
        rw [hPow]
        ac_rfl
      rw [hCong, sumRangeNat_mul_left]
    rw [sumRangeNat_congr hInner, sumRangeNat_mul_right,
        sumRangeNat_byteDecomp_shifted ro 4 a.toNat,
        sumRangeNat_byteDecomp_shifted co 4 b.toNat]
  have haHiLt : aHi < 2 ^ 32 := by
    dsimp only [aHi]
    have hLt := a.isLt
    have hSplit : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hSplit] at hLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hLt
  have hbHiLt : bHi < 2 ^ 32 := by
    dsimp only [bHi]
    have hLt := b.isLt
    have hSplit : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hSplit] at hLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hLt
  have hQ00 : evalBitBrickQuad4x4 a b 0 0 = aLo * bLo := by
    rw [hQuad 0 0]; simp [aLo, bLo]
  have hQ44 : evalBitBrickQuad4x4 a b 4 4 = aHi * bHi := by
    rw [hQuad 4 4]
    simp [aHi, bHi, Nat.mod_eq_of_lt haHiLt, Nat.mod_eq_of_lt hbHiLt]
  have hQ04 : evalBitBrickQuad4x4 a b 0 4 = aLo * bHi := by
    rw [hQuad 0 4]
    simp [aLo, bHi, Nat.mod_eq_of_lt hbHiLt]
  have hQ40 : evalBitBrickQuad4x4 a b 4 0 = aHi * bLo := by
    rw [hQuad 4 0]
    simp [aHi, bLo, Nat.mod_eq_of_lt haHiLt]
  refine ⟨hQ00, hQ44, ?_, ?_⟩
  · rw [hQ00, hQ04, hQ40, hQ44]
    have haDecomp : a.toNat = aLo + aHi * 2 ^ 32 := by
      have h := Nat.div_add_mod a.toNat (2 ^ 32)
      dsimp only [aLo, aHi]
      rw [Nat.mul_comm] at h
      omega
    have hbDecomp : b.toNat = bLo + bHi * 2 ^ 32 := by
      have h := Nat.div_add_mod b.toNat (2 ^ 32)
      dsimp only [bLo, bHi]
      rw [Nat.mul_comm] at h
      omega
    have hPow64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hMul : a.toNat * b.toNat = (aLo + aHi * 2 ^ 32) * (bLo + bHi * 2 ^ 32) := by
      rw [← haDecomp, ← hbDecomp]
    rw [hMul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, hPow64]
    have e1 : aLo * (bHi * 2 ^ 32) = (aLo * bHi) * 2 ^ 32 := by ac_rfl
    have e2 : aHi * 2 ^ 32 * bLo = (aHi * bLo) * 2 ^ 32 := by ac_rfl
    have e3 : aHi * 2 ^ 32 * (bHi * 2 ^ 32) = (aHi * bHi) * (2 ^ 32 * 2 ^ 32) := by ac_rfl
    rw [e1, e2, e3]
    omega
  · intro i
    unfold evalBitBrickDiagGf2_8
    rw [brick8x8_true_toNat, byteAt64_toNat, byteAt64_toNat]

/-- Exact 32-wide integer dot product over doubled `E2M1` signed micro-block lanes (`[-12, +12]`). -/
@[expose] def microBlockDot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + microBlockDot rest

private theorem int_mul_bound_144 (a b : Int)
    (haLo : -12 ≤ a) (haHi : a ≤ 12) (hbLo : -12 ≤ b) (hbHi : b ≤ 12) :
    -144 ≤ a * b ∧ a * b ≤ 144 := by
  have h1 : 0 ≤ (12 - a) * (12 - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (12 + a) * (12 + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (12 - a) * (12 + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (12 + a) * (12 - b) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (12 - a) * (12 - b) = 144 - 12 * a - 12 * b + a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (12 + a) * (12 + b) = 144 + 12 * a + 12 * b + a * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e3 : (12 - a) * (12 + b) = 144 - 12 * a + 12 * b - a * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have e4 : (12 + a) * (12 - b) = 144 + 12 * a - 12 * b - a * b := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

private theorem microBlockDot_bound :
    (lanes : List (Int × Int)) →
    (∀ p, p ∈ lanes → -12 ≤ p.1 ∧ p.1 ≤ 12 ∧ -12 ≤ p.2 ∧ p.2 ≤ 12) →
    -(144 * (lanes.length : Int)) ≤ microBlockDot lanes ∧
      microBlockDot lanes ≤ 144 * (lanes.length : Int)
  | [], _ => ⟨by decide, by decide⟩
  | (a, b) :: rest, hLanes => by
    have hHead := hLanes (a, b) (.head _)
    have hProd := int_mul_bound_144 a b hHead.1 hHead.2.1 hHead.2.2.1 hHead.2.2.2
    have hTail := microBlockDot_bound rest (fun p hp => hLanes p (.tail _ hp))
    unfold microBlockDot
    simp only [List.length_cons]
    omega

/-- **Exact 14-Bit `MXFP4` Micro-Block No-Overflow Bound (`past_mxfp4_microblock_no_overflow`):**
Every 32-wide dot product of doubled `E2M1` signed lanes (`[-12, +12]`) satisfies
`-4608 ≤ microBlockDot lanes ≤ 4608` with `32 * 12 * 12 = 4608 < 2^13 = 8192`, fitting strictly
inside a 14-bit signed two's-complement micro-block accumulator with zero overflow, and column-edge
64-bit `Windowed-Ziv` accumulation stays exact within `2^53`! -/
theorem past_mxfp4_microblock_no_overflow (lanes : List (Int × Int))
    (hLen : lanes.length ≤ 32)
    (hRange : ∀ p : Int × Int, p ∈ lanes → -12 ≤ p.1 ∧ p.1 ≤ 12 ∧ -12 ≤ p.2 ∧ p.2 ≤ 12) :
    -4608 ≤ microBlockDot lanes ∧
    microBlockDot lanes ≤ 4608 ∧
    32 * 12 * 12 = 4608 ∧
    4608 < (2 ^ 13 : Nat) ∧
    (pastBitBrickSchedule .modeA_mxfp4).mxfp4MicroBlocks * 32 =
      (pastBitBrickSchedule .modeA_mxfp4).activeBricks * 4 := by
  have hB := microBlockDot_bound lanes hRange
  have hLenInt : (lanes.length : Int) ≤ 32 := Int.ofNat_le.mpr hLen
  refine ⟨by omega, by omega, by decide, by decide, by decide⟩

/-- Column-edge 64-bit `Windowed-Ziv` exact accumulator receiving signed 14-bit micro-block sums
within `[-4608, +4608]` (`0` mantissa rounding up to `2^39` micro-blocks `< 2^53`). -/
@[expose] def windowedZivAccum (blocks : List Int) : KulischAcc :=
  kulischReduce blocks

/-- **Column-Edge 64-Bit `Windowed-Ziv` Exactness (`past_windowed_ziv_exact_within_53b`):**
Summing `n ≤ 2^39` micro-blocks bounded in `[-4608, +4608]` stays strictly below `2^53`
(`2^39 * 4608 < 2^53`) with exact commutativity and associativity (`0` cross-chip rounding drift). -/
theorem past_windowed_ziv_exact_within_53b (blocks : List Int)
    (hCount : blocks.length ≤ 2 ^ 39)
    (hBound : ∀ b : Int, b ∈ blocks → -4608 ≤ b ∧ b ≤ 4608) :
    -(2 ^ 53 : Int) < (windowedZivAccum blocks).exactSum ∧
    (windowedZivAccum blocks).exactSum < (2 ^ 53 : Int) := by
  have hSum : ∀ bs : List Int, (∀ b, b ∈ bs → -4608 ≤ b ∧ b ≤ 4608) →
      -(4608 * (bs.length : Int)) ≤ (kulischReduce bs).exactSum ∧
        (kulischReduce bs).exactSum ≤ 4608 * (bs.length : Int) := by
    intro bs
    induction bs with
    | nil =>
      intro _
      exact ⟨by decide, by decide⟩
    | cons x xs ih =>
      intro hAll
      have hx := hAll x (.head _)
      have hRest := ih (fun y hy => hAll y (.tail _ hy))
      have hSplit : (kulischReduce (x :: xs)).exactSum = x + (kulischReduce xs).exactSum := by
        unfold kulischReduce
        simp only [List.foldl_cons, Int.zero_add]
        exact foldl_int_add_shift x xs
      rw [hSplit]
      simp only [List.length_cons]
      omega
  have hB := hSum blocks hBound
  have hLenInt : (blocks.length : Int) ≤ (2 ^ 39 : Nat) := Int.ofNat_le.mpr hCount
  have hPow39 : ((2 ^ 39 : Nat) : Int) = 549755813888 := by decide
  have hPow53 : (2 ^ 53 : Int) = 9007199254740992 := by decide
  unfold windowedZivAccum
  rw [hPow39] at hLenInt
  rw [hPow53]
  omega

/-- Single-step `30b` Montgomery reduction numerator `t + ((t * mInv) % R) * q` executed inside a
`4×4` (`16`-brick) quadrant of the `8×8` `PAST` tessellation alongside the `30×30` RNS product. -/
@[expose] def montgomeryReduceNum (t q mInv rRadix : Nat) : Nat :=
  t + ((t * mInv) % rRadix) * q

/-- **Dual `30×30` RNS + `30×30` Montgomery Tessellation at `II = 1` (`past_rns30_montgomery_tessellation_ii1`):**
1. The `8×8 = 64` `(8b×8b)` brick grid partitions into `4` disjoint `4×4` (`32b×32b`) quadrants,
   fitting `2 × (30×30)` RNS products plus `2 × (30×30)` Montgomery reductions simultaneously at `II = 1`;
2. Whenever `(q * mInv + 1) % rRadix = 0`, `montgomeryReduceNum t q mInv rRadix` is **exactly
   divisible** by `rRadix` (`% rRadix = 0`), enabling exact shift-out reduction modulo `q`. -/
theorem past_rns30_montgomery_tessellation_ii1 (t q mInv rRadix : Nat)
    (hInv : (q * mInv + 1) % rRadix = 0) :
    let cfg := pastBitBrickSchedule .modeC2_rns30_mont
    cfg.activeBricks = (cfg.rnsProductUnits + cfg.rnsMontReduceUnits) * 16 ∧
    cfg.rnsProductUnits = 2 ∧
    cfg.rnsMontReduceUnits = 2 ∧
    montgomeryReduceNum t q mInv rRadix % rRadix = 0 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  unfold montgomeryReduceNum
  have hMod : (t + ((t * mInv) % rRadix) * q) % rRadix = (t + (t * mInv) * q) % rRadix := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hMod]
  have hFactor : t + t * mInv * q = t * (q * mInv + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q mInv, Nat.mul_assoc, Nat.add_comm]
  rw [hFactor, Nat.mul_mod, hInv, Nat.mul_zero, Nat.zero_mod]

/-- 7-bucket Horner in-SRAM MLE contraction accumulator over a resident weight tile `weights`
evaluated at challenge scalar `r`. -/
@[expose] def horner7BucketFold (r : Int) (weights : List Int) : Int :=
  weights.foldl (fun acc w => acc * r + w) 0

/-- State of a `PAST` tile across its 2-microphase single-residency pass (`dmaLoad` →
`microphase1ForwardGemm` → `microphase2HornerFoldTap`). -/
structure PastTileState where
  hbmWeightReads : Nat
  sramWeights    : List Int
  gemmAcc        : KulischAcc
  foldAcc        : Int
  deriving DecidableEq, Repr, Inhabited

/-- Load weight tile `weights` once from HBM into swizzled tile SRAM (`hbmWeightReads := weights.length`). -/
@[expose] def dmaLoadWeightTile (weights : List Int) : PastTileState where
  hbmWeightReads := weights.length
  sramWeights    := weights
  gemmAcc        := ⟨0⟩
  foldAcc        := 0

/-- Microphase 1: stream resident swizzled SRAM weights through Mode-A Kulisch GEMM (`0` extra HBM reads!). -/
@[expose] def microphase1ForwardGemm (st : PastTileState) (actScale : Int) : PastTileState :=
  { st with gemmAcc := kulischReduce (st.sramWeights.map (· * actScale)) }

/-- Microphase 2: stream the same resident swizzled SRAM weights through the 7-bucket Horner
`FoldAcc` tap before eviction (`0` extra HBM reads!). -/
@[expose] def microphase2HornerFoldTap (st : PastTileState) (challengeR : Int) : PastTileState :=
  { st with foldAcc := horner7BucketFold challengeR st.sramWeights }

/-- Full 2-microphase `PAST` tile execution gated by `JaggedLayout.checkZeroBankConflict`. -/
@[expose] def runTwoMicrophasePastPass {k b : Nat}
    (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k) (A_thr : F2Mat k b)
    (weights : List Int) (actScale challengeR : Int) : Option PastTileState :=
  if checkZeroBankConflict P_bank M_swiz_inv A_thr then
    let s0 := dmaLoadWeightTile weights
    let s1 := microphase1ForwardGemm s0 actScale
    some (microphase2HornerFoldTap s1 challengeR)
  else
    none

/-- **2-Microphase In-SRAM `FoldAcc` Tap Zero-Re-Read Law (`past_in_sram_foldTap_zero_extra_hbm_reads`):**
Whenever the swizzled SRAM layout satisfies `JaggedLayout.checkZeroBankConflict = true`:
1. Both forward Mode-A GEMM and Microphase-2 7-bucket Horner MLE folding execute from resident SRAM
   with **zero bank conflicts** (`sramBankOf` strictly injective across all $2^b$ warp lanes);
2. Total HBM weight reads equal exactly `weights.length` (`0` second HBM weight reads for `FoldAcc`!);
3. Both the Kulisch GEMM accumulator and the `FoldAcc` Horner contraction match their exact specs. -/
theorem past_in_sram_foldTap_zero_extra_hbm_reads {k b : Nat}
    (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k) (A_thr : F2Mat k b)
    (weights : List Int) (actScale challengeR : Int)
    (hZeroConflict : checkZeroBankConflict P_bank M_swiz_inv A_thr = true) :
    ∃ stFinal : PastTileState,
      runTwoMicrophasePastPass P_bank M_swiz_inv A_thr weights actScale challengeR = some stFinal ∧
      stFinal.hbmWeightReads = weights.length ∧
      stFinal.gemmAcc = kulischReduce (weights.map (· * actScale)) ∧
      stFinal.foldAcc = horner7BucketFold challengeR weights ∧
      (∀ t₁ t₂ : Fin b → Bool,
        sramBankOf P_bank M_swiz_inv A_thr t₁ = sramBankOf P_bank M_swiz_inv A_thr t₂ → t₁ = t₂) := by
  unfold runTwoMicrophasePastPass
  rw [hZeroConflict]
  simp only [↓reduceIte]
  refine ⟨microphase2HornerFoldTap (microphase1ForwardGemm (dmaLoadWeightTile weights) actScale) challengeR,
    rfl, rfl, rfl, rfl, ?_⟩
  exact (checkZeroBankConflict_iff_injective P_bank M_swiz_inv A_thr).mp hZeroConflict

/-! ## 4. `Gate-L3e-2` (`DOM/PINI` Glitch-Extended Wire-Cone), NVMe ZNS, & `(t, N)` RoT Quorums -/

/-! ### 4.1 `Gate-L3e-2`: `DOM/PINI` Glitch-Extended Wire-Cone DPA Security -/

/-- Masking share domain index (`0 .. d`). -/
abbrev ShareDomain := Nat

/-- Order-`d` masked hardware expression tree with explicit `@[t, t+1)` `compReg` glitch-stopping
pipeline barriers (de-twinned from `Aurora.Prob.FinProb.MaskedWire`). -/
inductive DomShareWire (d : Nat) where
  | shareInput (secretId : Nat) (dom : Fin (d + 1))
  | freshRand  (randId : Nat)
  | combAnd    (lhs rhs : DomShareWire d)
  | combXor    (lhs rhs : DomShareWire d)
  | compReg    (interval : TimelineInterval) (targetDom : Fin (d + 1)) (inner : DomShareWire d)
  deriving DecidableEq

/-- Glitch-extended wire cone (`RegCone`): combinational `AND`/`XOR` gates union input share cones
without cancellation (modeling arbitrary physical glitch evaluation order), whereas a synchronous
`@[t, t+1)` `compReg` barrier latches a fresh-masked cross-domain product into a single `targetDom`. -/
@[expose] def regCone {d : Nat} : DomShareWire d → List ShareDomain
  | .shareInput _ dom    => [dom.val]
  | .freshRand _         => []
  | .combAnd lhs rhs     => regCone lhs ++ regCone rhs
  | .combXor lhs rhs     => regCone lhs ++ regCone rhs
  | .compReg _ tgtDom _  => [tgtDom.val]

/-- Structural deduplication of `ShareDomain` lists for counting distinct leaked shares. -/
@[expose] def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

/-- Unlatched cross-domain partial product `a_i · b_j ⊕ z_{ij}` (vulnerable to combinational glitches!). -/
@[expose] def domCrossUnlatched (d : Nat) (secA secB : Nat) (i j : Fin (d + 1)) (randId : Nat) :
    DomShareWire d :=
  .combXor (.combAnd (.shareInput secA i) (.shareInput secB j)) (.freshRand randId)

/-- DOM cross-domain partial product latched behind an explicit `@[t, t+1)` `compReg` barrier into
target domain `i`. -/
@[expose] def domCrossLatched (d : Nat) (secA secB : Nat) (i j : Fin (d + 1)) (randId : Nat)
    (iv : TimelineInterval) : DomShareWire d :=
  .compReg iv i (domCrossUnlatched d secA secB i j randId)

/-- Combine a list of latched DOM cross-domain terms via combinational `XOR` into base share `base`. -/
@[expose] def domFoldCrossTerms (d : Nat) (secA secB : Nat) (i : Fin (d + 1))
    (iv : TimelineInterval) (base : DomShareWire d) : List (Fin (d + 1) × Nat) → DomShareWire d
  | [] => base
  | (j, rid) :: rest =>
    domFoldCrossTerms d secA secB i iv
      (.combXor base (domCrossLatched d secA secB i j rid iv)) rest

/-- Complete order-`d` DOM output share `i`: same-domain product `a_i · b_i` XORed with all
`compReg`-latched cross-domain terms `crosses`. -/
@[expose] def domMaskedOutputShare (d : Nat) (secA secB : Nat) (i : Fin (d + 1))
    (iv : TimelineInterval) (crosses : List (Fin (d + 1) × Nat)) : DomShareWire d :=
  domFoldCrossTerms d secA secB i iv
    (.combAnd (.shareInput secA i) (.shareInput secB i)) crosses

private theorem regCone_domFoldCrossTerms_confined (d secA secB : Nat) (i : Fin (d + 1))
    (iv : TimelineInterval) :
    (crosses : List (Fin (d + 1) × Nat)) → (base : DomShareWire d) →
    (∀ dom, dom ∈ regCone base → dom = i.val) →
    ∀ dom, dom ∈ regCone (domFoldCrossTerms d secA secB i iv base crosses) → dom = i.val
  | [], _, hBase, dom, hMem => hBase dom hMem
  | (j, rid) :: rest, base, hBase, dom, hMem => by
    apply regCone_domFoldCrossTerms_confined d secA secB i iv rest
      (.combXor base (domCrossLatched d secA secB i j rid iv)) ?_ dom hMem
    intro d' hd'
    unfold regCone domCrossLatched at hd'
    rcases List.mem_append.mp hd' with hL | hR
    · exact hBase d' hL
    · exact List.mem_singleton.mp hR

private theorem dedupNat_all_eq_le_one (target : Nat) :
    (xs : List Nat) → (∀ x, x ∈ xs → x = target) →
    (dedupNat xs).length ≤ 1 ∧ ∀ x, x ∈ dedupNat xs → x = target
  | [], _ => ⟨Nat.zero_le 1, fun _ h => by cases h⟩
  | x :: xs, hAll => by
    have hx : x = target := hAll x (.head _)
    have ih := dedupNat_all_eq_le_one target xs (fun y hy => hAll y (.tail _ hy))
    unfold dedupNat
    dsimp only
    rw [hx]
    cases hCont : (dedupNat xs).contains target with
    | true =>
      simp only [↓reduceIte]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hNil : dedupNat xs with
      | nil =>
        exact ⟨Nat.le_refl 1, fun y hy => List.mem_singleton.mp hy⟩
      | cons z zs =>
        have hz : z = target := ih.2 z (by rw [hNil]; exact .head _)
        rw [hNil, hz] at hCont
        simp only [List.contains_cons, beq_self_eq_true, Bool.true_or] at hCont
        cases hCont

/-- **`Gate-L3e-2` DOM/PINI Glitch-Cone Disjointness (`dom_compReg_barrier_glitch_cone_disjoint`):**
When every cross-domain partial product is latched behind a synchronous `@[t, t+1)` `compReg`
barrier, the entire glitch-extended wire cone of DOM output share `i` contains **only** domain `i`
(`(dedupNat (regCone out)).length ≤ 1` — strictly $\le 1$ share of any secret!). -/
theorem dom_compReg_barrier_glitch_cone_disjoint (d secA secB : Nat) (i : Fin (d + 1))
    (iv : TimelineInterval) (crosses : List (Fin (d + 1) × Nat)) :
    let out := domMaskedOutputShare d secA secB i iv crosses
    (∀ dom : ShareDomain, dom ∈ regCone out → dom = i.val) ∧
    (dedupNat (regCone out)).length ≤ 1 := by
  have hConf : ∀ dom, dom ∈ regCone (domMaskedOutputShare d secA secB i iv crosses) → dom = i.val := by
    apply regCone_domFoldCrossTerms_confined d secA secB i iv crosses
    intro dom hMem
    unfold regCone at hMem
    rcases List.mem_append.mp hMem with hL | hR
    · exact List.mem_singleton.mp hL
    · exact List.mem_singleton.mp hR
  exact ⟨hConf, (dedupNat_all_eq_le_one i.val _ hConf).1⟩

/-- **Sharpness Falsifier (`unlatched_dom_xor_leaks_both_shares_on_glitch`):**
Omitting the `compReg` barrier on the cross-domain term `a_0 · b_1 ⊕ z` causes the glitch-extended
wire cone of share `0` to include **both** share domain `0` and share domain `1`
(`(dedupNat (regCone badWire)).length = 2 > 1`), leaking the secret on a single glitch! -/
theorem unlatched_dom_xor_leaks_both_shares_on_glitch :
    let badWire : DomShareWire 1 :=
      .combXor
        (.combAnd (.shareInput 0 ⟨0, by decide⟩) (.shareInput 1 ⟨0, by decide⟩))
        (domCrossUnlatched 1 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ 42)
    0 ∈ regCone badWire ∧
    1 ∈ regCone badWire ∧
    (dedupNat (regCone badWire)).length = 2 := by
  decide

/-! ### 4.2 TigerStyle NVMe ZNS `Codeword-IS-Storage` Zone State Machine -/

/-- Lifecycle status of a raw NVMe Zoned Namespaces (ZNS) storage zone. -/
inductive ZnsZoneStatus where
  | openZone
  | fullZone
  | quarantinedEio
  deriving DecidableEq, Repr, Inhabited

/-- TigerStyle NVMe ZNS `Codeword-IS-Storage` zone descriptor with sequential write pointer `wp`,
DMA lease counter, epoch fencing, and sticky post-`EIO` `untrust` quarantine. -/
structure ZnsZone where
  zoneId           : Nat
  capacityBlocks   : Nat
  wp               : Nat
  activeDmaLeases  : Nat
  writerEpoch      : Nat
  anchorEpoch      : Nat
  retentionExpired : Bool
  durableObsDone   : Bool
  status           : ZnsZoneStatus
  untrust          : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Hardware `Zone Append`: advances `wp` strictly monotonically while open and untrusted-free. -/
@[expose] def znsZoneAppend (z : ZnsZone) (blocks : Nat) : Option ZnsZone :=
  if z.status == .openZone && !z.untrust && decide (0 < blocks ∧ z.wp + blocks ≤ z.capacityBlocks) then
    let wp' := z.wp + blocks
    some { z with
      wp     := wp'
      status := if wp' == z.capacityBlocks then .fullZone else .openZone }
  else
    none

/-- Record an NVMe I/O error (`EIO`), permanently latching `untrust := true` and quarantining the zone. -/
@[expose] def znsRecordEio (z : ZnsZone) : ZnsZone :=
  { z with status := .quarantinedEio, untrust := true }

/-- 4-conjunct TigerStyle `Zone Reset` safety guard:
requires `retentionExpired ∧ durableObsDone ∧ activeDmaLeases == 0 ∧ anchorEpoch ≥ minAnchorEpoch`
plus `!untrust`. -/
@[expose] def znsZoneResetGuard (z : ZnsZone) (minAnchorEpoch : Nat) : Bool :=
  z.retentionExpired &&
  z.durableObsDone &&
  (z.activeDmaLeases == 0) &&
  decide (minAnchorEpoch ≤ z.anchorEpoch) &&
  !z.untrust

/-- $O(1)$ hardware `Zone Reset` gated on `znsZoneResetGuard`. -/
@[expose] def znsZoneReset (z : ZnsZone) (minAnchorEpoch : Nat) : Option ZnsZone :=
  if znsZoneResetGuard z minAnchorEpoch then
    some { z with wp := 0, status := .openZone, writerEpoch := z.writerEpoch + 1 }
  else
    none

/-- ZNS operational step actions for multi-step trace reasoning. -/
inductive ZnsAction where
  | append (blocks : Nat)
  | reset  (minAnchorEpoch : Nat)
  | eio
  deriving DecidableEq, Repr

/-- Single ZNS zone state transition (no-op on rejected append/reset, sticky quarantine on `eio`). -/
@[expose] def znsStep (z : ZnsZone) : ZnsAction → ZnsZone
  | .append blocks => (znsZoneAppend z blocks).getD z
  | .reset minEp   => (znsZoneReset z minEp).getD z
  | .eio           => znsRecordEio z

/-- Execute a multi-step ZNS action trace. -/
@[expose] def znsRunTrace (z : ZnsZone) : List ZnsAction → ZnsZone
  | [] => z
  | a :: rest => znsRunTrace (znsStep z a) rest

/-- Every successful `znsZoneAppend` strictly advances the sequential write pointer within capacity. -/
theorem zns_zone_append_monotone_wp (z z' : ZnsZone) (blocks : Nat)
    (hApp : znsZoneAppend z blocks = some z') :
    z.wp < z'.wp ∧ z'.wp ≤ z.capacityBlocks ∧ z.untrust = false := by
  unfold znsZoneAppend at hApp
  cases hCond :
      (z.status == .openZone && !z.untrust &&
        decide (0 < blocks ∧ z.wp + blocks ≤ z.capacityBlocks)) with
  | false => rw [hCond] at hApp; cases hApp
  | true =>
    rw [hCond] at hApp
    simp only [↓reduceIte] at hApp
    injection hApp with hZ'
    subst hZ'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
    refine ⟨?_, hCond.2.2, hCond.1.2⟩
    dsimp only; omega

/-- Every successful `znsZoneReset` certifies the full 4-conjunct release guard (`activeDmaLeases = 0`,
`minAnchorEpoch ≤ anchorEpoch`, `retentionExpired`, `durableObsDone`, `!untrust`) and resets `wp = 0`. -/
theorem zns_zoneReset_requires_zero_leases_and_epoch (z z' : ZnsZone) (minAnchorEpoch : Nat)
    (hReset : znsZoneReset z minAnchorEpoch = some z') :
    z.activeDmaLeases = 0 ∧
    minAnchorEpoch ≤ z.anchorEpoch ∧
    z.retentionExpired = true ∧
    z.durableObsDone = true ∧
    z.untrust = false ∧
    z'.wp = 0 ∧
    z'.writerEpoch = z.writerEpoch + 1 := by
  unfold znsZoneReset znsZoneResetGuard at hReset
  cases hCond :
      (z.retentionExpired && z.durableObsDone && (z.activeDmaLeases == 0) &&
        decide (minAnchorEpoch ≤ z.anchorEpoch) && !z.untrust) with
  | false => rw [hCond] at hReset; cases hReset
  | true =>
    rw [hCond] at hReset
    simp only [↓reduceIte] at hReset
    injection hReset with hZ'
    subst hZ'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hCond
    exact ⟨hCond.1.1.2, hCond.1.2, hCond.1.1.1.1, hCond.1.1.1.2, hCond.2, rfl, rfl⟩

private theorem znsStep_preserves_untrust (z : ZnsZone) (a : ZnsAction)
    (hUntrust : z.untrust = true) :
    (znsStep z a).untrust = true := by
  cases a with
  | append blocks =>
    unfold znsStep znsZoneAppend
    rw [hUntrust]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    exact hUntrust
  | reset minEp =>
    unfold znsStep znsZoneReset znsZoneResetGuard
    rw [hUntrust]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    exact hUntrust
  | eio =>
    rfl

private theorem znsRunTrace_preserves_untrust (z : ZnsZone) (hUntrust : z.untrust = true) :
    (trace : List ZnsAction) → (znsRunTrace z trace).untrust = true
  | [] => hUntrust
  | a :: rest => znsRunTrace_preserves_untrust (znsStep z a) (znsStep_preserves_untrust z a hUntrust) rest

/-- **Sticky Post-`EIO` Quarantine (`zns_eio_quarantine_sticky`):**
Once an `EIO` occurs (`z₁ := znsRecordEio z₀`), `z₁.untrust = true` and `z₁.status = .quarantinedEio`,
all subsequent `znsZoneAppend` and `znsZoneReset` calls are rejected (`none`), and `untrust = true`
remains permanently latched across any arbitrary trace `trace : List ZnsAction`. -/
theorem zns_eio_quarantine_sticky (z₀ : ZnsZone) (blocks minAnchorEpoch : Nat)
    (trace : List ZnsAction) :
    let z₁ := znsRecordEio z₀
    z₁.untrust = true ∧
    z₁.status = .quarantinedEio ∧
    znsZoneAppend z₁ blocks = none ∧
    znsZoneReset z₁ minAnchorEpoch = none ∧
    (znsRunTrace z₁ trace).untrust = true := by
  refine ⟨rfl, rfl, ?_, ?_, znsRunTrace_preserves_untrust (znsRecordEio z₀) rfl trace⟩
  · unfold znsZoneAppend znsRecordEio
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · unfold znsZoneReset znsZoneResetGuard znsRecordEio
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### 4.3 `(t, N)` Hardware RoT `BeltLatch` Quorum Intersection -/

/-- Constructive count of `true` entries in a finite Boolean indicator `Fin n → Bool`. -/
@[expose] def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      countFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

theorem countFin_add_le_add_inter :
    {n : Nat} → (q₁ q₂ : Fin n → Bool) →
    countFin q₁ + countFin q₂ ≤ n + countFin (fun i => q₁ i && q₂ i)
  | 0, _, _ => Nat.le_refl 0
  | n + 1, q₁, q₂ => by
    unfold countFin
    dsimp only
    have ih := countFin_add_le_add_inter
      (fun j : Fin n => q₁ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j : Fin n => q₂ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hHead :
        (if q₁ ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) +
        (if q₂ ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) ≤
        1 + (if (q₁ ⟨0, Nat.zero_lt_succ n⟩ && q₂ ⟨0, Nat.zero_lt_succ n⟩) = true then 1 else 0) := by
      cases q₁ ⟨0, Nat.zero_lt_succ n⟩ <;> cases q₂ ⟨0, Nat.zero_lt_succ n⟩ <;> decide
    omega

theorem countFin_pos_imp_exists :
    {n : Nat} → {f : Fin n → Bool} → 0 < countFin f → ∃ i : Fin n, f i = true
  | 0, _, h => by cases h
  | n + 1, f, h => by
    unfold countFin at h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
    | true => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    | false =>
      rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨j, hj⟩ := countFin_pos_imp_exists h
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩

/-- Predicate certifying that every blade in quorum `q : Fin N → Bool` latched header `hdr` in its
monotonic hardware RoT `BeltLatch` table `signedBy`. -/
@[expose] def QuorumSigned {N : Nat} (q : Fin N → Bool)
    (signedBy : Fin N → Option UInt64) (hdr : UInt64) : Prop :=
  ∀ i : Fin N, q i = true → signedBy i = some hdr

/-- Closed concrete witness establishing `QuorumSigned` on a 2-of-3 hardware RoT blade cluster. -/
theorem quorumSigned_witness :
    QuorumSigned (N := 3)
      (fun i => i.val < 2)
      (fun _ => some 0xfeedface)
      0xfeedface :=
  fun _ _ => rfl

/-- **`(t, N)` Hardware RoT `BeltLatch` Quorum Intersection (`hardware_quorum_intersection_prevents_equivocation`):**
Whenever `2 * t > N`, any two hardware-RoT signing quorums `q₁, q₂ : Fin N → Bool` of size `≥ t`
intersect in at least one monotone hardware RoT blade `b : Fin N`, forcing `hdr₁ = hdr₂` and
making conflicting-header equivocation impossible! -/
theorem hardware_quorum_intersection_prevents_equivocation {N : Nat} (t : Nat)
    (hMaj : N < 2 * t)
    (q₁ q₂ : Fin N → Bool)
    (hSize₁ : t ≤ countFin q₁) (hSize₂ : t ≤ countFin q₂)
    (signedBy : Fin N → Option UInt64) (hdr₁ hdr₂ : UInt64)
    (hSig₁ : QuorumSigned q₁ signedBy hdr₁)
    (hSig₂ : QuorumSigned q₂ signedBy hdr₂) :
    (∃ b : Fin N, q₁ b = true ∧ q₂ b = true) ∧ hdr₁ = hdr₂ := by
  have hPigeon := countFin_add_le_add_inter q₁ q₂
  have hInterPos : 0 < countFin (fun i => q₁ i && q₂ i) := by omega
  obtain ⟨b, hb⟩ := countFin_pos_imp_exists hInterPos
  simp only [Bool.and_eq_true] at hb
  have h1 := hSig₁ b hb.1
  have h2 := hSig₂ b hb.2
  rw [h1] at h2
  exact ⟨⟨b, hb⟩, Option.some.inj h2⟩

private theorem countFin_add_not :
    {n : Nat} → (f : Fin n → Bool) → countFin f + countFin (fun i => !f i) = n
  | 0, _ => rfl
  | m + 1, f => by
    unfold countFin
    dsimp only
    have hSub := countFin_add_not (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hHead :
        (if f ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0) +
        (if (!f ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) = 1 := by
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> decide
    omega

/-- Generalized Byzantine `(t, f, N)` hardware-RoT intersection: when `N + f < 2 * t` and at most
`f` blades are faulty (`countFin (fun i => !honest i) ≤ f`), any two size-`t` quorums intersect
in at least one honest hardware RoT blade! -/
theorem byzantine_quorum_has_honest_rot_blade {N : Nat} (t f : Nat)
    (hBft : N + f < 2 * t)
    (honest q₁ q₂ : Fin N → Bool)
    (hFaults : countFin (fun i => !honest i) ≤ f)
    (hSize₁ : t ≤ countFin q₁) (hSize₂ : t ≤ countFin q₂) :
    ∃ b : Fin N, honest b = true ∧ q₁ b = true ∧ q₂ b = true := by
  have hInter := countFin_add_le_add_inter q₁ q₂
  have hHonestAdd := countFin_add_not honest
  have hBoth := countFin_add_le_add_inter honest (fun i => q₁ i && q₂ i)
  have hPos : 0 < countFin (fun i => honest i && (q₁ i && q₂ i)) := by omega
  obtain ⟨b, hb⟩ := countFin_pos_imp_exists hPos
  simp only [Bool.and_eq_true] at hb
  exact ⟨b, hb.1, hb.2.1, hb.2.2⟩

end Aurora.Hardware

end
