module
import Std.Data.HashMap.Lemmas
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section
namespace Aurora.Hardware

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

/-- Sound path approximation of Anvil §5.2. A handshake contributes only its
guaranteed minimum, even when the runtime latency is much larger. -/
@[expose] def AnvilEventEdge.delay (e : AnvilEventEdge) : Nat :=
  match e.kind with
  | .fixedDelay n | .dynamicHandshake _ _ n => n

@[expose] def checkAnvilPath (G : AnvilEventGraph) (b : Nat) : Nat → Nat → Nat → Bool
  | 0, a, gap => a == b && gap == 0
  | n+1, a, gap =>
    (a == b && gap == 0) || G.any fun e =>
      e.src == a && checkAnvilPath G b n e.dst (gap - e.delay)

/- Store one plus the greatest delay to the target, or zero if unreachable.
Each round reads only the preceding table. In particular a cycle cannot spend
more than one unit of fuel in a round, even if its edges are in reverse order. -/
private abbrev Delays := Std.HashMap Nat Nat

private def extendDelay (prev acc : Delays) (e : AnvilEventEdge) : Delays :=
  let tail := prev.getD e.dst 0
  if tail = 0 then acc
  else acc.insert e.src (max (acc.getD e.src 0) (tail + e.delay))

private theorem extendDelay_spec (prev acc : Delays) (e : AnvilEventEdge) (a gap : Nat) :
    gap < (extendDelay prev acc e).getD a 0 ↔
      gap < acc.getD a 0 ∨ (e.src = a ∧ gap - e.delay < prev.getD e.dst 0) := by
  unfold extendDelay
  dsimp only
  split
  · omega
  · rw [Std.HashMap.getD_insert]
    by_cases h : e.src = a
    · subst a
      simp only [beq_self_eq_true, ↓reduceIte, eq_self, true_and]
      omega
    · simp [h]

private theorem relax_spec (prev : Delays) (es : AnvilEventGraph) (acc : Delays) (a gap : Nat) :
    gap < (es.foldl (extendDelay prev) acc).getD a 0 ↔
      gap < acc.getD a 0 ∨ ∃ e ∈ es, e.src = a ∧ gap - e.delay < prev.getD e.dst 0 := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, extendDelay_spec]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

private def pathDelays (G : AnvilEventGraph) (seed : Delays) (n : Nat) : Delays :=
  Nat.repeatTR (fun prev => G.foldl (extendDelay prev) seed) n seed

/-- Bounded longest paths, with a sparse entry per reachable vertex. -/
def checkAnvilPathFast (G : AnvilEventGraph) (b n a gap : Nat) : Bool :=
  decide (gap < (pathDelays G ((∅ : Delays).insert b 1) n).getD a 0)

@[csimp] theorem checkAnvilPath_csimp : @checkAnvilPath = @checkAnvilPathFast := by
  funext G b n a gap
  let seed := (∅ : Delays).insert b 1
  have base (x g : Nat) : g < seed.getD x 0 ↔ x = b ∧ g = 0 := by
    simp only [seed, Std.HashMap.getD_insert, Std.HashMap.getD_empty, beq_iff_eq]
    split <;> omega
  apply Bool.eq_iff_iff.mpr
  simp only [checkAnvilPathFast, decide_eq_true_eq]
  change checkAnvilPath G b n a gap = true ↔ gap < (pathDelays G seed n).getD a 0
  unfold pathDelays
  rw [← Nat.repeat_eq_repeatTR]
  induction n generalizing a gap with
  | zero => simp only [Nat.repeat, base, checkAnvilPath, Bool.and_eq_true, beq_iff_eq]
  | succ n ih =>
    simp only [Nat.repeat, relax_spec, base, checkAnvilPath, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, List.any_eq_true, ih]

@[expose] def checkAnvilStaticLeG (G : AnvilEventGraph) (a b : Nat) (gap : Nat := 0) : Bool :=
  checkAnvilPath G b G.length a gap

private theorem edge_delay_le (G : AnvilEventGraph) (σ : Nat → Nat)
    (hs : AnvilScheduleValid G σ) (e : AnvilEventEdge) (he : e ∈ G) :
    σ e.src + e.delay ≤ σ e.dst := by
  have h := hs e he
  unfold AnvilEventEdge.delay
  cases hk : e.kind <;> rw [hk] at h <;> dsimp only at h ⊢ <;> omega

private theorem path_sound (G : AnvilEventGraph) (σ : Nat → Nat)
    (hs : AnvilScheduleValid G σ) (b n a gap : Nat)
    (h : checkAnvilPath G b n a gap = true) : σ a + gap ≤ σ b := by
  induction n generalizing a gap with
  | zero =>
    simp [checkAnvilPath] at h
    rw [h.1, h.2, Nat.add_zero]
    exact Nat.le_refl _
  | succ n ih =>
    simp only [checkAnvilPath, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.any_eq_true] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨e,he,rfl,hpath⟩
    · exact Nat.le_refl _
    · have h1 := ih _ _ hpath
      have h2 := edge_delay_le G σ hs e he
      omega

theorem checkAnvilStaticLeG_sound (G : AnvilEventGraph) (a b gap : Nat)
    (h : checkAnvilStaticLeG G a b gap = true) (σ : Nat → Nat) (hs : AnvilScheduleValid G σ) :
    σ a + gap ≤ σ b := path_sound G σ hs b G.length a gap h

/-- Mutations are anchored to events before timestamps are assigned. -/
structure AnvilWrite where
  clockId : Nat
  regId : Nat
  event : AnvilEventId
  value : UInt64

@[expose] def AnvilWrite.atSchedule (σ : Nat → Nat) (w : AnvilWrite) : RegMutation :=
  ⟨w.clockId, w.regId, σ w.event, w.value⟩

@[expose] def checkAnvilContract (G : AnvilEventGraph) (c : AnvilTimingContract)
    (use : AnvilEventLifetime) (writes : List AnvilWrite) : Bool :=
  checkAnvilStaticLeG G c.lifetime.startEv use.startEv &&
  checkAnvilStaticLeG G use.startEv use.endEv 1 &&
  checkAnvilStaticLeG G use.endEv c.lifetime.endEv &&
  writes.all fun w =>
    w.regId != c.regId || w.clockId != c.clockId ||
    checkAnvilStaticLeG G w.event c.lifetime.startEv 1 ||
    checkAnvilStaticLeG G c.lifetime.endEv w.event

theorem anvil_static_contract_safe (G : AnvilEventGraph) (c : AnvilTimingContract)
    (use : AnvilEventLifetime) (writes : List AnvilWrite)
    (h : checkAnvilContract G c use writes = true) :
    AnvilLifetimeCovers G c.lifetime use ∧
    ∀ σ, AnvilScheduleValid G σ →
      let log := writes.map (AnvilWrite.atSchedule σ)
      σ use.startEv < σ use.endEv ∧ anvilSustainedDynamic c σ log = true ∧
      ∀ t, σ use.startEv ≤ t → t < σ use.endEv →
        regValueAt c.regId c.clockId c.initVal log t =
        regValueAt c.regId c.clockId c.initVal log (σ c.lifetime.startEv) := by
  simp only [checkAnvilContract, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hlo,hgap⟩,hhi⟩,hw⟩ := h
  have covers : AnvilLifetimeCovers G c.lifetime use := fun σ hs =>
    ⟨checkAnvilStaticLeG_sound _ _ _ 0 hlo σ hs, checkAnvilStaticLeG_sound _ _ _ 0 hhi σ hs⟩
  refine ⟨covers, ?_⟩
  intro σ hs log
  have safe : anvilSustainedDynamic c σ log = true := by
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨w,hin,rfl⟩ := List.mem_map.mp hm
    have hw' := hw w hin
    simp only [Bool.or_eq_true, bne_iff_ne] at hw'
    simp only [AnvilWrite.atSchedule, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    rcases hw' with ((hr | hc) | before) | after
    · exact .inl (.inl hr)
    · exact .inl (.inr hc)
    · exact .inr (decide_eq_false (fun ht => Nat.not_lt_of_le ht.1 (checkAnvilStaticLeG_sound _ _ _ 1 before σ hs)))
    · exact .inr (decide_eq_false (fun ht => Nat.not_lt_of_le (checkAnvilStaticLeG_sound _ _ _ 0 after σ hs) ht.2))
  exact ⟨checkAnvilStaticLeG_sound _ _ _ 1 hgap σ hs, safe,
    fun t => anvil_dynamic_handshake_composition_safe G c use σ log t hs covers safe⟩

theorem anvil_static_rejects_mid_loan_write :
    let g : AnvilEventGraph := [⟨0,1,.dynamicHandshake 2 3 1⟩, ⟨1,2,.fixedDelay 1⟩]
    let c : AnvilTimingContract := ⟨0,1,0,⟨0,2⟩⟩
    checkAnvilStaticLeG g 0 2 2 = true ∧
    checkAnvilContract g c ⟨0,1⟩ [⟨0,1,2,7⟩] = true ∧
    checkAnvilContract g c ⟨0,1⟩ [⟨0,1,1,7⟩] = false := by decide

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

/-! ### 3.1 `8×8` 2D Bit-Brick Tessellation, 14-Bit `E2M1` Micro-Blocks, `Windowed-Ziv`, & two-cycle dual `30b` RNS Montgomery -/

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
- `modeC2_rns30_mont` describes the first cycle, with two independent
  products on the diagonal. The reduction cycle in `PastAndRack` uses all four quadrants. -/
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
    { brickRows := 8, brickCols := 8, modeGf2 := false, activeBricks := 32,
      mxfp4MicroBlocks := 0, rnsProductUnits := 2, rnsMontReduceUnits := 0 }

/-! ## 4.1 `Gate-L3e-2`: `DOM/PINI` Glitch-Extended Wire-Cone DPA Security -/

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

/-- Count occurrences over the whole expression, including sibling registers. -/
@[expose] def randIds {d : Nat} : DomShareWire d → List Nat
  | .shareInput .. => []
  | .freshRand id => [id]
  | .combAnd l r | .combXor l r => randIds l ++ randIds r
  | .compReg _ _ w => randIds w

set_option backward.match.sparseCases false in
@[expose] def maskedIn {d : Nat} (ids : List Nat) : DomShareWire d → Bool
  | .combXor _ (.freshRand rid) => ids.count rid == 1
  | .combXor (.freshRand rid) _ => ids.count rid == 1
  | _ => false

@[expose] def isFreshlyMasked {d : Nat} (w : DomShareWire d) : Bool :=
  maskedIn (randIds w) w

@[expose] def regConeIn {d : Nat} (ids : List Nat) : DomShareWire d → List ShareDomain
  | .shareInput _ dom => [dom.val]
  | .freshRand _ => []
  | .combAnd l r | .combXor l r => regConeIn ids l ++ regConeIn ids r
  | .compReg _ tgt w => if maskedIn ids w then [tgt.val] else regConeIn ids w

@[expose] def regCone {d : Nat} (w : DomShareWire d) : List ShareDomain :=
  regConeIn (randIds w) w

theorem regCone_compReg {d : Nat} (iv : TimelineInterval) (i : Fin (d+1)) (w : DomShareWire d) :
    regCone (.compReg iv i w) = if isFreshlyMasked w then [i.val] else regCone w := rfl

theorem dom_unmasked_register_exposes_both (iv : TimelineInterval) :
    regCone (d := 1) (.compReg iv 0 (.combXor (.shareInput 0 0) (.shareInput 0 1))) =
      [0,1] := rfl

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

private theorem domFold_ids (d a b : Nat) (i : Fin (d+1)) (iv : TimelineInterval)
    (xs : List (Fin (d+1) × Nat)) (base : DomShareWire d) :
    randIds (domFoldCrossTerms d a b i iv base xs) = randIds base ++ xs.map Prod.snd := by
  induction xs generalizing base with
  | nil => simp [domFoldCrossTerms]
  | cons p xs ih =>
    rcases p with ⟨j,r⟩
    simp [domFoldCrossTerms, ih, randIds, domCrossLatched, domCrossUnlatched]

private theorem regCone_domFoldCrossTerms_confined (d a b : Nat) (i : Fin (d+1))
    (iv : TimelineInterval) (ids : List Nat)
    (xs : List (Fin (d+1) × Nat)) (base : DomShareWire d)
    (hu : ∀ p ∈ xs, ids.count p.2 = 1)
    (hb : ∀ k ∈ regConeIn ids base, k = i.val) :
    ∀ k ∈ regConeIn ids (domFoldCrossTerms d a b i iv base xs), k = i.val := by
  induction xs generalizing base with
  | nil => exact hb
  | cons p xs ih =>
    rcases p with ⟨j,r⟩
    rw [domFoldCrossTerms]
    apply ih _ (fun p hp => hu p (.tail _ hp))
    intro k hk
    have h : ids.count r = 1 := hu (j,r) (.head _)
    rw [regConeIn, List.mem_append] at hk
    rcases hk with hl | hr
    · exact hb k hl
    · simpa [domCrossLatched, domCrossUnlatched, regConeIn, maskedIn, h] using hr

/-- Counting a cone preserves every domain and counts each one just once. -/
theorem dedupNat_spec (xs : List Nat) :
    (dedupNat xs).Nodup ∧ ∀ k, k ∈ dedupNat xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    rw [dedupNat]
    dsimp only
    split
    · rename_i present
      have hx := List.contains_iff_mem.mp present
      refine ⟨ih.1, fun k => ⟨fun hk => .tail _ ((ih.2 k).mp hk), ?_⟩⟩
      intro hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact hx
      · exact (ih.2 k).mpr h
    · rename_i absent
      exact ⟨List.nodup_cons.mpr ⟨fun h => absent (List.contains_iff_mem.mpr h), ih.1⟩,
        fun k => by rw [List.mem_cons, List.mem_cons, ih.2]⟩

/-- Only distinct masks justify all the register cuts in this output. -/
theorem dom_compReg_barrier_glitch_cone_disjoint (d a b : Nat) (i : Fin (d+1))
    (iv : TimelineInterval) (xs : List (Fin (d+1) × Nat)) (hf : (xs.map Prod.snd).Nodup) :
    let out := domMaskedOutputShare d a b i iv xs
    (∀ k ∈ regCone out, k = i.val) ∧ (dedupNat (regCone out)).length ≤ 1 := by
  intro out
  have h : ∀ k ∈ regCone out, k = i.val := by
    unfold regCone out domMaskedOutputShare
    rw [domFold_ids]
    apply regCone_domFoldCrossTerms_confined
    · intro p hp
      exact List.nodup_iff_count_of_mem.mp hf _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · simp [regConeIn]
  obtain ⟨nodup, mem⟩ := dedupNat_spec (regCone out)
  have sub : dedupNat (regCone out) ⊆ [i.val] :=
    fun k hk => List.mem_singleton.mpr (h k ((mem k).mp hk))
  exact ⟨h, nodup.length_le_of_subset sub⟩

theorem dom_reused_mask_exposes_sibling :
    let iv : TimelineInterval := ⟨0,0,1,by decide⟩
    let term := domCrossLatched 1 0 1 0 1 23 iv
    regCone term = [0] ∧ regCone (.combXor term term) = [0,1,0,1] := by decide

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

end Aurora.Hardware
end
