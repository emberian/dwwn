module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Soonvar.Projection

public section

namespace Aurora.OS.Soonvar

open Aurora.Core
open Aurora.Core.Syntax

/-! ## 2. Dual Clocks & 4-Level × 64-Slot Varghese `HierarchicalClockWheel` (`24`-bit ticks) -/

/-- Number of levels in the Varghese hierarchical timing wheel (`4`). -/
@[expose] def wheelLevels : Nat := 4

/-- Number of slots per wheel level (`64 = 2^6`). -/
@[expose] def wheelSlotsPerLevel : Nat := 64

/-- Total 24-bit tick span covered by the 4-level × 64-slot wheel (`64^4 = 16,777,216`). -/
@[expose] def wheelMaxTicks : Nat := 16777216

theorem wheel_span_24bit : wheelSlotsPerLevel ^ wheelLevels = wheelMaxTicks := by
  decide

@[expose] public section

/-- Address of a slot in the 4-level × 64-slot Varghese `HierarchicalClockWheel`. -/
structure WheelBucket where
  level : Fin 4
  slot  : Fin 64
  deriving DecidableEq, Repr, Inhabited

end

/-- Tick stride per slot at each level of the 4-level wheel. -/
@[expose] def wheelLevelStride (lvl : Fin 4) : Nat :=
  match lvl.val with
  | 0 => 1
  | 1 => 64
  | 2 => 4096
  | _ => 262144

/-- The finest level whose 64 slots span a remaining horizon. -/
@[expose] def wheelLevelOf (delta : Nat) : Fin 4 :=
  if delta < 64 then ⟨0, by decide⟩
  else if delta < 4096 then ⟨1, by decide⟩
  else if delta < 262144 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- The slot a deadline occupies at a level: one base-64 digit of the deadline. -/
@[expose] def wheelHome (level : Fin 4) (deadlineTick : Nat) : WheelBucket :=
  { level, slot := ⟨(deadlineTick / wheelLevelStride level) % 64, Nat.mod_lt _ (by decide)⟩ }

/-- Internal digit routing. Only checked deadlines can enter the wheel. -/
@[expose] def wheelRoute (nowTick deadlineTick : Nat) : WheelBucket :=
  wheelHome (wheelLevelOf (deadlineTick - nowTick)) deadlineTick

/-- A whole 24-bit revolution would alias an earlier deadline. -/
@[expose] def clockWheelBucket (nowTick deadlineTick : Nat) : Option WheelBucket :=
  if deadlineTick - nowTick < wheelMaxTicks then
    some (wheelRoute nowTick deadlineTick)
  else none

/-- All admitted deadlines route to the level for their remaining horizon. -/
theorem clockWheelBucket_level_exact (nowTick deadlineTick : Nat) (bucket : WheelBucket)
    (h : clockWheelBucket nowTick deadlineTick = some bucket) :
    let delta := deadlineTick - nowTick
    delta < wheelMaxTicks ∧
    (delta < 64 → bucket.level.val = 0) ∧
    (64 ≤ delta → delta < 4096 → bucket.level.val = 1) ∧
    (4096 ≤ delta → delta < 262144 → bucket.level.val = 2) ∧
    (262144 ≤ delta → bucket.level.val = 3) := by
  unfold clockWheelBucket at h
  split at h
  · cases h
    refine ⟨by assumption, ?_, ?_, ?_, ?_⟩
    all_goals
      intros
      show (wheelLevelOf (deadlineTick - nowTick)).val = _
      unfold wheelLevelOf
      repeat' split
      all_goals first | rfl | omega
  · contradiction

/-- One flat cell per (level, slot), with the high two bits selecting the level. -/
@[inline, expose] def WheelBucket.index (b : WheelBucket) : Nat :=
  64 * b.level.val + b.slot.val

theorem WheelBucket.index_lt (b : WheelBucket) : b.index < 256 := by
  unfold index
  omega

theorem WheelBucket.index_inj {a b : WheelBucket} (h : a.index = b.index) : a = b := by
  obtain ⟨l, s⟩ := a
  obtain ⟨m, t⟩ := b
  simp only [index] at h
  have hl : l = m := Fin.ext (by omega)
  have hs : s = t := Fin.ext (by omega)
  rw [hl, hs]

/-- The trusted host owns the clock and the absolute deadlines in each bucket.
The token identifies the parked generation to wake. -/
structure ClockWheel (Token : Type) where
  nowTick : Nat
  cells : Vector (List (Nat × Token)) 256

namespace ClockWheel

@[inline, expose] def buckets {Token : Type} (w : ClockWheel Token) (b : WheelBucket) :
    List (Nat × Token) :=
  w.cells[b.index]'b.index_lt

@[inline, expose] def putBucket {Token : Type} (w : ClockWheel Token) (b : WheelBucket)
    (xs : List (Nat × Token)) : ClockWheel Token :=
  { w with cells := w.cells.set b.index xs b.index_lt }

/-- Pointwise view for the trace proofs. No history of writes is stored. -/
theorem buckets_putBucket {Token : Type} (w : ClockWheel Token) (b : WheelBucket)
    (xs : List (Nat × Token)) :
    (w.putBucket b xs).buckets = updateKey w.buckets b xs := by
  funext c
  by_cases h : c = b
  · subst c
    simp [putBucket, buckets, updateKey, Aurora.Prelude.updateKey]
  · have ne : b.index ≠ c.index := fun e => h (WheelBucket.index_inj e.symm)
    simp [putBucket, buckets, ne, updateKey, Aurora.Prelude.updateKey, h]

@[expose] def empty {Token : Type} (now : Nat) : ClockWheel Token :=
  ⟨now, Vector.replicate 256 []⟩

theorem buckets_empty {Token : Type} (now : Nat) (b : WheelBucket) :
    (empty (Token := Token) now).buckets b = [] := by
  simp [empty, buckets]

@[expose] def schedule {Token : Type} (w : ClockWheel Token) (deadline : Nat) (token : Token) :
    Option (ClockWheel Token) := do
  guard (w.nowTick < deadline)
  let b ← clockWheelBucket w.nowTick deadline
  return w.putBucket b ((deadline, token) :: w.buckets b)

/-- Remove every pending wake-up of one token. -/
@[expose] def cancel {Token : Type} [DecidableEq Token] (w : ClockWheel Token) (token : Token) :
    ClockWheel Token :=
  { w with cells := w.cells.map fun xs => xs.filter fun entry => entry.2 ≠ token }

theorem buckets_cancel {Token : Type} [DecidableEq Token] (w : ClockWheel Token)
    (tok : Token) (b : WheelBucket) :
    (w.cancel tok).buckets b = (w.buckets b).filter (fun x => x.2 ≠ tok) := by
  simp [cancel, buckets]

/-- One entry of a visited bucket: wake it if it is due, otherwise file it
again by its remaining horizon. -/
@[expose] def sift {Token : Type} (now : Nat) (acc : ClockWheel Token × List Token)
    (entry : Nat × Token) : ClockWheel Token × List Token :=
  if entry.1 ≤ now then (acc.1, entry.2 :: acc.2)
  else
    let b := wheelRoute now entry.1
    (acc.1.putBucket b (entry :: acc.1.buckets b), acc.2)

/-- On a slot boundary, remove the bucket, send due entries to the wake list
and cascade remaining entries according to their reduced horizon. -/
@[expose] def cascade {Token : Type} (woken : ClockWheel Token × List Token) (level : Fin 4) :
    ClockWheel Token × List Token :=
  if woken.1.nowTick % wheelLevelStride level ≠ 0 then woken
  else
    let b := wheelHome level woken.1.nowTick
    (woken.1.buckets b).foldl (sift woken.1.nowTick) (woken.1.putBucket b [], woken.2)

/-- Advance one tick, processing the coarsest boundary first. -/
@[expose] def tick {Token : Type} (w : ClockWheel Token) : ClockWheel Token × List Token :=
  [3, 2, 1, 0].foldl cascade ({ w with nowTick := w.nowTick + 1 }, [])

end ClockWheel

theorem clockWheel_rejects_horizon_alias :
    clockWheelBucket 0 262144 = some ⟨3, 1⟩ ∧
    clockWheelBucket 0 17039360 = none ∧ clockWheelBucket 0 wheelMaxTicks = none := by decide

theorem clockWheel_cascades_then_wakes :
    let w : ClockWheel Nat := (ClockWheel.empty 63).putBucket ⟨1, 1⟩ [(65, 7)]
    w.tick.2 = [] ∧ w.tick.1.buckets ⟨0, 1⟩ = [(65, 7)] ∧ w.tick.1.tick.2 = [7] := by
  decide

/-- $2\delta$-skew-safe clock-wheel expiry predicate: a slot expires only once `nowTick` clears
`deadlineTick + 2 * skewDelta`. -/
@[expose] def clockWheelExpired (nowTick deadlineTick skewDelta : Nat) : Bool :=
  decide (deadlineTick + 2 * skewDelta ≤ nowTick)

/-- **2δ-Skew Expiry Safety (`clockWheel_expiry_after_deadline`):**
Clock-wheel expiry implies `nowTick` strictly clears both `deadlineTick` and the full `2 * skewDelta`
relativistic clock-skew guard, and any later tick remains expired. -/
theorem clockWheel_expiry_after_deadline (nowTick deadlineTick skewDelta : Nat)
    (hExp : clockWheelExpired nowTick deadlineTick skewDelta = true) :
    deadlineTick + 2 * skewDelta ≤ nowTick ∧
    deadlineTick ≤ nowTick ∧
    ∀ laterTick : Nat, nowTick ≤ laterTick →
      clockWheelExpired laterTick deadlineTick skewDelta = true := by
  simp only [clockWheelExpired, decide_eq_true_eq] at hExp
  refine ⟨hExp, by omega, ?_⟩
  intro laterTick hLe
  simp only [clockWheelExpired, decide_eq_true_eq]
  omega

/-- No premature expiry inside the `2 * skewDelta` uncertainty window. -/
theorem clockWheel_no_premature_expiry (nowTick deadlineTick skewDelta : Nat)
    (hBefore : nowTick < deadlineTick + 2 * skewDelta) :
    clockWheelExpired nowTick deadlineTick skewDelta = false := by
  simp only [clockWheelExpired, decide_eq_false_iff_not]
  omega

/-- Causal-cone epoch monotonicity check (`parentEra ≤ childEra`). -/
@[expose] def causalEpochMono (parentEra childEra : Nat) : Bool :=
  decide (parentEra ≤ childEra)

theorem causalEpochMono_trans {e₁ e₂ e₃ : Nat}
    (h₁₂ : causalEpochMono e₁ e₂ = true) (h₂₃ : causalEpochMono e₂ e₃ = true) :
    causalEpochMono e₁ e₃ = true := by
  simp only [causalEpochMono, decide_eq_true_eq] at h₁₂ h₂₃ ⊢
  exact Nat.le_trans h₁₂ h₂₃

/-! ## 3. `Soonvar` Polarized Half-Cut (`A⁺ \_α B⁻(α̂)`) With All 7 Constraint Families -/

/-- The public port contains no opening material. -/
structure BlindedPort where
  commitment : Hash256
  domainTag  : UInt64
  deriving DecidableEq, Repr, Inhabited

abbrev Compress := Hash256 → Hash256 → Hash256
abbrev PortInputs := Hash256 × Hash256

/-- The two calls actually made for the opening (payload, salt). -/
@[expose] def portInner (p : Hash256) (tag : UInt64) : PortInputs :=
  (p, ⟨tag, 0, 0, 0⟩)

@[expose] def portOuter (H : Compress) (p salt : Hash256) (tag : UInt64) : PortInputs :=
  (H (portInner p tag).1 (portInner p tag).2, salt)

/-- Domain-separated blinded-port commitment `H(H(payload, tag), salt)`. -/
@[expose] def sealBlindedPort (H : Compress)
    (payload salt : Hash256) (domainTag : UInt64) : BlindedPort :=
  let outer := portOuter H payload salt domainTag
  ⟨H outer.1 outer.2, domainTag⟩

@[expose] def PortCollisionAt (H : Compress) (x y : PortInputs) : Prop :=
  x ≠ y ∧ H x.1 x.2 = H y.1 y.2

/-- Compare the two traces at their outer call, falling back to their inner call
only if the outer preimages coincide. Identical openings give no evidence. -/
@[expose] def extractPortCollision (H : Compress) (p₁ s₁ p₂ s₂ : Hash256) (tag : UInt64) :
    Option (PortInputs × PortInputs) :=
  if (sealBlindedPort H p₁ s₁ tag).commitment ≠ (sealBlindedPort H p₂ s₂ tag).commitment then none
  else if (p₁, s₁) = (p₂, s₂) then none
  else if portOuter H p₁ s₁ tag = portOuter H p₂ s₂ tag then
    some (portInner p₁ tag, portInner p₂ tag)
  else some (portOuter H p₁ s₁ tag, portOuter H p₂ s₂ tag)

/-- Equal commitments bind both the payload and the salt up to a discrepancy
on a specific call in these two traces. -/
theorem blindedPort_binding (H : Compress) (p₁ s₁ p₂ s₂ : Hash256) (tag : UInt64)
    (hEq : (sealBlindedPort H p₁ s₁ tag).commitment =
           (sealBlindedPort H p₂ s₂ tag).commitment) :
    (p₁, s₁) = (p₂, s₂) ∨ ∃ x y,
      extractPortCollision H p₁ s₁ p₂ s₂ tag = some (x, y) ∧ PortCollisionAt H x y := by
  by_cases h : (p₁, s₁) = (p₂, s₂)
  · exact .inl h
  right
  unfold extractPortCollision
  simp only [hEq, ne_eq, h, not_true_eq_false, ↓reduceIte]
  split
  · next ho =>
      refine ⟨_, _, rfl, ?_, congrArg Prod.fst ho⟩
      intro same
      have hp := congrArg Prod.fst same
      have hs := congrArg Prod.snd ho
      exact h (Prod.ext hp hs)
  · next ho => exact ⟨_, _, rfl, ho, hEq⟩

theorem blindedPort_identical_inputs_no_collision (H : Compress) (p salt : Hash256) (tag : UInt64) :
    extractPortCollision H p salt p salt tag = none := by
  simp only [extractPortCollision, ne_eq, not_true_eq_false, ↓reduceIte]

theorem portCollisionAt_closed_witness :
    PortCollisionAt (fun _ _ => ⟨0,0,0,0⟩)
      (portInner ⟨1,0,0,0⟩ 7) (portInner ⟨2,0,0,0⟩ 7) :=
  by
    refine ⟨?_, rfl⟩
    intro h
    have he : (1 : UInt64) = 2 := congrArg (fun x : PortInputs => x.1.w0) h
    exact absurd he (by decide)

/-- Polarized `Soonvar` contract (`A⁺ \_α B⁻(α̂)`) pinning all seven constraint families before
the value exists:
1. `refineOk` (value refinement predicate),
2. `pinnedVk` (book / provenance VK pin),
3. `causalMinEra`, `openEra`, `expiryEra`, `skewDelta` (dual causal + Varghese mortal clocks),
4. `bounty`, `griefBond` (stapled linear bounty & solver griefing bond),
5. `blindedPort` (epistemic sealing commitment),
6. `coupledLockHash` (cross-`Soonvar` atomic conservation / PTLC lock),
7. `guardThreshold` (`@confluent` `LVar` lattice threshold). -/
structure SoonvarContract (L : Type) where
  refineOk        : L → Bool
  payloadDigest   : L → Hash256
  pinnedVk        : Hash256
  causalMinEra    : Nat
  openEra         : Nat
  expiryEra       : Nat
  skewDelta       : Nat
  bounty          : Nat
  griefBond       : Nat
  blindedPort     : BlindedPort
  coupledLockHash : Hash256
  guardThreshold  : L

@[expose] public section

/-- Lifecycle status of a generational `SoonSlot` holding a `Soonvar` half-cut. -/
inductive SoonvarStatus where
  | openPending
  | filled
  | slashedExpired
  deriving DecidableEq, Repr, Inhabited

end

/-- Live state of a `Soonvar` half-cut tracking its current `LVar` lower bound, host anchor
touch count, and linear escrow accounting. -/
structure SoonvarState (L : Type) where
  contract       : SoonvarContract L
  currentBound   : L
  frozen         : Bool
  status         : SoonvarStatus
  anchorTouches  : Nat
  escrowedBounty : Nat
  escrowedBond   : Nat
  solverPayout   : Nat
  ownerPayout    : Nat
  burnedStake    : Nat

/-- Total conserved linear value across escrow, payouts, and burned stake. -/
@[expose] def SoonvarState.totalValue {L : Type} (st : SoonvarState L) : Nat :=
  st.escrowedBounty + st.escrowedBond + st.solverPayout + st.ownerPayout + st.burnedStake

/-- Admission reserves a timed wake-up for the slot and escrows a positive bond. -/
@[expose] def initSoonvarState {L Token : Type} (lat : LVarLattice L) (clock : ClockWheel Token)
    (token : Token) (c : SoonvarContract L) : Option (ClockWheel Token × SoonvarState L) := do
  guard (0 < c.griefBond)
  let clock' ← clock.schedule (c.expiryEra + 2 * c.skewDelta) token
  return (clock', {
    contract       := c
    currentBound   := lat.bot
    frozen         := false
    status         := .openPending
    anchorTouches  := 0
    escrowedBounty := c.bounty
    escrowedBond   := c.griefBond
    solverPayout   := 0
    ownerPayout    := 0
    burnedStake    := 0 })

/-- Admission records exactly one wake-up and escrows both stakes in a fresh slot.
A missing bond, a past deadline or an out-of-range tick cannot produce a slot. -/
theorem initSoonvarState_spec {L Token : Type} (lat : LVarLattice L)
    (clock : ClockWheel Token) (token : Token) (c : SoonvarContract L)
    (next : ClockWheel Token) (st : SoonvarState L) :
    initSoonvarState lat clock token c = some (next, st) ↔
      0 < c.griefBond ∧
      clock.schedule (c.expiryEra + 2 * c.skewDelta) token = some next ∧
      st = ⟨c, lat.bot, false, .openPending, 0, c.bounty, c.griefBond, 0, 0, 0⟩ := by
  by_cases bond : 0 < c.griefBond
  · cases h : clock.schedule (c.expiryEra + 2 * c.skewDelta) token with
    | none => simp [initSoonvarState, guard, bond, h]
    | some w => simp [initSoonvarState, guard, bond, h, eq_comm]
  · simp [initSoonvarState, guard, bond]
    exact fun h => nomatch h

/-- Neither settlement nor slashing accepts a caller-supplied timestamp. -/
inductive PendingCutAction (L : Type) where
  | fill (val : L) (vk lockHash salt : Hash256)
  | expireSlash

instance {L : Type} [DecidableEq L] (lat : LVarLattice L) (a b : L) : Decidable (lat.le a b) :=
  inferInstanceAs (Decidable (lat.join a b = b))

/-- Explicit comparison on every digest limb, transparent across module boundaries. -/
@[expose] def equalDigest (a b : Hash256) : Bool :=
  decide (a.w0 = b.w0 ∧ a.w1 = b.w1 ∧ a.w2 = b.w2 ∧ a.w3 = b.w3)

theorem equalDigest_iff (a b : Hash256) : equalDigest a b = true ↔ a = b := by
  cases a; cases b
  simp only [equalDigest, decide_eq_true_eq, Aurora.Prelude.Hash256.mk.injEq]

/-- Check a private opening of the proposed value using the contract's pinned
encoding. The host supplies the clock, compression and lattice operations. -/
@[expose] def validFillAction {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token) (st : SoonvarState L)
    (val : L) (vk lockHash salt : Hash256) : Bool :=
  let c := st.contract
  !st.frozen && decide (lat.le st.currentBound val) && !lat.isTop val &&
  decide (0 < c.griefBond ∧ st.escrowedBond = c.griefBond) &&
  c.refineOk val &&
  equalDigest vk c.pinnedVk &&
  equalDigest lockHash c.coupledLockHash &&
  causalEpochMono c.causalMinEra clock.nowTick &&
  decide (c.openEra ≤ clock.nowTick) &&
  !(clockWheelExpired clock.nowTick c.expiryEra c.skewDelta) &&
  equalDigest (sealBlindedPort H (c.payloadDigest val) salt c.blindedPort.domainTag).commitment
    c.blindedPort.commitment

/-- Settle a `PendingCut` (`fill` releases `griefBond` + pays `bounty` to solver) or slash its
`SolverGriefBond` upon $2\delta$-skew-safe clock-wheel expiry (refunding `bounty` to owner and
burning `griefBond`). -/
@[expose] def settleOrSlashPendingCut {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token) (st : SoonvarState L)
    (act : PendingCutAction L) : SoonvarState L :=
  match st.status with
  | .filled | .slashedExpired => st
  | .openPending =>
    match act with
    | .fill val vk lockHash salt =>
      if validFillAction H lat clock st val vk lockHash salt then
        { st with
          currentBound   := lat.join st.currentBound val
          frozen         := true
          status         := .filled
          escrowedBounty := 0
          escrowedBond   := 0
          solverPayout   := st.solverPayout + st.escrowedBounty + st.escrowedBond }
      else
        st
    | .expireSlash =>
      if clockWheelExpired clock.nowTick st.contract.expiryEra st.contract.skewDelta then
        { st with
          status         := .slashedExpired
          frozen         := true
          escrowedBounty := 0
          escrowedBond   := 0
          ownerPayout    := st.ownerPayout + st.escrowedBounty
          burnedStake    := st.burnedStake + st.escrowedBond }
      else
        st

/-- **Exact Linear Value Conservation (`settleOrSlashPendingCut_conserves_value`):**
Every fill, expiry slash, or rejected action preserves `SoonvarState.totalValue` identically. -/
theorem settleOrSlashPendingCut_conserves_value {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token)
    (st : SoonvarState L) (act : PendingCutAction L) :
    (settleOrSlashPendingCut H lat clock st act).totalValue = st.totalValue := by
  unfold settleOrSlashPendingCut
  cases hSt : st.status with
  | filled => rfl
  | slashedExpired => rfl
  | openPending =>
    cases act with
    | fill val vk lockHash salt =>
      cases hOk : validFillAction H lat clock st val vk lockHash salt with
      | false => simp only [hOk, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [hOk, ↓reduceIte, SoonvarState.totalValue]
        omega
    | expireSlash =>
      cases hExp : clockWheelExpired clock.nowTick st.contract.expiryEra st.contract.skewDelta with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte, SoonvarState.totalValue]
        omega

/-- Every sequence of fills, rejections and expiries accounts for the original
contract funding, even if different actions observe different clock ticks. -/
theorem initSoonvarState_settlement_conserves {L Token : Type} [DecidableEq L]
    (H : Compress) (lat : LVarLattice L) (clock next : ClockWheel Token)
    (token : Token) (c : SoonvarContract L) (st : SoonvarState L)
    (ok : initSoonvarState lat clock token c = some (next, st))
    (events : List (ClockWheel Token × PendingCutAction L)) :
    (events.foldl (fun s e => settleOrSlashPendingCut H lat e.1 s e.2) st).totalValue =
      c.bounty + c.griefBond := by
  have conserved (s : SoonvarState L) :
      (events.foldl (fun u e => settleOrSlashPendingCut H lat e.1 u e.2) s).totalValue =
        s.totalValue := by
    induction events generalizing s with
    | nil => rfl
    | cons event events ih =>
      rw [List.foldl_cons, ih, settleOrSlashPendingCut_conserves_value]
  rw [conserved, ((initSoonvarState_spec lat clock token c next st).mp ok).2.2]
  rfl

/-- **No Free Offline Option (`pendingCut_bonded_no_free_option`):**
When an open `PendingCut` carries a positive `SolverGriefBond` (`st.escrowedBond > 0`), letting
it expire past `expiryEra + 2 * skewDelta` strictly slashes the bond (`burnedStake` increases by
`st.escrowedBond > 0`) while refunding `100%` of `escrowedBounty` to `ownerPayout`. -/
theorem pendingCut_bonded_no_free_option {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token) (st : SoonvarState L)
    (hOpen : st.status = .openPending)
    (hBonded : 0 < st.escrowedBond)
    (hPast : st.contract.expiryEra + 2 * st.contract.skewDelta ≤ clock.nowTick) :
    let st' := settleOrSlashPendingCut H lat clock st .expireSlash
    st'.status = .slashedExpired ∧
    st'.ownerPayout = st.ownerPayout + st.escrowedBounty ∧
    st'.burnedStake = st.burnedStake + st.escrowedBond ∧
    st.burnedStake < st'.burnedStake := by
  have hExp : clockWheelExpired clock.nowTick st.contract.expiryEra st.contract.skewDelta = true := by
    simp only [clockWheelExpired, decide_eq_true_eq]
    exact hPast
  simp only [settleOrSlashPendingCut, hOpen, hExp, ↓reduceIte, true_and]
  omega

/-- The error configuration has no successor store. A frozen cell admits
only subsumed writes, and an open cell must not reach the base lattice's top. -/
inductive LVarFault where
  | postFreezeConflict
  | incompatibleJoin
  deriving Repr, DecidableEq

section
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

/-- Kuper et al. Fig. 3, E-PUT and E-PUT-ERR. The host is never involved. -/
@[expose] def putLVar (st : SoonvarState L) (delta : L) : Except LVarFault (SoonvarState L) :=
  if st.frozen then
    if lat.le delta st.currentBound then .ok st else .error .postFreezeConflict
  else
    let newBound := lat.join st.currentBound delta
    if lat.isTop newBound then .error .incompatibleJoin
    else .ok { st with currentBound := newBound }

abbrev narrowLVar := putLVar lat

/-- The first error aborts the entire batch, without returning a partial result. -/
@[expose] def narrowLVarBatch (st : SoonvarState L) (deltas : List L) :
    Except LVarFault (SoonvarState L) :=
  deltas.foldlM (narrowLVar lat) st

theorem narrowLVar_frozen (st : SoonvarState L) (delta : L) (h : st.frozen = true) :
    narrowLVar lat st delta =
      if lat.le delta st.currentBound then .ok st else .error .postFreezeConflict := by
  simp only [narrowLVar, putLVar, h, ↓reduceIte]

theorem narrowLVar_success (st : SoonvarState L) (delta : L) (next : SoonvarState L)
    (ok : narrowLVar lat st delta = .ok next) :
    next = { st with currentBound := lat.join st.currentBound delta } ∧
    (st.frozen = true → next = st) := by
  cases hf : st.frozen with
  | true =>
    rw [narrowLVar_frozen lat st delta hf] at ok
    split at ok
    · next h =>
      cases ok
      rw [lat.join_comm, show lat.join delta st.currentBound = st.currentBound from h]
      exact ⟨by rw [← hf], fun _ => rfl⟩
    · contradiction
  | false =>
    simp only [narrowLVar, putLVar, hf, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · contradiction
    · cases ok; exact ⟨rfl, fun h => nomatch h⟩

theorem narrowLVar_zero_anchor (st : SoonvarState L) (d : L) (next : SoonvarState L)
    (h : narrowLVar lat st d = .ok next) : next.anchorTouches = st.anchorTouches := by
  rw [(narrowLVar_success lat st d next h).1]

/-- Reassociation of successful puts also accounts for intermediate failures.
Once a prefix joins to top, every larger join is top. -/
private theorem putLVar_pair_open (st : SoonvarState L) (a b : L) (hf : st.frozen = false) :
    ((narrowLVar lat st a).bind fun s => narrowLVar lat s b) =
      narrowLVar lat st (lat.join a b) := by
  cases h : lat.isTop (lat.join st.currentBound a) with
  | true =>
    have ht := lat.top_closed _ b h
    rw [lat.join_assoc] at ht
    simp only [narrowLVar, putLVar, hf, Bool.false_eq_true, ↓reduceIte, h, ht, Except.bind]
  | false =>
    simp only [narrowLVar, putLVar, hf, Bool.false_eq_true, ↓reduceIte, h, Except.bind, lat.join_assoc]

/-- Concurrent puts commute, including on frozen states and when both orders fail. -/
theorem narrowLVar_comm (st : SoonvarState L) (a b : L) :
    ((narrowLVar lat st a).bind fun s => narrowLVar lat s b) =
    ((narrowLVar lat st b).bind fun s => narrowLVar lat s a) := by
  cases hf : st.frozen with
  | false =>
    rw [putLVar_pair_open lat st a b hf, putLVar_pair_open lat st b a hf, lat.join_comm a b]
  | true =>
    by_cases ha : lat.le a st.currentBound <;> by_cases hb : lat.le b st.currentBound <;>
      simp only [narrowLVar, putLVar, hf, ha, hb, ↓reduceIte, Except.bind]

/-- An arbitrary successful batch advances information, preserving the
contract and the exact number of host touches. -/
theorem narrowLVarBatch_mono_and_zero_anchor (st : SoonvarState L) (ds : List L)
    (next : SoonvarState L) (ok : narrowLVarBatch lat st ds = .ok next) :
    lat.le st.currentBound next.currentBound ∧ next.anchorTouches = st.anchorTouches ∧
      next.contract = st.contract := by
  unfold narrowLVarBatch at ok
  induction ds generalizing st with
  | nil =>
    change Except.ok (ε := LVarFault) st = Except.ok next at ok
    cases ok; exact ⟨lat.le_refl _, rfl, rfl⟩
  | cons d ds ih =>
    rw [List.foldlM_cons] at ok
    cases hs : narrowLVar lat st d with
    | error e => rw [hs] at ok; contradiction
    | ok s =>
      rw [hs] at ok
      have rest := ih s ok
      rw [(narrowLVar_success lat st d s hs).1] at rest
      exact ⟨lat.le_trans (lat.le_join_left _ _) rest.1, rest.2⟩

end

/-- Decidable `ReactiveTrigger` guard testing whether `currentBound` has cleared `guardThreshold`. -/
@[expose] def reactiveTriggerFired {L : Type} (leDec : L → L → Bool) (st : SoonvarState L) : Bool :=
  leDec st.contract.guardThreshold st.currentBound

/-- A subscription reads the bound at one key, independently of all other slots. -/
@[expose] def RecordedProjection.readKey {Key L : Type} (k : Key) : RecordedProjection Key L L where
  tree := .read k .ret

/-- Index the trigger by its contract and record the exact dependency for invalidation. -/
@[expose] def recordedThreshold {Key L : Type} [DecidableEq L]
    (lat : LVarLattice L) (c : SoonvarContract L) (k : Key) :
    MonotoneRecordedProjection Key L L where
  lat := lat
  proj := .readKey k
  trigger v := decide (lat.le c.guardThreshold v)
  trigger_mono _ _ grows fired :=
    decide_eq_true (lat.le_trans (of_decide_eq_true fired) (grows k))

/-- A cache entry survives an unrelated write. A fired subscription stays fired
when new bounds for the entire directory arrive in a single batch. -/
theorem recordedThreshold_stable {Key L : Type} [DecidableEq Key] [DecidableEq L]
    (lat : LVarLattice L) (slots : Key → SoonvarState L) (k j : Key)
    (other : L) (delta : Key → L) (different : k ≠ j) :
    let M := recordedThreshold lat (slots k).contract k
    let bounds := fun i => (slots i).currentBound
    (M.proj.eval (updateKey bounds j other)).1 = (slots k).currentBound ∧
    (reactiveTriggerFired (fun x y => decide (lat.le x y)) (slots k) = true →
      M.trigger (M.proj.eval (fun i => lat.join (bounds i) (delta i))).1 = true) := by
  intro M bounds
  obtain ⟨frame, firing⟩ := monotoneRecordedProjection_frame_and_threshold M bounds
  exact ⟨(frame j other (fun h => different (List.mem_singleton.mp h).symm)).1, firing delta⟩

/-- An open put that crosses the contract threshold either faults at base
top or fires the trigger. Every subsequent successful batch preserves the
fired trigger and leaves the host untouched. -/
theorem lvar_narrow_fires_threshold_zero_anchor_touches {L : Type} [DecidableEq L]
    (lat : LVarLattice L) (leDec : L → L → Bool)
    (hDec : ∀ a b : L, leDec a b = true ↔ lat.le a b)
    (st : SoonvarState L) (delta : L) (futureDeltas : List L)
    (hOpen : st.frozen = false)
    (hReach : lat.le st.contract.guardThreshold (lat.join st.currentBound delta)) :
    narrowLVar lat st delta = .error .incompatibleJoin ∨
    ∃ first, narrowLVar lat st delta = .ok first ∧
      reactiveTriggerFired leDec first = true ∧ first.anchorTouches = st.anchorTouches ∧
      ∀ next, narrowLVarBatch lat first futureDeltas = .ok next →
        reactiveTriggerFired leDec next = true ∧ next.anchorTouches = st.anchorTouches := by
  cases h : lat.isTop (lat.join st.currentBound delta) with
  | true =>
    left
    simp only [narrowLVar, putLVar, hOpen, Bool.false_eq_true, ↓reduceIte, h]
  | false =>
    right
    let first := { st with currentBound := lat.join st.currentBound delta }
    refine ⟨first, ?_, (hDec _ _).mpr hReach, rfl, ?_⟩
    · simp only [narrowLVar, putLVar, hOpen, Bool.false_eq_true, ↓reduceIte, h, first]
    · intro next ok
      obtain ⟨mono, touches, same⟩ := narrowLVarBatch_mono_and_zero_anchor lat first futureDeltas next ok
      unfold reactiveTriggerFired
      rw [same]
      exact ⟨(hDec _ _).mpr (lat.le_trans hReach mono), touches⟩

/-- Every action, including a rejected fill and a timeout, preserves prior thresholds. -/
theorem settleOrSlashPendingCut_mono {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token) (st : SoonvarState L) (act : PendingCutAction L) :
    lat.le st.currentBound (settleOrSlashPendingCut H lat clock st act).currentBound := by
  unfold settleOrSlashPendingCut
  cases st.status <;> cases act <;> dsimp only
  all_goals first | exact lat.le_refl _ | split <;> first | exact lat.le_refl _ | exact lat.le_join_left _ _

/-- Any proposed final value below or incomparable with the current bound is rejected. -/
theorem soonvar_incompatible_fill_rejected {L Token : Type} [DecidableEq L] (H : Compress)
    (lat : LVarLattice L) (clock : ClockWheel Token) (st : SoonvarState L)
    (val : L) (vk lockHash salt : Hash256) (h : ¬lat.le st.currentBound val) :
    settleOrSlashPendingCut H lat clock st (.fill val vk lockHash salt) = st := by
  unfold settleOrSlashPendingCut
  cases st.status <;> simp only [validFillAction, h, decide_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- Frame arbitrary natural numbers as tagged 64-bit limbs and a distinct
terminator. No truncation of identifiers or collection lengths. -/
@[expose] def absorbNat (H : Compress) (root : Hash256) (tag : UInt64) (n : Nat) : Hash256 :=
  let body := (natToWords n).foldl (fun acc word => H acc ⟨tag, word, 1, 0⟩) root
  H body ⟨tag, 0, 0, 0⟩

/- These fixtures use a small transparent fold to evaluate both acceptance
and rejection in the kernel. The host supplies its own compression function. -/
namespace Regression
@[expose] def testWord (n : UInt64) : Hash256 := ⟨n, 0, 0, 0⟩

@[expose] def testCompress (x y : Hash256) : Hash256 :=
  testWord (x.w0 * 3 + y.w0 + y.w1 + y.w2 + y.w3 + 1)

@[expose] def testPayload (n : Nat) := absorbNat testCompress (testWord 0) 0x56414C n

@[expose] def testContract (v : Nat) (bond : Nat) : SoonvarContract Nat where
  refineOk := fun _ => true
  payloadDigest := testPayload
  pinnedVk := testWord 0
  causalMinEra := 1
  openEra := 1
  expiryEra := 8
  skewDelta := 1
  bounty := 4
  griefBond := bond
  blindedPort := sealBlindedPort testCompress (testPayload v) (testWord 9) 41
  coupledLockHash := testWord 2
  guardThreshold := 5

@[expose] def testPending (v : Nat) : SoonvarState Nat :=
  ⟨testContract v 2, 10, false, .openPending, 0, 4, 2, 0, 0, 0⟩

@[expose] def testFill (clock : ClockWheel Nat) (st : SoonvarState Nat) (v : Nat) (salt : UInt64) :=
  settleOrSlashPendingCut testCompress natMaxLattice clock st
    (.fill v (testWord 0) (testWord 2) (testWord salt))

end Regression

open Regression

/-- The commitment opens to 3, but the stored bound of 10 has already fired threshold 5. -/
theorem soonvar_downward_fill_rejected :
    let after := testFill (.empty 1) (testPending 3) 3 9
    after.status = .openPending ∧ after.currentBound = 10 ∧
      reactiveTriggerFired (fun a b => decide (a ≤ b)) after = true := by decide

theorem soonvar_zero_bond_rejected :
    (initSoonvarState natMaxLattice (.empty 1) 7 (testContract 12 0)).isNone = true ∧
    (initSoonvarState natMaxLattice (.empty 1) 7 (testContract 12 2)).isSome = true := by decide

theorem soonvar_wrong_opening_rejected :
    (testFill (.empty 1) (testPending 12) 12 8).status = .openPending ∧
    (testFill (.empty 1) (testPending 12) 11 9).status = .openPending := by decide

theorem soonvar_frozen_fill_rejected :
    (testFill (.empty 1) { testPending 12 with frozen := true } 12 9).status = .openPending := by
  decide

theorem soonvar_host_clock_enforced :
    (testFill (.empty 0) (testPending 12) 12 9).status = .openPending ∧
    (testFill (.empty 10) (testPending 12) 12 9).status = .openPending ∧
    (settleOrSlashPendingCut testCompress natMaxLattice (ClockWheel.empty (Token := Nat) 10)
      (testPending 12) .expireSlash).burnedStake = 2 := by decide

theorem soonvar_upward_fill_freezes :
    let after := testFill (.empty 1) (testPending 12) 12 9
    after.status = .filled ∧ after.currentBound = 12 ∧ after.frozen = true ∧
      after.solverPayout = 6 ∧
      narrowLVar natMaxLattice after 15 = .error .postFreezeConflict ∧
      narrowLVar natMaxLattice after 12 = .ok after ∧
      narrowLVar natMaxLattice after 5 = .ok after := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.OS.Soonvar

end
