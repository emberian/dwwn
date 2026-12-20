module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Proof.PresSquares

/-!
# `Aurora.OS.SoonvarAndMembrane` — Polarized `Soonvar` Half-Cuts, Monotone Projections, & Host Membrane

Mechanizes the open-world distributed dataflow layer and host-chain microkernel boundary:

1. **Unifying Kernel Abstraction (`MonotoneRecordedProjection`)**:
   Recorded-read projections `eval : (Key → Val) → α × List Key` with frame invariance
   (`agreesOnKeys`), bounded join-semilattices (`LVarLattice`), and monotone semilattice
   threshold triggers shared across `Soonvar` `LVar`s and `BlenderGrove` `SupportSheaf` caching.

2. **Dual Clocks & 4-Level × 64-Slot Varghese `HierarchicalClockWheel` (`24`-bit ticks)**:
   $O(1)$ bucket routing (`clockWheelBucket`) across `64^4 = 16,777,216` ticks and $2\delta$-skew
   expiry safety (`clockWheel_expiry_after_deadline`, `clockWheel_no_premature_expiry`).

3. **`Soonvar` Polarized Half-Cut (`A⁺ \_α B⁻(α̂)`) With All 7 Constraint Families**:
   Value refinement (`refineOk`), VK provenance pin (`pinnedVk`), dual causal/mortal clocks,
   stapled linear bounty + `SolverGriefBond` (`settleOrSlashPendingCut_conserves_value`,
   `pendingCut_bonded_no_free_option`), `BlindedPort` epistemic commitment (`blindedPort_binding`),
   cross-`Soonvar` PTLC lock coupling (`coupledLockHash`), and `@confluent` `LVar` monotonic
   narrowing (`lvar_narrow_fires_threshold_zero_anchor_touches`, `narrowLVar_comm`).

4. **4 Policy-Free `Anchorcall`s + 2 Zoe Offer-Safe `Powercall`s (`Mode A` vs `Mode B`)**:
   - `SYS_READ_ROOTS` with 4,096-delta `StatelessGapAccumulator` fast-forwarding
     (`statelessGap_fastForward_preserves_nonMembership`),
   - `SYS_BURN_NULLIFIERS` with strict eternal/mortal domain separation
     (`eternal_mortal_nullifiers_disjoint`),
   - `SYS_EMIT_COMMITS` and `SYS_HOST_IO` with atomic Flash-Sandwich net-solvency
     (`flashSandwich_net_solvent`),
   - `IDreggPortal` `consumePort` and Zoe offer-safe `sendAsync` (`sendAsync_offer_safe_refund`),
   - `Mode A` (`VK_LAIR_TURN`) vs `Mode B` (`VK_SPINE_ROTATE` 4-slot `SpineRoots4`), strictly-sorted
     public-nullifier batch merge (`mergeSortedNullifiers_rejects_duplicate`), chained root
     telescoping (`chained_modeB_rotations_telescope_roots`), and VK domain separation
     (`modeA_modeB_vk_domain_separated`).
-/

public section

namespace Aurora.OS.Soonvar

open Aurora.Core
open Aurora.Core.Syntax

/-! ## 0. Full-Width 256-Bit Cryptographic Carrier (Re-Exported from `Aurora.Core.Syntax`) -/

export Aurora.Prelude
  (Hash256 Hash256.mk Hash256.w0 Hash256.w1 Hash256.w2 Hash256.w3
   MerkleStep256 MerkleStep256.mk MerkleStep256.sibling MerkleStep256.isRight
   computeMerkleRoot256 verifyMerklePath256 Hash256Collision)

/-! ## 1. Unifying Kernel Theorem: `MonotoneRecordedProjection` & `LVarLattice` -/

/-- Two keyed state maps agree on every key recorded in `keys`. -/
@[expose] def agreesOnKeys {Key Val : Type} (s₁ s₂ : Key → Val) (keys : List Key) : Prop :=
  ∀ k : Key, k ∈ keys → s₁ k = s₂ k

/-- Closed non-vacuous witness establishing `agreesOnKeys`. -/
theorem agreesOnKeys_witness :
    agreesOnKeys (fun _ : Nat => (7 : Nat)) (fun _ : Nat => (7 : Nat)) [0, 1] := by
  intro _ _
  rfl

theorem agreesOnKeys_refl {Key Val : Type} (s : Key → Val) (keys : List Key) :
    agreesOnKeys s s keys :=
  fun _ _ => rfl

theorem agreesOnKeys_symm {Key Val : Type} {s₁ s₂ : Key → Val} {keys : List Key}
    (h : agreesOnKeys s₁ s₂ keys) : agreesOnKeys s₂ s₁ keys :=
  fun k hk => (h k hk).symm

/-- Functional point update at key `k` with value `v`. -/
@[expose] def updateKey {Key Val : Type} [DecidableEq Key]
    (s : Key → Val) (k : Key) (v : Val) : Key → Val :=
  fun x => if x = k then v else s x

theorem agreesOnKeys_update_disjoint {Key Val : Type} [DecidableEq Key]
    (s : Key → Val) (keys : List Key) (k : Key) (v : Val) (hNotMem : k ∉ keys) :
    agreesOnKeys s (updateKey s k v) keys := by
  intro x hx
  have hne : x ≠ k := fun h => hNotMem (h ▸ hx)
  simp only [updateKey, hne, ↓reduceIte]

/-- Recorded-read state projection returning both its projected result and the exact list of
keys read during evaluation, accompanied by frame-invariance soundness. -/
structure RecordedProjection (Key Val α : Type) where
  eval  : (Key → Val) → α × List Key
  sound : ∀ s₁ s₂ : Key → Val, agreesOnKeys s₁ s₂ (eval s₁).2 → (eval s₁).1 = (eval s₂).1

/-- Updating any key outside `(P.eval s).2` leaves the projected result strictly unchanged. -/
theorem recordedProjection_frame_invariant {Key Val α : Type} [DecidableEq Key]
    (P : RecordedProjection Key Val α) (s : Key → Val) (k : Key) (v : Val)
    (hNotMem : k ∉ (P.eval s).2) :
    (P.eval (updateKey s k v)).1 = (P.eval s).1 :=
  (P.sound s (updateKey s k v) (agreesOnKeys_update_disjoint s (P.eval s).2 k v hNotMem)).symm

/-- Bounded join-semilattice `(L, ⊥, ⊔)` backing `@confluent` `LVar` monotonic narrowing. -/
structure LVarLattice (L : Type) where
  bot        : L
  join       : L → L → L
  join_comm  : ∀ a b : L, join a b = join b a
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)
  join_idem  : ∀ a : L, join a a = a
  bot_join   : ∀ a : L, join bot a = a

namespace LVarLattice

/-- Semilattice information order `a ⊑ b` defined as `a ⊔ b = b`. -/
@[expose] def le {L : Type} (lat : LVarLattice L) (a b : L) : Prop :=
  lat.join a b = b

theorem le_refl {L : Type} (lat : LVarLattice L) (a : L) : lat.le a a :=
  lat.join_idem a

theorem le_trans {L : Type} (lat : LVarLattice L) {a b c : L}
    (hab : lat.le a b) (hbc : lat.le b c) : lat.le a c := by
  unfold le at hab hbc ⊢
  calc
    lat.join a c = lat.join a (lat.join b c) := by rw [hbc]
    _ = lat.join (lat.join a b) c := (lat.join_assoc a b c).symm
    _ = lat.join b c := by rw [hab]
    _ = c := hbc

theorem le_antisymm {L : Type} (lat : LVarLattice L) {a b : L}
    (hab : lat.le a b) (hba : lat.le b a) : a = b := by
  unfold le at hab hba
  calc
    a = lat.join b a := hba.symm
    _ = lat.join a b := lat.join_comm b a
    _ = b := hab

theorem bot_le {L : Type} (lat : LVarLattice L) (a : L) : lat.le lat.bot a :=
  lat.bot_join a

theorem le_join_left {L : Type} (lat : LVarLattice L) (a b : L) :
    lat.le a (lat.join a b) := by
  unfold le
  rw [← lat.join_assoc, lat.join_idem]

theorem le_join_right {L : Type} (lat : LVarLattice L) (a b : L) :
    lat.le b (lat.join a b) := by
  rw [lat.join_comm]
  exact lat.le_join_left b a

theorem join_le_of_le {L : Type} (lat : LVarLattice L) {a b c : L}
    (hac : lat.le a c) (hbc : lat.le b c) : lat.le (lat.join a b) c := by
  unfold le at hac hbc ⊢
  rw [lat.join_assoc, hbc, hac]

end LVarLattice

/-- Concrete `Nat` max-semilattice (`⊥ = 0`, `a ⊔ b = Nat.max a b`) for monotone lower bounds. -/
@[expose] def natMaxLattice : LVarLattice Nat where
  bot        := 0
  join       := Nat.max
  join_comm  := Nat.max_comm
  join_assoc := Nat.max_assoc
  join_idem  := fun a => Nat.max_eq_left (Nat.le_refl a)
  bot_join   := fun a => Nat.max_eq_right (Nat.zero_le a)

/-- Closed non-vacuous witness establishing `LVarLattice.le`. -/
theorem lvarLattice_le_witness : natMaxLattice.le 3 7 :=
  rfl

/-- Unified monotone recorded-read projection with a semilattice-monotone threshold trigger:
supports both zero-recomputation frame caching on unrelated keys and irreversible trigger firing
under monotone `LVar` updates. -/
structure MonotoneRecordedProjection (Key L α : Type) where
  lat          : LVarLattice L
  proj         : RecordedProjection Key L α
  trigger      : α → Bool
  trigger_mono : ∀ s₁ s₂ : Key → L,
                   (∀ k : Key, lat.le (s₁ k) (s₂ k)) →
                   trigger (proj.eval s₁).1 = true →
                   trigger (proj.eval s₂).1 = true

/-- **Unifying Kernel Theorem (`monotoneRecordedProjection_frame_and_threshold`):**
For any `MonotoneRecordedProjection`:
1. Mutating a key outside the recorded read set preserves both the projected value and trigger.
2. Any pointwise monotone `LVar` update `s' k = s k ⊔ δ k` preserves an already-fired trigger. -/
theorem monotoneRecordedProjection_frame_and_threshold {Key L α : Type} [DecidableEq Key]
    (M : MonotoneRecordedProjection Key L α) (s : Key → L) :
    (∀ (k : Key) (v : L), k ∉ (M.proj.eval s).2 →
      (M.proj.eval (updateKey s k v)).1 = (M.proj.eval s).1 ∧
      M.trigger (M.proj.eval (updateKey s k v)).1 = M.trigger (M.proj.eval s).1) ∧
    (∀ (δ : Key → L),
      M.trigger (M.proj.eval s).1 = true →
      M.trigger (M.proj.eval (fun k => M.lat.join (s k) (δ k))).1 = true) := by
  constructor
  · intro k v hNotMem
    have hEq := recordedProjection_frame_invariant M.proj s k v hNotMem
    exact ⟨hEq, congrArg M.trigger hEq⟩
  · intro δ hFired
    exact M.trigger_mono s (fun k => M.lat.join (s k) (δ k))
      (fun k => M.lat.le_join_left (s k) (δ k)) hFired

/-! ## 2. Dual Clocks & 4-Level × 64-Slot Varghese `HierarchicalClockWheel` (`24`-bit ticks) -/

/-- Number of levels in the Varghese hierarchical timing wheel (`4`). -/
@[expose] def wheelLevels : Nat := 4

/-- Number of slots per wheel level (`64 = 2^6`). -/
@[expose] def wheelSlotsPerLevel : Nat := 64

/-- Total 24-bit tick span covered by the 4-level × 64-slot wheel (`64^4 = 16,777,216`). -/
@[expose] def wheelMaxTicks : Nat := 16777216

theorem wheel_span_24bit : wheelSlotsPerLevel ^ wheelLevels = wheelMaxTicks := by
  decide

/-- Address of a slot in the 4-level × 64-slot Varghese `HierarchicalClockWheel`. -/
structure WheelBucket where
  level : Fin 4
  slot  : Fin 64
  deriving DecidableEq, Repr, Inhabited

/-- $O(1)$ hierarchical bucket placement for `deadlineTick` relative to `nowTick`:
- Level `0`: horizon `< 64` (1-tick granularity),
- Level `1`: horizon `< 4,096` (64-tick granularity),
- Level `2`: horizon `< 262,144` (4,096-tick granularity),
- Level `3`: horizon `≥ 262,144` (262,144-tick granularity). -/
@[expose] def clockWheelBucket (nowTick deadlineTick : Nat) : WheelBucket :=
  let delta := deadlineTick - nowTick
  if delta < 64 then
    { level := ⟨0, by decide⟩, slot := ⟨deadlineTick % 64, Nat.mod_lt _ (by decide)⟩ }
  else if delta < 4096 then
    { level := ⟨1, by decide⟩, slot := ⟨(deadlineTick / 64) % 64, Nat.mod_lt _ (by decide)⟩ }
  else if delta < 262144 then
    { level := ⟨2, by decide⟩, slot := ⟨(deadlineTick / 4096) % 64, Nat.mod_lt _ (by decide)⟩ }
  else
    { level := ⟨3, by decide⟩, slot := ⟨(deadlineTick / 262144) % 64, Nat.mod_lt _ (by decide)⟩ }

/-- Tick stride per slot at each level of the 4-level wheel. -/
@[expose] def wheelLevelStride (lvl : Fin 4) : Nat :=
  match lvl.val with
  | 0 => 1
  | 1 => 64
  | 2 => 4096
  | _ => 262144

/-- $O(1)$ level-routing classification theorem across all four timing horizons. -/
theorem clockWheelBucket_level_exact (nowTick deadlineTick : Nat) :
    let delta := deadlineTick - nowTick
    (delta < 64 → (clockWheelBucket nowTick deadlineTick).level.val = 0) ∧
    (64 ≤ delta → delta < 4096 → (clockWheelBucket nowTick deadlineTick).level.val = 1) ∧
    (4096 ≤ delta → delta < 262144 → (clockWheelBucket nowTick deadlineTick).level.val = 2) ∧
    (262144 ≤ delta → (clockWheelBucket nowTick deadlineTick).level.val = 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    simp only [clockWheelBucket, h0, ↓reduceIte]
  · intro h0 h1
    have hn0 : ¬ (deadlineTick - nowTick < 64) := Nat.not_lt.mpr h0
    simp only [clockWheelBucket, hn0, h1, ↓reduceIte]
  · intro h1 h2
    have hn0 : ¬ (deadlineTick - nowTick < 64) := Nat.not_lt.mpr (Nat.le_trans (by decide) h1)
    have hn1 : ¬ (deadlineTick - nowTick < 4096) := Nat.not_lt.mpr h1
    simp only [clockWheelBucket, hn0, hn1, h2, ↓reduceIte]
  · intro h2
    have hn0 : ¬ (deadlineTick - nowTick < 64) := Nat.not_lt.mpr (Nat.le_trans (by decide) h2)
    have hn1 : ¬ (deadlineTick - nowTick < 4096) := Nat.not_lt.mpr (Nat.le_trans (by decide) h2)
    have hn2 : ¬ (deadlineTick - nowTick < 262144) := Nat.not_lt.mpr h2
    simp only [clockWheelBucket, hn0, hn1, hn2, ↓reduceIte]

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

/-- Epistemically sealed `BlindedPort` carrying a 256-bit salted domain-separated commitment. -/
structure BlindedPort where
  commitment : Hash256
  salt       : Hash256
  domainTag  : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Domain-separated blinded-port commitment `H(H(payload, tag), salt)`. -/
@[expose] def sealBlindedPort (H : Hash256 → Hash256 → Hash256)
    (payload salt : Hash256) (domainTag : UInt64) : BlindedPort :=
  let tagWord : Hash256 := { w0 := domainTag, w1 := 0, w2 := 0, w3 := 0 }
  { commitment := H (H payload tagWord) salt
    salt       := salt
    domainTag  := domainTag }

/-- **`BlindedPort` Binding (`blindedPort_binding`):**
Two payloads sealing to the same commitment under the same `(salt, domainTag)` either agree
identically or constructively witness a 256-bit collision in `H`. -/
theorem blindedPort_binding (H : Hash256 → Hash256 → Hash256)
    (p₁ p₂ salt : Hash256) (domainTag : UInt64)
    (hEq : (sealBlindedPort H p₁ salt domainTag).commitment =
           (sealBlindedPort H p₂ salt domainTag).commitment) :
    p₁ = p₂ ∨ Hash256Collision H := by
  unfold sealBlindedPort at hEq
  dsimp only at hEq
  let tagWord : Hash256 := { w0 := domainTag, w1 := 0, w2 := 0, w3 := 0 }
  if hInner : H p₁ tagWord = H p₂ tagWord then
    if hp : p₁ = p₂ then
      exact Or.inl hp
    else
      exact Or.inr ⟨p₁, tagWord, p₂, tagWord, Or.inl hp, hInner⟩
  else
    exact Or.inr ⟨H p₁ tagWord, salt, H p₂ tagWord, salt, Or.inl hInner, hEq⟩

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

/-- Lifecycle status of a generational `SoonSlot` holding a `Soonvar` half-cut. -/
inductive SoonvarStatus where
  | openPending
  | filled
  | slashedExpired
  deriving DecidableEq, Repr, Inhabited

/-- Live state of a `Soonvar` half-cut tracking its current `LVar` lower bound, host anchor
touch count, and linear escrow accounting. -/
structure SoonvarState (L : Type) where
  contract       : SoonvarContract L
  currentBound   : L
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

/-- Construct an initial bonded `SoonvarState` (forbidding unbonded free options when `griefBond > 0`). -/
@[expose] def initSoonvarState {L : Type} (lat : LVarLattice L) (c : SoonvarContract L) :
    SoonvarState L where
  contract       := c
  currentBound   := lat.bot
  status         := .openPending
  anchorTouches  := 0
  escrowedBounty := c.bounty
  escrowedBond   := c.griefBond
  solverPayout   := 0
  ownerPayout    := 0
  burnedStake    := 0

/-- Settlement or expiry-slash action on a `PendingCut` half-turn. -/
inductive PendingCutAction (L : Type) where
  | fill (val : L) (vk : Hash256) (lockHash : Hash256) (era : Nat)
  | expireSlash (era : Nat)

/-- Check that a `.fill` action satisfies all value, provenance, lock-coupling, and dual-clock guards. -/
@[expose] def validFillAction {L : Type} (c : SoonvarContract L)
    (val : L) (vk lockHash : Hash256) (era : Nat) : Bool :=
  c.refineOk val &&
  (vk == c.pinnedVk) &&
  (lockHash == c.coupledLockHash) &&
  causalEpochMono c.causalMinEra era &&
  decide (c.openEra ≤ era) &&
  !(clockWheelExpired era c.expiryEra c.skewDelta)

/-- Settle a `PendingCut` (`fill` releases `griefBond` + pays `bounty` to solver) or slash its
`SolverGriefBond` upon $2\delta$-skew-safe clock-wheel expiry (refunding `bounty` to owner and
burning `griefBond`). -/
@[expose] def settleOrSlashPendingCut {L : Type} (st : SoonvarState L)
    (act : PendingCutAction L) : SoonvarState L :=
  match st.status with
  | .filled | .slashedExpired => st
  | .openPending =>
    match act with
    | .fill val vk lockHash era =>
      if validFillAction st.contract val vk lockHash era then
        { st with
          currentBound   := val
          status         := .filled
          escrowedBounty := 0
          escrowedBond   := 0
          solverPayout   := st.solverPayout + st.escrowedBounty + st.escrowedBond }
      else
        st
    | .expireSlash era =>
      if clockWheelExpired era st.contract.expiryEra st.contract.skewDelta then
        { st with
          status         := .slashedExpired
          escrowedBounty := 0
          escrowedBond   := 0
          ownerPayout    := st.ownerPayout + st.escrowedBounty
          burnedStake    := st.burnedStake + st.escrowedBond }
      else
        st

/-- **Exact Linear Value Conservation (`settleOrSlashPendingCut_conserves_value`):**
Every fill, expiry slash, or rejected action preserves `SoonvarState.totalValue` identically. -/
theorem settleOrSlashPendingCut_conserves_value {L : Type}
    (st : SoonvarState L) (act : PendingCutAction L) :
    (settleOrSlashPendingCut st act).totalValue = st.totalValue := by
  unfold settleOrSlashPendingCut
  cases hSt : st.status with
  | filled => rfl
  | slashedExpired => rfl
  | openPending =>
    cases act with
    | fill val vk lockHash era =>
      cases hOk : validFillAction st.contract val vk lockHash era with
      | false => simp only [hOk, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [hOk, ↓reduceIte, SoonvarState.totalValue]
        omega
    | expireSlash era =>
      cases hExp : clockWheelExpired era st.contract.expiryEra st.contract.skewDelta with
      | false => simp only [hExp, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [hExp, ↓reduceIte, SoonvarState.totalValue]
        omega

/-- **No Free Offline Option (`pendingCut_bonded_no_free_option`):**
When an open `PendingCut` carries a positive `SolverGriefBond` (`st.escrowedBond > 0`), letting
it expire past `expiryEra + 2 * skewDelta` strictly slashes the bond (`burnedStake` increases by
`st.escrowedBond > 0`) while refunding `100%` of `escrowedBounty` to `ownerPayout`. -/
theorem pendingCut_bonded_no_free_option {L : Type}
    (st : SoonvarState L) (era : Nat)
    (hOpen : st.status = .openPending)
    (hBonded : 0 < st.escrowedBond)
    (hPast : st.contract.expiryEra + 2 * st.contract.skewDelta ≤ era) :
    let st' := settleOrSlashPendingCut st (.expireSlash era)
    st'.status = .slashedExpired ∧
    st'.ownerPayout = st.ownerPayout + st.escrowedBounty ∧
    st'.burnedStake = st.burnedStake + st.escrowedBond ∧
    st.burnedStake < st'.burnedStake := by
  have hExp : clockWheelExpired era st.contract.expiryEra st.contract.skewDelta = true := by
    simp only [clockWheelExpired, decide_eq_true_eq]
    exact hPast
  simp only [settleOrSlashPendingCut, hOpen, hExp, ↓reduceIte, true_and]
  omega

/-- `@confluent` `LVar` monotonic narrowing: joins a partial bound `delta` into `currentBound`
without touching any host-chain anchor (`anchorTouches` unchanged). -/
@[expose] def narrowLVar {L : Type} (lat : LVarLattice L)
    (st : SoonvarState L) (delta : L) : SoonvarState L :=
  { st with currentBound := lat.join st.currentBound delta }

/-- Apply a batch of concurrent `@confluent` `LVar` narrowings in order. -/
@[expose] def narrowLVarBatch {L : Type} (lat : LVarLattice L)
    (st : SoonvarState L) (deltas : List L) : SoonvarState L :=
  deltas.foldl (narrowLVar lat) st

/-- Confluence of `narrowLVar`: arrival order of concurrent partial bounds never changes state. -/
theorem narrowLVar_comm {L : Type} (lat : LVarLattice L)
    (st : SoonvarState L) (d₁ d₂ : L) :
    narrowLVar lat (narrowLVar lat st d₁) d₂ =
    narrowLVar lat (narrowLVar lat st d₂) d₁ := by
  unfold narrowLVar
  dsimp only
  congr 1
  calc
    lat.join (lat.join st.currentBound d₁) d₂
      = lat.join st.currentBound (lat.join d₁ d₂) := lat.join_assoc _ _ _
    _ = lat.join st.currentBound (lat.join d₂ d₁) := by rw [lat.join_comm d₁ d₂]
    _ = lat.join (lat.join st.currentBound d₂) d₁ := (lat.join_assoc _ _ _).symm

/-- Monotonicity and zero-anchor-touch invariant across any list of `LVar` narrowings. -/
theorem narrowLVarBatch_mono_and_zero_anchor {L : Type} (lat : LVarLattice L)
    (st : SoonvarState L) (deltas : List L) :
    lat.le st.currentBound (narrowLVarBatch lat st deltas).currentBound ∧
    (narrowLVarBatch lat st deltas).anchorTouches = st.anchorTouches := by
  induction deltas generalizing st with
  | nil => exact ⟨lat.le_refl st.currentBound, rfl⟩
  | cons d ds ih =>
    unfold narrowLVarBatch at ih ⊢
    dsimp only [List.foldl]
    obtain ⟨hLeRest, hTouchRest⟩ := ih (narrowLVar lat st d)
    have hStep : lat.le st.currentBound (narrowLVar lat st d).currentBound :=
      lat.le_join_left st.currentBound d
    exact ⟨lat.le_trans hStep hLeRest, hTouchRest⟩

/-- Decidable `ReactiveTrigger` guard testing whether `currentBound` has cleared `guardThreshold`. -/
@[expose] def reactiveTriggerFired {L : Type} (leDec : L → L → Bool) (st : SoonvarState L) : Bool :=
  leDec st.contract.guardThreshold st.currentBound

/-- **Zero-Anchor Monotone `LVar` Threshold Theorem (`lvar_narrow_fires_threshold_zero_anchor_touches`):**
Once `currentBound` reaches `guardThreshold` (via a narrowing `delta`), `reactiveTriggerFired` fires
deterministically, remains `true` across **all** subsequent narrowings `futureDeltas`, and executes
with **zero** host-chain anchor touches (`anchorTouches` unchanged). -/
theorem lvar_narrow_fires_threshold_zero_anchor_touches {L : Type}
    (lat : LVarLattice L) (leDec : L → L → Bool)
    (hDec : ∀ a b : L, leDec a b = true ↔ lat.le a b)
    (st : SoonvarState L) (delta : L) (futureDeltas : List L)
    (hReach : lat.le st.contract.guardThreshold (lat.join st.currentBound delta)) :
    let st₁ := narrowLVar lat st delta
    let st₂ := narrowLVarBatch lat st₁ futureDeltas
    reactiveTriggerFired leDec st₁ = true ∧
    reactiveTriggerFired leDec st₂ = true ∧
    st₁.anchorTouches = st.anchorTouches ∧
    st₂.anchorTouches = st.anchorTouches := by
  dsimp only
  have hF₁ : reactiveTriggerFired leDec (narrowLVar lat st delta) = true :=
    (hDec _ _).mpr hReach
  obtain ⟨hMono, hTouch⟩ := narrowLVarBatch_mono_and_zero_anchor lat (narrowLVar lat st delta) futureDeltas
  have hReach₂ :
      lat.le st.contract.guardThreshold (narrowLVarBatch lat (narrowLVar lat st delta) futureDeltas).currentBound :=
    lat.le_trans hReach hMono
  have hContractEq :
      (narrowLVarBatch lat (narrowLVar lat st delta) futureDeltas).contract = st.contract := by
    have aux : ∀ (s : SoonvarState L) (ds : List L), (narrowLVarBatch lat s ds).contract = s.contract := by
      intro s ds
      induction ds generalizing s with
      | nil => rfl
      | cons d rest ih => exact ih (narrowLVar lat s d)
    exact aux (narrowLVar lat st delta) futureDeltas
  have hF₂ : reactiveTriggerFired leDec (narrowLVarBatch lat (narrowLVar lat st delta) futureDeltas) = true := by
    unfold reactiveTriggerFired
    rw [hContractEq]
    exact (hDec _ _).mpr hReach₂
  exact ⟨hF₁, hF₂, rfl, hTouch⟩

/-! ## 4. Four Policy-Free `Anchorcall`s + Two Zoe Offer-Safe `Powercall`s (`Mode A` vs `Mode B`) -/

/-- Ring capacity of the `StatelessGapAccumulator` (`4,096` concurrent deltas). -/
@[expose] def gapRingCapacity : Nat := 4096

/-- Open sorted-gap non-membership interval `(lo, hi)`. -/
structure GapInterval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Key `x` lies strictly inside the open gap `(g.lo, g.hi)`. -/
@[expose] def GapInterval.covers (g : GapInterval) (x : Nat) : Bool :=
  decide (g.lo < x ∧ x < g.hi)

/-- An inserted key `k` is non-overlapping with open gap `(g.lo, g.hi)` iff `k ≤ lo ∨ hi ≤ k`. -/
@[expose] def gapNonOverlapping (g : GapInterval) (insertedKey : Nat) : Bool :=
  decide (insertedKey ≤ g.lo ∨ g.hi ≤ insertedKey)

/-- One recorded insertion delta in the 4,096-slot `StatelessGapAccumulator` ring. -/
structure GapDelta where
  insertedKey : Nat
  newRoot     : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Client non-membership witness anchored at an earlier `epochRoot`. -/
structure StatelessGapWitness where
  gap       : GapInterval
  queryKey  : Nat
  epochRoot : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Extract the latest root from a delta list (or keep `baseRoot` when empty). -/
@[expose] def lastDeltaRoot (baseRoot : Hash256) : List GapDelta → Hash256
  | [] => baseRoot
  | [d] => d.newRoot
  | _ :: rest => lastDeltaRoot baseRoot rest

/-- Fast-forward a stale `StatelessGapWitness` across up to `4,096` non-overlapping appends. -/
@[expose] def fastForwardGapWitness (w : StatelessGapWitness) (deltas : List GapDelta) :
    Option StatelessGapWitness :=
  if decide (deltas.length ≤ gapRingCapacity) &&
     w.gap.covers w.queryKey &&
     deltas.all (fun d => gapNonOverlapping w.gap d.insertedKey) then
    some { w with epochRoot := lastDeltaRoot w.epochRoot deltas }
  else
    none

/-- **`StatelessGapAccumulator` Fast-Forward Soundness (`statelessGap_fastForward_preserves_nonMembership`):**
Whenever `fastForwardGapWitness` succeeds across a delta ring batch (`≤ 4,096` appends), the
fast-forwarded witness still covers `w.queryKey` and **no** appended key in `deltas` equals `w.queryKey`. -/
theorem statelessGap_fastForward_preserves_nonMembership
    (w w' : StatelessGapWitness) (deltas : List GapDelta)
    (hOk : fastForwardGapWitness w deltas = some w') :
    deltas.length ≤ gapRingCapacity ∧
    w'.queryKey = w.queryKey ∧
    w'.gap.covers w'.queryKey = true ∧
    ∀ d : GapDelta, d ∈ deltas → d.insertedKey ≠ w'.queryKey := by
  unfold fastForwardGapWitness at hOk
  cases hCond :
      (decide (deltas.length ≤ gapRingCapacity) &&
       w.gap.covers w.queryKey &&
       deltas.all (fun d => gapNonOverlapping w.gap d.insertedKey)) with
  | false =>
    rw [hCond] at hOk
    cases hOk
  | true =>
    rw [hCond] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    subst hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCond
    obtain ⟨⟨hLen, hCov⟩, hAll⟩ := hCond
    refine ⟨hLen, rfl, hCov, ?_⟩
    intro d hd hEq
    have hNonOv := hAll d hd
    dsimp only at hEq
    simp only [gapNonOverlapping, decide_eq_true_eq] at hNonOv
    simp only [GapInterval.covers, decide_eq_true_eq] at hCov
    omega

/-- Strictly domain-separated nullifier classes for `SYS_BURN_NULLIFIERS`. -/
inductive NullifierDomain where
  | eternal
  | mortal (expiryEra : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain-tagged nullifier burned via `SYS_BURN_NULLIFIERS`. -/
structure ScopedNullifier where
  domain  : NullifierDomain
  payload : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Parity-separated 64-bit domain word: `.eternal` is always odd (`1`), whereas `.mortal era`
is always even (`2 * era mod 2^64`). -/
@[expose] def encodeNullifierDomainTag : NullifierDomain → UInt64
  | .eternal    => 1
  | .mortal era => UInt64.ofNat (2 * era)

/-- **Eternal / Mortal Nullifier Disjointness (`eternal_mortal_nullifiers_disjoint`):**
No eternal nullifier can ever collide with any mortal nullifier at any `expiryEra`, either
structurally or at its 64-bit domain-separator encoding. -/
theorem eternal_mortal_nullifiers_disjoint (era : Nat) (nf₁ nf₂ : Hash256) :
    ScopedNullifier.mk .eternal nf₁ ≠ ScopedNullifier.mk (.mortal era) nf₂ ∧
    encodeNullifierDomainTag .eternal ≠ encodeNullifierDomainTag (.mortal era) := by
  constructor
  · intro h
    cases h
  · intro hTag
    have hNat : (encodeNullifierDomainTag .eternal).toNat =
                (encodeNullifierDomainTag (.mortal era)).toNat :=
      congrArg UInt64.toNat hTag
    have hMod2 : (encodeNullifierDomainTag .eternal).toNat % 2 =
                 (encodeNullifierDomainTag (.mortal era)).toNat % 2 :=
      congrArg (· % 2) hNat
    simp only [encodeNullifierDomainTag] at hMod2
    have hL : (1 : UInt64).toNat % 2 = 1 := by decide
    have hR : (UInt64.ofNat (2 * era)).toNat % 2 = 0 := by
      rw [UInt64.toNat_ofNat']
      have hPow : (2 ^ 64 : Nat) = 2 * (2 ^ 63) := by decide
      rw [hPow]
      omega
    rw [hL, hR] at hMod2
    cases hMod2

/-- Output commitment batch anchored via `SYS_EMIT_COMMITS`. -/
structure CommitBatch where
  commits : List Hash256
  daRoot  : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Fold a commitment batch onto the current commitment root under `H`. -/
@[expose] def applyEmitCommits (H : Hash256 → Hash256 → Hash256)
    (curRoot : Hash256) (batch : CommitBatch) : Hash256 :=
  H (batch.commits.foldl H curRoot) batch.daRoot

/-- Pessimistic per-domain escrow + atomic Flash-Sandwich settlement record for `SYS_HOST_IO`. -/
structure HostIoEscrow where
  domainBalance  : Nat
  borrowed       : Nat
  returned       : Nat
  minReturnFloor : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Atomic Flash-Sandwich check: borrow stays within domain escrow, full borrow is repaid, and
`minReturnFloor` is satisfied. -/
@[expose] def checkFlashSandwich (io : HostIoEscrow) : Bool :=
  decide (io.borrowed ≤ io.domainBalance ∧ io.borrowed ≤ io.returned ∧ io.minReturnFloor ≤ io.returned)

/-- Execute atomic Flash-Sandwich settlement, returning post-settlement domain escrow balance. -/
@[expose] def applyFlashSandwich (io : HostIoEscrow) : Option Nat :=
  if checkFlashSandwich io then
    some (io.domainBalance - io.borrowed + io.returned)
  else
    none

/-- **Atomic Flash-Sandwich Net Solvency (`flashSandwich_net_solvent`):**
Any accepted Flash-Sandwich settlement leaves domain escrow at least as solvent as before
(`io.domainBalance ≤ postBal`) and enforces `io.minReturnFloor ≤ io.returned`. -/
theorem flashSandwich_net_solvent (io : HostIoEscrow) (postBal : Nat)
    (hOk : applyFlashSandwich io = some postBal) :
    io.domainBalance ≤ postBal ∧
    io.minReturnFloor ≤ io.returned ∧
    postBal = io.domainBalance + (io.returned - io.borrowed) := by
  unfold applyFlashSandwich at hOk
  cases hChk : checkFlashSandwich io with
  | false => rw [hChk] at hOk; cases hOk
  | true =>
    rw [hChk] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    simp only [checkFlashSandwich, decide_eq_true_eq] at hChk
    omega

/-- The four policy-free host-chain `Anchorcall` downcalls. -/
inductive Anchorcall where
  | sysReadRoots      (witness : StatelessGapWitness) (deltas : List GapDelta)
  | sysBurnNullifiers (nfs : List ScopedNullifier)
  | sysEmitCommits    (batch : CommitBatch)
  | sysHostIo         (io : HostIoEscrow)

/-- Synchronous `IDreggPortal.consumePort` capability verification gate. -/
@[expose] def portalConsumePort (expectedVk actualVk expectedCtx actualCtx : Hash256) : Bool :=
  (expectedVk == actualVk) && (expectedCtx == actualCtx)

/-- Zoe offer-safe asynchronous `IDreggPortal.sendAsync` offer specification. -/
structure PortalOffer where
  callerId      : Nat
  escrowedAsset : Nat
  wantPred      : Nat → Bool
  expiryEra     : Nat
  skewDelta     : Nat

/-- Live generational `SoonSlot` state created by `portalSendAsync`. -/
structure PortalSlotState where
  offer               : PortalOffer
  escrowedBalance     : Nat
  callerBalance       : Nat
  counterpartyBalance : Nat
  deliveredWant       : Option Nat
  settled             : Bool

/-- `IDreggPortal.sendAsync`: escrows `escrowAmt` into a fresh `SoonSlot` under Zoe offer safety. -/
@[expose] def portalSendAsync (callerId escrowAmt : Nat) (wantPred : Nat → Bool)
    (expiryEra skewDelta : Nat) : PortalSlotState where
  offer               := ⟨callerId, escrowAmt, wantPred, expiryEra, skewDelta⟩
  escrowedBalance     := escrowAmt
  callerBalance       := 0
  counterpartyBalance := 0
  deliveredWant       := none
  settled             := false

/-- Counterparty callback `resumeSlot` satisfying `offer.wantPred` prior to $2\delta$-safe expiry. -/
@[expose] def portalResumeAsync (st : PortalSlotState) (wantVal nowEra : Nat) : PortalSlotState :=
  if !st.settled &&
     st.offer.wantPred wantVal &&
     !(clockWheelExpired nowEra st.offer.expiryEra st.offer.skewDelta) then
    { st with
      escrowedBalance     := 0
      counterpartyBalance := st.counterpartyBalance + st.escrowedBalance
      deliveredWant       := some wantVal
      settled             := true }
  else
    st

/-- Clock-wheel expiry fallback `abortClockWheel`: unconditionally refunds `100%` of escrowed
assets back to the caller once `nowEra ≥ expiryEra + 2 * skewDelta`. -/
@[expose] def portalAbortClockWheel (st : PortalSlotState) (nowEra : Nat) : PortalSlotState :=
  if !st.settled && clockWheelExpired nowEra st.offer.expiryEra st.offer.skewDelta then
    { st with
      escrowedBalance := 0
      callerBalance   := st.callerBalance + st.escrowedBalance
      settled         := true }
  else
    st

/-- **Zoe Offer-Safe `sendAsync` Guarantee (`sendAsync_offer_safe_refund`):**
For any offer escrowed via `portalSendAsync`:
1. If `portalResumeAsync` settles, the delivered value strictly satisfies `wantPred` before expiry
   and conserves `escrowAmt`.
2. If unsettled upon reaching `expiryEra + 2 * skewDelta`, `portalAbortClockWheel` refunds `100%`
   of `escrowAmt` to `callerBalance` with `0` counterparty leakage. -/
theorem sendAsync_offer_safe_refund (callerId escrowAmt expiryEra skewDelta : Nat)
    (wantPred : Nat → Bool) :
    let st0 := portalSendAsync callerId escrowAmt wantPred expiryEra skewDelta
    (∀ wantVal nowEra : Nat,
      (portalResumeAsync st0 wantVal nowEra).settled = true →
      wantPred wantVal = true ∧
      nowEra < expiryEra + 2 * skewDelta ∧
      (portalResumeAsync st0 wantVal nowEra).deliveredWant = some wantVal ∧
      (portalResumeAsync st0 wantVal nowEra).counterpartyBalance = escrowAmt) ∧
    (∀ nowEra : Nat,
      expiryEra + 2 * skewDelta ≤ nowEra →
      let stRef := portalAbortClockWheel st0 nowEra
      stRef.settled = true ∧
      stRef.callerBalance = escrowAmt ∧
      stRef.escrowedBalance = 0 ∧
      stRef.counterpartyBalance = 0) := by
  dsimp only
  constructor
  · intro wantVal nowEra hSet
    unfold portalResumeAsync at hSet ⊢
    cases hW : wantPred wantVal with
    | false =>
      simp only [portalSendAsync, hW, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at hSet
    | true =>
      cases hExp : clockWheelExpired nowEra expiryEra skewDelta with
      | true =>
        simp only [portalSendAsync, hW, hExp, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hSet
      | false =>
        have hLt : nowEra < expiryEra + 2 * skewDelta := by
          simp only [clockWheelExpired, decide_eq_false_iff_not] at hExp
          omega
        simp only [portalSendAsync, hW, hExp, Bool.not_false, Bool.true_and, ↓reduceIte,
          Nat.zero_add, and_true, true_and]
        exact hLt
  · intro nowEra hPast
    have hExp : clockWheelExpired nowEra expiryEra skewDelta = true := by
      simp only [clockWheelExpired, decide_eq_true_eq]
      exact hPast
    simp only [portalAbortClockWheel, portalSendAsync, hExp, Bool.not_false, Bool.true_and,
      ↓reduceIte, Nat.zero_add, and_self]

/-! ## 5. `Mode A` (`VK_LAIR_TURN`) vs `Mode B` (`VK_SPINE_ROTATE`) & Sorted Nullifier Batch Merge -/

/-- Host-chain verification modes (never conflated). -/
inductive HostVerifyMode where
  | modeA_lairTurn
  | modeB_spineRotate
  deriving DecidableEq, Repr, Inhabited

/-- Distinct 256-bit VK domain tags separating `Mode A` (`VK_LAIR_TURN`) from `Mode B` (`VK_SPINE_ROTATE`). -/
@[expose] def verifyModeVkDomain : HostVerifyMode → Hash256
  | .modeA_lairTurn    => { w0 := 0x4D4F4445415F5455, w1 := 1, w2 := 0, w3 := 0 }
  | .modeB_spineRotate => { w0 := 0x4D4F4445425F524F, w1 := 2, w2 := 0, w3 := 0 }

/-- **`Mode A` / `Mode B` VK Domain Separation (`modeA_modeB_vk_domain_separated`).** -/
theorem modeA_modeB_vk_domain_separated :
    verifyModeVkDomain .modeA_lairTurn ≠ verifyModeVkDomain .modeB_spineRotate := by
  intro h
  have h0 : (0x4D4F4445415F5455 : UInt64) = 0x4D4F4445425F524F :=
    congrArg (fun x : Hash256 => x.w0) h
  exact absurd h0 (by decide)

/-- $O(1)$ 4-slot host spine state `(era, R_tct, R_gap, R_wheel)` for `Mode B` `SLOAD → SSTORE`. -/
structure SpineRoots4 where
  era    : Nat
  rTct   : Hash256
  rGap   : Hash256
  rWheel : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- `Mode A` (`VK_LAIR_TURN`) per-transaction statement updating host-owned trees directly. -/
structure ModeATurnStmt where
  vk          : Hash256
  preTctRoot  : Hash256
  postTctRoot : Hash256
  nullifiers  : List ScopedNullifier
  commits     : List Hash256
  deriving DecidableEq, Repr

/-- `Mode B` (`VK_SPINE_ROTATE`) batched rotation statement with EIP-4844 public nullifier blob. -/
structure ModeBRotateStmt where
  vk             : Hash256
  prev           : SpineRoots4
  post           : SpineRoots4
  blobNullifiers : List Nat
  deriving DecidableEq, Repr

/-- Decidable check that a `List Nat` is strictly ascending (`x₀ < x₁ < ...`). -/
@[expose] def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlySorted (y :: rest)

/-- Every element in the tail of a strictly sorted list `a :: as` is strictly greater than `a`. -/
theorem strictlySorted_head_lt_mem :
    (a : Nat) → (as : List Nat) →
    isStrictlySorted (a :: as) = true →
    ∀ x : Nat, x ∈ as → a < x
  | _, [], _, _, hMem => by cases hMem
  | a, b :: rest, hSort, x, hMem => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hSort
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      exact hSort.1
    | inr hTail =>
      exact Nat.lt_trans hSort.1 (strictlySorted_head_lt_mem b rest hSort.2 x hTail)

/-- Strictly-sorted public-nullifier batch merge (EIP-4844 `Mode B` blob check):
rejects any duplicate (`none`) across two strictly-sorted batches, returning the merged
strictly-sorted list otherwise. -/
@[expose] def mergeSortedNullifiers : List Nat → List Nat → Option (List Nat)
  | [], ys => some ys
  | xs, [] => some xs
  | x :: xs, y :: ys =>
    if x < y then
      (mergeSortedNullifiers xs (y :: ys)).map (x :: ·)
    else if y < x then
      (mergeSortedNullifiers (x :: xs) ys).map (y :: ·)
    else
      none

/-- **Batch Double-Spend Rejection (`mergeSortedNullifiers_rejects_duplicate`):**
If two strictly-sorted public-nullifier batches share ANY common nullifier `z`, `mergeSortedNullifiers`
unconditionally rejects the batch (`= none`). -/
theorem mergeSortedNullifiers_rejects_duplicate :
    (xs ys : List Nat) →
    isStrictlySorted xs = true →
    isStrictlySorted ys = true →
    (∃ z : Nat, z ∈ xs ∧ z ∈ ys) →
    mergeSortedNullifiers xs ys = none
  | [], _, _, _, ⟨_, hX, _⟩ => by cases hX
  | _ :: _, [], _, _, ⟨_, _, hY⟩ => by cases hY
  | x :: xs, y :: ys, hSx, hSy, ⟨z, hzX, hzY⟩ => by
    unfold mergeSortedNullifiers
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      have hyLeZ : y ≤ z := by
        cases List.mem_cons.mp hzY with
        | inl hEq => subst hEq; exact Nat.le_refl _
        | inr hTail => exact Nat.le_of_lt (strictlySorted_head_lt_mem y ys hSy z hTail)
      have hzXs : z ∈ xs := by
        cases List.mem_cons.mp hzX with
        | inl hEq => subst hEq; omega
        | inr hTail => exact hTail
      have hSxTail : isStrictlySorted xs = true := by
        cases xs with
        | nil => rfl
        | cons x' xs' =>
          simp only [isStrictlySorted, Bool.and_eq_true] at hSx
          exact hSx.2
      rw [mergeSortedNullifiers_rejects_duplicate xs (y :: ys) hSxTail hSy ⟨z, hzXs, hzY⟩]
      rfl
    · by_cases hyx : y < x
      · simp only [hxy, hyx, ↓reduceIte]
        have hxLeZ : x ≤ z := by
          cases List.mem_cons.mp hzX with
          | inl hEq => subst hEq; exact Nat.le_refl _
          | inr hTail => exact Nat.le_of_lt (strictlySorted_head_lt_mem x xs hSx z hTail)
        have hzYs : z ∈ ys := by
          cases List.mem_cons.mp hzY with
          | inl hEq => subst hEq; omega
          | inr hTail => exact hTail
        have hSyTail : isStrictlySorted ys = true := by
          cases ys with
          | nil => rfl
          | cons y' ys' =>
            simp only [isStrictlySorted, Bool.and_eq_true] at hSy
            exact hSy.2
        rw [mergeSortedNullifiers_rejects_duplicate (x :: xs) ys hSx hSyTail ⟨z, hzX, hzYs⟩]
        rfl
      · simp only [hxy, hyx, ↓reduceIte]

/-- Check whether a list of `ModeBRotateStmt`s forms a valid chained rotation sequence
(matching `Mode B` VK, strictly advancing `era`, and matching `prev → post` `SpineRoots4`). -/
@[expose] def validModeBRotationChain : List ModeBRotateStmt → Bool
  | [] => false
  | [s] =>
    (s.vk == verifyModeVkDomain .modeB_spineRotate) &&
    decide (s.prev.era < s.post.era) &&
    isStrictlySorted s.blobNullifiers
  | s₁ :: s₂ :: rest =>
    (s₁.vk == verifyModeVkDomain .modeB_spineRotate) &&
    decide (s₁.prev.era < s₁.post.era) &&
    isStrictlySorted s₁.blobNullifiers &&
    (s₁.post == s₂.prev) &&
    validModeBRotationChain (s₂ :: rest)

/-- Extract the final `SpineRoots4` of a non-empty rotation chain. -/
@[expose] def chainFinalRoots (first : ModeBRotateStmt) : List ModeBRotateStmt → SpineRoots4
  | [] => first.post
  | s :: rest => chainFinalRoots s rest

/-- **Chained `Mode B` Root Telescoping (`chained_modeB_rotations_telescope_roots`):**
Any valid chained `Mode B` rotation sequence starting at `first` telescopes cleanly from
`first.prev` to `chainFinalRoots first rest` with strictly increasing era
(`first.prev.era < (chainFinalRoots first rest).era`). -/
theorem chained_modeB_rotations_telescope_roots :
    (first : ModeBRotateStmt) → (rest : List ModeBRotateStmt) →
    validModeBRotationChain (first :: rest) = true →
    first.vk = verifyModeVkDomain .modeB_spineRotate ∧
    first.prev.era < (chainFinalRoots first rest).era
  | first, [], hValid => by
    simp only [validModeBRotationChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hValid
    exact ⟨hValid.1.1, hValid.1.2⟩
  | first, second :: rest, hValid => by
    simp only [validModeBRotationChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hValid
    obtain ⟨⟨⟨⟨hVk, hEra1⟩, _⟩, hLink⟩, hRest⟩ := hValid
    obtain ⟨_, hEraRest⟩ := chained_modeB_rotations_telescope_roots second rest hRest
    have hEraLink : first.post.era = second.prev.era := congrArg SpineRoots4.era hLink
    refine ⟨hVk, ?_⟩
    exact Nat.lt_trans hEra1 (hEraLink ▸ hEraRest)

/-- Any two strictly-sorted disjoint public-nullifier batches merge cleanly under
`mergeSortedNullifiers`, returning a strictly-sorted union containing every element of both batches. -/
theorem mergeSortedNullifiers_disjoint_succeeds :
    (xs ys : List Nat) →
    isStrictlySorted xs = true →
    isStrictlySorted ys = true →
    (∀ z : Nat, z ∈ xs → z ∉ ys) →
    ∃ merged : List Nat,
      mergeSortedNullifiers xs ys = some merged ∧
      isStrictlySorted merged = true ∧
      (∀ z : Nat, z ∈ merged ↔ z ∈ xs ∨ z ∈ ys)
  | [], ys, _, hSy, _ =>
    ⟨ys, by simp [mergeSortedNullifiers], hSy, fun z => by simp⟩
  | x :: xs, [], hSx, _, _ =>
    ⟨x :: xs, by simp [mergeSortedNullifiers], hSx, fun z => by simp⟩
  | x :: xs, y :: ys, hSx, hSy, hDisj => by
    have hNe : x ≠ y := fun h => hDisj x (.head _) (h ▸ .head _)
    have hSxTail : isStrictlySorted xs = true := by
      cases xs with
      | nil => rfl
      | cons _ _ => exact (Bool.and_eq_true_iff.mp hSx).2
    have hSyTail : isStrictlySorted ys = true := by
      cases ys with
      | nil => rfl
      | cons _ _ => exact (Bool.and_eq_true_iff.mp hSy).2
    by_cases hxy : x < y
    · have hSubDisj : ∀ z, z ∈ xs → z ∉ y :: ys := fun z hz => hDisj z (.tail _ hz)
      obtain ⟨rest, hMerge, hSortRest, hMemRest⟩ :=
        mergeSortedNullifiers_disjoint_succeeds xs (y :: ys) hSxTail hSy hSubDisj
      refine ⟨x :: rest, ?_, ?_, ?_⟩
      · unfold mergeSortedNullifiers
        simp only [hxy, ↓reduceIte, hMerge, Option.map_some]
      · cases hR : rest with
        | nil => rfl
        | cons r rs =>
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, by rw [← hR]; exact hSortRest⟩
          have hrMem : r ∈ xs ∨ r ∈ y :: ys := (hMemRest r).mp (by rw [hR]; exact .head _)
          rcases hrMem with hrXs | hrY
          · exact strictlySorted_head_lt_mem x xs hSx r hrXs
          · cases List.mem_cons.mp hrY with
            | inl hEq => subst hEq; exact hxy
            | inr hrYs => exact Nat.lt_trans hxy (strictlySorted_head_lt_mem y ys hSy r hrYs)
      · intro z
        constructor
        · intro hz
          cases List.mem_cons.mp hz with
          | inl hEq => subst hEq; exact Or.inl (.head _)
          | inr hTail =>
            rcases (hMemRest z).mp hTail with hXs | hY
            · exact Or.inl (.tail _ hXs)
            · exact Or.inr hY
        · rintro (hX | hY)
          · cases List.mem_cons.mp hX with
            | inl hEq => subst hEq; exact .head _
            | inr hXs => exact .tail _ ((hMemRest z).mpr (Or.inl hXs))
          · exact .tail _ ((hMemRest z).mpr (Or.inr hY))
    · have hyx : y < x := by omega
      have hSubDisj : ∀ z, z ∈ x :: xs → z ∉ ys := fun z hz hInYs => hDisj z hz (.tail _ hInYs)
      obtain ⟨rest, hMerge, hSortRest, hMemRest⟩ :=
        mergeSortedNullifiers_disjoint_succeeds (x :: xs) ys hSx hSyTail hSubDisj
      refine ⟨y :: rest, ?_, ?_, ?_⟩
      · unfold mergeSortedNullifiers
        simp only [hxy, hyx, ↓reduceIte, hMerge, Option.map_some]
      · cases hR : rest with
        | nil => rfl
        | cons r rs =>
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, by rw [← hR]; exact hSortRest⟩
          have hrMem : r ∈ x :: xs ∨ r ∈ ys := (hMemRest r).mp (by rw [hR]; exact .head _)
          rcases hrMem with hrX | hrYs
          · cases List.mem_cons.mp hrX with
            | inl hEq => subst hEq; exact hyx
            | inr hrXs => exact Nat.lt_trans hyx (strictlySorted_head_lt_mem x xs hSx r hrXs)
          · exact strictlySorted_head_lt_mem y ys hSy r hrYs
      · intro z
        constructor
        · intro hz
          cases List.mem_cons.mp hz with
          | inl hEq => subst hEq; exact Or.inr (.head _)
          | inr hTail =>
            rcases (hMemRest z).mp hTail with hX | hYs
            · exact Or.inl hX
            · exact Or.inr (.tail _ hYs)
        · rintro (hX | hY)
          · exact .tail _ ((hMemRest z).mpr (Or.inl hX))
          · cases List.mem_cons.mp hY with
            | inl hEq => subst hEq; exact .head _
            | inr hYs => exact .tail _ ((hMemRest z).mpr (Or.inr hYs))

/-- **`Mode B` Public-Nullifier Sort Eliminates Client `GapInterval` Contention
(`modeB_public_nullifier_sort_eliminates_client_gap_contention`):**
When two concurrent turns emit distinct nullifiers `nf₁ ≠ nf₂` whose stale per-client
`StatelessGapWitness`es share the exact same `GapInterval` (`g`, 100% overlap):
1. Per-client `fastForwardGapWitness` fails (`= none`) as soon as `nf₁` is appended to the delta ring;
2. `Mode B` batch `mergeSortedNullifiers [nf₁] [nf₂]` succeeds unconditionally, producing a strictly
   sorted public nullifier batch containing both `nf₁` and `nf₂`. -/
theorem modeB_public_nullifier_sort_eliminates_client_gap_contention
    (g : GapInterval) (nf₁ nf₂ : Nat) (epochRoot nextRoot : Hash256)
    (hDistinct : nf₁ ≠ nf₂)
    (hCov₁ : g.covers nf₁ = true)
    (_hCov₂ : g.covers nf₂ = true) :
    let w₂ : StatelessGapWitness := { gap := g, queryKey := nf₂, epochRoot := epochRoot }
    fastForwardGapWitness w₂ [{ insertedKey := nf₁, newRoot := nextRoot }] = none ∧
    ∃ merged : List Nat,
      mergeSortedNullifiers [nf₁] [nf₂] = some merged ∧
      isStrictlySorted merged = true ∧
      nf₁ ∈ merged ∧ nf₂ ∈ merged := by
  have hNonOvFalse : gapNonOverlapping g nf₁ = false := by
    simp only [GapInterval.covers, decide_eq_true_eq] at hCov₁
    simp only [gapNonOverlapping, decide_eq_false_iff_not]
    omega
  constructor
  · simp only [fastForwardGapWitness, List.all, hNonOvFalse, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨merged, hM, hSort, hMem⟩ :=
      mergeSortedNullifiers_disjoint_succeeds [nf₁] [nf₂] rfl rfl (fun z hz1 hz2 => by
        have h1 : z = nf₁ := List.mem_singleton.mp hz1
        have h2 : z = nf₂ := List.mem_singleton.mp hz2
        exact hDistinct (h1.symm.trans h2))
    exact ⟨merged, hM, hSort, (hMem nf₁).mpr (Or.inl (.head _)), (hMem nf₂).mpr (Or.inr (.head _))⟩

end Aurora.OS.Soonvar

end
