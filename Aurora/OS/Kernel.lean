module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.CapSpace
public import Aurora.OS.Kernel.MerkleCert
public import Aurora.OS.Kernel.SoonSlot
public import Aurora.OS.Kernel.BeltAndDigest
public import Aurora.OS.Kernel.Ratchet
public import Aurora.OS.Storage.CodewordZnsRecovery
public import Aurora.OS.Reactor.NodropAndVoprSim
import all Aurora.OS.Reactor.NodropAndVoprSim

public import Aurora.HolMeta.OpenTheoryKernel
public import Aurora.HolMeta.PancakeToSpine
public import Aurora.OS.Evolution.TelescopeAndSchemaLens
public import Aurora.OS.Evolution.ZkAuroraRatchetWeld
public import Aurora.HolMeta.PancakeRatchet
public import Aurora.OS.Evolution.LiveSlot
-- Check the production digest examples in parallel, outside the upgrade checker.
public import Aurora.OS.Kernel.Digest.Operands
public import Aurora.OS.Kernel.Digest.ParkedCuts
public import Aurora.OS.Kernel.Digest.Regimes
public import Aurora.OS.Kernel.Digest.Bridges

/-!
# `Aurora.OS.Kernel` — The Five-Primitive Semantic OS, `CapNode16` Merkle, `EpochArena`, `GenLeaseSlot`, & Pareto `RatchetGate`

Mechanizes the five orthogonal runtime, capability, real-time, continuation, and upgrade primitives
of the Aurora Semantic OS with **zero** host closures in capabilities or parked continuations and
**zero** parallel IR twins:

1. **16-Ary Fixed-Guard `CapNode16`, Full-Width `Digest384` (`48 B`), 5 `DataLeafKind`s, Closure-Free
   `MembranePolicy`, Suffix-Forwarding `resolveCap`, & Header-Framed `192 B` 4-Level Binary Merkle**:
   - Full-width 384-bit `Digest384` (`6 × UInt64 = 48 B`) alongside `Hash256` (`4 × UInt64`);
   - Declarative first-order `MembranePolicy` with transitive intersection/min `compose`
     (`MembranePolicy.compose_attenuates`);
   - Five `DataLeafKind` leaves (`.rwTwistPage`, `.roShoutPage`, `.confluentJoin`, `.anchoredCells`,
     `.fheRegion`) with zero-authority proof (`resolveCap_dataLeaf_cannot_invoke`);
   - Suffix-forwarding `resolveCap` and `admitCapCall` supporting `.cellEndpoint`, `.remoteMount`,
     and Yoneda `.soonMount` promise pipelining (`soonMount_pipelining_preserves_membrane_and_order`);
   - Header-framed `192 B` (`4 × 48 B`) 4-level binary Merkle spine binding `(guardPrefix, bankId)`
     and bank generation via `slot.val.testBit 0..3` (`capNode16MerkleProof_verifies`, `verifyCapNodeMerkle4_binding`,
     `capNode16_header_spoof_rejected`).

2. **Hierarchical `SpaceBankTable` CDT & Upward-Only `EpochArena` ($D \le 4$)**:
   - Multi-level `SpaceBankTable` (`parentBank`, `alive`, quotas, bounded depth) where $O(1)$
     `revokeBank` transitively severs every descendant `MountStub` subtree
     (`revokeBank_severs_descendant_subtree`), while content-pinned `.roShoutPage` `Sensory` mounts
     survive revoking their producer bank (`roSensory_survives_producer_bank_revocation`,
     `roSensory_immune`);
   - Upward-only `EpochArena` (`depth : Fin 4`, `parent.depth < child.depth`) proving local
     2-bit cycle-freedom (`epochArena_acyclic`) and $O(1)$ generation-bump revocation
     (`epochArena_revoke_o1_sound`).

3. **Sporadic `seL4-RT` `(budgetB, periodT, maxRefills)` `SchedCtx` + Upstream Band Boost**:
   - Load-bearing sliding-window refill queue (`Replenishment`), coalescing/capping
     `replenishSporadic`, time-indexed `consumeWcet` (`consumeWcet_slidingWindow`),
     and monotone priority inheritance (`boostBand_monotone`).

4. **Unified `GenLeaseSlot(needsDrainFence : Bool)` & Honest `DelimitedResumption` / `SoonSlot`**:
   - Unifies `DragonsNet` 3-state DMA `LeaseLifecycle` (`cancel_never_releases`,
     `reap_requires_matching_gen`) with `SoonSlot` drain fencing (`soonSlot_abort_dma_enters_cancelingDrain`);
   - Checks owner bank generation and charges the full continuation meter to the slot schedule,
     multi-shot `.omega` replay (`resumeSoonSlot_omega_multishot`), 1-shot `.linExact` consumption
     (`soonSlot_stale_gen_rejected`), and coherent WCET-checked syntactic migration
     (`migrateResumption_preserves_grade_and_gen`, `migrateResumption_eval_sound`).

5. **Signed Multi-Asset `DeltaVec` + `BeltHeader`, Framed AST Digests, & Pareto `RatchetGate`**:
   - Conservation-checked `DeltaVec` (`deltaVecsBalanced_append`) bound into `BeltHeader`
     (`detectEquivocation_never_slashes_honest`);
   - Complete structural 256-bit AST digests (`exprStructuralDigest`, `termStructuralDigest`)
     distinguishing de Bruijn indices, operators, ring constants, all bitvector limbs, `CapVal`
     fields, and `RegWriteBatch` entries (`termStructuralDigest_distinguishes_ops`);
   - Observable-projection `ParetoRatchetCert` + `FloorLiveCert` + multi-step `RatchetChain`
     (`ratchet_chain_preserves_floor_and_drops_cost`, `empty_bundle_spoof_refused`,
     `paretoRatchetCert_nontrivial_witness`) and fully parameterized `ratchetCostJudgeSpec`
     (`ratchetCostJudge_rejects_forged_digest`).
-/

public section
namespace Aurora.OS
open Reactor

/-- The first new intent on a fresh boot. The caller retains the medium
even on failure. A recovered outbox is resumed separately and is never
replaced by this operation. -/
@[expose] def bootDelivery (profile : Storage.Profile) (m : Storage.Media)
    (fault : Storage.Fault) (destination : Nat) : Storage.Media × Option Outbox :=
  if m.zone.writerEpoch + 1 < 2^32 then
    let b := Storage.reboot profile m fault
    (b, if b.online then some (persistIntent destination (fenceToken b.zone.writerEpoch 0)) else none)
  else (Storage.crash m, none)

theorem bootDelivery_fenced {profile : Storage.Profile} {m b : Storage.Media}
    {fault : Storage.Fault} {destination : Nat} {box : Outbox}
    (ok : bootDelivery profile m fault destination = (b, some box)) :
    (Storage.scan profile m = .intact ∨ Storage.scan profile m = .tornTail) ∧
    b.zone.writerEpoch = m.zone.writerEpoch + 1 ∧
    box.token < 2^64 ∧ (∀ priorEpoch ≤ m.zone.writerEpoch, ∀ seq,
      box.token ≠ fenceToken priorEpoch seq) ∧
    start box = some { box with state := .unknown } := by
  simp only [bootDelivery] at ok
  split at ok
  · rename_i fits
    split at ok
    · rename_i online
      obtain ⟨b', booted⟩ := (Storage.reboot_online_iff _ _ _).mp online
      have same : Storage.reboot profile m fault = b' := by simp [Storage.reboot, booted]
      rw [same] at ok
      cases ok
      obtain ⟨advance, scan⟩ := Storage.boot_fenced booted
      rw [← advance] at fits
      refine ⟨scan, advance, token_fits fits 0, ?_, ?_⟩
      · intro epoch earlier seq
        exact fenceToken_ne (show b.zone.writerEpoch ≠ epoch by omega) 0 seq
      · simp [start, persistIntent]
    · cases ok
  · cases ok

theorem bootDelivery_eio (p : Storage.Profile) (m : Storage.Media) (dest : Nat)
    (space : m.zone.writerEpoch + 1 < 2^32)
    (admitted : Storage.scan p m = .intact ∨ Storage.scan p m = .tornTail) :
    let out := bootDelivery p m .eio dest
    out.1.zone.untrust = true ∧ out.1.online = false ∧ out.2 = none := by
  obtain ⟨poisoned, offline⟩ := Storage.reboot_eio p m admitted
  simp [bootDelivery, space, poisoned, offline]

/-- A send on one kernel-owned slot borrows a sealed sensory row in place.
Only the parent manifest supplies the reference. The device owns the page
until both halves of the send complete, even during cancellation. -/
structure PageSend where
  media : Storage.Media
  op : Op

@[expose] def PageSend.post (s : PageSend) (i : Nat) :
    Option (PageSend × Aurora.Exec.Scaled.Payload) :=
  if s.op.slot.isReleased && s.media.online && !s.media.zone.untrust then
    s.media.seal.current[i]?.bind fun ref =>
      if ref.kind = .sensory then
        (Storage.openPage s.media ref).map fun row =>
          let z := s.media.zone
          let pinned := { z with activeDmaLeases := z.activeDmaLeases + 1 }
          (⟨{ s.media with zone := pinned }, beginOp s.op.id s.op.slot.curGen .sendZc⟩, row)
      else none
  else none

@[expose] def PageSend.handle (s : PageSend) (id : UInt32) (gen : Nat) (e : Event) : PageSend :=
  let next := dispatch s.op id gen e
  let z := s.media.zone
  if !s.op.slot.isReleased && next.slot.isReleased then
    ⟨{ s.media with zone := { z with activeDmaLeases := z.activeDmaLeases - 1 } }, next⟩
  else ⟨s.media, next⟩

theorem PageSend.unpin_requires_completion (s : PageSend) (id : UInt32) (gen : Nat) (e : Event)
    (unpin : (s.handle id gen e).media.zone.activeDmaLeases < s.media.zone.activeDmaLeases) :
    id = s.op.id ∧ gen = s.op.gen ∧
    (s.handle id gen e).op.slot.state = .idle (s.op.gen + 1) ∧ e.isCompletion = true := by
  unfold handle at unpin ⊢
  dsimp only at unpin ⊢
  split
  · rename_i ends
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ends
    exact dispatch_release ends.1 ends.2
  · rename_i stays
    rw [ite_eq_right stays] at unpin
    exact False.elim (Nat.lt_irrefl _ unpin)

/-- Data with MORE leaves the zone pinned. Reset is still forbidden even if
all retention, durability and epoch conditions have since become favorable. -/
theorem PageSend.more_blocks_reset {s t : PageSend} {i : Nat} {row : Aurora.Exec.Scaled.Payload}
    (posted : s.post i = some (t, row)) (epoch : Nat) :
    let pending := t.handle t.op.id t.op.gen (.done true)
    let done := pending.handle t.op.id t.op.gen .notif
    (∃ ref, s.media.seal.current[i]? = some ref ∧ ref.kind = .sensory ∧
      row.map List.length = ref.widths ∧ Aurora.Exec.Scaled384.rowHash row = ref.digest384) ∧
    Aurora.Hardware.znsZoneReset pending.media.zone epoch = none ∧
    done.media.zone.activeDmaLeases = s.media.zone.activeDmaLeases ∧
    done.op.slot.state = .idle (s.op.slot.curGen + 1) := by
  unfold post at posted
  split at posted
  · obtain ⟨ref, found, read⟩ := Option.bind_eq_some_iff.mp posted
    split at read
    · rename_i sensory
      obtain ⟨payload, got, eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      intro pending done
      refine ⟨⟨ref, found, sensory, Storage.checkedRead_shape got, (Storage.checkedRead_sound got).2.2⟩, ?_, ?_, ?_⟩
      · have pinned : pending.media.zone.activeDmaLeases = s.media.zone.activeDmaLeases + 1 := by
          simp [pending, handle, dispatch, Op.step, Op.slot, beginOp, Kind.initial, Debt.step,
            Aurora.Core.Umem.GenLeaseSlot.isReleased]
        simp [Aurora.Hardware.znsZoneReset, Aurora.Hardware.znsZoneResetGuard, pinned]
      all_goals
        simp [done, pending, handle, dispatch, Op.step, Op.slot, beginOp, Kind.initial, Debt.step,
          Aurora.Core.Umem.GenLeaseSlot.isReleased]
    · cases read
  · cases posted

/-- Admit the page and reserve its completion slots together. The CQ
budget also covers cancellation SQEs and the provided-buffer pool. -/
@[expose] def PageSend.submit (s : PageSend) (i : Nat) (cfg : Ring.Config) (q : Ring.State) :
    Option (PageSend × Aurora.Exec.Scaled.Payload × Ring.State) :=
  if 2 * cfg.maxSqInFlight + cfg.multishotPoolSlots ≤ cfg.cqCap ∧
      q.sq.length < cfg.maxSqInFlight then
    (s.post i).map fun (t, row) =>
      (t, row, ⟨{ work := .io t.op.debt } :: q.sq, q.drops⟩)
  else none

theorem PageSend.submit_admission (s : PageSend) (i : Nat) (cfg : Ring.Config) (q : Ring.State) :
    (s.submit i cfg q).isSome = true ↔
      2 * cfg.maxSqInFlight + cfg.multishotPoolSlots ≤ cfg.cqCap ∧
      q.sq.length < cfg.maxSqInFlight ∧ (s.post i).isSome = true := by
  unfold submit
  split
  · rename_i fits
    simp [fits.1, fits.2]
  · rename_i denied
    simp only [Option.isSome_none, Bool.false_eq_true, ← and_assoc, denied, false_and]

/-- Both the data CQE and the notification can arrive before the reactor
runs. The head entry here is the new SQE, with all older entries unchanged. -/
theorem PageSend.submit_reserves_both {s t : PageSend} {i : Nat} {cfg : Ring.Config}
    {q issued : Ring.State} {row : Aurora.Exec.Scaled.Payload}
    (reachable : Ring.Reach cfg q)
    (ok : s.submit i cfg q = some (t, row, issued)) :
    s.post i = some (t, row) ∧ t.op.debt = .sendZc ∧
    Ring.Reach cfg issued ∧ issued.depth + 2 ≤ cfg.cqCap ∧ issued.drops = 0 := by
  unfold submit at ok
  split at ok
  · rename_i space
    obtain ⟨⟨submitted, payload⟩, posted, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have debt : t.op.debt = .sendZc := by
      unfold post at posted
      split at posted
      · obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp posted
        split at read
        · obtain ⟨_, _, result⟩ := Option.map_eq_some_iff.mp read
          cases result
          rfl
        · cases read
      · cases posted
    obtain ⟨drops, _, pool, bounds⟩ := Ring.nodrop space.1 reachable
    refine ⟨posted, debt, .submit reachable space.2 _, ?_, drops⟩
    have ordinary := Ring.sum_bound q.sq bounds
    simp only [Ring.State.depth, Ring.used, Ring.borrowed, List.map_cons, List.sum_cons,
      Nat.zero_add] at ordinary pool ⊢
    omega
  · cases ok

/-- The simulator uses the actual append, including torn and misdirected
writes. Only a durable switch produces a positive media receipt. An
interrupted attempt gives no evidence of refusal. -/
@[expose] def appendIo (k n rate : Nat) (fs : List Aurora.Exec.Scaled.Tab)
    (fault : Storage.Fault) (cut : Storage.Cut) : AuroraSim.Physical Storage.Media :=
  fun m box =>
    let (next, committed) := Storage.appendStage m box.destination k n rate fs fault cut
    (next, if committed then some ⟨.media, box.destination, box.token, true⟩ else none)

/-- A simulated controller may run the next cut only with a live writer
and the same epoch as the pending wire request. Power loss disables further
issue until the durable writer barrier has succeeded again. -/
@[expose] def runAppend (m : AuroraSim.Machine Storage.Media)
    (k n rate : Nat) (fs : List Aurora.Exec.Scaled.Tab)
    (fault : Storage.Fault) (cut : Storage.Cut) (point : AuroraSim.Cut) :
    Option (AuroraSim.Observation Storage.Media) :=
  if m.device.online ∧ m.device.zone.writerEpoch = m.bootEpoch ∧
      m.box.token >>> 32 = m.bootEpoch ∧ m.bootEpoch < 2^32 then
    some (AuroraSim.runCut Storage.crash (appendIo k n rate fs fault cut) m point)
  else none

theorem runAppend_offline (m : AuroraSim.Machine Storage.Media)
    (k n rate : Nat) (fs : List Aurora.Exec.Scaled.Tab)
    (fault : Storage.Fault) (cut : Storage.Cut) (point : AuroraSim.Cut)
    (offline : m.device.online = false) :
    runAppend m k n rate fs fault cut point = none := by
  simp [runAppend, offline]

/-- A posted completion can disappear while the committed row survives.
Recovery can read that exact row, but cannot issue the old intent again. -/
theorem posted_crash_preserves_codeword {m : AuroraSim.Machine Storage.Media}
    {t : Storage.Media} {k n rate : Nat} {fs : List Aurora.Exec.Scaled.Tab}
    {fault : Storage.Fault} {cut : Storage.Cut}
    {observed : AuroraSim.Observation Storage.Media}
    (ran : runAppend m k n rate fs fault cut .afterPost = some observed)
    (ready : m.box.state = .persistedIntent)
    (ok : Storage.appendStage m.device m.box.destination k n rate fs fault cut = (t, true))
    (i : Nat) (hi : i < 2^(n+rate)) :
    let after := observed.next
    after.box.state = .unknown ∧ start after.box = none ∧
    after.device.online = false ∧
    Storage.pread after.device i = some ((Aurora.Exec.Scaled384.oracle k n rate fs).row i) := by
  unfold runAppend at ran
  split at ran
  case isFalse => cases ran
  cases ran
  intro after
  obtain ⟨_, uncertain, device, blocked⟩ :=
    AuroraSim.posted_crash Storage.crash (appendIo k n rate fs fault cut) m ready
  have disk : after.device = Storage.crash t := by
    rw [show after.device = _ from device]
    simp only [appendIo, ok]
  refine ⟨uncertain, blocked, ?_⟩
  rw [disk]
  exact ⟨rfl, Storage.pread_stage0 ok i hi⟩

end Aurora.OS
end
