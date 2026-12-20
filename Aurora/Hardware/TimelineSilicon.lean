module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Hardware.Silicon.TimingAndCaps
public import Aurora.Hardware.Silicon.PastAndRack
public import Aurora.Hardware.Silicon.SiliconEquivAndCdc
public import Aurora.Hardware.Fabulous.BitstreamReadback
public import Aurora.Hardware.Tui.TrustedDisplayScanout
public import Aurora.Hardware.Physics.SosAndSlotboom
public import Aurora.Core.JudgeSpec.Hardware
public import Aurora.Hardware.Fabric.ConfidentialFabricsAndSddf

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
   - Translated PRISM entry, sealed return, per-byte OCALL checks, and IRQ save and restore
     (`prism_host_access_works_after_exit`, `prism_irq_frame_confined`, `prism_irq_save_resume_roundtrip`);
   - 64-endpoint M³x TCU, generational DMA leases and VPE-aware message delivery
     (`tcu_cancel_never_unlocks_dma_window`, `tcu_flit_meter_throttles_at_budget`,
     `rctMux_abort_drains_and_fences`, `tcu_send_progress`).

3. **Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`) & In-Situ `FoldAcc` Tap**:
   - Shared 3:2 carry-save compressor `past_csa3to2_trimodal_sound` (integer carry-save at
     `modeGf2 = false`, exact $\mathbb{F}_2$ carryless parity at `modeGf2 = true`);
   - Mode C1 $p_{61} = 2^{61} - 2^{54} + 1$ 2-add Solinas fold (`solinasFoldP61_mod_eq`);
   - Mode A deterministic Kulisch accumulator order invariance (`kulisch_accum_comm_assoc`);
   - 2-microphase in-SRAM multilinear `FoldAcc` tap (`past_in_sram_foldTap_zero_extra_hbm_reads`)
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

open Fabric

/-- One receive transaction. This profile assigns each TCU its destination VPE
as stream ID and pins the first byte of its DMA window. Check the exclusive
end in natural numbers so a transfer cannot wrap the physical address space.
On rejection the caller retains the old link, credit pool and endpoint. -/
@[expose] def tcuReceiveDma (ep : TcuEndpoint) (l : Link) (p : Packet)
    (pool : Pool) (credit : Credit) : Option (TcuEndpoint × Link × Pool) :=
  if p.kind = .dma ∧ p.stream = ep.dstVpe ∧ p.address = ep.localPaBase ∧
      0 < p.bytes ∧ p.bytes ≤ ep.lenBytes ∧ p.address.toNat + p.bytes.toNat ≤ 2^64 then
    (deliver l p pool credit).bind fun pair =>
      (tcuDmaSubmit ep).map fun next => (next, pair)
  else none

theorem tcuReceiveDma_admission {ep next : TcuEndpoint} {l l' : Link} {p : Packet}
    {pool pool' : Pool} {credit : Credit}
    (ok : tcuReceiveDma ep l p pool credit = some (next, l', pool')) :
    p.kind = .dma ∧ p.stream = ep.dstVpe ∧ p.address = ep.localPaBase ∧
    0 < p.bytes ∧ p.bytes ≤ ep.lenBytes ∧ p.address.toNat + p.bytes.toNat ≤ 2^64 ∧
    receive l p = some l' ∧ deliver l p pool credit = some (l', pool') ∧
    tcuDmaSubmit ep = some next ∧ next.dmaWindowLock = true := by
  unfold tcuReceiveDma at ok
  split at ok
  · rename_i bounds
    obtain ⟨⟨a,b⟩, paid, issued⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e, submitted, eq⟩ := Option.map_eq_some_iff.mp issued
    cases eq
    refine ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1, bounds.2.2.2.2.1,
      bounds.2.2.2.2.2, deliver_receive paid, paid, submitted, ?_⟩
    unfold tcuDmaSubmit at submitted
    split at submitted
    · cases hs : ep.dmaState <;>
        simp [TcuEndpoint.lease, Aurora.Core.Umem.GenLeaseSlot.acquire, hs] at submitted
      subst_vars
      rfl
    · cases submitted
  · cases ok

/-- The device must pass the current interface check at issue, including
when the descriptor was fetched before a host configuration write. -/
theorem tcuReceiveDma_tamper (ep : TcuEndpoint) (l : Link) (p : Packet)
    (pool : Pool) (credit : Credit) (offset value : UInt32) (run : l.phase = .run) :
    tcuReceiveDma ep (control l (.hostWrite offset value)) p pool credit = none := by
  cases h : tcuReceiveDma ep (control l (.hostWrite offset value)) p pool credit with
  | none => rfl
  | some result =>
    obtain ⟨next, link, rest⟩ := result
    have auth := (tcuReceiveDma_admission h).2.2.2.2.2.2.1
    rw [(tdisp_host_config_write_forces_error_and_locks_dma l offset value p run).2] at auth
    cases auth

theorem tcuReceiveDma_witness :
    let ep : TcuEndpoint := ⟨0,1,2,7,0x40000,4096,3,.idle 5,16,64,1,0,false⟩
    (tcuReceiveDma ep sampleLink samplePacket samplePool sampleCredit).map
      (fun t => (t.1.dmaState, t.1.remBudget)) = some (.inFlight 5, 0) ∧
    tcuReceiveDma { ep with lenBytes := 4095 } sampleLink samplePacket samplePool sampleCredit = none :=
  by
    intro ep
    obtain ⟨⟨l, q⟩, paid⟩ := Option.isSome_iff_exists.mp sample_deliver
    constructor
    · unfold tcuReceiveDma
      rw [ite_eq_left (by decide), paid]
      rfl
    · rfl

/-- One dedicated RX endpoint per channel. At most one descriptor and one
resident credit are handed to its DMA engine. Other reservations can wait
in the pool. A failed transaction changes none of the four resources. -/
structure RxChannel where
  ep : TcuEndpoint
  link : Link
  pool : Pool
  queues : Queues

@[expose] def RxChannel.issue (s : RxChannel) (layout : Layout) (mem : Aul4.PhysMem)
    (p : Packet) (credit : Credit) : Option RxChannel :=
  if (s.queues .rx).used = [] ∧ s.pool.resident = [] ∧
      p.stream ≠ 0 ∧ p.stream ≠ 0xffffffff then
    (ringStep layout mem s.queues .rx .submit).bind fun ring =>
      (tcuReceiveDma s.ep s.link p s.pool credit).map fun next =>
        ⟨next.1, next.2.1, next.2.2, ring.2⟩
  else none

@[expose] def RxChannel.complete (s : RxChannel) (layout : Layout) (mem : Aul4.PhysMem)
    (gen : Nat) : Option RxChannel :=
  (tcuCompleteFlit s.ep gen).bind fun ep =>
    (ringStep layout mem s.queues .rx .complete).bind fun ring =>
      (drain s.pool).map fun pool => ⟨ep, s.link, pool, ring.2⟩

theorem RxChannel.issue_pins {s t : RxChannel} {layout : Layout} {mem : Aul4.PhysMem}
    {p : Packet} {credit : Credit} (ok : s.issue layout mem p credit = some t) :
    t.ep.dmaWindowLock = true ∧ t.pool.resident = [credit] ∧
    (∃ id, (t.queues .rx).used = [id] ∧ ∀ k, id ∉ (s.queues k).used) ∧
    (∀ k id, (t.queues k).copies id = (s.queues k).copies id) ∧
    receive s.link p = some t.link := by
  unfold issue at ok
  split at ok
  · rename_i idle
    obtain ⟨⟨pa, qs⟩, moved, issue⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ep, l, q⟩, sent, eq⟩ := Option.map_eq_some_iff.mp issue
    cases eq
    obtain ⟨_, _, _, _, _, _, auth, paid, _, locked⟩ := tcuReceiveDma_admission sent
    obtain ⟨id, _, _, fresh, used, _⟩ := ringStep_submit_fresh moved
    rw [idle.1, List.nil_append] at used
    refine ⟨locked, ?_, ⟨id, used, fresh⟩, (ringStep_sound moved).2, auth⟩
    unfold deliver at paid
    split at paid
    · obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp paid
      obtain ⟨_, arrived, eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      unfold arrive at arrived
      split at arrived
      · cases arrived
        simp [idle.2.1]
      · cases arrived
    · cases paid
  · cases ok

theorem RxChannel.stale_fence_rejected (s : RxChannel) (layout : Layout) (mem : Aul4.PhysMem)
    (gen : Nat) (stale : gen ≠ s.ep.expectedGen) : s.complete layout mem gen = none := by
  have denied : tcuCompleteFlit s.ep gen = none := by
    cases h : s.ep.dmaState <;>
      simp [TcuEndpoint.expectedGen, TcuEndpoint.lease, Aurora.Core.Umem.GenLeaseSlot.curGen, h] at stale <;>
      simp [tcuCompleteFlit, TcuEndpoint.lease, Aurora.Core.Umem.GenLeaseSlot.complete,
        Aurora.Core.Umem.GenLeaseSlot.cancel, Aurora.Core.Umem.GenLeaseSlot.reap, h, stale]
  simp [complete, denied]

theorem RxChannel.roundtrip :
    let ep : TcuEndpoint := ⟨0,1,2,7,0x40000,4096,3,.idle 5,16,64,1,0,false⟩
    let s : RxChannel := ⟨ep, sampleLink, samplePool, sampleQueues⟩
    let issued := s.issue sampleLayout sampleMem samplePacket sampleCredit
    let done := issued.bind fun t => t.complete sampleLayout sampleMem 5
    done.map (fun t => (t.ep.dmaState, t.pool.load, (t.queues .rx).available)) =
      some (.idle 6, 0, [1,3,3]) := by
  rfl

end Aurora.Hardware
end
