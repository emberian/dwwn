module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.FeaturesAndFraming
public import Aul4.Translation.Sv39ArchAndFixtures

/-!
One untyped root, one global shootdown domain. All harts are potential
holders. This deliberately pays for a full ASID/VMID flush on each active
hart. Sleeping harts keep their translations but cannot use them until
dispatch. The DMA side uses boot-provisioned stream permissions and the
same drain-fenced lease automaton as the rest of the kernel.
-/

public section
namespace Aul4
open Aurora.Core.Umem

structure HartState where
  runqueue : List ThreadId := []
  current : Option ThreadId := none
  seen : Nat := 0
  -- Indexed by ASID and VMID. Global invalidation covers every pair.
  tlb : Nat → Nat → TlbLut := fun _ _ => []

structure SmpState where
  numHarts : Nat := 1
  hart : Fin numHarts → HartState := fun _ => {}
  generation : Nat := 0
  pending : Bool := false
  asid : Nat := 0
  vmid : Nat := 0

@[expose] def SmpState.setHart (s : SmpState) (h : Fin s.numHarts) (v : HartState) : SmpState :=
  { s with hart := fun j => if j = h then v else s.hart j }

/-- A local transition writes just one scheduler and resident bank. -/
theorem setHart_frames_other_harts (s : SmpState) (h j : Fin s.numHarts)
    (v : HartState) (ne : j ≠ h) :
    (s.setHart h v).hart j = s.hart j := by
  simp only [SmpState.setHart, ne, ↓reduceIte]

@[expose] def SmpState.occupied (s : SmpState) (t : ThreadId) : Bool :=
  anyFin (fun j : Fin s.numHarts =>
      (s.hart j).current == some t || (s.hart j).runqueue.contains t)

/-- Affine enqueue: refuse a thread already queued or dispatched anywhere. -/
@[expose] def enqueueHart (s : SmpState) (h : Fin s.numHarts) (t : ThreadId) : Option SmpState :=
  if s.occupied t then none
  else some (s.setHart h { s.hart h with runqueue := (s.hart h).runqueue ++ [t] })

@[expose] def descheduleHart (s : SmpState) (h : Fin s.numHarts) : SmpState :=
  let a := s.hart h
  s.setHart h { a with current := none, runqueue := a.runqueue ++ a.current.toList }

@[expose] def HartState.flush (a : HartState) (gen : Nat) : HartState :=
  { a with seen := gen, tlb := fun _ _ => [] }

/-- The same generation check applies even *after* recycle consumed the
pending barrier. A deferred hart must fence before executing the next thread. -/
@[expose] def reenterHart (s : SmpState) (h : Fin s.numHarts) : Option SmpState :=
  let a := s.hart h
  match a.current, a.runqueue with
  | none, t :: ts =>
    let b := if a.seen = s.generation then a else a.flush s.generation
    some (s.setHart h { b with current := some t, runqueue := ts })
  | none, [] | some _, _ => none

theorem deferred_hart_stale_generation_flushes_on_reentry (s : SmpState) (h : Fin s.numHarts)
    (t : ThreadId) (ts : List ThreadId)
    (idle : (s.hart h).current = none) (ready : (s.hart h).runqueue = t :: ts)
    (stale : (s.hart h).seen ≠ s.generation) :
    reenterHart s h = some (s.setHart h
      { (s.hart h).flush s.generation with current := some t, runqueue := ts }) ∧
    ∀ asid vmid, ((s.hart h).flush s.generation).tlb asid vmid = [] := by
  simp [reenterHart, idle, ready, stale, HartState.flush]

/-- Serialize publications. Reject malformed future acknowledgments at the
boundary so none can count for the freshly published epoch. -/
@[expose] def publishInvalidation (s : SmpState) : Option SmpState :=
  if s.pending || anyFin (fun h : Fin s.numHarts => decide (s.generation < (s.hart h).seen))
  then none
  else some { s with generation := s.generation + 1, pending := true }

@[expose] def ackIpi (s : SmpState) (h : Fin s.numHarts) (epoch : Nat) : Option SmpState :=
  if s.pending ∧ epoch = s.generation then
    some (s.setHart h ((s.hart h).flush epoch))
  else none

@[expose] def SmpState.canWalk (s : SmpState) (id : Nat) : Bool :=
  if ok : id < s.numHarts then
    let a := s.hart ⟨id, ok⟩
    !s.pending && a.current.isSome && a.seen == s.generation
  else false

@[expose] def SmpState.canRecycle (s : SmpState) : Bool :=
  s.pending && !(anyFin (fun h : Fin s.numHarts =>
    (s.hart h).current.isSome && (s.hart h).seen != s.generation))

theorem canRecycle_iff (s : SmpState) :
    s.canRecycle = true ↔ s.pending = true ∧
      ∀ h, (s.hart h).current = none ∨ (s.hart h).seen = s.generation := by
  rw [SmpState.canRecycle, Bool.and_eq_true, Bool.not_eq_true', anyFin_eq_false_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro h
  cases (s.hart h).current <;> simp

theorem unacked_ipi_blocks_frame_reuse (s : SmpState) (h : Fin s.numHarts)
    (running : (s.hart h).current ≠ none) (unacked : (s.hart h).seen ≠ s.generation) :
    s.canRecycle = false := by
  exact Bool.eq_false_iff.mpr fun ok =>
    unacked (((canRecycle_iff s).mp ok).2 h |>.resolve_left running)

theorem delayed_ipi_rejected (s : SmpState) (h : Fin s.numHarts) (epoch : Nat)
    (stale : epoch ≠ s.generation) : ackIpi s h epoch = none := by
  simp [ackIpi, stale]

abbrev StreamId := Nat
abbrev GStageRoot := Nat
abbrev BankHue := Nat
abbrev GenLeaseId := Nat

/-- Policy is provisioned by the kernel. Descriptors cannot install roots,
assign frame ownership, or manufacture a completion fence. -/
structure DmaPort where
  policy : Option (GStageRoot × BankHue) := none
  state : GenSlotState := .idle 0

@[expose] def DmaPort.lease (p : DmaPort) : GenLeaseSlot := ⟨true, p.state⟩

structure IommuState where
  numPorts : Nat := 0
  port : Fin numPorts → DmaPort := fun _ => {}
  -- Indexed by PFN. Untagged frames are reserved (including page tables).
  owner : Nat → Option BankHue := fun _ => none

@[expose] def IommuState.streamTable (s : IommuState) (id : StreamId) :
    Option (GStageRoot × BankHue × GenLeaseId) :=
  if ok : id < s.numPorts then
    let p := s.port ⟨id,ok⟩
    match p.policy, p.state with
    | some (root, hue), .inFlight g => some (root, hue, g)
    | none, _ | some _, .idle _ | some _, .canceling _ => none
  else none

@[expose] def IommuState.drained (s : IommuState) : Bool :=
  !(anyFin fun i : Fin s.numPorts => !(s.port i).lease.isReleased)

inductive StewardAction where
  | acquire
  | cancel (gen : Nat)
  | drainFence (gen : Nat)

@[expose] def stepSteward (s : IommuState) (id : StreamId) (op : StewardAction) :
    Option (IommuState × Nat) := do
  if ok : id < s.numPorts then
    let i : Fin s.numPorts := ⟨id, ok⟩
    let p := s.port i
    let next ← match op with
      | .acquire => if p.policy.isSome then p.lease.acquire.map Prod.fst else none
      | .cancel gen => p.lease.cancel gen
      | .drainFence gen => p.lease.reap gen
    return ({ s with port := fun j => if j = i then { p with state := next.state } else s.port j },
      next.curGen)
  else none

/-- Aligned 64-bit transfers in the kernel's word-memory model.
A descriptor spanning multiple pages supplies one beat per word. -/
structure DmaBeat where
  iova : Nat
  store : Option UInt64
  deriving DecidableEq, Repr

structure DmaAccess where
  pa : Nat
  write : Bool
  value : UInt64
  deriving DecidableEq, Repr

structure DmaBurst where
  mem : PhysMem
  accesses : List DmaAccess
  fault : Bool

/-- Hardware PTE reads are confined to reserved pages. A colored PFN
returns an invalid PTE without consulting the data stored there. -/
@[expose] def IommuState.tableMem (s : IommuState) (mem : PhysMem) : PhysMem :=
  fun addr => if (s.owner (addr / 4096)).isNone then mem addr else 0

/-- The walker selects a page, never a DMA authority. The independently
checked data-frame owner must also agree with the stream policy.
A successful beat is wholly within one page. -/
@[expose] def dmaAddress (s : IommuState) (root : GStageRoot) (hue : BankHue)
    (mem : PhysMem) (b : DmaBeat) : Option Nat :=
  let access := if b.store.isSome then PageAccess.store else PageAccess.load
  let walk := walkOneStagePageTrace (sv39x4Spec.guest access) root (s.tableMem mem) (b.iova / 4096)
  match walk.1 with
  | none => none
  | some pt =>
    let pa := pt.physPageBase + b.iova % 4096
    if (b.store.isSome && pt.permW || b.store.isNone && pt.permR) &&
       decide (pa % 8 = 0 ∧ pa % 4096 + 8 ≤ 4096 ∧ s.owner (pa / 4096) = some hue) then
      some pa
    else none

/-- The first fault stops the burst. Earlier successful transfers remain
observable. Only the validated address is used for reads and writes. -/
@[expose] def dmaLoop (s : IommuState) (root : GStageRoot) (hue : BankHue) :
    PhysMem → List DmaBeat → List DmaAccess → DmaBurst
  | mem, [], acc => ⟨mem, acc.reverse, false⟩
  | mem, b :: bs, acc =>
    match dmaAddress s root hue mem b with
    | none => ⟨mem, acc.reverse, true⟩
    | some pa =>
      let val := match b.store with | some v => v | none => mem pa
      let after := if b.store.isSome then writeMem mem pa val else mem
      dmaLoop s root hue after bs (⟨pa, b.store.isSome, val⟩ :: acc)

@[expose] def dmaTransfers (s : IommuState) (root hue : Nat)
    (mem : PhysMem) (beats : List DmaBeat) : DmaBurst :=
  dmaLoop s root hue mem beats []

/-- The reversed accumulator cannot affect fault handling or data. -/
private theorem dmaLoop_suffix (s : IommuState) (root hue : Nat)
    (mem : PhysMem) (beats : List DmaBeat) (acc : List DmaAccess) (first : DmaAccess) :
    dmaLoop s root hue mem beats (acc ++ [first]) =
      let r := dmaLoop s root hue mem beats acc
      { r with accesses := first :: r.accesses } := by
  induction beats generalizing acc mem with
  | nil => simp [dmaLoop]
  | cons b bs ih =>
    rw [dmaLoop, dmaLoop]
    split
    · simp
    · exact ih _ (_ :: acc)

theorem dmaTransfers_cons (s : IommuState) (root hue : Nat) (mem : PhysMem)
    (b : DmaBeat) (bs : List DmaBeat) :
    dmaTransfers s root hue mem (b :: bs) =
      match dmaAddress s root hue mem b with
      | none => ⟨mem, [], true⟩
      | some pa =>
        let val := match b.store with | some v => v | none => mem pa
        let after := if b.store.isSome then writeMem mem pa val else mem
        let rest := dmaTransfers s root hue after bs
        { rest with accesses := ⟨pa, b.store.isSome, val⟩ :: rest.accesses } := by
  unfold dmaTransfers
  rw [dmaLoop]
  split
  · rfl
  · exact dmaLoop_suffix s root hue _ bs [] _

@[expose] def iommuDma (s : IommuState) (id : StreamId) (gen : GenLeaseId)
    (mem : PhysMem) (beats : List DmaBeat) : DmaBurst :=
  match s.streamTable id with
  | some (root, hue, g) =>
    if gen = g then dmaTransfers s root hue mem beats else ⟨mem, [], true⟩
  | none => ⟨mem, [], true⟩

theorem iommu_unmapped_or_revoked_stream_faults_before_ram (s : IommuState)
    (id : StreamId) (gen : GenLeaseId) (mem : PhysMem) (beats : List DmaBeat)
    (denied : ∀ root hue, s.streamTable id ≠ some (root, hue, gen)) :
    iommuDma s id gen mem beats = ⟨mem, [], true⟩ := by
  unfold iommuDma
  split
  · rename_i root hue g h
    split
    · rename_i eq
      exact (denied root hue (eq.symm ▸ h)).elim
    · rfl
  · rfl

theorem dmaAddress_sound (s : IommuState) (root hue : Nat) (mem : PhysMem)
    (b : DmaBeat) (pa : Nat) (ok : dmaAddress s root hue mem b = some pa) :
    pa % 8 = 0 ∧ pa % 4096 + 8 ≤ 4096 ∧ s.owner (pa / 4096) = some hue := by
  simp only [dmaAddress] at ok
  generalize walkOneStagePageTrace _ _ _ _ = walk at ok
  split at ok
  · cases ok
  · split at ok
    · rename_i guard
      cases ok
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp guard).2
    · cases ok

/-- Every observable payload access is in an owned frame; all other words
are framed, including reserved page tables. The list may contain arbitrary
addresses, lengths, data, and read/write interleavings. -/
theorem iommu_confines_device_dma_to_hue_frames (s : IommuState) (id : StreamId)
    (gen : GenLeaseId) (root : GStageRoot) (hue : BankHue) (mem : PhysMem)
    (beats : List DmaBeat) (bound : s.streamTable id = some (root, hue, gen)) :
    (∀ a ∈ (iommuDma s id gen mem beats).accesses,
      a.pa % 8 = 0 ∧ a.pa % 4096 + 8 ≤ 4096 ∧ s.owner (a.pa / 4096) = some hue) ∧
    ∀ pa, s.owner (pa / 4096) ≠ some hue → (iommuDma s id gen mem beats).mem pa = mem pa := by
  simp only [iommuDma, bound, ↓reduceIte]
  induction beats generalizing mem with
  | nil => exact ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  | cons b bs ih =>
    rw [dmaTransfers_cons]
    split
    · exact ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
    · rename_i addr ok
      have target := dmaAddress_sound s root hue mem b addr ok
      let after := if b.store.isSome then writeMem mem addr (match b.store with | some v => v | none => mem addr) else mem
      obtain ⟨trace, frame⟩ := ih after
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact target
        · exact trace a tail
      · intro pa outside
        have ne : pa ≠ addr := fun e => outside (e.symm ▸ target.2.2)
        exact (frame pa outside).trans (by unfold after; split <;> simp [writeMem, ne])

structure PlatformState where
  smp : SmpState := {}
  iommu : IommuState := {}

@[expose] def PlatformState.rememberHartWalk (p : PlatformState) (hart va : Nat)
    (result : Option (Nat × PageTranslation)) : PlatformState :=
  let s := p.smp
  if ok : hart < s.numHarts then
    let h : Fin s.numHarts := ⟨hart,ok⟩
    let a := s.hart h
    match result with
    | some (_,pt) =>
      if s.canWalk hart then
        let tlb := fun asid vmid => if asid = s.asid ∧ vmid = s.vmid then
          (va / 4096, some pt) :: a.tlb asid vmid else a.tlb asid vmid
        { p with smp := s.setHart h { a with tlb } }
      else p
    | none => p
  else p

/-- Destructive reclamation consumes the publication. DMA policy and frame
tags are withdrawn, and generations survive so old fences cannot be replayed. -/
@[expose] def platformRevoke (F : KernelFeatures) (p : PlatformState) : Option PlatformState :=
  if (!F.smp || p.smp.canRecycle) && (!F.iommu || p.iommu.drained) then
    some { smp := { p.smp with pending := false }
           iommu := { p.iommu with
             owner := fun _ => none
             port := fun i => { p.iommu.port i with policy := none } } }
  else none

inductive PlatformAction where
  | enqueue (hart : Nat) (thread : ThreadId)
  | deschedule (hart : Nat)
  | reenter (hart : Nat)
  | publish
  | ack (hart gen : Nat)
  | steward (id : StreamId) (op : StewardAction)
  | dma (id : StreamId) (generation : GenLeaseId) (beats : List DmaBeat)

inductive PlatformEvent where
  | scheduled (hart : Nat) (thread : Option ThreadId)
  | published (epoch : Nat)
  | flushed (hart epoch : Nat)
  | lease (id : StreamId) (generation : GenLeaseId)
  | dma (id : StreamId) (accesses : List DmaAccess) (fault : Bool)
  deriving Repr

@[expose] def stepPlatform (F : KernelFeatures) (p : PlatformState) (mem : PhysMem) :
    PlatformAction → Option (PlatformState × PhysMem × PlatformEvent)
  | .publish =>
    if F.smp then (publishInvalidation p.smp).map fun s =>
      ({ p with smp := s }, mem, .published s.generation)
    else none
  | .ack id g =>
    if ok : F.smp ∧ id < p.smp.numHarts then
      (ackIpi p.smp ⟨id,ok.2⟩ g).map fun s => ({ p with smp := s }, mem, .flushed id g)
    else none
  | .enqueue id t =>
    if ok : F.smp ∧ id < p.smp.numHarts then
      let i : Fin p.smp.numHarts := ⟨id,ok.2⟩
      (enqueueHart p.smp i t).map fun s => ({ p with smp := s }, mem, .scheduled id (p.smp.hart i).current)
    else none
  | .deschedule id =>
    if ok : F.smp ∧ id < p.smp.numHarts then
      some ({ p with smp := descheduleHart p.smp ⟨id,ok.2⟩ }, mem, .scheduled id none)
    else none
  | .reenter id =>
    if ok : F.smp ∧ id < p.smp.numHarts then
      let i : Fin p.smp.numHarts := ⟨id,ok.2⟩
      (reenterHart p.smp i).map fun s =>
        ({ p with smp := s }, mem, .scheduled id (p.smp.hart i).runqueue.head?)
    else none
  | .steward id op =>
    if F.iommu then (stepSteward p.iommu id op).map fun (d, g) =>
      ({ p with iommu := d }, mem, .lease id g)
    else none
  | .dma id g beats =>
    if F.iommu then
      let r := iommuDma p.iommu id g mem beats
      some (p, r.mem, .dma id r.accesses r.fault)
    else none

/-- The local invalidation cannot spare a different address-space tag. -/
theorem ackIpi_flushes_all_tags (s : SmpState) (h : Fin s.numHarts)
    (active : s.pending = true) :
    ackIpi s h s.generation = some (s.setHart h ((s.hart h).flush s.generation)) ∧
    ∀ asid vmid, ((s.setHart h ((s.hart h).flush s.generation)).hart h).tlb asid vmid = [] := by
  simp [ackIpi, active, SmpState.setHart, HartState.flush]

theorem enqueueHart_fresh (s : SmpState) (h : Fin s.numHarts) (t : ThreadId)
    (ok : (enqueueHart s h t).isSome = true) :
    ∀ j, (s.hart j).current ≠ some t ∧ t ∉ (s.hart j).runqueue := by
  unfold enqueueHart at ok
  split at ok
  · cases ok
  · rename_i free
    have all := (anyFin_eq_false_iff _).mp (Bool.eq_false_iff.mpr free)
    simpa using all

/-- The concrete reclamation gate used by untyped revocation. Cancellation
without a matching hardware drain does not satisfy the second conjunct. -/
theorem platformRevoke_iff (F : KernelFeatures) (p : PlatformState) :
    (platformRevoke F p).isSome = true ↔
      (F.smp = true → p.smp.pending = true ∧
        ∀ h, (p.smp.hart h).current = none ∨ (p.smp.hart h).seen = p.smp.generation) ∧
      (F.iommu = true → ∀ i, (p.iommu.port i).lease.isReleased = true) := by
  have drained : p.iommu.drained = true ↔ ∀ i, (p.iommu.port i).lease.isReleased = true := by
    rw [IommuState.drained, Bool.not_eq_true', anyFin_eq_false_iff]
    simp
  cases hs : F.smp <;> cases hd : F.iommu <;>
    simp [platformRevoke, hs, hd, canRecycle_iff, drained]

theorem platformRevoke_no_replay (F : KernelFeatures) (p q : PlatformState)
    (smp : F.smp = true) (done : platformRevoke F p = some q) :
    platformRevoke F q = none := by
  unfold platformRevoke at done
  split at done
  · cases done
    simp [platformRevoke, smp, SmpState.canRecycle]
  · cases done

/-- For arbitrary streams and generations, not even a partial DMA burst
changes the page-table memory available to *any* device walker. -/
theorem iommu_tableMem_invariant (s : IommuState) (id gen : Nat)
    (mem : PhysMem) (beats : List DmaBeat) :
    s.tableMem (iommuDma s id gen mem beats).mem = s.tableMem mem := by
  by_cases active : ∃ root hue, s.streamTable id = some (root, hue, gen)
  · obtain ⟨root, hue, bound⟩ := active
    have frame := (iommu_confines_device_dma_to_hue_frames s id gen root hue mem beats bound).2
    funext a
    unfold IommuState.tableMem
    cases h : s.owner (a / 4096) with
    | none => exact frame a (by simp [h])
    | some => rfl
  · rw [iommu_unmapped_or_revoked_stream_faults_before_ram s id gen mem beats
          (fun root hue h => active ⟨root,hue,h⟩)]

/-- CPU page tables and DMA use the same RAM. For any pair of radix
architectures whose physical PTE spans are reserved, the complete walk
(result and accessed addresses) survives a hostile DMA burst unchanged. -/
theorem iommu_preserves_cpu_walk (s : IommuState) (id gen : Nat)
    (vs g : RadixWalkSpec) (vsRoot gRoot vpn : Nat) (mem : PhysMem) (beats : List DmaBeat)
    (reserved : ∀ a, pteFootprint vs g vsRoot gRoot mem a → s.owner (a / 4096) = none) :
    walkTwoStagePageTrace vs g vsRoot gRoot (iommuDma s id gen mem beats).mem vpn =
      walkTwoStagePageTrace vs g vsRoot gRoot mem vpn := by
  unfold iommuDma
  split
  · rename_i root hue generation _
    split
    · induction beats generalizing mem with
      | nil => rfl
      | cons b bs ih =>
        rw [dmaTransfers_cons]
        split
        · rfl
        · rename_i addr ok
          have tag := (dmaAddress_sound s root hue mem b addr ok).2.2
          have clear : ¬ pteFootprint vs g vsRoot gRoot mem addr :=
            fun h => by have bad := reserved addr h; rw [tag] at bad; cases bad
          dsimp only
          split
          · exact (ih _ fun a h => reserved a
              ((pteFootprint_writeMem_non_pte vs g vsRoot gRoot mem addr _ clear a).mp h)).trans
                (walkTwoStagePageTrace_writeMem_non_pte vs g vsRoot gRoot mem addr _ clear vpn)
          · exact ih mem reserved
    · rfl
  · rfl

/-- Exercise a two-hart barrier with stale cached translations, deferred
re-entry, and a stale IPI from the preceding generation. -/
theorem deferred_shootdown_regression :
    let f : KernelFeatures := ⟨true,true,true,true,true⟩
    let p : PlatformState := { smp := { numHarts := 2, hart := fun i =>
      { current := some i.val, tlb := fun _ _ => [(3, some ⟨4096,true,true,false⟩)] } } }
    (do
      let (q,m,_) ← stepPlatform f p sampleTwoStageMem .publish
      let (a,m,_) ← stepPlatform f q m (.ack 0 1)
      let (b,m,_) ← stepPlatform f a m (.deschedule 1)
      let r ← platformRevoke f b
      let (c,_,_) ← stepPlatform f r m (.reenter 1)
      return ((stepPlatform f q m (.ack 1 0)).isNone, (platformRevoke f a).isNone,
        (platformRevoke f r).isNone, r.smp.canWalk 1, c.smp.canWalk 1,
        (if h : 1 < c.smp.numHarts then (c.smp.hart ⟨1,h⟩).tlb 9 7 else [(4,none)]))) =
      some (true,true,true,false,true,[]) := by rfl

/-- Interleave two legitimate operations with a wrong-hue store. The valid
prefix commits, the out-of-hue frame and suffix remain untouched. -/
theorem rogue_dma_burst_regression :
    let io : IommuState := {
      numPorts := 1
      port := fun _ => { policy := some (0x10000, 7), state := .inFlight 5 }
      owner := fun i => if i = 0x30 then some 7 else if i = 0x31 then some 8 else none }
    let r := iommuDma io 0 5 sampleTwoStageMem
      [⟨0x30008,some 42⟩, ⟨0x30008,none⟩, ⟨0x31008,some 99⟩, ⟨0x30008,some 101⟩]
    r.fault = true ∧ r.accesses = [⟨0x30008,true,42⟩, ⟨0x30008,false,42⟩] ∧
      r.mem 0x30008 = 42 ∧ r.mem 0x31008 = 0xcafebabe ∧
      (iommuDma io 0 4 sampleTwoStageMem [⟨0x30008,none⟩]).fault = true ∧
      (iommuDma io 0 5 sampleTwoStageMem [⟨0x30fff,some 1⟩]).fault = true := by decide

theorem cancellation_pins_until_matching_fence_regression :
    let f : KernelFeatures := ⟨false,false,false,true,false⟩
    let io : IommuState := { numPorts := 1, port := fun _ =>
      { policy := some (0x10000,7), state := .idle 5 } }
    (do
      let (a,gen) ← stepSteward io 0 .acquire
      let (b,_) ← stepSteward a 0 (.cancel gen)
      let (c,gen') ← stepSteward b 0 (.drainFence gen)
      let (d,_) ← stepSteward c 0 .acquire
      return (a.streamTable 0, b.streamTable 0, (platformRevoke f { iommu := b }).isNone,
        (stepSteward b 0 (.drainFence 4)).isNone, (platformRevoke f { iommu := c }).isSome,
        gen', d.streamTable 0, (stepSteward d 0 (.cancel gen)).isNone)) =
        some (some (0x10000,7,5), none, true,true,true,6,some (0x10000,7,6),true) := by rfl

/-- Local ownership includes the runnable queue and the dispatched thread.
It therefore survives rotation even when one hart defers a shootdown. -/
@[expose] def HartState.owns (a : HartState) (t : ThreadId) : Prop :=
  a.current = some t ∨ t ∈ a.runqueue

@[expose] def SmpState.separated (s : SmpState) : Prop :=
  ∀ i j, i ≠ j → ∀ t, (s.hart i).owns t → ¬ (s.hart j).owns t

theorem SmpState.separated.set (s : SmpState) (sep : s.separated)
    (h : Fin s.numHarts) (v : HartState)
    (safe : ∀ t, v.owns t → (s.hart h).owns t ∨ ∀ j, ¬ (s.hart j).owns t) :
    (s.setHart h v).separated := by
  intro i j ne t hi hj
  by_cases ih : i = h
  · subst i
    rw [setHart_frames_other_harts s h _ v (Ne.symm ne)] at hj
    change (if h = h then v else s.hart h).owns t at hi
    rw [ite_eq_left rfl] at hi
    exact (safe t hi).elim (fun x => sep h j ne t x hj) (fun fresh => fresh j hj)
  rw [setHart_frames_other_harts s h _ v ih] at hi
  by_cases jh : j = h
  · subst j
    change (if h = h then v else s.hart h).owns t at hj
    rw [ite_eq_left rfl] at hj
    exact (safe t hj).elim (sep i h ne t hi) (fun fresh => fresh i hi)
  rw [setHart_frames_other_harts s h _ v jh] at hj
  exact sep i j ne t hi hj

theorem stepPlatform_preserves_separation (F : KernelFeatures) (p q : PlatformState)
    (mem mem' : PhysMem) (a : PlatformAction) (e : PlatformEvent)
    (sep : p.smp.separated) (run : stepPlatform F p mem a = some (q,mem',e)) :
    q.smp.separated := by
  cases a <;> rw [stepPlatform] at run <;> split at run <;> try cases run
  case publish.isTrue =>
    unfold publishInvalidation at run
    split at run <;> cases run
    exact sep
  case ack.isTrue =>
    unfold ackIpi at run
    split at run <;> cases run
    apply SmpState.separated.set p.smp sep; exact (fun _ h => Or.inl h)
  case enqueue.isTrue =>
    dsimp only at run
    unfold enqueueHart at run
    split at run
    · cases run
    · rename_i free
      cases run
      have all := (anyFin_eq_false_iff _).mp (Bool.eq_false_iff.mpr free)
      apply SmpState.separated.set p.smp sep
      intro t owns
      simp only [HartState.owns, List.mem_append, List.mem_singleton] at owns
      rcases owns with now | old | rfl
      · exact Or.inl (Or.inl now)
      · exact Or.inl (Or.inr old)
      · right
        simpa [HartState.owns] using all
  case deschedule.isTrue =>
    apply SmpState.separated.set p.smp sep
    intro t owns
    left
    simpa [HartState.owns, or_comm] using owns
  case reenter.isTrue =>
    dsimp only at run
    unfold reenterHart at run
    dsimp only at run
    split at run
    · rename_i _ _ _ waiting
      cases run
      apply SmpState.separated.set p.smp sep
      intro t owns
      left
      right
      simpa [HartState.owns, waiting, eq_comm] using owns
    · cases run
    · cases run
  case steward.isTrue =>
    cases hs : stepSteward _ _ _ <;> rw [hs] at run <;> cases run
    exact sep
  case dma.isTrue => exact sep

theorem two_harts_separated :
    ({ numHarts := 2, hart := fun i => { current := some i.val } } : SmpState).separated := by
  intro i j ne t
  simp only [HartState.owns, Option.some.injEq, List.not_mem_nil, or_false]
  exact fun hi hj => ne (Fin.ext (hi.trans hj.symm))

theorem rememberHartWalk_separated (p : PlatformState) (hart va : Nat)
    (result : Option (Nat × PageTranslation)) (sep : p.smp.separated) :
    (p.rememberHartWalk hart va result).smp.separated := by
  unfold PlatformState.rememberHartWalk
  dsimp only
  split
  · split
    · split
      · apply SmpState.separated.set p.smp sep
        exact fun _ h => Or.inl h
      · exact sep
    · exact sep
  · exact sep

theorem platformRevoke_separated (F : KernelFeatures) (p q : PlatformState)
    (sep : p.smp.separated) (ok : platformRevoke F p = some q) : q.smp.separated := by
  unfold platformRevoke at ok
  split at ok <;> cases ok
  exact sep

/-- Synchronous rendezvous on the boot hart. A sender blocked on a reply
leaves the runnable set, while the receiver may not already own a CPU slot. -/
@[expose] def SmpState.handoff (s : SmpState) (fromThread toThread : ThreadId) :
    Option SmpState :=
  if ok : 0 < s.numHarts then
    let h : Fin s.numHarts := ⟨0,ok⟩
    if s.canWalk 0 && (s.hart h).current == some fromThread && !s.occupied toThread then
      some (s.setHart h { s.hart h with current := some toThread })
    else none
  else none

theorem handoff_separated (s next : SmpState) (fromThread toThread : ThreadId)
    (sep : s.separated) (ok : s.handoff fromThread toThread = some next) :
    next.separated := by
  unfold SmpState.handoff at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i good
      cases ok
      have fresh := (Bool.and_eq_true_iff.mp good).2
      rw [Bool.not_eq_true', SmpState.occupied, anyFin_eq_false_iff] at fresh
      apply SmpState.separated.set s sep
      intro t owns
      rcases owns with now | old
      · cases now
        right
        simpa [HartState.owns] using fresh
      · exact Or.inl (Or.inr old)
    · cases ok
  · cases ok

/-- Cancelling a live DMA lease immediately closes its translation port to
*every* generation, but the frame stays pinned until hardware drain. -/
theorem cancelSteward_denies_and_pins (s next : IommuState) (id gen issued : Nat)
    (cancel : stepSteward s id (.cancel gen) = some (next,issued)) :
    next.streamTable id = none ∧ next.drained = false ∧
      ∀ attempt mem beats, iommuDma next id attempt mem beats = ⟨mem,[],true⟩ := by
  unfold stepSteward at cancel
  split at cancel
  · rename_i ok
    let i : Fin s.numPorts := ⟨id,ok⟩
    cases hs : (s.port ⟨id,ok⟩).state with
    | idle | canceling =>
      simp [DmaPort.lease, GenLeaseSlot.cancel, hs] at cancel
    | inFlight g =>
      simp only [DmaPort.lease, GenLeaseSlot.cancel, hs, ↓reduceIte] at cancel
      split at cancel
      · cases cancel
        constructor
        · simp [IommuState.streamTable, ok]
          cases (s.port ⟨id,ok⟩).policy <;> rfl
        constructor
        · apply Bool.eq_false_iff.mpr
          intro released
          rw [IommuState.drained, Bool.not_eq_true', anyFin_eq_false_iff] at released
          have impossible := released i
          simp [i, DmaPort.lease, GenLeaseSlot.isReleased] at impossible
        · intro attempt mem beats
          simp [iommuDma, IommuState.streamTable, ok]
          cases (s.port ⟨id,ok⟩).policy <;> rfl
      · cases cancel
  · cases cancel

end Aul4
