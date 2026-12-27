module
public import Aurora.Core.SpatialVCGen
public import Aurora.Core.BunchedUmem
public import Aurora.OS.Kernel.CapSpace
public import Aul4.Translation.Sv39ArchAndFixtures

public section
namespace Aurora.Tactic.SymWp
open Aurora.Core
open Aul4

/-- A load in the region fills the TLB entry for every SV39 alias,
including a cached fault. Its value comes from the actual VS/G walk.
-/
theorem sv39_alias_entry (a b : BitVec 64) (vs g : Nat) (mem : PhysMem)
    (ops : List RegionOp) (hit : RegionOp.load a.toNat ∈ ops)
    (same : a.toNat / 4096 = b.toNat / 4096) :
    lookupTlbLut (b.toNat / 4096) (buildHoistedTlbLut sv39Spec sv39x4Spec vs g mem ops) =
      some (walkTwoStagePageTrace sv39Spec sv39x4Spec vs g mem (a.toNat / 4096)).1 := by
  have entry := lookupTlbLut_build_mem sv39Spec sv39x4Spec vs g mem ops (a.toNat / 4096)
    (touchedVpns_contains_load _ _ _ hit)
  rw [sv39_dataPolicy] at entry
  rw [← same]
  exact entry

/-! ## Capability attenuation -/

open Aurora.Core.Syntax Aurora.Core.Umem Aurora.OS

/-- Mask precisely the rights tested by `Term.specCapCheck`. -/
@[expose] def attenuate (c : CapVal) (mask : UInt8) : CapVal :=
  {c with rightsBits := u8And c.rightsBits mask}

/-- Every request passing the attenuated handle passes both the
original handle and the mask, even for a multi-bit request. -/
theorem attenuate_rights (c : CapVal) (mask req : UInt8)
    (h : u8And (attenuate c mask).rightsBits req = req) :
    u8And c.rightsBits req = req ∧ u8And mask req = req := by
  simp only [attenuate, u8And_native] at h ⊢
  constructor
  · calc
      _ = c.rightsBits &&& (c.rightsBits &&& mask &&& req) := congrArg (fun v : UInt8 => c.rightsBits &&& v) h.symm
      _ = req := by rw [← UInt8.and_assoc, ← UInt8.and_assoc, UInt8.and_self, h]
  · calc
      _ = mask &&& (c.rightsBits &&& mask &&& req) := congrArg (fun v : UInt8 => mask &&& v) h.symm
      _ = req := by
        rw [← UInt8.and_assoc, UInt8.and_comm mask (c.rightsBits &&& mask), UInt8.and_assoc c.rightsBits, UInt8.and_self, h]

/-- Repeating a mask has no effect. Node identity, bank and the exact
guard representation survive, including leading zero nibbles. -/
theorem attenuate_sound (c : CapVal) (mask : UInt8) :
    attenuate (attenuate c mask) mask = attenuate c mask ∧
    (attenuate c mask).nodeId = c.nodeId ∧ (attenuate c mask).bankId = c.bankId ∧
    (attenuate c mask).guardBits = c.guardBits ∧ (attenuate c mask).guardLen = c.guardLen ∧
    ∀ req, u8And (attenuate c mask).rightsBits req = req →
      u8And c.rightsBits req = req ∧ u8And mask req = req := by
  have rights := attenuate_rights c mask
  simp only [attenuate,u8And_native,UInt8.and_assoc,UInt8.and_self,true_and] at rights ⊢
  exact rights

/-- A handle that names the guard of a kernel node continues to consume
exactly that node's prefix on every address, on misses as well as hits. -/
theorem attenuate_node (c : CapVal) (mask : UInt8) (n : CapNode16)
    (matchesNode : guardBitsToNibs c.guardBits c.guardLen = n.guardPrefix) (addr : NibPath) :
    stripGuardPrefix (guardBitsToNibs (attenuate c mask).guardBits (attenuate c mask).guardLen)
      addr = stripGuardPrefix n.guardPrefix addr := by
  obtain ⟨_,_,_,bits,len,_⟩ := attenuate_sound c mask
  rw [bits, len, matchesNode]

end Aurora.Tactic.SymWp

namespace Aurora.Tactic.SymWpClients
open Aurora.Tactic.SymWp
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem Aurora.OS Aul4

/-- Two six-bit shifts and a single page shift must select the same VPN. -/
theorem page_alias (a b : BitVec 64) (same : (a >>> 6) >>> 6 = b >>> 12) :
    a.toNat / 2 ^ sv39Spec.pageOffsetBits = b.toNat / 2 ^ sv39Spec.pageOffsetBits := by
  have eq : a >>> 12 = b >>> 12 := by
    apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ushiftRight, ← Nat.shiftRight_add] at h ⊢
    exact h
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  exact h

/-- A load filling the VS/G-stage table cannot authorize a store through
an alias of its read-only leaf, even with unrelated entries in the LUT. -/
theorem alias_store_denied (a b : BitVec 64) (vs g : Nat) (mem : PhysMem)
    (ops tail : List RegionOp) (loads : List UInt64) (word : UInt64) (pt : PageTranslation)
    (hit : RegionOp.load a.toNat ∈ ops) (same : (a >>> 6) >>> 6 = b >>> 12)
    (walk : (walkTwoStagePageTrace sv39Spec sv39x4Spec vs g mem (a.toNat / 4096)).1 = some pt)
    (ro : pt.permW = false) :
    execHoistedTlb sv39Spec (buildHoistedTlbLut sv39Spec sv39x4Spec vs g mem ops)
      mem loads (.store b.toNat word :: tail) = none := by
  have entry := sv39_alias_entry a b vs g mem ops hit (page_alias a b same)
  rw [walk] at entry
  rw [execHoistedTlb]
  simp only [show 2 ^ sv39Spec.pageOffsetBits = 4096 by rfl, entry, ro, Bool.false_eq_true,
    ↓reduceIte]

/-- Instantiate both the ownership and interruption clauses of ipcContract.
The new lease uses the checked register generation. -/
theorem interrupt_fields (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1) :
    ipcResultOwn c g s w = ipcOwn g.toNat ∧
    IpcSpec c g true s (.ok 2 (dmaStop (ipcInterrupted s))) ipcReadObs ∧
    leaseAt (dmaStop (ipcInterrupted s)) 0 true = ⟨true, .canceling g.toNat⟩ ∧
    (dmaStop (ipcInterrupted s)).mem = s.mem ∧
    (dmaStop (ipcInterrupted s)).meter = s.meter - 1 := by
  have live : s.regs 0 = g ∧ s.regs 1 = 1 := ⟨gen, ready⟩
  rw [ipcResultOwn, ite_eq_left yes, ite_eq_left live, IpcSpec, ite_eq_left yes, ite_eq_left live]
  subst g
  exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Compose the two IPC postconditions. After an interrupt a retry can
neither acquire another lease nor even read the payload. -/
theorem retry_fields (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (first retry : Outcome (BitVec 64)) (readObs retryObs : Obs)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1)
    (interrupt : IpcSpec c g true s first readObs)
    (again : IpcSpec c g false (resultState first) retry retryObs) :
    let stopped := resultState first
    leaseAt stopped 0 true = ⟨true,.canceling g.toNat⟩ ∧ stopped.mem = s.mem ∧
      stopped.meter = s.meter - 1 ∧ readObs = ipcReadObs ∧
      retry = .ok 0#64 stopped ∧ retryObs = .empty ∧ ipcResultOwn c g stopped w = w := by
  have live : s.regs 0 = g ∧ s.regs 1 = 1 := ⟨gen,ready⟩
  rw [IpcSpec,ite_eq_left yes,ite_eq_left live,ite_eq_left rfl] at interrupt
  obtain ⟨rfl, rfl⟩ := interrupt
  dsimp only [resultState] at again ⊢
  have closed : ¬ ((dmaStop (ipcInterrupted s)).regs 0 = g ∧
      (dmaStop (ipcInterrupted s)).regs 1 = 1) :=
    fun h => (by decide : (2#64) ≠ 1) h.2
  rw [IpcSpec,ite_eq_left yes,ite_eq_right closed] at again
  obtain ⟨_,_,lease,mem,cost⟩ := interrupt_fields c g s w yes gen ready
  refine ⟨lease,mem,cost,rfl,again.1,again.2,?_⟩
  rw [ipcResultOwn,ite_eq_left yes,ite_eq_right closed]

theorem stale_keeps_ownership (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (stale : s.regs 0 ≠ g) : ipcResultOwn c g s w = w := by
  unfold ipcResultOwn
  split
  · apply ite_eq_right
    exact fun h => stale h.1
  · rfl

/-- A successful check against an extended guard also passes the original
guard, leaving all extra nibbles for subsequent capability traversal. -/
theorem attenuated_guard (n : CapNode16) (addr : BitVec 64) (extra rest : NibPath)
    (accept : stripGuardPrefix (n.guardPrefix ++ extra) (guardBitsToNibs addr.toNat 16) = some rest) :
    stripGuardPrefix n.guardPrefix (guardBitsToNibs addr.toNat 16) = some (extra ++ rest) := by
  rw [stripGuardNibs_eq_some_imp _ _ _ accept, List.append_assoc]
  exact stripGuardNibs_append_self _ _

/-- Interruption reads exactly one word and turns the queued slot into
DMA escrow. The caller may supply any disjoint physical frame. -/
theorem interrupt_post (c : CapVal) (g : BitVec 64) (s : MachineState)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1)
    (meter : 2 ≤ s.meter) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem (ipcEnv c g true) .nil st (interruptibleIpcTransferTerm g.toNat))
      (fun first obs u =>
        first = .ok 2#64 (dmaStop (ipcInterrupted s)) ∧ obs = ipcReadObs ∧
        u = ipcOwn g.toNat ∧ leaseAt (resultState first) 0 true = ⟨true,.canceling g.toNat⟩ ∧
        (resultState first).mem = s.mem ∧ (resultState first).meter = s.meter - 1)
      s (ipcQueued g.toNat) := by
  intro f z split real
  obtain ⟨post,hi,total,hz,hr⟩ := ipc_frame c g true s (fun _ => ⟨rfl,meter⟩) split real
  obtain ⟨own,_,lease,mem,cost⟩ := interrupt_fields c g s (ipcQueued g.toNat) yes gen ready
  rw [own] at hz
  rw [IpcSpec,ite_eq_left yes,ite_eq_left ⟨gen,ready⟩,ite_eq_left rfl] at post
  refine ⟨ipcOwn g.toNat,total,hz,hr,hi,post.1,post.2,rfl,?_⟩
  change leaseAt (resultState (ipcRun c g true s).1) 0 true = _ ∧
    (resultState (ipcRun c g true s).1).mem = _ ∧ (resultState (ipcRun c g true s).1).meter = _
  rw [post.1]
  exact ⟨lease,mem,cost⟩

/-- Run the retry from the returned state and ownership. Even a caller
that keeps the same generation observes no second load or meter charge. -/
theorem interrupt_retry (c : CapVal) (g : BitVec 64) (s : MachineState)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1)
    (meter : 2 ≤ s.meter) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem (ipcEnv c g true) .nil st (interruptibleIpcTransferTerm g.toNat))
      (fun first obs u =>
        let stopped := resultState first
        first = .ok 2#64 (dmaStop (ipcInterrupted s)) ∧ obs = ipcReadObs ∧
        u = ipcOwn g.toNat ∧ leaseAt stopped 0 true = ⟨true,.canceling g.toNat⟩ ∧
        LocalWP concreteUmemHeapModel
          (fun st => evalSem (ipcEnv c g false) .nil st (interruptibleIpcTransferTerm g.toNat))
          (fun retry trace v => retry = .ok 0#64 stopped ∧ trace = .empty ∧ v = u) stopped u)
      s (ipcQueued g.toNat) := by
  intro f z split real
  obtain ⟨u,t,hu,ht,hi,first,read,own,lease,_,_⟩ :=
    interrupt_post c g s yes gen ready meter f z split real
  refine ⟨u,t,hu,ht,hi,first,read,own,lease,?_⟩
  dsimp only
  rw [first]
  let stopped := dmaStop (ipcInterrupted s)
  intro frame total split' real'
  have closed : ¬ (ipcAllow c = true ∧ stopped.regs 0 = g ∧ stopped.regs 1 = 1) :=
    fun h => (by decide : (2#64) ≠ 1) h.2.2
  obtain ⟨v,t',hv,ht',hi',same,again⟩ :=
    ipc_refusal_wp c g false stopped closed u frame total split' real'
  have interrupted := (interrupt_fields c g s u yes gen ready).2.1
  obtain ⟨_,_,_,_,out,trace,_⟩ := retry_fields c g s u _ _ _ _ yes gen ready interrupted again
  exact ⟨v,t',hv,ht',hi',out,trace,same⟩

theorem attenuated_ipc_allow (c : CapVal) (mask : UInt8)
    (ok : ipcAllow (attenuate c mask) = true) :
    ipcAllow c = true ∧ u8And mask 3 = 3 := by
  rw [ipcAllow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨rights,bound⟩ := attenuate_rights c mask 3 ok.2
  rw [ipcAllow,Bool.and_eq_true,decide_eq_true_eq]
  simp only [attenuate] at ok
  exact ⟨⟨ok.1,rights⟩,bound⟩

/-- Apply the nested triple to both physical heaps. The second frame
split and realization come from the first run, including its DMA token. -/
theorem retry_realized (c : CapVal) (mask : UInt8) (g : BitVec 64) (s : MachineState)
    (yes : ipcAllow (attenuate c mask) = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1)
    (meter : 2 ≤ s.meter) :
    let first := ipcRun (attenuate c mask) g true s
    let stopped := resultState first.1
    ipcAllow c = true ∧ u8And mask 3 = 3 ∧
    first = (.ok 2 (dmaStop (ipcInterrupted s)),ipcReadObs) ∧
    ipcRun (attenuate c mask) g false stopped = (.ok 0 stopped,.empty) ∧
    ∃ total, viewOp (ipcOwn g.toNat) ipcFrame = some total ∧
      concreteUmemHeapModel.realizes stopped total := by
  intro first stopped
  obtain ⟨w,t,split,real,_,out,obs,own,_,retry⟩ :=
    interrupt_retry _ g s yes gen ready meter ipcFrame _ (ipc_queued_split _)
      (ipc_queued_realized s _ (congrArg BitVec.toNat gen) ready)
  obtain ⟨v,z,join,live,_,again,trace,same⟩ := retry ipcFrame t split real
  obtain ⟨orig,bound⟩ := attenuated_ipc_allow c mask yes
  refine ⟨orig,bound,Prod.ext out obs,Prod.ext again trace,z,?_,?_⟩
  · rw [same,own] at join
    exact join
  · rw [again] at live
    exact live

/-- An actual read-only VS leaf backed by a writable G-stage leaf. -/
@[expose] def aliasMem : PhysMem := fun addr =>
  if addr = 0x22000 then
    DecodedPte.encode { valid := true, permR := true, permW := false, permX := false, ppn := 0x30 }
  else sampleTwoStageMem addr

@[expose] def aliasCheck : Bool :=
  let mem := aliasMem
  let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 mem [.load 8]
  (execHoistedTlb sv39Spec lut mem [] [.load 8]).isSome &&
    (execHoistedTlb sv39Spec lut mem [] [.store 16 37]).isNone

theorem alias_check_passes : aliasCheck = true := by
  have denied := alias_store_denied 8 16 0x20000 0x10000 aliasMem [.load 8] [] [] 37
    ⟨0x30000,true,false,false⟩ (.head _) rfl (by decide) rfl
  unfold aliasCheck
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨by decide,congrArg Option.isNone denied⟩

@[expose] def interruptCheck : Bool :=
  let cap := attenuate ⟨1,0,255,7,1⟩ 3
  match ipcRun cap 0 true ipcInitial with
  | (.ok code stopped,read) =>
    match ipcRun cap 0 false stopped with
    | (.ok retry t,obs) =>
      code == 2 && stopped.regs 1 == 2 && stopped.meter == 1 && decide (read = ipcReadObs) &&
      retry == 0 && decide (obs = .empty) && t.meter == 1 && t.mem 0 8 == 50 && t.regs 1 == 2 &&
      !(ipcAllow (attenuate cap 1))
    | _ => false
  | _ => false

theorem interrupt_check_passes : interruptCheck = true := by
  have h := retry_realized ⟨1,0,255,7,1⟩ 3 0 ipcInitial rfl rfl rfl (by decide)
  have retry := h.2.2.2.1
  rw [h.2.2.1] at retry
  unfold interruptCheck
  dsimp only
  rw [h.2.2.1]
  change ipcRun _ _ _ (dmaStop (ipcInterrupted ipcInitial)) = _ at retry
  simp only [retry]
  rfl

end Aurora.Tactic.SymWpClients
