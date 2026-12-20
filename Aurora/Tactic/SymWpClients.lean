module
public meta import Lean
public import Aurora.Tactic.SymWp
public import Aurora.Core.SpatialVCGen
public import Aurora.Core.BunchedUmem
public import Aurora.OS.Kernel
public import Aul4.Translation

public section
namespace Aurora.Tactic.SymWpClients
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem Aurora.OS Aul4

/-- Two six-bit shifts and a single page shift must select the same VPN. -/
theorem page_alias (a b : BitVec 64) (same : (a >>> 6) >>> 6 = b >>> 12) :
    a.toNat / 4096 = b.toNat / 4096 := by
  have eq : a >>> 12 = b >>> 12 := by
    aurora_checked aurora_grind_bv replay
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
  have entry := lookupTlbLut_build_mem sv39Spec sv39x4Spec vs g mem ops (a.toNat / 4096)
    (touchedVpns_contains_load _ _ _ hit)
  rw [sv39_dataPolicy, walk, page_alias a b same] at entry
  rw [execHoistedTlb]
  simp only [show 2 ^ sv39Spec.pageOffsetBits = 4096 by rfl, entry, ro, Bool.false_eq_true,
    ↓reduceIte]

/-- Instantiate both the ownership and interruption clauses of ipcContract.
The new lease uses the checked register generation. -/
theorem interrupt_post (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1) :
    ipcResultOwn c g s w = ipcOwn g.toNat ∧
    IpcSpec c g true s (.ok 2 (dmaStop (ipcInterrupted s))) ipcReadObs ∧
    leaseAt (dmaStop (ipcInterrupted s)) 0 true = ⟨true, .canceling g.toNat⟩ ∧
    (dmaStop (ipcInterrupted s)).mem = s.mem ∧
    (dmaStop (ipcInterrupted s)).meter = s.meter - 1 := by
  have live : s.regs 0 = g ∧ s.regs 1 = 1 := ⟨gen, ready⟩
  rw [ipcResultOwn, ite_eq_left yes, ite_eq_left live, IpcSpec, ite_eq_left yes, ite_eq_left live]
  subst g
  aurora_spatial_vc [ipcInterrupted, dmaStop, ite_true]

/-- Compose the two IPC postconditions. After an interrupt a retry can
neither acquire another lease nor even read the payload. -/
theorem interrupt_retry (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (first retry : Outcome (BitVec 64)) (readObs retryObs : Obs)
    (yes : ipcAllow c = true) (gen : s.regs 0 = g) (ready : s.regs 1 = 1)
    (interrupt : IpcSpec c g true s first readObs)
    (again : IpcSpec c g false (resultState first) retry retryObs) :
    let stopped := resultState first
    leaseAt stopped 0 true = ⟨true,.canceling g.toNat⟩ ∧ stopped.mem = s.mem ∧
      stopped.meter = s.meter - 1 ∧ readObs = ipcReadObs ∧
      retry = .ok 0 stopped ∧ retryObs = .empty ∧ ipcResultOwn c g stopped w = w := by
  have live : s.regs 0 = g ∧ s.regs 1 = 1 := ⟨gen,ready⟩
  rw [IpcSpec,ite_eq_left yes,ite_eq_left live,ite_eq_left rfl] at interrupt
  obtain ⟨rfl, rfl⟩ := interrupt
  dsimp only [resultState] at again ⊢
  have closed : ¬ ((dmaStop (ipcInterrupted s)).regs 0 = g ∧
      (dmaStop (ipcInterrupted s)).regs 1 = 1) :=
    fun h => (by decide : (2#64) ≠ 1) h.2
  rw [IpcSpec,ite_eq_left yes,ite_eq_right closed] at again
  obtain ⟨_,_,lease,mem,cost⟩ := interrupt_post c g s w yes gen ready
  refine ⟨lease,mem,cost,rfl,again.1,again.2,?_⟩
  rw [ipcResultOwn,ite_eq_left yes,ite_eq_right closed]

theorem stale_keeps_ownership (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView)
    (stale : s.regs 0 ≠ g) : ipcResultOwn c g s w = w := by
  unfold ipcResultOwn
  split
  · apply ite_eq_right
    aurora_checked aurora_sym_vc replay
      exact fun h => stale h.1
  · rfl

/-- A successful check against an extended guard also passes the original
guard, leaving all extra nibbles for subsequent capability traversal. -/
theorem attenuated_guard (n : CapNode16) (addr : BitVec 64) (extra rest : NibPath)
    (accept : stripGuardPrefix (n.guardPrefix ++ extra) (guardBitsToNibs addr.toNat 16) = some rest) :
    stripGuardPrefix n.guardPrefix (guardBitsToNibs addr.toNat 16) = some (extra ++ rest) := by
  rw [stripGuardNibs_eq_some_imp _ _ _ accept, List.append_assoc]
  exact stripGuardNibs_append_self _ _

#aurora_assert_zero_choice page_alias
#aurora_assert_zero_choice alias_store_denied
#aurora_assert_zero_choice interrupt_post
#aurora_assert_zero_choice interrupt_retry
#aurora_assert_zero_choice stale_keeps_ownership
#aurora_assert_zero_choice attenuated_guard
end Aurora.Tactic.SymWpClients
