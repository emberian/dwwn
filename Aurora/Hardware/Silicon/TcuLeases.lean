module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem

public section
namespace Aurora.Hardware

open Aurora.Core.Umem

/-! ### 2.1 M³x activity-aware communication and generational DMA leases -/

/-- Read-only hardware status, projected from the shared slot automaton. -/
inductive TcuLeaseState where
  | idle | inFlight | canceling
  deriving DecidableEq, Repr, Inhabited

structure TcuEndpoint where
  epId       : Fin 64
  remoteTile : Nat
  remoteEp   : Fin 64
  dstVpe     : UInt32
  localPaBase : UInt64
  lenBytes   : UInt64
  bankHue    : Fin 4096
  dmaState   : GenSlotState
  budgetB    : Nat
  periodT    : Nat
  remBudget  : Nat
  lastRefill : Nat := 0
  retryDue : Bool := false
  deriving DecidableEq, Repr

/-- The fence bit is hardwired. No endpoint can install a software-only lease. -/
@[expose] def TcuEndpoint.lease (ep : TcuEndpoint) : GenLeaseSlot := ⟨true, ep.dmaState⟩
@[expose] def TcuEndpoint.expectedGen (ep : TcuEndpoint) : Nat := ep.lease.curGen
@[expose] def TcuEndpoint.dmaWindowLock (ep : TcuEndpoint) : Bool := !ep.lease.isReleased
@[expose] def TcuEndpoint.leaseState (ep : TcuEndpoint) : TcuLeaseState :=
  match ep.dmaState with
  | .idle _ => .idle
  | .inFlight _ => .inFlight
  | .canceling _ => .canceling

@[expose] def TcuLeaseWellFormed (ep : TcuEndpoint) : Prop :=
  ep.dmaWindowLock = (ep.leaseState != .idle) ∧ ep.remBudget ≤ ep.budgetB

theorem tcuLeaseWellFormed_witness :
    TcuLeaseWellFormed ⟨⟨0, by decide⟩,1,⟨2, by decide⟩,7,0x40000,0x1000,⟨3, by decide⟩,
      .idle 0,16,64,16,0,false⟩ :=
  ⟨rfl, Nat.le_refl 16⟩

@[expose] def tcuDmaSubmit (ep : TcuEndpoint) : Option TcuEndpoint :=
  if !ep.retryDue && decide (0 < ep.remBudget) then ep.lease.acquire.map fun pair =>
    { ep with dmaState := pair.1.state, remBudget := ep.remBudget - 1 }
  else none

theorem tcu_dma_submit_idle (ep : TcuEndpoint) (g : Nat) (idle : ep.dmaState = .idle g) :
    (ep.retryDue = false → 0 < ep.remBudget →
      tcuDmaSubmit ep = some { ep with dmaState := .inFlight g, remBudget := ep.remBudget - 1 }) ∧
    (ep.retryDue = true ∨ ep.remBudget = 0 → tcuDmaSubmit ep = none) := by
  constructor
  · intro clear credit
    simp [tcuDmaSubmit, clear, credit, TcuEndpoint.lease, GenLeaseSlot.acquire, idle]
  · rintro (retry | empty)
    · simp [tcuDmaSubmit, retry]
    · simp [tcuDmaSubmit, empty]

theorem tcu_dma_submit_full_and_empty :
    let ep : TcuEndpoint := ⟨0,1,2,7,0x40000,0x1000,3,.idle 5,16,64,1,0,false⟩
    let busy := { ep with dmaState := .inFlight 5, remBudget := 0 }
    tcuDmaSubmit ep = some busy ∧ tcuDmaSubmit { ep with remBudget := 0 } = none ∧
      tcuDmaSubmit { ep with retryDue := true } = none ∧
      tcuDmaSubmit { busy with remBudget := 1 } = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

@[expose] def tcuRequestCancel (ep : TcuEndpoint) : Option TcuEndpoint :=
  (ep.lease.cancel ep.expectedGen).map fun slot => { ep with dmaState := slot.state }

/-- A terminal flit includes a hardware drain fence. Complete first if still
in flight, then reap the pending lease only on a matching generation. -/
@[expose] def tcuCompleteFlit (ep : TcuEndpoint) (compGen : Nat) : Option TcuEndpoint :=
  let pending := (ep.lease.complete compGen).getD ep.lease
  (pending.reap compGen).map fun slot => { ep with dmaState := slot.state }

/-- Emit one 64B NoC flit against the `(budgetB, periodT)` rate-meter; returns `none` when throttled. -/
@[expose] def tcuEmitFlit (ep : TcuEndpoint) : Option TcuEndpoint :=
  if ep.leaseState = .inFlight ∧ 0 < ep.remBudget then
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
@[expose] def tcuRefillPeriod (ep : TcuEndpoint) (now : Nat) : Option TcuEndpoint :=
  if 0 < ep.periodT ∧ ep.lastRefill + ep.periodT ≤ now then
    some { ep with remBudget := ep.budgetB, lastRefill := now }
  else none

theorem tcu_canceling_cannot_emit (ep : TcuEndpoint) (h : ep.leaseState = .canceling) :
    tcuEmitFlit ep = none := by simp [tcuEmitFlit, h]

theorem tcu_refill_no_replay (ep next : TcuEndpoint) (now : Nat)
    (h : tcuRefillPeriod ep now = some next) :
    ep.lastRefill + ep.periodT ≤ now ∧ next.lastRefill = now ∧
    next.remBudget = ep.budgetB ∧ tcuRefillPeriod next now = none := by
  unfold tcuRefillPeriod at h
  split at h
  · rename_i ok
    cases h
    refine ⟨ok.2, rfl, rfl, ?_⟩
    simp [tcuRefillPeriod]
  · cases h

theorem tcu_cancel_and_early_refill_rejected :
    let ep : TcuEndpoint := ⟨0,1,2,7,0,4096,1,.canceling 0,16,64,3,7,false⟩
    tcuEmitFlit ep = none ∧ tcuRefillPeriod ep 70 = none ∧
    (tcuRefillPeriod ep 71).map (·.remBudget) = some 16 := by decide

/-- Cancellation keeps the window locked until the matching terminal fence. -/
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
  cases hs : ep.dmaState with
  | idle _ | canceling _ => simp [tcuRequestCancel, GenLeaseSlot.cancel, TcuEndpoint.lease, hs] at hCancel
  | inFlight g =>
    have hg : ep.expectedGen = g := by
      simp only [TcuEndpoint.expectedGen, GenLeaseSlot.curGen, TcuEndpoint.lease, hs]
    simp only [tcuRequestCancel, GenLeaseSlot.cancel, TcuEndpoint.lease, hs, hg,
      beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hCancel
    subst ep'
    refine ⟨rfl, rfl, hg.symm, ⟨rfl, hWf.2⟩, ?_, ?_⟩
    · intro stale hne
      change stale ≠ g at hne
      simp [tcuCompleteFlit, TcuEndpoint.lease, GenLeaseSlot.complete, GenLeaseSlot.cancel,
        GenLeaseSlot.reap, hne]
    · refine ⟨{ ep with dmaState := .idle (g+1) }, ?_, rfl, rfl,
        congrArg Nat.succ hg.symm, ⟨rfl, hWf.2⟩⟩
      simp [tcuCompleteFlit, TcuEndpoint.expectedGen, TcuEndpoint.lease,
        GenLeaseSlot.complete, GenLeaseSlot.cancel, GenLeaseSlot.curGen, GenLeaseSlot.reap]

private theorem tcuEmitFlits_exact :
    (n : Nat) → (ep : TcuEndpoint) → ep.leaseState = .inFlight →
    (n ≤ ep.remBudget →
      ∃ ep' : TcuEndpoint, tcuEmitFlits ep n = some ep' ∧ ep'.remBudget = ep.remBudget - n) ∧
    (ep.remBudget < n → tcuEmitFlits ep n = none)
  | 0, ep, _ => ⟨fun _ => ⟨ep, rfl, (Nat.sub_zero ep.remBudget).symm⟩, fun h => by omega⟩
  | n + 1, ep, hFlight => by
    rw [tcuEmitFlits]
    by_cases hPos : 0 < ep.remBudget
    · let next := { ep with remBudget := ep.remBudget - 1 }
      have step : tcuEmitFlit ep = some next := by simp [tcuEmitFlit, hFlight, hPos, next]
      rw [step]
      have ih := tcuEmitFlits_exact n next hFlight
      constructor
      · intro le
        obtain ⟨ep', rest, rem⟩ := ih.1 (by dsimp only [next]; omega)
        exact ⟨ep', rest, by dsimp only [next] at rem; omega⟩
      · intro lt
        exact ih.2 (by dsimp only [next]; omega)
    · simp [tcuEmitFlit, hPos]
      omega

/-- The first flit beyond the period budget is throttled. -/
theorem tcu_flit_meter_throttles_at_budget (ep : TcuEndpoint) (h : ep.leaseState = .inFlight) :
    (∃ epZero : TcuEndpoint,
      tcuEmitFlits ep ep.remBudget = some epZero ∧
      epZero.remBudget = 0 ∧
      tcuEmitFlit epZero = none) ∧
    tcuEmitFlits ep (ep.remBudget + 1) = none := by
  obtain ⟨epZero, hRun, hRem⟩ := (tcuEmitFlits_exact ep.remBudget ep h).1 (Nat.le_refl ep.remBudget)
  have hZero : epZero.remBudget = 0 := by omega
  refine ⟨⟨epZero, hRun, hZero, ?_⟩,
    (tcuEmitFlits_exact (ep.remBudget + 1) ep h).2 (Nat.lt_succ_self ep.remBudget)⟩
  unfold tcuEmitFlit
  simp [hZero]

end Aurora.Hardware
end
