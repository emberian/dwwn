module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Rv64hAndCoreLower
public import Aurora.Lift.MachineTable.HoistedTlbAndLoops
public import Aurora.Lift.MachineTable.XorLoop

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Core.Syntax (evalSem)
open Aul4

/-! ## 11. Closed Multi-Step Non-Vacuous Gate-4 Witnesses for All Lift Predicates -/

@[expose] def witnessRv64hVal : rv64hSig.Val where
  pc    := 0
  regs  := fun r => match r with | .vBit => 1 | .stvec => 0x800 | _ => 0
  mem   := { vsSpec := sv39Spec, gSpec := sv39x4Spec, vsRoot := 0x20000, gRoot := 0x10000,
             phys := sampleTwoStageMem, tlbOpt := none }
  meter := 8

@[expose] def witnessRv64hState : Rv64hState where
  val  := witnessRv64hVal
  code := sampleGuestMemCode

@[expose] def witnessCoreMachineState : Aurora.Core.Syntax.MachineState where
  pc            := 0#64
  regs          := fun id => if id == rv64hRegId .vBit then 1#64
                             else if id == rv64hRegId .stvec then 0x800#64
                             else 0#64
  mem           := fun _ a => (sampleTwoStageMem a.toNat).toBitVec
  transcript    := []
  squeezeCursor := 0
  meter         := 8

@[expose] def witnessTlbCtx : Aul4TlbContext where
  vsSpec := sv39Spec
  gSpec  := sv39x4Spec
  vsRoot := 0x20000
  gRoot  := 0x10000
  mem₀   := sampleTwoStageMem

@[expose] def loadMachine (base : BitVec 64) : rv64hSig.Val :=
  { pc := 0, meter := 8
    regs := fun r => if r = .a1 then UInt64.ofBitVec base else 0
    mem := { phys := fun pa => if pa = 0x30008 then 11 else if pa = 0x50008 then 22 else 0
             tlbOpt := some [
               (0, some { physPageBase := 0x30000, permR := true, permW := false, permX := false }),
               (1, some { physPageBase := 0x50000, permR := true, permW := false, permX := false })] } }

@[expose] def loadExample (base : BitVec 64) : Aurora.Core.Syntax.MachineState :=
  withGuestViews (loadMachine base) { witnessCoreMachineState with
    regs := fun i => if i = 11 then base else 0
    mem := fun _ a => ((loadMachine base).mem.phys a.toNat).toBitVec }

@[expose] def readMachine (base : BitVec 64) : Option (BitVec 64) :=
  match (evalStepRegion (rv64hSem (.loadGuest64 .a0 .a1 8)) (loadMachine base)).1 with
  | .next v => some (v.regs .a0).toBitVec
  | _ => none

@[expose] def readExample (term : CoreStep) (base : BitVec 64) : Option (BitVec 64) :=
  match (evalSem .nil .nil (loadExample base) term).1 with
  | .ok _ t => some (t.regs 10)
  | .trapped .. => none

theorem compiled_loadGuest64_two_bases :
    ∃ t, compileStepToCoreTerm 0 (rv64hSem (.loadGuest64 .a0 .a1 8)) = some t ∧
      readExample t 0 = some 11 ∧ readExample t 0x1000 = some 22 ∧
      readExample t 0 = readMachine 0 ∧ readExample t 0x1000 = readMachine 0x1000 := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

@[expose] def guardedLoadResult (t : CoreStep) (base : BitVec 64) : Option (BitVec 64) :=
  let st := loadExample base
  match (evalSem .nil .nil { st with regs := fun r => if r = 12 then 1 else st.regs r } t).1 with
  | .ok _ out => some (out.regs 10)
  | .trapped .. => none

theorem compiled_loadGuest64_cap_failure :
    ∃ t, compileStepToCoreTerm 0 (.specCapCheck (.cmp .eqWord (.reg .a2) (.const 1))
        (rv64hSem (.loadGuest64 .a0 .a1 8))) = some t ∧
      guardedLoadResult t 0 = some 11 ∧ guardedLoadResult t 0x1000 = some 22 ∧
      evalSem .nil .nil (loadExample 0) t =
        (.trapped .capFault (loadExample 0), Aurora.Prelude.StepObs.empty) := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Reject a read-only mapping and a missing page before committing the
store. The permission probe costs one unit and leaves the entire RAM intact. -/
theorem compiled_guest_fault_regression :
    ∃ store load,
      compileStepToCoreTerm 0 (rv64hSem (.storeGuest64 .a1 .a0 8)) = some store ∧
      compileStepToCoreTerm 0 (rv64hSem (.loadGuest64 .a0 .a1 8)) = some load ∧
      (evalSem .nil .nil (loadExample 0) store).1 =
        .trapped .capFault { loadExample 0 with meter := 7 } ∧
      (evalSem .nil .nil (loadExample 0x2000) store).1 =
        .trapped .capFault { loadExample 0x2000 with meter := 7 } ∧
      (evalSem .nil .nil (loadExample 0x2000) load).1 =
        .trapped .capFault { loadExample 0x2000 with meter := 7 } := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem coreGuestView_witness :
    CoreGuestView (loadMachine 0) (loadExample 0) ∧
    CoreStateRel (loadMachine 0) (loadExample 0) := by
  refine ⟨withGuestViews_sound _ _ ?_, rfl, ?_, ?_⟩
  · intro va pa pt ht hw
    by_cases h0 : va.toNat / 2 ^ sv39Spec.pageOffsetBits = 0
    · simp only [loadMachine, rv64hTranslateGuest, lookupTlbLut, h0, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at ht
      rw [← ht.2] at hw
      cases hw
    · by_cases h1 : va.toNat / 2 ^ sv39Spec.pageOffsetBits = 1
      · simp only [loadMachine, rv64hTranslateGuest, lookupTlbLut, h1, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at ht
        rw [← ht.2] at hw
        cases hw
      · simp only [loadMachine, rv64hTranslateGuest, lookupTlbLut, h0, h1, ↓reduceIte] at ht
        cases ht
  · intro r; cases r <;> rfl
  · intro a ha
    change ((loadMachine 0).mem.phys (BitVec.ofNat 64 a).toNat).toBitVec = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem store_direction_and_cost :
    let obs := (evalStepRegion (Sig := rv64hSig) (EnvReq := Unit)
      (.commit [] [(.phys64, .const 8, .const 77)] 3 (.jump .pc)) witnessRv64hVal).2
    obs.stepCycles = 4 ∧ (obs.toCoreStepObs (BitVec.ofNat 64)).memAccesses =
      [⟨0, 8, 8, true⟩] := by exact ⟨rfl, rfl⟩

theorem rv64h_vu_round_trip :
    let s : Rv64hState := ⟨{ witnessRv64hVal with
        regs := fun r => match r with
          | .sstatus => 0x102 | .vsstatus => 77 | .stvec => 9 | .vBit => 1 | _ => 0 },
      fun pc => if pc = 0 then some (.guestPageFaultTrap 0 0 false) else some .sret⟩
    ∃ hs vu, rv64hRefStep s = .next hs ∧ hs.val.regs .sstatus = 0x20 ∧
      hs.val.regs .vsstatus = 77 ∧ hs.val.regs .hstatus = 0xc0 ∧ hs.val.pc = 8 ∧
      rv64hRefStep hs = .next vu ∧ vu.val.regs .priv = 0 ∧
      vu.val.regs .vBit = 1 ∧ vu.val.regs .sstatus = 0x22 ∧ vu.val.pc = 0 := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Closed concrete witness for `CoreStateRel`, `CoreLowerableTerm`, `CoreLowerablePred`, and
`CoreLowerableRegion` on the real 8-write `guestPageFaultTrap` step. -/
theorem core_lowerable_witnesses :
    CoreStateRel witnessRv64hVal witnessCoreMachineState ∧
    CoreLowerableTerm (.un .setSppBit (.reg .sstatus)) ∧
    CoreLowerablePred (.cmp .eqWord (.reg .vBit) (.const 1)) ∧
    CoreLowerableRegion (rv64hSem (.guestPageFaultTrap 0x8 0x30008 false)) := by
  refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro r; cases r <;> rfl
  · intro a ha
    dsimp only [witnessCoreMachineState, witnessRv64hVal]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- Closed concrete witnesses for `HoistedValAgree`, `LutCoversStepRegion`, `LutCoversResidual`,
and `AccessesDisjointFrom` on a non-empty `Sv39 × Sv39x4` guest-load step. -/
theorem hoisted_tlb_predicates_witnessed :
    HoistedValAgree witnessTlbCtx sampleGuestMemLut sampleGuestMemFullVal
      { sampleGuestMemFullVal with mem := { sampleGuestMemFullVal.mem with tlbOpt := some sampleGuestMemLut } } ∧
    LutCoversStepRegion witnessTlbCtx sampleGuestMemLut sampleGuestMemFullVal []
      (rv64hSem (.loadGuest64 .a0 .a1 8)) ∧
    LutCoversResidual witnessTlbCtx sampleGuestMemLut
      [(0, rv64hSem (.loadGuest64 .a0 .a1 8))] sampleGuestMemFullVal ∧
    AccessesDisjointFrom (fun addr width => addr ≤ 0x20000 ∧ 0x20000 < addr + width)
      [{ pc := 0, memAccesses := [(0x30008, 8)], stepCycles := 2, isDoitSafe := true, specCapSafe := true, committedCells := 1 }] := by
  have hCovStep : LutCoversStepRegion witnessTlbCtx sampleGuestMemLut sampleGuestMemFullVal []
      (rv64hSem (.loadGuest64 .a0 .a1 8)) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro s hs; cases hs
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, hCovStep, ⟨hCovStep, ?_⟩, ?_⟩
  · intro _ _ _; trivial
  · intro obs hObs sp hSp hEq
    rcases List.mem_cons.mp hObs with rfl | hNil
    · rcases List.mem_cons.mp hSp with rfl | hNil2
      · exact absurd hEq.1 (by decide)
      · cases hNil2
    · cases hNil

/-- Closed multi-step (`n = 2 ≥ 2`) non-vacuous witnesses for `CodeImmutableAlong`, `wpStep`
(on BOTH the real 8-write `guestPageFaultTrap` AND two-stage `loadGuest64`!), and
`TableLoopCert.LoopRel` (at `n = 4 > 0` iterations!). -/
theorem lift_predicates_witnessed :
    CodeImmutableAlong rv64hTable { lookup := sampleGuestMemCode } 2 witnessRv64hState ∧
    wpStep rv64hTable (.guestPageFaultTrap 0x8 0x30008 false)
      (fun v' obs => v'.pc = 0x800 ∧ v'.regs .priv = 1 ∧ v'.regs .vBit = 0 ∧ obs.isDoitSafe = true)
      witnessRv64hVal ∧
    wpStep rv64hTable (.loadGuest64 .a0 .a1 8)
      (fun v' obs => v'.pc = 4 ∧ v'.regs .a0 = 0xfeedbeef ∧ obs.committedCells = 1)
      sampleGuestMemFullVal ∧
    TableLoopCert.LoopRel xorHashLoopCert 4 0 xorHashInitState (0, 0) := by
  refine ⟨?_, ?_, ?_, xorHashLoopCert_n4_witness⟩
  · refine ⟨rfl, fun s₁ hStep₁ => ?_⟩
    have hCodeEq : s₁.code = sampleGuestMemCode := by
      change rv64hRefStep witnessRv64hState = .next s₁ at hStep₁
      have hEvalStep :
          rv64hRefStep witnessRv64hState =
          .next { witnessRv64hState with
            val := { pc := 4
                     regs := updateRegs rv64hSig witnessRv64hVal.regs [(.a0, 0xfeedbeef)]
                     mem := witnessRv64hVal.mem
                     meter := 6 } } := rfl
      rw [hEvalStep] at hStep₁
      injection hStep₁ with hEq
      rw [← hEq]
      rfl
    refine ⟨?_, fun _ _ => trivial⟩
    change s₁.code s₁.val.pc = sampleGuestMemCode s₁.val.pc
    rw [hCodeEq]
  · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Lift

end
