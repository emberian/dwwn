module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Rv64hTable

public import Aul4.Translation

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aul4

/-! ### 7.3 Real Multi-Iteration `TableLoopCert` (`xorHashLoopCert`) & Sharpness Falsifier -/

/-- Spec state for a word-array XOR/hash accumulation loop: `(ptrOffset, runningXor)`. -/
@[expose] def xorHashSpecStep (arr : Nat → UInt64) (st : Nat × UInt64) : Nat × UInt64 :=
  (st.1 + 8, u64Xor st.2 (arr st.1))

/-- Load, XOR, advance by eight, then branch back using the sign-extended
RV64 displacement −12. The public trip count specifies how many cuts to replay. -/
@[expose] def xorHashLoopCode : Nat → Option Rv64hOp
  | 0 => some (.loadGuest64 .t0 .a1 0)
  | 4 => some (.aluXor .a0 .a0 .t0)
  | 8 => some (.aluAdd .a1 .a1 .a2)
  | 12 => some (.beq .a2 .a2 (2^64 - 12))
  | _ => none

/-- Fetch from the supplied code image. Even the last PC update is performed
by the instruction semantics. The cut itself never modifies the result. -/
@[expose] def xorHashBodyCut (s : Rv64hState) : Option (Rv64hState × List (IsaStepObs Nat)) :=
  match residualize rv64hTable { lookup := s.code } [0, 4, 8, 12] with
  | none => none
  | some R =>
    match evalResidualSteps R.steps s.val with
    | none => none
    | some (vEnd, tr) => some ({ s with val := vEnd }, tr)

/-- Execute `n` iterations of the XOR/hash accumulation loop (`n = 0` returns immediately with `[]`). -/
@[expose] def xorHashFullExec (n : Nat) (s : Rv64hState) : Option (Rv64hState × List (IsaStepObs Nat)) :=
  runTableCuts xorHashBodyCut n s

private theorem rv64h_step_code (s t : Rv64hState)
    (h : rv64hMachine.step s = .next t) : t.code = s.code := by
  change rv64hRefStep s = .next t at h
  unfold rv64hRefStep at h
  cases hf : s.code s.val.pc with
  | none => rw [hf] at h; cases h
  | some op =>
    rw [hf] at h
    cases op with
    | loadGuest64 _ rs imm | storeGuest64 rs _ imm =>
      dsimp only at h
      cases ht : rv64hTranslateGuest s.val.mem (s.val.regs rs + UInt64.ofNat imm).toNat with
      | none => rw [ht] at h; cases h
      | some pair =>
        obtain ⟨pa, pt⟩ := pair
        rw [ht] at h
        dsimp only at h
        (repeat' split at h) <;> cases h <;> rfl
    | _ => dsimp only at h; (repeat' split at h) <;> cases h <;> rfl

private theorem rv64h_steps_rom (n : Nat) (s : Rv64hState) :
    CodeImmutableAlong rv64hTable { lookup := s.code } n s ∧
    ∀ t, runMachineSteps rv64hMachine n s = some t → t.code = s.code := by
  induction n generalizing s with
  | zero =>
    refine ⟨trivial, ?_⟩
    intro t h
    cases h
    rfl
  | succ n ih =>
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro t ht
      rw [← rv64h_step_code s t ht]
      exact (ih t).1
    · intro t ht
      rw [runMachineSteps] at ht
      cases hstep : rv64hMachine.step s with
      | next mid =>
        rw [hstep] at ht
        exact ((ih mid).2 t ht).trans (rv64h_step_code s mid hstep)
      | halted _ _ | envCall _ _ | fault _ => rw [hstep] at ht; cases ht

theorem xorHashBodyCut_machine (s t : Rv64hState) (tr : List (IsaStepObs Nat))
    (h : xorHashBodyCut s = some (t, tr)) :
    runMachineSteps rv64hMachine 4 s = some t ∧ tr.length = 4 := by
  unfold xorHashBodyCut at h
  cases hRes : residualize rv64hTable { lookup := s.code } [0, 4, 8, 12] with
  | none => rw [hRes] at h; cases h
  | some block =>
    rw [hRes] at h
    dsimp only at h
    cases he : evalResidualSteps block.steps s.val with
    | none => rw [he] at h; cases h
    | some p =>
      obtain ⟨v, trace⟩ := p
      rw [he] at h
      injection h with heq
      injection heq with ht htr
      subst t
      subst tr
      obtain ⟨⟨u, code⟩, hr, hv, hlen⟩ := residualize_sound rv64hTable { lookup := s.code }
        [0, 4, 8, 12] block hRes s v trace (rv64h_steps_rom 4 s).1 he
      have hc := (rv64h_steps_rom 4 s).2 _ hr
      change code = s.code at hc
      change u = v at hv
      subst code
      subst u
      exact ⟨hr, hlen⟩

private theorem machineSteps_compose (M : Machine) (n k : Nat) (s mid t : M.State)
    (h : runMachineSteps M n s = some mid) (hh : runMachineSteps M k mid = some t) :
    runMachineSteps M (n + k) s = some t := by
  induction n generalizing s with
  | zero => cases h; rw [Nat.zero_add]; exact hh
  | succ n ih =>
    rw [Nat.succ_add, runMachineSteps]
    rw [runMachineSteps] at h
    cases he : M.step s with
    | next u =>
      rw [he] at h
      exact ih u h
    | halted _ _ | envCall _ _ | fault _ => rw [he] at h; cases h

/-- Every successful execution of n cuts replays on the reference RV64-H
machine, with one observation per instruction including every back edge. -/
theorem xorHashFullExec_machine (n : Nat) (s t : Rv64hState) (tr : List (IsaStepObs Nat))
    (h : xorHashFullExec n s = some (t, tr)) :
    runMachineSteps rv64hMachine (4 * n) s = some t ∧ tr.length = 4 * n := by
  unfold xorHashFullExec at h
  induction n generalizing s tr with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [runTableCuts] at h
    cases hc : xorHashBodyCut s with
    | none => rw [hc] at h; cases h
    | some p =>
      obtain ⟨mid, first⟩ := p
      rw [hc] at h
      dsimp only at h
      cases hr : runTableCuts xorHashBodyCut n mid with
      | none => rw [hr] at h; cases h
      | some p =>
        obtain ⟨last, rest⟩ := p
        rw [hr] at h
        injection h with heq
        injection heq with ht htr
        subst last
        subst tr
        obtain ⟨hs, hl⟩ := xorHashBodyCut_machine s mid first hc
        obtain ⟨ht, hlen⟩ := ih mid rest hr
        rw [Nat.mul_succ, Nat.add_comm (4 * n) 4]
        exact ⟨machineSteps_compose rv64hMachine 4 (4 * n) s mid _ hs ht,
          by rw [List.length_append, hl, hlen]⟩

/-- Fixed public `IsaStepObs` schedule for iteration `i` of the XOR/hash loop on `sampleTwoStageMem`
(guest virtual address `8 * i` translates via `Sv39 × Sv39x4` to host physical `0x30000 + 8 * i`). -/
@[expose] def xorHashBodyObs (i : Nat) : List (IsaStepObs Nat) :=
  [ { pc := 0, memAccesses := [(0x30000 + 8 * i, 8)], stepCycles := 2, isDoitSafe := true, specCapSafe := true, committedCells := 1 },
    { pc := 4, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 8, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    IsaStepObs.silent 12 ]

/-- Concrete `Rv64hMem` backed by `sampleTwoStageMem` with hoisted `Sv39 × Sv39x4` page `vpn = 0`. -/
@[expose] def xorHashMem : Rv64hMem :=
  { vsSpec := sv39Spec, gSpec := sv39x4Spec, vsRoot := 0x20000, gRoot := 0x10000,
    phys := sampleTwoStageMem,
    tlbOpt := some [(0, some { physPageBase := 0x30000, permR := true, permW := true, permX := false })] }

private theorem xorHash_back_edge (v : rv64hSig.Val) (hPc : v.pc = 12)
    (hm : 1 ≤ v.meter) :
    evalStepRegion (rv64hTable.sem (.beq .a2 .a2 (2^64 - 12))) v =
      (.next { v with pc := 0, meter := v.meter - 1 }, IsaStepObs.silent 12) := by
  have hEq : evalPred v [] (.cmp .eqWord (.reg Gpr.a2.reg) (.reg Gpr.a2.reg)) = true :=
    decide_eq_true (Eq.refl (v.regs .a2).toNat)
  have hTarget : (UInt64.ofNat 12 + UInt64.ofNat (2^64 - 12)).toNat = 0 := by decide
  change evalStepRegionAux v [] [] 0 0 true (rv64hSem (.beq .a2 .a2 (2^64 - 12))) = _
  rw [rv64hSem, evalStepRegionAux]
  dsimp only
  rw [hEq, ite_eq_left rfl]
  dsimp only [evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero]
  rw [decide_eq_true hm]
  dsimp only [evalTerm, rv64hSig, List.map, updateRegs]
  rw [hPc, hTarget]
  rfl

/-- Certified multi-iteration `TableLoopCert` (`n = 0` and `n > 0` up to 512 words in page 0)
for the RV64-H word-array XOR/hash accumulation loop (`xorHashLoopCert`). -/
@[expose] def xorHashLoopCert :
    TableLoopCert Rv64hState (Nat × UInt64) Nat
      xorHashFullExec
      xorHashBodyCut
      (xorHashSpecStep (fun off => sampleTwoStageMem (0x30000 + off)))
      (fun _ s m => s.val.regs .a1 = UInt64.ofNat m.1 ∧ s.val.regs .a0 = m.2) where
  zeroSched   := []
  entrySched  := []
  bodySched   := xorHashBodyObs
  exitSched   := []
  zeroClean   := rfl
  entryClean  := rfl
  bodyClean   := fun _ => rfl
  exitClean   := rfl
  LoopRel     := fun bound i s m =>
    bound ≤ 512 ∧ i ≤ bound ∧
    s.code = xorHashLoopCode ∧
    s.val.pc = 0 ∧
    s.val.mem = xorHashMem ∧
    s.val.regs .a2 = 8 ∧
    s.val.regs .a1 = UInt64.ofNat (8 * i) ∧
    m.1 = 8 * i ∧
    s.val.regs .a0 = m.2 ∧
    5 * (bound - i) ≤ s.val.meter
  zero_cut    := by
    intro s₀ m₀ hRel
    refine ⟨s₀, rfl, ?_, hRel.2.2.2.2.2.2.2.2.1⟩
    rw [hRel.2.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.1]
  pos_entry   := by
    intro k s₀ m₀ hRel
    refine ⟨s₀, hRel, ?_⟩
    intro sEnd trLoop hRun hRelEnd
    refine ⟨sEnd, ?_, ?_, hRelEnd.2.2.2.2.2.2.2.2.1⟩
    · simp only [xorHashFullExec, List.nil_append, List.append_nil, hRun]
    · rw [hRelEnd.2.2.2.2.2.2.2.1, hRelEnd.2.2.2.2.2.2.1]
  pos_body    := by
    intro bound i s m hLt hRel
    rcases hRel with ⟨hBound512, _, hCode, hPc, hMem, hA2, hA1, hM1, hA0, hMeter⟩
    have hOffLt : 8 * i < 4096 := by omega
    have hVaddrNat : (s.val.regs Gpr.a1.reg + UInt64.ofNat 0).toNat = 8 * i := by
      change (s.val.regs .a1 + UInt64.ofNat 0).toNat = 8 * i
      rw [hA1]
      have hLt64 : 8 * i < 2 ^ 64 := by omega
      change (UInt64.ofNat (8 * i) + 0).toBitVec.toNat = 8 * i
      rw [UInt64.add_zero]
      change (BitVec.ofNat 64 (8 * i)).toNat = 8 * i
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    have hDiv0 : (8 * i) / 4096 = 0 := Nat.div_eq_of_lt hOffLt
    have hModSelf : (8 * i) % 4096 = 8 * i := Nat.mod_eq_of_lt hOffLt
    have hM2 : decide (2 ≤ s.val.meter) = true := decide_eq_true (by omega)
    have hM1b : decide (1 ≤ s.val.meter - 2) = true := decide_eq_true (by omega)
    have hM1c : decide (1 ≤ s.val.meter - 2 - 1) = true := decide_eq_true (by omega)
    have hStep0 :
        evalStepRegion (rv64hTable.sem (.loadGuest64 .t0 .a1 0)) s.val =
        (.next
          { pc := 4
            regs := updateRegs rv64hSig s.val.regs [(.t0, sampleTwoStageMem (0x30000 + 8 * i))]
            mem := xorHashMem
            meter := s.val.meter - 2 },
          { pc := 0, memAccesses := [(0x30000 + 8 * i, 8)], stepCycles := 2,
            isDoitSafe := true, specCapSafe := true, committedCells := 1 }) := by
      unfold evalStepRegion rv64hTable rv64hSem evalStepRegionAux
      dsimp only [evalTerm, rv64hSig, polarityCommitCost, Nat.zero_add]
      rw [hVaddrNat, hMem]
      dsimp only [rv64hTranslateGuest, xorHashMem, sv39Spec, lookupTlbLut]
      rw [show (2 ^ 12 : Nat) = 4096 from rfl, hDiv0, hModSelf]
      simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add,
        evalTerm, listGetD, List.map, List.all, termDoitSafe, prependRev,
        List.reverse_cons, List.reverse_nil, List.nil_append, Bool.and_self]
      rw [hPc, hM2, hMem]
      simp only [↓reduceIte]
      rfl
    let v1 : rv64hSig.Val :=
      { pc := 4
        regs := updateRegs rv64hSig s.val.regs [(.t0, sampleTwoStageMem (0x30000 + 8 * i))]
        mem := xorHashMem
        meter := s.val.meter - 2 }
    have hStep1 :
        evalStepRegion (rv64hTable.sem (.aluXor .a0 .a0 .t0)) v1 =
        (.next
          { pc := 8
            regs := updateRegs rv64hSig v1.regs
              [(.a0, u64Xor (s.val.regs .a0) (sampleTwoStageMem (0x30000 + 8 * i)))]
            mem := xorHashMem
            meter := s.val.meter - 2 - 1 },
          { pc := 4, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }) := by
      unfold evalStepRegion rv64hTable rv64hSem evalStepRegionAux
      dsimp only [evalCommitStores, Nat.zero_add, v1]
      rw [hM1b]
      simp only [↓reduceIte, evalTerm, termDoitSafe, rv64hSig, List.map, List.all,
        prependRev, List.reverse_nil, Bool.and_self, updateRegs]
      rfl
    let v2 : rv64hSig.Val :=
      { pc := 8
        regs := updateRegs rv64hSig v1.regs
          [(.a0, u64Xor (s.val.regs .a0) (sampleTwoStageMem (0x30000 + 8 * i)))]
        mem := xorHashMem
        meter := s.val.meter - 2 - 1 }
    have hStep2 :
        evalStepRegion (rv64hTable.sem (.aluAdd .a1 .a1 .a2)) v2 =
        (.next
          { pc := 12
            regs := updateRegs rv64hSig v2.regs [(.a1, UInt64.ofNat (8 * i) + 8)]
            mem := xorHashMem
            meter := s.val.meter - 2 - 1 - 1 },
          { pc := 8, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }) := by
      unfold evalStepRegion rv64hTable rv64hSem evalStepRegionAux
      dsimp only [evalCommitStores, Nat.zero_add, v2, v1]
      rw [hM1c]
      simp only [↓reduceIte, evalTerm, termDoitSafe, rv64hSig, List.map, List.all,
        prependRev, List.reverse_nil, Bool.and_self, updateRegs]
      rw [← hA1, ← hA2]
      rfl
    let v3 : rv64hSig.Val :=
      { pc := 12
        regs := updateRegs rv64hSig v2.regs [(.a1, UInt64.ofNat (8 * i) + 8)]
        mem := xorHashMem
        meter := s.val.meter - 2 - 1 - 1 }
    let v4 : rv64hSig.Val := { v3 with pc := 0, meter := v3.meter - 1 }
    have hStep3 :
        evalStepRegion (rv64hTable.sem (.beq .a2 .a2 (2^64 - 12))) v3 =
          (.next v4, IsaStepObs.silent 12) := by
      exact xorHash_back_edge v3 rfl (by dsimp only [v3]; omega)
    refine ⟨{ s with val := v4 }, ?_, ?_⟩
    · unfold xorHashBodyCut
      have hRes : residualize rv64hTable { lookup := xorHashLoopCode } [0, 4, 8, 12] =
          some { steps := [(0, rv64hTable.sem (.loadGuest64 .t0 .a1 0)),
                           (4, rv64hTable.sem (.aluXor .a0 .a0 .t0)),
                           (8, rv64hTable.sem (.aluAdd .a1 .a1 .a2)),
                           (12, rv64hTable.sem (.beq .a2 .a2 (2^64 - 12)))] } := rfl
      rw [hCode, hRes]
      dsimp only [evalResidualSteps]
      rw [hPc, hStep0]
      simp only [decide_true, ↓reduceIte]
      rw [hStep1]
      simp only [decide_true, ↓reduceIte]
      rw [hStep2]
      simp only [decide_true, ↓reduceIte]
      rw [hStep3]
      rfl
    · refine ⟨hBound512, hLt, hCode, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact hA2
      · change UInt64.ofNat (8 * i) + 8 = UInt64.ofNat (8 * (i + 1))
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 8).toNat = (BitVec.ofNat 64 (8 * (i + 1))).toNat
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h1 : 8 * i < 2 ^ 64 := by omega
        have h2 : 8 * (i + 1) < 2 ^ 64 := by omega
        have h3 : (8 : Nat) % 2 ^ 64 = 8 := by decide
        have h4 : 8 * i + 8 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt h4]
        omega
      · dsimp only [xorHashSpecStep]; omega
      · dsimp only [xorHashSpecStep, v4, v3, v2, v1, updateRegs, rv64hSig]
        rw [hA0, hM1]
        rfl
      · dsimp only [v4, v3]; omega

/-- Initial state for the 4-iteration XOR/hash accumulation loop witness (`n = 4`). -/
@[expose] def xorHashInitState : Rv64hState where
  val :=
    { pc := 0
      regs := fun r => match r with | .a2 => 8 | _ => 0
      mem := xorHashMem
      meter := 20 }
  code := xorHashLoopCode

theorem xorHash_missing_back_edge_rejected :
    xorHashBodyCut { xorHashInitState with
      code := fun pc => if pc = 12 then none else xorHashLoopCode pc } = none := rfl

/-- **Closed 4-Iteration Witness for `TableLoopCert.LoopRel` (`xorHashLoopCert_n4_witness`):**
Discharges Gate-4 for `TableLoopCert.LoopRel` with a genuinely multi-iteration (`n = 4 > 0`)
RV64-H word-array XOR/hash loop and verifies both `n = 0` and `n = 4` executions via
`table_sydtv_refines_all_n`. -/
theorem xorHashLoopCert_n4_witness :
    TableLoopCert.LoopRel xorHashLoopCert 4 0 xorHashInitState (0, 0) := by
  dsimp only [xorHashLoopCert]
  exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Four full cuts execute sixteen instructions, including four branches.
Both the pointer and the accumulator agree with the array specification. -/
theorem xorHash_four_cuts_replay :
    let model := iterSpec (xorHashSpecStep (fun off => sampleTwoStageMem (0x30000 + off))) 4 (0, 0)
    ∃ t tr, xorHashFullExec 4 xorHashInitState = some (t, tr) ∧
      runMachineSteps rv64hMachine 16 xorHashInitState = some t ∧ tr.length = 16 ∧
      t.val.regs .a1 = UInt64.ofNat model.1 ∧ t.val.regs .a0 = model.2 ∧ AllObsClean tr = true := by
  obtain ⟨t, hRun, hPost, hClean⟩ :=
    table_sydtv_refines_all_n xorHashLoopCert 4 xorHashInitState (0, 0) xorHashLoopCert_n4_witness
  obtain ⟨hm, hl⟩ := xorHashFullExec_machine 4 xorHashInitState t _ hRun
  exact ⟨t, _, hRun, hm, hl, hPost.1, hPost.2, hClean⟩

/-- Concrete helper evaluating whether `[0, nextPc]` runs cleanly on `rv64hTable` for `secret`. -/
@[expose] def runSecretBranchProbe (secret : UInt64) (nextPc : Nat) : Bool :=
  let codeMap : Nat → Option Rv64hOp := fun pc =>
    if pc = 0 then some (.secretBranch 0x100 0x200)
    else some (.guestPageFaultTrap 0 0 false)
  let img : StaticImage Nat Rv64hOp := { lookup := codeMap }
  let st : Rv64hState :=
    { val := { pc := 0
               regs := fun r => if decide (r = .a0) then secret else 0
               mem := { phys := fun _ => 0 }
               meter := 4 }
      code := codeMap }
  match residualize rv64hTable img [0, nextPc] with
  | none => false
  | some R => (evalResidualSteps R.steps st.val).isSome

/-- **Sharpness Falsifier (`secret_branch_violates_stepObs_ct`):**
Two runs agreeing on initial PC and code (`secretBranch 0x100 0x200`) but differing on secret
register `a0` (`0` vs `1`) produce divergent 2-step `IsaStepObs` PC traces. -/
theorem secret_branch_violates_stepObs_ct :
    runSecretBranchProbe 0 0x100 = true ∧
    runSecretBranchProbe 1 0x100 = false ∧
    runSecretBranchProbe 1 0x200 = true := by
  decide

end Aurora.Lift

end
