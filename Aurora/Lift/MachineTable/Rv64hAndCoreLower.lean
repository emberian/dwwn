module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Rv64hCoreTerms

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aul4

open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv
  Expr Term RegWriteBatch BvBinOp evalExpr evalSem mkEntryVal splitDeltaEnv
  applyRegUpdates evalRegWriteBatch listNodupNat regWriteIds)

open Lowering

private theorem commit_mem_fault {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState)
    (ws : List (Rv64hReg × StepTerm rv64hSig))
    (ss : List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig))
    (base : Nat) (tgt : StepTerm rv64hSig)
    (hView : 0 < regionCoreMemOps (.commit ws ss base (.jump tgt)) → CoreGuestView v st)
    (hMeter : regionCoreMemOps (.commit ws ss base (.jump tgt)) ≤ st.meter)
    (hLow : CoreLowerableRegion (.commit ws ss base (.jump tgt)))
    (hFail : evalCommitStores v env v.mem ss = none) :
    (evalSem φ (mkCoreDeltaEnv v env) st
      (compileStepRegionAux (BitVec.ofNat 64 v.pc) env.length
        (.commit ws ss base (.jump tgt)))).1 =
    .trapped .capFault { st with meter := st.meter - 1 } := by
  simp only [CoreLowerableRegion, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hLow
  obtain ⟨⟨⟨⟨_, _⟩, hStores⟩, hShape⟩, _⟩ := hLow
  match ss with
  | [] => cases hFail
  | _ :: _ :: _ => simp at hShape
  | [(.phys64, _, _)] => cases hFail
  | [(.guestTwoStage64, addr, val)] =>
    have h := hView (by exact (by decide : 0 < 3))
    have ha := (hStores (.guestTwoStage64, addr, val) (.head _)).1
    have hv : st.mem 4 (evalTerm v env addr).toBitVec = 0 := by
      rw [h.writeOK, guestPermission]
      dsimp only [evalCommitStores, rv64hSig] at hFail
      cases he : rv64hTranslateGuest v.mem (evalTerm v env addr).toNat with
      | none => rfl
      | some pair =>
        rcases pair with ⟨pa, pt⟩
        rw [he] at hFail
        dsimp only at hFail ⊢
        cases hw : pt.permW with
        | true => rw [hw] at hFail; cases hFail
        | false => rfl
    simp only [compileStepRegionAux, guardStores]
    exact guestGuard_fail φ v env st 4 addr _ ha (Nat.lt_of_lt_of_le (by decide : 0 < 3) hMeter) hv

private theorem compileStepRegionAux_sound {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val)
    :
    (reg : StepRegion rv64hSig Unit) →
    (env : List UInt64) →
    (revPtes : List Nat) → (revSpans : List (Nat × Nat)) → (accCost accCommits : Nat) → (accDoit : Bool) →
    (st : Aurora.Core.Syntax.MachineState) →
    CoreStateRel v st → (0 < regionCoreMemOps reg → CoreGuestView v st) →
    regionCoreMemOps reg ≤ st.meter →
    CoreLowerableRegion reg = true →
    ∀ (fault : Bool) v' obs,
      evalStepRegionAux v env revSpans accCost accCommits accDoit reg revPtes =
        ((if fault then .fault faultMemAccess else .next v'), obs) →
      ∃ st' : Aurora.Core.Syntax.MachineState,
        (evalSem φ (mkCoreDeltaEnv v env) st
          (compileStepRegionAux (BitVec.ofNat 64 v.pc) env.length reg)).1 =
          (if fault then .trapped .capFault st' else .ok () st') ∧
        CoreStateRel (if fault then v else v') st'
  | .letVal pol rhs body, env, revPtes, revSpans, accCost, accCommits, accDoit, st, hRel, hView, hMeter, hLow, fault, v', obs, hEval => by
    obtain ⟨hRhsLow, hBodyLow⟩ := Bool.and_eq_true_iff.mp hLow
    have hRhsVal := compileStepTerm_sound φ v env rhs hRhsLow
    cases pol with
    | pos =>
      let st1 : Aurora.Core.Syntax.MachineState :=
        { st with transcript := st.transcript ++
            (0x504f5300 :: UInt64.ofNat (0 + st.phaseOffset) ::
              Aurora.Core.Syntax.Ty.encodeWords (Sig := stdAlgSig) (.word 64) (evalTerm v env rhs).toBitVec) }
      have hRel1 : CoreStateRel v st1 := hRel
      have hMeter1 : regionCoreMemOps body ≤ st1.meter := hMeter
      obtain ⟨st', hBodySem, hRel'⟩ :=
        compileStepRegionAux_sound (PhiEnv.cons (ty := .word 64) (sec := .pub) (evalTerm v env rhs).toBitVec φ) v
          body (evalTerm v env rhs :: env) revPtes revSpans accCost (accCommits + 1)
          (accDoit && termDoitSafe rhs) st1 hRel1 hView hMeter1 hBodyLow fault v' obs hEval
      refine ⟨st', ?_, hRel'⟩
      simp only [compileStepRegionAux, lowerValue, evalSem, splitOmegaCtx_env, hRhsVal]
      exact hBodySem
    | neg | need | coneed =>
      obtain ⟨st', hBodySem, hRel'⟩ :=
        compileStepRegionAux_sound φ v body (evalTerm v env rhs :: env)
          revPtes revSpans accCost accCommits (accDoit && termDoitSafe rhs) st hRel hView hMeter hBodyLow fault v' obs hEval
      refine ⟨st', ?_, hRel'⟩
      simp only [compileStepRegionAux, lowerValue, evalSem, splitOmegaCtx_env, hRhsVal]
      exact hBodySem
  | .letLoad pol lop addrT body, env, revPtes, revSpans, accCost, accCommits, accDoit, st, hRel, hView, hMeter, hLow, fault, v', obs, hEval => by
    obtain ⟨hAddrLow, hBodyLow⟩ := Bool.and_eq_true_iff.mp hLow
    have hViewLoad : CoreGuestView v st :=
      hView (by cases lop <;> simp only [regionCoreMemOps, loadProbeCost] <;> omega)
    have hm : 0 < st.meter :=
      Nat.lt_of_lt_of_le (by cases lop <;> simp only [regionCoreMemOps, loadProbeCost] <;> omega) hMeter
    dsimp only [evalStepRegionAux] at hEval
    cases hLd : rv64hSig.evalLoad lop v.mem (rv64hSig.addrOfWord (evalTerm v env addrT)) with
    | none =>
      dsimp only [rv64hSig] at hLd
      rw [hLd] at hEval
      cases fault with
      | false => cases hEval
      | true =>
        cases lop with
        | phys64 => cases hLd
        | guestTwoStage64 =>
          have hv : st.mem 3 (evalTerm v env addrT).toBitVec = 0 := by
            rw [hViewLoad.readOK, guestPermission]
            dsimp only at hLd
            cases he : rv64hTranslateGuest v.mem (evalTerm v env addrT).toNat with
            | none => rfl
            | some pair =>
              rcases pair with ⟨pa, pt⟩
              rw [he] at hLd
              dsimp only at hLd ⊢
              cases hr : pt.permR with
              | true => rw [hr] at hLd; cases hLd
              | false => rfl
          refine ⟨{ st with meter := st.meter - 1 }, ?_, hRel⟩
          simp only [compileStepRegionAux, guardLoad, ↓reduceIte]
          exact guestGuard_fail φ v env st 3 addrT _ hAddrLow hm hv
    | some triple =>
      rcases triple with ⟨loaded, spans, lCost⟩
      have hLdEq := hLd
      dsimp only [rv64hSig] at hLdEq
      rw [hLdEq] at hEval
      have hEval' := hEval
      have hAccess : Aurora.Core.Syntax.ByteWidth.maskWord64 .b8
          (st.mem (loadSpace lop) (evalTerm v env addrT).toBitVec) = loaded.toBitVec ∧
          (lop = Rv64hLoadOp.guestTwoStage64 → st.mem 3 (evalTerm v env addrT).toBitVec = 1) := by
        cases lop with
        | phys64 =>
          dsimp only [rv64hSig] at hLd
          cases hLd
          have he := hRel.2.2 (evalTerm v env addrT).toNat (evalTerm v env addrT).toBitVec.isLt
          rw [show BitVec.ofNat 64 (evalTerm v env addrT).toNat = (evalTerm v env addrT).toBitVec
            from BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (evalTerm v env addrT).toBitVec.isLt)] at he
          exact ⟨he, by intro h; cases h⟩
        | guestTwoStage64 =>
          dsimp only [rv64hSig] at hLd
          split at hLd
          · cases hLd
          · rename_i pa pt ht
            split at hLd
            · rename_i hr
              cases hLd
              refine ⟨(hViewLoad.data _ pa pt ht).1 hr, fun _ => ?_⟩
              rw [hViewLoad.readOK, guestPermission, ht]
              dsimp only
              rw [hr]
              rfl
            · cases hLd
      let st0 : Aurora.Core.Syntax.MachineState :=
        { st with meter := st.meter - loadProbeCost lop }
      have hMeter0 : 1 + regionCoreMemOps body ≤ st0.meter := by
        cases lop <;> simp only [regionCoreMemOps, loadProbeCost, st0] at hMeter ⊢ <;> omega
      have hMeterPos : (st0.meter == 0) = false := beq_false_of_ne (by omega)
      dsimp only [st0] at hMeterPos
      have hMemEq := hAccess.1
      obtain ⟨Ψ, ψ, hPass⟩ := guardLoad_pass φ v env st lop addrT
        (fun {Ω} => lowerLoad (Φ := Ω) (BitVec.ofNat 64 v.pc) env.length pol lop addrT
          (fun {Ξ} => compileStepRegionAux (Φ := Ξ) (BitVec.ofNat 64 v.pc) (env.length + 1) body))
        hAddrLow hm hAccess.2
      have hAddr := compileStepTerm_sound ψ v env addrT hAddrLow
      rw [compileStepRegionAux, hPass]
      let st1 : Aurora.Core.Syntax.MachineState := { st0 with meter := st0.meter - 1 }
      have hRel1 : CoreStateRel v st1 := hRel
      have hMeter1 : regionCoreMemOps body ≤ st1.meter := by
        dsimp only [st1]; omega
      cases pol with
      | pos =>
        let st2 : Aurora.Core.Syntax.MachineState :=
          { st1 with transcript := st1.transcript ++
              (0x4c4f4144 :: UInt64.ofNat (0 + st.phaseOffset) ::
                Aurora.Core.Syntax.Ty.encodeWords (Sig := stdAlgSig) (.word 64) loaded.toBitVec) }
        have hRel2 : CoreStateRel v st2 := hRel1
        have hMeter2 : regionCoreMemOps body ≤ st2.meter := hMeter1
        obtain ⟨st', hBodySem, hRel'⟩ :=
          compileStepRegionAux_sound (PhiEnv.cons (ty := .word 64) (sec := .pub) loaded.toBitVec ψ) v
            body (loaded :: env)
            (prependRev (rv64hSig.loadPtes lop v.mem (evalTerm v env addrT).toNat) revPtes)
            (prependRev spans revSpans) (accCost + lCost) (accCommits + 1)
            (accDoit && termDoitSafe addrT) st2 hRel2 (fun _ => hViewLoad) hMeter2 hBodyLow fault v' obs hEval'
        refine ⟨st', ?_, hRel'⟩
        have hPubLoc : (Aurora.Core.Syntax.SecrecyLabel.pub == .pub &&
            Aurora.Core.Syntax.CommitHolder.localProver == .localProver) = true := rfl
        simp only [lowerLoad, evalSem, hMeterPos, Bool.false_eq_true, ↓reduceIte,
          splitOmegaCtx_env, evalExpr, hAddr, hMemEq, hPubLoc]
        exact hBodySem
      | neg | need | coneed =>
        obtain ⟨st', hBodySem, hRel'⟩ :=
          compileStepRegionAux_sound ψ v
            body (loaded :: env)
            (prependRev (rv64hSig.loadPtes lop v.mem (evalTerm v env addrT).toNat) revPtes)
            (prependRev spans revSpans) (accCost + lCost) accCommits
            (accDoit && termDoitSafe addrT) st1 hRel1 (fun _ => hViewLoad) hMeter1 hBodyLow fault v' obs hEval'
        refine ⟨st', ?_, hRel'⟩
        simp only [lowerLoad, evalSem, hMeterPos, Bool.false_eq_true, ↓reduceIte,
          splitOmegaCtx_env, evalExpr, hAddr, hMemEq]
        exact hBodySem
  | .specCapCheck guard body, env, revPtes, revSpans, accCost, accCommits, accDoit, st, hRel, hView, hMeter, hLow, fault, v', obs, hEval => by
    obtain ⟨hPredLow, hBodyLow⟩ := Bool.and_eq_true_iff.mp hLow
    have hGuardTrue : evalPred v env guard = true := by
      rw [evalStepRegionAux] at hEval
      split at hEval
      · assumption
      · cases fault <;> cases hEval
    dsimp only [evalStepRegionAux] at hEval
    rw [hGuardTrue] at hEval
    simp only [↓reduceIte] at hEval
    obtain ⟨st', hBodySem, hRel'⟩ :=
      compileStepRegionAux_sound φ v body env revPtes revSpans accCost accCommits
        (accDoit && predDoitSafe guard) st hRel hView hMeter hBodyLow fault v' obs hEval
    refine ⟨st', ?_, hRel'⟩
    dsimp only [compileStepRegionAux]
    rw [compileStepPred_sound φ v env st guard hPredLow, hGuardTrue]
    exact hBodySem
  | .gammaMux guard onTrue onFalse, env, revPtes, revSpans, accCost, accCommits, accDoit, st, hRel, hView, hMeter, hLow, fault, v', obs, hEval => by
    obtain ⟨hBoth, hLowF⟩ := Bool.and_eq_true_iff.mp hLow
    obtain ⟨hPredLow, hLowT⟩ := Bool.and_eq_true_iff.mp hBoth
    dsimp only [evalStepRegionAux] at hEval
    dsimp only [compileStepRegionAux]
    rw [compileStepPred_sound φ v env st guard hPredLow]
    cases hG : evalPred v env guard with
    | true =>
      rw [hG] at hEval
      simp only [↓reduceIte] at hEval ⊢
      have hMeterT : regionCoreMemOps onTrue ≤ st.meter :=
        Nat.le_trans (Nat.le_max_left _ _) hMeter
      exact compileStepRegionAux_sound φ v onTrue env revPtes revSpans accCost accCommits
        (accDoit && predDoitSafe guard) st hRel (fun h => hView (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))) hMeterT hLowT fault v' obs hEval
    | false =>
      rw [hG] at hEval
      simp only [Bool.false_eq_true, ↓reduceIte] at hEval ⊢
      have hMeterF : regionCoreMemOps onFalse ≤ st.meter :=
        Nat.le_trans (Nat.le_max_right _ _) hMeter
      exact compileStepRegionAux_sound φ v onFalse env revPtes revSpans accCost accCommits
        (accDoit && predDoitSafe guard) st hRel (fun h => hView (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))) hMeterF hLowF fault v' obs hEval
  | .commit writes stores baseCost next, env, revPtes, revSpans, accCost, accCommits, accDoit, st, hRel, hView, hMeter, hLow, fault, v', obs, hEval => by
    cases next with
    | envCall _ _ | halt _ | haltWord _ _ | fault _ => cases hLow
    | jump tgt =>
      cases fault
      case true =>
        have fail : evalCommitStores v env v.mem stores = none := by
          dsimp only [evalStepRegionAux] at hEval
          cases hs : evalCommitStores v env v.mem stores with
          | none => rfl
          | some z =>
            rcases z with ⟨m, spans, cost, doit⟩
            rw [hs] at hEval
            dsimp only at hEval
            split at hEval <;> cases hEval
        exact ⟨_, commit_mem_fault φ v env st writes stores baseCost tgt hView hMeter hLow fail, hRel⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hEval ⊢
      simp only [CoreLowerableRegion, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hLow
      obtain ⟨⟨⟨⟨hNodup, hWritesLow⟩, hStoresLow⟩, hStoreShape⟩, hNextLow⟩ := hLow
      have hIdsEq := regWriteIds_compileRegWrites (Φ := Φ) (BitVec.ofNat 64 v.pc) env.length writes
      have hBatchEq := evalRegWriteBatch_compileRegWrites φ v env writes hWritesLow
      have hNext := compileStepTerm_sound φ v env tgt hNextLow
      have hNextShape : (evalTerm v env tgt).toBitVec = BitVec.ofNat 64 (evalTerm v env tgt).toNat :=
        by symm; apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt (evalTerm v env tgt).toBitVec.isLt
      cases stores with
      | nil =>
        dsimp only [evalStepRegionAux, evalCommitStores] at hEval
        cases hM : decide (accCost + baseCost + 0 ≤ v.meter) with
        | false => rw [hM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
        | true =>
          rw [hM] at hEval
          simp only [↓reduceIte] at hEval
          injection hEval with hOutEq _
          injection hOutEq with hv'
          subst hv'
          simp only [compileStepRegionAux.eq_5, guardStores, lowerCommit.eq_def, lowerRegisterCommit.eq_def, evalSem, splitOmegaCtx_env,
            hIdsEq, hNodup, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBatchEq, evalExpr, hNext]
          refine ⟨_, rfl, ?_, ?_, ?_⟩
          · exact hNextShape
          · intro r
            have hMap :
                writes.map (fun p => (rv64hRegId p.1, (evalTerm v env p.2).toBitVec)) =
                (writes.map (fun p => (p.1, evalTerm v env p.2))).map
                  (fun p => (rv64hRegId p.1, p.2.toBitVec)) := by
              rw [List.map_map]; rfl
            rw [hMap]
            exact applyRegUpdates_matches_updateRegs st.regs v.regs hRel.2.1 r _
          · exact hRel.2.2
      | cons stEntry restStores =>
        cases restStores with
        | cons _ _ => simp at hStoreShape
        | nil =>
          rcases stEntry with ⟨sop, addrT, valT⟩
          have hAddr := compileStepTerm_sound φ v env addrT (hStoresLow (sop, addrT, valT) (.head _)).1
          have hValLow := (hStoresLow (sop, addrT, valT) (.head _)).2
          have hValEval := compileStepTerm_sound φ v env valT hValLow
          have hMeterPos : (st.meter == 0) = false := by
            cases sop <;> simp only [regionCoreMemOps] at hMeter <;> exact beq_false_of_ne (by omega)
          dsimp only [evalStepRegionAux, evalCommitStores] at hEval
          cases sop with
          | phys64 =>
            dsimp only [rv64hSig] at hEval
            cases hM : decide (accCost + baseCost + (1 + 0) ≤ v.meter) with
            | false => rw [hM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
            | true =>
              rw [hM] at hEval
              simp only [↓reduceIte] at hEval
              injection hEval with hOutEq _
              injection hOutEq with hv'
              subst hv'
              let ψ := PhiEnv.cons (ty := .unit) (sec := .pub) () φ
              have hIdsEq := regWriteIds_compileRegWrites (Φ := (.unit, .pub) :: Φ)
                (BitVec.ofNat 64 v.pc) env.length writes
              have hBatchEq := evalRegWriteBatch_compileRegWrites ψ v env writes hWritesLow
              have hNext := compileStepTerm_sound ψ v env tgt hNextLow
              dsimp only [ψ] at hBatchEq hNext
              simp only [compileStepRegionAux.eq_5, guardStores, lowerCommit.eq_def, lowerRegisterCommit.eq_def, compileStores.eq_2, evalSem, hMeterPos,
                Bool.false_eq_true, ↓reduceIte, splitOmegaCtx_env, evalExpr,
                hIdsEq, hNodup, Bool.not_true, hBatchEq, hValEval, hAddr, hNext]
              refine ⟨_, rfl, hNextShape, ?_, ?_⟩
              · intro r
                have hMap :
                    writes.map (fun p => (rv64hRegId p.1, (evalTerm v env p.2).toBitVec)) =
                    (writes.map (fun p => (p.1, evalTerm v env p.2))).map
                      (fun p => (rv64hRegId p.1, p.2.toBitVec)) := by
                  rw [List.map_map]; rfl
                rw [hMap]
                exact applyRegUpdates_matches_updateRegs st.regs v.regs hRel.2.1 r _
              · intro a haLt
                dsimp only [writeMem]
                by_cases hEq : a = (evalTerm v env addrT).toNat
                · subst hEq
                  have hBvEq : BitVec.ofNat 64 (evalTerm v env addrT).toNat =
                      (evalTerm v env addrT).toBitVec :=
                    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (evalTerm v env addrT).toBitVec.isLt)
                  simp only [hBvEq, beq_self_eq_true, Bool.true_and, ↓reduceIte]
                  rfl
                · have hBeqF : decide ((BitVec.ofNat 64 a).toNat =
                      (evalTerm v env addrT).toBitVec.toNat) = false := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt]
                    exact decide_eq_false hEq
                  simp only [hBeqF, Bool.and_false, Bool.false_eq_true, hEq, ↓reduceIte]
                  exact hRel.2.2 a haLt
          | guestTwoStage64 =>
            dsimp only [rv64hSig] at hEval
            cases hTr : rv64hTranslateGuest v.mem (evalTerm v env addrT).toNat with
            | none => rw [hTr] at hEval; cases hEval
            | some pair =>
              rcases pair with ⟨paddr, pt⟩
              rw [hTr] at hEval
              dsimp only at hEval
              have hPermW : pt.permW = true := by
                cases hw : pt.permW with
                | true => rfl
                | false => simp [hw] at hEval
              have hv := hView (by simp [regionCoreMemOps])
              obtain ⟨hPaLt, hAddrEq⟩ := (hv.data _ _ _ hTr).2 hPermW
              have hvw : st.mem 4 (evalTerm v env addrT).toBitVec = 1 := by
                rw [hv.writeOK, guestPermission, hTr]
                dsimp only
                rw [hPermW, decide_eq_true hPaLt]
                rfl
              rw [hPermW] at hEval
              simp only [↓reduceIte] at hEval
              cases hM : decide (accCost + baseCost + (1 + 0) ≤ v.meter) with
              | false => rw [hM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
              | true =>
                rw [hM] at hEval
                simp only [↓reduceIte] at hEval
                injection hEval with hOutEq _
                injection hOutEq with hv'
                subst hv'
                have hm : 3 ≤ st.meter := hMeter
                have hMeter2 : (st.meter - 1 == 0) = false := beq_false_of_ne (by omega)
                have hMeter3 : (st.meter - 1 - 1 == 0) = false := beq_false_of_ne (by omega)
                let ψ := PhiEnv.cons (ty := .word 64) (sec := .pub) 1#64 φ
                have ha := (hStoresLow (.guestTwoStage64, addrT, valT) (.head _)).1
                have hAddr' := compileStepTerm_sound ψ v env addrT ha
                let χ := PhiEnv.cons (ty := .unit) (sec := .pub) () ψ
                have hIdsEq := regWriteIds_compileRegWrites (Φ := (.unit, .pub) :: (.word 64, .pub) :: Φ)
                  (BitVec.ofNat 64 v.pc) env.length writes
                have hBatchEq := evalRegWriteBatch_compileRegWrites χ v env writes hWritesLow
                have hNext := compileStepTerm_sound χ v env tgt hNextLow
                dsimp only [χ, ψ] at hAddr' hBatchEq hNext
                have hValPhi := compileStepTerm_sound
                  (PhiEnv.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 paddr) ψ) v env valT hValLow
                simp only [compileStepRegionAux.eq_5, guardStores]
                rw [guestGuard_pass φ v env st 4 addrT _ ha (by omega) hvw]
                simp only [lowerCommit.eq_def, lowerRegisterCommit.eq_def, compileStores.eq_3, evalSem, hMeter2, hMeter3,
                  Bool.false_eq_true, ↓reduceIte, splitOmegaCtx_env, evalExpr,
                  hIdsEq, hNodup, Bool.not_true, hBatchEq, hAddr', hNext, hAddrEq, Aurora.Core.Syntax.ByteWidth.maskWord64]
                refine ⟨_, rfl, hNextShape, ?_, ?_⟩
                · intro r
                  have hMap :
                      writes.map (fun p => (rv64hRegId p.1, (evalTerm v env p.2).toBitVec)) =
                      (writes.map (fun p => (p.1, evalTerm v env p.2))).map
                        (fun p => (rv64hRegId p.1, p.2.toBitVec)) := by
                    rw [List.map_map]; rfl
                  rw [hMap]
                  exact applyRegUpdates_matches_updateRegs st.regs v.regs hRel.2.1 r _
                · intro a haLt
                  change (if ((0 : Nat) == 0 &&
                      decide ((BitVec.ofNat 64 a).toNat = (BitVec.ofNat 64 paddr).toNat)) then
                    evalExpr (PhiEnv.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 paddr) ψ)
                      (mkCoreDeltaEnv v env) (compileStepTerm (BitVec.ofNat 64 v.pc) env.length valT)
                    else st.mem 0 (BitVec.ofNat 64 a)) = _
                  rw [hValPhi]
                  unfold writeMem
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hPaLt,
                    beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
                  by_cases hEq : a = paddr
                  · simp only [hEq, ↓reduceIte]
                    rfl
                  · simp only [hEq, ↓reduceIte]
                    exact hRel.2.2 a haLt

/-- A single emitted term simulates every successful execution at its code address. -/
theorem compileStepOpen_sound {Φ} (φ : PhiEnv Φ) (entry : BitVec 64) (reg : StepRegion rv64hSig Unit)
    (term : Term stdAlgSig Φ [] 0 0 .unit .pub) (hc : compileStepOpen entry reg = some term)
    (v v' : rv64hSig.Val) (obs : IsaStepObs Nat) (st : Aurora.Core.Syntax.MachineState)
    (hPc : BitVec.ofNat 64 v.pc = entry) (hRel : CoreStateRel v st)
    (hView : 0 < regionCoreMemOps reg → CoreGuestView v st) (hMeter : regionCoreMemOps reg ≤ st.meter)
    (hStep : evalStepRegion reg v = (.next v', obs)) :
    ∃ st', (evalSem φ .nil st term).1 = .ok () st' ∧ CoreStateRel v' st' := by
  subst entry
  unfold compileStepOpen at hc
  split at hc
  · rename_i hLow
    cases hc
    dsimp only [loadRv64hSnapshotPrologue, evalSem]
    simp only [hRel.2.1]
    exact compileStepRegionAux_sound φ v reg [] [] [] 0 0 true st hRel hView hMeter hLow false v' obs hStep
  · cases hc

theorem compileStepToCoreTerm_sound (entry : BitVec 64) (reg : StepRegion rv64hSig Unit)
    (term : CoreStep) (hc : compileStepToCoreTerm entry reg = some term)
    (v v' : rv64hSig.Val) (obs : IsaStepObs Nat) (st : Aurora.Core.Syntax.MachineState)
    (hPc : BitVec.ofNat 64 v.pc = entry) (hRel : CoreStateRel v st)
    (hView : CoreGuestView v st) (hMeter : regionCoreMemOps reg ≤ st.meter)
    (hStep : evalStepRegion reg v = (.next v', obs)) :
    ∃ st', (evalSem .nil .nil st term).1 = .ok () st' ∧ CoreStateRel v' st' :=
  compileStepOpen_sound .nil entry reg term hc v v' obs st hPc hRel (fun _ => hView) hMeter hStep

/-- Every architectural memory fault in the accepted fragment, including
inside nested lets, cap checks and branches, traps before the commit. -/
theorem compileStepToCoreTerm_mem_fault (entry : BitVec 64) (reg : StepRegion rv64hSig Unit)
    (term : CoreStep) (hc : compileStepToCoreTerm entry reg = some term)
    (v : rv64hSig.Val) (obs : IsaStepObs Nat) (st : Aurora.Core.Syntax.MachineState)
    (hPc : BitVec.ofNat 64 v.pc = entry) (hRel : CoreStateRel v st)
    (hView : CoreGuestView v st) (hMeter : regionCoreMemOps reg ≤ st.meter)
    (hStep : evalStepRegion reg v = (.fault faultMemAccess, obs)) :
    ∃ st', (evalSem .nil .nil st term).1 = .trapped .capFault st' ∧ CoreStateRel v st' := by
  subst entry
  unfold compileStepToCoreTerm compileStepOpen at hc
  split at hc
  · rename_i hLow
    cases hc
    dsimp only [loadRv64hSnapshotPrologue, evalSem]
    simp only [hRel.2.1]
    exact compileStepRegionAux_sound .nil v reg [] [] [] 0 0 true st hRel
      (fun _ => hView) hMeter hLow true v obs hStep
  · cases hc

/-- A failed direction check, including an unmapped page or a read-only
store, produces exactly one permission read and no memory, register, PC
or transcript updates. Exhaustion precedes even that probe. -/
theorem compileStepToCoreTerm_denied (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState)
    (r b : Gpr) (imm : Nat) (write : Bool) (hr : CoreStateRel v st)
    (hd : guestPermission v.mem (v.regs b + UInt64.ofNat imm).toNat write = 0) :
    let s := withGuestViews v st
    let op := if write then Rv64hOp.storeGuest64 b r imm else .loadGuest64 r b imm
    ∃ term, compileStepToCoreTerm st.pc (rv64hSem op) = some term ∧
      evalSem .nil .nil s term =
        if st.meter == 0 then (.trapped .outOfMeter s, .empty)
        else (.trapped .capFault { s with meter := st.meter - 1 },
          { Aurora.Prelude.StepObs.empty with memAccesses :=
            [⟨if write then 4 else 3, (v.regs b + UInt64.ofNat imm).toBitVec, 8, false⟩] }) := by
  intro s
  let a : StepTerm rv64hSig := .un (.addImm imm) (.reg b)
  have rg (x : Rv64hReg) : s.regs (rv64hRegId x) = (v.regs x).toBitVec := hr.2.1 x
  rw [hr.1]
  cases write with
  | false =>
    refine ⟨loadRv64hSnapshotPrologue (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0
        (rv64hSem (.loadGuest64 r b imm))), rfl, ?_⟩
    dsimp only [loadRv64hSnapshotPrologue, evalSem]
    simp only [rg, rv64hSem, compileStepRegionAux.eq_2, guardLoad]
    exact guestGuard_denied .nil v [] s 3 a _ rfl hd
  | true =>
    refine ⟨loadRv64hSnapshotPrologue (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0
        (rv64hSem (.storeGuest64 b r imm))), rfl, ?_⟩
    dsimp only [loadRv64hSnapshotPrologue, evalSem]
    simp only [rg, rv64hSem, compileStepRegionAux.eq_5, guardStores]
    exact guestGuard_denied .nil v [] s 4 a _ rfl hd

/-- Unmapped addresses fault on both instructions. Only one probe needs
to be funded, and the entire entry state except its meter survives. -/
theorem compileStepToCoreTerm_unmapped (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState)
    (r b : Gpr) (imm : Nat) (hr : CoreStateRel v st) (hm : 0 < st.meter)
    (ht : rv64hTranslateGuest v.mem (v.regs b + UInt64.ofNat imm).toNat = none) :
    let s := withGuestViews v st
    ∀ op ∈ [Rv64hOp.loadGuest64 r b imm, .storeGuest64 b r imm],
      ∃ term, compileStepToCoreTerm st.pc (rv64hSem op) = some term ∧
        (evalSem .nil .nil s term).1 = .trapped .capFault { s with meter := st.meter - 1 } := by
  intro s op h
  have denied (w : Bool) := compileStepToCoreTerm_denied v st r b imm w hr
    (by rw [guestPermission, ht])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · obtain ⟨t, hc, he⟩ := denied false
    refine ⟨t, hc, ?_⟩
    rw [he, beq_false_of_ne (Nat.ne_of_gt hm)]
    rfl
  · obtain ⟨t, hc, he⟩ := denied true
    refine ⟨t, hc, ?_⟩
    rw [he, beq_false_of_ne (Nat.ne_of_gt hm)]
    rfl

/-- A writable guest mapping still needs three core memory operations.
If the third operation is unfunded, the guard and translation reads leave
all registers, the PC, the transcript and all memory exactly as on entry. -/
theorem compileStepToCoreTerm_store_short_meter (v : rv64hSig.Val)
    (st : Aurora.Core.Syntax.MachineState) (r b : Gpr) (imm : Nat)
    (hr : CoreStateRel v st) (hm : st.meter = 2)
    (hw : guestPermission v.mem (v.regs b + UInt64.ofNat imm).toNat true = 1) :
    let s := withGuestViews v st
    ∃ term, compileStepToCoreTerm st.pc (rv64hSem (.storeGuest64 b r imm)) = some term ∧
      evalSem .nil .nil s term =
        (.trapped .outOfMeter { s with meter := 0 },
          { Aurora.Prelude.StepObs.empty with memAccesses :=
            [⟨4, (v.regs b + UInt64.ofNat imm).toBitVec, 8, false⟩,
             ⟨2, (v.regs b + UInt64.ofNat imm).toBitVec, 8, false⟩] }) := by
  intro s
  let a : StepTerm rv64hSig := .un (.addImm imm) (.reg b)
  have rg (x : Rv64hReg) : s.regs (rv64hRegId x) = (v.regs x).toBitVec := hr.2.1 x
  have ok : s.mem 4 (evalTerm v [] a).toBitVec = 1 := hw
  have two : s.meter = 2 := hm
  rw [hr.1]
  refine ⟨loadRv64hSnapshotPrologue (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0
      (rv64hSem (.storeGuest64 b r imm))), rfl, ?_⟩
  dsimp only [loadRv64hSnapshotPrologue, evalSem]
  simp only [rg]
  change evalSem .nil (mkCoreDeltaEnv v []) s
    (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0 (rv64hSem (.storeGuest64 b r imm))) = _
  have ev {Ψ} (ψ : PhiEnv Ψ) :
      evalExpr ψ (mkCoreDeltaEnv v []) (compileStepTerm (BitVec.ofNat 64 v.pc) 0 a) =
        (evalTerm v [] a).toBitVec := compileStepTerm_sound ψ v [] a (by rfl)
  dsimp only [a] at ok ev
  simp only [rv64hSem, compileStepRegionAux.eq_5, guardStores, guestGuard, lowerCommit,
    compileStores.eq_3, evalSem, splitOmegaCtx_env, evalExpr, two, ev, ok]
  rfl

/-- Even a physical store paired with a register write cannot update
the register or PC with an empty meter. -/
theorem compileStepToCoreTerm_phys_store_empty (st : Aurora.Core.Syntax.MachineState)
    (hm : st.meter = 0) :
    ∃ term, compileStepToCoreTerm st.pc
        (.commit [(.a0, .const 5)] [(.phys64, .reg .a1, .reg .a2)] 1
          (.jump (.un .add4 .pc))) = some term ∧
      evalSem .nil .nil st term = (.trapped .outOfMeter st, .empty) := by
  refine ⟨loadRv64hSnapshotPrologue (compileStepRegionAux st.pc 0
    (.commit [(.a0, .const 5)] [(.phys64, .reg .a1, .reg .a2)] 1
      (.jump (.un .add4 .pc)))), rfl, ?_⟩
  simp only [loadRv64hSnapshotPrologue, compileStepRegionAux, guardStores,
    lowerCommit, compileStores.eq_2, evalSem, splitOmegaCtx_env, hm]
  rfl

theorem compileTableStepToCoreTerm_sound (s s' : Rv64hState) (op : Rv64hOp)
    (st : Aurora.Core.Syntax.MachineState) (term : CoreStep)
    (hc : compileStepToCoreTerm (BitVec.ofNat 64 s.val.pc) (rv64hSem op) = some term)
    (hFetch : rv64hMachine.fetch s = some op) (hStep : rv64hMachine.step s = .next s')
    (hRel : CoreStateRel s.val st) (hView : CoreGuestView s.val st)
    (hMeter : regionCoreMemOps (rv64hSem op) ≤ st.meter) :
    ∃ st', (evalSem .nil .nil st term).1 = .ok () st' ∧ CoreStateRel s'.val st' := by
  have h := rv64hTable.sound s op hFetch
  rw [hStep] at h
  exact compileStepToCoreTerm_sound _ _ _ hc s.val s'.val
    (evalStepRegion (rv64hSem op) s.val).2 st rfl hRel hView hMeter (by
      change IsaStepOutcome.next s'.val = (evalStepRegion (rv64hSem op) s.val).1 at h
      rw [h])

/-- The machine reference step and lowered term agree on memory faults,
with preservation of the architectural pre-state. -/
theorem compileTableStepToCoreTerm_mem_fault (s : Rv64hState) (op : Rv64hOp)
    (st : Aurora.Core.Syntax.MachineState) (term : CoreStep)
    (hc : compileStepToCoreTerm (BitVec.ofNat 64 s.val.pc) (rv64hSem op) = some term)
    (hFetch : rv64hMachine.fetch s = some op)
    (hStep : rv64hMachine.step s = .fault faultMemAccess)
    (hRel : CoreStateRel s.val st) (hView : CoreGuestView s.val st)
    (hMeter : regionCoreMemOps (rv64hSem op) ≤ st.meter) :
    ∃ st', (evalSem .nil .nil st term).1 = .trapped .capFault st' ∧ CoreStateRel s.val st' := by
  have h := rv64hTable.sound s op hFetch
  rw [hStep] at h
  exact compileStepToCoreTerm_mem_fault _ _ _ hc s.val
    (evalStepRegion (rv64hSem op) s.val).2 st rfl hRel hView hMeter (by
      change IsaStepOutcome.fault faultMemAccess = (evalStepRegion (rv64hSem op) s.val).1 at h
      rw [h])

theorem aul4_rv64h_trap_entry_verified
    (s : Rv64hState) (badVaddr guestPaddr : UInt64) (isWrite : Bool)
    (hFetch : s.code s.val.pc = some (.guestPageFaultTrap badVaddr guestPaddr isWrite))
    (hGuest : s.val.regs .vBit = 1) (hMeter : 1 ≤ s.val.meter) :
    ∃ (s' : Rv64hState) (obs : IsaStepObs Nat),
      rv64hMachine.step s = .next s' ∧
      evalStepRegion (rv64hSem (.guestPageFaultTrap badVaddr guestPaddr isWrite)) s.val =
        (.next s'.val, obs) ∧ obs.isClean = true ∧
      s'.val.pc = (u64And (s.val.regs .stvec) 0xfffffffffffffffc).toNat ∧
      s'.val.regs .priv = 1 ∧ s'.val.regs .vBit = 0 ∧
      s'.val.regs .sepc = UInt64.ofNat s.val.pc ∧
      s'.val.regs .scause = guestFaultCause isWrite ∧
      s'.val.regs .stval = badVaddr ∧ s'.val.regs .htval = u64Shr2 guestPaddr ∧
      s'.val.regs .sstatus = trapStatus (s.val.regs .sstatus) (s.val.regs .priv) ∧
      s'.val.regs .hstatus = trapHstatus (s.val.regs .hstatus) 1 (s.val.regs .priv) ∧
      s'.val.regs .vsstatus = s.val.regs .vsstatus ∧
      s'.val.regs .vsepc = s.val.regs .vsepc ∧ s'.val.regs .a0 = s.val.regs .a0 := by
  dsimp only [rv64hMachine, rv64hRefStep, evalStepRegion, rv64hSem, evalStepRegionAux,
    evalCommitStores, Nat.zero_add, Nat.add_zero]
  rw [hFetch, decide_eq_true hMeter]
  simp only [↓reduceIte, evalTerm, rv64hSig, List.map, hGuest]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] def rv64hTrapCoreTerm (pc : BitVec 64) (va pa : UInt64) (wr : Bool) : CoreStep :=
  (compileStepToCoreTerm pc (rv64hSem (.guestPageFaultTrap va pa wr))).get (by rfl)

theorem rv64hTrapCoreTerm_eval_sound (s : Rv64hState) (va pa : UInt64) (wr : Bool)
    (st : Aurora.Core.Syntax.MachineState)
    (hf : s.code s.val.pc = some (.guestPageFaultTrap va pa wr))
    (hg : s.val.regs .vBit = 1) (hm : 1 ≤ s.val.meter) (hr : CoreStateRel s.val st) :
    ∃ s' t, rv64hMachine.step s = .next s' ∧
      (evalSem .nil .nil st (rv64hTrapCoreTerm st.pc va pa wr)).1 = .ok () t ∧
      CoreStateRel s'.val t ∧ t.pc = (u64And (s.val.regs .stvec) 0xfffffffffffffffc).toBitVec ∧
      t.regs 100 = 1 ∧ t.regs 101 = 0 ∧ t.regs 105 = st.pc ∧
      t.regs 106 = (guestFaultCause wr).toBitVec ∧ t.regs 107 = va.toBitVec ∧
      t.regs 108 = (u64Shr2 pa).toBitVec ∧
      t.regs 102 = (trapStatus (s.val.regs .sstatus) (s.val.regs .priv)).toBitVec ∧
      t.regs 111 = (trapHstatus (s.val.regs .hstatus) 1 (s.val.regs .priv)).toBitVec ∧ t.regs 103 = st.regs 103 := by
  obtain ⟨s', obs, hs, he, _, hpc, hp, hv, ep, sc, tv, ht, ss, hh, vs, _⟩ :=
    aul4_rv64h_trap_entry_verified s va pa wr hf hg hm
  obtain ⟨t, hrun, rel⟩ := compileStepOpen_sound .nil st.pc
    (rv64hSem (.guestPageFaultTrap va pa wr)) (rv64hTrapCoreTerm st.pc va pa wr)
    rfl s.val s'.val obs st hr.1.symm hr (by intro h; cases h) (Nat.zero_le _) he
  have pcEq : t.pc = (u64And (s.val.regs .stvec) 0xfffffffffffffffc).toBitVec := by
    rw [rel.1, hpc]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (u64And (s.val.regs .stvec) 0xfffffffffffffffc).toBitVec.isLt)
  have reg (r : Rv64hReg) {x : UInt64} (e : s'.val.regs r = x) :
      t.regs (rv64hRegId r) = x.toBitVec := (rel.2.1 r).trans (congrArg UInt64.toBitVec e)
  exact ⟨s', t, hs, hrun, rel, pcEq, reg .priv hp, reg .vBit hv, (reg .sepc ep).trans hr.1.symm,
    reg .scause sc, reg .stval tv, reg .htval ht, reg .sstatus ss, reg .hstatus hh,
    (reg .vsstatus vs).trans (hr.2.1 .vsstatus).symm⟩

theorem compileStepToCoreTerm_cap_failure (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState)
    (g : StepPred rv64hSig) (b : StepRegion rv64hSig Unit) (term : CoreStep)
    (hr : CoreStateRel v st) (hf : evalPred v [] g = false)
    (hc : compileStepToCoreTerm (BitVec.ofNat 64 v.pc) (.specCapCheck g b) = some term) :
    (evalSem .nil .nil st term).1 = .trapped .capFault st := by
  unfold compileStepToCoreTerm compileStepOpen at hc
  split at hc
  · rename_i h
    cases hc
    dsimp only [loadRv64hSnapshotPrologue, evalSem]
    simp only [hr.2.1]
    change (evalSem .nil (mkCoreDeltaEnv v []) st
      (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0 (.specCapCheck g b))).1 = _
    have he := compileStepPred_sound .nil v [] st g (Bool.and_eq_true_iff.mp h).1
      (compileStepRegionAux (BitVec.ofNat 64 v.pc) 0 b) (capFailure 17)
    rw [hf] at he
    exact he
  · cases hc

theorem unsupported_step_operators_rejected :
    compileStepToCoreTerm 0 (.commit [] [] 1 (.jump (.bin .udivVarTime .pc .pc))) = none ∧
    compileStepToCoreTerm 0 (.commit [] [] 1 (.jump (.un .shr2 .pc))) = none ∧
    compileStepToCoreTerm 0 (.commit [] [] 1 (.jump (.select .eqWord .pc .pc .pc (.const 0)))) = none :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Lift

end
