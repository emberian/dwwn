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

/-! ### 7.2 Genuine Machine-Table Hoisted Two-Stage TLB Weld (`aul4_hoisted_tlb_region_weld`) -/

/-- Context bundling `Aul4` two-stage page-table roots and physical memory for lifted regions. -/
structure Aul4TlbContext where
  vsSpec : RadixWalkSpec
  gSpec  : RadixWalkSpec
  vsRoot : Nat
  gRoot  : Nat
  mem₀   : PhysMem

/-- Agreement between a full-walk RV64-H state (`tlbOpt = none`) and a hoisted-TLB RV64-H state
(`tlbOpt = some lut`) sharing identical architectural state (`pc`, `regs`, `meter`, `phys`, roots). -/
@[expose] def HoistedValAgree (ctx : Aul4TlbContext) (lut : TlbLut)
    (vFull vHoist : rv64hSig.Val) : Prop :=
  vFull.pc = vHoist.pc ∧
  vFull.regs = vHoist.regs ∧
  vFull.meter = vHoist.meter ∧
  vFull.mem.vsSpec = ctx.vsSpec ∧
  vFull.mem.gSpec = ctx.gSpec ∧
  vFull.mem.vsRoot = ctx.vsRoot ∧
  vFull.mem.gRoot = ctx.gRoot ∧
  vFull.mem.tlbOpt = none ∧
  vHoist.mem = { vFull.mem with tlbOpt := some lut } ∧
  (∀ vpn : Nat,
    walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot vFull.mem.phys vpn =
      walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn)

/-- Predicate stating that every guest virtual address accessed by a single `StepRegion` on `v`
has its VPN cached in `lut` with its entry-state two-stage translation. -/
@[expose] def LutCoversStepRegion (ctx : Aul4TlbContext) (lut : TlbLut)
    (v : rv64hSig.Val) : List UInt64 → StepRegion rv64hSig Unit → Prop
  | env, .letVal _ rhs body =>
    LutCoversStepRegion ctx lut v (evalTerm v env rhs :: env) body
  | env, .letLoad _ lop addrT body =>
    let va := (evalTerm v env addrT).toNat
    let vpn := va / (2 ^ ctx.vsSpec.pageOffsetBits)
    (lop = .guestTwoStage64 →
      lookupTlbLut vpn lut =
        some (walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn).1) ∧
    match rv64hSig.evalLoad lop v.mem va with
    | none => True
    | some (loaded, _, _) => LutCoversStepRegion ctx lut v (loaded :: env) body
  | env, .specCapCheck guard body =>
    evalPred v env guard = true → LutCoversStepRegion ctx lut v env body
  | env, .gammaMux guard onTrue onFalse =>
    (evalPred v env guard = true → LutCoversStepRegion ctx lut v env onTrue) ∧
    (evalPred v env guard = false → LutCoversStepRegion ctx lut v env onFalse)
  | env, .commit _ stores _ _ =>
    ∀ s, s ∈ stores → s.1 = .guestTwoStage64 →
      let va := (evalTerm v env s.2.1).toNat
      let vpn := va / (2 ^ ctx.vsSpec.pageOffsetBits)
      lookupTlbLut vpn lut =
        some (walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn).1

/-- Multi-step LUT coverage along a residualized `StepRegion` sequence. -/
@[expose] def LutCoversResidual (ctx : Aul4TlbContext) (lut : TlbLut) :
    List (Nat × StepRegion rv64hSig Unit) → rv64hSig.Val → Prop
  | [], _ => True
  | (_, reg) :: rest, v =>
    LutCoversStepRegion ctx lut v [] reg ∧
    ∀ v' obs, evalStepRegion reg v = (.next v', obs) → LutCoversResidual ctx lut rest v'

private theorem evalTerm_eq_of_hoistedAgree (ctx : Aul4TlbContext) (lut : TlbLut)
    (vFull vHoist : rv64hSig.Val) (hAg : HoistedValAgree ctx lut vFull vHoist)
    (env : List UInt64) :
    (t : StepTerm rv64hSig) → evalTerm vHoist env t = evalTerm vFull env t
  | .reg r => by simp only [evalTerm, hAg.2.1]
  | .pc => by simp only [evalTerm, hAg.1]
  | .const _ => rfl
  | .bvar _ => rfl
  | .un op a => congrArg (rv64hSig.evalOp1 op) (evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env a)
  | .bin op a b => by
    simp only [evalTerm,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env a,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env b]
  | .select op c₁ c₂ t₁ t₂ => by
    simp only [evalTerm,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env c₁,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env c₂,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env t₁,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env t₂]

private theorem evalPred_eq_of_hoistedAgree (ctx : Aul4TlbContext) (lut : TlbLut)
    (vFull vHoist : rv64hSig.Val) (hAg : HoistedValAgree ctx lut vFull vHoist)
    (env : List UInt64) :
    (p : StepPred rv64hSig) → evalPred vHoist env p = evalPred vFull env p
  | .litBool _ => rfl
  | .cmp op a b => by
    simp only [evalPred,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env a,
      evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env b]
  | .pnot p => congrArg (!·) (evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env p)
  | .pand p q => by
    simp only [evalPred,
      evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env p,
      evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env q]
  | .por p q => by
    simp only [evalPred,
      evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env p,
      evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env q]

private theorem rv64hTranslateGuest_hoisted_eq (ctx : Aul4TlbContext) (lut : TlbLut)
    (mFull mHoist : Rv64hMem) (vaddr : Nat)
    (hVs : mFull.vsSpec = ctx.vsSpec) (hG : mFull.gSpec = ctx.gSpec)
    (hVsR : mFull.vsRoot = ctx.vsRoot) (hGR : mFull.gRoot = ctx.gRoot)
    (hTlbF : mFull.tlbOpt = none)
    (hHoist : mHoist = { mFull with tlbOpt := some lut })
    (hTraceEq : walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot mFull.phys
      (vaddr / (2 ^ ctx.vsSpec.pageOffsetBits)) =
      walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀
        (vaddr / (2 ^ ctx.vsSpec.pageOffsetBits)))
    (hLut : lookupTlbLut (vaddr / (2 ^ ctx.vsSpec.pageOffsetBits)) lut =
      some (walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀
        (vaddr / (2 ^ ctx.vsSpec.pageOffsetBits))).1) :
    rv64hTranslateGuest mHoist vaddr = rv64hTranslateGuest mFull vaddr := by
  subst hHoist
  unfold rv64hTranslateGuest
  rw [hTlbF, hVs, hG, hVsR, hGR]
  unfold walkTwoStage
  dsimp only
  rw [show ctx.vsSpec.dataPolicy.pageOffsetBits = ctx.vsSpec.pageOffsetBits from rfl, hLut, hTraceEq]
  cases (walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀
    (vaddr / 2 ^ ctx.vsSpec.pageOffsetBits)).1 <;> rfl

/-- Only actual writes can invalidate cached translations. Reads may inspect
the page tables, even at the same physical address as a cached PTE. -/
@[expose] def IsaStepObs.writesAvoid (o : IsaStepObs Nat) (protectedSpan : Nat → Nat → Prop) : Prop :=
  ∀ i sp, o.memAccesses[i]? = some sp → o.isWrite i = true → ¬ protectedSpan sp.1 sp.2

@[expose] def WritesDisjointFrom (protectedSpan : Nat → Nat → Prop)
    (tr : List (IsaStepObs Nat)) : Prop :=
  ∀ obs, obs ∈ tr → obs.writesAvoid protectedSpan

private theorem writesAvoid_store {o : IsaStepObs Nat} {P : Nat → Nat → Prop}
    (h : o.writesAvoid P) (rev spans : List (Nat × Nat))
    (hm : o.memAccesses = (prependRev spans rev).reverse)
    (hw : o.writeCount = spans.length) (sp : Nat × Nat) (hs : sp ∈ spans) :
    ¬ P sp.1 sp.2 := by
  rw [reverse_prependRev] at hm
  obtain ⟨i, hi, hsp⟩ := List.mem_iff_getElem.mp hs
  apply h (rev.reverse.length + i) sp
  · rw [hm, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi, hsp]
  · unfold IsaStepObs.isWrite
    rw [hm, hw, List.length_append, Nat.add_sub_cancel]
    exact decide_eq_true ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

private theorem store_keeps_lut (op : Rv64hStoreOp) (m : Rv64hMem) (a w : UInt64)
    (m' : Rv64hMem) (spans : List (Nat × Nat)) (cost : Nat)
    (h : rv64hSig.evalStore op m a.toNat w = some (m', spans, cost)) :
    m'.tlbOpt = m.tlbOpt := by
  cases op with
  | phys64 => cases h; rfl
  | guestTwoStage64 =>
    dsimp only [rv64hSig] at h
    split at h
    · cases h
    · split at h <;> cases h
      rfl

private theorem hoisted_commitPtes (v : rv64hSig.Val) (env : List UInt64)
    (lut : TlbLut) (h : v.mem.tlbOpt = some lut)
    (stores : List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig)) :
    commitPtes v env stores = [] := by
  let probe : Rv64hStoreOp → Rv64hMem → Nat → List Nat :=
    fun op m a => match op with
      | .phys64 => []
      | .guestTwoStage64 => rv64hPteReads m a
  suffices ∀ m : Rv64hMem, m.tlbOpt = some lut →
      storeWalks probe v env m stores = [] from this v.mem h
  induction stores with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    obtain ⟨op, addr, rhs⟩ := s
    intro m hm
    have hp : ∀ a, probe op m a = [] := by
      intro a
      cases op <;> simp only [probe, rv64hPteReads, hm]
    rw [storeWalks]
    simp only [hp, List.nil_append]
    split
    · rfl
    · split
      · rfl
      · rename_i m' spans cost he
        exact ih m' ((store_keeps_lut op m (evalTerm v env addr) (evalTerm v env rhs)
          m' spans cost he).trans hm)

private theorem evalCommitStores_hoisted_agree (ctx : Aul4TlbContext) (lut : TlbLut)
    (vFull vHoist : rv64hSig.Val) (hAg : HoistedValAgree ctx lut vFull vHoist)
    (env : List UInt64) :
    (stores : List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig)) →
    (mFull mHoist : Rv64hMem) →
    mFull.vsSpec = ctx.vsSpec → mFull.gSpec = ctx.gSpec →
    mFull.vsRoot = ctx.vsRoot → mFull.gRoot = ctx.gRoot →
    mFull.tlbOpt = none →
    mHoist = { mFull with tlbOpt := some lut } →
    (∀ vpn, walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot mFull.phys vpn =
            walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn) →
    (∀ s, s ∈ stores → s.1 = .guestTwoStage64 →
      lookupTlbLut ((evalTerm vFull env s.2.1).toNat / (2 ^ ctx.vsSpec.pageOffsetBits)) lut =
        some (walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀
          ((evalTerm vFull env s.2.1).toNat / (2 ^ ctx.vsSpec.pageOffsetBits))).1) →
    ∀ mFull' spans cost doit,
      evalCommitStores vFull env mFull stores = some (mFull', spans, cost, doit) →
      (∀ sp, sp ∈ spans → ¬ pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ sp.1 sp.2) →
      evalCommitStores vHoist env mHoist stores =
        some ({ mFull' with tlbOpt := some lut }, spans, cost, doit) ∧
      mFull'.vsSpec = ctx.vsSpec ∧ mFull'.gSpec = ctx.gSpec ∧
      mFull'.vsRoot = ctx.vsRoot ∧ mFull'.gRoot = ctx.gRoot ∧
      mFull'.tlbOpt = none ∧
      (∀ vpn, walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot mFull'.phys vpn =
              walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn)
  | [], mFull, mHoist, hVs, hG, hVsR, hGR, hTlbF, hHoist, hTrEq, _, mFull', spans, cost, doit, hEval, _ => by
    injection hEval with hTup
    rcases Prod.mk.inj hTup with ⟨rfl, hRest⟩
    rcases Prod.mk.inj hRest with ⟨rfl, hRest2⟩
    rcases Prod.mk.inj hRest2 with ⟨rfl, rfl⟩
    subst hHoist
    exact ⟨rfl, hVs, hG, hVsR, hGR, hTlbF, hTrEq⟩
  | (sop, addrT, valT) :: rest, mFull, mHoist, hVs, hG, hVsR, hGR, hTlbF, hHoist, hTrEq, hCov,
      mFull', spans, cost, doit, hEval, hDisj => by
    have hAddrTermEq := evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env addrT
    have hValTermEq := evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env valT
    dsimp only [evalCommitStores] at hEval ⊢
    rw [hAddrTermEq, hValTermEq]
    cases sop with
    | phys64 =>
      dsimp only [rv64hSig] at hEval ⊢
      cases hRest : evalCommitStores vFull env { mFull with phys := writeMem mFull.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT) } rest with
      | none => rw [hRest] at hEval; cases hEval
      | some restQuad =>
        rcases restQuad with ⟨m2, sp2, c2, d2⟩
        rw [hRest] at hEval
        injection hEval with hTup
        rcases Prod.mk.inj hTup with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hNotPte0 : ¬ pteFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀
            (evalTerm vFull env addrT).toNat :=
          hDisj ((evalTerm vFull env addrT).toNat, 8) (.head _)
        have hNotPteCur : ¬ pteFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot mFull.phys
            (evalTerm vFull env addrT).toNat := by
          intro ⟨q, hq⟩; rw [hTrEq q] at hq; exact hNotPte0 ⟨q, hq⟩
        have hTr1 : ∀ vpn,
            walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot
              (writeMem mFull.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT)) vpn =
            walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn := by
          intro vpn
          rw [walkTwoStagePageTrace_writeMem_non_pte ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot
                mFull.phys _ _ hNotPteCur vpn]
          exact hTrEq vpn
        have hRestDisj : ∀ sp, sp ∈ sp2 → ¬ pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ sp.1 sp.2 :=
          fun sp hsp => hDisj sp (.tail _ hsp)
        have hHoist1 : { mHoist with phys := writeMem mHoist.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT) } =
            { ({ mFull with phys := writeMem mFull.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT) }) with tlbOpt := some lut } := by
          subst hHoist; rfl
        obtain ⟨hRec, hOut⟩ := evalCommitStores_hoisted_agree ctx lut vFull vHoist hAg env rest
          { mFull with phys := writeMem mFull.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT) }
          { mHoist with phys := writeMem mHoist.phys (evalTerm vFull env addrT).toNat (evalTerm vFull env valT) }
          hVs hG hVsR hGR hTlbF hHoist1 hTr1
          (fun s hs => hCov s (.tail _ hs))
          m2 sp2 c2 d2 hRest hRestDisj
        rw [hRec]
        exact ⟨rfl, hOut⟩
    | guestTwoStage64 =>
      dsimp only [rv64hSig] at hEval ⊢
      have hLutEq := hCov (.guestTwoStage64, addrT, valT) (.head _) rfl
      have hTransEq := rv64hTranslateGuest_hoisted_eq ctx lut mFull mHoist
        (evalTerm vFull env addrT).toNat hVs hG hVsR hGR hTlbF hHoist (hTrEq _) hLutEq
      rw [hTransEq]
      cases hTr : rv64hTranslateGuest mFull (evalTerm vFull env addrT).toNat with
      | none => rw [hTr] at hEval; cases hEval
      | some pair =>
        rcases pair with ⟨paddr, pt⟩
        rw [hTr] at hEval
        dsimp only at hEval ⊢
        cases hPermW : pt.permW with
        | false => rw [hPermW] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
        | true =>
          rw [hPermW] at hEval
          simp only [↓reduceIte] at hEval ⊢
          cases hRest : evalCommitStores vFull env { mFull with phys := writeMem mFull.phys paddr (evalTerm vFull env valT) } rest with
          | none => rw [hRest] at hEval; cases hEval
          | some restQuad =>
            rcases restQuad with ⟨m2, sp2, c2, d2⟩
            rw [hRest] at hEval
            injection hEval with hTup
            rcases Prod.mk.inj hTup with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            have hNotPte0 : ¬ pteFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ paddr :=
              hDisj (paddr, 8) (.head _)
            have hNotPteCur : ¬ pteFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot mFull.phys paddr := by
              intro ⟨q, hq⟩; rw [hTrEq q] at hq; exact hNotPte0 ⟨q, hq⟩
            have hTr1 : ∀ vpn,
                walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot
                  (writeMem mFull.phys paddr (evalTerm vFull env valT)) vpn =
                walkTwoStagePageTrace ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ vpn := by
              intro vpn
              rw [walkTwoStagePageTrace_writeMem_non_pte ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot
                    mFull.phys paddr _ hNotPteCur vpn]
              exact hTrEq vpn
            have hRestDisj : ∀ sp, sp ∈ sp2 → ¬ pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ sp.1 sp.2 :=
              fun sp hsp => hDisj sp (.tail _ hsp)
            have hHoist1 : { mHoist with phys := writeMem mHoist.phys paddr (evalTerm vFull env valT) } =
                { ({ mFull with phys := writeMem mFull.phys paddr (evalTerm vFull env valT) }) with tlbOpt := some lut } := by
              subst hHoist; rfl
            obtain ⟨hRec, hOut⟩ := evalCommitStores_hoisted_agree ctx lut vFull vHoist hAg env rest
              { mFull with phys := writeMem mFull.phys paddr (evalTerm vFull env valT) }
              { mHoist with phys := writeMem mHoist.phys paddr (evalTerm vFull env valT) }
              hVs hG hVsR hGR hTlbF hHoist1 hTr1
              (fun s hs => hCov s (.tail _ hs))
              m2 sp2 c2 d2 hRest hRestDisj
            rw [hRec]
            exact ⟨rfl, hOut⟩

private theorem evalStepRegionAux_hoisted_agree (ctx : Aul4TlbContext) (lut : TlbLut)
    (vFull vHoist : rv64hSig.Val) (hAg : HoistedValAgree ctx lut vFull vHoist) :
    (reg : StepRegion rv64hSig Unit) →
    (env : List UInt64) → (revSpans : List (Nat × Nat)) →
    (accCost accCommits : Nat) → (accDoit : Bool) → (revPtes : List Nat) →
    LutCoversStepRegion ctx lut vFull env reg →
    ∀ vFull' obs,
      evalStepRegionAux vFull env revSpans accCost accCommits accDoit reg revPtes = (.next vFull', obs) →
      obs.writesAvoid (pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀) →
      ∃ vHoist',
        evalStepRegionAux vHoist env revSpans accCost accCommits accDoit reg = (.next vHoist', obs.dataObs) ∧
        HoistedValAgree ctx lut vFull' vHoist'
  | .letVal pol rhs body, env, revSpans, accCost, accCommits, accDoit, revPtes, hCov, vFull', obs, hEval, hDisj => by
    dsimp only [evalStepRegionAux] at hEval ⊢
    rw [evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env rhs]
    exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg body
      (evalTerm vFull env rhs :: env) revSpans accCost (accCommits + polarityCommitCost pol)
      (accDoit && termDoitSafe rhs) revPtes hCov vFull' obs hEval hDisj
  | .letLoad pol lop addrT body, env, revSpans, accCost, accCommits, accDoit, revPtes, hCov, vFull', obs, hEval, hDisj => by
    obtain ⟨hCovHead, hCovRest⟩ := hCov
    unfold evalStepRegionAux at hEval ⊢
    rw [evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env addrT]
    cases lop with
    | phys64 =>
      dsimp only [rv64hSig] at hEval hCovRest ⊢
      rw [hAg.2.2.2.2.2.2.2.2.1]
      exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg body
        (vFull.mem.phys (evalTerm vFull env addrT).toNat :: env)
        (prependRev [((evalTerm vFull env addrT).toNat, 8)] revSpans) (accCost + 1)
        (accCommits + polarityCommitCost pol) (accDoit && termDoitSafe addrT)
        _ hCovRest vFull' obs hEval hDisj
    | guestTwoStage64 =>
      dsimp only [rv64hSig] at hEval hCovRest ⊢
      have hTrEq := rv64hTranslateGuest_hoisted_eq ctx lut vFull.mem vHoist.mem
        (evalTerm vFull env addrT).toNat hAg.2.2.2.1 hAg.2.2.2.2.1 hAg.2.2.2.2.2.1
        hAg.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.1
        (hAg.2.2.2.2.2.2.2.2.2 _) (hCovHead rfl)
      rw [hTrEq, hAg.2.2.2.2.2.2.2.2.1]
      cases hTr : rv64hTranslateGuest vFull.mem (evalTerm vFull env addrT).toNat with
      | none => rw [hTr] at hEval; cases hEval
      | some pr =>
        rcases pr with ⟨pa, pt⟩
        rw [hTr] at hEval hCovRest
        dsimp only at hEval hCovRest ⊢
        cases hR : pt.permR with
        | false => rw [hR] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
        | true =>
          rw [hR] at hEval hCovRest
          simp only [↓reduceIte] at hEval hCovRest ⊢
          exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg body
            (vFull.mem.phys pa :: env) (prependRev [(pa, 8)] revSpans) (accCost + 1)
            (accCommits + polarityCommitCost pol) (accDoit && termDoitSafe addrT)
            _ hCovRest vFull' obs hEval hDisj
  | .specCapCheck guard body, env, revSpans, accCost, accCommits, accDoit, revPtes, hCov, vFull', obs, hEval, hDisj => by
    dsimp only [evalStepRegionAux] at hEval ⊢
    rw [evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env guard]
    cases hG : evalPred vFull env guard with
    | false => rw [hG] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
    | true =>
      rw [hG] at hEval
      simp only [↓reduceIte] at hEval ⊢
      exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg body env revSpans
        accCost accCommits (accDoit && predDoitSafe guard) revPtes (hCov hG) vFull' obs hEval hDisj
  | .gammaMux guard onTrue onFalse, env, revSpans, accCost, accCommits, accDoit, revPtes, hCov, vFull', obs, hEval, hDisj => by
    dsimp only [evalStepRegionAux] at hEval ⊢
    rw [evalPred_eq_of_hoistedAgree ctx lut vFull vHoist hAg env guard]
    cases hG : evalPred vFull env guard with
    | true =>
      rw [hG] at hEval
      simp only [↓reduceIte] at hEval ⊢
      exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg onTrue env revSpans
        accCost accCommits (accDoit && predDoitSafe guard) revPtes (hCov.1 hG) vFull' obs hEval hDisj
    | false =>
      rw [hG] at hEval
      simp only [Bool.false_eq_true, ↓reduceIte] at hEval ⊢
      exact evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg onFalse env revSpans
        accCost accCommits (accDoit && predDoitSafe guard) revPtes (hCov.2 hG) vFull' obs hEval hDisj
  | .commit writes stores baseCost next, env, revSpans, accCost, accCommits, accDoit, revPtes, hCov, vFull', obs, hEval, hDisj => by
    dsimp only [evalStepRegionAux] at hEval ⊢
    cases hSt : evalCommitStores vFull env vFull.mem stores with
    | none => rw [hSt] at hEval; cases hEval
    | some quad =>
      rcases quad with ⟨mFull', storeSpans, storeCost, storesDoit⟩
      rw [hSt] at hEval
      dsimp only at hEval
      cases hM : decide (accCost + baseCost + storeCost ≤ vFull.meter) with
      | false => rw [hM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
      | true =>
        rw [hM] at hEval
        simp only [↓reduceIte] at hEval
        cases next with
        | envCall _ _ | halt _ | haltWord _ _ | fault _ => cases hEval
        | jump tgt =>
          injection hEval with hOutEq hObsEq
          injection hOutEq with hv'
          subst hv'; subst hObsEq
          have hStoreDisj : ∀ sp, sp ∈ storeSpans →
              ¬ pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ sp.1 sp.2 := by
            intro sp hsp
            exact writesAvoid_store hDisj revSpans storeSpans rfl rfl sp hsp
          obtain ⟨hStHoist, hVs', hG', hVsR', hGR', hTlb', hTr'⟩ :=
            evalCommitStores_hoisted_agree ctx lut vFull vHoist hAg env stores
              vFull.mem vHoist.mem hAg.2.2.2.1 hAg.2.2.2.2.1 hAg.2.2.2.2.2.1 hAg.2.2.2.2.2.2.1
              hAg.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.2 hCov
              mFull' storeSpans storeCost storesDoit hSt hStoreDisj
          have hNoWalk := hoisted_commitPtes vHoist env lut
            (by rw [hAg.2.2.2.2.2.2.2.2.1]) stores
          rw [hStHoist, hNoWalk]
          dsimp only
          have hWritesEq :
              writes.map (fun p => (p.1, evalTerm vHoist env p.2)) =
              writes.map (fun p => (p.1, evalTerm vFull env p.2)) := by
            apply List.map_congr_left
            intro p _
            exact congrArg (Prod.mk p.1) (evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env p.2)
          rw [hWritesEq, evalTerm_eq_of_hoistedAgree ctx lut vFull vHoist hAg env tgt,
            ← hAg.1, ← hAg.2.1, ← hAg.2.2.1, hM]
          simp only [↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, hVs', hG', hVsR', hGR', hTlb', rfl, hTr'⟩

private theorem evalResidualSteps_hoisted_agree (ctx : Aul4TlbContext) (lut : TlbLut) :
    (steps : List (Nat × StepRegion rv64hSig Unit)) →
    (vFull vHoist : rv64hSig.Val) →
    HoistedValAgree ctx lut vFull vHoist →
    LutCoversResidual ctx lut steps vFull →
    ∀ vFull' tr,
      evalResidualSteps steps vFull = some (vFull', tr) →
      WritesDisjointFrom (pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀) tr →
      ∃ vHoist',
        evalResidualSteps steps vHoist = some (vHoist', tr.map IsaStepObs.dataObs) ∧
        HoistedValAgree ctx lut vFull' vHoist'
  | [], vFull, vHoist, hAg, _, vFull', tr, hEval, _ => by
    injection hEval with hPair
    rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
    exact ⟨vHoist, rfl, hAg⟩
  | (expectedPc, reg) :: rest, vFull, vHoist, hAg, hCov, vFull', tr, hEval, hDisj => by
    obtain ⟨hCovHead, hCovTail⟩ := hCov
    unfold evalResidualSteps at hEval ⊢
    rw [← hAg.1]
    cases hPc : rv64hSig.addrEq vFull.pc expectedPc with
    | false => rw [hPc] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval; cases hEval
    | true =>
      rw [hPc] at hEval
      simp only [↓reduceIte] at hEval ⊢
      cases hStep : evalStepRegion reg vFull with
      | mk out1 obs1 =>
        rw [hStep] at hEval
        cases out1 with
        | envCall _ _ | halted _ _ | fault _ => cases hEval
        | next vMidFull =>
          dsimp only at hEval
          cases hRest : evalResidualSteps rest vMidFull with
          | none => rw [hRest] at hEval; cases hEval
          | some tailPair =>
            rcases tailPair with ⟨vTailFull, trTail⟩
            rw [hRest] at hEval
            injection hEval with hPair
            rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
            have hDisjHead := hDisj obs1 (.head _)
            have hDisjTail : WritesDisjointFrom
                (pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀) trTail :=
              fun o ho => hDisj o (.tail _ ho)
            obtain ⟨vMidHoist, hStepHoist, hAgMid⟩ :=
              evalStepRegionAux_hoisted_agree ctx lut vFull vHoist hAg reg [] [] 0 0 true []
                hCovHead vMidFull obs1 hStep hDisjHead
            obtain ⟨vFinalHoist, hRestHoist, hAgFinal⟩ :=
              evalResidualSteps_hoisted_agree ctx lut rest vMidFull vMidHoist hAgMid
                (hCovTail vMidFull obs1 hStep) vTailFull trTail hRest hDisjTail
            refine ⟨vFinalHoist, ?_, hAgFinal⟩
            unfold evalStepRegion
            rw [hStepHoist]
            dsimp only
            rw [hRestHoist]
            rfl

/-- Hoisting preserves every data span, direction, cycle charge, capability
and control observation, and removes precisely the implicit page-table probes.
Only committed stores must avoid the byte footprint of the original tables. -/
theorem aul4_hoisted_tlb_region_weld
    (ctx : Aul4TlbContext) (regionOps : List RegionOp)
    (R : ResidualBlock rv64hSig Unit)
    (vFull vFull' : rv64hSig.Val) (tr : List (IsaStepObs Nat))
    (hMemInit : vFull.mem = { vsSpec := ctx.vsSpec, gSpec := ctx.gSpec,
                              vsRoot := ctx.vsRoot, gRoot := ctx.gRoot,
                              phys := ctx.mem₀, tlbOpt := none })
    (hCov : LutCoversResidual ctx
      (buildHoistedTlbLut ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ regionOps)
      R.steps vFull)
    (hFullRun : evalResidualSteps R.steps vFull = some (vFull', tr))
    (hDisjoint : WritesDisjointFrom
      (pteSpanFootprint ctx.vsSpec.dataPolicy ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀) tr) :
    let lut := buildHoistedTlbLut ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ regionOps
    let vHoist : rv64hSig.Val := { vFull with mem := { vFull.mem with tlbOpt := some lut } }
    ∃ vHoist' : rv64hSig.Val,
      evalResidualSteps R.steps vHoist = some (vHoist', tr.map IsaStepObs.dataObs) ∧
      vHoist'.pc = vFull'.pc ∧
      vHoist'.regs = vFull'.regs ∧
      vHoist'.meter = vFull'.meter ∧
      vHoist'.mem.phys = vFull'.mem.phys := by
  intro lut vHoist
  have hAg0 : HoistedValAgree ctx lut vFull vHoist := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · intro vpn; rw [hMemInit]
  obtain ⟨vHoist', hRunH, hAgF⟩ :=
    evalResidualSteps_hoisted_agree ctx lut R.steps vFull vHoist hAg0 hCov vFull' tr hFullRun hDisjoint
  refine ⟨vHoist', hRunH, hAgF.1.symm, hAgF.2.1.symm, hAgF.2.2.1.symm, ?_⟩
  rw [hAgF.2.2.2.2.2.2.2.2.1]

/-- Each guest instruction exposes the ordered walk, including duplicates
and the partial walk of a fault. A LUT hit or cached fault skips it entirely. -/
theorem rv64h_guest_walk_observation (v : rv64hSig.Val) (rd base src : Gpr) (off : Nat) :
    let va := (v.regs base + UInt64.ofNat off).toNat
    (evalStepRegion (rv64hSem (.loadGuest64 rd base off)) v).2.pteReads = rv64hPteReads v.mem va ∧
    (evalStepRegion (rv64hSem (.storeGuest64 base src off)) v).2.pteReads = rv64hPteReads v.mem va := by
  intro va
  constructor
  · dsimp only [evalStepRegion, rv64hSem, evalStepRegionAux]
    split
    · rw [reverse_prependRev]; rfl
    · dsimp only [evalStepRegionAux, evalCommitStores]
      split <;> simp only [reverse_prependRev, List.reverse_nil, List.nil_append,
        commitPtes, rv64hSig, storeWalks, List.append_nil] <;> rfl
  · dsimp only [evalStepRegion, rv64hSem, evalStepRegionAux]
    split
    · rfl
    · split <;> rfl

/-- An OS load may inspect a protected word. An overlapping store of
the same width fails the invalidation premise, even on partial overlap. -/
theorem writesAvoid_inspection (v : rv64hSig.Val) :
    let region (op : Rv64hLoadOp) : StepRegion rv64hSig Unit :=
      .letLoad .pos op (.const 0x22000) (.commit [] [] 1 (.jump .pc))
    let read := (evalStepRegion (region .phys64) v).2
    let store := (evalStepRegion (Sig := rv64hSig) (EnvReq := Unit)
      (.commit [] [(.phys64, .const 0x21ffc, .const 0)] 1 (.jump .pc)) v).2
    let p := fun a n : Nat => a < 0x22008 ∧ 0x22000 < a + n
    read.writesAvoid p ∧ ¬ store.writesAvoid p := by
  intro region read store p
  have hr : read.writeCount = 0 := by
    dsimp only [read, region, evalStepRegion, evalStepRegionAux, rv64hSig, evalCommitStores]
    split <;> rfl
  constructor
  · intro i _ _ hw
    unfold IsaStepObs.isWrite at hw
    rw [hr, Nat.sub_zero] at hw
    have h := of_decide_eq_true hw
    exact False.elim ((Nat.not_lt_of_ge h.1) h.2)
  · intro hw
    have hs : store.memAccesses = [(0x21ffc, 8)] ∧ store.writeCount = 1 := by
      dsimp only [store, evalStepRegion, evalStepRegionAux, evalCommitStores, rv64hSig]
      split <;> exact ⟨rfl, rfl⟩
    exact hw 0 (0x21ffc, 8) (by rw [hs.1]; rfl)
      (by rw [IsaStepObs.isWrite, hs.1, hs.2]; rfl) (by decide)

/-- Concrete 4-instruction RV64-H guest memory region (`loadGuest64`, `aluXor`, `storeGuest64`,
`loadGuest64`) witnessing `aul4_hoisted_tlb_region_weld` over `Aul4.sampleTwoStageMem`. -/
@[expose] def sampleGuestMemCode : Nat → Option Rv64hOp
  | 0  => some (.loadGuest64 .a0 .a1 8)
  | 4  => some (.aluXor .a0 .a0 .a2)
  | 8  => some (.storeGuest64 .a1 .a0 16)
  | 12 => some (.loadGuest64 .t0 .a1 16)
  | _  => none

@[expose] def sampleGuestMemFullVal : rv64hSig.Val where
  pc    := 0
  regs  := fun r => match r with | .a2 => 0x00ff00ff | _ => 0
  mem   := { vsSpec := sv39Spec, gSpec := sv39x4Spec, vsRoot := 0x20000, gRoot := 0x10000,
             phys := sampleTwoStageMem, tlbOpt := none }
  meter := 16

/-- The physical cell exposed by an RV64 memory observation is eight bytes
wide. Guest stores report the translated physical address. -/
@[expose] def rv64hFrame (regs : Rv64hReg → Prop) (cells : Nat → Prop) :
    FrameFootprint rv64hSig where
  reg := regs
  cell := cells
  base := id
  width := 8
  read := fun m q => m.phys q
  store_local := by
    intro op m a w m' spans cost h q hd
    have outside (p : Nat) (hs : spans = [(p, 8)]) : m.phys q = writeMem m.phys p w q := by
      have hq := hd (p, 8) (by rw [hs]; exact .head _)
      change q + 8 ≤ p ∨ p + 8 ≤ q at hq
      have hne : q ≠ p := by
        intro he
        rw [he] at hq
        have no : ¬ p + 8 ≤ p := Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide))
        exact hq.elim no no
      rw [writeMem, ite_eq_right hne]
    cases op with
    | phys64 =>
      cases h
      exact (outside a rfl).symm
    | guestTwoStage64 =>
      dsimp only [rv64hSig] at h
      split at h
      · cases h
      · rename_i p pt _
        split at h
        · cases h
          exact (outside p rfl).symm
        · cases h

@[expose] def guestStoreFrame : FrameFootprint rv64hSig :=
  rv64hFrame (fun r => r = .a2) (fun q => q = 0x30008)

@[expose] def guestStoreAssertion (v : rv64hSig.Val) : Prop :=
  v.regs .a2 = 0x00ff00ff ∧ v.mem.phys 0x30008 = 0xfeedbeef

/-- A translated write at offset 16 is adjacent to the framed cell.
The proof retains the register and cell using the generic frame rule. -/
theorem rv64h_frame_witness :
    LocalAssertion guestStoreAssertion guestStoreFrame ∧
    guestStoreAssertion sampleGuestMemFullVal ∧
    FrameDisjoint guestStoreFrame (rv64hSem (.storeGuest64 .a1 .a2 16))
      (evalStepRegion (rv64hSem (.storeGuest64 .a1 .a2 16)) sampleGuestMemFullVal).2 ∧
    wpStep rv64hTable (.storeGuest64 .a1 .a2 16)
      (fun v o => (v.mem.phys 0x30010 = 0x00ff00ff ∧ o.isWrite 0 = true ∧ o.stepCycles = 2) ∧
        guestStoreAssertion v) sampleGuestMemFullVal := by
  have hl : LocalAssertion guestStoreAssertion guestStoreFrame := by
    intro v w hr hm
    have he : w.mem.phys 0x30008 = v.mem.phys 0x30008 := hm 0x30008 rfl
    unfold guestStoreAssertion
    rw [he, hr .a2 rfl]
  have hs : guestStoreAssertion sampleGuestMemFullVal := ⟨rfl, rfl⟩
  have hd : FrameDisjoint guestStoreFrame (rv64hSem (.storeGuest64 .a1 .a2 16))
      (evalStepRegion (rv64hSem (.storeGuest64 .a1 .a2 16)) sampleGuestMemFullVal).2 := by
    constructor
    · intro r _ h
      change r ∈ ([] : List Rv64hReg) at h
      cases h
    intro q hq p hp
    change q = 0x30008 at hq
    change p ∈ [(0x30010, 8)] at hp
    subst q
    obtain rfl := List.mem_singleton.mp hp
    exact Or.inl (Nat.le_refl 0x30010)
  exact ⟨hl, hs, hd, table_bunched_frame_rule rv64hTable (.storeGuest64 .a1 .a2 16)
    guestStoreFrame guestStoreAssertion
    (fun v o => v.mem.phys 0x30010 = 0x00ff00ff ∧ o.isWrite 0 = true ∧ o.stepCycles = 2)
    sampleGuestMemFullVal hl hs hd ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Different starts alone do not imply disjointness. A store at offset
12 still overlaps four bytes of the cell at offset 8. -/
theorem rv64h_frame_overlap_rejected :
    ¬ FrameDisjoint guestStoreFrame (rv64hSem (.storeGuest64 .a1 .a2 12))
      (evalStepRegion (rv64hSem (.storeGuest64 .a1 .a2 12)) sampleGuestMemFullVal).2 := by
  intro h
  have hx := h.2 0x30008 rfl (0x3000c, 8) (by
    change (0x3000c, 8) ∈ [(0x3000c, 8)]
    exact .head _)
  change 0x30008 + 8 ≤ 0x3000c ∨ 0x3000c + 8 ≤ 0x30008 at hx
  omega

theorem rv64h_frame_register_rejected :
    ¬ FrameDisjoint guestStoreFrame (rv64hSem (.aluAdd .a2 .a1 .a0))
      (evalStepRegion (rv64hSem (.aluAdd .a2 .a1 .a0)) sampleGuestMemFullVal).2 :=
  fun h => h.1 .a2 rfl (List.mem_cons_self)

@[expose] def sampleGuestMemLut : TlbLut :=
  buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.load 8, .store 16 0]

/-- Concrete `Sv39 × Sv39x4` multi-instruction witness showing full 15-read walk and 1-lookup
hoisted `buildHoistedTlbLut` compute the exact same loaded result `0xfeedbeef ^^^ 0x00ff00ff`
and identical data observations. Three translations each save 15 physical probes. -/
theorem aul4_hoisted_tlb_concrete_block_witness :
    let img : StaticImage Nat Rv64hOp := { lookup := sampleGuestMemCode }
    let vHoist : rv64hSig.Val :=
      { sampleGuestMemFullVal with mem := { sampleGuestMemFullVal.mem with tlbOpt := some sampleGuestMemLut } }
    match residualize rv64hTable img [0, 4, 8, 12] with
    | none => False
    | some R =>
      match evalResidualSteps R.steps sampleGuestMemFullVal, evalResidualSteps R.steps vHoist with
      | some (vF, trF), some (vH, trH) =>
        trF.map IsaStepObs.dataObs = trH ∧
        trF.map (fun o => o.pteReads.length) = [15, 0, 15, 15] ∧
        trF.map IsaStepObs.probeCount = [16, 0, 16, 16] ∧
        trH.map IsaStepObs.probeCount = [1, 0, 1, 1] ∧
        vF.pc = 16 ∧ vH.pc = 16 ∧
        vF.regs .t0 = u64Xor 0xfeedbeef 0x00ff00ff ∧
        vH.regs .t0 = u64Xor 0xfeedbeef 0x00ff00ff
      | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual store observation carries fifteen implicit reads and one data
write. Its write footprint follows from the physical page-table bound. -/
@[expose] def sampleStoreObs : IsaStepObs Nat :=
  (evalStepRegion (rv64hSem (.storeGuest64 .a1 .a2 16)) sampleGuestMemFullVal).2

@[expose] def samplePteSpan :=
  pteSpanFootprint sv39Spec.dataPolicy sv39x4Spec 0x20000 0x10000 sampleTwoStageMem

theorem sample_guest_writes_avoid_ptes :
    sampleStoreObs.writesAvoid samplePteSpan ∧
    WritesDisjointFrom samplePteSpan [sampleStoreObs] := by
  have hs : sampleStoreObs.writesAvoid samplePteSpan := by
    intro i sp h _
    change [(0x30010, 8)][i]? = some sp at h
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? h)
    exact storesDisjointFromPtes_sample_witness 16 0x12345678 0x30010
      ⟨0x30000, true, true, false⟩ (.tail _ (.head _)) rfl rfl
  refine ⟨hs, ?_⟩
  intro o ho
  obtain rfl := List.mem_singleton.mp ho
  exact hs

/-- Apply the general weld to a physical write. The same guest store
updates RAM at the same address, with a single probe after LUT fill. -/
theorem sample_store_weld :
    let r := rv64hSem (.storeGuest64 .a1 .a2 16)
    let v := sampleGuestMemFullVal
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.store 16 0x00ff00ff]
    let cached : rv64hSig.Val := { v with mem := { v.mem with tlbOpt := some lut } }
    ∃ post, evalResidualSteps (Sig := rv64hSig) [(0, r)] cached = some (post, [sampleStoreObs.dataObs]) ∧
      post.mem.phys 0x30010 = 0x00ff00ff ∧ sampleStoreObs.probeCount = 16 ∧
      sampleStoreObs.dataObs.probeCount = 1 := by
  intro r v lut cached
  let ctx : Aul4TlbContext := ⟨sv39Spec, sv39x4Spec, 0x20000, 0x10000, sampleTwoStageMem⟩
  let post : rv64hSig.Val := { v with pc := 4, meter := 14, mem := { v.mem with phys := writeMem v.mem.phys 0x30010 0x00ff00ff } }
  have hc : LutCoversResidual ctx lut [(0, r)] v := by
    refine ⟨?_, fun _ _ _ => trivial⟩
    intro s hs _
    obtain rfl := List.mem_singleton.mp hs
    dsimp only [v,ctx,evalTerm,rv64hSig,Gpr.reg]
    rw [show (sampleGuestMemFullVal.regs .a1 + UInt64.ofNat 16).toNat = 16 from rfl]
    change lookupTlbLut 0 lut =
      some (walkTwoStagePageTrace sv39Spec.dataPolicy sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 0).1
    rfl
  have he : evalResidualSteps (Sig := rv64hSig) [(0,r)] v = some (post, [sampleStoreObs]) := by
    have hw : rv64hTranslateGuest sampleGuestMemFullVal.mem 16 =
        some (0x30010, ⟨0x30000,true,true,false⟩) := rfl
    dsimp only [r, v, evalResidualSteps, rv64hSem, evalStepRegion, evalStepRegionAux,
      evalCommitStores, evalTerm, rv64hSig]
    rw [show (sampleGuestMemFullVal.regs Gpr.a1.reg + UInt64.ofNat 16).toNat = 16 from rfl, hw]
    rfl
  obtain ⟨postH, hr, _, _, _, hmem⟩ :=
    aul4_hoisted_tlb_region_weld ctx [.store 16 0x00ff00ff] ⟨[(0, r)]⟩
      v post [sampleStoreObs] rfl hc he sample_guest_writes_avoid_ptes.2
  exact ⟨postH, hr, congrFun hmem 0x30010, rfl, rfl⟩

end Aurora.Lift

end
