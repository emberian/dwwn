module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerSemantics

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Φ : Ctx} {a b : SortTy}

open MachineTableStepInterp

/-! ## Refinement to the uninstrumented table

Core debits one unit at each memory event. The ISA also debits the fixed
cost of the selected leaf at commit. We quantify the exact additional credit
needed by the table, uniformly in any surplus. Its bound counts only the
maximum fixed charge on each path. In particular, zero fixed charges give
identical input and output meters without any adjustment.
-/

@[expose] def fixedBudget : Region → Nat
  | .letVal _ _ k | .letLoad _ _ _ k | .specCapCheck _ k => fixedBudget k
  | .gammaMux _ t e => max (fixedBudget t) (fixedBudget e)
  | .commit _ _ cost _ => cost

abbrev Val := word64MachineSig.Val

@[expose] def funded (st : MachineState) (credit : Nat) : Val :=
  ⟨st.pc, st.regs, st.mem, st.meter + credit⟩

/-- Preserve the distinction between a live jump and a boundary at which
the schedule returns control to the host. -/
@[expose] def boundary : IsaStepOutcome Val Unit → Option (Bool × Val)
  | .next s => some (true, s)
  | .envCall _ s | .halted s _ => some (false, s)
  | .fault _ => none

@[expose] def tableRun : List Region → Val → Option (Val × Bool)
  | [], v => some (v, true)
  | r :: rs, v =>
    let (out, obs) := evalStepRegion r v
    match boundary out with
    | none => none
    | some (false, v') => some (v', obs.specCapSafe)
    | some (true, v') => (tableRun rs v').map fun p => (p.1, obs.specCapSafe && p.2)

private theorem eval_entry (st : MachineState) (mem : Memory) (m : Nat)
    (env : List Word) (x : Operand) :
    evalTerm (Sig := word64MachineSig) ⟨st.pc, st.regs, mem, m⟩ env x =
      evalTerm (snapshot st st.pc) env x := by
  induction x with
  | reg | pc | const | bvar => rfl
  | un _ _ ih => simp only [evalTerm, ih]
  | bin _ _ _ ix iy => simp only [evalTerm, ix, iy]
  | select _ _ _ _ _ ix iy it ie => simp only [evalTerm, ix, iy, it, ie]

/-- Terms do not read the meter: a funded valuation evaluates them as the Core snapshot does. -/
theorem eval_funded (st : MachineState) (m : Nat) (env : List Word) (x : Operand) :
    evalTerm (funded st m) env x = evalTerm (snapshot st st.pc) env x :=
  eval_entry st st.mem _ env x

/-- Guards do not read the meter: a funded valuation evaluates them as the Core snapshot does. -/
theorem pred_funded (st : MachineState) (m : Nat) (env : List Word) (g : Guard) :
    evalPred (funded st m) env g = evalPred (snapshot st st.pc) env g := by
  induction g with
  | litBool => rfl
  | cmp => simp only [evalPred, eval_funded]
  | pnot _ ih => simp only [evalPred, ih]
  | pand _ _ ix iy | por _ _ ix iy => simp only [evalPred, ix, iy]

private theorem values_entry (st : MachineState) (mem : Memory) (m : Nat)
    (env : List Word) (ws : Writes) :
    writeValues ⟨st.pc, st.regs, mem, m⟩ env ws =
      writeValues (snapshot st st.pc) env ws := by
  unfold writeValues
  simp only [eval_entry]

private theorem stores_success (p : CapPolicy) (c : CapVal) (env : List Word) (ws : Writes)
    (n : Control) (ss : Stores) (j : Word) (st : MachineState) (e : Exit) (s : MachineState)
    (h : (storesRef p c st.pc env [] ws n ss j st).1 = .ok e s) :
    ss.length ≤ st.meter ∧ ∃ (mem : Memory) (j' : Word) (spans : List (Word × Nat)) (d : Bool),
      (∀ (m : Nat) (init : Memory),
        evalCommitStores (Sig := word64MachineSig) ⟨st.pc, st.regs, init, m⟩ env st.mem ss =
          some (mem, spans, ss.length, d)) ∧
      (controlRef { st with mem := mem, meter := st.meter - ss.length } st.pc env
        (writeValues (snapshot st st.pc) env ws) j' n).1 = .ok e s := by
  induction ss generalizing j st with
  | nil =>
    refine ⟨Nat.zero_le _, st.mem, logWrites j (writeValues (snapshot st st.pc) env ws),
      [], true, fun _ _ => rfl, ?_⟩
    exact h
  | cons hd tl ih =>
    obtain ⟨space, a, x⟩ := hd
    erw [storesRef] at h
    dsimp only [storeRef] at h
    split at h
    · split at h
      · cases h
      · rename_i hMeter
        let addr := evalTerm (snapshot st st.pc) env a
        let v := evalTerm (snapshot st st.pc) env x
        let mid := { st with mem := writeCell st.mem space addr v, meter := st.meter - 1 }
        obtain ⟨hle, mem, j', spans, d, hs, hc⟩ :=
          ih (storeEvent space addr v j) mid h
        have hm : st.meter ≠ 0 := fun hz => hMeter (by rw [hz]; rfl)
        change tl.length ≤ st.meter - 1 at hle
        refine ⟨by simp only [List.length_cons]; omega, mem, j', (addr, 8) :: spans,
          termDoitSafe a && termDoitSafe x && d, ?_, ?_⟩
        · intro m init
          erw [evalCommitStores, eval_entry st init m env a, eval_entry st init m env x]
          have ht : evalCommitStores (Sig := word64MachineSig)
              ⟨st.pc, st.regs, init, m⟩ env (writeCell st.mem space addr v) tl =
                some (mem, spans, tl.length, d) := hs m init
          dsimp only
          erw [ht]
          simp only [List.length_cons, Nat.add_comm 1]
          rfl
        · have hv : writeValues (snapshot mid mid.pc) env ws =
              writeValues (snapshot st st.pc) env ws := values_entry st mid.mem mid.meter env ws
          rw [hv] at hc
          have he : st.meter - 1 - tl.length = st.meter - (tl.length + 1) := by omega
          dsimp only [mid] at hc
          rw [he] at hc
          exact hc
    · cases h

private theorem commit_success (p : CapPolicy) (c : CapVal) (env : List Word) (ws : Writes)
    (ss : Stores) (cost : Nat) (n : Control) (j : Word) (st : MachineState)
    (e : Exit) (s : MachineState)
    (h : (storesRef p c st.pc env [] ws n ss j st).1 = .ok e s)
    (slack spent cells : Nat) (rev : List (Word × Nat)) (d : Bool) :
    let z := evalStepRegionAux (funded st (spent + cost + slack)) env rev spent cells d
      (StepRegion.commit (EnvReq := Unit) ws ss cost n)
    e.2.1 = s.pc ∧ s.blindNonce = st.blindNonce ∧ boundary z.1 = some (e.1, funded s slack) ∧ z.2.specCapSafe = true := by
  obtain ⟨hle, mem, j', spans, safe, storesEq, hc⟩ :=
    stores_success p c env ws n ss j st e s h
  let v := funded st (spent + cost + slack)
  have hs : evalCommitStores v env v.mem ss = some (mem, spans, ss.length, safe) :=
    storesEq _ _
  have hm : decide (spent + cost + ss.length ≤ v.meter) = true := by
    dsimp only [v, funded]
    exact decide_eq_true (by omega)
  have hb : v.meter - (spent + cost + ss.length) = st.meter - ss.length + slack := by
    dsimp only [v, funded]
    omega
  have hw : ws.map (fun p => (p.1, evalTerm v env p.2)) =
      writeValues (snapshot st st.pc) env ws :=
    values_entry st st.mem v.meter env ws
  intro z
  unfold z
  erw [evalStepRegionAux]
  dsimp only
  erw [hs]
  dsimp only
  erw [hm, ite_eq_left rfl, hb, hw]
  cases n with
  | fault => cases hc
  | halt | haltWord =>
    simp only [controlRef, finishRef] at hc
    split at hc
    · cases hc
    · cases hc
      exact ⟨rfl, rfl, rfl, rfl⟩
  | jump t | envCall _ t =>
    simp only [controlRef, finishRef] at hc
    split at hc
    · cases hc
    · cases hc
      dsimp only
      erw [eval_funded, eval_entry]
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem region_success (p : CapPolicy) (c : CapVal) (r : Region) (env : List Word)
    (j : Word) (st : MachineState) (e : Exit) (s : MachineState)
    (h : (regionRef p c st.pc j [] r env st).1 = .ok e s) :
    ∃ cost ≤ fixedBudget r, ∀ (slack spent cells : Nat) (rev : List (Word × Nat)) (d : Bool),
      let z := evalStepRegionAux (funded st (spent + cost + slack)) env rev spent cells d r
      e.2.1 = s.pc ∧ s.blindNonce = st.blindNonce ∧ boundary z.1 = some (e.1, funded s slack) ∧ z.2.specCapSafe = true := by
  induction r generalizing env j st with
  | commit ws ss cost n =>
    exact ⟨cost, Nat.le_refl _, commit_success p c env ws ss cost n j st e s h⟩
  | letVal pol x k ih =>
    obtain ⟨cost, le, step⟩ := ih (evalTerm (snapshot st st.pc) env x :: env) j st h
    refine ⟨cost, le, ?_⟩
    intro slack spent cells rev d z
    unfold z
    erw [evalStepRegionAux, eval_funded]
    exact step slack spent _ rev _
  | letLoad pol space x k ih =>
    rw [regionRef] at h
    dsimp only [loadRef] at h
    split at h
    · split at h
      · cases h
      · rename_i hMeter
        have hm : st.meter ≠ 0 := fun hz => hMeter (by rw [hz]; rfl)
        let mid := { st with meter := st.meter - 1 }
        let addr := evalTerm (snapshot st st.pc) env x
        obtain ⟨cost, le, step⟩ := ih (st.mem space addr :: env) (loadEvent space addr (st.mem space addr) j) mid h
        refine ⟨cost, le, ?_⟩
        intro slack spent cells rev d z
        have he : funded st (spent + cost + slack) =
            funded mid (spent + 1 + cost + slack) := by
          unfold funded
          dsimp only [mid]
          rw [show st.meter - 1 + (spent + 1 + cost + slack) =
            st.meter + (spent + cost + slack) by omega]
        unfold z
        erw [evalStepRegionAux, eval_funded, he]
        exact step slack (spent + 1) (cells + polarityCommitCost pol)
          (prependRev [(addr, 8)] rev) (d && termDoitSafe x)
    · cases h
  | specCapCheck g k ih =>
    rw [regionRef] at h
    split at h
    · rename_i hg
      obtain ⟨cost, le, step⟩ := ih env j st h
      refine ⟨cost, le, ?_⟩
      intro slack spent cells rev d z
      unfold z
      erw [evalStepRegionAux, pred_funded, hg]
      exact step slack spent cells rev (d && predDoitSafe g)
    · cases h
  | gammaMux g t f it ie =>
    rw [regionRef] at h
    split at h
    · rename_i hg
      obtain ⟨cost, le, step⟩ := it env j st h
      refine ⟨cost, Nat.le_trans le (Nat.le_max_left _ (fixedBudget f)), ?_⟩
      intro slack spent cells rev d z
      unfold z
      erw [evalStepRegionAux, pred_funded, hg]
      exact step slack spent cells rev (d && predDoitSafe g)
    · rename_i hg
      obtain ⟨cost, le, step⟩ := ie env j st h
      refine ⟨cost, Nat.le_trans le (Nat.le_max_right (fixedBudget t) _), ?_⟩
      intro slack spent cells rev d z
      unfold z
      erw [evalStepRegionAux, pred_funded, ite_eq_right hg]
      exact step slack spent cells rev (d && predDoitSafe g)


/-- The projection of every completed region agrees with the hardware PC.
Consequently the constant-width prefix fold follows architectural fetch. -/
theorem scheduled_eq (p : CapPolicy) (c : CapVal) (prog : AddrProgram)
    (live : Bool) (j : Word) (st : MachineState) :
    scheduled p c prog (live, st.pc, j) st =
      if live then addrProgramRef p c prog j st else trap .capFault st := by
  induction prog generalizing live j st with
  | nil => cases live <;> rfl
  | cons x rs ih =>
    obtain ⟨expected, r⟩ := x
    cases live with
    | false => rfl
    | true =>
      simp only [scheduled, addrProgramRef, ↓reduceIte]
      split
      · generalize hr : regionRef p c st.pc j [] r [] st = z
        obtain ⟨out, obs⟩ := z
        cases out with
        | trapped => rfl
        | ok e mid =>
          obtain ⟨go, next, j'⟩ := e
          obtain ⟨_, _, step⟩ := region_success p c r [] j st
            (go, next, j') mid (congrArg Prod.fst hr)
          have he : next = mid.pc := (step 0 0 0 [] true).1
          subst next
          dsimp only [seq]
          rw [ih]
      · rfl

/-- Equality of the entire evaluation, including prefix effects on every trap.
The entry PC supplied to Φ is the initial architectural PC. -/
theorem towerCollapse_addr_sound (p : CapPolicy) (prog : AddrProgram) (c : CapVal)
    (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p prog) =
      seq (addrProgramRef p c prog j st) (sealRef p lease) := by
  rw [collapseAddrMetaTurtle4, run_sealProgram, run_addrProgram]
  change seq (scheduled p c prog (true, st.pc, j) st) _ = _
  rw [scheduled_eq, ite_eq_left rfl]

private theorem boundary_next (out : IsaStepOutcome Val Unit) (s : Val)
    (h : boundary out = some (true, s)) : out = .next s := by
  cases out <;> cases h
  rfl

/-- Only the selected leaves charge fixed costs. Quantifying over surplus
credit lets the inductive step reserve the suffix budget for the next PC. -/
theorem addr_success (p : CapPolicy) (c : CapVal) (prog : AddrProgram)
    (j : Word) (st : MachineState) (v : Word) (s : MachineState)
    (h : (addrProgramRef p c prog j st).1 = .ok v s) :
    ∃ cost ≤ (prog.map (fun x => fixedBudget x.2)).sum, ∀ slack, ∃ tr : List (IsaStepObs Word),
      evalResidualSteps prog (funded st (cost + slack)) = some (funded s slack, tr) ∧
      tr.length = prog.length ∧ tr.all (fun o => o.specCapSafe) = true := by
  induction prog generalizing j st with
  | nil =>
    cases h
    refine ⟨0, Nat.zero_le _, fun slack => ⟨[], ?_, rfl, rfl⟩⟩
    rw [Nat.zero_add]
    rfl
  | cons x rs ih =>
    obtain ⟨expected, r⟩ := x
    rw [addrProgramRef] at h
    split at h
    · rename_i hit
      generalize hr : regionRef p c st.pc j [] r [] st = z at h
      obtain ⟨out, obs⟩ := z
      cases out with
      | trapped => cases h
      | ok e mid =>
        obtain ⟨live, pc, j'⟩ := e
        cases live with
        | false => cases h
        | true =>
          obtain ⟨cost, le, step⟩ := region_success p c r [] j st (true, pc, j') mid
            (congrArg Prod.fst hr)
          obtain ⟨tail, ht, rest⟩ := ih j' mid h
          refine ⟨cost + tail, Nat.add_le_add le ht, ?_⟩
          intro slack
          obtain ⟨tr, runTail, len, safe⟩ := rest slack
          have hs := step (tail + slack) 0 0 [] true
          rw [Nat.zero_add] at hs
          let entry := funded st (cost + (tail + slack))
          have next : (evalStepRegion r entry).1 = .next (funded mid (tail + slack)) :=
            boundary_next _ _ hs.2.2.1
          have hpc : word64MachineSig.addrEq entry.pc expected = true := hit
          refine ⟨(evalStepRegion r entry).2 :: tr, ?_, congrArg Nat.succ len, ?_⟩
          · erw [Nat.add_assoc, evalResidualSteps, hpc, ite_eq_left rfl]
            dsimp only
            erw [next]
            dsimp only
            rw [runTail]
          · rw [List.all_cons, safe, Bool.and_true]
            exact hs.2.2.2
    · cases h

/-- A sealed execution is a full successful `evalResidualSteps` execution
with one observation per scheduled address. The raw table needs the fixed
costs in addition to Core's memory meter. -/
theorem towerCollapse_evalResidualSteps_sound (p : CapPolicy) (prog : AddrProgram)
    (c : CapVal) (lease j : Word) (st : MachineState) (result : Word × Word) (s : MachineState)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p prog)).1 = .ok result s) :
    ∃ cost ≤ (prog.map (fun x => fixedBudget x.2)).sum, ∀ slack, ∃ tr : List (IsaStepObs Word),
      evalResidualSteps prog (funded st (cost + slack)) = some (funded s slack, tr) ∧
      tr.length = prog.length ∧ tr.all (fun o => o.specCapSafe) = true := by
  rw [towerCollapse_addr_sound] at h
  generalize hr : addrProgramRef p c prog j st = z at h
  obtain ⟨out, obs⟩ := z
  cases out with
  | trapped => cases h
  | ok v mid =>
    cases h
    exact addr_success p c prog j st v mid (congrArg Prod.fst hr)

private theorem program_success (p : CapPolicy) (c : CapVal) (prog : List Region)
    (j : Word) (st : MachineState) (v : Word) (s : MachineState)
    (h : (programRef p c prog st.pc j st).1 = .ok v s) :
    s.blindNonce = st.blindNonce ∧ ∃ cost ≤ (prog.map fixedBudget).sum, ∀ slack,
      tableRun prog (funded st (cost + slack)) = some (funded s slack, true) := by
  induction prog generalizing j st with
  | nil =>
    cases h
    exact ⟨rfl, 0, Nat.zero_le _, fun slack => by rw [Nat.zero_add]; rfl⟩
  | cons r rs ih =>
    rw [programRef] at h
    generalize hr : regionRef p c st.pc j [] r [] st = z at h
    obtain ⟨out, obs⟩ := z
    cases out with
    | trapped => cases h
    | ok e mid =>
      obtain ⟨live, pc, j'⟩ := e
      obtain ⟨cost, le, step⟩ := region_success p c r [] j st (live, pc, j') mid
        (congrArg Prod.fst hr)
      have hs (slack : Nat) :
          let z := evalStepRegion r (funded st (cost + slack))
          pc = mid.pc ∧ mid.blindNonce = st.blindNonce ∧ boundary z.1 = some (live, funded mid slack) ∧ z.2.specCapSafe = true := by
        have hh := step slack 0 0 [] true
        rw [Nat.zero_add] at hh
        exact hh
      have hp := (hs 0).1
      subst pc
      cases live with
      | false =>
        cases h
        refine ⟨(hs 0).2.1, cost, by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
        intro slack
        rw [tableRun]
        dsimp only
        rw [(hs slack).2.2.1, (hs slack).2.2.2]
      | true =>
        obtain ⟨hnonce, tail, ht, rest⟩ := ih j' mid h
        refine ⟨hnonce.trans (hs 0).2.1, cost + tail, by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
        intro slack
        rw [Nat.add_assoc, tableRun]
        dsimp only
        rw [(hs (tail + slack)).2.2.1, (hs (tail + slack)).2.2.2]
        dsimp only
        rw [rest]
        rfl

/-- Successful runs project to the *original* table evaluator. Its aggregate
specCapSafe bit is true, even through nested active-arm muxes. The lease and
journal are returned separately from the table state in the committed pair.
Exit codes and requests are host data outside this register/memory projection. -/
theorem towerCollapse_machineTable_sound (p : CapPolicy) (prog : List Region)
    (c : CapVal) (lease j : Word) (st : MachineState) (result : Word × Word) (s : MachineState)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p prog)).1 = .ok result s) :
    result.1 = lease ∧ s.blindNonce = st.blindNonce + 1 ∧
    ∃ cost ≤ (prog.map fixedBudget).sum, ∀ slack,
      tableRun prog (funded st (cost + slack)) = some (funded s slack, true) := by
  rw [towerCollapse_sound] at h
  unfold specMetaTurtle4 at h
  generalize hr : programRef p c prog st.pc j st = z at h
  obtain ⟨out, obs⟩ := z
  cases out with
  | trapped => cases h
  | ok v mid =>
    cases h
    obtain ⟨hnonce, cost, le, step⟩ := program_success p c prog j st v mid (congrArg Prod.fst hr)
    exact ⟨rfl, congrArg Nat.succ hnonce, cost, le, step⟩

/-- With no fixed charges the very same initial machine state suffices. -/
theorem towerCollapse_same_meter (p : CapPolicy) (prog : List Region) (c : CapVal)
    (lease j : Word) (st : MachineState) (result : Word × Word) (s : MachineState)
    (hz : (prog.map fixedBudget).sum = 0)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p prog)).1 = .ok result s) :
    tableRun prog (snapshot st st.pc) = some (snapshot s s.pc, true) := by
  obtain ⟨_, _, cost, le, step⟩ :=
    towerCollapse_machineTable_sound p prog c lease j st result s h
  rw [hz] at le
  cases Nat.eq_zero_of_le_zero le
  exact step 0

end Aurora.Meta.TowerCollapse
end
