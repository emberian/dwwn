module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.TableEncoding

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

set_option maxHeartbeats 750000

private theorem cancunApplyOp_cost_eq (op : CancunOp) (w : CancunWorld) (pc g : Nat)
    {w' : CancunWorld} {spans : List (Nat × Nat)} {cost nextPc : Nat}
    (h : cancunApplyOp op w pc g = some (w', spans, cost, nextPc)) :
    cost = cancunOpGasOnly op w := by
  cases op <;> unfold cancunApplyOp at h <;> unfold cancunOpGasOnly <;> dsimp only at h ⊢
  all_goals
    repeat' first | (injection h with he; cases he; first | rfl | simp_all only) | split at h | contradiction

private theorem cancunApplyOp_stack_bound (op : CancunOp) (w : CancunWorld) (pc g : Nat)
    {w' : CancunWorld} {spans : List (Nat × Nat)} {cost nextPc : Nat}
    (hBound : w.stack.length ≤ maxStackDepth)
    (h : cancunApplyOp op w pc g = some (w', spans, cost, nextPc)) :
    w'.stack.length ≤ maxStackDepth := by
  cases op <;> unfold cancunApplyOp at h <;> dsimp only at h
  all_goals
    repeat' first | split at h | contradiction
  all_goals
    (injection h with hEq; cases hEq;
      first
      | exact hBound
      | (rename_i hSw; rw [stackSwapAt_length hSw]; exact hBound)
      | (simp_all only [List.length_cons, decide_eq_true_eq] <;> omega))

/-- Any successful nonterminal step exhibits the exact operation, resulting
world, next program counter and paid charge. Halts and faults cannot witness
a transition of this shape. -/
theorem jauneCancunStep_next_effect (s t : CancunState) (h : jauneCancunStep s = .next t) :
    let op := decodeCancunAt s.world.code s.pc
    ∃ spans cost, cancunApplyOp op s.world s.pc s.gasRem = some (t.world, spans, cost, t.pc) ∧
      cost ≤ s.gasRem ∧ t.gasRem = s.gasRem - cost := by
  unfold jauneCancunStep at h
  dsimp only at h ⊢
  split at h <;> first | contradiction | skip
  all_goals
    split at h <;> first | contradiction | skip
  all_goals
    rename_i he
    split at h <;> first
      | contradiction
      | (rename_i hg; injection h with ht; subst t
         exact ⟨_, _, he, of_decide_eq_true hg, rfl⟩)

/-- **Bounded 1024-Deep Stack Invariant (`jauneCancun_stack_bound_invariant`):**
Every non-faulting `.next` step of `jauneCancunMachine` preserves `s.world.stack.length ≤ 1024`. -/
theorem jauneCancun_stack_bound_invariant (s s' : CancunState)
    (hBound : s.world.stack.length ≤ maxStackDepth)
    (hStep : jauneCancunMachine.step s = .next s') :
    s'.world.stack.length ≤ maxStackDepth := by
  obtain ⟨_, _, he, _, _⟩ := jauneCancunStep_next_effect s s' hStep
  exact cancunApplyOp_stack_bound _ _ _ _ hBound he

/-! ### 4.1 `Aurora.Core.Syntax.Term` Lowering for Cancun Step Transitions -/

/-- Canonical register IDs for lowering Cancun EVM PC & gas state into `Aurora.Core.Syntax.MachineState`. -/
@[expose] def evmCoreGasRegId : Nat := 0

/-- Project only a step's PC and gas deduction into a closed typed
`Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub` using `.parCommit`. -/
@[expose] def cancunStepToCoreTerm (nextPc cost : BitVec 64) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg evmCoreGasRegId .omega ⟨by decide, by decide⟩ <|
  let gas : Expr stdAlgSig [] (omegaCtx 1) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 1 0 (by decide))
  let debited : Expr stdAlgSig [] (omegaCtx 1) (.word 64) .pub :=
    .bvBin .sub (splitOmegaCtx 1) gas (.litWord cost (unusedOmegaCtx 1))
  let writes : RegWriteBatch stdAlgSig [] (omegaCtx 1) :=
    .cons evmCoreGasRegId (splitOmegaCtx 1) debited (.nil (unusedOmegaCtx 1))
  .parCommit (splitOmegaCtx 1) (splitOmegaCtx 1) writes
    (some (.litAddr nextPc (unusedOmegaCtx 1))) (fun _ => unusedOmegaCtx 1)
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx 1)))

/-- State correspondence relating `CancunState` `(pc, gasRem)` to `Aurora.Core.Syntax.MachineState`. -/
@[expose] def CancunCoreStateRel (s : CancunState) (st : Aurora.Core.Syntax.MachineState) : Prop :=
  st.pc = BitVec.ofNat 64 s.pc ∧
  st.regs evmCoreGasRegId = BitVec.ofNat 64 s.gasRem

/-- Closed, zero-premise witness for `CancunCoreStateRel`. -/
theorem cancunCoreStateRel_witness :
    CancunCoreStateRel
      { world :=
          { stack := [], mem := EvmMem.empty, storage := fun _ => 0#256,
            origStorage := fun _ => 0#256, warmSlots := fun _ => false,
            tstorage := fun _ => 0#256, calldata := [], code := [],
            returnData := [], reverted := false, isStatic := false }
        gasRem := 1000, pc := 0 }
      { regs := fun _ => BitVec.ofNat 64 1000
        mem := fun _ _ => 0#64
        pc := 0#64
        transcript := []
        squeezeCursor := 0
        meter := 1000 } :=
  ⟨rfl, rfl⟩

/-- **Verified `Aurora.Core.Syntax.Term` Lowering Soundness (`cancunStepToCoreTerm_sound`):**
For any `.next` transition of `jauneCancunMachine` (`op = decodeCancunAt s.world.code s.pc`),
evaluating `cancunStepToCoreTerm (BitVec.ofNat 64 s'.pc) (BitVec.ofNat 64 (cancunOpGasOnly op s.world))`
under `Aurora.Core.Syntax.evalSem` preserves `CancunCoreStateRel` with exact 64-bit gas deduction. -/
theorem cancunStepToCoreTerm_sound (s s' : CancunState) (st : Aurora.Core.Syntax.MachineState)
    (hRel : CancunCoreStateRel s st)
    (hStep : jauneCancunMachine.step s = .next s')
    (hGasLt : s.gasRem < 2 ^ 64) :
    let op := decodeCancunAt s.world.code s.pc
    let term := cancunStepToCoreTerm (BitVec.ofNat 64 s'.pc) (BitVec.ofNat 64 (cancunOpGasOnly op s.world))
    match (evalSem .nil .nil st term).1 with
    | .ok () st' => CancunCoreStateRel s' st'
    | .trapped _ _ => False := by
  change jauneCancunStep s = .next s' at hStep
  have hCostLe : cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world ≤ s.gasRem ∧
      s'.gasRem = s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world := by
    obtain ⟨_, cost, he, hg, ht⟩ := jauneCancunStep_next_effect s s' hStep
    rw [← cancunApplyOp_cost_eq _ _ _ _ he]
    exact ⟨hg, ht⟩
  change BitVec.ofNat 64 s'.pc = BitVec.ofNat 64 s'.pc ∧
    st.regs evmCoreGasRegId - BitVec.ofNat 64 (cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world) =
      BitVec.ofNat 64 s'.gasRem
  refine ⟨rfl, ?_⟩
  rw [hRel.2, hCostLe.2]
  apply BitVec.eq_of_toNat_eq
  have hcLe := hCostLe.1
  have hcLt : cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world < 2 ^ 64 := by omega
  change (BitVec.ofNat 64 s.gasRem - BitVec.ofNat 64 (cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world)).toNat =
    (BitVec.ofNat 64 (s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world)).toNat
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hGasLt, Nat.mod_eq_of_lt hcLt,
    Nat.mod_eq_of_lt (by omega : s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world < 2 ^ 64)]
  have hModSub : (2 ^ 64 - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world + s.gasRem) =
      (s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world) + 2 ^ 64 := by omega
  rw [hModSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end Aurora.Mounts.JauneEvmMount
