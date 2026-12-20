module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.FullTermSize
public import Aurora.Meta.TowerCompiler

/-!
# Sharing and size of staged machine-table schedules

The first measure separates control instructions, dispatch loops, closure sites
and seals. The full size theorem below charges every expression and variable
path, including the complete linear-use evidence. We account for the code of
each region *once*, at exactly the same context for every entry in a schedule.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe
open MachineTableStepInterp

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Φ : Ctx}

private theorem fold_cost {α β : Type} (cost : β → Nat) (step : β → α → β)
    (w q : Nat) (c : α → Nat)
    (h : ∀ a x, cost (step a x) = cost a + w * (q + c x))
    (xs : List α) (a : β) :
    cost (xs.foldl step a) = cost a + w * (q * xs.length + (xs.map c).sum) := by
  induction xs generalizing a with
  | nil => simp only [List.foldl_nil, List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero,
      Nat.add_zero]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, h, List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc (cost a), ← Nat.mul_add]
    apply congrArg (fun n => cost a + w * n)
    omega

/-! ## Static size and sharing

Each source constructor pays a fixed number of Term constructors. Both arms
are counted, as are every operand, predicate and batch entry. Counting only
the length of the schedule would miss arbitrarily large individual regions.
The grade proofs, de Bruijn indices, literals and expression payloads are not
Term nodes. Core has no function sort. We conservatively count even parked
and resumed cuts as closure sites.
-/

structure Weights where
  node : Nat := 0
  loop : Nat := 0
  closure : Nat := 0
  blind : Nat := 0

@[expose] def measure (w : Weights) {Φ : Ctx} {Δ : LinCtx stdAlgSig}
    {i o : Nat} {a : SortTy} {s : SecrecyLabel} : Term stdAlgSig Φ Δ i o a s → Nat
  | .ret .. => w.node
  | .letNeed _ _ _ _ k => w.node + measure w k
  | .letPhi _ x k => w.node + measure w x + measure w k
  | .letPair _ _ _ _ _ _ k => w.node + measure w k
  | .shiftCommit h _ _ _ _ _ k =>
    w.node + (if h == .blindedTwoParty then w.blind else 0) + measure w k
  | .squeezeChallenge _ _ _ k => w.node + measure w k
  | .readReg _ _ _ k => w.node + measure w k
  | .readPc _ _ k => w.node + measure w k
  | .memLoad _ _ _ _ _ _ k => w.node + measure w k
  | .memStore _ _ _ _ _ _ k => w.node + measure w k
  | .specCapCheck _ _ _ _ k => w.node + measure w k
  | .parCommit _ _ _ _ _ k => w.node + measure w k
  | .gammaMux _ _ t e | .caseSum _ _ _ _ _ _ t e => w.node + measure w t + measure w e
  | .thetaLoop _ _ _ t k => w.node + w.loop + measure w t + measure w k
  | .bridgeCut _ _ _ _ _ _ _ _ k => w.node + measure w k
  | .parkCut .. => w.node + w.closure
  | .fillCut _ _ _ _ _ _ _ _ k => w.node + w.closure + measure w k

abbrev termNodes := @measure { node := 1 }
abbrev countBlindedCommits := @measure { blind := 1 }
abbrev countDispatchLoops := @measure { loop := 1 }
abbrev countRuntimeClosures := @measure { closure := 1 }

@[expose] def operandCost : Operand → Nat
  | .reg _ => 2
  | .pc | .const _ | .bvar _ => 1
  | .un _ x => 2 + operandCost x
  | .bin _ x y => 3 + operandCost x + operandCost y
  | .select _ x y t e => 3 + operandCost x + operandCost y + operandCost t + operandCost e

@[expose] def guardCost : Guard → Nat
  | .litBool _ => 1
  | .cmp _ x y => 3 + operandCost x + operandCost y
  | .pnot x => 4 + guardCost x
  | .pand x y | .por x y => 3 + guardCost x + guardCost y

@[expose] def transferCost : Control → Nat
  | .jump t | .envCall _ t => 3 + operandCost t
  | .halt _ | .haltWord _ _ | .fault _ => 2

@[expose] def writeCost : Writes → Nat
  | [] => 0
  | (_, x) :: xs => 5 + operandCost x + writeCost xs

@[expose] def storeCost : Stores → Nat
  | [] => 0
  | (_, x, v) :: xs => 17 + operandCost x + operandCost v + storeCost xs

@[expose] def regionCost : Region → Nat
  | .letVal _ x k => 1 + operandCost x + regionCost k
  | .letLoad _ _ x k => 18 + operandCost x + regionCost k
  | .specCapCheck g k => 4 + guardCost g + regionCost k
  | .gammaMux g t e => 2 + guardCost g + regionCost t + regionCost e
  | .commit ws ss _ n => writeCost ws + storeCost ss + transferCost n

/-- Execute the same framing algorithm for any statically chosen handlers. -/
@[expose] def sealedSchedule (p : CapPolicy) (ops : MachineStepSemantics Code)
    (prog : AddrProgram) : Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  sealProgram p (addrProgram ops top (.there top) (.there (.there top)) prog)

/-- Local costs suffice for the entire table grammar. With zero node
weight these laws simply say that a primitive introduces no weighted
sites (for example no hidden dispatch loop or nested seal). -/
structure EffectCounts (w : Weights) (ops : MachineStepSemantics Code) : Prop where
  read : ∀ {Φ : Ctx} r, measure w (ops.readReg (Φ := Φ) r) = w.node * 2
  load : ∀ {Φ : Ctx} (c : Ref Φ .cap) s x, measure w (ops.load c s x) = w.node * 12
  store : ∀ {Φ : Ctx} (c : Ref Φ .cap) s x v j, measure w (ops.store c s x v j) = w.node * 14
  loaded : ∀ {Φ : Ctx} s (x : Ref Φ W) v j, measure w (ops.loaded s x v j) = w.node * 3
  register : ∀ {Φ : Ctx} r (v : Ref Φ W) j, measure w (ops.register r v j) = w.node * 3

@[expose] def FlatEffects (ops : MachineStepSemantics Code) : Prop :=
  ∀ w : Weights, w.node = 0 → EffectCounts w ops

section
variable (w : Weights) (p : CapPolicy)

private theorem measure_gate (same : Bool) (yes no : Code Φ W) :
    measure w (evalHoM .nil (bankGateHoM same yes no)) =
      if same then measure w yes else measure w no := by
  cases same <;> rfl

private theorem measure_store (c : Ref Φ .cap) (s : Nat) (x v j : Ref Φ W) :
    measure w ((handlers p).store c s x v j) = w.node * 14 := by
  simp only [handlers, PersistTranscriptJournal, CapSandboxMembrane, base, protect, bounds,
    branch, deny, join, give, measure_gate, measure, ite_self]
  omega

private theorem measure_load (c : Ref Φ .cap) (s : Nat) (x : Ref Φ W) :
    measure w ((handlers p).load c s x) = w.node * 12 := by
  simp only [handlers, PersistTranscriptJournal, CapSandboxMembrane, base, protect, bounds,
    branch, deny, give, measure_gate, measure, ite_self]
  omega

theorem handlerCounts : EffectCounts w (handlers p) where
  read _ := by change w.node + w.node = w.node * 2; omega
  load := measure_load w p
  store := measure_store w p
  loaded _ _ _ _ := by change w.node + w.node + w.node = w.node * 3; omega
  register _ _ _ := by change w.node + w.node + w.node = w.node * 3; omega

theorem effectCounts_witness :
    EffectCounts { node := 1, blind := 1 } (handlers ⟨7, 1, 2, 16, 23, 0x70571E04⟩) :=
  handlerCounts _ _

theorem handlers_flat : FlatEffects (handlers p) := fun v _ => handlerCounts v p

private theorem measure_joinExit {a : SortTy} (x : Code Φ ExitTy) (t e : Code (ExitCtx Φ) a) :
    measure w (joinExit x t e) = measure w x + w.node * 17 + measure w t + measure w e := by
  simp only [joinExit, join, left, right, branch, measure]
  omega

private theorem measure_operand (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (x : Operand) (f : Frame Φ) :
    measure w (lower (operand ops f x)) = w.node * operandCost x := by
  induction x generalizing Φ with
  | reg r =>
    rw [operand, lower_quoteCode, operandCost]
    exact hc.read r
  | pc | const | bvar => exact (Nat.mul_one w.node).symm
  | un _ _ ih =>
    simp only [operand, lower_bjoin, lower_quoteCode, join, give, measure, ih, operandCost,
      Nat.mul_add]; omega
  | bin _ _ _ ix iy =>
    simp only [operand, lower_bjoin, lower_quoteCode, join, give, measure, ix, iy,
      operandCost, Nat.mul_add]; omega
  | select _ _ _ _ _ ix iy it ie =>
    simp only [operand, lower_bjoin, lower_bbranch, join, branch, measure, ix, iy, it, ie,
      operandCost, Nat.mul_add]; omega

private theorem measure_guard (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (x : Guard) (f : Frame Φ) :
    measure w (lower (MachineTableStepInterp.guard ops f x)) = w.node * guardCost x := by
  induction x generalizing Φ with
  | litBool => exact (Nat.mul_one w.node).symm
  | cmp =>
    simp only [MachineTableStepInterp.guard, lower_bjoin, lower_quoteCode, join, give,
      measure, measure_operand w ops hc, guardCost,
      Nat.mul_add]; omega
  | pnot _ ih =>
    simp only [MachineTableStepInterp.guard, lower_bjoin, lower_bbranch, lower_quoteCode,
      join, give, branch, measure, ih, guardCost,
      Nat.mul_add]; omega
  | pand _ _ ix iy | por _ _ ix iy =>
    simp only [MachineTableStepInterp.guard, lower_bjoin, lower_bbranch, lower_quoteCode,
      join, give, branch, measure, ix, iy, guardCost,
      Nat.mul_add]; omega

private theorem measure_control (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (n : Control) (f : Frame Φ) :
    measure w (lower (MachineTableStepInterp.control ops f n)) = w.node * transferCost n := by
  cases n with
  | jump | envCall =>
    simp only [MachineTableStepInterp.control, transfer, lower_bjoin, lower_quoteCode,
      join, finish, give, measure,
      measure_operand w ops hc, transferCost, Nat.mul_add]; omega
  | halt | haltWord | fault => change w.node + w.node = w.node * 2; omega

private theorem measure_writes (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (n : Control) (ws : Writes) (f : Frame Φ) :
    measure w (lower (writes ops f n ws)) = w.node * (writeCost ws + transferCost n) := by
  induction ws generalizing Φ with
  | nil => simp only [writes, measure_control w ops hc, writeCost, Nat.zero_add]
  | cons a xs ih =>
    obtain ⟨r, x⟩ := a
    simp only [writes, lower_bjoin, lower_quoteCode, join, measure, measure_operand w ops hc, ih,
      hc.register, writeCost, Nat.mul_add]
    omega

private theorem measure_stores (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (n : Control) (ws : Writes) (ss : Stores) (f : Frame Φ) :
    measure w (lower (stores ops f ws n ss)) =
      w.node * (writeCost ws + storeCost ss + transferCost n) := by
  induction ss generalizing Φ with
  | nil => simp only [stores, measure_writes w ops hc, storeCost, Nat.add_zero]
  | cons a xs ih =>
    obtain ⟨s, x, y⟩ := a
    simp only [stores, lower_bjoin, lower_quoteCode, join, measure, measure_operand w ops hc,
      ih, hc.store, storeCost, Nat.mul_add]
    omega

private theorem measure_region (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (r : Region) (f : Frame Φ) :
    measure w (lower (region ops f r)) = w.node * regionCost r := by
  induction r generalizing Φ with
  | commit => exact measure_stores w ops hc _ _ _ f
  | letVal _ _ _ ih =>
    simp only [region, lower_bjoin, join, measure, measure_operand w ops hc, ih, regionCost,
      Nat.mul_add, Nat.mul_one]
  | letLoad _ _ _ _ ih =>
    simp only [region, lower_bjoin, lower_quoteCode, join, measure, measure_operand w ops hc,
      ih, regionCost,
      Nat.mul_add, hc.load, hc.loaded]
    omega
  | specCapCheck _ _ ih =>
    simp only [region, lower_bjoin, lower_bbranch, lower_quoteCode, join, branch, stop, give,
      measure, measure_guard w ops hc, ih, regionCost, Nat.mul_add]
    omega
  | gammaMux _ _ _ it ie =>
    simp only [region, lower_bjoin, lower_bbranch, join, branch, measure,
      measure_guard w ops hc, it, ie, regionCost, Nat.mul_add]
    omega

private theorem measure_program (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (prog : List Region) (c : Ref Φ .cap) (pc j : Ref Φ W) :
    measure w (program ops c pc j prog) =
      w.node * (20 + 18 * prog.length + (prog.map regionCost).sum) := by
  have h := fold_cost (fun t : Code Φ ExitTy => measure w t) (advance ops c)
    w.node 18 regionCost (by
      intro acc r
      simp only [advance, measure_joinExit, measure_region w ops hc, give, measure, Nat.mul_add]
      omega) prog (initialExit pc j)
  rw [program, measure_joinExit, h]
  simp only [initialExit, give, measure, Nat.mul_add]
  omega

private theorem measure_addrProgram (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (prog : AddrProgram) (c : Ref Φ .cap) (pc j : Ref Φ W) :
    measure w (addrProgram ops c pc j prog) =
      w.node * (21 + 25 * prog.length + (prog.map (fun x => regionCost x.2)).sum) := by
  have h := fold_cost (fun t : Code Φ ExitTy => measure w t) (advanceAddr ops c)
    w.node 25 (fun x => regionCost x.2) (by
      intro acc x
      simp only [advanceAddr, measure_joinExit, checkPc, branch, measure_region w ops hc, stop, give,
        measure, Nat.mul_add]
      omega) prog (initialExit pc j)
  rw [addrProgram, measure_joinExit, h]
  simp only [initialExit, give, deny, measure, Nat.mul_add]
  omega

private theorem measure_stdProgram (prog : List Region) (c : Ref Φ .cap) (pc j : Ref Φ W) :
    measure w (program (handlers p) c pc j prog) =
      w.node * (20 + 18 * prog.length + (prog.map regionCost).sum) :=
  measure_program w _ (handlerCounts w p) prog c pc j

theorem measure_sealedSchedule (ops : MachineStepSemantics Code) (hc : EffectCounts w ops)
    (prog : AddrProgram) :
    measure w (sealedSchedule p ops prog) =
      w.node * (24 + 25 * prog.length + (prog.map (fun x => regionCost x.2)).sum) + w.blind := by
  rw [sealedSchedule, sealProgram, HidingCommitCut, measure, measure_addrProgram w ops hc]
  simp only [measure, beq_self_eq_true, ↓reduceIte, Nat.mul_add]
  omega

theorem sealedSchedule_flat (ops : MachineStepSemantics Code) (h : FlatEffects ops)
    (prog : AddrProgram) :
    let t := sealedSchedule p ops prog
    countRuntimeClosures t = 0 ∧ countDispatchLoops t = 0 ∧ countBlindedCommits t = 1 := by
  have flat (v : Weights) (hv : v.node = 0) : measure v (sealedSchedule p ops prog) = v.blind := by
    rw [measure_sealedSchedule v p ops (h v hv), hv, Nat.zero_mul, Nat.zero_add]
  exact ⟨flat { closure := 1 } rfl, flat { loop := 1 } rfl, flat { blind := 1 } rfl⟩

/-- Exact weighted source size. The prefix contributes its size once for any
number of sequential muxes. For regions of bounded size this is linear in length. -/
theorem towerCollapse_linear_size_and_single_commit (prog : List Region) :
    let t := collapseMetaTurtle4 p prog
    termNodes t = 23 + 18 * prog.length + (prog.map regionCost).sum ∧
    countRuntimeClosures t = 0 ∧ countDispatchLoops t = 0 ∧ countBlindedCommits t = 1 := by
  dsimp only [termNodes, countRuntimeClosures, countDispatchLoops, countBlindedCommits]
  simp only [collapseMetaTurtle4, sealProgram, HidingCommitCut, measure, measure_stdProgram,
    Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, beq_self_eq_true, ↓reduceIte, and_true]
  omega

/-- Two comparisons and three fail-closed arms add seven nodes per step
relative to unaddressed sequencing. The final rejected exit adds one node. -/
theorem towerCollapse_addr_linear_size_and_single_commit (prog : AddrProgram) :
    let t := collapseAddrMetaTurtle4 p prog
    termNodes t = 24 + 25 * prog.length + (prog.map (fun x => regionCost x.2)).sum ∧
    countRuntimeClosures t = 0 ∧ countDispatchLoops t = 0 ∧ countBlindedCommits t = 1 := by
  refine ⟨?_, sealedSchedule_flat p _ (handlers_flat p) prog⟩
  have h := measure_sealedSchedule { node := 1 } p _ (handlerCounts _ p) prog
  simp only [Nat.one_mul, Nat.add_zero] at h
  exact h

end

/-- A table with a uniform per-step bound produces an affine bound in the
schedule length, regardless of how many of those steps branch. -/
theorem towerCollapse_bounded_steps (p : CapPolicy) (prog : List Region) (bound : Nat)
    (h : ∀ r ∈ prog, regionCost r ≤ bound) :
    termNodes (collapseMetaTurtle4 p prog) ≤ 23 + (18 + bound) * prog.length := by
  have cost : (prog.map regionCost).sum ≤ bound * prog.length := by
    induction prog with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.le_refl]
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add (ih (fun x hx => h x (.tail _ hx))) (h r (.head _))
  rw [(towerCollapse_linear_size_and_single_commit p prog).1, Nat.add_mul]
  omega

/-! ## Complete residual tree size

A region has no size limit. Separate its local cost from the exact constant
for appending a step, then derive *uniform* constants for each instruction
image below. Neither definition of the local cost takes a program prefix.
-/

abbrev EntryCode := Code turtlePhiCtx ExitTy
abbrev BodyCode := Code (ExitCtx turtlePhiCtx) ExitTy

@[expose] def regionBody (ops : MachineStepSemantics Code) (r : Region) : BodyCode :=
  lower (region ops (stepFrame top) r)

@[expose] def regionAstNodes (ops : MachineStepSemantics Code) (r : Region) : Nat :=
  fullTermAstNodes (regionBody ops r)

/-- Variable paths at the entrance to each region. The cap is at index
four, the next PC at one, and the journal at zero. -/
theorem stepFrame_slot_depths :
    let fr := stepFrame (Φ := turtlePhiCtx) top
    phiVarNodes fr.cap = 5 ∧ phiVarNodes fr.pc = 2 ∧ phiVarNodes fr.journal = 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem full_joinExit {a : SortTy} (acc : EntryCode)
    (t e : Code (ExitCtx turtlePhiCtx) a) :
    fullTermAstNodes (joinExit acc t e) =
      fullTermAstNodes acc + 95 + fullTermAstNodes t + fullTermAstNodes e := by
  change 3 + fullTermAstNodes acc +
    (16 + (33 + (34 + (9 + fullTermAstNodes t + fullTermAstNodes e)))) = _
  omega

private theorem full_checkPc (pc : Word) (k : BodyCode) :
    fullTermAstNodes (checkPc (.there top) pc k) = 72 + fullTermAstNodes k := by
  change 36 + (36 + fullTermAstNodes k) = _
  rw [← Nat.add_assoc]

private theorem full_seal (p : CapPolicy) (k : Code turtlePhiCtx W) :
    fullTermAstNodes (sealProgram p k) = 22 + fullTermAstNodes k := by
  change 3 + fullTermAstNodes k + 19 = _
  omega

private theorem full_advanceAddr (ops : MachineStepSemantics Code) (acc : EntryCode) (x : AddrRegion) :
    fullTermAstNodes (advanceAddr ops top acc x) =
      fullTermAstNodes acc + 1 * (189 + regionAstNodes ops x.2) := by
  rw [advanceAddr, full_joinExit, full_checkPc]
  change fullTermAstNodes acc + 95 + (72 + regionAstNodes ops x.2) + 22 = _
  omega

private theorem full_advance (ops : MachineStepSemantics Code) (acc : EntryCode) (r : Region) :
    fullTermAstNodes (advance ops top acc r) =
      fullTermAstNodes acc + 1 * (103 + regionAstNodes ops r) := by
  rw [advance, full_joinExit]
  change fullTermAstNodes acc + 95 + regionAstNodes ops r + 8 = _
  omega

/-- The complete unaddressed schedule also has constant per-step framing. -/
theorem towerCollapse_full_ast_size (p : CapPolicy) (prog : List Region) :
    fullTermAstNodes (collapseMetaTurtle4 p prog) =
      148 + 103 * prog.length + (prog.map (regionAstNodes (handlers p))).sum := by
  rw [collapseMetaTurtle4, full_seal, program, full_joinExit,
    fold_cost (fun t : EntryCode => fullTermAstNodes t) (advance (handlers p) top)
      1 103 (regionAstNodes (handlers p)) (full_advance (handlers p)), Nat.one_mul]
  change 22 + (21 + (103 * prog.length + (prog.map (regionAstNodes (handlers p))).sum) + 95 + 5 + 5) = _
  omega

/-- The two PC comparisons, the failed-exit case and the projection code all
have fixed size. No reference in any of them is shifted by the step index. -/
theorem sealedSchedule_ast_size (p : CapPolicy) (ops : MachineStepSemantics Code)
    (prog : AddrProgram) :
    fullTermAstNodes (sealedSchedule p ops prog) =
      153 + 189 * prog.length + (prog.map (fun x => regionAstNodes ops x.2)).sum := by
  rw [sealedSchedule, full_seal, addrProgram, full_joinExit,
    fold_cost (fun t : EntryCode => fullTermAstNodes t) (advanceAddr ops top)
      1 189 (fun x => regionAstNodes ops x.2) (full_advanceAddr ops), Nat.one_mul]
  change 22 + (21 + (189 * prog.length + (prog.map (fun x => regionAstNodes ops x.2)).sum)
    + 95 + 5 + 10) = _
  omega

theorem sealedSchedule_linear_ast_size (p : CapPolicy) (ops : MachineStepSemantics Code)
    (prog : AddrProgram) (bound : Nat)
    (h : ∀ x ∈ prog, regionAstNodes ops x.2 ≤ bound) :
    fullTermAstNodes (sealedSchedule p ops prog) ≤ 153 + (189 + bound) * prog.length := by
  rw [sealedSchedule_ast_size, Nat.add_mul, ← Nat.add_assoc]
  apply Nat.add_le_add_left
  induction prog with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (.tail _ hx))) (h r (.head _))

/-! ## Maximum width of the contexts at any node -/

private theorem width_joinExit {a : SortTy} (acc : EntryCode)
    (t e : Code (ExitCtx turtlePhiCtx) a) (d : Nat) (hd : 10 ≤ d)
    (ha : termContextWidth acc ≤ d) (ht : termContextWidth t ≤ d)
    (he : termContextWidth e ≤ d) : termContextWidth (joinExit acc t e) ≤ d := by
  change max 4 (max (termContextWidth acc) (max 5 (max 7 (max 6 (max 9 (max 7
    (max 10 (max 8 (max (termContextWidth t) (termContextWidth e)))))))))) ≤ d
  simp only [Nat.max_le]
  omega

private theorem width_checkPc (pc : Word) (k : BodyCode) (d : Nat)
    (hd : 10 ≤ d) (hk : termContextWidth k ≤ d) :
    termContextWidth (checkPc (.there top) pc k) ≤ d := by
  change max 8 (max 8 (max 8 (max 8 (termContextWidth k)))) ≤ d
  simp only [Nat.max_le]
  omega

private theorem width_fold (ops : MachineStepSemantics Code) (prog : AddrProgram) (d : Nat) (hd : 10 ≤ d)
    (h : ∀ x ∈ prog, termContextWidth (regionBody ops x.2) ≤ d)
    (acc : EntryCode) (ha : termContextWidth acc ≤ d) :
    termContextWidth (prog.foldl (advanceAddr ops top) acc) ≤ d := by
  induction prog generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih (fun y hy => h y (.tail _ hy)) _ ?_
    rw [advanceAddr]
    refine width_joinExit _ _ _ d hd ha ?_ ?_
    · exact width_checkPc x.1 (regionBody ops x.2) d hd (h x (.head _))
    · exact Nat.le_trans (by decide : 8 ≤ 10) hd

/-- Combined Φ and Δ width. The outer frame needs at most ten slots including
the two temporary pair fields and the erased linear token. -/
theorem sealedSchedule_context_width (p : CapPolicy) (ops : MachineStepSemantics Code)
    (prog : AddrProgram) (bound : Nat)
    (h : ∀ x ∈ prog, termContextWidth (regionBody ops x.2) ≤ bound) :
    termContextWidth (sealedSchedule p ops prog) ≤ max 10 bound := by
  let d := max 10 bound
  have hd : 10 ≤ d := Nat.le_max_left _ _
  have h8 : 8 ≤ d := Nat.le_trans (by decide : 8 ≤ 10) hd
  change max 4 (max (termContextWidth (addrProgram ops top (.there top)
    (.there (.there top)) prog)) 6) ≤ d
  refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨?_, by omega⟩⟩
  rw [addrProgram]
  refine width_joinExit _ _ _ d hd ?_ h8 h8
  apply width_fold ops prog d hd (fun x hx => Nat.le_trans (h x hx) (Nat.le_max_right _ _))
  exact Nat.le_trans (by decide : 4 ≤ 10) hd

theorem towerCollapse_addr_full_ast_size (p : CapPolicy) (prog : AddrProgram) :
    fullTermAstNodes (collapseAddrMetaTurtle4 p prog) =
      153 + 189 * prog.length + (prog.map (fun x => regionAstNodes (handlers p) x.2)).sum :=
  sealedSchedule_ast_size p (handlers p) prog

theorem towerCollapse_true_linear_ast_size (p : CapPolicy) (prog : AddrProgram) (bound : Nat)
    (h : ∀ x ∈ prog, regionAstNodes (handlers p) x.2 ≤ bound) :
    fullTermAstNodes (collapseAddrMetaTurtle4 p prog) ≤ 153 + (189 + bound) * prog.length :=
  sealedSchedule_linear_ast_size p (handlers p) prog bound h

theorem towerCollapse_context_width (p : CapPolicy) (prog : AddrProgram) (bound : Nat)
    (h : ∀ x ∈ prog, termContextWidth (regionBody (handlers p) x.2) ≤ bound) :
    termContextWidth (collapseAddrMetaTurtle4 p prog) ≤ max 10 bound :=
  sealedSchedule_context_width p (handlers p) prog bound h

/-! ## A fixed decoder and image bound all schedules

The argument is finite because addresses are words, even when operations
and regions have no a priori size bound. This is an existence proof. It
neither executes a scan of the address space nor assumes a bound on the
compiled schedule.
-/

private theorem bound_nat_prefix (f : Nat → Nat) (n : Nat) : ∃ b, ∀ i < n, f i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (f n), ?_⟩
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => subst i; exact Nat.le_max_right _ _
    | inr lt => exact Nat.le_trans (hb i lt) (Nat.le_max_left _ _)

private theorem bound_word (f : Word → Nat) : ∃ b, ∀ pc, f pc ≤ b := by
  obtain ⟨b, hb⟩ := bound_nat_prefix (fun i => f (BitVec.ofNat 64 i)) (2 ^ 64)
  refine ⟨b, ?_⟩
  intro pc
  have h : BitVec.ofNat 64 pc.toNat = pc :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt pc.isLt)
  have h' := hb pc.toNat pc.isLt
  change f (BitVec.ofNat 64 pc.toNat) ≤ b at h'
  rw [h] at h'
  exact h'

section
variable {State Op : Type} {fetch : State → Option Op}
    {step : State → IsaStepOutcome State Unit}
    (T : Table ⟨State, Op, Unit, fetch, step⟩ word64MachineSig)
    (img : StaticImage Word Op)

private theorem residualize_bounded (f : Region → Nat) (b : Nat)
    (hb : ∀ pc, ((img.lookup pc).map (fun op => f (T.sem op))).getD 0 ≤ b)
    (pcs : List Word) (block : ResidualBlock word64MachineSig Unit)
    (hr : residualize T img pcs = some block) : ∀ x ∈ block.steps, f x.2 ≤ b := by
  induction pcs generalizing block with
  | nil =>
    simp only [residualize, Option.some.injEq] at hr
    subst block
    exact fun _ h => False.elim (List.not_mem_nil h)
  | cons pc pcs ih =>
    rw [residualize] at hr
    cases h : img.lookup pc with
    | none => simp only [h, reduceCtorEq] at hr
    | some op =>
      cases ht : residualize T img pcs with
      | none => simp only [h, ht, reduceCtorEq] at hr
      | some tail =>
        simp only [h, ht, Option.some.injEq] at hr
        subst block
        intro x hx
        cases hx with
        | head =>
          have hi := hb pc
          rw [h] at hi
          exact hi
        | tail _ hy => exact ih tail ht x hy

/-- Uniform Θ(N) tree size and O(1) combined context width for each fixed
table and image. Constants are chosen *before* the schedule, with no
well-formedness, successful execution or size assumptions on its regions. -/
theorem sealedSchedule_uniform_image_bounds (p : CapPolicy) (ops : MachineStepSemantics Code) :
    ∃ c d : Nat, ∀ (pcs : List Word) (block : ResidualBlock word64MachineSig Unit),
      residualize T img pcs = some block →
      let t := sealedSchedule p ops block.steps
      153 + 189 * block.steps.length ≤ fullTermAstNodes t ∧
      fullTermAstNodes t ≤ 153 + c * block.steps.length ∧
      termContextWidth t ≤ d := by
  let f := fun r => max (regionAstNodes ops r) (termContextWidth (regionBody ops r))
  obtain ⟨b, hb⟩ := bound_word fun pc => ((img.lookup pc).map (fun op => f (T.sem op))).getD 0
  refine ⟨189 + b, max 10 b, ?_⟩
  intro pcs block hr t
  have h := residualize_bounded T img f b hb pcs block hr
  refine ⟨?_, sealedSchedule_linear_ast_size p ops block.steps b (fun x hx => (Nat.max_le.mp
    (h x hx)).1), sealedSchedule_context_width p ops block.steps b (fun x hx => (Nat.max_le.mp
    (h x hx)).2)⟩
  unfold t
  rw [sealedSchedule_ast_size]
  exact Nat.le_add_right _ _

/-- The standard handlers also leave exactly one blinded commit. -/
theorem towerCollapse_uniform_image_bounds (p : CapPolicy) :
    ∃ c d : Nat, ∀ (pcs : List Word) (block : ResidualBlock word64MachineSig Unit),
      residualize T img pcs = some block →
      let t := collapseAddrMetaTurtle4 p block.steps
      153 + 189 * block.steps.length ≤ fullTermAstNodes t ∧
      fullTermAstNodes t ≤ 153 + c * block.steps.length ∧
      termContextWidth t ≤ d ∧ countBlindedCommits t = 1 := by
  obtain ⟨c, d, h⟩ := sealedSchedule_uniform_image_bounds T img p (handlers p)
  refine ⟨c, d, ?_⟩
  intro pcs block hr
  obtain ⟨lo, hi, wide⟩ := h pcs block hr
  exact ⟨lo, hi, wide, (towerCollapse_addr_linear_size_and_single_commit p block.steps).2.2.2⟩

end

end Aurora.Meta.TowerCollapse
