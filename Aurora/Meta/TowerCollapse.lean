module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerRefinement
public import Aurora.Meta.TowerSize
public import Aurora.Meta.TowerMigration

/-!
# Machine-table staging, capability safety and executable regressions

`TowerCompiler` stages each region as a contextual metaprogram and folds
the schedule at fixed scope. `TowerSemantics` and `TowerRefinement` relate
that fold to execution with all observations, including trapped prefixes.
`TowerSize` accounts for variable paths and context evidence. Handler
composition and suspended upgrades are exported through `TowerMigration`.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Φ : Ctx} {a b : SortTy}

open MachineTableStepInterp

variable {α β : Type}

/-- A failed bank, rights or byte-interval check precedes even the meter
test. No access, commitment, state change or suffix evaluation occurs. -/
theorem denied_load_no_probe (p : CapPolicy) (c : CapVal) (st : MachineState)
    (lease j : Word) (space : Nat) (x : Operand) (k : Region) (rs : List Region)
    (h : permitted p c p.readRights space (evalTerm (snapshot st st.pc) [] x) = false) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p (.letLoad .need space x k :: rs)) =
        (.trapped .capFault st, StepObs.empty) := by
  rw [towerCollapse_sound]
  simp only [specMetaTurtle4, programRef, regionRef, loadRef, h]
  rfl

theorem denied_store_no_probe (p : CapPolicy) (c : CapVal) (st : MachineState)
    (lease j : Word) (space : Nat) (x v : Operand) (ws : Writes) (ss : Stores)
    (n : Control) (cost : Nat) (rs : List Region)
    (h : permitted p c p.writeRights space (evalTerm (snapshot st st.pc) [] x) = false) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p (.commit ws ((space, x, v) :: ss) cost n :: rs)) =
        (.trapped .capFault st, StepObs.empty) := by
  rw [towerCollapse_sound]
  simp only [specMetaTurtle4, programRef, regionRef, storesRef, storeRef, h]
  rfl

/-- Bounds have their ordinary mathematical meaning even at the end of the
64-bit address space. The addition in the specification is unbounded. -/
theorem inBounds_iff (p : CapPolicy) (x : Word) :
    inBounds p x = true ↔
      p.firstByte.toNat ≤ x.toNat ∧ x.toNat + 7 ≤ p.lastByte.toNat := by
  simp only [inBounds, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult_eq_decide,
    decide_eq_false_iff_not, show (7 : Word).toNat = 7 from rfl]
  by_cases h : 7 ≤ p.lastByte.toNat
  · rw [BitVec.toNat_sub_of_le (show (7 : Word) ≤ p.lastByte from h),
      show (7 : Word).toNat = 7 from rfl]
    omega
  · omega

@[expose] def eventAllowed (p : CapPolicy) (c : CapVal) (e : MemAccess) : Bool :=
  e.byteCount == 8 && permitted p c (if e.isWrite then p.writeRights else p.readRights)
    e.space e.addr

section
variable (p : CapPolicy) (c : CapVal)

private theorem seq_allowed (x : Result α) (k : α → MachineState → Result β)
    (hx : x.2.memAccesses.all (eventAllowed p c) = true)
    (hk : ∀ a s, (k a s).2.memAccesses.all (eventAllowed p c) = true) :
    (seq x k).2.memAccesses.all (eventAllowed p c) = true := by
  obtain ⟨out, o⟩ := x
  cases out with
  | trapped => exact hx
  | ok a s =>
    change (o.memAccesses ++ (k a s).2.memAccesses).all _ = true
    rw [List.all_append, hk]
    exact Bool.and_eq_true_iff.mpr ⟨hx, rfl⟩

/-- State at the end of a prefix, including the state carried by a trap. -/
@[expose] def postState : StepOutcome α → MachineState
  | .ok _ st | .trapped _ st => st

/-- The memory handler may change authorized cells only. Before the outer
cut, neither successful steps nor failing steps may consume blinding tape. -/
structure PrefixSafe (st : MachineState) (x : Result α) : Prop where
  allowed : x.2.memAccesses.all (eventAllowed p c) = true
  count : x.2.transcriptCount = 0
  nonce : (postState x.1).blindNonce = st.blindNonce
  tape : (postState x.1).transcript = st.transcript
  frame : ∀ space addr, permitted p c p.writeRights space addr = false →
    (postState x.1).mem space addr = st.mem space addr

private theorem trap_safe (st : MachineState) (why : TrapReason) :
    PrefixSafe p c st (trap (α := α) why st) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem seq_safe (st : MachineState) (x : Result α) (k : α → MachineState → Result β)
    (hx : PrefixSafe p c st x) (hk : ∀ v s, PrefixSafe p c s (k v s)) :
    PrefixSafe p c st (seq x k) := by
  have ha := seq_allowed p c x k hx.allowed (fun v s => (hk v s).allowed)
  obtain ⟨out, obs⟩ := x
  cases out with
  | trapped => exact ⟨ha, hx.count, hx.nonce, hx.tape, hx.frame⟩
  | ok v mid =>
    have hy := hk v mid
    refine ⟨ha, ?_, hy.nonce.trans hx.nonce, hy.tape.trans hx.tape,
      fun s a h => (hy.frame s a h).trans (hx.frame s a h)⟩
    change obs.transcriptCount + (k v mid).2.transcriptCount = 0
    rw [hy.count, Nat.add_zero]
    exact hx.count

private theorem store_safe (st : MachineState) (space : Nat) (x v j : Word) :
    PrefixSafe p c st (storeRef p c st space x v j) := by
  unfold storeRef
  split
  · rename_i h
    split
    · exact trap_safe _ _ _ _
    · refine ⟨?_, rfl, rfl, rfl, ?_⟩
      · change (eventAllowed p c ⟨space, x, 8, true⟩ && true) = true
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, h⟩, rfl⟩
      · intro s a denied
        change writeCell st.mem space x v s a = st.mem s a
        unfold writeCell
        split
        · rename_i hit
          simp only [Bool.and_eq_true, beq_iff_eq] at hit
          rw [hit.1, hit.2, h] at denied
          cases denied
        · rfl
  · exact trap_safe _ _ _ _

private theorem load_safe (st : MachineState) (space : Nat) (x : Word) :
    PrefixSafe p c st (loadRef p c st space x) := by
  unfold loadRef
  split
  · rename_i h
    split
    · exact trap_safe _ _ _ _
    · refine ⟨?_, rfl, rfl, rfl, fun _ _ _ => rfl⟩
      change (eventAllowed p c ⟨space, x, 8, false⟩ && true) = true
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, h⟩, rfl⟩
  · exact trap_safe _ _ _ _

private theorem stores_safe (env : List Word) (pc : Word) (ps : List (Nat × Word))
    (ws : Writes) (n : Control) (ss : Stores) (j : Word) (st : MachineState) :
    PrefixSafe p c st (storesRef p c pc env ps ws n ss j st) := by
  induction ss generalizing j st with
  | nil =>
    cases n with
    | fault => exact trap_safe _ _ _ _
    | jump | envCall | halt | haltWord =>
      simp only [storesRef, writesRef, controlRef, finishRef]
      split
      · exact trap_safe _ _ _ _
      · exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | cons hd tl ih =>
    obtain ⟨s, a, v⟩ := hd
    rw [storesRef]
    exact seq_safe p c st _ _ (store_safe p c st s _ _ j) ih

private theorem region_safe (pc j : Word) (r : Region) (env : List Word) (st : MachineState) :
    PrefixSafe p c st (regionRef p c pc j [] r env st) := by
  induction r generalizing j env st with
  | commit => exact stores_safe p c _ _ _ _ _ _ _ _
  | letVal _ _ _ ih => exact ih _ _ _
  | letLoad _ _ _ _ ih =>
    rw [regionRef]
    exact seq_safe p c st _ _ (load_safe p c st _ _) (fun _ _ => ih _ _ _)
  | specCapCheck _ _ ih =>
    rw [regionRef]
    split
    · exact ih _ _ _
    · exact trap_safe _ _ _ _
  | gammaMux _ _ _ it ie =>
    rw [regionRef]
    split
    · exact it _ _ _
    · exact ie _ _ _

theorem addrProgramRef_safe (prog : AddrProgram) (j : Word) (st : MachineState) :
    PrefixSafe p c st (addrProgramRef p c prog j st) := by
  induction prog generalizing j st with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | cons x rs ih =>
    cases x
    rw [addrProgramRef]
    split
    · refine seq_safe p c st _ _ (region_safe p c _ _ _ _ _) ?_
      intro e s
      split
      · exact ih _ _
      · exact trap_safe _ _ _ _
    · exact trap_safe _ _ _ _

/-- Locate the pre-fault state by following successful effects only. At the
first failed permission check we stop *before* invoking the memory handler.
Later stores, writes, and control transfers play no role in this premise. -/
@[expose] def DeniedStores (pre : MachineState) (pc : Word) (env : List Word) :
    Stores → Word → MachineState → Prop
  | [], _, _ => False
  | (s, addr, val) :: ss, j, st =>
    let x := evalTerm (snapshot st pc) env addr
    if permitted p c p.writeRights s x then
      ∃ j' mid, (storeRef p c st s x (evalTerm (snapshot st pc) env val) j).1 = .ok j' mid ∧
        DeniedStores pre pc env ss j' mid
    else st = pre

@[expose] def DeniedRegion (pre : MachineState) (pc j : Word) :
    Region → List Word → MachineState → Prop
  | .letVal _ x k, env, st =>
    DeniedRegion pre pc j k (evalTerm (snapshot st pc) env x :: env) st
  | .letLoad _ s addr k, env, st =>
    let x := evalTerm (snapshot st pc) env addr
    if permitted p c p.readRights s x then
      ∃ w mid, (loadRef p c st s x).1 = .ok w mid ∧ DeniedRegion pre pc (loadEvent s x w j) k (w :: env) mid
    else st = pre
  | .specCapCheck g k, env, st =>
    if evalPred (snapshot st pc) env g then DeniedRegion pre pc j k env st else st = pre
  | .gammaMux g t f, env, st =>
    if evalPred (snapshot st pc) env g then DeniedRegion pre pc j t env st
    else DeniedRegion pre pc j f env st
  | .commit _ ss _ _, env, st => DeniedStores p c pre pc env ss j st

/-- A denial must be reached. An untaken branch, an earlier meter fault or
a PC mismatch cannot establish this predicate. A failing explicit region
guard counts as a denial alongside load and store checks. The region
need never return a result. -/
@[expose] def DeniedAt (pre : MachineState) : AddrProgram → Word → MachineState → Prop
  | [], _, _ => False
  | (expected, r) :: rs, j, st =>
    st.pc = expected ∧
      (DeniedRegion p c pre st.pc j r [] st ∨
        ∃ (j' : Word) (mid : MachineState),
          (regionRef p c st.pc j [] r [] st).1 = .ok (true, mid.pc, j') mid ∧
          DeniedAt pre rs j' mid)

private theorem seq_failed {x : Result α} (k : α → MachineState → Result β)
    {s : MachineState} (hx : x.1 = .trapped .capFault s) :
    (seq x k).1 = .trapped .capFault s := by
  obtain ⟨out, obs⟩ := x
  cases hx
  rfl

private theorem seq_reached {x : Result α} {k : α → MachineState → Result β}
    {v : α} {mid pre : MachineState} (hx : x.1 = .ok v mid)
    (hk : (k v mid).1 = .trapped .capFault pre) :
    (seq x k).1 = .trapped .capFault pre := by
  obtain ⟨out, obs⟩ := x
  cases hx
  exact hk

private theorem denied_stores_trap (pre : MachineState) (pc : Word) (env : List Word)
    (ws : Writes) (n : Control) (ss : Stores) (j : Word) (st : MachineState)
    (h : DeniedStores p c pre pc env ss j st) :
    (storesRef p c pc env [] ws n ss j st).1 = .trapped .capFault pre := by
  induction ss generalizing j st with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨space, addr, val⟩ := hd
    dsimp only [DeniedStores] at h
    rw [storesRef]
    split at h
    · obtain ⟨j', mid, hx, hk⟩ := h
      exact seq_reached hx (ih j' mid hk)
    · rename_i bad
      subst pre
      apply seq_failed
      dsimp only [storeRef]
      rw [ite_eq_right bad]
      rfl

private theorem denied_region_trap (pre : MachineState) (pc j : Word)
    (r : Region) (env : List Word) (st : MachineState)
    (h : DeniedRegion p c pre pc j r env st) :
    (regionRef p c pc j [] r env st).1 = .trapped .capFault pre := by
  induction r generalizing j env st with
  | commit => exact denied_stores_trap p c pre pc env _ _ _ _ _ h
  | letVal _ _ _ ih => exact ih _ _ _ h
  | letLoad _ space addr k ih =>
    dsimp only [DeniedRegion] at h
    rw [regionRef]
    split at h
    · obtain ⟨w, mid, hx, hk⟩ := h
      exact seq_reached hx (ih _ (w :: env) mid hk)
    · rename_i bad
      subst pre
      apply seq_failed
      dsimp only [loadRef]
      rw [ite_eq_right bad]
      rfl
  | specCapCheck g k ih =>
    rw [DeniedRegion] at h
    rw [regionRef]
    cases hg : evalPred (snapshot st pc) env g <;> rw [hg] at h
    · subst pre
      rfl
    · exact ih _ _ _ h
  | gammaMux g t f it ie =>
    rw [DeniedRegion] at h
    rw [regionRef]
    cases hg : evalPred (snapshot st pc) env g <;> rw [hg] at h
    · exact ie _ _ _ h
    · exact it _ _ _ h

private theorem denied_at_trap (pre : MachineState) (prog : AddrProgram)
    (j : Word) (st : MachineState) (h : DeniedAt p c pre prog j st) :
    (addrProgramRef p c prog j st).1 = .trapped .capFault pre := by
  induction prog generalizing j st with
  | nil => cases h
  | cons head rs ih =>
    obtain ⟨expected, r⟩ := head
    obtain ⟨hit, h⟩ := h
    rw [addrProgramRef, ite_eq_left (beq_iff_eq.mpr hit)]
    rcases h with here | ⟨j', mid, hr, later⟩
    · exact seq_failed _ (denied_region_trap p c pre _ _ r _ _ here)
    · exact seq_reached hr (ih j' mid later)

/-- Denial by the membrane or an explicit guard returns the exact pre-fault
state, even in the middle of a store batch. All unwritable cells agree
with the program's original memory, and
the entire successful prefix has emitted no seal or transcript words. -/
theorem towerCollapse_unauthorized_mem_never_writes_or_seals
    (prog : AddrProgram) (lease j : Word) (st pre : MachineState)
    (denied : DeniedAt p c pre prog j st) :
    let z := evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p prog)
    z.1 = .trapped .capFault pre ∧
    (∀ space addr, permitted p c p.writeRights space addr = false →
      pre.mem space addr = st.mem space addr) ∧
    pre.blindNonce = st.blindNonce ∧ pre.transcript = st.transcript ∧
    z.2.transcriptCount = 0 ∧ z.2.memAccesses.all (eventAllowed p c) = true := by
  dsimp only
  rw [towerCollapse_addr_sound]
  have hx := denied_at_trap p c pre prog j st denied
  have safe := addrProgramRef_safe p c prog j st
  generalize addrProgramRef p c prog j st = x at hx safe ⊢
  obtain ⟨out, obs⟩ := x
  cases hx
  exact ⟨rfl, safe.frame, safe.nonce, safe.tape, safe.count, safe.allowed⟩

private theorem program_allowed (prog : List Region) (pc j : Word) (st : MachineState) :
    (programRef p c prog pc j st).2.memAccesses.all (eventAllowed p c) = true := by
  induction prog generalizing pc j st with
  | nil => rfl
  | cons _ _ ih =>
    rw [programRef]
    refine seq_allowed p c _ _ (region_safe p c _ _ _ _ _).allowed ?_
    intro e s
    split
    · exact ih _ _ _
    · rfl

/-- Every actual read and write in the Core trace was authorized, including
the prefix of a computation that traps. The payload, PC and journal may all
be dynamic. No assumption about the input capability is needed. -/
theorem towerCollapse_cap_safe (prog : List Region) (lease j : Word) (st : MachineState) :
    (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p prog)).2.memAccesses.all (eventAllowed p c) = true := by
  rw [towerCollapse_sound]
  exact seq_allowed p c _ (sealRef p lease) (program_allowed p c _ _ _ _) (fun _ _ => rfl)
end

/-- Execute a residual block with the PC binding taken from the supplied
state. Callers need not construct or synchronize a separate Φ. -/
@[expose] def runAddrBlock (p : CapPolicy) (block : ResidualBlock word64MachineSig Unit)
    (c : CapVal) (lease j : Word) (st : MachineState) : Result (Word × Word) :=
  evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
    (collapseAddrMetaTurtle4 p block.steps)

/-- A residual failure with the full fixed-cost budget prevents the seal.
This includes a discontinuity at *any* depth, independently of the memory
meter, and covers host exits that cannot continue a residual block. -/
theorem towerCollapse_evalResidualSteps_failure (p : CapPolicy)
    (block : ResidualBlock word64MachineSig Unit) (c : CapVal) (lease j : Word)
    (st : MachineState)
    (failed : evalResidualSteps block.steps
      (funded st (block.steps.map (fun x => fixedBudget x.2)).sum) = none) :
    let z := runAddrBlock p block c lease j st
    (∃ reason s, z.1 = .trapped reason s) ∧ PrefixSafe p c st z := by
  unfold runAddrBlock
  rw [towerCollapse_addr_sound]
  have safe := addrProgramRef_safe p c block.steps j st
  generalize hr : addrProgramRef p c block.steps j st = x at safe ⊢
  obtain ⟨out, obs⟩ := x
  cases out with
  | trapped reason s =>
    exact ⟨⟨reason, s, rfl⟩, safe.allowed, safe.count, safe.nonce, safe.tape, safe.frame⟩
  | ok v s =>
    obtain ⟨cost, le, run⟩ := addr_success p c block.steps j st v s (congrArg Prod.fst hr)
    obtain ⟨tr, ht, _, _⟩ := run ((block.steps.map (fun x => fixedBudget x.2)).sum - cost)
    rw [Nat.add_sub_of_le le, failed] at ht
    cases ht

/-! ## Executable regression cases -/

@[expose] def samplePolicy : CapPolicy := ⟨7, 1, 2, 16, 23, 0x70571E04⟩
@[expose] def sampleCap : CapVal := ⟨1, 7, 3, 0, 0⟩

@[expose] def sampleState : MachineState where
  pc := 256
  regs := fun r => match r with | 0 => 16 | 1 => 3 | 2 => 4 | _ => 0
  mem := fun _ _ => 0
  transcript := []
  squeezeCursor := 0
  meter := 2
  padTape := fun n => some (fun i => UInt64.ofNat (137 + 3 * n + i))

theorem prefixSafe_witness :
    PrefixSafe samplePolicy sampleCap sampleState (storeRef samplePolicy sampleCap sampleState 7 16 99 0) ∧
    (postState (storeRef samplePolicy sampleCap sampleState 7 16 99 0).1).mem 7 16 = 99 :=
  ⟨store_safe _ _ _ _ _ _ _, rfl⟩

/-- Swap two registers while storing through the old destination. The next
mux reloads through the new address, reads the new PC, and exits. Both dead
arms would trap. The schedule tail must also be skipped. -/
@[expose] def sampleProgram : List Region :=
  let bad : Region := .letLoad .pos 7 (.const 17) (.commit [] [] 0 (.fault 1))
  [ .gammaMux (.cmp false (.reg 1) (.reg 2))
      (.commit [(0, .reg 1), (1, .reg 0)] [(7, .reg 0, .bin .add (.reg 1) (.reg 2))]
        0 (.jump (.un 4 .pc))) bad,
    .letLoad .need 7 (.reg 1)
      (.gammaMux (.pand (.pnot (.cmp false (.bvar 0) (.const 7))) (.cmp true .pc (.const 256)))
        (.letVal .neg (.bin .bitAnd (.bvar 0) (.const 15))
          (.commit [(5, .select false (.reg 0) (.reg 1)
            (.bin .bitXor (.bvar 0) (.reg 0)) (.const 99))]
            [] 0 (.haltWord (.bvar 0) BitVec.toNat))) bad),
    bad ]

@[expose] def sampleJournal : Word :=
  regEvent 5 4 (loadEvent 7 16 7 (regEvent 1 16 (regEvent 0 3 (storeEvent 7 16 7 0))))

set_option maxRecDepth 4096 in
theorem tower_execution_witness :
    let z := evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
      sampleState (collapseMetaTurtle4 samplePolicy sampleProgram)
    z.2.memAccesses = [⟨7, 16, 8, true⟩, ⟨7, 16, 8, false⟩] ∧ z.2.pcTrace = [260] ∧
    match z.1 with
    | .trapped _ _ => False
    | .ok payload s =>
      payload = ((42 : Word), sampleJournal) ∧ s.regs 0 = 3 ∧ s.regs 1 = 16 ∧
      s.regs 5 = 4 ∧ s.mem 7 16 = 7 ∧ s.meter = 0 ∧ s.pc = 260 ∧ s.blindNonce = 1 := by
  dsimp only
  rw [towerCollapse_sound]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem capability_boundaries_witness :
    permitted samplePolicy sampleCap 2 7 16 = true ∧
    permitted samplePolicy sampleCap 2 7 17 = false ∧
    permitted samplePolicy sampleCap 2 7 15 = false ∧
    permitted samplePolicy sampleCap 2 8 16 = false ∧
    permitted samplePolicy { sampleCap with rightsBits := 1 } 2 7 16 = false ∧
    inBounds { samplePolicy with firstByte := 0, lastByte := 6 } 0 = false ∧
    inBounds { samplePolicy with lastByte := 0xffffffffffffffff } 0xffffffffffffffff = false := by
  decide

/-- The swap, load and mux example runs on both evaluators with the original
meter. This also exhibits a nonempty call to the zero fixed charge theorem. -/
theorem towerCollapse_same_meter_witness :
    ∃ s : MachineState,
      (evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
        sampleState (collapseMetaTurtle4 samplePolicy sampleProgram)).1 =
          .ok ((42 : Word), sampleJournal) s ∧
      tableRun sampleProgram (snapshot sampleState sampleState.pc) =
        some (snapshot s s.pc, true) := by
  have h := tower_execution_witness.2.2
  cases he : (evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
      sampleState (collapseMetaTurtle4 samplePolicy sampleProgram)).1 with
  | trapped => rw [he] at h; cases h
  | ok pair s =>
    rw [he] at h
    dsimp only at h
    rw [h.1] at he
    exact ⟨s, congrArg (fun v => Prelude.StepOutcome.ok v s) h.1,
      towerCollapse_same_meter samplePolicy sampleProgram sampleCap 42 0 sampleState
        (42, sampleJournal) s rfl he⟩

/-- A read-only decoded instruction image. Its values are the same regions
that the generator accepts. Missing instruction addresses fault. -/
@[expose] def decodedMachine (image : StaticImage Word Region) : Machine where
  State := Val
  Op := Region
  EnvReq := Unit
  fetch := fun s => image.lookup s.pc
  step := fun s => match image.lookup s.pc with
    | none => .fault faultMemAccess
    | some r => (evalStepRegion r s).1

@[expose] def decodedTable (image : StaticImage Word Region) :
    Table (decodedMachine image) word64MachineSig where
  enc := id
  sem := id
  sound := by
    intro s op h
    change image.lookup (MachineSig.Val.pc (Sig := word64MachineSig) s) = some op at h
    dsimp only [decodedMachine]
    rw [h]
    change IsaStepOutcome.mapState id (evalStepRegion op s).1 = (evalStepRegion op s).1
    cases (evalStepRegion op s).1 <;> rfl

theorem decoded_image_immutable (image : StaticImage Word Region) (n : Nat) (s : Val) :
    CodeImmutableAlong (decodedTable image) image n s := by
  induction n generalizing s with
  | zero => simp only [CodeImmutableAlong]
  | succ n ih => exact ⟨rfl, fun next _ => ih next⟩

/-- Compose the addressed compiler with instruction fetch, using the
table's residualization theorem for the same static image and PC list. -/
theorem towerCollapse_residualize_sound (p : CapPolicy) (img : StaticImage Word Region)
    (pcs : List Word) (block : ResidualBlock word64MachineSig Unit)
    (c : CapVal) (lease j : Word) (st : MachineState) (result : Word × Word) (s : MachineState)
    (hr : residualize (decodedTable img) img pcs = some block)
    (h : (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p block.steps)).1 = .ok result s) :
    ∃ cost ≤ (block.steps.map (fun x => fixedBudget x.2)).sum, ∀ slack,
      runMachineSteps (decodedMachine img) pcs.length (funded st (cost + slack)) =
        some (funded s slack) := by
  obtain ⟨cost, le, steps⟩ :=
    towerCollapse_evalResidualSteps_sound p block.steps c lease j st result s h
  refine ⟨cost, le, ?_⟩
  intro slack
  obtain ⟨tr, run, _, _⟩ := steps slack
  obtain ⟨last, hm, he, _⟩ := residualize_sound (decodedTable img) img pcs block hr
    (funded st (cost + slack)) (funded s slack) tr
    (decoded_image_immutable img pcs.length _) run
  exact hm.trans (congrArg some he)

/-- Two different instruction addresses, a store through the old register
and a reload after the jump. The second fetch sees the unchanged image. -/
theorem codeImmutableAlong_witness :
    let a : Region := .commit [(0, .const 23)] [(7, .reg 0, .reg 2)] 0 (.jump (.un 4 .pc))
    let b : Region := .letLoad .need 7 (.const 16)
      (.commit [(5, .bvar 0)] [] 0 (.jump (.un 4 .pc)))
    let img : StaticImage Word Region :=
      ⟨fun pc => if pc == 256 then some a else if pc == 260 then some b else none⟩
    let v := snapshot sampleState sampleState.pc
    CodeImmutableAlong (decodedTable img) img 2 v ∧
    residualize (decodedTable img) img [256, 260] = some ⟨[(256, a), (260, b)]⟩ ∧
    ∃ s : Val, runMachineSteps (decodedMachine img) 2 v = some s ∧
      tableRun [a, b] v = some (s, true) ∧ s.pc = 264 ∧ s.regs 5 = 4 ∧ s.mem 7 16 = 4 := by
  intro a b img v
  let final : Val :=
    ⟨264, updateRegs word64MachineSig (updateRegs word64MachineSig v.regs [(0, 23)]) [(5, 4)],
      writeCell v.mem 7 16 4, 0⟩
  exact ⟨decoded_image_immutable img 2 v, rfl, final, rfl, rfl, rfl, rfl, rfl⟩

/-- Reject an unexpected entry before the first operand, store or seal. -/
theorem towerCollapse_pc_guard (p : CapPolicy) (c : CapVal) (lease j : Word)
    (st : MachineState) (expected : Word) (r : Region) (rs : AddrProgram)
    (miss : st.pc ≠ expected) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p ((expected, r) :: rs)) =
        (.trapped .capFault st, StepObs.empty) ∧
    evalResidualSteps ((expected, r) :: rs) (snapshot st st.pc) = none := by
  have hm : (st.pc == expected) = false := beq_eq_false_iff_ne.mpr miss
  constructor
  · rw [towerCollapse_addr_sound, addrProgramRef, hm]
    rfl
  · erw [evalResidualSteps, show word64MachineSig.addrEq (snapshot st st.pc).pc expected = false
      from hm]
    rfl


private theorem jump_prefix (p : CapPolicy) (c : CapVal) (st : MachineState)
    (j dst : Word) (rs : AddrProgram) :
    addrProgramRef p c ((st.pc, .commit [] [] 0 (.jump (.const dst))) :: rs) j st =
      seq (.ok (true, dst, j) { st with pc := dst },
        { StepObs.empty with pcTrace := [dst] })
        (fun e s => if e.1 then addrProgramRef p c rs e.2.2 s else trap .capFault s) := by
  rw [addrProgramRef, beq_self_eq_true, ite_eq_left rfl]
  rfl

/-- After an unconditional jump, a mismatch traps before the next instruction
for every possible suffix and every entry state, including a nonempty tape. -/
theorem jump_mismatch (p : CapPolicy) (c : CapVal) (st : MachineState)
    (lease j dst expected : Word) (r : Region) (rs : AddrProgram) (miss : dst ≠ expected) :
    let prog := (st.pc, (StepRegion.commit [] [] 0 (.jump (.const dst)) : Region)) ::
      (expected, r) :: rs
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseAddrMetaTurtle4 p prog) =
        (.trapped .capFault { st with pc := dst }, { StepObs.empty with pcTrace := [dst] }) ∧
    evalResidualSteps prog (snapshot st st.pc) = none := by
  intro prog
  unfold prog
  have hm : (dst == expected) = false := beq_eq_false_iff_ne.mpr miss
  constructor
  · rw [towerCollapse_addr_sound, jump_prefix]
    dsimp only [seq, ↓reduceIte]
    rw [addrProgramRef, hm]
    rfl
  · have hj : (evalStepRegion (.commit [] [] 0 (.jump (.const dst)) : Region)
        (snapshot st st.pc)).1 = .next (snapshot st dst) := by
      simp only [evalStepRegion, evalStepRegionAux, evalCommitStores, Nat.add_zero, Nat.zero_le,
        decide_true, ↓reduceIte, Nat.sub_zero]
      rfl
    have hs : evalResidualSteps ((expected, r) :: rs) (snapshot st dst) = none := by
      erw [evalResidualSteps, show word64MachineSig.addrEq (snapshot st dst).pc expected = false from hm]
      rfl
    erw [evalResidualSteps, show word64MachineSig.addrEq (snapshot st st.pc).pc st.pc = true
      from beq_self_eq_true _, ite_eq_left rfl]
    dsimp only
    erw [hj]
    simp only [hs]

/-- The final write succeeded and the seal advanced the nonce. -/
@[expose] def storeReached (w : Word) (nonce : Nat) (out : StepOutcome (Word × Word)) : Prop :=
  match out with
  | .trapped _ _ => False
  | .ok _ post => post.mem 7 16 = w ∧ post.blindNonce = nonce

private theorem jump_store (st : MachineState) (m : st.meter ≠ 0) (dst next w : Word) :
    storeReached w (st.blindNonce + 1) (evalSem (inputs sampleCap st.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
      st (collapseAddrMetaTurtle4 samplePolicy [
        (st.pc, .commit [] [] 0 (.jump (.const dst))),
        (dst, .commit [] [(7, .const 16, .const w)] 0 (.jump (.const next)))])).1 := by
  rw [towerCollapse_addr_sound, jump_prefix]
  dsimp only [seq, ↓reduceIte]
  erw [addrProgramRef, beq_self_eq_true, ite_eq_left rfl]
  dsimp only [regionRef, storesRef, storeRef, evalTerm]
  erw [capability_boundaries_witness.1, beq_eq_false_iff_ne.mpr m]
  exact ⟨rfl, rfl⟩

/-- The second store is authorized and would succeed if the schedule matched.
Only the PC update of the first jump is observable on the mismatched path. -/
theorem towerCollapse_pc_mismatch_fails_closed :
    let st := { sampleState with pc := 0x1000 }
    let a : Region := .commit [] [] 0 (.jump (.const 0x3000))
    let b : Region := .commit [] [(7, .const 16, .const 99)] 0 (.jump (.const 0x3004))
    let prog : AddrProgram := [(0x1000, a), (0x1004, b)]
    evalSem (inputs sampleCap st.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) st
      (collapseAddrMetaTurtle4 samplePolicy prog) = (.trapped .capFault { st with pc := 0x3000 },
      { StepObs.empty with pcTrace := [0x3000] }) ∧
    evalResidualSteps prog (snapshot st st.pc) = none ∧
    storeReached 99 1 (evalSem (inputs sampleCap st.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) st
      (collapseAddrMetaTurtle4 samplePolicy [(0x1000, a), (0x3000, b)])).1 := by
  intro st a b prog
  -- Keep the capability abstract during unification so the evaluator
  -- cannot unfold the bitwise permission checks on this concrete input.
  have live := jump_store
  generalize sampleCap = cap at live ⊢
  have success := live st (show sampleState.meter ≠ 0 by decide) 0x3000 0x3004 99
  have fail := jump_mismatch samplePolicy cap st 42 0 0x3000 0x1004 b [] (by decide)
  exact ⟨fail.1, fail.2, success⟩

/-- The two jumps are both live. The addressed program consumes exactly the
residualizer's PC schedule, including the reload following the store. -/
theorem towerCollapse_residualize_sound_witness :
    let a : Region := .commit [(0, .const 23)] [(7, .reg 0, .reg 2)] 0 (.jump (.un 4 .pc))
    let b : Region := .letLoad .need 7 (.const 16)
      (.commit [(5, .bvar 0)] [] 0 (.jump (.un 4 .pc)))
    let img : StaticImage Word Region :=
      ⟨fun pc => if pc == 256 then some a else if pc == 260 then some b else none⟩
    let block : ResidualBlock word64MachineSig Unit := ⟨[(256, a), (260, b)]⟩
    residualize (decodedTable img) img [256, 260] = some block ∧
    ∃ result s, (evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
      sampleState (collapseAddrMetaTurtle4 samplePolicy block.steps)).1 = .ok result s ∧
      s.regs 5 = 4 ∧ runMachineSteps (decodedMachine img) 2 (funded sampleState 0) =
        some (funded s 0) := by
  intro a b img block
  have hr : residualize (decodedTable img) img [256, 260] = some block := rfl
  refine ⟨hr, ?_⟩
  have he : ∃ (result : Word × Word) (s : MachineState),
      (evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
        sampleState (collapseAddrMetaTurtle4 samplePolicy block.steps)).1 = .ok result s ∧
      s.regs 5 = 4 := by
    rw [towerCollapse_addr_sound]
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨res, s, hs, hv⟩ := he
  obtain ⟨cost, le, steps⟩ := towerCollapse_residualize_sound samplePolicy img [256, 260]
    block sampleCap 42 0 sampleState res s hr hs
  have hz : cost = 0 := Nat.eq_zero_of_le_zero le
  subst cost
  exact ⟨res, s, hs, hv, steps 0⟩

/-- A read-only handle reaches a valid, in-bounds address. Only the missing
write right distinguishes this from the successful prefix witness. -/
theorem towerCollapse_unauthorized_mem_never_writes_or_seals_witness :
    let c := { sampleCap with rightsBits := 0x01 }
    let ss : Stores := [(7, .const 16, .const 99)]
    let r : Region := .commit [] ss 0 (.jump (.un 4 .pc))
    let prog : AddrProgram := [(sampleState.pc, r)]
    DeniedStores samplePolicy c sampleState sampleState.pc [] ss 0 sampleState ∧
    DeniedRegion samplePolicy c sampleState sampleState.pc 0 r [] sampleState ∧
    DeniedAt samplePolicy c sampleState prog 0 sampleState ∧
    evalSem (inputs c sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) sampleState
      (collapseAddrMetaTurtle4 samplePolicy prog) = (.trapped .capFault sampleState, StepObs.empty) := by
  have bad : permitted samplePolicy { sampleCap with rightsBits := 0x01 }
      samplePolicy.writeRights 7 16 = false := capability_boundaries_witness.2.2.2.2.1
  generalize ({ sampleCap with rightsBits := 0x01 } : CapVal) = cap at bad ⊢
  intro c ss r prog
  have denied : DeniedStores samplePolicy c sampleState sampleState.pc [] ss 0 sampleState := by
    dsimp only [ss, DeniedStores, evalTerm]
    erw [ite_eq_right (Bool.eq_false_iff.mp bad)]
  have hit : DeniedAt samplePolicy c sampleState prog 0 sampleState := ⟨rfl, .inl denied⟩
  refine ⟨denied, denied, hit, ?_⟩
  apply Prod.ext
  · exact (towerCollapse_unauthorized_mem_never_writes_or_seals
      samplePolicy c prog 42 0 sampleState sampleState hit).1
  · rw [towerCollapse_addr_sound]
    dsimp only [prog, r, ss, addrProgramRef, regionRef, storesRef, storeRef, evalTerm]
    erw [bad]
    rfl

/-- A valid first store survives the second store's bounds failure. The
third store would clobber the first one if evaluation resumed. -/
theorem towerCollapse_partial_batch_witness :
    let r : Region := .commit [] [(7, .const 16, .const 41), (7, .const 17, .const 42),
      (7, .const 16, .const 43)] 0 (.jump (.un 4 .pc))
    let prog : AddrProgram := [(sampleState.pc, r)]
    let pre := { sampleState with meter := 1, mem := writeCell sampleState.mem 7 16 41 }
    DeniedAt samplePolicy sampleCap pre prog 0 sampleState ∧
    evalSem (inputs sampleCap sampleState.pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42) sampleState
      (collapseAddrMetaTurtle4 samplePolicy prog) =
        (.trapped .capFault pre, memObs 7 16 true) ∧ pre.mem 7 16 = 41 := by
  intro r prog pre
  have hit : DeniedAt samplePolicy sampleCap pre prog 0 sampleState :=
    ⟨rfl, .inl ⟨storeEvent 7 16 41 0, pre, rfl, rfl⟩⟩
  refine ⟨hit, ?_, rfl⟩
  rw [towerCollapse_addr_sound]
  rfl

set_option maxRecDepth 4096 in
/-- The first step stores and jumps. An out-of-range load in the
second step prevents an otherwise authorized overwrite. -/
theorem towerCollapse_denied_load_after_jump_witness :
    let a : Region := .commit [] [(7, .const 16, .const 41)] 0 (.jump (.const 260))
    let b : Region := .letLoad .need 7 (.reg 2)
      (.commit [] [(7, .const 16, .bvar 0)] 0 (.jump (.const 264)))
    let prog : AddrProgram := [(256, a), (260, b)]
    let pre := { sampleState with pc := 260, meter := 1, mem := writeCell sampleState.mem 7 16 41 }
    DeniedAt samplePolicy sampleCap pre prog 0 sampleState ∧
    runAddrBlock samplePolicy ⟨prog⟩ sampleCap 42 0 sampleState =
      (.trapped .capFault pre, { memObs 7 16 true with pcTrace := [260] }) := by
  intro a b prog pre
  let j := storeEvent 7 16 41 0
  have first : (regionRef samplePolicy sampleCap 256 0 [] a [] sampleState).1 =
      .ok (true, 260, j) pre := rfl
  have second : DeniedAt samplePolicy sampleCap pre [(260, b)] j pre := ⟨rfl, .inl rfl⟩
  have hit : DeniedAt samplePolicy sampleCap pre prog 0 sampleState :=
    ⟨rfl, .inr ⟨j, pre, first, second⟩⟩
  refine ⟨hit, ?_⟩
  unfold runAddrBlock
  rw [towerCollapse_addr_sound]
  rfl

end Aurora.Meta.TowerCollapse
end
