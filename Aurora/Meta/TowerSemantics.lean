module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerCompiler

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Φ : Ctx} {a b : SortTy}

open MachineTableStepInterp

/-! ## Operational reference and compositional evaluation laws -/

abbrev Result (α : Type) := StepOutcome α × StepObs
abbrev Exit := Bool × Word × Word
variable {α β : Type}

@[expose] def ok (v : α) (st : MachineState) : Result α := (.ok v st, StepObs.empty)
@[expose] def trap (r : TrapReason) (st : MachineState) : Result α :=
  (.trapped r st, StepObs.empty)

@[expose] def seq (x : Result α) (k : α → MachineState → Result β) : Result β :=
  match x with
  | (.trapped r s, o) => (.trapped r s, o)
  | (.ok v s, o) =>
    let y := k v s
    (y.1, StepObs.append o y.2)

private theorem empty_l (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o
  simp [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty]

theorem seq_ok (x : α) (st : MachineState) (k : α → MachineState → Result β) :
    seq (ok x st) k = k x st := by
  simp only [seq, ok, empty_l]

@[expose] def extend (φ : PhiEnv Φ) (x : a.denote) : PhiEnv (Under a Φ) :=
  .cons x φ

@[expose] def run (φ : PhiEnv Φ) (st : MachineState) (t : Code Φ a) : Result a.denote :=
  evalSem φ erased st t

theorem run_join (φ : PhiEnv Φ) (st : MachineState)
    (x : Code Φ a) (k : Code (Under a Φ) b) :
    run φ st (join x k) = seq (run φ st x) (fun v s => run (extend φ v) s k) := by
  unfold run join
  rw [evalSem]
  rw [show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  cases evalSem φ erased st x with
  | mk out obs => cases out <;> rfl

theorem run_give (φ : PhiEnv Φ) (st : MachineState) (x : E Φ a) :
    run φ st (give x) = ok (evalExpr φ erased x) st := rfl

@[expose] def truth (x : Bool) : Bool := x

theorem run_branch (φ : PhiEnv Φ) (st : MachineState) (c : E Φ .bool)
    (t e : Code Φ a) :
    run φ st (branch c t e) =
      if truth (evalExpr φ erased c) then run φ st t else run φ st e := by
  let z := if truth (evalExpr φ erased c) then run φ st t else run φ st e
  unfold run branch
  rw [evalSem, show splitDeltaEnv zz erased = (erased, erased) from rfl]
  change (match z with | (out, obs) => (out, StepObs.append StepObs.empty obs)) = z
  cases z
  simp only [empty_l]

private theorem read_get (φ : PhiEnv Φ) (v : Ref Φ a) :
    evalExpr φ erased (get v) = lookupPhi φ v := rfl

private theorem read_top (φ : PhiEnv Φ) (x : a.denote) :
    lookupPhi (extend (a := a) φ x) top = x := rfl

private theorem read_old (φ : PhiEnv Φ) (x : a.denote) (v : Ref Φ b) :
    lookupPhi (extend (a := a) φ x) (.there v) = lookupPhi φ v := rfl

@[expose] def slots (φ : PhiEnv Φ) (f : Frame Φ) : List W.denote :=
  f.slots.map (lookupPhi φ)

@[expose] def pending (φ : PhiEnv Φ) (f : Frame Φ) : List (Nat × W.denote) :=
  f.pending.map (fun p : Nat × Ref Φ W => (p.1, lookupPhi φ p.2))

private theorem slots_wk (φ : PhiEnv Φ) (f : Frame Φ) (x : a.denote) :
    slots (extend (a := a) φ x) f.wk = slots φ f := by
  simp only [slots, Frame.wk, List.map_map, Function.comp_def, read_old]

private theorem pending_wk (φ : PhiEnv Φ) (f : Frame Φ) (x : a.denote) :
    pending (extend (a := a) φ x) f.wk = pending φ f := by
  simp only [pending, Frame.wk, List.map_map, Function.comp_def, read_old]

private theorem read_slot (φ : PhiEnv Φ) (xs : List (Ref Φ W)) (i : Nat) :
    evalExpr φ erased (slot xs i) = listGetD (xs.map (lookupPhi φ)) i (0 : Word) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ n => exact ih n

@[expose] def snapshot (st : MachineState) (pc : Word) : word64MachineSig.Val :=
  ⟨pc, st.regs, st.mem, st.meter⟩

private theorem cmp_eval (φ : PhiEnv Φ) (rev : Bool) (x y : Ref Φ W) :
    evalExpr φ erased (cmp rev (get x) (get y)) =
      word64MachineSig.evalPred rev (lookupPhi φ x) (lookupPhi φ y) := by
  cases rev <;> rfl

private theorem read_lit (φ : PhiEnv Φ) (w : Word) : evalExpr φ erased (lit w) = w := rfl

private theorem read_bool (φ : PhiEnv Φ) (v : Bool) :
    evalExpr φ erased (.litBool (sec := .pub) v unused) = v := rfl

private theorem run_operand (p : CapPolicy) (st : MachineState) (t : Operand)
    (f : Frame Φ) (φ : PhiEnv Φ) :
    run φ st (lower (operand (handlers p) f t)) =
      ok (α := W.denote) (evalTerm (snapshot st (lookupPhi φ f.pc)) (slots φ f) t) st := by
  induction t generalizing Φ with
  | reg => rfl
  | pc => rfl
  | const => rfl
  | bvar i => exact congrArg (fun x : Word => ok x st) (read_slot φ f.slots i)
  | un op x ih =>
    erw [operand, lower_bjoin, run_join, ih, seq_ok]
    rfl
  | bin op x y ix iy =>
    erw [operand, lower_bjoin, run_join, ix, seq_ok, lower_bjoin, run_join, iy, seq_ok, slots_wk]
    rfl
  | select op x y t e ix iy it ie =>
    erw [operand, lower_bjoin, run_join, ix, seq_ok, lower_bjoin, run_join, iy, seq_ok, lower_bbranch, run_branch, cmp_eval]
    erw [slots_wk, it, ie, slots_wk, slots_wk]
    simp only [evalTerm]
    exact (apply_ite (fun v => ok (α := W.denote) v st) _ _ _).symm

private theorem run_guard (p : CapPolicy) (st : MachineState) (g : Guard)
    (f : Frame Φ) (φ : PhiEnv Φ) :
    run φ st (lower (MachineTableStepInterp.guard (handlers p) f g)) =
      ok (α := (Ty.bool (Sig := stdAlgSig)).denote) (evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) g) st := by
  induction g generalizing Φ with
  | litBool => rfl
  | cmp =>
    erw [MachineTableStepInterp.guard, lower_bjoin, run_join, run_operand, seq_ok, lower_bjoin, run_join, run_operand,
      seq_ok, slots_wk, lower_quoteCode, run_give, cmp_eval]
    rfl
  | pnot x ih =>
    erw [MachineTableStepInterp.guard, lower_bjoin, run_join, ih, seq_ok, lower_bbranch, run_branch, read_get, read_top]
    simp only [evalPred]
    unfold truth
    cases evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) x <;> rfl
  | pand x y ix iy | por x y ix iy =>
    erw [MachineTableStepInterp.guard, lower_bjoin, run_join, ix, seq_ok, lower_bbranch, run_branch, iy, slots_wk,
      read_get, read_top]
    simp only [evalPred]
    unfold truth
    cases evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) x <;> rfl

@[expose] def allows (c : CapVal) (bank : Nat) (rights : UInt8) : Bool :=
  c.bankId == bank && decide (u8And c.rightsBits rights = rights)

@[expose] def inBounds (p : CapPolicy) (x : Word) : Bool :=
  !BitVec.ult p.lastByte 7 && !BitVec.ult x p.firstByte && !BitVec.ult (p.lastByte - 7) x

@[expose] def permitted (p : CapPolicy) (c : CapVal) (rights : UInt8)
    (s : Nat) (x : Word) : Bool :=
  allows c p.expectedBank rights && allows c s rights && inBounds p x

@[expose] def memObs (s : Nat) (x : Word) (write : Bool) : StepObs :=
  { StepObs.empty with memAccesses := [⟨s, x, 8, write⟩] }

@[expose] def regEvent (r : Nat) (v j : Word) : Word :=
  let tag := journalMix64 (highLimbs r) (BitVec.ofNat 64 r)
  journalMix64 (journalMix64 (journalMix64 j 1) tag) v

@[expose] def storeEvent (s : Nat) (x v j : Word) : Word :=
  let tag := journalMix64 (highLimbs s) (BitVec.ofNat 64 s)
  journalMix64 (journalMix64 (journalMix64 (journalMix64 j 2) tag) x) v

/-- A successful read contributes its space, address and actual word,
even when the following region never refers to the value again. -/
@[expose] def loadEvent (s : Nat) (x v j : Word) : Word :=
  let tag := journalMix64 (highLimbs s) (BitVec.ofNat 64 s)
  journalMix64 (journalMix64 (journalMix64 (journalMix64 j 3) tag) x) v

/-- At fixed history, space and address, replacing the loaded value always
changes this update. No injectivity across different histories is assumed. -/
theorem loadEvent_word_injective (s : Nat) (x j a b : Word)
    (h : loadEvent s x a j = loadEvent s x b j) : a = b := by
  let tag := journalMix64 (highLimbs s) (BitVec.ofNat 64 s)
  let seed := journalMix64 (journalMix64 (journalMix64 j 3) tag) x
  change journalMix64 seed a = journalMix64 seed b at h
  rw [journalMix64_eq, journalMix64_eq] at h
  have eq : seed ^^^ a = seed ^^^ b := (BitVec.add_left_inj 0x9e3779b97f4a7c15).mp h
  have cancel := congrArg (seed ^^^ ·) eq
  simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using cancel

@[expose] def loadRef (p : CapPolicy) (c : CapVal) (st : MachineState)
    (s : Nat) (x : Word) : Result Word :=
  if permitted p c p.readRights s x then
    if st.meter == 0 then trap .outOfMeter st
    else (.ok (st.mem s x) { st with meter := st.meter - 1 }, memObs s x false)
  else trap .capFault st

@[expose] def storeRef (p : CapPolicy) (c : CapVal) (st : MachineState)
    (s : Nat) (x v j : Word) : Result Word :=
  if permitted p c p.writeRights s x then
    if st.meter == 0 then trap .outOfMeter st
    else (.ok (storeEvent s x v j)
      { st with meter := st.meter - 1, mem := writeCell st.mem s x v }, memObs s x true)
  else trap .capFault st

theorem eventTagHoM_sound (kind : Word) (dest : Nat) :
    evalHoM .nil (eventTagHoM kind dest) = journalMix64 kind (BitVec.ofNat 64 dest) ∧
    denoteHoM .nil .nil (eventTagHoM kind dest) = journalMix64 kind (BitVec.ofNat 64 dest) :=
  ⟨rfl, rfl⟩

private theorem run_blocked (φ : PhiEnv Φ) (st : MachineState) (k : Code Φ W) :
    run φ st (.specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused) k) =
      trap .capFault st := by
  unfold run
  rw [evalSem]
  simp only [evalExpr, show ((0 : Nat) == 1) = false from rfl, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  rfl

private theorem run_deny (φ : PhiEnv Φ) (st : MachineState) :
    run φ st deny = trap .capFault st := rfl

private theorem read_ult (φ : PhiEnv Φ) (x y : E Φ W) :
    truth (evalExpr φ erased (.bvUlt zz x y)) = BitVec.ult (evalExpr φ erased x) (evalExpr φ erased y) := rfl

theorem run_protect (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (rights : UInt8) (s : Nat) (x : Ref Φ W) (k : Code Φ W) :
    run φ st (protect p c rights s x k) =
      if permitted p (lookupPhi φ c) rights s (lookupPhi φ x) then run φ st k
      else trap .capFault st := by
  let a := lookupPhi φ x
  let cap := lookupPhi φ c
  have hb : run φ st (bounds p x k) =
      if inBounds p a then run φ st k else trap .capFault st := by
    simp only [bounds, run_branch, run_deny, read_bool, read_ult, read_get, read_lit]
    change (if BitVec.ult p.lastByte 7 then trap .capFault st
      else if BitVec.ult a p.firstByte then trap .capFault st
      else if BitVec.ult (p.lastByte - 7) a then trap .capFault st else run φ st k) = _
    unfold inBounds
    cases BitVec.ult p.lastByte 7 <;> cases BitVec.ult a p.firstByte <;>
      cases BitVec.ult (p.lastByte - 7) a <;> rfl
  unfold protect permitted
  by_cases he : p.expectedBank = s
  · rw [he, beq_self_eq_true]
    change (if allows cap s rights then run φ st (bounds p x k) else trap .capFault st) = _
    rw [hb]
    cases allows cap s rights <;> rfl
  · rw [show (p.expectedBank == s) = false from beq_eq_false_iff_ne.mpr he]
    have hf : (allows cap p.expectedBank rights && allows cap s rights) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [allows, Bool.and_eq_true, beq_iff_eq] at h
      exact he (h.1.1.symm.trans h.2.1)
    rw [hf]
    exact run_blocked φ st (bounds p x k)

theorem run_load (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (s : Nat) (x : Ref Φ W) :
    run φ st ((handlers p).load c s x) =
      loadRef p (lookupPhi φ c) st s (lookupPhi φ x) := by
  change run φ st (protect p c p.readRights s x (base.load c s x)) = _
  rw [run_protect]
  unfold loadRef
  split
  · unfold run
    dsimp only [base]
    rw [evalSem]
    cases st.meter == 0 <;> rfl
  · rfl

private theorem eval_mix (φ : PhiEnv Φ) (j x : E Φ W) :
    evalExpr φ erased (mix j x) = journalMix64 (evalExpr φ erased j) (evalExpr φ erased x) := rfl

/-- Delegation precedes this layer's update. The inner handler can reject,
produce observations, or transform the journal before we mix the read. -/
theorem run_loaded_layer (h : MachineStepSemantics Code) (φ : PhiEnv Φ)
    (st : MachineState) (s : Nat) (x v j : Ref Φ W) :
    run φ st ((PersistTranscriptJournal h).loaded s x v j) =
      seq (run φ st (h.loaded s x v j)) (fun old next =>
        ok (α := W.denote) (loadEvent s (lookupPhi φ x) (lookupPhi φ v) old) next) := by
  dsimp only [PersistTranscriptJournal]
  rw [run_join]
  apply congrArg (seq _)
  funext old next
  rw [run_give]
  simp only [tagged, eval_mix]
  rfl

theorem run_loaded (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (s : Nat) (x v j : Ref Φ W) :
    run φ st ((handlers p).loaded s x v j) =
      ok (α := W.denote) (loadEvent s (lookupPhi φ x) (lookupPhi φ v) (lookupPhi φ j)) st := by
  rw [handlers, run_loaded_layer]
  dsimp only [CapSandboxMembrane, base]
  erw [run_give, seq_ok]
  rfl

theorem run_register (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (r : Nat) (v j : Ref Φ W) :
    run φ st ((handlers p).register r v j) =
      ok (α := W.denote) (regEvent r (lookupPhi φ v) (lookupPhi φ j)) st := by
  change run φ st (join (give (get j))
    (give (mix (tagged (get top) 1 r) (get (.there v))))) = _
  erw [run_join, run_give, seq_ok, run_give]
  simp only [tagged, eval_mix]
  rfl

theorem run_store (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (s : Nat) (x v j : Ref Φ W) :
    run φ st ((handlers p).store c s x v j) =
      storeRef p (lookupPhi φ c) st s (lookupPhi φ x) (lookupPhi φ v) (lookupPhi φ j) := by
  change run φ st (join (protect p c p.writeRights s x (base.store c s x v j))
    (give (mix (mix (tagged (get top) 2 s) (get (.there x))) (get (.there v))))) = _
  rw [run_join, run_protect]
  unfold storeRef
  split
  · have step : run φ st (base.store c s x v j) =
        if st.meter == 0 then trap .outOfMeter st
        else (.ok (lookupPhi φ j)
          { st with mem := writeCell st.mem s (lookupPhi φ x) (lookupPhi φ v), meter := st.meter - 1 },
          memObs s (lookupPhi φ x) true) := by
      unfold run
      dsimp only [base]
      rw [evalSem]
      cases st.meter == 0 <;> rfl
    rw [step]
    split
    · rfl
    · dsimp only [seq]
      rw [run_give]
      simp only [tagged, eval_mix]
      rfl
  · rfl

/-- MachineTable evaluates a batch against one snapshot. Like Core we reject
conflicting destinations, even when both right hand sides happen to agree. -/
@[expose] def finishRef (st : MachineState) (ps : List (Nat × Word)) (pc j : Word)
    (live updatePc : Bool) : Result Exit :=
  if !(listNodupNat (ps.map Prod.fst)) then trap .duplicateWrite st
  else
    let regs := updateRegs word64MachineSig st.regs ps
    (.ok (live, pc, j) { st with regs := regs, pc := if updatePc then pc else st.pc },
      { StepObs.empty with pcTrace := if updatePc then [pc] else [] })

@[expose] def controlRef (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) : Control → Result Exit
  | .jump t => finishRef st ps (evalTerm (snapshot st pc) env t) j true true
  | .envCall _ t => finishRef st ps (evalTerm (snapshot st pc) env t) j false true
  | .halt _ | .haltWord _ _ => finishRef st ps pc j false false
  | .fault _ => trap .capFault st

@[expose] def writeValues (v : word64MachineSig.Val) (env : List Word) (ws : Writes) :
    List (Nat × Word) := ws.map fun w => (w.1, evalTerm v env w.2)

@[expose] def logWrites (j : Word) (ps : List (Nat × Word)) : Word :=
  ps.foldl (fun a p => regEvent p.1 p.2 a) j

@[expose] def writesRef (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) (next : Control) (ws : Writes) : Result Exit :=
  let batchVals := writeValues (snapshot st pc) env ws
  controlRef st pc env (ps.reverse ++ batchVals) (logWrites j batchVals) next

@[expose] def storesRef (p : CapPolicy) (c : CapVal) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (ws : Writes) (next : Control) :
    Stores → Word → MachineState → Result Exit
  | [], j, st => writesRef st pc env ps j next ws
  | (s, a, x) :: ss, j, st =>
    let v := snapshot st pc
    seq (storeRef p c st s (evalTerm v env a) (evalTerm v env x) j)
      (storesRef p c pc env ps ws next ss)

@[expose] def regionRef (p : CapPolicy) (c : CapVal) (pc j : Word)
    (ps : List (Nat × Word)) : Region → List Word → MachineState → Result Exit
  | .letVal _ x k, env, st =>
    regionRef p c pc j ps k (evalTerm (snapshot st pc) env x :: env) st
  | .letLoad _ s x k, env, st =>
    seq (loadRef p c st s (evalTerm (snapshot st pc) env x))
      (fun w => regionRef p c pc (loadEvent s (evalTerm (snapshot st pc) env x) w j) ps k (w :: env))
  | .specCapCheck g k, env, st =>
    if evalPred (snapshot st pc) env g then regionRef p c pc j ps k env st
    else trap .capFault st
  | .gammaMux g t e, env, st =>
    if evalPred (snapshot st pc) env g then regionRef p c pc j ps t env st
    else regionRef p c pc j ps e env st
  | .commit ws ss _ next, env, st => storesRef p c pc env ps ws next ss j st

@[expose] def programRef (p : CapPolicy) (c : CapVal) :
    List Region → Word → Word → MachineState → Result Word
  | [], _, j, st => ok j st
  | r :: rs, pc, j, st =>
    seq (regionRef p c pc j [] r [] st)
      (fun e s => if e.1 then programRef p c rs e.2.1 e.2.2 s else ok e.2.2 s)

/-- Read the architectural PC anew at each boundary, independently of
the staged return tuple. A residual block must run to exhaustion. -/
@[expose] def addrProgramRef (p : CapPolicy) (c : CapVal) :
    AddrProgram → Word → MachineState → Result Word
  | [], j, st => ok j st
  | (expected, r) :: rs, j, st =>
    if st.pc == expected then
      seq (regionRef p c st.pc j [] r [] st)
        (fun e s => if e.1 then addrProgramRef p c rs e.2.2 s else trap .capFault s)
    else trap .capFault st

@[expose] def sealRef (p : CapPolicy) (lease j : Word) (st : MachineState) : Result (Word × Word) :=
  let payload := (Ty.prod W W).encodeWords (lease, j)
  let ws := st.blindCommit p.commitTagWord (0 + st.phaseOffset) .blindedTwoParty payload (st.padTape st.blindNonce)
  (.ok (lease, j) { st with transcript := st.transcript ++ ws, blindNonce := st.blindNonce + 1 },
    { StepObs.empty with transcriptCount := ws.length })

@[expose] def specMetaTurtle4 (p : CapPolicy) (prog : List Region) (c : CapVal)
    (lease j : Word) (st : MachineState) : Result (Word × Word) :=
  seq (programRef p c prog st.pc j st) (sealRef p lease)

private theorem apply_updates (rs : Nat → Word) (ps : List (Nat × Word)) :
    applyRegUpdates rs ps = updateRegs word64MachineSig rs ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨r, v⟩ := hd
    rw [applyRegUpdates, ih]
    rfl

private theorem batch_ids (xs : List (Nat × Ref Φ W)) :
    regWriteIds (batch xs) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    simp only [batch, regWriteIds, ih, List.map]

private theorem batch_vals (φ : PhiEnv Φ) (xs : List (Nat × Ref Φ W)) :
    evalRegWriteBatch φ erased (batch xs) =
      xs.map (fun p : Nat × Ref Φ W => (p.1, lookupPhi φ p.2)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    rw [batch, evalRegWriteBatch, show splitDeltaEnv zz erased = (erased, erased) from rfl]
    exact congrArg (List.cons _) ih

private theorem run_finish (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ)
    (live updatePc : Bool) :
    run φ st (finish f live updatePc) =
      finishRef st (pending φ f).reverse (lookupPhi φ f.pc) (lookupPhi φ f.journal) live updatePc := by
  unfold run finish finishRef pending
  rw [evalSem, show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  rw [show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  erw [batch_ids, batch_vals, apply_updates]
  have ids : ((pending φ f).reverse.map Prod.fst) = f.pending.reverse.map Prod.fst := by
    simp only [pending, List.map_reverse, List.map_map, Function.comp_def]
  erw [ids]
  simp only [List.map_reverse]
  cases updatePc <;> split <;> rfl

private theorem run_control (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ)
    (p : CapPolicy) (n : Control) :
    run φ st (lower (control (handlers p) f n)) =
      controlRef st (lookupPhi φ f.pc) (slots φ f) (pending φ f).reverse
        (lookupPhi φ f.journal) n := by
  cases n with
  | halt | haltWord => exact run_finish φ st f false false
  | fault => rfl
  | jump t | envCall _ t =>
    erw [MachineTableStepInterp.control, transfer, lower_bjoin, run_join, run_operand, seq_ok, lower_quoteCode, run_finish]
    unfold pending
    simp only [Frame.wk, List.map_map, Function.comp_def]
    rfl

private theorem writesRef_cons (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) (n : Control) (r : Nat) (x : Operand) (ws : Writes) :
    writesRef st pc env ps j n ((r, x) :: ws) =
      let v := evalTerm (snapshot st pc) env x
      writesRef st pc env ((r, v) :: ps) (regEvent r v j) n ws := by
  simp only [writesRef, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
    writeValues, List.map_cons, logWrites, List.foldl_cons]

private theorem run_writes (p : CapPolicy) (st : MachineState) (n : Control)
    (ws : Writes) (φ : PhiEnv Φ) (f : Frame Φ) :
    run φ st (lower (writes (handlers p) f n ws)) =
      writesRef st (lookupPhi φ f.pc) (slots φ f) (pending φ f)
        (lookupPhi φ f.journal) n ws := by
  induction ws generalizing Φ with
  | nil =>
    simp only [writes, writesRef, writeValues, List.map, List.append_nil, logWrites,
      run_control]
    rfl
  | cons hd tl ih =>
    obtain ⟨r, x⟩ := hd
    erw [writes, lower_bjoin, run_join, run_operand, seq_ok, lower_bjoin, run_join, lower_quoteCode, run_register, seq_ok, ih, writesRef_cons]
    simp only [Frame.addWrite, Frame.wk, slots, pending, List.map_map, Function.comp_def,
      List.map_cons]
    rfl

private theorem run_stores (p : CapPolicy) (ws : Writes) (n : Control)
    (ss : Stores) (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ) :
    run φ st (lower (stores (handlers p) f ws n ss)) =
      storesRef p (lookupPhi φ f.cap) (lookupPhi φ f.pc) (slots φ f) (pending φ f)
        ws n ss (lookupPhi φ f.journal) st := by
  induction ss generalizing Φ st with
  | nil => exact run_writes p st n ws φ f
  | cons hd tl ih =>
    obtain ⟨s, a, x⟩ := hd
    erw [stores, lower_bjoin, run_join, run_operand, seq_ok, lower_bjoin, run_join, run_operand, seq_ok,
      slots_wk, lower_bjoin, run_join, lower_quoteCode, run_store]
    erw [storesRef]
    apply congrArg (seq _)
    funext j st'
    erw [ih]
    simp only [Frame.afterStore, Frame.wk, slots, pending, List.map_map, Function.comp_def]
    rfl

theorem run_region (p : CapPolicy) (r : Region)
    (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ) :
    run φ st (lower (region (handlers p) f r)) =
      regionRef p (lookupPhi φ f.cap) (lookupPhi φ f.pc) (lookupPhi φ f.journal)
        (pending φ f) r (slots φ f) st := by
  induction r generalizing Φ st with
  | commit => exact run_stores p _ _ _ φ st f
  | letVal _ _ _ ih =>
    erw [region, lower_bjoin, run_join, run_operand, seq_ok, ih, regionRef]
    simp only [Frame.push, Frame.wk, slots, pending, List.map_cons, List.map_map, Function.comp_def]
    rfl
  | letLoad _ _ _ _ ih =>
    erw [region, lower_bjoin, run_join, run_operand, seq_ok, lower_bjoin, run_join, lower_quoteCode, run_load, regionRef]
    apply congrArg (seq _)
    funext v s
    erw [lower_bjoin, run_join, lower_quoteCode, run_loaded, seq_ok, ih]
    simp only [Frame.afterLoad, Frame.push, Frame.wk, slots, pending, List.map_cons, List.map_map, Function.comp_def]
    rfl
  | specCapCheck _ _ ih =>
    erw [region, lower_bjoin, run_join, run_guard, seq_ok, lower_bbranch, run_branch, read_get, read_top, ih, slots_wk,
      pending_wk, regionRef]
    rfl
  | gammaMux _ _ _ it ie =>
    erw [region, lower_bjoin, run_join, run_guard, seq_ok, lower_bbranch, run_branch, read_get, read_top, it, ie,
      slots_wk, pending_wk, regionRef]
    rfl

private theorem run_left (φ : PhiEnv Φ) (st : MachineState) (x : Ref Φ (.prod a b)) :
    run φ st (left x) = ok (α := a.denote) (lookupPhi φ x).1 st := rfl

private theorem run_right (φ : PhiEnv Φ) (st : MachineState) (x : Ref Φ (.prod a b)) :
    run φ st (right x) = ok (α := b.denote) (lookupPhi φ x).2 st := rfl


theorem seq_assoc {γ : Type} (r : Result α)
    (k : α → MachineState → Result β) (f : β → MachineState → Result γ) :
    seq (seq r k) f = seq r (fun x s => seq (k x s) f) := by
  obtain ⟨out, o⟩ := r
  cases out with
  | trapped => rfl
  | ok x s =>
    simp only [seq]
    cases k x s with
    | mk out₂ o₂ =>
      cases out₂ with
      | trapped => rfl
      | ok y t =>
        simp only [StepObs.append, Prelude.StepObs.append, List.append_assoc,
          Nat.add_assoc, Bool.or_assoc]

@[expose] def exitEnv (φ : PhiEnv Φ) (e : Exit) : PhiEnv (ExitCtx Φ) :=
  .cons e.2.2 (.cons e.2.1 (.cons e.1 (.cons e φ)))

theorem run_joinExit (φ : PhiEnv Φ) (st : MachineState) (acc : Code Φ ExitTy)
    (yes no : Code (ExitCtx Φ) a) :
    run φ st (joinExit acc yes no) =
      seq (α := Exit) (run φ st acc) (fun e s => if e.1 then run (exitEnv φ e) s yes
        else run (exitEnv φ e) s no) := by
  rw [joinExit, run_join]
  apply congrArg (seq _)
  funext e s
  simp only [run_join, run_left, run_right, seq_ok, run_branch]
  rfl

theorem run_step (p : CapPolicy) (φ : PhiEnv Φ) (c : Ref Φ .cap)
    (e : Exit) (s : MachineState) (r : Region) :
    run (exitEnv φ e) s (lower (region (handlers p) (stepFrame c) r)) =
      regionRef p (lookupPhi φ c) e.2.1 e.2.2 [] r [] s := by
  rw [run_region]
  rfl

private theorem run_fold (p : CapPolicy) (φ : PhiEnv Φ) (c : Ref Φ .cap)
    (prog : List Region) (st : MachineState) (acc : Code Φ ExitTy) :
    run φ st (joinExit (prog.foldl (advance (handlers p) c) acc)
      (give (get top)) (give (get top))) =
    seq (α := Exit) (run φ st acc) (fun e s =>
      if e.1 then programRef p (lookupPhi φ c) prog e.2.1 e.2.2 s else ok e.2.2 s) := by
  induction prog generalizing acc with
  | nil =>
    erw [List.foldl_nil, run_joinExit]
    apply congrArg (seq _)
    funext e s
    split <;> rfl
  | cons r rs ih =>
    erw [List.foldl_cons, ih, advance, run_joinExit, seq_assoc]
    apply congrArg (seq _)
    funext e s
    split
    · erw [run_step, programRef]
    · erw [run_give, seq_ok]
      rename_i h
      change (if e.1 then _ else _) = _
      rw [ite_eq_right h]
      rfl

private theorem run_program (p : CapPolicy) (prog : List Region) (φ : PhiEnv Φ)
    (c : Ref Φ .cap) (pc j : Ref Φ W) (st : MachineState) :
    run φ st (program (handlers p) c pc j prog) =
      programRef p (lookupPhi φ c) prog (lookupPhi φ pc) (lookupPhi φ j) st := by
  erw [program, run_fold, initialExit, run_give, seq_ok]
  rfl

theorem run_stop (φ : PhiEnv Φ) (st : MachineState) :
    run φ st stop = trap .capFault st := rfl

theorem run_checkPc (φ : PhiEnv Φ) (pc : Ref Φ W) (st : MachineState)
    (expected : Word) (k : Code Φ ExitTy) :
    run φ st (checkPc pc expected k) =
      if (show Word from lookupPhi φ pc) == expected then run φ st k else trap .capFault st := by
  simp only [checkPc, run_branch, run_stop, read_ult, read_lit, read_get]
  let v : Word := lookupPhi φ pc
  change (if BitVec.ult v expected then trap .capFault st
    else if BitVec.ult expected v then trap .capFault st else run φ st k) =
      if v == expected then run φ st k else trap .capFault st
  simp only [BitVec.ult_eq_decide, decide_eq_true_eq, beq_iff_eq]
  split
  · rename_i h
    rw [ite_eq_right (show v ≠ expected from fun e => Nat.lt_irrefl _ (e ▸ h))]
  · rename_i h
    split
    · rename_i h'
      rw [ite_eq_right (show v ≠ expected from fun e => Nat.lt_irrefl _ (e ▸ h'))]
    · rename_i h'
      rw [ite_eq_left (BitVec.eq_of_toNat_eq
        (Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)))]


/-- A specification for arbitrary prefixes, even those whose returned PC
differs from the machine PC. Refinement later eliminates the redundant PC. -/
@[expose] def scheduled (p : CapPolicy) (c : CapVal) :
    AddrProgram → Exit → MachineState → Result Word
  | [], e, s => if e.1 then ok e.2.2 s else trap .capFault s
  | (expected, r) :: rs, e, s =>
    if e.1 then
      if e.2.1 == expected then
        seq (regionRef p c e.2.1 e.2.2 [] r [] s) (scheduled p c rs)
      else trap .capFault s
    else trap .capFault s

theorem run_addrFold (p : CapPolicy) (φ : PhiEnv Φ) (c : Ref Φ .cap)
    (prog : AddrProgram) (st : MachineState) (acc : Code Φ ExitTy) :
    run φ st (joinExit (prog.foldl (advanceAddr (handlers p) c) acc)
      (give (get top)) deny) =
    seq (α := Exit) (run φ st acc) (scheduled p (lookupPhi φ c) prog) := by
  induction prog generalizing acc with
  | nil =>
    erw [List.foldl_nil, run_joinExit]
    apply congrArg (seq _)
    funext e s
    erw [scheduled]
    split <;> rfl
  | cons x rs ih =>
    obtain ⟨expected, r⟩ := x
    erw [List.foldl_cons, ih, advanceAddr, run_joinExit, seq_assoc]
    apply congrArg (seq _)
    funext e s
    erw [scheduled]
    split
    · erw [run_checkPc, run_step]
      change seq (if e.2.1 == expected then _ else _) _ = _
      cases (e.2.1 == expected) <;> rfl
    · rfl

theorem run_addrProgram (p : CapPolicy) (prog : AddrProgram) (φ : PhiEnv Φ)
    (c : Ref Φ .cap) (pc j : Ref Φ W) (st : MachineState) :
    run φ st (addrProgram (handlers p) c pc j prog) =
      scheduled p (lookupPhi φ c) prog (true, lookupPhi φ pc, lookupPhi φ j) st := by
  erw [addrProgram, run_addrFold, initialExit, run_give, seq_ok]
  rfl

private theorem run_seal (p : CapPolicy) (φ : PhiEnv Φ) (j : Ref Φ W) (lease : Word)
    (st : MachineState) :
    evalSem φ (mkLinTokenDeltaEnv stdAlgSig 0 lease) st (HidingCommitCut p j) =
      sealRef p lease (lookupPhi φ j) st := by
  unfold HidingCommitCut sealRef
  rw [evalSem]
  rfl

theorem run_sealProgram (p : CapPolicy) (φ : PhiEnv turtlePhiCtx)
    (lease : Word) (st : MachineState) (body : Code turtlePhiCtx W) :
    evalSem φ (mkLinTokenDeltaEnv stdAlgSig 0 lease) st (sealProgram p body) =
      seq (run φ st body) (sealRef p lease) := by
  unfold sealProgram run
  rw [evalSem, show splitDeltaEnv (splitZeroLinToken stdAlgSig 0)
    (mkLinTokenDeltaEnv stdAlgSig 0 lease) = (erased, mkLinTokenDeltaEnv stdAlgSig 0 lease) from rfl]
  dsimp only
  cases evalSem φ erased st body with
  | mk out obs =>
    cases out with
    | trapped => rfl
    | ok v s =>
      dsimp only [seq]
      rw [run_seal]
      rfl

/-- Exact equality includes the complete machine state on success *and* failure,
ordered access and PC observations, the pad index, and the blinded transcript. -/
theorem towerCollapse_sound (p : CapPolicy) (prog : List Region) (c : CapVal)
    (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p prog) = specMetaTurtle4 p prog c lease j st := by
  rw [collapseMetaTurtle4, run_sealProgram, run_program]
  rfl

/-- A discarded load still reaches the sealed journal. In particular the
event observed here depends injectively on the word by `loadEvent_word_injective`. -/
theorem towerCollapse_discarded_load (p : CapPolicy) (c : CapVal) (lease j : Word)
    (st : MachineState) (space : Nat) (x : Word)
    (granted : permitted p c p.readRights space x = true) (fuel : st.meter ≠ 0) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p [.letLoad .need space (.const x) (.commit [] [] 0 (.halt 0))]) =
      seq (.ok (loadEvent space x (st.mem space x) j) { st with meter := st.meter - 1 },
        memObs space x false) (sealRef p lease) := by
  rw [towerCollapse_sound]
  dsimp only [specMetaTurtle4, programRef, regionRef, loadRef, evalTerm]
  erw [granted, beq_eq_false_iff_ne.mpr fuel]
  rfl

end Aurora.Meta.TowerCollapse
end
