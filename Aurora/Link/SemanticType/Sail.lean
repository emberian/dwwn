module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core
public import Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload
public import Aurora.Mounts.Rv64SailMount.CoreLower

/-!
## Translation validation for straight-line Sail RV64 binaries

The code image is absent from the architectural valuation. Pin it at the machine
boundary so that a membership proof cannot silently quantify over a different ROM.
The decoder, reference transition, step regions and soundness proof all come from
the mount. A block is checked against the instruction words, and its Core term is
the one `lowerStep` emits for the checked rows, so no equation between the two
is left for the caller to supply.
-/

public section
namespace Aurora.Link

open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Lift
open Aurora.Mounts.Rv64SailMount

abbrev SailImage := Rv64Word → Option UInt32

abbrev rv64SailCodeMachine (img : SailImage) : Machine where
  State := Rv64SailState
  Op := Rv64SailInstr
  EnvReq := Unit
  fetch := fun s => rv64SailMachine.fetch { s with code := img }
  step := fun s => rv64SailMachine.step { s with code := img }

@[expose] def rv64SailCodeTable (img : SailImage) :
    Table (rv64SailCodeMachine img) rv64SailSig where
  enc := rv64SailTable.enc
  sem := rv64SailTable.sem
  sound := fun s op hf => rv64SailTable.sound { s with code := img } op hf

abbrev SailWrites := List (Rv64SailReg × StepTerm rv64SailSig)

/-- Each row is the actual register batch of a decoded instruction, with no
data probes, one cycle, a DOIT-safe expression and sequential fallthrough. -/
@[expose] def SailAluImage (img : SailImage) : Rv64Word → List SailWrites → Prop
  | _, [] => True
  | pc, ws :: rest =>
    (∃ w op, aligned4 pc = true ∧ img pc = some w ∧ decodeRv64Word w = some op ∧
      rv64SailTable.sem op = .commit ws [] 1 (.jump (.un .add4 .pc))) ∧
    (ws.all fun p => termDoitSafe p.2) = true ∧ SailAluImage img (pc + 4) rest

@[expose] def sailAssign (v : rv64SailSig.Val) (ws : SailWrites) : rv64SailSig.Val :=
  { v with
    pc := v.pc + 4, meter := v.meter - 1
    regs := updateRegs rv64SailSig v.regs (ws.map fun p => (p.1, evalTerm v [] p.2)) }

@[expose] def sailTrace (pc : Rv64Word) : Nat → List (IsaStepObs Rv64Word)
  | 0 => []
  | n+1 => .silent pc :: sailTrace (pc + 4) n

private theorem sailTrace_clean (pc : Rv64Word) (n : Nat) :
    totalObsAccesses (sailTrace pc n) = 0 ∧ totalObsCommits (sailTrace pc n) = 0 ∧
    AllObsClean (sailTrace pc n) = true := by
  induction n generalizing pc with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ha, hc, hd⟩ := ih (pc + 4)
    exact ⟨(Nat.zero_add _).trans ha, (Nat.zero_add _).trans hc, hd⟩

private theorem sail_step (img : SailImage) (s : Rv64SailState) (ws : SailWrites)
    (rest : List SailWrites) (h : SailAluImage img s.pc (ws :: rest))
    (hm : 1 ≤ s.meter) :
    ∃ u : Rv64SailState,
      runTracedSteps (rv64SailCodeTable img) 1 s = some (u, [.silent s.pc]) ∧
      rv64SailEnc u = sailAssign (rv64SailEnc s) ws := by
  obtain ⟨⟨w, op, halign, hword, hdecode, hsem⟩, hsafe, _⟩ := h
  have hf : (rv64SailCodeMachine img).fetch s = some op := by
    change rv64SailFetch { s with code := img } = _
    simp only [rv64SailFetch, halign, ↓reduceIte, hword, hdecode]
  have he : evalStepRegion (rv64SailTable.sem op) (rv64SailEnc s) =
      (.next (sailAssign (rv64SailEnc s) ws), .silent s.pc) := by
    rw [hsem]
    have hm' : decide (1 ≤ (rv64SailEnc s).meter) = true := decide_eq_true hm
    dsimp only [evalStepRegion, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero]
    rw [hsafe, hm']
    rfl
  have hs := (rv64SailCodeTable img).sound s op hf
  change ((rv64SailCodeMachine img).step s).mapState rv64SailEnc =
    (evalStepRegion (rv64SailTable.sem op) (rv64SailEnc s)).1 at hs
  rw [he] at hs
  cases hnext : (rv64SailCodeMachine img).step s <;> rw [hnext] at hs
  case next u =>
    refine ⟨u, ?_, IsaStepOutcome.next.inj hs⟩
    rw [runTracedSteps, hf, hnext]
    change some (u, [(evalStepRegion (rv64SailTable.sem op) (rv64SailEnc s)).2]) = _
    rw [he]
  all_goals cases hs

/-- Transfer a checked sequence of register equations to the binary machine,
including its complete leakage trace. No hypothesis about a target run is used. -/
theorem sailAluImage_run (img : SailImage) (s : Rv64SailState)
    (rows : List SailWrites) (h : SailAluImage img s.pc rows)
    (hm : rows.length ≤ s.meter) :
    ∃ u : Rv64SailState,
      runTracedSteps (rv64SailCodeTable img) rows.length s =
        some (u, sailTrace s.pc rows.length) ∧
      rv64SailEnc u = rows.foldl sailAssign (rv64SailEnc s) := by
  induction rows generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons ws rest ih =>
    rw [List.length_cons] at hm
    obtain ⟨mid, hr, he⟩ := sail_step img s ws rest h (by omega)
    have hp : mid.pc = s.pc + 4 := congrArg MachineSig.Val.pc he
    have ht : mid.meter = s.meter - 1 := congrArg MachineSig.Val.meter he
    have htail : SailAluImage img mid.pc rest := by rw [hp]; exact h.2.2
    obtain ⟨t, hr', he'⟩ := ih mid htail (by omega)
    rw [hp] at hr'
    rw [he] at he'
    refine ⟨t, ?_, he'⟩
    have hrun := runTracedSteps_append (rv64SailCodeTable img) 1 rest.length s mid t _ _ hr hr'
    rw [Nat.add_comm] at hrun
    exact hrun

/-! ### The Core term of a block -/

@[expose] def aluRow (ws : SailWrites) : StepRegion rv64SailSig Unit :=
  .commit ws [] 1 (.jump (.un .add4 .pc))

/-- The lowered instructions in sequence. Fails on a row `lowerStep` refuses. -/
@[expose] def lowerAluBlock : Rv64Word → List SailWrites → {Φ : Core.Ports} →
    Option (Term stdAlgSig Φ [] 0 0 .unit .pub)
  | _, [], _ => some (.ret (Nat.le_refl 0) (.litUnit .nil))
  | pc, ws :: rest, Φ => do
    let first ← lowerStep (Φ := Φ) pc (aluRow ws)
    let tail ← lowerAluBlock (pc + 4) rest (Φ := (.unit, .pub) :: Φ)
    return .letPhi .nil first tail

/-- Architectural input of the Core term: every register, the memory bytes and
the MMU view. -/
@[expose] def sailCoreInput (v : rv64SailSig.Val) : MachineState := coreInput v v.meter

/-- Straight-line Core programs export the registers and the PC and leave memory
intact. Meter accounting uses the number of target instructions. -/
@[expose] def sailCoreResult (v : rv64SailSig.Val) (n : Nat) (t : MachineState) :
    rv64SailSig.Val :=
  { v with pc := t.pc, meter := v.meter - n, regs := fun r => t.regs (sailRegIdx r) }

private theorem sailVal_eq (v w : rv64SailSig.Val) (hp : v.pc = w.pc)
    (hr : ∀ r, v.regs r = w.regs r) (hm : v.mem = w.mem) (ht : v.meter = w.meter) :
    v = w := by
  cases v
  cases w
  rw [MachineSig.Val.mk.injEq]
  exact ⟨hp, funext hr, hm, ht⟩

private theorem aluRow_step (v : rv64SailSig.Val) (ws : SailWrites) (hm : 1 ≤ v.meter) :
    (evalStepRegion (aluRow ws) v).1 = .next (sailAssign v ws) := by
  have hm' : decide (1 ≤ v.meter) = true := decide_eq_true hm
  dsimp only [aluRow, evalStepRegion, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero]
  rw [hm']
  rfl

private theorem assign_frame (rows : List SailWrites) (v : rv64SailSig.Val) :
    (rows.foldl sailAssign v).mem = v.mem ∧
      (rows.foldl sailAssign v).meter = v.meter - rows.length := by
  induction rows generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons ws rest ih =>
    obtain ⟨hm, ht⟩ := ih (sailAssign v ws)
    refine ⟨hm, ht.trans ?_⟩
    change v.meter - 1 - rest.length = v.meter - (rest.length + 1)
    omega

/-- The lowered block runs to the state the register equations describe, from
every Core state that shows the machine. -/
theorem lowerAluBlock_run (rows : List SailWrites) {Φ : Core.Ports} (φ : PhiEnv Φ)
    (v : rv64SailSig.Val) (st : MachineState) (src : Term stdAlgSig Φ [] 0 0 .unit .pub)
    (compiled : lowerAluBlock v.pc rows = some src) (meter : rows.length ≤ v.meter)
    (pc : st.pc = v.pc) (rel : CoreRel v st) :
    ∃ t, (evalSem φ .nil st src).1 = .ok () t ∧ t.pc = (rows.foldl sailAssign v).pc ∧
      CoreRel (rows.foldl sailAssign v) t := by
  induction rows generalizing Φ v st with
  | nil =>
    cases compiled
    exact ⟨st, rfl, pc, rel⟩
  | cons ws rest ih =>
    rw [List.length_cons] at meter
    rw [lowerAluBlock] at compiled
    obtain ⟨first, hf, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp compiled
    cases same
    have step := lowerStep_sound φ (aluRow ws) first v st hf rel
      (fun _ h => (List.not_mem_nil h).elim) (Nat.zero_le _)
    rw [aluRow_step v ws (by omega)] at step
    obtain ⟨mid, run, _, midPc, midRegs, _, midBytes, _⟩ := step
    obtain ⟨t, runTail, tPc, tRel⟩ := ih (PhiEnv.cons (ty := .unit) (sec := .pub) () φ)
      (sailAssign v ws) mid tail ht (by change rest.length ≤ v.meter - 1; omega) midPc
      ⟨midRegs, midBytes⟩
    refine ⟨t, ?_, tPc, tRel⟩
    exact (Core.bind_ok .nil φ .nil st first tail () mid run).trans runTail

/-- What a client may use about the source run: it ends, and its result is the
machine state after the rows. -/
theorem lowerAluBlock_result (rows : List SailWrites) (v : rv64SailSig.Val)
    (src : Term stdAlgSig [] [] 0 0 .unit .pub) (compiled : lowerAluBlock v.pc rows = some src)
    (meter : rows.length ≤ v.meter) :
    ∃ t, (evalSem .nil .nil (sailCoreInput v) src).1 = .ok () t ∧
      sailCoreResult v rows.length t = rows.foldl sailAssign v := by
  obtain ⟨t, run, pc, rel⟩ :=
    lowerAluBlock_run rows .nil v (sailCoreInput v) src compiled meter rfl (coreInput_rel v _)
  obtain ⟨mem, left⟩ := assign_frame rows v
  exact ⟨t, run, sailVal_eq _ _ pc rel.regs mem.symm left.symm⟩

@[expose] def sailExit (entry : Rv64Word) (n : Nat) : Rv64Word := entry + BitVec.ofNat 64 (4 * n)

private theorem assign_pc (rows : List SailWrites) (v : rv64SailSig.Val) :
    (rows.foldl sailAssign v).pc = sailExit v.pc rows.length := by
  induction rows generalizing v with
  | nil => exact (BitVec.add_zero v.pc).symm
  | cons ws rest ih =>
    refine (ih (sailAssign v ws)).trans ?_
    change v.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length) = v.pc + BitVec.ofNat 64 (4 * (rest.length + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 4]

/-- A checked binary image yields the two-run contract on the decoded ROM, with
the emitted Core term as its source. The client supplies only source-level
postconditions. -/
theorem sailAluBlock_inhabits_semFn (img : SailImage) (entry : Rv64Word)
    (rows : List SailWrites) (cc : CallingConv rv64SailSig)
    (hFrame : ∀ Δ v, cc.frameRel Δ v (rows.foldl sailAssign v))
    (Φ : Prop) (τ σ : SemTypeSpec rv64SailSig.Val) (B : WcetBudget)
    (src : Term stdAlgSig [] [] 0 0 .unit .pub) (compiled : lowerAluBlock entry rows = some src)
    (flow : τ.secrecy.le σ.secrecy = true) (budget : rows.length ≤ B.maxSteps)
    (image : SailAluImage img entry rows)
    (post : ∀ v w Δ, Φ → v.pc = entry → w.pc = entry → τ.ViewRel Δ v w →
      rows.length ≤ v.meter ∧ rows.length ≤ w.meter ∧
      ∀ t u, (evalSem .nil .nil (sailCoreInput v) src).1 = .ok () t →
        (evalSem .nil .nil (sailCoreInput w) src).1 = .ok () u →
        let a := sailCoreResult v rows.length t
        let b := sailCoreResult w rows.length u
        σ.ViewRel Δ a b ∧
        (∀ r, r ∈ cc.calleeSaved → a.regs r = v.regs r ∧ b.regs r = w.regs r) ∧
        (∀ r, r ∈ cc.scratchZero → a.regs r = 0 ∧ b.regs r = 0)) :
    InhabitsSemFn (rv64SailCodeTable img) cc entry (sailExit entry rows.length) Φ τ σ B := by
    refine ⟨flow, ?_⟩
    intro s t Δ fr tot hΦ split hs ht hin _
    change s.pc = entry at hs
    change t.pc = entry at ht
    obtain ⟨ms, mt, rel⟩ := post (rv64SailEnc s) (rv64SailEnc t) Δ hΦ hs ht hin
    obtain ⟨a, ha, hsa⟩ := lowerAluBlock_result rows (rv64SailEnc s) src
      (by change lowerAluBlock s.pc rows = _; rw [hs]; exact compiled) ms
    obtain ⟨b, hb, htb⟩ := lowerAluBlock_result rows (rv64SailEnc t) src
      (by change lowerAluBlock t.pc rows = _; rw [ht]; exact compiled) mt
    obtain ⟨s', rs, es⟩ := sailAluImage_run img s rows (by rw [hs]; exact image) ms
    obtain ⟨t', rt, et⟩ := sailAluImage_run img t rows (by rw [ht]; exact image) mt
    obtain ⟨ha', hc, hd⟩ := sailTrace_clean entry rows.length
    have ps := assign_pc rows (rv64SailEnc s)
    have pt := assign_pc rows (rv64SailEnc t)
    rw [hs] at rs
    rw [ht] at rt
    refine ⟨rows.length, s', t', sailTrace entry rows.length, Δ, tot, rs, rt, budget,
      by rw [ha']; exact Nat.zero_le _, by rw [hc]; exact Nat.zero_le _, hd,
      ?_, ?_, split, ?_, ?_, ?_⟩
    · exact (congrArg MachineSig.Val.pc es).trans (ps.trans (congrArg (sailExit · rows.length) hs))
    · exact (congrArg MachineSig.Val.pc et).trans (pt.trans (congrArg (sailExit · rows.length) ht))
    · change cc.frameRel fr (rv64SailEnc s) (rv64SailEnc s')
      rw [es]
      exact hFrame fr _
    · change cc.frameRel fr (rv64SailEnc t) (rv64SailEnc t')
      rw [et]
      exact hFrame fr _
    · dsimp only [rv64SailCodeTable, rv64SailTable]
      rw [es, et, ← hsa, ← htb]
      exact rel _ _ ha hb

/-! ### A closed binary certificate for the four-instruction W1 workload -/

/-- Register batches read from the mounted ADD, XOR, ADDI and XOR rows. -/
@[expose] def sailW1Rows : List SailWrites :=
  [ [(.gpr 10, .bin (.rop .add) (.reg (.gpr 10)) (.reg (.gpr 11)))],
    [(.gpr 10, .bin (.rop .xor) (.reg (.gpr 10)) (.reg (.gpr 12)))],
    [(.gpr 11, .un (.iop .addi 8) (.reg (.gpr 11)))],
    [(.gpr 10, .bin (.rop .xor) (.reg (.gpr 10)) (.reg (.gpr 11)))] ]

theorem sailW1_image : SailAluImage rv64W1Code 0 sailW1Rows :=
  ⟨⟨_, .rtype .add 10 10 11, rfl, rfl, rfl, rfl⟩, rfl,
   ⟨_, .rtype .xor 10 10 12, rfl, rfl, rfl, rfl⟩, rfl,
   ⟨_, .itype .addi 11 11 8, rfl, rfl, rfl, rfl⟩, rfl,
   ⟨_, .rtype .xor 10 10 11, rfl, rfl, rfl, rfl⟩, rfl, trivial⟩

/-- The Core term the lowering emits for the block. -/
@[expose] def sailW1Source : Term stdAlgSig [] [] 0 0 .unit .pub :=
  (lowerAluBlock 0 sailW1Rows).get (by rfl)

theorem sailW1_compiled : lowerAluBlock 0 sailW1Rows = some sailW1Source := (Option.some_get _).symm

@[expose] def sailW1Cc : CallingConv rv64SailSig where
  calleeSaved := [.gpr 8, .gpr 9]
  scratchZero := [.gpr 5]
  frameRel := fun _ v w => v.mem = w.mem
  frameRel_refl := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h g => h.trans g

/-- Register rows keep the memory frame of the convention. -/
theorem sailW1_frameRel (rows : List SailWrites) (Δ : UmemView) (v : rv64SailSig.Val) :
    sailW1Cc.frameRel Δ v (rows.foldl sailAssign v) := (assign_frame rows v).1.symm

/-- Architectural a0, a1 and a2, possibly different on each run. -/
abbrev SailW1Args := Rv64Word × Rv64Word × Rv64Word

@[expose] def sailW1Args (v : rv64SailSig.Val) : SailW1Args :=
  (v.regs (.gpr 10), v.regs (.gpr 11), v.regs (.gpr 12))

@[expose] def sailW1Result (x : SailW1Args) : SailW1Args :=
  let b := x.2.1 + 8
  ((((x.1 + x.2.1) ^^^ x.2.2) ^^^ b), b, x.2.2)

/-- Hidden input pairs can carry different arguments and different memories.
The scratch register must be clear and the meter adequate. -/
@[expose] def sailW1In (left right : SailW1Args) : SemTypeSpec rv64SailSig.Val where
  fipGrade := .omega
  secrecy := .hid
  ViewRel := fun Δ v w => Δ = .hole ∧ 4 ≤ v.meter ∧ 4 ≤ w.meter ∧
    v.regs (.gpr 5) = 0 ∧ w.regs (.gpr 5) = 0 ∧
    sailW1Args v = left ∧ sailW1Args w = right
  pub_agrees := by intro h; cases h
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

@[expose] def sailW1Out (left right : SailW1Args) : SemTypeSpec rv64SailSig.Val where
  fipGrade := .omega
  secrecy := .hid
  ViewRel := fun Δ v w => Δ = .hole ∧ v.pc = 16 ∧ w.pc = 16 ∧
    sailW1Args v = sailW1Result left ∧ sailW1Args w = sailW1Result right
  pub_agrees := by intro h; cases h
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

theorem sailW1_inputs_inhabited (left right : SailW1Args) :
    ∃ s t : Rv64SailState, SplitView .hole .hole .hole ∧ s.pc = 0 ∧ t.pc = 0 ∧
      (sailW1In left right).ViewRel .hole (rv64SailEnc s) (rv64SailEnc t) ∧
      ∀ r, r ∈ sailW1Cc.calleeSaved → (rv64SailEnc s).regs r = (rv64SailEnc t).regs r := by
  let init (x : SailW1Args) : Rv64SailState :=
    { pc := 0, meter := 4, mem := { phys := fun _ => 0 }, code := rv64W1Code
      regs := fun
        | .gpr i => if i = 10 then x.1 else if i = 11 then x.2.1 else if i = 12 then x.2.2 else 0
        | _ => 0 }
  have read (x : SailW1Args) (r : Rv64Gpr) (hn : r ≠ ⟨0, by decide⟩) :
      (rv64SailEnc (init x)).regs (.gpr r) = (init x).regs (.gpr r) := by
    simp only [rv64SailEnc, normRegs, beq_iff_eq, Rv64SailReg.gpr.injEq, hn, ↓reduceIte]
  have args (x : SailW1Args) : sailW1Args (rv64SailEnc (init x)) = x := by
    unfold sailW1Args
    rw [read x 10 (by decide), read x 11 (by decide), read x 12 (by decide)]
    rfl
  refine ⟨init left, init right, rfl, rfl, rfl,
    ⟨rfl, Nat.le_refl 4, Nat.le_refl 4, read left 5 (by decide), read right 5 (by decide),
      args left, args right⟩, ?_⟩
  intro r hr
  simp only [sailW1Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [read left 8 (by decide), read right 8 (by decide)]; rfl
  · rw [read left 9 (by decide), read right 9 (by decide)]; rfl

/-- A block with a division has no Core term, whatever the image says. -/
theorem lowerAluBlock_rejects_division (entry : Rv64Word) :
    (lowerAluBlock entry [[(.gpr 10, .bin (.mop .divu) (.reg (.gpr 10)) (.reg (.gpr 11)))]] :
      Option (Term stdAlgSig [] [] 0 0 .unit .pub)) = none := rfl

private theorem sailW1_result (v : rv64SailSig.Val) (hp : v.pc = 0) (hm : 4 ≤ v.meter)
    (t : MachineState) (run : (evalSem .nil .nil (sailCoreInput v) sailW1Source).1 = .ok () t) :
    sailCoreResult v 4 t = sailW1Rows.foldl sailAssign v := by
  obtain ⟨u, hu, res⟩ := lowerAluBlock_result sailW1Rows v sailW1Source (by rw [hp]; exact sailW1_compiled) hm
  rw [run] at hu
  cases hu
  exact res

/-- Semantic membership on the decoded ROM. Each run has four clean
observations and no memory or coin cost. -/
theorem rv64Sail_w1_inhabits_semFn (left right : SailW1Args) :
    InhabitsSemFn (rv64SailCodeTable rv64W1Code) sailW1Cc 0 16
      True (sailW1In left right) (sailW1Out left right) ⟨4, 0, 0⟩ := by
  refine sailAluBlock_inhabits_semFn rv64W1Code 0 sailW1Rows sailW1Cc (sailW1_frameRel sailW1Rows)
    True (sailW1In left right) (sailW1Out left right) ⟨4, 0, 0⟩ sailW1Source sailW1_compiled
    rfl (Nat.le_refl 4) sailW1_image ?_
  rintro v w Δ _ pv pw ⟨hΔ, hv, hw, hz, hz', rfl, rfl⟩
  refine ⟨hv, hw, ?_⟩
  intro t u ht hu
  have ea := sailW1_result v pv hv t ht
  have eb := sailW1_result w pw hw u hu
  have final (x : rv64SailSig.Val) (px : x.pc = 0) : (sailW1Rows.foldl sailAssign x).pc = 16 := by
    rw [assign_pc, px]
    rfl
  dsimp only
  change (sailW1Out _ _).ViewRel Δ (sailCoreResult v 4 t) (sailCoreResult w 4 u) ∧
    (∀ r, r ∈ sailW1Cc.calleeSaved → (sailCoreResult v 4 t).regs r = v.regs r ∧
      (sailCoreResult w 4 u).regs r = w.regs r) ∧
    (∀ r, r ∈ sailW1Cc.scratchZero → (sailCoreResult v 4 t).regs r = 0 ∧
      (sailCoreResult w 4 u).regs r = 0)
  rw [ea, eb]
  refine ⟨⟨hΔ, final v pv, final w pw, rfl, rfl⟩, ?_, ?_⟩
  · intro r hr
    simp only [sailW1Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hz, hz'⟩

end Aurora.Link
end
