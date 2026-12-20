module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core
public import Aurora.Lift.MountTableWeld
public import Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload

/-!
## Translation validation for straight-line Sail RV64 binaries

The code image is absent from the architectural valuation. Pin it at the machine
boundary so that a membership proof cannot silently quantify over a different ROM.
The decoder, reference transition, step regions and soundness proof all come from
the mount. A block is checked against the instruction words before its register
equations can be used as a certificate for a Core term.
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

/-- Architectural input of the Core term, including the full GPR bank. -/
@[expose] def sailCoreInput (v : rv64SailSig.Val) : MachineState :=
  { pc := v.pc
    regs := fun i => if h : i < 32 then v.regs (.gpr ⟨i, h⟩) else 0
    mem := fun _ a => (v.mem.phys a.toNat).toBitVec
    meter := v.meter, transcript := [], squeezeCursor := 0 }

/-- Straight-line Core programs export all GPRs and the PC and leave CSRs and
memory intact. Meter accounting uses the number of target instructions. -/
@[expose] def sailCoreResult (v : rv64SailSig.Val) (n : Nat) (t : MachineState) :
    rv64SailSig.Val :=
  { v with pc := t.pc, meter := v.meter - n, regs := fun
      | .gpr r => t.regs r.val
      | r => v.regs r }

/-- Translation validation by register equations. The entire source outcome
must agree with a single register/PC update of the input state. This preserves
memory, meter, transcript, cursor and blinding state. One public PC schedule
covers every input and all other source observations must be silent. -/
@[expose] def SailAluLowering (entry exit : Rv64Word) (rows : List SailWrites)
    (src : Term stdAlgSig [] [] 0 0 .unit .pub) : Prop :=
  ∃ pcs, ∀ v : rv64SailSig.Val, v.pc = entry → rows.length ≤ v.meter →
    ∃ regs,
      let t := { sailCoreInput v with pc := exit, regs }
      evalSem .nil .nil (sailCoreInput v) src =
        (.ok () t, { StepObs.empty with pcTrace := pcs }) ∧
      (∀ i, 32 ≤ i → regs i = (sailCoreInput v).regs i) ∧
      rows.foldl sailAssign v = sailCoreResult v rows.length t

/-- A checked binary image plus a Core register-equation proof yields the
two-run compiler contract. The client supplies only source-level postconditions. -/
@[expose] def sailAluBackendCert (img : SailImage) (entry exit : Rv64Word)
    (rows : List SailWrites) (cc : CallingConv rv64SailSig)
    (hFrame : ∀ Δ v w, v.mem = w.mem → cc.frameRel Δ v w) :
    BackendCompilerCert (SrcTerm := Term stdAlgSig [] [] 0 0 .unit .pub)
      (rv64SailCodeTable img) cc (fun _ => (entry, exit)) where
  trust := .leanKernel
  SourceTyped := fun Φ τ σ B src =>
    τ.secrecy.le σ.secrecy = true ∧ rows.length ≤ B.maxSteps ∧
    SailAluImage img entry rows ∧ SailAluLowering entry exit rows src ∧
    ∀ v w Δ, Φ → v.pc = entry → w.pc = entry → τ.ViewRel Δ v w →
      rows.length ≤ v.meter ∧ rows.length ≤ w.meter ∧
      ∀ t u, (evalSem .nil .nil (sailCoreInput v) src).1 = .ok () t →
        (evalSem .nil .nil (sailCoreInput w) src).1 = .ok () u →
        let a := sailCoreResult v rows.length t
        let b := sailCoreResult w rows.length u
        σ.ViewRel Δ a b ∧
        (∀ r, r ∈ cc.calleeSaved → a.regs r = v.regs r ∧ b.regs r = w.regs r) ∧
        (∀ r, r ∈ cc.scratchZero → a.regs r = 0 ∧ b.regs r = 0)
  simulates := by
    rintro Φ τ σ B src ⟨flow, budget, image, ⟨_, lowering⟩, post⟩
    refine ⟨flow, ?_⟩
    intro s t Δ fr tot hΦ split hs ht hin _
    change s.pc = entry at hs
    change t.pc = entry at ht
    obtain ⟨ms, mt, rel⟩ := post (rv64SailEnc s) (rv64SailEnc t) Δ hΦ hs ht hin
    obtain ⟨a, ha, _, hsa⟩ := lowering (rv64SailEnc s) hs ms
    obtain ⟨b, hb, _, htb⟩ := lowering (rv64SailEnc t) ht mt
    obtain ⟨s', rs, es⟩ := sailAluImage_run img s rows (by rw [hs]; exact image) ms
    obtain ⟨t', rt, et⟩ := sailAluImage_run img t rows (by rw [ht]; exact image) mt
    obtain ⟨ha', hc, hd⟩ := sailTrace_clean entry rows.length
    rw [hs] at rs
    rw [ht] at rt
    rw [hsa] at es
    rw [htb] at et
    refine ⟨rows.length, s', t', sailTrace entry rows.length, Δ, tot, rs, rt, budget,
      by rw [ha']; exact Nat.zero_le _, by rw [hc]; exact Nat.zero_le _, hd,
      ?_, ?_, split, ?_, ?_, ?_⟩
    · exact congrArg MachineSig.Val.pc es
    · exact congrArg MachineSig.Val.pc et
    · exact hFrame fr _ _ (congrArg MachineSig.Val.mem es).symm
    · exact hFrame fr _ _ (congrArg MachineSig.Val.mem et).symm
    · dsimp only [rv64SailCodeTable, rv64SailTable]
      rw [es, et]
      exact rel _ _ (congrArg Prod.fst ha) (congrArg Prod.fst hb)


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

private theorem sailVal_eq (v w : rv64SailSig.Val) (hp : v.pc = w.pc)
    (hr : ∀ r, v.regs r = w.regs r) (hm : v.mem = w.mem) (ht : v.meter = w.meter) :
    v = w := by
  cases v
  cases w
  rw [MachineSig.Val.mk.injEq]
  exact ⟨hp, funext hr, hm, ht⟩

/-- The Core parallel commit agrees on all 32 GPRs, CSRs, memory, PC and
target fuel, including when the input data in the two runs differs. -/
theorem sailW1_lowering : SailAluLowering 0 16 sailW1Rows (rv64W1CoreTerm 0) := by
  refine ⟨[16], ?_⟩
  intro v hp _
  let a := v.regs (.gpr 10)
  let b := v.regs (.gpr 11)
  let c := v.regs (.gpr 12)
  let x := ((a + b) ^^^ c) ^^^ (b + 8)
  let y := b + 8
  let wr := applyRegUpdates (sailCoreInput v).regs [(10, x), (11, y)]
  refine ⟨wr, rv64W1CoreTerm_eval (sailCoreInput v), ?_, ?_⟩
  · intro i hi
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    simp only [wr, applyRegUpdates, beq_iff_eq, h10, h11, ↓reduceIte]
  apply sailVal_eq
  · change v.pc + 4 + 4 + 4 + 4 = (16 : Rv64Word)
    rw [hp]
    rfl
  · intro r
    have h : (10 : Rv64Gpr) ≠ 11 := by decide
    simp only [sailW1Rows, List.foldl, sailAssign, List.map, evalTerm, updateRegs,
      rv64SailSig, decide_eq_true_eq, Rv64SailReg.gpr.injEq, h, Ne.symm h, ↓reduceIte]
    cases r with
    | gpr i =>
      by_cases h10 : i = 10
      · subst i; simp only [↓reduceIte]; rfl
      by_cases h11 : i = 11
      · subst i; simp only [Rv64SailReg.gpr.injEq, h10, ↓reduceIte]; rfl
      have h10' : i.val ≠ 10 := fun he => h10 (Fin.ext he)
      have h11' : i.val ≠ 11 := fun he => h11 (Fin.ext he)
      simp only [Rv64SailReg.gpr.injEq, h10, h11, ↓reduceIte,
        sailCoreResult, wr, applyRegUpdates, beq_iff_eq, h10', h11', sailCoreInput, i.isLt, ↓reduceDIte]
    | _ => simp only [reduceCtorEq, ↓reduceIte]; rfl
  · rfl
  · change v.meter - 1 - 1 - 1 - 1 = v.meter - 4
    omega

@[expose] def sailW1Cc : CallingConv rv64SailSig where
  calleeSaved := [.gpr 8, .gpr 9]
  scratchZero := [.gpr 5]
  frameRel := fun _ v w => v.mem = w.mem
  frameRel_refl := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h g => h.trans g

@[expose] def sailW1BackendCert :=
  sailAluBackendCert rv64W1Code 0 16 sailW1Rows sailW1Cc (fun _ _ _ h => h)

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

/-- Ignoring a fetched word does not make a Core program a silent ALU block. -/
theorem sailAluLowering_rejects_unused_load (entry : Rv64Word) :
    let load : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .memLoad 0 .b8 .omega (by decide) .nil (.litAddr 0 .nil)
        (.ret (Nat.le_refl _) (.litUnit (.cons (by decide) .nil)))
    ¬ SailAluLowering entry entry [] load := by
  intro load
  rintro ⟨pcs, validate⟩
  let v : rv64SailSig.Val :=
    { pc := entry, regs := fun _ => 0, mem := { phys := fun _ => 0 }, meter := 1 }
  obtain ⟨_, he, _⟩ := validate v rfl (Nat.zero_le _)
  have hp := congrArg (fun out => out.2.memAccesses) he
  cases hp

theorem sailW1_sourceTyped (left right : SailW1Args) :
    sailW1BackendCert.SourceTyped True (sailW1In left right) (sailW1Out left right)
      ⟨4, 0, 0⟩ (rv64W1CoreTerm 0) := by
  refine ⟨rfl, Nat.le_refl 4, sailW1_image, sailW1_lowering, ?_⟩
  rintro v w Δ _ _ _ ⟨hΔ, hv, hw, hz, hz', rfl, rfl⟩
  refine ⟨hv, hw, ?_⟩
  intro t u ht hu
  rw [rv64W1CoreTerm_eval] at ht hu
  change Aurora.Prelude.StepOutcome.ok () _ = Aurora.Prelude.StepOutcome.ok () t at ht
  change Aurora.Prelude.StepOutcome.ok () _ = Aurora.Prelude.StepOutcome.ok () u at hu
  cases ht
  cases hu
  refine ⟨⟨hΔ, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro r hr
    simp only [sailW1Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hz, hz'⟩

/-- Semantic membership on the decoded ROM follows from the checked compiler
contract. Each run has four clean observations and no memory or coin cost. -/
theorem rv64Sail_w1_inhabits_semFn (left right : SailW1Args) :
    InhabitsSemFn (rv64SailCodeTable rv64W1Code) sailW1Cc 0 16
      True (sailW1In left right) (sailW1Out left right) ⟨4, 0, 0⟩ :=
  (fundamental_compiler_bridge sailW1BackendCert .leanKernel rfl True
    (sailW1In left right) (sailW1Out left right) ⟨4, 0, 0⟩
    (rv64W1CoreTerm 0) (sailW1_sourceTyped left right)).2

/-! ### Checked compact paths at the Sail boundary -/

open Aurora.Lift.MountTableWeld.Rv64 Aul4 in
/-- A compact residual run justifies both mounted executions, including
the probe savings and the full architectural input exposed to the next
Core term. Only guest accesses covered by the region are hoisted. -/
theorem sailCompact_hoisted (xs : Schedule) (v u : rv64hSig.Val)
    (tr : List (IsaStepObs Nat)) (ops : List RegionOp)
    (vs g : Nat) (m : PhysMem)
    (init : v.mem = {vsRoot := vs, gRoot := g, phys := m})
    (disj : StoresDisjointFromPtes sv39Spec sv39x4Spec vs g m ops)
    (covered : SailBlockCoveredByRegion vs g m ops (mount xs) (embed v))
    (ok : CompatiblePath xs v)
    (run : evalResidualSteps (Sig := rv64hSig) (rows xs) v = some (u,tr)) :
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops
    let endState := withLut (embed u) lut
    runRv64SailInstrs (mount xs) (embed v) = some (embed u,tr.map observation) ∧
    runRv64SailInstrs (mount xs) (withLut (embed v) lut) = some (endState,tr.map observation) ∧
    (probeTrace (mount xs) (embed v)).map IsaStepObs.probeCount = tr.map IsaStepObs.probeCount ∧
    (probeTrace (mount xs) (withLut (embed v) lut)).map IsaStepObs.probeCount =
      tr.map (fun o => o.memAccesses.length) ∧
    sailCoreInput endState = sailCoreInput (embed u) ∧
    (sailCoreInput endState).regs 0 = 0 ∧
    ∀ a : Gpr, (sailCoreInput endState).regs (gpr a).val = (u.regs a).toBitVec := by
  intro lut endState
  obtain ⟨full, measuredRun⟩ := block xs v u tr ok run
  have ha : SailHoistedAgree vs g m lut (embed v) (withLut (embed v) lut) := by
    refine ⟨rfl, ?_⟩
    unfold embed embedMem
    rw [init]
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨cached, erase⟩ := hoist vs g m ops disj (mount xs) _ _ _ ha covered full
  refine ⟨full,cached,?_,?_,rfl,rfl,?_⟩
  · rw [measuredRun, List.map_map]
    exact List.map_congr_left (fun o _ => measured_count o)
  · rw [erase, measuredRun, List.map_map, List.map_map]
    apply List.map_congr_left
    intro o _
    simp only [Function.comp_apply, measured_data, observation, IsaStepObs.probeCount,
      List.length_map, List.length_nil, Nat.zero_add]
  · intro a
    cases a <;> rfl

end Aurora.Link
end
