module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core
public import Aurora.Lift.MachineTable.Rv64hAndCoreLower

public section

namespace Aurora.Link

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Lift

/-! ### Translation validation of compact RV64-H ALU blocks against a Core term

These results are stated over the compact RV64-H table of `Aurora.Lift`, because the
generic `StepRegion`-to-Core lowering is written against it. The mounted, byte-decoded
counterpart for straight-line blocks is `sailAluBlock_inhabits_semFn`; the trap entry
and exit path is proved on the assembled bytes in `Aul4.Kernel.TrapAsm`. -/


/-- Reconstruct the typed source of a straight-line block. The instruction
sequence is the target image. It is never used as the source interpreter. -/
@[expose] def reifyBlock {Φ : List (Ty stdAlgSig × SecrecyLabel)} (pc : Nat) :
    List Rv64hOp → Option (Term stdAlgSig Φ [] 0 0 .unit .pub)
  | [] => some (.ret (Nat.le_refl 0) (.litUnit .nil))
  | op :: ops => do
    let first ← compileStepOpen (Φ := Φ) (BitVec.ofNat 64 pc) (rv64hSem op)
    let rest ← reifyBlock (Φ := (.unit, .pub) :: Φ) (pc + 4) ops
    return .letPhi .nil first rest

@[expose] def assembleCoreAluCode (basePc : Nat) : List Rv64hOp → Nat → Option Rv64hOp
  | [], _ => none
  | ins :: rest, pc => if pc = basePc then some ins else assembleCoreAluCode (basePc + 4) rest pc

@[expose] def aluOp : Rv64hOp → Bool
  | .aluAdd .. | .aluXor .. | .slli .. => true
  | _ => false

/-- Check that `codeImg` holds `instrs` sequentially starting at `pc`. -/
@[expose] def CodeMatchesAluList (codeImg : Nat → Option Rv64hOp) :
    Nat → List Rv64hOp → Prop
  | _, [] => True
  | pc, ins :: rest =>
    pc + 4 < 2 ^ 64 ∧
    codeImg pc = some ins ∧ aluOp ins = true ∧
    CodeMatchesAluList codeImg (pc + 4) rest

/-- Register and PC semantics of the source term. A straight-line ALU
block preserves memory and is charged one machine cycle per instruction. -/
@[expose] def sourceResult (v : rv64hSig.Val) (n : Nat) (t : MachineState) : rv64hSig.Val :=
  { v with pc := t.pc.toNat, regs := fun r => UInt64.ofBitVec (t.regs (rv64hRegId r)),
           meter := v.meter - n }

@[expose] def sourceInput (v : rv64hSig.Val) : MachineState :=
  { pc := BitVec.ofNat 64 v.pc
    regs := fun i => match rv64hRegOfId i with
      | some r => (v.regs r).toBitVec
      | none => 0
    mem := fun _ a => (v.mem.phys a.toNat).toBitVec
    transcript := [], squeezeCursor := 0, meter := v.meter }

theorem sourceInput_related (v : rv64hSig.Val) : CoreStateRel v (sourceInput v) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r
    dsimp only [sourceInput]
    rw [rv64hRegOfId_id]
  · intro a h
    dsimp only [sourceInput]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

@[expose] def aluTrace (pc : Nat) : List Rv64hOp → List (IsaStepObs Nat)
  | [] => []
  | _ :: rest => IsaStepObs.silent pc :: aluTrace (pc + 4) rest

private theorem aluTrace_clean (pc : Nat) (ops : List Rv64hOp) :
    totalObsAccesses (aluTrace pc ops) = 0 ∧ totalObsCommits (aluTrace pc ops) = 0 ∧
    AllObsClean (aluTrace pc ops) = true := by
  induction ops generalizing pc with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ rest ih =>
    obtain ⟨ha, hc, hd⟩ := ih (pc + 4)
    simp only [aluTrace, totalObsAccesses, totalObsCommits, ha, hc, IsaStepObs.silent, IsaStepObs.probeCount,
      List.length_nil, Nat.zero_add, AllObsClean, List.all_cons, IsaStepObs.isClean, Bool.true_and]
    exact ⟨trivial, trivial, hd⟩

private theorem alu_step (v : rv64hSig.Val) (op : Rv64hOp) (ha : aluOp op = true)
    (hp : v.pc + 4 < 2^64) (hm : 1 ≤ v.meter) :
    regionCoreMemOps (rv64hSem op) = 0 ∧
    ∃ regs, evalStepRegion (rv64hSem op) v =
      (.next { v with pc := v.pc + 4, regs, meter := v.meter - 1 }, IsaStepObs.silent v.pc) := by
  have he : (UInt64.ofNat v.pc + 4).toNat = v.pc + 4 := by
    change (BitVec.ofNat 64 v.pc + BitVec.ofNat 64 4).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v.pc < 2^64 from Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hp),
      Nat.mod_eq_of_lt (show 4 < 2^64 by decide), Nat.mod_eq_of_lt hp]
  cases op <;> simp only [aluOp, Bool.false_eq_true] at ha
  all_goals
    refine ⟨rfl, ?_⟩
    dsimp only [rv64hSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm,
      List.map, rv64hSig, Nat.zero_add, Nat.add_zero]
    rw [he, decide_eq_true hm]
    exact ⟨_, rfl⟩

private theorem block_simulation (img : Nat → Option Rv64hOp) {Φ} (φ : PhiEnv Φ)
    (pc : Nat) (v : rv64hSig.Val) (st : MachineState) (ops : List Rv64hOp)
    (src : Term stdAlgSig Φ [] 0 0 .unit .pub)
    (hCode : CodeMatchesAluList img pc ops) (hs : reifyBlock pc ops = some src)
    (hp : v.pc = pc) (hm : ops.length ≤ v.meter) (hr : CoreStateRel v st)
    (hb : pc < 2^64) :
    ∃ t, (evalSem φ .nil st src).1 = .ok () t ∧
      runTracedSteps (rv64hCodeTable img) ops.length v =
        some (sourceResult v ops.length t, aluTrace pc ops) ∧
      t.pc.toNat = pc + 4 * ops.length := by
  induction ops generalizing Φ pc v st with
  | nil =>
    cases hs
    have hpc : st.pc.toNat = pc := by rw [hr.1, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    have hr' : sourceResult v 0 st = v := by
      have hreg : (fun r => UInt64.ofBitVec (st.regs (rv64hRegId r))) = v.regs := by
        funext r
        rw [hr.2.1]
      simp only [sourceResult, hreg, hpc, ← hp, Nat.sub_zero]
    refine ⟨st, rfl, ?_, hpc⟩
    rw [List.length_nil, hr']
    rfl
  | cons op ops ih =>
    obtain ⟨hpc, hf, ha, htail⟩ := hCode
    subst pc
    cases h₁ : compileStepOpen (Φ := Φ) (BitVec.ofNat 64 v.pc) (rv64hSem op) with
    | none => simp [reifyBlock, h₁] at hs
    | some first =>
      cases h₂ : reifyBlock (Φ := (.unit, .pub) :: Φ) (v.pc + 4) ops with
      | none => simp [reifyBlock, h₁, h₂] at hs
      | some rest =>
        simp [reifyBlock, h₁, h₂] at hs
        subst src
        simp only [List.length_cons] at hm
        obtain ⟨hz, regs, he⟩ := alu_step v op ha hpc (by omega)
        let mid := { v with pc := v.pc + 4, regs, meter := v.meter - 1 }
        obtain ⟨st₁, hRun, hr₁⟩ := compileStepOpen_sound φ _ _ _ h₁ v mid _ st rfl hr
          (by rw [hz]; intro h; cases h) (by rw [hz]; exact Nat.zero_le _) he
        obtain ⟨t, hEnd, hTrace, hFinal⟩ := ih
          (PhiEnv.cons (ty := .unit) (sec := .pub) () φ) (v.pc + 4) mid st₁ rest
          htail h₂ rfl (by dsimp only [mid]; omega) hr₁ hpc
        have hStep := (rv64hCodeTable img).sound v op hf
        change ((rv64hCodeMachine img).step v).mapState id = (evalStepRegion (rv64hSem op) v).1 at hStep
        rw [he] at hStep
        have hNext : (rv64hCodeMachine img).step v = .next mid := by
          cases hx : (rv64hCodeMachine img).step v <;> rw [hx] at hStep <;>
            cases hStep <;> rfl
        refine ⟨t, ?_, ?_, by rw [List.length_cons]; omega⟩
        · dsimp only [evalSem, splitDeltaEnv]
          rw [hRun]
          exact hEnd
        · have hFetch : (rv64hCodeMachine img).fetch v = some op := hf
          rw [List.length_cons, runTracedSteps, hFetch, hNext]
          dsimp only
          rw [hTrace]
          dsimp only [rv64hCodeTable, id]
          rw [he]
          have hM : v.meter - 1 - ops.length = v.meter - (ops.length + 1) := by omega
          simp only [sourceResult, mid, hM, aluTrace]

/-- Translation validation on a closed Core term. Source obligations refer
only to its evaluation. The simulation supplies both target executions. -/
theorem coreAluBlock_inhabits_semFn (img : Nat → Option Rv64hOp) (pc : Nat) (ops : List Rv64hOp)
    (cc : CallingConv rv64hSig)
    (hFrameMem : ∀ Δ v₁ v₂, v₁.mem = v₂.mem → cc.frameRel Δ v₁ v₂)
    (Φ : Prop) (τ_in τ_out : SemTypeSpec rv64hSig.Val) (B : WcetBudget) (src : CoreStep)
    (flow : τ_in.secrecy.le τ_out.secrecy = true) (budget : ops.length ≤ B.maxSteps)
    (bound : pc < 2^64) (code : CodeMatchesAluList img pc ops)
    (matchSrc : reifyBlock pc ops = some src)
    (post : ∀ v w Δ, Φ → v.pc = pc → w.pc = pc → τ_in.ViewRel Δ v w →
      ops.length ≤ v.meter ∧ ops.length ≤ w.meter ∧
      ∀ t u, (evalSem .nil .nil (sourceInput v) src).1 = .ok () t →
        (evalSem .nil .nil (sourceInput w) src).1 = .ok () u →
        let a := sourceResult v ops.length t
        let b := sourceResult w ops.length u
        τ_out.ViewRel Δ a b ∧
        (∀ r, r ∈ cc.calleeSaved → a.regs r = v.regs r ∧ b.regs r = w.regs r) ∧
        (∀ r, r ∈ cc.scratchZero → a.regs r = 0 ∧ b.regs r = 0)) :
    InhabitsSemFn (rv64hCodeTable img) cc pc (pc + 4 * ops.length) Φ τ_in τ_out B := by
    refine ⟨flow, ?_⟩
    intro v w Δ fr tot hΦ split hv hw hin _
    obtain ⟨mv, mw, hs⟩ := post v w Δ hΦ hv hw hin
    obtain ⟨t, ht, rt, pt⟩ := block_simulation img .nil pc v _ ops src code matchSrc hv mv
      (sourceInput_related v) bound
    obtain ⟨u, hu, ru, pu⟩ := block_simulation img .nil pc w _ ops src code matchSrc hw mw
      (sourceInput_related w) bound
    obtain ⟨ha, hc, hd⟩ := aluTrace_clean pc ops
    exact ⟨_, _, _, _, Δ, tot, rt, ru, budget, by rw [ha]; exact Nat.zero_le _,
      by rw [hc]; exact Nat.zero_le _, hd, pt, pu, split,
      hFrameMem fr v _ rfl, hFrameMem fr w _ rfl, hs t u ht hu⟩

/-! ### A two-instruction example -/

/-- Concrete 2-instruction straight-line `Aurora.Core.Syntax.Term` program (`xor` + `add`)
compiled onto `rv64hCodeTable` at PC `0x1000 → 0x1008`. -/
@[expose] def sampleTwoStepInstrs : List Rv64hOp :=
  [.aluXor .a0 .a0 .a1, .aluAdd .a0 .a0 .a2]

@[expose] def sampleTwoStepProg : CoreStep :=
  (reifyBlock 0x1000 sampleTwoStepInstrs).get (by rfl)

@[expose] def sampleTwoStepCode : Nat → Option Rv64hOp :=
  assembleCoreAluCode 0x1000 sampleTwoStepInstrs

@[expose] def sampleAluCc : CallingConv rv64hSig where
  calleeSaved    := [.vsepc, .vstvec]
  scratchZero    := [.t0]
  frameRel       := fun _ vPre vPost => vPost.mem.phys = vPre.mem.phys
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1

@[expose] def sampleAluInSpec : SemTypeSpec rv64hSig.Val where
  fipGrade := .omega
  secrecy  := .pub
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .hole ∧ v₁ = v₂ ∧ v₁.pc = 0x1000 ∧ 2 ≤ v₁.meter ∧ v₁.regs .t0 = 0
  pub_agrees := fun _ _ _ _ h => h.2.1
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

@[expose] def sampleAluOutSpec : SemTypeSpec rv64hSig.Val where
  fipGrade := .omega
  secrecy  := .pub
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .hole ∧ v₁ = v₂ ∧ v₁.pc = 0x1008
  pub_agrees := fun _ _ _ _ h => h.2.1
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

@[expose] def sampleAluBudget : WcetBudget :=
  { maxSteps := 2, maxMemAccesses := 0, maxCoins := 0 }

/-- The reified two-instruction program meets the contract on the compact table. -/
theorem sampleTwoStep_inhabits_semFn :
    InhabitsSemFn (rv64hCodeTable sampleTwoStepCode) sampleAluCc 0x1000 0x1008
      True sampleAluInSpec sampleAluOutSpec sampleAluBudget := by
  refine coreAluBlock_inhabits_semFn sampleTwoStepCode 0x1000 sampleTwoStepInstrs sampleAluCc
    (fun _ _ _ hMem => by simp only [sampleAluCc, hMem])
    True sampleAluInSpec sampleAluOutSpec sampleAluBudget sampleTwoStepProg
    rfl (Nat.le_refl 2) (by decide) ⟨by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩ rfl ?_
  intro v w Δ _ _ _ h
  obtain ⟨hΔ, rfl, _, hm, hz⟩ := h
  refine ⟨hm, hm, ?_⟩
  intro t u ht hu
  rw [ht] at hu
  cases hu
  have ht' : (evalSem .nil .nil (sourceInput v) sampleTwoStepProg).1 = .ok () t := ht
  -- The only two destinations are a0. Reducing the term determines the PC
  -- and leaves the callee-saved and scratch registers unchanged.
  change Aurora.Prelude.StepOutcome.ok () _ = Aurora.Prelude.StepOutcome.ok () t at ht'
  cases ht'
  refine ⟨⟨hΔ, rfl, rfl⟩, ?_, ?_⟩
  · intro r hr
    simp only [sampleAluCc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hz, hz⟩

/-- The empty Core program is not the reification of the two-instruction block. -/
theorem sample_empty_source_rejected :
    (reifyBlock 0x1000 sampleTwoStepInstrs : Option CoreStep) ≠
      some (.ret (Nat.le_refl 0) (.litUnit .nil)) := by
  intro he
  cases he

end Aurora.Link

end
