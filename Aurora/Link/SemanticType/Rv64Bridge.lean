module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.KnoxBudget
public import Aurora.Link.SemanticType.Sail
public import Aurora.Lift.MachineTable.Rv64hAndCoreLower

public section

namespace Aurora.Link

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Lift

/-! ### 2.1 Concrete `aul4` RV64-H Trap-Stub Semantic Membership (`InhabitsSemFn` On The Nose!) -/

/-- Calling convention for `aul4` RV64-H trap entry with concrete physical-memory frame preservation. -/
@[expose] def rv64hTrapCc : CallingConv rv64hSig where
  calleeSaved    := [.vsepc, .vstvec]
  scratchZero    := [.vBit]
  frameRel       := fun _ vPre vPost => vPost.mem.phys = vPre.mem.phys
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1

@[expose] def TrapStatusSnapshot (v : rv64hSig.Val) : UInt64 × UInt64 × UInt64 :=
  (trapStatus (v.regs .sstatus) (v.regs .priv), trapHstatus (v.regs .hstatus) (v.regs .vBit) (v.regs .priv),
    v.regs .vsstatus)

@[expose] def rv64hGuestTrapInSpec (guestPc handlerPc : Nat) (trapDigest : ByteArray)
    (left right : UInt64 × UInt64 × UInt64) :
    SemTypeSpec rv64hSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  pub_agrees := by intro h; cases h
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell trapDigest) ∧
    1 ≤ v₁.meter ∧ 1 ≤ v₂.meter ∧
    v₁.regs .vBit = 1 ∧ v₂.regs .vBit = 1 ∧
    (u64And (v₁.regs .stvec) 0xfffffffffffffffc).toNat = handlerPc ∧
    (u64And (v₂.regs .stvec) 0xfffffffffffffffc).toNat = handlerPc ∧
    v₁.pc = guestPc ∧ v₂.pc = guestPc ∧
    TrapStatusSnapshot v₁ = left ∧ TrapStatusSnapshot v₂ = right
  closure_lock_sound := by
    rintro (h | h) <;> cases h

@[expose] def rv64hHostTrapOutSpec (guestPc : Nat)
    (badVaddr guestPaddr : UInt64) (isWrite : Bool) (trapDigest : ByteArray)
    (left right : UInt64 × UInt64 × UInt64) :
    SemTypeSpec rv64hSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  pub_agrees := by intro h; cases h
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell trapDigest) ∧
    v₁.regs .priv = 1 ∧ v₂.regs .priv = 1 ∧
    v₁.regs .vBit = 0 ∧ v₂.regs .vBit = 0 ∧
    v₁.regs .sepc = UInt64.ofNat guestPc ∧ v₂.regs .sepc = UInt64.ofNat guestPc ∧
    v₁.regs .scause = guestFaultCause isWrite ∧ v₂.regs .scause = guestFaultCause isWrite ∧
    v₁.regs .stval = badVaddr ∧ v₂.regs .stval = badVaddr ∧
    v₁.regs .htval = u64Shr2 guestPaddr ∧ v₂.regs .htval = u64Shr2 guestPaddr ∧
    (v₁.regs .sstatus, v₁.regs .hstatus, v₁.regs .vsstatus) = left ∧
    (v₂.regs .sstatus, v₂.regs .hstatus, v₂.regs .vsstatus) = right
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **`aul4` RV64-H Trap-Stub Semantic Membership (`aul4_trap_stub_inhabits_semFn`):**
Concludes **`InhabitsSemFn`** directly on the nose for the code-pinned `rv64hCodeTable trapCode`,
certifying all 8 `VS → HS` CSR writes, `@Hid` noninterference, physical-memory frame preservation,
callee-saved `.vsepc`/`.vstvec`, and scratch `.vBit := 0` in 1 step! -/
theorem aul4_trap_stub_inhabits_semFn
    (guestPc handlerPc : Nat) (badVaddr guestPaddr : UInt64) (isWrite : Bool)
    (trapDigest : ByteArray) (left right : UInt64 × UInt64 × UInt64) :
    let trapCode : Nat → Option Rv64hOp :=
      fun pc => if pc = guestPc then some (.guestPageFaultTrap badVaddr guestPaddr isWrite) else none
    InhabitsSemFn (rv64hCodeTable trapCode) rv64hTrapCc guestPc handlerPc
      True
      (rv64hGuestTrapInSpec guestPc handlerPc trapDigest left right)
      (rv64hHostTrapOutSpec guestPc badVaddr guestPaddr isWrite trapDigest left right)
      { maxSteps := 1, maxMemAccesses := 0, maxCoins := 0 } := by
  intro trapCode
  refine ⟨rfl, ?_⟩
  intro v₁ v₂ Δ_in Δ_frame Δ_tot _ hSplit hPc₁ hPc₂ hIn _
  rcases hIn with ⟨hΔ, hM₁, hM₂, hV₁, hV₂, hStv₁, hStv₂, _, _, hs₁, hs₂⟩
  dsimp only [rv64hCodeTable, id] at hPc₁ hPc₂ hM₁ hM₂ hV₁ hV₂ hStv₁ hStv₂
  have hFetch₁ : trapCode v₁.pc = some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := by
    rw [hPc₁]; simp only [trapCode, ↓reduceIte]
  have hFetch₂ : trapCode v₂.pc = some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := by
    rw [hPc₂]; simp only [trapCode, ↓reduceIte]
  have hM₁B : decide (1 ≤ v₁.meter) = true := decide_eq_true hM₁
  have hM₂B : decide (1 ≤ v₂.meter) = true := decide_eq_true hM₂
  let v₁' : rv64hSig.Val :=
    { pc    := (u64And (v₁.regs .stvec) 0xfffffffffffffffc).toNat
      regs  := updateRegs rv64hSig v₁.regs
        [ (.sepc,     UInt64.ofNat v₁.pc),
          (.scause,   guestFaultCause isWrite),
          (.stval,    badVaddr),
          (.htval,    u64Shr2 guestPaddr),
          (.sstatus,  trapStatus (v₁.regs .sstatus) (v₁.regs .priv)),
          (.hstatus, trapHstatus (v₁.regs .hstatus) (v₁.regs .vBit) (v₁.regs .priv)),
          (.priv,     1),
          (.vBit,     0) ]
      mem   := v₁.mem
      meter := v₁.meter - 1 }
  let v₂' : rv64hSig.Val :=
    { pc    := (u64And (v₂.regs .stvec) 0xfffffffffffffffc).toNat
      regs  := updateRegs rv64hSig v₂.regs
        [ (.sepc,     UInt64.ofNat v₂.pc),
          (.scause,   guestFaultCause isWrite),
          (.stval,    badVaddr),
          (.htval,    u64Shr2 guestPaddr),
          (.sstatus,  trapStatus (v₂.regs .sstatus) (v₂.regs .priv)),
          (.hstatus, trapHstatus (v₂.regs .hstatus) (v₂.regs .vBit) (v₂.regs .priv)),
          (.priv,     1),
          (.vBit,     0) ]
      mem   := v₂.mem
      meter := v₂.meter - 1 }
  let trapObs : Aurora.Lift.IsaStepObs Nat :=
    { pc := guestPc, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }
  have hStep₁ : (rv64hCodeMachine trapCode).step v₁ = .next v₁' := by
    change (rv64hRefStep { val := v₁, code := trapCode }).mapState Rv64hState.val = .next v₁'
    unfold rv64hRefStep
    dsimp only
    rw [hFetch₁, hM₁B]
    rfl
  have hStep₂ : (rv64hCodeMachine trapCode).step v₂ = .next v₂' := by
    change (rv64hRefStep { val := v₂, code := trapCode }).mapState Rv64hState.val = .next v₂'
    unfold rv64hRefStep
    dsimp only
    rw [hFetch₂, hM₂B]
    rfl
  have hEval₁ : evalStepRegion (rv64hSem (.guestPageFaultTrap badVaddr guestPaddr isWrite)) v₁ =
      (.next v₁', trapObs) := by
    dsimp only [evalStepRegion, rv64hSem, evalStepRegionAux, evalCommitStores,
      Nat.zero_add, Nat.add_zero, trapObs]
    rw [hM₁B, ← hPc₁]
    rfl
  have hEval₂ : evalStepRegion (rv64hSem (.guestPageFaultTrap badVaddr guestPaddr isWrite)) v₂ =
      (.next v₂', trapObs) := by
    dsimp only [evalStepRegion, rv64hSem, evalStepRegionAux, evalCommitStores,
      Nat.zero_add, Nat.add_zero, trapObs]
    rw [hM₂B, ← hPc₂]
    rfl
  refine ⟨1, v₁', v₂', [trapObs], Δ_in, Δ_tot,
    ?_, ?_, Nat.le_refl 1, Nat.le_refl 0, Nat.le_refl 0, rfl,
    hStv₁, hStv₂, hSplit, rfl, rfl, ?_, ?_, ?_⟩
  · unfold runTracedSteps
    have hF₁ : (rv64hCodeMachine trapCode).fetch v₁ =
        some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := hFetch₁
    rw [hF₁, hStep₁]
    dsimp only [rv64hCodeTable, id]
    rw [hEval₁]
    rfl
  · unfold runTracedSteps
    have hF₂ : (rv64hCodeMachine trapCode).fetch v₂ =
        some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := hFetch₂
    rw [hF₂, hStep₂]
    dsimp only [rv64hCodeTable, id]
    rw [hEval₂]
    rfl
  · refine ⟨hΔ, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hs₁, hs₂⟩
    · change UInt64.ofNat v₁.pc = UInt64.ofNat guestPc; rw [hPc₁]
    · change UInt64.ofNat v₂.pc = UInt64.ofNat guestPc; rw [hPc₂]
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
    | inr hTail =>
      cases List.mem_cons.mp hTail with
      | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
      | inr hNil => cases hNil
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
    | inr hNil => cases hNil

/-- Vectored and direct trap entry agree on BASE. A VS and a VU fault
produce opposite SPVP values even when the old bit was stale. -/
theorem rv64h_guest_trap_modes_witness :
    let v (priv stvec hstatus : UInt64) : rv64hSig.Val :=
      { pc := 0x200, meter := 1, mem := { phys := fun _ => 0 }
        regs := fun
          | .vBit => 1
          | .priv => priv
          | .stvec => stvec
          | .hstatus => hstatus
          | _ => 0 }
    (rv64hGuestTrapInSpec 0x200 0x800 ByteArray.empty (0x100, 0x1c0, 0) (0, 0xc0, 0)).ViewRel
      (.exclLeaf (.anchoredCell ByteArray.empty)) (v 1 0x801 0) (v 0 0x800 0x100) :=
  ⟨rfl, Nat.le_refl 1, Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2.2 Concrete `BackendCompilerCert` Over `Aurora.Core.Syntax.Term` (`coreTermBackendCert`) -/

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

open Aurora.Lift.MountTableWeld.Rv64 Aurora.Mounts.Rv64SailMount in
/-- Stage the compact snapshot with the verified guest views. The result
relates all 17 allocated registers, including the two renamed temporaries,
to the real instruction at the corresponding Sail ROM address. -/
theorem sourceInput_sail_step (s : Rv64hState) (op : Rv64hOp) (term : CoreStep)
    (hf : s.code s.val.pc = some op) (hp : s.val.pc < 2^64)
    (ha : aligned4 (machine s).pc = true) (hi : (instr s.val.pc op).Encodable)
    (ok : Compatible s.val op)
    (compile : compileStepToCoreTerm (embed s.val).pc (rv64hSem op) = some term)
    (budget : regionCoreMemOps (rv64hSem op) ≤ s.val.meter)
    (bound : ∀ (va : UInt64) pa pt, rv64hTranslateGuest s.val.mem va.toNat = some (pa, pt) →
      pt.permW = true → pa < 2^64)
    (t : Rv64hState) (hs : rv64hRefStep s = .next t) :
    (rv64SailRefStep (machine s)).mapState rv64SailEnc = .next (embed t.val) ∧
    ∃ st, (evalSem .nil .nil (withGuestViews s.val (sourceInput s.val)) term).1 = .ok () st ∧
      st.pc = (embed t.val).pc ∧ (∀ r, st.regs (rv64hRegId r) = (embed t.val).regs (reg r)) ∧
      ∀ a, a < 2^64 → st.mem 0 (BitVec.ofNat 64 a) = ((embed t.val).mem.phys a).toBitVec := by
  have mounted := ref_step s op hf hp ha hi ok
  rw [hs] at mounted
  refine ⟨mounted, ?_⟩
  have ht := rv64hTable.sound s op hf
  change (rv64hRefStep s).mapState Rv64hState.val =
    (evalStepRegion (rv64hSem op) s.val).1 at ht
  rw [hs] at ht
  have run : evalStepRegion (rv64hSem op) s.val =
      (.next t.val, (evalStepRegion (rv64hSem op) s.val).2) := Prod.ext ht.symm rfl
  exact (core_step s.val t.val op _ term (withGuestViews s.val (sourceInput s.val))
    ok compile (sourceInput_related _) (withGuestViews_sound _ _ bound) budget run).2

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
@[expose] def coreTermBackendCert (img : Nat → Option Rv64hOp) (pc : Nat) (ops : List Rv64hOp)
    (cc : CallingConv rv64hSig)
    (hFrameMem : ∀ Δ v₁ v₂, v₁.mem = v₂.mem → cc.frameRel Δ v₁ v₂) :
    BackendCompilerCert (SrcTerm := CoreStep) (rv64hCodeTable img) cc
      (fun _ => (pc, pc + 4 * ops.length)) where
  trust := .leanKernel
  SourceTyped := fun Φ τ_in τ_out B src =>
    τ_in.secrecy.le τ_out.secrecy = true ∧ ops.length ≤ B.maxSteps ∧ pc < 2^64 ∧
    CodeMatchesAluList img pc ops ∧ reifyBlock pc ops = some src ∧
    ∀ v w Δ, Φ → v.pc = pc → w.pc = pc → τ_in.ViewRel Δ v w →
      ops.length ≤ v.meter ∧ ops.length ≤ w.meter ∧
      ∀ t u, (evalSem .nil .nil (sourceInput v) src).1 = .ok () t →
        (evalSem .nil .nil (sourceInput w) src).1 = .ok () u →
        let a := sourceResult v ops.length t
        let b := sourceResult w ops.length u
        τ_out.ViewRel Δ a b ∧
        (∀ r, r ∈ cc.calleeSaved → a.regs r = v.regs r ∧ b.regs r = w.regs r) ∧
        (∀ r, r ∈ cc.scratchZero → a.regs r = 0 ∧ b.regs r = 0)
  simulates := by
    intro Φ τ_in τ_out B src h
    obtain ⟨flow, budget, bound, code, matchSrc, post⟩ := h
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

/-! ## 3. `AuroraDimSum` Constructive Choice Trees (`BiCTree`), Horizontal Cut, & `RobustDimSum` -/

-- `BiCTree`, `execVoprBiCTree`, `RefinesBiCTree`, and `linkBiCTree` (+ congruence) are
-- defined in `Aurora.Link.BiCTree` and publicly re-exported here in `namespace Aurora.Link`.

/-- Predicate asserting every outgoing `visOut` event emitted anywhere in `t` satisfies `allowEv`. -/
inductive OnlyAllowedOutEvents {Ev Ans Wit R : Type} (allowEv : Ev → Bool) :
    BiCTree Ev Ans Wit R → Prop where
  | ret (v : R) : OnlyAllowedOutEvents allowEv (.ret v)
  | outOfFuel : OnlyAllowedOutEvents allowEv .outOfFuel
  | tau {next} : OnlyAllowedOutEvents allowEv next → OnlyAllowedOutEvents allowEv (.tau next)
  | visOut {ev k} :
      allowEv ev = true →
      (∀ a, OnlyAllowedOutEvents allowEv (k a)) →
      OnlyAllowedOutEvents allowEv (.visOut ev k)
  | visIn (_a : Ev → Ans) {k} :
      (∀ ev, OnlyAllowedOutEvents allowEv (k ev)) →
      OnlyAllowedOutEvents allowEv (.visIn _a k)
  | brDem {n k} :
      (∀ i, OnlyAllowedOutEvents allowEv (k i)) →
      OnlyAllowedOutEvents allowEv (.brDem n k)
  | brAng {k} :
      (∀ w, OnlyAllowedOutEvents allowEv (k w)) →
      OnlyAllowedOutEvents allowEv (.brAng k)
  | coinAlloc {s k} :
      (∀ c, OnlyAllowedOutEvents allowEv (k c)) →
      OnlyAllowedOutEvents allowEv (.coinAlloc s k)

/-- Hardware Stage-2 / `CapNode` / `TCU` confinement wrapper. -/
@[expose] def confineMembrane {Ev Ans Wit R : Type}
    (allowEv : Ev → Bool) (trapAns : Ans) :
    BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (confineMembrane allowEv trapAns next)
  | .visOut ev k =>
    if allowEv ev then
      .visOut ev (fun a => confineMembrane allowEv trapAns (k a))
    else
      .tau (confineMembrane allowEv trapAns (k trapAns))
  | .visIn a k => .visIn a (fun ev => confineMembrane allowEv trapAns (k ev))
  | .brDem n k => .brDem n (fun i => confineMembrane allowEv trapAns (k i))
  | .brAng k => .brAng (fun w => confineMembrane allowEv trapAns (k w))
  | .coinAlloc s k => .coinAlloc s (fun c => confineMembrane allowEv trapAns (k c))

/-- **`RobustDimSum` Compartment Back-Translation (`robust_confine_backtranslate`).** -/
theorem robust_confine_backtranslate {Ev Ans Wit R : Type}
    (allowEv : Ev → Bool) (trapAns : Ans) :
    (untrusted : BiCTree Ev Ans Wit R) →
    OnlyAllowedOutEvents allowEv (confineMembrane allowEv trapAns untrusted)
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (robust_confine_backtranslate allowEv trapAns next)
  | .visOut ev k => by
    unfold confineMembrane
    cases hAllow : allowEv ev with
    | true =>
      simp only [↓reduceIte]
      exact .visOut hAllow (fun a => robust_confine_backtranslate allowEv trapAns (k a))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .tau (robust_confine_backtranslate allowEv trapAns (k trapAns))
  | .visIn _a k => .visIn _a (fun ev => robust_confine_backtranslate allowEv trapAns (k ev))
  | .brDem _ k => .brDem (fun i => robust_confine_backtranslate allowEv trapAns (k i))
  | .brAng k => .brAng (fun w => robust_confine_backtranslate allowEv trapAns (k w))
  | .coinAlloc _ k => .coinAlloc (fun c => robust_confine_backtranslate allowEv trapAns (k c))

/-! ## 5. Closed Multi-Step (`k ≥ 2`) Non-Vacuous Gate-4 Witnesses for All Link Predicates -/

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

@[expose] def sampleAluBackendCert :
    BackendCompilerCert (SrcTerm := CoreStep)
      (rv64hCodeTable sampleTwoStepCode) sampleAluCc (fun _ => (0x1000, 0x1008)) :=
  coreTermBackendCert sampleTwoStepCode 0x1000 sampleTwoStepInstrs sampleAluCc
    (fun _ _ _ hMem => by simp only [sampleAluCc, hMem])

@[expose] def sampleAluVal : rv64hSig.Val where
  pc    := 0x1000
  regs  := fun r => match r with | .a0 => 0x11 | .a1 => 0x22 | .a2 => 0x33 | _ => 0
  mem   := { phys := fun _ => 0 }
  meter := 4

@[expose] def sampleMultiStepBiCTree : BiCTree Nat Nat Unit Unit :=
  .coinAlloc 1 (fun _ => .visOut 1 (fun _ => .tau (.ret ())))

/-- Closed multi-step (`k = 2`) witness proving `sampleTwoStepProg` satisfies
`BackendCompilerCert.SourceTyped` on `sampleAluBackendCert`. -/
theorem sampleTwoStepProg_sourceTyped :
    BackendCompilerCert.SourceTyped sampleAluBackendCert True sampleAluInSpec sampleAluOutSpec
      sampleAluBudget sampleTwoStepProg := by
  refine ⟨rfl, Nat.le_refl 2, by decide, ⟨by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩, rfl, ?_⟩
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

theorem sample_empty_source_rejected :
    ¬ sampleAluBackendCert.SourceTyped True sampleAluInSpec sampleAluOutSpec sampleAluBudget
      (.ret (Nat.le_refl 0) (.litUnit .nil)) := by
  intro h
  have he := h.2.2.2.2.1
  cases he

/-- **Closed Multi-Step (`k = 2 > 0`) Non-Vacuous Gate-4 Witnesses for All Link Predicates:**
Directly witnesses `SemTypeSpec.ViewRel`, `BackendCompilerCert.SourceTyped`, `InhabitsSemFn` (at
2 real RV64-H instructions via `fundamental_compiler_bridge`), `CodeMatchesAluList`,
`WcetBudget.le` (non-zero budget), `TreeWithinBudget` (with `coinAlloc` + `visOut` + `tau`),
`RefinesBiCTree` (multi-step), and `OnlyAllowedOutEvents` (non-trivial `visOut`). -/
theorem link_predicates_witnessed :
    SemTypeSpec.ViewRel sampleAluInSpec .hole sampleAluVal sampleAluVal ∧
    BackendCompilerCert.SourceTyped sampleAluBackendCert True sampleAluInSpec sampleAluOutSpec
      sampleAluBudget sampleTwoStepProg ∧
    InhabitsSemFn (rv64hCodeTable sampleTwoStepCode) sampleAluCc 0x1000 0x1008
      True sampleAluInSpec sampleAluOutSpec sampleAluBudget ∧
    CodeMatchesAluList sampleTwoStepCode 0x1000 sampleTwoStepInstrs ∧
    WcetBudget.le sampleAluBudget { maxSteps := 4, maxMemAccesses := 2, maxCoins := 1 } ∧
    TreeWithinBudget sampleMultiStepBiCTree { maxSteps := 3, maxMemAccesses := 1, maxCoins := 1 } ∧
    RefinesBiCTree sampleMultiStepBiCTree sampleMultiStepBiCTree ∧
    OnlyAllowedOutEvents (fun ev => ev == 1) sampleMultiStepBiCTree := by
  refine ⟨?_,
    sampleTwoStepProg_sourceTyped,
    (fundamental_compiler_bridge sampleAluBackendCert .compiledExtractor rfl
      True sampleAluInSpec sampleAluOutSpec sampleAluBudget sampleTwoStepProg
      sampleTwoStepProg_sourceTyped).2,
    ⟨by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩,
    ⟨by decide, by decide, by decide⟩,
    .coinAlloc (fun _ => .visOut (fun _ => .tau (.ret () WcetBudget.zero))),
    refinesBiCTree_refl sampleMultiStepBiCTree,
    .coinAlloc (fun _ => .visOut rfl (fun _ => .tau (.ret ())))⟩
  dsimp only [sampleAluInSpec]
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

end Aurora.Link

end
