module

public import Aurora.Core.SpatialRecipe

/-! Compile intrinsic terms to frame-preserving recipes and close their clauses. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem ArenaDecoder

variable {I J A B : Type}
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)}
  {p n : Nat} {a : Ty S} {l : SecrecyLabel}
variable {r : Run I A} {u : Run J A}

set_option backward.match.sparseCases false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 900000 in
@[expose] def compile {S : AlgSig} {Φ Δ p n a l} : (t : Term S Φ Δ p n a l) → optParam SecrecyLabel .pub → Compiled t
  | .ret _ x => fun _ => pureResult (I := Inputs Φ Δ) (fun i => evalExpr i.1 i.2 x)
  | .letNeed (a := b) (secA := sec) g _ sp x k => fun pcSec =>
    substitute (I := Inputs Φ Δ) (fun i _ =>
      let d := splitDeltaEnv sp i.2
      (i.1,DeltaEnv.cons (e := ⟨b,g,sec⟩) (mkEntryVal (ty := b) (sec := sec) g (evalExpr i.1 d.1 x)) d.2))
      (compile k pcSec)
  | .letPhi (a := b) sp rhs k => fun pcSec =>
    Recipe.transport (bindAt (I := Inputs Φ Δ) (fun i x =>
      (PhiEnv.cons (ty := b) (sec := .pub) x i.1,(splitDeltaEnv sp i.2).2))
      (substitute (I := Inputs Φ Δ) (fun i _ => (i.1,(splitDeltaEnv sp i.2).1)) (compile rhs pcSec)) (compile k (if rhs.isIfcSafe then pcSec else .hid))) (by
        intro i s
        dsimp only [runTerm]
        rw [evalSem]
        cases splitDeltaEnv sp i.2 with
        | mk d₁ d₂ =>
          dsimp only
          cases evalSem i.1 d₁ s rhs with
          | mk o os => cases o <;> rfl)
  | .letPair (a₁ := b) (a₂ := c) (secP := sec) g h _ _ sp x k => fun pcSec =>
    substitute (I := Inputs Φ Δ) (fun i _ =>
      let d := splitDeltaEnv sp i.2
      let y := evalExpr i.1 d.1 x
      (i.1,DeltaEnv.cons (e := ⟨b,g,sec⟩) (mkEntryVal (ty := b) (sec := sec) g y.1)
        (DeltaEnv.cons (e := ⟨c,h,sec⟩) (mkEntryVal (ty := c) (sec := sec) h y.2) d.2)))
      (compile k pcSec)
  | .readReg id g _ k => fun pcSec =>
    substitute (I := Inputs Φ Δ) (fun i s =>
      (i.1,DeltaEnv.cons (e := ⟨.word 64,g,.pub⟩) (mkEntryVal (ty := .word 64) (sec := .pub) g (s.regs id)) i.2))
      (compile k pcSec)
  | .readPc g _ k => fun pcSec =>
    substitute (I := Inputs Φ Δ) (fun i s =>
      (i.1,DeltaEnv.cons (e := ⟨.addr,g,.pub⟩) (mkEntryVal (ty := .addr) (sec := .pub) g s.pc) i.2))
      (compile k pcSec)
  | .specCapCheck bank rights sp c k => fun pcSec =>
    gate (I := Inputs Φ Δ) (fun i =>
      let cv := evalExpr i.1 (splitDeltaEnv sp i.2).1 c
      cv.bankId == bank && decide (u8And cv.rightsBits rights = rights))
      (fun i => (i.1,(splitDeltaEnv sp i.2).2)) (compile k pcSec)
  | .caseSum (a₁ := a₁) (a₂ := a₂) (secP := sec) g₁ g₂ _ _ sp x left right => fun pcSec =>
    Recipe.transport (routeSum (I := Inputs Φ Δ) (fun i =>
      let d := splitDeltaEnv sp i.2
      match evalExpr i.1 d.1 x with
      | .inl v => .inl (i.1,DeltaEnv.cons (e := ⟨a₁,g₁,sec⟩)
          (mkEntryVal (ty := a₁) (sec := sec) g₁ v) d.2)
      | .inr v => .inr (i.1,DeltaEnv.cons (e := ⟨a₂,g₂,sec⟩)
          (mkEntryVal (ty := a₂) (sec := sec) g₂ v) d.2))
      { StepObs.empty with secretDepBranch := (sec == .hid) } (compile left (pcSec.join sec)) (compile right (pcSec.join sec))) (by
        intro i s
        dsimp only [runTerm]
        rw [evalSem]
        cases splitDeltaEnv sp i.2 with
        | mk d₁ d₂ =>
          dsimp only
          cases evalExpr i.1 d₁ x <;> rfl)

  | .gammaMux (secCond := sec) sp x y z => fun pcSec =>
    branch (I := Inputs Φ Δ) (fun i => evalExpr i.1 (splitDeltaEnv sp i.2).1 x)
      (fun i => (i.1,(splitDeltaEnv sp i.2).2))
      { StepObs.empty with secretDepBranch := (sec == .hid) }
      (compile y (pcSec.join sec)) (compile z (pcSec.join sec))
  | .memLoad space width g _ sp addr k => fun pcSec =>
    let atAddr := fun i : Inputs Φ Δ => evalExpr i.1 (splitDeltaEnv sp i.2).1 addr
    advance (I := Inputs Φ Δ) .load .outOfMeter (fun _ s => s.meter == 0)
      (fun i w => CanRead w space (atAddr i) width) (fun _ _ w => w)
      (fun i s => (i.1,DeltaEnv.cons (e := ⟨.word 64,g,.pub⟩)
        (mkEntryVal (ty := .word 64) (sec := .pub) g (width.maskWord64 (s.mem space (atAddr i))))
        (splitDeltaEnv sp i.2).2))
      (fun _ s => { s with meter := s.meter - 1 })
      (fun i _ => { StepObs.empty with memAccesses := [⟨space,atAddr i,width.byteCount,false⟩] })
      (compile k pcSec)
  | .memStore space width av sp addr val k => fun pcSec =>
    let d := fun i : Inputs Φ Δ => splitDeltaEnv av (splitDeltaEnv sp i.2).1
    let atAddr := fun i : Inputs Φ Δ => evalExpr i.1 (d i).1 addr
    advance (I := Inputs Φ Δ) .store .outOfMeter (fun _ s => s.meter == 0)
      (fun i w => CanWrite w space (atAddr i) width pcSec .pub)
      (fun i _ => storeOwn space (atAddr i) (width.maskWord64 (evalExpr i.1 (d i).2 val)))
      (fun i _ => (i.1,(splitDeltaEnv sp i.2).2))
      (fun i s => { s with meter := s.meter - 1, mem := (fun spc a =>
        if spc == space && decide (a.toNat = BitVec.toNat (atAddr i)) then width.maskWord64 (evalExpr i.1 (d i).2 val)
        else s.mem spc a) })
      (fun i _ => { StepObs.empty with memAccesses := [⟨space,atAddr i,width.byteCount,true⟩] })
      (compile k pcSec)
  | .parCommit sp₁ sp₂ regs pc _ k => fun pcSec =>
    let d := fun i : Inputs Φ Δ => splitDeltaEnv sp₁ (splitDeltaEnv sp₂ i.2).1
    let next : Inputs Φ Δ → MachineState → BitVec 64 × List (BitVec 64) := fun i s =>
      match pc with
      | none => (s.pc,[])
      | some x =>
        let t := evalExpr i.1 (d i).2 x
        (t,[t])
    Recipe.transport (advance (I := Inputs Φ Δ) .commit .duplicateWrite (fun _ _ => !(listNodupNat (regWriteIds regs)))
      (fun _ _ => True) (fun _ _ w => w)
      (fun i _ => (i.1,(splitDeltaEnv sp₂ i.2).2))
      (fun i s => { s with
        regs := applyRegUpdates s.regs (evalRegWriteBatch i.1 (d i).1 regs)
        pc := (next i s).1 })
      (fun i s => { StepObs.empty with pcTrace := (next i s).2 }) (compile k pcSec)) (by
        intro i s
        cases pc <;> rfl)
  | .thetaLoop (a := x) (b := y) (phaseStride := stride) fuel sp seed step exit => fun pcSec =>
    -- A hidden decision can influence the next accumulator or the exit
    -- payload, even if the syntactic sum is labelled public.
    let loopPc := if step.isIfcSafe then pcSec.join l else .hid
    { next := fun env s w =>
        loopNext (compile step loopPc) (compile exit loopPc)
          (fun b => (env.1,.cons (mkEntryVal (ty := x) (sec := l) .lin b) .nil))
          (fun v => (env.1,.cons (mkEntryVal (ty := y) (sec := l) .lin v)
            (splitDeltaEnv sp env.2).2))
          stride s.phaseOffset fuel 0 (evalExpr env.1 (splitDeltaEnv sp env.2).1 seed) s w
      vcs := single .loop fun q =>
        Reserved step fuel q.s.phaseOffset ∧
        checkedLoop (compile step loopPc) (compile exit loopPc)
          (fun b => (q.env.1,.cons (mkEntryVal (ty := x) (sec := l) .lin b) .nil))
          (fun v => (q.env.1,.cons (mkEntryVal (ty := y) (sec := l) .lin v)
            (splitDeltaEnv sp q.env.2).2))
          stride fuel (evalExpr q.env.1 (splitDeltaEnv sp q.env.2).1 seed) q.s q.own q.Q
      sound := by
        intro q h
        have cond := holds_single.mp h
        have checked := checkedLoop_sound cond.2
        exact localWP_thetaLoop_universal q.env.1 q.env.2 fuel sp seed step exit checked }
  | .bridgeCut (secB := sec) r₁ r₂ g₁ g₂ _ _ sp bits k => fun pcSec =>
    substitute (I := Inputs Φ Δ) (fun i _ =>
      let d := splitDeltaEnv sp i.2
      let x := evalExpr i.1 d.1 bits
      (i.1,DeltaEnv.cons (e := ⟨.alg r₁,g₁,sec⟩)
        (mkEntryVal (ty := .alg r₁) (sec := sec) g₁ (embedBitVec S r₁ x))
        (DeltaEnv.cons (e := ⟨.alg r₂,g₂,sec⟩)
          (mkEntryVal (ty := .alg r₂) (sec := sec) g₂ (embedBitVec S r₂ x)) d.2))) (compile k pcSec)
  | .shiftCommit (a := b) (secA := sec) holder tag g _ sp x k => fun pcSec =>
    let localEvent := sec == .pub && holder == .localProver
    let val := fun i : Inputs Φ Δ => evalExpr i.1 (splitDeltaEnv sp i.2).1 x
    let words := fun (i : Inputs Φ Δ) (s : MachineState) =>
      if localEvent then tag :: UInt64.ofNat (p + s.phaseOffset) :: b.encodeWords (val i)
      else s.blindCommit tag (p + s.phaseOffset) holder (b.encodeWords (val i)) (s.padTape s.blindNonce)
    effect (I := Inputs Φ Δ) (if localEvent then fun _ _ => True else PadReady)
      (fun _ s w => if localEvent then w else retirePad s w) (fun i s =>
      (i.1,DeltaEnv.cons (e := ⟨.downPos b,g,sec⟩)
        (mkEntryVal (ty := .downPos b) (sec := sec) g
          (CommittedCell.mk (val i) (p + s.phaseOffset))) (splitDeltaEnv sp i.2).2))
      (fun i s => if localEvent then { s with transcript := s.transcript ++ words i s }
        else { s with transcript := s.transcript ++ words i s, blindNonce := s.blindNonce + 1 })
      (fun i s => { StepObs.empty with transcriptCount := (words i s).length }) (compile k pcSec)
  | .squeezeChallenge regime _ _ k => fun pcSec =>
    let ws := fun s : MachineState =>
      squeezeWords s.sponge s.transcript s.squeezeCursor (S.challengeWords regime)
    effect (I := Inputs Φ Δ) (fun _ _ => True) (fun _ _ w => w) (fun i s =>
      (PhiEnv.cons (ty := .alg regime) (sec := .pub)
        (S.decodeChallengeWords regime (ws s)) i.1,i.2))
      (fun _ s => { s with
        transcript := s.transcript ++ (squeezeDomainMarker s.squeezeCursor :: ws s)
        squeezeCursor := s.squeezeCursor + S.challengeWords regime })
      (fun _ s => { StepObs.empty with transcriptCount := 1 + (ws s).length }) (compile k pcSec)
  | .parkCut slot gen tag _ expected words _ x => fun _ =>
    withSlot (I := Inputs Φ Δ) true (fun _ => slot) (fun _ => gen)
      (pureResult (I := Inputs Φ Δ) (fun i => PendingCutVal.mk slot gen (evalExpr i.1 i.2 x) tag expected words none))
  | .fillCut (posA := a₁) (negB := a₂) g₁ g₂ _ _ sp₁ sp₂ half plug k => fun pcSec =>
    let d := fun i : Inputs Φ Δ => splitDeltaEnv sp₂ (splitDeltaEnv sp₁ i.2).2
    let ticket := fun i : Inputs Φ Δ => evalExpr i.1 (splitDeltaEnv sp₁ i.2).1 half
    let supplied := fun i : Inputs Φ Δ => evalExpr i.1 (d i).1 plug
    gate (I := Inputs Φ Δ) (reason := .cutDemandMismatch)
        (fun i => (ticket i).satisfiesDemand (posA := a₁) (negB := a₂) (supplied i))
        id (withSlot false (fun i => (ticket i).slotIdx) (fun i => (ticket i).gen)
        (substitute (I := Inputs Φ Δ) (fun i _ =>
          (i.1,DeltaEnv.cons (e := ⟨a₁,g₁,l⟩)
            (mkEntryVal (ty := a₁) (sec := l) g₁ (ticket i).payload)
            (DeltaEnv.cons (e := ⟨a₂,g₂,l⟩) (mkEntryVal (ty := a₂) (sec := l) g₂ (supplied i))
              (d i).2))) (compile k (pcSec.join l))))

/-- Authorization is a necessary clause of every executing store, even
when the postcondition ignores the result and the whole heap. -/
theorem compiled_store_permission {D₁ D₂ D₁₂ D₃ : List (BindEntry S)}
    {sp : Nat} {width : ByteWidth} {av : SplitCtx D₁ D₂ D₁₂} {rest : SplitCtx D₁₂ D₃ Δ}
    {addr : Expr S Φ D₁ .addr .pub} {v : Expr S Φ D₂ (.word 64) .pub}
    {k : Term S Φ D₃ p n a l} {pc : SecrecyLabel} {q : Request (Inputs Φ Δ) a.denote}
    (meter : q.s.meter ≠ 0)
    (ok : Holds (compile (.memStore sp width av rest addr v k) pc).vcs q) :
    CanWrite q.own sp (evalExpr q.env.1 (splitDeltaEnv av (splitDeltaEnv rest q.env.2).1).1 addr)
      width pc .pub := by
  rw [compile] at ok
  exact (holds_single.mp (holds_append.mp (holds_append.mp ok).1).2
    (fun e => meter (beq_iff_eq.mp e))).1

/-- One exact-key write, including a masked subword, with no implicit
read-modify-write of the old high bytes. -/
@[expose] def writeWord (space : Nat) (a v : BitVec 64) (width : ByteWidth) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  .memStore space width .nil .nil (.litAddr a .nil) (.litWord v .nil)
    (.ret (Nat.le_refl _) (.litUnit .nil))

@[expose] def writtenState (s : MachineState) (space : Nat) (a value : BitVec 64) :=
  { s with meter := s.meter - 1
           mem := fun i b => if i == space && decide (b.toNat = a.toNat) then value else s.mem i b }

theorem anchoredCell_store_new_value_wp (s : MachineState) (space : Nat)
    (a v : BitVec 64) (width : ByteWidth) (w : UmemView) (old : ByteArray)
    (owned : focus (wordPath space a) w = .exclLeaf (.anchoredCell old))
    (aligned : alignedWord a = true) (meter : s.meter ≠ 0)
    (changed : bytesLE (width.maskWord64 v) ≠ old) :
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st (writeWord space a v width))
      (fun o obs w' => o = .ok () (writtenState s space a (width.maskWord64 v)) ∧
        obs = { StepObs.empty with memAccesses := [⟨space,a,width.byteCount,true⟩] } ∧
        focus (wordPath space a) w' = .exclLeaf (.anchoredCell (bytesLE (width.maskWord64 v))) ∧
        w' ≠ w) s w := by
  apply (compile (writeWord space a v width)).sound ⟨(.nil,.nil),s,w,_⟩
  simp only [writeWord, compile, advance, pureResult, holds_append, holds_guard, holds_single]
  have hn : (s.meter == 0) ≠ true := fun e => meter (beq_iff_eq.mp e)
  have perm : CanWrite w space a width :=
    ⟨⟨aligned, by cases width <;> decide, rfl⟩, .inr ⟨_,owned⟩⟩
  let val := width.maskWord64 v
  let t := writtenState s space a val
  have atKey : t.mem space a = val := by simp [t,writtenState]
  refine ⟨⟨fun e => (hn e).elim,fun _ => ⟨perm,?_⟩⟩,fun _ => ⟨rfl,rfl,?_⟩⟩
  · change Evolves s t w (storeOwn space a val w)
    have h := store_evolves (s := s) (t := t) perm (by
      intro i b
      by_cases key : i = space ∧ b = a
      · exact .inl key
      · right
        simp only [t,writtenState,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,BitVec.toNat_inj,key,↓reduceIte]) rfl rfl
    rw [atKey] at h
    exact h
  · change focus (wordPath space a) (storeOwn space a val w) = _ ∧ storeOwn space a val w ≠ w
    simp only [storeOwn,owned]
    refine ⟨focus_replace owned _,?_⟩
    intro e
    have h := focus_replace owned (.anchoredCell (bytesLE val))
    rw [e,owned] at h
    exact changed (ExclKind.anchoredCell.inj (UmemView.exclLeaf.inj h.symm))

/-- Inhabited precondition and an actual change of the anchored bytes. -/
theorem anchored_store_live :
    let w := singleton (wordPath 0 8) (.anchoredCell (bytesLE 50))
    concreteUmemHeapModel.realizes ipcInitial w ∧
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st (writeWord 0 8 42 .b8))
      (fun o obs w' => o = .ok () (writtenState ipcInitial 0 8 42) ∧
        obs = { StepObs.empty with memAccesses := [⟨0,8,8,true⟩] } ∧
        focus (wordPath 0 8) w' = .exclLeaf (.anchoredCell (bytesLE 42)) ∧ w' ≠ w)
      ipcInitial w :=
  ⟨realizes_singleton (.exactWord 0 8 rfl),
    anchoredCell_store_new_value_wp _ _ _ _ .b8 _ _ (focus_singleton _ _) rfl (by decide)
      (by intro e; have h := congrArg (fun d : ByteArray => d.data[0]?) e
          change some (42 : UInt8) = some 50 at h
          contradiction)⟩

/-- Close open clauses using the independently declared contract. -/
@[expose] def emit (j : Scope S) (t : Body j) (c : Contract concreteUmemHeapModel j) :
    List SpatialVC :=
  pull (fun p _ => ∀ φ δ s w, c.pre φ δ s w → p ⟨(φ,δ),s,w,c.post φ δ s w⟩) (compile t).vcs

theorem emit_valid {j : Scope S} {t : Body j} {c : Contract concreteUmemHeapModel j} :
    (∀ v ∈ emit j t c, checkSpatialVC v) ↔
      ∀ φ δ s w, c.pre φ δ s w → Holds (compile t).vcs ⟨(φ,δ),s,w,c.post φ δ s w⟩ := by
  change Holds (emit j t c) () ↔ _
  rw [emit, holds_pull]
  exact ⟨fun h φ δ s w hp v hv => h v hv φ δ s w hp,
    fun h v hv φ δ s w hp => h φ δ s w hp v hv⟩

theorem vcgen_sound (j : Scope S) (t : Body j) (c : Contract concreteUmemHeapModel j)
    (h : ∀ v ∈ emit j t c, checkSpatialVC v) :
    ∀ φ δ s w, c.pre φ δ s w →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st t) (c.post φ δ s w) s w :=
  fun φ δ s w hp => (compile t).sound ⟨(φ,δ),s,w,c.post φ δ s w⟩ ((emit_valid.mp h) φ δ s w hp)

@[expose] def spatialVCGen : VCGen stdAlgSig concreteUmemHeapModel SpatialVC checkSpatialVC :=
  ⟨emit,vcgen_sound⟩
theorem holds_subst {xs : Rules J} {next : I → J} {i : I} :
    Holds (pull (fun p q => p (next q)) xs) i ↔ Holds xs (next i) := by
  rw [holds_pull]
  rfl

theorem holds_tail {after : Request I B → UmemView} {xs : Rules (Request J B)} {e : I → A → J} {q : Request I B} :
    Holds (pull (fun p q => tailObligation r e (after q) p q) xs) q ↔
      tailObligation r e (after q) (Holds xs) q := by
  rw [holds_pull]
  simp only [tailObligation]
  cases (r q.env q.s).1
  · rfl
  · simp only [implies_true]


/-- Exact join semantics. Check the head once, then either bypass the
tail after a trap or check it against the returned value, state and trace. -/
theorem bindAt_iff {v : Run J B} (e : I → A → J)
    (head : Recipe I A r) (tail : Recipe J B v) (q : Request I B) :
    Holds (bindAt e head tail).vcs q ↔
      Holds head.vcs ⟨q.env,q.s,q.own,joinPost q (head.next q.env q.s q.own)⟩ ∧
      tailObligation r e (head.next q.env q.s q.own) (Holds tail.vcs) q := by
  rw [bindAt, holds_append, holds_subst, holds_tail]

/-- Every valid contract has a physically backed execution, including its
final frame, observation and all resources promised by its postcondition. -/
theorem VCGen.live_execution {H : HeapModel} {VC : Type} {Valid : VC → Prop}
    (gen : VCGen S H VC Valid) (j : Scope S) (t : Body j) (c : Contract H j)
    (checked : ∀ v ∈ gen.emit j t c, Valid v) :
    ∃ φ δ s w f z, c.pre φ δ s w ∧ f ≠ .hole ∧ viewOp w f = some z ∧ H.realizes s z ∧
      let run := evalSem φ δ s t
      ∃ w' z', viewOp w' f = some z' ∧ H.realizes (resultState run.1) z' ∧
        H.intact f s (resultState run.1) ∧ c.post φ δ s w run.1 run.2 w' := by
  obtain ⟨φ,δ,s,w,f,z,hp,ne,split,hr⟩ := c.live
  exact ⟨φ,δ,s,w,f,z,hp,ne,split,hr,gen.sound j t c checked φ δ s w hp f z split hr⟩

/-- Replay a two-iteration back edge using generated step and exit clauses. -/
theorem spin_checked :
    checkedLoop (A := Unit) (B := Unit) (C := Unit)
      (compile spinStep) (compile (spinExit 2))
      (fun a => (.nil,.cons a .nil)) (fun b => (.nil,.cons b .nil))
      3 2 () ipcInitial (ipcOwn 0) (exhausted ipcInitial (ipcOwn 0)) := by
  refine ⟨fun _ _ st u => st.mem = ipcInitial.mem ∧ u = ipcOwn 0,
    fun _ _ _ _ => exhausted ipcInitial (ipcOwn 0),
    ⟨rfl,rfl⟩, fun _ _ _ h => h, ?_, ?_⟩
  · intro _ st u h
    exact ⟨_,rfl,rfl,h.1,rfl,h.2⟩
  · intro i _ a st u h
    simp only [spinStep, compile, pureResult]
    intro c hc
    cases List.mem_singleton.mp hc
    refine ⟨⟨h.1,h.2⟩,?_⟩
    rintro o more x ⟨t,rfl,ht,hm,rfl,rfl⟩
    exact ⟨t,rfl,ht,hm,rfl,rfl⟩

/-- A body that reads the frame at 16 cannot pass even a postcondition
that discards its answer. Failure occurs at the very first iteration. -/
@[expose] def frameReadStep :
    Term stdAlgSig [] [⟨.unit,.lin,.pub⟩] 0 3 (.sum .unit .unit) .pub :=
  .memLoad 0 .b8 .omega (by decide)
    (.cons (g₁ := .zero) (g₂ := .lin) (by decide) rfl .nil)
    (.litAddr 16 (.cons rfl .nil))
    (.ret (by decide) (.inl (.deltaVar (.there rfl (.here rfl rfl .nil)))))

theorem loop_frame_read_refuted (Q : Post Unit) :
    ¬ checkedLoop (A := Unit) (B := Unit) (C := Unit)
      (compile frameReadStep) (compile (spinExit 2))
      (fun a => (.nil,.cons a .nil)) (fun b => (.nil,.cons b .nil))
      3 2 () ipcInitial (ipcOwn 0) Q := by
  rintro ⟨_,_,start,_,_,step⟩
  have h := step 0 (by decide) _ _ _ start
  simp only [frameReadStep, compile, advance, single, List.cons_append, List.nil_append] at h
  have perm := h _ (.tail _ (.head _))
  have bad : CanRead (ipcOwn 0) 0 16 .b8 := (perm (by change false ≠ true; decide)).1
  rcases bad.2 with ⟨_,h | ⟨_,h⟩⟩ | ⟨_,_,_,h⟩ <;> cases h

theorem holds_return :
    Holds (compile spinStep).vcs
      ⟨(.nil,.cons () .nil),ipcInitial,ipcOwn 0,
        fun o obs w => o = .ok (.inl ()) ipcInitial ∧ obs = .empty ∧ w = ipcOwn 0⟩ := by
  intro c hc
  cases List.mem_singleton.mp hc
  exact ⟨rfl,rfl,rfl⟩


/-- Eliminate the phase obligation from an actual checked loop at its
entry state. This needs no hypothesis about the accumulator or branch. -/
theorem compiled_phase_noncollision {Δ₁ Δ₂ : List (BindEntry S)}
    {x y : Ty S} {stride fuel : Nat} (sp : SplitCtx Δ₁ Δ₂ Δ) (seed : Expr S Φ Δ₁ x l)
    (step : Term S Φ [⟨x,.lin,l⟩] p (p+stride) (.sum x y) l)
    (exit : Term S Φ (⟨y,.lin,l⟩ :: Δ₂) (p+fuel*stride) n a l)
    (q : Request (Inputs Φ Δ) a.denote)
    (ok : Holds (compile (.thetaLoop fuel sp seed step exit)).vcs q)
    {i j m k : Nat} (st₁ st₂ : MachineState)
    (earlier : i < j) (bound : j < fuel)
    (first : Aurora.Meta.ContextualDeLaM.foldBoxTerm (phaseSites S) step m)
    (second : Aurora.Meta.ContextualDeLaM.foldBoxTerm (phaseSites S) step k) :
    let u := m + (rebase stride q.s.phaseOffset i st₁).phaseOffset
    let v := k + (rebase stride q.s.phaseOffset j st₂).phaseOffset
    0 < stride ∧ u < v ∧ UInt64.ofNat u ≠ UInt64.ofNat v := by
  rw [compile] at ok
  have checks := holds_single.mp ok
  exact thetaLoop_phase_noncollision st₁ st₂ checks.1 earlier bound first second

end Aurora.Core.Spatial
