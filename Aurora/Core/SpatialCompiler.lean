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
    let body := compile step loopPc
    let leave := compile exit loopPc
    { next := fun env s w =>
        loopNext body leave
          (fun b => (env.1,.cons (mkEntryVal (ty := x) (sec := l) .lin b) .nil))
          (fun v => (env.1,.cons (mkEntryVal (ty := y) (sec := l) .lin v)
            (splitDeltaEnv sp env.2).2))
          stride s.phaseOffset fuel 0 (evalExpr env.1 (splitDeltaEnv sp env.2).1 seed) s w
      vcs := single .loop fun q =>
        Reserved step fuel q.s.phaseOffset ∧
        checkedLoop body leave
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

/-- This closed continuation never branches on the loaded word or returns
it. The ordinary compiler still rejects arbitrary public loads in this
region. Only this load-to-store sequence has a hidden transfer rule. -/
@[expose] def privateCopy (src dst : BitVec 64) : Term stdAlgSig [] [] 0 0 .unit .pub :=
  .memLoad privSpace .b8 .lin ⟨by decide,by decide⟩ .nil (.litAddr src .nil)
    (.memStore privSpace .b8
      (.cons (ty := .word 64) (sec := .pub) (g := .lin) (g₁ := .zero) (g₂ := .lin) (by decide) rfl .nil)
      (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
      (.litAddr dst (.cons rfl .nil)) (.deltaVar (.here rfl rfl .nil))
      (.ret (Nat.le_refl _) (.litUnit (.cons rfl .nil))))

/-- The only consumer of the intermediate value is a hidden store.
The two advances track the two meter checks independently. -/
@[expose] def privateTransfer (src dst : BitVec 64) : Compiled (privateCopy src dst) :=
  advance (I := Inputs (S := stdAlgSig) [] []) .load .outOfMeter
    (fun _ s => s.meter == 0) (fun _ w => CanRead w privSpace src .b8 .hid)
    (fun _ _ w => w) (fun _ s => s.mem privSpace src)
    (fun _ s => {s with meter := s.meter - 1})
    (fun _ _ => { StepObs.empty with memAccesses := [⟨privSpace,src,8,false⟩] })
    (advance (I := BitVec 64) .store .outOfMeter
      (fun _ s => s.meter == 0) (fun _ w => CanWrite w privSpace dst .b8 .hid .hid)
      (fun v _ => storeOwn privSpace dst v) (fun _ _ => ())
      (fun v s => writtenState s privSpace dst v)
      (fun _ _ => { StepObs.empty with memAccesses := [⟨privSpace,dst,8,true⟩] })
      (pureResult (fun _ : Unit => ())))

@[expose] def privateCopyPost (src dst : BitVec 64) (s : MachineState) (w : UmemView) :
    Post Unit := fun out obs u =>
  let v := s.mem privSpace src
  let t := writtenState {s with meter := s.meter - 1} privSpace dst v
  out = .ok () t ∧ t.mem privSpace dst = v ∧
    obs = { StepObs.empty with memAccesses := [⟨privSpace,src,8,false⟩,⟨privSpace,dst,8,true⟩] } ∧
    u = storeOwn privSpace dst v w

theorem private_copy_wp (src dst : BitVec 64) (s : MachineState) (w : UmemView)
    (read : CanRead w privSpace src .b8 .hid) (write : CanWrite w privSpace dst .b8 .hid .hid)
    (meter : 2 ≤ s.meter) :
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st (privateCopy src dst))
      (privateCopyPost src dst s w) s w := by
  refine (privateTransfer src dst).sound ⟨(.nil,.nil),s,w,privateCopyPost src dst s w⟩ ?_
  change Holds (I := Request (Inputs (S := stdAlgSig) [] []) Unit)
    (privateTransfer src dst).vcs ⟨(.nil,.nil),s,w,privateCopyPost src dst s w⟩
  simp only [privateTransfer,advance,pureResult,holds_append,holds_single,holds_guard]
  have h₁ : (s.meter == 0) ≠ true := fun h => by have := beq_iff_eq.mp h; omega
  have h₂ : ((s.meter - 1) == 0) ≠ true := fun h => by have := beq_iff_eq.mp h; omega
  let m := {s with meter := s.meter - 1}
  let v := s.mem privSpace src
  let t := writtenState m privSpace dst v
  have put : t.mem privSpace dst = v := by simp only [t,writtenState,beq_self_eq_true,
    decide_true,Bool.and_self,↓reduceIte]
  refine ⟨⟨fun e => (h₁ e).elim,fun _ => ⟨read,unchanged_heap (t := m) w rfl rfl rfl⟩⟩,
    fun _ => ⟨⟨fun e => (h₂ e).elim,fun _ => ⟨write,?_⟩⟩,fun _ => ⟨rfl,put,rfl,rfl⟩⟩⟩
  have step := store_evolves (s := m) (t := t) write (by
    intro i a
    by_cases key : i = privSpace ∧ a = dst
    · exact .inl key
    · right
      simp only [t,writtenState,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        BitVec.toNat_inj,key,↓reduceIte]) rfl rfl
  rw [put] at step
  exact step

/-- Two distinct cells, a real heap, and both forbidden label crossings. -/
theorem private_copy_live :
    let run := evalSem .nil .nil ipcInitial (privateCopy 0 8)
    (∃ u, concreteUmemHeapModel.realizes (resultState run.1) u ∧
      privateCopyPost 0 8 ipcInitial privateOwn run.1 run.2 u) ∧
    ¬ CanRead privateOwn privSpace 0 .b8 ∧ ¬ CanWrite privateOwn 0 8 .b8 .pub .hid := by
  obtain ⟨u,z,split,real,_,post⟩ := private_copy_wp 0 8 ipcInitial privateOwn
    private_permissions.1 private_permissions.2 (by decide)
    .hole _ (viewOp_hole_right _) (private_realized _)
  rw [viewOp_hole_right] at split
  cases split
  exact ⟨⟨u,real,post⟩,(private_copy_boundaries _ _).1,(private_copy_boundaries _ _).2⟩

@[expose] def privateCopyCheck : Bool :=
  match evalSem .nil .nil ipcInitial (privateCopy 0 8) with
  | (.ok () t,obs) =>
    t.mem privSpace 8 == 42 && t.mem 0 8 == 50 && t.meter == 0 &&
    decide (obs = { StepObs.empty with memAccesses :=
      [⟨privSpace,0,8,false⟩,⟨privSpace,8,8,true⟩] }) &&
    decide (guardedExclAt (wordPath privSpace 8) privateOwn = some (.rwTwistPage 0)) &&
    decide (regionSec privSpace = .hid)
  | _ => false

variable {F : UmemView → Prop}

/-- Close open clauses using the independently declared contract.
Enumeration is executable. Each claim still requires a Lean proof. -/
@[expose] def emit (j : Scope S) (t : Body j) (c : Contract concreteUmemHeapModel j F) :
    List SpatialVC :=
  pull (fun p _ => ∀ φ δ s w, c.pre φ δ s w → p ⟨(φ,δ),s,w,c.post φ δ s w⟩) (compile t).vcs

theorem emit_valid {j : Scope S} {t : Body j} {c : Contract concreteUmemHeapModel j F} :
    (∀ v ∈ emit j t c, SpatialVC.HoldsProp v) ↔
      ∀ φ δ s w, c.pre φ δ s w → Holds (compile t).vcs ⟨(φ,δ),s,w,c.post φ δ s w⟩ := by
  change Holds (emit j t c) () ↔ _
  rw [emit, holds_pull]
  exact ⟨fun h φ δ s w hp v hv => h v hv φ δ s w hp,
    fun h v hv φ δ s w hp => h φ δ s w hp v hv⟩

theorem vcgen_sound (j : Scope S) (t : Body j) (c : Contract concreteUmemHeapModel j F)
    (h : ∀ v ∈ emit j t c, SpatialVC.HoldsProp v) :
    ∀ φ δ s w, c.pre φ δ s w →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st t) (c.post φ δ s w) s w :=
  fun φ δ s w hp => (compile t).sound ⟨(φ,δ),s,w,c.post φ δ s w⟩ ((emit_valid.mp h) φ δ s w hp)

@[expose] def spatialClauseSplitter : VCGen stdAlgSig concreteUmemHeapModel SpatialVC SpatialVC.HoldsProp :=
  ⟨fun {_} => emit,fun {_} => vcgen_sound⟩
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
    (gen : VCGen S H VC Valid) (j : Scope S) (t : Body j) (c : Contract H j F)
    (checked : ∀ v ∈ gen.emit j t c, Valid v) :
    ∃ φ δ s w f z, c.pre φ δ s w ∧ F f ∧ viewOp w f = some z ∧ H.realizes s z ∧
      let run := evalSem φ δ s t
      ∃ w' z', viewOp w' f = some z' ∧ H.realizes (resultState run.1) z' ∧
        H.intact f s (resultState run.1) ∧ c.post φ δ s w run.1 run.2 w' := by
  obtain ⟨φ,δ,s,w,f,z,hp,ne,split,hr⟩ := c.live
  exact ⟨φ,δ,s,w,f,z,hp,ne,split,hr,gen.sound j t c checked φ δ s w hp f z split hr⟩

/-- Extract the post-state of this particular closed execution, eliminating
both the existential input and the empty frame. -/
theorem realized_execution (j : Scope stdAlgSig) (t : Body j)
    (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (s : MachineState) (w : UmemView)
    (real : concreteUmemHeapModel.realizes s w) (Q : Post j.result.denote)
    (ok : Holds (compile t).vcs ⟨(φ,δ),s,w,Q⟩) :
    let out := evalSem φ δ s t
    ∃ u, concreteUmemHeapModel.realizes (resultState out.1) u ∧ Q out.1 out.2 u := by
  let c := Contract.ofRealizedInit j φ δ s w real Q
  have checked : ∀ v ∈ emit j t c, SpatialVC.HoldsProp v := by
    apply emit_valid.mpr
    rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    exact ok
  obtain ⟨ψ,ε,b,x,f,z,pre,frame,_,_,u,y,split,hr,_,post⟩ :=
    spatialClauseSplitter.live_execution j t c checked
  change ψ = φ ∧ ε = δ ∧ b = s ∧ x = w at pre
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pre
  change f = .hole at frame
  rw [frame,viewOp_hole_right] at split
  cases split
  exact ⟨u,hr,post⟩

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

namespace Aurora.Core.Spatial
open Syntax Umem

/-- One metered store followed by absorption of its public value.
The site is statically at phase zero in each copy of the loop body. -/
@[expose] def counterUpdate (s : MachineState) (addr value : BitVec 64) : MachineState :=
  { writtenState s 0 addr value with
    transcript := s.transcript ++ [17,UInt64.ofNat (0 + s.phaseOffset),UInt64.ofNat value.toNat] }

private theorem counter_arm_checked (s : MachineState) (w : UmemView)
    (addr value : BitVec 64) (last : Bool)
    (aligned : alignedWord addr = true)
    (owned : focus (wordPath 0 addr) w = .exclLeaf (.rwTwistPage 0))
    (meter : 0 < s.meter) (P : Post (Sum Bool Unit))
    (post : P (.ok (if last then .inr () else .inl true) (counterUpdate s addr value))
      (counterObs addr) w) :
    Holds (compile (counterArm addr value last)).vcs ⟨(.nil,.cons () .nil),s,w,P⟩ := by
  simp only [counterArm,compile,advance,effect,pureResult,holds_append,holds_guard,
    holds_single,holds_subst]
  have hn : (s.meter == 0) ≠ true := fun he => (Nat.ne_of_gt meter) (beq_iff_eq.mp he)
  have perm : CanWrite w 0 addr .b8 := ⟨⟨aligned,by decide,rfl⟩,.inl owned⟩
  have same : storeOwn 0 addr value w = w := by rw [storeOwn,owned]
  refine ⟨⟨fun h => (hn h).elim,fun _ => ⟨perm,?_⟩⟩,fun _ => ⟨⟨True.intro,?_⟩,?_⟩⟩
  · change Evolves s (writtenState s 0 addr value) w (storeOwn 0 addr value w)
    rw [same]
    intro f z split real
    refine ⟨z,split,mutable_update owned split real ?_ rfl rfl⟩
    intro i b
    by_cases key : i = 0 ∧ b = addr
    · exact .inl key
    · right
      simp only [writtenState,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        BitVec.toNat_inj,key,↓reduceIte]
  · exact unchanged_heap (s := writtenState s 0 addr value) (t := counterUpdate s addr value)
      (storeOwn 0 addr value w) rfl rfl rfl
  · cases last <;>
      change P _ (counterObs addr) (storeOwn 0 addr value w) <;>
      rw [same] <;> exact post

private theorem counter_step_checked (s : MachineState) (w : UmemView)
    (addr value : BitVec 64) (last : Bool)
    (aligned : alignedWord addr = true)
    (owned : focus (wordPath 0 addr) w = .exclLeaf (.rwTwistPage 0))
    (meter : 0 < s.meter) (P : Post (Sum Bool Unit))
    (post : P (.ok (if last then .inr () else .inl true)
      (counterUpdate s addr (if last then value + 1 else value))) (counterObs addr) w) :
    Holds (compile (counterStep addr value)).vcs ⟨(.nil,.cons last .nil),s,w,P⟩ := by
  rw [counterStep,compile]
  simp only [branch,holds_append,holds_guard]
  constructor
  · intro yes
    change last = true at yes
    subst last
    exact counter_arm_checked s w addr (value + 1) true aligned owned meter
      (fun o obs => P o (StepObs.empty.append obs)) post
  · intro no
    change last ≠ true at no
    cases last
    · exact counter_arm_checked s w addr value false aligned owned meter
        (fun o obs => P o (StepObs.empty.append obs)) post
    · exact (no rfl).elim

/-- Both writes, all six absorbed words, and the restored caller phase
are fixed by the postcondition, including arbitrary initial transcripts. -/
@[expose] def counterPost (s : MachineState) (w : UmemView) (addr value : BitVec 64) :
    Post Unit := fun o obs w' =>
  let t := counterUpdate s addr value
  let u := counterUpdate (rebase 3 s.phaseOffset 1 t) addr (value + 1)
  o = .ok () (restore 3 s.phaseOffset u) ∧
    obs = (counterObs addr).append (counterObs addr) ∧ w' = w

theorem counter_loop_checked (s : MachineState) (w : UmemView) (addr value : BitVec 64)
    (aligned : alignedWord addr = true)
    (owned : focus (wordPath 0 addr) w = .exclLeaf (.rwTwistPage 0))
    (meter : 2 ≤ s.meter) (fit : s.phaseOffset + 6 ≤ 2^64) :
    Holds (compile (counterLoop addr value)).vcs
      ⟨(.nil,.nil),s,w,counterPost s w addr value⟩ := by
  rw [counterLoop,compile,holds_single]
  constructor
  · intro m site
    change (m = 0 ∨ False) ∨ (m = 0 ∨ False) at site
    have hm : m = 0 := site.elim (fun h => h.resolve_right id) (fun h => h.resolve_right id)
    subst m
    exact ⟨by decide,by decide,by decide,fit⟩
  · change checkedLoop (A := Bool) (B := Unit) (C := Unit)
      (compile (counterStep addr value)) (compile (spinExit 2))
      (fun b => (.nil,.cons b .nil)) (fun b => (.nil,.cons b .nil))
      3 2 false s w (counterPost s w addr value)
    let t := counterUpdate s addr value
    let mid := rebase 3 s.phaseOffset 1 t
    have rem : 0 < mid.meter := by change 0 < s.meter - 1; omega
    refine loopConditions_two_steps (next := true) (doneVal := ())
      (t := t) (u := counterUpdate mid addr (value + 1)) (x := w) (y := w)
      (first := counterObs addr) (second := counterObs addr) ?_ ?_ ?_
    · exact counter_step_checked s w addr value false aligned owned (by omega)
    · exact counter_step_checked mid w addr value true aligned owned rem
    · simp only [spinExit,compile,pureResult]
      intro clause member
      cases List.mem_singleton.mp member
      exact ⟨rfl,rfl,rfl⟩

/-- The same generated clauses supply phase separation in the wire format
and frame preservation for the whole execution, including the exit. -/
theorem counter_loop_framed (s : MachineState) (w : UmemView) (addr value : BitVec 64)
    (aligned : alignedWord addr = true)
    (owned : focus (wordPath 0 addr) w = .exclLeaf (.rwTwistPage 0))
    (meter : 2 ≤ s.meter) (fit : s.phaseOffset + 6 ≤ 2^64)
    {frame total : UmemView} (split : viewOp w frame = some total) :
    UInt64.ofNat s.phaseOffset ≠ UInt64.ofNat (s.phaseOffset + 3) ∧
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st (counterLoop addr value))
      (fun o obs u => ∃ x, viewOp x frame = some u ∧
        concreteUmemHeapModel.intact frame s (resultState o) ∧ counterPost s w addr value o obs x)
      s total := by
  have ok := counter_loop_checked s w addr value aligned owned meter fit
  refine ⟨?_,localWP_frame_extend ((compile (counterLoop addr value)).sound
    ⟨(.nil,.nil),s,w,counterPost s w addr value⟩ ok) split⟩
  have phases := compiled_phase_noncollision (S := stdAlgSig) (Φ := []) (Δ := [])
    (x := .bool) (y := .unit) (a := .unit) (l := .pub) (p := 0) (n := 6)
    (fuel := 2) (stride := 3) (i := 0) (j := 1) (m := 0) (k := 0)
    .nil (.litBool false .nil) (counterStep addr value) (spinExit 2)
    ⟨(.nil,.nil),s,w,counterPost s w addr value⟩ ok s (counterUpdate s addr value)
    (by decide) (by decide) (.inr (.inl rfl)) (.inl (.inl rfl))
  simpa only [rebase,Nat.zero_add,Nat.zero_mul,Nat.one_mul,Nat.add_zero] using phases.2.2

/-- Run the evaluator with a caller word at 16 and two distinct stores at 8. -/
@[expose] def counterLoopAudit : Bool :=
  match evalSem .nil .nil ipcInitial (counterLoop 8 41) with
  | (.trapped ..,_) => false
  | (.ok _ s,obs) =>
    s.mem 0 8 == 42 && s.mem 0 16 == 58 && s.meter == 0 && s.phaseOffset == 7 &&
    s.transcript == [17,7,41,17,10,42] &&
    decide (obs = (counterObs 8).append (counterObs 8))

theorem counter_loop_live :
    let run := evalSem .nil .nil ipcInitial (counterLoop 8 41)
    UInt64.ofNat ipcInitial.phaseOffset ≠ UInt64.ofNat (ipcInitial.phaseOffset + 3) ∧
    concreteUmemHeapModel.realizes (resultState run.1) (ipcTotal 0) ∧
    concreteUmemHeapModel.intact ipcFrame ipcInitial (resultState run.1) ∧
    counterPost ipcInitial (ipcOwn 0) 8 41 run.1 run.2 (ipcOwn 0) ∧
    counterLoopAudit = true := by
  obtain ⟨sep,wp⟩ := counter_loop_framed ipcInitial (ipcOwn 0) 8 41 rfl rfl (by decide)
    (by decide) (ipc_split 0)
  obtain ⟨u,z,split,real,_,x,join,frame,post⟩ :=
    wp .hole (ipcTotal 0) (viewOp_hole_right _) ipc_initial_live.1
  have same : x = ipcOwn 0 := post.2.2
  subst x
  rw [ipc_split] at join
  cases join
  rw [viewOp_hole_right] at split
  cases split
  refine ⟨sep,real,frame,post,?_⟩
  have run : evalSem .nil .nil ipcInitial (counterLoop 8 41) =
      (.ok () (restore 3 7 (counterUpdate (rebase 3 7 1 (counterUpdate ipcInitial 8 41)) 8 42)),
        (counterObs 8).append (counterObs 8)) := Prod.ext post.1 post.2.1
  rw [counterLoopAudit,run]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,True.intro⟩

end Aurora.Core.Spatial
