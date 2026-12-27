module

public import Aurora.Core.SpatialHeap

/-! Local triples with explicit observations and a fuel-indexed loop rule. -/
public section
namespace Aurora.Core.Spatial
open Aurora.Core.Syntax Aurora.Core.Umem

abbrev Outcome (A : Type) := Aurora.Prelude.StepOutcome A MachineState
abbrev Obs := Aurora.Prelude.StepObs

@[expose] def resultState {A : Type} : Outcome A → MachineState
  | .ok _ st => st
  | .trapped _ st => st

@[expose] def LocalWP {A : Type} (H : HeapModel)
    (run : MachineState → Outcome A × Obs)
    (Q : Outcome A → Obs → UmemView → Prop)
    (s : MachineState) (own : UmemView) : Prop :=
  ∀ frame total, viewOp own frame = some total → H.realizes s total →
    let z := run s
    ∃ own' total', viewOp own' frame = some total' ∧
      H.realizes (resultState z.1) total' ∧ H.intact frame s (resultState z.1) ∧
      Q z.1 z.2 own'

private theorem reassociate {x y xy f z : UmemView}
    (h : viewOp x y = some xy) (k : viewOp xy f = some z) :
    ∃ yf, viewOp y f = some yf ∧ viewOp x yf = some z := by
  have a := viewOp_assoc x y f
  rw [h, Option.bind_some, k] at a
  cases e : viewOp y f with
  | none => rw [e] at a; cases a
  | some yf => rw [e] at a; exact ⟨yf,rfl,a.symm⟩

theorem localWP_frame_extend_of {H : HeapModel}
    (sub : ∀ {x y z s t}, viewOp x y = some z → H.intact z s t → H.intact x s t)
    {A : Type} {run : MachineState → Outcome A × Obs}
    {Q : Outcome A → Obs → UmemView → Prop} {s : MachineState} {x y z : UmemView}
    (h : LocalWP H run Q s x) (split : viewOp x y = some z) :
    LocalWP H run (fun o obs w => ∃ x', viewOp x' y = some w ∧
      H.intact y s (resultState o) ∧ Q o obs x') s z := by
  intro f total hf hr
  obtain ⟨yf, hyf, hx⟩ := reassociate split hf
  obtain ⟨x', total', hx', hr', hi, hq⟩ := h yf total hx hr
  obtain ⟨z', hz', hf'⟩ := reassociate
    ((viewOp_comm f y).trans hyf) ((viewOp_comm yf x').trans hx')
  exact ⟨z', total', (viewOp_comm z' f).trans hf', hr',
    sub ((viewOp_comm f y).trans hyf) hi, x', (viewOp_comm x' y).trans hz', sub hyf hi, hq⟩

theorem localWP_frame_extend {A : Type} {run : MachineState → Outcome A × Obs}
    {Q : Outcome A → Obs → UmemView → Prop} {s : MachineState} {x y z : UmemView}
    (h : LocalWP concreteUmemHeapModel run Q s x) (split : viewOp x y = some z) :
    LocalWP concreteUmemHeapModel run (fun o obs w => ∃ x', viewOp x' y = some w ∧
      concreteUmemHeapModel.intact y s (resultState o) ∧ Q o obs x') s z :=
  localWP_frame_extend_of concrete_intact_sub h split

/-- A prefix trap incurs no continuation effects. -/
@[expose] def BindPost {A B : Type} (H : HeapModel)
    (k : A → MachineState → Outcome B × Obs) (Q : Outcome B → Obs → UmemView → Prop) :
    Outcome A → Obs → UmemView → Prop
  | .trapped reason t, obs, w => Q (.trapped reason t) obs w
  | .ok v t, obs, w => LocalWP H (k v) (fun o more => Q o (obs.append more)) t w

section Binds
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {Δ Δ₁ Δ₂ : List (BindEntry S)} {p m q : Nat} {a b : Ty S} {sec secA : SecrecyLabel}
  {s : MachineState} {w : UmemView} {Q : Outcome b.denote → Obs → UmemView → Prop}

theorem localWP_letPhi (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (rhs : Term S Φ Δ₁ p m a .pub) (body : Term S ((a,.pub)::Φ) Δ₂ m q b sec)
    (h : LocalWP concreteUmemHeapModel
      (fun st => evalSem φ (splitDeltaEnv sp δ).1 st rhs)
      (BindPost concreteUmemHeapModel
        (fun v st => evalSem (.cons (ty := a) (sec := .pub) v φ) (splitDeltaEnv sp δ).2 st body)
        Q) s w) :
    LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st (.letPhi sp rhs body)) Q s w := by
  intro f total hf hr
  have hx := h f total hf hr
  dsimp only at hx ⊢
  rw [evalSem]
  generalize splitDeltaEnv sp δ = d at hx ⊢
  obtain ⟨d₁,d₂⟩ := d
  dsimp only at hx ⊢
  cases e : evalSem φ d₁ s rhs with
  | mk out obs =>
    rw [e] at hx
    obtain ⟨x, y, hxy, hr', hi, post⟩ := hx
    cases out with
    | trapped => exact ⟨x,y,hxy,hr',hi,post⟩
    | ok v t =>
      obtain ⟨x',y',hxy',hr'',hi',hq⟩ := post f y hxy hr'
      exact ⟨x',y',hxy',hr'',concrete_intact_trans hi hi',hq⟩

/-- letNeed has a pure right-hand side in the actual language. Its only
possible trap and all observations come from the extended body. -/
theorem localWP_letNeed {H : HeapModel} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (g : FIPGrade) (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (sp : SplitCtx Δ₁ Δ₂ Δ) (rhs : Expr S Φ Δ₁ a secA)
    (body : Term S Φ (⟨a,g,secA⟩ :: Δ₂) p q b sec)
    (h : LocalWP H (fun st => evalSem φ
      (.cons (mkEntryVal (ty := a) (sec := secA) g
        (evalExpr φ (splitDeltaEnv sp δ).1 rhs)) (splitDeltaEnv sp δ).2) st body) Q s w) :
    LocalWP H (fun st => evalSem φ δ st (.letNeed g hg sp rhs body)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  exact h f total hf hr
end Binds

/-! Iteration i is run at the rebased offset. On the unstrided fast path
the evaluator passes the current state through without changing the offset. -/
@[expose] def rebase (stride base i : Nat) (s : MachineState) : MachineState :=
  match stride with
  | 0 => s
  | n+1 => {s with phaseOffset := base + i * (n+1)}

@[expose] def restore (stride base : Nat) (s : MachineState) : MachineState :=
  match stride with
  | 0 => s
  | _+1 => {s with phaseOffset := base}

theorem phase_window (base i stride fuel : Nat) (hi : i < fuel) :
    base + i * stride ≤ base + (i+1) * stride ∧
    base + (i+1) * stride ≤ base + fuel * stride ∧
    ∀ st, 0 < stride → (rebase stride base i st).phaseOffset = base + i * stride := by
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right stride hi) _, ?_⟩
  intro st pos
  cases stride with
  | zero => cases pos
  | succ => rfl

theorem strided_commit_phase {stride : Nat} (base i p : Nat) (s : MachineState)
    (pos : 0 < stride) :
    p + (rebase stride base i s).phaseOffset = p + (base + i * stride) ∧
    p + (rebase stride base i s).phaseOffset <
      p + (rebase stride base (i+1) s).phaseOffset ∧
    (restore stride base s).phaseOffset = base := by
  cases stride with
  | zero => cases pos
  | succ n =>
    refine ⟨rfl, ?_, rfl⟩
    exact Nat.add_lt_add_left (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) (Nat.succ_pos n)) base) p

section Loops
variable {A B C : Type}

private def loopRun (step : A → MachineState → Outcome (Sum A B) × Obs)
    (exit : B → MachineState → Outcome C × Obs) (stride base k i : Nat)
    (a : A) (st : MachineState) :=
  match stride with
  | 0 => runThetaLoop step exit k a st
  | n+1 => runThetaPhases step exit (n+1) base k i a st

private theorem loopRun_step (step : A → MachineState → Outcome (Sum A B) × Obs)
    (exit : B → MachineState → Outcome C × Obs) (stride base k i : Nat)
    (a : A) (st : MachineState) :
    loopRun step exit stride base (k+1) i a st =
      let z := step a (rebase stride base i st)
      match z.1 with
      | .trapped r t => (.trapped r (restore stride base t), z.2)
      | .ok (.inl a') t =>
        let more := loopRun step exit stride base k (i+1) a' t
        (more.1, z.2.append more.2)
      | .ok (.inr b) t =>
        let more := exit b (restore stride base t)
        (more.1, z.2.append more.2) := by
  cases stride <;> rfl

/-- R is a suffix specification. It permits a different expected trace at
every iteration and avoids re-running any prefix to state preservation. -/
@[expose] def LoopConditions
    (step : A → (Outcome (Sum A B) → Obs → UmemView → Prop) → MachineState → UmemView → Prop)
    (exit : B → (Outcome C → Obs → UmemView → Prop) → MachineState → UmemView → Prop)
    (stride fuel : Nat) (init : A)
    (s : MachineState) (w : UmemView) (Q : Outcome C → Obs → UmemView → Prop) : Prop :=
  ∃ (Inv : Nat → A → MachineState → UmemView → Prop)
    (R : Nat → A → MachineState → UmemView → Outcome C → Obs → UmemView → Prop),
    Inv 0 init s w ∧
    (∀ o obs w', R 0 init s w o obs w' → Q o obs w') ∧
    (∀ a st x, Inv fuel a st x →
      R fuel a st x (.trapped .outOfFuel (restore stride s.phaseOffset st)) .empty x) ∧
    ∀ i, i < fuel → ∀ a st x, Inv i a st x →
      step a (fun out obs y =>
        match out with
        | .trapped r t => R i a st x (.trapped r (restore stride s.phaseOffset t)) obs y
        | .ok (.inl a') t =>
          Inv (i+1) a' t y ∧
            ∀ o more u, R (i+1) a' t y o more u → R i a st x o (obs.append more) u
        | .ok (.inr b) t =>
          exit b
            (fun o more => R i a st x o (obs.append more))
            (restore stride s.phaseOffset t) y)
        (rebase stride s.phaseOffset i st) x

@[expose] def LoopVC (step : A → MachineState → Outcome (Sum A B) × Obs)
    (exit : B → MachineState → Outcome C × Obs) (stride fuel : Nat) (init : A)
    (s : MachineState) (w : UmemView) (Q : Outcome C → Obs → UmemView → Prop) : Prop :=
  LoopConditions (fun a => LocalWP concreteUmemHeapModel (step a))
    (fun b => LocalWP concreteUmemHeapModel (exit b)) stride fuel init s w Q

private theorem rebase_realizes {v : UmemView} {s : MachineState}
    (stride base i : Nat) (hr : concreteUmemHeapModel.realizes s v) :
    concreteUmemHeapModel.realizes (rebase stride base i s) v := by
  cases stride with
  | zero => exact hr
  | succ n =>
    intro p
    have h := hr p
    generalize focus p v = u at h ⊢
    cases h with
    | empty => exact .empty _
    | branch => exact .branch _ _ _ _ _
    | mutableWord sp a ha => exact .mutableWord sp a ha
    | exactWord sp a ha => exact .exactWord sp a ha
    | sensory sp a ha => exact .sensory sp a ha
    | soon i g hg hs => exact .soon i g hg hs
    | parked i g hg hs => exact .parked i g hg hs
    | fresh n h => exact .fresh n h
    | retired n h => exact .retired n h
    | dma i g hg hs => exact .dma i g hg hs

private theorem restore_realizes {v : UmemView} {s : MachineState}
    (stride base : Nat) (hr : concreteUmemHeapModel.realizes s v) :
    concreteUmemHeapModel.realizes (restore stride base s) v := by
  cases stride with
  | zero => exact hr
  | succ n =>
    have he : restore (n+1) base s = rebase (n+1) base 0 s := by
      simp only [restore, rebase, Nat.zero_mul, Nat.add_zero]
    rw [he]
    exact rebase_realizes _ _ _ hr

private theorem intact_rebase (f : UmemView) (stride base i : Nat) (s : MachineState) :
    concreteUmemHeapModel.intact f s (rebase stride base i s) := by
  cases stride <;> exact ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem intact_restore (f : UmemView) (stride base : Nat) (s : MachineState) :
    concreteUmemHeapModel.intact f s (restore stride base s) := by
  cases stride <;> exact ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem loopVC_sound {step : A → MachineState → Outcome (Sum A B) × Obs}
    {exit : B → MachineState → Outcome C × Obs} {stride fuel : Nat} {init : A}
    {s : MachineState} {w : UmemView} {Q : Outcome C → Obs → UmemView → Prop}
    (h : LoopVC step exit stride fuel init s w Q) :
    LocalWP concreteUmemHeapModel (runStridedThetaLoop stride step exit fuel init) Q s w := by
  obtain ⟨Inv,R,start,finish,exhaust,body⟩ := h
  have iter (k i : Nat) (bound : i + k = fuel) (a st x) (inv : Inv i a st x) :
      LocalWP concreteUmemHeapModel
        (loopRun step exit stride s.phaseOffset k i a) (R i a st x) st x := by
    induction k generalizing i a st x with
    | zero =>
      rw [Nat.add_zero] at bound
      subst i
      intro f total hf hr
      have e : loopRun step exit stride s.phaseOffset 0 fuel a st =
          (.trapped .outOfFuel (restore stride s.phaseOffset st), .empty) := by
        cases stride <;> rfl
      dsimp only
      rw [e]
      exact ⟨x,total,hf,restore_realizes _ _ hr,intact_restore _ _ _ _,exhaust a st x inv⟩
    | succ k ih =>
      intro f total hf hr
      have hw := body i (by omega) a st x inv f total hf
        (rebase_realizes stride s.phaseOffset i hr)
      dsimp only at hw ⊢
      rw [loopRun_step]
      cases e : step a (rebase stride s.phaseOffset i st) with
      | mk out obs =>
        rw [e] at hw
        obtain ⟨y,z,hy,hz,hi,hout⟩ := hw
        have hp := concrete_intact_trans (intact_rebase f stride s.phaseOffset i st) hi
        cases out with
        | trapped r t =>
          exact ⟨y,z,hy,restore_realizes _ _ hz,
            concrete_intact_trans hp (intact_restore _ _ _ _),hout⟩
        | ok v t =>
          cases v with
          | inl a' =>
            obtain ⟨inv',close⟩ := hout
            obtain ⟨u,v,hu,hv,ht,post⟩ := ih (i+1) (by omega) a' t y inv' f z hy hz
            exact ⟨u,v,hu,hv,concrete_intact_trans hp ht,close _ _ _ post⟩
          | inr b =>
            obtain ⟨u,v,hu,hv,ht,post⟩ := hout f z hy (restore_realizes stride s.phaseOffset hz)
            exact ⟨u,v,hu,hv,concrete_intact_trans
              (concrete_intact_trans hp (intact_restore _ _ _ _)) ht,post⟩
  intro f total hf hr
  have e : runStridedThetaLoop stride step exit fuel init s =
      loopRun step exit stride s.phaseOffset fuel 0 init s := by cases stride <;> rfl
  dsimp only
  rw [e]
  obtain ⟨u,v,hu,hv,ht,post⟩ := iter fuel 0 (Nat.zero_add _) init s w start f total hf hr
  exact ⟨u,v,hu,hv,ht,finish _ _ _ post⟩
end Loops

/-- One rule for every typed body, split, fuel and phase stride. -/
theorem localWP_thetaLoop_universal {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {Δ Δ₁ Δ₂ : List (BindEntry S)} {p q phaseStride : Nat} {a b c : Ty S} {sec : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (fuel : Nat) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (init : Expr S Φ Δ₁ a sec)
    (stepBody : Term S Φ [⟨a,.lin,sec⟩] p (p+phaseStride) (.sum a b) sec)
    (afterExit : Term S Φ (⟨b,.lin,sec⟩ :: Δ₂) (p+fuel*phaseStride) q c sec)
    {s : MachineState} {w : UmemView} {Q : Outcome c.denote → Obs → UmemView → Prop}
    (h : LoopVC
      (fun acc st => evalSem φ (.cons (mkEntryVal (ty := a) (sec := sec) .lin acc) .nil)
        st stepBody)
      (fun v st => evalSem φ (.cons (mkEntryVal (ty := b) (sec := sec) .lin v)
        (splitDeltaEnv sp δ).2) st afterExit)
      phaseStride fuel (evalExpr φ (splitDeltaEnv sp δ).1 init) s w Q) :
    LocalWP concreteUmemHeapModel (fun st =>
      evalSem φ δ st (.thetaLoop fuel sp init stepBody afterExit)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  exact loopVC_sound h f total hf hr


/-- A looping source program whose only outcome is fuel exhaustion. Every
iteration carries its accumulator, and the strided driver restores the
caller's offset even after the final back edge. -/
@[expose] def spinStep : Term stdAlgSig [] [⟨.unit,.lin,.pub⟩] 0 3 (.sum .unit .unit) .pub :=
  .ret (by decide) (.inl (.deltaVar (.here rfl rfl .nil)))

@[expose] def spinExit (n : Nat) :
    Term stdAlgSig [] [⟨.unit,.lin,.pub⟩] (0+n*3) (0+n*3) .unit .pub :=
  .ret (Nat.le_refl _) (.deltaVar (.here rfl rfl .nil))

@[expose] def exhausted (s : MachineState) (w : UmemView) : Outcome Unit → Obs → UmemView → Prop :=
  fun o obs u => ∃ t, o = .trapped .outOfFuel t ∧ t.phaseOffset = s.phaseOffset ∧
    t.mem = s.mem ∧ obs = .empty ∧ u = w

theorem spin_vc (n : Nat) (s : MachineState) (w : UmemView) :
    LoopVC (A := Unit) (B := Unit)
      (fun a st => evalSem .nil (.cons (mkEntryVal (ty := .unit) (sec := .pub) .lin a) .nil)
        st spinStep)
      (fun b st => evalSem .nil (.cons (mkEntryVal (ty := .unit) (sec := .pub) .lin b) .nil)
        st (spinExit n)) 3 n () s w (exhausted s w) := by
  refine ⟨fun _ _ st u => st.mem = s.mem ∧ u = w, fun _ _ _ _ => exhausted s w,
    ⟨rfl,rfl⟩, fun _ _ _ h => h, ?_, ?_⟩
  · intro _ st u h
    exact ⟨_, rfl, rfl, h.1, rfl, h.2⟩
  · intro i _ a st u h f z hz hr
    refine ⟨u,z,hz,hr,concrete_intact_refl _ _,⟨h.1,h.2⟩,?_⟩
    rintro o more x ⟨t,rfl,ht,hm,rfl,rfl⟩
    exact ⟨t,rfl,ht,hm,rfl,rfl⟩

theorem spin_exhausts (n : Nat) (s : MachineState) (w : UmemView) :
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st
      (.thetaLoop (phaseStride := 3) n .nil (.litUnit .nil) spinStep (spinExit n)))
      (exhausted s w) s w :=
  localWP_thetaLoop_universal (phaseStride := 3) (S := stdAlgSig) (p := 0) (q := 0+n*3)
    (a := .unit) (b := .unit) (c := .unit) (sec := .pub) .nil .nil n .nil (.litUnit .nil) spinStep (spinExit n)
    (spin_vc n s w)

theorem spin_live :
    LoopVC (A := Unit) (B := Unit)
      (fun a st => evalSem .nil (.cons (mkEntryVal (ty := .unit) (sec := .pub) .lin a) .nil)
        st spinStep)
      (fun b st => evalSem .nil (.cons (mkEntryVal (ty := .unit) (sec := .pub) .lin b) .nil)
        st (spinExit 2)) 3 2 () ipcInitial (ipcOwn 0) (exhausted ipcInitial (ipcOwn 0)) ∧
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st
      (.thetaLoop (phaseStride := 3) 2 .nil (.litUnit .nil) spinStep (spinExit 2)))
      (exhausted ipcInitial (ipcOwn 0)) ipcInitial (ipcOwn 0) :=
  ⟨spin_vc 2 _ _, spin_exhausts 2 _ _⟩

end Aurora.Core.Spatial

namespace Aurora.Core.Spatial
open Syntax Umem

/-- Close a loop with one back edge and one exit. The second obligation
starts in the first body's output heap, with the next phase offset.
Both bodies must establish the requested postcondition for every suffix.
This works for generated clauses as well as for semantic triples. -/
theorem loopConditions_two_steps {A B C : Type}
    {step : A → (Outcome (Sum A B) → Obs → UmemView → Prop) → MachineState → UmemView → Prop}
    {exit : B → (Outcome C → Obs → UmemView → Prop) → MachineState → UmemView → Prop}
    {stride : Nat} {seed next : A} {doneVal : B}
    {s t u : MachineState} {w x y : UmemView} {first second : Obs}
    {Q : Outcome C → Obs → UmemView → Prop}
    (back : ∀ P : Outcome (Sum A B) → Obs → UmemView → Prop,
      P (.ok (.inl next) t) first x → step seed P (rebase stride s.phaseOffset 0 s) w)
    (leave : ∀ P : Outcome (Sum A B) → Obs → UmemView → Prop,
      P (.ok (.inr doneVal) u) second y → step next P (rebase stride s.phaseOffset 1 t) x)
    (tail : exit doneVal (fun o more => Q o (first.append (second.append more)))
      (restore stride s.phaseOffset u) y) :
    LoopConditions step exit stride 2 seed s w Q := by
  refine ⟨fun i a st v =>
      (i = 0 ∧ a = seed ∧ st = s ∧ v = w) ∨ (i = 1 ∧ a = next ∧ st = t ∧ v = x),
    fun i _ _ _ o obs => Q o (if i = 0 then obs else first.append obs),
    .inl ⟨rfl,rfl,rfl,rfl⟩,fun _ _ _ h => h,?_,?_⟩
  · rintro _ _ _ (⟨h,_⟩ | ⟨h,_⟩) <;> cases h
  · rintro i _ a st v (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · apply back
      exact ⟨.inr ⟨rfl,rfl,rfl,rfl⟩,fun _ _ _ h => h⟩
    · apply leave
      exact tail

/-- Each pass stores and commits the same public word. The erased Boolean
entry is the remainder of the accumulator after the branch test. -/
@[expose] def counterArm (addr value : BitVec 64) (last : Bool) :
    Term stdAlgSig [] [⟨.bool,.zero,.pub⟩] 0 3 (.sum .bool .unit) .pub :=
  .memStore 0 .b8
    (.cons (ty := .bool) (sec := .pub) (g := .zero) (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
    (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
    (.litAddr addr (.cons rfl .nil)) (.litWord value (.cons rfl .nil))
    (.shiftCommit (secA := .pub) .localProver 17 .omega (by decide)
      (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
      (.litWord value (.cons rfl .nil))
      (.ret (by decide)
        (if last then .inr (.litUnit (.cons rfl (.cons rfl .nil)))
         else .inl (.litBool true (.cons rfl (.cons rfl .nil))))))

@[expose] def counterStep (addr value : BitVec 64) :
    Term stdAlgSig [] [⟨.bool,.lin,.pub⟩] 0 3 (.sum .bool .unit) .pub :=
  .gammaMux (secCond := .pub)
    (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil))
    (counterArm addr (value + 1) true) (counterArm addr value false)

@[expose] def counterLoop (addr value : BitVec 64) :
    Term stdAlgSig [] [] 0 6 .unit .pub :=
  .thetaLoop (phaseStride := 3) 2 .nil (.litBool false .nil) (counterStep addr value) (spinExit 2)

@[expose] def counterObs (addr : BitVec 64) : Obs :=
  { StepObs.empty with memAccesses := [⟨0,addr,8,true⟩], transcriptCount := 3 }

end Aurora.Core.Spatial
