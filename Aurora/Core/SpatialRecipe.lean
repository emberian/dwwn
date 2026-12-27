module

public import Aurora.Core.SpatialTransition
public import Aurora.Core.SpatialSingleton
public import Aurora.Meta.ContextualFold
public import Aurora.Core.ArenaDecoder.Contract

/-! Higher-order spatial VC generation for the typed evaluator. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem ArenaDecoder

/-! ## Search-free generation

Each clause carries an explicit tag and a Lean proposition. The emitter is
executable. Each client
supplies proofs of the resulting propositions. This supports arbitrary
higher-order postconditions. Branches pass their observed outcome to one
shared continuation at a cut. The compiler does not substitute the tail
into each branch. -/


abbrev Post (A : Type) := Outcome A → Obs → UmemView → Prop

/-- Ordinary contracts require a nonempty physical caller frame. The frame
predicate is explicit so a closed program can instead own its whole heap. -/
structure Contract {S : AlgSig} (H : HeapModel) (j : Scope S)
    (frameOK : UmemView → Prop := fun f => f ≠ .hole) where
  pre : PhiEnv j.phi → DeltaEnv j.delta → MachineState → UmemView → Prop
  post : PhiEnv j.phi → DeltaEnv j.delta → MachineState → UmemView → Post j.result.denote
  live : ∃ φ δ s w f z, pre φ δ s w ∧ frameOK f ∧ viewOp w f = some z ∧ H.realizes s z

/-- Synthesize a closed entry from the actual environment and heap. Only
the initial state is fixed. The client must still prove the postcondition
for the program by discharging the emitted clauses. -/
@[expose] def Contract.ofRealizedInit {S : AlgSig} (j : Scope S)
    (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (s : MachineState) (w : UmemView)
    (real : concreteUmemHeapModel.realizes s w) (Q : Post j.result.denote) :
    Contract concreteUmemHeapModel j (fun f => f = .hole) where
  pre ψ ε t u := ψ = φ ∧ ε = δ ∧ t = s ∧ u = w
  post _ _ _ _ := Q
  live := ⟨φ,δ,s,w,.hole,w,⟨rfl,rfl,rfl,rfl⟩,rfl,viewOp_hole_right _,real⟩

structure VCGen (S : AlgSig) (H : HeapModel) (VC : Type) (Valid : VC → Prop) where
  emit : {F : UmemView → Prop} → (j : Scope S) → Body j → Contract H j F → List VC
  sound : ∀ {F : UmemView → Prop} j t (c : Contract H j F), (∀ v ∈ emit j t c, Valid v) →
    ∀ φ δ s w, c.pre φ δ s w →
      LocalWP H (fun st => evalSem φ δ st t) (c.post φ δ s w) s w

inductive VCKind where
  | ret | trap | load | store | commit | loop | resource
  deriving DecidableEq, Repr

/-- A tagged family of higher-order propositions, including existential loop invariants. -/
structure Clause (I : Type) where
  kind : VCKind
  claim : I → Prop

abbrev SpatialVC := Clause Unit
/-- Logical interpretation. Evaluating the tag does not decide the claim. -/
@[expose] def SpatialVC.HoldsProp (v : SpatialVC) : Prop := v.claim ()

abbrev Rules (I : Type) := List (Clause I)

@[expose] def Holds {I : Type} (xs : Rules I) (i : I) : Prop :=
  ∀ v ∈ xs, v.claim i

variable {I J A B : Type}

@[expose] def single (k : VCKind) (p : I → Prop) : Rules I := [⟨k,p⟩]

/-- Reindex each clause exactly once, including under a universally
quantified edge relation (e.g. a normal result after a branch join). -/
@[expose] def pull (f : (J → Prop) → I → Prop) (xs : Rules J) : Rules I :=
  xs.map fun c => ⟨c.kind, f c.claim⟩

theorem holds_single {k : VCKind} {p : I → Prop} {i : I} :
    Holds (single k p) i ↔ p i := by simp only [Holds, single, List.mem_singleton, forall_eq]

theorem holds_append {xs ys : Rules I} {i : I} :
    Holds (xs ++ ys) i ↔ Holds xs i ∧ Holds ys i := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

theorem holds_pull {xs : Rules J} {f : (J → Prop) → I → Prop} {i : I} :
    Holds (pull f xs) i ↔ ∀ c ∈ xs, f c.claim i := by
  simp only [Holds, pull, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem holds_guard {xs : Rules J} {g : I → Prop} {next : I → J} {i : I} :
    Holds (pull (fun p q => g q → p (next q)) xs) i ↔ (g i → Holds xs (next i)) := by
  rw [holds_pull]
  exact ⟨fun h hg v hv => h v hv hg, fun h v hv hg => h hg v hv⟩

structure Request (I A : Type) where
  env : I
  s : MachineState
  own : UmemView
  Q : Post A

abbrev Run (I A : Type) := I → MachineState → Outcome A × Obs

abbrev WP {I A : Type} (r : Run I A) (q : Request I A) :=
  LocalWP concreteUmemHeapModel (r q.env) q.Q q.s q.own

structure Recipe (I A : Type) (r : Run I A) where
  /-- Predicted view at a control-flow join, checked by the prefix clauses. -/
  next : I → MachineState → UmemView → UmemView
  vcs : Rules (Request I A)
  sound : ∀ q, Holds vcs q → WP r q

abbrev Inputs {S : AlgSig} (Φ : List (Ty S × SecrecyLabel)) (Δ : List (BindEntry S)) :=
  PhiEnv Φ × DeltaEnv Δ

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)}
  {p n : Nat} {a : Ty S} {l : SecrecyLabel}

@[expose] def runTerm (t : Term S Φ Δ p n a l) : Run (Inputs Φ Δ) a.denote :=
  fun i s => evalSem i.1 i.2 s t

abbrev Compiled (t : Term S Φ Δ p n a l) := Recipe _ _ (runTerm t)

variable {r : Run I A} {u : Run J A}

@[expose] def substitute (e : I → MachineState → J) (child : Recipe J A u) :
    Recipe I A (fun i s => u (e i s) s) where
  next i s := child.next (e i s) s
  vcs := pull (fun p q => p ⟨e q.env q.s,q.s,q.own,q.Q⟩) child.vcs
  sound q h := child.sound ⟨e q.env q.s,q.s,q.own,q.Q⟩ (fun x hx => holds_pull.mp h x hx)

@[expose] def pureResult (value : I → A) :
    Recipe I A (fun i s => (.ok (value i) s, .empty)) where
  next _ _ w := w
  vcs := single .ret fun q => q.Q (.ok (value q.env) q.s) .empty q.own
  sound q h f z hs hr := by
    have done := holds_single.mp h
    exact ⟨q.own,z,hs,hr,concrete_intact_refl f q.s,done⟩

@[expose] def gate (allow : I → Bool) (e : I → J) (child : Recipe J A u) (reason : TrapReason := .capFault) :
    Recipe I A (fun i s => if allow i then u (e i) s else (.trapped reason s,.empty)) where
  next i s w := if allow i then child.next (e i) s w else w
  vcs := single .trap (fun q => allow q.env ≠ true → q.Q (.trapped reason q.s) .empty q.own) ++
    pull (fun p q => allow q.env = true → p ⟨e q.env,q.s,q.own,q.Q⟩) child.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨no,yes⟩ := holds_append.mp h
    dsimp only
    split
    · rename_i ha
      exact child.sound ⟨e q.env,q.s,q.own,q.Q⟩
        (fun v hv => holds_pull.mp yes v hv ha) f z hs hr
    · rename_i ha
      exact ⟨q.own,z,hs,hr,concrete_intact_refl f q.s,holds_single.mp no ha⟩

@[expose] def branch (b : I → Bool) (e : I → J) (o : Obs)
    {v : Run J A} (yes : Recipe J A u) (no : Recipe J A v) :
    Recipe I A (fun i s =>
      let z := if b i then u (e i) s else v (e i) s
      (z.1,o.append z.2)) where
  next i s w := if b i then yes.next (e i) s w else no.next (e i) s w
  vcs :=
    let next (q : Request I A) : Request J A :=
      ⟨e q.env,q.s,q.own,fun z os => q.Q z (o.append os)⟩
    pull (fun p q => b q.env = true → p (next q)) yes.vcs ++
    pull (fun p q => b q.env ≠ true → p (next q)) no.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨h₁,h₂⟩ := holds_append.mp h
    let next : Request J A := ⟨e q.env,q.s,q.own,fun z os => q.Q z (o.append os)⟩
    dsimp only
    split
    · rename_i ha
      exact yes.sound next (fun x hx => holds_pull.mp h₁ x hx ha) f z hs hr
    · rename_i ha
      exact no.sound next (fun x hx => holds_pull.mp h₂ x hx ha) f z hs hr

@[expose] def advance (k : VCKind) (reason : TrapReason)
    (stop : I → MachineState → Bool) (auth : I → UmemView → Prop)
    (move : I → MachineState → UmemView → UmemView)
    (e : I → MachineState → J) (t : I → MachineState → MachineState)
    (obs : I → MachineState → Obs) (child : Recipe J A u) :
    Recipe I A (fun i s =>
      if stop i s then (.trapped reason s,.empty)
      else
        let z := u (e i s) (t i s)
        (z.1,(obs i s).append z.2)) where
  next i s w := if stop i s then w else child.next (e i s) (t i s) (move i s w)
  vcs :=
    single .trap (fun q => stop q.env q.s = true → q.Q (.trapped reason q.s) .empty q.own) ++
    single k (fun q => stop q.env q.s ≠ true →
      auth q.env q.own ∧ Evolves q.s (t q.env q.s) q.own (move q.env q.s q.own)) ++
    pull (fun p q => stop q.env q.s ≠ true →
      p ⟨e q.env q.s,t q.env q.s,move q.env q.s q.own,fun z os => q.Q z ((obs q.env q.s).append os)⟩) child.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨checks,tail⟩ := holds_append.mp h
    obtain ⟨trap,ok⟩ := holds_append.mp checks
    dsimp only
    split
    · rename_i failure
      exact ⟨q.own,z,hs,hr,concrete_intact_refl f q.s,holds_single.mp trap failure⟩
    · rename_i pass
      obtain ⟨mid,hm,hr', hi⟩ := (holds_single.mp ok pass).2 f z hs hr
      obtain ⟨w',z',split,real,hi',post⟩ := child.sound
        ⟨e q.env q.s,t q.env q.s,move q.env q.s q.own,fun z os => q.Q z ((obs q.env q.s).append os)⟩
        (fun c hc => holds_pull.mp tail c hc pass) f mid hm hr'
      exact ⟨w',z',split,real,concrete_intact_trans hi hi',post⟩

/-- The normal exit of the prefix is a single join. A failed prefix
discharges the original postcondition and never runs the tail. -/
@[expose] def joinPost (q : Request I B) (after : UmemView) : Post A
  | .ok _ _, _, w => w = after
  | .trapped r s, o, w => q.Q (.trapped r s) o w

@[expose] def tailObligation (r : Run I A) (e : I → A → J) (after : UmemView)
    (p : Request J B → Prop) (q : Request I B) : Prop :=
  let z := r q.env q.s
  match z.1 with
  | .trapped .. => True
  | .ok a s => p ⟨e q.env a,s,after,fun b o => q.Q b (z.2.append o)⟩

@[expose] def bindAt {v : Run J B} (e : I → A → J)
    (head : Recipe I A r) (tail : Recipe J B v) :
    Recipe I B (fun i s =>
      let z := r i s
      match z.1 with
      | .trapped reason t => (.trapped reason t,z.2)
      | .ok x t =>
        let y := v (e i x) t
        (y.1,z.2.append y.2)) where
  next i s w :=
    let after := head.next i s w
    match (r i s).1 with
    | .trapped .. => after
    | .ok a t => tail.next (e i a) t after
  vcs :=
    pull (fun p q => p ⟨q.env,q.s,q.own,joinPost q (head.next q.env q.s q.own)⟩) head.vcs ++
    pull (fun p q => tailObligation r e (head.next q.env q.s q.own) p q) tail.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨first,last⟩ := holds_append.mp h
    have next := holds_pull.mp last
    obtain ⟨w',z',split,real,hi,post⟩ := head.sound ⟨q.env,q.s,q.own,joinPost q (head.next q.env q.s q.own)⟩
      (fun c hc => holds_pull.mp first c hc) f z hs hr
    dsimp only [tailObligation] at post real hi next ⊢
    cases out : (r q.env q.s).1 with
    | trapped reason t =>
      rw [out] at post real hi
      exact ⟨w',z',split,real,hi,post⟩
    | ok x t =>
      rw [out] at post real hi next
      change w' = head.next q.env q.s q.own at post
      subst w'
      obtain ⟨w'',z'',split',real',hi',post'⟩ := tail.sound
        ⟨e q.env x,t,head.next q.env q.s q.own,fun b o => q.Q b ((r q.env q.s).2.append o)⟩
        next f z' split real
      exact ⟨w'',z'',split',real',concrete_intact_trans hi hi',post'⟩

theorem bindAt_size {v : Run J B} (e : I → A → J)
    (head : Recipe I A r) (tail : Recipe J B v) :
    (bindAt e head tail).vcs.length = head.vcs.length + tail.vcs.length := by
  simp only [bindAt, pull, List.length_append, List.length_map]

@[expose] def Recipe.transport {s : Run I A} (b : Recipe I A r)
    (h : ∀ i x, r i x = s i x) : Recipe I A s where
  next := b.next
  vcs := b.vcs
  sound := by
    intro q hx
    have e := funext fun i => funext (h i)
    subst s
    exact b.sound q hx


/-- Total effects (commit and squeeze) have no failure edge. -/
@[expose] def effect (auth : MachineState → UmemView → Prop)
    (move : I → MachineState → UmemView → UmemView) (e : I → MachineState → J) (t : I → MachineState → MachineState)
    (obs : I → MachineState → Obs) (child : Recipe J A u) :
    Recipe I A (fun i s =>
      let z := u (e i s) (t i s)
      (z.1,(obs i s).append z.2)) where
  next i s w := child.next (e i s) (t i s) (move i s w)
  vcs :=
    single .commit (fun q => auth q.s q.own ∧ Evolves q.s (t q.env q.s) q.own (move q.env q.s q.own)) ++
    pull (fun p q =>
      p ⟨e q.env q.s,t q.env q.s,move q.env q.s q.own,fun z os => q.Q z ((obs q.env q.s).append os)⟩) child.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨ok,tail⟩ := holds_append.mp h
    obtain ⟨mid,hm,hr', hi⟩ := (holds_single.mp ok).2 f z hs hr
    obtain ⟨w',z',split,real,hi',post⟩ := child.sound
      ⟨e q.env q.s,t q.env q.s,move q.env q.s q.own,fun z os => q.Q z ((obs q.env q.s).append os)⟩
      (fun c hc => holds_pull.mp tail c hc) f mid hm hr'
    exact ⟨w',z',split,real,concrete_intact_trans hi hi',post⟩

/-- The term evaluator constructs and inspects tickets as data. The
spatial rule also demands the caller's matching, exclusive permit. -/
@[expose] def withSlot (park : Bool) (slot gen : I → Nat) (child : Recipe I A r) : Recipe I A r where
  next i s w := child.next i s (replaceLeaf (slotPath (slot i)) (afterSlot park (slot i) (gen i)) w)
  vcs := single .resource (fun q =>
    focus (slotPath (slot q.env)) q.own = .exclLeaf (beforeSlot park (slot q.env) (gen q.env))) ++
    pull (fun p q => p ⟨q.env,q.s,replaceLeaf (slotPath (slot q.env))
      (afterSlot park (slot q.env) (gen q.env)) q.own,q.Q⟩) child.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨check,tail⟩ := holds_append.mp h
    have owned := holds_single.mp check
    obtain ⟨mid,hm,real,_⟩ := slot_evolves (i := slot q.env) (g := gen q.env) q.s park owned f z hs hr
    exact child.sound ⟨q.env,q.s,_,q.Q⟩ (fun c hc => holds_pull.mp tail c hc) f mid hm real

/-- The two branches receive different environment types, each extended
by its own payload. Only the selected side's clauses have to fire. -/
@[expose] def routeSum {K : Type} {v : Run K A} (pick : I → Sum J K) (o : Obs)
    (left : Recipe J A u) (right : Recipe K A v) :
    Recipe I A (fun i s =>
      let z := match pick i with
        | .inl j => u j s
        | .inr k => v k s
      (z.1,o.append z.2)) where
  next i s w := match pick i with
    | .inl j => left.next j s w
    | .inr k => right.next k s w
  vcs :=
    pull (fun p q => ∀ j, pick q.env = .inl j →
      p ⟨j,q.s,q.own,fun z os => q.Q z (o.append os)⟩) left.vcs ++
    pull (fun p q => ∀ k, pick q.env = .inr k →
      p ⟨k,q.s,q.own,fun z os => q.Q z (o.append os)⟩) right.vcs
  sound := by
    intro q h f z hs hr
    obtain ⟨hl,hr'⟩ := holds_append.mp h
    dsimp only
    cases he : pick q.env with
    | inl j =>
      exact left.sound ⟨j,q.s,q.own,fun a os => q.Q a (o.append os)⟩
        (fun c hc => holds_pull.mp hl c hc j he) f z hs hr
    | inr k =>
      exact right.sound ⟨k,q.s,q.own,fun a os => q.Q a (o.append os)⟩
        (fun c hc => holds_pull.mp hr' c hc k he) f z hs hr



section PhaseReservations
open Aurora.Meta.ContextualDeLaM

/-- All syntactic commitment sites, expressed at the body's base offset.
A nested loop contributes its possible iterations without unrolling it. -/
@[expose] def phaseSites (S : AlgSig) : TermAlgebra S (fun _ _ _ _ _ _ => Nat → Prop) where
  ret := fun _ => False
  letNeed := fun _ k => k
  letPhi := fun _ l r i => l i ∨ r i
  letPair := fun _ k => k
  shiftCommit := fun {_ _ _ _ p _ _ _ _ _ _} _ k i => i = p ∨ k i
  squeezeChallenge := fun _ k => k
  readReg := id
  readPc := id
  memLoad := fun _ k => k
  memStore := fun _ _ k => k
  specCapCheck := fun _ k => k
  parCommit := fun _ _ k => k
  gammaMux := fun _ l r i => l i ∨ r i
  caseSum := fun _ l r i => l i ∨ r i
  thetaLoop := fun {_ _ _ _ _ _ _ _ _ d _} fuel _ step k i =>
    (∃ j, j < fuel ∧ ∃ m, step m ∧ i = m + j*d) ∨ k i
  bridgeCut := fun _ k => k
  parkCut := fun _ => False
  fillCut := fun _ _ k => k

variable {x y : Ty S} {stride : Nat}

@[expose] def Reserved (body : Term S Φ [⟨x,.lin,l⟩] p (p+stride) (.sum x y) l)
    (fuel base : Nat) : Prop :=
  ∀ m, foldBoxTerm (phaseSites S) body m →
    0 < stride ∧ p ≤ m ∧ m < p+stride ∧ base + p + fuel*stride ≤ 2^64

/-- Ordering also survives the UInt64 encoding in the public transcript.
Distinct iterations can select different arms and different sites. -/
theorem thetaLoop_phase_noncollision
    {body : Term S Φ [⟨x,.lin,l⟩] p (p+stride) (.sum x y) l}
    {fuel base i j m n : Nat} (st₁ st₂ : MachineState)
    (safe : Reserved body fuel base) (earlier : i < j) (bound : j < fuel)
    (first : foldBoxTerm (phaseSites S) body m) (second : foldBoxTerm (phaseSites S) body n) :
    let u := m + (rebase stride base i st₁).phaseOffset
    let v := n + (rebase stride base j st₂).phaseOffset
    0 < stride ∧ u < v ∧ UInt64.ofNat u ≠ UInt64.ofNat v := by
  obtain ⟨pos,_,upper,fit⟩ := safe m first
  obtain ⟨_,lower,last,_⟩ := safe n second
  have ioff := (phase_window base i stride fuel (Nat.lt_trans earlier bound)).2.2 st₁ pos
  have joff := (phase_window base j stride fuel bound).2.2 st₂ pos
  have ij : (i+1)*stride ≤ j*stride := Nat.mul_le_mul_right _ earlier
  have jf : (j+1)*stride ≤ fuel*stride := Nat.mul_le_mul_right _ bound
  rw [Nat.succ_mul] at ij jf
  dsimp only
  rw [ioff,joff]
  have lt : m + (base + i*stride) < n + (base + j*stride) := by omega
  have hi : n + (base + j*stride) < 2^64 := by omega
  refine ⟨pos,lt,fun eq => ?_⟩
  have he := congrArg UInt64.toNat eq
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans lt hi),
    Nat.mod_eq_of_lt hi] at he
  exact Nat.ne_of_lt lt he

/-- A committing body with a variable stride, including the unsafe zero case. -/
@[expose] def commitStep (stride : Nat) :
    Term stdAlgSig [] [⟨.unit,.lin,.pub⟩] 0 (0+stride) (.sum .unit .unit) .pub :=
  .shiftCommit (secA := .pub) .localProver 17 .omega (by decide)
    (.cons (g₁ := .zero) (g₂ := .lin) (by decide) rfl .nil)
    (.litUnit (.cons rfl .nil))
    (.ret (Nat.zero_le _) (.inl (.deltaVar (.there rfl (.here rfl rfl .nil)))))

theorem reservation_live :
    Reserved (commitStep 1) 2 7 ∧ ¬ Reserved (commitStep 0) 2 7 := by
  constructor
  · intro m h
    change m = 0 ∨ False at h
    obtain rfl := h.resolve_right id
    exact ⟨by decide,by decide,by decide,by decide⟩
  · intro h
    exact (Nat.lt_irrefl 0) (h 0 (.inl rfl)).1

end PhaseReservations

/-- A single invariant and two child recipes. Nested loads, stores and
ticket operations must pass the same authorization checks as outer ones. -/
@[expose] def checkedLoop {C : Type} {step : Run I (Sum A B)} {exit : Run J C}
    (body : Recipe I (Sum A B) step) (tail : Recipe J C exit)
    (enter : A → I) (leave : B → J) (stride fuel : Nat) (init : A)
    (s : MachineState) (w : UmemView) (Q : Post C) : Prop :=
  LoopConditions
    (fun a post st x => Holds body.vcs ⟨enter a,st,x,post⟩)
    (fun b post st x => Holds tail.vcs ⟨leave b,st,x,post⟩)
    stride fuel init s w Q

theorem checkedLoop_sound {C : Type} {step : Run I (Sum A B)} {exit : Run J C}
    {body : Recipe I (Sum A B) step} {tail : Recipe J C exit}
    {enter : A → I} {leave : B → J} {stride fuel : Nat} {init : A}
    {s : MachineState} {w : UmemView} {Q : Post C}
    (h : checkedLoop body tail enter leave stride fuel init s w Q) :
    LoopVC (fun a => step (enter a)) (fun b => exit (leave b)) stride fuel init s w Q := by
  obtain ⟨inv,R,initiation,done,exhaust,iter⟩ := h
  refine ⟨inv,R,initiation,done,exhaust,?_⟩
  intro i hi a st x hx f total split hr
  obtain ⟨u,z,hu,hz,ht,post⟩ := body.sound _ (iter i hi a st x hx) f total split hr
  refine ⟨u,z,hu,hz,ht,?_⟩
  dsimp only at post ⊢
  cases e : (step (enter a) (rebase stride s.phaseOffset i st)).1 with
  | trapped => rw [e] at post; exact post
  | ok v t =>
    rw [e] at post
    cases v with
    | inl => exact post
    | inr b => exact tail.sound ⟨leave b,_,_,_⟩ post

/-- Run just the ownership transformers along the actual loop exits when
a caller needs the join view. The loop VC itself stays invariant based. -/
@[expose] def loopNext {C : Type} {step : Run I (Sum A B)} {exit : Run J C}
    (body : Recipe I (Sum A B) step) (tail : Recipe J C exit)
    (enter : A → I) (leave : B → J) (stride base : Nat) :
    Nat → Nat → A → MachineState → UmemView → UmemView
  | 0, _, _, _, w => w
  | n+1, i, a, s, w =>
    let st := rebase stride base i s
    let mid := body.next (enter a) st w
    match (step (enter a) st).1 with
    | .trapped .. => mid
    | .ok (.inl a') t => loopNext body tail enter leave stride base n (i+1) a' t mid
    | .ok (.inr b) t => tail.next (leave b) (restore stride base t) mid

end Aurora.Core.Spatial
