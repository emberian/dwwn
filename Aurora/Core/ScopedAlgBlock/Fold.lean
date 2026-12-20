module

public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.ScopedFoldEngine
public import Aurora.Core.Levitation.Embedding

/-!
# A straight-line reading of the scoped fold

Each binding extends the wire map in constant time. The first output is the
returned scalar. Further outputs are commitment ports in execution order.
A blinded port exposes the algebraic masked scalar while its body continues
with the unmasked wire. The machine remains responsible for serialization,
phase offsets and the transcript sponge.
-/

public section
set_option backward.match.sparseCases false
namespace Aurora.Core.ScopedFoldEngine
open Syntax Levitation OpenHypergraph Aurora.Meta.HigherOrderNbe

variable {S : AlgSig} {Φ : IntCtx S} {Δ L R : LinCtx S}
  {p q : Nat} {a : Ty S} {s : SecrecyLabel}

namespace AlgBlock

abbrev Ports := Nat → Nat
@[expose] def push (i : Nat) (ws : Ports) : Ports
  | 0 => i
  | j+1 => ws j

/-- Reverse lists allow constant-time append in the forward pass.
The extension proof is erased by the compiler. -/
structure Draft (S : AlgSig) where
  next : Nat
  rev : HNet S

abbrev Build (S : AlgSig) := (g : Draft S) →
  Option (Nat × {t : Draft S // g.rev.edges ⊆ t.rev.edges})

@[expose] def reject : Build S := fun _ => none
@[expose] def port (w : Nat) : Build S := fun g => some (w, ⟨g, fun _ h => h⟩)

@[expose] def chain (f : Build S) (k : Nat → Build S) : Build S := fun g => do
  let (x, t) ← f g
  let (y, u) ← k x t.val
  return (y, ⟨u.val, fun _ h => u.property (t.property h)⟩)

@[expose] def emit (r : S.Regime) (s : SecrecyLabel) (op : HOp S)
    (args : List Nat) : Build S := fun g =>
  let n := g.next
  let t := { g.rev with
    wires := ⟨.alg r, .omega, s⟩ :: g.rev.wires
    edges := ⟨op,args,[n]⟩ :: g.rev.edges }
  some (n, ⟨⟨n+1,t⟩, fun _ h => List.mem_cons_of_mem _ h⟩)

@[expose] def binary (r : S.Regime) (s : SecrecyLabel) (op : AlgBinOp) (x y : Nat) :
    Build S :=
  match op with
  | .add => emit r s (.add r) [x,y]
  | .mul => emit r s (.mul r) [x,y]
  | .sub => chain (emit r s (.neg r) [y]) fun z => emit r s (.add r) [x,z]

/-- Materialize a scalar once before sharing the result of a binding.
A linear input is read only by this gate, including when the commitment
and the body both observe the value. -/
@[expose] def share (a : Ty S) (s : SecrecyLabel) (x : Nat) : Build S :=
  match a with
  | .alg r => emit r s (.copy r 1) [x]
  | _ => port x

/-- The new pad is an external input. Its index never enters the
continuation's variable maps. -/
@[expose] def commit (a : Ty S) (s : SecrecyLabel) (holder : CommitHolder)
    (tag : UInt64) (phase msg : Nat) : Build S := fun g =>
  match a with
  | .alg r =>
    if s == .pub && holder == .localProver then
      some (msg, ⟨{ g with rev := { g.rev with outputs := msg :: g.rev.outputs } },
        fun _ h => h⟩)
    else
      let pad := g.next
      let mask := pad+1
      let t : HNet S := {
        wires := ⟨.alg r,.omega,.pub⟩ :: ⟨.alg r,.linExact,.hid⟩ :: g.rev.wires
        edges := ⟨.blindCommit r holder tag phase,[msg,pad],[mask]⟩ :: g.rev.edges
        inputs := pad :: g.rev.inputs
        padInputs := pad :: g.rev.padInputs
        outputs := mask :: g.rev.outputs }
      some (msg, ⟨⟨mask+1,t⟩, fun _ h => List.mem_cons_of_mem _ h⟩)
  | _ => none

abbrev Code (S : AlgSig) := Ports → Ports → Build S

@[expose] def expr : {Δ : LinCtx S} → {a : Ty S} → {s : SecrecyLabel} →
    Expr S Φ Δ a s → Code S
  | _, _, s, .litAlg r x _ => fun _ _ => emit r s (.const r x) []
  | _, _, _, .phiVar v _ => fun f _ => port (f (phiVarToIdx v))
  | _, _, _, .deltaVar v => fun _ d => port (d (deltaVarToIdx v))
  | _, _, _, .weakenSec _ e | _, _, _, .readCommitted e => expr e
  | _, _, s, .algScale (r := r) k e => fun f d =>
    chain (expr e f d) fun x => emit r s (.scale r k) [x]
  | _, _, s, .algNeg (r := r) e => fun f d =>
    chain (expr e f d) fun x => emit r s (.neg r) [x]
  | _, _, s, .algBin (r := r) op _ e t => fun f d =>
    chain (expr e f d) fun x => chain (expr t f d) fun y => binary r s op x y
  | _, _, _, .litUnit .. | _, _, _, .litBool .. | _, _, _, .litWord ..
  | _, _, _, .litAddr .. | _, _, _, .litCap .. | _, _, _, .bvBin ..
  | _, _, _, .bvUlt .. | _, _, _, .wordToAddr .. | _, _, _, .addrOffset ..
  | _, _, _, .pair .. | _, _, _, .inl .. | _, _, _, .inr ..
  | _, _, _, .virtLift .. | _, _, _, .virtPullbackLin .. | _, _, _, .virtAdd ..
  | _, _, _, .virtMul .. | _, _, _, .forceVirt .. => fun _ _ => reject
termination_by structural _ _ _ e => e

@[expose] def term : {Φ : IntCtx S} → {Δ : LinCtx S} → {p q : Nat} →
    {a : Ty S} → {s : SecrecyLabel} → Term S Φ Δ p q a s → Code S
  | _, _, _, _, _, _, .ret _ e => expr e
  | _, _, _, _, _, _, .letNeed (a := a) (secA := s) _ _ _ e k => fun f d =>
    chain (expr e f d) fun x => chain (share a s x) fun y => term k f (push y d)
  | _, _, _, _, _, _, .letPhi (a := a) _ t k => fun f d =>
    chain (term t f d) fun x => chain (share a .pub x) fun y => term k (push y f) d
  | _, _, p, _, _, _, .shiftCommit (a := a) (secA := s) holder tag _ _ _ e k => fun f d =>
    chain (expr e f d) fun x =>
    chain (share a s x) fun z => chain (commit a s holder tag p z) fun y => term k f (push y d)
  | _, _, _, _, _, _, .letPair .. | _, _, _, _, _, _, .squeezeChallenge ..
  | _, _, _, _, _, _, .readReg .. | _, _, _, _, _, _, .readPc ..
  | _, _, _, _, _, _, .memLoad .. | _, _, _, _, _, _, .memStore ..
  | _, _, _, _, _, _, .parCommit .. | _, _, _, _, _, _, .gammaMux ..
  | _, _, _, _, _, _, .thetaLoop .. | _, _, _, _, _, _, .specCapCheck ..
  | _, _, _, _, _, _, .bridgeCut .. | _, _, _, _, _, _, .parkCut ..
  | _, _, _, _, _, _, .fillCut .. | _, _, _, _, _, _, .caseSum .. => fun _ _ => reject
termination_by structural _ _ _ _ _ _ t => t

@[expose] def start (Φ : IntCtx S) (Δ : LinCtx S) : Draft S :=
  let ins : List (WireDecl S) := (Φ.map fun z => ⟨z.1,.omega,z.2⟩) ++
    (Δ.filterMap fun e => if e.grade == .zero then none else some ⟨e.ty,e.grade,e.sec⟩)
  ⟨ins.length, ⟨ins.reverse, [], (List.range ins.length).reverse, [], []⟩⟩

@[expose] def slots (base : Nat) : LinCtx S → Ports
  | [] => fun _ => base
  | e :: es => push base (slots (if e.grade == .zero then base else base+1) es)

@[expose] def finish (w : Nat) (g : Draft S) : HNet S :=
  ⟨g.rev.wires.reverse, g.rev.edges.reverse, g.rev.inputs.reverse,
    g.rev.padInputs.reverse, w :: g.rev.outputs.reverse⟩

end AlgBlock

open AlgBlock

@[expose] def emitBlock {r : S.Regime}
    (t : Term S Φ Δ p q (.alg r) s) : Option (HNet S) :=
  (term t id (slots Φ.length Δ) (start Φ Δ)).map fun z => finish z.1 z.2.val


namespace AlgBlock

abbrev Wires (S : AlgSig) := (r : S.Regime) → RegimeAssign S r

variable (v : Wires S)

/-- Obtain each gate's input and output equations from an actual run,
in every regime. The target is read after the simultaneous assignment. -/
@[expose] def equation (e : HEdge S) : Prop :=
  ∀ r, ∃ pre post, step r pre e = some post ∧
    (∀ i ∈ e.srcs, pre i = v r i) ∧ (∀ i ∈ e.tgts, post i = v r i)

variable {v}

theorem equation.constant {r : S.Regime} {k : S.Carrier r} {i}
    (h : equation v ⟨.const r k,[],[i]⟩) : v r i = k := by
  obtain ⟨u,w,step',_,out⟩ := h r
  have hr : rows (Sig := S) ⟨.const r k,[],[i]⟩ = some [(i,[.lit r k])] := rfl
  simp [step, hr, Monomial.value, (S.ring r).add_zero] at step'
  subst w
  simpa using (out i List.mem_cons_self).symm

theorem equation.scale {r : S.Regime} {k : S.Carrier r} {x i}
    (h : equation v ⟨.scale r k,[x],[i]⟩) : v r i = (S.ring r).mul k (v r x) := by
  obtain ⟨u,w,step',ins,out⟩ := h r
  simp [step, Monomial.value, (S.ring r).add_zero] at step'
  subst w
  simpa [ins x List.mem_cons_self] using (out i List.mem_cons_self).symm

theorem equation.copy {r : S.Regime} {x i}
    (h : equation v ⟨.copy r 1,[x],[i]⟩) : v r i = v r x := by
  have eq : equation v ⟨.scale r (S.ring r).one,[x],[i]⟩ := h
  exact eq.scale.trans ((S.ring r).one_mul _)

theorem equation.neg {r : S.Regime} {x i}
    (h : equation v ⟨.neg r,[x],[i]⟩) : v r i = (S.ring r).neg (v r x) := by
  obtain ⟨u,w,step',ins,out⟩ := h r
  have hr : rows (Sig := S) ⟨.neg r,[x],[i]⟩ =
      some [(i,[.lin r ((S.ring r).neg (S.ring r).one) x])] := rfl
  simp [step, hr, Monomial.value, (S.ring r).add_zero,
    (S.ring r).ringMul_neg_left, (S.ring r).one_mul] at step'
  subst w
  simpa [ins x List.mem_cons_self] using (out i List.mem_cons_self).symm

theorem equation.add {r : S.Regime} {x y i}
    (h : equation v ⟨.add r,[x,y],[i]⟩) : v r i = (S.ring r).add (v r x) (v r y) := by
  obtain ⟨u,w,step',ins,out⟩ := h r
  simp [step, Monomial.value, (S.ring r).add_zero] at step'
  subst w
  simpa [ins x List.mem_cons_self, ins y (by simp)] using (out i List.mem_cons_self).symm

theorem equation.mul {r : S.Regime} {x y i}
    (h : equation v ⟨.mul r,[x,y],[i]⟩) : v r i = (S.ring r).mul (v r x) (v r y) := by
  obtain ⟨u,w,step',ins,out⟩ := h r
  simp [step, Monomial.value, (S.ring r).add_zero] at step'
  subst w
  simpa [ins x List.mem_cons_self, ins y (by simp)] using (out i List.mem_cons_self).symm

variable (v)

@[expose] def Represents : (a : Ty S) → a.denote → Nat → Prop
  | .alg r, x, w => v r w = x
  | .downPos t, x, w => Represents t x.val w
  | _, _, _ => False

@[expose] def Globals : {Φ : IntCtx S} → PhiEnv Φ → Ports → Prop
  | _, .nil, _ => True
  | _, .cons (ty := t) x φ, f =>
      Represents v t x (f 0) ∧ Globals φ (fun i => f (i+1))

@[expose] def Live (a : Ty S) (s : SecrecyLabel) (g : FIPGrade)
    (x : EntryDenote ⟨a,g,s⟩) (w : Nat) : Prop :=
  ∀ hx : (g == .zero) = false,
    Represents v a (cast (by unfold EntryDenote; rw [hx]; rfl) x) w

@[expose] def Locals : {Δ : LinCtx S} → DeltaEnv Δ → Ports → Prop
  | _, .nil, _ => True
  | _, .cons (e := ⟨a,g,s⟩) x δ, d =>
      Live v a s g x (d 0) ∧ Locals δ (fun i => d (i+1))

variable {v} {f d : Ports} {φ : PhiEnv Φ} {δ : DeltaEnv Δ}

theorem Globals.lookup (h : Globals v φ f) (i : PhiVar Φ a s) :
    Represents v a (lookupPhi φ i) (f (phiVarToIdx i)) := by
  induction i generalizing f with
  | here => cases φ; exact h.1
  | there _ ih => cases φ; exact ih (f := fun i => f (i+1)) h.2

theorem Locals.lookup (h : Locals v δ d) (i : DeltaVar Δ a s) :
    Represents v a (lookupDelta δ i) (d (deltaVarToIdx i)) := by
  induction i generalizing d with
  | here hl _ _ => cases δ; exact h.1 (grade_ne_zero_of_sub_lin hl)
  | @there e _ _ _ _ _ ih =>
    cases e
    cases δ
    exact ih (d := fun i => d (i+1)) h.2

theorem Locals.extend {x : a.denote} {w : Nat} (h : Locals v δ d)
    (g : FIPGrade) (s : SecrecyLabel) (hx : Represents v a x w) :
    Locals v (.cons (mkEntryVal (ty := a) (sec := s) g x) δ) (push w d) := by
  refine ⟨?_, h⟩
  intro hg
  unfold mkEntryVal
  rw [dite_eq_right (Bool.eq_false_iff.mp hg), cast_cast]
  exact hx

theorem Locals.split (h : Locals v δ d) (sp : SplitCtx L R Δ) :
    Locals v (splitDeltaEnv sp δ).1 d ∧ Locals v (splitDeltaEnv sp δ).2 d := by
  induction sp generalizing d with
  | nil => cases δ; exact ⟨trivial,trivial⟩
  | cons hn hs _ ih =>
    cases δ
    obtain ⟨hl,hr⟩ := ih (d := fun i => d (i+1)) h.2
    refine ⟨⟨?_,hl⟩,⟨?_,hr⟩⟩
    · intro hg
      simp only [dite_eq_right (Bool.eq_false_iff.mp hg), cast_cast]
      exact h.1 (split_left_nonzero hg hn hs)
    · intro hg
      simp only [dite_eq_right (Bool.eq_false_iff.mp hg), cast_cast]
      exact h.1 (split_right_nonzero hg hn hs)

@[expose] def Correct (v : Wires S) (c : Build S) (P : Nat → Prop) : Prop :=
  ∀ g w z, c g = some (w,z) → (∀ e ∈ z.val.rev.edges, equation v e) → P w

variable {c : Build S} {P Q : Nat → Prop}

theorem Correct.thenDo {k : Nat → Build S} (hc : Correct v c P)
    (hk : ∀ w, P w → Correct v (k w) Q) : Correct v (chain c k) Q := by
  intro g w z h he
  unfold chain at h
  obtain ⟨⟨x,t⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y,u⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact hk x (hc _ _ _ hx (fun e hm => he e (u.property hm))) _ _ _ hy he

theorem correct_port {w} (h : P w) : Correct v (port w) P := by
  intro g i z hi _
  cases hi
  exact h

theorem correct_emit {r : S.Regime} {op : HOp S} {args : List Nat}
    (h : ∀ i, equation v ⟨op,args,[i]⟩ → P i) :
    Correct v (emit r s op args) P := by
  intro g i z hi he
  cases hi
  exact h _ (he _ List.mem_cons_self)

theorem correct_share {x : Nat} {u : a.denote} (h : Represents v a u x) :
    Correct v (share a s x) (Represents v a u) := by
  cases a
  case alg => exact correct_emit (fun _ e => e.copy.trans h)
  all_goals exact correct_port h

theorem correct_commit (a : Ty S) (holder : CommitHolder) (tag : UInt64) (phase x : Nat) :
    Correct v (commit a s holder tag phase x) (fun w => w = x) := by
  intro g i z hi _
  unfold commit at hi
  split at hi
  · split at hi <;> cases hi <;> rfl
  · contradiction

theorem correct_binary (r : S.Regime) (op : AlgBinOp) (x y : Nat) :
    Correct v (binary r s op x y) (fun w => v r w = evalAlgBin r op (v r x) (v r y)) := by
  cases op with
  | add => exact correct_emit (fun _ h => h.add)
  | mul => exact correct_emit (fun _ h => h.mul)
  | sub =>
    unfold binary
    refine Correct.thenDo (P := fun w => v r w = (S.ring r).neg (v r y))
      (correct_emit fun _ h => h.neg) ?_
    intro w hw
    exact correct_emit fun _ h => h.add.trans (congrArg ((S.ring r).add (v r x)) hw)


theorem Correct.imp (hc : Correct v c P) (h : ∀ w, P w → Q w) : Correct v c Q :=
  fun g w z ok sat => h w (hc g w z ok sat)

theorem correct_reject : Correct v reject P := fun _ _ _ h => nomatch h

@[expose] def reading (S : AlgSig) : ScopedInterp S where
  E := fun _ _ _ _ => Code S
  W := fun _ _ => Unit
  T := fun _ _ _ _ _ _ => Code S
  expr := expr
  writes := fun _ => ()
  term := term

@[expose] def transfer (v : Wires S) : ScopedTransfer (source S) (reading S) where
  expr := fun _ _ a _ => ⟨fun e code => ∀ φ δ f d, Globals v φ f → Locals v δ d →
    Correct v (code f d) (Represents v a (evalExpr φ δ e))⟩
  writes := fun _ _ => ⟨fun _ _ => True⟩
  term := fun _ _ _ _ a _ => ⟨fun t code => ∀ φ δ f d, Globals v φ f → Locals v δ d →
    ∀ st, Correct v (code f d) fun w =>
      ∃ x st', (evalSem φ δ st t).1 = .ok x st' ∧ Represents v a x w⟩

open ScopedTransfer

theorem fusion (v : Wires S) : ScopedFusion (transfer v) where
  exprLaw := by
    intro Φ Δ a s e h φ δ f d hf hd
    cases e <;> simp only [exprKids, E, transfer, source, reading, id, expr] at h ⊢
    case litAlg => exact correct_emit fun _ h => h.constant
    case phiVar => exact correct_port (hf.lookup _)
    case deltaVar => exact correct_port (hd.lookup _)
    case weakenSec | readCommitted => exact h φ δ f d hf hd
    case algScale | algNeg =>
      refine (h φ δ f d hf hd).thenDo ?_
      intro x hx
      simp only [evalExpr, Represents] at hx ⊢
      rw [← hx]
      first | exact correct_emit fun _ h => h.scale | exact correct_emit fun _ h => h.neg
    case algBin op sp x y =>
      obtain ⟨hl,hr⟩ := hd.split sp
      refine (h.1 φ _ f d hf hl).thenDo fun i hi =>
        (h.2 φ _ f d hf hr).thenDo fun j hj => ?_
      simp only [evalExpr, Represents] at hi hj ⊢
      rw [← hi, ← hj]
      exact correct_binary _ _ _ _
    all_goals exact correct_reject
  writeLaw := fun _ _ => trivial
  termLaw := by
    intro Φ Δ p q a s t h φ δ f d hf hd st
    cases t <;> simp only [termKids, E, T, transfer, source, reading, id, term] at h ⊢
    case ret =>
      exact (h φ δ f d hf hd).imp fun _ hw => ⟨_,_,rfl,hw⟩
    case letNeed g _ _ sp _ =>
      obtain ⟨hl,hr⟩ := hd.split sp
      exact (h.1 φ _ f d hf hl).thenDo fun i hi =>
        (correct_share hi).thenDo fun _ hy => h.2 φ _ f _ hf (hr.extend g _ hy) st
    case letPhi sp _ _ =>
      obtain ⟨hl,hr⟩ := hd.split sp
      refine (h.1 φ _ f d hf hl st).thenDo ?_
      rintro i ⟨x,t,hx,hi⟩
      refine (correct_share hi).thenDo fun z hz => ?_
      refine (h.2 (.cons x φ) _ (push z f) d ⟨hz,hf⟩ hr t).imp ?_
      rintro j ⟨y,u,hy,hj⟩
      refine ⟨y,u,?_,hj⟩
      simp only [evalSem, hx]
      exact hy
    case shiftCommit holder tag g _ rhs sp _ =>
      obtain ⟨hl,hr⟩ := hd.split sp
      refine (h.1 φ _ f d hf hl).thenDo fun i hi =>
        (correct_share hi).thenDo fun z hz => (correct_commit _ _ _ _ _).thenDo ?_
      rintro _ rfl
      simp only [evalSem]
      exact h.2 φ _ f _ hf (hr.extend (a := .downPos _)
        (x := CommittedCell.mk (evalExpr φ (splitDeltaEnv sp δ).1 rhs) (p + st.phaseOffset))
        g _ hz) _
    all_goals exact correct_reject

end AlgBlock

/-- The command returns successfully, and the designated result wire agrees
with the actual intrinsic interpreter for every matching input environment. -/
theorem emitBlock_equations {r : S.Regime}
    (t : Term S Φ Δ p q (.alg r) s) (net : HNet S) (v : Wires S)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (compiled : emitBlock t = some net)
    (globals : Globals v φ id) (locals : Locals v δ (slots Φ.length Δ))
    (sat : ∀ e ∈ net.edges, equation v e) :
    ∃ w st', net.outputs.head? = some w ∧ (evalSem φ δ st t).1 = .ok (v r w) st' := by
  unfold emitBlock at compiled
  obtain ⟨⟨w,z⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp compiled
  obtain ⟨x,u,hx,hw⟩ := (fusion v).fundamental t φ δ _ _ globals locals st _ _ _ ok
    (fun e he => sat e (List.mem_reverse.mpr he))
  exact ⟨w,u,rfl,hx.trans (congrArg (fun x => Aurora.Prelude.StepOutcome.ok x u) (Eq.symm hw))⟩


end Aurora.Core.ScopedFoldEngine
