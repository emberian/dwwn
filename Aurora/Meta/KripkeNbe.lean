module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeEval
public import Aurora.Meta.PolyValid

/-!
# Fundamental theorem for staged evaluation

Related closures remain related in every future world. Persistent weakening
must respect lookup, while extending a wire prefix must preserve the actual
values of all live cells. Reference evaluation is pointwise in the original
object environment. In particular, it cannot observe the layout of either
world or generate any of the code whose correctness is being proved.
-/

public section

-- Use direct eliminators, avoiding the dependency of sparse dispatch on Nat.land.
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Meta.Stage
open Aurora.Meta.ContextualDeLaM


variable {Sig : AlgSig} {Φ Ψ Χ : IntCtx Sig} {k l : Nat}
  {τ : HoMTy Sig} {Γ : List (HoMTy Sig)} {φ : PhiEnv Φ} {ψ : PhiEnv Ψ}
  {W V : HubWorld Sig}

@[expose] def RelHoM {Φ : IntCtx Sig} {k : Nat} (φ : PhiEnv Φ) (W : HubWorld Sig) :
    (a : HoMTy Sig) → HoSemAt Sig Φ k a → HoDen Sig a → Prop
  | .mUnit, v, d | .mBool, v, d | .mNat, v, d | .mWord64, v, d
  | .mRing _, v, d | .mRingDict _, v, d | .box .., v, d => v = d
  | .mProd a b, x, y => RelHoM φ W a x.1 y.1 ∧ RelHoM φ W b x.2 y.2
  | .mSum a b, x, y =>
    match x, y with
    | .inl u, .inl v => RelHoM φ W a u v
    | .inr u, .inr v => RelHoM φ W b u v
    | _, _ => False
  | .mArr a b, f, g =>
    ∀ {Ψ l} (ρ : PhiRen Φ Ψ) (h : k ≤ l) (ψ : PhiEnv Ψ) (V : HubWorld Sig),
      φ = ρ.pull ψ → HubExt k W V → ∀ x y, RelHoM (k := l) ψ V a x y →
        RelHoM (k := l) ψ V b (f ρ h x) (g y)
  | .code _, t, d => ∀ st, evalSem φ .nil st t = d st
  | .pureCode _, e, d => evalExpr φ .nil e = d
  | .hubAtom r _, i, x => W r i.val = x
  | .polyGen .., g, v => PolyValid φ W g v.value v.plan

inductive RelHoEnv {Φ : IntCtx Sig} {k : Nat} (φ : PhiEnv Φ) (W : HubWorld Sig) :
    {Γ : List (HoMTy Sig)} → HoSemEnvAt Sig Φ k Γ → HoDenEnv Sig Γ → Prop where
  | nil : RelHoEnv φ W .nil .nil
  | cons {Γ a} {x : HoSemAt Sig Φ k a} {y : HoDen Sig a}
      {xs : HoSemEnvAt Sig Φ k Γ} {ys : HoDenEnv Sig Γ} :
      RelHoM φ W a x y → RelHoEnv φ W xs ys → RelHoEnv φ W (.cons x xs) (.cons y ys)

theorem RelHoM.wk (ρ : PhiRen Φ Ψ) (h : k ≤ l) (hp : φ = ρ.pull ψ) (he : HubExt k W V)
    {x : HoSemAt Sig Φ k τ} {y : HoDen Sig τ} (hx : RelHoM φ W τ x y) :
    RelHoM ψ V τ (wkAt ρ h τ x) y := by
  subst φ
  induction τ with
  | mUnit | mBool | mNat | mWord64 | mRing | mRingDict | box => exact hx
  | mProd _ _ ih₁ ih₂ => exact ⟨ih₁ hx.1, ih₂ hx.2⟩
  | mSum a b ih₁ ih₂ =>
    change Sum (HoSemAt Sig Φ k a) (HoSemAt Sig Φ k b) at x
    change Sum (HoDen Sig a) (HoDen Sig b) at y
    cases x <;> cases y
    · exact ih₁ hx
    · exact False.elim hx
    · exact False.elim hx
    · exact ih₂ hx
  | mArr a b _ _ =>
    intro Χ m σ h' χ U hp' he'
    exact hx (σ.comp ρ) (Nat.le_trans h h') χ U (congrArg ρ.pull hp') (HubExt.trans h he he')
  | code t => exact fun st => (walk_sound copy_sound ρ ψ .nil st x).trans (hx st)
  | pureCode t => exact (elimBoxExpr_sound copy_sound ρ ψ .nil x).trans hx
  | hubAtom r _ => exact (he r x.val x.isLt).trans hx
  | polyGen => exact PolyValid.wk ρ h rfl he hx

theorem RelHoEnv.wk (ρ : PhiRen Φ Ψ) (h : k ≤ l) (hp : φ = ρ.pull ψ) (he : HubExt k W V)
    {xs : HoSemEnvAt Sig Φ k Γ} {ys : HoDenEnv Sig Γ} (hs : RelHoEnv φ W xs ys) :
    RelHoEnv ψ V (wkEnv ρ h xs) ys := by
  induction hs with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hx.wk ρ h hp he) ih

theorem RelHoEnv.get {xs : HoSemEnvAt Sig Φ k Γ} {ys : HoDenEnv Sig Γ}
    (hs : RelHoEnv φ W xs ys) (v : HoMVar Sig Γ τ) : RelHoM φ W τ (xs.get v) (ys.get v) := by
  induction hs with
  | nil => cases v
  | cons hx _ ih => cases v with
    | here => exact hx
    | there v => exact ih v

private theorem relIter (n : Nat)
    {f : HoSemAt Sig Φ k τ → HoSemAt Sig Φ k τ} {g : HoDen Sig τ → HoDen Sig τ}
    {x : HoSemAt Sig Φ k τ} {y : HoDen Sig τ}
    (hf : ∀ a b, RelHoM (k := k) φ W τ a b → RelHoM φ W τ (f a) (g b))
    (hx : RelHoM φ W τ x y) : RelHoM φ W τ (iterateN n f x) (iterateN n g y) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hf _ _ ih

private theorem relChoice {x y : Bool} (hc : x = y)
    {a b : HoSemAt Sig Φ k τ} {c d : HoDen Sig τ}
    (hl : RelHoM φ W τ a c) (hr : RelHoM φ W τ b d) :
    RelHoM φ W τ (if x then a else b) (if y then c else d) := by
  subst y
  cases x
  · exact hr
  · exact hl

private theorem relCase {a b : HoMTy Sig}
    {x : HoSemAt Sig Φ k (.mSum a b)} {y : HoDen Sig (.mSum a b)}
    {f : HoSemAt Sig Φ k a → HoSemAt Sig Φ k τ} {u : HoDen Sig a → HoDen Sig τ}
    {g : HoSemAt Sig Φ k b → HoSemAt Sig Φ k τ} {v : HoDen Sig b → HoDen Sig τ}
    (hs : RelHoM φ W (.mSum a b) x y)
    (hl : ∀ l r, RelHoM φ W a l r → RelHoM φ W τ (f l) (u r))
    (hr : ∀ l r, RelHoM φ W b l r → RelHoM φ W τ (g l) (v r)) :
    RelHoM φ W τ (Sum.elim f g x) (Sum.elim u v y) := by
  change Sum (HoSemAt Sig Φ k a) (HoSemAt Sig Φ k b) at x
  change Sum (HoDen Sig a) (HoDen Sig b) at y
  cases x <;> cases y
  · exact hl _ _ hs
  · exact False.elim hs
  · exact False.elim hs
  · exact hr _ _ hs

private theorem relLet {a b : Ty Sig} {x : Term Sig Φ [] 0 0 a .pub}
    {body : Term Sig ((a,.pub) :: Φ) [] 0 0 b .pub}
    {d : HoDen Sig (.code a)} {f : a.denote → HoDen Sig (.code b)}
    (hx : ∀ st, evalSem φ .nil st x = d st)
    (hk : ∀ v st, evalSem (.cons v φ) .nil st body = f v st) (st : MachineState) :
    evalSem φ .nil st (.letPhi .nil x body) =
      (let (out, obs) := d st
       match out with
       | .trapped reason stopped => (.trapped reason stopped, obs)
       | .ok v next =>
         let (ans, more) := f v next
         (ans, StepObs.append obs more)) := by
  simp only [evalSem, splitDeltaEnv, hx, hk]
  cases (d st).1 <;> rfl

private theorem polyCongr {r : Sig.Regime} {s : SecrecyLabel}
    {x y : Sig.Carrier r} {g : PolyGen Φ k r s (.alg r)}
    {d : PolyPlan} (eq : x = y) (hv : PolyValid φ W g x d) : PolyValid φ W g y d := by
  subst y
  exact hv

private theorem congrThree {A B C D : Type} (f : A → B → C → D)
    {x y : A} {u v : B} {a b : C} (hx : x = y) (hu : u = v) (ha : a = b) :
    f x u a = f y v b := congr (congr (congrArg f hx) hu) ha

private theorem congrTwo {A B C : Type} (f : A → B → C) {x y : A} {u v : B}
    (hx : x = y) (hu : u = v) : f x u = f y v := congr (congrArg f hx) hu

/- The substitution is arbitrary. Applying a closure after an extension
reindexes the original object environment by *composition*. -/
set_option maxHeartbeats 1200000 in
theorem evalAt_rel (t : HoMTerm Sig Φ Γ τ) :
    ∀ {Ψ : IntCtx Sig} {k : Nat} (ι : PhiRen Φ Ψ) (ψ : PhiEnv Ψ) (W : HubWorld Sig)
      (xs : HoSemEnvAt Sig Ψ k Γ) (ys : HoDenEnv Sig Γ),
      RelHoEnv ψ W xs ys →
      RelHoM ψ W τ (evalAt ι xs t) (denoteHoM (ι.pull ψ) ys t) := by
  induction t <;> intro Ψ k ι ψ W xs ys h
  case var v => exact h.get v
  case litUnit | litBool | litNat | litWord64 | litRing | ringDictOf | boxQuote => rfl
  case addNat ia ib => exact congrTwo Nat.add (ia ι ψ W xs ys h) (ib ι ψ W xs ys h)
  case mixWord64 ia ib => exact congrTwo journalMix64 (ia ι ψ W xs ys h) (ib ι ψ W xs ys h)
  case dictZero ih => exact congrArg RingDictVal.zero (ih ι ψ W xs ys h)
  case dictOne ih => exact congrArg RingDictVal.one (ih ι ψ W xs ys h)
  case dictNeg idict ia => exact congrTwo RingDictVal.neg (idict ι ψ W xs ys h) (ia ι ψ W xs ys h)
  case dictAdd idict ia ib =>
    exact congrThree RingDictVal.add (idict ι ψ W xs ys h) (ia ι ψ W xs ys h)
      (ib ι ψ W xs ys h)
  case dictMul idict ia ib =>
    exact congrThree RingDictVal.mul (idict ι ψ W xs ys h) (ia ι ψ W xs ys h)
      (ib ι ψ W xs ys h)
  case lam ih =>
    intro Χ l σ hl χ V hp he x y hx
    subst ψ
    exact ih (σ.comp ι) χ V _ _ (.cons hx (h.wk σ hl rfl he))
  case app iff' ia =>
    exact iff' ι ψ W xs ys h (.refl Ψ) (Nat.le_refl k) ψ W rfl (.refl k W) _ _ (ia ι ψ W xs ys h)
  case pair ia ib => exact ⟨ia ι ψ W xs ys h, ib ι ψ W xs ys h⟩
  case fst ih => exact (ih ι ψ W xs ys h).1
  case snd ih => exact (ih ι ψ W xs ys h).2
  case inl ih | inr ih => exact ih ι ψ W xs ys h
  case caseSum scrut left right ih il ir =>
    exact relCase
      (f := fun x => evalAt ι (.cons x xs) left) (u := fun y => denoteHoM (ι.pull ψ) (.cons y ys) left)
      (g := fun x => evalAt ι (.cons x xs) right) (v := fun y => denoteHoM (ι.pull ψ) (.cons y ys) right)
      (ih ι ψ W xs ys h)
      (fun x y hx => il ι ψ W _ _ (.cons hx h)) (fun x y hx => ir ι ψ W _ _ (.cons hx h))
  case iteBool ic il ir =>
    exact relChoice (ic ι ψ W xs ys h) (il ι ψ W xs ys h) (ir ι ψ W xs ys h)
  case ifZeroNat ic il ir =>
    exact relChoice (congrArg (fun n : Nat => n == 0) (ic ι ψ W xs ys h))
      (il ι ψ W xs ys h) (ir ι ψ W xs ys h)
  case foldNat n init step ii is' =>
    exact relIter n (f := evalAt ι xs step (.refl Ψ) (Nat.le_refl k))
      (g := denoteHoM (ι.pull ψ) ys step)
      (is' ι ψ W xs ys h (.refl Ψ) (Nat.le_refl k) ψ W rfl (.refl k W)) (ii ι ψ W xs ys h)
  case codePhiVar v =>
    exact polyCongr (ι.lookup v ψ) (PolyValid.input (k := k) ψ W (ι.var v))
  case codeConst r s c ih =>
    have hc : evalAt ι xs c = denoteHoM (ι.pull ψ) ys c := ih ι ψ W xs ys h
    change PolyValid ψ W (PolyGen.const (r := r) (s := s) (k := k) (evalAt ι xs c)) (denoteHoM (ι.pull ψ) ys c) (.pure 0)
    rw [← hc]
    exact PolyValid.const ψ W (evalAt ι xs c)
  case codeHub r s x ih =>
    have hx : W r (evalAt ι xs x).val = denoteHoM (ι.pull ψ) ys x := ih ι ψ W xs ys h
    change PolyValid ψ W (PolyGen.hub (r := r) (s := s) (evalAt ι xs x)) (denoteHoM (ι.pull ψ) ys x) .hub
    rw [← hx]
    exact PolyValid.hub ψ W (evalAt ι xs x)
  case codeBin op tl tr x y ix iy => exact PolyValid.bin op tl tr (ix ι ψ W xs ys h) (iy ι ψ W xs ys h)
  case codeNeg ih => exact PolyValid.neg (ih ι ψ W xs ys h)
  case codeScale r s c x ic ix =>
    have hc : evalAt ι xs c = denoteHoM (ι.pull ψ) ys c := ic ι ψ W xs ys h
    change PolyValid ψ W (PolyGen.scale (evalAt ι xs c) (evalAt ι xs x))
      ((Sig.ring r).mul (denoteHoM (ι.pull ψ) ys c) (denoteHoM (ι.pull ψ) ys x).value)
      (denoteHoM (ι.pull ψ) ys x).plan
    rw [← hc]
    exact PolyValid.scale (evalAt ι xs c) (ix ι ψ W xs ys h)
  case codePair ix iy => exact PolyValid.pair (ix ι ψ W xs ys h) (iy ι ψ W xs ys h)
  case codeLetHub r s a tag rhs body ix ib =>
    refine PolyValid.letHub tag (body := fun {_ _} σ hl i =>
        evalAt (σ.comp ι) (.cons (a := .hubAtom r s) i (wkEnv σ hl xs)) body) (ix ι ψ W xs ys h) ?_
    intro Χ l σ hl i χ V hp he hi
    subst ψ
    exact ib (σ.comp ι) χ V _ _ (.cons hi (h.wk σ hl rfl he))
  case splice σ x ih =>
    intro st
    exact (walk_sound copy_sound (woodRen (ι.comp σ)) ψ .nil st (evalAt ι xs x)).trans
      (congrArg (evalSem (σ.pull (ι.pull ψ)) .nil st) (ih ι ψ W xs ys h))
  case codeLet a b rhs body share ir ib =>
    exact relLet (body := evalAt ι.lift (wkEnv .wk (Nat.le_refl k) xs) body)
      (d := denoteHoM (ι.pull ψ) ys rhs)
      (f := fun v => denoteHoM (.cons (ty := a) (sec := .pub) v (ι.pull ψ)) ys body)
      (ir ι ψ W xs ys h) (fun v => ib ι.lift (.cons v ψ) W _ ys
        (h.wk (ψ := .cons (ty := a) (sec := .pub) v ψ) .wk (Nat.le_refl k) rfl (.refl k W)))
  case boxMap ih => exact congrArg (fun t => (optimizeOpenBoxTerm ⟨t⟩).unbox) (ih ι ψ W xs ys h)
  case boxInspect f x ih => exact congrArg (foldBoxTerm f) (ih ι ψ W xs ys h)
  case boxLetPhi sp rhs body _ ix ib => exact congrTwo (Term.letPhi sp) (ix ι ψ W xs ys h) (ib ι ψ W xs ys h)
  case boxGammaMux sp c x y ix iy =>
    exact congrTwo (Term.gammaMux sp c) (ix ι ψ W xs ys h) (iy ι ψ W xs ys h)
  case codeQuote e => exact elimBoxExpr_sound copy_sound ι ψ .nil e

abbrev emptyHubs (Sig : AlgSig) : HubWorld Sig := fun r _ => (Sig.ring r).zero

theorem relHoM_concrete_witness :
    RelHoM (k := 0) .nil (emptyHubs stdAlgSig) (.mArr .mNat .mNat)
      (fun _ _ n => Nat.succ n) Nat.succ := by
  intro _ _ _ _ _ _ _ _ _ _ hx
  exact congrArg Nat.succ hx

theorem relHoEnv_concrete_witness :
    RelHoEnv (k := 0) .nil (emptyHubs stdAlgSig)
      (.cons (a := .mNat) (7 : Nat) .nil) (.cons (7 : Nat) .nil) := .cons rfl .nil

theorem evalHoM_rel (t : HoMTerm Sig Φ Γ τ) (φ : PhiEnv Φ)
    (xs : HoSemEnv Sig Φ Γ) (ys : HoDenEnv Sig Γ) (h : RelHoEnv φ (emptyHubs Sig) xs ys) :
    RelHoM φ (emptyHubs Sig) τ (evalHoM xs t) (denoteHoM φ ys t) :=
  evalAt_rel t (.refl Φ) φ _ xs ys h

/-- The independent mathematical interpreter fixes the ordered hub payloads
and tags. Replaying them at the chosen phase and custody predicts all
observable words, nonce consumption and the complete machine result. -/
theorem stageHoM_transcript_and_nonce_exact {r : Sig.Regime} {s : SecrecyLabel} {a : Ty Sig}
    (p : Nat) (holder : CommitHolder) (t : HoMTerm Sig Φ [] (.polyGen r s a))
    (φ : PhiEnv Φ) (st : MachineState) :
    let d := denoteHoM φ .nil t
    let es := d.plan.effects (p + st.phaseOffset) holder s
    let u := stageHoM p holder t
    evalSem φ .nil st u = (.ok d.value (HubTranscriptEffect.post st es), HubTranscriptEffect.obs st es) ∧
    u.committedScalarElems = es.length ∧
    u.committedScalarElems = (costStaticCircuit u).committedCells ∧
    (costStaticCircuit u).maxDegree ≤ 2 ∧
    (HubTranscriptEffect.post st es).blindNonce = st.blindNonce + HubTranscriptEffect.nonceDelta es ∧
    residualHubTrace φ st.phaseOffset .nil u = some es := by
  have hv := PolyValid.stage_result p holder (g := evalHoM .nil t)
    (v := (denoteHoM φ .nil t).value) (d := (denoteHoM φ .nil t).plan)
    (φ := φ) (W := emptyHubs Sig) (evalHoM_rel t φ .nil .nil .nil)
  exact ⟨hv.run st, hv.count.trans (by simp only [PolyPlan.effects, List.length_map]), hv.cells, hv.degree,
    HubTranscriptEffect.nonce_exact _ _, hv.trace st.phaseOffset⟩

/-- Behavioral soundness at the actual compiler boundary for any output
shape and any admissible mixed object context. -/
theorem stageHoM_evalSem_sound {r : Sig.Regime} {s : SecrecyLabel} {a : Ty Sig}
    (p : Nat) (holder : CommitHolder) (t : HoMTerm Sig Φ [] (.polyGen r s a))
    (φ : PhiEnv Φ) (st : MachineState) :
    (match (evalSem φ .nil st (stageHoM p holder t)).1 with
     | .ok x _ => x = (denoteHoM φ .nil t).value
     | .trapped .. => False) ∧
    (costStaticCircuit (stageHoM p holder t)).maxDegree ≤ 2 :=
  PolyValid.stage p holder (g := evalHoM .nil t) (v := (denoteHoM φ .nil t).value) (d := (denoteHoM φ .nil t).plan)
    (evalHoM_rel t φ .nil .nil .nil) st

/-- Products can occur in the result, but every generated commitment
carries one scalar. Count both ways on the emitted syntax. -/
theorem stageHoM_sound {r : Sig.Regime} {s : SecrecyLabel} {a : Ty Sig}
    (p : Nat) (holder : CommitHolder) (t : HoMTerm Sig Φ [] (.polyGen r s a))
    (φ : PhiEnv Φ) (st : MachineState) :
    let u := stageHoM p holder t
    (∃ post obs, evalSem φ .nil st u = (.ok (denoteHoM φ .nil t).value post, obs)) ∧
    u.committedScalarElems = (costStaticCircuit u).committedCells ∧
    (costStaticCircuit u).maxDegree ≤ 2 := by
  obtain ⟨he, _, hc, hd, _⟩ := stageHoM_transcript_and_nonce_exact p holder t φ st
  exact ⟨⟨_, _, he⟩, hc, hd⟩

/-- General let soundness, including open meta environments. -/
theorem codeLet_sound {a b : Ty Sig}
    (rhs : HoMTerm Sig Φ Γ (.code a)) (body : HoMTerm Sig ((a,.pub) :: Φ) Γ (.code b))
    (share : a.mustBeExact = false) (φ : PhiEnv Φ) (st : MachineState)
    (xs : HoSemEnv Sig Φ Γ) (ys : HoDenEnv Sig Γ) (h : RelHoEnv φ (emptyHubs Sig) xs ys) :
    evalSem φ .nil st (evalHoM xs (.codeLet rhs body share)) =
      (let (out, obs) := denoteHoM φ ys rhs st
       match out with
       | .trapped reason stopped => (.trapped reason stopped, obs)
       | .ok v next =>
         let (ans, more) := denoteHoM (.cons v φ) ys body next
         (ans, StepObs.append obs more)) :=
  evalHoM_rel (.codeLet rhs body share) φ xs ys h st

end Aurora.Meta.HigherOrderNbe
