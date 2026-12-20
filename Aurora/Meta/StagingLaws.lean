module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeNbe

/-!
# Open quotation, splicing, and persistent let insertion

Composition holds on the residual syntax itself. The execution law therefore
preserves traps, observations and machine state as well as the answer.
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


variable {Sig : AlgSig} {Φ Ψ Χ : IntCtx Sig} {k l m : Nat} {a b : Ty Sig}
  {Γ : List (HoMTy Sig)} {τ : HoMTy Sig}

theorem wkAt_refl (x : HoSemAt Sig Φ k τ) :
    wkAt (.refl Φ) (Nat.le_refl k) τ x = x := by
  induction τ with
  | mProd a b ia ib => exact Prod.ext (ia x.1) (ib x.2)
  | mSum a b ia ib =>
    change Sum (HoSemAt Sig Φ k a) (HoSemAt Sig Φ k b) at x
    cases x with
    | inl v => exact congrArg Sum.inl (ia v)
    | inr v => exact congrArg Sum.inr (ib v)
  | pureCode _ => exact expr_id x
  | code _ => exact walk_id x
  | _ => rfl

theorem wkAt_comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) (h : k ≤ l) (j : l ≤ m)
    (x : HoSemAt Sig Φ k τ) :
    wkAt σ j τ (wkAt ρ h τ x) = wkAt (σ.comp ρ) (Nat.le_trans h j) τ x := by
  induction τ with
  | mProd a b ia ib => exact Prod.ext (ia x.1) (ib x.2)
  | mSum a b ia ib =>
    change Sum (HoSemAt Sig Φ k a) (HoSemAt Sig Φ k b) at x
    cases x with
    | inl v => exact congrArg Sum.inl (ia v)
    | inr v => exact congrArg Sum.inr (ib v)
  | pureCode _ => exact expr_comp σ ρ x
  | code _ => exact walk_comp σ ρ x
  | _ => rfl

theorem wkHoSem_comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) (x : HoSem Sig Φ τ) :
    wkHoSem σ (wkHoSem ρ x) = wkHoSem (σ.comp ρ) x :=
  wkAt_comp σ ρ (Nat.le_refl 0) (Nat.le_refl 0) x

@[expose] def spliceQuote (ρ : PhiRen Φ Ψ) (t : Term Sig Φ [] 0 0 a .pub) :
    HoMTerm Sig Ψ Γ (.code a) := .splice ρ (.boxQuote t)

theorem spliceQuote_eq (ρ : PhiRen Φ Ψ) (t : Term Sig Φ [] 0 0 a .pub) (η : HoSemEnv Sig Ψ Γ) :
    evalHoM η (spliceQuote ρ t) = walk copy ρ t := by
  change walk copy (woodRen ρ) t = _
  rw [woodRen_eq]

theorem hom_quote_splice_natural (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ)
    (t : Term Sig Φ [] 0 0 a .pub) (χ : PhiEnv Χ) (st : MachineState) :
    wkHoSem σ (evalHoM .nil (spliceQuote ρ t)) = evalHoM .nil (spliceQuote (σ.comp ρ) t) ∧
    evalHoM .nil (spliceQuote σ (walk copy ρ t)) = evalHoM .nil (spliceQuote (σ.comp ρ) t) ∧
    evalSem χ .nil st (evalHoM .nil (spliceQuote (σ.comp ρ) t)) =
      evalSem (ρ.pull (σ.pull χ)) .nil st t := by
  simp only [spliceQuote_eq]
  exact ⟨walk_comp σ ρ t, walk_comp σ ρ t, walk_sound copy_sound _ _ _ _ _⟩

/-- A typed quotation of an arbitrary residual computation. -/
@[expose] def quoteComputation {Γ : List (HoMTy Sig)} (t : Term Sig Φ [] 0 0 a .pub) :
    HoMTerm Sig Φ Γ (.code a) := .splice (.refl Φ) (.boxQuote t)

theorem quoteComputation_splice (t : Term Sig Φ [] 0 0 a .pub) :
    evalHoM .nil (quoteComputation t) = t := by
  change walk copy (woodRen (.refl Φ)) t = t
  rw [woodRen_eq, walk_id]


/-- Both composites at the object judgment. The reverse law identifies
a generator by its residual code, without equating distinct meta programs. -/
theorem hom_quote_splice_laws (t : Term Sig Φ [] 0 0 a .pub)
    (x : HoMTerm Sig Φ Γ (.code a)) (η : HoSemEnv Sig Φ Γ) :
    evalHoM .nil (quoteComputation t) = t ∧
    evalHoM η (quoteComputation (evalHoM η x)) = evalHoM η x :=
  ⟨quoteComputation_splice t, quoteComputation_splice (evalHoM η x)⟩

/-- The continuation uses both the fresh variable and a meta-function
captured outside the object binder. -/
@[expose] def bindWith (rhs : HoMTerm Sig Φ [] (.code a))
    (f : HoMTerm Sig Φ [] (.mArr (.code a) (.code b))) (h : a.mustBeExact = false) :
    HoMTerm Sig Φ [] (.code b) :=
  .app (.app (.lam (.lam (genLet (.var .here)
    (.app (.var (.there (.there .here))) (.var .here)) h))) f) rhs

theorem bindWith_residual (rhs : HoMTerm Sig Φ [] (.code a))
    (f : HoMTerm Sig Φ [] (.mArr (.code a) (.code b))) (h : a.mustBeExact = false) :
    evalHoM .nil (bindWith rhs f h) =
      .letPhi .nil (evalHoM .nil rhs)
        (evalHoM .nil f (.wk (a := a) (s := .pub)) (Nat.le_refl 0)
          (.ret (Nat.le_refl 0) (.phiVar (.here (SecrecyLabel.le_refl .pub)) .nil))) := by
  rfl

/-- This is observational naturality for *every* program of code type,
including a closure over any related meta environment. Presheaf arrows
supplied from outside the calculus need the same logical relation as
arrows obtained by evaluating syntax. -/
theorem evalHoM_natural (ρ : PhiRen Φ Ψ) (t : HoMTerm Sig Φ Γ (.code a))
    (xs : HoSemEnv Sig Φ Γ) (ys : HoDenEnv Sig Γ) (ψ : PhiEnv Ψ)
    (h : RelHoEnv (ρ.pull ψ) (emptyHubs Sig) xs ys) (st : MachineState) :
    evalSem ψ .nil st (evalAt ρ (wkEnv ρ (Nat.le_refl 0) xs) t) =
      evalSem ψ .nil st (wkHoSem ρ (evalHoM xs t)) := by
  have hw := RelHoEnv.wk ρ (Nat.le_refl 0) (ψ := ψ) rfl (HubExt.refl _ _) h
  exact (evalAt_rel t ρ ψ _ _ _ hw st).trans
    ((walk_sound copy_sound ρ ψ .nil st (evalHoM xs t)).trans
      (evalHoM_rel t (ρ.pull ψ) xs ys h st)).symm

/-- The denotation of a generated let executes its producer once. The
captured function receives just a read of the resulting value. -/
theorem bindWith_evalSem (rhs : HoMTerm Sig Φ [] (.code a))
    (f : HoMTerm Sig Φ [] (.mArr (.code a) (.code b))) (share : a.mustBeExact = false)
    (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ .nil st (evalHoM .nil (bindWith rhs f share)) =
      (let (out, obs) := denoteHoM φ .nil rhs st
       match out with
       | .trapped reason stopped => (.trapped reason stopped, obs)
       | .ok v next =>
         let (ans, more) := denoteHoM φ .nil f (fun state => (.ok v state, StepObs.empty)) next
         (ans, StepObs.append obs more)) :=
  evalHoM_rel (bindWith rhs f share) φ .nil .nil .nil st

/-- Intensional quotation accepts any raw core term. At a boundary that
requires exact usage, check the residual syntax *after* substitution. -/
@[expose] def stageChecked (t : HoMTerm Sig Φ [] (.code a)) : Option (Term Sig Φ [] 0 0 a .pub) :=
  let residual := evalHoM .nil t
  if residual.exactBindings then some residual else none

theorem stageChecked_evalSem (t : HoMTerm Sig Φ [] (.code a))
    (φ : PhiEnv Φ) (st : MachineState) :
    match stageChecked t with
    | none => (evalHoM .nil t).exactBindings = false
    | some u => u.exactBindings = true ∧ evalSem φ .nil st u = denoteHoM φ .nil t st := by
  unfold stageChecked
  dsimp only
  cases h : (evalHoM .nil t).exactBindings with
  | false => rfl
  | true => exact ⟨h, evalHoM_rel t φ .nil .nil .nil st⟩

/-- Public export checks the residual after all splices. A public result
label alone says nothing about the secrecy of its control dependencies. -/
@[expose] def stagePublicAdmitted (t : HoMTerm Sig Φ [] (.code a)) :
    Option (Term Sig Φ [] 0 0 a .pub) :=
  (stageChecked t).filter Term.isIfcSafe

theorem stagePublicAdmitted_iff (t : HoMTerm Sig Φ [] (.code a))
    (u : Term Sig Φ [] 0 0 a .pub) :
    stagePublicAdmitted t = some u ↔
      evalHoM .nil t = u ∧ u.exactBindings = true ∧ u.isIfcSafe = true := by
  suffices ∀ v : Term Sig Φ [] 0 0 a .pub,
      (if v.exactBindings then some v else none).filter Term.isIfcSafe = some u ↔
        v = u ∧ u.exactBindings = true ∧ u.isIfcSafe = true from this _
  intro v
  by_cases hv : v = u
  · subst v
    cases he : u.exactBindings <;> cases hi : u.isIfcSafe <;> simp [hi, Option.filter]
  · cases he : v.exactBindings <;> cases hi : v.isIfcSafe <;> simp [hi, hv, Option.filter]

/-- Export is complete for the Core public execution boundary, including
traps. The denotation contains the entire post-state and observation log. -/
theorem stagePublicAdmitted_sound (t : HoMTerm Sig Φ [] (.code a))
    (φ : PhiEnv Φ) (st : MachineState) :
    match stagePublicAdmitted t with
    | none => (evalHoM .nil t).evalPublic? φ .nil st = none
    | some u => u.exactBindings = true ∧ u.isIfcSafe = true ∧
        u.evalPublic? φ .nil st = some (denoteHoM φ .nil t st) := by
  cases h : stagePublicAdmitted t with
  | none =>
    change (evalHoM .nil t).evalPublic? φ .nil st = none
    unfold Term.evalPublic?
    split
    · rename_i accepted
      obtain ⟨hi, hu⟩ := (Bool.and_eq_true _ _).mp accepted
      have hy := (stagePublicAdmitted_iff t (evalHoM .nil t)).mpr ⟨rfl, hu, hi⟩
      rw [h] at hy
      contradiction
    · rfl
  | some u =>
    obtain ⟨rfl, hu, hi⟩ := (stagePublicAdmitted_iff t u).mp h
    exact ⟨hu, hi, (evalPublic?_accepts_iff _ _ _ _ _).mpr
      ⟨hi, hu, evalHoM_rel t φ .nil .nil .nil st⟩⟩

theorem stagePublicAdmitted_noninterference (t : HoMTerm Sig Φ [] (.code a))
    {u : Term Sig Φ [] 0 0 a .pub} (h : stagePublicAdmitted t = some u)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (st : MachineState) :
    denoteHoM φ .nil t st = denoteHoM ψ .nil t st := by
  obtain ⟨rfl, _, hi⟩ := (stagePublicAdmitted_iff t u).mp h
  exact (evalHoM_rel t φ .nil .nil .nil st).symm.trans
    ((evalSem_isIfcSafe_pub_noninterference _ hi φ ψ hp .nil .nil trivial st).trans
      (evalHoM_rel t ψ .nil .nil .nil st))

theorem stageChecked_ticket_drop :
    let ticket : Term stdAlgSig [] [] 0 0 (.coCut .unit .unit) .pub :=
      .parkCut 0 0 0 .unit none none (Nat.le_refl 0) (.litUnit .nil)
    let drop : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .letPhi .nil ticket (.ret (Nat.le_refl 0) (.litUnit .nil))
    stageChecked (quoteComputation drop) = none ∧
      stageChecked (quoteComputation ticket) = some ticket := ⟨rfl, rfl⟩

/-- At each fold step only the newly bound variable is read twice.
Commit the sum once so the entire cost is visible on the core term. -/
@[expose] def doubleStep (r : Sig.Regime) :
    HoMTerm Sig Φ [] (.mArr (.code (.alg r)) (.code (.alg r))) :=
  let x : Expr Sig ((.alg r,.pub) :: Φ) [] (.alg r) .pub := .phiVar (.here rfl) .nil
  .lam (.codeLet (.var .here) (quoteComputation
    (.shiftCommit .localProver 1 .linExact (by decide) .nil (.algBin .add .nil x x)
      (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))))) rfl)

theorem foldNat_double_cells (r : Sig.Regime) (n : Nat)
    (seed : HoMTerm Sig Φ [] (.code (.alg r))) :
    (costStaticCircuit (evalHoM .nil (.foldNat n seed (doubleStep r)))).committedCells =
      (costStaticCircuit (evalHoM .nil seed)).committedCells + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (costStaticCircuit (evalHoM .nil (.foldNat n seed (doubleStep r)))).committedCells + 1 = _
    rw [ih, Nat.add_assoc]


/-! ## Observable hub tags -/

namespace HubTranscriptEffect

private theorem append_suffix (st : MachineState) (es : List HubTranscriptEffect) :
    ∃ ws, (post st es).transcript = st.transcript ++ ws := by
  induction es generalizing st with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons e es ih =>
    obtain ⟨ws, hw⟩ := ih (e.absorb st)
    refine ⟨e.words st ++ ws, ?_⟩
    rw [post, hw, ← List.append_assoc]
    unfold absorb
    split <;> rfl

private theorem tag_suffix (st : MachineState) (e : HubTranscriptEffect)
    (es : List HubTranscriptEffect) (h : st.blindCommit = defaultBlindCommit ∨ e.clear = true) :
    ∃ ws, (post st (e :: es)).transcript = st.transcript ++ e.tag :: ws := by
  obtain ⟨ws, hw⟩ := append_suffix (e.absorb st) es
  rw [post, hw]
  by_cases hc : e.clear = true
  · simp only [absorb, words, ite_eq_left hc, List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩
  · have hb := h.resolve_right hc
    simp only [absorb, words, ite_eq_right hc, hb, defaultBlindCommit, List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩

/-- Any common prefix and arbitrary subsequent events. A custom blinder
can discard tags, so require a clear event or the Core blinding policy. -/
theorem tag_distinguished (st : MachineState) (pre xs ys : List HubTranscriptEffect)
    (x y : HubTranscriptEffect) (diff : x.tag ≠ y.tag)
    (visible : st.blindCommit = defaultBlindCommit ∨ (x.clear = true ∧ y.clear = true)) :
    (post st (pre ++ x :: xs)).transcript ≠ (post st (pre ++ y :: ys)).transcript := by
  induction pre generalizing st with
  | nil =>
    obtain ⟨_, hx⟩ := tag_suffix st x xs (visible.imp_right And.left)
    obtain ⟨_, hy⟩ := tag_suffix st y ys (visible.imp_right And.right)
    intro eq
    rw [List.nil_append, List.nil_append, hx, hy] at eq
    exact diff (List.cons.inj (List.append_cancel_left eq)).1
  | cons e pre ih =>
    apply ih (e.absorb st)
    unfold absorb
    split <;> exact visible

end HubTranscriptEffect

private theorem letHub_effects_ne (d b : PolyPlan) (p : Nat) (holder : CommitHolder)
    (s : SecrecyLabel) (payload : List UInt64) {i j : UInt64} (diff : i ≠ j) :
    (PolyPlan.letHub i payload d b).effects p holder s ≠
      (PolyPlan.letHub j payload d b).effects p holder s := by
  simp only [PolyPlan.effects, PolyPlan.letHub, List.map_append, List.map_cons]
  intro h
  exact diff (congrArg (fun e : HubTranscriptEffect => e.tag)
    (List.cons.inj (List.append_cancel_left h)).1)

private theorem letHub_transcript_ne (d b : PolyPlan) (p : Nat) (holder : CommitHolder)
    (s : SecrecyLabel) (payload : List UInt64) {i j : UInt64} (diff : i ≠ j)
    (st : MachineState) (visible : st.blindCommit = defaultBlindCommit ∨
      (s = .pub ∧ holder = .localProver)) :
    (HubTranscriptEffect.post st ((PolyPlan.letHub i payload d b).effects p holder s)).transcript ≠
      (HubTranscriptEffect.post st ((PolyPlan.letHub j payload d b).effects p holder s)).transcript := by
  simp only [PolyPlan.effects, PolyPlan.letHub, List.map_append, List.map_cons]
  apply HubTranscriptEffect.tag_distinguished _ _ _ _ _ _ diff
  rcases visible with h | ⟨rfl, rfl⟩
  · exact .inl h
  · exact .inr ⟨rfl,rfl⟩

/-- The logical events distinguish a retagging for every custody mode.
Real transcript words distinguish it whenever the encoder retains the
tag, even with earlier commits in the producer and later ones in the body. -/
theorem hub_tag_mutation_distinguished {r : Sig.Regime} {s : SecrecyLabel}
    (rhs : HoMTerm Sig Φ [] (.polyGen r s (.alg r)))
    (body : HoMTerm Sig Φ [.hubAtom r s] (.polyGen r s a))
    (p : Nat) (holder : CommitHolder) (φ : PhiEnv Φ) (st : MachineState)
    {i j : UInt64} (diff : i ≠ j) :
    let t := fun tag => HoMTerm.codeLetHub tag rhs body
    let effects := fun tag => residualHubTrace φ st.phaseOffset .nil (stageHoM p holder (t tag))
    let run := fun tag => evalSem φ .nil st (stageHoM p holder (t tag))
    effects i ≠ effects j ∧
      (st.blindCommit = defaultBlindCommit ∨ (s = .pub ∧ holder = .localProver) →
        match (run i).1, (run j).1 with
        | .ok _ u, .ok _ v => u.transcript ≠ v.transcript
        | _, _ => False) := by
  intro t effects run
  let x := denoteHoM φ .nil rhs
  let y := denoteHoM φ (.cons (a := .hubAtom r s) x.value .nil) body
  let payload := Sig.encodeWords r x.value
  constructor
  · unfold effects
    rw [(stageHoM_transcript_and_nonce_exact p holder (t i) φ st).2.2.2.2.2,
        (stageHoM_transcript_and_nonce_exact p holder (t j) φ st).2.2.2.2.2]
    exact fun h => letHub_effects_ne x.plan y.plan (p + st.phaseOffset) holder s payload diff
      (Option.some.inj h)
  · intro visible
    unfold run
    rw [(stageHoM_transcript_and_nonce_exact p holder (t i) φ st).1,
        (stageHoM_transcript_and_nonce_exact p holder (t j) φ st).1]
    exact letHub_transcript_ne x.plan y.plan (p + st.phaseOffset) holder s payload diff st visible

section PublicInspection

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {Γ : List (HoMTy Sig)}
  {L R Δ : LinCtx Sig} {p q : Nat} {a b : Ty Sig}

/-- Repeated certified optimization followed by an arbitrary public structural fold. -/
@[expose] def inspectAfterMaps (F : NatAlgebra Sig) (n : Nat)
    (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a .pub)) : HoMTerm Sig Φ Γ .mNat :=
  .boxInspect F (.foldNat n x (.lam (.boxMap (.var .here))))

private theorem iterateN_step {X : Type} (n : Nat) (f : X → X) (x : X) :
    iterateN (n + 1) f x = iterateN n f (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- A hidden right-hand side cannot be read, even when a public result is
optimized repeatedly before being inspected. Both the body and the algebra
are arbitrary. The two expressions need not have the same syntax or value. -/
theorem inspectAfterMaps_hidden_need (ρ : HoSemEnv Sig Φ Γ) (F : NatAlgebra Sig)
    (n : Nat) (g : FIPGrade) (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (sp : SplitCtx L R Δ) (x y : Expr Sig Ψ L a .hid) (k : Term Sig Ψ (⟨a, g, .hid⟩ :: R) p q b .pub) :
    evalHoM ρ (inspectAfterMaps F n (.boxQuote (.letNeed g hg sp x k))) =
      evalHoM ρ (inspectAfterMaps F n (.boxQuote (.letNeed g hg sp y k))) := by
  change foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.letNeed g hg sp x k)) =
    foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.letNeed g hg sp y k))
  induction n generalizing x y k with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_step, iterateN_step]
    exact ih (elimBoxExpr optimize (.refl Ψ) x) (elimBoxExpr optimize (.refl Ψ) y)
      (walk optimize (.refl Ψ) k)

/-- The optimizer only selects branches on public literals. Hidden tests with
the same footprint stay indistinguishable to every public algebra. -/
theorem inspectAfterMaps_hidden_mux (ρ : HoSemEnv Sig Φ Γ) (F : NatAlgebra Sig)
    (n : Nat) (sp : SplitCtx L R Δ) (x y : Expr Sig Ψ L .bool .hid)
    (yes no : Term Sig Ψ R p q b .pub) :
    evalHoM ρ (inspectAfterMaps F n (.boxQuote (.gammaMux sp x yes no))) =
      evalHoM ρ (inspectAfterMaps F n (.boxQuote (.gammaMux sp y yes no))) := by
  change foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.gammaMux sp x yes no)) =
    foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.gammaMux sp y yes no))
  induction n generalizing x y yes no with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_step, iterateN_step]
    exact ih (elimBoxExpr optimize (.refl Ψ) x) (elimBoxExpr optimize (.refl Ψ) y)
      (walk optimize (.refl Ψ) yes) (walk optimize (.refl Ψ) no)

/-- A hidden sum may change both injection and payload. Repeated public
optimization still leaves both graded alternatives visible to the fold. -/
theorem inspectAfterMaps_hidden_caseSum {c : Ty Sig}
    (ρ : HoSemEnv Sig Φ Γ) (F : NatAlgebra Sig) (n : Nat)
    (g j : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot) (hj : j ≠ .zero ∧ j ≠ .bot)
    (sp : SplitCtx L R Δ) (x y : Expr Sig Ψ L (.sum a b) .hid)
    (l : Term Sig Ψ (⟨a, g, .hid⟩ :: R) p q c .pub)
    (r : Term Sig Ψ (⟨b, j, .hid⟩ :: R) p q c .pub) :
    evalHoM ρ (inspectAfterMaps F n (.boxQuote (.caseSum g j hg hj sp x l r))) =
      evalHoM ρ (inspectAfterMaps F n (.boxQuote (.caseSum g j hg hj sp y l r))) := by
  change foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.caseSum g j hg hj sp x l r)) =
    foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.caseSum g j hg hj sp y l r))
  induction n generalizing x y l r with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_step, iterateN_step]
    exact ih (elimBoxExpr optimize (.refl Ψ) x) (elimBoxExpr optimize (.refl Ψ) y)
      (walk optimize (.refl Ψ) l) (walk optimize (.refl Ψ) r)

/-- Only the right arm reads a register. Reducing a public injection may
expose that difference. Static inspection of a raw quotation with a hidden
tag cannot do so, even after arbitrarily many optimization passes. -/
theorem sum_inspection_witness (F : NatAlgebra stdAlgSig) (n : Nat) (st : MachineState) :
    let x (s : SecrecyLabel) : Expr stdAlgSig [] [] (.sum (.word 64) .bool) s :=
      .inl (.litWord 7#64 .nil)
    let y : Expr stdAlgSig [] [] (.sum (.word 64) .bool) .hid := .inr (.litBool true .nil)
    let l (s : SecrecyLabel) : Term stdAlgSig [] [⟨.word 64,.omega,s⟩] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl _) (.litWord 31#64 (.cons rfl .nil))
    let r (s : SecrecyLabel) : Term stdAlgSig [] [⟨.bool,.uniq,s⟩] 0 0 (.word 64) .pub :=
      .readReg 5 .lin (by decide)
        (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl (.cons rfl .nil))))
    let inspect := fun e : Expr stdAlgSig [] [] (.sum (.word 64) .bool) .hid =>
      evalHoM (Φ := []) .nil (inspectAfterMaps F n (.boxQuote
        (.caseSum .omega .uniq (by decide) (by decide) .nil e (l .hid) (r .hid))))
    (evalSem .nil .nil st
      (foldCase .omega .uniq (by decide) (by decide) .nil (x .pub) (l .pub) (r .pub))).1 =
      .ok 31#64 st ∧ inspect (x .hid) = inspect y := by
  intro x y l r inspect
  constructor
  · rw [foldCase_sound]
    rfl
  · exact inspectAfterMaps_hidden_caseSum (Φ := []) .nil F n .omega .uniq
      (by decide) (by decide) .nil (x .hid) y (l .hid) (r .hid)

end PublicInspection

/-! ## Concrete worlds for weakening and commitment insertion -/

/-- Two readers split an unrestricted supply. Each can also drop its
share. These are the premises used for Wood interchange and weakening. -/
theorem shared_readers :
    FIPGrade.SubFIP (.add .omega .omega) .omega ∧
    FIPGrade.SubFIP (.add .lin .zero) .omega ∧
    FIPGrade.SubFIP (.add .zero .lin) .omega ∧
    FIPGrade.SubFIP .zero .omega :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An open producer can multiply a captured wire by a free scalar.
The closure and both operands survive extension by a fresh wire. -/
theorem open_hub_operands :
    let φ : PhiEnv (Sig := stdAlgSig) [(.alg .gf2_64,.pub)] := .cons GF2_64.one .nil
    let W := emptyHubs stdAlgSig
    let i : Fin 1 := ⟨0,by decide⟩
    let V := HubWorld.push W 1 .gf2_64 GF2_64.one
    (HubExt 1 W V ∧ HubExt 2 V (HubWorld.push V 2 .gf2_64 GF2_64.zero)) ∧
    (RelHoM (k := 1) φ W (.hubAtom .gf2_64 .pub) i GF2_64.zero ∧
      RelHoEnv (k := 1) φ W
        (MetaEnv.cons (D := HoSemAt stdAlgSig [(.alg .gf2_64,.pub)] 1)
          (a := .hubAtom .gf2_64 .pub) i .nil) (.cons GF2_64.zero .nil)) ∧
    PolyForm.Valid φ W (PolyForm.hub (Sig := stdAlgSig) (r := .gf2_64) (s := .pub) i) GF2_64.zero ∧
    PolyValid φ W (PolyGen.hub (Sig := stdAlgSig) (r := .gf2_64) (s := .pub) i) GF2_64.zero .hub ∧
    PolyValid φ W (PolyGen.input (k := 1) (.here (sUse := .pub) rfl)) GF2_64.one (.pure 1) := by
  intro φ W i V
  exact ⟨⟨HubWorld.push_ext _ _ _ _, HubWorld.push_ext _ _ _ _⟩,
    ⟨rfl, .cons rfl .nil⟩, PolyForm.Valid.hub φ W i, PolyValid.hub φ W i,
    PolyValid.input φ W (.here rfl)⟩

/-- Commit the input and return it through the new cell. In particular
the continuation runs in the extended world and emits no extra events. -/
theorem read_after_commit :
    let φ : PhiEnv (Sig := stdAlgSig) [(.alg .gf2_64,.pub)] := .cons GF2_64.one .nil
    let W := emptyHubs stdAlgSig
    let V := HubWorld.push W 0 .gf2_64 GF2_64.one
    let q := PolyForm.input (Sig := stdAlgSig) (Φ := [(.alg .gf2_64,.pub)]) (k := 0)
      (.here (sUse := .pub) rfl)
    let z := PolyForm.hub (Sig := stdAlgSig) (Φ := [(.alg .gf2_64,.pub)])
      (r := .gf2_64) (s := .pub) (⟨0,by decide⟩ : Fin (0+1))
    let body := Term.ret (Nat.le_refl 2) (z.expr (Nat.le_refl _))
    PolyForm.Valid φ W q GF2_64.one ∧
    PolyResult φ V .gf2_64 (0+1) body GF2_64.one .localProver [] ∧
    PolyResult φ W .gf2_64 0 (q.commit 2 .localProver 73 body) GF2_64.one .localProver
      [⟨73, stdAlgSig.encodeWords .gf2_64 GF2_64.one⟩] := by
  intro φ W V q z body
  have hq : PolyForm.Valid φ W q GF2_64.one := PolyForm.Valid.input φ W (.here rfl)
  have hz : PolyForm.Valid φ V z GF2_64.one := PolyForm.Valid.hub φ V ⟨0,by decide⟩
  have hb : PolyResult φ V .gf2_64 (0+1) body GF2_64.one .localProver [] := by
    obtain ⟨hv, hd⟩ := hz (Nat.le_refl _) V (.refl _ _)
    refine ⟨?_, Nat.le_trans hd (Nat.le_succ 1), rfl, rfl, fun _ => rfl⟩
    intro st
    simp only [body, evalSem, hv]
    rfl
  exact ⟨hq, hb, PolyResult.commit _ _ hq (Nat.le_succ 1) hb⟩

end Aurora.Meta.HigherOrderNbe
