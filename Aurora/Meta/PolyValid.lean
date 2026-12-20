module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.PolyTrace

/-!
# Logical relation for answer-polymorphic polynomial generation

The continuation quantifies over every extension of both the intuitionistic
environment and the prefix of committed levels. The observation is made on
the actual generated term, including its static circuit degree.
-/

public section
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe
open Aurora.Core Aurora.Core.Syntax Aurora.Meta.ContextualDeLaM

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {k l : Nat} {r : Sig.Regime}
  {s : SecrecyLabel} {t a b u : Ty Sig} {φ : PhiEnv Φ} {ψ : PhiEnv Ψ}
  {W V : HubWorld Sig}

namespace HubWorld

@[expose] def push (W : HubWorld Sig) (k : Nat) (r : Sig.Regime) (x : Sig.Carrier r) :
    HubWorld Sig :=
  fun r' i => if i = k then
    if e : r = r' then e ▸ x else W r' i
  else W r' i

theorem push_ext (W : HubWorld Sig) (k : Nat) (r : Sig.Regime) (x : Sig.Carrier r) :
    HubExt k W (push W k r x) := by
  intro _ i hi
  exact ite_eq_right (Nat.ne_of_lt hi)

theorem push_last (W : HubWorld Sig) (k : Nat) (r : Sig.Regime) (x : Sig.Carrier r) :
    push W k r x r k = x := by
  unfold push
  rw [ite_eq_left rfl, dite_eq_left rfl]

@[expose] def delta (W : HubWorld Sig) (r : Sig.Regime) (s : SecrecyLabel) (phase : Nat) :
    (k : Nat) → DeltaEnv (mkCellDeltaCtxSec Sig r s k)
  | 0 => .nil
  | k+1 => .cons (mkEntryVal (ty := .downPos (.alg r)) (sec := s) .omega
      { val := W r k, phase := phase }) (delta W r s phase k)

theorem delta_ext (r : Sig.Regime) (s : SecrecyLabel) (p : Nat) :
    (k : Nat) → HubExt k W V → delta V r s p k = delta W r s p k
  | 0, _ => rfl
  | k+1, h => by
    simp only [delta, h r k (Nat.lt_succ_self k),
      delta_ext r s p k (fun a i hi => h a i (Nat.lt_succ_of_lt hi))] <;> rfl

theorem delta_push (W : HubWorld Sig) (r : Sig.Regime) (s : SecrecyLabel)
    (p k : Nat) (x : Sig.Carrier r) :
    delta (push W k r x) r s p (k+1) =
      DeltaEnv.cons (mkEntryVal (ty := .downPos (.alg r)) (sec := s) .omega
        { val := x, phase := p }) (delta W r s p k) := by
  rw [delta, push_last, delta_ext r s p k (push_ext W k r x)]

theorem delta_lookup (W : HubWorld Sig) (r : Sig.Regime) (s : SecrecyLabel) (p : Nat) :
    (k i : Nat) → (h : i < k) → (lookupDelta (delta W r s p k) (hubVar r s k i h)).val = W r i
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, i, h => by
    rw [hubVar]
    by_cases hlt : i < k
    · erw [dite_eq_left hlt]
      exact delta_lookup W r s p k i hlt
    · erw [dite_eq_right hlt]
      have hi := Nat.le_of_not_gt hlt
      have eq := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
      subst i
      rfl

end HubWorld

private theorem phiVarDeg_replicate_le_one {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (m : Nat) → (v : PhiVar Φ ty sec) → phiVarDeg (List.replicate m 1) v ≤ 1
  | _, _, _, 0, .here _ => Nat.le_refl 1
  | _, _, _, _ + 1, .here _ => Nat.le_refl 1
  | _, _, _, 0, .there _ => Nat.le_refl 1
  | _, _, _, m + 1, .there v => phiVarDeg_replicate_le_one m v

/-- Syntax produced by a form remains correct after any subsequent spill. -/
@[expose] def PolyForm.Valid (φ : PhiEnv Φ) (W : HubWorld Sig)
    (q : PolyForm Φ k r s t) (x : t.denote) : Prop :=
  ∀ {l} (h : k ≤ l) (V : HubWorld Sig), HubExt k W V →
    (∀ p, evalExpr φ (HubWorld.delta V r s p l) (q.expr h) = x) ∧
    exprDegreeEnv (List.replicate Φ.length 1) (List.replicate l 1) (q.expr h) ≤ q.degree

namespace PolyForm.Valid

theorem wk {q : PolyForm Φ k r s t} {x : t.denote}
    (h : k ≤ l) (he : HubExt k W V) (hq : Valid φ W q x) : Valid φ V (q.wk h) x :=
  fun {_} h' U he' => hq (Nat.le_trans h h') U (HubExt.trans h he he')

theorem input (φ : PhiEnv Φ) (W : HubWorld Sig) (v : PhiVar Φ (.alg r) s) :
    Valid φ W (PolyForm.input (k := k) v) (lookupPhi φ v) :=
  fun {_} _ _ _ => ⟨fun _ => rfl, phiVarDeg_replicate_le_one _ v⟩

theorem const (φ : PhiEnv Φ) (W : HubWorld Sig) (x : Sig.Carrier r) :
    Valid φ W (PolyForm.const (r := r) (s := s) (k := k) x) x :=
  fun {_} _ _ _ => ⟨fun _ => rfl, Nat.le_refl 0⟩

theorem hub (φ : PhiEnv Φ) (W : HubWorld Sig) (i : Fin k) :
    Valid φ W (PolyForm.hub (r := r) (s := s) i) (W r i.val) := by
  intro l h V he
  refine ⟨fun p => ?_, Nat.le_refl 1⟩
  exact (HubWorld.delta_lookup V r s p l i.val (Nat.lt_of_lt_of_le i.isLt h)).trans (he r i.val i.isLt)

theorem neg {q : PolyForm Φ k r s (.alg r)} {x : Sig.Carrier r} (hq : Valid φ W q x) :
    Valid φ W q.neg ((Sig.ring r).neg x) :=
  fun {_} h V he => ⟨fun p => congrArg (Sig.ring r).neg ((hq h V he).1 p), (hq h V he).2⟩

theorem scale (c : Sig.Carrier r) {q : PolyForm Φ k r s (.alg r)} {x : Sig.Carrier r}
    (hq : Valid φ W q x) : Valid φ W (q.scale c) ((Sig.ring r).mul c x) :=
  fun {_} h V he => ⟨fun p => congrArg ((Sig.ring r).mul c) ((hq h V he).1 p), (hq h V he).2⟩

theorem pair {q : PolyForm Φ k r s a} {q' : PolyForm Φ k r s b} {x : a.denote} {y : b.denote}
    (hq : Valid φ W q x) (hq' : Valid φ W q' y) : Valid φ W (q.pair q') (x, y) := by
  intro l h V he
  obtain ⟨hv, hd⟩ := hq h V he
  obtain ⟨hv', hd'⟩ := hq' h V he
  refine ⟨fun p => ?_, Nat.max_le.mpr ⟨Nat.le_trans hd (Nat.le_max_left _ _), Nat.le_trans hd' (Nat.le_max_right _ _)⟩⟩
  simp only [PolyForm.pair, evalExpr, splitDeltaEnv_omegaSplitCtxSec, hv p, hv' p] <;> rfl

theorem bin (op : AlgBinOp) {q q' : PolyForm Φ k r s (.alg r)} {x y : Sig.Carrier r}
    (hq : Valid φ W q x) (hq' : Valid φ W q' y) : Valid φ W (q.bin op q') (evalAlgBin r op x y) := by
  intro l h V he
  obtain ⟨hv, hd⟩ := hq h V he
  obtain ⟨hv', hd'⟩ := hq' h V he
  constructor
  · intro p
    simp only [PolyForm.bin, evalExpr, splitDeltaEnv_omegaSplitCtxSec, hv p, hv' p] <;> rfl
  · cases op with
    | add | sub => exact Nat.max_le.mpr ⟨Nat.le_trans hd (Nat.le_max_left _ _), Nat.le_trans hd' (Nat.le_max_right _ _)⟩
    | mul => exact Nat.add_le_add hd hd'

end PolyForm.Valid

namespace TypedAffine
open Aurora.Meta.TowerCollapse

@[expose] def termsEval (φ : PhiEnv Φ) (c : Sig.Carrier r) : Terms Φ r s → Sig.Carrier r
  | [] => c
  | (v,d) :: xs => (Sig.ring r).add ((Sig.ring r).mul d (lookupPhi φ v)) (termsEval φ c xs)

@[expose] def eval (φ : PhiEnv Φ) (q : TypedAffine Φ r s) : Sig.Carrier r := termsEval φ q.c q.terms

theorem atom_eval (φ : PhiEnv Φ) (v : PhiVar Φ (.alg r) s) :
    (atom v).eval φ = lookupPhi φ v := by
  change (Sig.ring r).add ((Sig.ring r).mul (Sig.ring r).one (lookupPhi φ v)) (Sig.ring r).zero = _
  erw [(Sig.ring r).add_zero, (Sig.ring r).one_mul]

theorem rename_eval (ρ : PhiRen Φ Ψ) (ψ : PhiEnv Ψ) (q : TypedAffine Φ r s) :
    (q.rename ρ).eval ψ = q.eval (ρ.pull ψ) := by
  obtain ⟨c, xs⟩ := q
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    simp only [rename, eval, List.map, termsEval] at ih ⊢
    erw [ρ.lookup, ih]

private theorem key_eq {a : Ty Sig} (v w : PhiVar Φ a s) (h : phiVarNodes v = phiVarNodes w) :
    v = w := by
  induction v with
  | here =>
    cases w with
    | here => rfl
    | there w =>
      simp only [phiVarNodes] at h
      cases w <;> simp [phiVarNodes] at h
  | there v ih =>
    cases w with
    | here =>
      simp only [phiVarNodes] at h
      cases v <;> simp [phiVarNodes] at h
    | there w => exact congrArg PhiVar.there (ih w (Nat.add_left_cancel h))

private theorem insert_eval (φ : PhiEnv Φ) (v : PhiVar Φ (.alg r) s) (c d : Sig.Carrier r)
    (xs : Terms Φ r s) :
    termsEval φ c (insert v d xs) =
      (Sig.ring r).add ((Sig.ring r).mul d (lookupPhi φ v)) (termsEval φ c xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,b⟩ := x
    rw [insert]
    split
    · rename_i h
      rw [key_eq v w h]
      simp only [termsEval]
      erw [(Sig.ring r).right_distrib, (Sig.ring r).add_assoc]
    · simp only [termsEval, ih, ← (Sig.ring r).add_assoc]
      erw [(Sig.ring r).add_comm ((Sig.ring r).mul b _)]

theorem add_eval (φ : PhiEnv Φ) (x y : TypedAffine Φ r s) :
    (x.add y).eval φ = (Sig.ring r).add (x.eval φ) (y.eval φ) := by
  obtain ⟨a, xs⟩ := x
  obtain ⟨b, ys⟩ := y
  simp only [eval, add]
  induction xs with
  | nil =>
    rw [merge]
    change termsEval φ _ ys = (Sig.ring r).add a (termsEval φ b ys)
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      obtain ⟨w,d⟩ := x
      simp only [termsEval, ih, ← (Sig.ring r).add_assoc]
      rw [(Sig.ring r).add_comm a]
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    simp only [merge, insert_eval, ih, termsEval, (Sig.ring r).add_assoc]

theorem scale_eval (φ : PhiEnv Φ) (c : Sig.Carrier r) (q : TypedAffine Φ r s) :
    (q.scale c).eval φ = (Sig.ring r).mul c (q.eval φ) := by
  obtain ⟨a,xs⟩ := q
  simp only [eval, scale]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    simp only [List.map, termsEval, ih, (Sig.ring r).left_distrib]
    erw [(Sig.ring r).mul_assoc]

theorem neg_eval (φ : PhiEnv Φ) (q : TypedAffine Φ r s) :
    q.neg.eval φ = (Sig.ring r).neg (q.eval φ) := by
  rw [neg, scale_eval]
  let C := Sig.ring r
  have h : C.add (C.mul (C.neg C.one) (q.eval φ)) (q.eval φ) = C.zero := by
    have e := C.right_distrib (C.neg C.one) C.one (q.eval φ)
    rw [C.add_left_neg, C.zero_mul, C.one_mul] at e
    exact e.symm
  have hh := congrArg (fun z => C.add z (C.neg (q.eval φ))) h
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at hh
  exact hh

private theorem termsExpr_eval (φ : PhiEnv Φ) (δ : DeltaEnv (mkCellDeltaCtxSec Sig r s k))
    (c : Sig.Carrier r) (xs : Terms Φ r s) :
    evalExpr φ δ (termsExpr k c xs) = termsEval φ c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    simp only [termsExpr, evalExpr, splitDeltaEnv_omegaSplitCtxSec, ih]
    rfl

private theorem termsExpr_degree (k : Nat) (c : Sig.Carrier r) (xs : Terms Φ r s) :
    exprDegreeEnv (List.replicate Φ.length 1) (List.replicate k 1) (termsExpr k c xs) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨v,d⟩ := x
    exact Nat.max_le.mpr ⟨phiVarDeg_replicate_le_one _ v, ih⟩

theorem form_valid (φ : PhiEnv Φ) (W : HubWorld Sig) (q : TypedAffine Φ r s) :
    PolyForm.Valid φ W (q.form (k := k)) (q.eval φ) := by
  intro l h V _
  refine ⟨fun p => termsExpr_eval φ (V.delta r s p l) q.c q.terms, ?_⟩
  obtain ⟨c,xs⟩ := q
  cases xs with
  | nil => exact Nat.le_refl 0
  | cons x xs => exact termsExpr_degree l c (x :: xs)

end TypedAffine

/-- A residual continuation result, including every word and the complete post-state. -/
structure PolyResult (φ : PhiEnv Φ) (W : HubWorld Sig) (r : Sig.Regime) (k : Nat)
    {p : Nat} (term : Term Sig Φ (mkCellDeltaCtxSec Sig r s k) p p t s) (x : t.denote)
    (holder : CommitHolder) (events : List HubEmission) : Prop where
  run : ∀ st : MachineState,
    let es := events.map fun e => HubTranscriptEffect.mk e holder (p + st.phaseOffset) s
    evalSem φ (HubWorld.delta W r s (p + st.phaseOffset) k) st term =
      (.ok x (HubTranscriptEffect.post st es), HubTranscriptEffect.obs st es)
  degree : (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate k 1) term).maxDegree ≤ 2
  cells : term.committedScalarElems =
    (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate k 1) term).committedCells
  count : term.committedScalarElems = events.length
  trace : ∀ offset, residualHubTrace φ offset (HubWorld.delta W r s (p + offset) k) term =
    some (events.map fun e => HubTranscriptEffect.mk e holder (p + offset) s)

theorem PolyResult.commit {p : Nat} (holder : CommitHolder) (tag : UInt64)
    {q : PolyForm Φ k r s (.alg r)} {x : Sig.Carrier r} {events : List HubEmission}
    {body : Term Sig Φ (mkCellDeltaCtxSec Sig r s (k+1)) p p t s} {y : t.denote}
    (hq : PolyForm.Valid φ W q x) (hd : q.degree ≤ 2)
    (hb : PolyResult φ (HubWorld.push W k r x) r (k+1) body y holder events) :
    PolyResult φ W r k (q.commit p holder tag body) y holder (⟨tag, Sig.encodeWords r x⟩ :: events) := by
  obtain ⟨hv, hd'⟩ := hq (Nat.le_refl _) W (.refl _ _)
  refine ⟨?_, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, Nat.le_trans hd' hd⟩, hb.degree⟩,
      congrArg (1 + ·) hb.cells, ?_, ?_⟩
  · intro st
    let e := HubTranscriptEffect.mk ⟨tag, Sig.encodeWords r x⟩ holder (p + st.phaseOffset) s
    have phase : (e.absorb st).phaseOffset = st.phaseOffset := by
      unfold HubTranscriptEffect.absorb
      split <;> rfl
    have hr := hb.run (e.absorb st)
    rw [phase] at hr
    simp only [PolyForm.commit, evalSem, splitDeltaEnv_omegaSplitCtxSec, hv, ← HubWorld.delta_push]
    exact congrArg (fun z : StepOutcome t.denote × StepObs =>
      (z.1, StepObs.append { StepObs.empty with transcriptCount := (e.words st).length } z.2)) hr
  · change 1 + body.committedScalarElems = events.length + 1
    rw [hb.count, Nat.add_comm]
  · intro offset
    simp only [PolyForm.commit, residualHubTrace, splitDeltaEnv_omegaSplitCtxSec, hv,
      ← HubWorld.delta_push]
    let event := HubTranscriptEffect.mk ⟨tag, Sig.encodeWords r x⟩ holder (p + offset) s
    exact congrArg (Option.map (event :: ·)) (hb.trace offset)

/-- The affine optimization is observable: a constant factor can avoid
a spill. Its availability must be preserved by every future renaming. -/
@[expose] def PolyRoute.agrees (ψ : PhiEnv Ψ) :
    {u : Ty Sig} → PolyRoute Ψ l r s u → u.denote → PolyPlan → Prop
  | _, .input v, x, d => x = lookupPhi ψ v ∧ d = .pure 1
  | _, .affine q, x, d => x = q.eval ψ ∧ d = .pure (if q.terms.isEmpty then 0 else 1)
  | _, .emit _, _, d => d.affine = false

structure PolyBound (bound : Nat) (φ : PhiEnv Φ) (W : HubWorld Sig)
    (g : PolyGen Φ k r s t) (x : t.denote) (d : PolyPlan) : Prop where
  route : ∀ {Ψ l} (ρ : PhiRen Φ Ψ) (h : k ≤ l) (ψ : PhiEnv Ψ), φ = ρ.pull ψ →
    PolyRoute.agrees ψ (g.route ρ h) x d
  run : ∀ {Ψ l u} (ρ : PhiRen Φ Ψ) (h : k ≤ l) (p : Nat) (holder : CommitHolder)
    (f : ∀ {j}, l ≤ j → PolyForm Ψ j r s t → Term Sig Ψ (mkCellDeltaCtxSec Sig r s j) p p u s)
    (ψ : PhiEnv Ψ) (V : HubWorld Sig) (y : u.denote) (tail : List HubEmission),
    φ = ρ.pull ψ → HubExt k W V →
    (∀ {j} (h' : l ≤ j) (q : PolyForm Ψ j r s t) (U : HubWorld Sig), HubExt l V U →
      PolyForm.Valid ψ U q x → q.degree ≤ bound → q.degree = d.degree →
      PolyResult ψ U r j (f h' q) y holder tail) →
    PolyResult ψ V r l (g.run ρ h p holder f) y holder (d.events ++ tail)

abbrev PolyValid (φ : PhiEnv Φ) (W : HubWorld Sig) (g : PolyGen Φ k r s t)
    (x : t.denote) (d : PolyPlan) : Prop := PolyBound 2 φ W g x d

namespace PolyValid
variable {d e : PolyPlan}

private theorem view {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r}
    {q : TypedAffine Φ r s} (hg : PolyValid φ W g x d) (he : g.view = some q) :
    x = q.eval φ ∧ d = .pure (if q.terms.isEmpty then 0 else 1) := by
  have hv := hg.route (.refl _) (Nat.le_refl k) φ rfl
  unfold PolyGen.view at he
  cases h : g.route (.refl _) (Nat.le_refl k) with
  | emit _ => rw [h] at he; cases he
  | input v =>
    rw [h] at he hv
    cases he
    exact ⟨hv.1.trans (TypedAffine.atom_eval φ v).symm, hv.2⟩
  | affine z =>
    rw [h] at he hv
    cases he
    exact hv

private theorem noView {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r}
    (hg : PolyValid φ W g x d) (he : g.view = none) : d.affine = false := by
  have hv := hg.route (.refl _) (Nat.le_refl k) φ rfl
  unfold PolyGen.view at he
  cases h : g.route (.refl _) (Nat.le_refl k) <;> rw [h] at he hv
  · cases he
  · cases he
  · exact hv

theorem affine (q : TypedAffine Φ r s) (φ : PhiEnv Φ) (W : HubWorld Sig) :
    PolyValid φ W (PolyGen.affine (k := k) q) (q.eval φ)
      (.pure (if q.terms.isEmpty then 0 else 1)) := by
  constructor
  · intro Ψ l ρ h ψ hp
    subst φ
    exact ⟨(q.rename_eval ρ ψ).symm, by simp [TypedAffine.rename]⟩
  intro Ψ l u ρ h p holder f ψ V y tail hp he hf
  subst φ
  rw [← q.rename_eval ρ ψ] at hf
  exact hf (Nat.le_refl _) (q.rename ρ).form V (.refl _ _) (TypedAffine.form_valid _ _ _)
    (by change (if (q.rename ρ).terms.isEmpty then 0 else 1) ≤ 2; split <;> decide)
    (by simp [TypedAffine.form, PolyPlan.pure, TypedAffine.rename])

theorem wk (ρ : PhiRen Φ Ψ) (h : k ≤ l) (hp : φ = ρ.pull ψ) (he : HubExt k W V)
    {g : PolyGen Φ k r s t} {v : t.denote} (hg : PolyValid φ W g v d) :
    PolyValid ψ V (g.wk ρ h) v d := by
  constructor
  · intro Χ j σ h' χ hp'
    exact hg.route (σ.comp ρ) (Nat.le_trans h h') χ (hp.trans (congrArg ρ.pull hp'))
  intro Χ j u σ h' p holder f χ U y tail hp' he' hf
  exact hg.run (σ.comp ρ) (Nat.le_trans h h') p holder f χ U y tail
    (hp.trans (congrArg ρ.pull hp')) (HubExt.trans h he he') hf

theorem input (φ : PhiEnv Φ) (W : HubWorld Sig) (v : PhiVar Φ (.alg r) s) :
    PolyValid φ W (PolyGen.input (k := k) v) (lookupPhi φ v) (.pure 1) := by
  constructor
  · intro Ψ l ρ h ψ hp
    subst φ
    exact ⟨(ρ.lookup _ _).symm, rfl⟩
  intro Ψ l u ρ h p holder f ψ V y tail hp _ hf
  subst φ
  exact hf (Nat.le_refl _) (.input (ρ.var v)) V (.refl _ _)
    (by rw [← ρ.lookup]; exact PolyForm.Valid.input _ _ _) (by exact Nat.le_succ 1) rfl

theorem const (φ : PhiEnv Φ) (W : HubWorld Sig) (x : Sig.Carrier r) :
    PolyValid φ W (PolyGen.const (r := r) (s := s) (k := k) x) x (.pure 0) :=
  affine ⟨x, []⟩ φ W

theorem hub (φ : PhiEnv Φ) (W : HubWorld Sig) (i : Fin k) :
    PolyValid φ W (PolyGen.hub (s := s) (r := r) i) (W r i.val) .hub := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro Ψ l u ρ h p holder f ψ V y tail _ he hf
  have hi : i.val < l := Nat.lt_of_lt_of_le i.isLt h
  exact hf (Nat.le_refl _) (.hub ⟨i.val, hi⟩) V (.refl _ _)
    (by rw [← he r _ i.isLt]; exact PolyForm.Valid.hub _ _ ⟨i.val, hi⟩) (Nat.le_succ 1) rfl

theorem neg {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r} (hg : PolyValid φ W g x d) :
    PolyValid φ W g.neg ((Sig.ring r).neg x) d := by
  unfold PolyGen.neg
  cases h : g.view with
  | none =>
    refine ⟨fun _ _ _ _ => noView hg h, ?_⟩
    intro Ψ l u ρ h p holder f ψ V y tail hp he hf
    exact hg.run ρ h p holder (fun h' q => f h' q.neg) ψ V y tail hp he
      fun {_} h' q U he' hq hd hdeg => hf h' q.neg U he' hq.neg hd hdeg
  | some q =>
    obtain ⟨hx, hd⟩ := view hg h
    rw [hx, hd, ← q.neg_eval]
    simpa only [TypedAffine.neg, TypedAffine.scale, List.isEmpty_map] using
      (affine (k := k) q.neg φ W (s := s))

theorem scale (c : Sig.Carrier r) {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r}
    (hg : PolyValid φ W g x d) : PolyValid φ W (g.scale c) ((Sig.ring r).mul c x) d := by
  unfold PolyGen.scale
  cases h : g.view with
  | none =>
    refine ⟨fun _ _ _ _ => noView hg h, ?_⟩
    intro Ψ l u ρ h p holder f ψ V y tail hp he hf
    exact hg.run ρ h p holder (fun h' q => f h' (q.scale c)) ψ V y tail hp he
      fun {_} h' q U he' hq hd hdeg => hf h' (q.scale c) U he' (hq.scale c) hd hdeg
  | some q =>
    obtain ⟨hx, hd⟩ := view hg h
    rw [hx, hd, ← q.scale_eval]
    simpa only [TypedAffine.scale, List.isEmpty_map] using
      (affine (k := k) (q.scale c) φ W (s := s))

private theorem zipWith {bound : Nat} {g : PolyGen Φ k r s a} {g' : PolyGen Φ k r s b}
    {x : a.denote} {x' : b.denote} {v : t.denote} (degree : Nat)
    (op : ∀ {Ψ j}, PolyForm Ψ j r s a → PolyForm Ψ j r s b → PolyForm Ψ j r s t)
    (hop : ∀ {Ψ j} (q : PolyForm Ψ j r s a) (q' : PolyForm Ψ j r s b) (ψ : PhiEnv Ψ)
        (U : HubWorld Sig), PolyForm.Valid ψ U q x → PolyForm.Valid ψ U q' x' →
        q.degree ≤ bound → q'.degree ≤ bound → q.degree = d.degree → q'.degree = e.degree →
        PolyForm.Valid ψ U (op q q') v ∧ (op q q').degree ≤ 2 ∧ (op q q').degree = degree)
    (hg : PolyBound bound φ W g x d) (hg' : PolyBound bound φ W g' x' e) :
    PolyValid φ W (PolyGen.zipWith op g g') v ⟨degree, false, d.events ++ e.events⟩ := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro Ψ l u ρ h p holder f ψ V y tail hp he hf
  dsimp only
  rw [List.append_assoc]
  refine hg.run ρ h p holder (fun h₁ q =>
    g'.run ρ (Nat.le_trans h h₁) p holder fun h₂ q' =>
      f (Nat.le_trans h₁ h₂) (op (q.wk h₂) q')) ψ V y (e.events ++ tail) hp he ?_
  intro j h₁ q U he₁ hq hd eq
  refine hg'.run ρ (Nat.le_trans h h₁) p holder
    (fun h₂ q' => f (Nat.le_trans h₁ h₂) (op (q.wk h₂) q')) ψ U y tail hp (HubExt.trans h he he₁) ?_
  intro m h₂ q' T he₂ hq' hd' eq'
  obtain ⟨hok, hdeg, heq⟩ := hop (q.wk h₂) q' ψ T (hq.wk h₂ he₂) hq' hd hd' eq eq'
  exact hf (Nat.le_trans h₁ h₂) _ T (HubExt.trans h₁ he₁ he₂) hok hdeg heq

theorem pair {g : PolyGen Φ k r s a} {g' : PolyGen Φ k r s b} {x : a.denote} {y : b.denote}
    (hg : PolyValid φ W g x d) (hg' : PolyValid φ W g' y e) :
    PolyValid φ W (g.pair g') (x, y) (d.pair e) := by
  refine zipWith (Nat.max d.degree e.degree) PolyForm.pair ?_ hg hg'
  intro Ψ j q q' ψ U hq hq' hd hd' he he'
  exact ⟨hq.pair hq', Nat.max_le.mpr ⟨hd, hd'⟩, by simp only [PolyForm.pair, he, he']⟩

private def inputBound : AlgBinOp → Nat
  | .mul => 1
  | .add | .sub => 2

private theorem prepare (op : AlgBinOp) (tag : UInt64)
    {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r} (hg : PolyValid φ W g x d) :
    PolyBound (inputBound op) φ W (g.prepare op tag) x (d.prepare op tag (Sig.encodeWords r x)) := by
  constructor
  · intro Ψ l ρ h ψ hp
    unfold PolyPlan.prepare
    split <;> rfl
  intro Ψ l u ρ h p holder f ψ V y tail hp he hf
  let extra : List HubEmission :=
    if op == .mul && decide (1 < d.degree) then [⟨tag, Sig.encodeWords r x⟩] else []
  have ev : (d.prepare op tag (Sig.encodeWords r x)).events = d.events ++ extra := by
    unfold PolyPlan.prepare extra
    split <;> simp
  rw [ev, List.append_assoc]
  refine hg.run ρ h p holder (fun {j} h' q =>
    if op == .mul && decide (1 < q.degree) then
      q.commit p holder tag (f (Nat.le.step h') (.hub ⟨j, Nat.lt_succ_self j⟩))
    else f h' q) ψ V y (extra ++ tail) hp he ?_
  intro j h' q U he' hq hd eq
  unfold extra
  rw [eq]
  split
  · rename_i ht
    refine PolyResult.commit holder tag hq hd ?_
    have ext := HubWorld.push_ext U j r x
    refine hf (Nat.le.step h') (.hub ⟨j, Nat.lt_succ_self j⟩) _ (HubExt.trans h' he' ext) ?_ ?_ ?_
    · let i : Fin (j+1) := ⟨j, Nat.lt_succ_self j⟩
      have hi : PolyForm.Valid ψ (HubWorld.push U j r x) (PolyForm.hub (r := r) (s := s) i)
          (HubWorld.push U j r x r j) := PolyForm.Valid.hub ψ (HubWorld.push U j r x) i
      rw [HubWorld.push_last] at hi
      intro n hn G heG
      exact hi hn G heG
    · show 1 ≤ inputBound op
      cases op <;> decide
    · rw [PolyPlan.prepare, ite_eq_left ht]; rfl
  · rename_i hn
    refine hf h' q U he' hq ?_ (by rw [PolyPlan.prepare, ite_eq_right hn]; exact eq)
    cases op with
    | mul =>
      apply Nat.le_of_not_gt
      intro hc
      exact hn (Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (eq ▸ (show 1 < q.degree from hc))⟩)
    | add | sub => exact hd

private theorem binCps (op : AlgBinOp) (tl tr : UInt64)
    {g g' : PolyGen Φ k r s (.alg r)} {x y : Sig.Carrier r}
    (hg : PolyValid φ W g x d) (hg' : PolyValid φ W g' y e) :
    PolyValid φ W (PolyGen.binCps op tl tr g g') (evalAlgBin r op x y)
      (PolyPlan.combine op (d.prepare op tl (Sig.encodeWords r x))
        (e.prepare op tr (Sig.encodeWords r y))) := by
  refine zipWith _ (PolyForm.bin op) ?_ (prepare op tl hg) (prepare op tr hg')
  intro Ψ j q q' ψ U hq hq' hd hd' he he'
  refine ⟨hq.bin op hq', ?_, by cases op <;> simp only [PolyForm.bin, he, he']⟩
  cases op with
  | add | sub => exact Nat.max_le.mpr ⟨hd, hd'⟩
  | mul => exact Nat.add_le_add hd hd'

private theorem merge_degree (xs ys : TypedAffine.Terms Φ r s) :
    (if (TypedAffine.merge xs ys).isEmpty then 0 else 1) =
    Nat.max (if xs.isEmpty then 0 else 1) (if ys.isEmpty then 0 else 1) := by
  cases xs with
  | nil => cases ys <;> rfl
  | cons x xs =>
    obtain ⟨v,c⟩ := x
    have hn : (TypedAffine.merge ((v,c) :: xs) ys).isEmpty = false := by
      rw [TypedAffine.merge]
      cases TypedAffine.merge xs ys with
      | nil => rfl
      | cons a l => obtain ⟨w,t⟩ := a; rw [TypedAffine.insert]; split <;> rfl
    rw [hn]
    cases ys <;> rfl

private theorem scalarView {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r}
    (hg : PolyValid φ W g x d) (hd : d.scalar = true) :
    g.view = some ⟨x, []⟩ := by
  cases h : g.view with
  | none => simp [PolyPlan.scalar, noView hg h] at hd
  | some q =>
    obtain ⟨c,ts⟩ := q
    obtain ⟨hx,hp⟩ := view hg h
    cases ts with
    | nil => rw [hx]; rfl
    | cons => simp [hp, PolyPlan.scalar, PolyPlan.pure] at hd

private theorem affineView {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r}
    (hg : PolyValid φ W g x d) (hd : d.affine = true) :
    ∃ q, g.view = some q := by
  cases h : g.view with
  | none => simp [noView hg h] at hd
  | some q => exact ⟨_, rfl⟩

theorem bin (op : AlgBinOp) (tl tr : UInt64)
    {g g' : PolyGen Φ k r s (.alg r)} {x y : Sig.Carrier r}
    (hg : PolyValid φ W g x d) (hg' : PolyValid φ W g' y e) :
    PolyValid φ W (PolyGen.bin op tl tr g g') (evalAlgBin r op x y)
      (.bin op tl tr (Sig.encodeWords r x) (Sig.encodeWords r y) d e) := by
  unfold PolyGen.bin
  split
  · rename_i q z hq hz
    obtain ⟨hx,hd⟩ := view hg hq
    obtain ⟨hy,he⟩ := view hg' hz
    rw [evalAlgBin, hx, hy, hd, he, ← TypedAffine.add_eval]
    have h := affine (s := s) (k := k) (q.add z) φ W
    erw [merge_degree q.terms z.terms] at h
    exact h
  · rename_i q z hq hz
    obtain ⟨hx,hd⟩ := view hg hq
    obtain ⟨hy,he⟩ := view hg' hz
    rw [evalAlgBin, hx, hy, hd, he]
    change PolyValid φ W (PolyGen.affine (k := k) (q.add z.neg))
      ((Sig.ring r).add (q.eval φ) ((Sig.ring r).neg (z.eval φ))) _
    erw [← z.neg_eval, ← TypedAffine.add_eval]
    have h := affine (s := s) (k := k) (q.add z.neg) φ W
    erw [merge_degree q.terms z.neg.terms] at h
    simp only [TypedAffine.neg, TypedAffine.scale, List.isEmpty_map] at h
    exact h
  · rename_i c hc
    obtain ⟨hx,hd⟩ := view hg hc
    rw [hx, hd]
    exact scale c hg'
  · rename_i c hc hn
    obtain ⟨hy,he⟩ := view hg' hc
    have h : d.scalar ≠ true := fun hd => hn x (scalarView hg hd)
    rw [hy, he, PolyPlan.bin, ite_eq_right (fun h' => h (Bool.and_eq_true_iff.mp h').2)]
    rw [evalAlgBin, (Sig.ring r).mul_comm]
    exact scale c hg
  · rename_i op _ _ _ hx hy ha hs
    unfold PolyPlan.bin
    split
    · rename_i h
      obtain ⟨hm, hd⟩ := Bool.and_eq_true_iff.mp h
      exact False.elim (hx x (eq_of_beq hm) (scalarView hg hd))
    split
    · rename_i h
      obtain ⟨hm, he⟩ := Bool.and_eq_true_iff.mp h
      exact False.elim (hy y (eq_of_beq hm) (scalarView hg' he))
    split
    · rename_i h
      obtain ⟨hh, he⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hm, hd⟩ := Bool.and_eq_true_iff.mp hh
      obtain ⟨q, hq⟩ := affineView hg hd
      obtain ⟨z, hz⟩ := affineView hg' he
      cases op with
      | add => exact False.elim (ha q z rfl hq hz)
      | sub => exact False.elim (hs q z rfl hq hz)
      | mul => contradiction
    exact binCps op tl tr hg hg'

theorem letHub (tag : UInt64)
    {g : PolyGen Φ k r s (.alg r)} {x : Sig.Carrier r} {v : t.denote}
    {body : ∀ {Ψ l}, PhiRen Φ Ψ → k ≤ l → Fin l → PolyGen Ψ l r s t}
    (hg : PolyValid φ W g x d)
    (hb : ∀ {Ψ l} (ρ : PhiRen Φ Ψ) (h : k ≤ l) (i : Fin l) (ψ : PhiEnv Ψ) (V : HubWorld Sig),
      φ = ρ.pull ψ → HubExt k W V → V r i.val = x → PolyValid ψ V (body ρ h i) v e) :
    PolyValid φ W (PolyGen.letHub tag g body) v (.letHub tag (Sig.encodeWords r x) d e) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro Ψ l u ρ h p holder f ψ V y tail hp he hf
  simp only [PolyPlan.letHub, List.append_assoc, List.cons_append]
  refine hg.run ρ h p holder (fun {j} h' q =>
    q.commit p holder tag <|
      (body ρ (Nat.le.step (Nat.le_trans h h')) ⟨j, Nat.lt_succ_self j⟩).run
        (.refl Ψ) (Nat.le_refl _) p holder fun h'' z => f (Nat.le_trans (Nat.le.step h') h'') z)
      ψ V y (⟨tag, Sig.encodeWords r x⟩ :: e.events ++ tail) hp he ?_
  intro j h' q U he' hq hd _
  refine PolyResult.commit holder tag hq hd ?_
  have ext := HubExt.trans h' he' (HubWorld.push_ext U j r x)
  refine (hb ρ (Nat.le.step (Nat.le_trans h h')) ⟨j, Nat.lt_succ_self j⟩ ψ
    (HubWorld.push U j r x) hp (HubExt.trans h he ext) (HubWorld.push_last U j r x)).run
    (.refl Ψ) (Nat.le_refl _) p holder
    (fun h'' z => f (Nat.le_trans (Nat.le.step h') h'') z) ψ _ y tail rfl (.refl _ _) ?_
  intro m h'' z T he'' hz hd' eq
  exact hf _ z T (HubExt.trans (Nat.le.step h') ext he'') hz hd' eq

theorem stage_result (p : Nat) (holder : CommitHolder) {g : PolyGen Φ 0 r s t} {v : t.denote}
    (hg : PolyValid φ W g v d) :
    PolyResult φ W r 0 (g.stage p holder) v holder d.events := by
  rw [← List.append_nil d.events]
  refine hg.run (.refl Φ) (Nat.le_refl 0) p holder
    (fun {_} _ q => .ret (Nat.le_refl p) (q.expr (Nat.le_refl _))) φ W v [] rfl (.refl _ _) ?_
  intro j _ q U _ hq hd _
  obtain ⟨hv, hd'⟩ := hq (Nat.le_refl _) U (.refl _ _)
  refine ⟨?_, Nat.le_trans hd' hd, rfl, rfl, fun _ => rfl⟩
  intro st
  simp only [evalSem, hv]
  rfl

theorem stage (p : Nat) (holder : CommitHolder) {g : PolyGen Φ 0 r s t} {v : t.denote}
    (hg : PolyValid φ W g v d) (st : MachineState) :
    (match (evalSem φ .nil st (PolyGen.stage p holder g)).1 with
    | .ok x _ => x = v
    | .trapped .. => False) ∧
    (costStaticCircuit (PolyGen.stage p holder g)).maxDegree ≤ 2 := by
  have hv := stage_result p holder hg
  refine ⟨?_, hv.degree⟩
  have h := hv.run st
  simp only [HubWorld.delta] at h
  erw [h]

/-- Commit an input under an unrelated hidden word, then reuse its wire. -/
theorem mixed_world_witness :
    let Φ : IntCtx stdAlgSig := [(.word 64,.hid), (.alg .gf2_64,.pub)]
    let φ : PhiEnv Φ := .cons 7#64 (.cons GF2_64.one .nil)
    let W : HubWorld stdAlgSig := fun r _ => (stdAlgSig.ring r).zero
    let i : PhiVar Φ (.alg .gf2_64) .pub := .there (.here rfl)
    let g : PolyGen Φ 0 .gf2_64 .pub (.alg .gf2_64) := .input i
    let both := PolyGen.letHub 0x99 g fun {_ _} _ _ j => PolyGen.pair (.hub j) (.hub j)
    let payload := stdAlgSig.encodeWords .gf2_64 GF2_64.one
    let plan := PolyPlan.letHub 0x99 payload (.pure 1) (.pair .hub .hub)
    PolyForm.Valid φ W (PolyForm.input (k := 0) i) GF2_64.one ∧
    PolyBound 1 φ W (g.prepare .mul 0x98) GF2_64.one ⟨1,false,[]⟩ ∧
    PolyValid φ W both (GF2_64.one, GF2_64.one) plan ∧
    PolyResult φ W .gf2_64 0 (both.stage 0 .localProver) (GF2_64.one, GF2_64.one)
      .localProver [⟨0x99,payload⟩] := by
  intro Φ φ W i g both payload plan
  have hg : PolyValid φ W g GF2_64.one (.pure 1) := input φ W i
  have hb : PolyValid φ W both (GF2_64.one, GF2_64.one) plan := by
    refine letHub 0x99 (body := fun {_ _} _ _ j => PolyGen.pair (.hub j) (.hub j)) hg ?_
    intro Ψ l ρ h j ψ V _ _ hj
    rw [← hj]
    exact pair (hub ψ V j) (hub ψ V j)
  exact ⟨PolyForm.Valid.input φ W i, prepare .mul 0x98 hg, hb, stage_result 0 .localProver hb⟩

end PolyValid

end Aurora.Meta.HigherOrderNbe
