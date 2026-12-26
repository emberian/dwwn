module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.DependentTyping.Typing
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

/-! # Checked runtime erasure for dependent intersections

A value and its refinement have one runtime representation. The introduction
rule has two typing derivations with the very same usage. The mutual induction
below ensures both sides have successful erasures, including suspended K code.
-/

public section
namespace Aurora.Core.DependentTyping
open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

variable {E : GlobalEnv} {U : UnfoldSet}
  {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}

private theorem valid_rename (ξ : Nat → Nat) (r : RABT) :
    (rRename ξ r).valid = r.valid := by
  induction r generalizing ξ <;> simp only [rRename, RABT.valid, *]

private theorem valid_lift {τ : Nat → RABT} (h : ∀ i, (τ i).valid = true) (k i : Nat) :
    (rLiftSubst k τ i).valid = true := by
  unfold rLiftSubst
  split
  · rfl
  · rw [valid_rename, h]

private theorem valid_subst {τ : Nat → RABT} (h : ∀ i, (τ i).valid = true) (r : RABT) :
    (rSubst τ r).valid = r.valid := by
  induction r generalizing τ <;>
    simp (disch := first | assumption | exact valid_lift h _) only [rSubst, RABT.valid, *]

/-- Exact commutation on open terms, including rejection of a live unsupported
head. The simultaneous substitution can change the free-variable context. -/
theorem eraseChecked_subst {θ : Nat → ABT} {τ : Nat → RABT}
    (h : ∀ i, eraseChecked (θ i) = some (τ i)) (a : ABT) :
    eraseChecked (subst θ a) = (eraseChecked a).map (rSubst τ) := by
  have he : (fun i => eraseABT (θ i)) = τ := funext fun i => eraseChecked_eq (h i)
  have hv (i : Nat) : (τ i).valid = true := by
    have hi := h i
    have heq := eraseChecked_eq hi
    simp only [eraseChecked, heq] at hi
    split at hi
    · assumption
    · contradiction
  simp only [eraseChecked, eraseABT_subst, he, valid_subst hv]
  split <;> rfl

/-- The runtime substitution used by complete development agrees with
capture-avoiding substitution through any number of binders. -/
theorem eraseChecked_subst0 {a : ABT} {r : RABT}
    (ha : eraseChecked a = some r) (body : ABT) :
    eraseChecked (substAt 0 a body) = (eraseChecked body).map (rSubst0 r) := by
  apply eraseChecked_subst (θ := substAtEnv 0 a) (τ := fun | 0 => r | i + 1 => .rVar i)
  intro i
  cases i with
  | zero =>
    change eraseChecked (substAt 0 a (.bvar 0)) = some r
    rw [substAt0_bvar0]
    exact ha
  | succ _ => rfl

theorem eraseChecked_projections (v : ABT) :
    eraseChecked (mkIProjL v) = eraseChecked v ∧
    eraseChecked (mkIProjR v) = eraseChecked v := ⟨rfl, rfl⟩

theorem eraseChecked_refineIntro (A P w h : ABT) :
    eraseChecked (mkRefineIntro A P w h) = eraseChecked w ∧
    eraseChecked (mkPair .zero (substAt 0 w P) (rename (· + 1) A) h w) = eraseChecked w :=
  ⟨rfl, rfl⟩

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

private theorem valid_pair (q : FIPGrade) (A B : ABT) {a b : ABT}
    (ha : Erasable a) (hb : Erasable b) : Erasable (mkPair q A B a b) := by
  cases q <;> first | exact hb | exact both ha hb

mutual
  theorem HasType.erasable {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT} :
      HasType E U Ξ σ m γ t A → Erasable t
    | .var _ _ _ _ _ _ _ _ => rfl
    | .univ _ _ _ _ _ => rfl
    | .emptyTy _ _ => rfl
    | .unitTy _ _ => rfl
    | .boolTy _ _ => rfl
    | .word64Ty _ _ => rfl
    | .natTy _ _ => rfl
    | .star _ _ => rfl
    | .boolVal _ _ b => by cases b <;> rfl
    | .primLit _ _ _ => rfl
    | .primBin _ ha hb _ => both (HasType.erasable ha) (HasType.erasable hb)
    | .natZero _ _ => rfl
    | .natSucc hn => by
      have ih := HasType.erasable hn
      exact ih
    | .sumTy _ _ => rfl
    | .inl _ _ ha => by
      have ih := HasType.erasable ha
      exact ih
    | .inr _ _ hb => by
      have ih := HasType.erasable hb
      exact ih
    | .pi _ _ _ => rfl
    | .lam _ _ _ _ hb => by
      have ih := HasType.erasable hb
      exact ih
    | .app (q := q) _ hf ha _ _ => by
      have ihf := HasType.erasable hf
      have iha := HasType.erasable ha
      cases q
      case zero => exact both ihf rfl
      all_goals exact both ihf iha
    | .coPi _ _ _ => rfl
    | .coLam _ _ _ _ hb => by
      have ih := HasType.erasable hb
      exact ih
    | .coApp (q := q) _ hf ha _ _ => by
      have ihf := HasType.erasable hf
      have iha := HasType.erasable ha
      cases q
      case zero => exact both ihf rfl
      all_goals exact both ihf iha
    | .sigma _ _ _ => rfl
    | .pair (q := q) (A := X) (B := Y) _ _ _ ha hb _ _ =>
      valid_pair q X Y (HasType.erasable ha) (HasType.erasable hb)
    | .letPair _ _ _ _ _ _ _ hs hb _ => both (HasType.erasable hs) (HasType.erasable hb)
    | .eqTy _ _ _ => rfl
    | .refl _ _ => rfl
    | .certRing64 _ _ _ => rfl
    | .eqElim _ _ _ _ _ _ h => by
      have ih := HasType.erasable h
      exact ih
    | .isect _ _ => rfl
    | .isectIntro _ _ hw _ _ => by
      have ih := HasType.erasable hw
      exact ih
    | .isectProjL h => by
      have ih := HasType.erasable h
      exact ih
    | .isectProjR h => by
      have ih := HasType.erasable h
      exact ih
    | .absurd h _ => by
      have ih := HasType.erasable h
      exact ih
    | .unitElim (starBr := br) _ _ hs hb _ =>
      both (HasType.erasable hs) ((valid_rename (· + 1) (eraseABT br)).trans (HasType.erasable hb))
    | .boolIf _ hs hl hr _ =>
      both (both (HasType.erasable hs) (HasType.erasable hl)) (HasType.erasable hr)
    | .boolElim _ _ hs hl hr _ =>
      both (both (HasType.erasable hs) (HasType.erasable hl)) (HasType.erasable hr)
    | .sumElim _ _ _ _ _ _ hs hl hr _ =>
      both (both (HasType.erasable hs) (HasType.erasable hl)) (HasType.erasable hr)
    | .cut _ _ _ _ hp hc _ _ => both (HasType.erasable hp) (HasType.erasable hc)
    | .upM0LTy h => by
      have ih := HasType.erasable h
      exact ih
    | .upM0L h => by
      have ih := HasType.erasable h
      exact ih
    | .downM0L _ h => by
      have ih := HasType.erasable h
      exact ih
    | .upM0KTy h => by
      have ih := HasType.erasable h
      exact ih
    | .upM0K _ _ h => by
      have ih := HasKProducer.erasable h
      exact ih
    | .coThunkTy h => by
      have ih := HasType.erasable h
      exact ih
    | .coThunk _ _ h => by
      have ih := HasKConsumer.erasable h
      exact ih
    | .upGM0Ty _ => rfl
    | .upGM0 _ _ => rfl
    | .constGlobal _ _ _ _ _ _ _ => rfl
    | .subUsage h _ => HasType.erasable h
    | .subType h _ _ => HasType.erasable h

  theorem HasKProducer.erasable {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {t A : ABT} :
      HasKProducer E U Ξ σ γ t A → Erasable t
    | .valToK _ h => by
      have ih := HasType.erasable h
      exact ih
    | .forceM0K _ h => by
      have ih := HasType.erasable h
      exact ih
    | .mu _ h => by
      have ih := HasKCmd.erasable h
      exact ih
    | .subUsage h _ => HasKProducer.erasable h

  theorem HasKConsumer.erasable {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {t A : ABT} :
      HasKConsumer E U Ξ σ γ t A → Erasable t
    | .coVar _ _ => rfl
    | .muTilde _ _ _ h => by
      have ih := HasKCmd.erasable h
      exact ih
    | .subUsage h _ => HasKConsumer.erasable h

  theorem HasKCmd.erasable {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {t : ABT} :
      HasKCmd E U Ξ σ γ t → Erasable t
    | .cutCmd hp hc _ => both (HasKProducer.erasable hp) (HasKConsumer.erasable hc)
    | .haltCmd hp => by
      have ih := HasKProducer.erasable hp
      exact ih
    | .subUsage h _ => HasKCmd.erasable h
end

theorem HasType.eraseChecked_total (h : HasType E U Ξ σ m γ t A) :
    ∃ e, eraseChecked t = some e := ⟨_, h.erasable.checked⟩

theorem Erasable.witness : Erasable (mkIProjR (mkRefineIntro mkUnitTy mkUnitTy mkStar mkStar)) :=
  rfl

/-! ## Parallel simulation

Parallel reduction contracts many redexes at once. Literal equality would be
false even for addition of two literals. We use simultaneous runtime reduction,
with a reflexive step for the projections. The environment is translated at
lookup and the congruence rule uses only runtime children.

This is a forward simulation. Erasing the grade of a let prevents the
converse. For example, a runtime pair scrutinized by a body returning
index 0 could be the whole surviving field of a grade-zero pair, or
a regular pair whose second field is returned. Both rules can apply.
A deterministic evaluator would need the missing layout evidence. -/

@[expose] def rSubstAt (k : Nat) (arg body : RABT) : RABT :=
  rSubst (fun i => if i < k then .rVar i else if i = k then rRename (· + k) arg
    else .rVar (i - 1)) body

theorem eraseABT_substAt (k : Nat) (a body : ABT) :
    eraseABT (substAt k a body) = rSubstAt k (eraseABT a) (eraseABT body) := by
  unfold substAt rSubstAt
  rw [eraseABT_subst]
  apply congrArg (fun θ => rSubst θ (eraseABT body))
  funext i
  unfold substAtEnv
  split
  · rfl
  · split
    · exact eraseABT_rename _ _
    · rfl

/-- Erasing the first component of a grade-zero pair is valid at a let
only when the second binder (index 1) cannot affect the residual. -/
@[expose] def IgnoresFirst (body : RABT) : Prop :=
  ∀ v, rSubstAt 1 v body = rSubstAt 1 .rUnit body

/-- Raw parallel reduction can project unequal representations or read
an erased binder. In particular, an untyped zero-grade identity would
return the discarded argument. For each erased beta redex we need exactly
the substitution equality for the chosen parallel reducts. -/
@[expose] def ErasureGuard (E : GlobalEnv) (U : UnfoldSet) : ABT → Prop
  | .node (.Obs sel 1) (.cons 0 (.node (.Cocase [0, 0, 1])
      (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 _ (.cons 1 body .nil)))) (.cons 0 a .nil)) =>
    if erasedAppSelector sel && sel == tag then
      ∀ b' a', ParRedABT E U body b' → ParRedABT E U a a' →
        rSubstAt 0 (eraseABT a') (eraseABT b') = rSubstAt 0 .rUnit (eraseABT b')
    else True
  | .node (.Con 50 2) (.cons 0 w (.cons 0 p .nil)) => eraseABT w = eraseABT p
  | .node (.ElimPos _ [2]) (.cons 0 (.node (.Con 100 4) _) (.cons 1 _ (.cons 2 body .nil))) =>
    ∀ body', ParRedABT E U body body' → IgnoresFirst (eraseABT body')
  | _ => True

mutual
  @[expose] def ErasureSafe (E : GlobalEnv) (U : UnfoldSet) : ABT → Prop
    | .bvar _ => True
    | .node op ks => ErasureGuard E U (.node op ks) ∧ ErasureSafeKids E U ks

  @[expose] def ErasureSafeKids (E : GlobalEnv) (U : UnfoldSet) :
      {ns : List Nat} → ScopedKids ns → Prop
    | _, .nil => True
    | _, .cons _ a as => ErasureSafe E U a ∧ ErasureSafeKids E U as
end

mutual
  inductive RPar (E : GlobalEnv) (U : UnfoldSet) : RABT → RABT → Prop where
    | refl (r) : RPar E U r r
    | cong (op : KernelOp) {xs ys} : RParKids E U xs ys →
        RPar E U (eraseHead op xs) (eraseHead op ys)
    | beta {b b' a a'} : RPar E U b b' → RPar E U a a' →
        RPar E U (.rApp (.rLam b) a) (rSubstAt 0 a' b')
    | cut {a a' b b'} : RPar E U a a' → RPar E U b b' →
        RPar E U (.rLet a b) (rSubstAt 0 a' b')
    | force {a a'} : RPar E U a a' → RPar E U (.rForce (.rThunk a)) a'
    | unit {b b'} : RPar E U b b' → RPar E U (.rLet .rUnit (rRename (· + 1) b)) b'
    | ifTrue {x x' y} : RPar E U x x' → RPar E U (.rIf (.rBool true) x y) x'
    | ifFalse {x y y'} : RPar E U y y' → RPar E U (.rIf (.rBool false) x y) y'
    | left {a a' l l' r} : RPar E U a a' → RPar E U l l' →
        RPar E U (.rCaseSum (.rInl a) l r) (rSubstAt 0 a' l')
    | right {b b' l r r'} : RPar E U b b' → RPar E U r r' →
        RPar E U (.rCaseSum (.rInr b) l r) (rSubstAt 0 b' r')
    | pair {a a' b b' c c'} : RPar E U a a' → RPar E U b b' → RPar E U c c' →
        RPar E U (.rLetPair (.rPair a b) c) (rSubstAt 0 b' (rSubstAt 1 a' c'))
    | erasedPair {b b' c c'} : RPar E U b b' → RPar E U c c' → IgnoresFirst c' →
        RPar E U (.rLetPair b c) (rSubstAt 0 b' (rSubstAt 1 .rUnit c'))
    | prim (op : BinPrim64) (x y : UInt64) :
        RPar E U (.rWordBin op (.rWord64 x) (.rWord64 y)) (.rWord64 (op.eval x y))
    | delta (s : SymRef) (b : ABT) (envSealed : Bool) :
        E s.id = some (b, envSealed) → (if envSealed then U s.id else true) = true →
        RPar E U (.rTag (.Const s)) (eraseABT b)

  inductive RParKids (E : GlobalEnv) (U : UnfoldSet) : List RABT → List RABT → Prop where
    | nil : RParKids E U [] []
    | cons {x y xs ys} : RPar E U x y → RParKids E U xs ys → RParKids E U (x :: xs) (y :: ys)
end

/-- An executable binder-independence check suffices for both erased
beta rules. The residual may be open. No erasure, validity or reduction
premise is needed for the argument. To test a body, take its residual
by substituting unit and check that weakening reconstructs its erasure. -/
theorem eraseChecked_zeroBeta (E : GlobalEnv) (U : UnfoldSet)
    {body : ABT} {b : RABT} (h : eraseChecked body = some (rRename (· + 1) b))
    (D a : ABT) :
    let app := RABT.rApp (.rLam (rRename (· + 1) b)) .rUnit
    eraseChecked (mkApp .zero (mkLam .zero D body) a) = some app ∧
    eraseChecked (mkCoApp .zero (mkCoLam .zero D body) a) = some app ∧
    eraseChecked (substAt 0 a body) = some b ∧ RPar E U app b := by
  intro app
  have he := eraseChecked_eq h
  have hv : b.valid = true := by
    simp only [eraseChecked, he, valid_rename] at h
    split at h
    · assumption
    · contradiction
  have drop (v : RABT) : rSubstAt 0 v (rRename (· + 1) b) = b := by
    unfold rSubstAt
    exact rSubst_shift _ (fun _ => rfl) _
  have live : app.valid = true := by
    simp only [app, RABT.valid, valid_rename, hv, Bool.and_true]
  have e1 : eraseABT (mkApp .zero (mkLam .zero D body) a) = app := by
    change RABT.rApp (.rLam (eraseABT body)) .rUnit = _
    rw [he]
  have e2 : eraseABT (mkCoApp .zero (mkCoLam .zero D body) a) = app := e1
  have run : RPar E U app (rSubstAt 0 .rUnit (rRename (· + 1) b)) :=
    .beta (.refl _) (.refl .rUnit)
  rw [drop] at run
  refine ⟨?_, ?_, ?_, run⟩
  · simp only [eraseChecked, e1, live, ↓reduceIte]
  · simp only [eraseChecked, e2, live, ↓reduceIte]
  · simp only [eraseChecked, eraseABT_substAt, he, drop, hv, ↓reduceIte]

mutual
  theorem ParRedABT.erase {E : GlobalEnv} {U : UnfoldSet} {a b : ABT} :
      ParRedABT E U a b → ErasureSafe E U a → RPar E U (eraseABT a) (eraseABT b)
    | .bvar i, _ => .refl (.rVar i)
    | .congNode op hk, h => by
      rw [eraseABT_node, eraseABT_node]
      exact .cong op (ParRedKids.erase hk h.2)
    | .betaApp q _ hb ha, h => by
      rw [eraseABT_substAt]
      have rb := ParRedABT.erase hb h.2.1.2.2.2.1
      have ra := ParRedABT.erase ha h.2.2.1
      cases q
      case zero =>
        rw [h.1 _ _ hb ha]
        exact .beta rb (.refl .rUnit)
      all_goals exact .beta rb ra
    | .betaCoApp q _ hb ha, h => by
      rw [eraseABT_substAt]
      have rb := ParRedABT.erase hb h.2.1.2.2.2.1
      have ra := ParRedABT.erase ha h.2.2.1
      cases q
      case zero =>
        rw [h.1 _ _ hb ha]
        exact .beta rb (.refl .rUnit)
      all_goals exact .beta rb ra
    | .betaCut _ _ hp hc, h => by
      rw [eraseABT_substAt]
      exact .cut (ParRedABT.erase hp h.2.1) (ParRedABT.erase hc h.2.2.2.1)
    | .betaDownUpK hp, h => .force (ParRedABT.erase hp h.2.1.2.1)
    | .betaDownUpL ht, h => by
      have ih := ParRedABT.erase ht h.2.1.2.1
      exact ih
    | .betaIProjL hw, h => by
      have ih := ParRedABT.erase hw h.2.1.2.2.1.2.1
      exact ih
    | .betaIProjR (w := w) (p := p) (p' := p') hp, h => by
      have eq : eraseABT w = eraseABT p := h.2.1.2.2.1.1
      change RPar E U (eraseABT w) (eraseABT p')
      rw [eq]
      exact ParRedABT.erase hp h.2.1.2.2.1.2.2.1
    | .iotaUnit hb, h => .unit (ParRedABT.erase hb h.2.2.2.1)
    | .iotaEqRefl hb, h => by
      have ih := ParRedABT.erase hb h.2.2.2.1
      exact ih
    | .iotaBoolTrue _ ht, h => .ifTrue (ParRedABT.erase ht h.2.2.2.1)
    | .iotaBoolFalse _ hf, h => .ifFalse (ParRedABT.erase hf h.2.2.2.2.1)
    | .iotaSumInl _ _ ha hl, h => by
      rw [eraseABT_substAt]
      exact .left (ParRedABT.erase ha h.2.1.2.2.2.1) (ParRedABT.erase hl h.2.2.2.1)
    | .iotaSumInr _ _ hb hr, h => by
      rw [eraseABT_substAt]
      exact .right (ParRedABT.erase hb h.2.1.2.2.2.1) (ParRedABT.erase hr h.2.2.2.2.1)
    | .iotaLetPair _ q (a' := a') (body' := c') _ _ ha hb hc, h => by
      unfold subst2ABT
      rw [eraseABT_substAt, eraseABT_substAt]
      have ra := ParRedABT.erase ha h.2.1.2.2.2.1
      have rb := ParRedABT.erase hb h.2.1.2.2.2.2.1
      have rc := ParRedABT.erase hc h.2.2.2.1
      cases q
      case zero =>
        have hi : IgnoresFirst (eraseABT c') := h.1 c' hc
        rw [hi (eraseABT a')]
        exact .erasedPair rb rc hi
      all_goals exact .pair ra rb rc
    | .prim64Bin op x y, _ => .prim op x y
    | .deltaConst s body envSealed hd _ _ hu, _ => .delta s body envSealed hd hu

  theorem ParRedKids.erase {E : GlobalEnv} {U : UnfoldSet} {ns : List Nat} {xs ys : ScopedKids ns} :
      ParRedKids E U xs ys → ErasureSafeKids E U xs → RParKids E U (eraseKids xs) (eraseKids ys)
    | .nil, _ => .nil
    | .cons _ hx hxs, h => .cons (ParRedABT.erase hx h.1) (ParRedKids.erase hxs h.2)
end

/-- Simulation of every permitted parallel step in the checked domain.
Endpoint checks follow for well-typed terms from `HasType.erasable`. -/
theorem eraseChecked_commutes_parRed {a b : ABT}
    (h : ParRedABT E U a b) (safe : ErasureSafe E U a) (ha : Erasable a) (hb : Erasable b) :
    ∃ x y, eraseChecked a = some x ∧ eraseChecked b = some y ∧ RPar E U x y :=
  ⟨_, _, ha.checked, hb.checked, h.erase safe⟩

/-- Neither side of a canonical refinement projection requires its own
runtime computation. This includes a parallel step inside the witness. -/
theorem eraseChecked_refinement_projection {w w' : ABT} (A P cert : ABT)
    (h : ParRedABT E U w w') (hs : ErasureSafe E U w) (hw : Erasable w) (hw' : Erasable w') :
    ∃ x y, eraseChecked (mkIProjL (mkRefineIntro A P w cert)) = some x ∧
      eraseChecked (mkIProjR (mkRefineIntro A P w cert)) = some x ∧
      eraseChecked w' = some y ∧ RPar E U x y := by
  obtain ⟨x, y, hx, hy, hr⟩ := eraseChecked_commutes_parRed h hs hw hw'
  exact ⟨x, y, hx, hx, hy, hr⟩

/-- The second field is the result, and the only mention of the first
field is as an irrelevant argument. Both the congruence and contraction
cases of parallel reduction preserve that independence. -/
private theorem ignores_erased_app {D a t : ABT}
    (h : ParRedABT E U (mkApp .zero (mkLam .zero D (.bvar 1)) a) t) :
    IgnoresFirst (eraseABT t) := by
  generalize src : mkApp .zero (mkLam .zero D (.bvar 1)) a = s at h
  cases h with
  | congNode op kids =>
    cases src
    obtain ⟨_, _, rfl, hf, rest⟩ := parRedKids_cons_inv kids
    obtain ⟨_, _, rfl, _, tail⟩ := parRedKids_cons_inv rest
    cases parRedKids_nil_inv tail
    cases hf with
    | congNode _ ks =>
      obtain ⟨_, _, rfl, _, ks⟩ := parRedKids_cons_inv ks
      obtain ⟨_, _, rfl, _, ks⟩ := parRedKids_cons_inv ks
      obtain ⟨_, _, rfl, hb, ks⟩ := parRedKids_cons_inv ks
      cases parRedKids_nil_inv ks
      cases hb
      exact fun _ => rfl
  | betaApp q _ hb _ =>
    cases q <;> cases src
    cases hb
    exact fun _ => rfl
  | betaCoApp q _ _ _ => cases q <;> cases src
  | _ => cases src

theorem erasedPair_app_safe (x y : UInt64) :
    ErasureSafe emptyGlobalEnv emptyUnfoldSet
      (mkLetPair .pos (mkPair .zero mkWord64Ty mkWord64Ty (mkPrimLit x) (mkPrimLit y))
        mkWord64Ty (mkApp .zero (mkLam .zero mkWord64Ty (.bvar 1)) (.bvar 1))) := by
  have hw : ErasureSafe emptyGlobalEnv emptyUnfoldSet mkWord64Ty := ⟨trivial, trivial⟩
  have hp : ErasureSafe emptyGlobalEnv emptyUnfoldSet
      (mkPair .zero mkWord64Ty mkWord64Ty (mkPrimLit x) (mkPrimLit y)) :=
    ⟨trivial, hw, ⟨trivial, hw, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
  have hb : ErasureSafe emptyGlobalEnv emptyUnfoldSet
      (mkApp .zero (mkLam .zero mkWord64Ty (.bvar 1)) (.bvar 1)) :=
    ⟨fun _ _ hr _ => by cases hr; rfl,
      ⟨trivial, ⟨trivial, trivial⟩, hw, trivial, trivial⟩, trivial, trivial⟩
  exact ⟨fun _ h => ignores_erased_app h, hp, hw, hb, trivial⟩

theorem ignoresFirst_witness : IgnoresFirst (.rVar 0) := fun _ => rfl

theorem erasureSafeKids_witness : ErasureSafeKids emptyGlobalEnv emptyUnfoldSet
    (.cons 0 (mkPrimLit 1) .nil) := ⟨⟨trivial, trivial⟩, trivial⟩

theorem erasureGuard_witness : ErasureGuard emptyGlobalEnv emptyUnfoldSet
    (mkIPairInner mkStar mkStar) := rfl

theorem erasureSafe_witness :
    ErasureSafe emptyGlobalEnv emptyUnfoldSet (mkPrimBin .add (mkPrimLit 1) (mkPrimLit 2)) :=
  ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem eraseChecked_parallel_witness :
    ParRedABT emptyGlobalEnv emptyUnfoldSet
      (mkPrimBin .add (mkPrimLit 1) (mkPrimLit 2)) (mkPrimLit 3) ∧
    ErasureSafe emptyGlobalEnv emptyUnfoldSet (mkPrimBin .add (mkPrimLit 1) (mkPrimLit 2)) ∧
    Erasable (mkPrimBin .add (mkPrimLit 1) (mkPrimLit 2)) ∧ Erasable (mkPrimLit 3) :=
  ⟨.prim64Bin .add 1 2, erasureSafe_witness, rfl, rfl⟩

theorem rPar_witness : RPar emptyGlobalEnv emptyUnfoldSet
    (.rWordBin .add (.rWord64 1) (.rWord64 2)) (.rWord64 3) := .prim .add 1 2

theorem rParKids_witness : RParKids emptyGlobalEnv emptyUnfoldSet [] [] := .nil

end Aurora.Core.DependentTyping
end
