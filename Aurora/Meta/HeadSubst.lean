module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.GradedFrame

/-!
# Substituting at the exact demand of a pure expression
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {A D L R T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}
  {g : FIPGrade} {u v : UsageGrade}

@[expose] def deltaHeadUses : DeltaVar D b t → UsageGrade
  | .here .. => .one
  | .there .. => .zero

/-- Count references to the current head, saturating at two. In particular
a unique *supply* can be weakened, used once or shared. The grade on the
supply alone does not determine the usage of a substitution. -/
@[expose] def headUses {D : List (BindEntry S)} {b : Ty S} {t : SecrecyLabel} : Expr S Φ D b t → UsageGrade
  | .litUnit .. | .litBool .. | .litWord .. | .litAddr .. | .litCap ..
  | .litAlg .. | .phiVar .. => .zero
  | .deltaVar v => deltaHeadUses v
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x | .algScale _ x
  | .inl x | .inr x | .readCommitted x | .virtLift _ x | .virtPullbackLin _ x
  | .forceVirt x => headUses x
  | .bvBin _ _ x y | .bvUlt _ x y | .algBin _ _ x y | .pair _ x y
  | .virtAdd _ x y | .virtMul _ x y => (headUses x).add (headUses y)
termination_by structural e => e

theorem sub_left_unused {l r : FIPGrade}
    (hn : l.add r ≠ .bot) (hs : FIPGrade.SubFIP (l.add r) g) (hz : FIPGrade.SubFIP .zero r) :
    FIPGrade.SubFIP l g := by
  apply FIPGrade.sub_trans _ hs
  clear hs
  revert hn hz
  cases l <;> cases r <;> decide

@[expose] def leftSupply {L R T : List (BindEntry S)} : SplitCtx L R T → UnusedCtx R → SubCtx L T
  | .nil, .nil => .nil
  | .cons hn hs sp, .cons hz rest => .cons (sub_left_unused hn hs hz) (leftSupply sp rest)
termination_by structural sp _ => sp

@[expose] def rightSupply {L R T : List (BindEntry S)} : SplitCtx L R T → UnusedCtx L → SubCtx R T
  | .nil, .nil => .nil
  | .cons hn hs sp, .cons hz rest =>
    .cons (sub_left_unused (by rw [FIPGrade.add_comm]; exact hn) (by rw [FIPGrade.add_comm]; exact hs) hz) (rightSupply sp rest)
termination_by structural sp _ => sp

theorem bot_demand (h : FIPGrade.SubFIP .bot g) : g = .bot := by
  revert h; cases g <;> decide

theorem split_shuffle {x y l r d : FIPGrade}
    (hn : (x.add y).add d ≠ .bot) (hs : FIPGrade.SubFIP ((x.add y).add d) g)
    (hr : FIPGrade.SubFIP (l.add r) d) :
    x.add l ≠ .bot ∧ y.add r ≠ .bot ∧
    (x.add l).add (y.add r) ≠ .bot ∧ FIPGrade.SubFIP ((x.add l).add (y.add r)) g := by
  have hm := FIPGrade.add_mono (a₁ := x.add y) (b₁ := x.add y)
    (FIPGrade.skewLe_refl _) (Or.inr hr)
  have h : FIPGrade.SubFIP ((x.add l).add (y.add r)) ((x.add y).add d) := by
    rw [FIPGrade.add_assoc, ← FIPGrade.add_assoc l, FIPGrade.add_comm l y,
        FIPGrade.add_assoc y, ← FIPGrade.add_assoc]
    exact hm.resolve_left hn
  have hnb : (x.add l).add (y.add r) ≠ .bot := by
    intro he
    rw [he] at h
    exact hn (bot_demand h)
  refine ⟨fun he => hnb (by rw [he]; rfl), fun he => hnb ?_, hnb, FIPGrade.sub_trans h hs⟩
  rw [he, FIPGrade.add_comm]
  rfl

/-- Split the substituted resources along the two actual subdemands.
The intermediate contexts are existential in Type and computed slot by slot. -/
structure SplitFrame (X Y L R T : List (BindEntry S)) where
  left : List (BindEntry S)
  right : List (BindEntry S)
  outer : SplitCtx left right T
  fst : SplitCtx X L left
  snd : SplitCtx Y R right

@[expose] def splitFrame (u v : UsageGrade) :
    (A : List (BindEntry S)) → {L R D T : List (BindEntry S)} →
    SplitCtx (scaleDeltaCtx (u.add v) A) D T → SplitCtx L R D →
    SplitFrame (scaleDeltaCtx u A) (scaleDeltaCtx v A) L R T
  | [], _, _, _, _, .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | ⟨ty, ga, sec⟩ :: xs, _, _, _, _, .cons (g := total) hn hs sp, .cons _ hr spr =>
    let z := splitFrame u v xs sp spr
    have hp := split_shuffle (g := total) (x := u.act ga) (y := v.act ga)
      (by rw [← UsageGrade.act_distrib_usage_add]; exact hn)
      (by rw [← UsageGrade.act_distrib_usage_add]; exact hs) hr
    ⟨⟨ty, _, sec⟩ :: z.left, ⟨ty, _, sec⟩ :: z.right,
     .cons hp.2.2.1 hp.2.2.2 z.outer,
     .cons hp.1 (FIPGrade.sub_refl _) z.fst, .cons hp.2.1 (FIPGrade.sub_refl _) z.snd⟩
termination_by structural xs _ _ _ _ _ _ => xs

@[expose] def noUse (A : List (BindEntry S)) (sp : SplitCtx (scaleDeltaCtx .zero A) D T) :
    SubCtx D T := rightSupply sp (scaleDeltaCtx_unused_of_zero A)

@[expose] def oneUse (A : List (BindEntry S)) (sp : SplitCtx (scaleDeltaCtx .one A) D T)
    (unused : UnusedCtx D) : SubCtx A T :=
  leftSupply (scaleDeltaCtx_one A ▸ sp) unused

/-- Keep the source context as a free index of the expression recursor.
A frame witnesses that its head can be removed at the inferred demand and
the remaining supply shared with the argument. -/
inductive HeadFrame (A : List (BindEntry S)) (a : Ty S) (s : SecrecyLabel)
    (u : UsageGrade) : List (BindEntry S) → List (BindEntry S) → Type where
  | bind {D T : List (BindEntry S)} {g : FIPGrade}
      (sp : SplitCtx (scaleDeltaCtx u A) D T) : HeadFrame A a s u (⟨a,g,s⟩ :: D) T

@[expose] def HeadFrame.drop : HeadFrame A a s .zero D T → UnusedCtx D → UnusedCtx T
  | .bind sp, .cons _ rest => coerceUnusedCtx (noUse A sp) rest

@[expose] def HeadFrame.atVar (arg : Expr S Φ A a s) :
    (v : DeltaVar D b t) → HeadFrame A a s (deltaHeadUses v) D T → Expr S Φ T b t := by
  intro v f
  cases f with
  | bind sp =>
    cases v with
    | here _ h rest => exact .weakenSec h (coerceExpr (oneUse A sp rest) arg)
    | there _ v => exact .deltaVar (coerceDeltaVar (noUse A sp) v)

/-- A binary node splits only once. Both children see the same head,
but at their own demands and in the appropriate residual context. -/
@[expose] def HeadFrame.fork (u v : UsageGrade) :
    HeadFrame A a s (u.add v) D T → SplitCtx L R D →
    ({X Y : List (BindEntry S)} → SplitCtx X Y T →
      HeadFrame A a s u L X → HeadFrame A a s v R Y → Expr S Φ T b t) → Expr S Φ T b t
  | .bind sp, .cons _ _ rest, k =>
    let z := splitFrame u v A sp rest
    k z.outer (.bind z.fst) (.bind z.snd)

@[expose] def instantiateIn (arg : Expr S Φ A a s) {Δ : List (BindEntry S)} {b : Ty S}
    {t : SecrecyLabel} {T : List (BindEntry S)} :
    (e : Expr S Φ Δ b t) → HeadFrame A a s (headUses e) Δ T → Expr S Φ T b t
  | .litUnit u, f => .litUnit (f.drop u)
  | .litBool b u, f => .litBool b (f.drop u)
  | .litWord w u, f => .litWord w (f.drop u)
  | .litAddr w u, f => .litAddr w (f.drop u)
  | .litCap c u, f => .litCap c (f.drop u)
  | .litAlg r v u, f => .litAlg r v (f.drop u)
  | .phiVar v u, f => .phiVar v (f.drop u)
  | .deltaVar v, f => HeadFrame.atVar arg v f
  | .weakenSec h x, sp => .weakenSec h (instantiateIn arg x sp)
  | .wordToAddr x, sp => .wordToAddr (instantiateIn arg x sp)
  | .addrOffset off x, sp => .addrOffset off (instantiateIn arg x sp)
  | .algNeg x, sp => .algNeg (instantiateIn arg x sp)
  | .algScale c x, sp => .algScale c (instantiateIn arg x sp)
  | .inl x, sp => .inl (instantiateIn arg x sp)
  | .inr x, sp => .inr (instantiateIn arg x sp)
  | .readCommitted x, sp => .readCommitted (instantiateIn arg x sp)
  | .virtLift d x, sp => .virtLift d (instantiateIn arg x sp)
  | .virtPullbackLin w x, sp => .virtPullbackLin w (instantiateIn arg x sp)
  | .forceVirt x, sp => .forceVirt (instantiateIn arg x sp)
  | .bvBin op sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .bvBin op z (instantiateIn arg x l) (instantiateIn arg y r)
  | .bvUlt sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .bvUlt z (instantiateIn arg x l) (instantiateIn arg y r)
  | .algBin op sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .algBin op z (instantiateIn arg x l) (instantiateIn arg y r)
  | .pair sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .pair z (instantiateIn arg x l) (instantiateIn arg y r)
  | .virtAdd sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .virtAdd z (instantiateIn arg x l) (instantiateIn arg y r)
  | .virtMul sp x y, f =>
    f.fork (headUses x) (headUses y) sp fun z l r =>
      .virtMul z (instantiateIn arg x l) (instantiateIn arg y r)
termination_by structural e _ => e

/-- Substitution at the inferred usage. Each binary node reassociates the
split once, and a variable read transports the argument into the residual frame. -/
@[expose] def instantiateHead (arg : Expr S Φ A a s) :
    {g : FIPGrade} → {D T : List (BindEntry S)} → {b : Ty S} → {t : SecrecyLabel} →
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) → SplitCtx (scaleDeltaCtx (headUses e) A) D T →
    Expr S Φ T b t
  := fun e sp => instantiateIn arg e (.bind sp)

@[expose] def HeadFrame.env (x : a.denote) (ρ : Valuation S) :
    HeadFrame A a s u D T → DeltaEnv D
  | .bind (D := D') (g := g') _ => .cons (mkEntryVal g' x) (restrictEnv ρ D')

-- The conversions below expose one constructor of the transformed expression.
-- Generating the entire family of equation lemmas dominates kernel replay.
theorem eval_instantiateIn (arg : Expr S Φ A a s) (φ : PhiEnv Φ) (ρ : Valuation S)
    (e : Expr S Φ D b t) (f : HeadFrame A a s (headUses e) D T) :
    evalExpr φ (restrictEnv ρ T) (instantiateIn arg e f) =
      evalExpr φ (f.env (evalExpr φ (restrictEnv ρ A) arg) ρ) e := by
  induction e generalizing T with
  | deltaVar v =>
    cases f with
    | @bind _ _ g sp =>
      cases v with
      | here h _ unused =>
        refine (eval_coerce (oneUse A sp unused) φ ρ arg).trans ?_
        cases g <;> first | rfl | cases h
      | there _ v => exact lookup_coerce (noUse A sp) v ρ
  | bvBin _ sp _ _ ih₁ ih₂ | bvUlt sp _ _ ih₁ ih₂ | algBin _ sp _ _ ih₁ ih₂
  | pair sp _ _ ih₁ ih₂ | virtAdd sp _ _ ih₁ ih₂ | virtMul sp _ _ ih₁ ih₂ =>
    cases f
    cases sp
    conv => lhs; arg 3; whnf
    simp only [evalExpr, restrict_split, splitDeltaEnv, split_mkEntry, ih₁, ih₂, HeadFrame.env] <;> rfl
  | litUnit | litBool | litWord | litAddr | litCap | litAlg | phiVar => rfl
  | weakenSec _ _ ih | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih
  | inl _ ih | inr _ ih | readCommitted _ ih | virtLift _ _ ih | virtPullbackLin _ _ ih
  | forceVirt _ ih =>
    conv => lhs; arg 3; whnf
    simp only [evalExpr, ih f] <;> rfl

theorem eval_instantiateHead (arg : Expr S Φ A a s) (φ : PhiEnv Φ) (ρ : Valuation S) :
    {g : FIPGrade} → {D T : List (BindEntry S)} → {b : Ty S} → {t : SecrecyLabel} →
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) → (sp : SplitCtx (scaleDeltaCtx (headUses e) A) D T) →
    evalExpr φ (restrictEnv ρ T) (instantiateHead arg e sp) =
      evalExpr φ (.cons (mkEntryVal g (evalExpr φ (restrictEnv ρ A) arg)) (restrictEnv ρ D)) e
  := fun e sp => eval_instantiateIn arg φ ρ e (.bind sp)

theorem shrink_grade {u v : UsageGrade} (hu : UsageGrade.UsageLe u v)
    {x y : FIPGrade} (hn : (u.act x).add y ≠ .bot)
    (hs : FIPGrade.SubFIP ((u.act x).add y) g) :
    (v.act x).add y ≠ .bot ∧ FIPGrade.SubFIP ((v.act x).add y) g := by
  have hm := FIPGrade.add_mono ((UsageGrade.usageLe_iff_act_skewLe u v).mp hu x)
    (FIPGrade.skewLe_refl y)
  have h := hm.resolve_left hn
  refine ⟨fun he => hn ?_, FIPGrade.sub_trans h hs⟩
  rw [he] at h
  exact bot_demand h

@[expose] def shrinkSplit (hu : UsageGrade.UsageLe u v) :
    (A : List (BindEntry S)) → {D T : List (BindEntry S)} →
    SplitCtx (scaleDeltaCtx u A) D T → SplitCtx (scaleDeltaCtx v A) D T
  | [], _, _, .nil => .nil
  | ⟨_,x,_⟩ :: xs, _, _, .cons hn hs sp =>
    let h := shrink_grade hu (x := x) hn hs
    .cons h.1 h.2 (shrinkSplit hu xs sp)
termination_by structural xs _ _ _ => xs

/-- An upper bound on occurrences suffices. In particular the one-use
case is independent of whether the binder is lin, linExact or uniq. -/
@[expose] def substDeltaHead (arg : Expr S Φ A a s)
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) (hu : UsageGrade.UsageLe u (headUses e))
    (sp : SplitCtx (scaleDeltaCtx u A) D T) : Expr S Φ T b t :=
  instantiateHead arg e (shrinkSplit hu A sp)

/-- The restriction of the common valuation supplies the argument. The
residual environment on the right is exactly the second output of the split.
The first output is its scaled view, including physical erasure at zero. -/
theorem substDeltaHead_sound (φ : PhiEnv Φ) (arg : Expr S Φ A a s)
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) (hu : UsageGrade.UsageLe u (headUses e))
    (sp : SplitCtx (scaleDeltaCtx u A) D T) (δ : DeltaEnv T) :
    (splitDeltaEnv sp δ).1 = restrictEnv (completeEnv δ) (scaleDeltaCtx u A) ∧
    evalExpr φ δ (substDeltaHead arg e hu sp) =
      evalExpr φ (.cons (mkEntryVal g (evalExpr φ (restrictEnv (completeEnv δ) A) arg))
        (splitDeltaEnv sp δ).2) e := by
  have hs := restrict_split sp (completeEnv δ)
  rw [restrict_complete] at hs
  rw [hs]
  have h := eval_instantiateHead arg φ (completeEnv δ) e (shrinkSplit hu A sp)
  rw [restrict_complete] at h
  exact ⟨rfl, h⟩

theorem single_use_framed (g : FIPGrade) (h : FIPGrade.SubFIP .lin g) :
    let arg : Expr stdAlgSig [] [⟨.bool,.linExact,.pub⟩] .bool .pub :=
      .deltaVar (.here (by decide) rfl .nil)
    let e : Expr stdAlgSig [] [⟨.bool,g,.pub⟩, ⟨.bool,.zero,.pub⟩] .bool .pub :=
      .deltaVar (.here h rfl (.cons rfl .nil))
    let sp : SplitCtx (Sig := stdAlgSig) (scaleDeltaCtx .one [⟨.bool,.linExact,.pub⟩])
        [⟨.bool,.zero,.pub⟩] [⟨.bool,.linExact,.pub⟩] := .cons (by decide) rfl .nil
    ∀ x : Bool, evalExpr (Sig := stdAlgSig) (Δ := [⟨.bool,.linExact,.pub⟩]) .nil (.cons x .nil)
      (substDeltaHead (u := .one) arg e (UsageGrade.usageLe_refl .one) sp) = x := by
  intro arg e sp x
  obtain ⟨hs, he⟩ := substDeltaHead_sound (u := .one) .nil arg e
    (UsageGrade.usageLe_refl .one) sp (.cons x .nil)
  apply he.trans
  change _ = restrictEnv _ [⟨.bool,.linExact,.pub⟩] at hs
  rw [← hs]
  cases g <;> first | rfl | cases h

theorem uniq_usage_witness :
    let x : Expr stdAlgSig [] [⟨.bool,.lin,.pub⟩] .bool .pub :=
      .deltaVar (.here (by decide) rfl .nil)
    let twice : Expr stdAlgSig [] [⟨.bool,.uniq,.pub⟩] (.prod .bool .bool) .pub :=
      .pair (.cons (by decide) (by decide) .nil) x x
    let unused : Expr stdAlgSig [] [⟨.bool,.uniq,.pub⟩] .unit .pub :=
      .litUnit (.cons (by decide) .nil)
    headUses twice = .omega ∧ headUses unused = .zero ∧
    ¬ UsageGrade.UsageLe .one (headUses twice) ∧ ¬ UsageGrade.UsageLe .one (headUses unused) ∧
    FIPGrade.SubFIP .lin .uniq ∧ FIPGrade.SubFIP .lin .lin ∧ FIPGrade.SubFIP .lin .linExact := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
end

/-- The argument and the frame occupy different slots. The second slot
is a live exact obligation consumed by the right arm of the pair. -/
theorem live_frame_witness :
    let A : List (BindEntry stdAlgSig) := [⟨.bool,.linExact,.pub⟩, ⟨.bool,.zero,.pub⟩]
    let D : List (BindEntry stdAlgSig) := [⟨.bool,.zero,.pub⟩, ⟨.bool,.linExact,.pub⟩]
    let T : List (BindEntry stdAlgSig) := [⟨.bool,.linExact,.pub⟩, ⟨.bool,.linExact,.pub⟩]
    let arg : Expr stdAlgSig [] A .bool .pub :=
      .deltaVar (.here (by decide) rfl (.cons rfl .nil))
    let body : Expr stdAlgSig [] (⟨.bool,.uniq,.pub⟩ :: D) (.prod .bool .bool) .pub :=
      .pair (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide)
        (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl
          (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) rfl .nil)))
        (.deltaVar (.here (by decide) rfl (.cons rfl (.cons rfl .nil))))
        (.deltaVar (.there rfl (.there rfl (.here (by decide) rfl .nil))))
    let sp : SplitCtx (scaleDeltaCtx .one A) D T := .cons (by decide) rfl (.cons (by decide) rfl .nil)
    ∀ x y : Bool, evalExpr (Δ := T) .nil (.cons x (.cons y .nil))
      (substDeltaHead (u := .one) arg body (by rfl) sp) = (x,y) := by
  intro A D T arg body sp x y
  obtain ⟨hs, he⟩ := substDeltaHead_sound (u := .one) .nil arg body
    (by rfl) sp (.cons x (.cons y .nil))
  apply he.trans
  change _ = restrictEnv _ A at hs
  rw [← hs]
  rfl

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel} {g : FIPGrade}

private theorem head_add {u v : UsageGrade} {l r : FIPGrade}
    (hn : l.add r ≠ .bot) (hs : FIPGrade.SubFIP (l.add r) g)
    (hl : FIPGrade.SubFIP (u.act .lin) l) (hr : FIPGrade.SubFIP (v.act .lin) r) :
    FIPGrade.SubFIP ((u.add v).act .lin) g := by
  rw [UsageGrade.act_distrib_usage_add]
  exact FIPGrade.sub_trans ((FIPGrade.add_mono (.inr hl) (.inr hr)).resolve_left hn) hs

/-- The inferred use is justified by the original typing evidence. -/
private theorem headUses_at (e : Expr S Φ D b t) {X : List (BindEntry S)}
    (h : D = ⟨a,g,s⟩ :: X) : FIPGrade.SubFIP ((headUses e).act .lin) g := by
  induction e generalizing g X with
  | litUnit u | litBool _ u | litWord _ u | litAddr _ u | litCap _ u | litAlg _ _ u
  | phiVar _ u =>
    cases h
    cases u with | cons hz _ => exact hz
  | deltaVar v =>
    cases h
    cases v with
    | here hl _ _ => exact hl
    | there hz _ => exact hz
  | bvBin _ sp _ _ ih₁ ih₂ | bvUlt sp _ _ ih₁ ih₂ | algBin _ sp _ _ ih₁ ih₂
  | pair sp _ _ ih₁ ih₂ | virtAdd sp _ _ ih₁ ih₂ | virtMul sp _ _ ih₁ ih₂ =>
    cases h
    cases sp with
    | cons hn hs _ => exact head_add hn hs (ih₁ rfl) (ih₂ rfl)
  | weakenSec _ _ ih | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih
  | inl _ ih | inr _ ih | readCommitted _ ih | virtLift _ _ ih | virtPullbackLin _ _ ih
  | forceVirt _ ih => exact ih h

theorem headUses_sound :
    {g : FIPGrade} → {D : List (BindEntry S)} → {b : Ty S} → {t : SecrecyLabel} →
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) → FIPGrade.SubFIP ((headUses e).act .lin) g
  := fun e => headUses_at e rfl

theorem linear_head_uses_once (e : Expr S Φ (⟨a,g,s⟩ :: D) b t)
    (hg : g = .lin ∨ g = .linExact) : headUses e = .one := by
  have h := headUses_sound e
  cases hx : headUses e <;> rw [hx] at h <;> rcases hg with rfl | rfl <;>
    first | rfl | cases h

end

/-! ### One-bit scheduling for pure return bodies -/
section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {A D T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}

private theorem no_uses {u v : UsageGrade} (h : u.add v = .zero) :
    u = .zero ∧ v = .zero := by
  revert h; cases u <;> cases v <;> decide

private theorem unused_at (φ : PhiEnv Φ) (x y : a.denote) (e : Expr S Φ D b t)
    {g : FIPGrade} {X : List (BindEntry S)} (h : D = ⟨a,g,s⟩ :: X)
    (hu : headUses e = .zero) (δ : DeltaEnv X) :
    evalExpr φ (h.symm ▸ (DeltaEnv.cons (e := ⟨a,g,s⟩) (mkEntryVal g x) δ)) e =
      evalExpr φ (h.symm ▸ (DeltaEnv.cons (e := ⟨a,g,s⟩) (mkEntryVal g y) δ)) e := by
  induction e generalizing g X with
  | deltaVar v =>
    cases h
    cases v with
    | here => cases hu
    | there => rfl
  | bvBin _ sp l r ih₁ ih₂ | bvUlt sp l r ih₁ ih₂ | algBin _ sp l r ih₁ ih₂
  | pair sp l r ih₁ ih₂ | virtAdd sp l r ih₁ ih₂ | virtMul sp l r ih₁ ih₂ =>
    cases h
    cases sp
    obtain ⟨hl, hr⟩ := no_uses (u := headUses l) (v := headUses r) hu
    simp only [evalExpr, splitDeltaEnv, split_mkEntry, ih₁ rfl hl, ih₂ rfl hr] <;> rfl
  | litUnit | litBool | litWord | litAddr | litCap | litAlg | phiVar => rfl
  | weakenSec _ _ ih | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih
  | inl _ ih | inr _ ih | readCommitted _ ih | virtLift _ _ ih | virtPullbackLin _ _ ih
  | forceVirt _ ih => simp only [evalExpr, ih h hu δ] <;> rfl

private theorem unused_head (φ : PhiEnv Φ) (x y : a.denote) :
    {g : FIPGrade} → {D : List (BindEntry S)} → {b : Ty S} → {t : SecrecyLabel} →
    (e : Expr S Φ (⟨a,g,s⟩ :: D) b t) → headUses e = .zero → (δ : DeltaEnv D) →
    evalExpr φ (.cons (mkEntryVal g x) δ) e =
      evalExpr φ (.cons (mkEntryVal g y) δ) e
  := fun e h δ => unused_at φ x y e rfl h δ

/-- One-bit advice computed from references in the pure return expression.
The optional cached value is also the evaluation receipt. -/
@[expose] def scheduleNeed (φ : PhiEnv Φ) (δ : DeltaEnv T) (sp : SplitCtx A D T)
    (rhs : Expr S Φ A a s) (body : Expr S Φ (⟨a,.omega,s⟩ :: D) b t) :
    b.denote × Option a.denote :=
  let (da,dr) := splitDeltaEnv sp δ
  let cache := if headUses body = .zero then none else some (evalExpr φ da rhs)
  (evalExpr φ (.cons (mkEntryVal .omega (cache.getD (fillAbsent a))) dr) body, cache)

theorem scheduleNeed_sound (φ : PhiEnv Φ) (δ : DeltaEnv T) (sp : SplitCtx A D T)
    (rhs : Expr S Φ A a s) (body : Expr S Φ (⟨a,.omega,s⟩ :: D) b t)
    (st : MachineState) (p : Nat) (share : tyAllowsGrade a .omega = true) :
    let out := scheduleNeed φ δ sp rhs body
    let t := Term.letNeed .omega ⟨by decide, share⟩ sp rhs (.ret (Nat.le_refl p) body)
    (evalSem φ δ st t).1 = .ok out.1 st ∧
    (out.2 = none ↔ headUses body = .zero) ∧
    (headUses body ≠ .zero → out.2 = some (evalExpr φ (splitDeltaEnv sp δ).1 rhs)) := by
  intro out t
  by_cases h : headUses body = .zero
  · refine ⟨?_, ⟨fun _ => h, fun _ => by simp [out,scheduleNeed,h]⟩,
      fun hn => absurd h hn⟩
    simp only [out,t,scheduleNeed,evalSem,h,↓reduceIte,Option.getD]
    rw [unused_head φ _ (fillAbsent a) body h]
  · simp only [out,t,scheduleNeed,evalSem,h,↓reduceIte,Option.getD]
    simp

end

/-- Eliminate a one-use return cut without changing the machine result or
the observation. In particular the argument may own an exact resource. -/
theorem letNeed_beta {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {A D T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv T) (st : MachineState) (p : Nat)
    {g : FIPGrade} (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (sp : SplitCtx A D T) (arg : Expr S Φ A a s) (e : Expr S Φ (⟨a,g,s⟩ :: D) b t)
    (h : headUses e = .one) :
    let sp' : SplitCtx (scaleDeltaCtx .one A) D T := (scaleDeltaCtx_one A).symm ▸ sp
    evalSem φ δ st (.letNeed g hg sp arg (.ret (Nat.le_refl p) e)) =
      evalSem φ δ st (.ret (Nat.le_refl p)
        (substDeltaHead (u := .one) arg e (by rw [h]; decide) sp')) := by
  intro sp'
  have hs := restrict_split sp (completeEnv δ)
  rw [restrict_complete] at hs
  have hs' := restrict_split sp' (completeEnv δ)
  rw [restrict_complete] at hs'
  simp only [evalSem, (substDeltaHead_sound φ arg e (u := .one)
    (by rw [h]; decide) sp' δ).2, hs, hs']

/-! ## Composition and concrete clients -/

/-- Both paths through the split square produce the same physical values,
including the unit slots erased along either path. -/
theorem splitFrame_eval {S : AlgSig} {X Y L R T : List (BindEntry S)}
    (z : SplitFrame X Y L R T) (ρ : Valuation S) :
    let out := splitDeltaEnv z.outer (restrictEnv ρ T)
    out = (restrictEnv ρ z.left, restrictEnv ρ z.right) ∧
    splitDeltaEnv z.fst out.1 = (restrictEnv ρ X, restrictEnv ρ L) ∧
    splitDeltaEnv z.snd out.2 = (restrictEnv ρ Y, restrictEnv ρ R) := by
  simp only [restrict_split, and_self]


end Aurora.Meta.PolarizedMetatheory
end
