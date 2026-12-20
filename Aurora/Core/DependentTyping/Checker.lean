module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Preservation
import all Aurora.Core.DependentTyping.Runtime
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 7. Executable Bidirectional Dependent Typechecker (`inferCore` / `checkCore`) & Kernel-Checked `ABT` Theorems -/

/-- Least upper bound of two resource demand grades under `subDemand`. -/
@[expose] def joinGrade? (σ : Stratum) (a b : FIPGrade) : Option FIPGrade :=
  match σ with
  | .zero => if a == .zero && b == .zero then some .zero else none
  | .one  =>
    if a == .bot || b == .bot then none
    else if a == b then some a
    else if (a == .zero || a == .lin || a == .omega) &&
            (b == .zero || b == .lin || b == .omega) then some .omega
    else if (a == .lin && b == .linExact) || (a == .linExact && b == .lin) then some .linExact
    else if (a == .lin || a == .linExact || a == .uniq) &&
            (b == .lin || b == .linExact || b == .uniq) then some .uniq
    else none

theorem joinGrade_sound {σ : Stratum} {a b j : FIPGrade}
    (h : joinGrade? σ a b = some j) :
    (match σ with
     | .zero => a == .zero && j == .zero
     | .one  => subDemand a j) = true ∧
    (match σ with
     | .zero => b == .zero && j == .zero
     | .one  => subDemand b j) = true := by
  revert h
  cases σ <;> cases a <;> cases b <;> cases j <;> decide

@[expose] def joinFVec? (σ : Stratum) : Nat → FIPVec → FIPVec → Option FIPVec
  | 0, [], [] => some []
  | n + 1, a :: r₁, b :: r₂ =>
    match joinGrade? σ a b, joinFVec? σ n r₁ r₂ with
    | some j, some rj => some (j :: rj)
    | _, _ => none
  | _, _, _ => none

theorem joinFVec_sound {σ : Stratum} :
    {n : Nat} → {γ₁ γ₂ γ : FIPVec} →
    joinFVec? σ n γ₁ γ₂ = some γ →
    SubFVec σ n γ₁ γ ∧ SubFVec σ n γ₂ γ
  | 0, [], [], _, h => by
    simp only [joinFVec?, Option.some.injEq] at h; subst h
    exact ⟨.nil, .nil⟩
  | n + 1, a :: r₁, b :: r₂, _, h => by
    unfold joinFVec? at h
    cases hj : joinGrade? σ a b with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      cases hr : joinFVec? σ n r₁ r₂ with
      | none => rw [hr] at h; cases h
      | some rj =>
        rw [hr] at h
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨h1, h2⟩ := joinGrade_sound hj
        obtain ⟨ih1, ih2⟩ := joinFVec_sound hr
        cases σ <;> exact ⟨.cons h1 ih1, .cons h2 ih2⟩
  | 0, _ :: _, _, _, h => by cases h
  | 0, [], _ :: _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, _ :: _, [], _, h => by cases h

/-! The syntax views below return equations for the original tree. Dependent
pattern matching builds each equation locally. This keeps the proofs out of
the executable result and avoids reconstructing scopes by a second traversal. -/
namespace Checked

@[expose] def scope : (t : ABT) → Option { b : ABT // t = mkScope1 b }
  | .node (.Cocase [1]) (.cons 1 b .nil) => some ⟨b, rfl⟩
  | _ => none

@[expose] def isect : (t : ABT) → Option { p : ABT × ABT // t = mkIsect p.1 p.2 }
  | .node (.Isect .ty) (.cons 0 a (.cons 0 (.node (.Cocase [1]) (.cons 1 b .nil)) .nil)) =>
    some ⟨(a,b), rfl⟩
  | _ => none

@[expose] def inner : (t : ABT) → Option { p : ABT × ABT // t = mkIPairInner p.1 p.2 }
  | .node (.Con 50 2) (.cons 0 w (.cons 0 p .nil)) => some ⟨(w,p), rfl⟩
  | _ => none

@[expose] def pi (q : FIPGrade) : (t : ABT) → Option { p : ABT × ABT // t = mkPi q p.1 p.2 }
  | .node (.Codata tag 2) (.cons 0 a (.cons 0 (.node (.Cocase [1]) (.cons 1 b .nil)) .nil)) =>
    if h : tag = 100 + gradeToCode q then some ⟨(a,b), by rw [h]; rfl⟩ else none
  | _ => none

@[expose] def coPi (q : FIPGrade) : (t : ABT) → Option { p : ABT × ABT // t = mkCoPi q p.1 p.2 }
  | .node (.Codata tag 2) (.cons 0 a (.cons 0 (.node (.Cocase [1]) (.cons 1 b .nil)) .nil)) =>
    if h : tag = 200 + gradeToCode q then some ⟨(a,b), by rw [h]; rfl⟩ else none
  | _ => none

@[expose] def univ : (t : ABT) → Option { p : Nat × Bool // t = mkUniv p.1 p.2 }
  | .node (.Univ l g) .nil => some ⟨(l,g), rfl⟩
  | _ => none

theorem convUniv {E : GlobalEnv} {U : UnfoldSet} {cf : Nat} {t : ABT} {l : Nat} {g : Bool}
    (h : cdIterABT E U cf t = mkUniv l g) : ConvABT E U t (mkUniv l g) :=
  ⟨mkUniv l g, h ▸ parSteps_cdIter E U cf t, .refl _⟩

end Checked

@[expose] def asScope1? (t : ABT) := (Checked.scope t).map Subtype.val
@[expose] def asIsectTy? (t : ABT) := (Checked.isect t).map Subtype.val
@[expose] def asInnerPair50? (t : ABT) := (Checked.inner t).map Subtype.val
@[expose] def asPiTy? (q : FIPGrade) (t : ABT) := (Checked.pi q t).map Subtype.val
@[expose] def asCoPiTy? (q : FIPGrade) (t : ABT) := (Checked.coPi q t).map Subtype.val
@[expose] def asAnyIsectTy? : ABT → Option (ABT × ABT) := asIsectTy?
@[expose] def asUnivTy? (t : ABT) := (Checked.univ t).map Subtype.val

/-- Fuel-bounded conversion, with cumulative subtyping at universes. -/
@[expose] def subTypeCheckABT (E : GlobalEnv) (U : UnfoldSet) (cf : Nat) (A B : ABT) : Bool :=
  if convCheckABT E U cf A B then true
  else
    match Checked.univ (cdIterABT E U cf A), Checked.univ (cdIterABT E U cf B) with
    | some ⟨(l₁,g₁),_⟩, some ⟨(l₂,g₂),_⟩ => g₁ == g₂ && decide (l₁ ≤ l₂)
    | _, _ => false

theorem subTypeCheckABT_sound {E : GlobalEnv} {U : UnfoldSet} {cf : Nat} {A B : ABT}
    (h : subTypeCheckABT E U cf A B = true) : SubTypeABT E U A B := by
  unfold subTypeCheckABT at h
  split at h
  · exact .conv (convCheckABT_sound ‹_›)
  · split at h
    · rename_i l₁ g₁ hA l₂ g₂ hB _ _
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, le⟩ := h
      exact .univCumul (Checked.convUniv hA) (Checked.convUniv hB) le
    · cases h

namespace Checked

variable (E : GlobalEnv) (U : UnfoldSet) (m : AuroraMode)

/-- A successful synthesis, check or universe test includes its typing
derivation. All three kinds of recursive call see strictly smaller fuel. -/
structure Stage where
  infer : (Ξ : DepCtx) → (σ : Stratum) → (t : ABT) →
    Option { p : ABT × FIPVec // HasType E U Ξ σ m p.2 t p.1 }
  check : (Ξ : DepCtx) → (σ : Stratum) → (t A : ABT) →
    Option { γ : FIPVec // HasType E U Ξ σ m γ t A }
  sort : (Ξ : DepCtx) → (A : ABT) →
    Option { p : Nat × Bool // HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv p.1 p.2) }

variable {E U m}
abbrev Result (E : GlobalEnv) (U : UnfoldSet) (m : AuroraMode)
    (Ξ : DepCtx) (σ : Stratum) (t : ABT) :=
  Option { p : ABT × FIPVec // HasType E U Ξ σ m p.2 t p.1 }

@[expose] def stageCheck (r : Stage E U m) (cf : Nat) (Ξ : DepCtx) (σ : Stratum) (t A : ABT) :
    Option { γ : FIPVec // HasType E U Ξ σ m γ t A } := do
  let ⟨(B, γ), ht⟩ ← r.infer Ξ σ t
  if e : B == A then return ⟨γ, by rw [← eq_of_abtEq e]; exact ht⟩
  if sub : subTypeCheckABT E U cf B A then
    let ⟨(_, _), hw⟩ ← r.sort Ξ A
    return ⟨γ, .subType ht (subTypeCheckABT_sound sub) hw⟩
  none

@[expose] def stageSort (r : Stage E U m) (cf : Nat) (Ξ : DepCtx) (t : ABT) :
    Option { p : Nat × Bool // HasType E U Ξ .zero m (zeroFVec Ξ.length) t (mkUniv p.1 p.2) } := do
  let ⟨(A, _), ht⟩ ← r.infer Ξ .zero t
  let ⟨(l, g), hu⟩ ← univ (cdIterABT E U cf A)
  if hg : (!g || m == .G) = true then
    return ⟨(l,g), by
      obtain ⟨hn, hm, _, _⟩ := hasType_invariants ht
      exact .subType (demote_to_zero ht) (.conv (convUniv hu)) (.univ l g hn hm hg)⟩
  none

@[expose] def zero (r : Stage E U m) (Ξ : DepCtx) (t A : ABT) :
    Option (PLift (HasType E U Ξ .zero m (zeroFVec Ξ.length) t A)) := do
  let ⟨_, ht⟩ ← r.check Ξ .zero t A
  return ⟨demote_to_zero ht⟩

@[expose] def liveGrade (base tag : Nat) :
    Option { q : FIPGrade // tag = base + gradeToCode q ∧ q ≠ .bot } :=
  match h : decodeGradeAt base tag with
  | some q => if ok : q ≠ .bot then some ⟨q, eq_of_decodeGradeAt h, ok⟩ else none
  | none => none

@[expose] def joined (σ : Stratum) (n : Nat) (a b : FIPVec) :
    Option { γ : FIPVec // SubFVec σ n a γ ∧ SubFVec σ n b γ } :=
  match h : joinFVec? σ n a b with
  | some v => some ⟨v, joinFVec_sound h⟩
  | none => none

@[expose] def variableAt (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (i : Nat)
    (hn : NoCoVars Ξ) (hm : m ≠ .K) : Result E U m Ξ σ (.bvar i) :=
  match look : Ξ[i]? with
  | some (.valVar A m' q) => do
    let g := match σ with | .zero => FIPGrade.zero | .one => if q == .omega then .lin else q
    if ok : m' = m ∧ AuroraMode.CanFlowRuntime m' m = true ∧ q ≠ .bot ∧
        (match σ with
         | .zero => g == .zero
         | .one => decide (g ≠ .zero) && subDemand g q) = true then
      let ty := ABT.rename (· + (i + 1)) A
      let ⟨(_, _), hw⟩ ← r.sort Ξ ty
      let out := match σ with | .zero => zeroFVec Ξ.length | .one => unitFVec Ξ.length i g
      return ⟨(ty, out), by
        cases σ <;> exact .var (g := g) hn hm look ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 hw⟩
    none
  | _ => none

@[expose] def data (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (tag : Nat) (a b : ABT) :
    Result E U m Ξ σ (.node (.Data tag 2) (.cons 0 a (.cons 0 b .nil))) := do
  let ⟨(i,g), ha⟩ ← r.sort Ξ a
  if e : tag = 10 then
    let ⟨(j,k), hb⟩ ← r.sort Ξ b
    if h : g = k then
      return ⟨(mkUniv (i.max j) g, zeroFVec Ξ.length), by
        subst tag; subst k; exact .sumTy ha hb⟩
    none
  else
    let ⟨q,eq,hq⟩ ← liveGrade 100 tag
    let ⟨B, eb⟩ ← scope b
    let ⟨(j,k), hb⟩ ← r.sort (.valVar a m q :: Ξ) B
    if h : g = k then
      return ⟨(mkUniv (i.max j) g, zeroFVec Ξ.length), by
        subst tag; subst k; subst b; exact .sigma hq ha hb⟩
    none

@[expose] def codata (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (tag : Nat) (a b : ABT) :
    Result E U m Ξ σ (.node (.Codata tag 2) (.cons 0 a (.cons 0 b .nil))) := do
  let ⟨B, eb⟩ ← scope b
  let ⟨(i,g), ha⟩ ← r.sort Ξ a
  if let some ⟨q,eq,hq⟩ := liveGrade 100 tag then
    let ⟨(j,k), hb⟩ ← r.sort (.valVar a m q :: Ξ) B
    if h : g = k then
      return ⟨(mkUniv (i.max j) g, zeroFVec Ξ.length), by
        subst tag; subst k; subst b; exact .pi hq ha hb⟩
    none
  else
    let ⟨q,eq,hq⟩ ← liveGrade 200 tag
    if h : g = false then
      let ⟨(j,k), hb⟩ ← r.sort (.valVar (mkCoThunkTy a) m q :: Ξ) B
      return ⟨(mkUniv (i.max j) k, zeroFVec Ξ.length), by
        subst tag; subst g; subst b; exact .coPi hq ha hb⟩
    none

@[expose] def pair (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (tag : Nat) (A sc a b : ABT) :
    Result E U m Ξ σ (.node (.Con tag 4) (.cons 0 A (.cons 0 sc (.cons 0 a (.cons 0 b .nil))))) := do
  let ⟨q,eq,hq⟩ ← liveGrade 100 tag
  let ⟨B, eb⟩ ← scope sc
  let ⟨(_,g), hA⟩ ← r.sort Ξ A
  let ⟨(_,k), hB⟩ ← r.sort (.valVar A m q :: Ξ) B
  let ⟨x, ha⟩ ← r.check Ξ (argStratum σ q) a A
  let ⟨y, hb⟩ ← r.check Ξ σ b (substAt 0 a B)
  let scaled := scaleFVec (effUsage σ q) x
  let v := addFVec scaled y
  if ok : g = k ∧ validFVecB σ Ξ.length scaled = true ∧ validFVecB σ Ξ.length v = true then
    return ⟨(mkSigma q A B, v), by
      obtain ⟨e, hs, hv⟩ := ok
      subst tag; subst sc; subst k
      exact .pair hq hA hB ha hb (subFVec_of_bool hs) (subFVec_of_bool hv)⟩
  none

@[expose] def lam (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (tag : Nat) (A t : ABT) :
    Result E U m Ξ σ (.node (.Cocase [0,0,1])
      (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 A (.cons 1 t .nil)))) := do
  let ⟨(_,g), hA⟩ ← r.sort Ξ A
  if let some ⟨q,e,hq⟩ := liveGrade 100 tag then
    let Ψ := BinderSlot.valVar A m q :: Ξ
    let ⟨(B,d :: γ), ht⟩ ← r.infer Ψ σ t | none
    let ⟨(_,k), hB⟩ ← r.sort Ψ B
    if ok : g = k ∧ headDemandOk σ d q = true then
      return ⟨(mkPi q A B, γ), by
        obtain ⟨eg, hd⟩ := ok
        subst tag; subst k; exact .lam hq hd hA hB ht⟩
    none
  else
    let ⟨q,e,hq⟩ ← liveGrade 200 tag
    let Ψ := BinderSlot.valVar (mkCoThunkTy A) m q :: Ξ
    let ⟨(B,d :: γ), ht⟩ ← r.infer Ψ σ t | none
    let ⟨(_,_), hB⟩ ← r.sort Ψ B
    if ok : g = false ∧ headDemandOk σ d q = true then
      return ⟨(mkCoPi q A B, γ), by
        obtain ⟨eg, hd⟩ := ok
        subst tag; subst g; exact .coLam hq hd hA hB ht⟩
    none

@[expose] def app (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (tag : Nat) (f a : ABT) :
    Result E U m Ξ σ (.node (.Obs tag 1) (.cons 0 f (.cons 0 a .nil))) := do
  let ⟨(T,x), hf⟩ ← r.infer Ξ σ f
  if let some ⟨q,e,hq⟩ := liveGrade 100 tag then
    let ⟨(A,B),eT⟩ ← pi q T
    let ⟨y,ha⟩ ← r.check Ξ (argStratum σ q) a A
    let scaled := scaleFVec (effUsage σ q) y
    let v := addFVec x scaled
    if ok : validFVecB σ Ξ.length scaled = true ∧ validFVecB σ Ξ.length v = true then
      return ⟨(substAt 0 a B,v), by
        subst tag; subst T
        exact .app hq hf ha (subFVec_of_bool ok.1) (subFVec_of_bool ok.2)⟩
    none
  else
    let ⟨q,e,hq⟩ ← liveGrade 200 tag
    let ⟨(A,B),eT⟩ ← coPi q T
    let ⟨y,ha⟩ ← r.check Ξ (argStratum σ q) a (mkCoThunkTy A)
    let scaled := scaleFVec (effUsage σ q) y
    let v := addFVec x scaled
    if ok : validFVecB σ Ξ.length scaled = true ∧ validFVecB σ Ξ.length v = true then
      return ⟨(substAt 0 a B,v), by
        subst tag; subst T
        exact .coApp hq hf ha (subFVec_of_bool ok.1) (subFVec_of_bool ok.2)⟩
    none

@[expose] def ipair (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (ty t : ABT) :
    Result E U m Ξ σ (.node (.Isect .ipair) (.cons 0 ty (.cons 0 t .nil))) := do
  let ⟨(A,B), ety⟩ ← isect ty
  let ⟨(w,p), et⟩ ← inner t
  let ⟨(_,g), hA⟩ ← r.sort Ξ A
  let ⟨(_,k), hB⟩ ← r.sort (.valVar A m .omega :: Ξ) B
  let ⟨x, hw⟩ ← r.check Ξ σ w A
  let ⟨y, hp⟩ ← r.check Ξ σ p (substAt 0 w B)
  let ⟨v,sub⟩ ← joined σ Ξ.length x y
  if ok : g = k ∧ eraseChecked w = some (eraseABT p) then
    return ⟨(mkIsect A B,v), by
      obtain ⟨eg, he⟩ := ok
      subst ty; subst t; subst k
      exact .isectIntro hA hB (.subUsage hw sub.1) (.subUsage hp sub.2) (eraseChecked_eq he)⟩
  none

@[expose] def elimBool (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (pol : SysDPolarity) (s M a b : ABT) : Result E U m Ξ σ (mkBoolElim pol s M a b) := do
  if dep : m.capabilities.allowsDepElim then
    let ⟨(_, _), hM⟩ ← r.sort (.valVar mkBoolTy m .omega :: Ξ) M
    let ⟨u,hs⟩ ← r.check Ξ σ s mkBoolTy
    let ⟨x,ha⟩ ← r.check Ξ σ a (substAt 0 (mkBool true) M)
    let ⟨y,hb⟩ ← r.check Ξ σ b (substAt 0 (mkBool false) M)
    let ⟨v,sub⟩ ← joined σ Ξ.length x y
    if ok : validFVecB σ Ξ.length (addFVec u v) then
      return ⟨(substAt 0 s M, addFVec u v),
        .boolElim dep hM hs (.subUsage ha sub.1) (.subUsage hb sub.2) (subFVec_of_bool ok)⟩
  none

@[expose] def sum : (t : ABT) → Option { p : ABT × ABT // t = mkSumTy p.1 p.2 }
  | .node (.Data 10 2) (.cons 0 A (.cons 0 B .nil)) => some ⟨(A,B), rfl⟩
  | _ => none

@[expose] def sigma : (t : ABT) →
    Option { p : FIPGrade × ABT × ABT // t = mkSigma p.1 p.2.1 p.2.2 ∧ p.1 ≠ .bot }
  | .node (.Data tag 2) (.cons 0 A (.cons 0 sc .nil)) => do
    let ⟨q,eq,hq⟩ ← liveGrade 100 tag
    let ⟨B,eb⟩ ← scope sc
    return ⟨(q,A,B), by subst tag; subst sc; exact ⟨rfl,hq⟩⟩
  | _ => none

@[expose] def elimSum (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (pol : SysDPolarity) (s M l u : ABT) : Result E U m Ξ σ (mkSumElim pol s M l u) := do
  if dep : m.capabilities.allowsDepElim then
    let ⟨(ty,v), hs⟩ ← r.infer Ξ σ s
    let ⟨(A,B), et⟩ ← sum ty
    let ⟨(_,g), hA⟩ ← r.sort Ξ A
    let ⟨(_,k), hB⟩ ← r.sort Ξ B
    let ⟨(_,_), hM⟩ ← r.sort (.valVar (mkSumTy A B) m .lin :: Ξ) M
    let ⟨dl :: x,hl⟩ ← r.check (.valVar A m .lin :: Ξ) σ l (inlMotiveABT A B M) | none
    let ⟨dr :: y,hr⟩ ← r.check (.valVar B m .lin :: Ξ) σ u (inrMotiveABT A B M) | none
    let ⟨z, sub⟩ ← joined σ Ξ.length x y
    if ok : g = k ∧ headDemandOk σ dl .lin = true ∧ headDemandOk σ dr .lin = true ∧
        validFVecB σ Ξ.length (addFVec v z) = true then
      return ⟨(substAt 0 s M, addFVec v z), by
        obtain ⟨eg,hld,hrd,hv⟩ := ok
        subst ty; subst k
        have sl := (hasType_invariants hl).2.2.1
        have sr := (hasType_invariants hr).2.2.1
        cases sl with | cons hdl =>
          cases sr with | cons hdr =>
            exact .sumElim dep hld hrd hA hB hM hs
              (.subUsage hl (.cons hdl sub.1)) (.subUsage hr (.cons hdr sub.2)) (subFVec_of_bool hv)⟩
  none

@[expose] def elimPair (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (pol : SysDPolarity) (s M b : ABT) : Result E U m Ξ σ (mkLetPair pol s M b) := do
  if dep : m.capabilities.allowsDepElim then
    let ⟨(ty,v), hs⟩ ← r.infer Ξ σ s
    let ⟨(q,A,B), et, hq⟩ ← sigma ty
    let ⟨(_,g), hA⟩ ← r.sort Ξ A
    let ⟨(_,k), hB⟩ ← r.sort (.valVar A m q :: Ξ) B
    let ⟨(_,_), hM⟩ ← r.sort (.valVar (mkSigma q A B) m .lin :: Ξ) M
    let Ψ := BinderSlot.valVar B m .lin :: .valVar A m q :: Ξ
    let ⟨db :: da :: z,hb⟩ ← r.check Ψ σ b (pairMotiveABT q A B M) | none
    if ok : g = k ∧ headDemandOk σ da q = true ∧ headDemandOk σ db .lin = true ∧
        validFVecB σ Ξ.length (addFVec v z) = true then
      return ⟨(substAt 0 s M, addFVec v z), by
        obtain ⟨eg,hda,hdb,hv⟩ := ok
        subst ty; subst k
        exact .letPair dep hq hda hdb hA hB hM hs hb (subFVec_of_bool hv)⟩
  none

/-- Equality transport uses erased endpoints and an erased motive binder.
Only the branch contributes runtime demand. -/
@[expose] def elimEq (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (p M b : ABT) : Result E U m Ξ σ (mkEqElim p M b) := do
  if dep : m.capabilities.allowsDepElim then
    let ⟨(ty,_),_⟩ ← r.infer Ξ .zero p
    let .node .Hom (.cons 0 A (.cons 0 u (.cons 0 v .nil))) := ty | none
    let ⟨(_,_),hA⟩ ← r.sort Ξ A
    let ⟨hu⟩ ← zero r Ξ u A
    let ⟨hv⟩ ← zero r Ξ v A
    let ⟨hp⟩ ← zero r Ξ p (mkEq A u v)
    let ⟨(_,_),hM⟩ ← r.sort (.valVar A m .zero :: Ξ) M
    let ⟨usage,hb⟩ ← r.check Ξ σ b (substAt 0 u M)
    return ⟨(substAt 0 v M,usage), .eqElim dep hA hu hv hp hM hb⟩
  none

@[expose] def elimUnit (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (s M b : ABT) : Result E U m Ξ σ (mkUnitElim s M b) := do
  if dep : m.capabilities.allowsDepElim then
    let ⟨(_, _), hM⟩ ← r.sort (.valVar mkUnitTy m .omega :: Ξ) M
    let ⟨x,hs⟩ ← r.check Ξ σ s mkUnitTy
    let ⟨y,hb⟩ ← r.check Ξ σ b (substAt 0 mkStar M)
    if ok : validFVecB σ Ξ.length (addFVec x y) then
      return ⟨(substAt 0 s M, addFVec x y), .unitElim dep hM hs hb (subFVec_of_bool ok)⟩
  none

/-- A cut has no grade field. Try a linear binder first, then the
unrestricted rule if the continuation discards or duplicates its input.
Scaling is checked on the actual producer's demand before the cut. -/
@[expose] def cut (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (pol : SysDPolarity) (p A c : ABT) : Result E U m Ξ σ (mkCut pol p A c) := do
  let ⟨(_,_),hA⟩ ← r.sort Ξ A
  let ⟨x,hp⟩ ← r.check Ξ σ p A
  let run (q : FIPGrade) (hq : q ≠ .bot) (eq : argStratum σ q = σ) :
      Result E U m Ξ σ (mkCut pol p A c) := do
    let Ψ := BinderSlot.valVar A m q :: Ξ
    let ⟨(B,d :: y), hc⟩ ← r.infer Ψ σ c | none
    let ⟨(_,_), hB⟩ ← r.sort Ψ B
    let scaled := scaleFVec (effUsage σ q) x
    let v := addFVec scaled y
    if ok : headDemandOk σ d q = true ∧ validFVecB σ Ξ.length scaled = true ∧
        validFVecB σ Ξ.length v = true then
      return ⟨(substAt 0 p B,v), .cut hq ok.1 hA hB (eq.symm ▸ hp) hc
        (subFVec_of_bool ok.2.1) (subFVec_of_bool ok.2.2)⟩
    none
  run .lin (by decide) (by cases σ <;> rfl) <|> run .omega (by decide) (by cases σ <;> rfl)

@[expose] def global (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum)
    (hn : NoCoVars Ξ) (hm : m ≠ .K) (sym : SymRef) :
    Result E U m Ξ σ (.node (.Const sym) .nil) :=
  match look : E sym.id with
  | none => none
  | some (b, envSealed) => do
    if ok : sym.isSealed = envSealed ∧ AuroraMode.CanFlowRuntime sym.mode m = true ∧
        (summaryOf b).looseB = false then
      let ⟨(A, []), hb⟩ ← r.infer [] σ b | none
      if closed : (summaryOf A).looseB = false then
        return ⟨(A, zeroFVec Ξ.length), .constGlobal hn hm look ok.2.1 ok.2.2 closed hb⟩
    none

@[expose] def upL : (t : ABT) → Option { A : ABT // t = mkShift .upM0L A }
  | .node (.Shift .upM0L) (.cons 0 A .nil) => some ⟨A, rfl⟩
  | _ => none

@[expose] def shift (prev : ∀ a, Stage E U a) (Ξ : DepCtx) (σ : Stratum) (hn : NoCoVars Ξ) :
    (a : AuroraMode) → (k : ShiftAdj) → (t : ABT) → Result E U a Ξ σ (mkShift k t)
  | a, .upNeg, .node (.Shift .upM0K) (.cons 0 A .nil) => do
    let ⟨(l,false), ha⟩ ← (prev a).sort Ξ A | none
    return ⟨(mkUniv l false,zeroFVec Ξ.length), .coThunkTy ha⟩
  | .M0, .upM0L, t => do
    if let some ⟨(l,false), h⟩ := (prev .L).sort Ξ t then
      return ⟨(mkUniv l false,zeroFVec Ξ.length), .upM0LTy h⟩
    let ⟨(A,γ), ht⟩ ← (prev .L).infer Ξ σ t
    return ⟨(mkShift .upM0L A,γ), .upM0L ht⟩
  | .L, .downM0L, t => do
    let ⟨(ty,γ), ht⟩ ← (prev .M0).infer Ξ σ t
    let ⟨A,e⟩ ← upL ty
    let ⟨(_,false), ha⟩ ← (prev .L).sort Ξ A | none
    return ⟨(A,γ), by subst ty; exact .downM0L ha ht⟩
  | .M0, .upM0K, t => do
    if let some ⟨(l,false), h⟩ := (prev .M0).sort Ξ t then
      return ⟨(mkUniv l false,zeroFVec Ξ.length), .upM0KTy h⟩
    let ⟨(A,γ), ht⟩ ← (prev .M0).infer Ξ σ t
    let ⟨(_,false), ha⟩ ← (prev .M0).sort Ξ A | none
    return ⟨(mkShift .upM0K A, γ), .upM0K hn ha
      (.valToK (m := .M0) (.inr rfl) (by rw [eraseCoVarsToZero_eq_self hn]; exact ht))⟩
  | .G, .upGM0, t => do
    if let some ⟨(l,false), h⟩ := (prev .M0).sort Ξ t then
      return ⟨(mkUniv l true,zeroFVec Ξ.length), .upGM0Ty h⟩
    let ⟨(A,_), ht⟩ ← (prev .M0).infer Ξ .zero t
    let ⟨(_,false), ha⟩ ← (prev .M0).sort Ξ A | none
    return ⟨(mkShift .upGM0 A,zeroFVec Ξ.length), .upGM0 ha (demote_to_zero ht)⟩
  | _, _, _ => none

@[expose] def synth (prev : ∀ a, Stage E U a) (r : Stage E U m) (Ξ : DepCtx) (σ : Stratum) (hn : NoCoVars Ξ) (hm : m ≠ .K) :
    (t : ABT) → Result E U m Ξ σ t
  | .bvar i => variableAt r Ξ σ i hn hm
  | .node (.Univ l g) .nil =>
    if h : (!g || m == .G) = true then
      some ⟨(mkUniv (l + 1) false, zeroFVec Ξ.length), .univ l g hn hm h⟩
    else none
  | .node (.Data 0 0) .nil => some ⟨(mkUniv 0 false, zeroFVec Ξ.length), .emptyTy hn hm⟩
  | .node (.Data 1 0) .nil => some ⟨(mkUniv 0 false, zeroFVec Ξ.length), .unitTy hn hm⟩
  | .node (.Data 2 0) .nil => some ⟨(mkUniv 0 false, zeroFVec Ξ.length), .boolTy hn hm⟩
  | .node (.Data 3 0) .nil => some ⟨(mkUniv 0 false, zeroFVec Ξ.length), .word64Ty hn hm⟩
  | .node (.Data 4 0) .nil => some ⟨(mkUniv 0 false, zeroFVec Ξ.length), .natTy hn hm⟩
  | .node (.Data t 2) (.cons 0 a (.cons 0 b .nil)) => data r Ξ σ t a b
  | .node (.Con 1 0) .nil => some ⟨(mkUnitTy, zeroFVec Ξ.length), .star hn hm⟩
  | .node (.Con 2 0) .nil => some ⟨(mkBoolTy, zeroFVec Ξ.length), .boolVal hn hm false⟩
  | .node (.Con 3 0) .nil => some ⟨(mkBoolTy, zeroFVec Ξ.length), .boolVal hn hm true⟩
  | .node (.Con 4 0) .nil => some ⟨(mkNatTy, zeroFVec Ξ.length), .natZero hn hm⟩
  | .node (.Con 5 1) (.cons 0 n .nil) => do
    let ⟨v, h⟩ ← r.check Ξ σ n mkNatTy
    return ⟨(mkNatTy,v), .natSucc h⟩
  | .node (.Con 10 3) (.cons 0 A (.cons 0 B (.cons 0 x .nil))) => do
    let ⟨(_,g), hA⟩ ← r.sort Ξ A
    let ⟨(_,k), hB⟩ ← r.sort Ξ B
    let ⟨v, hx⟩ ← r.check Ξ σ x A
    if h : g = k then return ⟨(mkSumTy A B,v), by subst k; exact .inl hA hB hx⟩
    none
  | .node (.Con 11 3) (.cons 0 A (.cons 0 B (.cons 0 y .nil))) => do
    let ⟨(_,g), hA⟩ ← r.sort Ξ A
    let ⟨(_,k), hB⟩ ← r.sort Ξ B
    let ⟨v, hy⟩ ← r.check Ξ σ y B
    if h : g = k then return ⟨(mkSumTy A B,v), by subst k; exact .inr hA hB hy⟩
    none
  | .node (.ElimPos pol [1,1]) (.cons 0 s (.cons 1 M (.cons 1 l (.cons 1 u .nil)))) =>
    elimSum r Ξ σ pol s M l u
  | .node (.ElimPos pol [2]) (.cons 0 s (.cons 1 M (.cons 2 b .nil))) =>
    elimPair r Ξ σ pol s M b
  | .node (.ElimPos .neg [0]) (.cons 0 p (.cons 1 M (.cons 0 b .nil))) =>
    elimEq r Ξ σ p M b
  | .node (.ElimPos .pos [0]) (.cons 0 s (.cons 1 M (.cons 0 b .nil))) =>
    elimUnit r Ξ σ s M b
  | .node (.Cut pol) (.cons 0 p (.cons 0 A (.cons 1 c .nil))) => cut r Ξ σ pol p A c
  | .node (.Const sym) .nil => global r Ξ σ hn hm sym
  | .node (.Shift k) (.cons 0 t .nil) => shift prev Ξ σ hn m k t
  | .node (.Con t 4) (.cons 0 A (.cons 0 b (.cons 0 x (.cons 0 y .nil)))) => pair r Ξ σ t A b x y
  | .node (.Codata t 2) (.cons 0 a (.cons 0 b .nil)) => codata r Ξ σ t a b
  | .node (.Cocase [0,0,1]) (.cons 0 (.node (.Data t 0) .nil) (.cons 0 A (.cons 1 b .nil))) =>
    lam r Ξ σ t A b
  | .node (.Obs t 1) (.cons 0 f (.cons 0 a .nil)) => app r Ξ σ t f a
  | .node .Hom (.cons 0 A (.cons 0 u (.cons 0 v .nil))) => do
    let ⟨(l,g), hA⟩ ← r.sort Ξ A
    let ⟨hu⟩ ← zero r Ξ u A
    let ⟨hv⟩ ← zero r Ξ v A
    return ⟨(mkUniv l g, zeroFVec Ξ.length), .eqTy hA hu hv⟩
  | .node (.Coh 2) (.cons 0 A (.cons 0 u .nil)) => do
    let ⟨(_,_), hA⟩ ← r.sort Ξ A
    let ⟨hu⟩ ← zero r Ξ u A
    return ⟨(mkEq A u u, zeroFVec Ξ.length), .refl hA hu⟩
  | .node (.CertCut 0) (.cons 0 a (.cons 0 b .nil)) => do
    if h : normPolyEq a b then
      let ⟨ha⟩ ← zero r Ξ a mkWord64Ty
      let ⟨hb⟩ ← zero r Ξ b mkWord64Ty
      return ⟨(mkEq mkWord64Ty a b, zeroFVec Ξ.length), .certRing64 ha hb
        ⟨a, b, ABT.bvar, fun _ => rfl, (ABT.subst_id _).symm, (ABT.subst_id _).symm, h⟩⟩
    none
  | .node (.Isect .ty) (.cons 0 A (.cons 0 sc .nil)) => do
    let ⟨B,e⟩ ← scope sc
    let ⟨(i,g), hA⟩ ← r.sort Ξ A
    let ⟨(j,k), hB⟩ ← r.sort (.valVar A m .omega :: Ξ) B
    if h : g = k then
      return ⟨(mkUniv (i.max j) g, zeroFVec Ξ.length), by
        subst sc; subst k; exact .isect hA hB⟩
    none
  | .node (.Isect .ipair) (.cons 0 ty (.cons 0 t .nil)) => ipair r Ξ σ ty t
  | .node (.Isect .iprojL) (.cons 0 t .nil) => do
    let ⟨(ty,v), ht⟩ ← r.infer Ξ σ t
    let ⟨(A,_),e⟩ ← isect ty
    return ⟨(A,v), by subst ty; exact .isectProjL ht⟩
  | .node (.Isect .iprojR) (.cons 0 t .nil) => do
    let ⟨(ty,v), ht⟩ ← r.infer Ξ σ t
    let ⟨(_,B),e⟩ ← isect ty
    return ⟨(substAt 0 (mkIProjL t) B,v), by subst ty; exact .isectProjR ht⟩
  | .node (.ElimPos pol [0,0]) (.cons 0 s (.cons 1 M (.cons 0 a (.cons 0 b .nil)))) =>
    elimBool r Ξ σ pol s M a b
  | .node (.Prim64 (.lit w)) .nil => some ⟨(mkWord64Ty, zeroFVec Ξ.length), .primLit hn hm w⟩
  | .node (.Prim64 (.bin op)) (.cons 0 a (.cons 0 b .nil)) => do
    let ⟨x, ha⟩ ← r.check Ξ σ a mkWord64Ty
    let ⟨y, hb⟩ ← r.check Ξ σ b mkWord64Ty
    if h : validFVecB σ Ξ.length (addFVec x y) then
      return ⟨(mkWord64Ty, addFVec x y), .primBin op ha hb (subFVec_of_bool h)⟩
    none
  | _ => none

@[expose] def stage (E : GlobalEnv) (U : UnfoldSet) (cf : Nat) : Nat → (a : AuroraMode) → Stage E U a
  | 0, _ => ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ => none⟩
  | fuel + 1, m =>
    let prev := stage E U cf fuel
    let r := prev m
    ⟨fun Ξ σ t =>
      if h : noCoVarsB Ξ ∧ m ≠ .K then synth prev r Ξ σ (noCoVars_of_bool h.1) h.2 t else none,
     stageCheck r cf, stageSort r cf⟩

end Checked

/-- Synthesize the term's type together with its demand vector. -/
@[expose] def inferCore (E : GlobalEnv) (U : UnfoldSet) (cf : Nat)
    (Ξ : DepCtx) (σ : Stratum) (m : AuroraMode) (fuel : Nat) (t : ABT) : Option (ABT × FIPVec) :=
  ((Checked.stage E U cf fuel m).infer Ξ σ t).map Subtype.val

/-- Check the expected type by equality or cumulative conversion. -/
@[expose] def checkCore (E : GlobalEnv) (U : UnfoldSet) (cf : Nat)
    (Ξ : DepCtx) (σ : Stratum) (m : AuroraMode) (fuel : Nat) (t A : ABT) : Option FIPVec :=
  ((Checked.stage E U cf fuel m).check Ξ σ t A).map Subtype.val

/-- Check a type at the erased stratum and return its level and ghost bit. -/
@[expose] def checkIsTypeCore (E : GlobalEnv) (U : UnfoldSet) (cf : Nat)
    (Ξ : DepCtx) (m : AuroraMode) (fuel : Nat) (T : ABT) : Option (Nat × Bool) :=
  ((Checked.stage E U cf fuel m).sort Ξ T).map Subtype.val

private theorem validResult {α : Type} {P : α → Prop} {x : α} {r : Option (Subtype P)}
    (h : r.map Subtype.val = some x) : P x := by
  obtain ⟨⟨_, hP⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hP

theorem inferCore_sound {E : GlobalEnv} {U : UnfoldSet} {cf : Nat}
    (fuel : Nat) {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {t A : ABT} {γ : FIPVec}
    (h : inferCore E U cf Ξ σ m fuel t = some (A, γ)) :
    HasType E U Ξ σ m γ t A := by
  unfold inferCore at h
  have ok := validResult h
  exact ok

/-- A checked source supplies the precise type and usage for a reduction.
No second synthesis pass is required at the reduct. -/
theorem inferCore_step {E : GlobalEnv} {U : UnfoldSet} {cf fuel : Nat}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {t t' A : ABT} {γ : FIPVec}
    (h : inferCore E U cf Ξ σ m fuel t = some (A, γ)) (s : StepABT E U t t') :
    HasType E U Ξ σ m γ t' A :=
  stepABT_preserves_hasType s (inferCore_sound fuel h)

theorem inferCore_step_prim64 (op : BinPrim64) (x y : UInt64) :
    let t := mkPrimBin op (mkPrimLit x) (mkPrimLit y)
    let v := mkPrimLit (op.eval x y)
    inferCore emptyGlobalEnv emptyUnfoldSet 1 [] .one .M0 4 t = some (mkWord64Ty, []) ∧
    StepABT emptyGlobalEnv emptyUnfoldSet t v ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] v mkWord64Ty := by
  intro t v
  have ok : inferCore emptyGlobalEnv emptyUnfoldSet 1 [] .one .M0 4 t =
      some (mkWord64Ty, []) := rfl
  have s : StepABT emptyGlobalEnv emptyUnfoldSet t v := .prim64Bin op x y
  exact ⟨ok, s, inferCore_step ok s⟩

theorem checkCore_sound {E : GlobalEnv} {U : UnfoldSet} {cf : Nat}
    (fuel : Nat) {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {t expectedTy : ABT} {γ : FIPVec}
    (h : checkCore E U cf Ξ σ m fuel t expectedTy = some γ) :
    HasType E U Ξ σ m γ t expectedTy := by
  unfold checkCore at h
  have ok := validResult h
  exact ok

theorem checkIsTypeCore_sound {E : GlobalEnv} {U : UnfoldSet} {cf : Nat}
    (fuel : Nat) {Ξ : DepCtx} {m : AuroraMode} {T : ABT} {l : Nat} {g : Bool}
    (h : checkIsTypeCore E U cf Ξ m fuel T = some (l,g)) :
    HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g) := by
  unfold checkIsTypeCore at h
  have ok := validResult h
  exact ok

/-! ### Explicit Dependent Theorems Stated & Kernel-Checked Inside `ABT(KernelOp)` -/

/-- `ABT` theorem statement 1: `∀ (w :^ω Word64), Eq Word64 ((w * 1) + 0) w`. -/
@[expose] def abtForallWord64RingIdTy : ABT :=
  mkPi .omega mkWord64Ty
    (mkEq mkWord64Ty
      (mkPrimBin .add (mkPrimBin .mul (.bvar 0) (mkPrimLit 1)) (mkPrimLit 0))
      (.bvar 0))

/-- `ABT` proof term 1: `λ (w :^ω Word64). certRing64 ((w * 1) + 0) w`. -/
@[expose] def abtForallWord64RingIdProof : ABT :=
  mkLam .omega mkWord64Ty
    (mkCertRing64
      (mkPrimBin .add (mkPrimBin .mul (.bvar 0) (mkPrimLit 1)) (mkPrimLit 0))
      (.bvar 0))

/-- **Dependent `ABT` Theorem 1 (`abt_forall_word64_ring_identity_checked`):**
`∀ (w :^ω Word64), Eq Word64 ((w * 1) + 0) w` is verified inside `ABT(KernelOp)` by `checkCore`! -/
theorem abt_forall_word64_ring_identity_checked :
    checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 16
      abtForallWord64RingIdProof abtForallWord64RingIdTy = some [] ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      abtForallWord64RingIdProof abtForallWord64RingIdTy := by
  have hc : checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 16
      abtForallWord64RingIdProof abtForallWord64RingIdTy = some [] := by decide +kernel
  exact ⟨hc, checkCore_sound 16 hc⟩

/-- `ABT` theorem statement 2:
`∀ (x :^ω Word64) (y :^ω Word64), Eq Word64 ((x + y) * (x - y)) ((x * x) - (y * y))`
(with `bvar 1 = x` and `bvar 0 = y` under two nested `Scope 1` `mkPi` binders!). -/
@[expose] def abtForallWord64DiffSqTy : ABT :=
  mkPi .omega mkWord64Ty
    (mkPi .omega mkWord64Ty
      (mkEq mkWord64Ty
        (mkPrimBin .mul (mkPrimBin .add (.bvar 1) (.bvar 0)) (mkPrimBin .sub (.bvar 1) (.bvar 0)))
        (mkPrimBin .sub (mkPrimBin .mul (.bvar 1) (.bvar 1)) (mkPrimBin .mul (.bvar 0) (.bvar 0)))))

/-- `ABT` proof term 2: 2-variable dependent lambda over `CertCut 0`. -/
@[expose] def abtForallWord64DiffSqProof : ABT :=
  mkLam .omega mkWord64Ty
    (mkLam .omega mkWord64Ty
      (mkCertRing64
        (mkPrimBin .mul (mkPrimBin .add (.bvar 1) (.bvar 0)) (mkPrimBin .sub (.bvar 1) (.bvar 0)))
        (mkPrimBin .sub (mkPrimBin .mul (.bvar 1) (.bvar 1)) (mkPrimBin .mul (.bvar 0) (.bvar 0)))))

/-- **Dependent `ABT` Theorem 2 (`abt_forall_word64_diff_of_squares_checked`):**
Multivariate `Word64` difference-of-squares is stated and typechecked inside `ABT(KernelOp)`! -/
theorem abt_forall_word64_diff_of_squares_checked :
    checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 20
      abtForallWord64DiffSqProof abtForallWord64DiffSqTy = some [] ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      abtForallWord64DiffSqProof abtForallWord64DiffSqTy := by
  have hc : checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 20
      abtForallWord64DiffSqProof abtForallWord64DiffSqTy = some [] := by decide +kernel
  exact ⟨hc, checkCore_sound 20 hc⟩

/-- `ABT` theorem statement 3 (Extrinsic Zero-Cost `Isect` Refinement):
`∀ (w :^ω Word64), { r : Word64 |^0 Eq Word64 r ((w * 1) + 0) }`. -/
@[expose] def abtRefinedWord64Pred : ABT :=
  mkEq mkWord64Ty (.bvar 0)
    (mkPrimBin .add (mkPrimBin .mul (.bvar 1) (mkPrimLit 1)) (mkPrimLit 0))

@[expose] def abtForallWord64RefinedTy : ABT :=
  mkPi .omega mkWord64Ty (mkRefined mkWord64Ty abtRefinedWord64Pred)

@[expose] def abtForallWord64RefinedProof : ABT :=
  mkLam .omega mkWord64Ty
    (mkRefineIntro mkWord64Ty abtRefinedWord64Pred (.bvar 0)
      (mkCertRing64 (.bvar 0)
        (mkPrimBin .add (mkPrimBin .mul (.bvar 0) (mkPrimLit 1)) (mkPrimLit 0))))

/-- **Dependent `ABT` Theorem 3 (`abt_forall_word64_refined_isect_checked`):**
Extrinsic syntactic-intersection refinement `∀ (w :^ω Word64), { r : Word64 |^0 r = (w * 1) + 0 }`
typechecks at runtime stratum `.one` inside `ABT(KernelOp)` AND erases (`eraseABT`) definitionally
to the pure identity function `.rLam (.rVar 0)` with **zero** proof allocation! -/
theorem abt_forall_word64_refined_isect_checked :
    checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 24
      abtForallWord64RefinedProof abtForallWord64RefinedTy = some [] ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      abtForallWord64RefinedProof abtForallWord64RefinedTy ∧
    eraseABT abtForallWord64RefinedProof = .rLam (.rVar 0) := by
  have hc : checkCore emptyGlobalEnv emptyUnfoldSet 2 [] .one .M0 24
      abtForallWord64RefinedProof abtForallWord64RefinedTy = some [] := by decide +kernel
  exact ⟨hc, checkCore_sound 24 hc, rfl⟩

/-- `ABT` theorem statement 4 (Dependent `ElimPos` + $\beta\iota$ Type Conversion):
`∀ (b :^ω Bool), Eq Bool (not (not b)) b`. -/
@[expose] def abtForallBoolNotNotTy : ABT :=
  mkPi .omega mkBoolTy
    (mkEq mkBoolTy (mkBoolNot (mkBoolNot (.bvar 0))) (.bvar 0))

@[expose] def abtForallBoolNotNotProof : ABT :=
  mkLam .omega mkBoolTy
    (mkBoolElim .pos (.bvar 0)
      (mkEq mkBoolTy (mkBoolNot (mkBoolNot (.bvar 0))) (.bvar 0))
      (mkRefl mkBoolTy (mkBool true))
      (mkRefl mkBoolTy (mkBool false)))

/-- **Dependent `ABT` Theorem 4 (`abt_forall_bool_not_not_dep_elim_checked`):**
`∀ (b :^ω Bool), Eq Bool (not (not b)) b` is proved via dependent `ElimPos` (`mkBoolElim`) and
verified by `checkCore` using type-level `cdIterABT` $\iota$-reduction! -/
theorem abt_forall_bool_not_not_dep_elim_checked :
    checkCore emptyGlobalEnv emptyUnfoldSet 4 [] .one .M0 24
      abtForallBoolNotNotProof abtForallBoolNotNotTy = some [] ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      abtForallBoolNotNotProof abtForallBoolNotNotTy := by
  have hc : checkCore emptyGlobalEnv emptyUnfoldSet 4 [] .one .M0 24
      abtForallBoolNotNotProof abtForallBoolNotNotTy = some [] := by decide +kernel
  exact ⟨hc, checkCore_sound 24 hc⟩

/-- The level of the co-domain cannot hide a larger domain universe. -/
theorem inferCore_coPi_domain_level :
    inferCore emptyGlobalEnv emptyUnfoldSet 1 [] .one .M0 8
      (mkCoPi .omega (mkUniv 2 false) mkWord64Ty) = some (mkUniv 3 false, []) := by
  decide +kernel

/-- A constant function can discard a persistent argument, but cannot
discard an exact argument or manufacture a free variable. -/
theorem inferCore_binder_boundary :
    let run := inferCore emptyGlobalEnv emptyUnfoldSet 1 [] .one .M0 8
    run (mkLam .omega mkWord64Ty (mkPrimLit 7)) =
        some (mkPi .omega mkWord64Ty mkWord64Ty, []) ∧
    run (mkLam .linExact mkWord64Ty (mkPrimLit 7)) = none ∧
    run (mkLam .omega mkWord64Ty (.bvar 1)) = none := by
  decide +kernel

/-- Both sum injections, a pair with distinct binder types and a linear cut
cross the checked boundary. Swapping the pair projections causes failure. -/
theorem inferCore_elim_boundary :
    let run := inferCore emptyGlobalEnv emptyUnfoldSet 1 [] .one .M0 14
    let sum := fun s => mkSumElim .pos s mkWord64Ty (.bvar 0) (.bvar 0)
    let pair := mkPair .omega mkBoolTy mkWord64Ty (mkBool true) (mkPrimLit 42)
    run (sum (mkInl mkWord64Ty mkWord64Ty (mkPrimLit 7))) = some (mkWord64Ty, []) ∧
    run (sum (mkInr mkWord64Ty mkWord64Ty (mkPrimLit 9))) = some (mkWord64Ty, []) ∧
    run (mkLetPair .pos pair mkWord64Ty (.bvar 0)) = some (mkWord64Ty, []) ∧
    run (mkLetPair .pos pair mkWord64Ty (.bvar 1)) = none ∧
    run (mkCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0)) = some (mkWord64Ty, []) ∧
    run (mkCut .pos mkStar mkWord64Ty (.bvar 0)) = none := by
  decide +kernel

/-- The defining mode and seal are checked, including inside shifts. -/
theorem inferCore_shift_global_boundary :
    let E : GlobalEnv := fun id => if id == 7 then some (mkPrimLit 11, true) else none
    let run := fun m => inferCore E emptyUnfoldSet 1 [] .one m 10
    let c := ABT.node (.Const ⟨7, true, .L⟩) .nil
    run .M0 (mkShift .upM0L c) = some (mkShift .upM0L mkWord64Ty, []) ∧
    run .L (mkShift .downM0L (mkShift .upM0L c)) = some (mkWord64Ty, []) ∧
    run .M0 (mkShift .upM0K c) = some (mkShift .upM0K mkWord64Ty, []) ∧
    run .G (mkShift .upGM0 c) = some (mkShift .upGM0 mkWord64Ty, []) ∧
    run .M0 (mkShift .upGM0 c) = none ∧
    run .M0 (.node (.Const ⟨7, false, .L⟩) .nil) = none ∧
    run .M0 (.node (.Const ⟨7, true, .G⟩) .nil) = none ∧
    run .M0 (.node (.Const ⟨8, true, .L⟩) .nil) = none := by
  decide +kernel

/-- An unrestricted continuation cannot drop or duplicate a captured exact input. -/
theorem inferCore_exact_cut :
    let check := inferCore emptyGlobalEnv emptyUnfoldSet 1 [.valVar mkWord64Ty .M0 .linExact] .one .M0 12
    let cut := fun body => mkCut .pos (.bvar 0) mkWord64Ty body
    check (cut (.bvar 0)) = some (mkWord64Ty,[.linExact]) ∧
    check (cut (mkPrimBin .add (.bvar 0) (.bvar 0))) = none ∧
    check (cut (mkPrimLit 0)) = none := by
  decide +kernel

end Aurora.Core.DependentTyping

end
