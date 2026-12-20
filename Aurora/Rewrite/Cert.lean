module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Choreo.Core

/-!
# `Aurora.Rewrite.Cert` — `Type`-Valued 3-Reading Verifying Rewriter (`SlottedEgglog × turchin`)

Mechanizes Aurora's verifying rewrite certificate algebra strictly separating three readings
across every optimization step, welded directly onto `Aurora.Core.Syntax.CostVector3`
(`0` duplicate cost twins, `0` Mathlib, `0 Classical.choice`):

1. **[R3] 3-Tier $F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ `CostVector3` & Cone-Propagated Dominance**:
   - Uses `Aurora.Core.Syntax.CostVector3` (`clearOps`, `theoryOps`, `implCycles`), paired with
     `DetailedCost3` (`ClearCost`, `TheoryCost`, `ImplCost`) projecting cleanly into `CostVector3`,
     plus `costVector3OfCoreTerm` bridging `Aurora.Core.Syntax.costDynamicWcet` and `costStaticCircuit`;
   - Proves `costLe_refl`, `costLe_trans`, `costLe_add_mono`, `costLe_scale_mono`, and
     cone-propagated dominance (`CostCone`, `checkConeDominance`, `coneDominance_sound`,
     `localDominance_implies_coneDominance`).

2. **[R1] + [R2] + [R3] `Type`-Valued `RewriteCert`**:
   - **[R1]** Semantic equivalence (`sem_eq`) + computable `pushWit` / `pullWit` witness transport;
   - **[R2]** Exact RBR soundness shift (`rbrDelta : RatBound`, tracking $\Delta d / |\mathbb{F}|$
     on $\downarrow^+ \leftrightarrow \uparrow^-$ cut slides via `cutSlide_downPos_to_upNeg_cert`);
   - **[R3]** 3-tier `CostVector3` dominance (`costDom`), closed under vertical composition
     (`RewriteCert.vcomp`) and horizontal/contextual composition (`RewriteCert.hcomp`).

3. **Concrete Verified Rewrite Rules**:
   - **`eq`-Factor Hoisting** (`eqFactorHoist_sum_eq`, `eqFactorHoist_cert`),
   - **`Aff_M` Linear Folding** (`affLinearFold_eq`, `affLinearFold_cert`),
   - **Adjacent Sponge-Absorb Coalescing** (`spongeCoalesce_eq`, `spongeCoalesce_cert`),
   - **`turchin`-Style `LoopRelationCert` & `symRun_subst`** (`symRun_subst`,
     `turchin_loopRelation_sound`, `affAccumLoop_folded_cert`).
-/

public section

namespace Aurora.Rewrite

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares
open Aurora.Choreo

/-! ## 1. [R3] 3-Tier $F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ `CostVector3` & Cone Dominance -/

/-- Detailed $F_{\text{clear}}$ clear-execution baseline metrics. -/
structure ClearCost where
  wcetOps  : Nat
  memBytes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Detailed $C_{\text{theory}}$ algebra/protocol-intrinsic proof metrics. -/
structure TheoryCost where
  committedCells : Nat
  fieldMuls      : Nat
  maxDegree      : Nat
  lookupPorts    : Nat
  spongePerms    : Nat
  proofBytes     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Detailed $C_{\text{impl}}$ concrete machine/kernel realization metrics. -/
structure ImplCost where
  simdVecOps  : Nat
  cacheMisses : Nat
  allocBytes  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Detailed 3-tier cost breakdown projecting directly into `Aurora.Core.Syntax.CostVector3`. -/
structure DetailedCost3 where
  clear  : ClearCost
  theory : TheoryCost
  impl   : ImplCost
  deriving DecidableEq, Repr, Inhabited

@[expose] def DetailedCost3.toCostVector3 (d : DetailedCost3) : CostVector3 where
  clearOps   := d.clear.wcetOps + d.clear.memBytes
  theoryOps  := d.theory.committedCells + d.theory.fieldMuls + d.theory.lookupPorts + d.theory.spongePerms
  implCycles := d.impl.simdVecOps + d.impl.cacheMisses + d.impl.allocBytes

/-- Project any `Aurora.Core.Syntax.Term` into `Aurora.Core.Syntax.CostVector3` via `costDynamicWcet` & `costStaticCircuit`. -/
@[expose] def costVector3OfCoreTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : CostVector3 :=
  let wcet := costDynamicWcet t
  let circ := costStaticCircuit t
  { clearOps   := wcet
    theoryOps  := circ.committedCells + circ.lookupPorts + circ.bridgeCuts + circ.transcriptSqueezes
    implCycles := wcet + circ.committedCells * 4 + circ.lookupPorts * 2 }

/-- Propositional componentwise dominance on `Aurora.Core.Syntax.CostVector3`. -/
@[expose] def CostLe (a b : CostVector3) : Prop :=
  a.clearOps ≤ b.clearOps ∧ a.theoryOps ≤ b.theoryOps ∧ a.implCycles ≤ b.implCycles

theorem costLe_iff_le_true (a b : CostVector3) :
    CostVector3.le a b = true ↔ CostLe a b := by
  simp only [CostVector3.le, CostLe, decide_eq_true_eq]

theorem costLe_refl (a : CostVector3) : CostLe a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem costLe_trans {a b c : CostVector3} (h₁ : CostLe a b) (h₂ : CostLe b c) : CostLe a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

theorem costLe_add_mono {a₁ a₂ b₁ b₂ : CostVector3} (ha : CostLe a₁ b₁) (hb : CostLe a₂ b₂) :
    CostLe (CostVector3.add a₁ a₂) (CostVector3.add b₁ b₂) :=
  ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2.1 hb.2.1, Nat.add_le_add ha.2.2 hb.2.2⟩

theorem costLe_scale_mono (k : Nat) {a b : CostVector3} (h : CostLe a b) :
    CostLe (CostVector3.scale k a) (CostVector3.scale k b) :=
  ⟨Nat.mul_le_mul_left k h.1, Nat.mul_le_mul_left k h.2.1, Nat.mul_le_mul_left k h.2.2⟩

/-- Surrounding use-context cone for cone-propagated rewrite dominance checks:
models `fanOut` repeated consumer uses of a rewritten subterm plus additive `outerCost`. -/
structure CostCone where
  fanOut    : Nat
  outerCost : CostVector3
  deriving DecidableEq, Repr, Inhabited

/-- Propagate a subterm's 3-tier `CostVector3` through its enclosing consumer cone `cone`. -/
@[expose] def propagateCostCone (cone : CostCone) (subCost : CostVector3) : CostVector3 :=
  CostVector3.add cone.outerCost (CostVector3.scale cone.fanOut subCost)

/-- Decidable cone-propagated dominance check certifying `propagateCostCone cone after ≤ propagateCostCone cone before`. -/
@[expose] def checkConeDominance (cone : CostCone) (afterCost beforeCost : CostVector3) : Bool :=
  CostVector3.le (propagateCostCone cone afterCost) (propagateCostCone cone beforeCost)

/-- **Cone-Propagated Dominance Soundness (`coneDominance_sound`):**
When `checkConeDominance cone afterCost beforeCost = true`, replacing `before` with `after`
dominates across all three tiers ($F_{\text{clear}}, C_{\text{theory}}, C_{\text{impl}}$)
for the entire enclosing consumer cone. -/
theorem coneDominance_sound (cone : CostCone) (afterCost beforeCost : CostVector3)
    (hCheck : checkConeDominance cone afterCost beforeCost = true) :
    CostLe (propagateCostCone cone afterCost) (propagateCostCone cone beforeCost) :=
  (costLe_iff_le_true _ _).mp hCheck

/-- Any local 3-tier dominance `CostLe afterCost beforeCost` propagates automatically through every `CostCone`. -/
theorem localDominance_implies_coneDominance (cone : CostCone) (afterCost beforeCost : CostVector3)
    (hDom : CostLe afterCost beforeCost) :
    CostLe (propagateCostCone cone afterCost) (propagateCostCone cone beforeCost) :=
  costLe_add_mono (costLe_refl cone.outerCost) (costLe_scale_mono cone.fanOut hDom)

/-! ## 2. `Type`-Valued 3-Reading `RewriteCert` (`[R1]`, `[R2]`, `[R3]`) & Vertical/Horizontal Composition -/

/-- Object domain for verified rewrites carrying semantics, witness validation, and 3-tier `CostVector3`. -/
structure RewriteObj : Type 1 where
  ExprTy : Type
  Env    : Type
  Out    : Type
  Wit    : ExprTy → Type
  eval   : ExprTy → Env → Out
  ValidW : (e : ExprTy) → Wit e → Prop
  costOf : ExprTy → CostVector3

/-- **`Type`-Valued 3-Reading Rewrite Certificate (`Aurora.Rewrite.RewriteCert`):**
Strictly separates:
- **[R1]** Semantic equivalence (`sem_eq`) + computable witness transport (`pushWit` / `pullWit`);
- **[R2]** Exact RBR soundness shift (`rbrDelta : RatBound`);
- **[R3]** 3-tier $F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ dominance (`costDom`). -/
structure RewriteCert (O : RewriteObj) (lhs rhs : O.ExprTy) : Type where
  -- [R1] Semantic equivalence + computable witness transport:
  sem_eq        : ∀ env : O.Env, O.eval lhs env = O.eval rhs env
  pushWit       : O.Wit lhs → O.Wit rhs
  pullWit       : O.Wit rhs → O.Wit lhs
  pushWit_valid : ∀ w, O.ValidW lhs w → O.ValidW rhs (pushWit w)
  pullWit_valid : ∀ w, O.ValidW rhs w → O.ValidW lhs (pullWit w)
  -- [R2] Exact RBR soundness shift (Δd / |𝔽| on ↓⁺ ↔ ↑⁻ cut slides):
  rbrDelta      : RatBound
  -- [R3] 3-tier F_clear / C_theory / C_impl dominance:
  costDom       : CostLe (O.costOf rhs) (O.costOf lhs)

namespace RewriteCert

/-- Reflexive zero-shift identity certificate. -/
@[expose] def refl (O : RewriteObj) (e : O.ExprTy) : RewriteCert O e e where
  sem_eq        := fun _ => rfl
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := costLe_refl (O.costOf e)

/-- **Vertical Composition (`RewriteCert.vcomp`):**
Composes `lhs ⇝ mid` and `mid ⇝ rhs`, composing `pushWit`/`pullWit` in opposite directions,
summing `rbrDelta`, and chaining 3-tier `CostVector3` dominance. -/
@[expose] def vcomp {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : RewriteCert O a b) (c₂ : RewriteCert O b c) : RewriteCert O a c where
  sem_eq        := fun env => (c₁.sem_eq env).trans (c₂.sem_eq env)
  pushWit       := fun w => c₂.pushWit (c₁.pushWit w)
  pullWit       := fun w => c₁.pullWit (c₂.pullWit w)
  pushWit_valid := fun w h => c₂.pushWit_valid _ (c₁.pushWit_valid w h)
  pullWit_valid := fun w h => c₁.pullWit_valid _ (c₂.pullWit_valid w h)
  rbrDelta      := RatBound.add c₁.rbrDelta c₂.rbrDelta
  costDom       := costLe_trans c₂.costDom c₁.costDom

/-- Product rewrite domain `O₁ × O₂` for horizontal / parallel congruence composition. -/
@[expose] def prodObj (O₁ O₂ : RewriteObj) : RewriteObj where
  ExprTy := O₁.ExprTy × O₂.ExprTy
  Env    := O₁.Env × O₂.Env
  Out    := O₁.Out × O₂.Out
  Wit    := fun p => O₁.Wit p.1 × O₂.Wit p.2
  eval   := fun p env => (O₁.eval p.1 env.1, O₂.eval p.2 env.2)
  ValidW := fun p w => O₁.ValidW p.1 w.1 ∧ O₂.ValidW p.2 w.2
  costOf := fun p => CostVector3.add (O₁.costOf p.1) (O₂.costOf p.2)

/-- **Horizontal Composition (`RewriteCert.hcomp`):**
Composes two independent certificates `(a₁ ⇝ b₁)` and `(a₂ ⇝ b₂)` in parallel across `prodObj O₁ O₂`
with additive `rbrDelta` and monotone 3-tier `costLe_add_mono`. -/
@[expose] def hcomp {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : RewriteCert O₁ a₁ b₁) (c₂ : RewriteCert O₂ a₂ b₂) :
    RewriteCert (prodObj O₁ O₂) (a₁, a₂) (b₁, b₂) where
  sem_eq        := fun env => Prod.ext (c₁.sem_eq env.1) (c₂.sem_eq env.2)
  pushWit       := fun w => (c₁.pushWit w.1, c₂.pushWit w.2)
  pullWit       := fun w => (c₁.pullWit w.1, c₂.pullWit w.2)
  pushWit_valid := fun w h => ⟨c₁.pushWit_valid w.1 h.1, c₂.pushWit_valid w.2 h.2⟩
  pullWit_valid := fun w h => ⟨c₁.pullWit_valid w.1 h.1, c₂.pullWit_valid w.2 h.2⟩
  rbrDelta      := RatBound.add c₁.rbrDelta c₂.rbrDelta
  costDom       := costLe_add_mono c₁.costDom c₂.costDom

theorem vcomp_rbrDelta_eq {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : RewriteCert O a b) (c₂ : RewriteCert O b c) :
    (vcomp c₁ c₂).rbrDelta = RatBound.add c₁.rbrDelta c₂.rbrDelta :=
  rfl

theorem hcomp_rbrDelta_eq {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : RewriteCert O₁ a₁ b₁) (c₂ : RewriteCert O₂ a₂ b₂) :
    (hcomp c₁ c₂).rbrDelta = RatBound.add c₁.rbrDelta c₂.rbrDelta :=
  rfl

end RewriteCert

/-! ### 2.1 $\downarrow^+ \leftrightarrow \uparrow^-$ Polarized Cut-Slide RBR Shift Certificate -/

/-- Polarized wire presentation toggling between a committed positive cell $\downarrow^+$ (degree 1,
1 committed cell) and a virtual negative wire $\uparrow^-$ (degree `virtDeg`, 0 committed cells). -/
inductive PolarizedWire (R : Type) where
  | downPosCell (val : R)
  | upNegVirt   (val : R) (virtDeg : Nat)
  deriving DecidableEq, Repr

@[expose] def polarizedWireCost {R : Type} : PolarizedWire R → CostVector3
  | .downPosCell _ => { clearOps := 2, theoryOps := 2, implCycles := 8 }
  | .upNegVirt _ _ => { clearOps := 1, theoryOps := 0, implCycles := 1 }

@[expose] def polarizedWireObj (R : Type) : RewriteObj where
  ExprTy := PolarizedWire R
  Env    := Unit
  Out    := R
  Wit    := fun _ => R
  eval   := fun w _ => match w with | .downPosCell v => v | .upNegVirt v _ => v
  ValidW := fun w wit => (match w with | .downPosCell v => v | .upNegVirt v _ => v) = wit
  costOf := polarizedWireCost

/-- **Polarized Cut-Slide Certificate (`cutSlide_downPos_to_upNeg_cert`):**
Sliding a $\downarrow^+$ committed cell into an $\uparrow^-$ virtual wire of degree `d`
over field size `fieldCard > 0` records exact RBR shift `⟨d - 1, fieldCard, hPos⟩` while strictly
reducing `CostVector3` across all three tiers (`(1, 0, 1) ≤ (2, 2, 8)`). -/
@[expose] def cutSlide_downPos_to_upNeg_cert {R : Type}
    (v : R) (d fieldCard : Nat) (hFieldPos : 0 < fieldCard) :
    RewriteCert (polarizedWireObj R) (.downPosCell v) (.upNegVirt v d) where
  sem_eq        := fun _ => rfl
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := ⟨d - 1, fieldCard, hFieldPos⟩
  costDom       := by
    dsimp only [polarizedWireObj, polarizedWireCost, CostLe]
    exact ⟨Nat.le_succ 1, Nat.zero_le 2, by decide⟩

/-! ## 3. Concrete Verified Rules: `eq`-Hoisting, `Aff_M` Linear Folding, & Sponge Coalescing -/

/-! ### 3.1 Rule 1: `eq`-Factor Hoisting (`∑ (eq · a_i) = eq · ∑ a_i`) -/

@[expose] def sumWithEqInside {R : Type} (C : CommRingModel R) (eqVal : R) : List R → R
  | [] => C.zero
  | a :: rest => C.add (C.mul eqVal a) (sumWithEqInside C eqVal rest)

@[expose] def sumPlain {R : Type} (C : CommRingModel R) : List R → R
  | [] => C.zero
  | a :: rest => C.add a (sumPlain C rest)

/-- **Algebraic `eq`-Factor Hoisting Identity (`eqFactorHoist_sum_eq`):**
Over every `CommRingModel R`, hoisting `eqVal` out of an $n$-term sumcheck inner sum preserves
the ring value identically while cutting `n` field multiplications down to `1`. -/
theorem eqFactorHoist_sum_eq {R : Type} (C : CommRingModel R) (eqVal : R) :
    (terms : List R) →
    sumWithEqInside C eqVal terms = C.mul eqVal (sumPlain C terms)
  | [] => (C.mul_zero eqVal).symm
  | a :: rest => by
      simp only [sumWithEqInside, sumPlain, eqFactorHoist_sum_eq C eqVal rest, C.left_distrib]

inductive EqSumForm (R : Type) where
  | unhoisted (eqIdx : Nat) (termIdxs : List Nat)
  | hoisted   (eqIdx : Nat) (termIdxs : List Nat)
  deriving DecidableEq, Repr

@[expose] def evalEqSumForm {R : Type} (C : CommRingModel R) (env : Nat → R) : EqSumForm R → R
  | .unhoisted eqIdx idxs => sumWithEqInside C (env eqIdx) (idxs.map env)
  | .hoisted eqIdx idxs   => C.mul (env eqIdx) (sumPlain C (idxs.map env))

@[expose] def costEqSumForm {R : Type} : EqSumForm R → CostVector3
  | .unhoisted _ idxs =>
      { clearOps := idxs.length, theoryOps := idxs.length, implCycles := idxs.length * 4 }
  | .hoisted _ idxs =>
      let muls := if idxs.isEmpty then 0 else 1
      { clearOps := muls, theoryOps := muls, implCycles := muls * 4 }

@[expose] def eqSumObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := EqSumForm R
  Env    := Nat → R
  Out    := R
  Wit    := fun _ => Nat → R
  eval   := fun e env => evalEqSumForm C env e
  ValidW := fun _ _ => True
  costOf := costEqSumForm

/-- **Verified `eq`-Factor Hoisting Certificate (`eqFactorHoist_cert`):**
`unhoisted eqIdx idxs ⇝ hoisted eqIdx idxs` with `0` RBR delta and `theoryOps : n ↦ min(1, n)`. -/
@[expose] def eqFactorHoist_cert {R : Type} (C : CommRingModel R)
    (eqIdx : Nat) (idxs : List Nat) :
    RewriteCert (eqSumObj C) (.unhoisted eqIdx idxs) (.hoisted eqIdx idxs) where
  sem_eq        := fun env => eqFactorHoist_sum_eq C (env eqIdx) (idxs.map env)
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    unfold eqSumObj costEqSumForm CostLe
    cases idxs with
    | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | cons _ rest =>
      have hOne : 1 ≤ rest.length + 1 := Nat.succ_le_succ (Nat.zero_le rest.length)
      exact ⟨hOne, hOne, Nat.mul_le_mul_right 4 hOne⟩

/-! ### 3.2 Rule 2: `Aff_M` Nested Linear Folding -/

/-- Nested affine expressions over `CommRingModel R`. -/
inductive AffExpr (R : Type) where
  | single (c b : R)
  | nested (c₁ b₁ c₂ b₂ : R)
  deriving DecidableEq, Repr

@[expose] def evalAffExpr {R : Type} (C : CommRingModel R) (x : R) : AffExpr R → R
  | .single c b        => C.add (C.mul c x) b
  | .nested c₁ b₁ c₂ b₂ => C.add (C.mul c₁ (C.add (C.mul c₂ x) b₂)) b₁

@[expose] def foldNestedAff {R : Type} (C : CommRingModel R) (c₁ b₁ c₂ b₂ : R) : AffExpr R :=
  .single (C.mul c₁ c₂) (C.add (C.mul c₁ b₂) b₁)

/-- **`Aff_M` Linear Folding Identity (`affLinearFold_eq`):**
Collapses `c₁ * (c₂ * x + b₂) + b₁` into `(c₁ * c₂) * x + (c₁ * b₂ + b₁)` over any `CommRingModel R`. -/
theorem affLinearFold_eq {R : Type} (C : CommRingModel R) (c₁ b₁ c₂ b₂ x : R) :
    evalAffExpr C x (.nested c₁ b₁ c₂ b₂) = evalAffExpr C x (foldNestedAff C c₁ b₁ c₂ b₂) := by
  dsimp only [evalAffExpr, foldNestedAff]
  rw [C.left_distrib c₁ (C.mul c₂ x) b₂, C.add_assoc, ← C.mul_assoc c₁ c₂ x]

@[expose] def costAffExpr {R : Type} : AffExpr R → CostVector3
  | .single _ _       => { clearOps := 1, theoryOps := 1, implCycles := 4 }
  | .nested _ _ _ _   => { clearOps := 2, theoryOps := 2, implCycles := 8 }

@[expose] def affExprObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := AffExpr R
  Env    := R
  Out    := R
  Wit    := fun _ => R
  eval   := fun e x => evalAffExpr C x e
  ValidW := fun _ _ => True
  costOf := costAffExpr

/-- **Verified `Aff_M` Linear Folding Certificate (`affLinearFold_cert`):**
`nested c₁ b₁ c₂ b₂ ⇝ single (c₁*c₂) (c₁*b₂ + b₁)` saving 1 field mul at `0` RBR delta. -/
@[expose] def affLinearFold_cert {R : Type} (C : CommRingModel R) (c₁ b₁ c₂ b₂ : R) :
    RewriteCert (affExprObj C) (.nested c₁ b₁ c₂ b₂) (foldNestedAff C c₁ b₁ c₂ b₂) where
  sem_eq        := fun x => affLinearFold_eq C c₁ b₁ c₂ b₂ x
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    dsimp only [affExprObj, foldNestedAff, costAffExpr, CostLe]
    exact ⟨Nat.le_succ 1, Nat.le_succ 1, by decide⟩

/-! ### 3.3 Rule 3: Adjacent Sponge-Absorb Coalescing -/

/-- Sequence of duplex sponge-absorb chunks (each chunk triggers 1 permutation when flushed). -/
structure SpongePlan where
  rate   : Nat
  chunks : List (List UInt64)
  deriving DecidableEq, Repr

/-- Exact flattened word stream absorbed into the duplex sponge. -/
@[expose] def spongeWordStream : List (List UInt64) → List UInt64
  | [] => []
  | c :: rest => c ++ spongeWordStream rest

/-- **Sponge-Absorb Coalescing Word-Stream Equivalence (`spongeCoalesce_eq`):**
Merging two adjacent chunks `(c₁, c₂)` into `c₁ ++ c₂` preserves the absorbed transcript byte-for-byte. -/
theorem spongeCoalesce_eq (c₁ c₂ : List UInt64) (rest : List (List UInt64)) :
    spongeWordStream (c₁ :: c₂ :: rest) = spongeWordStream ((c₁ ++ c₂) :: rest) := by
  simp only [spongeWordStream, List.append_assoc]

@[expose] def costSpongePlan (p : SpongePlan) : CostVector3 where
  clearOps   := p.chunks.length
  theoryOps  := p.chunks.length
  implCycles := p.chunks.length * 24

@[expose] def spongePlanObj : RewriteObj where
  ExprTy := SpongePlan
  Env    := Unit
  Out    := List UInt64
  Wit    := fun _ => Unit
  eval   := fun p _ => spongeWordStream p.chunks
  ValidW := fun _ _ => True
  costOf := costSpongePlan

/-- **Verified Adjacent Sponge-Absorb Coalescing Certificate (`spongeCoalesce_cert`):**
When `c₁.length + c₂.length ≤ rate`, coalescing `c₁ :: c₂ :: rest` into `(c₁ ++ c₂) :: rest`
preserves the exact absorbed stream and cuts sponge permutations by 1 (`0` RBR delta). -/
@[expose] def spongeCoalesce_cert (rate : Nat) (c₁ c₂ : List UInt64)
    (rest : List (List UInt64)) (_hFits : c₁.length + c₂.length ≤ rate) :
    RewriteCert spongePlanObj
      { rate := rate, chunks := c₁ :: c₂ :: rest }
      { rate := rate, chunks := (c₁ ++ c₂) :: rest } where
  sem_eq        := fun _ => spongeCoalesce_eq c₁ c₂ rest
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    unfold spongePlanObj costSpongePlan CostLe
    have hStep : rest.length + 1 ≤ rest.length + 2 := Nat.le_succ (rest.length + 1)
    exact ⟨hStep, hStep, Nat.mul_le_mul_right 24 hStep⟩

/-! ## 4. `turchin`-Style `LoopRelationCert` & `symRun_subst` Bounded Loop Folding -/

/-- First-order symbolic ring expressions for `turchin`-style driving & loop generalization. -/
inductive SymExpr (R : Type) where
  | var   (idx : Nat)
  | const (v : R)
  | add   (a b : SymExpr R)
  | mul   (a b : SymExpr R)
  deriving DecidableEq, Repr

/-- Evaluate a `SymExpr R` in valuation `env : Nat → R` over `CommRingModel R`. -/
@[expose] def evalSymExpr {R : Type} (C : CommRingModel R) (env : Nat → R) : SymExpr R → R
  | .var idx  => env idx
  | .const v  => v
  | .add a b  => C.add (evalSymExpr C env a) (evalSymExpr C env b)
  | .mul a b  => C.mul (evalSymExpr C env a) (evalSymExpr C env b)

/-- Simultaneous symbolic substitution `σ : Nat → SymExpr R`. -/
@[expose] def substSymExpr {R : Type} (σ : Nat → SymExpr R) : SymExpr R → SymExpr R
  | .var idx  => σ idx
  | .const v  => .const v
  | .add a b  => .add (substSymExpr σ a) (substSymExpr σ b)
  | .mul a b  => .mul (substSymExpr σ a) (substSymExpr σ b)

/-- **Symbolic Driving Substitution Lemma (`symRun_subst`):**
Evaluating a symbolically substituted expression `substSymExpr σ e` under `env` agrees
identically with evaluating `e` in the driven environment `fun k => evalSymExpr C env (σ k)`. -/
theorem symRun_subst {R : Type} (C : CommRingModel R)
    (env : Nat → R) (σ : Nat → SymExpr R) :
    (e : SymExpr R) →
    evalSymExpr C env (substSymExpr σ e) =
      evalSymExpr C (fun k => evalSymExpr C env (σ k)) e
  | .var _ => rfl
  | .const _ => rfl
  | .add a b => by
      simp only [substSymExpr, evalSymExpr, symRun_subst C env σ a, symRun_subst C env σ b]
  | .mul a b => by
      simp only [substSymExpr, evalSymExpr, symRun_subst C env σ a, symRun_subst C env σ b]

/-- Bounded loop iteration `iterLoop step n init`. -/
@[expose] def iterLoop {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => step (iterLoop step n s)

/-- **`turchin`-Style Bounded Loop Relation Certificate (`LoopRelationCert`):**
Certifies that iterating `step` `n` times from `init` satisfies invariant `Inv n init (iterLoop step n init)`
and equals the supercompiled closed-form expression `closedForm n init`. -/
structure LoopRelationCert (S : Type) (step : S → S) (closedForm : Nat → S → S) where
  Inv          : Nat → S → S → Prop
  base_inv     : ∀ init, Inv 0 init init
  step_inv     : ∀ n init cur, Inv n init cur → Inv (n + 1) init (step cur)
  inv_eq_close : ∀ n init cur, Inv n init cur → cur = closedForm n init

/-- **Turchin Supercompilation Loop-Folding Soundness (`turchin_loopRelation_sound`):**
Every `LoopRelationCert` discharges exact equivalence `iterLoop step n init = closedForm n init`
for **all** bounded trip counts `n : Nat`. -/
theorem turchin_loopRelation_sound {S : Type} {step : S → S} {closedForm : Nat → S → S}
    (cert : LoopRelationCert S step closedForm) (n : Nat) (init : S) :
    cert.Inv n init (iterLoop step n init) ∧
    iterLoop step n init = closedForm n init := by
  have hInv : ∀ k, cert.Inv k init (iterLoop step k init) := by
    intro k
    induction k with
    | zero => exact cert.base_inv init
    | succ k' ih => exact cert.step_inv k' init (iterLoop step k' init) ih
  exact ⟨hInv n, cert.inv_eq_close n init (iterLoop step n init) (hInv n)⟩

/-- Scalar natural multiple `n · δ` over any `CommRingModel R`. -/
@[expose] def ringNatScale {R : Type} (C : CommRingModel R) : Nat → R → R
  | 0, _ => C.zero
  | n + 1, δ => C.add (ringNatScale C n δ) δ

/-- Concrete `LoopRelationCert` folding an `n`-step constant-increment affine loop `x ↦ x + δ`
into the closed form `x + (n · δ)` over any `CommRingModel R`. -/
@[expose] def affAccumLoopCert {R : Type} (C : CommRingModel R) (δ : R) :
    LoopRelationCert R (fun x => C.add x δ) (fun n x => C.add x (ringNatScale C n δ)) where
  Inv          := fun n init cur => cur = C.add init (ringNatScale C n δ)
  base_inv     := fun init => (C.add_zero init).symm
  step_inv     := fun n init cur hEq => by
    rw [hEq]
    dsimp only [ringNatScale]
    exact C.add_assoc init (ringNatScale C n δ) δ
  inv_eq_close := fun _ _ _ h => h

/-- **Concrete Bounded Loop-Folding Theorem (`affAccumLoop_folded_eq`):**
Iterating `x ↦ x + δ` for `n` steps equals `x + (n · δ)` identically over every `CommRingModel R`. -/
theorem affAccumLoop_folded_eq {R : Type} (C : CommRingModel R) (δ init : R) (n : Nat) :
    iterLoop (fun x => C.add x δ) n init = C.add init (ringNatScale C n δ) :=
  (turchin_loopRelation_sound (affAccumLoopCert C δ) n init).2

inductive LoopForm (R : Type) where
  | unrolled (n : Nat) (δ : R)
  | folded   (n : Nat) (δ : R)
  deriving DecidableEq, Repr

@[expose] def evalLoopForm {R : Type} (C : CommRingModel R) (init : R) : LoopForm R → R
  | .unrolled n δ => iterLoop (fun x => C.add x δ) n init
  | .folded n δ   => C.add init (ringNatScale C n δ)

@[expose] def costLoopForm {R : Type} : LoopForm R → CostVector3
  | .unrolled n _ => { clearOps := n + 1, theoryOps := n + 1, implCycles := (n + 1) * 2 }
  | .folded _ _   => { clearOps := 1,     theoryOps := 1,     implCycles := 2 }

@[expose] def loopFormObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := LoopForm R
  Env    := R
  Out    := R
  Wit    := fun _ => R
  eval   := fun e init => evalLoopForm C init e
  ValidW := fun _ _ => True
  costOf := costLoopForm

/-- **Verified `turchin` Bounded Loop-Folding Certificate (`affAccumLoop_folded_cert`):**
Collapses an `n`-iteration affine loop into `1` closed-form step with `0` RBR delta. -/
@[expose] def affAccumLoop_folded_cert {R : Type} (C : CommRingModel R) (n : Nat) (δ : R) :
    RewriteCert (loopFormObj C) (.unrolled n δ) (.folded n δ) where
  sem_eq        := fun init => affAccumLoop_folded_eq C δ init n
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    unfold loopFormObj costLoopForm CostLe
    have hOne : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    exact ⟨hOne, hOne, Nat.mul_le_mul_right 2 hOne⟩

/-- Closed inhabitedness witness for `CostLe`. -/
theorem rewrite_costLe_witnessed :
    CostLe CostVector3.zero CostVector3.zero :=
  costLe_refl CostVector3.zero

end Aurora.Rewrite

end
