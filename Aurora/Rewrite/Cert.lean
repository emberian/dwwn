module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.CostModel
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Proof.FoldCore
public import Aurora.Choreo.Core

/-!
# `Aurora.Rewrite.Cert` — `Type`-Valued 3-Reading Verifying Rewriter (`SlottedEgglog × turchin`)

Mechanizes Aurora's verifying rewrite certificate algebra strictly separating three readings
across every optimization step, welded directly onto `Aurora.Core.Syntax.CostVector3`,
`Aurora.Core.Syntax.termCostVector3`, `Aurora.Core.CostModel`, and
`Aurora.Proof.FoldCore.ProofBackendSpec` (`0` duplicate cost twins, `0` Mathlib,
`0 Classical.choice`):

1. **[R3] 3-Tier $F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ `CostVector3`,
   Cone-Propagated Dominance, & Crypto-Agile 4-Family Backend Pricing**:
   - Reuses `Aurora.Core.Syntax.termCostVector3` directly (zero duplicate core-term projectors);
   - Prices `(committedCells, maxDegree, lookupPorts, bridgeCuts, transcriptSqueezes, wcet)`
     across **all 4 `PcsBackendFamily` citizens** (`priceMetricsForBackend`):
     `.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs` (`binPcsCwyz26`, `whirLiftWhir`,
     `tensorZoda`), and first-class `.latticeAjtaiFold` (`akitaWhiteout`, `payPerSupportAjtai`,
     `coLatticeThresholdMpc`) with rank-$\kappa \ge 2$ Module-SIS norm scaling and hiding-mode
     blinding overhead;
   - Proves `costLe_refl`, `costLe_trans`, `costLe_add_mono`, `costLe_scale_mono`,
     `coneDominance_sound`, `localDominance_implies_coneDominance`,
     `priceMetricsForBackend_clear_zero_commit`, and
     `priceMetricsForBackend_payPerSupport_sparse_lookup_cheaper`.

2. **Separation of Equational/Witness 3-Cell Validity (`EquivCert3`) from Cost Extraction
   (`RewriteCert` & `BackendRewriteCert`)**:
   - `EquivCert3 O lhs rhs`: symmetric (`EquivCert3.symm` swapping `pushWit ↔ pullWit`) and
     composable (`vcomp`, `hcomp`) equational + witness + RBR 3-cell for arbitrary non-monotone
     intermediate `SlottedEgglog` saturation steps;
   - `RewriteCert O lhs rhs` extends `EquivCert3` with componentwise 3-tier dominance `CostLe`;
   - `BackendRewriteCert O spec weightFn lhs rhs` extends `EquivCert3` with weighted backend-cost
     reduction, instantiated on genuine $\downarrow^+ \to \uparrow^-$ cut-slide trade-offs over
     real `Aurora.Core.Syntax.Term` expressions (`coreTerm_cutSlide_tradeoff_backendCert`,
     `coreTerm_cutSlide_akita_prefers_committed`).

3. **Concrete Verified Rewrite Rules & Non-Identity Witness Elimination**:
   - **`eq`-Factor Hoisting** (`eqFactorHoist_sum_eq`, `eqFactorHoist_cert`),
   - **`Aff_M` Linear Folding** (`affLinearFold_eq`, `affLinearFold_cert`),
   - **Non-Identity Witness-Eliminating Auxiliary Product Rule** (`elimAuxProduct_cert`, mapping
     `(x, y, aux)` with `aux = x * y` to `(x, y)` via genuine non-identity `pushWit`/`pullWit`),
   - **Rate-Accurate Adjacent Sponge-Absorb Coalescing** (`spongePermCount`, `spongeCoalesce_eq`,
     `spongeCoalesce_cert`, `spongeCoalesce_strict_perm_drop`), genuinely using
     `hRate : 0 < rate`, `hNE1`, `hNE2`, and `hFits : c₁.length + c₂.length ≤ rate`,
   - **`turchin`-Style `LoopRelationCert` & `symRun_subst`** (`symRun_subst`,
     `turchin_loopRelation_sound`, `affAccumLoop_folded_cert`),
   - Closed 0-binder inhabitedness witnesses (`rewrite_predicates_witnessed`).
-/

public section

namespace Aurora.Rewrite

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.CostModel
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares
open Aurora.Proof.FoldCore
open Aurora.Choreo

/-! ## 1. [R3] 3-Tier `CostVector3`, Cone Dominance, & Crypto-Agile Backend Pricing -/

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

set_option backward.match.sparseCases false in
/-- Extract effective `Module-SIS` rank $\kappa \ge 2$ from an `AssumptionCone`. -/
@[expose] def latticeKappaOfAssumption : AssumptionCone → Nat
  | .moduleSis k _ _ => Nat.max 2 k
  | _                => 2

/-- Statistical/MPC blinding overhead paid by lattice hiding modes. -/
@[expose] def latticeHidingOverhead : LatticeHidingMode → Nat
  | .unblindedRaw       => 0
  | .whiteoutStatHiding => 12
  | .mpcSecretShared    => 18

/-- **First-Class Crypto-Agile Backend Cost Pricing (`priceMetricsForBackend`):**
Prices static `CircuitMetrics` (`committedCells`, `maxDegree`, `lookupPorts`, `bridgeCuts`,
`transcriptSqueezes`) plus dynamic `wcet` across **all 4 `PcsBackendFamily` citizens**:
- `.clearWitness`: zero PCS commitment cost, linear verifier replay;
- `.voleInTheHead`: linear VOLE tag cost per committed cell, zero Merkle trees;
- `.hashCodewordBcs`: codeword cell encoding + sumcheck degree round cost across
  `binPcsCwyz26`, `whirLiftWhir`, and `tensorZoda`;
- `.latticeAjtaiFold`: rank-$\kappa \ge 2$ `Module-SIS` pricing across `akitaWhiteout`
  (statistical blinding), `payPerSupportAjtai` (addition-only sparse one-hot lookup ports),
  and `coLatticeThresholdMpc` (secret-shared threshold MPC proving). -/
@[expose] def priceMetricsForBackend (spec : ProofBackendSpec)
    (cm : CircuitMetrics) (wcet : Nat) : Nat :=
  match spec.family with
  | .clearWitness =>
      wcet + cm.lookupPorts * 2 + cm.bridgeCuts * 2
  | .voleInTheHead =>
      wcet + cm.committedCells * 8 + cm.maxDegree * 2 +
        cm.lookupPorts * 4 + cm.bridgeCuts * 4 + cm.transcriptSqueezes * 4
  | .hashCodewordBcs variety =>
      match variety with
      | .binPcsCwyz26 =>
          wcet + cm.committedCells * 24 + cm.maxDegree * 6 +
            cm.lookupPorts * 8 + cm.bridgeCuts * 6 + cm.transcriptSqueezes * 16
      | .whirLiftWhir =>
          wcet + cm.committedCells * 20 + cm.maxDegree * 8 +
            cm.lookupPorts * 8 + cm.bridgeCuts * 6 + cm.transcriptSqueezes * 14
      | .tensorZoda =>
          wcet + cm.committedCells * 16 + cm.maxDegree * 10 +
            cm.lookupPorts * 6 + cm.bridgeCuts * 6 + cm.transcriptSqueezes * 12
  | .latticeAjtaiFold variety hidingMode =>
      let kappa := latticeKappaOfAssumption spec.assumption
      let blind := latticeHidingOverhead hidingMode
      match variety with
      | .akitaWhiteout =>
          wcet + cm.committedCells * (6 * kappa) + cm.maxDegree * (4 * kappa) +
            cm.lookupPorts * (4 * kappa) + cm.bridgeCuts * 4 + cm.transcriptSqueezes * 10 + blind
      | .payPerSupportAjtai =>
          wcet + cm.committedCells * (5 * kappa) + cm.maxDegree * (3 * kappa) +
            cm.lookupPorts * (2 * kappa) + cm.bridgeCuts * 4 + cm.transcriptSqueezes * 8 + blind
      | .coLatticeThresholdMpc =>
          wcet + cm.committedCells * (8 * kappa) + cm.maxDegree * (4 * kappa) +
            cm.lookupPorts * (3 * kappa) + cm.bridgeCuts * 6 + cm.transcriptSqueezes * 12 + blind

/-- Price any `Aurora.Core.Syntax.Term` under a concrete `ProofBackendSpec`. -/
@[expose] def priceCoreTermForBackend {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (spec : ProofBackendSpec) (t : Term Sig Φ Δ pIn pOut ty sec) : Nat :=
  priceMetricsForBackend spec (costStaticCircuit t) (costDynamicWcet t)

/-- `.clearWitness` incurs zero PCS commitment cost regardless of `committedCells`. -/
theorem priceMetricsForBackend_clear_zero_commit (spec : ProofBackendSpec)
    (hClear : spec.family = .clearWitness) (cm : CircuitMetrics) (wcet cNew : Nat) :
    priceMetricsForBackend spec { cm with committedCells := cNew } wcet =
      priceMetricsForBackend spec cm wcet := by
  unfold priceMetricsForBackend
  rw [hClear]

/-- For rank $\kappa = 2$, `.payPerSupportAjtai` pays strictly less marginal cost per sparse
`lookupPorts` addition than `.hashCodewordBcs .binPcsCwyz26` (`4` vs `8` per lookup port). -/
theorem priceMetricsForBackend_payPerSupport_sparse_lookup_cheaper
    (hidingMode : LatticeHidingMode) (normBound modulusQ cb tb : Nat) (ports : Nat)
    (hPorts : 4 ≤ ports) :
    let specAjtai : ProofBackendSpec :=
      { family := .latticeAjtaiFold .payPerSupportAjtai hidingMode
        assumption := .moduleSis 2 normBound modulusQ
        extractor := .rewindingRomMsis
        challengeBits := cb
        tierRbrBits := tb }
    let specBinPcs : ProofBackendSpec :=
      { family := .hashCodewordBcs .binPcsCwyz26
        assumption := .hashRomQrom 256
        extractor := .straightLineQrom
        challengeBits := cb
        tierRbrBits := tb }
    let cm : CircuitMetrics :=
      { committedCells := 0, maxDegree := 1, lookupPorts := ports,
        bridgeCuts := 0, transcriptSqueezes := 1 }
    priceMetricsForBackend specAjtai cm 0 < priceMetricsForBackend specBinPcs cm 0 := by
  intro specAjtai specBinPcs cm
  cases hidingMode <;>
    simp only [specAjtai, specBinPcs, cm, priceMetricsForBackend, latticeKappaOfAssumption,
      latticeHidingOverhead, Nat.max_self] <;>
    omega

/-- `priceMetricsForBackend` is monotone in `committedCells` for every `ProofBackendSpec`. -/
theorem priceMetricsForBackend_mono_committed (spec : ProofBackendSpec)
    (cm : CircuitMetrics) (wcet c₁ c₂ : Nat) (hLe : c₁ ≤ c₂) :
    priceMetricsForBackend spec { cm with committedCells := c₁ } wcet ≤
      priceMetricsForBackend spec { cm with committedCells := c₂ } wcet := by
  cases hFam : spec.family with
  | clearWitness =>
      simp only [priceMetricsForBackend, hFam]
      exact Nat.le_refl _
  | voleInTheHead =>
      simp only [priceMetricsForBackend, hFam]
      omega
  | hashCodewordBcs v =>
      cases v <;> simp only [priceMetricsForBackend, hFam] <;> omega
  | latticeAjtaiFold v hm =>
      cases v <;> simp only [priceMetricsForBackend, hFam] <;>
        exact Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_right
              (Nat.add_le_add_right
                (Nat.add_le_add_right
                  (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLe) wcet) _) _) _) _) _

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

/-! ## 2. Symmetric 3-Cell `EquivCert3`, Directed `RewriteCert`, & `BackendRewriteCert` -/

/-- Object domain for verified rewrites carrying semantics, witness validation, and 3-tier `CostVector3`. -/
structure RewriteObj : Type 1 where
  ExprTy : Type
  Env    : Type
  Out    : Type
  Wit    : ExprTy → Type
  eval   : ExprTy → Env → Out
  ValidW : (e : ExprTy) → Wit e → Prop
  costOf : ExprTy → CostVector3

/-- Product rewrite domain `O₁ × O₂` for horizontal / parallel congruence composition. -/
@[expose] def prodRewriteObj (O₁ O₂ : RewriteObj) : RewriteObj where
  ExprTy := O₁.ExprTy × O₂.ExprTy
  Env    := O₁.Env × O₂.Env
  Out    := O₁.Out × O₂.Out
  Wit    := fun p => O₁.Wit p.1 × O₂.Wit p.2
  eval   := fun p env => (O₁.eval p.1 env.1, O₂.eval p.2 env.2)
  ValidW := fun p w => O₁.ValidW p.1 w.1 ∧ O₂.ValidW p.2 w.2
  costOf := fun p => CostVector3.add (O₁.costOf p.1) (O₂.costOf p.2)

/-- **Symmetric Equational + Witness + RBR 3-Cell (`Aurora.Rewrite.EquivCert3`):**
Separates **[R1]** semantic equivalence + computable bidirectional witness transport and
**[R2]** two-component RBR accounting from **[R3]** cost ordering:
- `rbrDelta` (`rbrRoundDelta`): additive sequential interactive-round RBR delta (`vcomp` adds);
- `degOut`: tropical parallel stage wire degree (`hcomp` takes `Nat.max`, eliminating $N\times$
  false RBR inflation across $N$ parallel same-stage virtualized wires!).
Non-monotone intermediate `SlottedEgglog` e-graph saturation steps replay soundly in either
direction via `EquivCert3.symm`. -/
structure EquivCert3 (O : RewriteObj) (lhs rhs : O.ExprTy) : Type where
  sem_eq        : ∀ env : O.Env, O.eval lhs env = O.eval rhs env
  pushWit       : O.Wit lhs → O.Wit rhs
  pullWit       : O.Wit rhs → O.Wit lhs
  pushWit_valid : ∀ w, O.ValidW lhs w → O.ValidW rhs (pushWit w)
  pullWit_valid : ∀ w, O.ValidW rhs w → O.ValidW lhs (pullWit w)
  rbrDelta      : RatBound
  degOut        : Nat := 1

/-- Exact single-stage sumcheck RBR error `(degOut - 1) / fieldCard` induced by parallel wire degree `degOut`. -/
@[expose] def stageRbrOfDeg (degOut fieldCard : Nat) (hFieldPos : 0 < fieldCard) : RatBound :=
  ⟨degOut - 1, fieldCard, hFieldPos⟩

namespace EquivCert3

/-- Explicit alias naming `rbrDelta` as the additive sequential interactive-round RBR delta. -/
@[expose] def rbrRoundDelta {O : RewriteObj} {lhs rhs : O.ExprTy}
    (c : EquivCert3 O lhs rhs) : RatBound :=
  c.rbrDelta

/-- Combined RBR bound: additive sequential interactive rounds plus tropical stage wire degree error. -/
@[expose] def totalStageRbr {O : RewriteObj} {lhs rhs : O.ExprTy}
    (c : EquivCert3 O lhs rhs) (fieldCard : Nat) (hFieldPos : 0 < fieldCard) : RatBound :=
  RatBound.add c.rbrDelta (stageRbrOfDeg c.degOut fieldCard hFieldPos)

/-- Reflexive zero-shift identity 3-cell (`degOut = 1`, `rbrDelta = 0`). -/
@[expose] def refl (O : RewriteObj) (e : O.ExprTy) : EquivCert3 O e e where
  sem_eq        := fun _ => rfl
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  degOut        := 1

/-- **Symmetry (`EquivCert3.symm`):**
Reverses an equational/witness 3-cell by swapping `pushWit ↔ pullWit` and
`pushWit_valid ↔ pullWit_valid`, enabling sound bidirectional e-graph equality saturation. -/
@[expose] def symm {O : RewriteObj} {lhs rhs : O.ExprTy}
    (c : EquivCert3 O lhs rhs) : EquivCert3 O rhs lhs where
  sem_eq        := fun env => (c.sem_eq env).symm
  pushWit       := c.pullWit
  pullWit       := c.pushWit
  pushWit_valid := c.pullWit_valid
  pullWit_valid := c.pushWit_valid
  rbrDelta      := c.rbrDelta
  degOut        := c.degOut

/-- **Vertical Composition (`EquivCert3.vcomp`):**
Chains `a ≃ b` and `b ≃ c` with contravariant `pullWit`, additive sequential `rbrDelta`,
and tropical stage `degOut := Nat.max c₁.degOut c₂.degOut`. -/
@[expose] def vcomp {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : EquivCert3 O a b) (c₂ : EquivCert3 O b c) : EquivCert3 O a c where
  sem_eq        := fun env => (c₁.sem_eq env).trans (c₂.sem_eq env)
  pushWit       := fun w => c₂.pushWit (c₁.pushWit w)
  pullWit       := fun w => c₁.pullWit (c₂.pullWit w)
  pushWit_valid := fun w h => c₂.pushWit_valid _ (c₁.pushWit_valid w h)
  pullWit_valid := fun w h => c₁.pullWit_valid _ (c₂.pullWit_valid w h)
  rbrDelta      := RatBound.add c₁.rbrDelta c₂.rbrDelta
  degOut        := Nat.max c₁.degOut c₂.degOut

/-- **Horizontal Composition (`EquivCert3.hcomp`):**
Composes two parallel 3-cells `(a₁ ≃ b₁)` and `(a₂ ≃ b₂)` across `prodRewriteObj O₁ O₂`:
- `degOut := Nat.max c₁.degOut c₂.degOut` (tropical maximum across parallel wires in one stage);
- `rbrDelta := RatBound.add c₁.rbrDelta c₂.rbrDelta` (additive ONLY across independent interactive
  sub-protocols; remains `0` for same-stage wire virtualizations). -/
@[expose] def hcomp {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : EquivCert3 O₁ a₁ b₁) (c₂ : EquivCert3 O₂ a₂ b₂) :
    EquivCert3 (prodRewriteObj O₁ O₂) (a₁, a₂) (b₁, b₂) where
  sem_eq        := fun env => Prod.ext (c₁.sem_eq env.1) (c₂.sem_eq env.2)
  pushWit       := fun w => (c₁.pushWit w.1, c₂.pushWit w.2)
  pullWit       := fun w => (c₁.pullWit w.1, c₂.pullWit w.2)
  pushWit_valid := fun w h => ⟨c₁.pushWit_valid w.1 h.1, c₂.pushWit_valid w.2 h.2⟩
  pullWit_valid := fun w h => ⟨c₁.pullWit_valid w.1 h.1, c₂.pullWit_valid w.2 h.2⟩
  rbrDelta      := RatBound.add c₁.rbrDelta c₂.rbrDelta
  degOut        := Nat.max c₁.degOut c₂.degOut

theorem symm_symm_pushWit {O : RewriteObj} {lhs rhs : O.ExprTy}
    (c : EquivCert3 O lhs rhs) :
    c.symm.symm.pushWit = c.pushWit ∧ c.symm.symm.pullWit = c.pullWit :=
  ⟨rfl, rfl⟩

theorem vcomp_rbrDelta_eq {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : EquivCert3 O a b) (c₂ : EquivCert3 O b c) :
    (vcomp c₁ c₂).rbrDelta = RatBound.add c₁.rbrDelta c₂.rbrDelta :=
  rfl

theorem hcomp_tropical_deg_eq {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : EquivCert3 O₁ a₁ b₁) (c₂ : EquivCert3 O₂ a₂ b₂) :
    (hcomp c₁ c₂).degOut = Nat.max c₁.degOut c₂.degOut :=
  rfl

end EquivCert3

/-- **`Type`-Valued 3-Reading Rewrite Certificate (`Aurora.Rewrite.RewriteCert`):**
Extends `EquivCert3 O lhs rhs` (`[R1]` + `[R2]`) with **[R3]** 3-tier componentwise
$F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ dominance (`costDom`). -/
structure RewriteCert (O : RewriteObj) (lhs rhs : O.ExprTy) : Type extends
    EquivCert3 O lhs rhs where
  costDom : CostLe (O.costOf rhs) (O.costOf lhs)

namespace RewriteCert

/-- Lift an `EquivCert3` into a directed `RewriteCert` given 3-tier cost dominance. -/
@[expose] def ofEquiv {O : RewriteObj} {lhs rhs : O.ExprTy}
    (eqv : EquivCert3 O lhs rhs) (hDom : CostLe (O.costOf rhs) (O.costOf lhs)) :
    RewriteCert O lhs rhs :=
  { eqv with costDom := hDom }

/-- Reflexive zero-shift identity certificate. -/
@[expose] def refl (O : RewriteObj) (e : O.ExprTy) : RewriteCert O e e :=
  ofEquiv (EquivCert3.refl O e) (costLe_refl (O.costOf e))

/-- **Vertical Composition (`RewriteCert.vcomp`):**
Composes `lhs ⇝ mid` and `mid ⇝ rhs`, composing `pushWit`/`pullWit` in opposite directions,
summing `rbrDelta`, and chaining 3-tier `CostVector3` dominance. -/
@[expose] def vcomp {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : RewriteCert O a b) (c₂ : RewriteCert O b c) : RewriteCert O a c :=
  ofEquiv (EquivCert3.vcomp c₁.toEquivCert3 c₂.toEquivCert3) (costLe_trans c₂.costDom c₁.costDom)

/-- Product rewrite domain alias preserving downstream compatibility. -/
@[expose] def prodObj (O₁ O₂ : RewriteObj) : RewriteObj :=
  prodRewriteObj O₁ O₂

/-- **Horizontal Composition (`RewriteCert.hcomp`):**
Composes two independent certificates `(a₁ ⇝ b₁)` and `(a₂ ⇝ b₂)` in parallel across `prodObj O₁ O₂`
with additive `rbrDelta` and monotone 3-tier `costLe_add_mono`. -/
@[expose] def hcomp {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : RewriteCert O₁ a₁ b₁) (c₂ : RewriteCert O₂ a₂ b₂) :
    RewriteCert (prodObj O₁ O₂) (a₁, a₂) (b₁, b₂) :=
  ofEquiv (EquivCert3.hcomp c₁.toEquivCert3 c₂.toEquivCert3) (costLe_add_mono c₁.costDom c₂.costDom)

theorem vcomp_rbrDelta_eq {O : RewriteObj} {a b c : O.ExprTy}
    (c₁ : RewriteCert O a b) (c₂ : RewriteCert O b c) :
    (vcomp c₁ c₂).rbrDelta = RatBound.add c₁.rbrDelta c₂.rbrDelta :=
  rfl

theorem hcomp_rbrDelta_eq {O₁ O₂ : RewriteObj} {a₁ b₁ : O₁.ExprTy} {a₂ b₂ : O₂.ExprTy}
    (c₁ : RewriteCert O₁ a₁ b₁) (c₂ : RewriteCert O₂ a₂ b₂) :
    (hcomp c₁ c₂).rbrDelta = RatBound.add c₁.rbrDelta c₂.rbrDelta :=
  rfl

end RewriteCert

/-- **Backend-Weighted Extraction Certificate (`Aurora.Rewrite.BackendRewriteCert`):**
Pairs an equational/witness 3-cell `EquivCert3 O lhs rhs` with a crypto-agile backend cost
reduction `weightFn spec rhs ≤ weightFn spec lhs`, certifying genuine Pareto trade-offs
(e.g., trading `-1` `committedCells` against `+Δdeg` sumcheck degree) where strict componentwise
`CostLe` does not apply uniformly across all backends. -/
structure BackendRewriteCert (O : RewriteObj) (spec : ProofBackendSpec)
    (weightFn : ProofBackendSpec → O.ExprTy → Nat) (lhs rhs : O.ExprTy) : Type extends
    EquivCert3 O lhs rhs where
  backendCostLe : weightFn spec rhs ≤ weightFn spec lhs

namespace BackendRewriteCert

@[expose] def ofEquiv {O : RewriteObj} {spec : ProofBackendSpec}
    {weightFn : ProofBackendSpec → O.ExprTy → Nat} {lhs rhs : O.ExprTy}
    (eqv : EquivCert3 O lhs rhs) (hLe : weightFn spec rhs ≤ weightFn spec lhs) :
    BackendRewriteCert O spec weightFn lhs rhs :=
  { eqv with backendCostLe := hLe }

@[expose] def refl (O : RewriteObj) (spec : ProofBackendSpec)
    (weightFn : ProofBackendSpec → O.ExprTy → Nat) (e : O.ExprTy) :
    BackendRewriteCert O spec weightFn e e :=
  ofEquiv (EquivCert3.refl O e) (Nat.le_refl _)

@[expose] def vcomp {O : RewriteObj} {spec : ProofBackendSpec}
    {weightFn : ProofBackendSpec → O.ExprTy → Nat} {a b c : O.ExprTy}
    (c₁ : BackendRewriteCert O spec weightFn a b)
    (c₂ : BackendRewriteCert O spec weightFn b c) :
    BackendRewriteCert O spec weightFn a c :=
  ofEquiv (EquivCert3.vcomp c₁.toEquivCert3 c₂.toEquivCert3)
    (Nat.le_trans c₂.backendCostLe c₁.backendCostLe)

end BackendRewriteCert

/-! ### 2.1 Genuine $\downarrow^+ \to \uparrow^-$ Trade-Off on Real `Aurora.Core.Syntax.Term` Expressions -/

/-- Extract the optional returned value from a `StepOutcome` (projecting past commitment-transcript
layout differences when comparing $\downarrow^+$ vs $\uparrow^-$ presentation choices). -/
@[expose] def outcomeVal {α : Type} : StepOutcome α → Option α
  | .ok v _      => some v
  | .trapped _ _ => none

/-- `RewriteObj` over real `Aurora.Core.Syntax.Term` expressions using `termCostVector3` directly. -/
@[expose] def coreTermValObj (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (Δ : List (BindEntry Sig)) (pIn pOut : Nat) (ty : Ty Sig) (sec : SecrecyLabel) : RewriteObj where
  ExprTy := Term Sig Φ Δ pIn pOut ty sec
  Env    := PhiEnv Φ × DeltaEnv Δ × MachineState
  Out    := Option ty.denote
  Wit    := fun _ => PhiEnv Φ × DeltaEnv Δ
  eval   := fun t env => outcomeVal (evalSem env.1 env.2.1 env.2.2 t).1
  ValidW := fun _ _ => True
  costOf := termCostVector3

/-- Source `Term` ($\downarrow^+$ committed cell): commits `x * y` into `1` committed cell
(`committedCells = 1`, `maxDegree = 2`, `wcet = 3`) and squares the committed cell (`(x*y)*(x*y)`). -/
@[expose] def coreTermCutSlideLhs (Sig : AlgSig) (r : Sig.Regime) (p : Nat) :
    Term Sig [(.alg r, .pub), (.alg r, .pub)] [] p p (.alg r) .pub :=
  let xE : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.alg r) .pub := .phiVar (.here rfl) .nil
  let yE : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.alg r) .pub := .phiVar (.there (.here rfl)) .nil
  let xy : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.alg r) .pub := .algBin .mul .nil xE yE
  .shiftCommit .localProver 0 .omega ⟨by decide, by decide⟩ .nil xy
    (.ret (Nat.le_refl p)
      (.algBin .mul
        (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) .nil)
        (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))
        (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))))

/-- Target `Term` ($\uparrow^-$ virtual wire): eliminates the intermediate committed cell into a
degree-4 virtual wire (`committedCells = 0`, `maxDegree = 4`, `wcet = 1`), computing the exact
same algebraic value `(x * y) * (x * y)`. -/
@[expose] def coreTermCutSlideRhs (Sig : AlgSig) (r : Sig.Regime) (p : Nat) :
    Term Sig [(.alg r, .pub), (.alg r, .pub)] [] p p (.alg r) .pub :=
  let xE : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.alg r) .pub := .phiVar (.here rfl) .nil
  let yE : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.alg r) .pub := .phiVar (.there (.here rfl)) .nil
  let vXY : Expr Sig [(.alg r, .pub), (.alg r, .pub)] [] (.upNeg r) .pub :=
    .virtMul .nil (.virtLift 1 xE) (.virtLift 1 yE)
  .ret (Nat.le_refl p) (.forceVirt (.virtMul .nil vXY vXY))

/-- Exact static metric trade-off: `coreTermCutSlideLhs ⇝ coreTermCutSlideRhs` trades
`-1` `committedCells` (`1 → 0`) against `+2` `maxDegree` (`2 → 4`). -/
theorem coreTermCutSlide_metrics_tradeoff (Sig : AlgSig) (r : Sig.Regime) (p : Nat) :
    (costStaticCircuit (coreTermCutSlideLhs Sig r p)).committedCells = 1 ∧
    (costStaticCircuit (coreTermCutSlideLhs Sig r p)).maxDegree = 2 ∧
    (costStaticCircuit (coreTermCutSlideRhs Sig r p)).committedCells = 0 ∧
    (costStaticCircuit (coreTermCutSlideRhs Sig r p)).maxDegree = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Backend-Weighted $\downarrow^+ \to \uparrow^-$ Cut-Slide Certificate on Real `Term`s
(`coreTerm_cutSlide_tradeoff_backendCert`):**
Under `.hashCodewordBcs .binPcsCwyz26`, virtualizing the intermediate cell drops backend cost from
`39` to `25` while recording `0` extra interactive rounds (`rbrDelta = 0`) and stage wire degree
`degOut = 4` (stage RBR `(4 - 1) / |𝔽|`). -/
@[expose] def coreTerm_cutSlide_tradeoff_backendCert (Sig : AlgSig) (r : Sig.Regime) (p : Nat)
    (cb tb : Nat) :
    let spec : ProofBackendSpec :=
      { family := .hashCodewordBcs .binPcsCwyz26
        assumption := .hashRomQrom 256
        extractor := .straightLineQrom
        challengeBits := cb
        tierRbrBits := tb }
    BackendRewriteCert (coreTermValObj Sig [(.alg r, .pub), (.alg r, .pub)] [] p p (.alg r) .pub)
      spec priceCoreTermForBackend
      (coreTermCutSlideLhs Sig r p) (coreTermCutSlideRhs Sig r p) where
  sem_eq        := fun _ => rfl
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  degOut        := 4
  backendCostLe := by
    change 25 ≤ 39
    decide

/-- **Genuine Pareto Backend Separation (`coreTerm_cutSlide_akita_prefers_committed`):**
On the exact same pair `(coreTermCutSlideLhs, coreTermCutSlideRhs)`, a rank-2
`.latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding` backend prices the committed $\downarrow^+$
form strictly cheaper (`43 < 45`) than the degree-4 $\uparrow^-$ virtual wire — proving why
`EquivCert3` must remain symmetric and decoupled from backend-specific extraction. -/
theorem coreTerm_cutSlide_akita_prefers_committed (Sig : AlgSig) (r : Sig.Regime) (p : Nat)
    (normBound modulusQ cb tb : Nat) :
    let specAkita : ProofBackendSpec :=
      { family := .latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding
        assumption := .moduleSis 2 normBound modulusQ
        extractor := .rewindingRomMsis
        challengeBits := cb
        tierRbrBits := tb }
    priceCoreTermForBackend specAkita (coreTermCutSlideLhs Sig r p) <
      priceCoreTermForBackend specAkita (coreTermCutSlideRhs Sig r p) := by
  intro specAkita
  change 43 < 45
  decide

/-! ### 2.2 $\downarrow^+ \leftrightarrow \uparrow^-$ Polarized Cut-Slide RBR Shift Certificate -/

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
in the same sumcheck stage adds `0` sequential interactive rounds (`rbrDelta = 0`) and sets
tropical stage degree `degOut := Nat.max 1 d` (giving stage RBR `(d - 1) / fieldCard` without
$N\times$ parallel inflation) while strictly reducing `CostVector3` across all three tiers. -/
@[expose] def cutSlide_downPos_to_upNeg_cert {R : Type}
    (v : R) (d : Nat) :
    RewriteCert (polarizedWireObj R) (.downPosCell v) (.upNegVirt v d) where
  sem_eq        := fun _ => rfl
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  degOut        := Nat.max 1 d
  costDom       := by
    dsimp only [polarizedWireObj, polarizedWireCost, CostLe]
    exact ⟨Nat.le_succ 1, Nat.zero_le 2, by decide⟩

/-- Trivial unit object serving as the base of $N$-way horizontal `hcomp` products. -/
@[expose] def unitRewriteObj : RewriteObj where
  ExprTy := Unit
  Env    := Unit
  Out    := Unit
  Wit    := fun _ => Unit
  eval   := fun _ _ => ()
  ValidW := fun _ _ => True
  costOf := fun _ => CostVector3.zero

/-- $N$-fold parallel product rewrite domain `O^n` constructed via `prodRewriteObj`. -/
@[expose] def prodPowObj (O : RewriteObj) : Nat → RewriteObj
  | 0     => unitRewriteObj
  | n + 1 => prodRewriteObj O (prodPowObj O n)

/-- Pack `n` expressions `Fin n → O.ExprTy` into `prodPowObj O n`. -/
@[expose] def packPowExpr {O : RewriteObj} : {n : Nat} → (Fin n → O.ExprTy) → (prodPowObj O n).ExprTy
  | 0, _     => ()
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩, packPowExpr (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Iterated $N$-way parallel horizontal composition using `RewriteCert.hcomp`. -/
@[expose] def hcompParallelPow {O : RewriteObj} :
    {n : Nat} → {lhs rhs : Fin n → O.ExprTy} →
    ((i : Fin n) → RewriteCert O (lhs i) (rhs i)) →
    RewriteCert (prodPowObj O n) (packPowExpr lhs) (packPowExpr rhs)
  | 0, _, _, _ => RewriteCert.refl unitRewriteObj ()
  | _ + 1, _, _, certs =>
      RewriteCert.hcomp
        (certs ⟨0, Nat.zero_lt_succ _⟩)
        (hcompParallelPow (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- **Tropical Parallel Stage RBR Non-Inflation Theorem (`hcomp_parallel_degree_tropical_no_inflation`):**
Virtualizing `n` parallel wires (e.g., `n = 10,000`) of individual degree `≤ D` (`1 ≤ D`) in
one sumcheck stage via `hcompParallelPow` (iterated `RewriteCert.hcomp`) keeps:
- `degOut ≤ D` (completely independent of `n`!),
- `rbrRoundDelta.num = 0` (`0` extra interactive rounds),
- `stageRbrOfDeg degOut fieldCard ≤ (D - 1) / fieldCard`, and
- `totalStageRbr fieldCard ≤ (D - 1) / fieldCard` — eliminating $N\times$ false RBR inflation! -/
theorem hcomp_parallel_degree_tropical_no_inflation {O : RewriteObj}
    (D fieldCard : Nat) (hDPos : 1 ≤ D) (hFieldPos : 0 < fieldCard) :
    (n : Nat) → {lhs rhs : Fin n → O.ExprTy} →
    (certs : (i : Fin n) → RewriteCert O (lhs i) (rhs i)) →
    (∀ i, (certs i).degOut ≤ D) →
    (∀ i, (certs i).rbrRoundDelta.num = 0) →
    let combined := hcompParallelPow certs
    combined.degOut ≤ D ∧
    combined.rbrRoundDelta.num = 0 ∧
    RatBound.le (stageRbrOfDeg combined.degOut fieldCard hFieldPos) ⟨D - 1, fieldCard, hFieldPos⟩ ∧
    RatBound.le (combined.toEquivCert3.totalStageRbr fieldCard hFieldPos) ⟨D - 1, fieldCard, hFieldPos⟩
  | 0, _, _, _, _, _ => by
      dsimp only [hcompParallelPow, RewriteCert.refl, RewriteCert.ofEquiv, EquivCert3.refl,
        EquivCert3.rbrRoundDelta, EquivCert3.totalStageRbr, stageRbrOfDeg, RatBound.add,
        RatBound.crossTerm, RatBound.zero, RatBound.le]
      refine ⟨hDPos, rfl, ?_, ?_⟩
      · simp only [Nat.sub_self, Nat.zero_mul]
        exact Nat.zero_le _
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        exact Nat.zero_le _
  | n + 1, _, _, certs, hDegs, hZeroRbr => by
      have hHeadDeg : (certs ⟨0, Nat.zero_lt_succ n⟩).degOut ≤ D := hDegs ⟨0, Nat.zero_lt_succ n⟩
      have hHeadZero : (certs ⟨0, Nat.zero_lt_succ n⟩).rbrRoundDelta.num = 0 :=
        hZeroRbr ⟨0, Nat.zero_lt_succ n⟩
      have ih := hcomp_parallel_degree_tropical_no_inflation D fieldCard hDPos hFieldPos n
        (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hDegs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hZeroRbr ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      obtain ⟨hTailDeg, hTailZero, _, _⟩ := ih
      have hDegLe : Nat.max (certs ⟨0, Nat.zero_lt_succ n⟩).degOut
          (hcompParallelPow (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).degOut ≤ D :=
        Nat.max_le.mpr ⟨hHeadDeg, hTailDeg⟩
      have hNumZero :
          (RatBound.add (certs ⟨0, Nat.zero_lt_succ n⟩).rbrDelta
            (hcompParallelPow (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).rbrDelta).num = 0 := by
        dsimp only [RatBound.add, RatBound.crossTerm, EquivCert3.rbrRoundDelta] at hHeadZero hTailZero ⊢
        rw [hHeadZero, hTailZero]
        simp
      refine ⟨hDegLe, hNumZero, ?_, ?_⟩
      · dsimp only [hcompParallelPow, RewriteCert.hcomp, RewriteCert.ofEquiv, EquivCert3.hcomp,
          stageRbrOfDeg, RatBound.le]
        exact Nat.mul_le_mul_right fieldCard (Nat.sub_le_sub_right hDegLe 1)
      · dsimp only [hcompParallelPow, RewriteCert.hcomp, RewriteCert.ofEquiv, EquivCert3.hcomp,
          EquivCert3.totalStageRbr, stageRbrOfDeg, RatBound.add, RatBound.crossTerm, RatBound.le]
        dsimp only [RatBound.add, RatBound.crossTerm] at hNumZero
        rw [hNumZero, Nat.zero_mul, Nat.zero_add]
        let a := Nat.max (certs ⟨0, Nat.zero_lt_succ n⟩).degOut
          (hcompParallelPow (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).degOut - 1
        let c := (certs ⟨0, Nat.zero_lt_succ n⟩).rbrDelta.den *
          (hcompParallelPow (fun i => certs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).rbrDelta.den
        change a * c * fieldCard ≤ (D - 1) * (c * fieldCard)
        rw [Nat.mul_assoc a c fieldCard]
        exact Nat.mul_le_mul_right (c * fieldCard) (Nat.sub_le_sub_right hDegLe 1)

/-- Concrete `10,000`-wire parallel non-inflation witness: virtualizing `10,000` parallel
degree-3 wires in one stage retains exact stage degree `≤ 3` and RBR error `≤ 2 / 2^64`
(zero `10,000×` inflation!). -/
theorem hcomp_10000_parallel_wires_no_inflation (vs : Fin 10000 → GF2_64) :
    let certs := fun i : Fin 10000 => cutSlide_downPos_to_upNeg_cert (vs i) 3
    let combined := hcompParallelPow certs
    combined.degOut ≤ 3 ∧
    RatBound.le (combined.toEquivCert3.totalStageRbr (2 ^ 64) (by decide))
      ⟨2, 2 ^ 64, by decide⟩ := by
  have h := hcomp_parallel_degree_tropical_no_inflation 3 (2 ^ 64) (by decide) (by decide) 10000
    (fun i : Fin 10000 => cutSlide_downPos_to_upNeg_cert (vs i) 3)
    (fun _ => Nat.le_refl 3) (fun _ => rfl)
  exact ⟨h.1, h.2.2.2⟩

/-! ## 3. Concrete Verified Rules: `eq`-Hoisting, `Aff_M`, Non-Identity Witness Elimination, & Sponge Coalescing -/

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

/-! ### 3.3 Rule 3: Non-Identity Witness-Eliminating Auxiliary Product (`elimAuxProduct_cert`) -/

/-- Circuit form toggling between an auxiliary committed product cell (`withAux`, witness
`(x, y, aux) : R × R × R` constrained by `aux = x * y ∧ aux + bias = target`) and an inline
eliminated form (`eliminated`, witness `(x, y) : R × R` constrained by `x * y + bias = target`). -/
inductive AuxProductForm (R : Type) where
  | withAux    (bias target : R)
  | eliminated (bias target : R)
  deriving DecidableEq, Repr

@[expose] def auxProductWit (R : Type) : AuxProductForm R → Type
  | .withAux _ _    => R × R × R
  | .eliminated _ _ => R × R

@[expose] def evalAuxProduct {R : Type} (C : CommRingModel R) (env : R × R) : AuxProductForm R → R
  | .withAux bias _    => C.add (C.mul env.1 env.2) bias
  | .eliminated bias _ => C.add (C.mul env.1 env.2) bias

@[expose] def validAuxProductWit {R : Type} (C : CommRingModel R) :
    (e : AuxProductForm R) → auxProductWit R e → Prop
  | .withAux bias target, (x, y, aux) => aux = C.mul x y ∧ C.add aux bias = target
  | .eliminated bias target, (x, y)   => C.add (C.mul x y) bias = target

@[expose] def costAuxProductForm {R : Type} : AuxProductForm R → CostVector3
  | .withAux _ _    => { clearOps := 2, theoryOps := 2, implCycles := 12 }
  | .eliminated _ _ => { clearOps := 1, theoryOps := 1, implCycles := 4 }

@[expose] def auxProductObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := AuxProductForm R
  Env    := R × R
  Out    := R
  Wit    := auxProductWit R
  eval   := fun e env => evalAuxProduct C env e
  ValidW := validAuxProductWit C
  costOf := costAuxProductForm

/-- **Non-Identity Witness-Eliminating Certificate (`elimAuxProduct_cert`):**
Eliminates an intermediate committed product witness `aux` (`R × R × R ⇄ R × R`):
- `pushWit (x, y, _) := (x, y)` projects away the redundant committed cell;
- `pullWit (x, y) := (x, y, C.mul x y)` reconstructs the valid intermediate witness `aux = x * y`
  on extraction, proving `pullWit_valid` genuinely via `C.mul x y = C.mul x y`. -/
@[expose] def elimAuxProduct_cert {R : Type} (C : CommRingModel R) (bias target : R) :
    RewriteCert (auxProductObj C) (.withAux bias target) (.eliminated bias target) where
  sem_eq        := fun _ => rfl
  pushWit       := fun w => (w.1, w.2.1)
  pullWit       := fun w => (w.1, w.2, C.mul w.1 w.2)
  pushWit_valid := fun w h => by
    rcases w with ⟨x, y, aux⟩
    dsimp only [auxProductObj, validAuxProductWit] at h ⊢
    rw [← h.1]
    exact h.2
  pullWit_valid := fun w h => by
    rcases w with ⟨x, y⟩
    dsimp only [auxProductObj, validAuxProductWit] at h ⊢
    exact ⟨rfl, h⟩
  rbrDelta      := RatBound.zero
  costDom       := by
    dsimp only [auxProductObj, costAuxProductForm, CostLe]
    exact ⟨Nat.le_succ 1, Nat.le_succ 1, by decide⟩

/-- Round-trip witness projection law: `pushWit (pullWit (x, y)) = (x, y)` and `pullWit` always
satisfies the eliminated intermediate product equation `aux = C.mul x y`. -/
theorem elimAuxProduct_witness_roundtrip {R : Type} (C : CommRingModel R)
    (bias target x y : R) :
    let cert := elimAuxProduct_cert C bias target
    cert.pushWit (cert.pullWit (x, y)) = (x, y) ∧
    (cert.pullWit (x, y)).2.2 = C.mul x y :=
  ⟨rfl, rfl⟩

/-! ### 3.4 Rule 4: Rate-Accurate Adjacent Sponge-Absorb Coalescing -/

/-- Sequence of duplex sponge-absorb chunks over a sponge of word rate `rate`. -/
structure SpongePlan where
  rate   : Nat
  chunks : List (List UInt64)
  deriving DecidableEq, Repr

/-- Exact flattened word stream absorbed into the duplex sponge. -/
@[expose] def spongeWordStream : List (List UInt64) → List UInt64
  | [] => []
  | c :: rest => c ++ spongeWordStream rest

/-- **Sponge-Absorb Coalescing Word-Stream Equivalence (`spongeCoalesce_eq`):**
Merging two adjacent chunks `(c₁, c₂)` into `c₁ ++ c₂` preserves the absorbed transcript word-for-word. -/
theorem spongeCoalesce_eq (c₁ c₂ : List UInt64) (rest : List (List UInt64)) :
    spongeWordStream (c₁ :: c₂ :: rest) = spongeWordStream ((c₁ ++ c₂) :: rest) := by
  simp only [spongeWordStream, List.append_assoc]

/-- Exact duplex permutation count for one absorbed chunk of length `c.length` at sponge `rate`:
`0` for an empty chunk, and `⌈c.length / rate⌉` (`natDivCeil c.length rate`) for non-empty chunks. -/
@[expose] def chunkPermCount (rate : Nat) (c : List UInt64) : Nat :=
  if c.isEmpty then 0 else natDivCeil c.length rate

/-- Total rate-segmented duplex sponge permutations across a chunk schedule. -/
@[expose] def spongePermCount (rate : Nat) : List (List UInt64) → Nat
  | [] => 0
  | c :: rest => chunkPermCount rate c + spongePermCount rate rest

private theorem natDivCeil_eq_one_of_pos_le {a r : Nat}
    (ha : 0 < a) (hr : 0 < r) (hLe : a ≤ r) :
    natDivCeil a r = 1 := by
  unfold natDivCeil
  have hNe : (r == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hr)
  rw [hNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hLo : r ≤ a + r - 1 := by omega
  have hHi : a + r - 1 < r + r := by omega
  have hDecomp : a + r - 1 = (a + r - 1 - r) + r * 1 := by omega
  have hRemLt : a + r - 1 - r < r := by omega
  rw [hDecomp, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hRemLt, Nat.zero_add]

private theorem chunkPermCount_eq_one {rate : Nat} {c : List UInt64}
    (hRate : 0 < rate) (hNE : 0 < c.length) (hLe : c.length ≤ rate) :
    chunkPermCount rate c = 1 := by
  unfold chunkPermCount
  cases c with
  | nil => cases hNE
  | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact natDivCeil_eq_one_of_pos_le hNE hRate hLe

@[expose] def costSpongePlan (p : SpongePlan) : CostVector3 :=
  let perms := spongePermCount p.rate p.chunks
  { clearOps   := perms
    theoryOps  := perms
    implCycles := perms * 24 }

@[expose] def spongePlanObj : RewriteObj where
  ExprTy := SpongePlan
  Env    := Unit
  Out    := List UInt64
  Wit    := fun _ => Unit
  eval   := fun p _ => spongeWordStream p.chunks
  ValidW := fun _ _ => True
  costOf := costSpongePlan

/-- **Strict Permutation Drop Theorem (`spongeCoalesce_strict_perm_drop`):**
Under `0 < rate`, non-empty chunks `c₁, c₂`, and `c₁.length + c₂.length ≤ rate`, coalescing
`c₁ :: c₂ :: rest` into `(c₁ ++ c₂) :: rest` genuinely cuts rate-segmented permutations from
`2 + tail` strictly down to `1 + tail` (`1 < 2`). -/
theorem spongeCoalesce_strict_perm_drop (rate : Nat) (c₁ c₂ : List UInt64)
    (rest : List (List UInt64))
    (hRate : 0 < rate) (hNE1 : 0 < c₁.length) (hNE2 : 0 < c₂.length)
    (hFits : c₁.length + c₂.length ≤ rate) :
    spongePermCount rate ((c₁ ++ c₂) :: rest) + 1 =
      spongePermCount rate (c₁ :: c₂ :: rest) ∧
    spongePermCount rate ((c₁ ++ c₂) :: rest) <
      spongePermCount rate (c₁ :: c₂ :: rest) := by
  have hLe1 : c₁.length ≤ rate := Nat.le_trans (Nat.le_add_right _ _) hFits
  have hLe2 : c₂.length ≤ rate := Nat.le_trans (Nat.le_add_left _ _) hFits
  have hNE12 : 0 < (c₁ ++ c₂).length := by
    rw [List.length_append]
    omega
  have hLe12 : (c₁ ++ c₂).length ≤ rate := by
    rw [List.length_append]
    exact hFits
  have hp1 := chunkPermCount_eq_one hRate hNE1 hLe1
  have hp2 := chunkPermCount_eq_one hRate hNE2 hLe2
  have hp12 := chunkPermCount_eq_one hRate hNE12 hLe12
  simp only [spongePermCount, hp1, hp2, hp12]
  omega

/-- **Verified Rate-Accurate Adjacent Sponge-Absorb Coalescing Certificate (`spongeCoalesce_cert`):**
Genuinely uses `hRate : 0 < rate`, `hNE1 : 0 < c₁.length`, `hNE2 : 0 < c₂.length`, and
`hFits : c₁.length + c₂.length ≤ rate` to drop duplex permutations by `1` at `0` RBR delta. -/
@[expose] def spongeCoalesce_cert (rate : Nat) (c₁ c₂ : List UInt64)
    (rest : List (List UInt64))
    (hRate : 0 < rate) (hNE1 : 0 < c₁.length) (hNE2 : 0 < c₂.length)
    (hFits : c₁.length + c₂.length ≤ rate) :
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
    have hLt := (spongeCoalesce_strict_perm_drop rate c₁ c₂ rest hRate hNE1 hNE2 hFits).2
    have hLe : spongePermCount rate ((c₁ ++ c₂) :: rest) ≤
        spongePermCount rate (c₁ :: c₂ :: rest) := Nat.le_of_lt hLt
    unfold spongePlanObj costSpongePlan CostLe
    exact ⟨hLe, hLe, Nat.mul_le_mul_right 24 hLe⟩

/-! ## 4. `turchin`-Style `LoopRelationCert` & `symRun_subst` Bounded Loop Folding -/

@[expose] section
/-- First-order symbolic ring expressions for `turchin`-style driving & loop generalization. -/
inductive SymExpr (R : Type) where
  | var   (idx : Nat)
  | const (v : R)
  | add   (a b : SymExpr R)
  | mul   (a b : SymExpr R)
  deriving DecidableEq

end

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

theorem iterLoop_step_first {S : Type} (step : S → S) (n : Nat) (s : S) :
    iterLoop step n (step s) = iterLoop step (n + 1) s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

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

/-! ## 5. Closed 0-Binder Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Closed inhabitedness witness for `CostLe`. -/
theorem rewrite_costLe_witnessed :
    CostLe CostVector3.zero CostVector3.zero :=
  costLe_refl CostVector3.zero

/-- Closed 0-binder inhabitedness witness establishing every `Prop` predicate assumed as a
premise in `Aurora.Rewrite.Cert` (`RewriteObj.ValidW`, `LoopRelationCert.Inv`, `CostLe`,
`validAuxProductWit`). -/
theorem rewrite_predicates_witnessed :
    RewriteObj.ValidW (auxProductObj intRingModel) (.withAux 1 7) (2, 3, 6) ∧
    validAuxProductWit intRingModel (.eliminated 1 7) (2, 3) ∧
    LoopRelationCert.Inv (affAccumLoopCert intRingModel 3) 2 10 16 ∧
    CostLe CostVector3.zero CostVector3.zero :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, costLe_refl CostVector3.zero⟩

end Aurora.Rewrite

end
