module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ArenaJudge
public import Aurora.Core.JudgeSpec.Upgrade
public import Aurora.Core.JudgeSpec.Authority
public import Aurora.Core.JudgeSpec.Accounting
public import Aurora.Core.JudgeSpec.ConvModel

/-!
# `Aurora.Core.JudgeSpec` — Complete `JudgeSpec` Registry, Arena `ConvDag` + Congruence, & Semantic `DerivDag`

Mechanizes search-free conversion DAGs, schematic derivation DAGs, and reflective trust accounting
with explicit semantics and execution assumptions.

1. **Execution Trust Lattice (`ExecModel`) & Complete `JudgeSpec`**:
   Every `JudgeSpec` bundles `sound`, `mono_budget`, `mono_trust`, `bindsClaim` (witnessing
   one claim-sensitive pair), `inhabited_good` (non-empty fragment), and `planted_bad`
   (live refusal path).

2. **Environment-Owned Sealing (`GlobalEnv`) & Arena-Backed `ConvDag` With Congruence**:
   - `GlobalEnv := Nat → Option (ABT × Bool)` owns `isSealed` in `.2`, **never** trusting call-site
     `sym.isSealed` on AST nodes (`deltaUnfold_ignores_callsite_seal_spoof`);
   - `ConvStep` indexes terms over `Aurora.Proof.PresSquares.CamArena` handles `Nat` AND includes
     `.congKids (op : KernelOp) (childSteps : List Nat)` supporting full congruence under `ABT.node`
     across all 15 `KernelOp`s (`checkConvDag_sound`, `checkConvDag_mono_budget`, `convDagJudgeSpec`).

3. **Semantically Grounded `DerivDag` (`SoundRules`, `checkDerivDag_sound`, `lob_cost_necessary`)**:
   - `checkDerivDag_sound` is parameterized over an arbitrary ground semantic truth predicate
     `Sem : GroundTerm → Prop` and a rule-soundness hypothesis `SoundRules Sem rules maxTrust`,
     proving genuine semantic truth `Sem concl` (not mere syntactic derivability);
   - The tree example `lob_cost_necessary` concerns a budget boundary.
     `CapJudgeGate.succession_sound` binds a write to the checked claim and
     preserves both caps. The arena instance charges each instruction and
     its Löb weight. A declared executor still needs a reliable execution.
-/

public section
