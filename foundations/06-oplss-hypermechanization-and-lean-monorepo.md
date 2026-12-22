# 06 — OPLSS Hypermechanization & The Sovereign Lean 4.37.1 Monorepo

**Scope.** This chapter distinguishes the executable and soundness projects, explains the hosted proof tools and identifies which parts of the metatheory are still written by hand.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [03 — Staging & `Aff_M(Cell)`](03-staging-nbe-and-supercompile.md) · [04 — Polygraphs and tape replay](04-arrows-refinement-and-judges.md) · [05 — UC, Agility & `RatchetGate`](05-uc-agility-evolution-and-open-world.md) · [Archaeology 10 — Anti-Collage Audit](../archaeology/10-anti-collage-and-generalization-audit.md) · [Archaeology 11 — `AuroraSOGAT` & STC](../archaeology/11-sogats-stc-and-declarative-metatheory.md) · [Archaeology 12 — `AuroraProb` & `AuroraOwl`](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md) · [Archaeology 13 — `AuroraChoreo` & EPP](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md) · [Archaeology 14 — `AuroraLithium`, `AuroraDimSum` & `SlottedEgglog`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water & External Reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Lean projects and axiom policy

Aurora uses [Lean `v4.37.1`](../lean-toolchain) under the [GNU AGPL-3.0](../LICENSE). The executable library and the Mathlib development have separate dependency roots.

### 1.1 What `aurora-lint` checks

[NoScar](../Aurora/Gate/NoScar.lean) records policy. [`Aurora.LintMain`](../Aurora/LintMain.lean) loads the compiled environment, including private declarations. The whole-project run imports `Aurora`, `Aul4`, `Aurora.Core.CostModel` and `Aurora.Gate.NoScar` and checks on-disk coverage. The driver distinguishes library code from the auditor, executable entry points, test generators, hosted elaboration and tactic modules. See the [checks](../Aurora/LintMain/Checks.lean) for the implemented predicates and manifest.

| Invocation | Scope |
|---|---|
| `aurora-lint` | Checks computability of executable definitions, rejects unapproved axioms, `sorryAx` and compiler-trust hooks, checks theorem shape and looks for fixtures for recognized premise predicates. Ordinary theorem dependencies may include `propext`, `Quot.sound` and `Classical.choice`. |
| `aurora-lint --strict-telescopes` | Put this flag first. For multiple recognized premises require one closed declaration at a shared instantiation. This syntactic test leaves semantic feasibility of arbitrary hypotheses to the author. |
| `aurora-lint --modules M ...` | Inspect the selected import closure. Whole-project orphan coverage requires the full run. |
| `aurora-lint --no-choice M ...` | Also reject transitive choice for selected exports. Use `--no-choice --namespace N M ...` to narrow the export selection. |

The executable manifest separately checks `evalSem`, `stageToCoreTerm`, `checkConvTape`, `verifyAurmBundle` and `evalBoxedSubNet` for transitive choice, including types and erased proofs. Keep imports of Lean metaprogramming APIs in dedicated targets.

### 1.2 Separate projects and targets

The [root Lake file](../lakefile.lean) builds the Mathlib-free core. `AuroraSurface` hosts elaboration and examples. `AuroraSymWp` hosts the tactics and their [client proofs](../Aurora/Tactic/SymWpClients.lean). The [soundness project](../soundness/lakefile.lean) depends on the root and Mathlib `v4.37.1`. Its library is `AuroraSoundness` and its environment auditor is `soundness-check`. A successful check in one project does not certify the other. [External reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) requires a theorem connecting the imported result to its Aurora consumer.

---

## 2. Mechanization today and research targets

### 2.1 Hosted syntax and scoped induction

[`aurora%`](../docs/SURFACE.md) elaborates a supported program to an intrinsic term. Lean checks the produced expression. [ScopedFoldEngine](../Aurora/Core/ScopedFoldEngine.lean) takes explicit `ScopedInterp` and `ScopedTransfer` data. `ScopedFusion.fundamental` lifts local laws through typed syntax, with clients for renaming and framing. [SpatialVCGen](../Aurora/Core/SpatialVCGen.lean) applies spatial rules to IPC success, interruption and stale generations.

[`AuroraSOGAT`](../archaeology/11-sogats-stc-and-declarative-metatheory.md) proposes deriving signatures, substitution, displayed models and induction from one declaration. Strict substitution, three sconing constructions, a four-sort elaborator and the projected compression in proof size remain research goals. The [semantics-first criterion](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) is agreement with an operational client.

### 2.2 Probabilistic reasoning

[Finite probability](../Aurora/Prob/FinProb.lean) and [presentation squares](../Aurora/Proof/PresSquares.lean) supply reusable constructions. The [probabilistic logic program](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md) aims to derive independence and game transformations from resource splits. Each protocol still owes its event and distribution hypotheses.

### 2.3 Projection

[Endpoint projection](../Aurora/Choreo/EppAndOfflineCut.lean) preserves joint execution with the same data and challenge supply. [Scalar graph projection](../Aurora/Surface/OpticVerifier.lean) gives conditional forward/reverse duality. Automatic synthesis of a bound receiver and full source agreement for the graph are separate obligations.

### 2.4 Program proofs and rewriting

[`checkProg_sound`](../Aurora/Lithium/ProgRefine.lean) derives a framed triple about `evalSem` of the elaborated program, by [symbolic execution](../Aurora/Lithium/SymExec.lean). [Slotted replay](../Aurora/Rewrite/SlottedEGraph.lean) checks equality steps, while [cut optimization](04-arrows-refinement-and-judges.md) compares feasible masks. The [zero-script plan](../archaeology/14-lithium-dimsum-egglog-systems-automation.md) still requires automatic generation and discharge across these interfaces. See the [tactic playbook](../docs/LEAN_437_SYMM_PLAYBOOK.md) for the current proof workflow.
