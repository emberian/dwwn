# 01 — Multi-region books, ZkAurora and upgrade authority

**Scope.** A book can validate an execution trace, run generated constraints or justify installation under a trust policy. The evidence needed increases at each step.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Arrows & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Proof Machine 04: Receivers & Recursion](../proof-machine/04-receivers-recursion-and-chains.md) · [02 — Five-Primitive Kernel, `Umem` & Resumptions](02-umem-sel4rt-and-resumptions.md) · [Archaeology 16 — Semantics-First Architecture](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Which program is running?

The [ZkBook entry point](../Aurora/Lithium/ZkBook.lean) imports the installation path. A region template describes a family of tests. Each active region contributes generated arithmetic rows, a typed `Term` and a specialized CSR evaluation. [`planJaggedSegments_pairwise_disjoint`](../Aurora/Proof/JaggedLayout.lean) separately proves disjoint placement for distinct segment indices and live offsets after successful planning. This gives no whole-prover time bound.

### 1.1 Pancake and OpenTheory

[`compilePancakeToCoreTerm_sound`](../Aurora/HolMeta/PancakeToSpine.lean) equates `evalSem` with the local `evalPancake` for every fuel, scalar program and machine state, including traps and ordered observations. Direct calls have resolved bodies. Memory uses separate width-indexed spaces and excludes mixed-width aliases. [`packetGuard_install`](../Aurora/HolMeta/PancakeRatchet.lean) checks a concrete packet-framer optimization at the cost gate and retains its exit.

[`checkOpenTheoryArticle_sound` and `semLink_sound`](../Aurora/HolMeta/OpenTheoryKernel.lean) validate exports of successfully checked monomorphic articles in any supplied HOL model satisfying the initial imports. `holOpenTheoryJudgeSpec` checks a requested sequent. Applying the scalar compiler theorem to external CakeML code still requires a correspondence with its source semantics, an appropriate model and discharge of article imports.

---

## 2. From trace checks to the rooted 12-region book

**Trace validation.** [`verifyZkAuroraTrace_sound`](../Aurora/Lithium/ZkBook/Base.lean) checks activation metadata and the separate list-based conversion, derivation and domain judgments under rule soundness. The conjunction alone gives no common upgrade conclusion.

**Rooted replay.** [`checkRooted_sound`](../Aurora/Lithium/ZkBook/Rooted.lean) takes `RootedRulesSound`. The goal pins the arena, environment, endpoints, policy, rules, expected conclusion and cut payload including the certificate. The final derivation must cite conversion and cut premises 0 and 1 first. Of twelve templates, nine activate for one payload, with entry calling eight regions including one LRAT/RUP, Farkas, Gröbner or congruence-closure judge.

**What runs in the graph.** [Regions](../Aurora/Lithium/ZkBook/Regions.lean) emits constraints including equality of intermediate handles for transitivity, equality of normalized words and derivation debits. Lean still decodes bytes, prepares operands, matches schemas and performs structural checks. [`ZkCircuit.runCsr_iff`](../Aurora/Lithium/ZkBook/NetEval.lean) relates the generated add/XOR CSR on `serializeWords rows` to the compiled Term on `serialize rows` for the same rows. Independent in-circuit replay would have to bind arbitrary witness bytes to the public goal and derive all these checks inside the circuit.

**Authority.** [`zkAurora12RegionBook_accepts_iff`](../Aurora/Lithium/ZkBook/Circuit.lean) equates acceptance with successful rooted replay, equality to `upgradeConclusion c.cost` and acceptance by `checkRatchetBundleCost`. Under `RootedRulesSound`, `zkAurora12RegionBook_evalSem_sound` gives active Term and CSR execution, replay, `rootedBytes ≤ 153600`, exact Löb spending within cap, strict cost decrease and the floor on every successful candidate execution. The size bound concerns the packed replay data.

[`zkAurora12RegionBook_install`](../Aurora/Lithium/ZkBook/Execution.lean) needs the old `FloorLiveCert`, sound rules, a `Runner`, `LobCost` for the prior basis and executor, and successful `runUnder`. It extends the basis and preserves the specified exit inputs, state, value and projected result.

**One wire proof.** [UpgradeTrace](../Aurora/OS/Evolution/UpgradeTrace.lean) reconstructs the activation schedule, conversion steps, substitutions and derivation from the decoded AURM proof. The list checker charges the maximum path, bounded by the total tape charge. Expand compressed sweep and normalization instructions before submitting a proof to both checkers.

[Permissionless admission](../Aurora/OS/Evolution/ZkAuroraRatchetWeld.lean) verifies a conversion-only projection with the fixed AURM kernel. The joined proof uses the host registry on the original bytes. Under sound rules, `verifyPermissionlessZkRatchetUpgrade_sound` connects both to the same cost claim, recomputed candidate digest, typed Pareto evidence, transported floor and migrated continuation. The [worked example](../Aurora/OS/Evolution/UpgradeExample.lean) folds a binding and addition to a single return, lowering the canonical cost from six to one.

---

## 3. Belt and Pareto ratchet

The [belt](../Aurora/OS/Kernel/BeltAndDigest.lean) checks conflicting verified headers for a common lair and sequence. Upgrade admission is a separate semantic obligation.

[`UpgradeBundle`](../Aurora/OS/Kernel/Ratchet.lean) uses the same typed term for execution and measurement. The host supplies the old bundle and floor policy. The cost gate checks the baseline, candidate digest, size limits and typed evidence. `ParetoRatchetCert` requires a positive drop in the weighted sum of WCET, committed cells, degree, lookup ports and bridge cuts. WCET and memory accesses must each be nonincreasing.

`pareto_ratchet_sandwiches_semantics` compares successful outcomes in both directions from the same inputs. It preserves the value and `obsProj` consisting of PC, registers, memory and transcript. It leaves trap details, `StepObs`, meter, nonce and squeeze cursor outside this equivalence. `ratchet_chain_preserves_floor_and_drops_cost` accumulates the drop along a chain and carries the genesis exit witness. An arbitrary parked continuation still needs its own [migration argument](../foundations/03-staging-nbe-and-supercompile.md).

Use [`installLiveSlot`](../Aurora/OS/Evolution/LiveSlot.lean) on an actual parked cell. The host supplies the migration adapter and current bank table. The gate checks the lease, generation, scheduler and absence of a deferred response before replacing the continuation. `liveSlot_upgrade_dma` follows an exclusive lease through park, installation, abort and a single successful reap. `liveUpgradePath_conserves_holds` preserves both held and released views across a sequence of accepted migrations.

---

## 4. Acyclic `Telescope` Inheritance, Unified `law`/`rule`/`want` Operators, and Polarity Lenses

**C4 and rechecking.** [Surface validation](../Aurora/Surface/Elab.lean) checks unique IDs, earlier dependencies and C4 precedence. [`c4Linearize_preserves_parent_order_and_monotonicity`](../Aurora/Lithium/C4Telescope.lean) gives duplicate-free orders, parent and ancestor sublists and the designated suffix condition on success. Crossed diamonds can fail. `mixin_recheck` fixes the graph and dependent family, assumes prior field proofs and agreement outside edits, and requires new proofs for fields whose ancestor lists intersect the edits. [ObligationCone](../Aurora/Lithium/ObligationCone.lean) tracks discharged obligations. An edit to the graph itself needs fresh validation.

**Governance.** In [C4Telescope](../Aurora/Lithium/C4Telescope.lean), `amendable_anti_lockout` preserves the owner’s ability to reset local clauses after successful amendment. `parsed_want_history_free` fixes the current view. `rule_never_debits_or_aborts_writer_turn` preserves the writer’s committed view, history, bank and schedule when a rule attempts delivery. These are model-level properties. The [scene operator gate](../Aurora/OS/Blender/SceneAndAffordance.lean) checks capabilities and budgets separately.

**Schema lenses.** [`lazyBucketUpgrade_obs_eq_eagerUpgrade`](../Aurora/Lithium/SchemaLens.lean) equates replies and materialized contents after successful positive installation, preserving unknown bytes. `negative_rejects_unknown_caveat_drop` refuses installation if a mandatory source caveat has no mandatory counterpart with the same key. `ratchet_upgrade` takes a Pareto certificate, positive schema check, supplied lens, projection and successful old run. It relates the new execution and lazy upgrade to the eager result. Automatic lens synthesis and end-to-end enactment by the rooted book remain open.
