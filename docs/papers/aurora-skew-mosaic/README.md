# From a running machine to a checked observation

A fast implementation stops halfway through a job. Which state should a baseline machine resume from? Which effects belong to the prefix, and what can a verifier learn from the evidence left behind?

The [monograph](main.tex) follows these questions from a pair of transition systems to a table of circuit constraints. It then studies two ways of limiting what an observer can distinguish. The [compiled declarations](generated_quotes.md) give the complete Lean types and transitive axiom lists. Follow any link below to its corresponding entry.

## Reading guide

**1 · Where the machines meet.** A [common future](generated_quotes.md#q1 "{{leanquote:Aurora.Meta.SkewTower.composeViaCospan}}") lets the two internal states advance along different paths. The [stack](generated_quotes.md#q2 "{{leanquote:Aurora.Meta.SkewTower.SkewImpl.stack}}") orients those paths differently at realization and observation. The order of the two calls reverses between [observing a run](generated_quotes.md#q3 "{{leanquote:Aurora.Meta.SkewTower.observabilityCompose}}") and [realizing a request](generated_quotes.md#q4 "{{leanquote:Aurora.Meta.SkewTower.realizabilityCompose}}"). [Agreement](generated_quotes.md#q5 "{{leanquote:Aurora.Meta.SkewTower.stackAgreement}}") concerns the abstract explanations of the same concrete run.

**2 · A one-way handover.** The [stitched implementation](generated_quotes.md#q6 "{{leanquote:Aurora.Meta.SkewTower.stitchPartialSkewImpl}}") can leave the fast tier once. [Observation](generated_quotes.md#q7 "{{leanquote:Aurora.Meta.SkewTower.stitchedObservability}}") needs a lift of the fast prefix. [Realization](generated_quotes.md#q8 "{{leanquote:Aurora.Meta.SkewTower.stitchedRealizability}}") needs a synchronized baseline point and a trip for the transported request. In the [two-flag example](generated_quotes.md#q9 "{{leanquote:Aurora.Meta.SkewTower.twoFlag_partial_stitch_witness}}"), the fast tier can set the first flag but cannot realize arbitrary requests. The baseline starts with that flag already set.

**3 · Paying for an upgrade.** [Migration](generated_quotes.md#q10 "{{leanquote:Aurora.OS.Evolution.migrateAcrossSkew_sound}}") carries a valid witness into the new representation. [Chains of upgrades](generated_quotes.md#q11 "{{leanquote:Aurora.OS.Evolution.skewRatchetChain_preserves_floor_and_exit}}") account for the accumulated cost drop and retain an exit. The [syntax check](generated_quotes.md#q12 "{{leanquote:Aurora.OS.Evolution.checkReifiedSkewSyntax}}") meters both execution and syntax. An [unrolled expression](generated_quotes.md#q13 "{{leanquote:Aurora.OS.Evolution.unrolled_expr_tree_ransom_rejected}}") shows why one step can still hide a large term. The [certified execution](generated_quotes.md#q14 "{{leanquote:Aurora.OS.Evolution.reifiedSkewRatchet_direct_migrate_and_exit_sound}}") uses a supplied valid user witness. The [boxed-to-packed example](generated_quotes.md#q15 "{{leanquote:Aurora.OS.Evolution.boxedToPackedSoa_reified_direct_migration_witness}}") flushes a pending credit before withdrawing from one of two pockets.

**4 · From ports to polynomials.** Fixing the suffix of a [packed subcube](generated_quotes.md#q16 "{{leanquote:Aurora.Proof.MosaicHolography.mosaic_subcube_lift_exact}}") recovers a local evaluation. The [batch identity](generated_quotes.md#q17 "{{leanquote:Aurora.Proof.MosaicHolography.batchMosaicClaims_eq_productSum}}") and [round-by-round protocol](generated_quotes.md#q18 "{{leanquote:Aurora.Proof.MosaicHolography.mosaic_batch_rbrGhost}}") address the remaining shared sumcheck. In the machine application, [integer ports](generated_quotes.md#q19 "{{leanquote:Aurora.Lift.SkewMosaicCfg.portValues_exact}}") pin the meter debit exactly. [Lifted gate defects](generated_quotes.md#q20 "{{leanquote:Aurora.Lift.SkewMosaicCfg.portLayout_clear_iff}}") relate that circuit to a packed table, [one accepted region](generated_quotes.md#q21 "{{leanquote:Aurora.Lift.SkewMosaicCfg.Accepted.lifted}}") at a time. The [trace verifier](generated_quotes.md#q22 "{{leanquote:Aurora.Lift.SkewMosaicCfg.verifyTrace_sound}}") also replays the machine semantics.

**5 · Folding structure claims.** The [matrix identity](generated_quotes.md#q23 "{{leanquote:Aurora.Proof.MosaicHolography.holoBatchTarget_eq_productSum}}") groups claims by key. The [receiver](generated_quotes.md#q24 "{{leanquote:Aurora.Proof.MosaicHolography.foldHoloStructureClaims_spec}}") checks a nonzero terminal weight, a condition that also occurs in [completeness](generated_quotes.md#q25 "{{leanquote:Aurora.Proof.MosaicHolography.foldHoloStructureClaims_complete}}"). Read the [converse](generated_quotes.md#q26 "{{leanquote:Aurora.Proof.MosaicHolography.foldHoloStructureClaims_converse_sound}}") with its premises about the returned claim and the rounds. The [two-claim coefficient bound](generated_quotes.md#q27 "{{leanquote:Aurora.Proof.MosaicHolography.holoTwoClaim_bad_rho_le_one}}") and the [adaptive round bound](generated_quotes.md#q28 "{{leanquote:Aurora.Proof.MosaicHolography.foldHoloStructureClaims_adaptive_rbr_bound}}") count different events.

**6 · What the observer sees.** For two [valid witnesses](generated_quotes.md#q29 "{{leanquote:Aurora.Exec.Circuit384.ValidCircuitWitness}}"), the [mask challenge](generated_quotes.md#q30 "{{leanquote:Aurora.Exec.Circuit384.translateCompanionMask_gamma_eq}}"), [combined table](generated_quotes.md#q31 "{{leanquote:Aurora.Exec.Circuit384.weighted_translateCompanionMask_tab}}") and [queried cosets](generated_quotes.md#q32 "{{leanquote:Aurora.Exec.Circuit384.CosetPad.highCosetDelta_matches_coset}}") explain the [whole-view translation](generated_quotes.md#q33 "{{leanquote:Aurora.Exec.Circuit384.blinded_whole_circuit_view}}"). The result fixes the initial seed and salt schedule. It omits the initial commitment and the first opening’s auxiliary authentication hashes. [Completeness of the dynamic prover](generated_quotes.md#q34 "{{leanquote:Aurora.Exec.Circuit384.proveCircuitDynamic384_complete}}") is a separate guarantee.

**7 · Pricing an observation.** Given a complete response enumeration, [query depth](generated_quotes.md#q35 "{{leanquote:Aurora.Prob.OwlAgility.queryCount_withinTotalQueries}}") bounds every adaptive branch. [Emulation](generated_quotes.md#q36 "{{leanquote:Aurora.Prob.OwlAgility.OracleEmulates}}") measures the Boolean observer's output distribution. [Translation](generated_quotes.md#q37 "{{leanquote:Aurora.Prob.OwlAgility.translateFrom_withinTotalQueries}}") explains the larger internal budget in [composition](generated_quotes.md#q38 "{{leanquote:Aurora.Prob.OwlAgility.oracleEmulates_trans}}"). An [independent frame](generated_quotes.md#q39 "{{leanquote:Aurora.Prob.OwlAgility.oracleEmulates_bunched_frame}}") can be added when its sampling cardinalities divide a common positive period.

## Reproduce the quotes

From the repository root, with the Lean toolchain pinned by `lean-toolchain`, run

```sh
lake build Aurora.HolMeta.OleanPaperVerify aurora-paper-verify
.lake/build/bin/aurora-paper-verify
```

The default is a read-only check of this directory. Use `--check DIR` to select a paper. Review changes to the sources and rebuild the cited modules before refreshing with `--write DIR`. To exercise the verifier against disposable mutations, run `python3 tools/test_paper_verify.py --scratch build/paper-tests` from the repository root.

Each row of [claims.tsv](claims.tsv) contains the defining module, declaration kind (`theorem` or `def`) and fully qualified name, separated by tabs. Use ordinary dotted Lean identifiers. Cite each row once, in order, using the `leanquote` macro in the TeX body and a double-braced `leanquote` marker in the corresponding Markdown link title. Include the generated TeX appendix once. When adding another module, include its import root in the executable's Lake dependencies or build it separately.

The verifier imports the compiled modules and reads the private declaration data. It accepts the standard logical axioms `propext`, `Quot.sound` and `Classical.choice` and reports the subset reached by each quote. It rejects other axioms and compiler trust hooks. Both editions use the same Lean pretty-printer output. [Kernel types](generated_types.json) also record universe parameters and implicit arguments, omitting syntax metadata. A mismatch in either rendering or the structural record exits with status 1.

This checks citation identity, type and logical dependencies relative to the built artifacts. It does not certify prose, prove that hypotheses are satisfiable, or pin definition bodies whose type and dependencies stay the same.

## Typeset the paper

Use LuaLaTeX with `fontspec`, `fvextra`, `needspace` and DejaVu Sans Mono. Run twice to resolve the links to the appendix.

```sh
cd docs/papers/aurora-skew-mosaic
lualatex -halt-on-error main.tex
lualatex -halt-on-error main.tex
```
