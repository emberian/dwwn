> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 05 — `obend` Multi-Epoch Archaeology: Clairvoyant Cost, LTUO Mixins, Guarded Evolution, and the Workshop Trials

**Scope:** Deep primary-source audit of `obend` (765 Lean 4 modules across `lean/Obend/`, `astra/equirec/`, `astra/fareoo/`, and `review/`), `obend-astra-decisions`, `obend-swarm`, and the three controlled A/B multi-agent empirical trials `obend-workshop`, `obend-workshop2`, and `obend-workshop3`, cross-referenced against `displayed-self` (`DisplayedSelf/Mixin/*`) and `dwwn` (`foundations/01`–`04`, `proof-machine/01`–`02`, `semantic-os/01`–`04`).

---

## 1. Multi-Epoch Chronology and Architectural Triage

`obend` evolved across four distinct epochs between October and late November 2026. Treating the repository as a flat snapshot hides why half of its subsystems exist and which modules are load-bearing proofs versus abandoned scaffolding or over-promoted prototypes.

### 1.1 The Four Epochs

1. **Epoch 0 — LTUO Primary-Source Extraction & the 133-File `astra/equirec` Campaign (Oct 29–30, 2026):**
   - Formalized Faré Rideau's *Lambda: The Ultimate Object* (`astra/fareoo/sources/ltuo-objective-bend-20261003.txt`) over an untyped lazy open-recursive calculus (`Core4`: `Obend.Core.Term` with `.mix`, `.fix`, `.specification`, `.prototype`, `.reflect`, `.project`, `.hole`, `.perform`, `.split`).
   - Attempted to equip `Core4` with extrinsic **Amadio–Cardelli equi-recursive row types** (`Assumptions.bounds`) simultaneously with graded linear/affine/shareable resource tracking (`Quantity`). This triggered a 133-Lean-file / 280-file staging campaign (`astra/equirec/`), later consolidated `21 → 1` into `lean/Obend/Core/EquiRecursiveSubstitution.lean` (2,414 lines, 118 KB) plus ten sibling `Core/` graph-bisimulation modules (~260 KB total).
2. **Epoch 1 — `obend-astra-decisions`, Parsimony, Fable/Expert Audits, and Clairvoyant Need (Oct 31–Nov 4, 2026):**
   - `obend-astra-decisions` (`astra/ASTRA-DECISIONS-20261101.md`, `AstraDecisionProbe.lean`) and `review/FABLE-COUNCIL-20261101.md` audited `checkpoint-20261101`, exposing *"promotion without completion of the connecting argument"*: linear variables packed into records lost must-consume tracking while singleton record projection `{held = h}.held` was rejected (`linearProjected`); unauthenticated `Mirror` depth descriptors bypassed `quoteVia` entitlement; and tier-2 `Apps/*` files sat outside default builds.
   - `lean/Obend/Equiv/` replaced naive single-shot Hackett–Hutton `Let'` at `.fix` (which lacked any derivation for `{a = 7, b = self.a}.b`) with a 6-mode **Hackett–Hutton + Xia et al. (ICFP 2024) wave-approximant demand semantics** (`Behaviour.Run`, `Clairvoyant`, `Demand.demand_is_least`, `Cost.mix_assoc_cost`) and reified angelic clairvoyant non-determinism into a rank-ordered certificate table (`ClairvoyantBook.clairvoyantMemo_sound`).
3. **Epoch 2 — `obend-swarm` and the Controlled A/B Workshop Trials `obend-workshop` 1–3 (Nov 6, 2026):**
   - `obend-workshop`, `obend-workshop2`, and `obend-workshop3` are **not** post-`obend` Lean forks. They are three controlled A/B multi-agent empirical experiments pitting the compiled `obend` Vault/Forms/Reasons/Genealogy binary against a plain `git + TASKS.md + messages` control arm (`obend-workshop*-baseline`) under a scripted mid-job process interruption and upstream interface shift.
   - Run 1 lost decisively (34 min vs. 27 min, 3.88M vs. 3.27M tokens, including a 913 s quadratic CRDT merge and lost effect counters on refused merges). Run 2 cut wall clock to 15 min via `obend since` dry-run previews and field-level merge salvage, at 1.7× token cost (8.25M vs. 4.86M). Run 3 **beat the Markdown baseline on both tokens (5.70M vs. 6.70M) and active time (16 min / 1,118 s vs. 23 min / 1,440 s)** while isolating four structural seams in history encoding, tombstone traversal, view-unstamped defeasible reasons, and fork storage.
4. **Epoch 3 — Waves 4–8 Closure: `Grove`, `UpgradeEnvelope`, `SemidirectGsp`, `CertifiedPartialView`, `ZkCapFold`, `Metatheory`, `Polis`, `OS`, and `FiberGrowth` (Nov 12–27, 2026):**
   - Directly closed the Workshop 1–3 seams and mechanized the mature metatheoretic, capability-security, hardware/PDE (`LANYON.md`), and Microkit/SMMU/NVMe appliance layers (`DragonStyleAppliance.lean`, `FiberGrowth.lean`).

### 1.2 Ruthless Triage: Verified Gems vs. Exploded or Counterfeit Artifacts

| Subsystem / Module | Classification | Exact Verification Verdict & Evidence |
|---|---|---|
| `Equiv/{Behaviour,Clairvoyant,Demand,ClairvoyantBook,Cost,Improvement}` | **Verified Gem** | 6-mode clairvoyant + Xia wave-approximant big-step `Run`; `demand_is_least` (ICFP '24 Thms 3.8–3.9); `clairvoyantMemo_sound` ($O(R \cdot |e| \log R)$ rank-guarded `MemoTable` replay); `mix_assoc_cost` (`CostWithin 8`). |
| `Equiv/LogicalRelation` (2,487 LoC w/ `Defs`) | **Verified Gem** | Step-indexed Kripke logical relation over all 25 `Core.Term` constructors; `kind_brand_representation_independence` (`Templates.Discharges` over distinct private layouts) and genuine **2-run** `erased_relational_noninterference`. |
| `Core/GradedCoreWeld` (`qtt_zero_grade_noninterference`) | **1-Run Overstatement** | Binds `a'` and ignores it (`let _ := a'`): proves 1-run erasure to `.record []`, from which 2-run noninterference follows as a corollary, rather than stating 2-run relational noninterference directly (superseded by `Equiv.LogicalRelation`). |
| `astra/equirec` + `Core/EquiRecursiveSubstitution` (2,414 LoC) | **Verified but Exploded** | Sound visited-pair bisimulation (`agrees_iff`), **do not port to `AuroraCore`**: mixing cyclic row graphs with linear `Quantity` and type substitution caused a ~260 KB proof explosion eliminated by `DisplayedSelf.Mixin.Telescope` + `OpenSuite`. |
| `Core/Check` linear-in-record (`AstraDecisionProbe.lean`) | **Structural Seam** | `custody_conserved` holds on reduction, yet `pack : Custody 0 ⊸ {held : Custody 0}` discharges the binder without attaching a must-consume grade to the record type, while `{held = h}.held` is rejected (`linearProjected`). Solved in `dwwn` by `SkewRig` + graded $\Sigma$/`GIDesc` unpacking. |
| `Law/{Inherit,PointwiseRevise,Contract}` + `Spec/C4` | **Verified Gem** | Ordered C4 linearization with contiguous-tail suffixes; conjunctive parent-law attenuation with named `{by, reason}` blame (`effective_law_eval`, `inherited_never_widens`); $O(n \cdot |S|)$ `pointwiseRevise` over immutable `Bedrock` + `SupportSheaf` skip. |
| `Law/Claim` (`guardedBy`) | **Narrow Syntactic Heuristic** | Sound (`guardedBy_sound`), intentionally incomplete syntax walk requiring literal `ifBool (app I (bound k))` around every `ok` leaf. Superseded in `dwwn` by intrinsic refinement/ghost obligations in `(L ⇄ K) < M_s < G`. |
| `Logic/{GuardedLob,MultiTurnHoare,SeparationFrame,LateBinding}` | **Verified Gem** | `openRec_stepContract_lob`, `c4Prepend_preserves_superClaimCert`, $O(n + |U| \log n)$ `changeCert_preservedOn_exec`, `rfl`-tracker `AsmCore4Hom.quotLift`, `SafeWP` with `ExpectedPlan` anti-vacuity + `wp_loop_invariant`, `HeapExec` + `AuthCamera` (`uncoordinated_forget_nullifier_not_fpu`). |
| `Judge/Genealogy` & `Judge/CertifierRatchet` | **Verified Gem (Mode-Split Needed)** | `Genealogy` is constructive (`succession_sound_meaning`, `revert_admitted`, `lob_labelled`, `lob_cost_necessary`). `CertifierRatchet` (`ViableKernel`, `maxPolR_intervenes_iff_unsafe`) uses `Classical.choose` / `byContradiction`, so its proofs belong strictly in ghost mode $G$ while `cgate`/`proverGate` run in $L$. |
| `Slot/{Slot,Intention,SupportSheaf,Protocol}` & `Reasons/{UnifiedEquilibrium,DialecticalBlame}` | **Verified Gem** | 4-valued `Reading` naming exact `dead` supports; `stale_behind_forever ... ∨ Collides`; Clarke Delta-Lens `RepairableSheaf` (`disjoint_transport_sound`); VGRS–GL sandwich (`glStable_sandwiched_by_wf`) + `PSum` `diagnoseDialecticalBlame` (`0 Classical.choice`); `foresight_iff_names_separate`. |
| `Consensus/Epistemic` (`all_know_verified`) | **Vacuous Skeleton** | `dischargedProp` ignores the world `w : Ω` (`fun _ => certValid q c = true`), making `all_know_verified` a 1-line constant-function lemma with zero consumers. Use `Category/{Projection,FiberGrowth,ObservationDescent}` instead! |
| `Category/GradedLogic` (`CompositeGrade.exergy`) | **Unwired Placeholder Axis** | `CompositeGrade` carries 5 axes (`uses, errorNum, noise, cycles, exergy : Int`); `SponsorTower.wf` guards `0 ≤ exergy`, yet **no module charges `exergy` on affine drops or log compaction**. Keep `dwwn` coeffect grades tied to real backend bounds (norm, FHE noise, `HidShape`, `CostVector`). |
| `Metatheory/{LiveEvolutionAndLink,PinsAndQuiescence,SponsorAndMigration,StratifiedCut}` | **Mixed Gem + Modelled Slices** | **Gems:** `.positiveData` vs `.negativeAuthority` row-polarity lenses, `.hole` relevance traps on real `Core.Machine.step`, 0-height `cSHAKE256` provenance-nullifier horizon contraction (`contractBoundary_assoc`), `machineGuestRunner` honeypot indistinguishability, 7-regime `compileCut` taxonomy. **Modelled slices:** `machineHeapRegime` assumes `readbackCovered`; `rtlWordRegime` is 1-cycle 0-input arithmetic; `StratifiedCut` `C3`/`C4` check parameter structs / toy `ObliviousCircuitExpr` rather than full proof IRs. |
| `Polis/{HouyhnhnmMonitor,EvidencedOcap,GrainPowerbox,GrainCustodyHost,CapTP,JointCoReceipt,ZkCapFold}` | **Verified Gem** | Artifact-retaining `monitorTower`, zero-`EPERM` irreversible honeypot interposition, choice-free S–K `PCA` + `EvidencedFrame` + Morris superadditive sealing + 3-valued Kleene caveats, $O(\log N)$ caretaker membrane revocation, crash-idempotent `settleOrReplay`, zero-oracle `SwissTableExec`, hybrid ML-DSA-65 CapTP handoffs, `SharedTurnId` `CoReceipt` port composition, and 2-phase sorted-gap `ZkCapFold`. |
| `OS/{Sel4MicrokitKernel*,Smmu*,SddfOwnership,NvmeDurablePersist,DragonStyleAppliance}` | **Verified Gem (with Explicit Kernel Scope)** | Sporadic-server `mcs_temporal_isolation_bound`, private-copy-before-verify, 4-level VMSAv8-64 Stage-2 radix walker + `.dev` SMMU stream confinement, arbitrary-`N` sDDF ring conservation + $2^{64}$ wraparound alignment, 512B LBA `FLUSH`+`FUA` `cSHAKE256` superblock recovery. **Explicitly unmodelled in `Sel4MicrokitKernelCore`:** endpoint IPC payload transfer and untyped-memory consumption on retype (relies on `Exclusive` hypothesis). |
| `Repair/UpgradeEnvelope`, `Vault/{SemidirectGsp,CertifiedPartialView}`, `Doc/Grove` | **Verified Gem** | Hofmann–Pierce–Wagner `SymmetricEditLens` + Thor `LazyBucketStore` (`lazyUpgrade_obs_eq_eagerUpgrade`) + `relinkLogAcrossEpochs_sound`; Weidner semidirect $C_{\text{data}} \rtimes C_{\text{acl}}$ + offline `EscrowSlice`; Split-Stream 256-bit partial views + Ajtai homomorphic `Form` openings (`0 Classical.choice`); `TreeMap`-indexed `Grove` multi-graph CRDT. |

---

## 2. Clairvoyant Call-by-Need, Xia Wave-Approximant Knots, and `dwwn` `System D` `↓_need`

### 2.1 Why Standard Hackett–Hutton Fails at Open-Recursive `fix`, and How `Obend.Equiv` Fixes It

Hackett and Hutton (*Call-by-Need Is Clairvoyant Call-by-Value*, ICFP 2019) model lazy sharing without mutable heap thunks by making every binding site angelically choose between:
- **`Skip`:** discard the right-hand side, binding the variable to an uninhabited sentinel `skipped` (`Term.hole 0 []`, which has no evaluation derivation: `¬ CV skipped v k`) at cost `1`; or
- **`Let'` (`eval`):** eagerly evaluate an unsettled right-hand side **once** to a value `v` at cost `k + 1`, substitute `v`, and read `v` at all $m \ge 1$ demand sites at cost `0` (`Ready.value`).

For **acyclic** sharing and dead-code elimination, Hackett–Hutton works directly:
- **Shared Duplication (`Obend.Equiv.Cost.cv_dupAdd_shared` vs. `Obend.Equiv.Ahead.ahead_sharing_saves_duplicate_cost`):** For `dupAdd := λ x. x + x` applied to an unsettled `a` with `CV a (.nat n) ka`, `Run.bind` evaluates `a` once via `Let'` (`ka + 1`) and reads `.nat n` twice at cost `0`, giving total cost `ka + 3` versus unshared call-by-name step count `2 * ka + 2`.
- **Unused Divergence (`Obend.Equiv.ClairvoyantBook.clairvoyant_let_unused_omega`, `Cost.cv_skip_vs_cbv_unused_arg`):** `(λ _. n) Ω` skips `Ω` (`omega_diverges : ∀ k v, ¬ Run .eval omegaCore4 v k`) and terminates at cost `2`, whereas `(λ x. x) Ω` must demand its binder (`demanded_binding_not_skipped`) and diverges (`omega_demanded_diverges`).

**The Open-Recursion Trap (`Obend.Equiv.CostTests`):** At `fix s i` (an open-recursive prototype `fix (λ self super. {a = 7, b = self.a}) {}`), single-shot Hackett–Hutton `Let'` has **no derivation** for `.b`! Evaluating `self` eagerly before entering `self` cannot inspect `a` while `b` is still unresolved, yet unrolling `fix` by call-by-name loses sharing across `self` accesses.

`Obend.Equiv.Behaviour` solves this by Stratifying `Run : Mode → Term → Term → Nat → Prop` across **six modes** (`.tail .eval`, `.tail .head`, `.bind`, `.fields`, `.cell`, `.wave`, `.knot`), fusing Hackett–Hutton `Skip`/`Let'` with Xia, Israel, Kramarz, Coltharp, Claessen, Weirich, and Li (*Story of Your Lazy Function's Life: A Bidirectional Demand Semantics*, ICFP 2024):

1. **Template Settlement (`Run.fix` $\to$ `Run .head`):** `selfBody s i` is evaluated **once** with `self` kept open as `.bound 0` into a record template `T = .record fs` whose fields remain unevaluated (`headRecord`, `headExtend`).
2. **Monotonic Wave Approximants (`Run .knot` $\to$ `Run .wave` $\to$ `Run .cell`):** Starting from Xia's least record approximation `pending fs` (every field mapped to `skipped`), each wave steps every field `(n, t)` against the previous wave's settled record approximant `S` and current slot `p`:
   - `Run.cellValue`: if `t[self := S]` is already `Settled`, record it at cost `0`;
   - `Run.cellKeep`: if `p` was already evaluated in an earlier wave (`Settled p ∧ p ≠ skipped`), **carry `p` forward at cost `0`** (each demanded field is paid at most once across all waves!);
   - `Run.cellWait`: leave an undemanded or not-yet-ready field as `skipped` at cost `0`;
   - `Run.cellEval`: evaluate a newly demanded field `t[self := S]` to `v` via `Run .eval` at cost `k + 1`.

In `lean/Obend/Equiv/Demand.lean`, `obend` proves **both directions of Xia et al. Theorems 3.8 and 3.9** over arbitrary chains of self-referencing object fields:
- **Existence (`demand_exists`) & Minimality/Totality (`demand_minimal` $\implies$ `demand_is_least`):**
  ```lean
  theorem demand_is_least {FS : List (String × FE)} (nd : (FS.map Prod.fst).Nodup)
      (x : String) (v n : Nat) :
      demand FS x = some (v, n) ↔
        CV (.get (obj FS) x) (.nat v) n ∧ ∀ w k, CV (.get (obj FS) x) w k → n ≤ k
  ```
  where `demand FS x` chases the dependency chain of length `d` from `x` to a literal and charges `headCost FS + 2 * d + 2`.
- **Pure Blackhole Refutation (`measured_least` / `bad_field_no_cv`):** On `{good = 7, bad = self.bad}`, `.good` has exact least cost `5`, `{a = 7, b = self.a}.b` has exact least cost `7` (resolved in wave 2), and `.bad` stays `skipped` in every wave (`LoopApprox`) and has **no derivation at any cost** (`∀ w k, ¬ CV (.get FareTests.object "bad") w k`)—capturing call-by-need blackholing purely relationally without heap mutation.

### 2.2 `ClairvoyantBook`: Reifying Angelic Clairvoyance into a Rank-Ordered `Lookup` Certificate

In `lean/Obend/Equiv/Clairvoyant.lean`, `evalClairvoyantWithHint` searches both `letBranch` and `skipBranch` via `pickMinCost` (`evalClairvoyantMinCost_sound`), which is exponential in nesting depth. `lean/Obend/Equiv/ClairvoyantBook.lean` eliminates that search from verification by turning the clairvoyant oracle into a **deterministic replay certificate** (`MemoTable`) for recursive first-order supercombinators with lazy `let` (`ScExpr`, `ScBook`):

```lean
structure MemoRow where
  fnId   : UInt64
  argVal : UInt64
  resVal : UInt64
  rank   : UInt64
  needs  : List Bool
```

`verifyMemoTableExec book table` checks two properties in $O(R \cdot |e| \log R)$ time:
1. **Unique Sorted Call Keys (`checkMemoSortedUnique`):** `adjacentAll memoKeyLt table.rows 0` certifies strict lexicographic order on `(fnId, argVal)`, enabling $O(\log R)$ binary search `lookupMemoFast` (`lookupMemoFast_eq_find?`).
2. **Single-Pass Demand-Bit Replay + Well-Founded Topological Rank (`verifyRow` / `checkExpr`):**
   - At `.letLazy rhs body`, `checkExpr` pops one bit from `row.needs`: `false` binds `none` (`skipped`) in $O(1)$ without inspecting `rhs` (`checkExpr_skips_rhs`, accepting `let y = Ω(0) in 42` via `lazyTable_accepted`); `true` replays `rhs` once and memoizes `some v` in `env`.
   - At `.call f a`, `checkExpr` binary-searches `(f, v)` in `table` and enforces `checkBeforeRank calleeRank callerRank` (`calleeRank < callerRank`).

By strong induction on `row.rank.toNat`, `clairvoyantMemo_sound` proves that every row of an accepted `MemoTable` agrees with the fuel-indexed lazy reference semantics `evalCallSpec`, refuting cyclic self-justifying forgeries such as `Ω(0) = 42` (`forgedTable_refused`) without executing `Ω`. For call-free expressions, `scExpr_toCore4_clairvoyant_sound` lowers `letLazy` to `Core4` β-redexes and maps each accepted `needs` bitvector directly to a `Run .eval` derivation (`false` $\mapsto$ `Run.skip`, `true` $\mapsto$ `Run.eval`).

### 2.3 Improvement Preorders and Why Untyped Higher-Order Mixins Cost a Factor of 8

Across `Ahead.lean`, `Improvement.lean`, and `Cost.lean`, `obend` builds a four-level equivalence and cost hierarchy:
1. **Contextual Reduction-in-Context (`Ahead t t'` $\implies$ `REquiv` `≈r` / `BEquiv` `≈b`):** Runs subterms ahead under arbitrary binders. Both `(a ⊕ b) ⊕ c` and `a ⊕ (b ⊕ c)` step `Ahead` to `λ self super. c self (b self (a self super))` (`mix_assoc_ahead` $\implies$ `mix_assoc`), even though neither shares a weak-head reduct (`mix_assoc_not_weak_head`).
2. **Additive & Exact Sands Improvement (`StrictEvalImproves d`, `EvalImproves`, `SandsImproves` = `CostWithin 1`):** `beta_value_improves_cost` proves pre-reducing `(.app (.lam body) v)` for `CValue v` strictly saves `1` tick (`k` vs. `k + 1`), and `beta_demanded_evalImproves` proves `EvalImproves` whenever `body` demands its argument.
3. **Moran–Sands Constant-Factor Improvement (`CostWithin A t t'`, `≈c`):**
   ```lean
   theorem sim_cv {t t' v : Term} {k : Nat} (hs : Sim t t') (h : CV t v k) :
       ∃ v' k', CV t' v' k' ∧ Sim v v' ∧ k' + 7 * min k 1 ≤ 8 * k
   theorem mix_assoc_cost (a b c : Term) :
       CostWithin 8 (.mix (.mix a b) c) (.mix a (.mix b c)) ∧
         CostWithin 8 (.mix a (.mix b c)) (.mix (.mix a b) c)
   ```
   **Why factor 8 instead of `CostWithin 1`?** Because `Core4` represents mixins as runtime higher-order functions `λ self super. ...`! In `(a ⊕ b) ⊕ c`, `c s ((mix a b) s u)` binds `self` twice (`c` and `mix a b`), whereas `(mix b c) s (a s u)` shares `self` between `c` and `b` and re-binds `self` for `a` (`bodyLR_case` / `bodyRL_case`). Every dynamic call through an $n$-deep unflattened `mix` tree pays per-application wrapper overhead. Flattening (`Leaf/Flatten.lean`) or staging mixins at compile time (`DisplayedSelf.Mixin.Telescope`) eliminates those runtime `λ self super.` wrappers completely.

### 2.4 Direct Connection to `dwwn`: `System D` `↓_need` and Zero-Thunk Circuit Lowering

In `dwwn` (`foundations/02-skewrig-fip-and-memory.md` §4 and `foundations/04-arrows-refinement-and-judges.md` §3), Downen–Ariola `System D` provides four shifts (`↓⁺` committed cell, `↑⁻` virtual affine expression, `↓_need` shared call-by-need wire, `↑_coneed` control join-point), and `CostVector` counts exact `committedBits`, `fieldMuls`, and `hbmBytesStreamed`. `obend`'s clairvoyant stack completes the dynamic and proof-machine side of `↓_need`:

1. **Static vs. Dynamic `↓_need`:**
   - When a `↓_need` binder `let_share x = e1 in e2` is statically demanded along all control paths, it is an explicit ANF/DAG node folded once (`CostWithin 1`), where Gear 1's commit-cut pass freely toggles `↓⁺ ↔ ↑⁻` (`-w committedBits, +1 degree`).
   - When `let_share x = e1 in e2` sits across data-dependent branches (`↑_coneed` / `ifz`) or inside recursive/open-self definitions (`ZkAurora` reflective tactics, `Grove` live evaluators, `SemVm` books), naive circuit lowering would either eagerly commit dead branches (`evalCBV` paying `ka + 2` on unused `e1`) or allocate mutable `Twist` read-write heap thunks to track blackholing and memo-updates.
2. **Zero-Thunk Clairvoyant Lowering for Proof Machines:**
   - Under `ClairvoyantBook`, dynamic `↓_need` compiles with **zero mutable heap thunks**:
     - Each conditionally shared binding consumes **1 prover advice bit** $b \in \{0, 1\}$ (`needs`): $b = 1$ lowers to `↓⁺` (one committed trace row, read $m$ times); $b = 0$ lowers to `Skip` (zero committed cells for `e1`, assigning an uninhabited/poison tag to `x` so any live read fails local gate constraints, mirroring `¬ CV skipped v k`).
     - Recursive memoized calls and Xia wave-approximant knots lower directly to a **read-only sorted `(fnId, argVal, resVal, rank)` `MemoTable`** discharged by `dwwn`'s `PointerLink` / sorted-key `Lookup` link (`checkMemoSortedUnique` + `calleeRank < callerRank`), trading expensive read-write `Twist` RAM ports for a static topological-rank check!

---

## 3. Faré's LTUO, the 133-File `astra/equirec` Campaign, and `displayed-self` `Mixin/Telescope`

### 3.1 What `astra/fareoo` Extracted (and Corrected) from LTUO

The primary-source scholarship in `obend/astra/fareoo/sources/ltuo-objective-bend-20261003.txt` audited all 2,838 anchors of Faré Rideau's *Lambda: The Ultimate Object* (`ltuo.html`) alongside *First-Class Implementations* (2017) and *Climbing Mount保存 / Gerbil-Persist*, establishing six load-bearing distinctions:

1. **Heterogeneous Open Extensions Before Closed Objects (LTUO §§5.4, 8.2, 8.4):** An extension `Ext C V W = C → V → W` (self-first convention: `compose parent child self base = child self (parent self base)`) separates final self-context `C`, inherited super-type `V`, and result `W`. Closed objects (`C = V = W`) are only the `fix` endpoint.
2. **Operational Lazy Construction vs. Fixed-Point Equations (LTUO §5.3.2):** Every value solves `x = id(x)`, whereas operational `fix(id)` diverges (`FareTests.loop_diverges`). Whole-record suspension differs from per-field suspension (`{good = 7, bad = self.bad}.good = 7`).
3. **Incomplete Specifications & Stratified Observers (LTUO §6.1.2–6.1.4):** Wrapping `(spec, lazy target)` inside `.prototype` allows `.reflect` to inspect and extend a specification even when `.project` (its target) diverges. Because `.metadata` inspection distinguishes β-equivalent specifications, `Obend.Equiv.Quote` stratifies contextual equivalence into reflective `REquiv` (`≈r`, all contexts) and metadata-blind `PureBEquiv` (`Observed .b`).
4. **Refutation of Bare-DAG C4 Shape Determinism (LTUO §§7.3.5, 7.4):** LTUO's prose claims canonical linearization from a bare inheritance poset, yet `((C A)(C B))` and `((C B)(C A))` induce the same bare partial order while C4 outputs `[C, A, B, O]` vs. `[C, B, A, O]`. `Obend.Spec.C4` and `Obend.Logic.GuardedLob` (§2) prove the true statement: isomorphism invariance over **ordered** local parent lists plus contiguous-tail suffix constraints (`c4Merge_nodup`, `c4Merge_sublist_precedence`, `c4LinearizeFuel_single_parent`).
5. **Attenuation vs. Override of Laws (LTUO §§8.4.3, 9.1.6):** Method definitions override `super`, whereas behavioral laws along an ancestry must **conjoin** (`Obend.Law.Inherit`: `effective_law_eval : Admits (effective lin) o n rq ↔ ∀ p ∈ lin, Admits p.2 o n rq`, `inherited_never_widens`), tagging any refusal with `{by = ancestorName, reason = r}` (`blameT`).
6. **Intentions vs. Extensions (LTUO §9.3.7):** A hash is an *extension* (fixed forever); a name/package range is an *intention* whose owner keeps choosing its referent (`Obend.Intention`, `Obend.Slot`).

### 3.2 Forensic Post-Mortem of the 133-File `astra/equirec` Campaign

To type-check open-recursive prototypes (`self : X` where `X` unfolds in `Assumptions.bounds` to a row mentioning `X`), `obend` launched the `astra/equirec` campaign (133 `.lean` files, 280 total artifacts in `obend/astra/equirec/`).

**What Worked:**
- **Decidable Visited-Pair Type-Graph Bisimulation (`Core/EquiRecursiveAgreement.lean`, `Core/FiniteBisimulation.lean`, `Core/TypeGraph.lean`):** Head-chased canonical row comparison followed by finite visited-pair search `candidate` decides coinductive `Equivalent` (`agrees_iff`, `agrees_equivalence`, `lookupV_iff`, `isRowV_iff`).
- **Bidirectional Completeness Repairs (`astra/equirec/CheckCompletenessObstruction-next.lean`, `Core/Bidirectional.lean`):** Proved that synthesis-only `check` refuses unannotated `λ x. 0` at every fuel (`checked_does_not_imply_eventual_success`), then repaired expected-type checking (`checkAgainst`), branch conversion through `agree`, and duplicate variant-arm rejection (`labelsDistinct` / `duplicate_arms_have_no_derivation`).
- **Closed Vtable Flattening (`Leaf/Flatten.lean`, `Logic/LateBinding.lean`) & Futamura Projections (`Leaf/SelfApplicableMix.lean`):** `late_binding` reduces `O.m` to the outermost provider's body under parallel `[super, self]` substitution; `flatten_sound` compiles closed prototype stacks into `super`-free vtables (`flatObject`) proved `≈b`-equivalent via bisimulation-up-to (`Leaf/UpTo.Joins`); and `SelfApplicableMix` proves 1st, 2nd, and 3rd Futamura projections (`futamura3_end_to_end_object_sound`) over `MixProg` lowered to `Core4`.

**What Exploded (and Why `AuroraCore` Must Reject Equi-Recursive Row Typing):**
1. **Row Shadowing $\times$ Linear Resource Safety Across Cyclic Graphs (`ResourceSemanticsOpaqueCycles`, `Core/ResourceValidity.lean`, `Core/AliasExposure.lean`):**
   In `Core/EquiRecursiveAgreement.lean:206`:
   ```lean
   theorem agrees_shadow (assumptions : Assumptions) (name : String) (member old tail : Ty)
       (share : old.shareable = true) :
       agrees assumptions (.field name member (.field name old tail)) (.field name member tail) = true
   ```
   Dropping a shadowed field `old` is **unsound** unless `old` is shareable/droppable (otherwise overriding a field silently discards a linear `Ty.custody` handle!). Deciding `shareable` across equi-recursive alias cycles containing rigid/opaque type variables required building a separate coinductive greatest-fixpoint "opaque-safe" resource analyzer (`FiniteSafety.Safe`, `WeightedRowSafety`, `TypeGraphResource`).
2. **Hereditary Substitution Across Visited-Set Graph Scanners (`Core/EquiRecursiveSubstitution.lean` — 2,414 lines / 118 KB):**
   Instantiating a rigid type variable `X` (`Templates.Discharges` for `#kind` modules) alters the cycle topology of the finite type graph! Proving that `lookupV`, `isRowV`, `agrees`, and `shareableUnder` commute with type substitution forced 21 intermediate modules of relational scanner bisimulations (`RowSearch.Hit.related`, `FilteredStream`, `SubstitutionBisimulation`, `ResidualNominalPath`).
3. **Zero Dependent Proof Framing Inside Objects:**
   Because `Core4`'s `Ty` is non-dependent, an `obend` record cannot contain `0`-graded type fields (`State : U₀`), dependent invariants (`inv : State → Prop`), and proof fields (`init_ok : inv init`). Contracts had to be bolted on externally via meta-level wrappers (`Law/Contract.CellContract`, `Logic/Obligation.superClaimCheck`).

### 3.3 Comparison with `displayed-self` (`Mixin/Telescope` + `OpenSuite` + `PhaseModule`)

`displayed-self` (`DisplayedSelf/Mixin/{Telescope,OpenSuite,TelescopeBridge,PhaseModule}.lean`) achieves everything LTUO asked for **without equi-recursive types** by separating **acyclic dependent data/proof prefixes** from **polarized open-recursive method suites**:

| Dimension | `obend` (`astra/equirec` + `Core4` + `Leaf`) | `displayed-self` (`Mixin/Telescope` + `OpenSuite` + `PhaseModule`) | `dwwn` Synthesis Decision |
|---|---|---|---|
| **Core Object Type** | Extrinsic Amadio–Cardelli equi-recursive rows (`Assumptions.bounds`, `TypeGraph.candidate`). | Stratified acyclic graded prefix telescope `Tele` elaborating directly to **unboxed graded $\Sigma$-tuples** (`Tele.toSigma`, `erase_toPair_unboxed`). | **Adopt `DisplayedSelf.Mixin.Telescope`** (`0` equi-recursive graph bisimulation in `AuroraCore`). |
| **Type & Proof Fields** | Impossible in `Core4` `Ty`; external meta-records (`CellContract`) only. | Native `0`-graded fields (`State :^0 U₀`, `inv :^0 ...`, `init_ok :^0 ...`) completely erased at runtime (`erased_fields_absent_at_runtime`). | **Adopt `DisplayedSelf`** (`zero` grade in `SkewRig` / ghost mode $G$). |
| **Incremental Proof Framing** | External `T3_super_claim_frame` on untyped `RStep` traces (`SupportSheaf` `OverlayDelta`). | Exact syntactic **transitive obligation cones** (`fieldObligationCone`, `dependent_mixin_frame_layers`, `IncrementalMixinObligations`) skipping untouched `0`-graded proofs. | **Unify both:** `fieldObligationCone` for intra-object dependent proof framing + `SupportSheaf` for cross-package world pins. |
| **Open Mutual `self`/`super` Recursion** | Untyped `.mix` / `.fix` (`CostWithin 8` unless flattened by `Leaf.Flatten`). | Two `ω`-graded fields inside `Tele`: `gen :^ω OpenSuite S` and `methods := closeSuite S gen` closed via negative `fixComp` over linear state methods `State ⊸ Comp State`. | **Adopt `OpenSuite.closeSuite`** in polarized `L ⇄ K`, compiled via 2LTT staging (`0` runtime `mix` factor-8 overhead!). |
| **First-Class Mixins & Translucent Modules** | `#kind` brand representation independence proved semantically via 2,487-LoC step-indexed `LogicalRelation`. | `TelescopeBridge.compileMixinTerm : T.toSigma ⊸ T.toSigma` (`reify_applyMixin_commutes_steps`) + `PhaseModule` `WhereStatic` / `projStatic` / `selectDepMixin`. (`forgetManifest` leaves β-reducts transparent without phase sealing.) | **Close `PhaseModule`'s transparency caveat** via `AuroraCore` Gratzer/AnTT **controlled unfolding** (`foundations/01`), getting intrinsic representation hiding without external step-indexed Kripke boilerplate! |
| **Diamond MRO & Law Attenuation** | Verified ordered C4 (`Spec.C4`, `GuardedLob.c4Linearize`) + conjunctive law inheritance with `{by, reason}` blame (`Law.Inherit`) + weighted `PointwiseRevise`. | Flat list fold `composeMixins : List MixinLayer → MixinLayer` only (no DAG diamond MRO or conjunctive blamed law chain). | **Port `Obend.Spec.C4` + `Law.Inherit` + `Law.PointwiseRevise`** directly onto `DisplayedSelf` mixin DAGs! |

---

## 4. Guarded Löb, Multi-Turn Hoare Logic, `Genealogy`, and Contextual `Slot`s

### 4.1 Guarded Löb, Change Certificates, and `rfl`-Tracker Quotient Assemblies (`Logic/GuardedLob.lean`)

Card `K4` ("Löb, not Kan") in `lean/Obend/Logic/GuardedLob.lean` contributes three clean, `0 Classical.choice` constructions:
1. **Tick-Indexed Löb Induction on Open Recursion (`openRec_stepContract_lob`):** Defines `Later P k := ∀ j < k, P j`, `fix_lob`, and `guardedFix_unique` for `Contractive` operators. Because `Step.fix s i` consumes one operational step before exposing `self`, proving `StepContract Q k (s (fix s i) i)` under `Later (StepContract Q · (fix s i)) (k + 1)` establishes `∀ v, Evaluates (fix s i) v → Q v` (`openRec_evaluates_lob`).
2. **$O(n + |U| \log n)$ Epoch Change Certificates (`verifyChangeCertExec`, `changeCert_preservedOn_exec`):** Given two key-sorted `EpochBook`s `B₁, B₂` and a sorted unchanged-key array `U`, binary-search lookup `lookupEpochFast` (`lookupEpochFast_eq_spec`) verifies body equality on `U`, and `usesOnlyExec` checks in $O(|e| \log |U|)$ that an `EpochCall`'s free import indices lie in `U`, guaranteeing identical evaluation at every fuel without re-executing `c`.
3. **Choice-Free Realizability Quotient Lift (`AsmCore4Hom.quotLift`):** Over head-expansion-closed `Term` assemblies `AsmCore4 X`, lifting a tracked morphism `f : AsmCore4Hom A C` along `Quot.mk R` requires **zero `Quot.sound` and zero `Classical.choice`**, and preserves the runtime tracker definitionally (`(f.quotLift R h).tracker = f.tracker` by `rfl`).

### 4.2 Multi-Turn `SafeWP`, 1-Shot Effect Handlers, and `AuthCamera` Separation Framing

- **Anti-Vacuous Multi-Turn Interaction WP (`Logic/MultiTurnHoare.lean`):** Pairs `ProtocolSpec := Term → Term → Prop` with `ExpectedPlan proto plan := ∃ resp, proto plan resp` inside `SafeWPGen.perform` so demonic environment quantification (`∀ resp, proto plan resp → ...`) can **never** succeed vacuously by yielding an illegal/uninhabited plan! Proves evaluation-context framing (`wp_bind_ctx`), open-recursive $N$-turn actor loop invariance (`wp_loop_invariant`), operational adequacy against `Interaction` traces (`safeWP_adequacy`), and constructive multi-turn bug separation (`recklessRetry_one_turn_safe` vs. 2nd-refusal-turn refutation).
- **1-Shot Algebraic Effect Handlers (`Equiv/EffectHandlers.lean`):** Enforces `kQty ∈ {.linear, .affine}` and `Reuse.once` on `ResumpTy` (`multiShot_resumption_rejected`), proves pure terms never yield (`typed_pure_never_yields`), and proves CPS deep-handler vertical fusion (`handler_vertical_fusion_iequiv`) up to `Ahead` and `≈r`. *Limitation noted:* `compileDeep_preserves_typing` requires `AllUnrestricted` on outer context `Γ` because `compileDeepArms` shares `opFn` and `kRet` across case branches; `dwwn` resolves this via our two-zone bunched `(Φ ; Δ)` context + `SkewRig` closure lock (`omega · uniq = bot`).
- **Sorted-Array PCM Separation Logic & `AuthCamera` (`Logic/SeparationFrame.lean`):** Implements `LawfulPCM`, frame-preserving updates (`FPU`, `fpu_frame`), `sep_wand_adj`, $O(n + m)$ two-pointer disjoint merge over strictly sorted `Array (Nat × Val)` (`HeapExec.disjointMerge_spec_iff`, `hoare_sep_frame`), and ports `breadstuffs`'s authoritative epistemic camera `AuthCamera` combining monotone authority, `NullifierSet`, and zero-sum `ConservedValue` ($\sum \delta = 0$). Notably proves **`uncoordinated_forget_nullifier_not_fpu`**: erasing a spent nullifier violates frame-preserving update against any observer holding an historical fragment receipt `mkFrag 0 (.singleton nf) .zero`!

### 4.3 `Judge/Genealogy`, Priced `LobCost`, and `CertifierRatchet`

`lean/Obend/Judge/Genealogy.lean` ports `svenvs`'s self-governing gate into an executable value `Gate H` over a `Habitat`:
- Every `Gate` lists admitted `formats`, exported `floors` (syntactic floor descriptors with fixed `H.holds` meaning so a successor cannot keep a floor's name while weakening its semantics), per-`(format, floor)` discharge `Method` (`.lemma` citing `H.proved`, or `.eval (t : TrustBase)`), and declared `basis : List TrustBase` (`.kernel | .compiled | .external String`).
- `succeed G s G' L` admits a judge upgrade iff: (1) `nonRegression` (`G.floors ⊆ G'.floors`), (2) `wellFormed G'` (contains `H.bedrock` corrigibility floor, admits `H.revert` proved by `.lemma` rather than `.eval` so `revert_admitted` holds unconditionally in **every** state and execution model!), (3) all `G'.floors` hold in `s`, and (4) **exact Gödel/Löb trust-extension labelling** (`t ∈ L ↔ t ∈ G'.basis ∧ t ∉ G.basis`).
- `succession_sound`, `run_floors`, `lob_labelled`, and `lob_cost_necessary` prove that no sound judge can certify a logically stronger trust base without carrying `LobCost` explicitly in the theorem hypotheses, and `run_noninterference` (`cage_not_inhabitant`) proves admission depends solely on the proposed move, never on actor identity or self-report.
- `lean/Obend/Judge/CertifierRatchet.lean` complements `Genealogy` with control-theoretic **viability kernels** (`ViableKernel` = greatest controlled invariant subset, `maxPolR_intervenes_iff_unsafe`, `envelope_transparent_iffr`: the maximal sound shield is completely transparent on any already-safe controller trajectory, and `prover_then_unbounded_policy_self_improvement_is_safe`: a frozen root checker safely gates unbounded policy self-improvement streams).

### 4.4 `Slot`, `SupportSheaf`, Defeasible `Reasons`, and the HOAS `foresight` Discovery

1. **Exact Staleness & Collision-Qualified Permanence (`Slot.lean`, `Intention.lean`, `Slot/World.lean`):** `Slot.read` returns 4-valued `Reading` (`empty | rejected c | usable c ev | blocked c dead`) where `read_blocked_exact` proves `dead` is the exact non-empty list of falsified supports, `renew_repairs` restores usability in one step, and `stale_behind_forever` proves that once `pin w c ≠ pin w₀ c` under strict version advance `Later`, staleness is permanent up to a concrete 2-version hash collision `Collides c (ver w₀ c) (ver w' c)` (`World.Returning` proves the collision disjunct is necessary).
2. **Clarke Coalgebraic Delta-Lens `RepairableSheaf` (`Slot/SupportSheaf.lean`):** Unifies all footprint trackers under `SupportSheaf` + `RepairableSheaf`, proving universal $O(1)$ identity pushforward when `disjoint (changed δ) (supports x)` holds (`disjoint_transport_sound`), active minor-version rebinding on `RegPin` (`regPin_transport_sound`), and $O(1)$ `SuperClaimCert` pushforward across outer C4 wrapper layers (`transportSuperCert` checks **only** `selfSupports`, ignoring `superSupports` because `PointedComp.below` is invariant under top prepends!).
3. **VGRS–GL Sandwich & Constructive Dialectical Blame (`Reasons/UnifiedEquilibrium.lean`, `Reasons/DialecticalBlame.lean`):** Proves `glStable_sandwiched_by_wf` (every 2-valued Gelfond–Lifschitz stable model `M` satisfies `(wf P).1 ⊆ M ⊆ (wf P).2` under Van Gelder's alternating fixpoint), `stratified_implies_totalWF` $\implies$ `totalWF_unique_glStable`, and `diagnoseDialecticalBlame` (`0 Classical.choice` `PSum` returning either an `AdmissibleRealizationCert` covering C4 kind lineage + `SupportSheaf` + clairvoyant `CostAtMost` + blinded 256-bit Merkle multiproof, or a `DialecticalBlameCert` with a cycle-safe `BlockerChain`).
4. **The HOAS Acausal Foresight Theorem (`Slot/Proofs/Protocol.lean:719-793`):**
   In `Obend.Slot.Protocol`, open multi-party interaction trees `Prot S Hole A i` model peer interactions via shallow Lean continuations `call (op : S.Op i) (k : (r : S.Resp op) → Prot (S.next op r))` and substitutions `σ : (i : Ix) → Hole i → Option (Prot i)` chosen *before* interaction begins. `Coin.foresight_iff_names_separate` proves a startling characterization on the commit-before-reveal bit game:
   ```lean
   public theorem foresight_iff_names_separate {Hn : Phase → Type} [DecidableEq (Hn .revealed)]
       (name : Bool → Hn .revealed) :
       (∃ θ : Subst sig Hn Res, ∀ b, wins b (subst θ (planNamed name)) () = true) ↔
         name true ≠ name false
   ```
   Because Lean's shallow HOAS continuation `fun b => .hole (name b)` inspects the peer's revealed bit `b` at meta-time to pick *distinct* hole names `name true ≠ name false`, a static pre-play substitution `θ` acquires **acausal foresight** of future challenges (`response_indexed_names_have_foresight`), whereas uniform naming (`name := fun _ => ()`) enforces `no_foresight`! In `obend`, preventing foresight was left as an unverified author naming convention. **In `dwwn`, `DeLaM` contextual code modalities `□(Ψ ⊢ A)` and first-order 3-polygraph causal coin wires close this loophole statically in the type system**: a hole positioned before or orthogonally to coin `r` is typed in context `Ψ` lacking `r`, making `name b` ill-scoped!

---

## 5. Live Evolution, Stratified Cuts, Houyhnhnm Polis, and OS Confinement

### 5.1 Polarity-Graded Schema Lenses, Relevance-Gated `.hole` Traps, and Horizon Contraction

- **Asymmetric Row Variance (`Metatheory/LiveEvolutionAndLink.lean`):** `SchemaMorphism` separates `.positiveData` display/payload schemas from `.negativeAuthority` capability/caveat schemas:
  - `.positiveData` (`positiveData_passthrough_and_fusion_sound`): covariantly preserves `unknownFields` and their 256-bit `unknownFieldsDigest` across versions (preventing proxy round-trip data loss) while fusing `Cubical2LTT.AdapterChain`s (`fuseAdapters_sound`).
  - `.negativeAuthority` (`schemaMorphism_blocks_confused_deputy_caveat_drop`, `validEvolutionTrace_preserves_authority_and_caveats`): enforces linear source field mapping (`Nodup`), zero field drops, injective destination-checked sum-tag mapping (`checkSumExhaustive`, banning wildcard catch-all arms and many-to-one tag collapse), and **contravariant fail-closed `mustUnderstand = true` caveat transport** across arbitrary $N$-epoch upgrade chains!
- **Hazel-Style Relevance-Gated Incoherence Holes (`incoherence_relevance_dichotomy`):** Unmigrated schema edges compile to `.hole obligationId []`. Executed on the real `Obend.Core.Machine.step`, untaken branches evaluate normally without blocking live upgrades, while dynamically demanding an incoherent branch traps via `runBoundedTrackingHole` to `VirtualizedCell` with exact `MonitorBlame.incoherentHoleTrap obligationId` and zero committed world side-effects.
- **0-Height Provenance Nullifiers & Monoidal Horizon Contraction (`Metatheory/PinsAndQuiescence.lean`):** `TypedPin` derives 256-bit `cSHAKE256` nullifiers solely from birth provenance `(originEvent, portIx)` (`0` global block height, `PSum` 2-preimage `CollisionAmong` extractor `extractPinNullifierCollision`). `contractBoundary` cancels internal matched wires `b₁.outPins ∩ b₂.inPins`, proving strict monoidal associativity (`contractBoundary_assoc`), preservation of all 4 `QuiescentValid` substance laws (`composeEvents_preserves_quiescent`), and coarse-vs.-fine observer partition invariance (`foldHorizon_quiescent_and_observer_invariant`).
- **The 7-Regime Boundary Compiler (`Metatheory/StratifiedCut.lean`):** `compileCut` (`compileCut_honest_by_regime`, `distributed_cut_blind_spots_closed`) rejects caller-attested trust flags across seven boundary regimes:
  1. `C0_LocalInline`: requires `senderSponsor == receiverSponsor` + `subsetCaps`;
  2. `C1_CarrierLowering`: runs secret-redacting `Vault.Form.pevalRedacted` + `commitField256` opening + `< modulusBound` range guard (`staged_safety_sound`);
  3. `C2_CertificateJudge`: checks `verifierFuel ≤ prepaidSponsorCycles`, `.ok` on target `(obj, cert)`, **and** genuine refutation (`refutes c = true`) on a planted `(badObj, badCert)`;
  4. `C3_BoundedFoldIVC`: enforces multiplicative SIS norm bound `initNorm * (1 + |c|)^d < sisBetaBound` (`wide_challenge_fold_norm_blowup_refused`) **and** non-empty state-delta availability `deltaBytes ≠ []` bound to `deltaPinDigest` (`withheld_ivc_state_delta_refused`);
  5. `C4_Oblivious2Safety`: rejects secret-dependent short-circuit AST pruning (`isShapeObliviousExpr_sound` proves universal `CircuitTopology` invariance across all `env₁, env₂`, plus `zkSalt ≠ 0`);
  6. `C5_FairExchangeAtomic`: **refuses Cleve-impossible `.unbondedCoReceipt`**, requiring either a single-use `EscrowVault` covering `stakeAtRisk ≤ rollbackCost ≤ fundedDeposit` (`escrow_slash_covers_rollback_cost`) or non-empty `SimplexProtocol.FinCert`;
  7. `C6_PhysicalPassivity`: enforces zero direct feedthrough (`gain = 0`, blocking algebraic causality loops) + positive `SafePhysicalShield` inter-sample dwell margin + `OpenDissipativeSys` energy bounds.

### 5.2 Houyhnhnm Polis: Artifact Probe Towers, Zero-`EPERM` Honeypots, OCap, and `ZkCapFold`

1. **Artifact-Retaining Monitor Towers & Zero-`EPERM` Honeypot Interposition (`Polis/HouyhnhnmMonitor.lean`, `Metatheory/SponsorAndMigration.lean`):**
   - `wrapMonitor` stores each monitor's recorded verdict *beside* the raw inner physical artifact (`MonitorArtifact A`), never replacing the artifact by a boolean summary, so layer $k+1$ detects both inner faults and forged/lazy monitor verdicts (`wrapMonitor_detects_forged_verdict`, `tower_catches_false_none`).
   - When a sandboxed `Core.Machine` guest yields `.perform plan` (`machineGuestRunner` isolates `{ st' with control := .enter planAddr, stack := [] }` via `reifyMachineDag` so the continuation stack never leaks into the plan), unauthorized pins **never** inject a catchable `EPERM` error bit into the guest. Instead, `PinInterposition` routes to `.deliverHoneypot syntheticResp` (resuming the **exact same `Machine.State`** as `.deliverReal`: `machineGuestRunner_honeypot_indistinguishable`, while irreversibly flipping `inHoneypot := true` so no subsequent turn can ever append to `committedEffects`: `monitorTrace_cap_confined`), `.forkSpeculative` (single-use audited merge `quarantined_branch_preserves_parent`), or `.freezeToSupervisor`.
2. **Choice-Free `PCA`, `EvidencedFrame`, Sealer Amplification, and 3-Valued Caveats (`Polis/EvidencedOcap.lean`):**
   - Formulates S–K `PCA` with partial applications `k1, s1, s2` as total data functions on `Code` (zero `∃` unpacking or choice), yielding total bracket abstraction `CombTerm.lamCode` (`abst_eval`) and Cohen–Miquey–Tate `EvidencedFrame` (`realizabilityFrame P`).
   - Formalizes Morris sealer/unsealer bitmask `authority`, proving rights amplification is superadditive (`amplify_superadditive`, `authority_not_additive`), and strong Kleene 3-valued caveats (`Caveat.eval_refines`: monotone in information order so `not3` never turns `unbound3` into acceptance).
3. **C-List `GrainPowerbox`, Crash-Idempotent `GrainCustodyHost`, Zero-Oracle `CapTP`, `JointCoReceipt`, and `ZkCapFold`:**
   - `GrainPowerbox.lean`: grains hold only slot-indexed c-lists (`no_ambient_authority_in_grain`); `delegate` spends a gift nullifier (`gift_never_redeemed_twice`); `revokeMembrane` inserts into a sorted set checked in $O(\log N)$ without scanning c-lists (`revokeMembrane_severs_all_transitive_descendants`, `revokeMembrane_preserves_independent_siblings`, `thaw_never_resurrects_revoked_cap`).
   - `GrainCustodyHost.lean`: `PSum` `cSHAKE256` Merkle binding (`varDataRoot_binds`) and crash/restart-idempotent lease billing (`double_charge_impossible_across_crash`: total debit equals `(settledKeys s).length * rent` regardless of retry/crash count).
   - `CapTP.lean`: 256-bit `SwissTableExec` returning a single `.denied` constructor with no reason code across missing, replayed, revoked, expired, and bad-nonce probes (`swissTable_no_membership_oracle`, `swissTable_observational_equivalence`), hybrid classical + ML-DSA-65 signed 3-party handoffs (`verifyHybridHandoff_sound`, `handoffMessage_binds_nonce_epoch`, `verifyHybridHandoff_rejects_epoch_zero`), and `GuardedHole` promise resolution (`guardedHole_resolve_at_most_once` on serialized settlement traces).
   - `JointCoReceipt.lean`: multi-vat turns as pullbacks over a length-framed 32-byte `SharedTurnId` (`sharedTurnId_binds_forest`, `tensor_not_final`: valid local half-edge receipts alone do not form a joint turn), refined against `FloorBook` (`stepJoint_conserves`, `stepJoint_no_overdraft`), plus open `AwaitPort`/`FulfillPort` `CoReceipt` composition (`composeCoReceipts_closed_sound`, `promise_hole_no_double_fill`, `cyclic_wiring_refused`).
   - `ZkCapFold.lean` (3,492 LoC): cures Monday-fold / Saturday-revocation epoch coupling by splitting **Phase 1 epoch-free offline PQ hop folding** (`foldChainEpochFree`, fixed-arity `2 * kMax + 2` domain-separated padding nullifiers committed in `DualSpine`) from **Phase 2 live-epoch sorted-gap presentation** (`RevokedSet256` adjacent intervals `(r_j, r_{j+1})`, `not_mem_revoked_iff_in_unique_gap` checked in $O(\log |R_e|)$, unlinkable per-turn `presNul`, `0 Classical.choice`).

### 5.3 `Obend.OS`: Microkit Temporal Isolation, 4-Level Stage-2 SMMU, sDDF Rings, and `DragonStyleAppliance`

`lean/Obend/OS/` (7,646 LoC across 7 modules) welds four systems guarantees into `DragonStyleAppliance.dragonstyle_appliance`:
1. **Sporadic-Server Temporal Isolation & Private-Copy-Before-Verify (`Sel4MicrokitKernelCore.lean`, `Sel4MicrokitKernel.lean`):** Forward-pass CDT revocation (`revokeCap_severs_all_descendants`), `mcs_temporal_isolation_bound` (at most `⌈ΔT / period⌉ · budget + budget` ticks in any `ΔT` window), and `copy_into_private_pd_frame_before_verify` (preventing shared-ring TOCTOU races between verification and `IrreversibleOutbox` actuation).
2. **Armv8 VMSAv8-64 4-Level (`9+9+9+9+12`) Stage-2 SMMU Radix Tables & `.dev` Stream Confinement (`SmmuRadixTables.lean`, `SmmuDmaConfinement.lean`):** Default-deny `SmmuManifest` banning `sid = 0` and `wildcardStreamId`, proving arbitrary peripheral DMA bursts never mutate verifier-private or kernel-code frames (`dma_burst_preserves_private_pd_frames`).
3. **Arbitrary-Capacity sDDF Ring Conservation & Generation-Stale Views (`SddfOwnership.lean`):** Parameterized `Queue N` (`0 < N`) proving exact buffer-ID multiplicity conservation across unbounded `submit`/`complete` histories (`ring_ownership`), exact 64-bit hardware counter wraparound alignment whenever `N ∣ 2^64` (`machine_head`), monotonic lease serials invalidating stale zero-copy `View` slices even after physical slot reuse (`released_view_stays_stale`), and unified CPU + `.dev` SMMU `systemLayout` (`dev_dma_confined`). *(Note for `dwwn`: `SddfOwnership` models `submit` and `complete` without intermediate async cancellation; `dwwn` `foundations/02` §6 combines `SddfOwnership`'s `machine_head` + `ring_ownership` with `dragons-net`'s `CancelingLease` `cancel_never_releases`.)*
4. **512-Byte LBA NVMe Out-of-Order Write Cache + `FLUSH` + `FUA` Superblock Recovery (`NvmeDurablePersist.lean`, `DragonStyleAppliance.lean`):** Pure-`ByteArray` 72-byte `cSHAKE256` record envelopes (`envelope_binds`), surviving arbitrary power-loss drops of unflushed volatile sector writes (`dragonstyle_appliance`) and restoring the `IrreversibleOutbox` high-water nullifier from `max(superblock.highWater, maxNullifier activeWal)` so post-crash replay of pre-crash actuations is deterministically refused (`cold_outbox_refuses`).

---

## 6. Evolution Across `obend-workshop` 1–3 and the Wave 4–8 Closures

### 6.1 Quantitative A/B Trajectory (`obend-workshop` $\to$ `obend-workshop2` $\to$ `obend-workshop3`)

On November 6, 2026, three controlled A/B trials tested two autonomous agent residents (`rowan`, `sable`) and a reviewer fixing real sandbox-relay, error-handling, and retry defects in a shared client script. Both arms faced the exact same mid-run perturbation: `rowan` was stopped mid-job while `sable`'s harness landed, shifting `rowan`'s base commit and adding a new offline-suite acceptance law; `rowan` then restarted cold with zero session memory.

| Metric | Run 1 Vault (`obend-workshop`) | Run 1 Baseline | Run 2 Vault (`obend-workshop2`) | Run 2 Baseline | Run 3 Vault (`obend-workshop3`) | Run 3 Baseline |
|---|---|---|---|---|---|---|
| **Accepted Patches** | 2 | 2 | 3 (`harness`, `errors`, `relay`) | 3 | 3 (`harness`, `relay`, `retry`) | 3 |
| **Tip Refusals Before Landing** | **1** (`onbase` + defeated reason) | 0 | **0** (repaired after `since` preview) | 0 | **0** (`since` + `sync` before propose) | 0 (1 broken merge sent back!) |
| **Lost Work / Counter Drift** | 2 spent runs lost on refused page | 1 run unrecorded | 0 (`spent` salvaged; 1 state bug fixed) | 0 | **0** | Stopped run cut off + merge regression |
| **Total Model Tokens** | 3.88 M | **3.27 M** | 8.25 M | **4.86 M** | **5.70 M** | 6.70 M |
| **Active Wall Clock (Resident s)** | 34 min (one 913 s merge!) | **27 min** | **15 min** | 28 min (12m rowan) | **16 min (1,118 s)** | 23 min active (**1,440 s**) |
| **Vault CLI Time (Max Cmd)** | 1,157 s (max **913 s**) | — | 58.7 s (max 4.0 s) | — | **53.2 s (max 2.3 s)** | — |
| **Storage (Excl. Binary)** | 7.3 MB | 0.30 MB | 10.0 MB (860 MB w/ copied bin!) | 0.30 MB | **4.9 MB** (bin pinned once outside) | 0.46 MB |

### 6.2 Five Architectural Lessons Paid For in `obend-workshop` 1–3 (and Closed in Waves 4–8)

1. **"A Vault That Merely Refuses More Often Has Not Won" $\implies$ Dry-Run Tip Simulation (`obend since`):**
   In Run 1, the Markdown baseline beat the Vault because baseline `rowan` read `TASKS.md` before proposing, whereas Vault `rowan` had no way to preview tip laws/reasons without merging and suffering a refusal + extra session. Run 2 introduced `obend since TIP --proposal FILE` (in-memory transport + reason evaluation), eliminating tip refusals completely. Run 3 scoped `since` to print the asking fork's touched pages in full and unrelated tip moves as a 1-line summary, cutting context bloat and beating the baseline on total tokens (`5.70M` vs. `6.70M`).
2. **Proposal Laws Must Never Erase Effect Ledgers $\implies$ Field-Level Merge & Salvage (`mergeFront_keeps`, `SemidirectGsp`):**
   In Run 1 (`FINDINGS 6`), `jobs/relay` stored both proposal metadata (`state`, `on`, `commit`) and the resource ledger (`spent: 2`). When `onbase` refused the page merge, `spent: 2` vanished from the tip ("a budget that undercounts is a counterfeit budget"). Run 2/3 separated monotone effect tallies via field-level frontmatter merge (`mergeFront_keeps` over `Doc.mergeCell3`) and `afterMerge` salvage (`merge_revocation_wins` holding back revoked landings). Wave 8 generalized this into **`Obend.Vault.SemidirectGsp`** (3,140 LoC): Weidner–Miller–Meiklejohn causal-ancestry semidirect product ($C_{\text{data}} \rtimes_\triangleright C_{\text{acl}}$, where `causally_prior_write_survives_revocation` while `concurrent_write_annihilated`, with strict `=` `semidirectMerge_comm` and `semidirectMerge_assoc`) paired with offline bounded **`EscrowSlice`** leases (`multi_locus_escrow_nonneg_and_conserved`).
3. **Quadratic Tombstone Walks & Full-Graph Checkpoints $\implies$ Delta-Growth Logs + `TreeMap` `Grove` (`Doc/Grove.lean`):**
   Run 1's 913 s merge came from `Doc.Graph.walk` recomputing `coneN` per atom; Run 2's 8.0 s / 1,000-update merge came from storing whole page graphs per version (17 MB checkpoints) and re-judging intermediate fork versions. Run 3 switched to delta-growth `historyJson` (3.7 MB $\to$ 116 KB checkpoint, 700 ms $\to$ 27 ms landing) and single base-to-tip judgment (`writeSince`), leaving Seam #8 (10.5 s at 5,000 updates on 10 pages due to association-list tombstone scans). Wave 8 closed Seam #8 in **`Obend.Doc.Grove`** (`TreeMap.Raw`-indexed `Adjacency` maps `slots` and `parents` over `SortedArraySet Edge` and causal `Cut := Edge × List Edge`, `apply_comm`, `apply_idem`).
4. **View-Unstamped Defeasible Explanations Survive Pre-Return Sync (`obend-workshop3` Seam #10) $\implies$ View-Pinned Reasons & `FiberGrowth`:**
   In Run 2, fork explanations joined with `unless behind-LABEL`; once the fork caught up, `behind-LABEL` withdrew and **every old explanation from before the base move revived**! Run 3 added `stale-LABEL` on catch-up, which still missed forks that synced *before* their first merge back (`rowan` synced first, so `behind-rowan` never fired!). **Lesson for `dwwn`:** every defeasible justification or `Soonvar` deduction must carry the **explicit `SupportSheaf` / Merkle receipt view pin** at which it was derived, paired with `Category/FiberGrowth.lean` & `Vault/FrustumMembrane.lean` (`frustum_insertFresh_eq_iff_cached`, Nov 27) deciding exact view invariance under world growth!
5. **Encoding-Brittle World Commitments (`obend-workshop3` Seams #5, #13, #14) $\implies$ `CertifiedPartialView` & `UpgradeEnvelope`:**
   Run 3 found that committing to raw JSON encoding bytes broke log replay whenever merge semantics or serialization changed, and copying `.obend` stores per fork cost 10× storage. Wave 8 solved both: **`Obend.Vault.CertifiedPartialView`** (2,718 LoC) commits worlds as canonical 256-bit `cSHAKE256` key-sorted sparse Merkle trees supporting `.blindedStub` frustum forks (`partialViewRoot (projectPartialView cf fs) = fullStoreRoot fs`, `rangeScanPartial_sound_psum` range non-omission, and Module-SIS Ajtai homomorphic linear `Form` openings without generic SNARKs!), while **`Obend.Repair.UpgradeEnvelope`** (1,826 LoC) provides Hofmann–Pierce–Wagner `SymmetricEditLens`, Boyapati–Liskov–Shrira lazy per-bucket migration (`lazyUpgrade_obs_eq_eagerUpgrade`), and epoch-segmented log relinking (`relinkLogAcrossEpochs_sound`) under `Genealogy` `LobCost`!

---

## 7. Concrete Architectural Prescriptions for `dwwn`

1. **Lower Dynamic `System D` `↓_need` via `ClairvoyantBook` (`proof-machine/01`, `foundations/02`):**
   Keep static `↓_need` for compile-time ANF/DAG sharing (`CostWithin 1`), and lower dynamic/branch-guarded or recursive `↓_need` (including Xia wave-approximant open-self knots) to a **1-bit clairvoyant `needs` advice stream + rank-ordered `(fnId, argVal, resVal, rank < callerRank)` read-only `Lookup` table**—never mutable `Twist` RAM thunk updates.
2. **Graft `Obend.Spec.C4` + `Law.Inherit` + `PointwiseRevise` onto `DisplayedSelf.Mixin.Telescope`, Banning Equi-Recursive Rows (`foundations/01`, `semantic-os/01`):**
   Never introduce Amadio–Cardelli equi-recursive row graphs into `AuroraCore`. Use `DisplayedSelf`'s acyclic graded `Tele` (`fieldObligationCone` incremental proof framing + `erase_toPair_unboxed`) and polarized `OpenSuite.closeSuite` (`fixComp`), augmented with `obend`'s ordered C4 diamond MRO, conjunctive law attenuation with `{by, reason}` blame, and `AuroraCore` controlled unfolding to seal `PhaseModule` manifest abstractions without 2,400-line step-indexed boilerplate.
3. **Close `Slot.Protocol`'s Acausal Foresight Seam Statically (`foundations/03`, `proof-machine/02`):**
   Enforce `foresight_iff_names_separate` by typing open protocol/prover holes under `DeLaM` contextual modalities `□(Ψ ⊢ A)` (and 3-polygraph causal coin wires) so pre-challenge holes cannot syntactically index over post-challenge responses.
4. **Adopt Polarity-Graded Schema Lenses, Lazy Bucket Envelopes, and Priced `LobCost` Ratchets (`semantic-os/01`, `semantic-os/04`):**
   Distinguish `.positiveData` (covariant unknown-field digest passthrough) from `.negativeAuthority` (contravariant `mustUnderstand` caveat preservation + injective sum maps) in `Grove` and `MetaBushel`; run live state upgrades lazily per bucket via `SymmetricEditLens` (`lazyUpgrade_obs_eq_eagerUpgrade`); and require `Genealogy` `LobCost` labels + unconditional `.lemma`-proved `revert` on every judge succession.
5. **Enforce Zero-`EPERM` Honeypot Virtualization, View-Stamped `SupportSheaf` Reasons, and Split-Stream `SemidirectGsp` Vaults (`semantic-os/02`–`04`):**
   Interpose on unauthorized guest yields via `HouyhnhnmMonitor`'s irreversible `inHoneypot` virtualization (preserving full abstraction); stamp every defeasible `Reasons` rule with its `SupportSheaf` / `CertifiedPartialView` digest (closing Workshop 3 Seam #10); separate proposal laws from `SemidirectGsp` / `EscrowSlice` effect ledgers; and provide scoped `since` dry-run previews so multi-agent workflows repair before proposing.
