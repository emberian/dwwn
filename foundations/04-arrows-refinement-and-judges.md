# 04 — Proof-relevant polygraphs, presentation squares, replay and search

**Scope.** Rewriting, compositional protocol refinement, certificate checking and optimization address metatheory questions Q13–Q15 and Q19–Q20.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & Supercompilation](03-staging-nbe-and-supercompile.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [Proof Machine 02 — Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Archaeology 06 — Vacuity & Svenvs](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md) · [Archaeology 08 — Polygraphs & Cut Dial](../archaeology/08-polygraphic-3cells-and-cut-elimination.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. One Graded Double Category Unifying Refinements, Lowerings, and Oracle Reductions

Across our previous repositories, three incompatible "arrow" structures performed overlapping roles without composing:
1. `breadstuffs`'s `CertifiedPresentationChange.Change P Q`: mapped witnesses forward over a **fixed** `Statement` type while tracking `BackendCost`.
2. `obend`'s `Category.Refines.Simulates` / `StutterSimulates`: related two transition systems in `Prop` (preventing computational witness extraction!) with an observation defect $\delta$ and step horizon $1 \le k \le K$.
3. `dsig-v2`'s `Red.Sound`: reduced an input claim `(A, inA)` to an output claim `(B, outB)` across $N$ public-coin rounds with per-round error `err(i)` and zero-knowledge defect $\delta_{\text{zk}}$.

[PresSquares](../Aurora/Proof/PresSquares.lean) separates the data needed for deterministic translation from the obligations of an interactive reduction.

### 1.1 Objects and vertical arrows

[`PresObj`](../Aurora/Proof/PresSquares/Receiver.lean) consists of `Stmt : Type`, `Meaning : Stmt → Prop` and `Wit : Stmt → Type`. A `VerticalArrow P Q` maps a statement forward, pulls witnesses back and proves `Q.Meaning (mapStmt s) → P.Meaning s`. Completeness, a forward witness transformer and price are additional requirements on clients.

### 1.2 Horizontal reductions and squares

`Recv.run` consumes a transcript of message/coin pairs. `RbrGhost` rules out liveness at an empty prefix for a false input. Its `accept_live` field requires a full N-round transcript, successful reception and a true output. `flip_bound` bounds distinct coins restoring liveness at a doomed prefix after the next message is fixed.

`RbrGhost.reindex_sound` needs output soundness and witness pullback. `hvzk_comp_defect_add` combines finite scaled L1 bounds given matching public projections and disjoint pad slots. A backend switch still needs a commuting square for the chosen observations and a justified error budget.

### 1.3 Symmetric exploration and directed extraction

A search may need a temporarily expensive expression to expose a cheaper factorization. [`EquivCert3`](../Aurora/Rewrite/Cert.lean) supports that step with equality in every environment and validity-preserving `pushWit` and `pullWit`. Sequential composition adds round deltas and parallel composition tracks maximum degree. `rbrDelta` records a rational charge. Its interpretation as a semantic error bound needs evidence.

`RewriteCert` extends the equality certificate with `CostLe (O.costOf rhs) (O.costOf lhs)`. This directs extraction and allows ties. [`Rewrite3` and `SuperOpt4`](../Aurora/Core/Polygraph/HigherCells.lean) keep witness and state maps in `Type`. A fourth cell must preserve their behavior, avoid increasing the shift and strictly reduce declared verification steps.

---

## 2. What a checker accepts

### 2.1 Conversion and ground derivation

[`ConvTape`](../Aurora/Core/JudgeSpec/ConvTape.lean) checks an array in topological order. [`checkConvTape_sound`](../Aurora/Core/JudgeSpec/ConvTapeSound.lean) recovers both endpoint terms and `ConvRel E U` in the given environment and unfold set. [`ArenaDerivTape`](../Aurora/Core/JudgeSpec/ArenaTape.lean) checks premise references and ground schema instantiations under trust, fuel and Löb limits. Semantic interpretation requires `SoundRules`. List-based `ConvDag` and `DerivDag` remain available.

One visit per tape index still allows variable work for congruence children, substitution, normalization, polynomial comparison and schema matching. Arena conversion can also compare pairs of readbacks. Neither dependent typing nor a linear bound on total work follows from tape order.

### 2.2 Closed equality on the wire

[`AurmCertEmit.verifyAurmArena_sound`](../Aurora/Rewrite/AurmCertEmit/Core.lean) turns a successful Boolean check into validity of the source arena, decoded bytes with the requested endpoint handles and a `CertifiedRewrite` between the readbacks. The checker pins the source prefix, empty environment, empty unfold set, kernel-only derivation and strict logical size limit. A fallback may be reflexive. Require separate change and cost evidence for an optimization claim.

### 2.3 Judge contracts

[`JudgeSpec Claim Cert Err`](../Aurora/Core/JudgeSpec/Contract.lean) supplies `Meaning : Claim → Prop` and a checker indexed by execution model and budget. Success implies meaning. `mono_budget` and `mono_trust` transport acceptance. Only errors marked by `refutes` carry a negative conclusion. `inhabited_good` and `planted_bad` give positive and refusal examples. `bindsClaim` separates **some** distinct claims using one certificate. The caller must still bind its exact goal.

[`lob_cost_necessary`](../Aurora/Core/JudgeSpec/DerivDag.lean) shows a particular two-step boxed derivation fails with allowance zero and succeeds with one. [Domain cuts](../Aurora/Lithium/Judges.lean) cover LRAT/RUP, Farkas, Gröbner and congruence closure.

[`goalBoundCertCut_sound`](../Aurora/Surface/TacCertCut.lean) recovers the expected arena handle and a true decoded goal after successful replay. The MBP case uses separate fuel-bounded enumeration of read-once integer programs.

---

## 3. Three-Fold Multi-Axis Cost Ledger & Spectral Routing Floors

### 3.1 Feasible masks on a fixed DAG

[CutOptimal](../Aurora/Rewrite/CutOptimal.lean) proves `CutDp.searchMinBackendCostCuts_optimal`. If the search summary returns `(winner, peak)`, every competitor satisfying `checkCutFeasible` and `outputsCovered` for that DAG, cap and output policy has `dagBackendCost` at least the winner’s under the same backend specification. Width exhaustion means unknown. Changing the graph or price model changes the problem.

[`searchProjectedCuts_optimal`](../Aurora/Rewrite/OpticProjection.lean) applies this comparison after successful projection and search on a regime-specific hypergraph. `searchProjectedCuts_core` relates the selected mask to committed cells and evaluation on length-matched inputs.

### 3.2 Wire lengths and execution cost

- [`encodeAurmWithFlags_size`](../Aurora/MicroKernel/AurmRoundtrip.lean) requires `wireFits`. Bytes equal 38 + 8 per environment entry + the summed sizes of CAM nodes, conversions, ground nodes, rules and derivations.
- [`encodeEnvelopeWords_length_eq`](../Aurora/Target/Envelope.lean) gives six header words, the encoded parameter and layout vectors and eight more words. `encodeEnvelopeWords_byteLen_eq` multiplies by eight. [`encodeCalldata_length`](../Aurora/Target/BoundKernels.lean) gives 32 bytes per element.
- A generic description-derived encoder still needs cursor consumption and length proofs. Static committed elements, machine instructions, memory traffic and measured gas or compute units each require their own accounting.

### 3.3 Spectral Mean-Width routing

[`spectralFloorNd_bounds_multi_axis_cuts`](../Aurora/Rewrite/PresheafLattices.lean) bounds twice the summed axis-cut capacities by weighted doubled L1 wire lengths and L1 triangle perimeters. Constant placement can make this zero.

For a two-dimensional placement, `spectral_pinning_routing_control_bound` takes a capacity-respecting `Routes` witness and successful `normalizedPins` checks. It derives a positive lower bound from pair energy and squared pinning margin, bounding scaled squared octilinear price and scaled weighted Euclidean Laplacian energy from below. A general Euclidean mean-width floor and a certified gap to a candidate route remain open.

[`verifyWordProgress_sound`](../Aurora/Rewrite/AurmCertEmit.lean) checks a different claim for the supplied placement. Successful replay gives a certified rewrite, checked word facts, strictly lower heat and strictly lower combined heat and routing cost. This establishes improvement without claiming proximity to an optimum.

---

## 4. Human Architecture + Two-Gear Replayable Certificate Search

First search within a fixed rule set, replay the winning equality and check directed cost. If a new rule is needed, establish its semantic interpretation and trust requirements before using it. A search timeout gives no lower bound.
