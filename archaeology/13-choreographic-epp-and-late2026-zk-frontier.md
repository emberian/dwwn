> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative. In particular, `SuperNeo`, `LaBinius`/`LaBRADOR`, `IronSpartan` double-masking, and `LogUp*` were retired from Aurora's normative TCB by [`archaeology/18`](18-proof-coldwater-dww-tricks-and-external-specs.md)'s primary-source QROM and benchmark audit.

# 13 — Mode-Indexed Choreographic Programming (`AuroraChoreo`), Mechanized Endpoint Projection, and the Late-2026 ZK/IOP/leanVM Frontier

**Position in stack:** Multi-party & multi-phase protocol synthesis, verified Endpoint Projection (`EPP`), and late-2026 cryptographic proof-machine upgrades (`L1c`–`L2d`–`L5` vertical bridge).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 05: Bunched UC & Agility](../foundations/05-uc-agility-evolution-and-open-world.md) · [Proof Machine 02: Oracle Algebra & Hiding](../proof-machine/02-oracle-algebra-and-hiding.md) · [Proof Machine 03: Multi-Algebra Backends](../proof-machine/03-multi-algebra-backends.md) · [Proof Machine 04: Receivers & Chain Verifiers](../proof-machine/04-receivers-recursion-and-chains.md) · [Semantic OS 03: CoReceipts & Soonvars](../semantic-os/03-open-world-soonvars-and-portals.md) · [Protocols 01: Authmesh & pqtlsn](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md) · [Protocols 02: Verifiable & Confidential AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [Archaeology 08: Polygraphs & Cut Elimination](08-polygraphic-3cells-and-cut-elimination.md)

> **Host decision · 2026-12-19**
> Because `dwwn` develops inside **Lean 4 (Lean 4.37+)**—using Lean's module-system opacity (`module` / `public import` / `@[expose] public section`) to host `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G`) alongside constructive `Qsag/Oracle` reductions and Wood LNL NbE staging down to `L_SkewRig`—both of late-2026's landmark mechanized choreographic frameworks (**`Verified-zkEVM/ArkLib`'s Dec 2026 `Interactive/Choreo`** and **`Cslib`'s July 2026 `Mech`, `arXiv:2607.15174`**) live in **the exact same host language**, requiring zero cross-prover translation.

---

## 1. Manual Proof Mountain #3: Why Binary Chu Dualization Leaves 30,000+ LoC of Multi-Party State-Machine Glue

In [Archaeology 08 §5.3](08-polygraphic-3cells-and-cut-elimination.md) and [Proof Machine 04 §2](../proof-machine/04-receivers-recursion-and-chains.md), polarized Chu session dualization ($\mathcal{D}_{\text{recv}} : P_d \mapsto R_d$) eliminated hand-written verifiers for **2-party synchronous public-coin IOPs** where one honest prover interacts sequentially with one passive public-coin verifier.

Yet auditing `dregg-winter-workshop` and `qsag` exposes a massive residual proof mountain—**over 30,000 LoC of hand-authored per-role state machines, manual deadlock/progress arguments, manual transcript-order guards, and manual protocol-fidelity bridges**—the moment an interaction involves **more than two roles**, **phased or asynchronous Data Availability handoffs**, **census-parametric $(t, N)$ threshold quorums**, **multi-way branching**, or **rushing adversarial scheduling**:

| Multi-Party / Multi-Phase Subsystem | Existing Lean Modules & Scale | Manual Per-Role State-Machine & Proof Burden Paid Today |
|---|---|---|
| **General `(t, N)` Threshold MPC & UC Execution** | `Qsag.Protocol.Threshold.ThresholdMpc` (`6,991` LoC), `Qsag.Exec.InteractiveUcEngine` (`5,031` LoC), `ThresholdMlDsaAndToprf/*` | Separate `PartyState`, coordinator/router transition functions, manual message-tag demultiplexing, manual round-synchronization invariants, and post-hoc transcript composition lemmas. |
| **Pure-Keccak `(t, N)` `Cut-the-Hash` & `BeltLatch`** | `Dsig.Crypto.CutTheHash` (`1,232` LoC), `Qsag.Custody.*` | Hand-coded ceremony phases (`CommitMask → CheckMac → OpenPermit → ReleaseChainStart`), manual finite-sum involution (`qsum_bij_eq`) proving pre-open abort zero-leakage (`SD = 0`), and separate `BeltLatch` quorum-intersection (`2t > N + f`) state machines. |
| **Offline-Alice `CoReceipt` + `@PublicDA` + Bob `JointOpening`** | `PanZk.Bushel.CoReceipt` (`949` LoC), `Dsig.Spine.JointOpening` (`477` LoC), `Dsig.Category.BlindedPortZk` | Four separate artifacts (`PendingForm`, `CounterpartyFill`, `assembleCoReceipt`, `BatchCoReceipt`) written by hand; `JointOpening.lean` proves abstract linear-code batching (`joint_claims_sound`) **with zero synthesized phased receiver** (*"No receiver of a phased opening exists, in Rust or compiled"*). |
| **3-Party `CapTP` `WormholeHandoff` & Pipelined Promises** | `PanZk.Bushel.CapTpVatMesh` (`783` LoC), `PanZk.Bushel.IdealVatWorld` | Hand-coded 3-vat (`Vat A → Vat B → Vat C`) introduction messages, transitive `MembraneId` wrapping proofs, and 4-vertex `DagPcd` promise-pipelining (`a <- b() <- c()`) causal-diamond state transitions. |
| **1-RTT & `O(1)`-Online-MPC `pqtlsn` Notaries** | `PqTlsn.{OneShotKeyShare, Circuit.Release, Circuit.Agree}`, `PqTlsnGames.KeyScheduleOpen` | Separate client, `(t, N)` notary seat, and server transcript state machines for committing inbound TLS ciphertext digests `H(req_ct, C_0..C_m)`, threshold-signing the frozen transcript, and gating `K_server` key-share release. |
| **`DRGWIBE1` Witness-KEM & `coAkita71` Collaborative Folding** | `PanZk.Authmesh.*`, `Hfhss.ThresholdQuorumPhaseSim` | Per-seat `Ring71` smudged share generation gated on $\Pi_{\text{wf}}$ shortness verification, `ML-KEM-1024`-blinded share delivery, 64-byte `seed_i` self-proving fault attribution, 1st-claim graduation, and `MaliciousTreeRam` Stage-1 barrier synchronization. |

### Why Binary Chu Dualization Alone Cannot Collapse This Mountain

Binary session dualization flips positive sends ($!A$) to negative receives ($?A$) across **one** 2-endpoint channel. It lacks five structural mechanisms required by real cryptographic systems:
1. **No $N$-Role Endpoint Projection (`EPP`):** With roles $\{r_1, \dots, r_m\}$ ($m \ge 3$), an action `r₁.e → r₂.x` projects to a send at $r_1$, a receive at $r_2$, and **an erased no-op (with branch merging!) at every uninvolved role $r_k \notin \{r_1, r_2\}$**.
2. **No Multi-Way Knowledge-of-Choice (`KoC`) Merge:** When Vat A or a coordinator branches on a local check (`Hit` vs. `Miss` in `ObliviousNaming`, `Mode 0` vs. `Mode 1` slash, or `BatchCoReceipt` slot count), downstream roles whose behavior differs across branches must learn the choice without cascading binary broadcasts or deadlocking uninvolved seats.
3. **No Asynchronous Partial Projection (`freezeCut` at `@PublicDA`):** In `CoReceipt`, Alice executes her prefix at $t_0$, writes masked `ZKU1` Reed–Solomon strips to `TensorZoda` Data Availability plus `< 1 KB` `PendingForm`, and **disconnects permanently** before counterparty Bob even exists at $t_1 > t_0$.
4. **No Census-Parametric `(t, N)` Quorums or Rushing-Adversary Choice:** Threshold protocols are parameterized over symbolic `(t, N)` (`2t > N + f` or `t ≤ N`), where a rushing network adversary nondeterministically resolves which $t$-subset of seat replies arrives first (`C₁ +_Adv C₂`) and may abort mid-round before an `OpenPermit` barrier.
5. **No Decoupling of Prover Witness Computation from Computable Multi-Target Verifiers:** If the honest prover's witness or simulator touches ghost structures or randomized sampling, naive dualization couples the verifier's definition to the prover's types.

---

## 2. Forensic Audit of the Two 2026 Lean 4 Choreographic Breakthroughs

Two independent mid/late-2026 Lean 4 developments solved complementary halves of this problem. Inspecting their exact primary sources reveals both what we inherit directly in Lean 4.37 and the exact gaps `AuroraChoreo` bridges.

### 2.1 `Verified-zkEVM/ArkLib` `Interactive/Choreo` (Quang Dao et al., Dec 2026)

Landed across Dec 2026 PRs `#1713`, `#1715`–`#1719`, `#1755`, `#1756`, `#1758`, `#1765`, `#1771`, `#1781`, and `#1802` (`ArkLib/Interactive/Choreo/*.lean`, design records `D13`–`D23`), `ArkLib`'s `Choreo` rebuilt interactive oracle reductions around six sharp Lean 4 mechanisms:

1. **Zero-Cast Definitional Mode Indexing (`Context.lean`):**
   ```lean
   inductive Mode : Type where | plain | oracle

   @[reducible] def Mode.Poly : Mode → PFunctor.{1, 0}
     | .plain  => PlainPoly
     | .oracle => OraclePoly

   abbrev Mode.Tree (m : Mode) : Type 1 := FreeM m.Poly Unit
   ```
   `Mode.Tree .plain` is *definitionally* `ProtocolSpec` and `Mode.Tree .oracle` is *definitionally* `OracleProtocolSpec`, eliminating universe lifts and `Eq.rec` casts across protocol trees.
2. **Right-Growing `OracleScope` & Linear `PrefixOf` Resolution (`Context.lean`):**
   Instead of flattening committed tables into a reducible sum of bundles (which triggers exponential typeclass backtracking), `OracleScope` is an inductive spine `.base B | .extend c B` with a two-instance `PrefixOf c₁ c₂` class (`PrefixOf.refl` at high priority, `PrefixOf.left` stepping back along `.extend`). Every `sendOracle X I` extends the scope on the right and hands the continuation a first-order `OracleHandle c o := OracleMap c.bundle o.bundle` carrying `{ f, impl, law }`—usable identically by pure `#eval` testing and oracle verification.
3. **Three-Interpreter `VerifierComp` (`Context.lean`):**
   `VerifierComp c α` (`pure | queryThen | checkThen`) is a first-order `LawfulMonad` (enabling standard Lean `do` blocks and `for` loops via `eval_forIn` / `eval_foldlM`) with three proved-equivalent interpreters: pure `eval` (`#eval` / `dsimp`-reducible), early-aborting `run`, and check-free `value` (`simulate_run`, `simulate_value`).
4. **Prover Private State Isolated as Type Indices + `Choreo.Public` Erasure (`Basic.lean`, `Public.lean`):**
   In `Choreo m c Out P Q StmtOut p` (6 constructors: `finish`, `send`, `sendOracle`, `challenge`, `proverUpdate`, `verifierRun`, with `check` as a derived `def`), the honest prover's private state types `P, Q` appear **solely as type indices**, never as binders in scope. Thus no verifier check can ever read private witness state. Furthermore, `Choreo.toPublic` strips all prover message functions and `proverUpdate` steps into a 5-constructor `Choreo.Public` type on which `verifier` and `oracleVerifier` are defined—so **two scripts with identical public projections have definitionally identical verifiers (`oracleVerifier_eq_of_toPublic_eq`), and a noncomputable prover never infects verifier computability**.
5. **Unconditional Endpoint Projection, Oracle Erasure, & Compositional RBR / Duplex-Sponge FS (`Projection.lean`, `Erase.lean`, `FiatShamir.lean`, `DuplexSponge/Compiler.lean`):**
   - *EPP:* `oracleReduction_runOutcome_eq_jointRun` and `reduction_run_eq_jointRun` prove unconditionally by structural induction (zero parametricity axioms) that running the projected prover against the projected verifier equals centralized `jointRun`.
   - *Oracle Erasure:* `Choreo.erase` threads `d : c.bundle.Data` so `.sendOracle` erases definitionally to `.send` on `p.toPlain`, satisfying `(oracleVerifier s).toPlain = verifier (erase s)` (`toPlain_oracleVerifier_eq_verifier_erase`).
   - *Security & FS:* `RBRSoundnessTree` (`#1715`), `Choreo.ContextLift` (`#1755`), countdown `repeatDown` (`sumcheck_succ` holds by `rfl` with zero `Fin` arithmetic casts in `#1756` Sumcheck and `#1758` Binary BaseFold!), state-restoration bridge `fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` (`#1765`), and `[CO25]` salted `Reduction.duplexSpongeFiatShamir`.

**Where Upstream `ArkLib/Choreo` Stops Short—and How We Vendor & Decouple Our Own `Choreo` Core into `dwwn` (Lean 4.37+):**
- **Strictly 2-Party (`Prover` / `Verifier`):** Upstream `ArkLib/Choreo` models two endpoints; it does not yet project 3-role offline `CoReceipt`s, 3-vat `CapTP` handoffs, or `(t, N)` threshold committees (`Cut-the-Hash`, `DRGWIBE1`, `pqtlsn`, `coAkita71`).
- **Surgical Severing of `VCVio` & `ENNReal` (`Classical.choice`) Along the `M_0 < G` Mode Wall:** Auditing the exact import graph of all 19 `ArkLib/Interactive/Choreo/*.lean` modules (already authored in `v4.36.0` `module` / `public import` / `@[expose] public section` style, together with PRs `#1781`–`#1787` `Sumcheck/{Codec, CodecEvals, CodecRound, ZeroCheckGruen}`, `#1791` tuple handles, `#1794`/`#1796` zero-evading `eq`/independent `GeneratorBatch`, and `#1797`) reveals that **`VCVio` (`ProbComp`/`OracleComp`) and Mathlib's `ENNReal` (`ℝ≥0∞` + `MeasureTheory` + `Classical.choice`) never enter the public verifier AST or `VerifierComp.eval`!** They enter at only two narrow seams:
  1. Prover move functions (`P → c.bundle.Data → ProbComp ((x : X) × P' x)`) and `jointRunAux` (`OracleComp`);
  2. RBR error denominators typed in `ℝ≥0∞` (`ENNReal`) in `Soundness.lean`, `Knowledge.lean`, and `FiatShamir.lean`.
- **Direct Monorepo Vendoring Plan (`0 VCVio`, `0 ENNReal`, `0 Classical.choice` in `M_0 → L_SkewRig`):**

| Vendored `ArkLib` Subtree | Target Mode in `dwwn` (Lean 4.37+) | Exact Decoupling Transformation |
|---|---|---|
| `Interactive/Choreo/{Context, Public, Basic, Projection, Erase, Composition, BindLaws, Lift, Repeat, Notation}.lean` | **`M_0 → L_SkewRig`** (`0 Classical.choice`, `0 Mathlib`!) | Replace external `PolyFun` with a 90-line self-contained `PFunctor.{1,0}` / `FreeM` spine; replace `ProbComp` with `Qsag/Oracle`'s constructive finite lazy `CoinTree` (`Id` on deterministic provers); extend `Choreo` to multi-role `Role` + `Mech` `⊔`-merge. |
| `ProofSystem/Sumcheck/{Codec, CodecEvals, CodecRound, CodecLoop, EqFactored, ZeroCheckGruen}` & `BinaryBasefold/{Algebra, Domain, Protocol}` + `AffineCombiner/FoldingComputable` | **`M_0 → L_SkewRig`** (`0 Classical.choice`) | Swap boxed `CompPoly` arrays for unboxed `SkewRig` `Slice F` / `Aff_E(Cell)` carriers so Wood LNL NbE stages `Public.compile` directly into C99, WASM, `CycleSound`, `Jaune` EVM, and `trjitt` SBPFv3, and add the `VEIL Hid<E>` coeffect handler. |
| `Interactive/Security/RoundByRound/Tree` (`RBRSoundnessTree`), `#1794`/`#1796` `GeneratorBatch`, & `DuplexSponge/Compiler` | **`M_0` (exec) + `G` (proofs)** (`0 ENNReal`!) | Replace `ε : ChallengeNode → ℝ≥0∞` with `Qsag/Oracle`'s constructive `badCard : ChallengeNode → Nat` (`Nodup`-list pigeonhole bounds + exact rational `RatBound`) and weld directly to `Qsag.Oracle.{FiatShamir, PrefixMerkleExtraction, SpongeTwoWayIndifferentiability}`. |
| `Data/CodingTheory/ReedSolomon/.../AffineCombiner/Folding.lean` (`1ef6ff47c`, `[CWYZ26]` Thm 5.2) & `ReedMuller/AffineCombiner/Theorem.lean` (`[CWYZ26]` Thm 7.1) | **Ghost Mode `G`** | Algebraic-closure interpolants (`E := AlgebraicClosure F`, `IsAlgClosed.lift`) and Pellikaan–Wu / Hilbert-polynomial bounds remain untouched in `G`, exporting only finite `Nat` exceptional-set cardinalities `#Ex ≤ B` across $\uparrow^G_{M_0}$ with **zero** `noncomputable` contagion! |

### 2.2 `Mech: Mechanised Choreographic Programming` in Lean 4 (Qin, Peressotti, Montesi, `arXiv:2607.15174`, July 2026)

Archived in `2026-mech-mechanised-choreographic-programming-2607.15174` (40,000+ LoC in Lean 4 upstreamed into `Cslib/Languages/Mech/Choreography/`), `Mech` is the first machine-checked choreographic theory combining **general multi-way branching**, **process-polymorphic general recursion**, and **choreographic nondeterminism**:

1. **Computable `FinFun` Networks (`A →_f B`):** Replaces Mathlib's `noncomputable` `Finsupp` with computable finite-support maps (`supp(N)` decidable), forming a disjoint-support partial commutative monoid `(Net, |, 0)` aligned directly with `dwwn`'s spatial `*`-bunch $\Delta$.
2. **Total Join-Semilattice Full Merge `(Process?, ⊔)` & Branching Order `⊒`:**
   - Multi-way external choice `p & { l_i : P_i }_{i ∈ I}` is represented as a strictly label-sorted list, making full recursive merge `⊔ : Process? → Process? → Process?` an executable merge-sort join (`SemilatticeSup` in Lean 4) satisfying the sequential-composition exchange law:
     $$(P_1 \sqcup P_2) \mathbin{\#} (Q_1 \sqcup Q_2) \;\sqsupseteq\; (P_1 \mathbin{\#} Q_1) \sqcup (P_2 \mathbin{\#} Q_2)$$
   - Whenever principal `p` branches locally (`if p.e then C₁ else C₂`), EPP projects every other role `r ≠ p` to `⟦C₁⟧_r ⊔ ⟦C₂⟧_r`—automatically propagating Knowledge of Choice (`KoC`) only to roles whose observable behavior differs, with zero redundant broadcasts to unaffected roles!
3. **Deadlock-Free Choreographic Nondeterminism (`C₁ +_p C₂`) via Choice Maps `ζ`:**
   - Mechanizing Montesi (2023)'s textbook semantics in Lean 4 uncovered **two real counterexamples** (Examples 3.4 & 3.5: nested joint choices `(p.1 → q.x +_q p.1 → q.y) +_p ...` and uninvolved choice resolvers `(p.x := 42 +_q p.x := 42) ; p.7 → q.y` deadlocked!).
   - `Mech` fixes both by equipping LTS labels $\mu = (\rho, \zeta)$ with a finite choice-path map $\zeta : \mathsf{PName} \to_f \mathsf{List}\;\mathsf{ChoiceLabel}$ plus `skip@p` / `0 + 0 ; P ⟶ P` garbage collection, proving multi-step **EPP Completeness** (Thm 6.3), **EPP Soundness** (Thm 6.4), **Communication Safety** (Thm 7.2), and **Deadlock-Freedom** (Thm 7.4).
4. **Synchronization-Free Concurrent Recursion Entry (`q : X(p⃗).C'` & Coherence `C ∝ 𝒞`):**
   Processes enter recursive procedures `X(p⃗)` concurrently without a global barrier (unlike Pirouette/Quick Change), tracked semantically via runtime continuations `q : X(p⃗).C'` satisfying `C ∝ 𝒞`.

**Where `Mech` Stops Short for `dwwn`:**
- Synchronous point-to-point value passing over untyped `Val` only: no asynchronous `@PublicDA` half-cut freezing, no census-indexed `Fin N` role families, no oracle/commitment handles, no secrecy coeffects (`Hid_π` vs. `Share_i`), and no RBR/QROM or UC probability bounds.

---

## 3. `AuroraChoreo`: Mode-, Principal-, and Secrecy-Indexed Oracle Choreographies in Lean 4.37

`AuroraChoreo` welds `ArkLib/Choreo`'s zero-cast mode/scope/public-projection architecture and `Mech`'s computable `FinFun` full-merge multi-party `EPP` directly into `AuroraCore`'s 4-mode polarized bunched kernel `(L_SkewRig ⇄ K_μ~μ) < M_0 < G`.

### 3.1 Enriched Role, Location, and Secrecy Modalities

Every participant or storage locus in `dwwn` is an inhabitant of one structured role universe:

```lean
/-- Structured protocol principals and asynchronous loci in `AuroraChoreo`. -/
inductive Role : Type where
  | prover    (π : PrincipalId)                        -- Single or multi-prover witness holder
  | verifier                                           -- Public / designated verifier receiver
  | publicDA                                           -- Append-only TensorZoda / L1 availability medium
  | seat      (cid : CommitteeId) (N : Nat) (i : Fin N)-- i-th custodian in a general (t, N) cohort
  | vat       (vid : VatId)                            -- Sovereign Lair / CapTP capability actor
  | adversary (cid : CommitteeId) (t N : Nat)          -- Rushing network / quorum scheduler (f ≤ N - t)
  deriving DecidableEq, Repr
```

Values located at role `r` carry a **Secrecy & Integrity Modality** $\kappa$ alongside their `SkewRig` `FIPGrade` $q \in \{\mathsf{zero}, \mathsf{uniq}, \mathsf{lin}, \omega\}$:

| Located Modality | Meaning in `AuroraCore` | Allowed Direct Targets (`canFlow κ r_dst`) |
|---|---|---|
| `A @ Prover(π)[Hid π ; q]` | Private witness / advice / `PadSlot` tape in $\Delta_\pi$ | `Prover(π)` only! Must pass through `sendOracle`, `maskSend (Hid<E>)`, or `sealPort` to cross into `@Verifier` / `@PublicDA`. |
| `A @ Verifier[Pub ; ω]` | Public statement, transcript message, or drawn coin $\mathsf{Coin}_{\mathcal{S}}$ in $\Phi$ | Broadcast-readable by all active roles after causal cone $\mathcal{S}$. |
| `A @ PublicDA[Codeword Enc ; ω]` | Systematic `TensorZoda` / `PrefixBinPcs` / `Whir` encoded strip + header | Readable on demand (`pullFiber`) by offline/later counterparties & verifiers. |
| `A @ Seat(c, N, i)[Share c t ; lin]` | Threshold Shamir / additive / Silent-PCG VOLE share + IT-MAC | Local seat algebra only; **cannot** convert to `[Pub]` without `OpenPermit(b) :^lin @Seat(c, N, i)`! |
| `OpenPermit(b) @ Seat(c, N, i)[Pub ; lin]` | Linear barrier token minted *only* after quorum `t` MAC / $\Pi_{\text{wf}}$ checks pass | Consumed linearly by `openShare`—making premature unblinded release a **static type error**! |

**Automatic State Disjointness via Spatial Bunching:** In `AuroraCore` ([Foundations 05 §2.2](../foundations/05-uc-agility-evolution-and-open-world.md)), the global choreographic memory context factors across the spatial `*`-bunch as $(\Phi_{\text{pub}} \mathbin{;} \Asterisk_{r \in \mathsf{Roles}} \Delta_r)$. A `localStep` at role `r` frames solely over $(\Phi_{\text{pub}} \mathbin{;} \Delta_r)$—eliminating quadratic SSPROVE-style disjointness lemmas by typing.

### 3.2 Core Syntax & Lean 4.37 Kernel Blueprint (`Aurora.Choreo`)

Generalizing `ArkLib/Choreo`'s private-state type-index invariant from one prover `(P, Q)` to a **role-indexed state family** `StIn StOut : Role → Type` guarantees at the Lean 4.37 type level that `@Verifier` (and `toPublic`) has **zero access** to any prover's, seat's, or vat's private state:

```lean
module

public import Aurora.Core.Modes
public import Aurora.Poly.CausalCoins
public import Qsag.Oracle.FiatShamir

@[expose] public section

namespace Aurora.Choreo

/-- Oracle & DA scope growing on the right (inheriting ArkLib's O(depth) linear `PrefixOf`). -/
inductive Scope : Type 1 where
  | base   (B : OracleBundle) : Scope
  | extend (c : Scope) (owner : Role) (slot : OracleSlot) (cone : Finset EventId) : Scope

/-- First-order verifier computation polymorphic over `Alg : VerifierAlg E`
    (`Plain E` for transparent; `VeilHid E = Aff_E(PadSlot)` for zero-knowledge)
    and `[D21]` `(Codec, Rule)` sumcheck checks, stageable directly to `TermL`! -/
inductive VerifierCompL (c : Scope) (E : AlgSort) : Type → Type 1 where
  | pure       : α → VerifierCompL c E α
  | queryFiber : [PrefixOf c₀ c] → OracleHandle c₀ o → TermL o.Query →
                 (TermL o.Resp → VerifierCompL c E α) → VerifierCompL c E α
  | checkRule  : (name : String) → SumcheckRule E m → SumcheckCodec E deg →
                 TermL E → TermL (MsgCarrier deg) → VerifierCompL c E Unit → VerifierCompL c E α
  | checkZero  : (name : String) → AffExpr E → VerifierCompL c E α → VerifierCompL c E α

/-- Mode-, Principal-, and Secrecy-Indexed Choreography over `(L_SkewRig ⇄ K) < M_0 < G`. -/
inductive Choreo (m : Mode) :
    (c : Scope) → (Out : OracleBundle) →
    (StIn StOut : Role → Type) → (StmtOut : Type) →
    (cone : Finset EventId) → m.Tree → Type 1 where

  /-- Terminal verifier decision + output oracle routing. -/
  | finish (outMap : OracleMap c.bundle Out) (dec : VerifierCompL c E StmtOut) :
      Choreo m c Out St St StmtOut cone (.pure ())

  /-- Local computation at role `r` in bunched `(Φ ; Δ_r)` (`0` wire traffic, invisible to `toPublic`). -/
  | localStep (r : Role) (step : StIn r → c.readableBy r → DetOrProb (StMid r))
      (k : Choreo m c Out (updateRole StIn r StMid) StOut StmtOut cone p) :
      Choreo m c Out StIn StOut StmtOut cone p

  /-- Point-to-point or broadcast value transfer `r_src → r_dst` gated by `canFlow κ r_dst`. -/
  | comm (ev : EventId) (r_src r_dst : Role) (X : Type) [WireCodecL X]
      ( flowOk : CanFlow κ r_src r_dst = true )
      (compute : StIn r_src → DetOrProb (X × StMid r_src))
      (deliver : X → StIn r_dst → StMid r_dst)
      (k : (x : X) → Choreo m c Out (update2 StIn r_src r_dst StMid) StOut StmtOut
             (if r_dst == .verifier then cone ∪ {ev} else cone) (rest x)) :
      Choreo m c Out StIn StOut StmtOut cone (m.commNode r_src r_dst X rest)

  /-- Commit an oracle or `TensorZoda` DA table (`root || ood` absorbed atomically into `cone`!). -/
  | sendOracle (ev : EventId) (r_src : Role) (X : Type) (I : OracleInterface X)
      (commit : StIn r_src → c.readableBy r_src → DetOrProb (X × StMid r_src))
      (k : OracleHandle (.extend c r_src ⟨X, I⟩ (cone ∪ {ev})) ⟨X, I⟩ →
           Choreo .oracle (.extend c r_src ⟨X, I⟩ (cone ∪ {ev})) Out
             (updateRole StIn r_src StMid) StOut StmtOut (cone ∪ {ev}) rest) :
      Choreo .oracle c Out StIn StOut StmtOut cone (.oracle X I rest)

  /-- Public-coin / DuplexSponge challenge draw; records causal cone `cone` on the coin wire! -/
  | challenge (C : CoinSpace)
      (k : CoinVal C cone → Choreo m c Out StIn StOut StmtOut cone rest) :
      Choreo m c Out StIn StOut StmtOut cone (m.challenge C.Carrier rest)

  /-- Inline staged verifier computation (`Plain` or `VEIL Hid<E>`). -/
  | verifierRun (prog : VerifierCompL c E α)
      (k : α → Choreo m c Out StIn StOut StmtOut cone p) :
      Choreo m c Out StIn StOut StmtOut cone p

  /-- Multi-way knowledge-of-choice branch at `r_dec`; EPP merges all `r ≠ r_dec` via `Mech` `⊔`! -/
  | branch (r_dec : Role) (L : Type) [Fintype L] [LinearOrder L]
      (pick : StIn r_dec → L)
      (arms : (ℓ : L) → Choreo m c Out StIn StOut StmtOut cone (pArm ℓ)) :
      Choreo m c Out StIn StOut StmtOut cone (m.branchNode r_dec L pArm)

  /-- Census-parametric `(t, N)` parallel seat step + rushing-adversary quorum selection (`ζ`). -/
  | quorumStep (cid : CommitteeId) (t N : Nat) (hQuorum : 1 ≤ t ∧ t ≤ N)
      (seatMsg : (i : Fin N) → StIn (.seat cid N i) → DetOrProb (ShareMsg × StMid i))
      (verifyShare : Fin N → ShareMsg → Bool) -- e.g. Π_wf shortness or Silent-PCG MAC check!
      (k : (S : Finset (Fin N)) → (hCard : S.card ≥ t) →
           ((i : S) → ShareMsg) →
           -- Mints linear `OpenPermit` ONLY on verified quorum `S`!
           Choreo m c Out (grantOpenPermit cid S StIn StMid) StOut StmtOut cone rest) :
      Choreo m c Out StIn StOut StmtOut cone (m.quorumNode cid t N ShareMsg rest)

  /-- Asynchronous Subtractive Half-Cut (`A \ B`): freezes `r_off` onto `@PublicDA` (`PendingForm`
      + `ZKU1` `TensorZoda` strips) so `r_on` completes `JointOpening` while `r_off` is offline! -/
  | freezeCutDA (ev : EventId) (r_off r_on : Role) (Port : Type) [WireCodecL Port]
      (guard : ResidualMembrane Port)
      (legOff : Choreo .oracle c MidA StIn StMidA (PendingForm Port) (cone ∪ {ev}) pOff)
      (legOn  : PendingForm Port → OracleHandle (.extend c .publicDA zodaSlot (cone ∪ {ev})) zodaSlot →
                Choreo .oracle (.extend c .publicDA zodaSlot (cone ∪ {ev})) Out
                  StMidA StOut StmtOut (cone ∪ {ev}) pOn) :
      Choreo .oracle c Out StIn StOut StmtOut cone (pOff.asyncSeq pOn)

end Aurora.Choreo
```

### 3.3 Unifying All Three Protocol Families in One Choreographic Language

#### Family I — Multi-Phase 2-Party IOPs (`BitZ v4` + `[D21]` `(Codec, Rule)` + `JointOpening`)
Written as one `AuroraChoreo` script using `repeatDown` (countdown on remaining variables `k : Nat`, so `sumcheck_succ` holds by `rfl` with **zero `Fin` casts**, following `ArkLib D13` §6):
1. `h₀ ← sendOracle ev₀ (.prover π) Table0 zodaPcsIface commitPhase0` absorbs `(root₀ || ood₀)` into $\mathcal{S}_0 = \{\mathsf{ev}_0\}$.
2. `c₀ ← challenge GF2_192` squeezes Phase-0 `MappedSumcheck` challenges with static causal cone $\mathcal{S}_0$.
3. `h₁ ← sendOracle ev₁ (.prover π) CarryTable1 zodaPcsIface (commitPhase1 c₀)` commits adaptive Phase-1 carries into $\mathcal{S}_1 = \{\mathsf{ev}_0, \mathsf{ev}_1\}$.
4. `verifierRun` runs `[D21]` `checkRule` rounds (`Gruen` rule + `omitCoeff 1` compressed codec—eliding redundant per-round checks automatically via `Codec.Determines`!).
5. `γ ← challenge AffineComb192` draws `[CWYZ26]` affine-combiner batching coins **strictly after** $\mathsf{ev}_1 \in \mathcal{S}_1$ (attempting to draw `γ` before `h₁` fails `checkCoinSupportCones` at compile time!), followed by **one** staggered `JointOpening` query phase across `(h₀, h₁)`—automatically synthesizing the phased `L_SkewRig` receiver that `Dsig.Spine.JointOpening` previously lacked!

#### Family II — Asynchronous 3-Role `Alice (offline) → @PublicDA → Bob` `CoReceipt`s
Previously split across `CoReceipt.lean` (`949` LoC) and `JointOpening.lean` (`477` LoC), an offline swap or capability handoff is **one** `freezeCutDA` choreography $C_{\text{swap}}$ over roles `{.prover Alice, .publicDA, .prover Bob, .verifier}`:
- **Partial EPP at $t_0$ (`⟦C_swap⟧_{.prover Alice}`):** Projects `legOff` alone! Alice specializes `guard` via 1st-Futamura (`vkResidual`, leaking `0` private topology bits), masks her Phase-0 table $T_A$ with `ZKU1` coset pads + `J = 16` uniform rows, pushes systematic `GF(2^64)` `TensorZoda` strips to `@PublicDA`, emits `< 1 KB` `PendingForm`, and **terminates (`0`)**.
- **Residual EPP at $t_1 > t_0$ (`⟦C_swap \ Alice⟧_{.prover Bob}`):** Takes `PendingForm` + the `@PublicDA` `OracleHandle`, supplies balancing witness $T_B$ (`delta_B = -delta_A` or 8-slot coend `BatchCoReceipt`), draws batching coins $\gamma$ *after* `root_B`, and executes `JointOpening` by pulling Alice's masked fiber symbols straight from `@PublicDA`!
- **Verifier EPP (`⟦C_swap.toPublic⟧_{.verifier}`):** Synthesizes **one** normal-form `L_SkewRig` phased `JointOpening` verifier checking `PendingForm`, `vkResidual`, `root_B`, and the combined codeword $w_A + (\alpha + \beta x) w_B$ in a single proof!

#### Family III — General `(t, N)` Rushing-Adversary Threshold & 3-Party Protocols
Every multi-party ceremony in `dwwn` collapses to one census-parametric `AuroraChoreo` script whose per-seat state machines `⟦C⟧_{.seat cid N i}` are generated by `EPP`:
1. **`Cut-the-Hash` + `BeltLatch` Custody (`2t > N + f`):**
   - Step 1: `quorumStep` collects $t$-of-$N$ `BeltLatch` monotone epoch-interval votes; rushing `.adversary` picks arriving quorum $S_1$ via choice-map $\zeta_1$ (`2t > N + f` proves $S_1 \cap S_1'$ intersects at an honest monotone latch).
   - Step 2: `quorumStep` runs the 4 Silent-PCG Keccak PRF/chain rounds on masked wires `x ⊕ r`, verifies IT-MAC shares `verifyShare`, and mints linear `OpenPermit` **only** on `true` (`false` takes the `.abort` branch, where `OpenPermit` is uninhabited so chain starts *cannot* be opened—giving `SD = 0` abort privacy structurally!).
2. **`DRGWIBE1` Unregistered Witness-KEM (`64 B` L1):**
   - Claimant broadcasts `(u_hash, ek_ephem, ct_wibe, Π_wf)`. Each `Seat(c, N, i)` runs `verifyShare` checking `Phi71LnpLiteZk` shortness $\Pi_{\text{wf}}$ + per-`(gate_id, u_hash)` one-time dedup latch, mints `OpenPermit`, encapsulates its smudged `Ring71` decryption share under `ek_ephem` (`ML-KEM-1024`, `0` passive observer leak) alongside its deterministic `seed_i` commitment (enabling 1-tx 64B `SLASH_ATTRIBUTED_FAULT` if malformed), and triggers atomic 1st-claim graduation into `ObliviousDirectory`.
3. **`pqtlsn` `O(1)`-Online-MPC Notary:**
   - Seats run 6-SHA256 handshake/request MPC; server streams encrypted SSE chunks `C_0..C_m` (`Connection: close`) committed into transcript digest `d_resp`; `quorumStep` checks threshold `ML-DSA` signature freeze on `d_resp` before minting `OpenPermit` to reveal `K_server` to the client for local microsecond ZK proving.
4. **`coAkita71` Malicious-Quorum Inference & `CapTP` 3-Party `WormholeHandoff`:**
   - `coAkita71` sequences `Two-Plane rns_trunc` (`Fp61 × Fm61` MACs) and `MaliciousTreeRam` DORAM reads behind a `quorumStep` Stage-1 `OpenPermit` barrier, concluding with collaborative `Ring71` folding.
   - `CapTP` `WormholeHandoff` (`Vat A → Vat B → Vat C`) is a 4-line choreography (`Vat A → Vat C[registerIntro m_AC] ; Vat A → Vat B[handoffVoucher m_AB] ; Vat B → Vat C[redeem m_AC ∪ m_AB] ; Vat C → Vat B[grantBC | denied]`), where `Mech` full-merge `⊔` automatically synthesizes all three vat state machines, preserves `m_AC ∪ m_AB` transitive membrane revocation, and guarantees deadlock-freedom!

### 3.4 Endpoint projection and the proposed six-way compilation diagram

> **Implementation update · 2026-12-20.** [`epp_runEndpoints_eq_jointRun`](../Aurora/Choreo/EppAndOfflineCut.lean) identifies projected execution with joint execution under the same inputs and challenge supply. [`twoStratumBound_receive_hom`](../Aurora/Target/BoundReceiver.lean) separately preserves acceptance forward. The [target theorems](../proof-machine/04-receivers-recursion-and-chains.md) cover four software families and CIRCT. General receiver synthesis, recursive emission and the liveness claims below are goals.

```
                C : Choreo .oracle (.base In) Out StIn StOut StmtOut ∅ p
                         (authored ONCE in Lean 4.37 `module`)
                                          │
        ┌───────────────────┬─────────────┼──────────────┬──────────────────────┐
        ▼                   ▼             ▼              ▼                      ▼
 1. Prover EPP       2. Seat/Vat EPP   3. Partial DA   4. Public Projection   5. Ghost Central
 ⟦C⟧_{Prover(π)}     ⟦C⟧_{Seat(i)}     freezeCutDA     C.toPublic             C.toCentralGhost
 (K^+ -> L_SkewRig   (FinFun network,  (PendingForm +  (0 prover/witness      (in G: 0 choice
 streaming prover)   Mech ⊔ merge,     TensorZoda DA   type dependency!       Qsag/Oracle RbrGhost
                     deadlock-free!)   offline Alice)  Plain or VEIL Hid<E>)  + bunched K-mod UC)
                                                               │
                                              [Wood LNL NbE + 1st-Futamura Stage]
                                                               │
                                                               ▼
                                              R_C : □(Stmt, Proof ⊢_{L_SkewRig} Bool)
                                                               │
        ┌─────────────┬──────────────┬───────────────┬─────────┴──────────┬──────────────────┐
        ▼             ▼              ▼               ▼                    ▼                  ▼
   (a) Native C   (b) WASM128   (c) CycleSound   (d) Jaune Cancun     (e) Jaune EIP-8288  (f) Solana
   (x86/ARM/seL4) (Browser)     (Aff_E rows +    (<1.38M-gas Split    (leanPCS + 0x1f     (trjitt ->
   0-GC, SydTv    <10ms light   Setup Deferral)  KECCAK + F_{p136})   MULFIELD: ~35-63k!) SBPFv3 .so)
```

The design would require the following theorem families. Names in this list denote proposed interfaces.

1. **Multi-Role Network `EPP` Bisimulation & Automatic Liveness (`epp_bisim_and_deadlock_free`):**
   Whenever `checkMergeable C = .ok` (decidable in linear time via `Mech`'s sorted-list `⊔`) and `C ∝ 𝒞`, the projected finite network $\llbracket C \rrbracket : \mathsf{Role} \to_f \mathsf{Proc}_K$ satisfies exact multi-step labelled bisimulation with centralized execution `C.jointRun`, inheriting **Communication Safety**, **Deadlock-Freedom**, **`OpenPermit` Pre-Open Zero-Leakage (`SD = 0`)**, and **Causal Coin-Order Acyclicity** automatically.
2. **Prover-Independent Multi-Target Receiver Synthesis (`toPublic_stageRecv_sound`):**
   `C.toPublic` erases all `StIn`/`StOut` role states and `localStep`s. Instantiating `VerifierCompL` at `Plain` or `VEIL Hid<E>` (`Aff_E(PadSlot)` + `SealC.fold`) and normalizing via Wood's Adjoint LNL NbE emits **one closure-free `L_SkewRig` receiver term `R_C`** whose decision equals `C.eval` on every transcript (`verifier_accepts_iff_eval_holds`), compiling directly to all **six** execution/settlement substrates above.
3. **Constructive Ghost & UC Lift (`toCentralGhost_rbr_and_uc`):**
   Lifting `C` along $\uparrow^G_{M_0}$ into Ghost mode $G$ connects `C.toPublic` directly to `Qsag/Oracle`'s constructive `Prop`-valued `RbrGhost` (`Nodup`-list pigeonhole bounds, `[CO25]` + `SpongeTwoWayIndifferentiability` QROM Fiat–Shamir, `PrefixMerkleExtraction` straight-line extraction with `0 Classical.choice`) and `Foundations 05`'s bunched `K`-module UC hybrid replacement $\Pi_{\text{real}} \Rightarrow^{\text{UC}}_{(\epsilon, \mathcal{A}, \mathcal{C}_{(t,N)})} \mathcal{S} \circ \mathcal{F}_{\text{ideal}}$.

---

## 4. The Late-2026 (Oct–Dec 2026) ZK, IOP, Sumcheck, `leanPCS`, & `zkML` Frontier

Sweeping primary October–Dec 2026 cryptographic releases across IACR ePrint (`2026/2770`–`2026/3334`), arXiv (`2610`–`2612`), Ethereum EIPs & Ethresear.ch, GitHub (`Verified-zkEVM/ArkLib`, `leanEthereum/{leanVM,leanPCS}`, `anthropics/FlashProve`, `moonmath-ai/Sable`), and researcher timelines yields **twelve concrete technical advances**—and three newly exposed deployment traps—with direct architectural consequences for `dwwn`'s `proof-machine/` and `protocols-and-roadmap/`.

### 4.1 `EIP-8288`, `leanPCS`, `MULFIELD (0x1f)`, and the Dec 19, 2026 `GF(2^192)` 160-Bit Resolution

- **What Dropped (`Nov 1 – Dec 19, 2026`):**
  1. **Greg Hirsch's `leanPCS` EIP Draft (`2026-11-01`, endorsed by Vitalik Buterin `2026-11-16`):** Splits on-chain Ethereum STARK verification along the exact **PIOP vs. PCS seam**! Smart contracts execute *only* the binary-field PIOP (`XOR 0x18` + 10-gas `MULFIELD 0x1f`) inside an EIP-8141 `VERIFY` frame (`20,085–40,396` gas, `273–577 B` calldata!) and declare 32-byte `keccak256(PCS_claim)` dependencies (`PCS_SCHEME = 0x12`, `PCS_TX_GAS = 5000`, `PCS_CLAIM_GAS = 1000`) via EIP-8288, which builders/mempool aggregate once per block into a single recursive STARK (**`31,680` total L1 gas** for depth-32 ZK Keccak Merkle inclusion; **`63,328` total L1 gas** for full recursive `leanVM` verification!).
  2. **The Dec 17–19, 2026 `GF(2^192)` 160-Bit Soundness Wall & Resolution (`Ethresear.ch #26462` & `leanVM#1179`):**
     - CruzMolina proved in Lean 4 (`LeanPcsField/BchksWall.lean`, float-free, `sorry`-free) that under `[BCHKS25]` Theorem 4.6's Johnson-bound MCA formula $\mathrm{mca} \propto N / \rho^{3/2}$, every 4-variable WHIR fold ($c \to c - 4$, $r \to r + 3$, rate $\rho$ dropping $8\times$) increases squared bit-exponent $2c + 5r$ by $+7$ (**losing $+3.5$ bits of fold soundness per level**). At Ethereum's new 160-bit post-quantum target (`sec = 160`, `foldGrind = 0`) on `GF(2^192)`, $16807^2 N^5 < 48^2 D^3 2^{2(192 - 160)}$ imposes $2c + 5r \le 47$, causing plain `leanVM` WHIR and `leanPCS` ($R = 1/2$) to fail for every $n \ge 20$ under `[BCHKS25]`.
     - On **Dec 19, 2026**, Quang Dao (`@quangvdao`) identified the exact mathematical resolution—**`[DKT26]` (*Reed–Solomon Codes Beyond Johnson*, Thm 4.4) + `[CWYZ26]` Affine Combiners**—and commits `f3e694d1` (`#1225`) + `f60bae83` on `leanEthereum/leanVM#1179` immediately closed the gap with `0–16` bits of per-level fold grinding and **1 OOD answer**, locking `MULFIELD (0x1f)` on **`GF(2^192) = K[X]/(X^3 + X + 1)` over $K = \mathrm{GF}(2^{64})$** with a **64-byte (`40 B SHAKE256-320 root || 24 B OOD`) = exact 2-EVM-slot commitment**!
- **What Belongs in `dwwn` (`proof-machine/03` & `04`, `foundations/05`):**
  1. **Exact Field Alignment (`Ext3 = GF(2^192)`):** `dwwn` *already* standardized its binary spine on `GF(2^192)` over `GF(2^64)` (`24 B` scalars)! We add **`Jaune` Target 4b (`Eip8288LeanPcsFrame`)** to `AuroraChoreo`'s receiver backend: because `R_C` already separates `R_C.piop` from `LinClaim` openings, `R_C` compiles today to our `< 1.38M`-gas Split `KECCAK256` + $\mathbb{F}_{p_{136}}$ GKR verifier on Cancun/Pectra, and compiles *with zero circuit changes* to a **`~32k–63k`-gas (`20×–40×` cheaper!) `MULFIELD` + `PCS_claim` frame** the day EIP-8288 activates!
  2. **Three `leanPCS` Security Landmines Closed Structurally in `dwwn`:**
     - *OOD Splicing Trap:* Hashing `root` without `ood` before squeezing challenges multiplies soundness error by list size $L$. `AuroraChoreo`'s `sendOracle` binds the full 64-byte `(root || ood)` tuple into event cone $\mathcal{S}$ atomically.
     - *Sighash Circularity Trap:* In EIP-8141 account-abstraction frames, `compute_sig_hash(tx)` (`TXPARAM(0x08)`) omits bytes of empty-`msg` `ARBITRARY` signature entries (`PCS_SIG_SCHEME = 0x13`); `Jaune`'s emitted `VERIFY` frame enforces `SIGPARAM(s, 0x03) == 32 * k` and `SIGDATACOPY` hash equality against `R_C`'s emitted `PCS_claim` digests.
     - *ZK-Blinding Migrator Lock-In Trap:* `leanPCS` uncovered that migrating a stored VK commitment `com` ($v$) to `com'` ($v+1$) via 2-point Schwartz–Zippel equality proves `com'` binds the same polynomial, **but a malicious migrator can add secret ZK-WHIR blinding or corrupt 1 leaf so nobody else on earth can open `com'`!** `dwwn`'s `SuiteDirectory` ([Foundations 05 §3.2](../foundations/05-uc-agility-evolution-and-open-world.md)) therefore enforces **append-only accepted commitment sets** (never single-slot overwrite) during PCS version upgrades.

### 4.2 Proximity Gaps & Coding Theory: Affine Combiners, `DEEP Revisited`, `EAA16`, & `ListFold`

1. **`[CWYZ26]` Affine Combiners for Reed–Solomon & Reed–Muller Proximity Gaps (`ePrint 2026/2863` / `arXiv:2611.15128`, Nov 17, 2026 — Already Mechanized in Lean 4 on `cwyz26-theorem-5-2`!):**
   - *Breakthrough:* Classical scalar combiners $f(x) + \alpha g(x)$ suffer an unconditional $\Omega(n/q)$ MCA error lower bound even in unique decoding, wasting $\log_2 n = 20\text{–}30$ bits of security. Combining unequal-degree words via $w_{\alpha,\beta}(x) = f(x) + (\alpha + \beta x) g(x)$—or folding $2^r$ **equal-degree-$\le d$ words** in $r$ rounds with per-round triples $c_j = (\theta_j, \alpha_j, \beta_j) \in \mathbb{F}_q^3$ via
     $$f'_{i}(x) \;=\; f_{2i+1}(x) + (\alpha_j + \beta_j x)\big(f_{2i}(x) + \theta_j f_{2i+1}(x)\big)$$
     to output degree $\le d + r$—achieves MCA up to the Johnson threshold $A = \lceil(\sqrt{\rho} + \eta)n\rceil$ over **arbitrary prime or binary extension domains** losing **at most $1$ shared agreement coordinate per round** ($\le r$ coordinates total across $r$ rounds, proved strictly necessary!) with error:
     $$\varepsilon_{\text{MCA}}^{\text{aff}} \;=\; O_{\rho,\eta}\!\left(\frac{1}{q} + \frac{n^2}{q^2}\right) \;=\; O_{\rho,\eta}\!\left(\frac{1}{q}\right) \quad (q \ge n^2)$$
     and $\le 4/(\eta q^k) + 2^{6k+8} n^{k+1} / (\rho^{k+2} \eta^{4k+6} q^{k+1})$ (`ReedMuller.affineMcaError_le`, Thm 7.1) on $k$-variate Reed–Muller subfield grids!
   - *Already Mechanized in Lean 4 (`ArkLib` `cwyz26-theorem-5-2`, commit `1ef6ff47c`, Dec 12, 2026):* `ReedSolomon.exists_foldPolynomials_eq_of_not_hasBadFoldingRound`, `foldingMcaError_le_mul`, and `foldingMcaError_le` (`AffineCombiner/Folding.lean`) + executable `ReedSolomon.Computable.foldPolynomials` (`FoldingComputable.lean`) + `LineExactAgreementBound` (`LineToAffine.lean`) are **already proved in Lean 4**!
   - *`dwwn` Upgrade:* Vendor `AffineCombiner/Folding.lean` into Ghost mode $G$ and `FoldingComputable` into `JointOpening`, `PrefixBinPcs`, and `dsig-whir`—discharging `JointOpening.lean`'s unproved `MutualAgreement` hypothesis, eliminating the $+3.5\text{ b/level}$ `[BCHKS25]` fold bleed, and reaching **160-bit provable RBR soundness on `GF(2^192)`**! Also port `leanVM`'s Dec 2026 production fixes (`0ef0a3ee` opening ring-switched claims across implicit zero-padded tail lanes, `deb6d326`/`c1894dfc` DoS-hardened post-STARK deferred bytecode check, `f1823610` `xor3_u64` non-interleaved NEON `skip_row`, and `LeanDa` straight-line Random-Permutation-Model position binding and code inclusion results).
2. **`DEEP Revisited`: OOD Proximity Gaps Beyond 1.5-Johnson & Super-Field List Sizes (`ePrint 2026/3053`, Frolov, Thaler, Yogev, Zheng, Nov 25, 2026):**
   - *Breakthrough:* `[KTZ26]` proved that standard proximity gaps for general linear codes cannot pass the $1 - (1 - \delta)^{1/3}$ ("1.5-Johnson") barrier. Frolov–Thaler–Yogev–Zheng prove that **2-round out-of-domain (`OOD`) message-MLE samples** break both barriers simultaneously: (i) lifting **every general linear code** to the **full Johnson bound** $1 - \sqrt{1 - \delta}$ with $O(1/q)$ error under small agreement loss, and (ii) taming **super-field RS list sizes $L \gg q$** near capacity (e.g. $L < 2^{2156}$ at $\delta = 0.85$ on KoalaBear $\mathbb{F}_{p^6}$ collapsed to $2^{-\lambda}$ error using $t = O(\log L / \lambda) < 30$ OOD samples, with sample count, error, and agreement loss **independent of batch size $\ell$**!).
   - *`dwwn` Upgrade:* Directly strengthens `TensorZoda` / `Dragon's Breath` RAA general-code batching up to full Johnson radius (fewer query columns!) and allows `dsig-whir` `Ext5` (`Fp61^5`) to operate aggressively near capacity ($\delta = 0.85$) with 2-round OOD pinning.
3. **`EAA16` Linear-Time Encodable MCA (`ePrint 2026/3123`, Huang & Zhang, Dec 2026) & `ListFold` Malformed-Commitment Warning (`ePrint 2026/3188` / `arXiv:2612.20259`, Dec 9–12, 2026):**
   - `EAA16` (sparse weight-16 expander + 2 accumulators: $\le 18N$ muls + $17N$ adds, `0` FFTs) proves $(\lfloor 0.475N \rfloor/N, 2)$-list-decodability and MCA radius $\gamma < 0.37690 > 0.375$ over 61-bit fields ($q \ge e^{42}+2 \approx 2^{60.6}$, matching `dwwn`'s `Fp61`!).
   - `ListFold` cuts BaseFold queries ($83$ vs. $255$ at $n=22$, rate $1/16$), **but its own abstract flags a critical composition hazard**: *different openings of a malformed commitment in list decoding can select different polynomials from the list!* `dwwn` **never** leaves a list-decoded root unpinned across multi-point openings: either `JointOpening` opens all claims in one combined fold, or `leanPCS`/`DEEP Revisited` OOD evaluations pin a unique list element inside the commitment digest itself.

### 4.3 Sumcheck, Bit-Packing, Multi-Table Linking, & Recursion Advances

1. **Frigo & Shelat Dual-Basis Trace Bit-Packing + Hilbert-90 $\delta_k^2$ ZK Collapse (`ePrint 2026/2770`, Google, Nov 4, 2026):**
   - *Problem Solved:* Making binary ring-switching zero-knowledge in `Binius64` (`2026-11-16` Blueprint) either requires an outer `IronSpartan` R1CS wrapper or commits an $m \times m$ unpacked blinding bit-matrix costing **$m^2$ quadratic constraints per packed claim** ($16,384$ at $m = 128$; $36,864$ at $m = 192$; Kochergin's Frobenius Horner still costs $m - 1$ quadratic constraints + $3(m-1)$ auxiliaries).
   - *Mechanism:* Uses only $\mathrm{GF}(2)$-linearity of the field trace $\mathrm{Tr} : \mathrm{GF}(2^m) \to \mathrm{GF}(2)$ + dual basis to reduce **any** (even non-tensor!) bit-linear claim $Y = \sum_{i < M}\sum_{j < m} R_{i,j} d_j(X_i)$ directly to packed linear claims with $2^{-m}$ soundness error, **zero inner sumcheck rounds**, and **pure $\mathrm{GF}(2)$ XORs** whenever $R_{i,j} = C_i D_j$. For zero-knowledge, applies **Hilbert's Theorem 90 in char 2** ($\mathrm{Tr}(x) = 0 \iff \exists t,\; x = t^2 + t$) and batches claims with **squared challenges $\delta_k^2$**:
     $$\sum_k \delta_k^2 (t_k^2 + t_k) \;=\; \Big(\sum_k \delta_k t_k\Big)^2 + \sum_k \delta_k^2 t_k \;=\; r^2 + \sum_k \delta_k^2 t_k$$
     collapsing **all** quadratic mask terms across arbitrarily many claims into **one committed scalar $r$ and its square $r^2$**!
   - *`dwwn` Upgrade (`proof-machine/02` & `03`):* Drop Frigo–Shelat trace bit-packing directly into `VEIL Hid<E>` + `OpeningShipped`: arbitrary bit-level `MBP` `LinClaim`s on packed `GF(2^192)` words discharge with **zero inner sumcheck rounds** and **1 `SealC` QuickSilver square check ($r^2$)**—completely eliminating `Binius64`'s `IronSpartan` outer wrapper!
2. **`Hotwire`: Fingerprint-Free Multi-Table zkVM Linking (`ePrint 2026/3226`, Dao, Thaler, Wambsgans, Dec 13–14, 2026):**
   - *Breakthrough:* Multi-table zkVMs (`leanVM`, OpenVM, SP1 Hypercube, Stwo-Cairo) link unordered per-instruction tables via grand-product/LogUp fingerprint buses whose $O(N)/|\mathbb{F}|$ soundness loss forces `leanVM` to burn **21 bits of PoW grinding** ($\sim 10^7$ hashes). `Hotwire` replaces the bus with chunked one-hot pointers ($\sigma_{\text{cyc}}, \sigma_{\text{mem}}, \sigma_{\text{bc}}$, using 1 block pointer per consecutive hash-state memory slice!) + a sharper binary-field one-hot check, achieving **$O(\log N)/|\mathbb{F}|$ soundness error** ($\le 5$ bits PoW for 128-bit RBR security on $\mathbb{F}_{2^{128}}$), **30% fewer committed elements**, **22% lower peak RAM**, and **23% faster multi-threaded proving** (15–21% faster recursive steps) on 1,400 `leanXMSS` signatures!
   - *`dwwn` Upgrade (`proof-machine/01` & `semantic-os/01`):* Upgrades `PointerLinkCo` across unordered multi-region `SemVm` books with `Hotwire`'s **block-strided one-hot pointers** (1 pointer for 13-cell / 25-lane Keccak & `Umem` frames instead of 25 separate pointers) and eliminates copied operand columns!
3. **`ArkLib D21` Generic `(Codec, Rule)` + `ZeroCheckGruen` Sumcheck Algebra (`#1781`–`#1787`, `#1794`/`#1796`) & `ArkLib D22` Unified `ProductEncoding` WHIR (`#1802`):**
   - Already implemented in Lean 4 across `Sumcheck/{Codec, CodecEvals, CodecRound, EqFactored, ZeroCheckGruen}.lean`: parameterizes sumcheck rounds once over `Node R := pt x | infty`, `Rule` (Boolean, grid, projective `{0, ∞}`, Gruen `(1-τ₀)h(0) + τ₀ h(1) = t`), and `Codec` (`omitCoeff j`, `evals`, `evalsOmit ν j`). `gruenZeroCheck` (`ZeroCheckGruen.lean`) keeps `eq(τ, ·)` in the round weights so each round sends degree `degG` instead of `degG + 1` (cutting total RBR error from `n/|R| + n(degG+1)/|R|` to `n/|R| + n·degG/|R|`), while `Codec.omitCoeff 0` omits the constant coefficient (`omitCoeff_zero_lawful_gruen`) and `check_roundWith_of_determines` proves a compressed verifier legally skips the per-round sum check! Meanwhile `#1794`/`#1796` unify zero-check `τ` draws and Spartan batching under one zero-evading `GeneratorBatch` lemma, and `D22` unifies prime `powMultilinear`, `monomial`, and binary `novelBasis` WHIR/Ligerito under one `ProductEncoding` (`enc_injective` when $2^c \le |\iota|$). `AuroraChoreo`'s `VerifierCompL.checkRule` vendors `(Codec, Rule)` + `gruenZeroCheck` directly, shrinking sumcheck calldata by $25\text{–}33\%$ and tightening degree-$d$ RBR error by $n/|R|$.
4. **Akita Public-Setup Deferral (`ePrint 2026/3289`, Khajehpour et al., Dec 13, 2026) & `SmallWood+` `CBIP`/`SVCS` (`ePrint 2026/2880`, Feneuil, Provin, Rivain, Nov 2026):**
   - In recursive lattice folding (`Akita` in Jolt), 99.32% of child-verifier guest cycles went to public setup matrix inner products $c = \langle S, Q \rangle$. Deferring $(Q, c)$ as untrusted child advice bound into the outer fold-0 sumcheck cut recursive guest cycles by **`7.23×` (`7.421B → 1.026B`, or `9.66×` to `768M` with checked hints)**! `dwwn` applies identical setup-claim deferral to `OuterLab71` and `PikkuFold` inside `CycleSound.Step` (`Join .shared`).
   - `SmallWood+` formalizes *Commit, Blindly Interact, and Prove* (`CBIP` / `SVCS`) with hiding MLEs, proving **1 Keccak in `18 KB`** and **100 Keccaks in `63 KB`** (vs. `29 KB` / `127 KB` prior SOTA)—filling the $2^6..2^{16}$ medium-witness sweet spot for compact `Authmesh` `UniformBlindVC` client credentials (`< 64 KB` vs. `< 280 KB`).

### 4.4 The Nov–Dec 2026 `zkML` & Verifiable FHE Breakthroughs

| Late-2026 Paper / System | Key Technical Result | Direct Lesson & Upgrade for `dwwn` (`protocols-and-roadmap/02`) |
|---|---|---|
| **Anthropic `FlashProve 1 & 2 (0.20.0)`** (`Rinberg, Chiesa, Fenzi et al.`, Nov 3 & Dec 2026) | `Llama 4 Maverick` 400B MoE jumped `30×` from `110` to **`3,680 tok/s` per H100** (`2,900 tok/s` hiding architecture across $2^{108}$ `FlashCard` Llama/Nemotron-Mamba hybrids + **in-band safeguard proofs**, 256k ctx, `0.3–0.6 s` Aeneas-verified Rust/WASM verifier, Lean 4 `klv`). Core tricks: **(1)** bit-trace where 93% uniquely determined bits commit *only* sparse integer row-checksums $Y = X A$ + random column sampling (`[RRR16]`); **(2)** order-agnostic exact-sum BF16 rounded via a random second prime; **(3)** holographic indexer keys. | **Where `dwwn` already wins:** FlashProve proves only a `DiFR` logit-closeness bound (in its own tests, a 4-bit model passed against a committed 10-bit model!), uses ROM-only `BLAKE2b`, and takes 68–128 min in Lean `klv keep`; `dwwn` proves **bit-exact `G = 0` deterministic output** at QROM-128. **Two gems `dwwn` adopts:** **(a)** `FlashCard` binary-selector **Menu Architecture Hiding + Committed Safeguard Probes** for private-model `coAkita71` / `CommonsMind`; **(b)** **`[RRR16]` Sparse Integer Row-Checksum $Y = X A$ + Column Sampling** to compress uniquely determined carry/remainder bit-columns by $>10\times$ with zero field FFTs! |
| **Insecurity of ZK Quantized Inference** (`Xu et al., ePrint 2026/3228`, Dec 2026) | Publishing per-tensor/channel quantization grids $(S_i, z_i)$ in `Stmt` leaks weight distributions, boosting CNN adversarial transfer **`48.5% → 70.2%`** and LLM jailbreak ASR **`11.5% → 44.6%`**! Fixed at 13% transformer overhead via witness-committed scales + scale-independent LUTs. | **Mandatory `AuroraChoreo` Secrecy Rule:** In private-weight / private-LoRA proofs, `MXFP4` `E8M0` block-32 scales $S$ in our cubic `X · Q · S` `EinSumcheck` **must** carry `@Prover[Hid]` (never `@Verifier[Pub]` metadata), paired with scale-independent `D1b` fraction-tree LUTs! |
| **`Sable` (`Solberg, arXiv:2611.14083`, Nov 23, 2026)** & **`Ziv Meets Sumcheck` (`arXiv:2611.29188`, Nov 22, 2026)** | `Sable`: bit-exact wrap-free KoalaBear Qwen3-32B / Qwen3-30B-A3B (`4,096` tok in `84.7–121.8 s` = `6.4¢` on 1 RTX PRO 6000 Blackwell); **per-KV-group Q/K score-exponent split** removes **53% of MoE perplexity gap at `0` proof cost**! `Ziv Meets Sumcheck`: exact dot-product + single IEEE-754 `RN(Σ A B + b)` via exponent bucketing + Ziv fast-path bound (`1000×` fewer cells than per-op FP circuits; `9.5×10⁻⁵` diff from native kernels). | Adopt **`Sable`'s zero-cost per-KV-group Q/K exponent split** in quantized Gear 2/3 attention, and pair `dwwn`'s `640`-bit Kulisch `BF16` canonicalizer with **`Ziv` fast-path rounding residual certificates** + FlashProve 2's random-second-prime modular check for native `BF16` checkpoints! |
| **`FUSE / FoldBridge` (`ePrint 2026/3324`, Dec 13, 2026)** & **`Verifiable CryptoNets` (`ePrint 2026/3299`, Dec 2026)** | `FUSE`: reuses backend Freivalds folds $r A$ inside frontend non-linear proofs + `RegEnc` 1-time weight codeword registration ($5.66\times$ faster verify, `0` union-bound tax). `Verifiable CryptoNets`: modular per-gate `vCKKS` PIOP + **rational rescaling** (keeping all RNS primes large for soundness) + BaseFold, **blocking FHE decryption reaction-oracle secret-key recovery** (`0.72 s` verify vs `19.3 s` FHE eval on batch-2048 CIFAR-10). | **Critical Security Upgrade for `dwwn` Confidential Substrate #1 ($C_{127}^{(7)}$ 30-bit RNS Matrix-FHE):** An untrusted FHE GPU returning malformed ciphertexts turns a decrypting client `Lair` into a **CKKS reaction oracle leaking its FHE secret key**! Stapling a modular `vCKKS` / `FoldBridge` `BaseFold` integrity receipt (`< 1 s` verify before decryption!) closes reaction-oracle key recovery completely. |

---

## 5. Summary of Retired Sprawl & Phase 1–2 Lean 4.37 Mechanization Targets

| Legacy Sprawl / Manual Proof Burden | Replaced In `dwwn` By | Concrete Gain |
|---|---|---|
| `30,000+` LoC of hand-written per-role state machines (`ThresholdMpc`, `InteractiveUcEngine`, `CutTheHash`, `CoReceipt`, `CapTpVatMesh`, `PqTlsn`) | **`AuroraChoreo`** in Lean 4.37 (`module`) + mechanized `Mech` `⊔`-merge & `ArkLib`-style `EPP` (`epp_bisim_and_deadlock_free`) | **1 choreography** $\to$ Prover, $N$ `(t, N)` Seats, offline `@PublicDA` `PendingForm`, 6-target `L_SkewRig` Verifier, & `0-choice` `RbrGhost`/UC; automatic deadlock-freedom & `OpenPermit` `SD = 0` safety |
| Unsynthesized phased `JointOpening` receiver & `[BCHKS25]` `+3.5 b/level` `GF(2^192)` fold bleed | `AuroraChoreo` `freezeCutDA` + `[CWYZ26]` affine combiners + `[DKT26]` Thm 4.4 + `DEEP Revisited` 2-round OOD | Synthesized phased `L_SkewRig` receiver + **160-bit provable soundness on `GF(2^192)`** matching Ethereum `MULFIELD (0x1f)` |
| `Binius64` $m^2$ quadratic packed-blinding overhead & multi-table fingerprint-bus PoW | Frigo–Shelat dual-basis trace + Hilbert-90 $\delta_k^2$ collapse (`1` `SealC` square!) + `Hotwire` block-strided one-hot pointers + `[D21]` `(Codec, Rule)` | `0` inner ring-switch sumchecks, `1` mask square instead of $36,864$, $\le 5$-bit PoW, $25\text{–}33\%$ smaller sumcheck transcripts |
| Cancun-only `1.27M`-gas L1 settlement, public zkML quantization-scale leak, & unverified FHE ciphertexts | Dual `Jaune` L1 target (Split `1.27M` gas today $\to$ **`~35k–63k` gas EIP-8288 `leanPCS` + `MULFIELD`**), `@Prover[Hid]` `MXFP4` scales + `[RRR16]` $Y = XA$ bit checksums, & `vCKKS` pre-decrypt integrity | `20×–40×` L1 gas drop on EIP-8288, closes `ePrint 2026/3228` jailbreak transfer leak, and closes CKKS reaction-oracle key recovery |
