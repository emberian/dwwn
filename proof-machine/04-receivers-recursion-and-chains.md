# 04 — Receivers as Terms, Tree Recursion, and Chain Verifiers

**Position in stack:** Verifier reflection, IVC/PCD tree recursion, and multi-target contract codegen (`L2d`). Dissolves the 4-way verifier duplication in `dregg-winter-workshop` (`Dsig/Verifier/*C`, `PanZk/Zkvm/Transparent*`, `Dsig/Sheetpan/Gen`, and hand-written `EvmDsl` / `dsig-solana-sbf`).  
**Connects to:** [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & NbE](../foundations/03-staging-nbe-and-supercompile.md) · [02 — Oracle Algebra](02-oracle-algebra-and-hiding.md) · [Machines: Lifters & Binary TV](../machines-and-silicon/01-isa-lifting-and-binary-tv.md)

---

## 1. Anatomy of the Four-Verifier Split We Are Retiring

In `dregg-winter-workshop`, every time a protocol needed to verify on a new substrate, engineers authored a fresh verifier language and proved (or left open!) a separate equivalence bridge:

1. **Scalar C-Export Receivers (`Dsig/Verifier/{FlatC, WordRowsC, IntMulC, ArxC, WiringC, ClaimBatchC, SealC, BinPcsC}.lean`, ~90 files):**
   - Tagless-final over `Ops H T` (`UInt64` handles/tokens) so `lean-c-link` emits runtime-free C.
   - *Cost paid:* Every receiver needed ~300 lines of manual `RHom` / `receive_hom` lemmas; statement words were laid out by unverified Rust (`word_rows_lean::words`, `flat_lean::statement`) causing the absorbed-bytes vs evaluated-words gap noted in `wiring_lean.rs:18-27`; and `FlatCSound` still had **zero inhabited end-to-end instances** (`f8152c174`).
2. **Child-Verifier Monadic DSL (`PanZk/Zkvm/Transparent{Vm, Words, Wiring, Links, Opening}*.lean`, ~45 files):**
   - Re-implemented the exact same verifiers in `VM V` (`VOp` lists lowered via `Aff` to `SemBook` regions or `TransparentSheetpan` pieces)!
3. **Recursion Piece Templates (`Dsig/Sheetpan/Gen.lean` `Many.iter` + Rust `dsig-sheetpan`):**
   - A third mini-language for line folds and recursion rows.
4. **On-Chain Verifiers (`Dreggference/Evm/{KeccakSlabVerifier, WhirKeccakVerifier}.lean` in `EvmDsl` & `dsig-solana-sbf` in Rust/Pinocchio):**
   - Hand-written from scratch! `KeccakSlabVerifier.lean` proved bytecode refines the hand-written `EvmDsl` AST—*not* that the `EvmDsl` AST refines `FlatC` or `Deriv.recv`—and `dsig-solana-sbf` had zero formal bridge to Lean!

---

## 2. One Derived Receiver Term in `L` (`Deriv.toReceiver`)

In `dwwn`, **nobody ever writes a verifier by hand again.**

A protocol derivation `d : Deriv P 1` is a checked tree of registered horizontal rules (`Stage`, `AndArxRule`, `IntMul`, `PointerLink`, `Twist`, `LinearBatch`, `JointOpening` / `WhirOpening` / `OuterLabOpening`).

1. **Canonical Statement Word Codec (`GIDesc` + Transcript Absorption Identity):**
   - A statement/key `s : P.Stmt` has a **single derived canonical word layout** `encodeWords : P.Stmt → Slice Word64`.
   - The transcript binds `encodeWords s` directly (`absorbWords (encodeWords s)`), and the receiver reads from `encodeWords s` by index—closing `wiring_lean.rs`'s absorbed-vs-evaluated gap **by `rfl`**!
2. **Single Staged Receiver (`stageRecv d : □(s : P.Stmt, pf : ProofBytes ⊢_L Bool)`):**
   - In $M_0$, `C.toPublic` (`AuroraChoreo`, [Archaeology 13 §3](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)) separates the receiver into two explicit strata: **(a) a control-and-hash transcript/Merkle shell** (running natively on host `KECCAK256` / `sol_keccak256` / SIMD) and **(b) a marked algebraic sublanguage (`VOp` / `VerifierCompL`)** over authenticated streams (`Plain` for transparent, `Hid<E>` + `Seal` for hiding)—so one induction replaces all five per-receiver `receive_hom` proofs while allowing backends to run the algebraic core natively, as recursion rows, or as a commitment-free prime-field GKR sidecar!
   - If `s` (or the template library `KeyList`) is statically known (e.g., an on-chain `Pool5JoinSplit` VK or a fixed recursion `Step` key!), **1st-Futamura partial evaluation** of `R_d` against `s` folds all `MBP` shapes, loop bounds, `eq(p, ρ)` common subexpressions, and dispatch branches at compile time!
3. **Three Exact Formal Dualization Theorems (`AuroraPoly`, [Archaeology 08 §5](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)):**
   - **Pure Contravariant Dagger on $\Sigma_2^{\text{aff}}$ (`aff_dagger_exact_coterm`):** Exists with `0` forward tape and `0` commitments iff the sub-diagram is $M_\tau$-affine (`let_share` $\Delta \mapsto +$, $W \mapsto W^\top$, $H_{2^k} \mapsto H_{2^k}$, and width-$w$ `MBP` $\sigma \mapsto \sigma^\dagger$ swapping $(\alpha, \beta)$ in $O(k w^2)$ muls!).
   - **Tambara / Coend Optic Lift on Nonlinear & `Lookup` 2-Cells ($\mathcal{O}\mathsf{ptic}(X, Y)$):** Factors bilinear `u ⊙ v` layers into minimal checkpointed residual tape + cubic sum-check, and severs `Lookup` edges cleanly into boundary `PointerLink` / `D1b` port demands (eliminating `Dsig.Hypergraph.Ir`'s `HgError::Unsupported` panic).
   - **Chu / Session-Type Protocol Dualization ($P_d \mapsto R_d$):** Flips prover protocol 2-cells ($K^+$, $O(2^N)$ work) mechanically into deterministic receiver 2-cells ($K^- \to L$, $O(\text{polylog } 2^N)$ work), yielding both `Plain` and `VEIL` `Hid<E>` verifiers by handler instantiation!

---

## 3. Five Verified Targets From One `R_d`

From that single normalized `L` receiver term `R_d`, five backends emit verified artifacts with **one** soundness chain back to `P.Meaning s`:

```
                         d : Deriv P 1   (checked in M_0, RbrGhost in G)
                                │
                     [Wood LNL NbE + Supercompile]
                                ▼
                   R_d : □(Stmt, Proof ⊢_L Bool)
                                │
     ┌──────────────┬───────────┼───────────┬──────────────────┐
     ▼              ▼           ▼           ▼                  ▼
  1. Native C    2. WASM     3. Recursive  4. Cancun EVM    5. Solana SBPFv3
  (x86/ARM/seL4) (+simd128,   Circuit/Book  (EvmDsl ->       (trjitt ->
  zero-runtime   WebWorkers)  (Aff_E rows)  Jaune .bin)      SBPFv3 .so)
```

1. **Zero-Runtime Native C (`SkewRig` $\to$ C99 / `lean-c-link`):**
   - Compiles `R_d` to allocation-free, RC-free C99 linked against the ~20 `SydTv`-certified SIMD field/sponge primitives.
2. **Multi-Threaded Browser WASM (`wasm32` `+simd128,+atomics`):**
   - Same C99 / `L` emitter cross-compiled via `clang --target=wasm32` for `< 10 ms` client/light-client verification in `Cipherclerk` and `ratatui` / web glasses.
3. **In-Circuit Recursion & Accumulation (`Aff_E` Lowering $\to$ `SemBook` / `CycleSound`):**
   - Interpreting `R_d` under the `Aff_E(Cell)` circuit-lowering functor emits the exact `SemVm` child-verifier regions (`Transparent*`!) and `CycleSound` recursion rows automatically—**zero** separate `TransparentVm` or `Trace.Tree` code!
4. **Dual Ethereum L1 Targets — `< 1.38M`-Gas Cancun/Pectra Split Bridge Today & `~32k–63k`-Gas EIP-8288 `leanPCS` + `MULFIELD (0x1f)` Tomorrow (`L` $\to$ `EvmDsl` $\to$ `emberian/jaune`):**
   - Sizes static zero-allocation verification arenas via `MergedFrame.sharp` (`maxSiblings(h, q, k) = 2^k - q + (h - k)q`) and `MergedSiblingTape.exactCursor` ([Archaeology 07 §2.1, §4](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)).
   - **Target 4a (Cancun / Pectra / Osaka Today):** Emits the **`< 1.38M`-gas (`$0.23–$0.25`) Split Native-`KECCAK256` + `9.4 KB` Zero-Hash $\mathbb{F}_{p_{136}}$ Karatsuba-Parity GKR Verifier** (verifying 1-tree `PrefixBinPcs` Merkle paths natively in `104k–118k` gas and discharging `R_C.algebraic`'s `GF(2^192)` muls in `298k` gas over $p_{136} = 2^{136}-135$).
   - **Target 4b (Draft `leanPCS` / EIP-8141 + `MULFIELD 0x1f` Aggregation Frame, Zero Circuit Change!):** Because the Dec 2026 `leanVM#1179` binary-field proposal aligns `MULFIELD (0x1f)` with our **exact polynomial-basis `GF(2^192) = GF(2^64)[X]/(X^3 + X + 1)` field** (`KeccakSlabField.phi`, [Archaeology 13 §4.1](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)), `R_C` compiles directly to a **`~32k–63k`-gas** `MULFIELD` PIOP + EIP-8288 aggregated `PCS_claim` frame whenever deployed!
   - In both targets, `CompileSound.lean` + terminal QROM Fiat–Shamir connect `evmExec(bytecode, calldata) = return true` to `P.Meaning stmt` within explicit concrete soundness bound $\epsilon_{\text{total}}(Q_{\text{ro}})$!
5. **Solana SBPFv3 Bytecode (`L` $\to$ `trjitt` `LcnfFun` $\to$ `sbpfv3` ELF):**
   - Lowers `R_d` through `trjitt`'s kernel-verified sBPF backend (using zero-copy `VerifyState` account slices for streaming accumulators and native `sol_keccak256` syscalls at ~85 CU/hash, deleting handwritten `dsig-solana-sbf`)!

---

## 4. Closing the Recursive Tower: `CycleSound` + Accumulation Inside the Core

Reading `PanZk/Zkvm/CycleSound.lean` and `DagPcdAndMegacircuit.lean` alongside `T7Opening.lean` shows how clean universal IVC and causal-cone DAG PCD become when the verifier is a normal `L` term:

1. **Parametric $2^b$-Key Registered Tree Induction (`CycleSound.KeyList`, Closing `parallel_forgets_join`):**
   - Every recursive family registers $2^b$ keys over $b$ selector bits (e.g. `Base`, `Step`, `Join .closed` for closed receipts anyone holds, and `Join .shared` for prover-held tables opened once via `JointOpening`), parameterized by arbitrary fan-in `fan ≥ 2`, with `Join` enforcing intermediate state continuity $x_2 = y_1$ (or explicit `GigacircuitSparseRam` boundary cancellation) directly in the $M_0$ statement type (closing `RecursiveContinuity.parallel_forgets_join`)!
2. **Split Accumulation + Boundary-Only Hiding Eliminates Both Halves of the 74% In-Circuit Wall:**
   - Live `fp-pcs.md` profiling ([Archaeology 07 §2.1](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)) proved that in full-opening hiding recursion (`33.17M` words), **74% (`24.65M` words)** went to the guest's `mergeBankWeights` hiding-bank word-claim evaluation (`17.33M` words, `52%`) plus sponge duplex replay (`7.32M` words, `22%`)!
   - `dwwn` eliminates both halves together: **(i) running intermediate internal `Step` / `Join .shared` nodes transparently (`Plain`) and applying `VEIL Hid<E>` (+ Frigo–Shelat 1-square packing) strictly at external privacy boundaries** removes the `17.33M`-word hiding-bank weight pass in-step, while **(ii) Split Accumulation** (`CycleSound.Link` + `JointOpening`) defers Merkle query openings to closed boundaries:
     - **In-Step (`Step` / `Join .shared`):** Runs only the fast algebraic coin-replay & linear-claim reduction (`R_C.algebraic`, `< 2,000` `Ext` muls, plus **Akita Public-Setup Deferral** `ePrint 2026/3289` cutting lattice-folding guest inner products by `7.23×–9.66×`!) and **folds** the child's commitment/evaluation claim with the parent's via `[CWYZ26]` affine combination (`b, t` two-cut `Link.unwind`!).
     - **At Closed Boundaries (`Join .closed`, Spine checkpoints, L1 settlement):** Runs the full `BinPcs` / `WhirKeccak` / `LatticeFold` query opening **once** for the entire causal cone!
3. **Uniform Fixed-Point `SemVm` Recursion Without Statement-Size Growth:**
   - The December 2026 metatheory review (`§4.5`, `§6.5`) noted that *recording* a straight-line trace (`Trace.Tree`) of a specialized receiver grows with the child statement, whereas an unspecialized interpreter is slow natively.
   - With `for i < N` families and `MBP` index terms in `L`, `R_C` for any uniform `SemBook` has **$O(1)$ template size independent of activation counts $n_k$ or tree depth**, and **1st-Futamura specialization** specializes `R_C` to the `KeyList`'s $2^b$ fixed VKs—giving both native specialized speed and constant-size fixed-point self-recursion!
