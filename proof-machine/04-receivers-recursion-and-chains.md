# 04 — Receivers as Terms, Open `FoldAcc` Streaming & Tree Recursion, and Chain Verifiers

**Position in stack:** Verifier reflection, open linear accumulation (`FoldAcc`), Small-Space streaming & tree recursion, and multi-target contract codegen (`L2d`). Dissolves the 4-way verifier duplication in `dregg-winter-workshop` (`Dsig/Verifier/*C`, `PanZk/Zkvm/Transparent*`, `Dsig/Sheetpan/Gen`, and hand-written `EvmDsl` / `dsig-solana-sbf`).  
**Normative references:** [`ARCHITECTURE.md`](../ARCHITECTURE.md) · [Archaeology 18: Proof Cold-Water & External Reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)  
**Connects to:** [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & NbE](../foundations/03-staging-nbe-and-supercompile.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [Machines: Lifters & Binary TV](../machines-and-silicon/01-isa-lifting-and-binary-tv.md)

---

## 1. Anatomy of the Four-Verifier Split We Are Retiring

In `dregg-winter-workshop`, every new verification substrate spawned a separate verifier DSL and an expensive (or missing) equivalence bridge:

1. **Scalar C-Export Receivers (`Dsig/Verifier/{FlatC, WordRowsC, IntMulC, ArxC, WiringC, ClaimBatchC, SealC, BinPcsC}.lean`, ~90 files):**
   - Tagless-final over `Ops H T` (`UInt64` handles/tokens) so `lean-c-link` emitted runtime-free C.
   - *Cost paid:* ~300 lines of manual `RHom` / `receive_hom` boilerplate per receiver; unverified Rust statement word packing (`word_rows_lean::words`, `flat_lean::statement`) creating the absorbed-bytes vs. evaluated-words drift documented in `wiring_lean.rs:18-27`; kernel `decide +kernel` byte-list materialization burning `694 s` and `32 GB` RAM on format bounds ([`archaeology/18` Trap 12.1](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)); and `FlatCSound` left with zero inhabited end-to-end instances.
2. **Child-Verifier Monadic DSL (`PanZk/Zkvm/Transparent{Vm, Words, Wiring, Links, Opening}*.lean`, ~45 files):**
   - Re-implemented the identical verifiers in `VM V` (`VOp` lists lowered via `Aff` to `SemBook` regions or `TransparentSheetpan` pieces).
3. **Recursion Piece Templates (`Dsig/Sheetpan/Gen.lean` `Many.iter` + Rust `dsig-sheetpan`):**
   - Maintained a third mini-language for line folds and recursion rows.
4. **Hand-Written On-Chain Verifiers (`Dreggference/Evm/{KeccakSlabVerifier, WhirKeccakVerifier}.lean` & `dsig-solana-sbf`):**
   - Authored from scratch: `KeccakSlabVerifier.lean` proved EVM bytecode refined a hand-written `EvmDsl` AST—*not* that `EvmDsl` refined `Deriv.recv`—while `dsig-solana-sbf` had zero mechanized bridge to Lean.

---

## 2. One Derived Two-Strata (`Shell + VOp`) Receiver Term in `L` (`Deriv.toReceiver`)

In Aurora, **nobody writes a verifier by hand.** Every protocol derivation `d : Deriv P ℐ_⊤` is a checked composition of registered straight-line QROM rules (`Stage`, `AndArxRule`, `IntMulBitzChain`, `PointerLinkCo`/`Hotwire`, `Twist`, `LinearBatch`, `BinPcs` `[CWYZ26]` / `JointOpening`, `WHIR` / `LiftWHIR`, plus `SlbcCheckC` small-statement bypass).

1. **Canonical `GIDesc` Statement Word Codec & Symbolic Format Bounds (`Aurora/Core/GIDesc.lean`):**
   - Every statement/key `s : P.Stmt` has a single derived canonical word layout `encodeWords : P.Stmt → Slice Word64`; the transcript absorbs `encodeWords s` directly and the receiver indexes `encodeWords s`—closing absorbed-bytes vs. evaluated-words drift **by `rfl`**.
   - Wire-length bounds are proved by **symbolic arithmetic lemmas (`encode_length_eq`)** over descriptor counts rather than `decide +kernel` over concrete `List UInt8` terms (eliminating Trap 12.1's `694 s` / `32 GB` kernel blowup).
2. **Two-Strata (`Shell + VOp`) Staged Receiver (`Aurora/Meta/Stage.lean`) & `SlbcCheckC` Small-Statement Bypass:**
   - In mode `M_s`, endpoint projection separates the receiver `R_d` into two explicit strata:
     - **(a) `Shell` (Control, Transcript Duplex, & `MergedFrame.sharp` Steiner Multiproof):** runs natively on host `KECCAK256`, `sol_keccak256`, or verified SIMD/ASM (`s2n-bignum`, `formosa-libjade`, `ElfFunctionalEquiv`);
     - **(b) `VOp` (Marked Algebraic Sublanguage + Generic `evalCompiledMbp` Kernel):** evaluates over authenticated streams under `Plain` (transparent inner recursion and public proofs), `Hid<E>` + `SealC` (`sealC_two_eq_product_sound` + `hilbert90_char2_one_square_collapse` at privacy boundaries), `Aff_E(Cell)` recursion rows, or the commitment-free $\mathbb{F}_{p_{136}}$ EVM GKR sidecar—replacing five per-receiver `receive_hom` proofs with **one structural induction**!
   - **Automatic `SlbcCheckC` Small-Statement Bypass ([`archaeology/18` §1.2 #15](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)):** Whenever public witness bytes $\le$ `transparent_bytes_floor`, Aurora skips PCS commitment overhead and transmits the raw witness checked directly by `SlbcCheckC` (`2,712 B` verified in **`0.134 ms`** vs. `21,232 B` / `3.54 ms` prove / `1.81 ms` verify).
   - **Stage-1 Futamura Specialization (`Aurora.Meta.Stage`):** When `s` or the recursion `KeyList` is statically known, `M_s` LNL NbE partially evaluates `R_d` at compile time, folding `MBP` schedules (`evalCompiledMbp_eq_mle`), loop bounds, and `eq(p, ρ)` subexpressions (`stage_sound`).
3. **Three Formal Dualization Laws ([Archaeology 08 §5](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)):**
   - **Contravariant Dagger on $\Sigma_2^{\text{aff}}$ (`aff_dagger_exact_coterm`):** `0` forward tape and `0` committed cells iff the sub-diagram is $M_\tau$-affine ($\Delta \mapsto +$, $W \mapsto W^\top$, width-$w$ `MBP` $\sigma \mapsto \sigma^\dagger$ in $O(|L| w^2)$ muls).
   - **Tambara / Coend Optic Lift ($\mathcal{O}\mathsf{ptic}(X, Y)$):** Factors bilinear `u ⊙ v` gates into minimal checkpointed tape + degree-3 sumcheck and severs dynamic lookups cleanly into `PointerLinkCo` / `Hotwire` port demands.
   - **Chu / Session-Type Protocol Dualization ($P_d \mapsto R_d$):** Dualizes $O(2^N)$ prover 2-cells mechanically into deterministic $O(\text{polylog } 2^N)$ receiver 2-cells in `K^- → L`.

---

## 3. Five Verified Targets From One `R_d`

From that single staged `L` receiver term `R_d`, five backends emit verified artifacts with **one** soundness chain back to `P.Meaning s`:

```text
                         d : Deriv P ℐ_⊤   (staged in M_s, RbrGhost in G)
                                │
                     [Aurora.Meta.Stage LNL NbE]
                                ▼
                   R_d : □(Stmt, Proof ⊢_L Bool)   [Shell + VOp]
                                │
     ┌──────────────┬───────────┼───────────┬──────────────────┐
     ▼              ▼           ▼           ▼                  ▼
  1. Native C    2. WASM     3. Recursive  4. Cancun /       5. Solana SBPFv3
  (x86/ARM/Aul4) (+simd128,   Book / Fold   EIP-8288 EVM      (trjitt -> .so +
  zero-GC + FFI  WebWorkers)  (Plain Aff_E) (Jaune .bin)      JortsKeccak256)
```

1. **Zero-GC Native C (`L_SkewRig` $\to$ C99 + Verified `⟦τ⟧` FFI):**
   - Compiles `R_d` to allocation-free, RC-free C99 (`0` Lean runtime GC) linked against `awslabs/s2n-bignum` (HOL Light `.o`), `formosa-libjade` (Jasmin/Coq `Spectre-sct` AVX2), and Aurora's ELF-verified `GFNI`/`VPCLMULQDQ`/`PMULL` binary-tower and `TurboSHAKE` kernels.
2. **Multi-Threaded Browser WASM (`wasm32` `+simd128,+atomics`):**
   - Cross-compiles the identical C99 / pure-Rust `[verified]`/`[verified-hacl]` substrate for `< 10 ms` light-client and multiplayer `Sensory` workspace verification.
3. **Transparent In-Circuit Recursion & Accumulation (`Aff_E(Cell)` Lowering $\to$ `SemBook` / `CycleSound`):**
   - Interpreting `R_d` under `Aurora.Meta.Stage`'s `Aff_E(Cell)` virtualizer in `Plain` mode emits child-verifier regions and `CycleSound` join rows automatically—**`0` separate `TransparentVm` codebase and `0` inner hiding mask banks**.
4. **Dual Ethereum L1 Targets — `< 1.38M`-Gas Cancun Split Bridge Today & `~32k–63k`-Gas EIP-8288 `MULFIELD` Tomorrow:**
   - Sizes zero-allocation verification buffers via **`MergedFrame.sharp`** ($\text{siblings} + q \le 2^k + (h - k)q$, attained at $k = \lceil \log_2 q \rceil$, saving **`81,440 B`** of static reservation on 32-call batches; [`archaeology/18` §1.2 #11](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)).
   - **Target 4a (Cancun / Pectra / Osaka Today):** Emits the **`< 1.38M`-gas Split Native-`KECCAK256` (`104k–118k` gas 1-tree `PrefixBinPcs` `@GF(2^192)`) + `9.4 KB` Zero-Hash $\mathbb{F}_{p_{136}}$ (`298k` gas 8-gas `MULMOD`) GKR Verifier** ([Proof Machine 03 §3](03-multi-algebra-backends.md)).
   - **Target 4b (Draft `leanPCS` / EIP-8288 + `MULFIELD (0x1f)` Frame, Zero Circuit Change):** Because `MULFIELD (0x1f)` matches Aurora's exact polynomial-basis `Ext3 = GF(2^64)[Z]/(Z^3 + Z + 1)`, `R_d` compiles unchanged to a **`~32k–63k`-gas** `MULFIELD` PIOP + aggregated `PCS_claim` frame.
5. **Solana SBPFv3 Bytecode & `84,957 CU` Atomic PQ Custody (`trjitt` + `JortsKeccak256`):**
   - Lowers `R_d` through `trjitt`'s kernel-verified sBPF backend (`sol_keccak256` at `~85 CU/hash`), paired with **`JortsKeccak256`** (**`84,957 CU`** live 1-TX atomic PQ spend in a `1,081 B` transaction with `0` staging PDAs) and **`Cut-the-Hash`** (**`0.87 ms`** threshold PQ signing behind the `SD = 0` `OpenPermit` IT-MAC barrier; [`archaeology/18` §1.2 #12–13](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)).

---

## 4. Ground-Zero Open `FoldAcc`, Small-Space Streaming, & Straight-Line Tree Joins

Replacing `SuperNeo` CWSS rewinding and `IronSpartan` double-masking ([`archaeology/18` §§0, 2.1, 2.3, 2.5](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)), Aurora achieves fast, memory-bounded proving and recursion inside a **100% straight-line QROM spine**:

1. **Ground-Zero Open `FoldAcc` & Monolithic Small-Space Streaming Sumcheck (`ePrint 2025/611`, Default up to $2^{30}$ Cycles):**
   - Every `L ⇄ K` execution natively produces an open linear evaluation/commitment accumulator **`FoldAcc`**.
   - Single-host traces up to $2^{30}$ cycles prove monolithically in **$O(K + \sqrt{T})$ streaming RAM (`< 1.5×` time, `0` IVC recursion circuit, unconditional straight-line QROM!)**, avoiding reflexive tiny-shard memory re-commits.
   - `FoldAcc` directly powers **forward-in-L2 `< 1.5×` sparse MoE layer folding** (streaming expert activations without materializing whole-model witness tables) and asynchronous multi-party **`CoReceipt` half-turns** (`coCut` / `parkCut` / `fillCut`).
2. **1-Level `SlotReceipt` / 4-Ary Tree Joins (`CycleSound`), `[CWYZ26]` `JointOpening`, & `GigacircuitSparseRam`:**
   - Across true parallel multi-GPU shards (such as device-resident Vulkan **`duplex_round.comp`** provers sustaining **`3.55 s`/slot** and **`0.49` Solana slots/s** on 1 RX 6750 XT, bit-identical to CPU) or multi-actor turns:
     - Parametric $2^b$-key `CycleSound.KeyList` induction (`Base`, `Step`, `Join .closed`, `Join .shared`, `fan ≥ 2`) enforces state continuity in the `M_s` statement type;
     - **`GigacircuitSparseRam` rational UFD tree cancellation** (`prov ∈ {1=OnlyL, 2=OnlyR, 3=BothLR}`) cancels interior mutable-RAM handoffs in $O(|D_L| + |D_R|)$ with **`0` global timestamp sort** (`tree_cancelled_sparse_ram_sound`);
     - **`[CWYZ26]` `JointOpening` split-accumulation** folds multilinear evaluation claims in `< 2,000` `Ext` muls, deferring Merkle openings to one terminal batch.
3. **Eliminating the `33.17M`-Word Recursion Wall in `422.9k` Guest Cycles (Without `SuperNeo` or `Akita`):**
   - Primary benchmarks in [`archaeology/18` §§2.1, 2.3](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) exposed that lattice folding makes recursive verification *dramatically heavier*: `SuperNeo` hashes `211 KB`/step (`1.8M–2.8M` R1CS constraints/step, `0` QROM/ZK), and `Akita` + Setup Deferral still burns **`768.1M–878.7M` RISC-V guest cycles** across 8 GPUs (`7.42B` cycles at 1-level offload), whereas hash-based **`WHIR + Hotwire` recursively verifies 2 child proofs in `422,900` guest cycles (`171 ms` on 1 laptop — `1,816×` fewer cycles!)**.
   - Aurora eliminates `dww`'s `33.17M`-word recursive step wall (`fp-pcs.md`, [`archaeology/18` Trap 4](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) cleanly within straight-line QROM: **(i)** running all intermediate recursive/join steps in **`Plain` mode (`0` inner blinding banks)** immediately deletes the `52.2%` (`17.33M`-word) `SealC` mask-bank tax; **(ii)** `[CWYZ26]` `JointOpening` + staggered BaseFold amortizes query openings; and **(iii)** **`SealC` (2-eq product check) + single-codeword `OpeningShipped` (`1.14–1.25×` `0`-TV shift) + char-2 Hilbert-90 1-square packing** wraps **only** the external settlement or cross-principal `CoReceipt` cut!
4. **Constant-Template Fixed-Point `SemVm` Self-Recursion:**
   - Because `R_d` expresses region families via `for i < N` and width-3 `jaggedIntervalMbp` (`Aurora.Proof.JaggedLayout`), `R_d` has **$O(1)$ template size independent of activation counts $n_k$ or tree depth**, while Stage-1 Futamura specialization against `KeyList`'s $2^b$ fixed VKs delivers native specialized speed and constant-size fixed-point recursion.
