# 01 — Single-Target Mode-`M_s` ISA Lifting, Semantic Linking (`⟦(Φ ; Δ) ⊢[B] τ⟧`), and Binary Translation Validation

**Position in stack:** Authoritative 1-table 4-reading ISA lifting, semantic target-code linking for verified external ASM/C and SIMD/GPU kernels, and cut-point binary translation validation (`L3a`). Eliminates separate symbolic-executor and zkVM IR twins by staging authoritative machine semantics in `M_s` directly into `Aurora.Core.Syntax.Term`.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & Supercompile](../foundations/03-staging-nbe-and-supercompile.md) · [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [02 — Hardware RTL & Physics](02-hardware-rtl-and-physics.md) · [04 — `aul4` Cross-Arch Microkernel](04-aul4-cross-arch-microkernel.md) · [Archaeology 16 — Semantics-First Architecture](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water & External Verified Specs](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Zero-Twin ISA Lifting: 1 Table, 4 Readings, Staging Directly Into `Aurora.Core.Syntax.Term`

In legacy stacks, each guest architecture (`rvlift`, `solana-lift`, `Dreggference/Evm`, `SydTv`) grew its own handwritten symbolic executor and lowered through intermediate step-region or semantic-VM IR twins. Under Aurora's scar-free single-target law (`forbid_parallel_ir_twins = true` in [`WORKDAG.toml`](../WORKDAG.toml)), **zero parallel intermediate IR twins exist**: every lifter interprets one authoritative per-ISA instruction table in compile-time staged mode `M_s` (`Aurora/Meta/Stage.lean`) and residualizes directly into the multi-sorted `(Φ ; Δ)` polarized normal form `Aurora.Core.Syntax.Term` (`Aurora/Core/Syntax.lean`).

### 1.1 One Authoritative Instruction Table, Four Simultaneous Readings

Each hardware or virtual ISA registers a single kernel-checked semantics table (`0` custom axioms):
1. **RISC-V (`Sail` RV64GC/V/H + `BinaryJoltQed`):** Official `Sail >= 0.17` RV64IMAC+V+H (`Zicsr`, `Zifencei`, `S/U/H`, `Sv39 × Sv39x4`), reusing `a16z/binary-jolt` (`BinaryJoltQed`, `0 sorry`, `MIT OR Apache-2.0`) for Sail `LeanRV64D` RV64IM fallback-interpreter refinement, misaligned vectorized memory ports, and `OneHotMirror` lemmas rather than re-proving user-mode RISC-V from scratch.
2. **Solana sBPF (`Svm` + `trjitt`):** Firedancer-conformance-tested `Svm` across region-selected virtual memory, CPIs, and compute-unit metering.
3. **Ethereum EVM (`Jaune`):** `73,686 / 73,686` Byzantium..Cancun/Pectra conformance-tested `Jaune` world, gas, and call-frame semantics.
4. **Native SIMD & GPU Compute (`IsaCt` x86-64/AArch64 + `SpirvSimt`):** Decoded ELF64 `.o`/`.rlib` machine-code semantics (`GFNI`, `VPCLMULQDQ`, `AVX2`, `NEON`/`PMULL`/`SHA3`) and binary `.spv` Vulkan compute semantics (`duplex_round.comp`) with SIMT race-freedom.

From **one** authoritative instruction table per ISA, Aurora derives four consistent readings without transcription drift:
- **Reading 1 (`stage` / `Aurora.Meta.Stage`):** Stage-2 Futamura partial evaluation over static code bytes into `Aurora.Core.Syntax.Term`;
- **Reading 2 (`AuroraIslaris`):** Zero-SMT machine-code separation logic over `evalSem`;
- **Reading 3 (`SydTv`):** Cut-point post-compiler binary translation validation;
- **Reading 4 (`StepObs` / `IsaCt`):** Architectural and bounded-window speculative constant-time leakage verification (`isDoitSafe`, `specCapSafe`, `secrecy_noninterference_pub`).

### 1.2 Mode-`M_s` Stage-2 Partial Evaluation Into Multi-Sorted `L ⇄ K` (`stage_sound`)

`Aurora/Meta/Stage.lean` implements the first Futamura projection of an ISA step function inside `M_s` via LNL Normalization-by-Evaluation (NbE), the zero-cost `Aff_M(Cell)` virtualizer, and an ANF let-insertion monad (`stage_sound` proved once under `#verify_executable`):

1. **Direct Multi-Sorted `Aurora.Core.Syntax.Term` Output (Zero Bit-Unpacking Loops):**
   - Native `.word (w : Nat)` backed by `BitVec w` (`bv_decide` / `omega`), `.bool`, `.unit`, `.addr` (`BitVec 64`), `.cap` (`CapHandle`), and `.alg (r : Sig.Regime)` (`GF(2^64)`, `GF(2^192)`, $\mathbb{F}_{p_{61}}$, $\mathbb{F}_{p_{136}}$);
   - Explicit readable machine and control primitives: `readReg`, `readPc`, byte-width-accurate `memLoad(byteWidth)`, upstream speculative capability squash `specCapCheck`, active-arm `gammaMux`, counted `thetaLoop` (`for i < N` with `MBP` port maps), and duplicate-free snapshot `parCommit` (unifying simultaneous parallel multi-writes across registers and memory);
   - Cross-regime `bridgeCut` (`bridgeCut_shared_bits_sound`), handing shared `{0, 1}^w` bit/limb boundaries between `BitVec w` machine words and algebraic regimes via `BitZ` v4 `MappedSumcheck` (`0` inner Merkle trees, `0` rewinding);
   - **Three Folds Over One Normal Form:** `evalSem` (`StepOutcome × StepObs`), `costDynamicWcet` (`gammaMux = max`), and `costStaticCircuit` (`gammaMux = sum`).
2. **Explicit Stage-2 Machine Hypotheses & Hoisted Two-Stage TLBs:**
   - Residualization is parameterized explicitly over `CodeImmutable` (PMP / page-table `W^X`), `Env` syscall/trap contracts, nonlinear gas/CU accounting, and `stores(R) ⊥ pteFootprint`.
   - Under `stores(R) ⊥ pteFootprint`, `Aul4.hoisted_twostage_tlb_sound` (`Aul4/KernelSpec.lean`) replaces up to 15 per-access `Sv39 × Sv39x4` nested PTE reads with **one** hoisted region-entry page lookup (`buildHoistedTlbLut`) discharged via a block-strided `Hotwire` `PointerLinkCo` check—while `self_modifying_pte_store_diverges_without_rewalk` proves the disjointness guard necessary.
   - Over known code pages, `Aff_M(Cell) × KnownBitsMask × LazyConstOffset` folds straight-line ALU wiring for `0` committed cells, forwards byte-accurate stores to loads, collapses unrolled induction loops into `thetaLoop` families (`Identity` placement = `0` `Twist` overhead on static array sweeps), and rewrites recognized `Keccak-f[1600]` / `SHA-256` / `BLAKE3` / `U256` sub-DAGs into verified coprocessor ports via `ConvDag` / `SlottedCert3` replay.
3. **Dual Direction for Smart Contracts (`Jaune` EVM & `Svm` sBPF):**
   - *Forward synthesis (normative):* Author transition logic and receivers in `M_s → L ⇄ K`, verify conservation and safety in `G`, and emit runtime-free C99, WASM, `Jaune` EVM, and `trjitt` `SBPFv3`.
   - *Backward translation validation:* Lift hand-tuned EVM bytecode or sBPF `.so` ELF into `Aurora.Core.Syntax.Term` and replay simulation equivalence against the specification term.

---

## 2. Semantic Linking (`⟦(Φ ; Δ) ⊢[B] τ⟧`) and External Verified Native ASM/C Reuse

In `dregg-winter-workshop`, 112 Rust crates accumulated because planners, codecs, `MBP` layouts, transcript schedules, verifiers, and low-level arithmetic were duplicated across Rust and Lean. Aurora moves **100% of control, `JaggedLayout` planners (`planJaggedSegments`), `GIDesc` zero-copy word-slice codecs, transcript schedules, receivers, and OS kernel logic into Lean `v4.37.1` (`M_s → L ⇄ K`)** under `GNU AGPL-3.0`.

Instead of maintaining a massive custom cryptographic codebase or fragile `rustc`-nightly MIR extraction (which rejects hardware SIMD intrinsics and trusts LLVM's backend), native object modules link against compiled `L ⇄ K` code through **Amal Ahmed's semantic realizability relation**:

$$\text{asm\_or\_obj} \;\in\; \llbracket (\Phi \mathbin{;} \Delta) \vdash_{[B]} \tau \rrbracket$$

defined directly over target machine states (`ElfParse` / `IsaCt` / `Sail` / `SpirvSimt`) up to `BiCTree` contextual backtranslation (`AuroraDimSum`), worst-case budget bound $B$ (`costDynamicWcet`), and polytime/TRNG `KnoxIPR` wire-and-microarchitectural leakage bounds ([Archaeology 16 §2.2](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md), [Archaeology 18 §3](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)).

### 2.1 External Battle-Tested Verified Libraries (`0 sorry`, `AGPL-3.0`-Compatible)

1. **`awslabs/s2n-bignum` (`Apache-2.0 OR ISC OR MIT-0`, HOL Light Object-Code Proofs):**
   - Verified directly at assembled `x86_64` (`BMI2`/`ADX`/`AVX2`) and `aarch64` (`NEON`/`SHA3`/`PMULL`) ELF/Mach-O `.o` machine-code bytes (`0` C/Rust compiler trust, ISA constant-time proved, directly parseable by `ElfParse`).
   - Provides 256–512-bit bignum & Montgomery arithmetic (`montmul`, `word_divstep59`), `Curve25519`/`Edwards25519`, `secp256k1`, `P-256/384/521`, ML-KEM & ML-DSA AVX2/NEON NTTs, SHA-3 `keccak_f1600` 1x/4x, and ARM64 `FEAT_PMULL` GHASH behind `⟦(Φ ; Δ) ⊢[B] τ⟧` ABI specs.
2. **`formosa-crypto/formosa-libjade` (`CC0-1.0 OR Apache-2.0`, Jasmin/Coq + EasyCrypt + `Spectre-sct`):**
   - Coq-verified Jasmin compilation to `x86_64` AVX2 assembly with EasyCrypt ROM IND-CCA / hedged EUF-CMA proofs and **`jasmin-ct` Speculative Constant-Time (`Spectre-sct`: Spectre v1/v4/RSB)** protection (`< 1%` overhead, `37.3k` cycles ML-KEM-768 keygen).
   - Primary `x86_64` AVX2 backend for FIPS 203 **ML-KEM-512/768/1024**, FIPS 204 **ML-DSA-44/65/87**, FIPS 202 **SHA-3 / SHAKE128/256 / 4-way `Keccak4x`**, X25519, and ChaCha20-Poly1305 (paired with `mlkem-native` / `mldsa-native` + `s2n-bignum` on `aarch64`).
3. **`mit-plv/fiat-crypto` (`MIT OR Apache-2.0`) & Reusable Lean 4 Specs:**
   - `fiat-crypto` synthesizes Coq-verified overflow-free scalar limbs for custom SNARK primes ($p_{61} = 2^{61}-2^{54}+1$, $q = 2^{176}-233$).
   - Lean 4 libraries supply zero-`sorry` polynomial, coding-theory, and hash conformance specs: `Verified-zkEVM/CompPoly` (`0`-Mathlib runtime `NTTFast.Packed` / `Mont64x4` / `BF128Ghash`), `Verified-zkEVM/ArkLib` (`[CWYZ26]` `AffineCombiner`, `[DKT26]` `johnson_lineMCA_probability`, `ZeroCheckGruen`), `a16z/binary-jolt` (`BinaryJoltQed`), and `Verified-zkEVM/hash-specs` + `argumentcomputer/Blake3.lean`.
4. **Mandatory `celabshq/libcrux` Per-Crate Audit Caveat:**
   - On pure-Rust / WASM targets without inline ASM, only `hax`/F*-verified **`[verified]`** crates (`libcrux-ml-kem`, `libcrux-ml-dsa`) and Low*-derived **`[verified-hacl]`** crates (`chacha20poly1305`, `ed25519`, `curve25519`, `p256`, `sha2`, `blake2`, `hkdf`, `hmac`) qualify.
   - **`libcrux-sha3`, `libcrux-aes`, and `libcrux-p384` are marked `[pre-verification]` (UNVERIFIED!)** and are strictly barred from Aurora's verified TCB—SHA-3/TurboSHAKE and AES/GHASH link exclusively to `formosa-libjade`, `s2n-bignum`, `EverCrypt` Vale, or in-house `ElfFunctionalEquiv` kernels.

### 2.2 The In-House Crown-Jewel Kernel Surface (`< 3,000` LoC `#![no_std]` `dwwn-accel`)

*(Scope note: Non-TCB prover orchestration, Vulkan dispatch plumbing, networking/CLI tooling, and research crates remain outside the verifier TCB; the trusted native compute surface shrinks to `< 3,000` LoC covering the exact primitives with zero external verified equivalents.)*

1. **Inline Compile-Time Binary Towers (`GFNI` / `VPCLMULQDQ` / `PMULL` `GF(2^{64/192/320})`):** Polynomial-basis `GF(2^64)`, `GF(2^192)` (`Ext3 = GF(2^64)[Z]/(Z^3+Z+1)`, **`4.0 ns/mul`** inline compile-time `clmul`, eliminating the `14.2 ns` per-product `OnceLock` dispatch trap), and `GF(2^320)` inner-product, LCH additive-FFT, and `[CWYZ26]` affine-fold slice kernels.
2. **4-Way MPC & Proof-Transcript `Keccak4x` / `TurboSHAKE256` + Native SIMD `BLAKE3`:** Proved from assembled ELF64 bytes (`Keccak4xEquiv`) or `SydTv`-validated against `Blake3.lean` with ISA constant-time leakage traces.
3. **Binary SPIR-V Device-Resident Sumcheck (`duplex_round.comp`):** Formally verified `.spv` compute-shader pipeline (`SpirvSimt`) squeezing Fiat-Shamir challenges directly on the GPU across dense sumcheck rounds in 1 Vulkan submission, bit-identical to CPU `evalSem`.

---

## 3. Cut-Point Binary Translation Validation (`SydTv` $\to$ `Aurora.Core.Syntax.Term`)

```text
  s2n-bignum / libjade / dwwn-accel (.o / .rlib ELF64 & .spv)
                          │
    [ElfParse / SpirvParse + 1-Table Authoritative ISA Semantics]
                          ▼
  Cut-Point Staged Term  ◄──(LoopRelationCert + ConvDag / LRAT / Gröbner)──►  Canonical L ⇄ K Spec
                          │
                          ▼
           asm ∈ ⟦ (Φ ; Δ) ⊢[B] τ ⟧  (0 rustc / clang / LLVM / glslang in TCB)
```

1. **Entry-to-Exit Basic-Block Staging:** Between the real compiled entry symbol (including `n == 0` zero-trip early-return guards and exit `vzeroall` / scratch-register wipes!), `loopHeads`, and `ret`, Mode-`M_s` staging lifts each decoded `x86_64`, `aarch64`, `rv64`, or `SPIR-V` block directly into `Aurora.Core.Syntax.Term` alongside its `StepObs` trace (`readPc`, memory addresses, `isDoitSafe`, `specCapCheck`).
2. **Untrusted Solver $\to$ Kernel-Checked `LoopRelationCert`:** External SMT/Gröbner solvers propose cut-point invariants aligning machine loops with `thetaLoop` (`for i < n`) specs and emit `R_lrat_rup` (`BitVec w` / `GF(2)` carryless) or `R_grobner` ($\mathbb{F}_{p_{61}}$) certificates plus pointer-stride disjointness checks.
3. **Compositional `BiCTree` & `KnoxIPR` Closure:** `evalSem` replay + decidable `StepObs` checking verifies that control flow, memory addresses, and instructions depend solely on `Pub` pointer/length bounds (never `@Hid` witnesses), sealing each binary routine inside `⟦(Φ ; Δ) ⊢[B] τ⟧` with `rustc`, `clang`, `glslang`, and LLVM completely outside the TCB.
