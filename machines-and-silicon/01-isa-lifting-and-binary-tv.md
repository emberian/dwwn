# 01 — Generic ISA Lifters and Post-Compiler Rust Disposal (`graph-refine++`)

**Position in stack:** Machine-code lifting, contract refinement, and native primitive acceleration layer (`L3a`). Replaces three handwritten symbolic executors (`rvlift`, `solana-lift`, `Dreggference/Evm`) with one two-stage partial evaluator, and collapses 112 Rust crates down to ~20 heap-free SIMD/GPU kernels verified post-`rustc` against `AuroraCore` specs.  
**Connects to:** [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & Supercompile](../foundations/03-staging-nbe-and-supercompile.md) · [Proof Machine 01: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [02 — Silicon & Hardware](02-hardware-rtl-and-physics.md)

---

## 1. Why Three Separate Lifters Grew—And How Two-Stage Partial Evaluation Unifies Them

In `dregg-winter-workshop`, three separate teams built three symbolic executors:
1. **`rvlift` (`RvLift/Arx/Lift.lean` + `sail-bridge`):** Lifts `RvLift.Isa` over `Sym` (`const | reg nz | init | off r m c w`) with 49 user-level machine-mode ALU/load/store entries bridged via `derive_sem` to official `Sail >= 0.17` (`emberian/sail-riscv-lean` on Lean 4.37, retiring `PanZk`'s duplicate `rv64Step`; `encdec`, `step`, CSRs, traps, and two-stage `Sv39 × Sv39x4` walks extend next for `aul4`).
2. **`solana-lift` (`SolanaLift/` + `trjitt`):** Relates `trjitt`'s sBPF decompiler (`14.6K` LoC) to Firedancer-conformance-tested `Svm` across SPL Token, region-selected memory, CPIs, and compute metering (`CheckedTransfer`).
3. **`Dreggference/Evm` (`Jaune`):** Symbolically lifts EVM execution (`~29K` LoC `Sym*`/`Seg*`/`Lower*` + `~30K` world/gas/call-frame semantics) against `Jaune` (`73,686 / 73,686` Byzantium..Pectra/BPO2 conformance tests).

All three lifters implement **the first Futamura projection of an ISA step function with respect to static code bytes**, over the exact same zero-cost abstract domain!

### 1.1 The Two-Stage ISA-Independent Lifter Pipeline

`rvlift/sail-bridge` (`b29abe0d4`, `61338dd44`) already proved the key engineering split on 49 Sail RISC-V instructions:

1. **Stage 1 — Per-Opcode Kernel-Checked Reflection (`ReflectDef` / NbE Unfolding, Once Per ISA Release):**
   - Given any external reference step function in $M_0$—official **Sail 4.37 RV64IMAC+H** (` emberian/sail-riscv-lean`, `0` custom axioms), **`Svm.stepInsn` (sBPF)**, **`Jaune.step` (Cancun EVM)**, **`IsaCt.stepX86` / `stepArm64`**, or **`SpirvSimt.step`**—we normalize `step(decode(opcode_pattern), state)` at compile time via Wood's Adjoint NbE (or `#reflect_def` `addDecl` equation checking).
   - Monads, bitvector width casts, helper calls, and record projections disappear into **one signature-parametric RVSDG-shaped step region** (`let` with binder kind, $\gamma$-muxes for privileged CSR/trap trees, $\theta$-families, and simultaneous parallel multi-writes—unifying all 7 legacy first-order IRs), certified equal to the upstream semantics (`Table.sound`, costing ~20–80 s per reflected load/store module at Stage 1, or amortized per Sail definition). That single `Table` feeds four readings simultaneously: circuit lifting (`lift`), program logic (`AuroraIslaris`), equivalence (`SydTv`), and constant-time leakage (`IsaCt`).
2. **Stage 2 — Generic Residualizing Supercompiler Over Explicit `Machine` / `Table` Hypotheses:**
   - Parameterized explicitly over per-machine `Table.enc` state projection (sBPF high-bit regions, EVM accounts/warmth/nonlinear gas), `CodeImmutable` (PMP / page-table `W^X`), `Env` syscall/trap contracts, and `StoresDisjointFromPtes` (`Aul4.KernelSpec.hoisted_twostage_tlb_sound`—preventing unsound store-forwarding across PTE mutations!), evaluating blocks in the **derived zero-cost domain** ([Foundations 03 §4](../foundations/03-staging-nbe-and-supercompile.md)):
     $$\mathcal{D}_{\text{word}} \;=\; \mathsf{Aff}_{\mathbb{F}_2[\mathsf{rsm}]}(\mathsf{Var}) \;\times\; \mathsf{KnownBitsMask} \;\times\; \mathsf{LazyConstOffset}(\text{width } 32/64)$$
     paired with **byte-accurate store-to-load forwarding** (`Rec` interval overlay) and **batched counter-exclusion range checks** (`off r c ≠ 0` runs collapsed to 1 `ltu`!).
   - **Upward Structure Recovery (Gadget & Loop Recognition):**
     - *Loop $\to$ `Family` Folding:* Consecutive unrolled trace segments matching up to affine register/pointer induction steps fold into a single `for i < N` `Family` with `MBP` port addresses; static array writes (like writing pixels `base + 4*i` to a framebuffer!) discharge via **Link Rule 1 (`Identity`)** with **zero Twist memory argument**!
     - *Intrinsic Recognition:* Slotted e-graph + `SlabKey.Sim` / `Exact` matching recognizes compiled `memcpy`, `Keccak-f[1600]`, `SHA-256`, `BLAKE3`, or `U256` modular multiply sub-DAGs in guest machine code and rewrites them via a checked backward simulation (`SlabCall.lift_sound`) into native coprocessor calls!

### 1.2 Dual Direction for Smart Contracts: Compile Down OR Lift & Refine Up

For Ethereum (`Jaune`) and Solana (`Svm`) contracts (`DreggFiVault`, `DreggPortal`, `DreggFiYieldAdapter`, `Bushel` cells, and proof receivers):
- **Forward synthesis (preferred):** Author contract transition logic and proof receivers directly in `AuroraCore` ($M_0 \to L$), prove conservation/privacy/reentrancy properties in $M_0/G$, and compile `L → EvmDsl → Jaune` and `L → trjitt → SBPFv3`.
- **Backward translation validation (for hand-tuned gas/CU kernels):** Lift existing EVM bytecode or sBPF `.so` ELF into `L` via Stage 1 + Stage 2, and check refinement against the `L` specification via `Exact` / `SydTv` simulation replay!

---

## 2. Disposing of 100+ Rust Crates Without Aeneas MIR Maintenance

### 2.1 Why 112 Rust Crates Accumulated—And What Belongs Where

In `dregg-winter-workshop`, Rust grew to 1.2M+ lines across 112 crates because Lean lacked unboxed arrays, zero-GC compilation for algebraic datatypes, and SIMD/GPU access. Consequently, planners (`build_plan_in`), statement encoders (`word_rows_lean::words`, `flat_lean::statement`), layout packers, Merkle builders, transcript schedules, verifiers, and vat runtimes were all written in Rust—creating constant drift against Lean models.

In `dwwn`:
- **100% of control, layouts, `MBP` placement, codecs, transcript schedules, planners, verifiers, `Lair`/`Bushel`/`Umem` kernel logic, and `DragonsNet` protocol state machines live in `AuroraCore` ($M_0 \to L_{\text{SkewRig}}$)**, compiled to zero-runtime C99 / sBPF / WASM / EVM!
- **`DataRefinement` (`@[csimp]` / `SkewRig` `uniq` slices + `ExprCAM` 64-bit packed arenas)** eliminates the byte-by-byte FFI bottleneck that made `SlbcCheckC` 13× slower on first cut: statements and witnesses pass as zero-copy `64`-bit aligned word slices (`*const u64`, `len`).

### 2.2 The Verifier & TCB FFI Rust Footprint: One `< 3,000` LoC `#![no_std]` Kernel Crate (`dwwn-accel`)

*(Scope note: Non-TCB prover orchestration, Vulkan dispatch plumbing, networking/CLI tooling, and ~350K LoC of preserved cryptographic/MPC/FHE research crates remain in the workspace outside the verifier TCB; what collapses to `< 3,000` LoC is the **trusted/FFI compute kernel surface**, eliminating all 95+ Rust specification/planner/verifier mirrors and 181 duplicated `@[extern]` declarations! Simple slice kernels can also emit directly from Lean via `trjitt` + `LeanSvmJit/ElfX64` without touching `rustc`.)*

Once `L` owns all control and data structures, the 181 redundant per-receiver `@[extern]` symbols in `compiled-lean-trust.md` collapse to **~20 pure, allocation-free, fixed-ABI `extern "C"` slice primitives** (plus a thin OS/socket/Vulkan device shell):

1. **Binary Tower & Parametric Prime/Cyclotomic Slice Kernels (~10 fns):**
   - `gf2_{64,192,320}` & parametric `prime61_ntt` / `cyclo_mod_ntt` vectorized slice `mul`, `mac`, `inv_batch`, `eq_table_expand`, `novel_basis_bfly`, `affine_fold_pair`, `bit_matrix_transpose_64x64` (`AVX-512 GFNI + VPCLMULQDQ`, `ARM64 PMULL + EOR3`, `wasm32 +simd128`).
2. **Sponge & Merkle Layer Kernels (~4 fns):**
   - `keccak_p1600_{12,24}_x4_x8`, `turboshake256_merkle_layer`, `keccak256_merkle_layer`.
3. **Bulk Streaming Prover Pass Kernels (~6 fns, CPU SIMD + Vulkan SPIR-V):**
   - `arx_flock_skip_round0` (256-row byte-fold on AES subspace), `sumcheck_deg2_deg3_fold_pass`, `pointer_link_onehot_hist`, `fastbool_popcount_gram`, `c127_rns30_gemm_tile`, `ptq1_0_four_russians_pass`.

---

## 3. Sewell-Style `graph-refine++` Over Post-`rustc` `.rlib` & `.spv` Bytes

Why *not* verify `dwwn-accel` via Charon/Aeneas MIR extraction?
- Aeneas breaks across `rustc` nightly upgrades, **rejects `unsafe` hardware SIMD intrinsics** (`_mm512_gf2p8affine_epi64_epi8`, `_mm512_clmulepi64_epi128`, `vmull_p64`, inline asm), has no constant-time microarchitectural leakage model, and **still trusts LLVM's backend** not to miscompile or introduce secret-dependent branches!

Instead, because `dwwn-accel` has **zero heap allocation, zero trait objects, zero `Vec`/`HashMap`, and simple counted loop headers**, post-compiler binary translation validation (`Qsag/Machine/{ElfParse, IsaCt, SydTv, SpirvSimt}.lean` + `Obend/Hardware/Gpu/Rdna2`) is both **strictly stronger** (removes `rustc` *and* LLVM from the TCB!) and completely tractable:

```
  dwwn-accel (Rust SIMD / Vulkan GLSL) ──(rustc / glslang)──► .rlib ELF64 (x86_64, aarch64, rv64) & .spv
                                                                              │
                                                    [ElfParse / SpirvParse + Stage-1 Decoded ISA Sem]
                                                                              ▼
  Canonical L Spec (AuroraCore) ◄──(SydTv LoopRelationCert + Exact/Gröbner/BV Replay)── Cut-Point L Graph
```

### Upgrading `SydTv` to Full `graph-refine++`

In `dregg-winter-workshop`, `Qsag/Machine/SydTv.lean` already parses real post-`rustc` `.rlib` `.text` sections, decodes x86-64 (`GFNI`/`VPCLMUL`) and AArch64 (`PMULL`/`SHA3`), and proves arbitrary-$n$ functional equivalence + **DOIT / `PSTATE.DIT` constant-time instruction/address trace secret-independence** + register scratch-zeroization on exit (`vzeroall` / `xor`) for 5 looping SIMD kernels (and `SpirvPoseidon2UniversalEntry.lean` proves universal arbitrary-state equivalence on compiled `.spv` GPU shaders!).

Replacing `SydTv`'s 6-op toy `Expr` and per-kernel manual loop proofs with `AuroraCore`'s `L` IR + `Judge` certificates upgrades it to automated Sewell–Thomas `graph-refine++`:
1. **Automatic Basic-Block Cut Lifting:** Between entry, loop headers (`loopHeads`), and exit (including wrapper `n == 0` early-return guards so raw `n = 0` wrap hazards are verified on the actual entry symbol!), Stage-2 NbE lifts every decoded x86-64 / AArch64 / RV64 / SPIR-V / RDNA2 basic block into an `L` DAG expression + `StepObs` leakage trace (`PC`, memory addresses, variable-time operand check).
2. **Untrusted SMT / Gröbner Cut-Point Solver $\to$ Kernel-Checked `LoopRelationCert`:** An external solver aligns each machine loop cut-point with the `for i < n` induction state of the canonical `L` specification, emitting:
   - An `R_lrat_rup` (bitblasted GF(2)/carryless/SWAR) or `R_grobner` (modular prime `Fp61`) equivalence certificate on the loop body and epilogue,
   - A structural non-aliasing / frame check on pointer strides (`ptr_out` disjoint from or equal to `ptr_in`), and
   - A decidable constant-time `StepObs` check verifying that `PC` branches, memory offsets, and non-DOIT instructions depend **only** on `Pub`-graded pointer/length arguments and never on `Hid` witness slices!
3. **Zero Compiler Trust (`AuroraIslaris` + `AuroraDimSum`):** `AuroraIslaris` ([Archaeology 14 §2.5, §3](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)) verifies the actual compiled Rust entry symbol (including `n == 0` zero-trip guards and `vzeroall` scratch wipes) via Stage-1 NbE micro-trace pruning + zero-backtracking `evalLi` (`0` `Isla` or Z3 in TCB, shrinking `SydTv` proof code `35×`!), and links `.rlib`/`.spv` directly to `AuroraCore` $L$ via choice-free `BiCTree` wrappers $\lceil \cdot \rceil_{\text{Elf}\leftrightharpoons L}$. Both `rustc` and LLVM drop completely out of the TCB.
