# 05 — Register- & `CapNode`-Scoped `SkewRig` `TCU`s, Tri-Modal `PAST` Systolic Silicon, and `TensorLayout ↪ MBP` Co-Design

**Position in stack:** Normative capability and tensor/cryptographic accelerator hardware-software co-design specification (`L3e`). Defines how `Aurora.Core.ModesAndGrades` 3-bit `FIPGrade` capabilities (honestly scoped to registers, `TCU` endpoints, and `CapNode` descriptors—never per-cache-line DRAM tags), the kernel DMA Lease Steward, $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP` (`Aurora/Proof/JaggedLayout.lean`), and Ground-Zero `FoldAcc` proof-folding realize in deterministic, zero-reactive-cache silicon and PCIe-IDE/TDISP / CXL-TSP blades.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [Proof Machine 03: Multi-Algebra Backends](../proof-machine/03-multi-algebra-backends.md) · [01 — ISA Lifting & Semantic Linking](01-isa-lifting-and-binary-tv.md) · [02 — Hardware RTL, Bitstream Cones & Physics](02-hardware-rtl-and-physics.md) · [03 — TigerStyle, ZNS & `(t, N)` Blades](03-tigerstyle-storage-transports-and-rack.md) · [04 — `aul4` Cross-Arch Microkernel](04-aul4-cross-arch-microkernel.md) · [Semantic OS 02: Five-Primitive Kernel & `Umem`](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Protocols 02: `< 1.5×` MoE `zkML` & POA](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [Archaeology 15 — Hardware Co-Design & `< 1.5×` MoE `zkML`](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md) · [Archaeology 18 — Proof Cold Water](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Architectural Division of Labor: `TCU` Lease Steward, Register/`CapNode`-Scoped `SkewRig`, and `PAST` Streams

Conventional heterogeneous SoCs entangle three concerns that fight each other in silicon:
1. **Reactive Cache & Arbiter Non-Determinism:** Hardware L1/L2 caches, dynamic NoC arbiters, and reactive directory states introduce data-dependent timing channels and multi-hundred-cycle `WCET` uncertainty, defeating cycle-exact scheduling and constant-time (`DIT = 1` / `isDoitSafe`) execution.
2. **Universal Per-Cache-Line DRAM Tag Tax & Revocation Sweeps:** Classic CHERI attaches out-of-band validity tag bits to *every* 128-bit word / cache line in DRAM (taxing HBM3e/GDDR7 capacity, ECC controllers, and 256B/512B tensor bursts) and lacks provenance indirection, forcing intrusive `Cornucopia` stop-the-world memory sweeps to prevent use-after-free.
3. **Siloed ML vs. Straight-Line QROM Cryptographic Silicon:** TensorCores saturate on `FP4`/`FP8` GEMMs while starving on `GF(2^64) ⊂ GF(2^192)` carryless folding, $\mathbb{F}_{p_{61}}$ Solinas sumchecks/NTTs, and `Keccak`/`TurboSHAKE`/`BLAKE3` ARX rounds—forcing provers to shuttle traces back and forth to HBM.

Aurora's normative `L3e` hardware architecture—staged from `(L_SkewRig ⇄ K_μ~μ) < M_s < G` (`Aurora.Core.Syntax.Term`) to **LLVM/MLIR `CIRCT`** (`HW` / `Comb` / `Seq` / `Verif`) + `SiliconEquiv` + post-synthesis Yosys/Bitwuzla LEC ([02 — Hardware RTL](02-hardware-rtl-and-physics.md))—separates each tile into three orthogonal, non-interfering planes:

```text
  ┌─────────────────────────────────────────────────────────────────────────────────────┐
  │                        Sovereign Heterogeneous Tile (`L3e`)                         │
  │                                                                                     │
  │  ┌───────────────────────────────────┐    ┌──────────────────────────────────────┐  │
  │  │ 1. Trusted Communication Unit &   │    │ 2. Control / `aul4` Capability Core  │  │
  │  │    DMA Lease Steward (< 8% area)  │◄──►│    (or TileMux Micro-Controller)     │  │
  │  │ • 64 `GenToken(slot,gen)` leases  │    │ • 3b `FIPGrade` in Arch Cap Regs &   │  │
  │  │   (`cancel_never_releases`)       │    │   `CapNode` descriptors ONLY         │  │
  │  │ • `SpaceBank` `Hue` physical PMP  │    │   (0 per-cache-line RAM tag bits!)   │  │
  │  │ • `(B, T)` `SchedCtx` rate-meter  │    │ • `SpecCapGate` (`specCapCheck`)     │  │
  │  └────────▲─────────────────▲────────┘    └──────────────────▲───────────────────┘  │
  │           │ Packetized NoC  │ F2 Gauss-Jordan Zero-Conflict  │ `Teal`-lifted ICU    │
  │           │ (`Hemiola` /    │ DMA (`JaggedLayout.detF2 = 1`) │ stream dispatch      │
  │           │ `PCIe-IDE/TSP`) ▼                                ▼                      │
  │  ┌────────┴──────────────────────────────────────────────────────────────────────┐  │
  │  │ 3. Banked Swizzled Tile SRAM (`Codeword-IS-Storage`, `PERM_STORE_CAP = 0`)    │  │
  │  │    + Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`, `II = 1`, 0 cache)│  │
  │  │ • Shared AND + `mode_gf2`-gated CSA tree (> 82% shared silicon):              │  │
  │  │   Mode A: 16x `MXFP4`/Ternary/INT8 -> 640b Kulisch/`Ziv` deterministic accum  │  │
  │  │   Mode B: `GF(2^64) ⊂ GF(2^192)` `BinPcs [CWYZ26]` + `BitZ` + bit-sliced ARX  │  │
  │  │   Mode C: `61b Solinas` `Fp61` (`LiftWHIR`) & Dual `30b RNS` (Matrix-FHE)     │  │
  │  │ • In-Situ `FoldAcc` Tap: 7-bucket Horner `W·eq(r_ℓ)` + `[RRR16]` `Y=XA` tap!  │  │
  │  └───────────────────────────────────────────────────────────────────────────────┘  │
  └─────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Honest Register- & `CapNode`-Scoped `SkewRig` Enforcement + Kernel DMA Lease Steward

### 2.1 Zero Per-Cache-Line RAM Tag Bits: Architectural Registers & `CapNode` Descriptors Only

Mirroring `Aurora/OS/Kernel.lean`'s strict **16-ary `CapNode` vs. zero-authority `DataLeaf` Partition** ([Semantic OS 02 §1](../semantic-os/02-umem-sel4rt-and-resumptions.md)):

1. **Tag-Free Commodity HBM, DRAM, & NVMe ZNS (`PERM_LOAD_CAP = PERM_STORE_CAP = 0`):**
   - Over `99.5%` of physical memory holds zero-authority `DataLeaf` pages (`roSensory` `MXFP4` model weights and pre-butterfly `TensorZoda` codewords, `rwTwistPage` activations and KV caches, `fheRegion` RNS matrices).
   - `RadixWalkSpec` PTEs (`Aul4/KernelSpec.lean`) and `TCU` memory endpoints mark all `DataLeaf` regions `PERM_STORE_CAP = 0`. Capability stores (`csc`) to a `DataLeaf` trap synchronously; capability loads (`clc`) from a `DataLeaf` force `hw_fip_grade := 000` (inert `.zero`).
   - **Consequence:** Standard commodity HBM3e, GDDR7, LPDDR5X, and CXL memory controllers run at 100% native burst efficiency with **zero** per-cache-line RAM tag bits, **zero** out-of-band tag DRAM slices, and **zero** tag-cache amplification.
2. **3-Bit `SkewRig` (`FIPGrade`) Tags Scoped Strictly to Architectural Capability Registers, `TCU` Slots, & `CapNode` Descriptors:**
   - Only architectural capability registers (`c0..c31`, `pcc`, `csp`), the 64 hardware `TCU` endpoint slots, and dedicated kernel-managed `CapNode` / `SoonSlot` descriptor frames (`PERM_STORE_CAP = 1`, `< 0.5%` footprint backed by dedicated on-die descriptor Tag-SRAM) carry a **128-bit capability descriptor + 3-bit hardware `FIPGrade` tag** (`Aurora/Core/ModesAndGrades.lean`):

| Bits | Field | Hardware Enforcement Semantics |
|---|---|---|
| `Tag [2:0]` | `hw_fip_grade` | `000` = `zero` (inert data, non-dereferenceable as authority); `001` = `uniq` (sole mutable/retypeable pointer; register move clears source tag to `000`); `010` = `lin` (read-only borrow); `011` = `linExact` (exact-once `SoonSlot`/`InFlightLease` token; traps on overwrite without explicit `consume`, matching `linExact_neither_droppable_nor_duplicable`); `100` = `omega` (duplicable read-only `roSensory` capability); `101` = `sealed` (inert until `cinvoke` / `TCU` call gate). |
| `[127:116]` | `bank_hue` (`12b`) | `SpaceBank` CDT physical isolation domain (`PRISM` `arXiv:2608.26367` Hue). Checked in 1 cycle against the **Hue-Addressed Memory (`HAM`)** range table *after* VA-to-PA translation—confining even an untrusted guest OS's bogus page tables. |
| `[115:96]` | `alloc_color` (`20b`) | Allocation/`MountStub` provenance ID (`PICASSO` `arXiv:2602.09131` Color, $2^{20}$ arenas per Hue). Checked in 1 cycle against the on-tile 1-bit **Provenance-Validity Bitmap (`EPVT`, `128 KiB` SRAM)**: flipping 1 bit retracts all capabilities under a `revokeBank` `SpaceBank` subtree in **$O(1)$ cycles with zero memory sweeps**. |
| `[95:64]` | `bounds_perm` (`32b`) | Compressed floating-point base/length mantissa + `{R, W, X, LoadCap, StoreCap, Invoke}` permissions (monotonicity checked via `bv_decide` `R_lrat_rup`). |
| `[63:0]` | `cursor_addr` (`64b`) | Virtual or tile-local byte cursor (`BitVec 64`). |

### 2.2 Hardware `TCU` & Kernel DMA Lease Steward (`cancel_never_releases`)

Adapting Barkhausen Institut's `M3x / TileMux` `TCU` to Aurora's linear IO lease discipline ([03 — TigerStyle & Transports §3](03-tigerstyle-storage-transports-and-rack.md)):
- **Compute Tiles Cannot Forge NoC Packets:** Compute cores and `PAST` arrays have **zero** raw addressability to the inter-tile NoC or off-chip `PCIe 6.0 IDE/TDISP` fabric. All cross-tile messages and DMA transfers pass through **64 hardware `TCU` Endpoint Registers (`ep_0 .. ep_63`)** configured exclusively by the `aul4` / `Aurora/OS/Kernel.lean` capability plane.
- **Hardware-Enforced DMA Lease Steward (`GenToken(slot, gen)`):**
  - Each `TCU` DMA/Send endpoint stores `(remote_tile, remote_ep, local_pa_base, len, bank_hue, expected_gen : UInt62, lease_state : Idle | InFlight | Canceling, sched_budget_rem, sched_period)`.
  - `tcu.dma_submit` atomically transitions `Idle → InFlight`, locking the source/destination physical window inside the kernel **DMA Lease Steward** against core mutation or `SpaceBank` reuse (`loan_time` in §3.1).
  - `tcu.request_cancel` (`InFlightLease ⊸ CancelingLease`) transitions `InFlight → Canceling` **without** unlocking the memory window; **only** receipt of the remote `TCU` or NVMe/NIC terminal completion flit transitions `Canceling/InFlight → Idle` and increments `expected_gen := expected_gen + 1`—enforcing `cancel_never_releases` in hardware FSM gates.
- **Hardware `(budgetB, periodT)` `SchedCtx` Bandwidth Metering:** Each `TCU` endpoint decrements `sched_budget_rem` per emitted 64B flit, throttling noisy tenants or unverified guest tiles at the tile boundary before they can induce NoC head-of-line blocking.

### 2.3 `SpecCapGate` (`specCapCheck`): Upstream Speculative Squash on OoO Cores

On out-of-order cores, speculatively issuing a load to L1D before capability bounds, `bank_hue`, or `EPVT[alloc_color]` checks retire leaks cross-compartment secrets into microarchitectural cache state (`Guarnieri et al. S&P '21`, `PICASSO` §9.2).
- Normative OoO cores implement `Aurora.Core.Syntax.Term`'s **`specCapCheck`** via **`SpecCapGate`**: `hw_fip_grade ≠ 000`, bounds containment, `HAM[bank_hue]` physical match, and on-tile `EPVT[alloc_color] == 1` evaluate **combinatorially in the AGU/TLB stage prior to L1D tag probe or MSHR allocation** (`specCapSafe`). Any check failure squashes the micro-op silently with zero cache-line fill, zero prefetcher trigger, and zero NoC traffic, while `DIT = 1` (`isDoitSafe`) `@Hid` cryptographic regions additionally forbid secret-dependent branch predictors and addresses (`secrecy_noninterference_pub`).

---

## 3. Timeline-Typed Tri-Modal `PAST` & `Aurora/Proof/JaggedLayout.lean`

### 3.1 Groq-Style Deterministic Streaming + $\mathbb{F}_2$ Gauss-Jordan Zero-Bank-Conflict `TensorLayout ↪ MBP`

Following Groq's Tensor Streaming Processor (`Abts et al., ISCA '20`) unified with Aurora's Spatio-Temporal Grade (`q @[e_s, S_e) on ck`) and mechanized layout algebra (`Aurora/Proof/JaggedLayout.lean`, `#verify_executable`):
- **Zero Reactive Caches or Arbiters Inside `PAST`:** Each `PAST` tile comprises $2^b$-banked swizzled SRAM slices (`MEM`), an $\mathbb{F}_2$-programmable lane permuter/transpose crossbar (`SXM`), a 2D systolic MAC array (`MXM`), a vector nonlinear/LUT pipeline (`VXM`), and an Instruction Control Unit (`ICU`) issuing deterministic East/West streams at **initiation interval $II = 1$** (`costDynamicWcet == BCET` to the single clock tick; zero `@Hid` timing leakage).
- **Mechanized `TensorLayout ↪ MBP` (`Aurora/Proof/JaggedLayout.lean`):**
  - Constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan solver **`f2Factorize`** returns either a certified left-inverse `{Minv // Minv * B = I}` (`detF2 B = true`) or a concrete colliding thread kernel vector `{v // v ≠ 0 ∧ B v = 0}` (`detF2 B = false`), proving **`checkZeroBankConflict_iff_injective`**.
  - **`distributedLayout_mle_pullback`** proves $\widetilde{T \circ \mathcal{L}}(r) = \widetilde{T}(P_\pi^\top r^{(c)})$ over any `CommRingModel R` at width $w = 1$ (`0` committed cells, `0` unswizzle copies), paired with `xorSwizzle2BitMbp`, width-3 `jaggedIntervalMbp`, deterministic disjoint planner `planJaggedSegments_pairwise_disjoint`, and compiled `UInt64`-scratch evaluator `evalCompiledMbp_eq_mle`.

### 3.2 Gate-Level Datapath Sharing: One Compressor Tree Across Aurora's Multi-Algebra Spine

Exploiting the constructive `SiliconEquiv` identity that bitwise partial-product generation (`AND`) and carry-save `XOR` parity trees coincide across $\mathbb{Z}$ and $\mathbb{F}_2[X]$ up to a 1-bit carry-kill gate `¬mode_gf2`:

$$\mathsf{csa3to2}(x, y, z, \mathsf{mode\_gf2}) \;\triangleq\; \Big(\underbrace{x \oplus y \oplus z}_{\text{100\% shared sum}},\;\; \underbrace{\neg\mathsf{mode\_gf2} \;\land\; \big((x \land y) \lor (z \land (x \oplus y))\big)}_{\text{carry suppressed in } \mathrm{GF}(2^k)}\Big)$$

a 2-bit tile mode register (`alg_mode`) reconfigures **one** 64-bit segmented Wallace/Dadda compressor PE (`> 82%` shared transistor area) across all normative regimes (`Aurora.Core.Syntax.Ty.alg`):

| `PAST` Mode | `mode_gf2` & Segmentation | Cycle-Exact `II = 1` Datapath Operation | Normative Workloads Accelerated on the Same Silicon |
|---|---|---|---|
| **Mode A: `MXFP4` / Ternary / `INT8` Tensor** | `mode_gf2 = 0`; `16 × (4b × 8b)` or `8 × (8b × 8b)` sub-trees | Computes 16 parallel `E2M1 × INT8/E4M3` signed products per PE, applies **1 shared `E8M0` block-32 barrel shift** post-reduction (`0` weight dequantization), and accumulates into a **640-bit Kulisch exact accumulator** with deterministic `Ziv` IEEE-754 rounding (`0` cross-chip order drift). | `Qwen4-35B-A3B` `MXFP4` MoE, `PTQ1_0` ternary Four-Russians streams, `GDN` chunk scans, `QSA` attention. |
| **Mode B: Binary Tower `GF(2^64) ⊂ GF(2^192)` + ARX** | `mode_gf2 = 1` (carries killed = `0` carry-chain delay) | `64 × 64 → 127b` carryless product + 3-XOR reduction mod $X^{64} + X^4 + X^3 + X + 1$ (`GF(2^64)`) + 6-mul Karatsuba `GF(2^192)` (`Ext3 = Z^3 + Z + 1`); `VXM` runs 16-lane bit-sliced `Keccak-f[1600]` / `TurboSHAKE256` & `BLAKE3` ARX rounds. | **`BinPcs [CWYZ26]`** folding, `TensorZoda` / LCH additive FFTs, **`Hotwire` / Port `Twist` / `PointerLinkCo`** one-hot mirror lookups (`0` GKR), **`BitZ` v4 `MappedSumcheck`**, **`SealC`/`OpeningShipped`** char-2 Hilbert-90 masking, EIP-8288 `MULFIELD`! |
| **Mode C: Prime $p_{61}$ & Dual `30b RNS`** | `mode_gf2 = 0`; `1 × (61b × 61b)` or `2 × (30b × 30b)` | **Sub-mode C1 (`Fp61`):** `61 × 61 → 122b` integer product + **2-add Solinas fold** mod $p_{61} = 2^{61} - 2^{54} + 1$ (`0` Barrett multipliers). **Sub-mode C2 (`RNS30`):** Two parallel `30 × 30 → 60b` modular MACs ($p_j < 2^{30}$). | `Qwen4` $\mathbb{F}_{p_{61}}^3$ `EinSumcheck` & Small-Space Streaming Sumcheck (`2025/611`), **`WHIR` + `LiftWHIR` (`[DKT26]` proven Johnson, `m = 8, f = 2`)**, $\mathbb{F}_{p_{61}}^2$ `(t, N)` MPC MACs, 1-server RNS Matrix-FHE (`κ ≥ 2`) + `vCKKS`/`FoldAcc` integrity receipts! |

### 3.3 Hardware In-Situ `FoldAcc` Coterm Tap (`< 1.12×` Zero-Re-Read Forward Proof-Folding)

1. **Swizzled `Codeword-IS-Storage` SRAM (`detF2 = true`):** Active expert weight tiles $W_{\ell, g}$ (`MXFP4`) DMA straight from HBM/ZNS into `PAST`'s $2^b$-banked `MEM` slices in their native XOR-swizzled layout $M_{\text{swiz}}$, reading at **100% bank utilization (`0` bank conflicts, `0` unswizzle copies)** for both `MXM` systolic feeds and `FoldAcc` MLE contractions.
2. **Two-Microphase Single-Residency Pass:**
   - *Microphase 1 (Forward GEMM + `[RRR16]` Checksum Tap):* Stream $W_{\ell, g}$ through `MXM` Mode A to produce sublayer output $h_{\ell, g}$ (`8–256 KB`) while `VXM` accumulates `[RRR16]` sparse integer carry-checksums $Y_{\ell, g} = X_\ell A$ and hashes `commit(h_{ℓ,g}, Y_{ℓ,g})` through the bit-sliced `TurboSHAKE256` / `BLAKE3` sponge (`< 400` cycles = `< 0.4 µs` at 1 GHz), squeezing challenge $r_{\ell, g}$ on-tile.
   - *Microphase 2 (In-SRAM 7-Bucket Horner Fold + Dao–Thaler SVO Before Eviction):* Before `TCU` overwrites $W_{\ell, g}$'s SRAM buffer, a dedicated **7-Bucket Horner Tap** (`daoThaler_svo_bucket_accum_eq`, `gruen_omit_g1_reconstruct_exact` in `Aurora/Proof/FoldCore.lean`) streams $W_{\ell, g}$ across the local `> 10 TB/s` on-die `MEM → VXM` wires (`0` HBM bytes!), folding $\widetilde{W}_{\ell, g}(r_{\ell, g}) = v_{\ell, g}$ into the on-tile `FoldAcc` registers—driving `PAST` bit-exact $2^{-128}$ QROM `zkML` proving overhead **below `1.12×`**.

---

## 4. Two-Sided Verifiable Compilation (`Teal` Lifting + `SlottedEgglog` Tech Mapping)

Supporting custom `PAST` ASICs/FPGAs alongside commercial GPUs (`Blackwell SM100`, `CDNA4 MI350X`, `Tenstorrent Blackhole`) internalizes `Teal`'s instruction-centric lifting (`arXiv:2611.41077`) and `Churchroad`'s EqSat technology mapping (`arXiv:2411.11036`) in Mode `M_s` **with zero Z3/Rosette TCB**:

1. **Declarative Machine Dialects + 7 Lifted Operator Schemas (`0` Z3 Trust):**
   - Each target declares its processor hierarchy $\mathcal{P}$, memory spaces (`HBM`, `SMEM`/`LDS`, `TMEM`, `VGPR`/`AGPR`, `PAST_MEM`), token synchronization automata (`tcgen05_completion`, `vmcnt` flight counters, `TCU` `GenToken` DMA leases), and fixed-tile instructions $\kappa$ annotated with `TensorLayout`s.
   - Seven machine-independent schemas—`Move`, `Unary`, `Linear`, `Reduce`, `Scan`, `Contract`, and **`FoldTap`** (forward commit-squeeze-fold)—derive loop placement grids and token transitions, checking bounds/token recurrences via `AuroraLithium` + `CertCut(R_farkas)` and layout compatibility / zero-bank-conflict via `JaggedLayout.f2Factorize` + `CertCut(R_lrat_rup)`.
2. **Sketchless `SlottedEgglog` DSP & Standard-Cell Technology Mapping:**
   - Wide `61 × 61` Solinas multipliers and `64 × 64` carryless/integer `PAST` compressors decompose algebraically via Karatsuba/limb-split equalities (`0` user-written `Lakeroad` sketches); an untrusted solver fills $\le 18$-bit DSP configuration ports and emits `< 4 KB` `SlottedCert3` + `R_lrat_rup` / `R_grobner` certificates checked in `< 2 ms`, lowering through `MLIR CIRCT` (`emitSv`) or `fabulous-readback@1` bitstream cones.

---

## 5. Mandatory Physical & Wire-Level Signoff Gates (`L3e` Tapeout / Bitstream Checklist)

| Gate ID | Target Boundary | Mechanized Lean `v4.37.1` Obligation (`#verify_executable` / `#verify_soundness`) |
|---|---|---|
| **`Gate-L3e-1` (`KnoxIPR`)** | `TCU` NoC/MMIO pins, `PCIe IDE/TDISP` bridge, RoT mailbox | Cycle-by-cycle `BiCTree` `KnoxIPR` equivalence against a polynomial-`costDynamicWcet` `L_SkewRig` `Emulator` with `FinProb_ℚ` TRNG presheaves (`0` extra wire-level timing or malformed-command leakage). |
| **`Gate-L3e-2` (`DOM/PINI`)** | Masked RoT key-derivation, `ML-KEM`/`AES`/`Keccak` hardware | Every cross-domain partial product latched behind an explicit `@[t, t+1)` `Seq.CompReg` barrier; `AuroraProb` proves order-$d$ glitch-extended $\mathsf{RegCone}(w)$ independence. |
| **`Gate-L3e-3` (`Layout=MBP`)** | `PAST` SRAM & GPU `Teal` kernels (`MXFP4`, `GF(2^192)`, `Fp61`) | `JaggedLayout.checkZeroBankConflict_iff_injective` (`detF2 = true` $\implies$ `0` SRAM bank conflicts) **and** `distributedLayout_mle_pullback` / `evalCompiledMbp_eq_mle` agreement with receiver `MBP`. |
| **`Gate-L3e-4` (`SpecCap`)** | `aul4` capability core + `TCU` DMA Lease Steward | `SpecCapGate` (`specCapCheck`) combinatorially upstream of AGU/L1D probe (`specCapSafe`), `3b FIPGrade` confined strictly to cap regs / `TCU` / `CapNode` SRAM (`PERM_STORE_CAP = 0` on all `DataLeaf` HBM), and `cancel_never_releases` FSM invariance. |
| **`Gate-L3e-5` (`LEC/Cone`)** | Emitted `CIRCT` SystemVerilog / FPGA bitstream | Yosys + Bitwuzla gate-level LEC against `SiliconEquiv` (`0 ULP` drift vs. `SpirvSimt` GPU kernels) + `fabulous-readback@1` bitstream cone verification on eFPGA deployments. |
