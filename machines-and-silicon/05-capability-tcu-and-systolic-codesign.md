# 05 — Region-Tagged Capability `TCU`s, Tri-Modal `PAST` Systolic Silicon, and Accelerator-to-Proof Hardware Co-Design

**Position in stack:** Normative post-RISC-V / post-CHERI capability and tensor/cryptographic accelerator hardware-software co-design specification (`L3e`). Defines how `AuroraCore`'s spatio-temporal bunched grades, `FIPGrade` capabilities, `TensorLayout` $\hookrightarrow$ `MBP` algebra, and Ground-Zero `FoldAcc` proof-folding realize in deterministic, zero-reactive-cache silicon and PCIe-IDE/TDISP / CXL-TSP blades.  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [Proof Machine 03: Multi-Algebra Backends](../proof-machine/03-multi-algebra-backends.md) · [01 — Generic ISA Lifters & Binary TV](01-isa-lifting-and-binary-tv.md) · [02 — Hardware RTL, Bitstream Cones & Physics](02-hardware-rtl-and-physics.md) · [03 — TigerStyle, ZNS & `(t, N)` Blades](03-tigerstyle-storage-transports-and-rack.md) · [04 — `aul4` Cross-Arch Microkernel](04-aul4-cross-arch-microkernel.md) · [Semantic OS 02: `Umem` & `SpaceBank`s](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Protocols 02: Verifiable & Confidential AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [Archaeology 15 — Hardware Co-Design & `< 1.5×` MoE `zkML`](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md)

---

## 1. Architectural Division of Labor: `TCU` Isolation, `aul4` Capability Control, and `PAST` Deterministic Streams

Conventional heterogeneous SoCs entangle three concerns that fight each other in silicon:
1. **Reactive Cache & Arbiter Non-Determinism:** Hardware L1/L2 caches, dynamic NoC arbiters, and reactive directory states introduce data-dependent timing channels and multi-hundred-cycle worst-case execution time (`WCET`) uncertainty, defeating cycle-exact scheduling and constant-time (`DIT = 1`) execution.
2. **Universal DRAM Capability-Tag Tax & Revocation Sweeps:** Classic CHERI attaches out-of-band validity tags to *every* 128-bit word in DRAM (taxing HBM capacity, ECC controllers, and 256B/512B tensor bursts) and lacks provenance indirection, forcing intrusive `Cornucopia` stop-the-world memory sweeps to prevent use-after-free.
3. **Siloed ML vs. Cryptographic Silicon:** TensorCores saturate on `FP4`/`FP8` GEMMs while starving on `GF(2^64) ⊂ GF(2^192)` carryless multipliers, `Fp61` Solinas NTTs, and `Keccak`/`BLAKE3` ARX rounds—forcing provers to shuttle intermediate traces back and forth to HBM.

`dwwn`'s normative `L3e` hardware architecture—synthesized directly from `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G`) to **LLVM/MLIR `CIRCT`** (`HW` / `Comb` / `Seq` / `Verif`) + `SiliconEquiv` + post-synthesis Yosys/Bitwuzla LEC ([02 — Hardware RTL](02-hardware-rtl-and-physics.md))—separates each tile into three orthogonal, non-interfering planes:

```
  ┌─────────────────────────────────────────────────────────────────────────────────────┐
  │                        Sovereign Heterogeneous Tile (`L3e`)                         │
  │                                                                                     │
  │  ┌───────────────────────────────────┐    ┌──────────────────────────────────────┐  │
  │  │ 1. Trusted Communication Unit     │    │ 2. Control / `aul4` Capability Core  │  │
  │  │    (`TCU`, Hardware TCB < 8% area)│◄──►│    (or TileMux Micro-Controller)     │  │
  │  │ • 64 typed `GenToken(slot,gen)`   │    │ • 3-bit `FIPGrade` + `12b Hue` +     │  │
  │  │   endpoints (`cancel != release`) │    │   `20b Color` (`1b EPVT` O(1) revoke)│  │
  │  │ • `SpaceBank` `Hue` physical PMP  │    │ • `SpecCapGate` upstream of OoO AGU  │  │
  │  │ • `(B, T)` `SchedCtx` rate-meter  │    │ • `CapNode`/`SoonSlot` Tag-SRAM only │  │
  │  └────────▲─────────────────▲────────┘    └──────────────────▲───────────────────┘  │
  │           │ Packetized NoC  │ Verified Zero-Bank-Conflict    │ `Teal`-lifted ICU    │
  │           │ (`Hemiola` /    │ DMA (`det_F2(B_route) = 1`)    │ stream dispatch      │
  │           │ `PCIe-IDE/TSP`) ▼                                ▼                      │
  │  ┌────────┴──────────────────────────────────────────────────────────────────────┐  │
  │  │ 3. Banked Swizzled Tile SRAM (`Codeword-IS-Storage`, `PERM_STORE_CAP = 0`)    │  │
  │  │    + Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`, `II = 1`, 0 cache)│  │
  │  │ • Shared AND + `mode_gf2`-gated CSA tree (> 82% shared silicon):              │  │
  │  │   Mode A: 16x `MXFP4`/Ternary/INT8 -> 640b Kulisch/`Ziv` deterministic accum  │  │
  │  │   Mode B: `GF(2^64) ⊂ GF(2^192)` carryless LCH/Sumcheck + bit-sliced ARX      │  │
  │  │   Mode C: Dual `30b RNS` (Matrix-FHE/`vCKKS`) & `61b Solinas` `Fp61` MACs     │  │
  │  │ • In-Situ `FoldAcc` Tap: 7-bucket Horner `W·eq(r_ℓ)` + `[RRR16]` `Y=XA` tap!  │  │
  │  └───────────────────────────────────────────────────────────────────────────────┘  │
  └─────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Region-Scoped `SkewRig` Capability Tagging & The Hardware `TCU`

### 2.1 `PERM_STORE_CAP` Partitioning: Zero HBM Tag Overhead on `DataLeaf` Tensors

Mirroring `Umem`'s strict **KeyKOS `CapNode` vs. `DataLeaf` Law** ([Semantic OS 02 §1.2](../semantic-os/02-umem-sel4rt-and-resumptions.md)):

1. **Tag-Free Bulk HBM & NVMe ZNS (`PERM_LOAD_CAP = PERM_STORE_CAP = 0`):**
   - Over `99.5%` of physical memory holds authority-free `DataLeaf` pages (`roShoutPage` `MXFP4` model weights and `TensorZoda` codewords, `rwTwistPage` activations and KV caches, `fheRegion` RNS matrices).
   - `RadixWalkSpec` PTEs ([04 — `aul4` §2.4](04-aul4-cross-arch-microkernel.md)) and `TCU` memory endpoints mark all `DataLeaf` regions `PERM_STORE_CAP = 0`. Attempting to execute a capability store (`csc`) to a `DataLeaf` traps synchronously; capability loads (`clc`) from a `DataLeaf` force the hardware tag to `.zero` (inert data).
   - **Consequence:** Standard commodity HBM3e, GDDR7, LPDDR5X, and CXL memory controllers run at 100% native burst efficiency with **zero** out-of-band tag DRAM slices and **zero** tag-cache amplification.
2. **3-Bit `FIPGrade` + `Hue × Color` Provenance in Registers, `TCU`, and `CapNode` Tag-SRAM:**
   - Architectural capability registers (`c0..c31`, `pcc`, `csp`), `TCU` endpoint slots, and dedicated `PERM_STORE_CAP = 1` pages (`aul4` `CNode`s, `Umem` 16-ary `CapNode`s, `SoonSlot` continuation stacks—`< 0.5%` of physical memory, backed by a dedicated on-die Tag-SRAM + small carved physical frame pool) carry a **128-bit descriptor + 3-bit hardware `FIPGrade` tag** (`Aurora.Core.FIPGrade`):

| Bits | Field | Hardware Enforcement Semantics |
|---|---|---|
| `Tag [2:0]` | `hw_fip_grade` | `000` = `data/zero` (not dereferenceable as authority); `001` = `uniq` (sole mutable/retypeable pointer; register-to-register move clears source tag to `000`!); `010` = `lin` (read-only borrow); `011` = `linExact` (`lin_!`: exact-once `SoonSlot`/`InFlightLease` token; trap on overwrite without `consume`!); `100` = `omega` (duplicable read-only `Sensory` capability); `101` = `sealed` (inert until `cinvoke` / `TCU` call gate). |
| `[127:116]` | `bank_hue` (`12b`) | `SpaceBank` CDT physical isolation domain (`PRISM` `arXiv:2608.26367` Hue). Checked in 1 cycle against the `TCU` / core **Hue-Addressed Memory (`HAM`)** range table *after* VA-to-PA translation—confining even an untrusted guest OS's bogus page tables! |
| `[115:96]` | `alloc_color` (`20b`) | Allocation provenance ID (`PICASSO` `arXiv:2602.09131` Color, $2^{20} \approx 10^6$ live arenas per Hue). Checked in 1 cycle against the on-tile 1-bit **Provenance-Validity Bitmap (`EPVT`, `128 KiB` SRAM)**. Flipping 1 bit in `EPVT` retracts **all** dangling capabilities to a freed or revoked sub-bank in **$O(1)$ cycles with zero memory sweeps**! |
| `[95:64]` | `bounds_perm` (`32b`) | Compressed floating-point base/length mantissa + `{R, W, X, LoadCap, StoreCap, Invoke}` permissions (monotonicity verified by `AuroraIslaris` `bv_decide` LRAT). |
| `[63:0]` | `cursor_addr` (`64b`) | Virtual or tile-local byte cursor. |

### 2.2 The Hardware Trusted Communication Unit (`TCU`)

Adapting Barkhausen Institut's `M3x / TileMux` `TCU` (`Asmussen et al.`) to `AuroraCore`'s linear IO lease discipline ([Foundations 02 §6](../foundations/02-skewrig-fip-and-memory.md), [03 — TigerStyle & Transports](03-tigerstyle-storage-transports-and-rack.md)):
- **Compute Tiles Cannot Forge NoC Packets:** Compute cores and `PAST` arrays have **zero** raw addressability to the inter-tile NoC or off-chip `PCIe 6.0 IDE/TDISP` fabric. All cross-tile messages and DMA transfers pass through **64 hardware `TCU` Endpoint Registers (`ep_0 .. ep_63`)** configured exclusively by the `aul4` kernel capability plane.
- **Hardware-Enforced `GenToken(slot, gen)` & `cancel_never_releases`:**
  - Each `TCU` DMA/Send endpoint stores `(remote_tile, remote_ep, local_pa_base, len, bank_hue, expected_gen : UInt62, lease_state : Idle | InFlight | Canceling, sched_budget_rem, sched_period)`.
  - Issuing `tcu.dma_submit` atomically transitions `Idle → InFlight`, locking the source/destination SRAM window against core mutation (`loan_time` in §3.1!).
  - Issuing `tcu.request_cancel` transitions `InFlight → Canceling` **without** unlocking the SRAM window; **only** receipt of the remote `TCU` or NVMe/NIC terminal completion flit transitions `Canceling/InFlight → Idle` and increments `expected_gen := expected_gen + 1`—enforcing `cancel_never_releases` in hardware FSM gates.
- **Hardware `(B, T)` `SchedCtx` Bandwidth Metering:** Each `TCU` endpoint decrements `sched_budget_rem` per emitted 64B flit, throttling noisy tenants or unverified `RobustDimSum` guest tiles at the tile boundary before they can induce NoC head-of-line blocking.

### 2.3 `SpecCapGate`: Closing Transient Speculative Capability Hazards on OoO Cores

On out-of-order capability cores (`CHERI-Toooba`), speculatively issuing a load to the cache hierarchy before capability bounds, `bank_hue`, or `EPVT[alloc_color]` checks retire leaks cross-compartment secrets into microarchitectural cache state (`Guarnieri et al. S&P '21`, `PICASSO` §9.2).
- Normative `dwwn` OoO cores enforce **`SpecCapGate`**: `hw_fip_grade ≠ 000`, compressed bounds containment, `HAM[bank_hue]` physical match (at TLB hit), and on-tile `EPVT[alloc_color] == 1` evaluate **combinatorially in the AGU/TLB stage prior to L1D tag probe or MSHR allocation**. Any capability check failure squashes the micro-op silently with zero cache-line fill, zero prefetcher trigger, and zero NoC traffic, satisfying $\llbracket p \rrbracket^{\mathsf{spec}(W)}_{\mathsf{ct}}$ for sandboxing out of the box while `DIT = 1` `@Hid` cryptographic regions additionally forbid secret-dependent branch predictors and addresses.

---

## 3. Timeline-Typed Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`)

### 3.1 Groq-Style Deterministic Streaming + Spatio-Temporal Type Checking

Following Groq's Tensor Streaming Processor (`Abts et al., ISCA '20`) unified with `AuroraCore`'s Spatio-Temporal Grade (`q @[e_s, S_e) on ck`, [Archaeology 15 §2.1](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md)):
- **Zero Reactive Caches or Arbiters Inside `PAST`:** Each `PAST` tile comprises banked swizzled SRAM slices (`MEM`), an $\mathbb{F}_2$-programmable lane permuter/transpose crossbar (`SXM`), a 2D systolic MAC array (`MXM`, e.g., $64 \times 64$ or $128 \times 128$ PEs), a vector nonlinear/LUT pipeline (`VXM`), and an Instruction Control Unit (`ICU`) issuing deterministic East/West data streams at **initiation interval $II = 1$**.
- **Exact `1`-Cycle `WCET` & Zero Timing Side-Channels:** Because `PAST` contains zero cache-miss stalls and zero dynamic bus arbiters, every `Teal`-lifted kernel has a **statically exact cycle count** (`WCET == BCET` to the single clock tick!), verified at compile time by `CertCut(R_farkas)` over `ResCap(unit, II = 1)` and `Anvil` SRAM `loan_time` intervals. Data-dependent timing leakage across `@Hid` witnesses is **physically zero**.

### 3.2 Gate-Level Datapath Sharing: One Compressor Tree, Three Algebraic Worlds

Instead of dedicating separate dark-silicon blocks to ML inference, binary-tower STARKs, and prime-field / lattice cryptography, each `PAST` processing element (`PE`) exploits a fundamental gate-level identity proved constructively in `SiliconEquiv` (`natOfBits` vs. `polyOfBitsGF2`): **bitwise partial-product generation (`AND`) and carry-save `XOR` parity trees are identical across $\mathbb{Z}$ and $\mathbb{F}_2[X]$, differing solely by a 1-bit carry-kill gate `¬mode_gf2`!**

$$\mathsf{csa3to2}(x, y, z, \mathsf{mode\_gf2}) \;\triangleq\; \Big(\underbrace{x \oplus y \oplus z}_{\text{100\% shared sum}},\;\; \underbrace{\neg\mathsf{mode\_gf2} \;\land\; \big((x \land y) \lor (z \land (x \oplus y))\big)}_{\text{carry suppressed in } \mathrm{GF}(2^k)}\Big)$$

Configuring a 2-bit tile-wide mode register (`alg_mode ∈ {MXFP4_INT, GF2_TOWER, PRIME_RNS}`) reconfigures **one** 64-bit segmented Wallace/Dadda compressor PE (`> 82%` shared transistor area) across all four `dwwn` regimes:

| `PAST` Mode | `mode_gf2` & Segmentation | Cycle-Exact `II = 1` Datapath Operation | Workloads Accelerated on the Same Silicon |
|---|---|---|---|
| **Mode A: `MXFP4` / Ternary / `INT8` Tensor** | `mode_gf2 = 0`; `16 × (4b × 8b)` or `8 × (8b × 8b)` sub-trees | Computes 16 parallel `E2M1 × INT8/E4M3` signed products per PE, applies **1 shared `E8M0` block-32 barrel shift** post-reduction (`0` weight dequantization!), and accumulates into a **640-bit Kulisch exact accumulator** with deterministic `Ziv` IEEE-754 rounding (`0` cross-chip order drift!). | `Qwen4-35B-A3B` `MXFP4` MoE, `PTQ1_0` ternary Bonsai, `GDN` chunk scans, `QSA` attention. |
| **Mode B: Binary Tower $\mathcal{A}_{\mathrm{Bin}}(64, 3)$ + ARX** | `mode_gf2 = 1` (all carries killed = `0` carry-chain delay!) | Full `64 × 64 → 127b` carryless polynomial product + 3-XOR reduction mod $X^{64} + X^4 + X^3 + X + 1$ (`GF(2^64)`) + 6-mul Karatsuba `GF(2^192)` extension (`Y^3 + Y + 1`); `VXM` slice runs 16-lane bit-sliced `Keccak-f[1600]` & `BLAKE3` `gProg` ARX rounds! | `TensorZoda` / LCH additive FFTs, `Flock` AES-subspace skips, `Hotwire`, Solana `AccountsLT` `BLAKE3` & `PoH` `SHA-256`, Ethereum `MULFIELD (0x1f)`! |
| **Mode C: Prime $p_{61}$ & Dual `30b RNS` $\mathcal{A}_{\mathrm{Cyclo}}$** | `mode_gf2 = 0`; `1 × (61b × 61b)` or `2 × (30b × 30b)` | **Sub-mode C1 (`Fp61`):** `61 × 61 → 122b` integer product + **2-add Solinas fold** mod $p_{61} = 2^{61} - 2^{54} + 1$ ($2^{61} \equiv 2^{54} - 1$, zero Barrett multipliers!). **Sub-mode C2 (`RNS30`):** Two parallel `30 × 30 → 60b` modular MACs ($p_j < 2^{30}$). | `Qwen4` `Fp61^3` `EinSumcheck` & `D1b` lookups, `dsig-whir`, `LatticeFold(m,H,Q,κ)` NTTs, 1-server RNS Matrix-FHE + `vCKKS`! |

### 3.3 Hardware In-Situ `FoldAcc` Coterm Tap (Zero-Extra-SRAM-Read Forward Proof-Folding)

To realize [Archaeology 15 §3.2](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md)'s **Forward In-SRAM Per-Layer Proof-Folding** directly in `PAST` silicon with **zero second SRAM read** (even better than a GPU's L2 hit!):
1. **Swizzled `Codeword-IS-Storage` SRAM (`det_F2(B_route) = 1`):** Active expert weight tiles $W_{\ell, g}$ (`MXFP4`) DMA straight from HBM/ZNS into `PAST`'s $2^b$-banked `MEM` slices in their native XOR-swizzled layout $M_{\text{swiz}}$. By Theorem 2.1 of [Archaeology 15](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md), both `MXM` systolic feeds and `FoldAcc` MLE contractions read $M_{\text{swiz}}$ at **100% bank utilization (`0` bank conflicts, `0` unswizzle copies)**.
2. **Two-Microphase Single-Residency Pass:**
   - *Microphase 1 (Forward GEMM + `[RRR16]` Checksum Tap):* Stream $W_{\ell, g}$ through `MXM` Mode A to produce sublayer output $h_{\ell, g}$ (`8–256 KB`) while `VXM` simultaneously accumulates `[RRR16]` sparse integer carry-checksums $Y_{\ell, g} = X_\ell A$ and hashes `commit(h_{ℓ,g}, Y_{ℓ,g})` through the bit-sliced `BLAKE3` / `TurboSHAKE256` sponge (`< 400` cycles = `< 0.4 µs` at 1 GHz!), squeezing challenge $r_{\ell, g} \in \mathbb{F}_{p_{61}}^3$ on-tile.
   - *Microphase 2 (In-SRAM 7-Bucket Horner Fold Before Tile Eviction):* Before `TCU` overwrites $W_{\ell, g}$'s SRAM buffer with the next slab, a dedicated **7-Bucket `Fp61^3` Horner Tap** in `VXM` streams $W_{\ell, g}$ once across the local 320-lane `MEM → VXM` wires (`> 10 TB/s` on-die SRAM bandwidth, `0` HBM bytes!), routing each 4-bit `E2M1` nibble into 7 parallel 192-bit (`3 × 64b`) bucket adders and folding $\widetilde{W}_{\ell, g}(r_{\ell, g}) = v_{\ell, g}$ into the on-tile `FoldAcc` register file—driving `PAST` proving penalty **below `1.12×` (`< 12%` overhead!)** for bit-exact $2^{-128}$ `zkML`.

---

## 4. Two-Sided Verifiable Compilation (`Teal` Lifting + `SlottedEgglog` Tech Mapping)

Supporting both custom `PAST` ASICs/FPGAs and commercial GPUs (`NVIDIA Blackwell SM100`, `AMD CDNA4 MI350X`, `Tenstorrent Blackhole`) without per-ISA compiler rewrites internalizes ETH `Teal`'s two-sided instruction-centric lifting (`arXiv:2611.41077`) and `Churchroad`'s EqSat technology mapping (`arXiv:2411.11036`) inside `AuroraCore` **with zero Z3/Rosette TCB**:

1. **Declarative Machine Dialects + 7 Lifted Operator Schemas (`0` Z3 Trust):**
   - Each hardware target declares a `MachineDialect` in `Aurora.Machine.Dialect` specifying its processor hierarchy $\mathcal{P}$, memory spaces (`HBM`, `SMEM`/`LDS`, `TMEM`, `VGPR`/`AGPR`, `PAST_MEM`), token synchronization automata (`tcgen05_completion` phase barriers, `vmcnt` flight counters, `TCU` `GenToken` leases), and fixed-tile instructions $\kappa$ annotated with `TensorLayout`s.
   - Seven machine-independent lifting schemas—`Teal`'s `Move`, `Unary`, `Linear`, `Reduce`, `Scan`, `Contract`, plus `dwwn`'s **`FoldTap`** (forward commit-squeeze-fold!)—derive loop placement grids $\Pi$, per-thread base offsets $b(\pi)$, and token transitions automatically.
   - Where `Teal` calls Z3 in its TCB to verify tile bounds, layout compatibility, value preservation, and token-automaton invariants (`2611.41077` §4.1), `dwwn` discharges:
     - **Bounds & Token flight-counter recurrences** via `AuroraLithium` `evalLi` + **`CertCut(R_farkas)`**;
     - **Distributed/swizzled layout compatibility & bank-conflict-freedom** via decidable $\mathbb{F}_2$ matrix division $L /_\ell T$ (`Linear Layouts` Thm 5.1) and **`CertCut(R_lrat_rup)`** (`bv_decide`).
2. **Sketchless `SlottedEgglog` DSP & Standard-Cell Technology Mapping (`Churchroad` Without Solver Timeouts):**
   - Mapping wide `61 × 61` Solinas multipliers or `64 × 64` carryless/integer `PAST` compressors directly to FPGA `DSP48E2` / `Versal DSP58` blocks or ASIC macro cells hits an exponential SMT bitblasting wall above ~12–16 bits (`2411.11036` Fig. 1).
   - `SlottedEgglog` ([Archaeology 14 §4](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)) decomposes wide arithmetic specs algebraically via Karatsuba/limb-split equalities and inserts `DSP?` candidate proposals automatically (`0` user-written `Lakeroad` sketches!). An untrusted external solver fills concrete DSP configuration port bits $p_i$ on the small $\le 18$-bit sub-queries and emits `< 4 KB` `SlottedCert3` + `R_lrat_rup` / `R_grobner` certificates checked inside Lean 4.37.1 in `< 2 ms`, lowering through `MLIR CIRCT` (`emitSv`) or `fabulous-readback@1` zero-PnR-trust bitstream cones.

---

## 5. Mandatory Physical & Wire-Level Signoff Gates (`L3e` Tapeout / Bitstream Checklist)

Before any `TCU`, `PAST` accelerator, or `Caliptra 2.0 / Darjeeling`-class RoT peripheral generated from `AuroraCore` is admitted to `SuiteDirectory` or flashed to blade FPGAs:

| Gate ID | Target Boundary | Mechanized Lean 4.37.1 Obligation (`#verify_constructive`) |
|---|---|---|
| **`Gate-L3e-1` (`KnoxIPR`)** | `TCU` NoC/MMIO pins, `PCIe IDE/TDISP` bridge, RoT mailbox | Cycle-by-cycle `BiCTree` `KnoxIPR` equivalence against a polynomial-`WCET` `L_SkewRig` `Emulator` (`0` extra wire-level timing or malformed-command leakage under hostile host pin-wiggling). |
| **`Gate-L3e-2` (`DOM/PINI`)** | Masked RoT key-derivation, `ML-KEM`/`AES`/`Keccak` hardware | Every cross-domain partial product latched behind an explicit `@[t, t+1)` `Seq.CompReg` barrier; `AuroraProb` `pprob_wander` proves order-$d$ glitch-extended $\mathsf{RegCone}(w)$ independence. |
| **`Gate-L3e-3` (`Layout=MBP`)** | `PAST` SRAM & GPU `Teal` kernels (`MXFP4`, `GF(2^192)`, `Fp61`) | $\det_{\mathbb{F}_2}(P_{\text{bank}} M_{\text{swiz}}^{-1} A_{\text{thr}}) = 1$ (`0` SRAM bank conflicts) **and** canonical Hankel equivalence (`mbp_equiv_decidable`) between physical kernel layout and receiver `MBP` AST. |
| **`Gate-L3e-4` (`SpecCap`)** | `aul4` capability core + `TCU` DMA Lease Steward | `SpecCapGate` combinatorially upstream of AGU/L1D probe ($\llbracket p \rrbracket^{\mathsf{spec}(W)}_{\mathsf{ct}}$), `PERM_STORE_CAP = 0` on all `DataLeaf` HBM maps, and `cancel_never_releases` FSM invariance. |
| **`Gate-L3e-5` (`LEC/Cone`)** | Emitted `CIRCT` SystemVerilog / FPGA bitstream | Yosys + Bitwuzla gate-level LEC against `SiliconEquiv` (`0 ULP` drift vs. `SpirvSimt` GPU kernels) + `fabulous-readback@1` bitstream cone verification on eFPGA deployments. |
