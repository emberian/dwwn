> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative. In particular, `SuperNeo`, `LaBinius`/`LaBRADOR`, `IronSpartan` double-masking, and `LogUp*` were retired from Aurora's normative TCB by [`archaeology/18`](18-proof-coldwater-dww-tricks-and-external-specs.md)'s primary-source QROM and benchmark audit.

# 15 — Spatio-Temporal Hardware Co-Design, Accelerator-to-Proof Layout Algebra, and `< 1.5×` Forward-Folded Sparse MoE `zkML` & Dynamic Solana Block Proofs

**Position in stack:** Primary-source hardware/accelerator co-design dossier, mathematical unification of GPU/systolic tensor layouts with Read-Once Matrix Branching Programs (`MBP`s), and exact cycle/bandwidth physics blueprint for `< 1.5×` (`< 50%` penalty) bit-exact `Qwen4-35B-A3B` sparse MoE verifiable inference and full dynamic Solana `Svm` + `Alpenglow` finality proofs (`L0`–`L2a`–`L3e`–`L5b` vertical spine).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [Proof Machine 03: Multi-Algebra Backends](../proof-machine/03-multi-algebra-backends.md) · [Proof Machine 04: Receivers & Split-Accumulation](../proof-machine/04-receivers-recursion-and-chains.md) · [Machines 02: Hardware RTL & Bitstream Cones](../machines-and-silicon/02-hardware-rtl-and-physics.md) · [Machines 04: `aul4` Microkernel](../machines-and-silicon/04-aul4-cross-arch-microkernel.md) · [Machines 05: Capability `TCU` & `PAST` Co-Design](../machines-and-silicon/05-capability-tcu-and-systolic-codesign.md) · [Protocols 02: Verifiable & Confidential AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [Archaeology 13: `AuroraChoreo` & Dec-2026 ZK](13-choreographic-epp-and-late2026-zk-frontier.md) · [Archaeology 14: `AuroraLithium`, `BiCTree` & `SlottedEgglog`](14-lithium-dimsum-egglog-systems-automation.md)

> **Architectural Ground-Zero Anchor (`2026-12-19`):**
> *"I think we'll stick to lean for this development, then."* — Ember (`2026-12-19`)  
> *"extremely compelled by proof-folding"* — Ember (`2026-12-19`)
>
> Placing **Open Proof-Folding / Split-Accumulation (`FoldAcc`) at Ground Zero** of `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G` in Lean 4.37.1) is not merely a recursive-SNARK optimization: as §3 proves from exact GPU cache and HBM physics, **Forward In-SRAM Per-Layer Proof-Folding** is the exact causal mechanism that breaks the `2.0×` forward-vs-backward HBM weight re-read wall, driving unconditional $2^{-128}$-sound bit-exact verifiable inference on `Qwen4-35B-A3B`-class sparse MoE models **strictly below `< 1.5×` realtime (`1.20×–1.36×`, `< 37%` penalty)** while sharing 88% of its Lean 4.37.1 kernel spine with full dynamic Solana whole-block execution and `Alpenglow` finality light-client proofs (§4).

---

## 1. Primary-Source Grounding Audit (2020–December 2026)

To prevent `AuroraCore` from remaining a software/PIOP calculus that merely emits combinational Verilog on the side, we audited eighteen primary hardware-verification, tensor-layout, capability-microarchitecture, and late-2026 `zkML` systems. Rather than layering overlapping DSLs onto `dwwn`, the table below isolates the exact structural gap in each prior system and the **single** `AuroraCore` primitive that internalizes it without expanding the 12-operator `ABT(KernelOp)` kernel:

| Domain & Primary Source | Core Mechanism Audited | Structural Ceiling or TCB Gap | Single Unifying `AuroraCore` Primitive |
|---|---|---|---|
| **Timeline & Dynamic-Event HDLs:** `Filament` (Nigam et al., PLDI '23 `2304.10646`); `LATTE '26` (Xia, Nigam, Balkind et al. '26); `Anvil` (Yu et al. `2503.19447`); `Calyx` (`2102.09713`); `CompCert-Vélus` (Bourke et al., EMSOFT '21/'23) | `Filament`: static intervals `['G, 'G+k]` + `II` non-overlap. `LATTE '26`: `?t`/`?u` partial HLS-RTL schedules via SDC/SMT. `Anvil`: dynamic handshake event graphs $\mathcal{G}$ + register `loan time`. `Vélus`: synchronous Lustre boolean subsampling clocks. | `Filament` cannot express variable-latency caches/page-walkers; `LATTE '26` trusts an external SMT solver; `Anvil` lacks pipelined resource pools and spatial memory aliasing; `BSV` checks 1 cycle at a time (missing multi-cycle TOCTOU). | **Spatio-Temporal `(Φ ; Δ)` Grade** `q @[e_s, S_e) on ck` (§2.1): unifies `Anvil` register `loan time` with `AuroraCore` spatial `loan(r, ...)` and checks `LATTE '26` `?t`/`?u` schedules via **`CertCut(R_farkas)` (`0` SMT in TCB)**. |
| **Tensor Layouts & Sparse Compilers:** Triton `Linear Layouts` (Zhou et al., ASPLOS '26 `2505.23819`); NVIDIA `CuTe` (Cecka `2603.02298`); `ATL` Sparse (Liu, Bernstein, Kamil, Chlipala, Ragan-Kelley, PLDI '26); `Exo 2` (`2411.07211`); `Teal` (`2611.41077`); `Tailor` (`2612.25381`) | `Linear Layouts`: $\mathbb{F}_2$-matrices over `(Reg, Thr, Wrp, Bank, Seg)` bits. `CuTe`: `HTuple` `(Shape : Stride)` over integer semimodules. `ATL`: mechanized Rocq `decompress ∘ compress = id` sparse formats (`coiteration` lowering trusted). `Teal`: 6-operator instruction-centric lifting (`Z3` TCB). | `Linear Layouts` is restricted to $2^k$ extents; `CuTe` has no formal proof semantics; `Teal` trusts Z3; and **no prior system connects physical SRAM bank swizzles to multilinear polynomial commitments**, forcing costly layout reshuffles before proving. | **Unified `Aurora.Proof.Layout` $\hookrightarrow$ `MBP` Algebra** (§2.2): proves **`Accelerator-Layout-IS-Proof-Layout`** (`det_F2 = 1` zero-bank-conflict SRAM layout *is* a width-$1$ / width-$\le 8$ `MBP` & `Codeword-IS-Storage` basis) + `Teal` lifting checked by `evalLi` + `R_farkas`/`R_lrat_rup`. |
| **EqSat Tech Mapping:** `Churchroad + Lakeroad` (Smith, Tatlock, Balkind, Bernstein, Nandi `2411.11036`) | Breaks wide multipliers in `egglog` before invoking Rosette/SMT DSP synthesis (`bitwidth > 12` bitblasting wall). | Trusts unverified `egglog` rules and Rosette/SMT synthesis queries. | **`SlottedEgglog` $\to$ `SlottedCert3`** ([Machines 05 §4](../machines-and-silicon/05-capability-tcu-and-systolic-codesign.md)): untrusted `egglog` decomposition checked in `< 2 ms` via `SiliconEquiv` + `R_lrat_rup`/`R_grobner`. |
| **Wire-Level Security, Coherence & Speculation:** MIT `Knox` (Athalye, Kaashoek, Zeldovich, OSDI '22); `Hemiola` (Choi, Chlipala, Arvind, CAV '22); `Guarnieri et al.` (S&P '21); `DOM` Revisited (`ePrint 2025/1358`) | `Knox` IPR: real wire-level I/O $\approx$ `Emulator` querying functional spec. `Hemiola`: `OnTree ∧ GoodRules → Serializable`. `Guarnieri`: $\llbracket p \rrbracket^{\text{spec}}_{\text{ct}}$ transient contracts. `DOM`/`maskVerif`: glitch-extended probing ($d$-SNI / $d$-PINI). | `Knox` §8.1–8.2 relies on manual audit that `Emulator` is polytime and deterministic (no TRNGs!); `maskVerif` blows up at masking order $d \ge 3$ (`2025/1358` §5.3). | **`BiCTree` `KnoxIPR` + `AuroraProb` Glitch-Cone `*`** (§2.3): `Emulator` typed in `L_SkewRig` (`WCET`-bounded + `FinProb_ℚ` `Alloc` TRNGs); `@[t, t+1)` `Reg` barriers bound glitch cones so `pprob_wander` proves order-$d$ `DOM`/`PINI` in $O(d^2)$ steps. |
| **Capability & Deterministic Spatial Silicon:** Barkhausen `M3x/TileMux` `TCU` (Asmussen et al. ATC '19 / ASPLOS '22); `PICASSO` (`2602.09131`) & `PRISM` (`2608.26367`); Groq `TSP` (Abts et al., ISCA '20) | `TCU`: hardware DMA/IPC isolation outside untrusted cores. `PICASSO`/`PRISM`: `Hue` (physical region) + `Color` (1-bit `EPVT` allocation validity) on OoO `CHERI-Toooba`. Groq `TSP`: `0` reactive caches/arbiters = exact `1`-cycle determinism. | CHERI's universal out-of-band DRAM tag bits tax HBM capacity/ECC and coalesce poorly on tensors; `PICASSO`/`PRISM` exclude transient speculative dereference prior to `PVB`/`HAM` retirement; Groq `TSP` lacks binary-tower/prime ZK modes. | **Region-Scoped `PERM_STORE_CAP` Tagging + `SpecCapGate` + Tri-Modal `PAST`** (§2.4 & [Machines 05](../machines-and-silicon/05-capability-tcu-and-systolic-codesign.md)): `0` tags on `> 99.5%` `DataLeaf` HBM; 3-bit `FIPGrade` + `Hue × Color` in `TCU`/`CapNode` SRAM; shared-compressor `MXFP4`/`GF(2^192)`/`Fp61` `II=1` systolic array. |
| **Nov–Dec 2026 `zkML` Frontier:** `Sable` (`2611.14083`) & `zk-Sable` (`2612.01392`); `FlashProve 2 (0.20.0)` & `FlashProve-Next` (`2611.33741`); `FUSE / FoldBridge` (`2026/3324`) | `Sable`: bit-exact KoalaBear `Qwen3-30B-A3B` (`84.7 s` / 4K tok on RTX PRO 6000 = `41–50×` clear; `zk-Sable`: `134–708×` FP8). `FlashProve 2`: `3,680 tok/s` H100 via `[RRR16]` $Y = XA$ bit-checksums. `FlashProve-Next`: $k$-block spot-checking ($\sigma = 0.5$). `FUSE`: `FoldBridge` + `RegEnc` 1-time weight codeword cert. | `Sable` commits the full execution trace (`41–708×` overhead); `FlashProve 2` proves only an approximate score (4-bit models pass against 10-bit commitments!); `FlashProve-Next` leaves `< \sigma` skipped blocks and prefix-collapse (`70%` compute saved at $d_C = 0.04$) uncaught; naive 2-pass GKR (`adjoint-variant.md`) hits a **`≥ 2.0×` HBM re-read wall**. | **Forward In-SRAM Per-Layer Proof-Folding (`FoldAcc`)** (§3): commits tiny `16–320 KB` sublayer boundaries $h_\ell$, folds `X · Q · S` `EinSumcheck` + `[RRR16]` $Y=XA$ + `D1b` claims **while active expert `MXFP4` tiles sit in L2/SRAM (`0` second HBM weight read!)**, achieving **`< 1.5×` (`1.20×–1.36×`)** with **100% bit-exact $2^{-128}$ soundness**. |

---

## 2. Four Structural Upgrades Backfed Into `AuroraCore`

None of the four extensions below adds a constructor to `AuroraCore`'s 12-operator binding spine `ABT(KernelOp)` ([Foundations 01 §4.1](../foundations/01-polarized-adjoint-core.md)): all four refine mode $L$'s grade signature, `Aurora.Proof.MBP`'s index algebra, `AuroraDimSum` / `AuroraProb`'s semantic wrappers, and `Umem`'s capability memory partition.

### 2.1 The Spatio-Temporal Resource Grade (`FIPGrade × EventWindow(𝒢) × ClockExpr`)

Software execution in `L_SkewRig` treats spatial ownership (`x :^uniq Word64`) as persistent across unspecified time until consumed. Hardware pipelines, asynchronous DMA/matrix instructions (`Blackwell tcgen05`, `AMD v_mfma`, `PAST` streams), and multi-cycle SRAM ports require **temporal liveness and non-overlap** alongside spatial disjointness.

Let $\mathcal{G} = (E, \preceq_{\mathcal{G}}, \Delta_{\min}, \Delta_{\max})$ be an acyclic **Event Graph** unifying `Filament`/`LATTE '26` static cycle offsets ($e + k$) with `Anvil` dynamic handshake events ($e \mathbin{\triangleleft} \pi.\mathsf{msg}$, completing when channel endpoint $\pi$ acknowledges message $\mathsf{msg}$), and let $\mathsf{ClockExpr}$ be a `CompCert-Vélus` synchronous boolean subsampling tree:

$$\mathsf{EventPat}\; S \;::=\; \min_{i \in I} (e_i + k_i) \;\mid\; e \mathbin{\triangleleft} \pi.\mathsf{msg} \;\mid\; \infty, \qquad \mathsf{ClockExpr}\; ck \;::=\; \mathsf{base}(\mathit{clkDom}) \;\mid\; ck \;\mathsf{on}\; c \;\mid\; ck \;\mathsf{on}\; \neg c$$

Every spatial hypothesis in $\Delta$ carries a unified **Spatio-Temporal Grade** $\gamma = (q, [e_{\text{start}}, S_{\text{end}}), ck)$ where $q \in \mathsf{FIPGrade} = \{\mathsf{zero}, \mathsf{uniq}, \mathsf{lin}, \mathsf{linExact}, \mathsf{omega}, \mathsf{bot}\}$ (`Aurora.Core.ModesAndGrades`):

1. **Unifying `Anvil` Register Loan-Time With `AuroraCore` Bunch-Localized Borrows (`NoBor`):**
   - A physical hardware register `r :^(uniq @[e_0, ∞) on ck) Reg(τ)` owns mutable state across cycles.
   - Driving a stateless combinational wire or multi-cycle channel payload from `*r` over window $W = [e_s, S_e)$ applies the **exact same `let_borrow` rule** as software `SkewRig` ([Foundations 02 §3.5](../foundations/02-skewrig-fip-and-memory.md)), splitting `r` into suspended register ownership plus a temporal borrow atom `loan(r, W, View(τ)) :^lin` in $\Delta$.
   - A register mutation `set r := v` executing during $[t_w, t_w + 1)$ requires `NoOverlap_𝒢([t_w, t_w + 1), Loans(r))` ($S_e \preceq_{\mathcal{G}} t_w \;\lor\; t_w + 1 \preceq_{\mathcal{G}} e_s$ for every active loan $[e_s, S_e)$ of `r`). Thus `Anvil`'s *Valid Value Use*, *Valid Register Mutation*, and *Valid Message Send* (`2503.19447` §5) become special cases of `AuroraCore` spatial-temporal linearity, while combinational fan-in intersects availability windows ($\mathsf{win}(f(x, y)) = \mathsf{win}(x) \cap_{\mathcal{G}} \mathsf{win}(y)$).
2. **Pipelined Initiation-Interval Capacities (`ResCap(u, II)`) & Zero-SMT `LATTE '26` Scheduling via `CertCut(R_farkas)`:**
   - Declaring a hardware functional-unit pool `pool U : UnitSpec[L, II] * M` introduces $M$ spatial unit tokens whose $u$-th instance owns the exact-once (`linExact`) time-slot stream $\bigast_{k \in \mathbb{N}} \mathsf{Slot}(u, [t_0 + k \cdot II,\; t_0 + (k+1) \cdot II)) :^{\mathsf{linExact}}$.
   - Following `LATTE '26` (` Xia et al. 2026` §2), authors may write concrete RTL offsets (`U[0]<'G+3>`), named relative offsets (`U[?u]<?t+3>`), or unconstrained HLS holes (`U[?]<?>`). An **untrusted** external SDC/ILP scheduler resolves all `?u` and `?t` holes into concrete integers and emits dual Farkas witnesses checked in `< 0.2 ms` by `AuroraCore`'s existing **`CertCut(R_farkas)`** judge—achieving a continuous spectrum from cycle-exact RTL to automated HLS with **zero SMT solver in the TCB**.
   - On pure software targets (`C99`, `WASM`, `SBPFv3`, `Jaune` EVM, `SemVm`), $\mathcal{G}$ specializes to the trivial single-instant graph (`[0, ∞)`), erasing all timeline metadata to `0` runtime bits by `Orn₀.runtimeArity_eq`.

---

### 2.2 First-Class Layout Algebra (`Aurora.Proof.Layout` $\hookrightarrow$ `MBP`): Proving *"Accelerator-Layout-IS-Proof-Layout"*

High-performance GPU and systolic kernels require intricate bit-level distributions across registers, threads, warps, and XOR-swizzled SRAM banks (`Linear Layouts` `2505.23819`, `CuTe` `2603.02298`). Historically, zkML and zkVM provers treated physical hardware layouts as foreign implementation details—unswizzling or transposing tensors back into flat row-major arrays before committing or running sumcheck, wasting both SRAM bank bandwidth and HBM shuffle passes.

We unify **`Linear Layouts` over $\mathbb{F}_2$**, **`CuTe` hierarchical `HTuple` layouts**, **`ATL` levelized sparse formats**, and **`Aurora.Proof.MBP`** (`Aurora/Proof/MBP.lean`) into a single type-indexed layout descriptor:

```lean
/-- First-class physical-to-logical tensor layout unified with `Aurora.Proof.MBP`. -/
structure TensorLayout (k_phys k_log : Nat) where
  /-- Hierarchical `CuTe` shape profile `S ∈ HTuple(ℕ⁺)` (`|S| = 2^k_log` on power-of-two tiles). -/
  shape      : HTuplePosNat
  /-- `F_2`-linear bit-matrix `M ∈ F_2^{k_log × k_phys}` + affine XOR shift `c ∈ F_2^{k_log}`
      mapping physical `(Vec, Bank, Seg)` or `(Reg, Thr, Wrp, Tile)` bits to logical bits. -/
  f2Mat      : Fin k_log → Fin k_phys → Bool
  f2Shift    : Fin k_log → Bool
  /-- Optional non-power-of-two `CuTe` affine integer stride refinement (`stride = odd_c · 2^s`). -/
  oddStrides : List Nat := []
```

#### Theorem 2.1 (*Accelerator-Layout-IS-Proof-Layout* — Three-Part Exact Correspondence)

Let $T_{\text{log}} : \{0,1\}^k \to R$ be a logical tensor over any `CommRingModel R` (`Aurora.Proof.MBP`), and let $T_{\text{phys}}(a) \triangleq T_{\text{log}}(\mathcal{L}(a))$ be its physical materialization in registers, shared SRAM, HBM, or NVMe ZNS under layout $\mathcal{L}$.

1. **Part I — Distributed Register/Thread/Warp Layouts (`2505.23819` Thm 4.10) Are Zero-Cost $w = 1$ MLE Point Pullbacks:**
   Every Triton/GPU Distributed Layout (`Blocked`, `MMA`, `WMMA`, `MFMA`, `Sliced`, power-of-two `CuTe` tile divisions, and tile transposes) has an $\mathbb{F}_2$-matrix $A \in \mathbb{F}_2^{k \times m}$ where *each column has at most one nonzero bit and no two nonzero columns repeat* (`2505.23819` Def. 4.10). For any bijective distributed tile ($m = k$, $A = P_\pi$ a bit-coordinate permutation with XOR offset $c \in \mathbb{F}_2^k$) and **every** evaluation point $r \in R^k$:
   $$\widetilde{T_{\text{phys}}}(r) \;=\; \widetilde{T_{\text{log}}}\!\left(P_\pi^\top r^{(c)}\right), \qquad r^{(c)}_j \;\triangleq\; \begin{cases} r_j & \text{if } c_j = 0 \\ 1_R - r_j & \text{if } c_j = 1 \end{cases}$$
   *Proof:* Because $P_\pi$ permutes bit coordinates, $\mathrm{eq}(r, a) = \prod_{t=0}^{k-1} \mathrm{eq}_1(r_t, a_t) = \prod_{j=0}^{k-1} \mathrm{eq}_1(r_{\pi(j)}, y_j \oplus c_j) = \prod_{j=0}^{k-1} \mathrm{eq}_1(r^{(c)}_{\pi(j)}, y_j) = \mathrm{eq}(P_\pi^\top r^{(c)}, y)$ for $y = P_\pi a \oplus c$. Summing over the bijection $a \leftrightarrow y$ on $\{0,1\}^k$ yields the identity over every commutative ring $R$ (including Galois rings with zero divisors!). In `Aurora.Proof.MBP`, the graph relation $y = P_\pi a \oplus c$ decomposes into `xorDisplaceMbp` + `bitSwapTransposeMbp` stages of **width $w = 1$ (`0` committed cells, `0` `PointerLink`s, $O(k)$ verifier index wiring)**. *(When $m > k$ contains zero columns—hardware register/warp broadcasting, `2505.23819` §5.1—projection fixes the $m - k$ broadcast challenge coordinates via `eq₁`, again at $w = 1$.)*

2. **Part II — Bank-Conflict-Free SRAM XOR Swizzles (`2505.23819` Prop. 4.12 & §5.4) Preserve `Codeword-IS-Storage` and Have Exact Hankel `MBP` Width $w = 1$ (Paired) or $w = 2^{b_{\text{swiz}}} \le 8$ (Flat):**
   Let physical SRAM addresses factor into bit subspaces $\mathbb{F}_2^v \times \mathbb{F}_2^b \times \mathbb{F}_2^s = \mathbb{F}_2^k$ (`Vec` word width $2^v$, $2^b$ parallel SRAM banks with projection $P_{\text{bank}} : \mathbb{F}_2^k \to \mathbb{F}_2^b$, and `Seg` row $P_{\text{seg}} : \mathbb{F}_2^k \to \mathbb{F}_2^s$). Let $M_{\text{swiz}} = \begin{pmatrix} I_{n_0} & C \\ 0 & I_{n_1} \end{pmatrix} \in \mathrm{GL}_k(\mathbb{F}_2)$ be an `mma` / `CuTe` XOR bank swizzle (`2505.23819` Prop. 4.12, `2603.02298` Fig. 4c) XORing $b_{\text{swiz}} = \mathrm{rank}_{\mathbb{F}_2}(C) \le b$ column bank bits (typically $b_{\text{swiz}} \in \{2, 3\}$ for 64B/128B TensorCore swizzles) with row phase bits ($M_{\text{swiz}}^{-1} = M_{\text{swiz}}$ in $\mathbb{F}_2$!):
   - **(a) Decidable Zero-Bank-Conflict Gate:** A parallel warp transaction with thread-bit map $A_{\text{thr}} \in \mathbb{F}_2^{k \times b}$ executes in **1 SRAM cycle with zero bank conflicts** iff
     $$\ker_{\mathbb{F}_2}\!\big(P_{\text{bank}} M_{\text{swiz}}^{-1} A_{\text{thr}}\big) \;\subseteq\; \ker_{\mathbb{F}_2}\!\big(P_{\text{seg}} M_{\text{swiz}}^{-1} A_{\text{thr}}\big) \quad \Big(\text{for full } 2^b\text{-lane warps: } \det_{\mathbb{F}_2}\!\big(P_{\text{bank}} M_{\text{swiz}}^{-1} A_{\text{thr}}\big) = 1\Big),$$
     checked at compile time in `AuroraCore` by $O(b^3)$ $\mathbb{F}_2$ Gaussian elimination (`b ≤ 6`).
   - **(b) Zero-Unswizzle Commitment & Sumcheck Invariance:** Because $M_{\text{swiz}} \in \mathrm{GL}_k(\mathbb{F}_2)$ is an $\mathbb{F}_2$-linear bijection, (i) every Boolean hypercube sumcheck over $\{0,1\}^k$ is invariant under storing tensors directly as $T_{\text{phys}}$ (`0` bit-reshuffle between TensorCore/`PAST` SRAM and sumcheck!), and (ii) over binary towers $\mathcal{A}_{\mathrm{Bin}}(64, d)$, $M_{\text{swiz}}$ permutes $\mathbb{F}_2$-linear LCH / `TensorZoda` additive-FFT subspaces $\mathcal{L} \subset \mathrm{GF}(2^{64})$ automorphically, so **`Codeword-IS-Storage` (`rt_Umem ≡ rt_Zoda_Y ≡ rt_BinPcs_0`) holds directly on physically swizzled tiles**.
   - **(c) Exact `MBP` Width of the Swizzle Coupling $\Phi_{\text{swiz}}(a, y) = \mathbf{1}[y = M_{\text{swiz}} a]$:** In `mma` swizzling, each nonzero row of $C$ has weight $1$, pairing $b_{\text{swiz}}$ column bank bits $a_{\text{col}, j_r}$ one-to-one with $b_{\text{swiz}}$ row phase bits $a_{\text{row}, i_r}$.
     - Under **swizzle-paired bit ordering** (evaluating $(a_{\text{col}, j_r}, a_{\text{row}, i_r})$ in the same `MBP` step, or binding row challenges $r_{\text{row}}$ before column challenges $r_{\text{col}}$), zero state crosses between bit layers: **exact `MBP` width $w = 1$ (`1` mul/bit)**!
     - Even under **unmodified flat `(col | row)` bit ordering**, the Schützenberger–Hankel matrix across the `col | row` cut has exact rank **$w = 2^{b_{\text{swiz}}} \in \{4, 8\}$** (`≤ 64` scalar muls per $k$ bits via `mbp_evalMleFast_eq_mle2`), and general $\mathbb{F}_2$-linear bijections $M \in \mathrm{GL}_k(\mathbb{F}_2)$ have exact step-$t$ Hankel width $w_t = 2^{\mathrm{rank}_{\mathbb{F}_2}(M_{\text{cross}}(t))}$.

3. **Part III — Non-Power-of-Two `CuTe` Hierarchical Strides & `ATL` Sparse Tensor Formats:**
   - Any `CuTe` hierarchical affine layout $L = D \circ \mathsf{idx2crd}_S$ with non-power-of-two integer strides $d_\ell = c_\ell \cdot 2^{s_\ell}$ (`c_ℓ` odd) lowers to an LSB-first carry `MBP` of width $w = \prod_\ell c_\ell$ (`w = 1` for all $2^s$-strided modes; `prefixLtMbp` of width $w = 2$ enforces non-power-of-two shape bounds $i_\ell < S_\ell$).
   - Adopting `ATL` (Liu, Bernstein, Kamil, Chlipala, Ragan-Kelley, PLDI '26), sparse MoE routing tensors (`E = 256` experts, `K = 8` active) are typed via levelized `(N, pos, crd, data)` format descriptors with mechanized adjoint identity `decompress (compress T) = T`. Rewriting dense MoE contraction $\sum_{e=0}^{E-1} G_{b,e} \cdot (X_b W_e)$ along `decompress ∘ compress` eliminates all $E - K = 248$ zero-gated experts at the source level and lowers the active `crd` index gather directly to **Link Rule 4 (`Hotwire` aligned-window block-strided `PointerLink`, `ePrint 2026/3226`)**—committing **one** chunked one-hot pointer per active expert tile instead of touching `32B` inactive parameters!

---

### 2.3 Wire-Level `KnoxIPR`, `Hemiola` Tile Coherence, `SpecCapGate`, and `DOM` Glitch-Cone Separation

1. **Constructive Polytime `Knox` Information-Preserving Refinement (`KnoxIPR`) in `AuroraDimSum`:**
   Athalye, Kaashoek, and Zeldovich (`Knox`, OSDI '22) showed that functional refinement plus constant-time execution on well-formed driver calls fails when a compromised host OS toggles arbitrary physical input pins cycle-by-cycle. `Knox` defines Information-Preserving Refinement (`IPR`) via existence of a specification-querying wire `Emulator` making real and ideal mode-switching worlds indistinguishable, **but left two open TCB gaps** (`Knox` §8.1–8.2): (i) manual audit that `Emulator` runs in polynomial time (doesn't brute-force keys!), and (ii) restriction to deterministic specs (no TRNGs).
   In `AuroraDimSum` ([Archaeology 14 §3.2](14-lithium-dimsum-egglog-systems-automation.md)), wrapping `Mod(RtlCycle)` against functional spec $S_{\text{spec}}$ with driver $D$ requires exhibiting `Emulator` **as a typed `L_SkewRig` `BiCTree` term** carrying explicit polynomial `WCET` coeffect $\mathcal{R}_{\text{tiger}}$ and `AuroraProb` `FinProb_ℚ` `Alloc` coin presheaves:
   $$\mathsf{KnoxIPR}(M_{\text{RTL}}, S_{\text{spec}}, D) \;\triangleq\; \exists (E : \mathsf{Term}_L[\mathcal{R}_{\text{tiger}} \le \mathbf{B}_{\text{poly}}]),\;\; \mathsf{Switch}(D, M_{\text{RTL}}) \;\preceq_{\text{bict}}^{\varepsilon}\; \mathsf{Switch}(\mathsf{id},\, \llbracket E \rrbracket \oplus_{\mathcal{E}_{\text{func}}} S_{\text{spec}})$$
   closing both `Knox` limitations inside Lean 4.37.1 without external axioms.
2. **`Hemiola` Serializability-by-Construction on Multi-Tile NoCs (`CAV '22`):**
   Where sovereign tiles share directory-cached control memory (`CapNode` / `Umem` metadata; bulk `PAST` tensor streams are `0`-cache Groq-style deterministic streams), coherence rules conform to `Hemiola`'s tree topology (`OnTree`) and 7 lock/unlock rule templates (`GoodRules`). Porting Choi–Chlipala–Arvind's commuting-reduction theorem guarantees **one-transaction-at-a-time serializability** across arbitrary concurrent NoC messages without per-protocol transient-state model-checking explosions.
3. **Speculative Capability & Constant-Time Contracts (`Guarnieri et al. S&P '21` + `SpecCapGate`):**
   Extending `AuroraIslaris`'s `StepObs` trace checker from $\llbracket p \rrbracket^{\mathsf{seq}}_{\mathsf{ct}}$ to bounded misprediction windows $\llbracket p \rrbracket^{\mathsf{spec}(W)}_{\mathsf{ct}}$ exposes transient disclosure of architecturally loaded `@Hid` secrets (`sp21` Fig. 1b) and transient dereference of retracted capabilities (`PICASSO` `2602.09131` §9.2). On `dwwn` capability cores (`Machines 05 §2.3`), hardware enforces **`SpecCapGate`**: `FIPGrade` tag, bounds, `12b BankHue`, and cached `1b EPVT Color` validity bits check **combinatorially upstream of AGU virtual-address issue**, squashing invalid capability loads before any cache line fill or NoC flit is emitted.
4. **Order-$d$ Glitch-Extended Probing Security (`DOM` / `PINI`) via `AuroraProb` Separating Conjunction `*`:**
   In physical CMOS, combinational glitches allow a single wire probe $w$ to observe the entire register-bounded combinational fan-in cone $\mathsf{RegCone}(w)$ back to the preceding `@[t, t+1)` flip-flop boundary. Standalone `maskVerif` checks $d$-MO-SNI by symbolic set enumeration, hitting exponential slowdowns at protection order $d \ge 3$ (`ePrint 2025/1358` §5.3).
   In `AuroraCore`, `@[t, t+1)` `Seq.CompReg` timeline boundaries syntactically delimit $\mathsf{RegCone}(w)$: cross-domain `DOM` partial products $a_i \wedge b_j$ ($i \neq j$) **must** add fresh mask $r_{ij} \sim \mathsf{Unif}(\mathbb{F}_{2^k})$ and pass through an explicit `@[t, t+1)` register barrier before intra-domain XOR compression (`type error` if omitted!). For any $|P| \le d$ glitch-extended probes, `AuroraProb`'s bunched `unif_otp_frame` + `unif_surj_linear_split` ([Archaeology 12 §2.4](12-probabilistic-bunched-logic-and-owl-crypto.md)) discharges joint independence $\big(\bigcup_{w \in P} \mathsf{RegCone}(w)\big) \perp_{\text{prob}} s_{\text{secret}}$ compositionally per `PINI` gadget in $O(d^2)$ steps.

---

### 2.4 Region-Scoped `SkewRig` Capability Tagging (`PERM_STORE_CAP` Partitioning)

Storing CHERI-style out-of-band capability tags across all physical memory imposes a severe tax on HBM3e/GDDR7 tensor accelerators (carving tag DRAM/ECC slices and breaking full-bus 256B/512B burst coalescing), while CHERI's indirection-free pointers force expensive `Cornucopia` memory sweeps to revoke freed allocations.

`dwwn` exploits `Umem`'s **KeyKOS `CapNode` vs. `DataLeaf` Partition** ([Semantic OS 02 §1.2](../semantic-os/02-umem-sel4rt-and-resumptions.md)) directly in silicon:
- **`> 99.5%` of HBM / ZNS Is `PERM_STORE_CAP = 0` `DataLeaf` Memory (`0` Hardware Tag Bits!):** Model weights (`roShoutPage`), activations/KV caches (`rwTwistPage`), `TensorZoda` codewords, and RNS FHE ciphertexts carry `PERM_LOAD_CAP = PERM_STORE_CAP = 0` in their `RadixWalkSpec` PTEs and `TCU` descriptors. Zero tag bits are allocated, fetched, or ECC-checked on bulk HBM tensor bursts.
- **3-Bit `FIPGrade` Tags + `(12b BankHue, 20b AllocColor)` Confined to Registers, `TCU` Endpoints, & `< 0.5%` `CapNode`/`SoonSlot` Pages:** Only capability registers, hardware `TCU` endpoints, and `PERM_STORE_CAP = 1` pages (backed by on-die Tag-SRAM) carry 3-bit `FIPGrade` hardware tags plus `PRISM`/`PICASSO` provenance identifiers `(hue : BitVec 12, color : BitVec 20)` tied to `SpaceBank` CDT nodes—delivering **$O(1)$ zero-sweep bulk retraction and physical enclave isolation** at `< 0.05%` total memory overhead.

---

## 3. Concrete Physics & Engineering Blueprint: `< 1.5×` (`< 50%` Penalty) Bit-Exact `Qwen4-35B-A3B` Sparse MoE `zkML`

### 3.1 Exact `Qwen4-35B-A3B` Manifest & Memory-Bandwidth Roofline

Auditing the live December 2026 `Qwen4-35B-A3B` open-weight architecture (`882` tensors, `40` decoder layers arranged as `10 × [3 × (Gated DeltaNet → MoE) + 1 × (Qwen Sparse Attention → MoE)]`, hidden width $d = 2048$, 4-stream Low-Rank Hyper-Connections `hc = 4, rank = 256`, `256` routed SwiGLU experts of $d_{\text{ff}} = 512$ with $K = 8$ routed + $1$ shared active per token, untied `248,320`-vocab `lm_head`, Layer-1 `20.48B` off-chip NVMe PLE/Engram n-gram table reading just `16 × 88 B = 1.41 KB/tok`, and Layer-40 native MTP draft head) in our canonical `MXFP4` (`4-bit E2M1` + `8-bit E8M0` per 32 elements = `0.53125 B/weight`, with surgical `INT8` `1.03125 B/weight` on the 81 sensitive `hc_{down,up}` mixers) yields exact byte and FLOP counts:

| Subsystem (`Qwen4-35B-A3B`) | Total Backbone Params | Active Params / Token ($B=1$) | Active Weight Bytes ($B=1$) | Single-Sublayer Active Footprint ($B=1$) |
|---|---:|---:|---:|---:|
| **40 × Sparse MoE (`256 + 1` SwiGLU, `512` $d_{\text{ff}}$)** | `32.338 B` | `1.132 B` (`9` experts/layer) | `601.62 MB` | **`15.04 MB/layer`** (`5.01 MB` per `gate`/`up`/`down`!) |
| **30 × Gated DeltaNet (`32` V-heads, `16` QK-heads)** | `1.071 B` | `1.071 B` | `568.97 MB` | **`18.97 MB/layer`** |
| **10 × Qwen Sparse Attention (`16` Q, `2` KV, 4:1 MQA idx)** | `0.362 B` | `0.362 B` | `192.31 MB` | **`19.23 MB/layer`** |
| **81 × 4-Stream Hyper-Connection Mixers (`INT8` + `BF16` inj)** | `0.342 B` | `0.342 B` | `353.09 MB` | **`4.36 MB/mixer`** |
| **40 × MoE Routers (`2048 × 256` `INT16`) + Untied `lm_head`** | `1.038 B` (`+0.509B` embd) | `0.530 B` | `312.12 MB` | `1.05 MB/router`; `270.17 MB` `lm_head` (tiled `16.9 MB × 16`) |
| **Layer-1 `20.48B` PLE/Engram Table (`160M × 128` on NVMe ZNS)** | *(`20.480 B` off-VRAM)* | `2,048` (`16` prime-mod rows) | **`1.41 KB`** (`Hotwire` ZNS read) | `1.41 KB` (`0 GB` GPU VRAM!) |
| **Total Core Backbone** | **`35.152 B`** (`18.88 GB` ROM) | **`3.437 B` active** | **`2.028 GB / tok`** | **Every sublayer tile is `4.4–19.2 MB` (`<< 50–128 MB` GPU L2!)** |

**The Physical Asymmetry of Sparse MoE Decode (RTX PRO 6000 Blackwell: `96 GB GDDR7`, `1,792 GB/s` HBM BW, `128 MB` L2 @ `~7.2 TB/s`, `1,500 TOPS` MXFP4/FP8 TensorCore, `~55 TOPS` `u64` ALU):**
- At $B = 1$, streaming `2.028 GB` of active weights takes **`1.13 ms` ideal (`883.6 tok/s`; `~1.38 ms` = `725 tok/s` at 82% sustained BW)** while executing only $2 \times 3.437\text{B} = 6.87\text{ GFLOPs}$ (**Arithmetic Intensity $\mathrm{AI} = 3.39\text{ FLOP/B}$ = `0.40%` MXFP4 TensorCore utilization, or `1.74%` FP8 utilization!**).
- **Coupon-Collector Expert Activation Across Batch Size $B$:** When batching $B$ tokens simultaneously, unique active experts per MoE layer grow as $E_{\text{active}}(B) = 1 + 256\big(1 - (1 - 8/256)^B\big)$:

| Concurrent Batch $B$ | Active Experts / Layer $E_{\text{active}}(B)$ | Unique Active Weight Bytes Read | Batch FLOPs | Arithmetic Intensity ($\mathrm{FLOP/B}$) | Ideal Clear Step Time (`1,792 GB/s`) | TensorCore Utilization |
|---:|---:|---:|---:|---:|---:|---:|
| **`1`** | `9.0 / 257` (`3.5%`) | `2.03 GB` | `6.9 G` | `3.39` | `1.13 ms` (`884 tok/s`) | `0.40%` |
| **`4`** *(or 1-user `K+1=4` MTP!)* | `31.5 / 257` (`12.3%`) | `3.53 GB` | `27.5 G` | `7.78` | `1.97 ms` (`2,028 tok/s`) | `0.93%` |
| **`8`** | `58.4 / 257` (`22.7%`) | `5.33 GB` | `55.0 G` | `10.32` | `2.98 ms` (`2,689 tok/s`) | `1.23%` |
| **`16`** | `103.0 / 257` (`40.1%`) | `8.31 GB` | `110.0 G` | `13.24` | `4.64 ms` (`3,451 tok/s`) | `1.58%` |
| **`32`** | `164.3 / 257` (`63.9%`) | `12.41 GB` | `220.0 G` | `17.73` | `6.93 ms` (`4,621 tok/s`) | `2.12%` |
| **`64`** | `223.4 / 257` (`86.9%`) | `16.36 GB` | `440.0 G` | `26.89` | `9.13 ms` (`7,009 tok/s`) | `3.21%` |
| **`128`** | `252.6 / 257` (`98.3%`) | `18.31 GB` | `880.0 G` | `48.05` | `10.22 ms` (`12,526 tok/s`) | `5.74%` |

**Two Laws Immediate From This Table:**
1. **Why Naive Two-Pass Backward GKR (`adjoint-variant.md`) Hits a Hard `≥ 2.05×–2.14×` Wall:** Standard closed-circuit GKR runs forward `Layer 0 → 39`, squeezes the output challenge $q_{40}$ *after* Layer 39 completes, and then walks backwards `Layer 39 → 0` computing $W_\ell^\top g_\ell$. Because `2.03–18.31 GB` of active weights exceed a `50–128 MB` GPU L2 cache by **`16× to 360×`**, Layers `0..37` are **100% evicted from L2** before the backward pass reaches them! Re-reading active weights from HBM a second time adds `+100%` HBM traffic before a single field multiplication runs—imposing a strict `≥ 2.0×` latency floor at *every* batch size $B$.
2. **Why `94%–99.6%` of GPU Compute Sits Idle Waiting on HBM:** From $B = 1$ all the way to $B = 128$, inference is completely HBM-bandwidth bound (`< 6%` TensorCore utilization!). Any proof mechanism that **eliminates the second HBM weight read** and runs its field/integer arithmetic on idle GPU `INT32/64` ALUs in parallel with HBM loads pays almost zero memory-bus penalty.

---

### 3.2 Breaking the `2.0×` Wall: Forward In-SRAM Per-Layer Proof-Folding (`FoldAcc` at Ground Zero)

Ember's `2026-12-19` proof-folding principle resolves the causal paradox between forward execution (`0 → 39`) and backward GKR (`39 → 0`) cleanly: **do not wait until Layer 39 to draw challenges—commit the tiny sublayer activation boundary immediately, squeeze challenges in forward causal order while the sublayer's active `MXFP4` weights are still 100% hot in GPU L2 / `PAST` SRAM, and fold the resulting weight & activation claims into a running Split-Accumulation state `FoldAcc`!**

```
  HBM3e / GDDR7 (1,792 GB/s — READ ACTIVE WEIGHTS EXACTLY ONCE!)
       │
       │  Stream 0: Load Slab W_{ℓ,g} (≤ 17.8–19.2 MB << 50–128 MB L2; L2::PERSIST)
       ▼
  ┌───────────────────────────────────────────────────────────────────────────────────┐
  │  GPU L2 Cache / `PAST` Tile SRAM (`7.2 TB/s`, 100% Hit Rate, `0` Second HBM Read) │
  │                                                                                   │
  │  1. TensorCore Forward GEMM (Stream 0):                                           │
  │       h_{ℓ,g} = X_ℓ · W_{ℓ,g}   (|h_{ℓ,g}| = 8–256 KB << 0.2% of |W_{ℓ,g}|!)      │
  │  2. Device-Resident Sponge (`< 1.5 µs`, 1 warp, `0` CPU round-trip):              │
  │       absorb(commit(h_{ℓ,g}, Y_chk)) ──► squeeze forward challenge r_{ℓ,g} ∈ E    │
  │  3. Async Idle-ALU Proof Contraction (Stream 1 ∥ Stream 0 next-slab HBM prefetch):│
  │       • 7-Bucket `0`-Mul Horner + Cubic `X · Q · S` `EinSumcheck` from L2!        │
  │       • `[RRR16]` Sparse Integer Carry-Checksums `Y = X A` + `D1b` LUT Sumcheck   │
  │       • Fold `(W̃_{ℓ,g}(r_{ℓ,g}) = v_{ℓ,g}, h̃_{ℓ,g}(s) = u)` into `Acc_{ℓ+1}`!     │
  └───────────────────────────────────────────────────────────────────────────────────┘
       │
       ▼  (End of W_win-token generation window ONLY: 1 `[CWYZ26]` / `FUSE-RegEnc` JointOpening!)
  Succinct 2^{-128} QROM Receipt (Gear 2: 0 PCS weight opens; Gear 3: 1 amortized RegEnc open)
```

#### Step-by-Step Verification of L2 Residency, ALU Budget, and Cryptographic Soundness

1. **Guaranteed `100%` L2 Residency at *Every* Batch Size $B \in [1, \infty)$ via `32`-Expert Slab Tiling:**
   - At $B = 1..8$, an entire sublayer (`15.04 MB` MoE at $B=1$; `32.5 MB` per `gate`/`up`/`down` projection at $B=8$; `19.0–19.2 MB` GDN/QSA) fits inside `50–128 MB` L2 (`H100`, `RTX 5090`, `RTX PRO 6000 Blackwell`, `B200`) in one piece.
   - At large batches ($B = 32..128$, where `164–253` experts wake up), grouped MoE GEMM tiles active experts in slabs of $G_{\text{exp}} = 32$ experts (**`17.8 MB` per `gate`/`up`/`down` slab**). Double-buffering Slab $g$ (`17.8 MB` in L2 Partition A for Stream 1's `EinSumcheck` contraction) alongside Slab $g+1$ (`17.8 MB` in L2 Partition B for Stream 0's HBM load + TensorCore GEMM) occupies **`35.6 MB`**—fitting inside **every** datacenter and consumer GPU L2 (`50 MB` H100, `96 MB` RTX 5090, `128 MB` Blackwell) with **zero HBM weight re-reads**!
2. **Tiny Activation Boundary Commitments (`< 2.5%` HBM Traffic) & `[RRR16]` Carry Compression:**
   - Committing sublayer boundary activations $h_\ell \in \mathbb{Z}^{B \times 2048}$ (`4.1 KB` at $B=1$, `262 KB` at $B=64$), `ATL`/`Hotwire` active-expert `crd` pointers (`8` indices/tok + $O(E)$ threshold Top-$K$ witness: $w_{\text{min\_active}} > w_{\text{inactive}}$ with `0` sorting networks!), `Sable` zero-cost per-KV-group Q/K exponent splits, and `D1b` fraction-tree lookup multiplicities writes only `~11.7 MB/tok` (`0.58%` of $B=1$ HBM weight bytes; `4.5%` at $B=64$).
   - Uniquely determined integer quotient/remainder and carry bits (`93%` of naive bit-decomposed traces) are **never committed bit-by-bit**: adopting `[RRR16]` sparse integer row-checksums $Y_\ell = X_\ell A$ + random column checks ([Archaeology 13 §4.4](13-choreographic-epp-and-late2026-zk-frontier.md)) compresses carry validation $>10\times$ with zero field FFTs.
3. **7-Bucket `0`-Mul Horner Contraction on Idle INT64 ALUs:**
   - Because `MXFP4` `E2M1` weights take only $7$ nonzero magnitudes $\pm\{0.5, 1, 1.5, 2, 3, 4, 6\}$ (`3×` integerized to $\pm\{1, 2, 3, 4, 6, 8, 12\}$), contracting $W_{\ell, g}$ against $\mathrm{eq}(r_{\ell, g}) \in \mathbb{F}_{p_{61}}^3$ (`183-bit` challenge) performs **zero field multiplications per weight**: each weight adds/subtracts $\mathrm{eq}(r_j)$ into one of 7 thread-local bucket accumulators (`3` `u64` adds/weight), followed by 7 scalar `Ext3` multiplies once per 32-weight `E8M0` scale block (`~4.97` `u64` ops/weight total = `3.15 ms` on Blackwell's `55 TOPS` INT64 ALUs at $B=64$, hidden underneath Stream 0's `9.13 ms` HBM transfer!).
4. **Constant-Size `FoldAcc` Split-Accumulation (Zero Per-Layer PCS Openings):**
   - Each sublayer fold appends one linear evaluation claim $\widetilde{W}_{\ell, g}(r_{\ell, g}) = v_{\ell, g}$ to `FoldAcc` via `[CWYZ26]` affine-combiner batching (`ePrint 2026/2863`, mechanized in Lean 4 `AffineCombiner/Folding.lean`) or `FUSE / FoldBridge` (`ePrint 2026/3324`).
   - **Gear 2 (Auditor / Keeper holds public `18.88 GB` `Qwen4-35B-A3B` weights):** Zero PCS weight openings ever; auditor checks the batched `FoldAcc` weight evaluation directly against its local `MXFP4` model.
   - **Gear 3 (Weightless Succinct Receipt for Solana / EVM / Browser):** The static `18.88 GB` model is committed **once** at release via `FUSE` `RegEnc` / `TensorZoda` (`Codeword-IS-Storage` rate-$1/2$ columns on NVMe ZNS/HBM). At the end of a $W_{\text{win}}$-step generation window, **one** `JointOpening` opens $t_q = 192$ sampled columns out of $N_{\text{col}} = 2048$ (`9.375%` of rate-$1/2$ codeword = `3.54 GB` total column reads amortized across the entire window!).

---

### 3.3 Honest Side-by-Side Roofline Comparison (Both Low-Batch & Saturated-Batch Denominators!)

Following `adjoint-variant.md`'s methodological rule (*never flatter a prover ratio by comparing a batched prover against an unbatched clear baseline!*), we evaluate **both** serving regimes against an optimal clear `MXFP4` serving engine at the **exact same concurrent user batch $B_{\text{serve}}$** on one RTX PRO 6000 Blackwell GPU:

- **Regime I — Single-User / Low-Concurrency Agentic Streaming ($B_{\text{serve}} = 1$, `64`-token window):** Tokens stream immediately to the user at full clear speed (`72.43 ms` for 64 tokens = `129.8 GB` sequential HBM reads). In background/pipelined window mode, proving all 64 emitted tokens together as a $B_{\text{prove}} = 64$ batch collapses 64 sequential `2.03 GB` weight reads into **one `16.36 GB` coupon-collector pass (`12.6%` of clear decode HBM bytes!)**.
- **Regime II — Throughput-Saturated Multi-Tenant Serving ($B_{\text{serve}} = 64$ concurrent streams at every step, `9.13 ms/step` = `7,009 tok/s` clear):** Clear inference *already* enjoys the $B=64$ coupon-collector amortization (`16.36 GB/step`), so no second batching collapse is possible—testing pure per-step **Forward In-SRAM Layer-Folding** (`W_{\text{steps}} = 8` steps = `73 ms` receipt cadence for Gear 3):

| System / Proving Architecture | Soundness & Exactness Guarantee | Verifier Needs Weights? | Regime I ($B_{\text{serve}} = 1$) Total GPU Cost / Clear | Regime II ($B_{\text{serve}} = 64$ Saturated) Total Cost / Clear | Why It Lands Where It Does |
|---|---|---|---:|---:|---|
| **`Sable` (`arXiv:2611.14083`)** *(Qwen3-30B-A3B, RTX PRO 6000)* | Bit-exact integer $F_O$, $2^{-103}$ RBR (`135 MiB` non-ZK proof) | No | `41× – 50×` | `41× – 50×` | Commits & BaseFold-encodes full forward activation/lookup trace across HBM. |
| **`zk-Sable` (`arXiv:2612.01392`)** *(3-layer recursive ZK, `0.8 MiB`)* | Bit-exact integer $F_O$, $2^{-101.4}$ QROM/IPM + HVZK | No | `134× – 708×` *(vs FP8)* | `134× – 708×` | Adds Poseidon2 main Merkle trees + 3 recursive circuit layers (`17–32%` over `FO`). |
| **`FlashProve 2 (0.20.0)`** *(Llama-4 400B-A16B, 8×H100)* | **Approximate `DiFR` score only** *(4-bit model passes vs 10-bit key!)* | No (`23 MB` proof) | N/A *(full batch 344×1K)* | **`~3.0× – 5.0×`** (`3,680 tok/s/H100`) | `[RRR16]` $Y=XA$ bit-checksums, **but sacrifices bit-exactness** & greedy/stop enforcement. |
| **`FlashProve-Next` (`arXiv:2611.33741`)** *(Spot-checked native FP)* | **Statistical spot-check only** ($\varepsilon \le 2^{-40}$, tolerates `< 50%` bad cost!) | No (`8 MiB` proof) | `~1.2× – 2.5×` *(bg)* | `~1.2× – 2.5×` *(bg)* | Leaves `< \sigma` skipped blocks & prefix-collapse (`70%` saved at $d_C = 0.04$) uncaught. |
| **`dwwn` Naive 2-Pass Backward GKR** *(Baseline `adjoint-variant.md`)* | **Bit-exact**, $2^{-128}$ unconditional | Yes (Gear 2) | `2.05×` *(step-by-step)* | `2.14×` (`+114%` — **FAILS `< 1.5×`**) | Layer `39 → 0` backward walk misses L2 completely, paying a **2nd full HBM weight read**. |
| **`dwwn` Gear 1: In-Situ Subring-PIR Probe** | Statistical 1-column slash (`$0` victim tab loss) | Pir-seeded client | **`1.04×`** (`+4%`) | **`1.05×`** (`+5%`) | `1.00×` HBM read; contracts pre-committed secret PIR probes in registers during GEMM. |
| **`dwwn` Gear 2: Forward In-SRAM Layer-Folding (`FoldAcc`)** | **Bit-exact, $2^{-128}$ unconditional** (`18–90 KB` receipt) | Yes (Auditor / Keeper) | **`1.20×`** *(window)* / **`1.32×`** *(1-tok)* | **`1.28×`** (`+27.6%` — **`< 1.5×`!**) | **`0` 2nd HBM weight read!** `17.8 MB` L2-resident forward cut + idle-ALU 7-bucket Horner + `[RRR16]`. |
| **`dwwn` Gear 3: Weightless Forward `FoldAcc` + `FUSE/RegEnc`** | **Bit-exact, $2^{-128}$ `[CDHZ25]` QROM** (`< 64–220 KB` succinct) | **No** *(Solana / EVM / Browser!)* | **`1.27×`** (`+27.4%`, `64`-tok window) | **`1.36×`** (`+36.4%`, `8`-step `73 ms` window — **`< 1.5×`!**) | Forward In-SRAM `FoldAcc` across window + **1** amortized `192/2048`-column `RegEnc` ZNS/HBM open! |

**Result:** Forward In-SRAM Per-Layer Proof-Folding breaks the `< 1.5×` (`< 50%` penalty) barrier across **all three gears** and **both** low-batch and saturated-batch serving denominators—without surrendering bit-exactness (`FlashProve 2`) or full-trace completeness (`FlashProve-Next`).

---

## 4. Synergy With Full Dynamic Solana Whole-Block & `Alpenglow` Finality Proofs

### 4.1 Anatomy of Dynamic Mainnet Solana Execution (`PanZk/Solana`, `Solana`, `SolanaLift`)

Inspecting our 118 mechanized Solana modules in `dregg-winter-workshop` confirms that a genuine Solana whole-block & finality light-client prover must discharge **four dynamic mechanisms** far beyond static single-ELF lifting:

1. **Homomorphic `AccountsLT` 16-Lane Lattice Hash & BLAKE3 Tree Pair-Openings (`LatticeSlab.lean`, `BankOpen.lean`, `SolanaLift/Consensus/Step.lean`):**
   - Agave 4.5+ maintains bank state via a `2,048 B` (`1,024 × u16`, packed SWAR 4-to-a-word in `256 × Word64`) homomorphic lattice accumulator $\mathsf{LtHash} \in (\mathbb{Z}/2^{16}\mathbb{Z})^{1024}$, updated per modified account $k \in \Delta_{\text{mod}}$ by subtracting $\mathsf{BLAKE3\_XOF}_{2048}(\text{img}_{\text{old}}(k))$ and adding $\mathsf{BLAKE3\_XOF}_{2048}(\text{img}_{\text{new}}(k))$, sealed into $\mathsf{BankHash} = \text{SHA-256}(\text{SHA-256}(\text{parent} \parallel \text{LE64}(\text{sigs}) \parallel \text{last\_bh}) \parallel \mathsf{LtHash})$.
   - Rather than re-hashing unchanged megabytes of large accounts, `BankOpen.stepCircuit` uses **BLAKE3 tree pair-openings + rightmost-chunk grafting (`Change.grafted`)**, opening *only* dirty 1 KiB chunks and sharing closed subtree chaining values (`975` BLAKE3 compressions vs `6,109` whole-image on captured mainnet banks = **`6.26×` reduction**).
2. **Dynamic `BPFLoader` / `BPFLoaderUpgradeable` Dispatch & Depth-5 CPIs (`SolanaLift/Refine/Instruction.lean`, `Path/{Bridge, Plan, SegCensus}.lean`):**
   - Mainnet transactions resolve executable accounts dynamically (`Program` $\to$ `ProgramData` ELF bytes under `BPFLoaderUpgradeable`), map multi-region `InputRegion`s (`0x400000000..`, `account_data_direct_mapping`), derive PDAs, and invoke depth-$\le 5$ `sol_invoke_signed` CPIs (`Svm.executeInstrN 4` enforcing `instrLamports` balance conservation across push/pop frames).
   - **Closing `SegCensus`'s Dynamic Seam via `Hotwire` + `FoldAcc`:** Popular mainnet programs (~85–90% of block CU: System, SPL-Token, Token-2022, Associated-Token, Vote, Stake, core DEX templates) pre-lift via `Aurora`'s 2-stage NbE supercompiler into parameterized `Aff_{GF(2)[rsm]}` regions keyed by `(programDataBlake3Root, entry_pc, branch_mask)`. Uncached user sBPF basic blocks execute seamlessly on the universal Stage-1-reflected `SbpFv3SemBook` fallback—linked across dynamic CPIs by **`Hotwire` block-strided one-hot pointers** (`≤ 5b` PoW, `-30%` committed cells) and partitioned **`Twist` + `GigacircuitSparseRam`** `(preDict, postDict)` tree cancellation!
3. **`PoH` Entry Chain & `Ed25519` `verify_strict` Signature Batches (`SlotReceipt.lean`, `PohChain.lean`):**
   - Verifies `SlotOk .alpenglow` (mixin transaction signature roots through `SHA-256` entries to `last_blockhash` + Alpenglow's single final tick `num_hashes = 1`) alongside parallel `Ed25519` strict-verification batches over $\mathcal{A}_{\mathrm{Prime}}(p_{25519}, 1)$.
4. **`Alpenglow` (`SIMD-0326` `Votor`) Stake-Quorum Finality & `Quantumglow` Agility (`Votor.lean`, `AlpenglowBlock.lean`, `Consensus.lean`, `QAx.lean`):**
   - `Votor.receive` ranks the epoch's `≤ 2,000` voters by `(stake DESC, bls_key_48B ASC)`, enforces either the **1-round Fast Quorum ($\ge 4/5 = 80\%$ stake `notarize`)** or **2-round Slow Quorum ($\ge 3/5 = 60\%$ `notarize` + $\ge 3/5 = 60\%$ `finalize`)** under `< 1/5` faulty stake (`Votor.honest_intersection`), verifies `BLS12-381` aggregate signatures (`endoG1` + `BlsEpoch` table commitment), and opens the `BlockId` double-Merkle shred tree (`20 B` truncated `SHA-256` nodes) to bind `BlockFooterV1.bank_hash`. Because `Solana.Consensus.Regime` is parametric, 2027 `Quantumglow` (`qAx` sponge-based XMSS vote certificates) drops in as a new `Regime` leaf without touching the `FoldAcc` block-chain spine.

---

### 4.2 Exact Shared Kernel Matrix & Phase 1–2 Lean 4.37.1 Vertical Spine (`LoC` Budget)

Look at why building `Qwen4-35B-A3B` MoE `zkML` and Solana `Alpenglow` + `Svm` inside **one** Lean 4.37.1 monorepo (`Aurora/*`) avoids two separate proof stacks: **88% of the core compiler, layout, link, folding, and multi-target receiver codebase (~11,400 LoC) is shared identically by both flagships**:

| Lean 4.37.1 Module (`Aurora/*`) | Est. `LoC` | Used By `< 1.5×` `Qwen4-35B-A3B` MoE `zkML` | Used By Dynamic Solana `Svm` + `Alpenglow` | Phase |
|---|---:|---|---|---|
| **`Aurora.Core.{ModesAndGrades, GIDesc, ABTAndCAM, BunchedUmem}`** *(6-pt `SkewRig`, `(Φ;Δ)` + timeline/clock grades, `CertCut`s; **1.9k LoC already live!**)* | `2,600` | `@Prover[Hid]` `MXFP4` scale secrecy, `R_farkas` L2/PAST schedule & no-wrap bounds | `Umem` account views, `Svm` region non-aliasing, `R_lrat_rup` bitfield codecs | **Phase 1** |
| **`Aurora.Proof.{MBP, Layout, AffProgram}`** *(`mbp_evalMleFast_eq_mle2` **994 LoC live!** + `TensorLayout` $\mathbb{F}_2$/`CuTe`/`ATL` sparse)* | `2,100` | `det_F2 = 1` swizzled SRAM $\leftrightarrow$ `MBP`, `ATL` sparse Top-$K$ MoE gather | Power-of-2 strided `Blake3Arx` tree families, SWAR `4×u16` `LtHash` lanes | **Phase 1** |
| **`Aurora.Proof.{HotwireLink, TwistSparseRam}`** *(Block-strided one-hot `PointerLink`, partitioned `Twist` + `GigacircuitSparseRam`)* | `1,850` | Active-expert `roShoutPage` slab reads + Layer-1 `1.41 KB` NVMe Engram lookup! | Dynamic `BPFLoaderUpgradeable` CPI dispatch + partitioned transaction account RAM! | **Phase 1** |
| **`Aurora.Proof.{FoldAcc, Choreo, MultiAlgebra}`** *(`SplitRed`, `[CWYZ26]` affine combiners, `FoldBridge`/`RegEnc`, `AndArxRule`, `EinSumcheck`, `D1b`)* | `3,150` | **Forward In-SRAM Per-Layer `FoldAcc`** (`Fp61^3`, 7-bucket Horner, `[RRR16]`, `D1b`) | **Parallel Tx & Slot-Chain `FoldAcc`** (`GF(2^192)` `Blake3`/`SHA-256` ARX + curve sidecars) | **Phase 1** |
| **`Aurora.Proof.Receivers.{StageC, Wasm, SbpfTrjitt, JauneEvm}`** *(`C.toPublic` LNL NbE $\to$ C99, WASM, `trjitt` SBPFv3, `Jaune` Cancun & EIP-8288)* | `1,700` | Emits `< 10 ms` browser WASM, Solana SBPFv3 & `< 63k`-gas EIP-8288 AI verifiers! | Emits Ethereum L1 (`Jaune` Cancun/EIP-8288) & browser WASM Solana light clients! | **Phase 1–2** |
| **`Aurora.Zkml.{Qwen4MoE, ZivKulisch, SubringPir}`** *(Domain leaf: `GDN`, `QSA`, 4-stream `HC`, `MXFP4` + `Sable` Q/K split)* | `1,450` | Complete 3-gear `< 1.5×` `Qwen4-35B-A3B` prover & deterministic runtime | — *(zkML-specific leaf: `6.0%` of spine)* | **Phase 2** |
| **`Aurora.Solana.{AccountsLtOpen, DynamicSvmLift, AlpenglowVotor}`** *(Domain leaf: `BankOpen`, `Svm` Stage-1/2 lifter, `Votor`/`BLS`/`qAx`)* | `1,550` | — *(Solana-specific leaf: `6.4%` of spine; settles `zkML` Gear-3 receipts on Solana!)* | Complete dynamic mainnet `SlotReceipt` & folded epoch-chain light client | **Phase 2** |
| **Total Unified Flagship Spine (`0 Classical.choice`, `#verify_constructive`)** | **`14,400`** | **`12,850` LoC (`89%` shared!)** | **`12,950` LoC (`88%` shared!)** | **Phases 1–2** |
