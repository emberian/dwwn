# 02 — Hardware RTL, Capability-Scoped Silicon, FPGA Bitstream Readback, and Physical Enclosures

**Position in stack:** Silicon, region-scoped `SkewRig` capability enforcement, FPGA bitstream cone verification, trusted display scanout, and continuous physics/device certification layer (`L3b`). Distills the verified hardware breakthroughs of `qsag-chip` and post-audit `obend` into Aurora's single `Aurora.Core.Syntax.Term` spine.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Judges](../foundations/04-arrows-refinement-and-judges.md) · [01 — ISA Lifting & Semantic Linking](01-isa-lifting-and-binary-tv.md) · [03 — TigerStyle, ZNS Storage & Sovereign Rack](03-tigerstyle-storage-transports-and-rack.md) · [05 — Capability `TCU` & `PAST` Co-Design](05-capability-tcu-and-systolic-codesign.md) · [Semantic OS 04: Multiplayer Workspace & Grove](../semantic-os/04-adjoint-gui-and-grove-media.md) · [Archaeology 09 — Storage & Blades](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)

---

## 1. Hard Anti-Slop Laws for Hardware, Capability Tags, & Physics

Forensic hardware and physics audits established six non-negotiable engineering rules for Aurora's silicon and physical-modeling stack:

1. **Zero handwritten `.sv` or `.smt2` files masquerading as compiler output:** Every SystemVerilog, WGSL/SPIR-V, or SMT-LIB2 miter file is an untracked build artifact emitted deterministically from `Aurora.Core.Syntax.Term`, verified with real Yosys `read_verilog` + Bitwuzla equivalence gates against the emitted `.sv` text—never comparing a Lean AST against a renaming of itself.
2. **Width-indexed `BitVec w` wires and explicit clock domains:** Hardware datapaths use native multi-sorted `.word (w : Nat)` (`BitVec w`) with explicit clock-domain grades `Wire (clk : ClockDom) (w : Nat)`, requiring explicit 2-FF / Gray-code FIFO synchronizer primitives (`qsag_async_fifo_gray`) to cross `clk₁ ≠ clk₂`.
3. **Honest `SkewRig` Capability-Register Scoping + Kernel DMA Lease Steward (Zero Per-Cache-Line RAM Tag Bits):**
   - Hardware 3-bit `SkewRig` (`FIPGrade`: `zero | uniq | lin | linExact | omega | bot`) grade tags live **strictly in architectural capability registers, `TCU` endpoint slots, and dedicated `CapNode` / `SoonSlot` descriptor memory (`PERM_STORE_CAP = 1` on-die Tag-SRAM)**—**never** as out-of-band per-cache-line tag bits across bulk HBM/DRAM! Bulk `DataLeaf` tensor, weight, and codeword RAM runs at `PERM_STORE_CAP = 0` on unmodified commodity HBM3e/GDDR7/LPDDR5X controllers (`0` DRAM tag overhead), paired with upstream speculative squash (`specCapCheck` / `SpecCapGate`) and the kernel **DMA Lease Steward** (`GenToken(slot, gen)`, `requestCancel : InFlightLease ⊸ CancelingLease`, `cancel_never_releases`; [05 — Capability `TCU` & `PAST`](05-capability-tcu-and-systolic-codesign.md)).
4. **Free physical parameters in every theorem:** A physics, control, or device theorem is admitted **only** if device/process parameters (`ε, q, T, μ, Ld, Lq, Rs, ω_e, dt`, implant dose/energy) appear as free variables or checked certificate inputs whose perturbation can falsify the claim—never hardcoded record literals inside `decide`.
5. **Exact query binding in certificate judges (`Aurora/Core/JudgeSpec.lean`):** Automatic certificate synthesizers (`AutoCert`) must prove the exact quantified domain of the user's claim (`bindsClaim`), never silently substituting narrow intervals like `[0, 1]` for unconstrained variables.
6. **No min-entropy claims on auto-routed standard-cell PUFs and no monotone-state claims on uncharacterized shuttle eFuses:** As SPICE forensics on `ASS2-0P5` and `Dregg-180` proved ([Archaeology 07 §1.2](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)), `< 6 aF` Pelgrom dopant mismatch is swamped by deterministic router wire parasitics, while `GF180MCU` eFuse sense-amplifier trip thresholds shift `2 kΩ → 20 kΩ` across PVT corners. Silicon entropy rests strictly on characterized CoSO TRNGs + SP 800-90B lockouts (modeled via polytime/TRNG `BiCTree` `KnoxIPR` leakage bounds), and monotone anti-rollback state lives on external SPI-FRAM + cryptographic `BeltLatch` MAC chains (`ExternalMonotoneAnchor`).

---

## 2. Constructive Width-Generic RTL, `TensorLayout ↪ MBP`, & Dual RTL/SIMT Lowering

Combining constructive `SiliconEquiv` (`0 sorry`, `0 Classical.choice`, `#verify_executable`) with `Aurora/Proof/JaggedLayout.lean`:

1. **One `L ⇄ K` Datapath $\to$ Both Synchronous RTL and SIMT GPU Shaders:**
   - Pure Mode-`M_s`-staged `Aurora.Core.Syntax.Term` word/array datapaths (binary-tower `GF(2^{64/192})` multipliers, prime-field butterflies, `Keccak`/`TurboSHAKE` sponge rounds, Q32.32 nonlinear hyperbolic PDE flux cells with 4-step LUT-free Newton–Raphson reciprocals and proved interval overflow-freedom) lower simultaneously to:
     - **Pipelined Synchronous Hardware via MLIR `CIRCT` (`emitCirct` / `emitSv`):** Lowers width- and clock-typed `L` modules into **LLVM/MLIR `CIRCT` (`FIRRTL` / `HW` / `Comb` / `Seq` / `Verif` dialects)**—driving `circt-lec`, `circt-bmc`, `Arcilator`, and post-synthesis Yosys/Bitwuzla gate-level LEC—paired with automatic pipeline retiming (`pipelined_eq_comb`), Burch–Dill flushing commutation (`burchDill_step_commutes`), rule-level cycle noninterference (`isDoitSafe` / `DIT = 1`), and **polytime/TRNG `BiCTree` `KnoxIPR`** wire-pin security for `Caliptra 2.0 / Darjeeling`-class RoT mailboxes & `Adams Bridge`-class PQ engines (blocking the 64 RoT firmware/RTL bug classes exposed in *Mjolnir* `arXiv:2611.27567`).
     - **Tiled SIMT Compute Kernels (`emitSpirv` / `duplex_round.comp`):** Verified against `SpirvSimt` with halo brick tiling (`multiDBrickTiled_eq_global_sweep`), scoped Vulkan memory-model presheaf race-freedom (`allowed_iff_glues`), `SkewRig` `uniq` buffer reuse, **constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan zero-bank-conflict `TensorLayout ↪ MBP` (`Aurora/Proof/JaggedLayout.lean`: `f2Factorize`, `checkZeroBankConflict_iff_injective`, `distributedLayout_mle_pullback`)**, and `0 ULP` bit-exact agreement between GPU silicon and RTL.
2. **Constructive Arbitrary-Width Arithmetic (`SiliconEquiv`) & Testbed vs. Production Boundary:**
   - Inductive bit-weight (`natOfBits`) proofs—requiring zero bitblaster timeouts—cover arbitrary-width 3:2 and 5:2 Wallace carry-save compressors (`rtlCsaReduce2`), Han–Carlson and Kogge–Stone parallel-prefix adders, modular Solinas/Montgomery reducers, radix-4 Booth Karatsuba multipliers, and `GF(2^64)`/`GF(2^192)` carryless multipliers.
   - **Normative vs. Testbed Boundary ([Archaeology 10 §1.3](../archaeology/10-anti-collage-and-generalization-audit.md)):** Production deployments target advanced FinFET/GAA ASICs and datacenter FPGAs over `SPDM 1.3 + PCIe 6.0 IDE/TDISP`, whereas open-PDK MPW shuttles (`GF180MCU`, `IHP SG13G2`, `Sky130`, and `ECP5`/`FABulous` eFPGA) serve explicitly as low-cost physical validation and failure-analysis testbeds.

---

## 3. Zero-PnR-Trust FPGA Bitstream Readback & Trusted Display Scanout

1. **Direct Bitstream Cone Certificates (`fabulous-readback@1` `JudgeSpec`):**
   - Place-and-route and bitstream packers (`nextpnr`, vendor PnR) are huge unverified C++ codebases.
   - Instead of trusting PnR, an untrusted extractor reads the raw physical FPGA configuration bitstream `Bits (x, y, frame_bit)` against LEC-verified tile switch-matrix (`smModule`) and `lut4cModule` models, emitting a rank-ordered acyclic **Bitstream Cone Certificate**.
   - Aurora's `fabulous-readback@1` `JudgeSpec` (`Aurora/Core/JudgeSpec.lean`, carrying `bindsClaim`, `inhabited_good`, and `planted_bad`) checks in milliseconds that configured PIP mux bits and LUT4/FF init bits realize the exact `L` RTL netlist from reset across all clock cycles (`consistent_exists_unique` ensures disconnected routing loops outside the active cone cannot render the proof vacuous), while 3-phase `ICAP` Dynamic Partial Reconfiguration enforces fence clamping and CRC64 quarantine before tile un-isolation.
2. **Trusted Human-Consent Display Planes (Nitpicker / TrustZone TUI Isolation):**
   - Human-consent security follows **Nitpicker / ARM TrustZone Trusted UI (TUI)** display-plane isolation: a verified bitmap/glyph rasterizer renders the exact `AnchoredQuote` capability target, signed `DeltaVec` asset delta, and `PetnameBook` identity into a hardware-isolated display controller overlay plane paired with physical button or hardware `WebAuthn prf` confirmation.

---

## 4. Validated Behavioral Envelopes, Control Barriers, and Slotboom TCAD Certificates

*(Boundary note: Production IC and high-speed 32–112 Gbps SerDes PCB tapeouts require foundry-qualified BSIM-CMG / ASM-HEMT decks, 3D EM S-parameters, and IBIS-AMI signoff; Aurora's rational enclosure engines verify behavioral safety envelopes, PLP hold-up margins, and runtime control shields over extracted macromodels.)*

1. **Universal $\mathbb{Q}$ Interval, Taylor-Model, & Putinar SOS Kernel:**
   - Exact outward-rounded rational intervals (`evalInterval_sound`), degree-$d$ Taylor models with forward/reverse interval AD (`evalTaylorModelRange_encloses`, `symbolicDeriv_agrees_with_dual`), and Putinar Positivstellensatz Sum-of-Squares certificates (`sosCheck_sound`) verify nonlinear **Lyapunov stability** (`checkSosLyapunov_sound`), **Nagumo Control Barrier Functions** (`checkSosCbf_sound`), and **index-1 DAE manifold tangency** (`checkDaeManifold_sound`) over closed plant+controller feedback loops with free PWM dead-time, quantization, and coupling parameters.
2. **Fabrication-to-Device Semiconductor Certificates (`devsim-dd1d@2` in Slotboom / Quasi-Fermi Scaling):**
   - Wafer process recipes (implant tables, Fickian thermal drives $\sigma^2 \mapsto \sigma^2 + 2Dt$, Deal–Grove silicon-consuming oxidation) generate checked doping enclosures on a finite-volume mesh solved untrusted by `devsim`.
   - To eliminate $3 \cdot 10^{10}\,\text{A/cm}^2$ contact-flux catastrophic cancellation, `devsim-dd1d@2` checks Poisson + Scharfetter–Gummel continuity residuals in **quasi-Fermi / Slotboom-scaled variables** alongside rational Taylor/Bernoulli enclosures (`exp` on $[-1/2, 1/2]$, Bernoulli $B(\Delta)$ on $[-1/8, 1/8]$), tightening certified terminal current bounds down to low-bias microamp regimes.
