# 02 — Hardware RTL, FPGA Bitstream Readback, and Physical Enclosures

**Position in stack:** Silicon, FPGA bitstream, trusted display scanout, and continuous physics/device certification layer (`L3b`). Distills the verified hardware breakthroughs of `qsag-chip` and post-audit `obend` while banning every failure mode caught in `obend`'s Nov 3 silicon/physics reviews.  
**Connects to:** [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Judges](../foundations/04-arrows-refinement-and-judges.md) · [01 — Lifters & Binary TV](01-isa-lifting-and-binary-tv.md) · [03 — TigerStyle, ZNS Storage & Sovereign Rack](03-tigerstyle-storage-transports-and-rack.md) · [Semantic OS: Adjoint GUI](../semantic-os/04-adjoint-gui-and-grove-media.md) · [Archaeology 09 — `spice-smt-bench` & Blades](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)

---

## 1. Hard Anti-Slop Laws for Hardware & Physics (Paid For in `obend` Reviews)

The Nov 3–7 forensic audits of `obend` (`EXPERT-fpga-silicon-20261103.md`, `EXPERT-physics-numerics-20261103.md`, `EXPERT-device-physics-20261104.md`) established five non-negotiable engineering rules for `dwwn`'s hardware and physical-modeling stack:

1. **Zero handwritten `.sv` or `.smt2` files masquerading as compiler output:** Every SystemVerilog, WGSL/SPIR-V, or SMT-LIB2 miter file is an untracked build artifact emitted deterministically by a registered `AuroraCore` executable (`emit-all` discipline), with real Yosys `read_verilog` + Bitwuzla equivalence gates against the emitted `.sv` text—never comparing a Lean AST against a renaming of itself.
2. **Width-indexed bitvectors and explicit clock domains in the RTL sort:** Unlike `obend`'s early `HDL.lean` (where every wire was untyped `BitVec 64` on a single implicit clock, making its CDC theorems vacuous), `L`'s hardware signature types wires as `Wire (clk : ClockDom) (w : Nat)` (`BitVec w`), requiring explicit 2-FF / Gray-code FIFO synchronizer primitives (`qsag_async_fifo_gray`) to cross `clk₁ ≠ clk₂`.
3. **Free physical parameters in every theorem:** A physics, control, or device theorem is admitted **only** if device/process parameters (`ε, q, T, μ, Ld, Lq, Rs, ω_e, dt`, implant dose/energy) appear as free variables or checked certificate inputs whose perturbation can falsify the claim—never hardcoded `golden*` record literals inside `decide`!
4. **Exact query binding in certificate judges:** Automatic certificate synthesizers (`AutoCert`) must prove the exact quantified domain of the user's claim, never silently substituting `[0, 1]` or `[-1/10, 1/10]` for unconstrained variables.
5. **No min-entropy claims on auto-routed standard-cell PUFs and no monotone-state claims on uncharacterized shuttle eFuses:** As `qsag-chip`'s `ASS2-0P5` and `Dregg-180` SPICE forensics proved ([Archaeology 07 §1.2](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)), `< 6 aF` Pelgrom dopant mismatch is swamped by deterministic router wire parasitics, while `GF180MCU` eFuse sense-amplifier trip thresholds shift `2 kΩ → 20 kΩ` across PVT corners (making partially blown fuses flip state across temperature/voltage!). Silicon entropy rests strictly on characterized `33/35` CoSO TRNGs + SP 800-90B lockouts, and monotone anti-rollback state lives on external SPI-FRAM + cryptographic `BeltLatch` MAC chains (`ExternalMonotoneAnchor`).

---

## 2. Constructive Width-Generic RTL & Symmetric Open-Hypergraph Compilation

Combining `qsag-chip/lean/SiliconEquiv.lean` (`0 sorry`, `0 bv_decide`, `0 Classical.choice`) with `obend/Hardware/Square.lean` and `MultiDStencilTile.lean`:

1. **One `L` Datapath $\to$ Both Synchronous RTL and Simt GPU Shaders (`Square` Commutation):**
   - Pure `L` array/word datapaths (field multipliers, NTT butterflies, sponge rounds, Q32.32 nonlinear hyperbolic PDE flux cells with 4-step LUT-free Newton–Raphson reciprocals and proved interval overflow-freedom) lower from one typed open-hypergraph / ANF representation simultaneously to:
     - **Pipelined Synchronous SystemVerilog (`emitSv`):** With automatic pipeline retiming (`pipelined_eq_comb`) and Burch–Dill flushing commutation (`burchDill_step_commutes`) for multi-stage processors (`ASS2` / `Dregg-64` constant-time `DIT = 1` enclave core with Two-Ring `W^X` MPU and async-clear secret latches!).
     - **Tiled Simt Compute Kernels (`emitSpirv` / `emitWgsl`):** With halo brick tiling (`multiDBrickTiled_eq_global_sweep`), scoped Vulkan memory-model presheaf race-freedom (`allowed_iff_glues`), `SkewRig` `uniq` dead-buffer reuse (`layoutOk`), and `0 ULP` bit-exact agreement between GPU silicon and RTL!
2. **Constructive Arbitrary-Width Arithmetic Library (`SiliconEquiv`):**
   - Inductive bit-weight (`natOfBits`) proofs—requiring zero bitblaster timeouts—cover arbitrary-width 3:2 and 5:2 Wallace carry-save compressors (`rtlCsaReduce2`), Han–Carlson and Kogge–Stone parallel-prefix adders, 136-bit Solinas Goldilocks reducers (across all $2^{136}$ inputs), radix-4 Booth-encoded Karatsuba multipliers, and `GF(2^64)`/`GF(2^128)` carryless multipliers (`QSAG-NI v2` autonomous WHIR/Slab verifier ASIC on Sky130 / IHP SG13G2 & ECP5 / AWS F2 FPGAs).

---

## 3. Zero-PnR-Trust FPGA Bitstream Readback & Trusted Display Scanout

1. **Direct Bitstream Cone Certificates (`Obend.Hardware.Fabulous.Readback`):**
   - Place-and-route and bitstream packers (`nextpnr`, vendor PnR) are huge unverified C++ codebases.
   - Instead of trusting PnR, an untrusted extractor reads the raw physical FPGA configuration bitstream `Bits (x, y, frame_bit)` against the LEC-verified tile switch-matrix (`smModule`) and `lut4cModule` models, emitting a rank-ordered acyclic **Bitstream Cone Certificate** (`Cert`).
   - `AuroraCore`'s `fabulous-readback@1` `Judge` checks in milliseconds that the configured PIP mux bits and LUT4/FF init bits realize the exact `L` RTL netlist from reset across all clock cycles (`consistent_exists_unique` guarantees disconnected routing loops outside the active cone cannot render the proof vacuous!), while 3-phase `ICAP` Dynamic Partial Reconfiguration enforces fence clamping and CRC64 quarantine before tile un-isolation.
2. **Trusted Human-Consent Scanout Chrome (`EpiphanyCompositor`):**
   - Closes the final hardware gap in capability GUIs ([Semantic OS 04](../semantic-os/04-adjoint-gui-and-grove-media.md)): a tiny verified FPGA / display-controller scanline overlay multiplexer whose proved non-occlusion invariant guarantees untrusted application framebuffers **can never draw over or spoof** the hardware capability-grant / FaceID-PRF consent region on physical glass.

---

## 4. Validated Physical Numerics, Control Barriers, and Slotboom TCAD Certificates

For physical-world cybernetic nodes (motor drives, power electronics, orbital conjunction screening `OrbitalScreen.lean`, RF/EM enclosures, and semiconductor process-to-device verification):

1. **Universal $\mathbb{Q}$ Interval, Taylor-Model, & Putinar SOS Kernel:**
   - Exact outward-rounded rational intervals (`evalInterval_sound`), degree-$d$ Taylor models with forward/reverse interval AD (`evalTaylorModelRange_encloses`, `symbolicDeriv_agrees_with_dual`), and Putinar Positivstellensatz Sum-of-Squares certificates (`sosCheck_sound`) verify nonlinear **Lyapunov stability** (`checkSosLyapunov_sound`), **Nagumo Control Barrier Functions** (`checkSosCbf_sound`), and **index-1 DAE manifold tangency** (`checkDaeManifold_sound`) over true closed plant+controller feedback loops (with explicit PWM dead-time, quantization, and coupling parameters free!).
2. **Fabrication-to-Device Semiconductor Certificates (`devsim-dd1d@2` in Slotboom / Quasi-Fermi Scaling):**
   - Following `obend`'s `Device/` breakthrough (`Wafer.lean`, `DriftDiffusion.lean`), wafer process recipes (implant tables, Fickian thermal drives $\sigma^2 \mapsto \sigma^2 + 2Dt$, Deal–Grove silicon-consuming oxidation) generate checked doping enclosures on a finite-volume mesh solved untrusted by `devsim`.
   - To eliminate the $3 \cdot 10^{10}\,\text{A/cm}^2$ contact-flux catastrophic cancellation discovered in `EXPERT-device-physics-20261104.md` §0, `devsim-dd1d@2` checks the Poisson + Scharfetter–Gummel continuity residuals in **quasi-Fermi / Slotboom-scaled variables** alongside rational Taylor/Bernoulli enclosures (`exp` on $[-1/2, 1/2]$, Bernoulli $B(\Delta)$ on $[-1/8, 1/8]$), tightening certified terminal current bounds down to low-bias microamp regimes.
