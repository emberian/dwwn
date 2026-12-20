# 04 — `aul4` (Aurora L4): Feature-Parametric Cross-Architecture Microkernel Verification, Binary Fastpaths, and Zero-GC Synthesis

**Position in stack:** Sovereign microkernel & hypervisor specification, feature-modular cross-ISA verification, and verified fastpath/translation performance layer (`L3d`).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 06: OPLSS Hypermechanization](../foundations/06-oplss-hypermechanization-and-lean-monorepo.md) · [Proof Machine 01: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [01 — Generic ISA Lifters & Binary TV](01-isa-lifting-and-binary-tv.md) · [03 — TigerStyle, ZNS & Blades](03-tigerstyle-storage-transports-and-rack.md) · [Semantic OS 02 — Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 02 — `Orn₀` & Mixin Telescopes](../archaeology/02-displayed-self-fip-functorial-mixins.md) · [Archaeology 14 — `AuroraLithium` & `AuroraDimSum`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)

---

## 1. Why Monomorphic `ARCH × FEATURE` Microkernel Proofs Hit a Combinatorial Wall

Traditional microkernel verification stacks (such as Isabelle/HOL `l4v` across `ARM`, `ARM_HYP`, `AARCH64`, `RISCV64`, and `X64`) verify one closed, monomorphic configuration at a time. Crossing **5+ architectures** with **5 orthogonal hardware features**—hypervisor virtualization (`HYP`: RISC-V `H`, Arm EL2, Intel VT-x/AMD-V), mixed-criticality sporadic scheduling (`MCS`), lazy vector/floating-point context switching (`FPU`/`V`), hardware I/O memory management (`IOMMU`/`SMMUv3`/`IOPMP`/`RME-DA`), and symmetric multiprocessing (`SMP`)—triggers four structural proof explosions:

1. **Closed Monomorphic Kernel Sums & Records:** Enabling `HYP` injects `VCPU` into `arch_kernel_obj`, `VCPUCap` and Stage-2 page-table capabilities into `arch_cap`, `tcb_vcpu` into `arch_tcb`, and `current_vcpu` / `hgatp` / `hvip` into `arch_state`. Without dependent index guards or zero-cost memory ornaments, `ARCH` and `ARCH_HYP` fork into separate multi-hundred-thousand-line proof trees that drift and force deprecation of older hypervisor branches.
2. **Flat Global `kheap` Maps & Monolithic Invariant Conjunctions:** Threading one flat `kheap : obj_ref ⇀ kernel_object` map coupled to an 18-conjunct global invariant (`valid_objs ∧ valid_arch_state ∧ pspace_aligned ∧ pspace_distinct ∧ ...`) forces tactic-driven invariant saturation (`crunch`) and refinement splits (`arch-split`) to re-run across generic `CSpace`, `Endpoint`, `Notification`, and `Untyped` operations whenever an optional architectural object is added.
3. **Per-Architecture Page-Table Re-Verification (~40k LoC/Arch):** `Sv39`, `Sv39x4`, `Sv48`, Arm `VMSAv8-64` Stage-1/Stage-2, and x86-64 `PML4`/`EPT` each re-prove radix-tree traversal, superpage alignment, ASID/VMID pool lifecycle, and TLB shootdown safety from scratch.
4. **Three-Layer Handwritten-C Tax & Unproved Assembly Seams:** Maintaining separate `Abstract`, `Executable`, and parsed-C (`Simpl`/`AutoCorres`) layers (~20 lines of manual proof per line of C) makes verifying register-packed IPC/VM-exit **fastpaths** prohibitive on new architectures while still leaving trap-entry assembly (`traps.S`), CSR/TLB barriers (`csrw satp/hgatp`, `sfence.vma`, `hfence.gvma`/`vvma`, `hlv`/`hsv`), and boot initialization outside the C theorem.

**`aul4` (Aurora L4)** resolves all four inside `dwwn`'s Lean 4.37+ monorepo by expressing microkernel state, capabilities, address translation, and trap boundaries natively in `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G`) backed by `AuroraLithium`, `AuroraIslaris`, `AuroraDimSum`, and authoritative Sail ISA semantics.

---

## 2. The Four Generic-Feature Mechanisms of `aul4`

### 2.1 Zero-Cost Feature-Indexed Ornaments (`GIDesc.Orn₀` = `0`-Diff Binary Invariance)

Every `aul4` kernel type is parameterized over a compile-time capability-feature lattice:

```lean
structure KernelFeatures where
  hyp   : Bool   -- Hardware virtualization (RV64 H-ext HS/VS/VU, Arm EL2, x86 VMX/SVM)
  mcs   : Bool   -- Sporadic SchedulingContext (B, T) refills + first-class Reply objects
  fpu   : Bool   -- Lazy FPU / Vector / SIMD state bank switching
  iommu : Bool   -- Stage-2 DMA stream tables (SMMUv3, RISC-V IOMMU/IOPMP, RME-DA/TDISP)
  smp   : Bool   -- Multi-hart / multi-core per-hart runqueues & remote IPI shootdowns
```

Using `DisplayedSelf.FIP.GIDesc` and `Orn₀` ([Archaeology 02 §1.2](../archaeology/02-displayed-self-fip-functorial-mixins.md)):
- **Feature-Gated Constructors Disappear Cleanly:** In `ArchCap (A : ArchSpec) (F : KernelFeatures)` and `ArchObj A F`, constructors such as `vcpuCap (h : F.hyp = true)` and `gStagePtCap (h : F.hyp = true)` carry Forded grade-`0` index equations. When `F.hyp = false`, those branches are **statically uninhabited** (`Empty`), requiring zero dead-arm runtime tags or dummy states.
- **Zero-Byte Field Erasure (`Orn₀.runtimeArity_eq`):** Optional fields on core objects—such as `tcb_vcpu :^(if F.hyp then .uniq else .zero) OptionIf F.hyp VcpuPtr` or `tcb_sched_ctx :^(if F.mcs then .lin else .zero) ...`—have physical word arity **`0` when the feature flag is `false`**.
- **Binary & Proof Bit-Identity When `F.hyp = false`:** Specializing `aul4` at `F.hyp = false` produces **zero byte-layout changes and zero emitted C/machine-code diff lines** relative to the non-hypervisor kernel, while sharing 100% of generic definitions and theorems!

### 2.2 Two-Zone Bunched Kernel State & Linear `Untyped` Retyping (`(Φ ; Δ)` + `AuroraLithium`)

Instead of a single global `kheap` function, `aul4` partitions kernel state across `AuroraCore`'s two-zone bunched guarded-radix context $(\Phi_{\text{ro}} \mathbin{;} \Delta_{\text{kern}})$:

$$\Delta_{\text{kern}}(A, F) \;\equiv\; \Delta_{\text{untyped}} \;\ast\; \Delta_{\text{cspace}} \;\ast\; \Delta_{\text{ipc}} \;\ast\; \Delta_{\text{sched}}[F.\mathsf{mcs}] \;\ast\; \Delta_{\text{vspace}}(A, F.\mathsf{hyp}) \;\ast\; \Delta_{\text{vcpu}}[F.\mathsf{hyp}] \;\ast\; \Delta_{\text{fpu}}[F.\mathsf{fpu}] \;\ast\; \Delta_{\text{iommu}}[F.\mathsf{iommu}]$$

where $\Delta_X[\mathsf{false}] \equiv \mathsf{emp}_\ast$ (`.hole`):
1. **Automatic $O(1)$ Cross-Feature Framing (`evalLi`):** Generic capability minting, revocation, endpoint IPC, notification signaling, and `SchedCtx` replenishment touch only $\Delta_{\text{cspace}} \ast \Delta_{\text{ipc}} \ast \Delta_{\text{sched}}$. By `AuroraLithium`'s radix-keyed `SpatialKey` lookup ([Archaeology 14 §2.1–2.2](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)), every generic syscall frames across $\Delta_{\text{vcpu}}[F.\mathsf{hyp}] \ast \Delta_{\text{fpu}}[F.\mathsf{fpu}] \ast \Delta_{\text{iommu}}[F.\mathsf{iommu}]$ **uniformly for all $F : \mathsf{KernelFeatures}$ in one proof**—zero `crunch` sweeps, zero `arch-split` duplication!
2. **Linear `Untyped` Memory Conservation (`0` 15k-LoC `Untyped_AI` Overlap Grind):** An `Untyped(paddr, sizeBits, freeWatermark)` capability owns the contiguous physical-frame bunch $\bigast_{a \in [\text{watermark}, \text{end})} \mathsf{FreeFrame}(a) :^{\mathsf{uniq}}$ in $\Delta_{\text{untyped}}$, tracked under a `SpaceBank` CDT node. `Retype` linearly carves `[watermark .. watermark + n · objSize)` into `uniq` typed objects (initializing fixed-guard 16-ary `CNode`s, `TCB`s, `RadixPT`s, or `VCPU`s); `Revoke` sweeps child capabilities along the acyclic CDT and coalesces `uniq` child frames back into the parent `Untyped` interval. Physical disjointness (`pspace_distinct`) and alignment (`pspace_aligned`) become **intrinsic typing invariants** rather than global post-hoc predicates.

### 2.3 Five-Hook Incremental Feature Mixins (`Telescope` `fieldObligationCone` + C4 MRO)

`aul4` structures kernel extensions as acyclic graded dependent `Telescope`s with ordered C4 diamond MRO ([Semantic OS 01 §4](../semantic-os/01-panzk-semvm-and-zklean.md)). Layering `HypMixin` over `BaseKernel(A)` overrides **only five narrow architectural hooks**:

| Hook in `BaseKernel(A)` | `F.hyp = false` Default | `HypMixin` (`F.hyp = true`) Override |
|---|---|---|
| `archSwitchToThread(tcb)` | `setVSpaceRoot(tcb.vspace)` | `vcpuSwitch(tcb.vcpu)` + `setGStageRoot(tcb.vspace_g)` (lazy bank check!) |
| `archTcbUnbind / finaliseCap` | `pure ()` | Dissociates `tcb ↔ vcpu`, flushes live `VS`-CSRs if resident on hart |
| `archHandleVmFault(cause, tval)` | S-stage `stval` / `FAR_EL1` fault message | Splits S-stage vs. G-stage (`htval`/`hstatus.GVA` or `HPFAR_EL2`) fault IPC to VMM |
| `archHandleHypTrap(cause, tinst)` | Unreachable (`0`-branch `Empty`) | Routes virtual-instruction, `VS`-mode `ECALL` (SBI), & `WFI` traps to VMM fault endpoint |
| `archDecodeInvocation(cap, args)` | Base `VSpace` / `ASID` / `IRQ` invocations | Adds `VCPU` read/write/injectIRQ (`hvip`), `HLV`/`HSV`, & G-stage `RadixPT` map/unmap/flush |

By `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_layers_open` (`IncrementalMixinObligations`), **100% of theorems whose `fieldObligationCone` misses those five hooks transfer untouched**, concentrating verification strictly on the new virtualization transition obligations.

### 2.4 One Parametric Multi-Stage Radix Address-Translation Engine (`RadixWalkSpec`)

Across RISC-V, Arm, and x86-64, hardware page tables and IOMMUs are instances of **one** parametric coalgebraic radix walker:

```lean
structure RadixArchSpec where
  stages        : Fin 2                         -- 0 = 1-stage (S/U); 1 = 2-stage (VS ∘ G)
  levels        : Vector RadixLevelGeo depth    -- e.g. Sv39 [9,9,9], Sv39x4 [11,9,9] (16 KiB root!), VMSAv8 [9,9,9,9]
  pteBitfields  : BitfieldGIDesc Word64         -- `sem_packed` V/R/W/X/U/G/A/D/PBMT/PPN layout
  hwAdUpdate    : AdPolicy                      -- Svade (trap on !A/!D) vs Svadu (atomic hardware set)
  asidVmidWidth : Nat                           -- ASID (16b) × VMID (14b) shootdown tag space
```

1. **Prove Once, Instantiate via 150-Line `bv_decide` Bitfield Codecs:** `mapPage`, `unmapPage`, superpage alignment, non-overlapping frame ownership, and ASID/VMID generation shootdown safety are proved **once** over `RadixArchSpec` (generalizing `Obend.OS.SmmuRadixTables.walkSmmuV3Stage2_agrees_on_region`). Instantiating `Sv39`, `Sv39x4`, `Sv48`, `VMSAv8-64` S1/S2, `SMMUv3`, or x86-64 `PML4`/`EPT` requires only proving the `pteBitfields` roundtrip via `bv_decide` (`R_lrat_rup`).
2. **Two-Stage Virtualization (`VS ∘ G`) as `AuroraDimSum` Transducer Composition:** A guest `VS`-stage walk (`vsatp`) reads each guest PTE physical address through the host-controlled `G`-stage walker (`hgatp`, up to $(d_{\text{VS}} + 1)(d_{\text{G}} + 1) - 1 = 15$ PTE loads on `Sv39 × Sv39x4`). In `AuroraDimSum` ([Archaeology 14 §3.2](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)), 2-stage translation is literally the horizontal link `Mod(RadixWalk spec_VS) ⊕_paddr Mod(RadixWalk spec_G)`: guest confinement inside the VMM's assigned physical frames holds **independently of whatever bogus or malicious PTE graphs the guest Linux kernel writes into `vsatp`**!

---

## 3. Concrete Performance Consequences: Where Formal Power Unlocks Real Speed

`aul4` is not merely a cleaner proof refactoring—its metatheoretic primitives directly unlock **five systems and zkVM performance breakthroughs** that traditional verification left on the table:

### 3.1 Verified Multi-Arch IPC, `MCS` Reply, & Lightweight VM-Exit Fastpaths (`3-Cell` Specialization)

Because manual C-refinement (`crefine`) of register-packed fastpaths takes months per architecture, existing verified RISC-V kernels lack a verified fastpath (and hypervisor configurations pay full C slowpath trap-and-context-switch overhead on every VMM exit).
- In `aul4`, a fastpath is **never** a hand-maintained C twin—it is a **proof-relevant 3-cell specialization** (`SlottedEgglog` + `turchin` driving of the unified kernel transition under positive fastpath guards `cap.isEndpoint ∧ ep.hasWaitingRecv ∧ callee.vspace.isValid ∧ sc.budget > minQuantum`):
  - **Native `IPC Call` / `ReplyRecv` Fastpath (`< 120` cycles across RV64, AArch64, x86-64):** Collapses capability lookup, `SchedCtx` budget donation, `satp`/`TTBR0` switch, and badge/register transfer into one straight-line allocation-free `L_SkewRig` register block with `RefinedProsa` static `WCET` proved $\le$ slowpath `WCET`.
  - **Hypervisor Virtual-Interrupt & G-Stage MMIO Fastpath (`< 250` cycles):** When a `VS`-mode Linux guest traps on an `SBI` timer call, `WFI`, or `G`-stage `virtio-mmio` write targeting a page bound to a VMM notification/endpoint, the specialized `HYP` fastpath latches `(htval, htinst, vsepc, scause)` directly into the waiting VMM thread's message registers and switches `hgatp → VMM satp` **without saving or restoring the guest's `vs*` CSR bank or `FPU` registers**!

### 3.2 Lazy `VCPU` and `FPU`/Vector Residency Tokens (`0` Eager CSR Flush on Native `sDDF` Interrupts)

On a sovereign blade ([03 — TigerStyle, ZNS & Blades](03-tigerstyle-storage-transports-and-rack.md)), high-rate `NicSddfDriverPD` (`400 GbE`) and `NvmeZnsSddfDriverPD` userland drivers preempt guest Linux VMs millions of times per second. Eagerly saving and restoring ~25 `h*`/`vs*` hypervisor CSRs and 32 vector/FP registers on every driver preemption burns hundreds of pipeline-serialized CSR cycles.
- `aul4` models hardware register-bank residency as a linear spatial token `HwBankResident(hart, bankKind, ownerPtr?) :^uniq` in $\Delta_{\text{vcpu}} \ast \Delta_{\text{fpu}}$:
  - Switching from a `VS`-mode guest VM to a native `HS`/`S`-mode `sDDF` driver PD leaves the guest's `vs*` CSRs and `FPU` state **resident in silicon**, clearing only `sstatus.FS := Off` (hardware-trapping any accidental FP access) and switching `satp`!
  - `AuroraIslaris` + `AuroraSOGAT` binary noninterference proves that an `HS`/`U`-mode `sDDF` driver with `sstatus.FS == Off` has **zero architectural read/write reachability** to `vs*` CSRs or `f0..f31`, spilling the hardware bank to `VCPU`/`TCB` memory **if and only if** a *different* `VCPU` or `FPU`-enabled thread is scheduled on that hart!

### 3.3 `10×–15×` Faster Privileged zkVM & Binary-TV Lifting via Hoisted Two-Stage TLB Tables

Proving an execution of `aul4` hosting a Linux guest under `Sail >= 0.17` (`RV64IMAC + H + Sv39 + Sv39x4`) naively executes **3 memory-port reads** per `S`-mode load/store and **up to 15 memory-port reads** per `VS`/`VU`-mode guest load/store!
- **Theorem (`hoisted_twostage_tlb_sound` in `RadixWalkSpec`):** Within any lifted supercompiled region $R$ whose store address set is disjoint from the physical frames of the active `vsatp`/`hgatp` page tables (`stores(R) ⊥ pteFrames(T)`) and which ends at or before any `sfence.vma` / `hfence.vvma` / `hfence.gvma` / `satp` / `vsatp` / `hgatp` write:
  - Walking each distinct touched virtual page **once per region** ($k_{\text{pages}} \ll N_{\text{accesses}}$) and discharging all intra-region loads/stores against that small region table via **1 block-strided `Hotwire` `PointerLink`** (`ePrint 2026/3226`, $O(\log N)/|\mathbb{F}|$ error) is **100% equivalent to per-instruction two-stage hardware page walking**!
  - Combined with Stage-2 `KnownBits` constant folding of `priv = VU/VS`, `satp`, and `hgatp` across region entries, hot guest Linux loops (`memcpy`, scheduler, network framing) lift at **user-mode circuit density** (`1` `Twist` memory-port access instead of `16`!).

### 3.4 Static Microkit / `sDDF` IPC Cut-Elimination (`<P | B | Q>` Trust Dial)

When two `LionsOS` / `sDDF` Protection Domains on an `aul4` blade are compiled from `AuroraCore` ($M_0 \to L_{\text{SkewRig}}$):
- Across **mutually untrusted compartments** (e.g., a guest Linux VM + VMM vs. `NvmeZnsSddfDriverPD`), `aul4` freezes the cut (`Regime 2` + `RobustDimSum` hardware Stage-2 `hgatp`/`SMMUv3`/`IOPMP` back-translation, `driver_descriptor_only`, and `copy_into_private_pd_frame_before_verify`).
- Across **mutually verified co-compiled `L_SkewRig` service stages** sharing a trust domain (`Regime 1`), `System D` cut-elimination fuses cross-stage ring/RPC handoffs into direct zero-trap shared-arena continuations (`0` syscall traps, `0` intermediate copies) while statically preserving per-principal `(B, T)` `SchedCtx` budgets!

### 3.5 Fine-Grained Multicore (`SMP`) Without Giant-Kernel-Lock Serialization

Traditional verified multicore microkernels wrap kernel entry in a Big Kernel Lock (`BKL`), serializing I/O interrupts and capability invocations across cores. Because `aul4` types per-hart runqueues $\Delta_{\text{sched}[h]}$, per-hart lazy `HwBankResident(h, ...)`, and disjoint `sDDF` ring descriptors as **separating `*`-conjuncts in $\Delta$**, `AuroraDimSum` + `CathedralKit` rely-guarantee simulation over `Sail` `Zaamo`/`Zalrsc` (`LR`/`SC`) atomics verifies **lock-free per-hart `SchedCtx` scheduling and independent `sDDF` interrupt fastpaths**, acquiring fine-grained node locks only on cross-hart capability deletions and remote `SBI` / `IPI` TLB shootdowns.

---

## 4. Two Concrete Execution Horizons in the `dwwn` Lean 4.37+ Monorepo

1. **Horizon A — Binary-First Verification of Compiled `seL4` + `riscv-hyp` ELF Over Official Sail 0.17+ (`AuroraIslaris`):**
   - Targets the real compiled RV64 `seL4` (`+ H` + `MCS`) ELF binary—**including `traps.S`, `head.S`, `hfence.gvma`/`vvma`, `hlv`/`hsv`, and `sbi` boundary specs**—directly above regenerated `emberian/sail-riscv-lean` (`>= 0.17`, `RV64IMAC + Zicsr + Zifencei + S/U/H + Sstc + Sv39 + Sv39x4`).
   - Discharges `l4v`'s unproved assembly, CSR, and hardware-model assumptions directly at machine-code level via `AuroraIslaris` (`0 Isla` / `0` SMT in TCB) and produces succinct `SemVm` / `SplitRed` execution receipts for attested confidential VM runs.
2. **Horizon B — Native Single-Source `aul4` Microkernel Compiled From `AuroraCore` ($M_0 \to L_{\text{SkewRig}}$):**
   - Authors the complete feature-parametric `aul4` microkernel (`KernelFeatures`, bunched `(Φ ; Δ)` `SpaceBank`/CDT, `MCS` `(B, T)` `SchedCtx` + Jackson EDF, `RadixWalkSpec`, and 3-cell fastpaths) **once** in Lean-4.37+-hosted `AuroraCore`.
   - Compiles via `L_SkewRig` (`0` GC, `0` RC headers, `CreditStore` `reuse`, static stack high-water bounds) to freestanding C99 / native ELF linked via `AuroraDimSum` (`Mod(AuroraL) ⊕ Mod(ElfAsm_Arch)`) against a ~150-line per-ISA trap stub (`traps_rv64.S`, `traps_arm64.S`, `traps_x64.S`), verified post-compiler across all three architectures by `AuroraIslaris`.
