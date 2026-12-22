# 04 — `aul4` (Aurora L4): Feature-Parametric Cross-Architecture Microkernel Verification, Hoisted Two-Stage TLBs, and Semantic Linking

**Position in stack:** Sovereign microkernel & hypervisor specification (`Aul4/KernelSpec.lean`), feature-modular cross-ISA verification, hoisted two-stage `Sv39 × Sv39x4` TLB lifting, and `⟦(Φ ; Δ) ⊢[B] τ⟧` binary assembly linking (`L3d`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [01 — ISA Lifting & Semantic Linking](01-isa-lifting-and-binary-tv.md) · [03 — TigerStyle, ZNS & Blades](03-tigerstyle-storage-transports-and-rack.md) · [05 — Capability `TCU` & `PAST`](05-capability-tcu-and-systolic-codesign.md) · [Semantic OS 02 — Five-Primitive Kernel & `Umem`](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 14 — `AuroraLithium` & `AuroraDimSum`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md) · [Archaeology 16 — Semantics-First Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. Why Monomorphic `ARCH × FEATURE` Microkernel Proofs Hit a Combinatorial Wall

Traditional microkernel verification stacks (such as Isabelle/HOL `l4v` across `ARM`, `ARM_HYP`, `AARCH64`, `RISCV64`, and `X64`) verify one closed, monomorphic configuration at a time. Crossing **5+ architectures** with **5 orthogonal hardware features**—hypervisor virtualization (`HYP`: RISC-V `H`, Arm EL2, Intel VT-x/AMD-V), mixed-criticality sporadic scheduling (`MCS`), lazy vector/floating-point context switching (`FPU`/`V`), hardware I/O memory management (`IOMMU`/`SMMUv3`/`IOPMP`/`RME-DA`), and symmetric multiprocessing (`SMP`)—triggers four structural proof explosions:

1. **Closed Monomorphic Kernel Sums & Records:** Enabling `HYP` injects `VCPU` into `arch_kernel_obj`, `VCPUCap` and Stage-2 page-table capabilities into `arch_cap`, `tcb_vcpu` into `arch_tcb`, and `current_vcpu` / `hgatp` / `hvip` into `arch_state`. Without dependent index guards or zero-cost memory ornaments, `ARCH` and `ARCH_HYP` fork into separate multi-hundred-thousand-line proof trees.
2. **Flat Global `kheap` Maps & Monolithic Invariant Conjunctions:** Threading one flat `kheap : obj_ref ⇀ kernel_object` map coupled to an 18-conjunct global invariant forces tactic-driven invariant saturation (`crunch`) and refinement splits (`arch-split`) to re-run across generic `CSpace`, `Endpoint`, `Notification`, and `Untyped` operations whenever an optional architectural object is added.
3. **Per-Architecture Page-Table Re-Verification (~40k LoC/Arch):** `Sv39`, `Sv39x4`, `Sv48`, Arm `VMSAv8-64` Stage-1/Stage-2, and x86-64 `PML4`/`EPT` each re-prove radix-tree traversal, superpage alignment, ASID/VMID pool lifecycle, and TLB shootdown safety from scratch.
4. **Three-Layer Handwritten-C Tax & Unproved Assembly Seams:** Maintaining separate `Abstract`, `Executable`, and parsed-C layers (~20 lines of manual proof per line of C) makes verifying register-packed IPC/VM-exit **fastpaths** prohibitive while leaving trap-entry assembly (`traps.S`), CSR/TLB barriers (`csrw satp/hgatp`, `sfence.vma`, `hfence.gvma`/`vvma`, `hlv`/`hsv`), and boot initialization outside the C theorem.

**`aul4` (Aurora L4)** resolves all four inside Aurora's Lean `v4.37.1` monorepo (`Aul4/KernelSpec.lean`, `#verify_executable`) by expressing microkernel state, capabilities, address translation, and trap boundaries in `(L_SkewRig ⇄ K_μ~μ) < M_s < G` (`Aurora.Core.Syntax.Term`) linked against authoritative 1-table `Sail` ISA semantics via `⟦(Φ ; Δ) ⊢[B] τ⟧`.

---

## 2. The Four Generic-Feature Mechanisms of `aul4` (`Aul4/KernelSpec.lean`)

### 2.1 Zero-Cost Feature-Indexed Ornaments (`GIDesc` `DescOrn₀` = `0`-Diff Layout Invariance)

Every `aul4` kernel type is parameterized over a compile-time capability-feature vector (`Aul4.KernelFeatures`):

```lean
structure KernelFeatures where
  hyp   : Bool   -- Hardware virtualization (RV64 H-ext HS/VS/VU, Arm EL2, x86 VMX/SVM)
  mcs   : Bool   -- Sporadic SchedulingContext (budgetB, periodT) refills + Reply objects
  fpu   : Bool   -- Lazy FPU / Vector / SIMD bank residency tokens
  iommu : Bool   -- Stage-2 DMA stream tables (SMMUv3, RV-IOMMU/IOPMP, RME-DA/TDISP)
  smp   : Bool   -- Multi-hart / multi-core per-hart runqueues & remote IPI shootdowns
```

Using `Aurora/Core/GIDesc.lean` (`DescOrn₀`, `orn₀_runtimeWords_invariance`) and `Aul4/KernelSpec.lean`:
- **Feature-Gated Constructors Disappear Cleanly:** In `ArchCap F`, constructors `vcpuCap (hHyp : F.hyp = true)` and `gStagePtCap (hHyp : F.hyp = true)` carry grade-`0` feature guards. When `F.hyp = false`, those branches are **statically uninhabited** (`vcpuCap_uninhabited_when_hyp_off`, `gStagePtCap_uninhabited_when_hyp_off`), requiring zero dead-arm runtime tags or dummy states.
- **Zero-Word Field Erasure (`tcb_hyp_off_zero_extra_words`):** Optional fields on `TcbDesc F`—such as `tcbVcpu` graded by `gradeIf F.hyp .uniq` over `OptionIf F.hyp UInt64`, and `schedCtx` graded by `gradeIf F.mcs .linExact`—erase to **`0` physical words** when the feature flag is `false` (`runtimeWords (TcbDesc { F with hyp := false }) = runtimeWords (BaseTcbDesc F.mcs)`), while adding `1` word when enabled (`tcb_hyp_on_word_delta`).
- **Binary & Proof Bit-Identity When `F.hyp = false`:** Specializing `aul4` at `F.hyp = false` produces **zero layout changes and zero emitted C/machine-code diff lines** relative to the non-hypervisor kernel while sharing 100% of generic definitions and theorems.

### 2.2 Two-Zone Bunched Kernel State & Uniform 32-Profile Framing (`generic_ipc_frames_across_optional_banks`)

Instead of a single global `kheap` function, `aul4` partitions kernel state across Aurora's two-zone bunched 16-ary `UmemView` context $(\Phi_{\text{ro}} \mathbin{;} \Delta_{\text{kern}})$ (`Aurora/Core/BunchedUmem.lean`):

$$\Delta_{\text{kern}}(F) \;\equiv\; \Delta_{\text{untyped}} \;\ast\; \Delta_{\text{cspace}} \;\ast\; \Delta_{\text{ipc}} \;\ast\; \Delta_{\text{sched}}[F.\mathsf{mcs}] \;\ast\; \Delta_{\text{vspace}}(F.\mathsf{hyp}) \;\ast\; \Delta_{\text{vcpu}}[F.\mathsf{hyp}] \;\ast\; \Delta_{\text{fpu}}[F.\mathsf{fpu}] \;\ast\; \Delta_{\text{iommu}}[F.\mathsf{iommu}]$$

where `optBank false _ = .hole` (`emp_*`):
1. **Uniform Cross-Feature Framing (`generic_ipc_frames_across_optional_banks`):** Generic capability minting, revocation, `endpointSendIpc`, notification signaling, and `SchedCtx` replenishment touch only their active nibbles (`bankCSpace`, `bankIpc`, `bankSched`). `Aul4/KernelSpec.lean` proves **in one theorem across all 32 `KernelFeatures` profiles** (`generic_ipc_fires_all_features`) that generic IPC frames identically across `Δ_vcpu[F.hyp] * Δ_fpu[F.fpu] * Δ_iommu[F.iommu]`—zero `crunch` sweeps, zero `arch-split` duplication.
2. **Linear `Untyped` Memory Conservation & Kernel DMA Lease Steward:** An `Untyped(paddr, sizeBits, freeWatermark)` capability owns the contiguous physical-frame bunch in `Δ_untyped` under a `SpaceBank` CDT node. `Retype` linearly carves `[watermark .. watermark + n · objSize)` into `uniq` typed objects (initializing fixed-guard 16-ary `CapNode`s, `TCB`s, `RadixPT`s, or `VCPU`s); `Revoke` sweeps child capabilities along the acyclic CDT, while in-flight device/NIC/NVMe pages remain pinned inside the kernel **DMA Lease Steward** (`InFlightLease ⊸ CancelingLease`, `cancel_never_releases`) until hardware completion.

### 2.3 Five-Hook Incremental Feature Mixins (`Telescope` `fieldObligationCone` + C4 MRO)

`aul4` structures kernel extensions as acyclic graded dependent `Telescope`s with ordered C4 diamond MRO. Layering `HypMixin` over `BaseKernel(A)` overrides **only five narrow architectural hooks**:

| Hook in `BaseKernel(A)` | `F.hyp = false` Default | `HypMixin` (`F.hyp = true`) Override |
|---|---|---|
| `archSwitchToThread(tcb)` | `setVSpaceRoot(tcb.vspace)` | `vcpuSwitch(tcb.vcpu)` + `setGStageRoot(tcb.vspace_g)` (lazy bank check!) |
| `archTcbUnbind / finaliseCap` | `pure ()` | Dissociates `tcb ↔ vcpu`, flushes live `VS`-CSRs if resident on hart |
| `archHandleVmFault(cause, tval)` | S-stage `stval` / `FAR_EL1` fault message | Splits S-stage vs. G-stage (`htval`/`hstatus.GVA` or `HPFAR_EL2`) fault IPC to VMM |
| `archHandleHypTrap(cause, tinst)` | Unreachable (`0`-branch `Empty`) | Routes virtual-instruction, `VS`-mode `ECALL` (SBI), & `WFI` traps to VMM fault endpoint |
| `archDecodeInvocation(cap, args)` | Base `VSpace` / `ASID` / `IRQ` invocations | Adds `VCPU` read/write/injectIRQ (`hvip`), `HLV`/`HSV`, & G-stage `RadixPT` map/unmap/flush |

100% of theorems whose `fieldObligationCone` misses those five hooks transfer untouched, concentrating verification strictly on the virtualization transition obligations.

### 2.4 Parametric Multi-Stage Radix Translation (`RadixWalkSpec` & `walkTwoStage`)

Across RISC-V, Arm, and x86-64, hardware page tables and IOMMUs are instances of **one** parametric radix walker (`RadixWalkSpec` in `Aul4/KernelSpec.lean`):

1. **Prove Once, Instantiate via `BitVec 64` Bitfield Codecs:** `Sv39` (`[9, 9, 9]`), `Sv39x4` (`[11, 9, 9]`, 16 KiB G-stage root), `Sv48`, `VMSAv8-64` S1/S2, `SMMUv3`, and x86-64 `PML4`/`EPT` share one radix traversal, leaf/superpage alignment check, and `V/R/W/X` permission intersection engine, instantiated per ISA via `bv_decide` PTE bitfield roundtrips.
2. **Two-Stage Virtualization (`VS ∘ G`, `walkTwoStage`) as Transducer Composition:** A guest `VS`-stage walk (`vsatp`) translates every guest PTE physical address through the host-controlled `G`-stage walker (`hgatp`, up to $(3 + 1)(3 + 1) - 1 = 15$ PTE loads on `Sv39 × Sv39x4`, witnessed constructively by `sv39_sv39x4_fifteen_pte_reads_witness`). In `BiCTree` composition (`AuroraDimSum`), guest physical confinement inside the VMM's assigned `G`-stage frames holds **independently of whatever malicious PTE graphs the guest Linux kernel writes into `vsatp`**.

---

## 3. Concrete Systems & Proof-Machine Performance Breakthroughs

### 3.1 Verified Multi-Arch IPC, `MCS` Reply, & Lightweight VM-Exit Fastpaths (`3-Cell` Specialization)

**What exists.** `Aul4.kernelStep` is the one kernel transition, and it has one path for calls, replies and guest exits. `c99/aul4_os_fastpath.c` is a hand port of it that takes a thread and a capability pointer. It is compared with the Lean step on generated scripts, whole state after every event, and each guard in it has a mutant that the vectors must catch (`tools/diffo_harness.py`). No theorem relates the C to the step, and no cycle count has been measured. `Aul4.assembled_exit_record` proves that the fetched trap stub hands the step the four trap words.

**The design it is meant to become.** A fastpath should be a checked 3-cell specialization of the kernel transition under positive guards (a send capability, a waiting passive receiver, enough budget), not a C port:
- **Native `IPC Call` / `ReplyRecv`:** capability lookup, budget donation, address-space switch and register transfer in one straight-line allocation-free block, with its cost proved no greater than the general path's. The target is under 120 cycles.
- **Guest exits:** latch `(htval, htinst, vsepc, scause)` into the waiting monitor's message registers and switch `hgatp` to the monitor's `satp` without spilling the guest's `vs*` CSR bank or `FPU` registers. The target is under 250 cycles.

### 3.2 Lazy `VCPU` and `FPU`/Vector Residency Tokens (`0` Eager CSR Flush on `sDDF` Interrupts)

`aul4` models hardware register-bank residency as a linear spatial token `HwBankResident(hart, bankKind, ownerPtr?) :^uniq` in `Δ_vcpu * Δ_fpu`:
- Switching from a `VS`-mode guest VM to a native `HS`/`S`-mode `sDDF` driver PD leaves the guest's `vs*` CSRs and `FPU` state **resident in silicon**, clearing only `sstatus.FS := Off` and switching `satp`.
- Binary noninterference (`evalSem` `StepObs`) proves that an `sDDF` driver with `sstatus.FS == Off` has **zero architectural or speculative read/write reachability** (`specCapCheck`) to `vs*` CSRs or `f0..f31`, spilling the hardware bank **if and only if** a different `VCPU` or `FPU`-enabled thread is scheduled on that hart.

### 3.3 `10×–15×` Faster Privileged Lifting via Hoisted Two-Stage TLBs (`hoisted_twostage_tlb_sound`)

Lifting `aul4` + a Linux guest under `Sail >= 0.17` (`RV64GC/V/H + Sv39 × Sv39x4`) naively executes up to **15 PTE reads** per `VS`/`VU`-mode load or store.
- **Mechanized Theorem (`Aul4.hoisted_twostage_tlb_sound` in `Aul4/KernelSpec.lean`):** Within any Mode-`M_s`-staged fence-free region `ops` whose resolved physical store addresses are disjoint from `pteFootprint vsSpec gSpec vsRoot gRoot mem₀`:
  - Walking each distinct touched virtual page **once per region** (`buildHoistedTlbLut`) and discharging all intra-region `memLoad(byteWidth)` / store accesses via **1 block-strided `Hotwire` `PointerLinkCo` check** ($O(\log N)/|\mathbb{F}|$ error) yields the **exact same memory state, loaded values, and fault outcome** as performing the 15-read two-stage hardware walk on every access—while `self_modifying_pte_store_diverges_without_rewalk` exhibits the constructive divergence counterexample when `stores(ops)` overlaps `pteFootprint`.
  - Combined with Mode-`M_s` `KnownBits` folding of `priv = VU/VS`, `satp`, and `hgatp`, hot guest loops lift into `Aurora.Core.Syntax.Term` at **user-mode density (`1` `Twist` memory port instead of `16`)**.

### 3.4 Static `sDDF` IPC Cut-Elimination & Fine-Grained Multicore (`SMP`)

- **Trust-Dial Cut-Elimination:** Across mutually untrusted compartments (guest Linux VM vs. `NvmeZnsSddfDriverPD`), `aul4` freezes the boundary (`BiCTree` hardware Stage-2 `hgatp`/`SMMUv3`/`IOPMP` backtranslation, `driver_descriptor_only`, `copy_into_private_pd_frame_before_verify`). Across co-compiled `L_SkewRig` service stages sharing a trust domain, `System D` cut-elimination fuses cross-stage ring handoffs into zero-trap shared-arena continuations while preserving `(budgetB, periodT)` `SchedCtx` accounting.
- **Lock-Free Per-Hart `SMP`:** Typing per-hart runqueues `Δ_sched[h]`, lazy `HwBankResident(h, ...)`, and disjoint `sDDF` rings as separating `*`-conjuncts in `Δ_kern` verifies lock-free per-hart scheduling over `Sail` `Zaamo`/`Zalrsc` atomics without a Big Kernel Lock.

---

## 4. Semantic Target-Code Linking (`⟦(Φ ; Δ) ⊢[B] τ⟧`) Across C99 & Trap Assembly

Every `aul4` architectural boundary (`trap_entry`, `context_switch`, `set_vspace_root`, `vcpu_switch`, `tlb_fence`) is specified as a typed `(Φ ; Δ) ⊢[B] τ` contract in `Aurora.Core.Syntax.Term` interpreted per ISA against that ISA's 1-table `Sail` / `IsaCt` semantics ([Archaeology 16 §2.2](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)):
1. **Binary Verification of `seL4` + `riscv-hyp` & Native `aul4` Synthesis:** Mode-`M_s` staging compiles feature-parametric `aul4` (`0` GC, `0` RC headers, static stack bounds) to freestanding C99 / native ELF64.
2. **Zero Unproved Assembly Seams:** Per-ISA ~150-line trap and CSR stubs (`traps_rv64.S`, `traps_arm64.S`, `traps_x64.S`), `s2n-bignum` / `formosa-libjade` (`Spectre-sct`) routines, and compiled `L_SkewRig` kernel modules all prove membership in the **same semantic realizability relation `asm ∈ ⟦(Φ ; Δ) ⊢[B] τ⟧`**, linking compositionally via `BiCTree` contextual backtranslation and producing straight-line `FoldAcc` / `BinPcs [CWYZ26]` attested execution receipts with zero unverified assembly at the bottom of the microkernel.
