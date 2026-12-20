# 03 — Verified TigerStyle, NVMe ZNS `Codeword-IS-Storage`, Sans-IO Transports, and Sovereign Rack Blades

**Position in stack:** Systems execution laws, zero-FTL crash-atomic storage, SMMUv3-confined DMA-to-WAN dataplanes, continuous-defect PCB multiphysics signoff, and sovereign `(t, N)` rack integration (`L3c`).  
**Connects to:** [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 05: UC & Open World](../foundations/05-uc-agility-evolution-and-open-world.md) · [01 — Lifters & Binary TV](01-isa-lifting-and-binary-tv.md) · [02 — RTL, Bitstream Readback & Physics](02-hardware-rtl-and-physics.md) · [Semantic OS 02 — Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 09 — `fn`, `landd`, `leanuweave` & `spice-smt-bench`](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)

---

## 1. Verified TigerStyle as Five Static Typing Laws of `AuroraCore`

In `fn` (201 ACL2 books + 28-fault deterministic simulator + Lean metatheory, [Archaeology 09 §1.1, §2](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)), enforcing TigerStyle across separate ACL2 stobjs, SBCL raw Lisp, and exported S-expressions exposed real multi-world seams (`defthm-owed` unproved turn invariants, `:logic` vs `:exec` `RETURN-LAST` drift, quadratic cross-stobj frame matrices). In `dwwn`, Verified TigerStyle is **internalized into `AuroraCore`'s `(L_SkewRig ⇄ K_μ~μ) < M_0 < G` typing discipline**:

1. **Law TS-1 — Zero Post-Boot Allocation (`SkewRig` + Columnar `GIDesc` + `fn2-pool`):**
   - Domain tables compile as columnar `GIDesc` Struct-of-Arrays (`rows : Fin (MaxRows + 1)`, unboxed `Vec (BitVec w_j) MaxRows` at grade `uniq`) with grade-`0` foreign-key and phase-subset indices (`Orn₀.runtimeArity_eq` = 0 runtime overhead).
   - Byte pools pre-carve 16 size classes at boot (`fn2-pool`) with protected drain/fence credit reserves; tree mutations consume `◊ k` reuse credits or Huet derivative zippers (`0` `alloc`/`free` instructions!).
   - Bunched `(Φ ; Δ)` framing replaces `fn`'s 57-child stobj frame matrix with $O(|\text{touched}|)$ automatic separation.
2. **Law TS-2 — Multi-Dimensional Step Quanta & Mandatory Resumable Continuations:**
   - Every handler arm and `.sembook` region carries static coeffect $\mathcal{R}_{\text{tiger}} = (\text{cycles}, \text{bytes}, \text{descriptors}, \text{proof\_rows}) \le \mathbf{B}_{\text{quantum}}$ coupled directly to `seL4-RT` `(B, T)` `SchedCtx` admission (`mcs_temporal_isolation_bound`) and an 80-slot weighted principal calendar (`0` wall-clock scheduling dependence).
   - Unbounded loops cannot be typed in $L$; work exceeding one quantum yields a `64–256 B` live-SSA `Resumption` into the caller's `SoonSlot(idx, gen)`. Because linear sum outcomes (`lin_!`) forbid `drop`, silent error absorption (`assert$?`) is a compile-time type error.
3. **Law TS-3 — Split-Boundary Pair Assertions & `0` `:owed` Obligations:**
   - Intra-$L$ invariants travel at `0` runtime cost (`Refined`); physical trust boundaries (NIC ingress, NVMe DMA, PCIe BARs, SPI mailboxes) enforce `copy_into_private_pd_frame_before_verify` + fail-closed `Judge` decoding so cosmic-ray SRAM upsets or DMA glitches cannot violate proven memory types. Every transition square ships with both `inhabited_good` and hypothesis-removal falsifiers in the same module.
4. **Law TS-4 — Destination-Dominated 3-Valued Outcomes & `SegmentedIConfluent` Placement:**
   - Async boundaries never collapse `Accepted | Refused | Uncertain`: intent (`Unknown`) persists *before* external actuation (`landd` `Delivery::start`), `Unknown → Refused` is forbidden without authoritative destination/media evidence, and fencing tokens draw from `(epoch << 32)` (`epoch` bumped at `FULL` barrier on boot so post-crash retries never alias pre-crash packets).
   - Projections proved `@segmented_confluent(σ)` (`leanuweave` `budget_segmented`) execute locally with **zero global locks or chain touches** whenever $\sigma(x)$ is preserved!
5. **Law TS-5 — Single-Binary VOPR Deterministic Fault Simulation (`SysIo` Algebraic Handler Swap):**
   - The `main`-owned reactor (`dragons-net` Decision 0002) performs zero ambient syscalls, interacting solely through linear effect $\Sigma_{\text{SysIo}}$ (`ringSubmit`, `ringHarvest`, `monotonicNow`, `trngRead`). Linking the **exact same compiled `L ⇄ K` artifact** against `AuroraSim` drives 28 seeded fault classes (`:miswrite`, `:lying-flush`, `:tear`, `:bitrot`, `:fail-slow`, 6 staged crash cuts `:before-take`..`:after-post`, and post-`EIO` sticky `untrust`) under Ghost-mode `OWN` and `WORK` monitors.

---

## 2. NVMe ZNS `Codeword-IS-Storage` & Evidence-Driven Crash Recovery

Conventional POSIX filesystems and SSD FTLs suffer sub-sector torn writes, FTL GC tail spikes, misdirected LBAs, lying volatile DRAM flushes, and Linux VFS sticky post-`EIO` dirty-page poisoning (`DN.News.FsModel.Data.untrust`). `dwwn` bypasses the VFS/page-cache completely on sovereign blades via `sDDF` / `io_uring_cmd` raw **NVMe Zoned Namespaces (ZNS)**:

1. **Physical Zone Partitioning & Pre-Write `BEGIN_WRITER_EPOCH` Fencing:**
   - *`2 × 2` Alternating Anchor Banks (`LBAs 2..5`):* Updated exclusively via `NVMe FLUSH` $\to$ single-LBA `FUA` superblock switch *after* target batch fences complete.
   - *Sequential `4 KiB` Recovery Arena Zones (`Class J`):* Keyed offset-bound `TurboSHAKE256` tags (`Unforged`), never partially refilled; boot recovery immediately fences a `BEGIN_WRITER_EPOCH` batch so every physical extent carries a unique `(writer_epoch, counter)` `allocation_id`.
   - *Immutable `64 KiB` `OrderedRun` & `TensorZoda` Payload Zones (`Class P / R`):* Hardware `Zone Append` (`0` FTL GC!) and $O(1)$ `Zone Reset` gated on `fn`'s 4-conjunct release law (`retention ∧ durable obligations ∧ 0 leases ∧ anchor promoted`), with two-slot chained commit overlays (`RA`, `RB`) swapping roots in $O(1)$.
2. **Parent-Held Context-Bound Hashes + Local `Codeword-IS-Storage`:**
   - Every parent `Ref` pins `(domain, lba, allocation_id, kind, len, hash)` against embedded page headers, defeating `:miswrite` and `:lying-flush` immediately.
   - Immutable `roShoutPage(2^k)` (`≥ 16 KiB`), `CoReceipt` `ZKU1` masked tables, zkML weights, and stream blobs write directly to ZNS as systematic rate-$\rho$ **`TensorZoda` `GF(2^64)` codeword strips** (`zoda_tensor_check_equals_mle_eval`). Serving a `BinPcs` / `JointOpening` fiber query or `Qrom128` DAS probe is a **zero-encode, zero-copy NVMe `pread` / P2P DMA**, while parity strips self-heal `< d/2` local NAND bit-rot errors (`unique_decodability_ball`) and physical ZNS compaction preserves algebraic content roots `H(sub)` unchanged!
   - Recovery classifies every scan deterministically into `Intact | TornTail | Damaged | Unknown`, quarantining unexplained post-seal loss as `Unknown` rather than silently truncating acknowledged history, backed by hardware `ASS2` SPI-FRAM / `TPM2` `BeltLatch` anti-rollback anchors.

---

## 3. Zero-Copy Sans-IO Transports: SMMUv3 PCIe/RoCEv2 to `180 B` `dregg-onion`

1. **Generational Linear DMA Leases & `NODROP` Ring Conservation:**
   - `(slot : UInt32, gen : UInt62)` buffer leases enforce `Once`, `Multishot` (held until `!MORE`), and `SendZc` (held until `data ∧ IORING_CQE_F_NOTIF` in either order, `sendZc_release`), with `requestCancel : InFlightLease ⊸ CancelingLease` (`cancel_never_releases`) isolated inside the fixed `Lair` **Lease Steward** so upper live-image turtle hot-swaps never touch active DMA buffers.
   - Completion queues enforce `NODROP` with `cqCap ≥ 2 · maxSqInFlight + multishotPoolSlots` (`conservation_fails_without_nodrop`).
2. **4-Level SMMUv3 Stage-2 Hardware Confinement & Credit-Scheduled Rack Fabric:**
   - Boot-compiled `SmmuV3RadixArena` (`walkSmmuV3Stage2_agrees_on_region`, $\le 4$ frames per 4K stream) bans `streamId = 0`, maps `commitPrivateFrames` & kernel code to **zero** `.dev` streams, maps `egressOutboxFrames` `.dev` **read-only**, and confines userland `nicDriver`/`nvmeDriver` PDs strictly to `descriptorFrames` (`driver_descriptor_only`—a subverted driver cannot even read payload RAM!).
   - Controlled PCIe P2P IOVA windows stream `258 KB` proofs straight from NVMe/NIC into `QSAG-NI v2` SRAM, while intra-rack RoCEv2 / Ethernet replaces deadlock-prone IEEE PFC pause frames with end-to-end pre-reserved `(class, credit_nonce)` receiver pool tokens.
3. **WAN Edge (`QUIC` + `pqtlsn` + `180 B` `dregg-onion` + DTN Custody):**
   - Layers `1-RTT` `pqtlsn`, `DRGHOR03` (`0 B` per-flow relay RAM, `132 B` forward headers, **`180 B` triangular-affine `POLYVAL` blind SURBs** = $21.6\times$ smaller than `3,892 B` `SURB-AHDR`, `DRGCONV01` Fisher–Yates cohort shuffles, `DRGCODE1` zero-retry $k$-of-$n$ Cauchy RS circuit striping, `DRGSTMP2`/`DRGRPAY1` PQ stamps & `108 B` PayWord vouchers), and `fn1`-derived DTN store-and-forward custody bundles for intermittently connected / air-gapped links.

---

## 4. Chip, Continuous-Defect Motherboard, and Sovereign `(t, N)` Rack

Every `dwwn` sovereign blade integrates verified silicon, multiphysics-certified PCB layout, and a 5-PD `seL4` Microkit `DragonStyleAppliance` into a fault-domain-diverse `(t, N)` rack ([Archaeology 09 §5](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)):

| Physical Stratum | Verified Components & Mathematical Signoff |
|---|---|
| **Discrete Silicon Dies** | **(1) On-board `(2, 3)` multi-foundry `ASS2-0P5 / Dregg-64` triad** (`GF180MCU` 5 V + `IHP SG13G2` 130 nm SiGe + `FABulous`-readback FPGA vat): `DIT = 1` constant-time 64-bit datapath, Two-Ring `W^X` MPU, `3,136` `1`-cycle async-clear `latrnq_1` secret latches (`0` CSPs in SRAM!), `33/35` CoSO TRNG + NIST SP 800-90B hardware lockouts, per-die SPI FRAM `BeltLatch` (`13 + 25n`-cycle `Cut-the-Hash`). **(2) `QSAG-NI v2` verifier ASIC** (`512 KiB` 8-bank SRAM, `3.60M`-cycle autonomous `0x50 OP_VERIFY_PROOF_AUTO`, `32,768`-cycle FLR scrub). **(3) `FABulous` supervisor** (`fabulous-readback@1` zero-PnR-trust bitstream check + `EpiphanyCompositor` non-occludable KVM consent chrome). |
| **Motherboard & 48 V Power Tree (`spice-smt-bench`)** | `.kicad_pcb` & power schematics gated over the 5D IPC Class-3 defect polytope $\mathcal{D}_{\text{fab}}$ via `QRat` `paving_unsat_sound` & Brouwer `--root-box`: **stitched return-via fences mandatory** on every SerDes/SPI layer transition (banning $\ge 70\text{ mV}$ split-plane slot bounce `12a` in favor of $\pm 25\text{ mV}$ `12b`), 48 V `gan_sic` Miller-$C_{gd}(v_{dg})$ shoot-through SOA (`07`), nonlinear Class-II MLCC DC-bias + BGA void PDN droop (`11`), certified PLP hold-up capacitor energy $E_{\text{hold}} \ge P_{\text{drain}}(t_{\text{fua}} + t_{\text{zeroize}})$, Brouwer startup-Trojan absence (`04b`), and 5 V SCR latchup `UNSAT` (`05`). |
| **5-PD `seL4` Microkit Blade OS** | Static capability seal across `LairCorePD`, descriptor-only `NicSddfDriverPD` & `NvmeZnsSddfDriverPD`, `QsagNiBridgePD`, and `Ass2CustodyPd` (`IrreversibleOutbox` gated on `highWaterNullifier` + hardware `VERIFY_OK`). |
| **Rack-Scale `(t, N)` Custody & Erasure Fabric** | Dual 48 V busbars + dual 400 GbE ToR switches treated as hostile wire; general `(t, N)` multi-rack/multi-operator threshold duties with hedged $(t+\Delta)$ `fail-slow` failover and `64 B` self-proving `seed_i` / 2-header `BeltLatch` fault attribution (`0` interactive slop-courts!); cold multi-TB `TensorZoda` codeword matrices striped across $N_{\text{blades}}$ surviving $N_{\text{blades}} - k$ whole-blade failures with zero consensus stall. |
