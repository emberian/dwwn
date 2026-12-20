# 02 — SkewRig In-Place Memory, Bunched `Γ = Umem` Contexts, Polarized Sharing Shifts, and Linear Leases

**Position in stack:** Substructural resource, 3-index bunched spatial-context, evaluation-strategy, and memory layer (`L1a`). Explains how multi-sorted `L_SkewRig[Σ_alg] ⇄ K_μ~μ` compiles simultaneously to zero-allocation C/sBPF/EVM/RTL code **and** exact-cost arithmetic/boolean proof systems without runtime reference counting, garbage collection, `Eq.rec` context-cast traps, or `DeLaM` usage-vector search.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & NbE](03-staging-nbe-and-supercompile.md) · [Proof Machine: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Semantic OS: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 02 — FIP & Bunched Contexts](../archaeology/02-displayed-self-fip-functorial-mixins.md) · [Archaeology 05 — Clairvoyant Need](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. Why Standard `{0, 1, ω}` QTT Cannot Eliminate the Runtime

In Atkey–McBride Quantitative Type Theory (`{0, 1, ω}`), grade `1` means *consume once in the future* (linearity). Standard QTT permits dereliction (`SubGrade .one .omega`), allowing an aliased shared value (`ω`) to flow into a `1`-graded parameter.
- For **read-only borrowing** (lending an immutable slice for a single pass), `ω ⟶ lin` is sound.
- For **in-place memory reuse** (destructively overwriting a consumed AST/arena cell or mutating a buffer without checking a reference count at runtime), dereliction is **unsound** (`aliasing_corrupts_naive_linear_overwrite`): overwriting a cell passed from an `ω` alias silently corrupts every other reader.
- For **unforgeable protocol obligations** (an `InFlightLease` DMA handle, a `SoonSlot` reply port, or a linear `1`-shot `Resumption` holding exclusive state), *both* `ω ⟶ 1` dereliction and weakening (`1 ⟶ 0`) must be forbidden so shared data can never forge or drop a linear obligation.

Lean 4's default runtime handles aliasing dynamically by placing a reference-count header on every heap object (`lean_is_exclusive`). Eliminating that dynamic RC header across general algebraic data structures requires tracking uniqueness, borrowable linearity, and non-derelictable exact-once obligations statically in the type system.

---

## 2. The Six-Point Non-Associative `SkewRig` Algebra ([`Aurora/Core/ModesAndGrades.lean`](../Aurora/Core/ModesAndGrades.lean))

Aurora mechanizes the **6-point non-associative `SkewRig`** `FIPGrade` (`#verify_executable`, `0 Classical.choice`):

$$\mathsf{FIPGrade} \;::=\; \mathsf{zero} \;\mid\; \mathsf{uniq} \;\mid\; \mathsf{lin} \;\mid\; \mathsf{linExact} \;\mid\; \mathsf{omega} \;\mid\; \mathsf{bot}$$

### 2.1 The Subtyping Diamond & Opposite Coercions Around Sharing

Under `SubFIP demand supply` ("a binding supplied at `supply` legally satisfies `demand`"), `uniq` sits at the top of a diamond over `{omega, linExact}`, both of which supply borrow-capable `lin`:

```
                     uniq   (sole physical pointer: destructive reuse, freeze, borrow)
                    ╱    ╲
       freeze (0B) ╱      ╲  exact obligation
                  ▼        ▼
               omega      linExact   (lin_!: non-derelictable, non-droppable exact-once)
                │   ╲    ╱
           drop │    ╲  ╱  single read
                ▼     ▼▼
              zero    lin            (single read-only borrow; two lin reads sum to omega)
```

- **`uniq` (past guarantee — sole pointer):** No alias exists anywhere. May be **destructively overwritten in place** (`reuse`), **frozen** into immutable shared data at zero copy cost (`SubFIP .omega .uniq`), **minted** into an exact-once obligation (`SubFIP .linExact .uniq`), or **lent** as a read-only borrow (`SubFIP .lin .uniq`). Nothing can ever coerce *back* into `uniq` (`¬ SubFIP .uniq .omega`, `uniqueness_linearity_opposite`).
- **`linExact` (`lin_!` — non-derelictable exact-once obligation):** Classifies `InFlightLease`, `SoonSlot`, `PadSlot`, and exclusive `1`-shot `Resumption`s. Can neither be silently dropped (`¬ SubFIP .zero .linExact`), duplicated (`¬ SubFIP .omega .linExact`), nor forged from shared `omega` (`¬ SubFIP .linExact .omega`, `linExact_neither_droppable_nor_duplicable`).
- **`omega` (shared immutable):** Freely duplicable (`omega + omega = omega`), droppable (`SubFIP .zero .omega`), and derelictable into a single read-only borrow (`SubFIP .lin .omega`).
- **`lin` (borrow-capable single read):** Satisfied by `uniq`, `linExact`, or `omega`; two sequential `lin` borrows on the same variable combine into `omega` (`lin + lin = omega`).
- **`zero` (contemplative / compile-time erased):** Occupies **zero physical words** (`runtimeWords .zero = 0`, [`Aurora/Core/GIDesc.lean`](../Aurora/Core/GIDesc.lean) `Orn₀.words_forget`) and is statically forbidden from runtime evaluation in `Aurora/Core/Syntax.lean`.
- **The Closure Lock & Strict Non-Associativity (`closure_lock`, `exact_closure_lock`, `mul_not_assoc`):**
  Scaling a captured variable of grade $r$ by a closure or resumption of grade $q$ satisfies skew-associativity $(q \cdot r) \cdot s \le_{\text{skew}} q \cdot (r \cdot s)$ (`mul_skew_assoc`), while failing strict associativity at $(\omega, \mathsf{uniq}, \omega)$:
  $$(\omega \cdot \mathsf{uniq}) \cdot \omega = \bot \;\neq\; \omega = \omega \cdot (\mathsf{uniq} \cdot \omega), \qquad \omega \cdot \mathsf{linExact} = \bot$$
  A reusable many-shot closure (`ω`) is statically forbidden from capturing a `uniq` in-place buffer or `linExact` obligation, whereas a shared `ω` function can freely consume a fresh `uniq` argument *per invocation* (and a `1`-shot `lin`/`linExact`/`uniq` continuation safely threads `uniq` ownership).

---

## 3. Zipper Derivatives, Sized Reuse Credits, & `SpaceBank` Watermarks ([`Aurora/Core/GIDesc.lean`](../Aurora/Core/GIDesc.lean))

1. **Zero-Cost Indexed Ornaments (`Orn₀`):** Adding `zero`-graded length, bounds, or invariant fields to a polynomial description (`Vec A n` ornamenting `List A`, or `Aul4` feature-disabled TCB ghost fields) is the **exact identity on physical word layout** (`Orn₀.words_forget`).
2. **Exact-Width Derivative Zippers:** For every graded indexed description $D : \mathsf{GIDesc}$, its symbolic derivative $\partial D$ classifies one-hole traversal contexts where every zipper frame has the exact physical word arity of the constructor it suspends—allowing tree traversals (`ABT`, `Umem` radix nodes, `Grove` books) to mutate pointers **in place with zero heap allocation and zero call-stack growth**.
3. **Sized Reuse Credits (`◊ k`) & Pre-Carved `SpaceBank` Watermarks:** Destructing a `uniq` $k$-word constructor yields a reuse credit `ExclKind.reuseCredit k` (`◊ k`) overwritten in place by any $k$-word constructor (`0` `malloc`/`free` in `step`). For AST-growing passes (`aurorac-micro`, `SlottedEgglog` certificate replay), `L` carves `◊ k` credits linearly from pre-allocated TigerStyle `SpaceBank` region watermarks (`Arena(ptr, rem + k) ⊸ ◊ k ⊗ Arena(ptr + k, rem)`), preserving zero-GC, zero-RC-header execution up to explicit bank quotas.

---

## 3.5 Two-Zone `(Φ ; Δ)` Contexts, 3-Index `SplitView`, & `Codeword-IS-Storage` ([`Aurora/Core/BunchedUmem.lean`](../Aurora/Core/BunchedUmem.lean))

Flat QTT usage vectors (`Ψ ; γ ⊢ e : τ`) hit two severe obstacles:
1. A global `NoBor Γ` condition blocked destructive `reuse` across *every* register whenever a single read-only borrow was active anywhere in scope;
2. Flat context addition (`ω = ω+0 = 0+ω = ω+ω = lin+lin`) branched $4^{|\Gamma|}$ ways during higher-order pattern unification on open linear code (`?f x₁ x₂ ≡ e`).
3. Functional 1-index context splitting (`split : Ctx → Ctx × Ctx`) creates `Eq.rec` cast cascades across associativity and commutativity proofs.

Aurora resolves all three by fusing `SkewRig` and `UmemView` into **two-zone bunched guarded-radix contexts** $\Gamma = (\Phi \mathbin{;} \Delta)$ with **Wood's 3-index relational context splitting** (`SplitView Δ Δ₁ Δ₂ := viewOp Δ₁ Δ₂ = some Δ` and `SplitCtx` in `Aurora/Core/Syntax.lean`):

- **Persistent `;`-Zone `Φ` (`pcmCore Φ = Φ`, `hasExcl Φ = false`):** Holds `zero`-graded compile-time witnesses (proof-relevant in `Type`, 0-word erased at runtime), `ω` frozen DAGs/scalars, multi-shot `!Resumption`s, and `.roSensory` KeyKOS `Sensory` mounts (`roSensory_idempotent`). Broadcasts across subterms without splitting.
- **Spatial `*`-Bunch `Δ` (`exclLeaf_self_disjoint`):** A 16-ary (`Nib := Fin 16`) guarded capability tree over `.hole` (`emp_*`), `.roSensory`, `.exclLeaf` (`anchoredCell`, `rwTwistPage`, `soonSlot`, `inFlightLease`, `reuseCredit`), and `.capNode(guardBits, guardLen, bank, slots)` merged in a **single short-circuiting pass** via `traverseFin` (`viewOp_comm`, `viewOp_assoc`). Touching a small footprint $\Delta$ requires **`0` global RAM sort over untouched ambient $\Phi$**.
- **`Codeword-IS-Storage` Unification:** Read-only `.roSensory` pages are stored directly on disk/NVMe as pre-butterfly LCH/Reed–Solomon row codewords, so storage roots, `TensorZoda` Data Availability roots, and Stage-0 `BinPcs` polynomial-commitment roots coincide by construction (while local private `Veiled` pages exploit $\mathbb{F}_2$-linearity $\mathrm{LCH}(D \oplus M^{(\tau)}) = \mathrm{LCH}(D) \oplus \mathrm{LCH}(M^{(\tau)})$ to encode only fresh per-turn masks).
- **Deterministic $O(|S|)$ Support Splitting (`splitView_support_valid`):** Given a subterm's nibble-path support `S : SupportSet`, `restrictView S Δ` and `complementView S Δ` short-circuit untouched subtrees (`S = []`) in **$O(1)$** without traversing `Δ`, decomposing open `DeLaM` and `AuroraLithium` frames deterministically in $O(|S|)$ with **zero usage-vector search**.

---

## 4. Polarized `System D` Shifts, `bridgeCut`, & Three Folds (`Aurora/Core/Syntax.lean`)

Deciding whether an intermediate computation materializes a committed trace cell, pulls a verifier functional backwards virtually, or shares an ANF wire is the primary prover/verifier trade-off. Following Downen & Ariola's **System D** (LMCS 2020) and Hăvărneanu's `CAL` involution (`SysDPolarity.calDual` in [`Aurora/Core/ModesAndGrades.lean`](../Aurora/Core/ModesAndGrades.lean)), `Aurora/Core/Syntax.lean` internalizes these choices directly inside the multi-sorted `L ⇄ K` normal form:

| Polarized Form in `Aurora/Core/Syntax.lean` | Discipline | Native Execution Reading (C / sBPF / EVM / RTL) | Proof-Machine Reading (`FoldCore` / `Aff_M(Cell)`) |
|---|---|---|---|
| **1. `shiftCommit` (`↓⁺` / `let_cell`)** | Positive CBV (`+`) | Evaluates eagerly into an unboxed register or stack slot. | **Commits a wire/cell in phase $p$**, resetting algebraic degree to `1`. |
| **2. `shiftPullback` / `pullCoterm` (`↑⁻` / `let_virt`)** | Negative CBN (`-`) | Inlines or fuses demand transformation into consumer. | **`0` committed cells!** Pulls verifier coterm $\alpha \mapsto W^\top\alpha$ or affine combination backwards while tracking exact degree growth & `RBR` error. |
| **3. `letVal` (`↓_need` / `let_share`)** | Shared CBNeed (`∧`) | Evaluates at most once and shares register across uses. | **`gs`-monoidal shared DAG node** (`letVal_commute_disjoint`); dynamic/recursive `↓_need` lowers via `ClairvoyantBook` (1-bit `needs` advice or `PointerLink` `MemoTable`, `0` mutable thunks). |
| **4. `join` / `gammaMux` (`↑_coneed`)** | Control Join (`∨`) | Zero-closure basic-block jump label (`jpDecl` / `JUMPDEST`). | Guarded multiplexer (`gammaMux`) without duplicating continuation sub-DAGs. |
| **5. `coCut` / `parkCut` / `fillCut` ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)** | Subtractive Half-Cut | Parks first-order SSA frame in `SoonSlot(idx, gen)` (`PendingCut`). | Asynchronous `CoReceipt` half-turn awaiting counterparty coterm fill. |
| **6. `bridgeCut` (`{0,1}^w` Cross-Regime)** | Multi-Sorted Bridge | Zero-copy `BitVec w` / limb handoff across native sorts. | **Straight-line bit-witness handoff** (`bridgeCut_shared_bits_sound`) via Slot-First `BitZ` v4 `MappedSumcheck` & Frigo–Shelat dual-basis projections (`0` inner Merkle trees, `0` rewinding). |

Every multi-sorted `L ⇄ K` normal-form term supports **three exact folds** without maintaining parallel IR twins:
1. **`evalSem`**: total operational transition `StepOutcome × StepObs`, syntactically computing constant-time/capability safety (`isDoitSafe`, `specCapSafe`), active-arm `gammaMux`, duplicate-free snapshot `parCommit`, and byte-width-accurate `memLoad`;
2. **`costDynamicWcet`**: worst-case dynamic execution cost (`gammaMux = max`);
3. **`costStaticCircuit`**: static circuit cost counting committed cells, algebraic degree, and lookup ports (`gammaMux = sum`).

---

## 5. Judgment-Enforced `(fip, phase, sec)` & Domain Coeffects $\mathcal{R}$

Every `L ⇄ K` typing derivation in `Aurora/Core/Syntax.lean` enforces the triple **`(fip : FIPGrade, phase : Nat, sec : SecrecyLabel)`** alongside domain coeffects $\mathcal{R}$:

1. **Runtime `FIPGrade` Discipline (`fip ≠ .zero` on live steps):** Statically forbids erased contemplative variables from influencing runtime branches, memory stores, or register writes.
2. **Fiat–Shamir `phase : Nat` Monotonicity:** Prevents Phase-$(p+1)$ challenge squeezes from commuting ahead of Phase-$p$ commitments—eliminating premature-challenge forgeries (`PointerLinkSound.rust_order_attack`) by construction in the type checker.
3. **Secrecy Non-Interference (`Pub ⊑ Hid`, `secrecy_noninterference_pub`):** Forbids `Hid` witness values from flowing into unblinded public transcripts unless discharged across a verified external hiding boundary (`SealC` 2-eq product check + `OpeningShipped` single-codeword `UniformPlan` shift + char-2 Hilbert-90 1-square mask).
4. **Norm, Tropical FHE Noise, & `SealC` Blinding Budgets:** Extensible coeffects track Euclidean/$\ell_\infty$ bounds across off-chain static-weight / FHE $\mathcal{A}_{\mathrm{Cyclo}}$ rings (`< q/2` wraparound guard), tropical RNS noise levels (`(ℕ, max, +)` across `vCKKS` LoRA adapters), and exact `(sends, products)` blinding budgets for `SealC` + `OpeningShipped`.

---

## 6. Generation-Counted Linear IO & Async Buffer Leases

From `dragons-net` (`DN.Dataplane.Io.Lifecycle`) and Aurora's `seL4-RT` `SoonSlot` kernel (`Aurora/OS/Kernel.lean`):

- Reusable integer slot indices alone suffer stale-completion collisions when Connection A cancels, Connection B reuses the slot, and A's late completion arrives.
- Submitting async cancellation (`IORING_OP_ASYNC_CANCEL` or timeout) **does not return DMA buffer ownership**: the NIC/kernel retains write access until the terminal completion (`-ECANCELED` or final `CQE` + `IORING_CQE_F_NOTIF` on zero-copy sends) is reaped.

Aurora types every shared-memory IO buffer and async reply slot using `FIPGrade.linExact` + `ExclKind.inFlightLease` monotonic generations:
1. **`GenToken(Idx, Gen)` (`gen < 2^62`, spent generations retired forever):** Lending `uniq Buf[i]` to DMA/peer flight consumes `uniq Buf[i]` and mints a `linExact` `InFlightLease(i, g)` in `Δ`;
2. **Cancel never releases (`cancel_never_releases`):** `requestCancel : InFlightLease(i, g) ⊸ CancelingLease(i, g)` transitions lease state *without* minting `uniq Buf[i]`; **only** `reapTerminal(cqe_final) : CancelingLease(i, g) ⊸ uniq Buf[i] ⊗ NextGen(i, g+1)` restores exclusive write ownership. Double-recycle and use-during-DMA are statically ill-typed in `L`.
