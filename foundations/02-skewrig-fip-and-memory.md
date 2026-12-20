# 02 — SkewRig In-Place Memory, Bunched `Γ = Umem` Contexts, Four Sharing Shifts, and Linear Leases

**Position in stack:** Substructural resource, bunched spatial-context, evaluation-strategy, and memory layer (`L1a`). Explains how `L` and `K` compile simultaneously to zero-allocation C/sBPF/EVM/RTL code **and** exact-cost arithmetic/boolean circuits without runtime reference counting, garbage collection, or `DeLaM` usage-vector search.  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & NbE](03-staging-nbe-and-supercompile.md) · [Proof Machine: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Semantic OS: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 02 — FIP & Bunched Contexts](../archaeology/02-displayed-self-fip-functorial-mixins.md) · [Archaeology 05 — Clairvoyant Need](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)

---

## 1. Why Standard `{0, 1, ω}` QTT Cannot Eliminate the Runtime

In Atkey–McBride Quantitative Type Theory (`{0, 1, ω}`), grade `1` means *consume once in the future* (linearity). Standard QTT permits dereliction (`SubGrade .one .omega`), allowing an aliased shared value (`ω`) to flow into a `1`-graded parameter.
- For **accounting** (burning a shielded note or spending a `TabAllowance` slice), `1` is right.
- For **in-place memory reuse** (overwriting a consumed AST/arena cell or mutating a scene-graph/buffer without checking a reference count at runtime), dereliction is **unsound** (`DisplayedSelf.FIP.SkewRig.aliasing_corrupts_naive_linear_overwrite`): overwriting a cell passed from an `ω` alias silently corrupts every other reader!

Lean 4's runtime solves this dynamically by putting a reference-count header on every heap object (`lean_is_exclusive`). That dynamic RC header is precisely why compiled Lean requires a C runtime unless restricted to raw `UInt64` scalars (`lean-c-link`'s `runtime_free` subset).

---

## 2. The `SkewRig` Algebra (`DisplayedSelf.FIP.SkewRig`)

`dwwn` adopts `displayed-self`'s 5-element skew-semiring `FIPGrade` directly in mode $L$:

$$\mathsf{FIPGrade} \;::=\; \mathsf{zero} \;\mid\; \mathsf{uniq} \;\mid\; \mathsf{lin} \;\mid\; \mathsf{omega} \;\mid\; \mathsf{bot}$$

### 2.1 Opposite Coercion Directions Around Sharing

Uniqueness and linearity sit on **opposite sides** of sharing (`SubFIP demand supply`):

$$\mathsf{lin} \;\sqsubseteq\; \mathsf{omega} \;\sqsubseteq\; \mathsf{uniq}, \qquad \mathsf{zero} \;\sqsubseteq\; \mathsf{omega}, \qquad \mathsf{zero} \;\sqsubseteq\; \mathsf{uniq}$$

- **`uniq` (past guarantee — sole pointer):** No alias exists anywhere. May be **destructively overwritten in place** (`reuse`), **frozen** into immutable shared data at zero copy cost (`uniq ⟶ omega`), or **lent** as a read-only borrow (`uniq ⟶ lin`). Nothing can ever coerce *back* into `uniq`.
- **`omega` (shared immutable):** May be duplicated (`omega + omega = omega`), erased (`zero ⊑ omega`), or **derelicted** into a single read-only use (`omega ⟶ lin`).
- **`lin` (future restriction — use once):** Covers both read-only borrows of `uniq` cells and single-use linear protocol tokens (where `uniq` vs `lin` distinguishes mutable physical memory from unforgeable linear capabilities/resumptions; protocol tokens that forbid `omega ⟶ lin` dereliction carry a non-derelictable linear modality `!_0` or positive affine polarity).
- **`zero` (contemplative / compile-time erased):** Occupies **zero physical words** (`GIDesc.Orn₀.runtimeArity_eq`) and provably cannot influence runtime control flow or heap stores (`zero_ghost_noninterference`).
- **The Closure Lock (`omega · uniq = bot`):** Scaling a captured variable of grade $r$ by a closure of grade $q$ satisfies:
  $$\mathsf{omega} \cdot \mathsf{uniq} = \mathsf{bot}, \qquad (\mathsf{omega} \cdot \mathsf{uniq}) \cdot \mathsf{omega} = \mathsf{bot} < \mathsf{omega} = \mathsf{omega} \cdot (\mathsf{uniq} \cdot \mathsf{omega})$$
  Multiplication is strictly **skew-associative** (`(q · r) · s ≤ q · (r · s)`): a multi-shot closure (`omega`) is statically forbidden from capturing a `uniq` cell, whereas a 1-shot linear continuation/resumption (`lin` or `uniq`) safely threads `uniq` ownership!

---

## 3. Zipper Derivatives & Sized Reuse Credits (`GIDesc` + `CreditStore`)

From `DisplayedSelf.FIP.{GIDesc, DerivativeFIP, CreditStore, Compile}`:

1. **Zero-Cost Indexed Ornaments:** Adding `zero`-graded length, bounds, or invariant proofs to a polynomial description (`Vec A n` ornamenting `List A`, or `BoundedSlice w` ornamenting a flat buffer) is the **identity on physical heap layout** (`vec_repr_forget_list`).
2. **Exact-Width Derivative Zippers:** For every graded indexed datatype description $D$, its symbolic derivative $\partial D$ classifies one-hole traversal contexts, and **every zipper frame (one-hole context + parent pointer) has the exact physical word arity of the constructor it suspends** (`zipGIDesc_frame_arity`). Consequently, descending and ascending arbitrary trees (ASTs, `Umem` radix nodes, `Grove` editors, Merkle paths) mutates pointers **in place with zero heap allocation and zero call-stack growth** (`tree_zipper_fip_total`).
3. **Sized Reuse Credits (`◊ k`) & Mode-`0` Credit Irrelevance (`Conv₀`):** Matching a `uniq` constructor of physical width $k$ words writes `.free k` and yields a linear reuse credit `◊ k` alongside its fields; `reuse` overwrites that slot with a $k$-word constructor *of any datatype* (`fip_store_conservation`—zero `alloc` or `free` instructions in physical `step`!). At contemplative mode `0`, `Conv₀.credit_eta` equates all size-$k$ credits to `★ k`, keeping logical equations invariant across in-place reuse. Static arena and stack high-water marks are exact compile-time integers—closing `dragons-net` Seam 8 (`max_depth` stack bound) and enabling runtime-free C99/machine codegen for arbitrary algebraic datatypes!

---

## 3.5 Two-Zone Bunched Guarded-Radix Contexts (`Γ = (Φ ; Δ)`)

Flat QTT usage vectors (`Ψ ; γ ⊢ e : τ`) hit two severe walls in `DisplayedSelf` and `DeLaM` ([Archaeology 02 §4](../archaeology/02-displayed-self-fip-functorial-mixins.md)):
1. `CreditStore`'s global `NoBor Γ` blocked destructive `dmatch`/`reuse` across *every* register whenever a single read-only borrow was active;
2. Under `SkewRig`, `omega = ω+0 = 0+ω = ω+ω = lin+lin` induced $4^{|\Gamma|}$ non-deterministic context splits, stalling `DeLaM` pattern unification on open `L` code $\square(\Gamma \vdash_L \tau)$.

`AuroraCore` fuses `SkewRig` and `UmemPcm` into **one two-zone bunched guarded-radix context** $\Gamma = (\Phi \mathbin{;} \Delta)$ over hash-erased `UmemView` (`emp_* = .hole`, refined at commitment/circuit time to 48-byte `blind(h : Digest48)` siblings via `ReanchoredFPU`):

- **Persistent `;`-Zone `Φ` (`core(Φ) = Φ`):** Holds grade-`0` ghosts (proof-relevant at compile/superoptimization time, 0-bit erased at runtime!), `ω` frozen DAGs/scalars/`!Resumption`s, and `@p ↦ roShoutPage(2^k, H_sub)` KeyKOS `Sensory` mounts. Broadcasts identically without splitting.
- **Spatial `*`-Bunch `Δ` (`viewOp x x = none`):** Holds `uniq` registers/cells/`◊ k` credits, bunch-localized `loan(x, τ, b :^lin View(τ))` borrows (so `NoBor(Δ₂)` permits destructive `dmatch`/`reuse`/`writeTwist` on disjoint `Δ₂` in parallel with borrows on `Δ₁`!), non-derelictable exact-once `lin_!` protocol obligations (`InFlightLease`, `SoonSlot`, `PadSlot`, 1-shot `Resumption`), atomic `DataLeaf`s (`rwTwistPage`), and 16-ary fixed-guard `capNode(p, guard, bank, {d ↦ C_d})` views composing **100% nibble-wise** across `*`.
- **Unified Closure Lock & $O(|e|)$ Search-Free `DeLaM` Splitting:** Requiring $\Delta_{\text{cap}} \equiv \mathsf{emp}_\ast$ on `ω`-closures/`!Resumption`s unifies `SkewRig.closure_lock` ($\omega \cdot \mathsf{uniq} = \bot$) with `UmemPcm.pcmCore_eq_self_iff_no_exclusive`. Because all grade transitions (`freeze`, `let_borrow`, `Var-Φ`) are explicit AST nodes, every spatial leaf in `Δ` has exact multiplicity `1`: spatial support $\mathsf{supp}_\ast(e)$ is exact disjoint union ($\uplus$), and `UmemView` projection $\pi_S(\Delta)$ decomposes open `DeLaM` bunches deterministically in $O(|e|)$ with **zero usage-vector search**!

---

## 4. Downen–Ariola's Four Polarity/Sharing Shifts: Solving the Circuit Sharing & Cut Problem

The December 2026 metatheoretic review (`§4.4`, `§6.1`, `§7 Q10 & Q19`) identified a central puzzle in proof-system compilation:
- Tree folds (`WType` / `Theory.Signature`) lose DAG sharing: a value used twice is duplicated, destroying cell-count cost invariance.
- Furthermore, in circuit lowering (`WordAndCo` vs `ArxCo`, GKR vs committed trace), **deciding whether an intermediate expression is a committed cell or a zero-cost virtual wire is the #1 performance dial**, yet standard type systems treat `let x = e1 in e2` uniformly!

Downen & Ariola's **System D** (*Compiling with Classical Connectives*, LMCS 2020) resolves both inside our polarized `L ⇄ K` layer via **four shifts** across four evaluation disciplines (`+` strict value, `-` lazy name, `∧` shared call-by-need, `∨` shared control join-point):

| Shift / Binder Form in `L ⇄ K` | Evaluation Discipline | Native Code Reading (C / sBPF / EVM / RTL) | Proof-Machine / Circuit Reading (`Aff_M(Cell)`) |
|---|---|---|---|
| **1. Strict Positive Cell (`↓⁺` / `let_cell x = e in ...`)** | Call-by-value (`+`) | Evaluates `e` eagerly into an unboxed register or stack slot `x`. | **Commits `x` to a table cell** (`1` committed word/bit-run), resetting polynomial degree to `1`! |
| **2. Virtual Negative Demand (`↑⁻` / `let_virt x = e in ...`)** | Call-by-name (`-`) | Inlines/recomputes expression `e` at demand sites (or fuses into consumer). | **Zero committed bits!** Propagates symbolic `Aff_M(Cell)` form (e.g. `WordLin` XOR/shift or GKR virtual polynomial), trading 0 commitment bits for sumcheck degree/fan-in. |
| **3. Memoized Shared Wire (`↓_need` / `let_share x = e in ...`)** | Call-by-need (`∧`) | Evaluates `e` at most once on first live demand and shares the computed register across all uses. | **Explicit DAG node (hash-consed / ANF slot)!** Cost fold visits `x` **once** (preserving exact DAG sharing without tree blowup), and the commit-cut optimizer may choose `↓⁺` or `↑⁻` per shared node! |
| **4. Control Join-Point (`↑_coneed` / `join j(x) = c1 in c2`)** | Call-by-coneed (`∨`, dual of need!) | Compiles directly to a zero-closure basic-block **join label / static jump** (`jpDecl`/`jmp` in LCNF, sBPF branch target, EVM `JUMPDEST`)! | Compiles to a **guarded mux / `ReaderT Mask` merge** (`SemDsl.muxW` / RVSDG $\gamma$-node) without duplicating the continuation `c1`! |

Look at what falls out of making those four shifts explicit in the core syntax:
1. **`WordAndCo` and `ArxCo` become two shift annotations on the *same* `L` program:** Marking intermediate `xor`/`rot` ops `↑⁻` (virtual affine forms) and nonlinear carries/ANDs `↓⁺` yields `Arx.Rel`; marking every row output `↓⁺` yields `WordSystem`!
2. **Changing a `↑⁻ ↔ ↓⁺` cut is a local verified equivalence rule** in `System D` (valid whenever the underlying operation is total/pure, changing *only* the `BackendCost` ledger: `-64 committed bits, +1 sumcheck degree`), so AI autoresearch can optimize commit cuts algebraically!
3. **Cost readings are exact — and dynamic/recursive `↓_need` lowers with ZERO mutable `Twist` thunks (`ClairvoyantBook`):** Static `↓_need` and `↑_coneed` represent DAG value-sharing and CFG join-sharing as first-class stoup binders (`CostWithin 1`). When `↓_need` sits across data-dependent branches or recursive/open-self knots (`Obend.Equiv.Demand` Xia wave approximants, [Archaeology 05 §2](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)), `ClairvoyantBook.clairvoyantMemo_sound` lowers it with **zero mutable heap thunks**: each conditional lazy binding takes **1 prover `needs` advice bit** ($1 \mapsto \downarrow^+$ committed once; $0 \mapsto \mathsf{Skip}$ with `0` committed cells for the dead RHS and a poison sentinel refusing live reads), while recursive memoized calls lower to a read-only sorted `(fnId, argVal, resVal, rank < callerRank)` `MemoTable` discharged by `PointerLink`!

---

## 5. Coeffect Grades $\mathcal{R}$ on Mode $L$: Norm, FHE Noise, Secrecy, and Pad Slots

Alongside `FIPGrade` (memory aliasing), mode $L[\Sigma_{\text{alg}}, \mathcal{R}]$ carries an extensible ordered monoid/rig $\mathcal{R}$ of **domain coeffects** catching the exact bugs our December audits uncovered:

1. **Secrecy / Disclosure Lattice (`Pub ⊑ Hid`):**
   - Prevents the December 2026 linear-projection disclosure bug (feeding secret `CuckooRbe` note keys into unblinded `LatticeFold` linear projections): an unblinded verifier/folder only accepts `Pub`-graded witnesses unless wrapped in a `Hid` mode handler (`UniformBinPcs`, `LatticeFoldZk`, or `WhirZk`).
2. **Integer / Euclidean Lattice Norm Grade (`‖v‖_∞ ≤ B`, `‖v‖_2^2 ≤ B_2`):**
   - Tracks exact additive and challenge-multiplied norm bounds (`B_out = B_1 + ||c||_op · B_2` across parametric $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$ folders and `2 · f_i · τ_i < q` in `FastBoolSumcheck`), statically refusing a fold step whose accumulated norm reaches `q / 2` (wraparound falsifier!).
3. **Tropical FHE Noise Grade (`ν ∈ (ℕ, max, +)`):**
   - Tracks RNS level and noise bits across rank-scaled $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$ RNS Matrix-FHE (`ModDown` rescaling and `ct × ct` rank-$r$ LoRA products), guaranteeing decryption margin before `relinearize_extract`.
4. **VEIL Hiding Transcript Budget (`HiddenShape = (sends, products)`):**
   - Computed automatically by summing `(k, 0)` on `recv(k)` and `(0, 1)` on `Hid × Hid` `mul`—eliminating all twelve manual `matches_hidden_shape` implementations in `dsig-slab`.

---

## 6. Generation-Counted Linear IO & Async Buffer Leases

From `dragons-net` (`DN.Dataplane.Io.Lifecycle`, `reviews/README.md`) and our Dec 14 `seL4-RT` `SoonSlot` redesign:

- Reusable integer indices alone (an `io_uring` buffer slot, an `sDDF` DMA ring descriptor, or an async `Soonvar` callback slot) suffer stale-completion collisions when Connection A cancels/closes, Connection B reuses the slot, and A's late kernel/network completion arrives.
- Worse, submitting async cancellation (`IORING_OP_ASYNC_CANCEL` or timeout request) **does not return ownership of the DMA buffer**: the kernel/NIC still holds write authority until the terminal completion (`-ECANCELED` or final `CQE` without `IORING_CQE_F_MORE`, plus `IORING_CQE_F_NOTIF` on zero-copy sends) is reaped!

In `dwwn`, every shared-memory IO buffer and async reply slot is typed in $L \leftrightarrows K$ using `SkewRig` + monotonic generation refinement:
1. **`GenToken(Idx, Gen)` (`gen < 2^62`, spent slots retired forever):** Splitting a `uniq` buffer into a kernel/peer flight lease consumes `uniq Buf[i]` and produces a linear `InFlightLease(i, g)` held by the reactor;
2. **No release on cancel:** `requestCancel : InFlightLease(i, g) ⊸ CancelingLease(i, g)` transitions state *without* minting `uniq Buf[i]`; **only** `reapTerminal(cqe_final) : CancelingLease(i, g) ⊸ uniq Buf[i] ⊗ NextGen(i, g+1)` restores `uniq` write access! Double-recycle and use-during-DMA become ill-typed in $L$.
