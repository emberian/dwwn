# 02 — SkewRig In-Place Memory, Bunched `Γ = Umem` Contexts, Polarized Sharing Shifts, and Linear Leases

**Scope.** Grades constrain legal uses, views describe separable resources and a one-word arena models allocation. Compiler refinement must relate all three to physical memory.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & NbE](03-staging-nbe-and-supercompile.md) · [Proof Machine: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Semantic OS: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Archaeology 02 — FIP & Bunched Contexts](../archaeology/02-displayed-self-fip-functorial-mixins.md) · [Archaeology 05 — Clairvoyant Need](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. Why Standard `{0, 1, ω}` QTT Cannot Eliminate the Runtime

In Atkey–McBride Quantitative Type Theory (`{0, 1, ω}`), grade `1` means *consume once in the future* (linearity). Standard QTT permits dereliction (`SubGrade .one .omega`), allowing an aliased shared value (`ω`) to flow into a `1`-graded parameter.
- For **read-only borrowing** (lending an immutable slice for a single pass), `ω ⟶ lin` is sound.
- For **in-place memory reuse**, an aliased shared cell cannot safely be overwritten. Every other reader would observe the change.
- For **unforgeable protocol obligations** (an `InFlightLease` DMA handle, a `SoonSlot` reply port, or a linear `1`-shot `Resumption` holding exclusive state), *both* `ω ⟶ 1` dereliction and weakening (`1 ⟶ 0`) must be forbidden so shared data can never forge or drop a linear obligation.

Lean 4's default runtime handles aliasing dynamically by placing a reference-count header on every heap object (`lean_is_exclusive`). Eliminating that dynamic RC header across general algebraic data structures requires tracking uniqueness, borrowable linearity, and non-derelictable exact-once obligations statically in the type system.

---

## 2. The Six-Point Non-Associative `SkewRig` Algebra ([`Aurora/Core/ModesAndGrades.lean`](../Aurora/Core/ModesAndGrades.lean))

The six constructors of `FIPGrade` are

$$\mathsf{FIPGrade} \;::=\; \mathsf{zero} \;\mid\; \mathsf{uniq} \;\mid\; \mathsf{lin} \;\mid\; \mathsf{linExact} \;\mid\; \mathsf{omega} \;\mid\; \mathsf{bot}$$

### 2.1 The Subtyping Diamond & Opposite Coercions Around Sharing

Under `SubFIP demand supply` ("a binding supplied at `supply` legally satisfies `demand`"), `uniq` sits at the top of a diamond over `{omega, linExact}`, both of which supply borrow-capable `lin`:

```
                     uniq   (exclusive supply)
                    ╱    ╲
            freeze ╱      ╲  exact obligation
                  ▼        ▼
               omega      linExact   (lin_!: non-derelictable, non-droppable exact-once)
                │   ╲    ╱
           drop │    ╲  ╱  single read
                ▼     ▼▼
              zero    lin            (single read-only borrow; two lin reads sum to omega)
```

- **`uniq`** supplies exclusive demand, borrowing, freezing or exact use. `SubFIP .omega .uniq` permits freezing. The implementation owes pointer uniqueness and any zero-copy guarantee.
- **`linExact` (`lin_!` — non-derelictable exact-once obligation):** Classifies `InFlightLease`, `SoonSlot`, `PadSlot`, and exclusive `1`-shot `Resumption`s. Can neither be silently dropped (`¬ SubFIP .zero .linExact`), duplicated (`¬ SubFIP .omega .linExact`), nor forged from shared `omega` (`¬ SubFIP .linExact .omega`, `linExact_neither_droppable_nor_duplicable`).
- **`omega` (shared immutable):** Freely duplicable (`omega + omega = omega`), droppable (`SubFIP .zero .omega`), and derelictable into a single read-only borrow (`SubFIP .lin .omega`).
- **`lin` (borrow-capable single read):** Satisfied by `uniq`, `linExact`, or `omega`; two sequential `lin` borrows on the same variable combine into `omega` (`lin + lin = omega`).
- **`zero`** erases a field in the word interpretation described below.
- **The Closure Lock & Strict Non-Associativity (`closure_lock`, `exact_closure_lock`, `mul_not_assoc`):**
  Scaling a captured variable of grade $r$ by a closure or resumption of grade $q$ satisfies skew-associativity $(q \cdot r) \cdot s \le_{\text{skew}} q \cdot (r \cdot s)$ (`mul_skew_assoc`), while failing strict associativity at $(\omega, \mathsf{uniq}, \omega)$:
  $$(\omega \cdot \mathsf{uniq}) \cdot \omega = \bot \;\neq\; \omega = \omega \cdot (\mathsf{uniq} \cdot \omega), \qquad \omega \cdot \mathsf{linExact} = \bot$$
  More precisely, `closure_lock` and `exact_closure_lock` say that scaling `uniq` or `linExact` by q yields `bot` iff q is `omega` or `bot`. A many-shot closure therefore cannot capture either resource directly.

---

## 3. Zipper Derivatives, Sized Reuse Credits, & `SpaceBank` Watermarks ([`Aurora/Core/GIDesc.lean`](../Aurora/Core/GIDesc.lean))

**Erasure.** `Orn₀.words_forget` preserves the abstract `RWord` sequence after reindexing. For a description ornament and a supplied layout with field codecs, `MuGIDesc.encodeFlatWords_forgetOrn₀_eq` also preserves the entire flat `Array UInt64` under the pulled layout. ABI byte order, padding and pointer representation still need a target refinement.

**One-word reuse.** In [ZeroGcC99Wasm](../Aurora/Target/ZeroGcC99Wasm.lean), live offsets and free credits partition the range below `used`. `double_free_and_unallocated_free_rejected` rules out freeing offset 0 from `initUnboxedArena 1` and freeing any slot twice in succession. `allocUniqSlot_fresh_disjoint_and_frame` gives freshness, readback and preservation of old live cells on success. `arena_zero_gc_invariant` reuses the head credit without raising the watermark.

**Derivative frames.** [`deriv_frame_physical_words_eq`](../Aurora/Core/GIDesc/Derivative.lean) counts a degree word, child pointers and the serialized tag and payload using the supplied layout. Focusing on one child removes one pointer. Adding the return pointer makes the closed frame exactly as wide as the original cell in words.

**Flat traversal.** [CreditZipper](../Aurora/Core/GIDesc/CreditZipper.lean) uses `CreditStore = Array UInt64`. `Credit.reuse_spec` requires an in-bounds credit and a `Fin k` index, preserves size and frames words outside the credit. `zipper_traverse_fip_total_and_zero_alloc` assumes `StoreTyped` with a bounded, duplicate-free footprint. With fuel three times the slab size, traversal returns the postorder specification’s accumulator and restores the original slab. Every prefix preserves slab size and outside words.

The slab model separates shared and scratch handles at 2³¹. Freezing preserves words and cursor, and reset retains the words with cursor zero. Establishing target byte layout, compiler-level reuse, absence of runtime copying and peak stack and heap bounds for generated code remains open.

---

## 3.5 Two-Zone `(Φ ; Δ)` Contexts, 3-Index `SplitView`, & `Codeword-IS-Storage` ([`Aurora/Core/BunchedUmem.lean`](../Aurora/Core/BunchedUmem.lean))

Flat usage vectors expose three obstacles.
1. A global `NoBor Γ` condition blocked destructive `reuse` across *every* register whenever a single read-only borrow was active anywhere in scope;
2. Flat context addition (`ω = ω+0 = 0+ω = ω+ω = lin+lin`) branched $4^{|\Gamma|}$ ways during higher-order pattern unification on open linear code (`?f x₁ x₂ ≡ e`).
3. Functional 1-index context splitting (`split : Ctx → Ctx × Ctx`) creates `Eq.rec` cast cascades across associativity and commutativity proofs.

[BunchedUmem](../Aurora/Core/BunchedUmem.lean) expresses a split relationally. `SplitView Δ l r` means `viewOp l r = some Δ`. All three indices remain visible to subsequent proofs.

- **Persistent `;`-Zone `Φ` (`pcmCore Φ = Φ`, `hasExcl Φ = false`):** Holds `zero`-graded compile-time witnesses (proof-relevant in `Type`, 0-word erased at runtime), `ω` frozen DAGs/scalars, multi-shot `!Resumption`s, and `.roSensory` KeyKOS `Sensory` mounts (`roSensory_idempotent`). Broadcasts across subterms without splitting.
- **Spatial `*`-Bunch `Δ` (`exclLeaf_self_disjoint`):** A 16-ary (`Nib := Fin 16`) guarded capability tree over `.hole` (`emp_*`), `.roSensory`, `.exclLeaf` (`anchoredCell`, `rwTwistPage`, `soonSlot`, `inFlightLease`, `reuseCredit`), and `.capNode(guardBits, guardLen, bank, slots)` merged in a **single short-circuiting pass** via `traverseFin` (`viewOp_comm`, `viewOp_assoc`). Touching a small footprint $\Delta$ requires **`0` global RAM sort over untouched ambient $\Phi$**.
- **Storage design.** Sharing read-only codeword pages between storage, availability and commitments requires agreement on encoding and root construction.
- **Support.** `splitView_support_valid` proves recombination of the restriction and complement for a supplied support. Finding that support, solving open patterns and bounding traversal work are separate problems.

---

## 4. Polarized `System D` Shifts, `bridgeCut`, & Three Folds (`Aurora/Core/Syntax.lean`)

The table gives intended execution strategies. Target theorems cover the [supported projections](../proof-machine/04-receivers-recursion-and-chains.md).

| Polarized Form in `Aurora/Core/Syntax.lean` | Discipline | Native Execution Reading (C / sBPF / EVM / RTL) | Proof-Machine Reading (`FoldCore` / `Aff_M(Cell)`) |
|---|---|---|---|
| **1. `shiftCommit` (`↓⁺` / `let_cell`)** | Positive CBV (`+`) | Evaluates eagerly into an unboxed register or stack slot. | **Commits a wire/cell in phase $p$**, resetting algebraic degree to `1`. |
| **2. `virtPullbackLin`** | Negative demand | Fuse into a consumer | The forced linear case in [§4.1 of the core chapter](01-polarized-adjoint-core.md) commits no cells. |
| **3. `letNeed`** | Sharing | Reuse a register | Share a computed value across reads. |
| **4. `join` / `gammaMux` (`↑_coneed`)** | Control Join (`∨`) | Zero-closure basic-block jump label (`jpDecl` / `JUMPDEST`). | Guarded multiplexer (`gammaMux`) without duplicating continuation sub-DAGs. |
| **5. `coCut` / `parkCut` / `fillCut` ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)** | Subtractive Half-Cut | Parks first-order SSA frame in `SoonSlot(idx, gen)` (`PendingCut`). | Asynchronous `CoReceipt` half-turn awaiting counterparty coterm fill. |
| **6. `bridgeCut`** | Multi-sorted bridge | Pass one bit vector to two regimes | `bridgeCut_shared_bits_sound` identifies both embeddings for the literal bridge. |

The core tracks three different observations.
1. `evalSem` returns a result or trap and the executed observations.
2. **`costDynamicWcet`**: worst-case dynamic execution cost (`gammaMux = max`);
3. **`costStaticCircuit`**: static circuit cost counting committed cells, algebraic degree, and lookup ports (`gammaMux = sum`).

---

## 5. Grades, phases and secrecy

The [public interface](../Aurora/Core/Syntax.lean) checks `exactBindings` and `isIfcSafe` on a typed term. A grade specifies permitted use. Exactness requires the read on each complete path, while information flow constrains control, stores and commitments. `evalPublic?_noninterference` fixes the initial machine state and varies publicly agreeing environments. Establishing that future challenges cannot change earlier messages additionally requires a prefix argument. Arithmetic norms, noise and blinding budgets need domain-specific evidence.

---

## 6. Generation-Counted Linear IO & Async Buffer Leases

From `dragons-net` (`DN.Dataplane.Io.Lifecycle`) and Aurora's `seL4-RT` `SoonSlot` kernel (`Aurora/OS/Kernel.lean`):

- Reusable integer slot indices alone suffer stale-completion collisions when Connection A cancels, Connection B reuses the slot, and A's late completion arrives.
- Submitting async cancellation (`IORING_OP_ASYNC_CANCEL` or timeout) **does not return DMA buffer ownership**: the NIC/kernel retains write access until the terminal completion (`-ECANCELED` or final `CQE` + `IORING_CQE_F_NOTIF` on zero-copy sends) is reaped.

[Generational leases](../Aurora/Core/BunchedUmem/SupportAndLease.lean) distinguish immediate software release from a pending hardware drain. `genLeaseSlot_cancel_never_releases` requires `needsDrainFence = true` and successful cancellation. `genLeaseSlot_reap_advances_gen_strictly` advances a matching generation on successful reap. The model uses `Nat`. A fixed-width implementation still needs wraparound or retirement rules.
