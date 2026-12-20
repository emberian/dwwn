> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 02 — `displayed-self` Archaeology II: `SkewRig` FIP Memory, the Functorial Dilemma, Mixin Telescopes, and Bunched `Umem` Contexts

**Position in stack:** Primary-source technical audit of `DisplayedSelf.{FIP, Functorial, Mixin, Bridge}`, unmerged `DisplayedSelf.Core.Levitation*` worktrees, and `PanZk.Bushel.{PrefixUmem, UmemPcm}`, culminating in the unified bunched guarded-radix context discipline (`Γ = Umem`) for `AuroraCore` (`L0`–`L1`–`L4b`).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging, NbE & DeLaM](../foundations/03-staging-nbe-and-supercompile.md) · [Semantic OS 02: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md)

---

## 0. Audited Source Inventory

| Subsystem & Modules | Lines | Core Mechanized Artifacts |
|---|---:|---|
| **`DisplayedSelf/FIP/`** (`SkewRig`, `GIDesc`, `OrnamentHeap`, `DerivativeFIP`, `CreditStore`, `Compile`, `Conversion`, `Closure`, `Examples`) | 4,706 | 5-element `FIPGrade` skew-semiring; zero-cost indexed ornaments `Orn₀` & whole-heap identity `vec_repr_forget_list`; exact-width zipper frames (`frame_arity`); fixed-capacity store machine with `♢ k` reuse credits, `Conv₀` credit irrelevance, `closure_lock`, `fip_store_conservation`, and measure-decreasing `fip_total`. |
| **`DisplayedSelf/Functorial/`** (`Desc`, `IDesc`, `Coind`, `Derivative`, `Dilemma`, `IndRec`, `IndInd`) | 7,173 | Container `Mu D` & `IMu F`, projective-limit `Nu D`, constructive Awodey–Gambino–Sojakova equivalences (plain, indexed, IR, 4-sort II); `dupMu` diagonal; 3-way Functorial Function-Space Dilemma; Hurkens Tarski refutation & Hancock–McBride displayed-fiber small-IR reduction; 4-sort Kaposi–Kovács–Lafont intrinsic dependent calculus with `rfl` β-rules. |
| **Unmerged `Levitation` Branches** (`Core/Levitation{,Conv,Deriv,Self,Dup}.lean` on `feat/levitation-self` `793c51b` & `feat/levitation` `1f02bd9`) | 2,858 | Internal Chapman–Dagand–McBride–Morris levitation inside the unchanged 37-constructor core: `DescTerm`, `descCode`, `RawNode A`, `0`-mode `WfShape`, predicative `MuLev l d A` erasing to `RawNode A` by `rfl`, closed linear `derivCode : DescTerm ⊸ DescTerm`, `dupRawFn`, and self-reflection `DescTerm ⇄ MuLev 0 descCode 1`. |
| **`DisplayedSelf/Mixin/` + `Bridge.lean`** (`Telescope`, `TelescopeBridge`, `OpenSuite`, `PhaseModule`, `Bridge`) | 4,416 | Stratified graded dependent telescopes (`Tele`, `WellTypedObjIn`); transitive `fieldObligationCone` framing (`dependent_mixin_frame_layers_open`) & incremental checking; `compileMixinTerm` meta-to-object commuting square; Bracha–Cook linear `openSuiteTy`; translucent `WhereStatic` & first-class `DepMixin` (`selectDepMixin` on `HeapSemantics`). |
| **`PanZk/Bushel/`** (`PrefixUmem`, `UmemPcm`) | 3,511 | Prefix-orthogonality & atomic-page `Frameable` law; `UmemTree` PCM (`pcmOp`, `pcmLe` antisymmetry) & persistent `pcmCore` (`!` KeyKOS deep-`Sensory`); two-level `UmemView` (`eraseBlinds`) + `ReanchoredFPU` frame rule; `SaysAt` adjacent-slice combination (`SlicesAdjacent`); `PreservesFloorReserve` upgrade safety. |

---

## 1. `DisplayedSelf.FIP`: The `SkewRig` Algebra, Derivative Zippers, and Fixed-Capacity Credit Stores

### 1.1 The Five-Element `SkewRig` (`DisplayedSelf/FIP/SkewRig.lean`)

Standard `{0, 1, ω}` Quantitative Type Theory (`DisplayedSelf.Core.Grades`) treats `1` as future single-use linearity and licenses dereliction (`SubGrade .one .omega`). Under copying semantics, dereliction is sound; under destructive in-place overwrite, passing an aliased `ω` pointer to an overwriting `1`-consumer silently mutates every live alias (`aliasing_corrupts_naive_linear_overwrite`).

`DisplayedSelf.FIP.SkewRig` splits QTT's `1` into a past uniqueness guarantee (`uniq`) and a future read-only restriction (`lin`), forming the five-point carrier:

$$\mathsf{FIPGrade} \;::=\; \mathsf{zero} \;\mid\; \mathsf{uniq} \;\mid\; \mathsf{lin} \;\mid\; \mathsf{omega} \;\mid\; \mathsf{bot}$$

#### Exact Operations and Order

1. **Supply-to-Demand Subgrading (`SubFIP demand supply`)**:
   On non-error grades, `uniq` sits **above** `omega` while `lin` and `zero` sit **below** `omega` (`uniqueness_linearity_opposite`):
   $$\mathsf{lin} \sqsubseteq \mathsf{omega} \sqsubseteq \mathsf{uniq}, \qquad \mathsf{zero} \sqsubseteq \mathsf{omega}, \qquad \mathsf{zero} \sqsubseteq \mathsf{uniq}, \qquad \mathsf{bot} \sqsubseteq \mathsf{bot}$$
   - `uniq_freezes_to_omega` (`SubFIP .omega .uniq`): a unique cell freezes to shared immutable data at zero copy cost, irreversibly (`¬ SubFIP .uniq .omega`).
   - `uniq_lends_to_lin` (`SubFIP .lin .uniq`) and `omega_derelicts_to_lin` (`SubFIP .lin .omega`): both unique and shared supplies satisfy a single read-only demand (`sub_lin_iff`), whereas `lin` never upgrades to `omega` or `uniq`.
   - `zero_supplies_only_zero`: `SubFIP d .zero ↔ d = .zero`.
   - The converse demand order `SkewLe a b := (a = .bot) ∨ SubFIP b a` has `.bot` as bottom and satisfies `SkewLe a b ↔ ∀ s ≠ .bot, SubFIP a s → SubFIP b s` (`skewLe_iff_supplies`).

2. **Sequential Demand Addition (`add`) and Closure Scaling (`mul`)**:

   | `add` | `zero` | `uniq` | `lin` | `omega` | `bot` |
   |---|---|---|---|---|---|
   | **`zero`** | `zero` | `uniq` | `lin` | `omega` | `bot` |
   | **`uniq`** | `uniq` | `bot` | `bot` | `bot` | `bot` |
   | **`lin`** | `lin` | `bot` | `omega` | `omega` | `bot` |
   | **`omega`** | `omega` | `bot` | `omega` | `omega` | `bot` |
   | **`bot`** | `bot` | `bot` | `bot` | `bot` | `bot` |

   | `mul q r` | `r = zero` | `r = uniq` | `r = lin` | `r = omega` | `r = bot` |
   |---|---|---|---|---|---|
   | **`q = zero`** | `zero` | `zero` | `zero` | `zero` | `zero` |
   | **`q = uniq`** | `zero` | `uniq` | `lin` | `omega` | `bot` |
   | **`q = lin`** | `zero` | `uniq` | `lin` | `omega` | `bot` |
   | **`q = omega`** | `zero` | **`bot`** | `omega` | `omega` | `bot` |
   | **`q = bot`** | `zero` | `bot` | `bot` | `bot` | `bot` |

3. **Three Structural Subtleties Proved in `SkewRig.lean`**:
   - ** Erasure absorbs `bot` on both sides (`zero_mul`, `mul_zero`):** `mul .zero .bot = .zero` and `mul .bot .zero = .zero`—ill-moded runtime captures inside an erased ghost position vanish completely.
   - **Strict Skew-Associativity (`mul_skew_assoc`, `mul_not_assoc`):** Following Lorenzen–Gupta–Lindley (2026), re-associating left can only demand more (`SkewLe ((q · r) · s) (q · (r · s))`, with equality whenever `(q · r) · s ≠ .bot` by `mul_assoc_of_ne_bot`). At `(omega, uniq, omega)`:
     $$(\mathsf{omega} \cdot \mathsf{uniq}) \cdot \mathsf{omega} = \mathsf{bot} \;\prec\; \mathsf{omega} = \mathsf{omega} \cdot (\mathsf{uniq} \cdot \mathsf{omega})$$
     Freezing a unique capture *before* sharing the outer closure succeeds (`uniq · omega = omega`), whereas sharing a closure that still holds a `uniq` reference is rejected by `closure_lock` (`mul q .uniq = .bot ↔ q = .omega ∨ q = .bot`).
   - **Failure of Left Multiplicative Monotonicity (`mul_not_mono_left`):** Because the 5-element carrier conflates the *supply* axis (unique vs. aliased) with the *call-multiplicity* axis (once vs. many), `SkewLe .uniq .omega` holds as a supply coercion, yet `mul .uniq .uniq = .uniq` while `mul .omega .uniq = .bot`, so `¬ SkewLe (mul .uniq .uniq) (mul .omega .uniq)`. Right monotonicity `mul_mono_right` and both skew-distributivity laws (`left_skew_distrib`, `right_skew_distrib`) hold unconditionally.
   - **Forgetful Homomorphism (`forgetUniq : FIPGrade → Grade`):** Collapses `{uniq, lin} ↦ .one` (`forgetUniq_fibre_one`), preserving `0`, `1`, `add`, and `mul` wherever defined (`forgetUniq_hom`) and preserving order on `{zero, lin, omega}` (`sub_iff_subGrade_of_linear`), while losing the `uniq ⟶ omega` freeze edge (`forgetUniq_not_monotone_at_uniq`).

---

### 1.2 Graded Indexed Descriptions and Whole-Heap Ornament Erasure (`GIDesc.lean`, `OrnamentHeap.lean`)

`DisplayedSelf.FIP.GIDesc` models each constructor of an indexed inductive family over `I : Type u` as a dependent field telescope `GIBranch I Γ` in prefix context `Γ`:

```lean
inductive GIBranch (I : Type u) : Type u → Type (u + 1) where
  | done  {Γ : Type u} (out : Γ → I) : GIBranch I Γ
  | field {Γ : Type u} (q : FIPGrade) (A : Γ → Type u)
          (rest : GIBranch I ((γ : Γ) × A γ)) : GIBranch I Γ
  | recur {Γ : Type u} (idx : Γ → I) (rest : GIBranch I Γ) : GIBranch I Γ
```

- **Static Physical Width (`runtimeArity`):** Later field types `A γ`, child indices `idx γ`, and output index `out γ` may depend arbitrarily on both runtime and `zero`-graded earlier fields, but the constructor's tag structure cannot branch on values. Setting `fieldWords q := if q = .zero then 0 else 1`, `runtimeArity b` sums `fieldWords q` over `.field` nodes plus `1` per `.recur` child. For every layer value `l : Interp X b γ`, its extracted physical payload list satisfies `(words b γ l).length = runtimeArity b` (`words_length`).
- **Zero-Graded Ornaments (`Orn₀ e π b' b` and `DescOrn₀`):** Relates a refined telescope `b'` over `I'` to a base telescope `b` over `I` along index projection `e : I' → I` and context projection `π : Γ' → Γ` using four rules: `done`, `keep`, `recur` (refining recursive child indices along `e (idx' γ') = idx (π γ')`), and `insert` (inserting `.field .zero A' rest'`).
  - `Orn₀.runtimeArity_eq` & `orn₀_arity_invariance`: `D'.arities = D.arities` (e.g., `VecG A` with Fordism length equations and `ListG A` both have widths `[0, 2]`; `BoundedTreeG` carrying open interval bounds `(lo, hi)` and runtime-key ordering proofs `lo < key`, `key < hi` has widths `[0, 3]`, matching `TreeG Nat`).
  - `Orn₀.words_forget`: forgetting `Orn₀` maps runtime word lists purely by index relabeling `(words b' γ' l).map (RWord.reindex e)`.
- **Whole-Heap Coercion Identity (`OrnamentHeap.vec_repr_forget_list`):** Lifts single-layer erasure to the physical machine's transitive heap relation `ReprL`: if physical word `w` in `PhysStore` `S` with frozen set `F` and owned address footprint `L` represents `Vec n l` (`ReprL vlSig S F [w] [.own (.data 0 [.nat n, encL l])] L`), then **the exact same word `w` in the exact same store `S` owning the exact same addresses `L`** represents `List l` (`vec_is_list`), with zero traversal, retagging, or allocation.

---

### 1.3 Symbolic Derivatives and Exact-Width Zipper Frames (`DerivativeFIP.lean`, `Compile.lean`)

For any telescope `b : GIBranch I Γ`, `RecPos b` (`here | skip | under`) enumerates its `recArity b` recursive positions (`RecPos.all_length`).

1. **One-Hole Derivative (`derivGIBranch b p`):** Removes the `.recur` node at `p` while retaining every other runtime and `zero`-graded field—including dependent fields bound *after* the hole.
   - `plugEquiv`: constructive isomorphism `(c : Interp X (derivGIBranch b p) γ) × X (holeIdx b p γ c) ≃ Interp X b γ` with `outIdx_plug` proving the context alone fixes the outer layer's index.
   - `derivGIBranch_arity`: `runtimeArity (derivGIBranch b p) + 1 = runtimeArity b` and `ghostArity (derivGIBranch b p) = ghostArity b`.
2. **In-Place Pointer-Reversal Frames (`frame b p : GIBranch (I ⊕ I) Γ`):** Over the sum index `I ⊕ I` (`inl i` = untouched sibling subtree at `i`, `inr h` = parent zipper stack whose hole expects `h`), `frame b p` keeps fields before `p`, removes child `p`, relabels remaining sibling children to `.inl (idx γ)`, and appends via `closeFrame` one `.recur (fun γ => .inr (out γ))` parent-zipper pointer landing at `.done (fun γ => .inr (hole γ))`.
   - **Universal Width & Ghost Invariance (`frame_arity`, `frame_ghostArity`, `zipGIDesc_frame_arity`):**
     $$\mathsf{runtimeArity}(\mathsf{frame}\;b\;p) = \mathsf{runtimeArity}(b), \qquad \mathsf{ghostArity}(\mathsf{frame}\;b\;p) = \mathsf{ghostArity}(b)$$
   - `Compile.Realization`: bridges `GIBranch` widths to semantic `CreditStore.CtorSig` signatures (`Realization.compile_arity`), deriving `hasTy_reuse_of_frame` (descending: overwriting a `b` constructor cell in place with its `frame b p` cell) and `hasTy_reuse_from_frame` (ascending: overwriting a `frame b p` cell back with `b`) without numeral computation.

---

### 1.4 The `CreditStore` Machine, Typing Rules, and Mode-`0` Credit Irrelevance (`CreditStore.lean`, `Conversion.lean`, `Closure.lean`, `Examples.lean`)

`DisplayedSelf.FIP.CreditStore` separates the physical machine completely from logical ghost indices:

- **Physical State (`Config`):** `store : PhysStore` (`List PhysSlot`, where `PhysSlot := ctor tag (List PhysWord) | free width` and `PhysWord := imm n | ptr ℓ`), `env : List PhysWord` (append-only SSA register file), and ANF `code : Expr`:
  $$e \;::=\; \mathsf{ret}\;\vec{x} \;\mid\; \mathsf{lit}\;n\;k \;\mid\; \mathsf{prim}\;f\;x\;k \;\mid\; \mathsf{atom}\;\mathit{tn}\;\mathit{tag}\;\vec{g}\;k \;\mid\; \mathsf{reuse}\;d\;\mathit{tn}\;\mathit{tag}\;\vec{g}\;\vec{x}\;k \;\mid\; \mathsf{dmatch}\;x\;\mathit{brs} \;\mid\; \mathsf{bmatch}\;x\;\mathit{brs} \;\mid\; \mathsf{unborrow}\;k \;\mid\; \mathsf{freeze}\;x\;k \;\mid\; \mathsf{call}\;f\;\vec{g}\;\vec{x}$$
  There is **no `alloc` instruction and no `free` instruction** in `step`:
  - `dmatch x brs` on `ptr ℓ` reading `.ctor tag fw` writes `.free fw.length` at `ℓ` and appends `.ptr ℓ :: fw` to `env` (minting a runtime credit register pointing to `ℓ` followed by the field words); on an arity-0 `.imm tag` it appends `.imm 0` (`♢ 0`).
  - `reuse d tn tag gs xs k` looks up `ptr ℓ` in `env[d]?` and `ws` in `xs`, and **uncheckedly overwrites** `store.write ℓ (.ctor tag ws)`.
  - `bmatch`, `unborrow`, and `freeze` perform **zero** store writes (`unborrow` and `freeze` are pure no-ops on `store` and `env`!).

- **Store Footprint Invariant (`StoreTyped sg S F ρ Γ`):**
  Register context `Γ : List Entry` maps `Entry.own T ↦ .uniq`, `Entry.shr T ↦ .omega`, `Entry.bor T ↦ .lin`, and `Entry.dead ↦ .zero`, where `Ty := scalar (Nat → Prop) | data tn (List LVal) | credit k`.
  `ReprL sg S F ρ Γ L` threads the frozen address set `F` and collects into `L : List Nat` every address owned by `.own (.data ...)` cells (`ℓ :: (L₁ ++ L₂)`) and positive `.own (.credit (k + 1))` free slots (`ℓ :: L`), while arity-0 `.atom`, `.scalar`, `.credit 0`, `.shr` (whose footprint `L₁ ⊆ F`), `.bor`, and `.dead` contribute `[]` to `L`. `StoreTyped` asserts `∃ L, ReprL sg S F ρ Γ L ∧ L.Nodup ∧ ∀ a ∈ L, a ∉ F`, guaranteeing pairwise disjointness of all live unique cells and credits (`storeTyped_disjoint`) and isolation from frozen shared cells (`storeTyped_not_frozen`).

- **Core Typing Rules (`HasTy sg fs μ Δ Γ e Q`):**
  - **`dmatch`:** Requires `NoBor Γ` (`∀ T, .bor T ∉ Γ`) and `SubFIP .uniq e.grade` (forcing `e = .own (.data tn idx)` by `dmatch_demands_uniq`). In each branch `tag` with `c.out gw = idx`, marks `x` `.dead` and appends `.own (.credit c.fields.length) :: c.entries gw` under extended ghost context `Δ ++ gw`.
  - **`bmatch`:** Requires only `SubFIP .lin e.grade` (satisfied by `.own`, `.shr`, or `.bor`; **no `NoBor` required**). Keeps `x` live in `Γ` and appends `(c.slots gw).map (viewEntry e.isShr)`, where `viewEntry` copies `.scalar` as `.own`, projects owned fields of `.shr` scrutinees as `.shr`, and projects owned fields of `.own`/`.bor` scrutinees as `.bor` (preventing ownership escape since `TakeArgs` has no rule for `.bor`!).
  - **`unborrow`:** Maps `Entry.endBorrow` across `Γ`, killing every `.bor T ↦ .dead` (`ReprL.endBorrow`) to restore `NoBor`.
  - **`reuse`:** Requires `NoBor Γ`, `Γ[d]? = some (.own (.credit (m + 1)))`, and target constructor width `c.fields.length = m + 1` (**of any data type `tn` and tag!**), consumes `d ↦ .dead` and moved arguments via `TakeArgs`, and appends `.own (.data tn (c.out gw))`.
  - **`freeze`:** Retypes `Γ[x]? = some (.own (.data tn idx))` to `.shr (.data tn idx)`; semantically `typed_step_at` enlarges the ghost frozen set `F ↦ Le ++ F`.
  - **`call`:** Checks `sig.pre gw'`, **strict ghost-measure decrease** `sig.measure gw' < μ`, argument passing `TakeArgs`, and postcondition implication.

- **Mode-`0` Credit Irrelevance (`Conv₀`, `Conversion.hasTy_conv`) and the Closure Lock (`Closure.lean`):**
  - At runtime (`Mode.one`), positive credits `♢ (k+1)` have no closed constructor (`runtime_credit_canonical`) and arise exclusively from `dmatch` (`free_slot_origin`). At `Mode.zero` (in ghost index terms `LTm`), `IsCredit .zero Γ (.star k) k` provides canonical credits `★ k`, and `Conv₀.credit_eta` equates **any two credits of size `k`** (`d₁ ≡ d₂`, `roll tag (.cvar x) args ≡ roll tag (.star k) args` by `roll_credit_register_conv_star`). `Conversion.hasTy_conv` proves `HasTy` invariant under `ExprConv Γc` even when `Γc` names a credit register already consumed earlier in the term (`Examples.vrev_star_typed`).
  - In `Closure.lean`, closures are plain defunctionalized cells built by `mkClosMany := reuse d ... (freeze r k)` and invoked by `bmatch` + `call`. `CaptureOK .omega ss` holds iff every slot in `ss` is `.shr T` (`capture_many_iff` via `omega · uniq = bot`). Crucially, `view_many_declared` shows why the lock is needed for typing: `bmatch` on a shared closure presents fields via `viewEntry true`, which agrees with declared `Slot.toEntry` **iff** no slot was declared `.own`!

- **Mechanized Guarantees:** `fip_progress`, `fip_preservation`, `fip_store_conservation` (`storeCells` and `storeWords` invariant across every execution; `reuse_overwrites_free_slot_of_exact_width`; `match_reads_live_cell`), `zero_ghost_noninterference` (`eraseGhost` simulates step-for-step with identical stores and registers), and `fip_total` (total termination with zero allocation on `vrev_fip_total` and arbitrary-depth in-place pointer reversal `tree_zipper_fip_total`).

---

## 2. `DisplayedSelf.Functorial` & Unmerged `Levitation`: The Functorial Dilemma, IR, II, and Self-Levitation

### 2.1 Strictly Positive Descriptions, Displayed Sections, and Contraction-Free Duplication (`Desc.lean`, `IDesc.lean`, `Coind.lean`)

`Desc` defines a small universe (`Type 0`) of strictly positive endofunctors closed under `void`, `unit`, finite constants `const (A : BaseCode)` (`BaseCode := void | unit | bool | prod | sum`), nested initial algebras `ind (E : Desc)`, `recVar`, `prod`, `sum`, `sigma A B`, and finite-arity `pi A B`.

1. **Awodey–Gambino–Sojakova Section Equivalence:** Across `Desc` (`initiality_equiv_unique_displayed_sections`), indexed `IDesc I` (`indexed_initiality_equiv_unique_displayed_sections`), Dybjer–Setzer `IRCode D` (`irInitiality_equiv_unique_displayed_sections`), and 4-sort `IIAlg` (`iiInitiality_equiv_unique_displayed_sections`), non-dependent initiality in the base category is proved constructively equivalent to unique sections for every total-space displayed algebra `(x : Carrier) × Fiber x`, while container translation `Mu D := W (Shape D) (Pos D) : Type 0` lifts elimination to arbitrary `Sort v` (`elimMuSort`, `elimIMu`) without universe bumps.
2. **Catamorphic Contraction-Free Diagonal (`dupMu_diag`, `dupIMu_diag`):** Every `Mu D` and `IMu F i` duplicates linearly without variable contraction: `.recVar` splits `(p.1, p.2)`, finite indices split structurally via `dupBase` and `Eq.rec`-free `splitSigma`, nested `.ind E` uses `SubIndDup`, and `.pi A B` tabulates each `a : evalBase A` once via `splitPi`.
3. **Coinductive `M`-Types (`Coind.lean`):** `M S P` is constructed without quotient axioms as the projective limit `{ a : (n : Nat) → MApprox S P n // ∀ n, mTrunc n (a (n + 1)) = a n }`, yielding `nu_lambek_iso`, coiteration `unfoldNu`, bisimulation extensionality `nu_bisim_eq`, uniqueness `unfoldNu_unique`, and `streamBoolNu_equiv_nat_bool : Nu streamBoolDesc ≃ (Nat → Bool)`.

---

### 2.2 The Functorial Function-Space Dilemma (`DisplayedSelf/Functorial/Dilemma.lean`)

`Dilemma.lean` settles a foundational design question for substructural dependent kernels: *if every positive functorial datatype `Mu D` is contraction-free duplicable, can we restrict a data sub-universe so its function spaces `A → B` decompose into ADTs and inherit linear duplicability?*

The mechanized answer is a sharp three-way impossibility triad:

1. **Where Decomposition Succeeds — Finite-Domain Generalized Tries (`finTrie_iso`):**
   When `A : BaseCode` is finite and non-recursive, exponentiation laws (`0 → X ≅ 1`, `1 → X ≅ X`, `Bool → X ≅ X × X`, `(A × B) → X ≅ A → B → X`, `(A + B) → X ≅ (A → X) × (B → X)`) compile `evalBase A → Mu D` into `trieDesc A D : Desc` with constructive isomorphism `finTrie_iso : (evalBase A → Mu D) ≃ Mu (trieDesc A D)`. Note the grading boundary: an *already-tabulated* trie `Mu (trieDesc A D)` duplicates linearly in one traversal via `dupMu`, whereas tabulating an `ω`-function `f` via `toTrie` invokes `f` once per `a ∈ evalBase A` (`dupFinDomFunc_diag`), and a single-invocation linear arrow `Bool ⊸ Bool` cannot be duplicated at all (`Desc.function_space_not_linearly_duplicable`).
2. **Horn A — Allowing Infinite `Π`-Domains (`Nat → Bool`) Breaks Both ADT Decomposition and Finite-Query Duplication:**
   - *Cardinality / Cantor Obstruction (`descMu_enumerable`, `no_surjection_desc_adt_to_fun`, `no_iso_desc_adt_to_nat_bool`):* Every initial algebra `Mu D` in the **entire** `Desc` universe (including nested `.ind`, `.sigma`, and `.pi`) admits a total prefix-free Polish bit-encoder `encodeDescNat D : Mu D → Nat` with constructive partial left inverse `decodeDescNat_encodeDescNat`, making `Mu D` countable. By `diagonal_escape` / `cantor_nat_bool`, no `Mu D` surjects onto `Nat → Bool` (nor onto `Nu streamBoolDesc` by `Coind.no_surjection_mu_to_streamNu`).
   - *Adaptive Query-Tree Obstruction (`QueryTree.no_section`, `no_boundedQuery_id`, `no_boundedQuery_dup`, `no_oneQuery_dup`):* Modeling any total black-box consumer of `f : Nat → Bool` as a well-founded adaptive `QueryTree Nat Bool R` (or budget-indexed `BoundedQuery k R`), execution touches only the finite list `d.queries f` (`QueryTree.eval_congr`), leaving coordinate `max(queries) + 1` unobserved (`exists_fresh_nat`). Flipping `f` at that coordinate constructs colliding inputs (`boundedQuery_collision`) refuting both `k`-query identity reconstruction and `k`-query duplication for every `k : Nat` (and at `k = 1` for linear `Nat ⊸ Bool`).
3. **Horn B — Restricting `Π`-Domains to Finite `BaseCode` Eliminates Peano Arithmetic (`no_peano_in_finDom`):**
   By a constructive `DecidableEq`-free pigeonhole induction (`pigeonhole`) over `enumBase A`, no `evalBase A` can host a Dedekind-infinite `HasPeano` `(zero, succ)` structure, nor receive an injection from `Mu .natDesc` (`no_injective_muNat_to_finDom`).

**Design Consequence for `AuroraCore`:** Positive algebraic data (`Box` / `GIDesc` in $L$, which is enumerable, catamorphically duplicable, and laid out in unboxed words) and negative function/codata spaces ($\Pi$ / $\nu$ / $K$ demand processes, which are uncountable and observation-driven) are **irreducibly dual** (`Coind.mu_nu_duplicability_duality`) and must never be collapsed into one unpolarized sort.

---

### 2.3 Induction-Recursion: Tarski Paradoxes and Displayed-Fiber Reduction (`IndRec.lean`)

`DisplayedSelf.Functorial.IndRec` mechanizes four results governing universe design and inductive-recursive (IR) types:

1. **Audit of Church-Style Tarski Signatures (`§1`):**
   - Packing `(Code, El)` into a single height-2 boolean-dispatched family `C (l : Nat) (b : Bool) : PackedIdx head l b → Type u` (`C l true () = head l`) is constructively isomorphic to `TwoSortedAlg` (`boolPackedAlg_equiv_twoSortedAlg`).
   - A Church Tarski signature specifying only code formers `(u, p)` with no introduction clauses populating `El` admits `CodeAlg.lift` models with `El _ _ := PEmpty`, collapsing `Π`-codomains (`unconstrained_el_collapses_pi_codomain`: `B₁ N.lift = B₂ N.lift`) and leaving level `0` empty (`churchTarski_zero_empty`).
   - Any unstratified code `a₀` with `El a₀ ≃ (El a₀ → Bool)` contradicts Cantor (`symmetric_el_pi_contradiction`); no model in `Type u` has `Code l ≃ Type u` (`no_small_equiv_type` / `predicative_church_tarski_obstruction`); and any Tarski universe `SelfTarski` closed under `Π` with a self-code `El uSelf ≃ U` inhabits **every** code via Hurkens's 1995 paradox (`SelfTarski.inhabit` → `no_unstratified_tarski_self_universe`).
2. **Dybjer–Setzer `IRCode D` and Small-IR Displayed-Fiber Reduction (`§2–§4`, Hancock et al. 2013):**
   - `IRCode (D : Type u)` has constructors `iota (d : D)`, `sigma (A : Type v) (f : A → IRCode D)`, and `delta (A : Type v) (k : (A → D) → IRCode D)` (an `A`-arity recursive child family `g : A → X` whose decodings `dec ∘ g : A → D` determine the continuation code!).
   - **Key Reduction (`irLayerEquiv`):** Displaying the inductive carrier `X` over its own decoding `X ≃ (d : D) × Y d` transforms every `IRCode D` layer into an ordinary indexed container `(FShape γ o, FPos γ o, FNext γ o)` fibered over output decoding `o : D` (`FShape (.iota d) o := PLift (d = o)`, `FShape (.delta A k) o := (g : A → D) × FShape (k g) o`, `FPos (.delta A k) o ⟨g, s⟩ := A ⊕ FPos (k g) o s`).
   - Consequently, `IRMu γ := (d : D) × IMuU (FShape γ) (FPos γ) (FNext γ) d` is the initial `IRAlgebra` (`irMu_isInitial`) and supports dependent IR elimination `elimIRMu` into **any** `Sort z` (`elimIRMu_beta`, `elimIRMu_unique`).
   - When field domains and decoding codomain are finite (`IRSmallCode B` for `B : BaseCode`), finite function tabulation `expCode A B` (`tabulate`/`lookup`) compiles `IRSmallCode B` directly into `IDesc (evalBase B)` (`irSmall_equiv_imu : IRSmallMu γ ≃ (d : evalBase B) × IMu (irSmallToIFam γ) d`).
3. **Stratified Palmgren–Tarski Hierarchy (`§5`):** Instantiating `IRCode (Type u)` with `tarskiCode N ν` builds cumulative stratified universes `TarskiLevel.zero`, `TarskiLevel.succ` closed under `Empty`, `Unit`, `Bool`, `Nat`, `Σ`, `Π`, and lower-universe reflection (`univ`, `up`) while refuting self-codes at every stratum (`TU.no_self_code`).

---

### 2.4 Finitary Induction-Induction via Graph Elimination (`IndInd.lean`)

`DisplayedSelf.Functorial.IndInd` mechanizes a four-sort intrinsic dependent object calculus `IIAlg` (`Ctx`, `Sub : Ctx → Ctx → Type`, `Ty : Ctx → Type`, `Tm : (Γ : Ctx) → Ty Γ → Type`)—a quotient-free fragment of Altenkirch & Kaposi (*Type Theory in Type Theory*, POPL 2016) where explicit constructors `oneSub : (A : Ty Γ) → Tm Γ A → Sub Γ (snoc Γ A)` and `uSub : (σ : Sub Δ Γ) → Tm Δ (tySub (u0 Γ) σ) → Tm Δ (u0 Δ)` stand in for missing conversion equations—using the reduction of Kaposi, Kovács & Lafont (*For Finitary Induction-Induction, Induction Is Enough*, LMCS 2020):

1. **Raw Syntax in `IDesc` + Decidable `Prop` Well-Formedness:** Fully index-annotated raw terms (`PreCtx`, `PreSub`, `PreTy`, `PreTm`) are proved isomorphic to the 4-fiber indexed initial algebra `IMu preFam i` (`preEquiv`) and inject into a single unindexed `Desc.Mu preDesc` (`embedPre_injective`). Mutual structural predicates `WfCtx`, `WfSub`, `WfTy`, `WfTm : ... → Prop` carry executable decision procedures (`decWf*`), carving out the intrinsic syntax `TermII : IIAlg.{0,0,0,0}` as subtypes `{ x : Pre... // Wf... x }`.
2. **Graph-of-Section Eliminator with Definitional `rfl` Computation:** Direct dependent recursion over `TermII` is blocked in CIC because later sort indices apply earlier sections (`D.Sub (ctx Δ) (ctx Γ) σ`). `IndInd.lean` lifts all four displayed sorts to a common universe via `Raise` (`raiseDisp D`), defines the section's relational graph `GCtx`, `GSub`, `GTy`, `GTm` in `Prop` by structural recursion on raw syntax, proves functionality (`uctx`, `usub`, `uty`, `utm`), and proves totality (`vctx`, `vsub`, `vty`, `vtm`). Projecting `.1.down` yields `elimII : (D : IIDispAlg TermII) → IISection D` whose **all 23 constructor β-equations (`elim_nil` through `elim_uSub`) hold definitionally by `rfl`**, with section uniqueness `ii_section_unique` and consistency proved via semantic evaluation `evalII` into `stdModel` (`u0 := BaseCode`, `codePi := piCode` tries).

---

### 2.5 Unmerged Worktree Gems: Internal Self-Levitation (`DisplayedSelf/Core/Levitation*.lean`)

Across branches `feat/levitation-self` (`793c51b`) and `feat/levitation` (`1f02bd9`), five unmerged modules internalize Chapman–Dagand–McBride–Morris levitation inside `λ_GDS` with **zero changes to `Syntax`, `Typing`, or `OpenNorm`**:

- **Self-Describing Codes (`Levitation.lean`):** `DescTerm := .box ppolyDesc .unitTy : U₀` reifies meta-level `PPolyDesc` via `reifyPPoly`, containing its own code `descCode := reifyPPoly ppolyDesc : DescTerm` (`descCode_typed`).
- **Universal Raw Tree + `0`-Mode Well-Formedness Fiber (`Levitation.lean`, `LevitationConv.lean`):** `RawNode A := .box ppolyRaw A` sums `rUnit | rParam a | rInl t | rInr t | rPair t₁ t₂ | rRoll t` (where `rRoll` marks recursive knots). `shapeOfRaw : Π (A :^0 U_l), RawNode A →_0 RawShape` strips payloads, and `WfShape : DescTerm →_0 DescTerm →_0 RawShape →_0 U₀` folds the raw shape against `(d_root, d_cur)`, reducing matching leaves to `Unit`, pairs to `Σ^0`, `rRoll` at `recCode` to `WfShape d_root d_root`, and mismatches to `Empty`.
- **Predicative Zero-Cost `MuLev` & Self-Reflection (`LevitationSelf.lean`, `LevitationDeriv.lean`, `LevitationDup.lean`):**
  $$\mathsf{MuLev}\;\ell\;d\;A \;:=\; \mathsf{Refined}\;(\mathsf{RawNode}\;A)\;(\lambda x.\; \mathsf{WfShape}\;d\;d\;(\mathsf{shapeOfRaw}\;\ell\;A\;x)) \;:\; \mathcal{U}_\ell$$
  `MuLev` incurs **zero universe bump**, erases identically to `RawNode A` (`muLev_zero_cost`), supports closed linear differentiation `derivCode : DescTerm ⊸ DescTerm` (`derivCode_reify_steps`), linear tree duplication `dupRawFn`, generic `0`-mode elimination `rawElim0`, and a verified linear isomorphism `descToMuLev` / `muLevToDesc` between `DescTerm` and `MuLev 0 descCode 1` reducing to the identity on `descCode` itself (`descCode_self_levitates_steps`).

> **Cross-Module Kernel Architecture Lesson:** Together, `GIDesc.Orn₀`, `IndRec.irLayerEquiv`, `IndInd.elimII`, and `Levitation.MuLev` prove that `AuroraCore` needs **only** finitary polynomial/indexed descriptions plus grade-`0` `Refined` (`isect`) in its ~2,200-LoC kernel to host zero-cost indexed families, small induction-recursion, finitary induction-induction, and self-levitated descriptions.

---

## 3. `DisplayedSelf.Mixin` & `Bridge`: Graded Dependent Telescopes, Cone Framing, and Phase-Separated Modules

### 3.1 Stratified Graded Telescopes and Transitive Obligation Cones (`Mixin/Telescope.lean`)

`DisplayedSelf.Mixin.Telescope` (`λ_GMix`) models dependent object schemas as acyclic graded prefix telescopes `Tele := nil | cons (label : String) (q : Grade) (ty : Term) (rest : Tele)` with `WfTele Γ T` (`ValidType Γ ty ∧ WfTele (ty :: Γ) rest`) and `NoDupLabels T`.

1. **Prefix Instantiation & Open-Context Linear Splitting (`instEnv`, `WellTypedObjIn`):**
   Earlier fields bind de Bruijn indices `0 .. env.length - 1` (newest-first) via `instEnv env t := psubst (envSub env) t`, while indices `≥ env.length` address ambient context `Γ` (`envSub_ge`). `WellTypedObjAuxIn Γ env γ T obj` checks `scopedBelow (env.length + Γ.length)` on each field body and type and splits ambient usage `γ` across fields via:
   $$\exists \gamma_{\text{hd}}\;\gamma_{\text{tl}},\quad \mathsf{SubUsage}\;(\mathsf{addVec}\;(\mathsf{scaleVec}\;q\;\gamma_{\text{hd}})\;\gamma_{\text{tl}})\;\gamma \;\wedge\; \Gamma ; \gamma_{\text{hd}} \vdash^{1 \cdot \mathsf{ofGrade}(q)} v : A \;\wedge\; \mathsf{WellTypedObjAuxIn}\;\Gamma\;(v :: \mathit{env})\;\gamma_{\text{tl}}\;\mathit{rest}\;\mathit{es}$$
   Open mixin factories instantiate sequentially at arbitrary ambient depth via `wellTypedObjIn_substAt` (using `substAt_instEnv_comm`), specializing to closed `WellTypedObj T obj ↔ WellTypedObjIn [] [] T obj` (`wellTypedObj_iff_open_nil`).
2. **Transitive Value vs. Obligation Cones (`computeObligationCones`):**
   At each field `(lbl, q, ty, e.body)` over prior field value cones `cones : List (List String)`:
   - `valCone := lbl :: coneOfTerm cones 0 e.body` (upstream labels affecting `lbl`'s evaluated value);
   - `obCone  := lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty)` (upstream labels affecting `lbl`'s value **or** its instantiated type).
3. **Associative `MixinLayer` Composition, Proof Framing, and Incremental Re-Checking:**
   A `MixinLayer` carries `(overrides, extensionTele, extensionValues)` with `extendTele T M := T.append M.extensionTele`, `applyMixin obj M := applyOverrides M.overrides obj ++ M.extensionValues`, and associative monoid composition `composeMixin first second` (`composeMixin_assoc`, `identityMixin`), where `second.overrides` also acts on `first.extensionValues`.
   - **Dependent Mixin Framing (`dependent_mixin_frame_layers_open`, `dependent_mixin_frame_zero_open`):** Via `EnvAgreeOnCones`, across *any* finite stack of mixin layers `layers` whose overrides miss `fieldObligationCone T obj target` (even when those layers override unrelated upstream fields and append new downstream fields!), `target` retains its exact instantiated value `v`, type `A`, and open typing derivation `HasQTypeM (Mode.ofGrade q) Γ γ_f v A` without re-checking.
   - **Incremental Composition (`IncrementalMixinObligationsIn`, `mixin_composition_wellTyped_open`):** Fields whose `obCone` is disjoint from `M.overrides` emit trivial obligation `True` and reuse `(γ_hd, hfield)` verbatim; only dirty fields and `M.extensionValues` are checked.
   - **Unboxed `Σ`-Reification & Erasure (`Tele.toSigma`, `ObjVal.toPair`, `erase_toPair_unboxed`):** Every `WellTypedObjIn Γ γ T obj` elaborates directly to a graded `Σ`-tuple `HasQType Γ γ (ObjVal.toPair T obj) T.toSigma` (`wellTypedObj_reifies_to_sigma_open`) whose erasure strips all `0`-graded type/invariant/proof fields completely (`erased_fields_absent_at_runtime_open`, `rFreeIn i (erase v) = false` for `0`-graded ambient variables).

---

### 3.2 The Meta-to-Object Commuting Square and Open-Recursive Suites (`TelescopeBridge.lean`, `OpenSuite.lean`, `Bridge.lean`)

- **Compiling `MixinLayer`s into First-Class Linear Functions (`TelescopeBridge.compileMixinTerm`):**
  Unpacks `T.toSigma` via `T.length` nested `letPair`s + `unitElim` (`compileUnpack`), forwards untouched fields directly as bound variables, and recomputes overridden fields against the rebuilt prefix environment (`compileRebuild`). Whenever untouched fields do not transitively reference overridden upstream values (`ConeClosedOverrides`—the exact necessary and sufficient condition for a syntactic override to factor through evaluated tuples!), `reify_applyMixin_commutes_steps` proves the commuting square in `T.length + 2` β-steps:
  $$(\mathsf{compileMixinTerm}\;T\;M)\;(\mathsf{ObjVal.toPair}\;T\;\mathit{obj}) \;\longrightarrow^{\ast}\; \mathsf{ObjVal.toPair}\;T\;(\mathsf{applyMixin}\;\mathit{obj}\;M)$$
  Certified on the 7-field `ledgerTele` (`State :^0 U₀`, `init :^1 State`, `flag :^1 SelfTrueBool`, `inv :^0 ...`, `init_ok :^0 inv init flag`, `gen :^ω ...`, `methods :^ω ...`) in `ledger_commuting_square`, forwarding linear `init` and erased `init_ok` untouched.
  - **Why `NoDupLabels` `Tele` + `compileMixinTerm` Avoids Equi-Recursive Row-Shadowing Blowups:** Unlike Amadio–Cardelli cyclic rows (where shadowing `{a : T, a : Old} == {a : T}` under linear grades is unsound unless `Old` is proved shareable/droppable across opaque alias cycles, and where type substitution mutates cycle-visited topologies), `Tele` enforces `NoDupLabels` and replaces overridden fields *in place* at their unique telescope slot while keeping open self-recursion explicit in `openSuiteTy S := Comp S →_ω Comp S` (`closeSuite`). Overriding a linear `1`/`uniq` slot requires `compileMixinTerm` to consume or explicitly migrate the unpacked old variable, preventing silent linear drops by construction.
- **Bracha–Cook Open-Recursive Linear Method Suites (`OpenSuite.lean`, `Bridge.lean`):**
  `openSuiteTy S := Comp S →_ω Comp S` closes via `closeSuite S gen := fixComp S (gen self)` (`closeSuite_typed`) over linear state methods `stateMethodTy st := st ⊸ Comp st`, scaling the shared suite by `ω` while consuming linear state `arg` at exact grade `1` (`callSuiteMethod_typed`). Overriding `hook` alone via `doubleStepHookMixin` redirects untouched `entry(2)` from `ret 4` to `ret 5` while framing `init_ok` (`override_hook_late_binds_entry_and_frames_init_ok`), whereas overriding `init := 0` with stale `init_ok` is refuted (`stale_override_rejected`), and framed polynomial fields retain their unique canonical `Desc.Mu` representative (`Bridge.framed_box_field_canonicity`).

---

### 3.3 Phase-Separated Modules, Controlled Unfolding, and First-Class `DepMixin` (`PhaseModule.lean`)

`DisplayedSelf.Mixin.PhaseModule` internalizes translucent signatures and runtime-selectable dependent mixins directly in `Core.Term`:

1. **Zero-Budget Static Projection & Translucent Sharing (`projStatic`, `WhereStatic`):**
   `projStatic A₀ m := letPair .zero .one A₀ m (.var 1)` extracts static type component `T :^0 A₀` from a linear module `m :^1 Σ (T :^0 A₀), B(T)` at `Mode.zero` (`0` linear cost, `m` unconsumed!). `WhereStatic A₀ Pkg S := Refined Pkg (Eq A₀ (projStatic A₀ self) S)` introduces manifest modules via `inStatic` (`erase = erase impl` by `rfl`), extracts zero-cost sharing equalities via `whereStatic_sharing_proof`, and upcasts via `forgetManifest : WhereStatic A₀ Pkg S ⊸ Pkg` (`erase = λ m. m`).
2. **Closing `PhaseModule`'s Sealing Gap via `AuroraCore` Controlled Unfolding:**
   `PhaseModule.lean` documents an important subtlety: because `λ_GDS` has transparent global β-conversion and no synthetic Sterling–Harper phase-sealing modality, `forgetManifest` hides `T = S` in the *type* `CounterSig` (enforcing abstraction for parametric clients `counterClient : CounterSig ⊸ Nat` across `natCounter` and `listCounter` in `counterClient_representation_independence`, and rejecting `leakyCounterClient` in `client_cannot_leak_rep`), yet a concrete closed application `(forgetManifest ... natCounter)` still reduces to `(.pair .zero U₀ CounterBody natTy impl)` under global conversion. **In `AuroraCore` ([Foundations 01 §5](../foundations/01-polarized-adjoint-core.md)), top-level definitions are sealed opaque-by-default under Gratzer/`AnTT` Controlled Unfolding `{J | ψ_f ↪ body}`:** sealing a module definition makes its `projStatic` body genuinely abstract even on closed terms unless `ψ_f` is explicitly in the local unfolding capability set $\mathcal{U}$!
3. **First-Class `DepMixin` and Verified Heap Execution (`DepMixin`, `selectDepMixin`):**
   Factoring open objects into `OpenObj St := Σ^1 (init : St), Σ^ω (gen : openSuiteTy (methodSuiteTy St)), Unit` (where `St` can be `RefinedLedgerState := { s :^1 Nat |^0 isPosNat s = true }`, statically refuting `0` via `no_proof_isPosNat_zero`), `DepMixin := Π (St :^0 U₀), OpenObj St ⊸ OpenObj St` forms an internal `Conv`-monoid (`compDepMixin_monoid_laws`), frames linear custody `init :^1 St` intrinsically by parametricity (`doubleHookDepMixin`), and supports runtime branching `selectDepMixin : Bool ⊸ DepMixin`, certified end-to-end on the graded heap machine (`dynamic_mixin_heap_witness`).

---

## 4. Unified Design: Fusing `SkewRig` + `UmemPcm` into One Bunched Guarded-Radix Context (`Γ = Umem`)

### 4.1 Structural Lessons Extracted from `PanZk.Bushel.{PrefixUmem, UmemPcm}`

Inspecting `PrefixUmem.lean` and `UmemPcm.lean` alongside `DisplayedSelf.FIP` reveals five exact algebraic alignments and two limitations that fusion resolves:

1. **Atomic-Page Framing & Blind-Frame Invariance (`PrefixUmem`):** `UmemTree.getAt` and `setAt` refuse (`none`) to descend inside `.leaf`, `.blindSibling`, or `.empty`. Consequently, sub-page framing inside a single `rwTwistPage` multilinear polynomial commitment is uninhabited in `Frameable`, and an unopened `blindSibling` at the active prefix cannot step. Across any `Frameable t pActive pFrame` (`pActive ⊥ pFrame`), replacing `pFrame` with `blindSibling (subF.root H)` preserves the exact root before and after local transitions (`blindFrame_root_invariant`), enabling layout-free genesis floor exits (`spatial_floor_exit_layout_free`) that close the empty-vault upgrade attack when paired with `PreservesFloorReserve` (`spatial_upgrade_preserves_floor_exit_value`).
2. **PCM vs. Root-Pinning Frame Obstruction (`UmemPcm`):** On concrete `UmemTree`s, `pcmOp H` checks `Digest50` equality at `blindSibling h` (`pcmOp_root_preserved`, `pcmLe_antisymm`). Therefore, any *unmodified-frame* `FramePreservingUpdate H a a'` forces `a'.root H = a.root H` (satisfied by witness coarsening `blindAt_strict_fpu`, but refuted by every root-changing state write!). `UmemPcm` resolves this via a two-level bridge:
   - **Hash-erased `UmemView` (`eraseBlinds : UmemTree → UmemView`):** maps `blindSibling h ↦ .hole` (the global unit of `viewOp`), turning every exclusive leaf mutation into a literal unmodified-frame `ViewFPU` (`exclusive_leaf_view_strict_fpu`).
   - **Concrete `ReanchoredFPU` (`reanchorFrame`):** updates only the `blindSibling` digests along the active spine `pActive` under `OffPathAligned`, leaving `eraseBlinds f' = eraseBlinds f` (`eraseBlinds_reanchorFrame`) and preserving every `FrameSafeAt` / `SpatialOnly` assertion (`htriple_frame_rule`).
3. **Persistent Core = `!` Comonad = KeyKOS Deep-`Sensory` (`pcmCore`):** `pcmCore H` keeps `roShoutPage`, `blindSibling`, and `empty` verbatim while folding all exclusive leaves (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, `sealedRegion`) to `blindSibling (H.leafHash s)`, satisfying `t · core(t) = t` (`pcmOp_core_self`), `core(core(t)) = core(t)`, and `core(t) = t ↔ hasExclusiveCap t = false` (`pcmCore_eq_self_iff_no_exclusive`).
4. **Authority Slices Under `*` (`SaysAt`):** Because `roShoutPage` is duplicable (`op x x = some x`), combining `(SaysAt g₁ P) * (SaysAt g₂ Q)` without slice disjointness double-spends overlapping `[0..50)` grants (`100 > 50`), and merging gapped slices `[0..30)` and `[50..80)` into `[0..80)` forges unowned unit `35`; `says_sep_combine` requires `SlicesAdjacent g₁ g₂` (`combineGrant_unitIn_exact`).
5. **Two Limitations Closed by Fusion:**
   - In `CreditStore`, `NoBor Γ` is a **global context freeze**: opening a single read-only borrow `bmatch` blocks `dmatch` and `reuse` on *every* unrelated register in `Γ`.
   - In `DisplayedSelf.Core` and `Mixin.Telescope`, open contexts split flat usage vectors via `SubUsage (addVec γ₁ γ₂) γ`. Under `SkewRig`, `omega = add .omega .zero = add .zero .omega = add .omega .omega = add .lin .lin` yields $4^{|\Gamma|}$ valid splits—destroying deterministic `DeLaM` pattern unification on open `L` code $\square(\Gamma \vdash_L \tau)$!

---

### 4.2 Two-Zone Bunched Guarded-Radix Context Grammar (`Φ ; Δ`)

In `AuroraCore` mode $L[\Sigma_{\text{alg}}, \mathcal{R}]$, static typing operates over **hash-erased two-zone bunched guarded-radix contexts** $\Gamma = (\Phi \mathbin{;} \Delta)$, refined at commitment/proving time via `eraseBlinds` inversion to `Digest48`-anchored `UmemTree`s (`48 B = 6 × Word64` sponge digests; `Nib := Fin 16`; fixed Coyotos/seL4 guard $g \in \Sigma \ell : \mathbb{N},\; \mathsf{BitVec}(4\ell)$):

```
  Persistent ';'-Zone (duplicable, weaken-able, pcmCore-fixed: core(Φ) = Φ)
  Φ ::= emp_;
      | Φ₁ ; Φ₂
      | (x :⁰ A)                                    -- contemplative ghost index / proof (0 words)
      | (x :^ω_ρ τ)                                 -- frozen heap DAG, scalar, or !Resumption
      | @p ↦ roShoutPage(2^k, H_sub)                -- KeyKOS Sensory ROM pinned to content sub-root
      | @p ↦ sensoryCap(bank, vk, mem, target)      -- attenuated deep-Sensory capability
      | φ                                           -- DeLaM persistent context variable (φ : Ctx_L^;)

  Spatial '*'-Bunch (linear/unique, non-duplicable: viewOp(Δ, Δ) = none for Δ ≠ emp_*)
  Δ ::= emp_*                                       -- hash-erased .hole (refines to blind(h : Digest48))
      | Δ₁ * Δ₂                                     -- disjoint spatial / heap / credit separation
      | (x :^uniq_ρ τ)                              -- sole-pointer register, GIDesc cell, or ♢ k credit
      | (b :^lin_ρ View(τ))                         -- scoped read-only borrow view
      | loan(x, τ, Δ_bor)                           -- suspended uniq owner waiting for unborrow
      | (r :^lin_!_ρ Oblig)                         -- non-derelictable exact-once lease / SoonSlot / PadSlot / Resumption
      | capNode(p, guard, bank, {d ↦ C_d}_{d : Nib})-- 16-ary fixed-guard capability node view
      | @p ↦ dataLeaf(ℓ_excl) :^q_ρ                 -- uniq/lin anchoredCell | rwTwistPage(2^k) | confluentJoin | sealedRegion
      | δ[σ]                                        -- DeLaM spatial context variable (δ : Ctx_L^*) under linear renaming σ
```

#### Canonical Algebraic & Guarded-Radix Equivalences ($\equiv_{\text{bunch}}$)

1. **ACUI Monoid Laws:** $(\Phi, \mathbin{;}, \mathsf{emp}_{;})$ is an idempotent commutative monoid ($\Phi \mathbin{;} \Phi \equiv \Phi$); $(\Delta, \ast, \mathsf{emp}_\ast)$ is a **partial cancellative commutative monoid** ($\Delta \ast \mathsf{emp}_\ast \equiv \Delta$, $\Delta_1 \ast \Delta_2 \equiv \Delta_2 \ast \Delta_1$, $(\Delta_1 \ast \Delta_2) \ast \Delta_3 \equiv \Delta_1 \ast (\Delta_2 \ast \Delta_3)$) where $\mathsf{emp}_\ast$ is `UmemView.hole`.
2. **16-Ary Fixed-Guard Homomorphism Across `*`:** Because container guards `(guard, bank)` are fixed at `SpaceBank.Retype` time (no dynamic Patricia edge-splitting), two partial views of the same `CapNode` at prefix $p$ compose **100% nibble-wise**:
   $$\mathsf{capNode}(p, g, b, \{d \mapsto C_d^{(1)}\}) \;\ast\; \mathsf{capNode}(p, g, b, \{d \mapsto C_d^{(2)}\}) \;\equiv\; \mathsf{capNode}(p, g, b, \{d \mapsto C_d^{(1)} \ast C_d^{(2)}\}_{d \in \mathsf{Nib}})$$
   When $p_1 \perp p_2$ diverge at nibble $d_1 \neq d_2$ below $p$, the left view holds $C_{d_1}^{(1)} = T_1$ and $C_{d_2}^{(1)} = \mathsf{emp}_\ast$ (refined to `blind(h₂)`), while the right view holds $C_{d_1}^{(2)} = \mathsf{emp}_\ast$ (refined to `blind(h₁)`) and $C_{d_2}^{(2)} = T_2$. Atomic `dataLeaf` nodes have **no** child nibbles, statically forbidding sub-page framing of `rwTwistPage(2^k)`.
3. **Unified `core` Projection = `SkewRig` Closure Lock:** Define $\mathsf{core}(\Phi \mathbin{;} \Delta) := (\Phi \cup \mathsf{roCore}(\Delta)) \mathbin{;} \mathsf{emp}_\ast$, stripping every `uniq`, `lin`, `lin_!`, `♢ k`, and exclusive `dataLeaf` to $\mathsf{emp}_\ast$ (`blind(h)` in concrete `UmemTree`). Then:
   - $(\Phi \mathbin{;} \Delta) \equiv (\Phi \mathbin{;} \Delta) \ast \mathsf{core}(\Phi \mathbin{;} \Delta)$ (`UmemPcm.pcmOp_core_self`).
   - A multi-shot `ω`-closure or `!Resumption` over captured context $(\Phi_c \mathbin{;} \Delta_c)$ is well-typed iff $\Delta_c \equiv \mathsf{emp}_\ast$—unifying `SkewRig.closure_lock` ($\omega \cdot \mathsf{uniq} = \bot$) and `UmemPcm.pcmCore_eq_self_iff_no_exclusive` into **one rule**.
4. **Distinguishing Read-Only Borrows (`lin`) from Exact-Once Protocol Obligations (`lin_!`):**
   - `View(τ)` at grade `lin` admits `uniq ⟶ lin` (borrow) and `ω ⟶ lin` (dereliction from $\Phi$) for read-only `bmatch` / `Twist` page inspection.
   - `Oblig` (`InFlightLease(i, g)`, `CancelingLease(i, g)`, `SoonSlot(idx, gen)`, `PadSlot`, 1-shot `Resumption`, `AuthGrant` budget slice) carries non-derelictable grade `lin_!`: $\Phi$ can **never** supply `lin_!`, and weakening (`drop`) is forbidden, enforcing exact-once elimination (`cancel_never_releases`, `SlicesAdjacent`).

---

### 4.3 Structural & Operational Typing Rules Unifying `SkewRig` and `UmemPcm`

Judgments take the bidirectional form $\Psi \mid \Phi \mathbin{;} \Delta \vdash^{\rho}_{L} e \Leftarrow \tau$ (where $\Psi$ holds `DeLaM` meta-bindings, $\rho \in \mathcal{R}$ tracks secrecy/norm/FHE-noise/VEIL-shape coeffects, and $\mathsf{NoBor}(\Delta)$ asserts that $\Delta$ contains no active `loan(...)` or `b :^lin View(...)` node):

1. **Persistent / `Sensory` Lookup & Scalar Copy (`Var-Φ`, `Shout-Read`, `Scalar-Freeze`):**
   $$\frac{(x :^\omega_{\rho_x} \tau) \in \Phi}{\Psi \mid \Phi \mathbin{;} \mathsf{emp}_\ast \vdash^{\rho_x}_L x \Rightarrow \tau} \qquad \frac{(@p \mapsto \mathsf{roShoutPage}(2^k, H_{\text{sub}})) \in \Phi \quad \Psi \mid \Phi \mathbin{;} \Delta \vdash^{\rho}_L \mathit{idx} \Leftarrow \mathsf{Fin}(2^k)}{\Psi \mid \Phi \mathbin{;} \Delta \vdash^{\rho}_L \mathsf{readShout}\;p\;\mathit{idx} \Rightarrow \mathtt{Word64}}$$
   Immediate scalars (`Word64`, `Fp61`, arity-0 `GIDesc` atoms, `♢ 0`) have empty heap footprint (`L = []`), so `freezeScalar` moves $x :^{\mathsf{uniq}}_\rho \mathsf{Scalar}$ from $\Delta$ into $\Phi$ at zero cost.

2. **Destructive Match, Sized Credit Minting, and Cross-Type `Reuse` (`DMatch-Uniq`, `Reuse-Credit`):**
   $$\frac{\mathsf{NoBor}(\Delta_x) \quad \Delta_x = (x :^{\mathsf{uniq}}_{\rho_x} \mathsf{Data}(D, \vec{i})) \quad \forall \mathit{tag}\;c,\; \Psi \mid (\Phi, \vec{g} :^0 c.\mathsf{ghosts}, c.\mathsf{guard}(\vec{g}), c.\mathsf{out}(\vec{g}) = \vec{i}) \mathbin{;} (\Delta_{\text{frame}} \ast d :^{\mathsf{uniq}} \diamondsuit(c.\mathsf{runtimeArity}) \ast c.\mathsf{fields}(\vec{g})) \vdash^{\rho_x \sqcup \rho}_L \mathit{brs}(\mathit{tag}) \Leftarrow \tau}{\Psi \mid \Phi \mathbin{;} (\Delta_x \ast \Delta_{\text{frame}}) \vdash^{\rho_x \sqcup \rho}_L \mathsf{dmatch}\;x\;\mathit{brs} \Leftarrow \tau}$$
   $$\frac{\mathsf{NoBor}(\Delta_{\text{args}}) \quad c = \mathsf{ctor}(D', \mathit{tag}) \quad c.\mathsf{runtimeArity} = k + 1 \quad \Phi \vdash^0 \vec{g} : c.\mathsf{ghosts} \quad \Psi \mid \Phi \mathbin{;} \Delta_{\text{args}} \vdash^{\rho_1}_L \vec{v} \Leftarrow c.\mathsf{fields}(\vec{g}) \quad \Psi \mid \Phi \mathbin{;} (\Delta_k \ast y :^{\mathsf{uniq}}_{\rho_1} \mathsf{Data}(D', c.\mathsf{out}(\vec{g}))) \vdash^{\rho_2}_L e \Leftarrow \tau}{\Psi \mid \Phi \mathbin{;} ((d :^{\mathsf{uniq}} \diamondsuit(k+1)) \ast \Delta_{\text{args}} \ast \Delta_k) \vdash^{\rho_1 + \rho_2}_L \mathsf{reuse}\;d\;D'\;\mathit{tag}\;\vec{g}\;\vec{v}\;(\lambda y.\; e) \Leftarrow \tau}$$

3. **Bunch-Localized Borrowing (`Borrow-Local` — Eliminating Global `NoBor` Blocking!):**
   $$\frac{\mathsf{NoBor}(\Delta_1) \quad \Psi \mid \Phi \mathbin{;} (\mathsf{loan}(x, \tau_x, b :^{\mathsf{lin}} \mathsf{View}(\tau_x)) \ast \Delta_2) \vdash^{\rho}_L e \Leftarrow \tau \quad (\text{where } b \text{ and sub-borrows of } b \text{ do not escape } \tau)}{\Psi \mid \Phi \mathbin{;} ((x :^{\mathsf{uniq}} \tau_x \text{ in } \Delta_1) \ast \Delta_2) \vdash^{\rho}_L \mathsf{let\_borrow}\; b = \mathsf{borrow}(x) \;\mathsf{in}\; \mathsf{unborrow}(b, e) \Leftarrow \tau}$$
   Because $\mathsf{NoBor}(\Delta_2)$ remains true throughout $e$, **any disjoint bunch $\Delta_2$ (output arenas, zipper spines, disjoint `rwTwistPage` scratch buffers) executes destructive `dmatch`, `reuse`, and `writeTwist` freely in parallel with read-only `bmatch` traversals over $b$!**

4. **Zero-Copy Freeze to Persistent `;`-Zone (`Freeze-Heap`, `Freeze-Page`):**
   $$\frac{\mathsf{NoBor}(x :^{\mathsf{uniq}}_\rho \tau_x) \quad \Psi \mid (\Phi \mathbin{;} x :^\omega_\rho \tau_x) \mathbin{;} \Delta \vdash^{\rho'}_L e \Leftarrow \tau}{\Psi \mid \Phi \mathbin{;} ((x :^{\mathsf{uniq}}_\rho \tau_x) \ast \Delta) \vdash^{\rho'}_L \mathsf{freeze}\;x\;\mathsf{in}\;e \Leftarrow \tau} \qquad \frac{\Psi \mid (\Phi \mathbin{;} @p \mapsto \mathsf{roShoutPage}(2^k, H(c))) \mathbin{;} \Delta \vdash^{\rho}_L e \Leftarrow \tau}{\Psi \mid \Phi \mathbin{;} ((@p \mapsto \mathsf{rwTwistPage}(2^k, c) :^{\mathsf{uniq}}) \ast \Delta) \vdash^{\rho}_L \mathsf{freezePage}\;p\;\mathsf{in}\;e \Leftarrow \tau}$$

5. **Localized `Umem` Spatial Frame Rule & Two-Level Merkle Re-Anchoring (`Frame-Umem`):**
   $$\frac{\Psi \mid \Phi \mathbin{;} \Delta_{\text{act}} \vdash^{\rho}_L e \Leftarrow \Delta_{\text{act}}' \otimes \tau}{\Psi \mid \Phi \mathbin{;} (\Delta_{\text{act}} \ast \Delta_{\text{frame}}) \vdash^{\rho}_L e \Leftarrow (\Delta_{\text{act}}' \ast \Delta_{\text{frame}}) \otimes \tau}$$
   - **At static typechecking time (`UmemView`):** $\Delta_{\text{frame}}$ is literally unchanged (`exclusive_leaf_view_strict_fpu`).
   - **At execution / ZK circuit lowering time (`ReanchoredFPU`):** every `.hole` ($\mathsf{emp}_\ast$) at an unopened sibling nibble $d' \neq d_{\text{act}}$ along the 1–3 guarded `CapNode` hops to $\Delta_{\text{act}}$ carries a 48-byte witness digest `blind(h_{d'})`, and updating $\Delta_{\text{act}} \mapsto \Delta_{\text{act}}'$ recomputes the root sponge from the 15 untouched sibling `48 B` digests per hop with **zero preimage bytes of $\Delta_{\text{frame}}$ opened**.

6. **Bank-Confined Async Yield, `core`-Graded Resumptions, & Live Cut-Point Migration (`Yield-Soon`):**
   Across `perform Call(cap, arg)` at a turn boundary, $\Delta$ must factor as $\Delta_{\text{released}} \ast \Delta_{\text{held}}$ where $\Delta_{\text{released}}$ restores all public `Bank_Floor` invariants `Inv` and $\mathsf{banks}(\Delta_{\text{held}}) \subseteq \{\mathsf{caller\_bank}\}$. If $\Delta_{\text{held}} = \mathsf{emp}_\ast$, the captured continuation has $\Gamma_{\text{cont}} = \mathsf{core}(\Gamma_{\text{cont}})$ and receives persistent multi-shot grade `!Resumption` in $\Phi$; otherwise it receives exact-once obligation grade `lin_!` stored in the caller's generational `SoonSlot(idx, gen)`. Because the parked frame is a first-order SSA tuple $(\mathit{region\_id},\; \Phi_{\text{live}} \mathbin{;} \Delta_{\text{held}})$ decoupled from AST preorder indices and kernel DMA rings (`InFlightLease` / `CancelingLease` remain quarantined in the fixed `Lair` lease steward), hot-swapping an underlying Houyhnhnm turtle or schema migrates parked resumptions in flight via a linear state migration $\Delta_{\text{held}} \multimap_L \Delta_{\text{held}}'$ paired with a contravariant reply adapter $\square(\mathsf{Resp}_{\text{new}} \multimap_L \mathsf{Resp}_{\text{old}})$ without aborting in-flight awaits.

---

### 4.4 Deterministic `DeLaM` Substructural Pattern Matching on $\square(\Phi \mathbin{;} \Delta \vdash_L \tau)$ — Zero Usage-Vector Search

Why does intensional `DeLaM` code inspection in $M_1$ suffer zero usage-vector search over $\square(\Phi \mathbin{;} \Delta \vdash_L \tau)$?

1. **Elimination of Implicit Multiplicative/Additive Ambiguity:**
   In flat QTT (`Ψ ; γ ⊢ e : τ`), an `ω` variable or `lin + lin = ω` sum lives in the *same* vector `γ` as `uniq` cells, so inverting `γ₁ + γ₂ ⊑ γ` on `(pair ?e₁ ?e₂)` branches $4^{|\Psi|}$ ways and admits no most-general unifier over an open context variable `g : Ctx_L`.
   In `AuroraCore`'s two-zone bunched normal form:
   - All `0`, `ω`, and `!roShoutPage` resources live in $\Phi$ and **broadcast identically without splitting** to every premise.
   - All grade transitions (`freeze`, `freezePage`, `let_borrow`/`unborrow`, and `Var-Φ` dereliction) are **explicit AST constructors**.
   - Therefore, **every atomic entry in the spatial bunch $\Delta$ has exact occurrence multiplicity $1$** across multiplicative subterms (`viewOp x x = none`)!

2. **Unique Bottom-Up Spatial Footprint & Functional Projection (`supp_*`, `π_S`):**
   For any open $L$ term $e$ (whose spliced `DeLaM` meta-variables `~u[σ]` carry their explicit linear domain slice $\mathsf{dom}(\sigma)$), its spatial support $\mathsf{supp}_\ast(e)$ computes in **one deterministic $O(|e|)$ bottom-up pass**:
   $$\mathsf{supp}_\ast(x \in \Phi) = \emptyset, \quad \mathsf{supp}_\ast(x \in \Delta) = \{x\}, \quad \mathsf{supp}_\ast(\mathsf{read}/{\mathsf{write}}\;@p) = \{@p\}, \quad \mathsf{supp}_\ast(\mathord{\sim}u[\sigma]) = \mathsf{dom}(\sigma)$$
   $$\mathsf{supp}_\ast(\mathsf{let\_cell}\;x = e_1\;\mathsf{in}\;e_2) = \mathsf{supp}_\ast(e_1) \uplus (\mathsf{supp}_\ast(e_2) \setminus \{x\}), \quad \mathsf{supp}_\ast(\mathsf{dmatch}\;x\;\mathit{brs}) = \{x\} \uplus \mathsf{supp}_{\text{common}}(\mathit{brs})$$
   Given any concrete or partially open bunch $\Delta$ and disjoint supports $S_1 \cap S_2 = \emptyset$ with $S_1 \cup S_2 = \mathsf{dom}(\Delta)$, the `UmemView` restriction $\pi_{S_i}(\Delta)$—which retains leaves in $S_i$ and replaces every leaf in $\Delta \setminus S_i$ by $\mathsf{emp}_\ast$ (`.hole`)—is **the unique decomposition** satisfying $\pi_{S_1}(\Delta) \ast \pi_{S_2}(\Delta) \equiv \Delta$!

3. **Functional `DeLaM` Pattern Inversion & $O(|\text{pat}|)$ ACUI Rewrite Checking:**
   When $M_1$ matches $c : \square(\phi \mathbin{;} \delta \vdash_L \tau_2)$ against a multiplicative constructor pattern such as:
   $$\mathsf{pat} \;=\; \square\big(\phi \mathbin{;} \delta \vdash_L \mathsf{let\_cell}\; x = \mathord{?e_1}[\phi \mathbin{;} \delta_1] \;\mathsf{in}\; \mathord{?e_2}[\phi \mathbin{;} \delta_2 \ast (x :^{\mathsf{uniq}} \mathord{?\tau_1})]\big)$$
   - **Pattern Typing:** Inversion binds fresh spatial context variables $\delta_1, \delta_2 : \mathsf{Ctx}_L^\ast$ alongside a single grade-`0` partition witness $\Pi : \mathsf{Split}(\delta;\; \delta_1, \delta_2)$ (**zero branching, zero search**).
   - **Runtime / NbE Reduction (`match` β-rule):** Evaluating the match on a quoted term $\mathsf{box}(e_1, e_2)$ computes $S_1 := \mathsf{supp}_\ast(e_1)$, $S_2 := \mathsf{supp}_\ast(e_2) \setminus \{x\}$ in $O(|e|)$ time and instantiates $\delta_1 := \pi_{S_1}(\Delta)$, $\delta_2 := \pi_{S_2}(\Delta)$ deterministically!
   - **Checking Rewritten Right-Hand Sides:** Any algebraic supercompiler or Perceus credit-fusion rule—for example, welding a freed `♢ k` credit with a matching-arity constructor allocation across an intervening pure `rwTwistPage` write:
     $$\square\big(\phi \mathbin{;} \delta_1 \ast \delta_2 \ast (d :^{\mathsf{uniq}} \diamondsuit k) \vdash_L \mathsf{dropCredit}\;d\;\big(\mathsf{let\_cell}\;w = \mathsf{op}(\mathord{?a}[\delta_1])\;\mathsf{in}\;\mathsf{alloc}\;c\;\vec{g}\;(\mathord{?b}[\delta_2, w])\big)\big)$$
     $$\longrightarrow \quad \square\big(\phi \mathbin{;} \delta_1 \ast \delta_2 \ast (d :^{\mathsf{uniq}} \diamondsuit k) \vdash_L \mathsf{let\_cell}\;w = \mathsf{op}(\mathord{?a}[\delta_1])\;\mathsf{in}\;\mathsf{reuse}\;d\;c\;\vec{g}\;(\mathord{?b}[\delta_2, w])\big) \quad (\text{when } c.\mathsf{runtimeArity} = k)$$
     typechecks in $M_1$ by decidable ACUI multiset cancellation of the linear context atoms $\{\delta_1, \delta_2, d :^{\mathsf{uniq}} \diamondsuit k\}$ (`UmemView.viewOp_comm` + `viewOp_assoc`) with zero backtracking.
