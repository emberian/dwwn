> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 03 — `displayed-self` Surface Toolchain, Git & Worktree Archaeology, Standalone `aurorac`, and Level-0 Homoiconic Self-Hosting

**Position in stack:** Surface elaboration, worktree & self-levitation archaeology, standalone self-hosted compiler architecture (`aurorac`), and runtime Level-0 homoiconic reflection inside live `Lair` nodes (`Archaeology 03`).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Sharing Shifts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging, NbE & Towers](../foundations/03-staging-nbe-and-supercompile.md) · [Foundations 04: Arrows & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Semantic OS 01: PanZk, SemVm & ZkAurora](../semantic-os/01-panzk-semvm-and-zklean.md) · [Semantic OS 02: Umem, seL4-RT & Resumptions](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Roadmap 03: Bootstrap & Oracle Answers](../protocols-and-roadmap/03-bootstrap-and-oracle-answers.md)

---

## 1. Primary-Source Audit of the `displayed-self` Surface Toolchain & Census

The `displayed-self` repository ships a zero-dependency executable surface language (`.gds`), CLI driver, and compile-time environment census spanning `3,755` lines across eight Lean 4 modules (`Main.lean`, `DisplayedSelf/CensusCheck.lean`, `DisplayedSelf/Census.lean`, `DisplayedSelf/Surface.lean`, and `DisplayedSelf/Surface/{Syntax,Parser,Elaborate,Pretty}.lean`), backed by `stdlib/prelude.gds` (`81` LoC) and ten executable test suites in `examples/*.gds`.

### 1.1 Module-by-Module Anatomy of `.gds`

| Module | LoC | Verified / Total Primitives | Exact Role & Boundary |
|---|---:|---|---|
| `DisplayedSelf/Surface/Syntax.lean` | 218 | `Pos`, `STerm` (78 constructors), `SDecl` (`importDecl`, `defDecl`, `checkDecl`, `evalDecl`), `SProgram` | Named abstract syntax tree for `.gds` covering graded binders, dependent intersections, ornaments, and phase-separated modules. |
| `DisplayedSelf/Surface/Parser.lean` | 1,053 | `tokenize` (`lexAux`), `parsePolyAtomWithTag`, `parseExpr`, `parseTerm`, `parseProgram` (`0` `partial`) | Fuel-bounded total lexer and recursive-descent parser with `line:col` errors, both ASCII (`w`, `->`, `-o`, `-0>`, `Pi`, `Sigma`, `Isect`) and Unicode (`ω`, `→`, `⊸`, `Π`, `Σ`, `ι`), and capture rejection on nested recursive `PolyDesc` macros. |
| `DisplayedSelf/Surface/Elaborate.lean` | 618 | `elabTermBi`, `wrapLetTelescope`, `countVarOcc`, `unshiftType1/2`, `elabProgram` (`0` `partial`) | Structural bidirectional surface-to-core elaborator resolving named binders to de Bruijn indices while calling `Core.Checker.inferTypeM` and `whnfCheck` to synthesize omitted grades, motives, and domains. |
| `DisplayedSelf/Surface/Pretty.lean` | 341 | `prettyTerm`, `prettyRTerm`, `prettyPolyDesc`, `prettyUsage`, `prettyHeapConfig`, `asNatLit`, `asRNat` | Precedence-aware de Bruijn pretty-printer for all `37` `Core.Term` constructors, erased `Core.RTerm` expressions, and physical `@addr :^q` heap traces. |
| `DisplayedSelf/Surface.lean` | 539 | `checkProgram`, `checkSource`, `diagnoseSurface`, `evalWithCount`, `evalDeepWithCount`, `collectHeapSteps` | Top-level program checker, post-rejection QTT diagnostic walker, deep value normalizer under constructors, and `Core.HeapSemantics` step tracer. |
| `Main.lean` | 326 | `check`, `eval`, `erase`, `heap` subcommands (`--prelude`), `loadProgramWithImports` (fuel 16) | CLI binary connecting `.gds` files directly to `Core.Checker`, `Core.EvalCheck.stepOpt`, `Core.Syntax.erase`, and `Core.HeapSemantics.heapStepOptAt`. |
| `DisplayedSelf/CensusCheck.lean` & `Census.lean` | 660 | `auditDeclarations`, `auditConstructiveDeclarations`, `headlineDeclarations` | Compile-time `#eval` kernel audit rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and user-declared axioms across every headline theorem. |

### 1.2 Surface Coverage vs. the 37-Constructor Core (`λ_GDS`)

Primary-source comparison between `DisplayedSelf/Core/Syntax.lean`, `DisplayedSelf/Core/Checker.lean`, and `DisplayedSelf/Surface/*` reveals an exact coverage boundary—along with two stale module docstrings that code inspection corrects:

1. **Exact Core Constructor Count (`37`, not `31` or `40`):**
   - `DisplayedSelf.Core.Term` defines **37** constructors:
     - *Variables, universes, and functions (5):* `var`, `univ`, `pi`, `lam`, `app`.
     - *Graded dependent products, sums, unit, empty, and identity (15):* `sigma`, `pair`, `letPair`, `eqTy`, `refl`, `eqElim`, `empty`, `absurd`, `unitTy`, `star`, `unitElim`, `sumTy`, `inl`, `inr`, `caseSum`.
     - *Parameterized positive containers, negative coinductive containers, and Forded indexed families (9):* `box`, `roll`, `indBox`, `nuBox`, `unfoldNu`, `outNu`, `ibox`, `iroll`, `indIBox`.
     - *Kopylov–Stump dependent intersections (4):* `isect`, `isectIntro`, `isectBase`, `isectFiber`.
     - *Lax partiality modality (4):* `comp`, `ret`, `bindComp`, `fixComp`.
   - `Core/Checker.lean`'s header still states *"covering all 40 core `Term` constructors"* (an artifact of an intermediate draft before constructor consolidation), while `Surface/Syntax.lean`'s header still states *"covering all 31 core `Term` constructors"* (written before `421bd2b` added the six `nuBox`/`unfoldNu`/`outNu` and `ibox`/`iroll`/`indIBox` constructors and parameterized `box`/`roll`/`indBox` by a uniform payload `Param : U_l`).
2. **What `.gds` Parses and Elaborates Today:**
   - **Full 31-constructor base fragment** with bidirectional type-and-grade inference: unannotated lambdas (`fun x => body`, `fun (x :^q) => body`), grade-inferred juxtaposition (`f a` reading `q` off `whnfCheck fTy`), value `let` (`let x = e in body` inferring `ω` vs `1` via `countVarOcc 0 body'` when `valUsage` is pure `0`), checking/synthesis pairs (`pair^q (a, b)`), motive-free `let (x :^q, y) =^r s in b`, `let () = u in b`, checking `inl a` / `inr b`, and motive-free `case^r s of inl x => l | inr y => b`.
   - **Built-in container & large-elimination sugar:** `Bool`/`true`/`false`, `Nat`/decimal literals/`succ`, `ifBool`, `dupBox P`, `foldBox P R step scrut`, arity-indexed `nary`/`naryTy`/`naryId`, `zeroNeOne`, `SelfUnit`/`selfStar`, and `SelfTrueBool`/`selfTrue`.
   - **Payload-polymorphic lists across universes:** `List A`, `nil A`, `cons A x xs`, and `mapList A B f xs` (where `elabTermBi` infers the universe levels `l₁, l₂` of `A` and `B` dynamically via `inferTypeAnyMode` and elaborates to `Core.PolarizedData.ListBox` = `.box ppolyList A`, enabling `def typeList : List U0 := cons U0 Bool (cons U0 Nat (nil U0))` in `examples/polarized_list.gds`).
   - **Zero-cost linear refinements & Diehl–Firsov–Stump ornaments (`Core.Refinement`):** `Refined A (x => P)`, checking-mode `refineIntro w h`, `.val` (`refineVal`), `refineProof (x => P) m`, `ListBool`, `VecBool n`, zero-cost `v2l n` and `l2v`, unconditional safe linear `vuncons n`, and unconditional `appL2appV n m`.
   - **Sterling–Harper phase-separated translucent modules & first-class open-recursive mixins (`Mixin.PhaseModule` + `stdlib/prelude.gds`):** `projStatic`, `WhereStatic A0 Pkg S`, `inStatic A0 (x => B) S impl`, and zero-cost `forgetManifest A0 Pkg S`; `OpenObj` and `DepMixin` (`idDepMixin`, `compDepMixin`, `doubleHookDepMixin`, `selectDepMixin`) are authored in pure `.gds` inside `stdlib/prelude.gds` with zero special parser tokens.
3. **What `.gds` Pretty-Prints vs. What Lacks General Surface Syntax:**
   - `Surface/Pretty.lean` formats all **37** `Core.Term` constructors, including `Nu P Pa`, `unfoldNu`, `outNu`, `IBox I Pa idx`, `iroll`, `indIBox`, and general payload-parameterized `Box P Pa`.
   - However, `Surface/Parser.lean` and `Surface/Elaborate.lean` hardcode `Pa = .unitTy` on bare `Box P` / `roll P` / `indBox P` (exposing general `Pa` only through `List A`) and have no parser productions yet for `Nu`/`unfoldNu`/`outNu`, `IBox`/`iroll`/`indIBox`, or `DisplayedSelf.FIP`'s `SkewRig` `{zero, uniq, lin, omega, bot}` and `CreditStore` `reuse` forms.

### 1.3 The Proto-Controlled-Unfolding Cliff Inside `Surface.checkProgram`

Lines `318–480` of `DisplayedSelf/Surface.lean` contain a revealing architectural discovery made during `.gds` scaling tests (`ca0a018`):

- Naive elaboration that substitutes earlier `def` bodies inline causes $O(2^n)$ AST blowup on chained definitions (`def c1 := addNat 1 1; def c2 := addNat c1 c1; ...`), burning `18.67 s` on a 16-definition chain (`scale_16_1.gds`).
- `Surface.checkProgram` solved the common case by partitioning top-level `def`s into two buckets:
  1. **Closed Type Aliases (`typeAliasDefs`):** Detected by `isTypeLevelType convFuel 8 tyCtx && scopedBelow 0 bodyCtx && scopedBelow 0 tyCtx` (reducing to `U_l` under up to 8 `Π` binders with no runtime context dependencies) and unfolded **transparently**.
  2. **Runtime Definitions (`ctx` + `telVals`):** Treated **opaquely** as contextual variables `.var i` in a growing `ω`-graded context `ctx`, checked once in $O(1)$ marginal context growth ($O(n)$ total program check time, `0.02 s` on `scale_16_1.gds`), and closed into executable terms via a linear-size shared let-telescope `wrapLetTelescope`.
- **The Cliff (`materializeInlineDefs`):** Whenever a single theorem needs definitional unfolding of *one* concrete runtime `def` (for example, proving `Eq Nat c1 2` by `refl 2`), the opaque contextual check fails—and `checkProgram` falls back to `materializeInlineDefs`, which **re-elaborates and inlines the entire upstream `defHistory` from scratch**!
- **Direct Lesson for `aurorac`:** `Surface.checkProgram` empirically rediscovered why neither "everything transparent" (Lean 4's 694-second / 32 GB `5c581f27d` wall) nor "all runtime defs unconditionally opaque with full-unfold fallback" suffices. Selective, transitive per-symbol **Controlled Unfolding** (`unfolding f1, f2`) is the exact missing primitive.

### 1.4 Compile-Time Axiom & Constructivity Census

`DisplayedSelf/CensusCheck.lean` walks `Lean.collectAxioms` over every declaration in `DisplayedSelf.Census.headlineDeclarations` at compile time, enforcing `allowedConstructiveAxioms := [``propext, ``Quot.sound]`:
- **`main` (`e1a0f8c`):** `511 / 511` constructive headline declarations (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
- **`wt-fip` (`793c51b`) & `wt-polarized` (`1f02bd9`):** Branched from `803028b` (`444` base declarations, prior to `IndRec`'s `+35` and `IndInd`'s `+32` on `main`), each adding `22` verified `Levitation*` declarations (`466 / 466` each; `27` distinct new `Levitation*` theorems in their union).
- **Combined Repository Total:** **`538` strictly constructive machine-checked headline theorems** across all branches.

---

## 2. Git Evolution & Audit of All Sibling Worktrees

The `displayed-self` repository evolved across twelve focused commits and feature branches between `de3f8ea` and `e1a0f8c` / `793c51b`, coordinated across `main`, four primary sibling worktrees (`wt-compress`, `wt-docs`, `wt-fip`, `wt-polarized`), and two focused normalization/completeness sub-worktrees:

| Worktree / Branch | Head Commit | Merge Status vs `main` | Key Modules & Mechanized Contributions |
|---|---|---|---|
| `displayed-self` (`main`) | `e1a0f8c` | `HEAD` (`origin/main`) | Complete Parts I–IV (`Audit`, `Functorial` incl. `IndRec` & `IndInd`, 37-ctor `Core` incl. `OpenNorm` & `CheckerComplete`, `Mixin`, `FIP`, `Bridge`, `Surface`, `511`-theorem `Census`). |
| `displayed-self-wt-compress` (`feat/indind`, preceded by `spike/compress` `ca0a018`) | `e2282e4` | **Merged** into `main` at `e1a0f8c` | `DisplayedSelf/Functorial/IndInd.lean` (`2,369` LoC): 4-sort finitary inductive-inductive intrinsic dependent calculus (`Ctx`, `Sub`, `Ty`, `Tm`). Earlier `spike/compress` (`ca0a018`) landed `Refinement.lean` ornaments, `PhaseModule.lean`, `TelescopeBridge.lean`, and $O(n)$ `.gds` elaboration. |
| `displayed-self-wt-docs` (`feat/latex-leanquote`) | `c023c08` | **Unmerged** (`+5,705 / -43` LoC over `main`) | `paper/leanquote/*` (`LeanQuoteExport.lean`, `424` LoC) + two complete `.olean`-quoted ACM papers: `paper1-audit/main.tex` (`815` LoC) and `paper2-gds-gmix/main.tex` (`662` LoC). |
| `displayed-self-wt-polarized` (`feat/levitation`, preceded by `spike/polarized` `1bd4331`) | `1f02bd9` | **Unmerged** (`+1,493` LoC over `803028b`) | `DisplayedSelf/Core/{Levitation,LevitationConv,LevitationDeriv,LevitationDup}.lean`: internal first-class descriptions `DescTerm`, self-code `descCode`, predicative `MuLev`, linear `derivCode`, linear raw-tree duplicator `dupRawFn`, `rawElim0`, and abstract shape-preservation `shapeQAbs`. |
| `displayed-self-wt-fip` (`feat/levitation-self`, preceded by `feat/fip-reuse2` `7271104`) | `793c51b` | **Unmerged** (`+2,394` LoC over `803028b`) | Shares `Levitation`, `LevitationConv`, `LevitationDeriv` with `wt-polarized` and adds `DisplayedSelf/Core/LevitationSelf.lean` (`1,404` LoC): **self-levitation** (`DescTerm ⇄ MuLev 0 descCode 1` with `descCode_self_levitates_steps`). |
| Sub-worktrees (`OpenNorm` `0218fd3`, `CheckerComplete` `3bf2f97`) | `0218fd3` / `3bf2f97` | **Merged** via `spike/polarized` (`5204330`) | Kripke logical relation for open normalization + decidable conversion, and bidirectional checker completeness modulo `RNormalizingIsect` (with two-sided sharpness `OpenErasure.closed_isectIntro_completeness_fails` on `D3 = (λx.xxx)(λx.xxx)`). |

### 2.1 Inside `wt-compress` (`feat/indind` & `spike/compress`)

Two results from the `compress` worktree lineage directly shape `AuroraCore`:

1. **Why Kopylov Function-Records Were Retired (`1a44681` $\to$ `ca0a018`):**
   - `1a44681` built `Mixin/KopylovRecord.lean` (`696` LoC), encoding multi-field dependent records via dependent intersections of label-indexed functions `{ℓ : A}`—and immediately proved the **QTT Linear Function-Record Impossibility Theorem** (`kopylov_pi_record_forces_omega`, `kopylov_pi_record_no_linear_projection_pair`): extracting two fields from an additive intersection `A & B` duplicates the underlying witness, forcing grade `ω` and breaking linear custody!
   - `ca0a018` purged `KopylovRecord.lean`, formalized exact additive-vs-multiplicative separation (`additive_both_projections_require_omega` vs unboxed `0`-grade `Σ` / `Refined`), and proved the **Meta-to-Object Telescope Commuting Square** (`TelescopeBridge.reify_applyMixin_commutes_steps`).
2. **Finitary Induction-Induction Without Axiom K or Quotient Bootstrapping (`IndInd.lean`, `2,369` LoC):**
   - Formalizes an equation-free Altenkirch–Kaposi 4-sort intrinsic dependent calculus (`IIAlg`: `Ctx`, `Sub`, `Ty`, `Tm` with explicit `oneSub` and `uSub`) inside plain inductive types via Kaposi–Kovács–Lafont (`LMCS 2020`): annotated raw syntax (`PreCtx`, `PreSub`, `PreTy`, `PreTm` built from `IMu`) paired with `Prop`-valued well-formedness fibers (`WfCtx`, `WfSub`, `WfTy`, `WfTm`).
   - Defines the dependent eliminator `elimII` via functional/total graph recursion so its $\beta$-computation laws (`elim_snoc`, `elim_extSub`, `elim_pi`, `elim_q`, `elim_lam`, `elim_app`, `elim_codePi`) hold **definitionally by `rfl`**, proves `iiInitiality_equiv_unique_displayed_sections`, decides well-formedness (`decWfCtx`, `decWfTm`), and evaluates terms in `stdModel` (`evalII_beta` by `rfl`, `ii_consistent`).

### 2.2 Inside `wt-docs` (`feat/latex-leanquote`)

`wt-docs` integrates `leanquote` (`paper/leanquote/lean/LeanQuoteExport.lean`) directly against compiled `.olean` files so neither paper contains hand-copied theorem signatures:
- **Paper I (`paper1-audit/main.tex`):** *What Breaks When Self Types Meet Graded Dependent Types, and What Must Be Polarized: A Mechanized Audit*—distilling the four core laws: (i) keep general recursion out of conversion, (ii) separate positive data from negative computation, (iii) isolate `0`-mode type formation from runtime multiplicities, and (iv) replace transient self-equations with zero-cost dependent intersections and structured mixins.
- **Paper II (`paper2-gds-gmix/main.tex`):** *Polarized Quantitative Type Theory with Zero-Cost Refinements, Phase-Separated Mixins, and In-Place Reuse*—presenting $\lambda_{\mathsf{GDS}}$, $\lambda_{\mathsf{GMix}}$, the dual logical relations (closed operational reducibility for consistency/canonicity/parametricity vs open Kripke `ParRed` for normalization/decidable conversion), the sharpness of `syntacticIsect`, and `DisplayedSelf.FIP`.

### 2.3 Inside Unmerged `wt-polarized` & `wt-fip`: Internal Self-Levitation (`Levitation*.lean`)

The single highest-leverage archaeological find across the sibling worktrees is the unmerged `Levitation` suite (`wt-fip` `793c51b` + `wt-polarized` `1f02bd9`, `2,903` combined LoC), which achieves **Chapman–Dagand–McBride–Morris levitation inside the untouched 37-constructor `λ_GDS` core**:

1. **First-Class Descriptions & Self-Code (`Levitation.lean`):**
   - `DescTerm := .box ppolyDesc .unitTy : U₀` internalizes the six `PPolyDesc` constructors (`voidCode`, `unitCode`, `paramCode`, `recCode`, `sumCode`, `prodCode`), together with `reifyPPoly : PPolyDesc → Term` and **its own description code** `descCode := reifyPPoly ppolyDesc : DescTerm` (`descCode_typed`).
2. **Universal Raw Tree + `0`-Graded Shape Fiber (`RawNode`, `WfShape`, `MuLev`):**
   - `RawNode A := .box ppolyRaw A` represents arbitrary positive trees (`rUnit | rParam a | rInl t | rInr t | rPair t₁ t₂ | rRoll t`, where `rRoll` marks recursive knots), `shapeOfRaw l A : RawNode A -0> RawShape` projects out payloads at mode `0`, and `WfShape : DescTerm -0> DescTerm -0> RawShape -0> U₀` checks well-formedness against `(d_root, d_cur)` by double catamorphism (`foldBox` + `indBox`).
   - The levitated fixpoint former:
     $$\mathsf{MuLev}\;\ell\;d\;A \;:=\; \mathsf{Refined}\;(\mathsf{RawNode}\;A)\;(\lambda x \Rightarrow \mathsf{WfShape}\;d\;d\;(\mathsf{shapeOfRaw}\;\ell\;A\;x))$$
     is **predicative with zero universe bump** (`MuLev_wf : d :^0 DescTerm → A :^0 U_l → MuLev l d A :^0 U_l`) and **zero-cost at runtime** (`muLev_zero_cost`: `erase (muLevIntro l d A w h) = erase w` and `erase (muLevVal m) = erase m` by `rfl`!).
3. **Universe-Internal Linear Symbolic Differentiation & Raw Duplication (`LevitationDeriv.lean`, `LevitationDup.lean`):**
   - `derivCode : DescTerm ⊸ DescTerm` computes the formal Huet zipper derivative $\partial P$ *as a closed linear term inside `λ_GDS`* (`derivCode_typed`, `derivCode_reify_steps : Steps (derivCode (reifyPPoly P)) (reifyPPoly (derivPPoly P))`), using linear `dupDesc` and `discardDesc`.
   - `dupRawFn l : Π (A :^0 U_l), (A ⊸ A ⊗^1 A) →_ω RawNode A ⊸ RawNode A ⊗^1 RawNode A` and `shapeQAbs l` (via `rawElim0 l`) prove internally at mode `0` that duplicating a raw tree preserves `shapeOfRaw`—and therefore preserves `WfShape` for every levitated datatype `MuLev l d A`!
4. **Closed Self-Levitation Round-Trip (`LevitationSelf.lean`, `1,404` LoC):**
   - Constructs linear reflection `descToMuLev : DescTerm ⊸ MuLev 0 descCode 1` and cursor-threaded linear decoder `muLevToDesc : MuLev 0 descCode 1 ⊸ DescTerm` (which reads only `refineVal` and never touches the `0`-graded proof!), proving:
     - `descToMuLev_descCode_typed : HasQType [] [] (descToMuLev descCode) (MuLev 0 descCode .unitTy)`
     - `muLevToDesc_descToMuLev_steps : ∀ P, Steps (muLevToDesc (descToMuLev (reifyPPoly P))) (reifyPPoly P)`
     - `descCode_self_levitates_steps : Steps (muLevToDesc (descToMuLev descCode)) descCode`

This mechanized self-levitation theorem demonstrates that a polarized graded core with `0`-mode dependent refinements **needs no external inductive schema generator and no infinite meta-type hierarchy to host its own datatype universe**.

---

## 3. Comparative Foundations Audit: `Obend.Lower.ExprCAM`, `AnTT`, and `Obend.Judge.Genealogy`

Designing `AuroraCore`'s standalone self-hosted toolchain (`aurorac`) draws directly on three sibling artifacts—retaining their speed breakthroughs while eliminating every failure mode documented in their post-mortems.

### 3.1 `Obend.Lower.ExprCAM`: 64-Bit Fast-Filter Summaries + Explicit 32-Bit Handles

In `obend/lean/Obend/Lower/ExprCAM.lean`, DAG expressions intern bottom-up into a ghost-free Content-Addressable Memory pool (`ExprCAM`):
- **Packed 64-Bit Summary Word (`CamWord64`):** Packs `tag (4b) | looseBVar (1b) | hasFVar (1b) | hash26 (26b) | left (16b) | right (16b)` with machine-checked round-trip bijection `unpack_pack_camWord64` (by `bv_decide`).
- **1-Cycle Closed-Subterm Bypass (`exprCam_looseBVar_flag_sound`):** Proves bit `59` equals `hasLooseBVar e`, and whenever `false`, both `instantiate1 e arg = e` and `liftLooseBVars 0 delta e = e` hold identically—eliminating $O(|e|)$ tree walks during $\beta$-substitution under binders.
- **1-Cycle Structural Equality (`exprCam_eq_iff_handle_eq`):** Canonical bottom-up deduplication reduces deep structural equality to handle comparison `h1 == h2`.
- **Critical Scaling Lesson Already Inside `ExprCAM.lean`:** Packing child pointers solely into `16`-bit fields (or Cantor-pairing ternary `letE` children) hit a `181`-node / `65,536`-entry ceiling. `CamSlotEntry` resolved this by pairing the `64`-bit `CamWord64` fast-filter summary with explicit `UInt32` `(symId, child0, child1, child2)` fields and proving topological ordering (`SlotKeyChildrenBounded i s.key`).

### 3.2 `AnTT` vs. `Obend`: Five Speed Levers and Five Soundness Post-Mortems

Inspecting `AnTT`'s published architecture (`overview.md`, `parallelism.md`, `primer-tactics.md`, `sealed.md`, `judge.md`, `s4-bidirectional-rules.md`) alongside our December 2026 comparative audit isolates why `AnTT` checks `401,565` declarations (`11,162` modules) on `16` cores in `6` minutes—and why `AnTT` suffered **`591` trunk wrong-yeses (`31` false statements, `8` still open)**:

| Mechanism in `AnTT` | What Worked (Adopt & Upgrade in `aurorac`) | What Broke in `AnTT` (Eliminate Structurally in `aurorac`) |
|---|---|---|
| **1. Opaque-by-Default Controlled Unfolding (`sealed.md`, `TT_P`)** | Every `def x : S := M` elaborates to proposition symbol `symbol @{x} ≤ ψ'` and `sealed x : S [@{x} ↦ x.@unfolding *]`. Mentions neither read `M` nor unfold `x` unless `Ψ` entails `@{x}`, preventing accidental unfolding explosions and decoupling downstream caches from upstream bodies. | `AnTT` embedded symbols inside a 500k-LoC cubical Kan (`coe`/`hcom`/`V`) framework where normalization with symbols has **zero published proof** (`sealed.md:116`), and its `R4.14.6` auto-retry guesses up to 16 longer `unfolding` lines behind the user's back. `AuroraCore` has **zero cubical Kan overhead** (`Roadmap 03 Q17`), making `TT_P`'s MLTT normalization & unsealing erasure (`Υ ↦ ⊤`) apply directly. |
| **2. Per-Definition Work-Stealing + Verifying Traces (`parallelism.md`)** | Unit of parallelism is one definition on a share-nothing worker pool (`Worker::check`) with **task-local** value/memo tables (avoiding cross-task memo leaks!) and a Shake-style **verifying trace** recording interface hashes mentioned + body hashes actually unfolded at the single unfolding choke point. | **`21` false statements and `84` stale-yes bugs came from the cache:** cached items were admitted *untyped* without a completeness proof on recorded reads, and `parallelism.md` measured that atomic `Arc` reference-count writes on shared table headers burned **25% of check time at 32–48 threads**. `aurorac` eliminates `Arc` headers via `SkewRig` `uniq ⟶ omega` freezing and proves `trace_sound_exact` (`Obend.Slot.read_blocked_exact`). |
| **3. Axiom & Interface Pinning (`overview.md`, `C93/C104/C116/E280`)** | `antt-core --show` rechecks finished core items without the 410k-LoC elaborator. | `--allow-axioms` trusted axioms **by bare name**: if operator fixity, implicit elaboration, or `unfold … in` shifted what an axiom's text meant (`C116`, `E280`), or a facade dropped transitive axioms (`C104`), `⊥` passed! `aurorac` adopts `Obend.Judge.Genealogy`'s law: axioms and floors are **pinned by canonical `AuroraCAM` statement digest**, and every `iface_hash` commits transitively to its exact `axiom_cone_hashes`. |
| **4. Kernel Evaluation Speed (`judge.md`)** | Flat arenas (`AppendVec` + task scratch overlay `Terms::over` with IDs `≥ 2^30`), bitmask variable occurrence filters, and hash-consing. | `antt-judge` (`17,238` LoC) packed **~60 unverified stateful speed devices** (`Remembered calls`, `Attempts given up`, self-patching `PROJ`/`RECURS` bytecode) plus unchecked 32-bit counters—producing **4 closed kernel proofs of `⊥`** (`J2`–`J5`: two from speed devices, two from 32-bit integer truncation!). `aurorac` keeps the kernel `< 1,500` LoC (`0` ad-hoc heuristics, checked 64-bit bounds) and offloads heavy equational/arithmetic work to verified `CertCut` regions. |
| **5. Tactics as Stateless Bidirectional Terms (`s4-bidirectional-rules.md` §4.13)** | No stateful `MetaM` proof scripts: `rw`, `simp` (`ruleset`), `grw`, `cc`, `omega`, `grind`, `first_of` are pure expression forms checked against `(Γ, Goal)` with per-call fuel ceilings (`10^7` steps) and hover-minimized lemma lists. | `148` trunk tactic-drift bugs (choices shifting with binder spelling, cache state, or empty-type `η`), `cc`/`omega` ballooning to `4 GiB` building raw proof terms, and **no way to write tactics in AnTT itself**. `aurorac` enforces canonical de Bruijn `AuroraCAM` matching, emits compact `CertCut` nodes for `lrat`/`farkas`/`grobner`/`eqsat`/`mbp`, and supports untrusted user tactics natively via Level-0 homoiconic `TypedCode`. |

---

## 4. Architecture of `aurorac` / `aurorac-micro` (Hosted in Lean 4.37+, Zero-GC Runtime Target)

> **Updated Host Decision (`2026-12-19`):** Per Ember's locked decision (*"I think we'll stick to lean for this development, then"*), Lean 4.37+ (`module` / `public section` / `@[expose]`) remains our permanent interactive host proof assistant; the standalone zero-GC compiler/checker pipeline below compiles `AuroraCore` out of Lean 4.37+ into `ZkAurora` (12-region `.sembook`), `< 150 KB` `aurorac-micro` (resident on-device `Lair` checker/stager), and standalone Rust `aurorachk`—eliminating Lean's boxed runtime and C++ LCNF compiler from deployed targets without replacing Lean 4 for human/agent proof authoring.

### 4.1 Three-Step Non-Circular Bootstrap Cutover

```
  ┌─────────────────────────────────────────────────────────────────────────┐
  │ STAGE 0 (Inside Lean 4.37 — 0 Mathlib, 0 Classical.choice, 0 sorryAx)   │
  │  • Kernel A (~2,200 LoC pure total AuroraCore checker + metatheory)     │
  │  • Kernel B (~1,800 LoC standalone Rust, #![forbid(unsafe_code)], 0 dep)│
  │  • aurorac source (Parser + BiElab + ControlledUnfold + NbE + C99Emit)  │
  │    authored in AuroraCore M_0 → L[Σ_word, SkewRig]                      │
  └───────────────────────────────────┬─────────────────────────────────────┘
                                      │ Stage M_0 → L via Wood LNL NbE;
                                      │ verify .aur bundle in BOTH Kernel A & B;
                                      │ emit runtime-free C99 (0 GC, 0 refcounts)
                                      ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │ GENERATION 1 (Standalone Native Binary `aurorac-gen1`)                  │
  │  • Compiles `aurorac/*.aursrc` directly from source (zero Lean 4!)      │
  │  • Emits `aurorac_gen2.aur` + `aurorac_gen2.c`                          │
  └───────────────────────────────────┬─────────────────────────────────────┘
                                      │ Bit-for-bit fixed-point gate + SydTv ELF check
                                      ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │ GENERATION 2 (`aurorac` Self-Hosted Fixed Point)                        │
  │  • BLAKE3(aurorac_gen1.aur) == BLAKE3(aurorac_gen2.aur)                 │
  │  • Re-verified from scratch by independent Rust Kernel B (`aurorachk`)  │
  │  • Lean 4 permanently retired from build graph and TCB                  │
  └─────────────────────────────────────────────────────────────────────────┘
```

No binary ever certifies itself: Stage-0 `Kernel A` (backed by Lean's kernel) and standalone Rust `Kernel B` jointly certify `aurorac_gen1.aur`; Generation-2 fixed-point determinism proves `aurorac-gen1` reproduces the exact certified `.aur` DAG bit-for-bit; and `Kernel B` (`aurorachk`) remains a permanent 1,800-LoC diversity checker on every CI and release artifact.

### 4.2 `AuroraCAM`: 128-Bit Cache-Aligned Hash-Consed DAG Arena

Upgrading `Obend.Lower.ExprCAM` for million-declaration workspaces while preventing `AnTT` `J4`/`J5` 32-bit wraparounds, `aurorac` stores every AST and ANF node as a **fixed 16-byte (`2 × Word64`) `CamNode128`** (4 nodes per 64-byte CPU cache line), related to the pure inductive specification `CoreTerm` by `DataRefinement` (`SlotRealizesTermAt`):

```
Word 0 — CamSummary64 (64-bit 1-cycle fast filter & metadata):
┌──────────┬───────────┬────────┬────────┬────────┬──────────────────┬──────────────────┐
│ [63:58]  │  [57:55]  │  [54]  │  [53]  │  [52]  │     [51:36]      │     [35:0]       │
│ tag (6b) │ grade(3b) │ looseB │ localF │ sealSym│ maxLooseBVar(16b)│   hash36 (36b)   │
└──────────┴───────────┴────────┴────────┴────────┴──────────────────┴──────────────────┘

Word 1 — CamPayload64 (64-bit topological child / spine handles):
┌────────────────────────────────────────┬──────────────────────────────────────────────┐
│             [63:32]                    │                   [31:0]                     │
│     left : UInt32 (handle / symId)     │     right : UInt32 (handle / spineRunIdx)    │
└────────────────────────────────────────┴──────────────────────────────────────────────┘
```

1. **Four 1-Cycle Hardware/Software Bypasses in `CamSummary64`:**
   - `looseB` (`bit 54`): `1` iff any de Bruijn variable is loose (`depth 0`). When `0`, `subst`, `instantiateAt`, and `rename` return `handle` in **1 cycle** (`exprCam_looseBVar_flag_sound`).
   - `maxLooseBVar` (`bits [51:36]`, saturating at `0xFFFF`): exact binder-depth ceiling $\max\{i - d \mid \mathsf{bvar}(i) \text{ at binder depth } d\}$. Even on **open** subterms, `instantiateAt cutoff arg h` returns `h` in **1 cycle** whenever `cutoff > node.maxLooseBVar`!
   - `sealSym` (`bit 52`): `1` iff any Controlled-Unfolding sealed constant or `Υ` symbol occurs inside the subtree. Subtrees with `sealSym == 0` are invariant across all unfolding phases `Ψ`, allowing conversion and WHNF memo entries to skip phase-entailment rechecks.
   - `grade` (`bits [57:55]`): caches mode/grade summary (`Mode.zero` contemplative vs `SkewRig` `FIPGrade`), enabling $O(1)$ `G → L` / `M_0 → L` non-interference gating.
2. **Overflow-Safe 32-Bit Handle Partition (`SharedCAM` vs. Task `ScratchCAM`):**
   - Handles `0 .. 2^31 - 1` (`bit 31 == 0`, up to `2.14` billion shared nodes = `34.3 GiB`) address the immutable published `SharedCAM`.
   - Handles `2^31 .. 2^32 - 2` (`bit 31 == 1`) address the worker thread's private `ScratchCAM` overlay (`CamOverlay`), used for transient read-backs, NbE normalizations, and rejected tactic tries during a single declaration check.
   - Handle `0xFFFF_FFFF` is the reserved sentinel; any allocation reaching `2^31` (shared) or `2^31 - 1` (scratch) returns a checked `Except.error .arenaCapacityExceeded`—**zero unchecked 32-bit wrap**.
3. **Zero-Relocation `.aur` Mapping:**
   - Because `internTerm` enforces `child < parent` (`SlotKeyChildrenBounded`), a compiled `.aur` module stores its reachable `CamNode128` slice in topological order with a compact header table mapping external `ConstId` imports by content digest. Loading a module is a single linear `mmap` / slice rebase (`< 0.3 s` per `5M` nodes, with no fixed-base-address pointer compaction).

### 4.3 `SkewRig` Zero-GC Memory Architecture (Zero `Arc` Contention)

`aurorac` compiles through `AuroraCore`'s `L[Σ_word, SkewRig]` discipline (`DisplayedSelf.FIP.{SkewRig, GIDesc, DerivativeFIP, CreditStore}`), eliminating both garbage collection and Lean/`AnTT` reference-count traffic:

1. **Zero-Copy Arena Freezing (`uniq ⟶ omega`):**
   - In Phase A (sequential/pipelined declaration preparation), the driver owns the tail segment of `SharedCAM` at grade `uniq`, mutating open-addressing hash-cons buckets in place.
   - Calling `publishBlock` applies the `SkewRig` freeze coercion `SubFIP .omega .uniq`: the published prefix `[0 .. published_len)` becomes an immutable `omega` (`!roShoutPage`) view shared across all worker threads with **zero atomic reference-count increments or decrements** on node reads (eliminating `AnTT`'s 25% 48-core cache-line bottleneck).
2. **In-Place `CreditStore` Reuse & Zero-Stack Huet Zippers Inside Workers:**
   - Each worker thread owns one `uniq` `WorkerSlab` (`ScratchCAM` + `NbEStore` + `CreditPool`).
   - Tree-transforming passes (slotted e-graph `ExactStep` replay, ANF commuting conversions, pattern compilation) traverse `GIDesc` syntax via symbolic derivative zippers (`DerivativeFIP.ZipGIDesc`). By `compile_frame_arity` and `hasTy_reuse_of_frame`, matching a `uniq` $k$-word constructor yields credit `♢ k`, immediately spent by `reuse` to write the suspended zipper frame in the exact same physical slot—**zero heap allocation and zero call-stack recursion** (`tree_zipper_fip_total`).
   - At declaration completion, only the `(Verdict, UnfoldTrace)` value (`≤ 512 B` typical) escapes; the worker's `uniq` `ScratchCAM` and `NbEStore` reset their bump cursor to `0` in **one store instruction**.

### 4.4 Controlled Unfolding + Provably Complete Recorded-Read Traces

`aurorac` combines Gratzer–Sterling–Angiuli–Coquand–Birkedal Controlled Unfolding (`TT_P`) with `Obend.Slot` exact dependency tracking:

1. **Opaque-by-Default Declarations & Transitive Symbol Semilattice:**
   - Every top-level `def f : A := body` ( optionally preceded by `unfolding g₁, …, gₖ`) elaborates into:
     - Proposition symbol `Υ_f` with static semilattice bound `Υ_f ≤ Υ_{g₁} ∧ … ∧ Υ_{gₖ}` (`abbrev` aliases set `Υ_f := Υ_{g₁} ∧ … ∧ Υ_{gₖ}`, or `⊤` when empty).
     - Signature check `Ψ_global ; ⊥_sym ; · ⊢_{M_0} A : U_ℓ` under **empty** unfolding phase `⊥_sym` (unless explicit `unfold … in` wraps a subterm of `A`), guaranteeing that `f`'s public type meaning never shifts when `body` changes.
     - Body check `Ψ_global ; {Υ_{g₁}, …, Υ_{gₖ}} ; · ⊢_{m} body ⇐ A`.
     - Sealed kernel entry `sealed f : {A | Υ_f ↪ body}`.
   - Transitive entailment `Ψ_active ⊢ Υ_c` compiles per declaration to a dense roaring-bitset test (`1` bit-test per folded call head).
2. **Two-Port Pure Environment & Mechanized `trace_sound_exact`:**
   - During `Worker::check(d)`, the kernel accesses the global environment **exclusively** through two pure accessor functions:
     - `readIface(c : ConstId) : Option IfaceRecord` — logs `(c, .iface, c.iface_hash)`.
     - `openSealedBody(Ψ_active, c : ConstId) : Option CamHandle` — returns `none` when `Ψ_active ⊬ Υ_c` (keeping `c` a rigid neutral head compared in 1 cycle by `ConstId` + spine handles); when `Ψ_active ⊢ Υ_c` and WHNF/conversion actually forces `c`, logs `(c, .body, c.body_hash)` and returns `c.body_handle`.
   - **Content-Hashed Axiom Cones (Closing `AnTT` C93/C104/C116/E280):**
     $$\mathsf{iface\_hash}(d) \;:=\; \mathsf{BLAKE3}\big(\mathsf{tag},\; \mathsf{mode},\; \mathsf{canonDag}(A_d),\; \mathsf{bound}(\Upsilon_d),\; \mathsf{merkleSet}(\{(a, \mathsf{iface\_hash}(a)) \mid a \in \mathsf{Axioms}(d)\})\big)$$
     An axiom's identity *is* its `(name, iface_hash)` pair. Changing an operator fixity, an implicit argument, or an `unfold … in` inside or beneath an axiom changes `iface_hash(a)`, invalidating every downstream trace and refusing any `--allow-axiom` grant pinned to the old digest.
   - **Exact Cache Soundness Theorem (`trace_sound_exact`):** Because each task runs on an isolated `uniq` `NbEStore` (zero cross-task memo sharing) and reads globals solely through `(readIface, openSealedBody)`, structural induction on `checkCore` proves `Obend.Slot.read_blocked_exact`:
     $$\forall E_1\;E_2\;d,\quad \big(\forall (c, k, h) \in \mathsf{Trace}(E_1, d),\; \mathsf{lookup}(E_2, c, k) = h\big) \;\longrightarrow\; \mathsf{checkCore}(E_1, d) = \mathsf{checkCore}(E_2, d)$$
3. **Static Work-Stealing DAG Without Mid-Kernel Blocking:**
   - Because every unfolded dependency of `d` must lie in the transitive entailment cone of `d`'s syntactic `unfolding` header (plus any `abbrev`s mentioned), the exact task dependency DAG is known **before** Phase B starts. Workers run lock-free to completion without blocking mid-conversion on unfinished futures.

### 4.5 Immutable Bidirectional Tactic Combinators + `CertCut` Emission

`aurorac` eliminates stateful tactic scripts in favor of pure, deterministic, fuel-bounded bidirectional term combinators:

$$\mathsf{tacCheck} : \mathsf{TacId} \to \mathsf{TacArgs} \to \mathsf{StepsCap} \to (\Psi_{\text{ro}}, \Psi_{\text{unfold}}, \Gamma, \mathsf{Goal} : \mathsf{CamHandle}) \to \mathsf{Except}\;\mathsf{TacRefusal}\;(\mathsf{CamHandle} \times \mathsf{UsedEntries})$$

1. **Zero Drift & Zero Ambient Mutation:**
   - `tacCheck` and `tacSynth` (`rw L at h`, `simp L at h`) operate on canonical de Bruijn `AuroraCAM` handles, cannot solve metavariables outside their own argument list (`own blanks` only), take an immutable per-call step ceiling (`default 10^7`, unaffected by CLI flags), and refuse open goals in any public signature or `abbrev` position.
   - Every refusal returns structured data (`TacRefusal.stuckOnSealed [f₁, f₂]`, `RewriteNoOccurrence`, `StepCeilingExceeded`), and every success reports `UsedEntries` so `aurorac info` minimizes `ruleset` lists automatically without speculative re-execution.
2. **Dual Lowering (Core Proof Terms vs. `CertCut` Nodes):**
   - *Equational & structural combinators* (`rw`, `rw⁻¹`, `simp`, `grw`, `assumption`, `first_of`, `ind_cases`) construct compact `AuroraCAM` proof terms (`eqElim`, `indBox`, `Conv`) rechecked by `Kernel A & B`.
   - *Algebraic & bitvector decision combinators* (`bv_lrat`, `omega_farkas`, `ring_grobner`, `eqsat_cc`, `mbp_equiv`) run untrusted native solvers in `uniq` scratch memory and emit a constant-size **`CertCut(judge_id, goal_handle, cert_bytes)`** node!
   - Notice `goal_handle` is the **exact `AuroraCAM` handle of the goal `Goal`** (never a re-parsed side query), structurally blocking unconstrained-variable vacuity bugs while keeping proof terms kilobytes instead of gigabytes and replayable inside `ZkAurora` in `< 0.83 s`.

---

## 5. Level-0 Homoiconic Self-Reflection: Collapsing the Infinite `M_s` Tower

### 5.1 Why Static `M_0 < M_1 < M_2 < ...` Fails Live `Lair`s—and the Four Paradox Barriers

A purely compile-time meta-hierarchy `M_0 < M_1 < M_2 < ...` (`DeLaM` stage indices $s \in \mathbb{N}$) suffices for batch compilation, where all `M_{s \ge 1}` meta-programs normalize away before shipping a fixed `L` binary. It fails for a live Houyhnhnm `Lair` ([Foundations 03 §5](../foundations/03-staging-nbe-and-supercompile.md), [Semantic OS 02](../semantic-os/02-umem-sel4rt-and-resumptions.md)):
- At runtime, an autonomous `Lair` must dynamically wrap an activity in a capability-honeypot turtle $T_1$, later wrap $T_1$ in a deterministic causal-replay monitor $T_2$, wrap $T_2$ in a veiled `ZkAurora` compliance prover $T_3$ ($n$ levels deep, chosen dynamically at runtime!), or pause a live `Cell` at a `SoonSlot` cut-point, decompile its physical state $c : C \mapsto \alpha(c) : A$, supercompile a brand-new hardware/ZK turtle $I' : A \to C'$ **on the device**, verify $I'$, and hot-swap it in milliseconds without calling an external cloud compiler.
- Freezing $s \le s_{\max}$ at build time bounds runtime tower height; duplicating syntax across `M_1, M_2, ...` forces stage bifurcation.

Conversely, collapsing all stages naively into unguarded `Type : Type` or total same-universe `eval : Code A → A` hits **four mechanized impossibility theorems** proved across `displayed-self` and `obend`:
1. **Unstratified Tarski Self-Code Paradox (`DisplayedSelf.Functorial.IndRec.no_unstratified_tarski_self_universe`, `TU.no_self_code`):** A single universe `U_0` closed under `Π` cannot have a total decoding `El : Code → U_0` containing a code for `U_0` itself.
2. **Negative Function-Space Absorption (`DisplayedSelf.Functorial.Dilemma.no_surjection_desc_adt_to_fun`, `Audit.PiSigmaSelf.curry_paradox_lambda_guarded`):** Positive `GIDesc` syntax trees cannot embed semantic negative function spaces `A → B` without enabling Curry's paradox.
3. **Conversion Undecidability (`DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel`, `Core.OpenErasure.closed_isectIntro_completeness_fails`):** Unfolding a general self-evaluator inside definitional conversion (`Conv`) destroys decidable typechecking.
4. **Gödel / Löb Self-Strengthening Barrier (`Obend.Judge.Genealogy.lob_cost_necessary`):** A sound checker at `(M_0, U_ℓ)` cannot prove total fuel-free consistency of an equal-or-stronger system at `(M_0, U_ℓ)` without either a universe step $\ell < \ell + 1$, a partiality/budget modality (`Comp`), or an explicit `LobCost` trust-base label.

### 5.2 The Four-Mode Homoiconic Core: `(L ⇄ K) < M_0 < G`

Using `DisplayedSelf.Core.LevitationSelf` (§2.3) and `DisplayedSelf.FIP.GIDesc`, `AuroraCore` collapses the infinite meta-ladder `M_0 < M_1 < M_2 < ...` into **four fixed modes**:

$$(L[\Sigma_{\text{alg}}, \mathcal{R}] \;\leftrightarrows\; K) \;<\; M_0 \;<\; G$$

where **syntax, derivations, certificates, and turtle handlers of the entire 4-mode calculus are first-class Level-0 `GIDesc` datatypes in `L` (and lifted via `↑^{M_0}_L` into `M_0` at `U_0`)**:

1. **Self-Levitated Level-0 AST & Derivation Descriptions (`CoreTermG`, `CoreDerivG` in `U_0`):**
   - `CoreDesc : GIDesc PUnit` internalizes `GIDesc` itself at `U_0` (carrying its own self-code `coreDescCode`, extending `LevitationSelf.descCode`).
   - `CoreTermG : GIDesc ScopeDepth` describes all `AuroraCore` syntax constructors (`var`, `univ l`, `pi`, `lam`, `app`, `sigma`, `System D` shifts `↓⁺`/`↑⁻`/`↓_need`/`↑_coneed`, `for i < N` MBP families, `box`/`nuBox`, `isect`, `CertCut`, and `sealed` constant references) indexed by `0`-graded de Bruijn scope depth `n :^0 Nat`.
   - By `GIDesc.Orn₀.runtimeArity_eq` and `DataRefinement`, `CoreTermG` refines directly to `32`-bit `CamHandle`s inside an `AuroraCAM` arena! Because `CoreTermG` encodes *syntactic* `univ l` (`l : Word64`) and *syntactic* `pi` as positive finitary trees—never semantic functions—representing expressions of arbitrary universe `U_99` and arbitrary mode `{L, K, M_0, G}` inside `U_0` is **100% strictly positive and paradox-free**.
2. **Zero-Cost Homoiconic Quoted Judgments (`TypedCode` Replacing `□_{M_{s+1}}`):**
   - Instead of climbing to `M_{s+1}` to inspect `M_s` code, `M_0` and `L` represent verified contextual terms directly at `U_0` via zero-cost dependent refinement (`DisplayedSelf.Core.Refinement.Refined`):
     $$\mathsf{TypedCode}(\Psi_c : \mathsf{EnvHash},\; m : \mathsf{Mode},\; \Gamma_c : \mathsf{CoreCtx},\; A_c : \mathsf{CoreTerm}) \;:=\; \mathsf{Refined}\;\mathsf{CoreTerm}\;\big(\lambda t_c \Rightarrow \mathsf{checkCore}\;\Psi_c\;m\;\Gamma_c\;t_c\;A_c = \mathsf{ok}\big)$$
   - **Zero runtime overhead:** By `refine_zero_cost_erasure`, the `checkCore = .ok` witness has grade `0` and erases identically at runtime: a `TypedCode` value in `L` is physically **one 32-bit `CamHandle`** (pointing into a `!roShoutPage` or `uniq` `AuroraCAM` slab).
   - **True Homoiconicity (Fixed Point at Level 0):** Because `TypedCode(...)` is itself a type expression of `M_0`, its syntactic encoding $\ulcorner \mathsf{TypedCode}(\dots) \urcorner$ is an ordinary element of `CoreTerm` at `U_0`! Consequently, a supercompiler, tactic, monitor, or turtle handler `H : TypedCode(...) ⊸ Comp (TypedCode(...))` operates at Level 0 **and is itself inspectable, composable, and re-compilable as `TypedCode` at the exact same Level 0**.

### 5.3 Three Paradox-Free Reflection Portals (Unquoting Without Tarski or Löb Violations)

Converting homoiconic `TypedCode` back into semantic proof or live execution uses three typed portals matched to the four anti-paradox laws:

| Reflection Portal | Signature & Mode | How It Respects Tarski / Conversion / Gödel–Löb | What It Powers |
|---|---|---|---|
| **1. Stratified Logical Reflection (Compile-Time / `M_0` Proofs)** | `reflectM0_ℓ : ∀ {A : U_ℓ}, (maxUniv t_c < ℓ) → TypedCode(Ψ, M_0, [], quoteTy A) → A` (proved in `M_0` at `U_{ℓ+1}`) | Bounding syntactic universe tags `< ℓ` lets `M_0` construct the standard Tarski/Kripke semantic model at `U_{ℓ+1}` (mirroring `IndInd.evalII` & `IndRec.TarskiLevel`) with `0` axioms. `checkCore` is **sealed under `Υ_checkCore`**, so conversion never unfolds the self-checker on open neutrals! | User-authored homoiconic tactics, verified supercompiler passes, and `Exact` e-graph rewrites discharging `M_0` proof obligations. |
| **2. Budgeted Operational Realizability (Live Runtime `L ⇄ K`, Level 0!)** | `execVerifiedL : ∀ (τ : LTypeCode), SchedBudget ⊸_L TypedCode(Ψ, L, [], τ.toTerm) ⊸_L Comp (DenoteL τ ⊕ BudgetYield)` (typed at `U_0`, soundness proved once in `M_0` at `U_1`) | `L` object types `τ ∈ Σ_alg` (`Word64`, `ByteSlice`, `CapSlot`, `SemBook`, `Resumption`) all inhabit `U_0`, and evaluation lands in the lax computation/process modality `Comp` (`Safety.comp_no_escape`) bounded by `seL4-RT` `SchedCtx` refills! **Zero universe bump is required at runtime.** | Arbitrary-depth runtime monitors-of-monitors, dynamic JIT/WASM/native region loading, and live turtle hot-swapping inside a `Lair` with guaranteed `SkewRig` & `CapNode` safety! |
| **3. Löb-Labeled `Genealogy` Succession (Self-Upgrading `Gate` & Rules)** | `Genealogy.succeed : Gate → LairState → Gate → List TrustBase → Except Refusal Unit` (`Obend.Judge.Genealogy` native in `Lair` & `MetaBushel`) | Floors are closed `CoreTerm` `AuroraCAM` digests (*syntax with fixed meaning*). Same-basis extensions (`L = []`: new `Kernel A`-proved `Judge`s or rewrite rules) preserve all floors with **zero new trust** (`succession_sound`). Strictly stronger substrates/axioms require explicit `LobCost` labels `L = G'.basis \ G.basis` (`lob_labelled`), while `revert` stays permanently habitat-proved (`revert_admitted`). | Live self-upgrading `Lair` kernels, adding new `CertCut` solvers at runtime, and permissionless `MetaBushel.ratchetOptimize` bounties. |

### 5.4 Anatomy & `< 150 KB` Footprint of Resident `aurorac-micro` Inside Every `Lair`

Because `AuroraCore` replaces Lean 4's 4,200-line inductive recursor synthesizer with 15-line `GIDesc` functorial `allPoly` lifting and compiles through `L[Σ_word, SkewRig]` to runtime-free C99 / native machine code (zero GC, zero `lean.h`, zero `libgmp`), the **entire self-hosted kernel and supercompiler (`aurorac-micro`) fits in `~134 KB` (`< 150 KB`)**:

| Resident `aurorac-micro` Component | `AuroraCore` Source | Compiled `.text` + `.rodata` | Runtime Role Inside Live `Lair` |
|---|---:|---:|---|
| 1. `AuroraCAM` + `SkewRig` Slab/Credit Manager + BLAKE3 | ~380 LoC | ~14 KB | 16-byte hash-consed DAG arena, 1-cycle `looseB`/`maxLooseBVar`/`sealSym` bypasses, zero-GC `uniq`/`omega` slabs, `.aur` loader |
| 2. Bidirectional `AuroraCore` Kernel (`checkCore`, `convCore`, `SkewRig`, `Sealed`, `GIDesc`) | ~1,450 LoC | ~42 KB | Verifies `(L ⇄ K) < M_0 < G`, Controlled Unfolding trace hashes, `syntacticIsect` ornaments, and `CapNode` non-forgeability |
| 3. Kernel-Native `CertCut` Replayers (`lrat`, `farkas`, `grobner`, `eqsat` `ExactStep`, `mbp` Hankel) | ~750 LoC | ~24 KB | Millisecond linear-pass verification of untrusted optimization, arithmetic, bitvector, and layout certificates |
| 4. Wood LNL Adjoint NbE Stager + Turchin Supercompiler (`stageNbE`, `driveZeroCost`, `whistleFold`) | ~900 LoC | ~32 KB | Collapses $n$-deep turtle stacks in one pass; propagates `Aff_M` + positive branch info; folds loops into `for i < N` MBP families |
| 5. Multi-Target `L` Emitter + Cut-Point Migrator + `Genealogy.succeed` | ~620 LoC | ~22 KB | Emits native ISA / WASM / `SemBook` regions, executes quiescent `DataRefinement` $(\alpha, \gamma)$ state migration, enforces `Gate` floors |
| **Total Resident Toolchain (`aurorac-micro`)** | **~4,100 LoC** | **~134 KB** | **Pinned in three `64 KB` `!roShoutPage` `Umem` leaves (`pcmCore`), shared at $O(1)$ zero copy cost across all `Lair` forks!** |

### 5.5 Live Runtime Protocols: Arbitrarily Deep Monitors-of-Monitors & Quiescent Turtle Hot-Swap

1. **Spawning Monitors-of-Monitors at Runtime ($n$-Deep Dynamic Tower Collapse at Level 0):**
   - A turtle between effect signatures $\Sigma_{\text{hi}}$ and $\Sigma_{\text{lo}}$ is a Level-0 homoiconic handler package:
     $$\mathsf{TurtlePkg}(\Sigma_{\text{hi}}, \Sigma_{\text{lo}}) \;:=\; \big(\mathsf{handler} : \mathsf{TypedCode}(\Psi, M_0, [\Sigma_{\text{hi}}], \Uparrow^{M_0}_L \Sigma_{\text{lo}}),\; \alpha_{\text{up}} : \mathsf{TypedCode}(\dots),\; \gamma_{\text{dn}} : \mathsf{TypedCode}(\dots),\; \mathsf{simCert} : \mathsf{TypedCode}(\dots)\big)$$
   - Suppose activity `act_0` runs over capability sandbox `T_1`. At turn $t$, an anomaly detector wraps `T_1` in deterministic replay monitor `T_2`; at turn $t'$, an external peer attaches veiled ZK compliance monitor `T_3` around `T_2` (or an $(n+1)$-th monitor around the $n$-th).
   - Resident `aurorac-micro` takes the runtime list `[T_1, T_2, ..., T_n]` of `TurtlePkg` handles in `Umem`, composes their Wood LNL NbE semantic domains in **one single `stageNbE` + `driveZeroCost` normalization pass**, checks the resulting flat closure-free `L` ANF DAG via `checkCore` (`< 2 ms` inside `aurorac-micro`), verifies `WCET(region) ≤ sc.head_refill`, and installs the zero-overhead collapsed code via `execVerifiedL`.
   - By mode parametricity (`PhaseModule.client_cannot_leak_rep` lifted to `L < M_0`), `act_0` and intermediate turtles $T_1 \dots T_{k-1}$ have zero syntactic or operational power to detect whether $T_k$ is bare-metal I/O, a time-travel debugger, a capability honeypot, or `ZkAurora`.
2. **Hot-Swapping a Lower Turtle at a Quiescent `SoonSlot` Cut-Point (`I : A → C` $\leadsto$ `I' : A → C'`):**
   - Every `Lair` turn boundary is a typed transactional cut-point where `Umem` factors into `P_released * P_held` (`P_released` satisfying quiescent invariant `Inv`) and all suspended coroutines sit in caller-owned `SoonSlot`s as first-order `64–256 B` SSA `Resumption` records `(region_id, live_words)` ([Semantic OS 02 §4](../semantic-os/02-umem-sel4rt-and-resumptions.md)).
   - To hot-swap lower turtle `I : A → C` (e.g. native AArch64 `rwTwistPage` execution) to `I' : A → C'` (e.g. `Veiled` `SemVm` ZK keeper execution or SPIR-V GPU acceleration) at runtime:
     1. **Quiesce & Lift (`C ⊸_L A`):** Pause the `Cell`'s `SchedCtx` between turns and execute `I.α_up` on the `uniq` concrete state `c : C` and parked `SoonSlot` frames, recovering the abstract domain state `a : A` linearly (`SkewRig` `uniq`/`lin` statically prevents silently dropping any field or parked continuation!).
     2. **Optional Schema / Rule Ratchet (`A ⊸_L A'`):** If the swap includes a schema or rule upgrade, `Genealogy.succeed` + `MetaBushel` four-gate verification (`FloorSafety`, `FloorLive`, `PreservesDefined ∧ LiveParkedContinuations`, `CostVector` drop) checks the `SymbolicBisimUpTo` / `Exact` certificate in-Lair.
     3. **Re-Collapse & Lower (`A' ⊸_L C'`):** `aurorac-micro` collapses `I'.handler ∘ act_0` into the new target `L` representation, applies `I'.γ_dn(a') : C'`, updates the `15` sibling `48 B` Merkle digests along the `Cell`'s `16`-ary `Umem` path (`ReanchoredFPU`), and resumes `SchedCtx` with zero semantic discontinuity.
