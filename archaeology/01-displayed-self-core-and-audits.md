> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 01 — `displayed-self` Core, Mechanized Audits, and Open Normalization for `AuroraCore`

**Scope:** Primary-source audit of `displayed-self` (`main` at `e1a0f8c`, plus unmerged branches `feat/levitation` at `1f02bd9`, `feat/levitation-self` at `793c51b`, and `feat/latex-leanquote` at `c023c08`) covering `DisplayedSelf/Audit/*`, `DisplayedSelf/Core/*`, and `DisplayedSelf/Core/OpenNorm/*`, together with the exact metatheoretic blueprint for extending `DisplayedSelf.Core` into `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_s < G` with Controlled Unfolding and native `Word64` scalars).  
**Connects to:** [Foundations 01 — Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02 — SkewRig & Sharing Shifts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03 — Staging, NbE & Supercompilation](../foundations/03-staging-nbe-and-supercompile.md)

---

## 1. Mechanized Impossibility Theorems and Counterexamples

Every declaration in `DisplayedSelf.Census` is verified in Lean 4 (`v4.36.0`, zero external dependencies) with `0 sorryAx`, `0` custom axioms, and `0 Classical.choice`. Before designing `AuroraCore`, we record every mechanized falsifier and boundary theorem in `DisplayedSelf/Audit/*` and `DisplayedSelf/Core/*` so that no rule in `AuroraCore` re-introduces a failure mode already proved fatal.

### 1.1 Single-Judgment Graded MLTT: Codomain Multiplicity Leak (`DisplayedSelf/Audit/GradedMLTT.lean`)

`Audit/GradedMLTT.lean` formalizes the rules of single-judgment Graded MLTT (`graded_mltt.md`, lines 14–60), where terms, types, and grade expressions `(0, 1, +, *)` share one syntax `Term` and one judgment `HasType (Γ : Ctx) (M A : Term) : Prop` modulo commutative semiring equivalence `GradeEq` on context grades (`HasType.convCtx`).

- **Root flaw in the rules:**
  1. `HasType.piForm` decouples the codomain binder grade `H` from the declared arrow grade `G`:
     $$\frac{\Gamma \vdash A : \mathsf{Type} \quad \Delta \vdash G : \mathsf{Grade} \quad \Phi, a : A\,\$\,H \vdash B : \mathsf{Type}}{\Gamma + \Delta + \Phi \vdash \Pi(a : A\,\$\,G) \to B : \mathsf{Type}}$$
  2. `HasType.lamIntro` zeroes out the domain-annotation context `(Γ * 0) + (Δ * 0) + Φ`, allowing functions to construct codomains whose free occurrences of `a` exceed `G`.
  3. `HasType.appElim` scales the argument context `Δ` only by `G`: `Γ + (Δ * G) ⊢ M(N) : B{a := N}`.
- **Mechanized counterexample (`pi_codomain_grade_leak`):**
  In `ctx0 := [z : Type $ 0]`, define `leakCodomain := Π(b : a $ 0) -> Π(c : a $ 0) -> Type` (using `a` twice in domain positions, so `H = 1 + 1`), `leakFn := λ(a : Type $ 0) => λ(b : a $ 0) => λ(c : a $ 0) => Type` (binding `a` at `G = 0`), and `appTerm := leakFn z`. Then:
  - `HasType ctx0 (.pi .univ .zero leakCodomain) .univ` holds via `H = .add .one .one`,
  - `HasType ctx0 appTerm resTy` holds where `resTy = Π(b : z $ 0) -> Π(c : z $ 0) -> Type`,
  - `ctxGradeAt ctx0 0 = 0`, while `countVar 0 resTy = 2`.
- **Strong refutation of type regularity (`formation_grade_exact`, `regularity_refuted_any_type`):**
  On the `Formation` fragment (`zero`, `one`, `gradeTy`, `univ`, `var`, `add`, `mul`, `pi`), induction on `HasType` proves `ctxGradeAt Γ i = countVar i t` for *every* classifier `T` (making the bound invariant under arbitrary classifier conversion). Hence any `HasType ctxT resTy T` forces `ctxGradeAt ctxT 0 = 2` (`resTy_requires_grade_two`). Consequently:
  $$\mathsf{HasType}\;\mathsf{ctx0}\;\mathsf{appTerm}\;\mathsf{resTy} \;\wedge\; \bigl(\neg\exists\,\mathsf{ctxT}\;T,\; \mathsf{CtxLe}\;\mathsf{ctxT}\;\mathsf{ctx0} \wedge \mathsf{HasType}\;\mathsf{ctxT}\;\mathsf{resTy}\;T\bigr) \;\wedge\; \bigl(\neg\exists\,T,\; \mathsf{HasType}\;(\mathsf{ctx0} * 0)\;\mathsf{resTy}\;T\bigr)$$
- **Design law for `AuroraCore`:** Never typecheck types inside the runtime resource-accounting judgment. Type formation and index arguments must live at contemplative grade/mode `0` (`HasZeroType`), where `demote_to_zero` guarantees `0 • Γ ⊢^0 A : U_l` (`qtt_type_regularity`).

### 1.2 Intrinsic Bidirectional Self Types: Subject Reduction Failures (`DisplayedSelf/Audit/SelfTypesAreGreat.lean`)

`Audit/SelfTypesAreGreat.lean` formalizes the 12-rule `SYSTEM: Bidirectional Self Types` (`Infer`, `Check`, `InferSelf`, `CheckSelf`) and its December 1, 2025 self-propagating application extension (`InferDec1`, `CheckDec1`, `InferSelfDec1`, `CheckSelfDec1`). Both systems pass an explicit self witness `S` (`Γ | S ⊢ M ⇐ A`) and record transient definitional equations `lhs == rhs` in `Γ.eqs` when entering `letSelf`, `fix`, or `propApp`. Reduction is tested against the weakest operational relation `HeadStep`: strict outermost call-by-value contraction on syntactic `IsValue` arguments with **zero** congruence under binders (`λ`, `self`, `fix`, `Π`).

1. **Unannotated `self-let` subject reduction failure (`subject_reduction_fails_selfLet_headStep`, `subject_reduction_fails_selfLet_in_context`):**
   - `selfLetTerm := (a = (fix(_) => Type); self(u) -> a.@)` checks against `.univ` in *every* context `Γ`. Inside `letSelf`, `a` is a neutral variable of type `self(_) -> Type`, so `a.@` synthesizes `Type`, while `fix(_) => Type` checks under `S == self(u) -> a.@`.
   - Since `fix(_) => Type` satisfies `IsValue`, one `HeadStep.letSelfSubst` produces `selfLetReduct := self(u) -> (fix(_) => Type).@`.
   - `selfLetReduct` is untypable for *every* classifier `A` and *every* self witness `S` (`(∀ A, ¬ Check Γ selfLetReduct A) ∧ (∀ S A, ¬ CheckSelf Γ S selfLetReduct A)`): `unfold` requires `Infer`, and `fix` has no synthesis rule.
2. **Annotation-resistant December 1 `propApp` failure (`subject_reduction_fails_propagating_app_headStep`):**
   - `propApp` checks `M(N)` under self `S` from `Γ, a : A | S ⊢ M(a) ⇐ B` and `Γ, a : A, S == M(a) | a ⊢ N ⇐ A`. We include domain-annotated `lamTy`, type-preserving β-contraction `HeadStep.betaLamTyAnnot` (`(λ(a : A) => K)(N) ↝ K{a := (N : A)}`), symmetric equality formation `idTySym`, `betaVar`, and unrestricted `(β + fix + letSelf + annot)` `DefEq`.
   - In `dec1Ctx := [Unit : Type]` with self `S = Unit` (`.var 0`), `dec1AppTerm := (λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl())` checks against `Type` (`dec1AppTerm_checks`): the transient context equation `Unit == (λ(unit : Unit) => self(u) -> (unit == u))(a)` converts `Unit` to `self(u) -> (a == u)`, licensing `fix(u) => refl()`.
   - One `HeadStep` on syntactic value `fix(u) => refl()` yields:
     - Annotated reduct `dec1AnnotReduct := self(u) -> ((fix(u) => refl() : Unit) == u)`: untypable under **every** `S : Term` (`∀ S, ¬ CheckSelfDec1 dec1Ctx S dec1AnnotReduct .univ`) and standalone `CheckDec1`.
     - Raw reduct `dec1RawReduct := self(u) -> ((fix(u) => refl()) == u)`: untypable under **every** variable self `S = .var v` (`∀ v, ¬ CheckSelfDec1 dec1Ctx (.var v) dec1RawReduct .univ`, including `S = Unit`) and standalone `CheckDec1` (sharpness: erasing `: Unit` permits contrived self-referential `S = self(v) -> (v == v)` via `idTySym`, proved in `dec1RawReduct_checks_at_selfRef_self`).
   - **Confluence proof refuting `DefEq` repair:** `eraseAnnot` strips `(M : A) ↦ M` and `lamTy ↦ lam`, commuting with `shift` and `substAt`. Parallel reduction `ParRed` on annotation-erased terms satisfies Takahashi's triangle property (`ParRed.triangle` into `cd`), yielding `ParRedStar.confluence`. Whenever `Γ.JoinableEqs` holds (vacuously true when `Γ.eqs = []`), `DefEq.joinable_of_joinable_eqs` produces a common `ParRedStar` reduct; since `ParRedStar` preserves `.var i` and `.selfTy b`, `Ctx.JoinableEqs.var_ne_selfTy` proves `¬ DefEq Γ (.var i) (.selfTy b)`. Once β-reduction removes the application, the transient equation vanishes and `(fix(u) => refl() : Unit)` demands `DefEq _ Unit (.selfTy B)`, which is impossible.
3. **Skolem neutral blocks internal self-unfolding (`skolem_self_blocks_internal_unfold`):**
   - `Check (Ctx.empty.pushVar (.selfTy .univ)) (.unfold (.var 0)) .univ` holds, yet `¬ Check .empty (.selfTy (.unfold (.var 0))) .univ`, because `checkToSelf` introduces `a : Type` and `selfForm` binds `x : a` rather than a self type.
- **Design law for `AuroraCore`:** Never license constructor typing via transient local equations in `Γ` that disappear under β-reduction. Self-refinement must be extrinsic (`isect`), where base and fiber projections compute by ordinary projection β-steps without context equations.

### 1.3 Intrinsic Self-Type NbE Prototype: Deadlock, Curry Retraction, Universal Divergence, and Sub-Self Clash (`DisplayedSelf/Audit/PiSigmaSelf.lean`)

`Audit/PiSigmaSelf.lean` translates the OCaml NbE prototype `pi_sigma_self.ml` and specification `pi-sigma-self.md` into a fuel-indexed `Except TyError` monad (`typerAt (useSkolem : Bool) fuel`), separating `.outOfFuel` from `.unboundCoreVar` and proving fuel monotonicity (`eval_stepMono`, `equalState_stepMono`, `typerAt_fuelMono`, `FuelMono.dichotomy_of_ok`).

1. **Unconditional bootstrap deadlock under `self = None` (`bootstrap_deadlock_checkNone_unconditional`):**
   - With `useSkolem = false` (`inferNone`/`checkNone`), checking any `.self x B` against `.univ` returns `.error .missingSelf`.
   - Even when arbitrary `T_with_self` (`M @ S`) annotations are permitted in surface syntax, tracking `ValNoSelf` and the evaluation-conversion postcondition `EqRefNoSelf` proves `typerNone_preserves_noSelf_unconditional`: from `.hole`, `ctx0 := [Type = V_univ : V_univ]`, or any `CtxNoSelf` context, **no** surface term can elaborate a `CoreTerm.self`, synthesize a `Value.self`, or evaluate to a `Value.self`.
2. **Direct inconsistency and λ-guarded Curry paradox under `useSkolem = true` (`false_inhabited_skolem`, `curry_paradox_lambda_guarded`, `curry_paradox_lambda_guarded_stable`):**
   - Enabling the skolem rule (`checkSkolem` introduces fresh `sk : expected` and passes `some (.var sk)`) accepts `skolemFalseTerm := let loop : (@(_) -> False) = (@(x) => x.@) in (loop.@ : False)`, synthesizing `False := ∀ (C : Type), C`.
   - Restricting surface syntax to `IsLambdaGuarded = true` (every `@(x) => body` must have `.lambda` immediately at its head) still inhabits `False` in `ctx0` with `noWithSelf = true` for all `fuel ≥ 45`: `curryParadoxTerm` packs `Curry : Type` with `Curry -> Curry -> False` and `(Curry -> False) -> Curry` inside `PackTy := @(p) -> (u : Type) -> SigmaTy` using negative occurrences of `p.@` and `Type : Type` to run Lawvere's diagonal.
3. **Fuel-independent NbE divergence on displayed-category `Unit` (`displayed_unit_nbe_diverges_for_all_fuel`):**
   - The displayed-category `Unit` package `PkgTy := @(P) -> [Unit : Type, unit : Unit]`, `P : PkgTy := @(P) => [ @(u) -> (K : P.@.0 -> Type) -> K(P.@.1) -> K(u), @(_) => λ K r => r ]` checks in `ctx0` at `fuel = 30` (`displayed_unit_pkg_checks`), and `Unit := P.@.0` evaluates in 10 steps to `.ok vUnit`.
   - `equalState_self_diverges_of_domain_cycle` proves that whenever opening a `.self body` closure at fresh neutral `var id` evaluates to a chain of `forall_` domains ending back at `.self body`, reflexive conversion `equalState k id (.self body) (.self body) = .error .outOfFuel` for **every** `k, id : Nat`. `vUnit` hits this cycle in 6 evaluator levels (opening `u` exposes `K : (P.@.0 -> Type)` where `P.@.0` evaluates back to `vUnit`).
   - Consequently, `∀ k id0, equal k id0 vUnit vUnit = .error .outOfFuel` (`displayed_unit_equal_diverges`), and typechecking the identity function `(x : Unit) => x : (x : Unit) -> Unit` fails with `.error .outOfFuel` for **every** `k : Nat` (`displayed_unit_id_never_checks`).
4. **October 12 displayed pair rule breaks the self-typing invariant (`oct12_pair_rule_breaks_self_invariant`, `oct12_pair_rule_accepts_illTyped_subSelf`, `oct12_closed_surface_accepted`):**
   - Checking `.pair fst snd` against `[x : A, B(x)]` with neutral self `p : [b : Bool, Fiber b]` checks `fst = true` under `p.0 : Bool`, then checks `snd` under sub-self `p.1` (whose actual type is `Fiber(p.0)`) against expected type `B(true) = Fiber(true)`.
   - `equal (k + 2) id0 (Fiber(p.0)) (Fiber(true)) = .ok false` for all `k, id0`, yet `oct12ClosedSurfaceTerm` elaborates `([true, @(u) -> Type] : [b : Bool, Fiber b])` from closed surface syntax in `ctx0`, passing `sk.1` (of stuck neutral type `sk.0 Type Type False`) as self against `Fiber(true) = Type`.
- **Design law for `AuroraCore`:** Positive data types must be code-headed strictly positive containers (`box P Pa`, `GIDesc`) over stratified cumulative universes `U_l : U_{l+1}`, never transparent self-referential closures whose conversion unfolds through their own motive domains.

### 1.4 Impredicative Hedberg-Retract `Nat` via `J` (`DisplayedSelf/Audit/NatByJ.lean`)

`Audit/NatByJ.lean` evaluates `nat_by_j.v`, a sound Awodey–Frey–Speight idempotent-retract encoding `Wrap A f := Σ (x : A), Id (f x) x` that avoids `FunExt` and Axiom `K` via Hedberg's theorem.

- **Constructive `J`-only mechanization (`wrap_elim`, `wrap_mod`, `wrap_mod_self`, `wrapInd_zero_std`, `wrapInd_succ_std`):** Over a proof-relevant `Type u` identity type `Id` (with only `Id.refl` and `J`, zero `Prop` proof irrelevance, zero UIP/K), any endomorphism `f : A → A` equipped with `f_eq : ∀ x y, Id (f x) y → Id (f x) (f y)` and `f_eq_refl : ∀ x h, Id Id.refl (f_eq x x h)` satisfies `Id (wrap f_eq w) w` and `Id ⟨x, h₁⟩ ⟨x, h₂⟩`, giving definitional `zero` computation and propositional open `succ` computation.
- **Four structural barriers blocking use as a systems core (`natByJ_vs_linear_box_contrast`):**
  1. **Predicative universe impossibility (`predicative_level_obstruction_natByJ`):** `C_Nat := ∀ (A : U_{u_A}), A → (A → A) → A` (`u_A + 1 ≤ u_CNat`), `W_Nat := Σ (c_n : C_Nat), I_Nat c_n` (`u_CNat ≤ u_WNat`), and `c_next` self-instantiating `A := W_Nat` (`u_WNat ≤ u_A`) admit **no** solution in `Nat`.
  2. **`Prop` collapse under proof irrelevance (`prop_natByJ_collapses_under_PI`):** Placing `N : Prop` makes `z = s`, `NeqProp z s`, and `¬ (z = s → False)` hold simultaneously under consistent proof irrelevance (`0 = 1` in `Prop`).
  3. **Open `succ` stuckness and quadratic closed cost (`decEq_total_comparisons_quadratic`):** Open `ind (succ n)` blocks on `wrap_mod` / `c_next_dec`, and closed evaluation from `0..n` runs `2 * indDecEqTotalCost n = (n + 1) * (n + 2)` comparisons vs. $O(n)$ in `indBox`.
  4. **Higher-order undecidability and linear Church collapse (`no_queryTree_decEq_nat_bool`, `Parametricity.linear_church_numeral_collapse`):** No well-founded adaptive two-oracle `QueryTree (Bool × Nat) Bool Bool` decides extensional equality on `Nat → Bool` (blocking Hedberg retracts on function-branching inductives), and linear Church numerals `Π (X :^0 U_l), (X ⊸ X) ⊸ X ⊸ X` collapse to head bound `≤ 1` (`Conv (applyThree t) (.app .one (.var 1) (.var 0))`).

### 1.5 Open and Closed Erased-`Ω` / `D₃` Obstructions on `isectIntro` (`DisplayedSelf/Core/OpenErasure.lean`)

In `DisplayedSelf.Core.Typing`, `HasQTypeM.isectIntro` carries the premise `RConv (erase w) (erase p)` (conversion under pure untyped `RParRed` on erased `RTerm`s), while `erase (.eqElim A C r x y p) = erase r` drops `0`-graded equality proofs. `Core/OpenErasure.lean` proves two sharpness theorems showing why unconstrained `RConv (erase w) (erase p)` is undecidable even on well-typed terms:

1. **Open `Ω` falsifier (`omegaTerm_wellTyped`, `erase_omegaTerm_eq_rOmega`, `rOmega_loops`):**
   - In the well-formed open context `badEqCtx := [p :^0 Eq U₀ boolTy (boolTy →_ω boolTy)]`, `omegaLam := λ (x :^ω boolTy). (eqElim U₀ (var 0) x boolTy (boolTy →_ω boolTy) p) x` and `omegaTerm := omegaLam (eqElim U₀ (var 0) omegaLam (boolTy →_ω boolTy) boolTy pSym)` satisfy `HasQType badEqCtx [.zero] omegaTerm boolTy`.
   - `omegaTerm` `ParRed`-normalizes in 1 step (stuck at neutral `eqElim` on `p`), yet `erase omegaTerm = rOmega = (λ x. x x)(λ x. x x)`, which loops (`RStep rOmega rOmega`).
2. **Closed `D₃` completeness falsifier (`rConvCheck_rD3_false_all_fuel`, `closedD3Isect_typed`, `closed_isectIntro_completeness_fails`):**
   - Because `rCompleteDev rOmega = rOmega`, fuel-bounded `rConvCheck` on `rOmega` can accidentally terminate by syntactic repetition. Define instead `rL := λ x. x x x` and `rD3 := rL rL`.
   - `rD3` steps in one `RParRed` step to `.rApp rD3 rL` (`rConv_rD3`), and every iterated complete development appends another `rL`: `rCdIter (n + 1) rD3 = .rApp (rCdIter n rD3) rL`. By `rAppSize_ne`, **`Checker.rConvCheck c rD3 (.rApp rD3 rL) = false` for every fuel `c : Nat`**.
   - Lifting `rD3` and `(rL rL) rL` via `castUp` under a `0`-graded binder produces the **closed, pure, well-typed term**:
     $$\mathsf{closedD3Isect} \;:=\; \lambda (p :^0 \mathsf{Eq}\;\mathcal{U}_0\;\mathsf{Bool}\;(\mathsf{Bool} \to_\omega \mathsf{Bool})).\; \mathsf{isectIntro}\;\mathsf{Bool}\;\mathsf{Bool}\;\mathsf{d3Term}\;\mathsf{d3Dev}$$
     satisfying `HasQType [] [] closedD3Isect (.pi .zero d3Eq (.isect boolTy boolTy))`, yet **`∀ fuel convFuel, inferTypeM fuel convFuel .one [] closedD3Isect = none`**.
- **Design law for `AuroraCore`:** Do **not** put an unbounded untyped `RConv (erase w) (erase p)` premise into declarative `isectIntro` without either (a) restricting `isectIntro` to **syntactic erasure equality** `erase w = erase p` (`CheckerComplete.syntacticIsect`, which holds by `rfl` on *every* `Refined`, `VecBool`, `VecRefined`, `MuLev`, `SelfTrueBool`, `allPoly .param`, and `WhereStatic` term and makes bidirectional checking unconditionally complete without `RNormalizingIsect`!), or (b) carrying an explicit finite `RParSteps` step count on non-syntactic `isectIntro` coercions.

### 1.6 Polarity, Substructural, Effect, and Aliasing Boundaries (`Core` & `FIP`)

| Theorem | Exact Statement & Architectural Consequence |
|---|---|
| `Consistency.no_surjection_closed_box_to_fun` | No `Conv`-respecting evaluator on `{t // HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)}` surjects onto `X → Y` when `X ↠ Nat` and `|Y| ≥ 2` (`Nat → Bool` corollary). Positive initial algebras cannot absorb infinite-domain function spaces; coinductive `nuBox` (`Functorial.Coind.streamBoolNu_equiv_nat_bool`) sits on the dual negative side. |
| `Consistency.universal_linear_metatheory_summary` | For all `l : Nat`: uninhabitedness of `Π (X :^0 U_l), X ⊸ X ⊗^1 X` (`no_contraction`), `Π (X :^0 U_l), X ⊸ Unit` (`no_weakening`), `Π (X :^0 U_l), X ⊸ box P 1` (`no_box_discard`), `Π (X :^0 U_l), X ⊸ Σ (_ :^ω X), Unit` (`no_omega_promotion`), and `Π (X :^0 U_l), X →_0 X` (`zero_no_unbox`); every `t : Π (X :^0 U_l), X ⊸ X` reduces on open `X, x` via `PureSteps (t X x) x`. |
| `PolarizedData.list_poly_not_linearly_duplicable` & `stream_poly_not_linearly_duplicable` | No closed `t : Π (A :^0 U_l), ListBox A ⊸ ListBox A ⊗^1 ListBox A` (or `StreamBox A ⊸ ...`) satisfies `ListDiagonal l t` (`StreamDiagonal l t`), proved via `erase_psubst_agree_of_usage` on a single linear token `[x]`. Duplicability lifts functorially only given an `ω`-graded payload duplicator (`dupBox_parametric_typed`). |
| `Preservation.linear_capture_in_fixComp_rejected_any` | If `lookupGrade γ i = .one`, then `¬ HasQType Γ γ (.fixComp A body) T` (and `¬ Steps t (.fixComp A body)` for any `HasQType Γ γ t T`). General recursion / unbounded loops can never capture linear `1` (or `uniq`) custody. |
| `Safety.comp_no_escape` & `comp_observer_noninterference` | `¬ HasQTypeM σ [] γ t (.pi .zero (.univ l) (.pi q (.comp (.var 0)) (.var 1)))` (`omegaComp .empty` diverges), and every closed `f : Comp A →^q box (ofPolyDesc P) 1` satisfies `∃ m : Mu P.toDesc, ∀ a, Conv (.app q f a) (reifyMu P m)` (`Conv (f (ret trueB)) (f (omegaComp boolTy))`). |
| `FIP.SkewRig.aliasing_corrupts_naive_linear_overwrite` & `FIPGrade.closure_lock` | In `{0, 1, ω}`, dereliction `SubGrade .one .omega` is sound for single-consumption accounting (`HeapSemantics`) but corrupts live aliases under in-place destructive `reuse`. `L` must split `FIPGrade` into `{zero, uniq, lin, omega, bot}` with `lin ⊑ omega ⊑ uniq` and skew-associative `omega · uniq = bot`. |

---

## 2. Mechanics of `DisplayedSelf.Core` (`λ_GDS`) and Internal Levitation

### 2.1 The 37-Constructor Core, Separated Usage Vectors, and `0/1` Mode Demotion

`DisplayedSelf/Core/{Grades,Syntax,Reduction,Typing,Weakening,Metatheory,Preservation,Erasure}.lean` builds `λ_GDS` around four structural choices that keep the kernel compact:

1. **Parallel context and usage lists (`Ctx := List Term`, `Usage := List Grade`):**
   De Bruijn types in `Γ` are unshifted (`lookupCtx Γ i = some A₀` yields `rename (· + (i + 1)) A₀` in `Γ`), while variable multiplicities live in a parallel vector `γ` (`hasQTypeM_length : γ.length = Γ.length`). Vector operations `zeroVec n`, `scaleVec q γ`, `addVec γ₁ γ₂`, and `unitVec n i q` act pointwise without mutating `Γ`.
2. **Two-mode judgment `HasQTypeM (σ : Mode) (Γ : Ctx) (γ : Usage) (t A : Term) : Prop`:**
   - `Mode.zero` (`HasZeroType Γ t A := HasQTypeM .zero Γ (zeroVec Γ.length) t A`) is contemplative: `zero_mode_usage` proves every `Mode.zero` derivation has `γ = zeroVec Γ.length`, and `HasQTypeM.subUsage` exists **only** at `Mode.one`.
   - **Mode demotion (`demote_to_zero`):** Any `HasQTypeM σ Γ γ t A` demotes structurally to `HasZeroType Γ t A`.
   - **Mode-gated QTT substitution (`hasQTypeM_subst_aux`):** Substituting `a` for binder `A` at grade `q_x` in `Γ₁ ++ A :: Γ₂` requires `HasZeroType Γ₂ a A` unconditionally, and requests `HasQTypeM .one Γ₂ γ_a a A` **only under the hypothesis `q_x ≠ .zero`**. When `q_x = .zero` (or `σ = .zero`), `scaleVec .zero γ_a = zeroVec`, giving `qtt_subst0_zero` and `qtt_type_subst_zero` without runtime resource leakage.
3. **Rigid vs. flexible cumulative subtyping (`SubType` in `Reduction.lean`):**
   `ParRed` contracts all pure β/ι redexes plus productive `outNu`/`unfoldNu` (`ParRed.outNuBeta`), keeping `fixComp` opaque (`ParRed.fixCong`). Confluence holds via Takahashi `completeDev` (`parRed_triangle`, `conv_confluence`). `SubType` adds universe cumulativity `U_{l₁} ≤ U_{l₂}` (`l₁ ≤ l₂`) and covariance on **only three flexible type formers**: `Π` codomains, `Comp` payloads, and `Eq` ambient types (`TypeHeadTag.isRigid = false` on `univ`, `pi`, `comp`, `eqTy`; `isRigid = true` on `sigma`, `empty`, `unitTy`, `sumTy`, `box`, `nuBox`, `ibox`, `isect`, where `subType_rigid_left` collapses `SubType` to `Conv`).
4. **Unboxed `0`-grade erasure (`RTerm`, `erase` in `Syntax.lean`, `Erasure.lean`):**
   `RTerm` has 18 untyped runtime constructors. All types, motives, `0`-graded `lam .zero` (erased to `rSubst0 .rUnit (erase body)`), `app .zero`, `pair .zero` (`erase (.pair .zero A B a b) = erase b`), `eqElim` (`erase (.eqElim A C r x y p) = erase r`), `roll`, `iroll`, `isectIntro` (`erase (.isectIntro A B w p) = erase w`), `isectBase`, and `isectFiber` erase with zero wrapper allocation. `erase_unused_of_zero_grade` proves `lookupGrade γ i = .zero → rFreeIn i (erase t) = false`, and `erase_simulation` proves `Steps t t' → RFullConv (erase t) (erase t')` (yielding `RFullParSteps (erase t) (rNat n)` on closed naturals by `RFullParRed` confluence).

### 2.2 Displayed Polynomial Algebras (`PPolyDesc`, `IPolyDesc`, `allPoly`, `liftAllPoly`)

Instead of a multi-thousand-line inductive family schema generator, `DisplayedSelf.Core.Syntax` internalizes three parameterized container fixpoints over a uniform payload `Param : U_l`:
- **Initial algebras (`box P Param`, `roll`, `indBox`):** `P : PPolyDesc` (`void | unit | param | recVar | sum P Q | prod P Q`), carrier `interpPoly P Pa X` (with `.prod` mapped to linear `.sigma .one T₁ (rename (· + 1) T₂)`).
- **Terminal coalgebras (`nuBox P Param`, `unfoldNu`, `outNu`):** Coiteration `unfoldNu P Pa S coalg seed` scales `coalg : S ⊸ interpPoly P Pa S` by `ω` and consumes `seed : S` linearly (`γ_s`), unfolding one layer under `outNu` via `mapPoly`.
- **Forded indexed initial algebras (`ibox I D Param idx`, `iroll`, `indIBox`):** `D : IPolyDesc` over index domain `box I .unitTy` adds `constBox Q`, `recVar (idx : PolyValExpr)`, `0`-graded index existentials `existsIdx P_k D` (`.sigma .zero (.box P_k .unitTy) ...`), and `0`-graded Fordism equations `guardEq lhs rhs D` (`.sigma .zero (.eqTy (.box I .unitTy) lhs rhs) ...`), checked by `wfIPolyDesc I [I] D = true`.

**How `indBox` achieves dependent linear induction in ~60 lines:**
For motive `M` in `X :: Γ` (`X = .box P Pa`), `indBoxStepTy P Pa M` is:
$$\Pi (v :^0 \mathsf{interpPoly}\;P\;\mathsf{Pa}\;(\mathsf{box}\;P\;\mathsf{Pa})),\; \Pi (\mathit{ih} :^1 \mathsf{allPoly}\;P\;\mathsf{Pa}\;(\mathsf{box}\;P\;\mathsf{Pa})\;M\!\uparrow\;v),\; M[\mathsf{roll}\;P\;\mathsf{Pa}\;v]$$
Look at how `allPoly Q Pa X M v` and `liftAllPoly Q Pa X M f v` intertwine `0`-graded linking equations, `isect`, and `1`-graded recursion so linear custody is preserved without duplicating payloads:
- **`.recVar`:** `allPoly = subst0 v M`; `liftAllPoly = .app .one f v`.
- **`.unit`:** `allPoly = Σ (_ :^0 Eq Unit star v), Unit`; `liftAllPoly` eliminates `v` via `unitElim` into `(refl star :^0 ..., star)`.
- **`.param`:** `allPoly = ι (x : Pa), Σ (_ :^0 Eq Pa x v), Pa`; `liftAllPoly` builds `[v | (refl v :^0 Eq Pa v v, v)]`! Using `isect` here is essential: `v : Pa` has linear usage `γ_v` (cannot be contracted), `isectIntro` shares `γ_v` across both branches with `erase = erase v` by `rfl`, `.isectBase` recovers `x :^1 Pa` (`forgetAllPoly .param`), and `demote_to_zero` extracts `Eq Pa x v` at `0` linear cost!
- **`.sum Q₁ Q₂` and `.prod Q₁ Q₂`:** Wrap recursive `allPoly` hypotheses inside `0`-graded witnesses `a₁, a₂` and `0`-graded constructor equations `Eq S (inl a₁) v` / `Eq Pr (pair^1 a₁ a₂) v`. Thus dependent steps can rewrite `M[roll v]` to `M[roll (inl a₁)]` via `eqElim` while `erase (liftAllPoly P Pa X M f v) = rLiftAllPoly P (erase f) (erase v)` allocates zero proof wrappers!
- In `HasQTypeM.indBox`, `step` is `ω`-scaled (`scaleVec (σ * ω) γ_s`) because `indBoxBeta` duplicates `step` across recursive children, while `scrut` is consumed at grade `1` (`γ_n`), enabling linear catamorphic duplication `dupBox P : box P 1 ⊸ box P 1 ⊗^1 box P 1` (`FunctorialBox.linear_dup_box`) and large elimination into `U_l` (`direct_indBox_zero_ne_one`, `Parametricity.nary_typed`).

### 2.3 Unmerged Worktree Breakthrough: Internal Self-Levitation (`feat/levitation` & `feat/levitation-self`)

Two unmerged branches (`feat/levitation` at `1f02bd9` and `feat/levitation-self` at `793c51b`) add `DisplayedSelf/Core/{Levitation,LevitationConv,LevitationDeriv,LevitationDup,LevitationSelf}.lean` (+2,910 LoC combined), proving Chapman–Dagand–McBride–Morris **self-describing levitation inside the unchanged 37-constructor `λ_GDS` core**:

1. **First-class descriptions & self-code (`Levitation.lean`):** `DescTerm := .box ppolyDesc .unitTy : U₀` encodes the 6 `PPolyDesc` constructors (`reifyPPoly : PPolyDesc → Term`), including its own code `descCode := reifyPPoly ppolyDesc : DescTerm` (`descCode_typed`).
2. **Predicative zero-cost levitated fixpoint (`MuLev`):** Over universal raw trees `RawNode A := .box ppolyRaw A : U_l` (`rUnit | rParam a | rInl t | rInr t | rPair t₁ t₂ | rRoll t`, where `rRoll` marks recursive knots), `shapeOfRaw l A : RawNode A →_0 RawShape` forgets payloads at mode `0`, and `WfShape : DescTerm →_0 DescTerm →_0 RawShape →_0 U₀` folds raw shapes against `(d_root, d_cur)` into `Unit`, `0`-graded `Σ`, cursor-reset recursion, or `Empty`. Then:
   $$\mathsf{MuLev}\;l\;d\;A \;:=\; \mathsf{Refined}\;(\mathsf{RawNode}\;A)\;(\mathsf{WfShape}\;d\;d\;(\mathsf{shapeOfRaw}\;l\;A\;\cdot)) \;:\; \mathcal{U}_l$$
   is **predicative** (`uMax l 0 = l`, zero universe bump!) and erases to `RawNode A` **by `rfl`** (`muLev_zero_cost`).
3. **In-universe linear derivative & raw-tree duplicator (`LevitationDeriv.lean`, `LevitationDup.lean`):** `derivCode : DescTerm ⊸ DescTerm` computes formal derivatives linearly (`Steps (.app .one derivCode (reifyPPoly P)) (reifyPPoly (derivPPoly P))`), and `dupRawFn l : Π (A :^0 U_l), (A ⊸ A ⊗^1 A) →_ω RawNode A ⊸ RawNode A ⊗^1 RawNode A` is proved shape-preserving via a single level-polymorphic `0`-mode eliminator `rawElim0 l` (`shapeQAbs_typed`).
4. **Self-levitating round trip (`LevitationSelf.lean`):** `descToMuLev : DescTerm ⊸ MuLev 0 descCode .unitTy` and cursor-driven `muLevToDesc : MuLev 0 descCode .unitTy ⊸ DescTerm` satisfy `Steps (.app .one muLevToDesc (.app .one descToMuLev (reifyPPoly P))) (reifyPPoly P)` for every `P`, and in particular `descCode_self_levitates_steps` at `P = ppolyDesc`!

### 2.4 Extrinsic `isect`, Linear Refinements (`Refined A P`), and Usage-Aware `HeapSemantics`

- **Additive linear sharing in `isectIntro` (`DependentIsect.lean`, `Refinement.lean`):**
  `HasQTypeM.isectIntro` checks `Γ ; γ ⊢^σ w : A` and `Γ ; γ ⊢^σ p : subst0 w B` under the **same** usage vector `γ` (algorithmically `joinUsageM σ γ_w γ_p` in `Checker.lean`). `Refined A P := .isect A (.sigma .zero P (rename (· + 2) A))` defines `refineIntro A P w h := [w | (h :^0 P[w], w)]`, where `erase (refineIntro A P w h) = erase w` holds **syntactically by `rfl`**. `refineVal m := .isectBase m` consumes `m` at `γ`, while `refineProof P m` demotes `m` via `demote_to_zero` to extract `HasZeroType Γ (refineProof P m) (subst0 (refineVal m) P)` at **`zeroVec` (`0` linear consumption)**. This powers Diehl–Firsov–Stump zero-cost ornaments (`VecBool n`, `VecRefined l A n`, `v2l`/`l2v` erasing to `λ x. x` by `rfl`, `appL2appV_unconditional`) and Stump's `IndCNat` (`stump_isect_induction`).
- **Graded heap operational semantics (`HeapSemantics.lean`):**
  `HeapConfig := ⟨H : List HeapCell, t : Term⟩` tracks physical addresses `addr = H.length - 1 - i` (`cellAtAddr`) and remaining cell budgets `grade ∈ {0, 1, ω}`. Runtime `EvalFrame`s cover **only** `Mode.one` holes with `holeGrade ∈ {1, ω}`; `0`-mode proof positions are never entered (`HeadHeapStep.eqElimBeta` contracts `eqElim A C r x y pf ↝ r` silently in 1 step, simulated in `headHeapStep_simulates_steps` via closed equality canonicity `Safety.closed_value_type_whnf`!). `consumeAt p g` faults on `.zero`, transitions `.one ↦ some .zero` at `p = .one` (`single_pointer_consumption`), and preserves `.omega ↦ some .omega`, establishing `heap_adequacy`, `heap_preservation`, `heap_no_zero_deref`, `heap_progress`, and `zero_heap_noninterference`.

---

## 3. Kripke Open Normalization, Choice-Free Conversion, and Checker Completeness

`DisplayedSelf/Core/{OpenNorm/*,Checker,CheckerComplete,CheckerCompleteFinal}.lean` discharges decidable conversion and bidirectional completeness for open terms in `0 Classical.choice`:

1. **Choice-free minimization via `Acc.rec` (`OpenNorm/Nf.lean`):**
   `ParRed` is deterministic under complete development `cdIter k t`. Given a `Prop`-valued weak-normalization witness `WN t := ∃ nf, ParSteps t nf ∧ isNf nf = true`, `parSteps_to_exists_cdIter` yields `∃ k, isNf (cdIter k t) = true`. Defining `SearchRel P m n := (m = n + 1 ∧ P n = false)`, `acc_search_of_le` proves `Acc (SearchRel P) 0` in `Prop` (a subsingleton, so eliminating `∃ k` into `Acc` uses **zero `Classical.choice`**!), and `Acc.rec` computes `findNat : { k : Nat // P k = true }` in `Type` by bounded linear search from `0`. This yields `normalizeOfWN`, `normalizeWellTyped`, and `decidable_conv_wellTyped` purely constructively.
2. **Mode-erased Kripke reducibility over all renamings (`OpenNorm/Rel.lean`, `Env.lean`, `Box.lean`, `Nu.lean`, `Fwd.lean`):**
   - **Mode and usage erasure:** `Fund Γ t A := ∀ ρ, KSemEnv Γ ρ → ∃ l, Canon l (psubst ρ A) (psubst ρ t)` ignores `Mode` (`σ`) and `Usage` (`γ`) completely (`HasQTypeM σ Γ γ t A → Fund Γ t A`).
   - **Neutral heads (`isNe`):** Both `.var i` and `.fixComp A b` (when `isNf A && isNf b`) are neutral roots (`isNe = true`), closed under stuck eliminators (`wne_app`, `wne_letPair`, `wne_eqElim`, `wne_absurd`, `wne_unitElim`, `wne_caseSum`, `wne_indBox`, `wne_outNu`, `wne_indIBox`, `wne_isectBase`, `wne_isectFiber`, `wne_bindComp`, `wne_fixComp`).
   - **Renaming-quantified Kripke layers (`KInterpLayer l Below T Out`):** Every clause anchors `T` via `ParSteps T (...)` (plus `neutralTy : WNe T → (∀ t, Out t ↔ WNe t)`). Binding type formers (`pi`, `sigma`, `isect`) quantify over all variable renamings `ξ : Nat → Nat` (`∀ ξ, KInterpLayer l Below (rename ξ A) (PA ξ)`), proving CR4 (`kinterpLevel_rename`) directly by function composition without simultaneous substitution inside `KInterpLayer`, alongside CR1 (`kinterpLevel_wn`), CR2 (`kinterpLevel_back`), CR3 (`kinterpLevel_ne`), and element forward closure (`kinterpLevel_efwd` in `Fwd.lean`).
   - **Normal-parameter pinning on fixpoints:** `KInterpLayer.{box,nuBox,ibox}` requires `isNf Pa = true` on the reduced parameter `Pa` (achieved via `kinterpLevel_wn_type` + `KInterpLayer.fwd`/`back` in `kinterp_nuBox_gen`), so `KInterpLayer.det` and `KInterpLayer.fwd` equate convertible parameters **syntactically** via `isNf_conv_eq`.
   - **Depth-stratified open coinduction (`SemNuAtOpen`):** Unlike closed `LogicalRel.SemNu` (impredicative post-fixpoint `∃ R, R t ∧ ...`), `OpenNorm` defines `SemNuOpen P Pa PPa t := ∀ d : Nat, SemNuAtOpen P Pa PPa d t` (`0 ↦ WN t`; `d + 1 ↦ WN t ∧ SemPolyOpen ... (SemNuAtOpen ... d) (.outNu P Pa t)`), using `semPoly_forall` + `kinterpLevel_efwd` to commute `∀ d` through finite polynomial layers.
   - **Identity environment (`kSemEnv_id`):** For any `WfCtx Γ`, lifting `varSub` across `A :: Γ` uses CR3 on `wne_var 0` (`kSemEnv_lift`), yielding `open_normalization : WfCtx Γ → HasQTypeM σ Γ γ t A → WN t`.
3. **Untyped weak-head standardization (`OpenNorm/Standardization.lean`):**
   `QS` is deterministic weak-head reduction (`PureStep` minus `retCong`, matching `pureStepOpt` 1-to-1 via `opt_of_qs`). `HP f f' := ParRed f f' ∧ SimP f f' ∧ BaseP f f'` is proved closed under parallel substitution (`main_hp`), establishing the untyped theorem `parSteps_head_normalization`: *any* term `T` with `ParSteps T H` and `typeHead? H = some tag` reaches `typeHead? (pureRunSteps n T) = some tag` for some finite `n`.
4. **Bidirectional checker soundness and completeness (`Checker.lean`, `CheckerComplete.lean`, `CheckerCompleteFinal.lean`):**
   - `Checker.lean` implements primitive `Nat`-recursive `checkerAt fuel convFuel` using `whnfCheck := pureRunSteps` to expose type heads, `convCheck` (`cdIter`), `subTypeCheck` (`subTypeNf (cdIter c A) (cdIter c B)`), `rConvCheck` (`rCdIter`), `joinUsageM`, and `scaleVec (σ * ω)`.
   - `CheckerComplete.lean` proves `subTypeNf_iff` (`subTypeNf A B = true ↔ SubType A B` on `ParRed`-normal forms) and `whnfCheck_stable` (once `pureRunSteps n T` hits a `TypeHeadTag`, `pureStepOpt` returns `none` for all larger fuels).
   - Because inferring `letPair` or `bindComp` pushes a binder type read from `whnfCheck` of an inferred subterm (which is a `SubType` of the declarative type!), completeness is proved under **pointwise context subtyping `CtxSub Γ' Γ`** (`Compl σ Γ γ t A`), discharging `inferTypeM_complete'` and `checkQType_complete'` under the exact two-sided-sharp side conditions `ModeOk` (`bindComp` in checked position) and `RNormalizingIsect` (decidably `syntacticIsect t = true`).

---

## 4. Architectural Synthesis: Extending `DisplayedSelf.Core` to `AuroraCore`

### 4.1 Polarized Classical/Process Mode `K` (`λ̄μμ̃` + `System D` + `∂CBPV`) and Ghost Mode `G`

Extending `DisplayedSelf.Core` to `(L_SkewRig ⇄ K_μ~μ) < M_s < G` preserves both `Consistency` (`LogicalRel`) and `OpenNorm` (`0 Classical.choice`) provided four structural invariants are enforced in the kernel:

1. **Mode-Stratified Syntax & Value-Only Type Indexing (Dissolving the Fire Triangle):**
   - Split syntax by mode family rather than dumping active classical commands into `M_s` terms:
     - Single-conclusion intuitionistic expressions `Term_M` (for $M_s$ and $G$) and closure-free object expressions `Term_L` (over `FIPGrade` `{zero, uniq, lin, omega, bot}` + coeffect $\mathcal{R}$),
     - Polarized sequent processes in $K$: producers $v$, consumers/coterms $e$, and cuts $c = \langle v \mid A : s \mid e \rangle$ typing $\Psi ; \Gamma \vdash_K c \mid \Delta$.
   - **Hard Indexing Boundary:** Dependent type families $x : A \vdash_{M_s} B(x)$, `eqTy`, `ibox` indices, and `subst0` in $M_s$/$G$ accept **only** single-conclusion value expressions (`Mode.zero` contemplative terms in $M_s$ or $\uparrow^{M_0}_L$ pure values), **never** active $K$-producers $\mu\alpha.\,c$.
   - **`∂CBPV` Thunking (`↑^{M_0}_K`) and Synchronized Dependent `let`:**
     - Suspending a $K$-command yields an inert pure value `.thunkK c : .upK Δ_ty` in $M_0$. Because `.thunkK c` is a syntactic value (`isCanon (.thunkK _) = true`) that does not capture $M_0$ continuations, $M_0$ and $G$ can form dependent predicates $B(\mathsf{thunkK}(c))$ and transport proofs across `Conv` of thunks without Herbelin's $\Sigma$-projection collapse.
     - Dually, negative co-dependent co-telescopes $A \setminus_\alpha B(\hat{\alpha})$ (`CoReceipt`, public-coin challenge steps, reverse-mode GKR cotangent pullbacks) index the residual obligation over the **thunked coterm** $\hat{\alpha} : \uparrow^{M_0}_{K^-} A^-$—an inert $M_0$ value!
     - Eliminating a forced positive computation $t : \downarrow^K_{M_0} A$ into a dependent computation type binds evaluation synchronously (`syncLet x := t in X(x)`), reducing in `ParRed` **only** when $t = \mathsf{retK}(v)$ is a pure thunkable value and remaining neutral (`wne_syncLet`) otherwise.

2. **Resolving Lafont's Critical Pair via `System D` Cut Polarity + `fixK` Opacity in `ParRed`:**
   - **Landmine:** In unpolarized $\bar{\lambda}\mu\tilde{\mu}$, a cut $\langle \mu\alpha.\,c_1 \mid \tilde{\mu}x.\,c_2 \rangle$ has a non-confluent critical pair ($\mu$-first CBV vs. $\tilde{\mu}$-first CBN), which would destroy `parRed_diamond` and collapse `pi_inj`, `KInterpLayer.det`, and `CheckerComplete`!
   - **Exact fix:** Every `System D` cut $\langle v \mid A : s \mid e \rangle$ carries its explicit evaluation discipline $s \in \{+, -, \wedge, \vee\}$ (`↓⁺` strict cell, `↑⁻` virtual wire, `↓_need` shared DAG wire, `↑_coneed` control join-point):
     - At $s = +$ (CBV), $\mu\alpha.\,c_1$ has priority ($\tilde{\mu}x.\,c_2$ fires only against focused positive values $V^+$ so arguments evaluate first);
     - At $s = -$ (CBN), $\tilde{\mu}x.\,c_2$ has priority ($\mu\alpha.\,c_1$ fires only against focused negative covalues $E^-$ so producers inline without committing);
     - At $s \in \{\wedge, \vee\}$, reduction gates on head demand / head yield (`[Archaeology 11 §3.3](11-sogats-stc-and-declarative-metatheory.md)`).
     Critical overlap vanishes completely, restoring Takahashi's single-step `completeDev` triangle!
   - **Separating finite cuts from unbounded process recursion:** Just as `DisplayedSelf.Core` keeps `fixComp` opaque in `ParRed` (`ParRed.fixCong` only, unfolding solely in operational `Step.fixUnfold`), unbounded process/actor recursion `fixK` in $K$ MUST have congruence-only `ParRed` (`isNe (.fixK ...) = true`) while recursion-free polarized `System D` cuts normalize strongly (via symmetric orthogonality candidates $(P^+, P^-)$ with $P^+ = (P^-)^\Perp$ inside `KInterpLayer` for `upK`). Or even simpler for the ~2,500-LoC self-verified kernel: keep `.thunkK c` congruence-only in $M_s$ definitional `ParRed` (reducing embedded $M_s$/$L$ subterms inside $c$) and certify $K$-process/cut equivalences via explicit `Exact` / bisimulation steps (`Step_K`), matching `InterpLayer.comp` (`Out _ ↔ True`) in `LogicalRel` and `Safety.comp_no_escape` (`thunkK_no_escape`)!

3. **One-Way Ghost Mode `G` (`NO ↓` from `G` to `M_s`/`L`/`K`) Preserving Both `Consistency` and `0-Choice` `OpenNorm`:**
   - **Hereditary Sub-Derivation Closure (`m ≤ M_s`):** Because `modeLe` forbids any elimination or type-index dependency from `G` into `M_s`, `L`, or `K`, every typing derivation at mode $m \in \{L, K, M_s\}$ contains **zero** `G`-subderivations. Therefore, `DisplayedSelf.Core.LogicalRel`, `Consistency` (closed `Nat`/`Box` canonicity), `Safety.progress`, and `HeapSemantics` transfer to $(L \leftrightarrows K) \le M_s$ **without a single classical hypothesis**.
   - **Why `OpenNorm` and choice-free conversion survive even *inside* `G`:** Inside `G`, equip `G` with impredicative proof-irrelevant `Prop_G` (eliminating only into `Prop_G` + singleton `Empty`/`Eq`, modeling classical/probabilistic games and RBR `Live` predicates soundly in standard set/Lean-`Prop` semantics). Any classical or cryptographic game postulate `ax : P` in `G` (with well-formed closed signature `⊢_G P : Prop_G`) is a **neutral constant** in `ParRed` (`isNe (.ax id) = true`, zero non-confluent rewrite rules!). By `KInterpLayer` CR3 (`kinterpLevel_ne`), `WNe (.ax id)` inhabits the Kripke interpretation of `P` automatically! Consequently, **`open_normalization`, `findNat` (`0 Classical.choice`), and `decidable_conv_wellTyped` hold across all of `(L ⇄ K) < M_s < G`**, while `Kernel A` and `Kernel B` remain 100% `choice`-free!
   - **Eliminating `RNormalizingIsect` in `AuroraCore`:** Replace unconstrained `RConv (erase w) (erase p)` in `isectIntro` with **syntactic erasure equality** `erase w = erase p` (`syntacticIsect`). Every zero-cost refinement (`Refined`, `GIDesc` ornaments, `MuLev`, `allPoly .param`, `WhereStatic`) satisfies `erase w = erase p` by `rfl`, while `OpenErasure.closed_isectIntro_completeness_fails` (`D₃`) is eliminated from the calculus at the root.

---

### 4.2 Controlled Unfolding (Gratzer / `AnTT`) and Native `Word64` Scalars: What Survives vs. What Breaks

#### A. Opaque-by-Default Controlled Unfolding (`Σ_glob` + Phase Set $\mathcal{U}$)

`DisplayedSelf.Core` has no global constant table (`Surface.Elaborate` inlines all `def`s, making every definition globally transparent). Adding top-level `.const c` declarations `(c : A_c := body_c) ∈ Σ_glob` (acyclic, ordered by declaration index) gated by an active unfolding set $\mathcal{U} \subseteq \mathsf{Dom}(\Sigma_{\text{glob}})$ changes `EvalCheck` and `OpenNorm` in three exact places:

1. **What survives intact for any fixed $\mathcal{U}$:**
   - `ParRed_U` adds `ParRed_U.delta : c ∈ U → ParRed_U (.const c) body_c` (and `ParRed_U.constRefl` always), with `completeDev_U (.const c) := if c ∈ U then body_c else .const c`. Because `.const c` is nullary, `.app (.const c) a` has zero critical overlap with `appBeta`, so `parRed_triangle`, `conv_confluence`, and `SubType_U` inversions hold for every $\mathcal{U}$, with monotonicity $\mathcal{U}_1 \subseteq \mathcal{U}_2 \implies \mathsf{Conv}_{\mathcal{U}_1} \subseteq \mathsf{Conv}_{\mathcal{U}_2}$.
   - In `OpenNorm/Nf.lean`, `isNe_U (.const c) := decide (c ∉ U)` and `isNf_U (.const c) := decide (c ∉ U)`. Whenever $c \notin \mathcal{U}$, `.const c` is an atomic neutral (`WNe_U (.const c)`), so CR3 (`kinterpLevel_ne`) discharges `fund_const` in **$O(1)$ without inspecting or normalizing `body_c`**!

2. **What BREAKS if $\mathcal{U}$ is not upward-closed along `unfold_deps` (The Phase-Mismatch Landmine):**
   - **Falsifier:** Suppose `h : U₀ := natTy` (sealed by default) and `c : .const h := zeroNat` is checked under private unfolding $\mathcal{U}_c = \{h\}$ (since `zeroNat : natTy ≡_{h} .const h`). If a downstream declaration unlocks `c` ($\mathcal{U} = \{c\}$) **without** unlocking `h` ($h \notin \mathcal{U}$), then `.const c` has neutral type `.const h` (`WNe_U (.const h)`), yet `.const c` $\delta$-steps in `ParRed_U` to canonical `zeroNat = .roll ppolyNat ...` (`isCanon = true`)!
     - **Subject reduction (`Preservation.lean`) fails:** `zeroNat` cannot inhabit neutral `.const h` under `Conv_{c}`.
     - **`OpenNorm` (`Fwd.lean` `kinterpLevel_efwd` and `Rel.lean` `KInterpLayer.neutralTy`) fails:** `.const h` is interpreted by `WNe_U`, which contains `.const c`? No—forward closure along `.const c ↝ zeroNat` requires `WNe_U zeroNat`, which is **false**!
   - **Exact `AnTT` resolution for `AuroraCore`:**
     - Each declaration `c` records two minimal dependency sets: $\mathcal{U}_{\text{sig}(c)}$ (constants unfolded to check `A_c : U_l`) and $\mathcal{U}_{\text{body}(c)} \supseteq \mathcal{U}_{\text{sig}(c)}$ (constants unfolded to check `body_c : A_c`).
     - Referencing `c` *opaquely* ($c \notin \mathcal{U}$) requires only $\mathcal{U}_{\text{sig}(c)} \subseteq \mathcal{U}$ (zero dependency on `body_c` or $\mathcal{U}_{\text{body}(c)}$!).
     - Unlocking `c` ($c \in \mathcal{U}$) enforces **phase entailment $\mathcal{U}_{\text{body}(c)} \subseteq \mathcal{U}$** (while every helper `d` that `body_c` itself treated *opaquely*, $d \notin \mathcal{U}_{\text{body}(c)}$, remains **sealed**!). Under $\mathcal{U}_{\text{body}(c)} \subseteq \mathcal{U}$, `body_c : A_c` weakens monotonically into `HasQTypeM_U`, preserving `subject_reduction`, `KInterpLayer_U` CR1–CR4 + `efwd`, and `Standardization.QS_U` (`QS_U.delta : c ∈ U → QS_U (.const c) body_c`)!
     - Furthermore, keep $\mathcal{U}$ in the **judgment context** ($\Psi ; \mathcal{U} ; \Gamma ; \gamma \vdash^\sigma_m t : A$) rather than as a stuck runtime term wrapper `.unfoldIn`, so closed values never get stuck behind phase casts.

3. **What splits in `EvalCheck.lean`:**
   - In `DisplayedSelf.Core.EvalCheck`, `pureStepOpt` served both as `Checker.whnfCheck` and as the closed concrete evaluator. In `AuroraCore`, split them cleanly:
     - **Conversion WHNF (`whnfCheck U fuel T := pureRunStepsU U fuel T`):** unfolds `.const c` **iff $c \in \mathcal{U}$** (sound for `Conv_U` and complete via `Standardization.parSteps_head_normalization` at $\mathcal{U}$).
     - **Operational Evaluator (`evalStepOpt Σ_glob` / `HeapSemantics`):** unfolds **all** computational `.const c ∈ Σ_glob` ($\mathcal{U}_{\text{all}} = \mathsf{Dom}(\Sigma_{\text{glob}})$), ensuring closed operational canonicity and `Safety.progress` never stall on a sealed definition!

#### B. Native 64-Bit `Word64` Scalars (and Slice Primitives)

Adding `.word64Ty : U₀` (`TypeHeadTag.word64Ty`, `isRigid = true`), `.word64Lit (w : UInt64)` (`zeroVec` usage), total unary/binary machine ops (`.word64UnOp`, `.word64BinOp`, `.word64Cmp`), and $O(1)$ equality branching (`decEqWord64`) eliminates unary Peano `Nat.rec` overhead while requiring three exact invariants to avoid breaking `Preservation`, `OpenNorm`, and `Standardization`:

1. **Total Machine Evaluation (Protecting `Safety.progress` and Canonicity):**
   - Every pure `W64BinOp` (including unsigned/signed `div` and `rem` at divisor `0`, matching RISC-V / Lean `UInt64` total conventions `x / 0 = 0` or `2^64 - 1`, `x % 0 = x`) MUST be a total function `UInt64 → UInt64 → UInt64`. A stuck pure division-by-zero on closed literals would falsify `Safety.progress` and `closed_word64_canonicity`.
2. **Ground-Only Literal Folding in `ParRed` (Protecting Linear Conservation & Takahashi Triangle):**
   - **Landmine:** Do **not** add open ring/annihilation rewrites (`x * 0 ↝ 0`, `x & 0 ↝ 0`, `x ⊕ x ↝ 0`) to definitional `ParRed`!
     - If `x :^1 Word64` (or `lin` in `SkewRig`) has linear grade `1`, reducing `word64BinOp .and (.var 0) (.word64Lit 0) ↝ .word64Lit 0` changes runtime usage from `[.one]` to `[.zero]`, **falsifying `subject_reduction`** because `¬ SubGrade .zero .one`! By contrast, ground folding `word64BinOp op (.word64Lit w₁) (.word64Lit w₂) ↝ .word64Lit (eval op w₁ w₂)` preserves `HasQTypeM` because `word64Lit_typing_inv` already gives `SubUsage (zeroVec Γ.length) γ₁` and `SubUsage (zeroVec Γ.length) γ₂`, hence `SubUsage (zeroVec Γ.length) (addVec γ₁ γ₂)`.
     - Non-left-linear rules (`x ⊕ x ↝ 0`) also break Takahashi's single-step `parRed_triangle` when the two copies of `x` step to distinct intermediate parallel reducts.
     - Open algebraic ring/bitvector identities belong in **Slotted E-Graph `Exact` certificates and `R_lrat_rup` / `R_grobner` `CertCut` judges**, keeping `ParRed` strictly ground-confluent!
3. **Binary Strict Eliminators in `OpenNorm/Nf.lean` (`isNe`) and `Standardization.lean` (`QS`):**
   - **Landmine in `isNe`:** Every eliminator in `DisplayedSelf.Core` today has a **single** scrutinee (`isNe (.app q f a) = isNe f && isNf a`). For a *binary* strict primitive `word64BinOp op a b`, `(.word64Lit 5) + (.var 0)` has a **canonical** first argument (`isNe (.word64Lit 5) = false`) and a **neutral** second argument (`isNe (.var 0) = true`)! If `isNe` only checked `isNe a && isNf b`, then `5 + x` would be neither `isNe` nor reducible to `.word64Lit w`, **breaking `fund_word64BinOp` in `OpenNorm`**!
   - **Exact fix for `OpenNorm` and `Standardization`:**
     - Define `isNf (.word64BinOp op a b) := isNf a && isNf b && !(isWord64Lit a && isWord64Lit b)`, and define:
       $$\mathsf{isNe}\;(\mathsf{.word64BinOp}\;\mathit{op}\;a\;b) \;:=\; (\mathsf{isNe}\;a \mathbin{\&\&} \mathsf{isNf}\;b) \;\mathbin{||}\; (\mathsf{isWord64Lit}\;a \mathbin{\&\&} \mathsf{isNe}\;b)$$
       (and identically for `word64Cmp` and `decEqWord64`). Under `SemWord64Open t := WNe t ∨ ∃ w, ParSteps t (.word64Lit w)`, all four combinations `(WNe/Lit) × (WNe/Lit)` in `fund_word64BinOp` close immediately!
     - In `Standardization.QS` (and `EvalCheck.pureStepOpt` / `HeapSemantics.EvalFrame`), enforce **left-to-right deterministic evaluation**: `QS.binOpL` steps `a ↝ a'`, `QS.binOpR` steps `b ↝ b'` **only when `a = .word64Lit w₁`**, and `QS.binOpBeta` contracts `(.word64Lit w₁) (.word64Lit w₂)`. This keeps `QS` deterministic (`opt_of_qs`) and preserves `parSteps_head_normalization` (needed whenever `word64Cmp` or `decEqWord64` drives a dependent type motive!).
     - Replace $2^{64}$-step unary Peano recursion on `Word64` with $O(1)$ `decEqWord64` (`ParRed` reduces `decEqWord64 (.word64Lit w₁) (.word64Lit w₂)` in 1 step to `.inl (.refl _)` or `.inr _`) plus 64-step bit-decomposition / `R_lrat_rup` `CertCut`.
