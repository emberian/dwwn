module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.Polygraph

/-!
# `Aurora.Meta.PolarizedMetatheory` — Polarized `CAL`/`System D` Cut-Elimination, Herbelin Impossibility & `∂CBPV`, Unified Phase Lattice, & Strict Module Substitution

Mechanizes the core metatheory of `AuroraCore` grounded in primary sources (`Downen–Ariola 2020`
System D, `Hackett–Hutton 2019` Clairvoyant Call-by-Need, `Herbelin 2005` Fire Triangle,
`Pédrot–Tabareau POPL 2020` `∂CBPV`, `Theocharis–Brady 2026` Erasure Phase Distinction) across
five interlocking pillars (`0 sorry`, `0 axiom`, `0 native_decide`, `0 partial`, `0 Classical.choice`
in `Type` definitions):

1. **`CAL` + Downen–Ariola `System D` 4-Shift Polarized Sequents, Demand-Driven Call-by-Need, & Cut-Elimination**:
   - Polarized formulas `PolFormula : SysDPolarity → Type` with the full System D 4-shift matrix
     (`downShift` $\downarrow_s : s \to +$, `upShift` $\uparrow_s : s \to -$, `posLift` $s\Uparrow : + \to s$,
     `negLift` $s\Downarrow : - \to s$) and strict De Morgan involution `calDualFormula`
     (`calDualFormula_involutive`);
   - Authentic CBV (`+`, `β_μ`), CBN (`-`, `β_μ̃`), demand-driven CBNeed (`]`, Fig. 8 + Clairvoyant
     drop), and CBConeed (`[`, Fig. 9) cut-reduction (`lafont_critical_pair_unique_priority`,
     `stepPolCmd_deterministic`, `stepPolCmd_preserves_typing`, `focalize_val_sound`,
     `cbneed_evaluates_rhs_at_most_once`).

2. **Mechanized Herbelin Fire-Triangle Impossibility & `∂CBPV` $\uparrow^{M_s}_{K^-}$ Thunk Suspension**:
   - Derives `herbelin_fire_triangle_inconsistent` from purely local, generic $\lambda\mu + \Sigma$
     rules (`beta_mu`, `named_compCont`, `eta_mu`, `beta_sigma_fst`, unrestricted dependent `dsnd`);
   - Formalizes Pédrot–Tabareau `∂CBPV` Compatibility (`Compat`), Linearity (`IsLinearCont`), and
     Thunkability (`IsThunkable`, proving `kRet_isThunkable` and `kAbort_not_thunkable`), plus
     synchronized dependent `dletSync` and `polarized_thunk_model_consistent`.

3. **Typed `BranchRights` Over Polarized Sequents & `(Φ ; Δ)`**:
   - Reuses `Aurora.Core.Syntax.BranchRights`, `Aurora.Core.Umem.UmemView`, and `FIPGrade` directly
     with full typing evidence (zero phantom indices!): `snapshot_duplicable_of_pcmCore`,
     `halfCut_non_duplicable_non_droppable`, `plugHalfCut_consumes_linExact_uniquely`.

4. **Harper–Sterling / Theocharis–Brady Unified Phase Lattice (`UnifiedPhase`) Across All 5 Aurora Axes**:
   - Bounded lattice laws + covariant homomorphism into `Aurora.Core.PhaseEnv.Entails` / `PhaseProp`;
   - Theocharis–Brady (2026, Fig. 1) synthetic erased-phase modality `ErasedModal P A` (`mark`/`unmark`
     β+η isomorphism, compile-time `Unit` collapse, runtime `Empty` noninterference Theorem 14);
   - Functorial restrictions across Ghost `G` isolation, `.zero`-erased `Type`-valued `Rewrite3`
     3-cells, Controlled Unfolding (`sealSym`), `@Hid`/`@Pub` noninterference with public transcript
     preservation (`expr_pub_phase_noninterference`, `pureTerm_pub_phase_noninterference`), and
     `calf` cost-vs-behavior homomorphism.

5. **Strict Graded Left-Module Substitution Metatheory (`UsageGrade ↷ FIPGrade`) Over `(Φ ; Δ)`**:
   - Strict left-module context scaling (`scaleDeltaCtx_one`, `scaleDeltaCtx_comp`,
     `scaleDeltaCtx_unused_of_zero`, `scaleDeltaCtx_splitCtx`);
   - `Φ`-weakening, unused `Δ`-framing, simultaneous `Φ`-substitution (`substPhiExpr_sound`), and
     general multi-grade framed `Δ`-head substitution (`substDeltaHead`, `substDeltaHead_sound`)
     across `.zero`, `.one` (`.lin`/`.linExact`), and `.omega` (`.zero`/`.lin`/`.linExact`/`.omega`/`.uniq`),
     with `substSingleDeltaVar_sound` as a direct corollary!
-/

public section

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Polygraph

/-! ## 1. `CAL` + Downen–Ariola `System D` 4-Shift Polarized Sequents, Call-by-Need, & Cut-Elimination -/

/-- Polarized formulas indexed by all four `System D` / `CAL` disciplines (`pos`, `neg`, `need`, `coneed`),
featuring Downen–Ariola's complete 4-shift matrix (Fig. 10 & Fig. 13):
- thin shifts: `downShift` ($\downarrow_s : s \to +$), `upShift` ($\uparrow_s : s \to -$);
- thick shifts: `posLift` ($s\Uparrow : + \to s$), `negLift` ($s\Downarrow : - \to s$). -/
inductive PolFormula : SysDPolarity → Type where
  -- Positive (`.pos`) producers
  | unitP     : PolFormula .pos
  | zeroP     : PolFormula .pos
  | boolP     : PolFormula .pos
  | wordP     (w : Nat) : PolFormula .pos
  | tensor    (A B : PolFormula .pos) : PolFormula .pos
  | sumP      (A B : PolFormula .pos) : PolFormula .pos
  | downShift (s : SysDPolarity) (A : PolFormula s) : PolFormula .pos
  | impP      (A : PolFormula .neg) (B : PolFormula .pos) : PolFormula .pos
  -- Negative (`.neg`) consumers
  | botN      : PolFormula .neg
  | topN      : PolFormula .neg
  | coBoolN   : PolFormula .neg
  | coWordN   (w : Nat) : PolFormula .neg
  | parN      (A B : PolFormula .neg) : PolFormula .neg
  | withN     (A B : PolFormula .neg) : PolFormula .neg
  | upShift   (s : SysDPolarity) (A : PolFormula s) : PolFormula .neg
  | coSub     (A : PolFormula .pos) (B : PolFormula .neg) : PolFormula .neg
  -- Thick System D shifts `s⇑ : + → s` and `s⇓ : - → s` across ALL four disciplines `s`
  | posLift   (s : SysDPolarity) (A : PolFormula .pos) : PolFormula s
  | negLift   (s : SysDPolarity) (A : PolFormula .neg) : PolFormula s

/-- Classical Adjoint Logic (`CAL`) De Morgan formula involution `A ↦ A^⊥` across all connectives
and all four System D shifts (`(↓_s A)^⊥ = ↑_{s^⊥} A^⊥`, `(s⇑ A)^⊥ = s^⊥⇓ A^⊥`). -/
@[expose] def calDualFormula : {p : SysDPolarity} → PolFormula p → PolFormula p.calDual
  | .pos, .unitP => .botN
  | .pos, .zeroP => .topN
  | .pos, .boolP => .coBoolN
  | .pos, .wordP w => .coWordN w
  | .pos, .tensor A B => .parN (calDualFormula A) (calDualFormula B)
  | .pos, .sumP A B => .withN (calDualFormula A) (calDualFormula B)
  | .pos, .downShift s A => .upShift s.calDual (calDualFormula A)
  | .pos, .impP A B => .coSub (calDualFormula A) (calDualFormula B)
  | .neg, .botN => .unitP
  | .neg, .topN => .zeroP
  | .neg, .coBoolN => .boolP
  | .neg, .coWordN w => .wordP w
  | .neg, .parN A B => .tensor (calDualFormula A) (calDualFormula B)
  | .neg, .withN A B => .sumP (calDualFormula A) (calDualFormula B)
  | .neg, .upShift s A => .downShift s.calDual (calDualFormula A)
  | .neg, .coSub A B => .impP (calDualFormula A) (calDualFormula B)
  | s, .posLift _ A => .negLift s.calDual (calDualFormula A)
  | s, .negLift _ A => .posLift s.calDual (calDualFormula A)

private theorem polFormula_downShift_heq :
    {p₁ p₂ : SysDPolarity} → (hp : p₁ = p₂) →
    {A₁ : PolFormula p₁} → {A₂ : PolFormula p₂} →
    cast (congrArg PolFormula hp) A₁ = A₂ →
    PolFormula.downShift p₁ A₁ = PolFormula.downShift p₂ A₂
  | _, _, rfl, _, _, rfl => rfl

private theorem polFormula_upShift_heq :
    {p₁ p₂ : SysDPolarity} → (hp : p₁ = p₂) →
    {A₁ : PolFormula p₁} → {A₂ : PolFormula p₂} →
    cast (congrArg PolFormula hp) A₁ = A₂ →
    PolFormula.upShift p₁ A₁ = PolFormula.upShift p₂ A₂
  | _, _, rfl, _, _, rfl => rfl

private theorem polFormula_posLift_heq :
    {s₁ s₂ : SysDPolarity} → (hs : s₁ = s₂) →
    {A₁ A₂ : PolFormula .pos} → A₁ = A₂ →
    cast (congrArg PolFormula hs) (PolFormula.posLift s₁ A₁) = PolFormula.posLift s₂ A₂
  | _, _, rfl, _, _, rfl => rfl

private theorem polFormula_negLift_heq :
    {s₁ s₂ : SysDPolarity} → (hs : s₁ = s₂) →
    {A₁ A₂ : PolFormula .neg} → A₁ = A₂ →
    cast (congrArg PolFormula hs) (PolFormula.negLift s₁ A₁) = PolFormula.negLift s₂ A₂
  | _, _, rfl, _, _, rfl => rfl

private theorem polFormula_congr2 {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  rw [ha, hb]

/-- **Strict `CAL` Formula Involution (`calDualFormula_involutive`):**
For every polarity `p` and formula `A : PolFormula p` (including all 4 System D shifts), `(A^⊥)^⊥ = A`. -/
theorem calDualFormula_involutive :
    {p : SysDPolarity} → (A : PolFormula p) →
    cast (congrArg PolFormula (SysDPolarity.calDual_involutive p))
      (calDualFormula (calDualFormula A)) = A
  | .pos, .unitP => rfl
  | .pos, .zeroP => rfl
  | .pos, .boolP => rfl
  | .pos, .wordP _ => rfl
  | .pos, .tensor A B =>
    polFormula_congr2 PolFormula.tensor (calDualFormula_involutive A) (calDualFormula_involutive B)
  | .pos, .sumP A B =>
    polFormula_congr2 PolFormula.sumP (calDualFormula_involutive A) (calDualFormula_involutive B)
  | .pos, .downShift s A =>
    polFormula_downShift_heq (SysDPolarity.calDual_involutive s) (calDualFormula_involutive A)
  | .pos, .impP A B =>
    polFormula_congr2 PolFormula.impP (calDualFormula_involutive A) (calDualFormula_involutive B)
  | .neg, .botN => rfl
  | .neg, .topN => rfl
  | .neg, .coBoolN => rfl
  | .neg, .coWordN _ => rfl
  | .neg, .parN A B =>
    polFormula_congr2 PolFormula.parN (calDualFormula_involutive A) (calDualFormula_involutive B)
  | .neg, .withN A B =>
    polFormula_congr2 PolFormula.withN (calDualFormula_involutive A) (calDualFormula_involutive B)
  | .neg, .upShift s A =>
    polFormula_upShift_heq (SysDPolarity.calDual_involutive s) (calDualFormula_involutive A)
  | .neg, .coSub A B =>
    polFormula_congr2 PolFormula.coSub (calDualFormula_involutive A) (calDualFormula_involutive B)
  | s, .posLift _ A => by
    have hA : calDualFormula (calDualFormula A) = A := calDualFormula_involutive A
    cases s <;> exact congrArg (PolFormula.posLift _) hA
  | s, .negLift _ A => by
    have hA : calDualFormula (calDualFormula A) = A := calDualFormula_involutive A
    cases s <;> exact congrArg (PolFormula.negLift _) hA

/-- Packaged polarized formula `(p, A)` for sequent contexts `(Γ ; Δ)`. -/
abbrev PolTy := Sigma PolFormula

/-- Deterministic priority choice on Lafont's critical pair `⟨μ α. c₁ | p | μ̃ x. c₂⟩`
(Downen–Ariola System D Fig. 12: CBV `.pos` and demanding CBNeed `.need` run `β_μ` first so
`μ̃` only substitutes evaluated values; CBN `.neg` and co-demanding CBConeed `.coneed` run `β_μ̃` first). -/
inductive CutPriority where
  | muPriority
  | muTildePriority
  deriving DecidableEq, Repr, Inhabited

/-- Priority selection driven strictly by `p.isProducerFocused`:
`true` (`.pos` CBV / `.need` CBNeed) selects `.muPriority` (producer evaluates to a value first);
`false` (`.neg` CBN / `.coneed` CBConeed) selects `.muTildePriority` (consumer binds unevaluated producer). -/
@[expose] def polarityPriority (p : SysDPolarity) : CutPriority :=
  if p.isProducerFocused then .muPriority else .muTildePriority

-- Polarized System D sequent calculus AST (`PolVal`, `PolCoval`, `PolTerm`, `PolCoterm`, `PolCmd`)
-- with all four shifts (`vDown`/`cDown`, `upIntro`/`cUp`, `vPosLift`/`cPosLift`, `negLiftIntro`/`cNegLift`)
-- and subtractive half-cut (`coSubIntro`/`cCoSub`).
mutual
  /-- Focalized weak-head values `W` (System D Fig. 12). -/
  inductive PolVal : Type where
    | vUnit
    | vBool    (b : Bool)
    | vWord    (w : Nat) (val : Nat)
    | vPair    (v₁ v₂ : PolVal)
    | vInl     (v : PolVal)
    | vInr     (v : PolVal)
    | vDown    (s : SysDPolarity) (t : PolTerm)
    | vPosLift (s : SysDPolarity) (v : PolVal)

  /-- Focalized forcing covalues `F` (System D Fig. 12). -/
  inductive PolCoval : Type where
    | cUnit    (c : PolCmd)
    | cBool    (cT cF : PolCmd)
    | cPair    (A B : PolFormula .pos) (c : PolCmd)
    | cCase    (A B : PolFormula .pos) (cL cR : PolCmd)
    | cDown    (s : SysDPolarity) (A : PolFormula s) (c : PolCmd)
    | cPosLift (s : SysDPolarity) (A : PolFormula .pos) (c : PolCmd)
    | cCoSub   (A : PolFormula .pos) (B : PolFormula .neg) (c : PolCmd)
    | cUp      (s : SysDPolarity) (k : PolCoterm)
    | cNegLift (s : SysDPolarity) (e : PolCoval)

  /-- Polarized sequent producers (terms), including `μ α. c`, subtractive half-cut
  `coSubIntro` ($A^+ \setminus B^-$), and negative shift introductions `upIntro` / `negLiftIntro`. -/
  inductive PolTerm : Type where
    | var          (x : Nat)
    | ofVal        (v : PolVal)
    | mu           (A : PolTy) (c : PolCmd)
    | pairT        (A B : PolFormula .pos) (t₁ t₂ : PolTerm)
    | inlT         (A B : PolFormula .pos) (t : PolTerm)
    | inrT         (A B : PolFormula .pos) (t : PolTerm)
    | coSubIntro   (t : PolTerm) (k : PolCoterm)
    | upIntro      (s : SysDPolarity) (A : PolFormula s) (c : PolCmd)
    | negLiftIntro (s : SysDPolarity) (A : PolFormula .neg) (c : PolCmd)

  /-- Polarized sequent consumers (coterms), including `μ̃ x. c` and forcing covalues. -/
  inductive PolCoterm : Type where
    | covar   (α : Nat)
    | ofCoval (e : PolCoval)
    | muTilde (A : PolTy) (c : PolCmd)

  /-- Polarized sequent commands (cuts `⟨t | p | k⟩`). -/
  inductive PolCmd : Type where
    | cut (p : SysDPolarity) (t : PolTerm) (k : PolCoterm)
end

/-- System D weak-head value predicate `W` (Fig. 12): returns `false` on unevaluated `μ`
computations and on unfocused `pairT`/`inlT`/`inrT` containing unevaluated subterms, preventing
CBV from bypassing evaluation of positive compound constructors. -/
@[expose] def isWeakHeadVal : PolTerm → Bool
  | .var _ => true
  | .ofVal _ => true
  | .pairT _ _ t₁ t₂ => isWeakHeadVal t₁ && isWeakHeadVal t₂
  | .inlT _ _ t => isWeakHeadVal t
  | .inrT _ _ t => isWeakHeadVal t
  | .coSubIntro t _ => isWeakHeadVal t
  | .upIntro _ _ _ => true
  | .negLiftIntro _ _ _ => true
  | .mu _ _ => false

/-! ### Simultaneous de Bruijn Renaming, Free-Variable Occurrence, & Substitution -/

@[expose] def liftIdx (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

mutual
  @[expose] def renPolVal (ρT ρC : Nat → Nat) : PolVal → PolVal
    | .vUnit => .vUnit
    | .vBool b => .vBool b
    | .vWord w val => .vWord w val
    | .vPair v₁ v₂ => .vPair (renPolVal ρT ρC v₁) (renPolVal ρT ρC v₂)
    | .vInl v => .vInl (renPolVal ρT ρC v)
    | .vInr v => .vInr (renPolVal ρT ρC v)
    | .vDown s t => .vDown s (renPolTerm ρT ρC t)
    | .vPosLift s v => .vPosLift s (renPolVal ρT ρC v)

  @[expose] def renPolCoval (ρT ρC : Nat → Nat) : PolCoval → PolCoval
    | .cUnit c => .cUnit (renPolCmd ρT ρC c)
    | .cBool cT cF => .cBool (renPolCmd ρT ρC cT) (renPolCmd ρT ρC cF)
    | .cPair A B c => .cPair A B (renPolCmd (liftIdx (liftIdx ρT)) ρC c)
    | .cCase A B cL cR => .cCase A B (renPolCmd (liftIdx ρT) ρC cL) (renPolCmd (liftIdx ρT) ρC cR)
    | .cDown s A c => .cDown s A (renPolCmd (liftIdx ρT) ρC c)
    | .cPosLift s A c => .cPosLift s A (renPolCmd (liftIdx ρT) ρC c)
    | .cCoSub A B c => .cCoSub A B (renPolCmd (liftIdx ρT) (liftIdx ρC) c)
    | .cUp s k => .cUp s (renPolCoterm ρT ρC k)
    | .cNegLift s e => .cNegLift s (renPolCoval ρT ρC e)

  @[expose] def renPolTerm (ρT ρC : Nat → Nat) : PolTerm → PolTerm
    | .var x => .var (ρT x)
    | .ofVal v => .ofVal (renPolVal ρT ρC v)
    | .mu A c => .mu A (renPolCmd ρT (liftIdx ρC) c)
    | .pairT A B t₁ t₂ => .pairT A B (renPolTerm ρT ρC t₁) (renPolTerm ρT ρC t₂)
    | .inlT A B t => .inlT A B (renPolTerm ρT ρC t)
    | .inrT A B t => .inrT A B (renPolTerm ρT ρC t)
    | .coSubIntro t k => .coSubIntro (renPolTerm ρT ρC t) (renPolCoterm ρT ρC k)
    | .upIntro s A c => .upIntro s A (renPolCmd ρT (liftIdx ρC) c)
    | .negLiftIntro s A c => .negLiftIntro s A (renPolCmd ρT (liftIdx ρC) c)

  @[expose] def renPolCoterm (ρT ρC : Nat → Nat) : PolCoterm → PolCoterm
    | .covar α => .covar (ρC α)
    | .ofCoval e => .ofCoval (renPolCoval ρT ρC e)
    | .muTilde A c => .muTilde A (renPolCmd (liftIdx ρT) ρC c)

  @[expose] def renPolCmd (ρT ρC : Nat → Nat) : PolCmd → PolCmd
    | .cut p t k => .cut p (renPolTerm ρT ρC t) (renPolCoterm ρT ρC k)
end

-- Decidable occurrence check for free term variable `d` (used by Clairvoyant Call-by-Need drop).
mutual
  @[expose] def hasFreeVarVal (d : Nat) : PolVal → Bool
    | .vUnit | .vBool _ | .vWord _ _ => false
    | .vPair v₁ v₂ => hasFreeVarVal d v₁ || hasFreeVarVal d v₂
    | .vInl v | .vInr v | .vPosLift _ v => hasFreeVarVal d v
    | .vDown _ t => hasFreeVarTerm d t

  @[expose] def hasFreeVarCoval (d : Nat) : PolCoval → Bool
    | .cUnit c => hasFreeVarCmd d c
    | .cBool cT cF => hasFreeVarCmd d cT || hasFreeVarCmd d cF
    | .cPair _ _ c => hasFreeVarCmd (d + 2) c
    | .cCase _ _ cL cR => hasFreeVarCmd (d + 1) cL || hasFreeVarCmd (d + 1) cR
    | .cDown _ _ c | .cPosLift _ _ c | .cCoSub _ _ c => hasFreeVarCmd (d + 1) c
    | .cUp _ k => hasFreeVarCoterm d k
    | .cNegLift _ e => hasFreeVarCoval d e

  @[expose] def hasFreeVarTerm (d : Nat) : PolTerm → Bool
    | .var x => x == d
    | .ofVal v => hasFreeVarVal d v
    | .mu _ c | .upIntro _ _ c | .negLiftIntro _ _ c => hasFreeVarCmd d c
    | .pairT _ _ t₁ t₂ => hasFreeVarTerm d t₁ || hasFreeVarTerm d t₂
    | .inlT _ _ t | .inrT _ _ t => hasFreeVarTerm d t
    | .coSubIntro t k => hasFreeVarTerm d t || hasFreeVarCoterm d k

  @[expose] def hasFreeVarCoterm (d : Nat) : PolCoterm → Bool
    | .covar _ => false
    | .ofCoval e => hasFreeVarCoval d e
    | .muTilde _ c => hasFreeVarCmd (d + 1) c

  @[expose] def hasFreeVarCmd (d : Nat) : PolCmd → Bool
    | .cut _ t k => hasFreeVarTerm d t || hasFreeVarCoterm d k
end

-- Decidable occurrence check for free coterm variable `d` (used by Call-by-Coneed dual drop).
mutual
  @[expose] def hasFreeCovarVal (d : Nat) : PolVal → Bool
    | .vUnit | .vBool _ | .vWord _ _ => false
    | .vPair v₁ v₂ => hasFreeCovarVal d v₁ || hasFreeCovarVal d v₂
    | .vInl v | .vInr v | .vPosLift _ v => hasFreeCovarVal d v
    | .vDown _ t => hasFreeCovarTerm d t

  @[expose] def hasFreeCovarCoval (d : Nat) : PolCoval → Bool
    | .cUnit c => hasFreeCovarCmd d c
    | .cBool cT cF => hasFreeCovarCmd d cT || hasFreeCovarCmd d cF
    | .cPair _ _ c => hasFreeCovarCmd d c
    | .cCase _ _ cL cR => hasFreeCovarCmd d cL || hasFreeCovarCmd d cR
    | .cDown _ _ c | .cPosLift _ _ c => hasFreeCovarCmd d c
    | .cCoSub _ _ c => hasFreeCovarCmd (d + 1) c
    | .cUp _ k => hasFreeCovarCoterm d k
    | .cNegLift _ e => hasFreeCovarCoval d e

  @[expose] def hasFreeCovarTerm (d : Nat) : PolTerm → Bool
    | .var _ => false
    | .ofVal v => hasFreeCovarVal d v
    | .mu _ c | .upIntro _ _ c | .negLiftIntro _ _ c => hasFreeCovarCmd (d + 1) c
    | .pairT _ _ t₁ t₂ => hasFreeCovarTerm d t₁ || hasFreeCovarTerm d t₂
    | .inlT _ _ t | .inrT _ _ t => hasFreeCovarTerm d t
    | .coSubIntro t k => hasFreeCovarTerm d t || hasFreeCovarCoterm d k

  @[expose] def hasFreeCovarCoterm (d : Nat) : PolCoterm → Bool
    | .covar α => α == d
    | .ofCoval e => hasFreeCovarCoval d e
    | .muTilde _ c => hasFreeCovarCmd d c

  @[expose] def hasFreeCovarCmd (d : Nat) : PolCmd → Bool
    | .cut _ t k => hasFreeCovarTerm d t || hasFreeCovarCoterm d k
end

/-- Downen–Ariola Fig. 8 Call-by-Need demanding context check `E_]`:
returns `true` iff `c` is of the heap form `H[⟨.var x | .need | E⟩]` where variable `x` is
immediately demanded at the head of the heap by a forcing coterm (`covar` or `ofCoval`). -/
@[expose] def isNeedDemanding (x : Nat) : PolCmd → Bool
  | .cut .need (.var y) (.covar _) => y == x
  | .cut .need (.var y) (.ofCoval _) => y == x
  | .cut .need _ (.muTilde _ body) => isNeedDemanding (x + 1) body
  | .cut .coneed (.mu _ body) _ => isNeedDemanding x body
  | _ => false

/-- Downen–Ariola Fig. 9 Call-by-Coneed returning context check `V_[`:
dual to `isNeedDemanding`, returns `true` iff `c` is of the co-heap form `H[⟨W | .coneed | .covar α⟩]`. -/
@[expose] def isConeedReturning (α : Nat) : PolCmd → Bool
  | .cut .coneed (.ofVal _) (.covar β) => β == α
  | .cut .coneed (.var _) (.covar β) => β == α
  | .cut .coneed (.mu _ body) _ => isConeedReturning (α + 1) body
  | .cut .need _ (.muTilde _ body) => isConeedReturning α body
  | _ => false

@[expose] def liftPolTermT (σT : Nat → PolTerm) : Nat → PolTerm
  | 0 => .var 0
  | n + 1 => renPolTerm (· + 1) id (σT n)

@[expose] def liftPolTermC (σT : Nat → PolTerm) (n : Nat) : PolTerm :=
  renPolTerm id (· + 1) (σT n)

@[expose] def liftPolCotermT (σC : Nat → PolCoterm) (n : Nat) : PolCoterm :=
  renPolCoterm (· + 1) id (σC n)

@[expose] def liftPolCotermC (σC : Nat → PolCoterm) : Nat → PolCoterm
  | 0 => .covar 0
  | n + 1 => renPolCoterm id (· + 1) (σC n)

mutual
  @[expose] def substPolVal (σT : Nat → PolTerm) (σC : Nat → PolCoterm) : PolVal → PolVal
    | .vUnit => .vUnit
    | .vBool b => .vBool b
    | .vWord w val => .vWord w val
    | .vPair v₁ v₂ => .vPair (substPolVal σT σC v₁) (substPolVal σT σC v₂)
    | .vInl v => .vInl (substPolVal σT σC v)
    | .vInr v => .vInr (substPolVal σT σC v)
    | .vDown s t => .vDown s (substPolTerm σT σC t)
    | .vPosLift s v => .vPosLift s (substPolVal σT σC v)

  @[expose] def substPolCoval (σT : Nat → PolTerm) (σC : Nat → PolCoterm) : PolCoval → PolCoval
    | .cUnit c => .cUnit (substPolCmd σT σC c)
    | .cBool cT cF => .cBool (substPolCmd σT σC cT) (substPolCmd σT σC cF)
    | .cPair A B c =>
      .cPair A B (substPolCmd (liftPolTermT (liftPolTermT σT)) (liftPolCotermT (liftPolCotermT σC)) c)
    | .cCase A B cL cR =>
      .cCase A B
        (substPolCmd (liftPolTermT σT) (liftPolCotermT σC) cL)
        (substPolCmd (liftPolTermT σT) (liftPolCotermT σC) cR)
    | .cDown s A c => .cDown s A (substPolCmd (liftPolTermT σT) (liftPolCotermT σC) c)
    | .cPosLift s A c => .cPosLift s A (substPolCmd (liftPolTermT σT) (liftPolCotermT σC) c)
    | .cCoSub A B c =>
      .cCoSub A B (substPolCmd (liftPolTermT (liftPolTermC σT)) (liftPolCotermT (liftPolCotermC σC)) c)
    | .cUp s k => .cUp s (substPolCoterm σT σC k)
    | .cNegLift s e => .cNegLift s (substPolCoval σT σC e)

  @[expose] def substPolTerm (σT : Nat → PolTerm) (σC : Nat → PolCoterm) : PolTerm → PolTerm
    | .var x => σT x
    | .ofVal v => .ofVal (substPolVal σT σC v)
    | .mu A c => .mu A (substPolCmd (liftPolTermC σT) (liftPolCotermC σC) c)
    | .pairT A B t₁ t₂ => .pairT A B (substPolTerm σT σC t₁) (substPolTerm σT σC t₂)
    | .inlT A B t => .inlT A B (substPolTerm σT σC t)
    | .inrT A B t => .inrT A B (substPolTerm σT σC t)
    | .coSubIntro t k => .coSubIntro (substPolTerm σT σC t) (substPolCoterm σT σC k)
    | .upIntro s A c => .upIntro s A (substPolCmd (liftPolTermC σT) (liftPolCotermC σC) c)
    | .negLiftIntro s A c => .negLiftIntro s A (substPolCmd (liftPolTermC σT) (liftPolCotermC σC) c)

  @[expose] def substPolCoterm (σT : Nat → PolTerm) (σC : Nat → PolCoterm) : PolCoterm → PolCoterm
    | .covar α => σC α
    | .ofCoval e => .ofCoval (substPolCoval σT σC e)
    | .muTilde A c => .muTilde A (substPolCmd (liftPolTermT σT) (liftPolCotermT σC) c)

  @[expose] def substPolCmd (σT : Nat → PolTerm) (σC : Nat → PolCoterm) : PolCmd → PolCmd
    | .cut p t k => .cut p (substPolTerm σT σC t) (substPolCoterm σT σC k)
end

@[expose] def subst0Term (t : PolTerm) : Nat → PolTerm
  | 0 => t
  | n + 1 => .var n

@[expose] def subst01Term (t₂ t₁ : PolTerm) : Nat → PolTerm
  | 0 => t₂
  | 1 => t₁
  | n + 2 => .var n

@[expose] def subst0Coterm (k : PolCoterm) : Nat → PolCoterm
  | 0 => k
  | n + 1 => .covar n

-- Polarized System D sequent typing judgment `(Γ ; Δ) ⊢ t : A`, `(Γ ; Δ) ⊢ k : A^⊥`, `(Γ ; Δ) ⊢ c`.
mutual
  inductive PolValTyped : List PolTy → List PolTy → PolVal → PolTy → Prop where
    | vUnit {Γ Δ} : PolValTyped Γ Δ .vUnit ⟨.pos, .unitP⟩
    | vBool {Γ Δ} (b : Bool) : PolValTyped Γ Δ (.vBool b) ⟨.pos, .boolP⟩
    | vWord {Γ Δ} (w val : Nat) : PolValTyped Γ Δ (.vWord w val) ⟨.pos, .wordP w⟩
    | vPair {Γ Δ} {A B : PolFormula .pos} {v₁ v₂ : PolVal}
        (h₁ : PolValTyped Γ Δ v₁ ⟨.pos, A⟩) (h₂ : PolValTyped Γ Δ v₂ ⟨.pos, B⟩) :
        PolValTyped Γ Δ (.vPair v₁ v₂) ⟨.pos, .tensor A B⟩
    | vInl {Γ Δ} {A B : PolFormula .pos} {v : PolVal}
        (h : PolValTyped Γ Δ v ⟨.pos, A⟩) :
        PolValTyped Γ Δ (.vInl v) ⟨.pos, .sumP A B⟩
    | vInr {Γ Δ} {A B : PolFormula .pos} {v : PolVal}
        (h : PolValTyped Γ Δ v ⟨.pos, B⟩) :
        PolValTyped Γ Δ (.vInr v) ⟨.pos, .sumP A B⟩
    | vDown {Γ Δ} {s : SysDPolarity} {A : PolFormula s} {t : PolTerm}
        (h : PolTermTyped Γ Δ t ⟨s, A⟩) :
        PolValTyped Γ Δ (.vDown s t) ⟨.pos, .downShift s A⟩
    | vPosLift {Γ Δ} {s : SysDPolarity} {A : PolFormula .pos} {v : PolVal}
        (h : PolValTyped Γ Δ v ⟨.pos, A⟩) :
        PolValTyped Γ Δ (.vPosLift s v) ⟨s, .posLift s A⟩

  inductive PolCovalTyped : List PolTy → List PolTy → PolCoval → PolTy → Prop where
    | cUnit {Γ Δ} {c : PolCmd} (h : PolCmdTyped Γ Δ c) :
        PolCovalTyped Γ Δ (.cUnit c) ⟨.pos, .unitP⟩
    | cBool {Γ Δ} {cT cF : PolCmd} (hT : PolCmdTyped Γ Δ cT) (hF : PolCmdTyped Γ Δ cF) :
        PolCovalTyped Γ Δ (.cBool cT cF) ⟨.pos, .boolP⟩
    | cPair {Γ Δ} {A B : PolFormula .pos} {c : PolCmd}
        (h : PolCmdTyped (⟨.pos, B⟩ :: ⟨.pos, A⟩ :: Γ) Δ c) :
        PolCovalTyped Γ Δ (.cPair A B c) ⟨.pos, .tensor A B⟩
    | cCase {Γ Δ} {A B : PolFormula .pos} {cL cR : PolCmd}
        (hL : PolCmdTyped (⟨.pos, A⟩ :: Γ) Δ cL) (hR : PolCmdTyped (⟨.pos, B⟩ :: Γ) Δ cR) :
        PolCovalTyped Γ Δ (.cCase A B cL cR) ⟨.pos, .sumP A B⟩
    | cDown {Γ Δ} {s : SysDPolarity} {A : PolFormula s} {c : PolCmd}
        (h : PolCmdTyped (⟨s, A⟩ :: Γ) Δ c) :
        PolCovalTyped Γ Δ (.cDown s A c) ⟨.pos, .downShift s A⟩
    | cPosLift {Γ Δ} {s : SysDPolarity} {A : PolFormula .pos} {c : PolCmd}
        (h : PolCmdTyped (⟨.pos, A⟩ :: Γ) Δ c) :
        PolCovalTyped Γ Δ (.cPosLift s A c) ⟨s, .posLift s A⟩
    | cCoSub {Γ Δ} {A : PolFormula .pos} {B : PolFormula .neg} {c : PolCmd}
        (h : PolCmdTyped (⟨.pos, A⟩ :: Γ) (⟨.neg, B⟩ :: Δ) c) :
        PolCovalTyped Γ Δ (.cCoSub A B c) ⟨.neg, .coSub A B⟩
    | cUp {Γ Δ} {s : SysDPolarity} {A : PolFormula s} {k : PolCoterm}
        (h : PolCotermTyped Γ Δ k ⟨s, A⟩) :
        PolCovalTyped Γ Δ (.cUp s k) ⟨.neg, .upShift s A⟩
    | cNegLift {Γ Δ} {s : SysDPolarity} {A : PolFormula .neg} {e : PolCoval}
        (h : PolCovalTyped Γ Δ e ⟨.neg, A⟩) :
        PolCovalTyped Γ Δ (.cNegLift s e) ⟨s, .negLift s A⟩

  inductive PolTermTyped : List PolTy → List PolTy → PolTerm → PolTy → Prop where
    | var {Γ Δ} {x : Nat} {A : PolTy} (h : Γ[x]? = some A) :
        PolTermTyped Γ Δ (.var x) A
    | ofVal {Γ Δ} {v : PolVal} {A : PolTy} (h : PolValTyped Γ Δ v A) :
        PolTermTyped Γ Δ (.ofVal v) A
    | mu {Γ Δ} {A : PolTy} {c : PolCmd} (h : PolCmdTyped Γ (A :: Δ) c) :
        PolTermTyped Γ Δ (.mu A c) A
    | pairT {Γ Δ} {A B : PolFormula .pos} {t₁ t₂ : PolTerm}
        (h₁ : PolTermTyped Γ Δ t₁ ⟨.pos, A⟩) (h₂ : PolTermTyped Γ Δ t₂ ⟨.pos, B⟩) :
        PolTermTyped Γ Δ (.pairT A B t₁ t₂) ⟨.pos, .tensor A B⟩
    | inlT {Γ Δ} {A B : PolFormula .pos} {t : PolTerm}
        (h : PolTermTyped Γ Δ t ⟨.pos, A⟩) :
        PolTermTyped Γ Δ (.inlT A B t) ⟨.pos, .sumP A B⟩
    | inrT {Γ Δ} {A B : PolFormula .pos} {t : PolTerm}
        (h : PolTermTyped Γ Δ t ⟨.pos, B⟩) :
        PolTermTyped Γ Δ (.inrT A B t) ⟨.pos, .sumP A B⟩
    | coSubIntro {Γ Δ} {A : PolFormula .pos} {B : PolFormula .neg} {t : PolTerm} {k : PolCoterm}
        (ht : PolTermTyped Γ Δ t ⟨.pos, A⟩) (hk : PolCotermTyped Γ Δ k ⟨.neg, B⟩) :
        PolTermTyped Γ Δ (.coSubIntro t k) ⟨.neg, .coSub A B⟩
    | upIntro {Γ Δ} {s : SysDPolarity} {A : PolFormula s} {c : PolCmd}
        (h : PolCmdTyped Γ (⟨s, A⟩ :: Δ) c) :
        PolTermTyped Γ Δ (.upIntro s A c) ⟨.neg, .upShift s A⟩
    | negLiftIntro {Γ Δ} {s : SysDPolarity} {A : PolFormula .neg} {c : PolCmd}
        (h : PolCmdTyped Γ (⟨.neg, A⟩ :: Δ) c) :
        PolTermTyped Γ Δ (.negLiftIntro s A c) ⟨s, .negLift s A⟩

  inductive PolCotermTyped : List PolTy → List PolTy → PolCoterm → PolTy → Prop where
    | covar {Γ Δ} {α : Nat} {A : PolTy} (h : Δ[α]? = some A) :
        PolCotermTyped Γ Δ (.covar α) A
    | ofCoval {Γ Δ} {e : PolCoval} {A : PolTy} (h : PolCovalTyped Γ Δ e A) :
        PolCotermTyped Γ Δ (.ofCoval e) A
    | muTilde {Γ Δ} {A : PolTy} {c : PolCmd} (h : PolCmdTyped (A :: Γ) Δ c) :
        PolCotermTyped Γ Δ (.muTilde A c) A

  inductive PolCmdTyped : List PolTy → List PolTy → PolCmd → Prop where
    | cut {Γ Δ} {p : SysDPolarity} {A : PolFormula p} {t : PolTerm} {k : PolCoterm}
        (ht : PolTermTyped Γ Δ t ⟨p, A⟩) (hk : PolCotermTyped Γ Δ k ⟨p, A⟩) :
        PolCmdTyped Γ Δ (.cut p t k)
end

/-- Closed zero-hypothesis witnesses for all five polarized sequent typing predicates (Gate 4). -/
theorem polValTyped_witness : PolValTyped [] [] .vUnit ⟨.pos, .unitP⟩ := .vUnit

theorem polTermTyped_witness : PolTermTyped [] [] (.ofVal .vUnit) ⟨.pos, .unitP⟩ :=
  .ofVal .vUnit

theorem polCotermTyped_witness :
    PolCotermTyped [] [⟨.pos, .unitP⟩] (.covar 0) ⟨.pos, .unitP⟩ :=
  .covar rfl

theorem polCmdTyped_witness :
    PolCmdTyped [] [⟨.pos, .unitP⟩] (.cut .pos (.ofVal .vUnit) (.covar 0)) :=
  .cut (.ofVal .vUnit) (.covar rfl)

theorem polCovalTyped_witness :
    PolCovalTyped [] [⟨.pos, .unitP⟩]
      (.cUnit (.cut .pos (.ofVal .vUnit) (.covar 0))) ⟨.pos, .unitP⟩ :=
  .cUnit polCmdTyped_witness

/-! ### Renaming, Unused-Variable Unshifting, & Substitution Typing Preservation -/

private theorem liftIdx_preserves_getElem {Γ₁ Γ₂ : List PolTy} {ρ : Nat → Nat}
    (hρ : ∀ x A, Γ₁[x]? = some A → Γ₂[ρ x]? = some A)
    (B : PolTy) : ∀ x A, (B :: Γ₁)[x]? = some A → (B :: Γ₂)[liftIdx ρ x]? = some A
  | 0, _, h => h
  | x + 1, A, h => hρ x A h

private theorem liftIdx_preserves_getElem_ne {Γ₁ Γ₂ : List PolTy} {ρ : Nat → Nat} {d : Nat}
    (hρ : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρ x]? = some A)
    (B : PolTy) : ∀ x A, x ≠ d + 1 → (B :: Γ₁)[x]? = some A → (B :: Γ₂)[liftIdx ρ x]? = some A
  | 0, _, _, h => h
  | x + 1, A, hne, h => hρ x A (fun hx => hne (congrArg Nat.succ hx)) h

mutual
  private theorem renPolVal_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy} {ρT ρC : Nat → Nat}
      (hT : ∀ x A, Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      (hC : ∀ α A, Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {v : PolVal} {A : PolTy} :
      PolValTyped Γ₁ Δ₁ v A → PolValTyped Γ₂ Δ₂ (renPolVal ρT ρC v) A
    | .vUnit => .vUnit
    | .vBool b => .vBool b
    | .vWord w val => .vWord w val
    | .vPair h₁ h₂ => .vPair (renPolVal_typed hT hC h₁) (renPolVal_typed hT hC h₂)
    | .vInl h => .vInl (renPolVal_typed hT hC h)
    | .vInr h => .vInr (renPolVal_typed hT hC h)
    | .vDown h => .vDown (renPolTerm_typed hT hC h)
    | .vPosLift h => .vPosLift (renPolVal_typed hT hC h)

  private theorem renPolCoval_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy} {ρT ρC : Nat → Nat}
      (hT : ∀ x A, Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      (hC : ∀ α A, Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {e : PolCoval} {A : PolTy} :
      PolCovalTyped Γ₁ Δ₁ e A → PolCovalTyped Γ₂ Δ₂ (renPolCoval ρT ρC e) A
    | .cUnit h => .cUnit (renPolCmd_typed hT hC h)
    | .cBool hT' hF' => .cBool (renPolCmd_typed hT hC hT') (renPolCmd_typed hT hC hF')
    | .cPair (A := A₀) (B := B₀) h =>
      .cPair (renPolCmd_typed
        (liftIdx_preserves_getElem (liftIdx_preserves_getElem hT ⟨.pos, A₀⟩) ⟨.pos, B₀⟩) hC h)
    | .cCase (A := A₀) (B := B₀) hL hR =>
      .cCase (renPolCmd_typed (liftIdx_preserves_getElem hT ⟨.pos, A₀⟩) hC hL)
             (renPolCmd_typed (liftIdx_preserves_getElem hT ⟨.pos, B₀⟩) hC hR)
    | .cDown (s := s₀) (A := A₀) h =>
      .cDown (renPolCmd_typed (liftIdx_preserves_getElem hT ⟨s₀, A₀⟩) hC h)
    | .cPosLift (A := A₀) h =>
      .cPosLift (renPolCmd_typed (liftIdx_preserves_getElem hT ⟨.pos, A₀⟩) hC h)
    | .cCoSub (A := A₀) (B := B₀) h =>
      .cCoSub (renPolCmd_typed (liftIdx_preserves_getElem hT ⟨.pos, A₀⟩)
        (liftIdx_preserves_getElem hC ⟨.neg, B₀⟩) h)
    | .cUp h => .cUp (renPolCoterm_typed hT hC h)
    | .cNegLift h => .cNegLift (renPolCoval_typed hT hC h)

  private theorem renPolTerm_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy} {ρT ρC : Nat → Nat}
      (hT : ∀ x A, Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      (hC : ∀ α A, Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {t : PolTerm} {A : PolTy} :
      PolTermTyped Γ₁ Δ₁ t A → PolTermTyped Γ₂ Δ₂ (renPolTerm ρT ρC t) A
    | .var h => .var (hT _ _ h)
    | .ofVal h => .ofVal (renPolVal_typed hT hC h)
    | .mu (A := A₀) h => .mu (renPolCmd_typed hT (liftIdx_preserves_getElem hC A₀) h)
    | .pairT h₁ h₂ => .pairT (renPolTerm_typed hT hC h₁) (renPolTerm_typed hT hC h₂)
    | .inlT h => .inlT (renPolTerm_typed hT hC h)
    | .inrT h => .inrT (renPolTerm_typed hT hC h)
    | .coSubIntro ht hk => .coSubIntro (renPolTerm_typed hT hC ht) (renPolCoterm_typed hT hC hk)
    | .upIntro (s := s₀) (A := A₀) h =>
      .upIntro (renPolCmd_typed hT (liftIdx_preserves_getElem hC ⟨s₀, A₀⟩) h)
    | .negLiftIntro (A := A₀) h =>
      .negLiftIntro (renPolCmd_typed hT (liftIdx_preserves_getElem hC ⟨.neg, A₀⟩) h)

  private theorem renPolCoterm_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy} {ρT ρC : Nat → Nat}
      (hT : ∀ x A, Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      (hC : ∀ α A, Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {k : PolCoterm} {A : PolTy} :
      PolCotermTyped Γ₁ Δ₁ k A → PolCotermTyped Γ₂ Δ₂ (renPolCoterm ρT ρC k) A
    | .covar h => .covar (hC _ _ h)
    | .ofCoval h => .ofCoval (renPolCoval_typed hT hC h)
    | .muTilde (A := A₀) h => .muTilde (renPolCmd_typed (liftIdx_preserves_getElem hT A₀) hC h)

  private theorem renPolCmd_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy} {ρT ρC : Nat → Nat}
      (hT : ∀ x A, Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      (hC : ∀ α A, Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {c : PolCmd} :
      PolCmdTyped Γ₁ Δ₁ c → PolCmdTyped Γ₂ Δ₂ (renPolCmd ρT ρC c)
    | .cut ht hk => .cut (renPolTerm_typed hT hC ht) (renPolCoterm_typed hT hC hk)
end

-- Strengthen typing by dropping an unused term variable `d` (`hasFreeVar* d = false`),
-- justifying Clairvoyant Call-by-Need discarding of unused thunks.
mutual
  private theorem renPolVal_typed_dropVar {Γ₁ Γ₂ Δ : List PolTy} {ρT : Nat → Nat} {d : Nat}
      (hT : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      {v : PolVal} {A : PolTy} :
      PolValTyped Γ₁ Δ v A → hasFreeVarVal d v = false → PolValTyped Γ₂ Δ (renPolVal ρT id v) A
    | .vUnit, _ => .vUnit
    | .vBool b, _ => .vBool b
    | .vWord w val, _ => .vWord w val
    | .vPair h₁ h₂, hF => by
      simp only [hasFreeVarVal, Bool.or_eq_false_iff] at hF
      exact .vPair (renPolVal_typed_dropVar hT h₁ hF.1) (renPolVal_typed_dropVar hT h₂ hF.2)
    | .vInl h, hF => .vInl (renPolVal_typed_dropVar hT h hF)
    | .vInr h, hF => .vInr (renPolVal_typed_dropVar hT h hF)
    | .vDown h, hF => .vDown (renPolTerm_typed_dropVar hT h hF)
    | .vPosLift h, hF => .vPosLift (renPolVal_typed_dropVar hT h hF)

  private theorem renPolCoval_typed_dropVar {Γ₁ Γ₂ Δ : List PolTy} {ρT : Nat → Nat} {d : Nat}
      (hT : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      {e : PolCoval} {A : PolTy} :
      PolCovalTyped Γ₁ Δ e A → hasFreeVarCoval d e = false → PolCovalTyped Γ₂ Δ (renPolCoval ρT id e) A
    | .cUnit h, hF => .cUnit (renPolCmd_typed_dropVar hT h hF)
    | .cBool hT' hF', hF => by
      simp only [hasFreeVarCoval, Bool.or_eq_false_iff] at hF
      exact .cBool (renPolCmd_typed_dropVar hT hT' hF.1) (renPolCmd_typed_dropVar hT hF' hF.2)
    | .cPair (A := A₀) (B := B₀) h, hF =>
      .cPair (renPolCmd_typed_dropVar
        (liftIdx_preserves_getElem_ne (liftIdx_preserves_getElem_ne hT ⟨.pos, A₀⟩) ⟨.pos, B₀⟩) h hF)
    | .cCase (A := A₀) (B := B₀) hL hR, hF => by
      simp only [hasFreeVarCoval, Bool.or_eq_false_iff] at hF
      exact .cCase
        (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT ⟨.pos, A₀⟩) hL hF.1)
        (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT ⟨.pos, B₀⟩) hR hF.2)
    | .cDown (s := s₀) (A := A₀) h, hF =>
      .cDown (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT ⟨s₀, A₀⟩) h hF)
    | .cPosLift (A := A₀) h, hF =>
      .cPosLift (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT ⟨.pos, A₀⟩) h hF)
    | .cCoSub (A := A₀) (B := B₀) h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoval, hLiftId]
      exact .cCoSub (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT ⟨.pos, A₀⟩) h hF)
    | .cUp h, hF => .cUp (renPolCoterm_typed_dropVar hT h hF)
    | .cNegLift h, hF => .cNegLift (renPolCoval_typed_dropVar hT h hF)

  private theorem renPolTerm_typed_dropVar {Γ₁ Γ₂ Δ : List PolTy} {ρT : Nat → Nat} {d : Nat}
      (hT : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      {t : PolTerm} {A : PolTy} :
      PolTermTyped Γ₁ Δ t A → hasFreeVarTerm d t = false → PolTermTyped Γ₂ Δ (renPolTerm ρT id t) A
    | .var h, hF => .var (hT _ _ (beq_eq_false_iff_ne.mp hF) h)
    | .ofVal h, hF => .ofVal (renPolVal_typed_dropVar hT h hF)
    | .mu h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolTerm, hLiftId]
      exact .mu (renPolCmd_typed_dropVar hT h hF)
    | .pairT h₁ h₂, hF => by
      simp only [hasFreeVarTerm, Bool.or_eq_false_iff] at hF
      exact .pairT (renPolTerm_typed_dropVar hT h₁ hF.1) (renPolTerm_typed_dropVar hT h₂ hF.2)
    | .inlT h, hF => .inlT (renPolTerm_typed_dropVar hT h hF)
    | .inrT h, hF => .inrT (renPolTerm_typed_dropVar hT h hF)
    | .coSubIntro ht hk, hF => by
      simp only [hasFreeVarTerm, Bool.or_eq_false_iff] at hF
      exact .coSubIntro (renPolTerm_typed_dropVar hT ht hF.1) (renPolCoterm_typed_dropVar hT hk hF.2)
    | .upIntro h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolTerm, hLiftId]
      exact .upIntro (renPolCmd_typed_dropVar hT h hF)
    | .negLiftIntro h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolTerm, hLiftId]
      exact .negLiftIntro (renPolCmd_typed_dropVar hT h hF)

  private theorem renPolCoterm_typed_dropVar {Γ₁ Γ₂ Δ : List PolTy} {ρT : Nat → Nat} {d : Nat}
      (hT : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      {k : PolCoterm} {A : PolTy} :
      PolCotermTyped Γ₁ Δ k A → hasFreeVarCoterm d k = false → PolCotermTyped Γ₂ Δ (renPolCoterm ρT id k) A
    | .covar h, _ => .covar h
    | .ofCoval h, hF => .ofCoval (renPolCoval_typed_dropVar hT h hF)
    | .muTilde (A := A₀) h, hF =>
      .muTilde (renPolCmd_typed_dropVar (liftIdx_preserves_getElem_ne hT A₀) h hF)

  private theorem renPolCmd_typed_dropVar {Γ₁ Γ₂ Δ : List PolTy} {ρT : Nat → Nat} {d : Nat}
      (hT : ∀ x A, x ≠ d → Γ₁[x]? = some A → Γ₂[ρT x]? = some A)
      {c : PolCmd} :
      PolCmdTyped Γ₁ Δ c → hasFreeVarCmd d c = false → PolCmdTyped Γ₂ Δ (renPolCmd ρT id c)
    | .cut ht hk, hF => by
      simp only [hasFreeVarCmd, Bool.or_eq_false_iff] at hF
      exact .cut (renPolTerm_typed_dropVar hT ht hF.1) (renPolCoterm_typed_dropVar hT hk hF.2)
end

-- Dual strengthening dropping an unused coterm variable `d` (`hasFreeCovar* d = false`),
-- justifying Call-by-Coneed dual discarding of unused consumers.
mutual
  private theorem renPolVal_typed_dropCovar {Γ Δ₁ Δ₂ : List PolTy} {ρC : Nat → Nat} {d : Nat}
      (hC : ∀ α A, α ≠ d → Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {v : PolVal} {A : PolTy} :
      PolValTyped Γ Δ₁ v A → hasFreeCovarVal d v = false → PolValTyped Γ Δ₂ (renPolVal id ρC v) A
    | .vUnit, _ => .vUnit
    | .vBool b, _ => .vBool b
    | .vWord w val, _ => .vWord w val
    | .vPair h₁ h₂, hF => by
      simp only [hasFreeCovarVal, Bool.or_eq_false_iff] at hF
      exact .vPair (renPolVal_typed_dropCovar hC h₁ hF.1) (renPolVal_typed_dropCovar hC h₂ hF.2)
    | .vInl h, hF => .vInl (renPolVal_typed_dropCovar hC h hF)
    | .vInr h, hF => .vInr (renPolVal_typed_dropCovar hC h hF)
    | .vDown h, hF => .vDown (renPolTerm_typed_dropCovar hC h hF)
    | .vPosLift h, hF => .vPosLift (renPolVal_typed_dropCovar hC h hF)

  private theorem renPolCoval_typed_dropCovar {Γ Δ₁ Δ₂ : List PolTy} {ρC : Nat → Nat} {d : Nat}
      (hC : ∀ α A, α ≠ d → Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {e : PolCoval} {A : PolTy} :
      PolCovalTyped Γ Δ₁ e A → hasFreeCovarCoval d e = false → PolCovalTyped Γ Δ₂ (renPolCoval id ρC e) A
    | .cUnit h, hF => .cUnit (renPolCmd_typed_dropCovar hC h hF)
    | .cBool hT' hF', hF => by
      simp only [hasFreeCovarCoval, Bool.or_eq_false_iff] at hF
      exact .cBool (renPolCmd_typed_dropCovar hC hT' hF.1) (renPolCmd_typed_dropCovar hC hF' hF.2)
    | .cPair h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoval, hLiftId]
      exact .cPair (renPolCmd_typed_dropCovar hC h hF)
    | .cCase hL hR, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [hasFreeCovarCoval, Bool.or_eq_false_iff] at hF
      simp only [renPolCoval, hLiftId]
      exact .cCase (renPolCmd_typed_dropCovar hC hL hF.1) (renPolCmd_typed_dropCovar hC hR hF.2)
    | .cDown h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoval, hLiftId]
      exact .cDown (renPolCmd_typed_dropCovar hC h hF)
    | .cPosLift h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoval, hLiftId]
      exact .cPosLift (renPolCmd_typed_dropCovar hC h hF)
    | .cCoSub (B := B₀) h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoval, hLiftId]
      exact .cCoSub (renPolCmd_typed_dropCovar (liftIdx_preserves_getElem_ne hC ⟨.neg, B₀⟩) h hF)
    | .cUp h, hF => .cUp (renPolCoterm_typed_dropCovar hC h hF)
    | .cNegLift h, hF => .cNegLift (renPolCoval_typed_dropCovar hC h hF)

  private theorem renPolTerm_typed_dropCovar {Γ Δ₁ Δ₂ : List PolTy} {ρC : Nat → Nat} {d : Nat}
      (hC : ∀ α A, α ≠ d → Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {t : PolTerm} {A : PolTy} :
      PolTermTyped Γ Δ₁ t A → hasFreeCovarTerm d t = false → PolTermTyped Γ Δ₂ (renPolTerm id ρC t) A
    | .var h, _ => .var h
    | .ofVal h, hF => .ofVal (renPolVal_typed_dropCovar hC h hF)
    | .mu (A := A₀) h, hF =>
      .mu (renPolCmd_typed_dropCovar (liftIdx_preserves_getElem_ne hC A₀) h hF)
    | .pairT h₁ h₂, hF => by
      simp only [hasFreeCovarTerm, Bool.or_eq_false_iff] at hF
      exact .pairT (renPolTerm_typed_dropCovar hC h₁ hF.1) (renPolTerm_typed_dropCovar hC h₂ hF.2)
    | .inlT h, hF => .inlT (renPolTerm_typed_dropCovar hC h hF)
    | .inrT h, hF => .inrT (renPolTerm_typed_dropCovar hC h hF)
    | .coSubIntro ht hk, hF => by
      simp only [hasFreeCovarTerm, Bool.or_eq_false_iff] at hF
      exact .coSubIntro (renPolTerm_typed_dropCovar hC ht hF.1) (renPolCoterm_typed_dropCovar hC hk hF.2)
    | .upIntro (s := s₀) (A := A₀) h, hF =>
      .upIntro (renPolCmd_typed_dropCovar (liftIdx_preserves_getElem_ne hC ⟨s₀, A₀⟩) h hF)
    | .negLiftIntro (A := A₀) h, hF =>
      .negLiftIntro (renPolCmd_typed_dropCovar (liftIdx_preserves_getElem_ne hC ⟨.neg, A₀⟩) h hF)

  private theorem renPolCoterm_typed_dropCovar {Γ Δ₁ Δ₂ : List PolTy} {ρC : Nat → Nat} {d : Nat}
      (hC : ∀ α A, α ≠ d → Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {k : PolCoterm} {A : PolTy} :
      PolCotermTyped Γ Δ₁ k A → hasFreeCovarCoterm d k = false → PolCotermTyped Γ Δ₂ (renPolCoterm id ρC k) A
    | .covar h, hF => .covar (hC _ _ (beq_eq_false_iff_ne.mp hF) h)
    | .ofCoval h, hF => .ofCoval (renPolCoval_typed_dropCovar hC h hF)
    | .muTilde h, hF => by
      have hLiftId : liftIdx id = id := by funext i; cases i <;> rfl
      simp only [renPolCoterm, hLiftId]
      exact .muTilde (renPolCmd_typed_dropCovar hC h hF)

  private theorem renPolCmd_typed_dropCovar {Γ Δ₁ Δ₂ : List PolTy} {ρC : Nat → Nat} {d : Nat}
      (hC : ∀ α A, α ≠ d → Δ₁[α]? = some A → Δ₂[ρC α]? = some A)
      {c : PolCmd} :
      PolCmdTyped Γ Δ₁ c → hasFreeCovarCmd d c = false → PolCmdTyped Γ Δ₂ (renPolCmd id ρC c)
    | .cut ht hk, hF => by
      simp only [hasFreeCovarCmd, Bool.or_eq_false_iff] at hF
      exact .cut (renPolTerm_typed_dropCovar hC ht hF.1) (renPolCoterm_typed_dropCovar hC hk hF.2)
end

private theorem liftPolTermT_typed {Γ₁ Γ₂ Δ₂ : List PolTy} {σT : Nat → PolTerm}
    (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A) (B : PolTy) :
    ∀ x A, (B :: Γ₁)[x]? = some A → PolTermTyped (B :: Γ₂) Δ₂ (liftPolTermT σT x) A
  | 0, _, h => by injection h with hEq; subst hEq; exact .var rfl
  | x + 1, A, h => renPolTerm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) (hT x A h)

private theorem liftPolTermC_typed {Γ₁ Γ₂ Δ₂ : List PolTy} {σT : Nat → PolTerm}
    (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A) (B : PolTy) :
    ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ (B :: Δ₂) (liftPolTermC σT x) A :=
  fun x A h => renPolTerm_typed (ρT := id) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) (hT x A h)

private theorem liftPolCotermT_typed {Γ₂ Δ₁ Δ₂ : List PolTy} {σC : Nat → PolCoterm}
    (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A) (B : PolTy) :
    ∀ α A, Δ₁[α]? = some A → PolCotermTyped (B :: Γ₂) Δ₂ (liftPolCotermT σC α) A :=
  fun α A h => renPolCoterm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) (hC α A h)

private theorem liftPolCotermC_typed {Γ₂ Δ₁ Δ₂ : List PolTy} {σC : Nat → PolCoterm}
    (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A) (B : PolTy) :
    ∀ α A, (B :: Δ₁)[α]? = some A → PolCotermTyped Γ₂ (B :: Δ₂) (liftPolCotermC σC α) A
  | 0, _, h => by injection h with hEq; subst hEq; exact .covar rfl
  | α + 1, A, h => renPolCoterm_typed (ρT := id) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) (hC α A h)

mutual
  private theorem substPolVal_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy}
      {σT : Nat → PolTerm} {σC : Nat → PolCoterm}
      (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A)
      (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A)
      {v : PolVal} {A : PolTy} :
      PolValTyped Γ₁ Δ₁ v A → PolValTyped Γ₂ Δ₂ (substPolVal σT σC v) A
    | .vUnit => .vUnit
    | .vBool b => .vBool b
    | .vWord w val => .vWord w val
    | .vPair h₁ h₂ => .vPair (substPolVal_typed hT hC h₁) (substPolVal_typed hT hC h₂)
    | .vInl h => .vInl (substPolVal_typed hT hC h)
    | .vInr h => .vInr (substPolVal_typed hT hC h)
    | .vDown h => .vDown (substPolTerm_typed hT hC h)
    | .vPosLift h => .vPosLift (substPolVal_typed hT hC h)

  private theorem substPolCoval_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy}
      {σT : Nat → PolTerm} {σC : Nat → PolCoterm}
      (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A)
      (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A)
      {e : PolCoval} {A : PolTy} :
      PolCovalTyped Γ₁ Δ₁ e A → PolCovalTyped Γ₂ Δ₂ (substPolCoval σT σC e) A
    | .cUnit h => .cUnit (substPolCmd_typed hT hC h)
    | .cBool hT' hF' => .cBool (substPolCmd_typed hT hC hT') (substPolCmd_typed hT hC hF')
    | .cPair (A := A₀) (B := B₀) h =>
      .cPair (substPolCmd_typed
        (liftPolTermT_typed (liftPolTermT_typed hT ⟨.pos, A₀⟩) ⟨.pos, B₀⟩)
        (liftPolCotermT_typed (liftPolCotermT_typed hC ⟨.pos, A₀⟩) ⟨.pos, B₀⟩) h)
    | .cCase (A := A₀) (B := B₀) hL hR =>
      .cCase
        (substPolCmd_typed (liftPolTermT_typed hT ⟨.pos, A₀⟩) (liftPolCotermT_typed hC ⟨.pos, A₀⟩) hL)
        (substPolCmd_typed (liftPolTermT_typed hT ⟨.pos, B₀⟩) (liftPolCotermT_typed hC ⟨.pos, B₀⟩) hR)
    | .cDown (s := s₀) (A := A₀) h =>
      .cDown (substPolCmd_typed (liftPolTermT_typed hT ⟨s₀, A₀⟩) (liftPolCotermT_typed hC ⟨s₀, A₀⟩) h)
    | .cPosLift (A := A₀) h =>
      .cPosLift (substPolCmd_typed (liftPolTermT_typed hT ⟨.pos, A₀⟩) (liftPolCotermT_typed hC ⟨.pos, A₀⟩) h)
    | .cCoSub (A := A₀) (B := B₀) h =>
      .cCoSub (substPolCmd_typed
        (liftPolTermT_typed (liftPolTermC_typed hT ⟨.neg, B₀⟩) ⟨.pos, A₀⟩)
        (liftPolCotermT_typed (liftPolCotermC_typed hC ⟨.neg, B₀⟩) ⟨.pos, A₀⟩) h)
    | .cUp h => .cUp (substPolCoterm_typed hT hC h)
    | .cNegLift h => .cNegLift (substPolCoval_typed hT hC h)

  private theorem substPolTerm_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy}
      {σT : Nat → PolTerm} {σC : Nat → PolCoterm}
      (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A)
      (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A)
      {t : PolTerm} {A : PolTy} :
      PolTermTyped Γ₁ Δ₁ t A → PolTermTyped Γ₂ Δ₂ (substPolTerm σT σC t) A
    | .var h => hT _ _ h
    | .ofVal h => .ofVal (substPolVal_typed hT hC h)
    | .mu (A := A₀) h =>
      .mu (substPolCmd_typed (liftPolTermC_typed hT A₀) (liftPolCotermC_typed hC A₀) h)
    | .pairT h₁ h₂ => .pairT (substPolTerm_typed hT hC h₁) (substPolTerm_typed hT hC h₂)
    | .inlT h => .inlT (substPolTerm_typed hT hC h)
    | .inrT h => .inrT (substPolTerm_typed hT hC h)
    | .coSubIntro ht hk => .coSubIntro (substPolTerm_typed hT hC ht) (substPolCoterm_typed hT hC hk)
    | .upIntro (s := s₀) (A := A₀) h =>
      .upIntro (substPolCmd_typed (liftPolTermC_typed hT ⟨s₀, A₀⟩) (liftPolCotermC_typed hC ⟨s₀, A₀⟩) h)
    | .negLiftIntro (A := A₀) h =>
      .negLiftIntro (substPolCmd_typed (liftPolTermC_typed hT ⟨.neg, A₀⟩) (liftPolCotermC_typed hC ⟨.neg, A₀⟩) h)

  private theorem substPolCoterm_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy}
      {σT : Nat → PolTerm} {σC : Nat → PolCoterm}
      (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A)
      (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A)
      {k : PolCoterm} {A : PolTy} :
      PolCotermTyped Γ₁ Δ₁ k A → PolCotermTyped Γ₂ Δ₂ (substPolCoterm σT σC k) A
    | .covar h => hC _ _ h
    | .ofCoval h => .ofCoval (substPolCoval_typed hT hC h)
    | .muTilde (A := A₀) h =>
      .muTilde (substPolCmd_typed (liftPolTermT_typed hT A₀) (liftPolCotermT_typed hC A₀) h)

  private theorem substPolCmd_typed {Γ₁ Γ₂ Δ₁ Δ₂ : List PolTy}
      {σT : Nat → PolTerm} {σC : Nat → PolCoterm}
      (hT : ∀ x A, Γ₁[x]? = some A → PolTermTyped Γ₂ Δ₂ (σT x) A)
      (hC : ∀ α A, Δ₁[α]? = some A → PolCotermTyped Γ₂ Δ₂ (σC α) A)
      {c : PolCmd} :
      PolCmdTyped Γ₁ Δ₁ c → PolCmdTyped Γ₂ Δ₂ (substPolCmd σT σC c)
    | .cut ht hk => .cut (substPolTerm_typed hT hC ht) (substPolCoterm_typed hT hC hk)
end

private theorem subst0Term_typed {Γ Δ : List PolTy} {A : PolTy} {t : PolTerm}
    (ht : PolTermTyped Γ Δ t A) :
    ∀ x B, (A :: Γ)[x]? = some B → PolTermTyped Γ Δ (subst0Term t x) B
  | 0, _, h => by injection h with hEq; subst hEq; exact ht
  | x + 1, _, h => .var h

private theorem subst01Term_typed {Γ Δ : List PolTy} {A B : PolTy} {t₁ t₂ : PolTerm}
    (ht₁ : PolTermTyped Γ Δ t₁ A) (ht₂ : PolTermTyped Γ Δ t₂ B) :
    ∀ x C, (B :: A :: Γ)[x]? = some C → PolTermTyped Γ Δ (subst01Term t₂ t₁ x) C
  | 0, _, h => by injection h with hEq; subst hEq; exact ht₂
  | 1, _, h => by injection h with hEq; subst hEq; exact ht₁
  | x + 2, _, h => .var h

private theorem subst0Coterm_typed {Γ Δ : List PolTy} {A : PolTy} {k : PolCoterm}
    (hk : PolCotermTyped Γ Δ k A) :
    ∀ α B, (A :: Δ)[α]? = some B → PolCotermTyped Γ Δ (subst0Coterm k α) B
  | 0, _, h => by injection h with hEq; subst hEq; exact hk
  | α + 1, _, h => .covar h

/-! ### Total Deterministic System D Cut-Reduction (`stepPolCmd`, `reducePolCmd`) & Call-by-Need Sharing -/

/-- Total deterministic single-step System D polarized cut-reduction on `PolCmd`:
- On `.pos` (CBV): `β_μ` fires on Lafont's critical pair (`c₁[μ̃ x. c₂ / α]`), evaluating producers
  before binding; unfocused `pairT`/`inlT`/`inrT` with non-value subterms evaluate their subterms
  strictly via `μ̃` before reducing against `μ̃` or `.cPair`/`.cCase`;
- On `.neg` (CBN): `β_μ̃` fires (`c₂[μ α. c₁ / x]`), substituting unevaluated producers directly;
- On `.need` (Downen–Ariola Fig. 8 + Hackett–Hutton Clairvoyant Call-by-Need):
  - if `x` is unused (`hasFreeVarCmd 0 c₂ = false`), Clairvoyantly drops `μ α. c₁` with `0` steps;
  - if `c₂` demands `x` (`isNeedDemanding 0 c₂ = true`), forces `μ α. c₁` ONCE (`β_μ`);
  - otherwise steps `c₂` under the delayed `μ̃`-heap binding;
- On `.coneed` (Downen–Ariola Fig. 9): exact De Morgan dual of `.need`! -/
@[expose] def stepPolCmd : PolCmd → Option PolCmd
  | .cut p t k =>
    match t, k with
    -- 1. Lafont's critical pair: ⟨μ α. c₁ | p | μ̃ x. c₂⟩
    | .mu A c₁, .muTilde _ c₂ =>
      match p with
      | .pos =>
        some (substPolCmd PolTerm.var (subst0Coterm (.muTilde A c₂)) c₁)
      | .neg =>
        some (substPolCmd (subst0Term (.mu A c₁)) PolCoterm.covar c₂)
      | .need =>
        if !(hasFreeVarCmd 0 c₂) then
          some (renPolCmd (· - 1) id c₂)
        else if isNeedDemanding 0 c₂ then
          some (substPolCmd PolTerm.var (subst0Coterm (.muTilde A c₂)) c₁)
        else
          match stepPolCmd c₂ with
          | some c₂' => some (.cut .need (.mu A c₁) (.muTilde A c₂'))
          | none => some (substPolCmd PolTerm.var (subst0Coterm (.muTilde A c₂)) c₁)
      | .coneed =>
        if !(hasFreeCovarCmd 0 c₁) then
          some (renPolCmd id (· - 1) c₁)
        else if isConeedReturning 0 c₁ then
          some (substPolCmd (subst0Term (.mu A c₁)) PolCoterm.covar c₂)
        else
          match stepPolCmd c₁ with
          | some c₁' => some (.cut .coneed (.mu A c₁') (.muTilde A c₂))
          | none => some (substPolCmd (subst0Term (.mu A c₁)) PolCoterm.covar c₂)
    -- 2. Strict CBV focalization of unfocused positive constructors before substitution/elimination
    | .pairT A B t₁ t₂, k =>
      if !(isWeakHeadVal t₁) then
        some (.cut .pos t₁
          (.muTilde ⟨.pos, A⟩
            (.cut .pos (.pairT A B (.var 0) (renPolTerm (· + 1) id t₂)) (renPolCoterm (· + 1) id k))))
      else if !(isWeakHeadVal t₂) then
        some (.cut .pos t₂
          (.muTilde ⟨.pos, B⟩
            (.cut .pos (.pairT A B (renPolTerm (· + 1) id t₁) (.var 0)) (renPolCoterm (· + 1) id k))))
      else
        match k with
        | .muTilde _ c₂ => some (substPolCmd (subst0Term (.pairT A B t₁ t₂)) PolCoterm.covar c₂)
        | .ofCoval (.cPair _ _ c) => some (substPolCmd (subst01Term t₂ t₁) PolCoterm.covar c)
        | _ => none
    | .inlT A B t₀, k =>
      if !(isWeakHeadVal t₀) then
        some (.cut .pos t₀
          (.muTilde ⟨.pos, A⟩
            (.cut .pos (.inlT A B (.var 0)) (renPolCoterm (· + 1) id k))))
      else
        match k with
        | .muTilde _ c₂ => some (substPolCmd (subst0Term (.inlT A B t₀)) PolCoterm.covar c₂)
        | .ofCoval (.cCase _ _ cL _) => some (substPolCmd (subst0Term t₀) PolCoterm.covar cL)
        | _ => none
    | .inrT A B t₀, k =>
      if !(isWeakHeadVal t₀) then
        some (.cut .pos t₀
          (.muTilde ⟨.pos, B⟩
            (.cut .pos (.inrT A B (.var 0)) (renPolCoterm (· + 1) id k))))
      else
        match k with
        | .muTilde _ c₂ => some (substPolCmd (subst0Term (.inrT A B t₀)) PolCoterm.covar c₂)
        | .ofCoval (.cCase _ _ _ cR) => some (substPolCmd (subst0Term t₀) PolCoterm.covar cR)
        | _ => none
    -- 3. Non-critical μ̃-reduction against evaluated weak-head values
    | .var x, .muTilde _ c₂ =>
      some (substPolCmd (subst0Term (.var x)) PolCoterm.covar c₂)
    | .ofVal v, .muTilde _ c₂ =>
      some (substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar c₂)
    | .coSubIntro t₀ k₀, .muTilde _ c₂ =>
      some (substPolCmd (subst0Term (.coSubIntro t₀ k₀)) PolCoterm.covar c₂)
    | .upIntro s A c₁, .muTilde _ c₂ =>
      some (substPolCmd (subst0Term (.upIntro s A c₁)) PolCoterm.covar c₂)
    | .negLiftIntro s A c₁, .muTilde _ c₂ =>
      some (substPolCmd (subst0Term (.negLiftIntro s A c₁)) PolCoterm.covar c₂)
    -- 4. Non-critical μ-reduction against covariables and forcing covalues
    | .mu _ c₁, .covar α =>
      some (substPolCmd PolTerm.var (subst0Coterm (.covar α)) c₁)
    | .mu _ c₁, .ofCoval e =>
      some (substPolCmd PolTerm.var (subst0Coterm (.ofCoval e)) c₁)
    -- 5. Positive & thick-shift structural β-reductions (value against forcing covalue)
    | .ofVal .vUnit, .ofCoval (.cUnit c) =>
      some c
    | .ofVal (.vBool b), .ofCoval (.cBool cT cF) =>
      some (if b then cT else cF)
    | .ofVal (.vPair v₁ v₂), .ofCoval (.cPair _ _ c) =>
      some (substPolCmd (subst01Term (.ofVal v₂) (.ofVal v₁)) PolCoterm.covar c)
    | .ofVal (.vInl v), .ofCoval (.cCase _ _ cL _) =>
      some (substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar cL)
    | .ofVal (.vInr v), .ofCoval (.cCase _ _ _ cR) =>
      some (substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar cR)
    | .ofVal (.vDown _ t₀), .ofCoval (.cDown _ _ c) =>
      some (substPolCmd (subst0Term t₀) PolCoterm.covar c)
    | .ofVal (.vPosLift _ v₀), .ofCoval (.cPosLift _ _ c) =>
      some (substPolCmd (subst0Term (.ofVal v₀)) PolCoterm.covar c)
    -- 6. Subtractive half-cut β-reduction: ⟨A⁺ \ B⁻ | .neg | cCoSub⟩
    | .coSubIntro t₀ k₀, .ofCoval (.cCoSub _ _ c) =>
      some (substPolCmd (subst0Term t₀) (subst0Coterm k₀) c)
    -- 7. Negative thin/thick shift β-reductions (`↑_s` and `s⇓`)
    | .upIntro _ _ c, .ofCoval (.cUp _ k₀) =>
      some (substPolCmd PolTerm.var (subst0Coterm k₀) c)
    | .negLiftIntro _ _ c, .ofCoval (.cNegLift _ e₀) =>
      some (substPolCmd PolTerm.var (subst0Coterm (.ofCoval e₀)) c)
    | _, _ => none

/-- Multi-step fueled polarized cut-reduction (`0` `partial`, structural on `fuel : Nat`). -/
@[expose] def reducePolCmd : Nat → PolCmd → PolCmd
  | 0, c => c
  | fuel + 1, c =>
    match stepPolCmd c with
    | none => c
    | some c' => reducePolCmd fuel c'

/-- **Lafont Critical-Pair Unique Priority (`lafont_critical_pair_unique_priority`):**
Because `SysDPolarity.calDual` has no fixed points (`calDual_no_fixpoint`) and complements
`isProducerFocused` (`isProducerFocused_calDual`), every cut polarity `p` selects a unique
deterministic priority (`polarityPriority p.calDual ≠ polarityPriority p`):
- `.pos` (CBV) and demanding `.need` (CBNeed) fire `β_μ` first (`c₁[μ̃ x. c₂ / α]`);
- `.neg` (CBN) and co-demanding `.coneed` (CBConeed) fire `β_μ̃` first (`c₂[μ α. c₁ / x]`). -/
theorem lafont_critical_pair_unique_priority (p : SysDPolarity)
    (A : PolFormula p) (c₁ c₂ : PolCmd) :
    p.calDual ≠ p ∧
    polarityPriority p.calDual ≠ polarityPriority p ∧
    (p = .pos →
      polarityPriority p = .muPriority ∧
      stepPolCmd (.cut p (.mu ⟨p, A⟩ c₁) (.muTilde ⟨p, A⟩ c₂)) =
        some (substPolCmd PolTerm.var (subst0Coterm (.muTilde ⟨p, A⟩ c₂)) c₁)) ∧
    (p = .neg →
      polarityPriority p = .muTildePriority ∧
      stepPolCmd (.cut p (.mu ⟨p, A⟩ c₁) (.muTilde ⟨p, A⟩ c₂)) =
        some (substPolCmd (subst0Term (.mu ⟨p, A⟩ c₁)) PolCoterm.covar c₂)) ∧
    (p = .need → hasFreeVarCmd 0 c₂ = true → isNeedDemanding 0 c₂ = true →
      polarityPriority p = .muPriority ∧
      stepPolCmd (.cut p (.mu ⟨p, A⟩ c₁) (.muTilde ⟨p, A⟩ c₂)) =
        some (substPolCmd PolTerm.var (subst0Coterm (.muTilde ⟨p, A⟩ c₂)) c₁)) ∧
    (p = .coneed → hasFreeCovarCmd 0 c₁ = true → isConeedReturning 0 c₁ = true →
      polarityPriority p = .muTildePriority ∧
      stepPolCmd (.cut p (.mu ⟨p, A⟩ c₁) (.muTilde ⟨p, A⟩ c₂)) =
        some (substPolCmd (subst0Term (.mu ⟨p, A⟩ c₁)) PolCoterm.covar c₂)) := by
  refine ⟨SysDPolarity.calDual_no_fixpoint p, ?_, ?_, ?_, ?_, ?_⟩
  · unfold polarityPriority
    rw [SysDPolarity.isProducerFocused_calDual]
    cases p.isProducerFocused <;> decide
  · intro hp; subst hp; exact ⟨rfl, rfl⟩
  · intro hp; subst hp; exact ⟨rfl, rfl⟩
  · intro hp hFree hDem; subst hp
    refine ⟨rfl, ?_⟩
    simp only [stepPolCmd, hFree, hDem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · intro hp hFree hRet; subst hp
    refine ⟨rfl, ?_⟩
    simp only [stepPolCmd, hFree, hRet, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Deterministic Cut-Reduction (`stepPolCmd_deterministic`):**
Single-step System D cut-reduction is deterministic, and multi-step `reducePolCmd` preserves
deterministic trajectories from any starting command. -/
theorem stepPolCmd_deterministic {c c₁ c₂ : PolCmd}
    (h₁ : stepPolCmd c = some c₁) (h₂ : stepPolCmd c = some c₂) :
    c₁ = c₂ ∧ ∀ fuel, reducePolCmd fuel c₁ = reducePolCmd fuel c₂ := by
  have hEq : c₁ = c₂ := by
    rw [h₁] at h₂
    injection h₂
  exact ⟨hEq, fun _ => congrArg (reducePolCmd _) hEq⟩

/-- **Subject Reduction / Polarized System D Cut-Elimination Type Safety (`stepPolCmd_preserves_typing`):**
Every deterministic step `stepPolCmd c = some c'` (including strict CBV focalization of unfocused
positive constructors, Clairvoyant `.need`/`.coneed` drop, demand-driven sharing, heap-internal
steps, all 4 System D shifts, and subtractive half-cut β) preserves `PolCmdTyped Γ Δ c'`. -/
theorem stepPolCmd_preserves_typing {Γ Δ : List PolTy} :
    {c c' : PolCmd} → PolCmdTyped Γ Δ c → stepPolCmd c = some c' → PolCmdTyped Γ Δ c'
  | .cut p t k, c', .cut ht hk, hStep => by
    cases ht with
    | var hx =>
      cases hk with
      | covar _ => simp [stepPolCmd] at hStep
      | ofCoval _ => simp [stepPolCmd] at hStep
      | muTilde hc₂ =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (subst0Term_typed (.var hx)) (fun _ _ h => .covar h) hc₂
    | ofVal hv =>
      cases hk with
      | covar _ => simp [stepPolCmd] at hStep
      | muTilde hc₂ =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (subst0Term_typed (.ofVal hv)) (fun _ _ h => .covar h) hc₂
      | ofCoval he =>
        cases hv with
        | vUnit =>
          cases he with
          | cUnit hc =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep; exact hc
        | vBool b =>
          cases he with
          | cBool hT hF =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            cases b <;> assumption
        | vWord _ _ => cases he
        | vPair hv₁ hv₂ =>
          cases he with
          | cPair hc =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            exact substPolCmd_typed
              (subst01Term_typed (.ofVal hv₁) (.ofVal hv₂))
              (fun _ _ h => .covar h) hc
        | vInl hv₀ =>
          cases he with
          | cCase hL _ =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            exact substPolCmd_typed (subst0Term_typed (.ofVal hv₀)) (fun _ _ h => .covar h) hL
        | vInr hv₀ =>
          cases he with
          | cCase _ hR =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            exact substPolCmd_typed (subst0Term_typed (.ofVal hv₀)) (fun _ _ h => .covar h) hR
        | vDown ht₀ =>
          cases he with
          | cDown hc =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            exact substPolCmd_typed (subst0Term_typed ht₀) (fun _ _ h => .covar h) hc
        | vPosLift hv₀ =>
          cases he with
          | cPosLift hc =>
            simp only [stepPolCmd, Option.some.injEq] at hStep
            subst hStep
            exact substPolCmd_typed (subst0Term_typed (.ofVal hv₀)) (fun _ _ h => .covar h) hc
    | mu hc₁ =>
      cases hk with
      | covar hα =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.covar hα)) hc₁
      | ofCoval he =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.ofCoval he)) hc₁
      | muTilde hc₂ =>
        cases p with
        | pos =>
          simp only [stepPolCmd, Option.some.injEq] at hStep
          subst hStep
          exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.muTilde hc₂)) hc₁
        | neg =>
          simp only [stepPolCmd, Option.some.injEq] at hStep
          subst hStep
          exact substPolCmd_typed (subst0Term_typed (.mu hc₁)) (fun _ _ h => .covar h) hc₂
        | need =>
          simp only [stepPolCmd] at hStep
          by_cases hFree : hasFreeVarCmd 0 _ = false
          · simp only [hFree, Bool.not_false, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            refine renPolCmd_typed_dropVar (d := 0) ?_ hc₂ hFree
            intro x B hx hGet
            cases x with
            | zero => exact absurd rfl hx
            | succ x' => exact hGet
          · have hFreeT : hasFreeVarCmd 0 _ = true := by
              cases h : hasFreeVarCmd 0 _
              · exact absurd h hFree
              · rfl
            simp only [hFreeT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            split at hStep
            · injection hStep with hEq; subst hEq
              exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.muTilde hc₂)) hc₁
            · cases hSub : stepPolCmd _ with
              | some c₂' =>
                rw [hSub] at hStep
                injection hStep with hEq; subst hEq
                exact .cut (.mu hc₁) (.muTilde (stepPolCmd_preserves_typing hc₂ hSub))
              | none =>
                rw [hSub] at hStep
                injection hStep with hEq; subst hEq
                exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.muTilde hc₂)) hc₁
        | coneed =>
          simp only [stepPolCmd] at hStep
          by_cases hFree : hasFreeCovarCmd 0 _ = false
          · simp only [hFree, Bool.not_false, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            refine renPolCmd_typed_dropCovar (d := 0) ?_ hc₁ hFree
            intro α B hα hGet
            cases α with
            | zero => exact absurd rfl hα
            | succ α' => exact hGet
          · have hFreeT : hasFreeCovarCmd 0 _ = true := by
              cases h : hasFreeCovarCmd 0 _
              · exact absurd h hFree
              · rfl
            simp only [hFreeT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            split at hStep
            · injection hStep with hEq; subst hEq
              exact substPolCmd_typed (subst0Term_typed (.mu hc₁)) (fun _ _ h => .covar h) hc₂
            · cases hSub : stepPolCmd _ with
              | some c₁' =>
                rw [hSub] at hStep
                injection hStep with hEq; subst hEq
                exact .cut (.mu (stepPolCmd_preserves_typing hc₁ hSub)) (.muTilde hc₂)
              | none =>
                rw [hSub] at hStep
                injection hStep with hEq; subst hEq
                exact substPolCmd_typed (subst0Term_typed (.mu hc₁)) (fun _ _ h => .covar h) hc₂
    | pairT ht₁ ht₂ =>
      simp only [stepPolCmd] at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        exact .cut ht₁ (.muTilde (.cut
          (.pairT (.var rfl) (renPolTerm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) ht₂))
          (renPolCoterm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) hk)))
      · split at hStep
        · injection hStep with hEq; subst hEq
          exact .cut ht₂ (.muTilde (.cut
            (.pairT (renPolTerm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) ht₁) (.var rfl))
            (renPolCoterm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) hk)))
        · cases hk with
          | covar _ => simp at hStep
          | muTilde hc₂ =>
            injection hStep with hEq; subst hEq
            exact substPolCmd_typed (subst0Term_typed (.pairT ht₁ ht₂)) (fun _ _ h => .covar h) hc₂
          | ofCoval he =>
            cases he with
            | cPair hc =>
              injection hStep with hEq; subst hEq
              exact substPolCmd_typed (subst01Term_typed ht₁ ht₂) (fun _ _ h => .covar h) hc
    | inlT ht₀ =>
      simp only [stepPolCmd] at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        exact .cut ht₀ (.muTilde (.cut
          (.inlT (.var rfl))
          (renPolCoterm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) hk)))
      · cases hk with
        | covar _ => simp at hStep
        | muTilde hc₂ =>
          injection hStep with hEq; subst hEq
          exact substPolCmd_typed (subst0Term_typed (.inlT ht₀)) (fun _ _ h => .covar h) hc₂
        | ofCoval he =>
          cases he with
          | cCase hL _ =>
            injection hStep with hEq; subst hEq
            exact substPolCmd_typed (subst0Term_typed ht₀) (fun _ _ h => .covar h) hL
    | inrT ht₀ =>
      simp only [stepPolCmd] at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        exact .cut ht₀ (.muTilde (.cut
          (.inrT (.var rfl))
          (renPolCoterm_typed (ρT := (· + 1)) (ρC := id) (fun _ _ hx => hx) (fun _ _ hα => hα) hk)))
      · cases hk with
        | covar _ => simp at hStep
        | muTilde hc₂ =>
          injection hStep with hEq; subst hEq
          exact substPolCmd_typed (subst0Term_typed (.inrT ht₀)) (fun _ _ h => .covar h) hc₂
        | ofCoval he =>
          cases he with
          | cCase _ hR =>
            injection hStep with hEq; subst hEq
            exact substPolCmd_typed (subst0Term_typed ht₀) (fun _ _ h => .covar h) hR
    | coSubIntro ht₀ hk₀ =>
      cases hk with
      | covar _ => simp [stepPolCmd] at hStep
      | muTilde hc₂ =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (subst0Term_typed (.coSubIntro ht₀ hk₀)) (fun _ _ h => .covar h) hc₂
      | ofCoval he =>
        cases he with
        | cCoSub hc =>
          simp only [stepPolCmd, Option.some.injEq] at hStep
          subst hStep
          exact substPolCmd_typed (subst0Term_typed ht₀) (subst0Coterm_typed hk₀) hc
    | upIntro hc₁ =>
      cases hk with
      | covar _ => simp [stepPolCmd] at hStep
      | muTilde hc₂ =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (subst0Term_typed (.upIntro hc₁)) (fun _ _ h => .covar h) hc₂
      | ofCoval he =>
        cases he with
        | cUp hk₀ =>
          simp only [stepPolCmd, Option.some.injEq] at hStep
          subst hStep
          exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed hk₀) hc₁
    | negLiftIntro hc₁ =>
      cases hk with
      | covar _ => simp [stepPolCmd] at hStep
      | muTilde hc₂ =>
        simp only [stepPolCmd, Option.some.injEq] at hStep
        subst hStep
        exact substPolCmd_typed (subst0Term_typed (.negLiftIntro hc₁)) (fun _ _ h => .covar h) hc₂
      | ofCoval he =>
        cases he with
        | cNegLift he₀ =>
          simp only [stepPolCmd, Option.some.injEq] at hStep
          subst hStep
          exact substPolCmd_typed (fun _ _ h => .var h) (subst0Coterm_typed (.ofCoval he₀)) hc₁

/-- Multi-step subject reduction: `reducePolCmd fuel c` preserves `PolCmdTyped Γ Δ`. -/
theorem reducePolCmd_preserves_typing {Γ Δ : List PolTy} :
    (fuel : Nat) → {c : PolCmd} → PolCmdTyped Γ Δ c → PolCmdTyped Γ Δ (reducePolCmd fuel c)
  | 0, _, h => h
  | fuel + 1, c, h => by
    unfold reducePolCmd
    cases hStep : stepPolCmd c with
    | none => exact h
    | some c' => exact reducePolCmd_preserves_typing fuel (stepPolCmd_preserves_typing h hStep)

/-! ### Call-by-Need At-Most-Once Sharing vs CBN Duplication & CBV Eagerness -/

/-- Count how many times an explicit `⟨() | .pos | λ(). _⟩` work-step redex fires along a
`stepPolCmd` reduction trace (measuring whether a bound RHS computation is evaluated 0, 1, or 2 times). -/
@[expose] def isWorkStepRedex : PolCmd → Bool
  | .cut .pos (.ofVal .vUnit) (.ofCoval (.cUnit _)) => true
  | _ => false

@[expose] def countWorkFirings : Nat → PolCmd → Nat
  | 0, _ => 0
  | fuel + 1, c =>
    let tick := if isWorkStepRedex c then 1 else 0
    match stepPolCmd c with
    | none => tick
    | some c' => tick + countWorkFirings fuel c'

/-- Parametric work-bearing producer of type `s⇑ Bool` performing 1 work-step before yielding `s⇑ true`. -/
@[expose] def workProducer (s : SysDPolarity) : PolTerm :=
  .mu ⟨s, .posLift s .boolP⟩
    (.cut .pos (.ofVal .vUnit)
      (.ofCoval (.cUnit (.cut s (.ofVal (.vPosLift s (.vBool true))) (.covar 0)))))

/-- Consumer `μ̃ x. ⟨false | .pos | β⟩` that NEVER uses `x`. -/
@[expose] def unusedConsumer (s : SysDPolarity) : PolCoterm :=
  .muTilde ⟨s, .posLift s .boolP⟩ (.cut .pos (.ofVal (.vBool false)) (.covar 0))

/-- Consumer `μ̃ x. ...` that forces `x` TWICE and returns `b₁ && b₂` to `β`. -/
@[expose] def doubleUseConsumer (s : SysDPolarity) : PolCoterm :=
  .muTilde ⟨s, .posLift s .boolP⟩
    (.cut s (.var 0)
      (.ofCoval (.cPosLift s .boolP
        (.cut s (.var 1)
          (.ofCoval (.cPosLift s .boolP
            (.cut .pos (.var 1)
              (.ofCoval (.cBool
                (.cut .pos (.var 0) (.covar 0))
                (.cut .pos (.ofVal (.vBool false)) (.covar 0)))))))))))

/-- **Demand-Driven Call-by-Need Sharing & CBV-vs-CBN Separation (`cbneed_evaluates_rhs_at_most_once`):**
Executing the exact same well-typed work-bearing RHS `workProducer s` under `stepPolCmd`:
- **CBV (`.pos`)** eagerly evaluates even an unused producer → **1 work firing** (whereas **CBN (`.neg`)**
  drops the unused producer → **0 work firings**!);
- **CBN (`.neg`)** on `doubleUseConsumer` duplicates the unevaluated thunk → **2 work firings**;
- **CBNeed (`.need`)** gets BOTH optima simultaneously: **0 work firings** on unused (Clairvoyant
  drop) AND **1 work firing** on double-use (memoized value sharing), reaching identical final values! -/
theorem cbneed_evaluates_rhs_at_most_once :
    let cNeedUnused := PolCmd.cut .need (workProducer .need) (unusedConsumer .need)
    let cValUnused  := PolCmd.cut .pos  (workProducer .pos)  (unusedConsumer .pos)
    let cNameUnused := PolCmd.cut .neg  (workProducer .neg)  (unusedConsumer .neg)
    let cNeedDouble := PolCmd.cut .need (workProducer .need) (doubleUseConsumer .need)
    let cNameDouble := PolCmd.cut .neg  (workProducer .neg)  (doubleUseConsumer .neg)
    PolCmdTyped [] [⟨.pos, .boolP⟩] cNeedUnused ∧
    PolCmdTyped [] [⟨.pos, .boolP⟩] cNeedDouble ∧
    countWorkFirings 20 cNeedUnused = 0 ∧
    countWorkFirings 20 cValUnused  = 1 ∧
    countWorkFirings 20 cNameUnused = 0 ∧
    countWorkFirings 20 cNeedDouble = 1 ∧
    countWorkFirings 20 cNameDouble = 2 ∧
    reducePolCmd 20 cNeedUnused = .cut .pos (.ofVal (.vBool false)) (.covar 0) ∧
    reducePolCmd 20 cNeedDouble = .cut .pos (.ofVal (.vBool true)) (.covar 0) ∧
    reducePolCmd 20 cNameDouble = .cut .pos (.ofVal (.vBool true)) (.covar 0) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl⟩
  · exact .cut (.mu (.cut (.ofVal .vUnit) (.ofCoval (.cUnit (.cut (.ofVal (.vPosLift (.vBool true))) (.covar rfl))))))
      (.muTilde (.cut (.ofVal (.vBool false)) (.covar rfl)))
  · exact .cut (.mu (.cut (.ofVal .vUnit) (.ofCoval (.cUnit (.cut (.ofVal (.vPosLift (.vBool true))) (.covar rfl))))))
      (.muTilde (.cut (.var rfl) (.ofCoval (.cPosLift (.cut (.var rfl)
        (.ofCoval (.cPosLift (.cut (.var rfl)
          (.ofCoval (.cBool (.cut (.var rfl) (.covar rfl)) (.cut (.ofVal (.vBool false)) (.covar rfl))))))))))))

/-- Focalization check: returns `true` iff a producer is already a pure focalized `PolVal`. -/
@[expose] def isFocalizedVal : PolTerm → Bool
  | .ofVal _ => true
  | _ => false

/-- Focalize a positive pair `(t₁, t₂)` of type `A ⊗ B` into a `μ`/`μ̃`-sequenced term whose
inner pair is constructed from bound variables once both components have been evaluated. -/
@[expose] def focalizePair (A B : PolFormula .pos) (t₁ t₂ : PolTerm) : PolTerm :=
  match t₁, t₂ with
  | .ofVal v₁, .ofVal v₂ => .ofVal (.vPair v₁ v₂)
  | _, _ =>
    .mu ⟨.pos, .tensor A B⟩
      (.cut .pos (renPolTerm id (· + 1) t₁)
        (.muTilde ⟨.pos, A⟩
          (.cut .pos (renPolTerm (· + 1) (· + 1) t₂)
            (.muTilde ⟨.pos, B⟩
              (.cut .pos (.pairT A B (.var 1) (.var 0)) (.covar 0))))))

/-- **Focalization Soundness (`focalize_val_sound`):**
1. Focalizing two already-focalized values produces a focalized `PolVal.vPair` directly;
2. Focalizing arbitrary well-typed positive terms `t₁ : A`, `t₂ : B` preserves typing
   `PolTermTyped Γ Δ (focalizePair A B t₁ t₂) ⟨.pos, .tensor A B⟩`;
3. Cutting any focalized value `PolVal` against `μ̃ A. c` reduces deterministically in one step to
   `substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar c` and preserves typing. -/
theorem focalize_val_sound {Γ Δ : List PolTy} {A B : PolFormula .pos}
    {t₁ t₂ : PolTerm} (h₁ : PolTermTyped Γ Δ t₁ ⟨.pos, A⟩) (h₂ : PolTermTyped Γ Δ t₂ ⟨.pos, B⟩) :
    PolTermTyped Γ Δ (focalizePair A B t₁ t₂) ⟨.pos, .tensor A B⟩ ∧
    (∀ (v₁ v₂ : PolVal), isFocalizedVal (focalizePair A B (.ofVal v₁) (.ofVal v₂)) = true) ∧
    (∀ (p : SysDPolarity) (F : PolFormula p) (v : PolVal) (c : PolCmd),
      PolValTyped Γ Δ v ⟨p, F⟩ → PolCmdTyped (⟨p, F⟩ :: Γ) Δ c →
      stepPolCmd (.cut p (.ofVal v) (.muTilde ⟨p, F⟩ c)) =
        some (substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar c) ∧
      PolCmdTyped Γ Δ (substPolCmd (subst0Term (.ofVal v)) PolCoterm.covar c)) := by
  refine ⟨?_, (fun _ _ => rfl), ?_⟩
  · cases t₁ with
    | ofVal v₁ =>
      cases t₂ with
      | ofVal v₂ =>
        cases h₁ with | ofVal hv₁ =>
        cases h₂ with | ofVal hv₂ =>
        exact .ofVal (.vPair hv₁ hv₂)
      | var _ | mu _ _ | pairT _ _ _ _ | inlT _ _ _ | inrT _ _ _ | coSubIntro _ _ | upIntro _ _ _ | negLiftIntro _ _ _ =>
        exact .mu (.cut
          (renPolTerm_typed (ρT := id) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) h₁)
          (.muTilde (.cut
            (renPolTerm_typed (ρT := (· + 1)) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) h₂)
            (.muTilde (.cut (.pairT (.var rfl) (.var rfl)) (.covar rfl))))))
    | var _ | mu _ _ | pairT _ _ _ _ | inlT _ _ _ | inrT _ _ _ | coSubIntro _ _ | upIntro _ _ _ | negLiftIntro _ _ _ =>
      exact .mu (.cut
        (renPolTerm_typed (ρT := id) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) h₁)
        (.muTilde (.cut
          (renPolTerm_typed (ρT := (· + 1)) (ρC := (· + 1)) (fun _ _ hx => hx) (fun _ _ hα => hα) h₂)
          (.muTilde (.cut (.pairT (.var rfl) (.var rfl)) (.covar rfl))))))
  · intro p F v c hv hc
    exact ⟨rfl, substPolCmd_typed (subst0Term_typed (.ofVal hv)) (fun _ _ h => .covar h) hc⟩

/-! ## 2. Mechanized Herbelin Fire-Triangle Impossibility & `∂CBPV` $\uparrow^{M_s}_{K^-}$ Thunk Suspension -/

/-- Separating dependent family over `Bool`: `true ↦ Unit`, `false ↦ Empty`. -/
@[expose] def HerbelinP : Bool → Type
  | true  => Unit
  | false => Empty

/-- **Generic Classical $\lambda\mu + \Sigma$ Model (`ClassicalDepControlModel`):**
Captures the exact Fire Triangle (Herbelin LICS 2005 / Pédrot–Tabareau POPL 2020) using ONLY
standard, generic, local equational rules (ZERO Herbelin-specific shortcuts!):
1. **Classical control (`mu`, `named`, `compCont`)** with Parigot's generic structural `β_μ`
   (`E (mu c) = mu (fun β => c (compCont E β))`), frame-application `named_compCont`, and `η_μ`;
2. **Dependent $\Sigma$-pairs (`dpair`, `dfst`)** with local `β_Σ1` (`dfst (dpair a t) = val a`);
3. **Unrestricted dependent elimination (`dsnd`)** typing `dsnd u` at `P (evalBool (dfst u))`
   for arbitrary effectful `u : Tm (Sigma P)`;
4. **Consistency / adequacy** (`evalBool_val`, `soundEmpty : Tm Empty → Empty`). -/
structure ClassicalDepControlModel : Type 1 where
  Tm       : Type → Type
  Cont     : Type → Type
  Cmd      : Type
  val      : {A : Type} → A → Tm A
  mu       : {A : Type} → (Cont A → Cmd) → Tm A
  named    : {A : Type} → Cont A → Tm A → Cmd
  compCont : {A B : Type} → (Tm A → Tm B) → Cont B → Cont A
  dpair    : {A : Type} → {P : A → Type} → (a : A) → Tm (P a) → Tm (Sigma P)
  dfst     : {A : Type} → {P : A → Type} → Tm (Sigma P) → Tm A
  evalBool : Tm Bool → Bool
  beta_mu :
    ∀ {A B : Type} (E : Tm A → Tm B) (c : Cont A → Cmd),
      E (mu c) = mu (fun β => c (compCont E β))
  named_compCont :
    ∀ {A B : Type} (E : Tm A → Tm B) (β : Cont B) (t : Tm A),
      named (compCont E β) t = named β (E t)
  eta_mu :
    ∀ {A : Type} (a : A), mu (fun β => named β (val a)) = val a
  beta_sigma_fst :
    ∀ {A : Type} {P : A → Type} (a : A) (t : Tm (P a)),
      dfst (dpair a t) = val a
  evalBool_val : ∀ b : Bool, evalBool (val b) = b
  dsnd : {P : Bool → Type} → (u : Tm (Sigma P)) → Tm (P (evalBool (dfst u)))
  soundEmpty : Tm Empty → Empty

/-- Herbelin's exact 2005 backtracking control term:
$$u_H \equiv \mu \alpha.\; [\alpha]\,\langle \mathsf{false},\; (\mu \gamma.\; [\alpha]\,\langle \mathsf{true}, () \rangle) \rangle : \Sigma b : \mathsf{Bool}.\, \mathsf{HerbelinP}\, b.$$
Uses continuation contraction $C_R$ (`α` occurs twice) and weakening $W_R$ (`μ γ.` ignores `γ`). -/
@[expose] def herbelinBacktrackTerm (M : ClassicalDepControlModel) : M.Tm (Sigma HerbelinP) :=
  M.mu (fun α =>
    M.named α (M.dpair (P := HerbelinP) false
      (M.mu (fun _ => M.named α (M.dpair (P := HerbelinP) true (M.val (A := HerbelinP true) ()))))))

/-- **4-Step Equational Derivation of `dfst u_H = val false` from Local `β_μ`, `named_compCont`, `β_Σ1`, & `η_μ`:**
Pushes `dfst` into `μ α`, applies `named_compCont`, fires `β_Σ1` (`dfst ⟨false, _⟩ = val false`),
and cancels `μ β. [β] (val false) = val false` via `η_μ`. -/
theorem herbelinBacktrackTerm_dfst_eq_false (M : ClassicalDepControlModel) :
    M.dfst (herbelinBacktrackTerm M) = M.val false := by
  unfold herbelinBacktrackTerm
  rw [M.beta_mu M.dfst]
  have hInner :
      (fun β => M.named (M.compCont M.dfst β)
        (M.dpair (P := HerbelinP) false
          (M.mu (fun _ => M.named (M.compCont M.dfst β)
            (M.dpair (P := HerbelinP) true (M.val (A := HerbelinP true) ())))))) =
      (fun β => M.named β (M.val false)) := by
    funext β
    rw [M.named_compCont M.dfst β, M.beta_sigma_fst]
  rw [hInner, M.eta_mu]

/-- **Herbelin Fire-Triangle Inconsistency (`herbelin_fire_triangle_inconsistent`):**
Constructively derives `False` from ANY `ClassicalDepControlModel` via the 4-step equational
derivation `herbelinBacktrackTerm_dfst_eq_false` + `evalBool_val` + unrestricted `dsnd` + `soundEmpty`. -/
theorem herbelin_fire_triangle_inconsistent (M : ClassicalDepControlModel) : False := by
  let u : M.Tm (Sigma HerbelinP) := herbelinBacktrackTerm M
  have hFst : M.evalBool (M.dfst u) = false := by
    rw [herbelinBacktrackTerm_dfst_eq_false M, M.evalBool_val]
  have hSnd : M.Tm (HerbelinP (M.evalBool (M.dfst u))) := M.dsnd u
  have hEmptyTm : M.Tm Empty := cast (congrArg (fun b => M.Tm (HerbelinP b)) hFst) hSnd
  exact Empty.elim (M.soundEmpty hEmptyTm)

/-! ### Pédrot–Tabareau `∂CBPV` Thunkability, Synchronized `dlet`, & $\uparrow^{M_s}_{K^-}$ Consistency -/

/-- Single-conclusion mode-$M_s$ values (`□^v`): dependent families index strictly over `ValMs A`. -/
abbrev ValMs (A : Type) : Type := A

/-- Multi-conclusion mode-$K^-$ classical CPS computations (`□^c`): `KProc R A := (A → R) → R`. -/
abbrev KProc (R A : Type) : Type := (A → R) → R

/-- Inert mode-$M_s$ suspended thunk $\uparrow^{M_s}_{K^-} A$ (`U (F A)` in `∂CBPV`). -/
structure ThunkK (R A : Type) : Type where
  run : KProc R A

@[expose] def kRet {R A : Type} (a : A) : KProc R A :=
  fun k => k a

@[expose] def kBind {R A B : Type} (m : KProc R A) (f : A → KProc R B) : KProc R B :=
  fun k => m (fun a => f a k)

@[expose] def kCallCC {R A B : Type} (f : (A → KProc R B) → KProc R A) : KProc R A :=
  fun k => f (fun a _ => k a) k

@[expose] def kThrow {R A B : Type} (k : A → R) (a : A) : KProc R B :=
  fun _ => k a

/-- Upshift $\uparrow^{M_s}_{K^-}$ (`thunk`): suspends a mode-$K^-$ computation into an inert $M_s$ value. -/
@[expose] def upMsK {R A : Type} (p : KProc R A) : ValMs (ThunkK R A) :=
  ⟨p⟩

/-- Downshift $\downarrow^{M_s}_{K^-}$ (`force`): resumes a suspended $M_s$ thunk in mode $K^-$. -/
@[expose] def downMsK {R A : Type} (th : ValMs (ThunkK R A)) : KProc R A :=
  th.run

/-- **Pédrot–Tabareau `∂CBPV` Definition 5 (`Compat f t`):**
A function `f : ThunkK R A → KProc R X` and computation `t : KProc R A` are compatible (`f ⊥⊥ t`)
iff `let x := t in f (thunk (return x)) = f (thunk t)`. -/
@[expose] def Compat {R A X : Type} (f : ValMs (ThunkK R A) → KProc R X) (t : KProc R A) : Prop :=
  kBind t (fun x => f (upMsK (kRet x))) = f (upMsK t)

/-- **Pédrot–Tabareau `∂CBPV` Definition 6 (`IsLinearCont f`):**
`f` is linear iff `∀ t, Compat f t`. -/
@[expose] def IsLinearCont {R A X : Type} (f : ValMs (ThunkK R A) → KProc R X) : Prop :=
  ∀ t : KProc R A, Compat f t

/-- **Pédrot–Tabareau `∂CBPV` Definition 7 (`IsThunkable t`):**
An effectful computation `t : KProc R A` is thunkable iff `∀ X f, Compat f t`
(characterizing semantic values safe for dependent substitution without breaking consistency!). -/
@[expose] def IsThunkable {R A : Type} (t : KProc R A) : Prop :=
  ∀ {X : Type} (f : ValMs (ThunkK R A) → KProc R X), Compat f t

/-- Every pure value embedded via `kRet a` satisfies `∂CBPV` `IsThunkable`. -/
theorem kRet_isThunkable {R A : Type} (a : A) : IsThunkable (R := R) (kRet a) := by
  intro X f
  rfl

/-- Closed zero-hypothesis witnesses for `Compat`, `IsLinearCont`, and `IsThunkable` (Gate 4). -/
theorem compat_witness : Compat (R := Bool) (fun th => downMsK th) (kRet true) := rfl

theorem isLinearCont_witness : IsLinearCont (R := Bool) (A := Bool) (fun th => downMsK th) := by
  intro t; rfl

theorem isThunkable_witness : IsThunkable (R := Bool) (kRet true) :=
  kRet_isThunkable true

/-- **Sharpness Witness (`kAbort_not_thunkable`):**
An active abortive control computation `kAbort : KProc Bool Bool := fun _ => false` (modelling
a live `μ`-throw discarding its continuation) is **NOT thunkable**, proving why active $K^-$
computations cannot substitute freely into dependent types without $\uparrow^{M_s}_{K^-}$ suspension! -/
theorem kAbort_not_thunkable : ¬ IsThunkable (R := Bool) (A := Bool) (fun _ => false) := by
  intro hTh
  let f : ValMs (ThunkK Bool Bool) → KProc Bool Bool := fun _ => kRet true
  have hEq : kBind (fun _ => false) (fun x => f (upMsK (kRet x))) = f (upMsK (fun _ => false)) :=
    hTh f
  have hApp := congrFun hEq id
  cases hApp

/-- Mode-$M_s$ dependent $\Sigma$-type indexed strictly over single-conclusion values `ValMs A`. -/
abbrev MsSigma (A : Type) (B : ValMs A → Type) : Type := Sigma B

@[expose] def msPair {A : Type} {B : ValMs A → Type} (a : ValMs A) (b : B a) :
    ValMs (MsSigma A B) :=
  ⟨a, b⟩

@[expose] def msFst {A : Type} {B : ValMs A → Type} (u : ValMs (MsSigma A B)) : ValMs A :=
  u.1

@[expose] def msSnd {A : Type} {B : ValMs A → Type} (u : ValMs (MsSigma A B)) : B (msFst u) :=
  u.2

/-- **`∂CBPV` Synchronized Dependent `dlet` (`dletSync`):**
Evaluates a pure `M_s` value `a : ValMs A` synchronized with dependent computation family
`X : ValMs A → Type`, preserving `Compat` and `IsThunkable`. -/
@[expose] def dletSync {R A : Type} {X : ValMs A → Type}
    (a : ValMs A) (body : (x : ValMs A) → KProc R (X x)) : KProc R (X a) :=
  kBind (kRet a) (fun _ => body a)

theorem dletSync_eq_body {R A : Type} {X : ValMs A → Type}
    (a : ValMs A) (body : (x : ValMs A) → KProc R (X x)) :
    dletSync a body = body a ∧ IsThunkable (R := R) (kRet a) :=
  ⟨rfl, kRet_isThunkable a⟩

/-- Attempted Herbelin backtracking in mode $K^-$ with CBV pair evaluation:
entering $M_s$ solely via `upMsK` yields an inert `ThunkK Bool (MsSigma Bool HerbelinP)`;
forcing it against `fun u => msFst u` executes the inner throw cleanly to `true` (never `false`!). -/
@[expose] def kHerbelinAttempt : ValMs (ThunkK Bool (MsSigma Bool HerbelinP)) :=
  upMsK (kCallCC (fun k =>
    kBind (k (msPair true ())) (fun (e : Empty) => kRet (msPair false e))))

/-- **Herbelin-Freedom via $\uparrow^{M_s}_{K^-}$ Thunk Suspension (`polarized_thunk_model_consistent`):**
The behavioral model of `(L ⇄ K) < M_s` simultaneously achieves:
1. Full classical `KProc` control (`kCallCC`/`kThrow`) with `Empty`-answer consistency (`KProc Empty Empty → False`);
2. Strict `true ≠ false` separation on both `ValMs Bool` and `KProc Bool Bool`;
3. Exact $\uparrow^{M_s}_{K^-} \dashv \downarrow^{M_s}_{K^-}$ thunk suspension roundtrip;
4. Full dependent $\Sigma$-projection soundness in $M_s$ without collapse (`∀ u : MsSigma Bool HerbelinP, msFst u = true`);
5. Strict `∂CBPV` thunkability separation (`IsThunkable (kRet true)` vs `¬ IsThunkable (fun _ => false)`),
   while `kHerbelinAttempt` evaluates harmlessly to `true`. -/
theorem polarized_thunk_model_consistent :
    (kRet (R := Bool) true id ≠ kRet (R := Bool) false id) ∧
    (∀ _ : KProc Empty Empty, False) ∧
    (∀ (R A : Type) (p : KProc R A), downMsK (upMsK p) = p) ∧
    (∀ (u : ValMs (MsSigma Bool HerbelinP)), msFst u = true) ∧
    (downMsK kHerbelinAttempt (fun u => msFst u) = true) ∧
    IsThunkable (R := Bool) (kRet true) ∧
    ¬ IsThunkable (R := Bool) (A := Bool) (fun _ => false) := by
  refine ⟨by decide, (fun p => Empty.elim (p (fun e => e))), (fun _ _ _ => rfl), ?_, rfl,
    kRet_isThunkable true, kAbort_not_thunkable⟩
  intro ⟨b, hb⟩
  cases b with
  | true => rfl
  | false => exact Empty.elim hb

/-! ## 3. Typed `BranchRights` Over Polarized Sequents & `(Φ ; Δ)` (Zero Phantom Indices) -/

/-- A suspended multi-shot snapshot $\uparrow^{M_s}_{K^-} P$ over `Syntax.BranchRights` whose
`heldView` contains zero exclusive leaves (`hasExcl = false`, graded at `FIPGrade.omega`), carrying
explicit sequent typing evidence `PolTermTyped Γ Δ body ⟨p, A⟩` (zero phantom indices!). -/
structure SuspendedSnapshot (Γ Δ : List PolTy) (p : SysDPolarity) (A : PolFormula p) where
  body    : PolTerm
  hTyped  : PolTermTyped Γ Δ body ⟨p, A⟩
  rights  : Syntax.BranchRights
  grade   : FIPGrade
  hNoExcl : hasExcl rights.heldView = false
  hGrade  : grade = .omega

/-- A counterparty subtractive half-cut $A^+ \setminus_{\alpha : B^-} C^+(\hat\alpha)$ backed by
`Syntax.BranchRights` owning an exclusive linear `SoonSlot` in `UmemView` at grade `FIPGrade.linExact`,
carrying load-bearing typing derivations for `posVal : A` and `residualCmd` consuming `A` and
binding `α : B` to produce output channel `C` (zero phantom indices!). -/
structure CounterpartyHalfCut (Γ Δ : List PolTy)
    (A : PolFormula .pos) (B : PolFormula .neg) (C : PolFormula .pos) where
  slotPath    : NibPath
  slotIdx     : Nat
  gen         : Nat
  posVal      : PolVal
  hPosTyped   : PolValTyped Γ (⟨.pos, C⟩ :: Δ) posVal ⟨.pos, A⟩
  residualCmd : PolCmd
  hResTyped   : PolCmdTyped (⟨.pos, A⟩ :: Γ) (⟨.neg, B⟩ :: ⟨.pos, C⟩ :: Δ) residualCmd
  rights      : Syntax.BranchRights
  grade       : FIPGrade
  hSlot       : exclAt slotPath rights.heldView = some (.soonSlot slotIdx gen)
  hGrade      : grade = .linExact

private theorem viewOp_self_none_of_exclAt :
    (v : UmemView) → (p : NibPath) → (k : ExclKind) →
    exclAt p v = some k → viewOp v v = none
  | .hole, p, _, h => by rw [exclAt_hole] at h; cases h
  | .roSensory d, p, _, h => by rw [exclAt_roSensory] at h; cases h
  | .exclLeaf k₀, _, _, _ => exclLeaf_self_disjoint k₀
  | .capNode gb gl bank slots, [], _, h => by cases h
  | .capNode gb gl bank slots, i :: rest, k, h => by
    have hChildNone : viewOp (slots i) (slots i) = none :=
      viewOp_self_none_of_exclAt (slots i) rest k h
    cases hOp : viewOp (.capNode gb gl bank slots) (.capNode gb gl bank slots) with
    | none => rfl
    | some w =>
      obtain ⟨_, _, _, s, hSlots, _⟩ :=
        (viewOp_capNode_eq_some_iff gb gl bank slots gb gl bank slots w).mp hOp
      have hSome := hSlots i
      rw [hChildNone] at hSome
      cases hSome

private theorem hasExcl_true_of_exclAt :
    (v : UmemView) → (p : NibPath) → (k : ExclKind) →
    exclAt p v = some k → hasExcl v = true
  | .hole, p, _, h => by rw [exclAt_hole] at h; cases h
  | .roSensory d, p, _, h => by rw [exclAt_roSensory] at h; cases h
  | .exclLeaf _, _, _, _ => rfl
  | .capNode _ _ _ _, [], _, h => by cases h
  | .capNode gb gl bank slots, i :: rest, k, h => by
    have hChild : hasExcl (slots i) = true := hasExcl_true_of_exclAt (slots i) rest k h
    cases hNode : hasExcl (.capNode gb gl bank slots) with
    | true => rfl
    | false =>
      have hFalse := (hasExcl_capNode_eq_false_iff gb gl bank slots).mp hNode i
      rw [hChild] at hFalse
      cases hFalse

/-- **Multi-Shot Snapshot Duplicability (`snapshot_duplicable_of_pcmCore`):**
Any typed `SuspendedSnapshot` whose `rights.heldView` has `hasExcl = false` satisfies
`pcmCore view = view`, duplicates idempotently via `viewOp view view = some view`, obeys
`SubFIP .omega grade`, and passes `Syntax.canSnapshotMultiShot snap.rights = true`. -/
theorem snapshot_duplicable_of_pcmCore {Γ Δ : List PolTy} {p : SysDPolarity} {A : PolFormula p}
    (snap : SuspendedSnapshot Γ Δ p A) :
    pcmCore snap.rights.heldView = snap.rights.heldView ∧
    viewOp snap.rights.heldView snap.rights.heldView = some snap.rights.heldView ∧
    FIPGrade.SubFIP .omega snap.grade ∧
    Syntax.canSnapshotMultiShot snap.rights = true := by
  have hCore : pcmCore snap.rights.heldView = snap.rights.heldView :=
    (pcmCore_eq_self_iff_no_excl snap.rights.heldView).mpr snap.hNoExcl
  have hOp : viewOp snap.rights.heldView snap.rights.heldView = some snap.rights.heldView := by
    have h := viewOp_self_pcmCore snap.rights.heldView
    rw [hCore] at h
    exact h
  have hSub : FIPGrade.SubFIP .omega snap.grade := by
    rw [snap.hGrade]; decide
  have hCan : Syntax.canSnapshotMultiShot snap.rights = true :=
    (Syntax.branchRights_snapshot_iff_pcmCore snap.rights).mpr hCore
  exact ⟨hCore, hOp, hSub, hCan⟩

/-- **Counterparty Half-Cut Non-Duplicability & Non-Droppability (`halfCut_non_duplicable_non_droppable`):**
Any typed `CounterpartyHalfCut` anchored at an exclusive `.soonSlot` token in `rights.heldView`
at grade `.linExact` refuses spatial aliasing (`viewOp view view = none`), refuses `.omega`
duplication (`¬ SubFIP .omega grade`), refuses `.zero` dropping (`¬ SubFIP .zero grade`), and
fails `Syntax.canSnapshotMultiShot hc.rights = false`. -/
theorem halfCut_non_duplicable_non_droppable {Γ Δ : List PolTy}
    {A : PolFormula .pos} {B : PolFormula .neg} {C : PolFormula .pos}
    (hc : CounterpartyHalfCut Γ Δ A B C) :
    viewOp hc.rights.heldView hc.rights.heldView = none ∧
    ¬ FIPGrade.SubFIP .omega hc.grade ∧
    ¬ FIPGrade.SubFIP .zero hc.grade ∧
    Syntax.canSnapshotMultiShot hc.rights = false := by
  have hOp : viewOp hc.rights.heldView hc.rights.heldView = none :=
    viewOp_self_none_of_exclAt hc.rights.heldView hc.slotPath (.soonSlot hc.slotIdx hc.gen) hc.hSlot
  have hExcl : hasExcl hc.rights.heldView = true :=
    hasExcl_true_of_exclAt hc.rights.heldView hc.slotPath (.soonSlot hc.slotIdx hc.gen) hc.hSlot
  refine ⟨hOp, ?_, ?_, ?_⟩
  · rw [hc.hGrade]; decide
  · rw [hc.hGrade]; decide
  · unfold Syntax.canSnapshotMultiShot
    rw [hExcl]
    rfl

/-- Plug a counterparty coterm `plug : PolCoterm` into a typed `CounterpartyHalfCut`,
forming the subtractive cut `⟨coSubIntro (ofVal hc.posVal) plug | .neg | cCoSub A B hc.residualCmd⟩`
and linearly consuming `.soonSlot hc.slotIdx hc.gen` at `hc.slotPath`. -/
@[expose] def plugHalfCut {Γ Δ : List PolTy}
    {A : PolFormula .pos} {B : PolFormula .neg} {C : PolFormula .pos}
    (hc : CounterpartyHalfCut Γ Δ A B C) (view : UmemView) (plug : PolCoterm) :
    Option (PolCmd × UmemView) :=
  if exclAt hc.slotPath view == some (.soonSlot hc.slotIdx hc.gen) then
    let cmd := PolCmd.cut .neg (.coSubIntro (.ofVal hc.posVal) plug)
      (.ofCoval (.cCoSub A B hc.residualCmd))
    let viewAfter := complementView [hc.slotPath] view
    some (cmd, viewAfter)
  else
    none

private theorem pathSelected_singleton : (p : NibPath) → pathSelected [p] p = true
  | [] => rfl
  | i :: rest => by
    have hStep : stepSupport i [i :: rest] = [rest] := by
      simp [stepSupport]
    simp only [pathSelected, hasRootPath, List.any, List.isEmpty, Bool.false_or, hStep]
    exact pathSelected_singleton rest

/-- **Exact-Once `SoonSlot` Half-Cut Consumption & Typing (`plugHalfCut_consumes_linExact_uniquely`):**
Plugging a well-typed counterparty coterm `plug : B` into `hc` over `hc.rights.heldView`:
1. Succeeds with `(cmd, viewAfter)`;
2. Produces a well-typed command `PolCmdTyped Γ (⟨.pos, C⟩ :: Δ) cmd`;
3. Permanently removes `.soonSlot` at `hc.slotPath` (`exclAt hc.slotPath viewAfter = none`);
4. Rejects every subsequent double-fill replay (`plugHalfCut hc viewAfter plug₂ = none`). -/
theorem plugHalfCut_consumes_linExact_uniquely {Γ Δ : List PolTy}
    {A : PolFormula .pos} {B : PolFormula .neg} {C : PolFormula .pos}
    (hc : CounterpartyHalfCut Γ Δ A B C)
    (plug plug₂ : PolCoterm)
    (hPlugTyped : PolCotermTyped Γ (⟨.pos, C⟩ :: Δ) plug ⟨.neg, B⟩) :
    let cmd := PolCmd.cut .neg (.coSubIntro (.ofVal hc.posVal) plug)
      (.ofCoval (.cCoSub A B hc.residualCmd))
    let viewAfter := complementView [hc.slotPath] hc.rights.heldView
    plugHalfCut hc hc.rights.heldView plug = some (cmd, viewAfter) ∧
    PolCmdTyped Γ (⟨.pos, C⟩ :: Δ) cmd ∧
    exclAt hc.slotPath viewAfter = none ∧
    plugHalfCut hc viewAfter plug₂ = none := by
  intro cmd viewAfter
  have hPlug : plugHalfCut hc hc.rights.heldView plug = some (cmd, viewAfter) := by
    unfold plugHalfCut
    rw [hc.hSlot]
    simp only [beq_self_eq_true, ↓reduceIte, cmd, viewAfter]
  have hCmdTyped : PolCmdTyped Γ (⟨.pos, C⟩ :: Δ) cmd :=
    .cut (.coSubIntro (.ofVal hc.hPosTyped) hPlugTyped) (.ofCoval (.cCoSub hc.hResTyped))
  have hGone : exclAt hc.slotPath viewAfter = none := by
    dsimp only [viewAfter]
    rw [exclAt_complementView, pathSelected_singleton hc.slotPath]
    rfl
  have hReplay : plugHalfCut hc viewAfter plug₂ = none := by
    unfold plugHalfCut
    rw [hGone]
    rfl
  exact ⟨hPlug, hCmdTyped, hGone, hReplay⟩

/-- Concrete closed positive witness inhabiting `CounterpartyHalfCut` over `.soonSlot 3 1`. -/
theorem counterpartyHalfCut_witness :
    let view : UmemView := .exclLeaf (.soonSlot 3 1)
    let hc : CounterpartyHalfCut [] [] .boolP .botN .boolP :=
      { slotPath := []
        slotIdx := 3
        gen := 1
        posVal := .vBool true
        hPosTyped := .vBool true
        residualCmd := .cut .pos (.var 0) (.covar 1)
        hResTyped := .cut (.var rfl) (.covar rfl)
        rights := { allowedArmsMask := 1#64, heldView := view }
        grade := .linExact
        hSlot := rfl
        hGrade := rfl }
    viewOp hc.rights.heldView hc.rights.heldView = none ∧
    Syntax.canSnapshotMultiShot hc.rights = false :=
  ⟨rfl, rfl⟩

/-! ## 4. Harper–Sterling / Theocharis–Brady Unified Phase Lattice Across All 5 Aurora Axes -/

/-- Unified 5-axis Harper–Sterling / Theocharis–Brady phase point coordinating Ghost `G` visibility,
`.zero`-field erasure marker `●` (`keepZeroFields`), Controlled-Unfolding allowlist, `@Hid` witness
visibility, and `calf` behavior retention (refining `Aurora.Core.PhaseEnv`). -/
structure UnifiedPhase where
  keepGhostG     : Bool
  keepZeroFields : Bool
  unfoldSet      : Nat → Bool
  revealHid      : Bool
  keepBehavior   : Bool

/-- Functorial projection from 5-axis `UnifiedPhase` into `Aurora.Core.PhaseEnv`. -/
@[expose] def UnifiedPhase.toCorePhaseEnv (ph : UnifiedPhase) : PhaseEnv where
  era       := ph.keepGhostG || ph.keepZeroFields
  unfoldSet := ph.unfoldSet
  pubView   := !ph.revealHid
  behavOnly := ph.keepBehavior

/-- Public-view covariant projection from `UnifiedPhase` into `Aurora.Core.PhaseEnv` (`pubView = true`). -/
@[expose] def UnifiedPhase.toPublicCorePhaseEnv (ph : UnifiedPhase) : PhaseEnv where
  era       := ph.keepGhostG || ph.keepZeroFields
  unfoldSet := ph.unfoldSet
  pubView   := true
  behavOnly := ph.keepBehavior

/-- Bottom (strictly erased, sealed, public, cost-only) phase. -/
@[expose] def botPhase : UnifiedPhase :=
  { keepGhostG     := false
    keepZeroFields := false
    unfoldSet      := fun _ => false
    revealHid      := false
    keepBehavior   := false }

/-- Top (full ghost, proof-relevant, unfolded, secret-revealing, behavioral) phase. -/
@[expose] def topPhase : UnifiedPhase :=
  { keepGhostG     := true
    keepZeroFields := true
    unfoldSet      := fun _ => true
    revealHid      := true
    keepBehavior   := true }

/-- Runtime behavioral phase (`keepBehavior = true`, ghost/zero/sealed/hid hidden). -/
@[expose] def runtimePhase : UnifiedPhase :=
  { keepGhostG     := false
    keepZeroFields := false
    unfoldSet      := fun _ => false
    revealHid      := false
    keepBehavior   := true }

/-- Greatest lower bound (`p ⊓ q`) in `UnifiedPhase`. -/
@[expose] def meetPhase (p q : UnifiedPhase) : UnifiedPhase :=
  { keepGhostG     := p.keepGhostG && q.keepGhostG
    keepZeroFields := p.keepZeroFields && q.keepZeroFields
    unfoldSet      := fun s => p.unfoldSet s && q.unfoldSet s
    revealHid      := p.revealHid && q.revealHid
    keepBehavior   := p.keepBehavior && q.keepBehavior }

/-- Least upper bound (`p ⊔ q`) in `UnifiedPhase`. -/
@[expose] def joinPhase (p q : UnifiedPhase) : UnifiedPhase :=
  { keepGhostG     := p.keepGhostG || q.keepGhostG
    keepZeroFields := p.keepZeroFields || q.keepZeroFields
    unfoldSet      := fun s => p.unfoldSet s || q.unfoldSet s
    revealHid      := p.revealHid || q.revealHid
    keepBehavior   := p.keepBehavior || q.keepBehavior }

/-- Pointwise information-visibility partial order `PhaseLe p q` (`p ≤ q`). -/
@[expose] def PhaseLe (p q : UnifiedPhase) : Prop :=
  (p.keepGhostG = true → q.keepGhostG = true) ∧
  (p.keepZeroFields = true → q.keepZeroFields = true) ∧
  (∀ s : Nat, p.unfoldSet s = true → q.unfoldSet s = true) ∧
  (p.revealHid = true → q.revealHid = true) ∧
  (p.keepBehavior = true → q.keepBehavior = true)

/-- Closed zero-hypothesis witness establishing `PhaseLe botPhase topPhase` (Gate 4). -/
theorem phaseLe_bot_top_witness : PhaseLe botPhase topPhase :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
   (fun h => by cases h), (fun h => by cases h)⟩

theorem phaseLe_refl (p : UnifiedPhase) : PhaseLe p p :=
  ⟨fun h => h, fun h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem phaseLe_trans {p q r : UnifiedPhase} (hpq : PhaseLe p q) (hqr : PhaseLe q r) :
    PhaseLe p r :=
  ⟨fun h => hqr.1 (hpq.1 h),
   fun h => hqr.2.1 (hpq.2.1 h),
   fun s h => hqr.2.2.1 s (hpq.2.2.1 s h),
   fun h => hqr.2.2.2.1 (hpq.2.2.2.1 h),
   fun h => hqr.2.2.2.2 (hpq.2.2.2.2 h)⟩

theorem phaseLe_bot (p : UnifiedPhase) : PhaseLe botPhase p :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
   (fun h => by cases h), (fun h => by cases h)⟩

theorem phaseLe_top (p : UnifiedPhase) : PhaseLe p topPhase :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem phaseMeet_comm (p q : UnifiedPhase) : meetPhase p q = meetPhase q p := by
  cases p; cases q
  simp only [meetPhase, Bool.and_comm]

theorem phaseMeet_idem (p : UnifiedPhase) : meetPhase p p = p := by
  cases p
  simp only [meetPhase, Bool.and_self]

theorem phaseJoin_comm (p q : UnifiedPhase) : joinPhase p q = joinPhase q p := by
  cases p; cases q
  simp only [joinPhase, Bool.or_comm]

theorem phaseJoin_idem (p : UnifiedPhase) : joinPhase p p = p := by
  cases p
  simp only [joinPhase, Bool.or_self]

private theorem bool_and_or_absorb (a b : Bool) : (a && (a || b)) = a := by
  cases a <;> cases b <;> rfl

private theorem bool_or_and_absorb (a b : Bool) : (a || (a && b)) = a := by
  cases a <;> cases b <;> rfl

theorem phase_absorption (p q : UnifiedPhase) :
    meetPhase p (joinPhase p q) = p ∧ joinPhase p (meetPhase p q) = p := by
  cases p; cases q
  exact ⟨by simp only [meetPhase, joinPhase, bool_and_or_absorb],
         by simp only [meetPhase, joinPhase, bool_or_and_absorb]⟩

/-- **Covariant Homomorphism into `Aurora.Core.PhaseEnv.Entails` & `PhaseProp`:**
1. `botPhase.toCorePhaseEnv = PhaseEnv.runtime` and `runtimePhase.toCorePhaseEnv = PhaseEnv.behavior`;
2. `toPublicCorePhaseEnv` is unconditionally covariant: `PhaseLe p q → PhaseEnv.Entails q.toPublicCorePhaseEnv p.toPublicCorePhaseEnv`
   (preserving every positive `PhaseProp` via `PhaseProp.holds_mono`);
3. On any secrecy-preserving refinement (`p.revealHid = q.revealHid`), `toCorePhaseEnv` itself is
   covariant into `PhaseEnv.Entails`. -/
theorem unifiedPhase_toCorePhaseEnv_homomorphism {p q : UnifiedPhase} (hle : PhaseLe p q) :
    botPhase.toCorePhaseEnv = PhaseEnv.runtime ∧
    runtimePhase.toCorePhaseEnv = PhaseEnv.behavior ∧
    PhaseEnv.Entails q.toPublicCorePhaseEnv p.toPublicCorePhaseEnv ∧
    (∀ φ : PhaseProp, φ.holds p.toPublicCorePhaseEnv = true →
      φ.holds q.toPublicCorePhaseEnv = true) ∧
    (p.revealHid = q.revealHid → PhaseEnv.Entails q.toCorePhaseEnv p.toCorePhaseEnv) := by
  have hEra : (p.keepGhostG || p.keepZeroFields) = true → (q.keepGhostG || q.keepZeroFields) = true := by
    intro h
    simp only [Bool.or_eq_true] at h ⊢
    cases h with
    | inl hG => exact Or.inl (hle.1 hG)
    | inr hZ => exact Or.inr (hle.2.1 hZ)
  have hPubEnt : PhaseEnv.Entails q.toPublicCorePhaseEnv p.toPublicCorePhaseEnv :=
    ⟨hEra, hle.2.2.1, (fun _ => rfl), hle.2.2.2.2⟩
  refine ⟨rfl, rfl, hPubEnt, fun φ h => PhaseProp.holds_mono hPubEnt φ h, ?_⟩
  intro hRev
  exact ⟨hEra, hle.2.2.1, (fun h => by simp only [UnifiedPhase.toCorePhaseEnv, ← hRev] at h ⊢; exact h),
    hle.2.2.2.2⟩

/-! ### Theocharis–Brady (`2605.00655` Fig. 1) Synthetic Phase Proposition `●` & Modal Erasure -/

/-- Synthetic erased-phase modality `ErasedModal P A` (`Tm⁰ A ≃ (● → Tm^ω A)` from Theocharis–Brady
2026 Fig. 1), parameterized by a synthetic phase proposition `P` (`∀ x y : P, x = y`). -/
structure ErasedModal (P A : Type) : Type where
  unmark : P → A

/-- `●`-introduction (`mark` / `●p. a`). -/
@[expose] def mark {P A : Type} (f : P → A) : ErasedModal P A := ⟨f⟩

/-- Lift any runtime value `a : A` into the erased modality (`a ↦ ●_. a`). -/
@[expose] def liftErased {P A : Type} (a : A) : ErasedModal P A := mark (fun _ => a)

/-- **Theocharis–Brady Fig. 1 Modal Isomorphism & Theorem 14 Runtime Noninterference:**
1. `(mark, unmark)` is a strict βη isomorphism `(P → A) ≃ ErasedModal P A`;
2. Under compile-time phase `P = Unit` (`● ∈ Γ`), `ErasedModal Unit A ≃ A` (erased terms collapse
   losslessly to runtime terms);
3. Under runtime phase `P = Empty` (`● ∉ Γ`), ANY two erased witnesses `e₁, e₂ : ErasedModal Empty A`
   are strictly equal (`e₁ = e₂`), so every runtime function `f : ErasedModal Empty A → B` is
   invariant under arbitrary erased data (Theorem 14 independence of runtime from erased data!). -/
theorem theocharis_brady_erased_phase_modality {A B : Type} :
    (∀ (P : Type) (f : P → A), (mark f).unmark = f) ∧
    (∀ (P : Type) (e : ErasedModal P A), mark e.unmark = e) ∧
    (∀ (a : A), (liftErased (P := Unit) a).unmark () = a) ∧
    (∀ (e : ErasedModal Unit A), liftErased (e.unmark ()) = e) ∧
    (∀ (e₁ e₂ : ErasedModal Empty A) (f : ErasedModal Empty A → B),
      e₁ = e₂ ∧ f e₁ = f e₂) := by
  refine ⟨fun _ _ => rfl, fun _ ⟨_⟩ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro ⟨g⟩
    change ErasedModal.mk (fun _ => g ()) = ErasedModal.mk g
    congr 1; funext ⟨⟩
  · intro ⟨g₁⟩ ⟨g₂⟩ f
    have hEq : ErasedModal.mk g₁ = ErasedModal.mk g₂ := by
      congr 1; funext p; exact Empty.elim p
    exact ⟨hEq, congrArg f hEq⟩

/-! ### Axis 1: Ghost `G` Isolation (`projectModeFlow` + `AuroraMode.ghost_no_downward_flow`) -/

/-- Functorial mode-flow projection across `UnifiedPhase`:
when `ph.keepGhostG = false`, enforces `AuroraMode.CanFlowRuntime src dst` (blocking all
downward flows from Ghost mode `G` into `L`, `K`, or `M0`); when `ph.keepGhostG = true`,
ghost proof obligations are visible across modes. -/
@[expose] def projectModeFlow (ph : UnifiedPhase) (src dst : AuroraMode) : Bool :=
  if ph.keepGhostG then true else AuroraMode.CanFlowRuntime src dst

theorem projectModeFlow_monotone {p q : UnifiedPhase} (hle : PhaseLe p q)
    (src dst : AuroraMode) (h : projectModeFlow p src dst = true) :
    projectModeFlow q src dst = true := by
  unfold projectModeFlow at h ⊢
  cases hp : p.keepGhostG with
  | true =>
    have hq : q.keepGhostG = true := hle.1 hp
    simp only [hq, ↓reduceIte]
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hq : q.keepGhostG with
    | true => rfl
    | false => exact h

/-- **Axis 1 — Ghost `G` Isolation Under Runtime Phase Restriction:**
For any phase with `ph.keepGhostG = false`, no downward flow exits Ghost mode `.G` to any
executable mode `m ≠ .G`, and transitive chains from `.G` stay trapped in `.G`. -/
theorem phase_ghost_isolation (ph : UnifiedPhase) (hNoGhost : ph.keepGhostG = false) :
    (∀ m : AuroraMode, m ≠ .G → projectModeFlow ph .G m = false) ∧
    (∀ m n : AuroraMode, projectModeFlow ph .G m = true → projectModeFlow ph m n = true → n = .G) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    unfold projectModeFlow
    simp only [hNoGhost, Bool.false_eq_true, ↓reduceIte]
    exact AuroraMode.ghost_no_downward_flow m hm
  · intro m n h1 h2
    unfold projectModeFlow at h1 h2
    simp only [hNoGhost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact AuroraMode.ghost_isolated_transitively h1 h2

/-! ### Axis 2: `.zero` Runtime Erasure Preserving `Type`-Valued `CaTT` / `Rewrite3` Proof Relevance -/

/-- Empty 0-word physical base branch (`GIBranch.branchWords = 0`). -/
@[expose] def zeroWordBaseBranch : GIBranch Unit PUnit :=
  .done (fun _ => ())

/-- Ornamented branch carrying a proof-relevant `Type`-valued `Polygraph.Rewrite3` 3-cell at
grade `FIPGrade.zero` (`GIBranch.branchWords = 0`). -/
@[expose] def zeroWordRewrite3Branch : GIBranch Unit PUnit :=
  .field .zero (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec) (.done (fun _ => ()))

/-- Zero-cost `Orn₀` erasing the `.zero`-graded `Rewrite3` 3-cell directly to the 0-word base branch. -/
@[expose] def zeroWordRewrite3Orn0 :
    Orn₀ (fun u : Unit => u) (fun γ : PUnit => γ) zeroWordRewrite3Branch zeroWordBaseBranch :=
  .insert (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec) (.done (fun _ => rfl))

/-- Phase restriction on `.zero`-ornamented `Type`-valued 3-cell layers:
- under `ph.keepZeroFields = true`, retains the `Type`-valued 3-cell witness alongside its word trace;
- under `ph.keepZeroFields = false`, forgets the `.zero`-graded 3-cell via `Orn₀.forget`,
  erasing to the exact 0-word physical runtime representation `[]`. -/
@[expose] def projectZeroRewrite3 (ph : UnifiedPhase)
    (l : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit) :
    Option (Rewrite3 swapDiagramSpec swapDiagramSpec) ×
    List (GIBranch.RWord (fun _ : Unit => Unit)) :=
  if ph.keepZeroFields then
    (some l.1, GIBranch.words zeroWordRewrite3Branch PUnit.unit l)
  else
    (none, GIBranch.words zeroWordBaseBranch PUnit.unit
      (Orn₀.forget (fun _ => Unit) zeroWordRewrite3Orn0 PUnit.unit l))

/-- **Axis 2 — `.zero` Runtime Erasure Preserving `Type`-Valued 3-Cell Proof Relevance
(`phase_zero_erasure_preserves_type_3cell_relevance`):**
1. Exhibits two explicitly distinct `Type`-valued 3-cells `r₁, r₂ : Rewrite3 swapDiagramSpec swapDiagramSpec`
   with provably distinct witness transformers (`r₁.pushWit (true, false) ≠ r₂.pushWit (true, false)`,
   hence `r₁ ≠ r₂` in `Type` — zero `Prop` subsingleton collapse!);
2. In any phase with `ph.keepZeroFields = true`, `projectZeroRewrite3` distinguishes them;
3. In any runtime phase with `ph.keepZeroFields = false`, BOTH erase via `Orn₀.words_forget`
   and `Polygraph.rewrite3_orn0_zero_runtime_words` to the exact same `0`-word physical runtime
   representation `(none, [])` (with `GIBranch.branchWords zeroWordRewrite3Branch = 0`)! -/
theorem phase_zero_erasure_preserves_type_3cell_relevance :
    let r₁ : Rewrite3 swapDiagramSpec swapDiagramSpec := idSwapRewrite3 4
    let r₂ : Rewrite3 swapDiagramSpec swapDiagramSpec := flipSwapRewrite3 4
    let l₁ : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit := ⟨r₁, PUnit.unit⟩
    let l₂ : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit := ⟨r₂, PUnit.unit⟩
    r₁.pushWit (true, false) ≠ r₂.pushWit (true, false) ∧
    r₁ ≠ r₂ ∧
    GIBranch.branchWords zeroWordRewrite3Branch = 0 ∧
    GIBranch.branchWords rewrite3GhostBranch = GIBranch.branchWords basePayloadBranch ∧
    (∀ ph : UnifiedPhase, ph.keepZeroFields = true →
      projectZeroRewrite3 ph l₁ ≠ projectZeroRewrite3 ph l₂) ∧
    (∀ ph : UnifiedPhase, ph.keepZeroFields = false →
      projectZeroRewrite3 ph l₁ = projectZeroRewrite3 ph l₂ ∧
      projectZeroRewrite3 ph l₁ = (none, [])) := by
  intro r₁ r₂ l₁ l₂
  have hPushNe : r₁.pushWit (true, false) ≠ r₂.pushWit (true, false) := by decide
  have hNe : r₁ ≠ r₂ := by
    intro hEq
    exact hPushNe (congrFun (congrArg Rewrite3.pushWit hEq) (true, false))
  refine ⟨hPushNe, hNe, Orn₀.branchWords_eq zeroWordRewrite3Orn0,
    rewrite3_orn0_zero_runtime_words.1, ?_, ?_⟩
  · intro ph hKeep hProjEq
    unfold projectZeroRewrite3 at hProjEq
    simp only [hKeep, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hProjEq
    exact hNe hProjEq.1
  · intro ph hErase
    unfold projectZeroRewrite3
    simp only [hErase, Bool.false_eq_true, ↓reduceIte,
      Orn₀.words_forget (fun _ => Unit) zeroWordRewrite3Orn0 PUnit.unit]
    exact ⟨rfl, rfl⟩

/-! ### Axis 3: Controlled Unfolding (`sealSym`) Across `UnifiedPhase` -/

/-- Evaluate an `ABT` term under the Controlled-Unfolding allowlist carried by `ph : UnifiedPhase`. -/
@[expose] def evalABTInPhase (ph : UnifiedPhase) (E : GlobalEnv) (fuel : Nat) (t : ABT) : ABT :=
  evalControlled E ph.unfoldSet fuel t

/-- **Axis 3 — Controlled Unfolding Monotonicity & `sealSym == false` Phase Invariance:**
1. Along `PhaseLe p q`, every sealed symbol unlocked in `p` remains unlocked in `q`;
2. Whenever `(summaryOf t).sealSym = false`, `evalABTInPhase` is completely invariant across ALL
   phases `p q : UnifiedPhase` (lifting `ABT.phase_invariant_of_no_sealSym`). -/
theorem phase_controlled_unfolding_sound
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (p q : UnifiedPhase) (fuel : Nat) :
    (PhaseLe p q → ∀ sym : SymRef, sym.isSealed = true → p.unfoldSet sym.id = true →
      q.unfoldSet sym.id = true) ∧
    (∀ t : ABT, (summaryOf t).sealSym = false →
      evalABTInPhase p E fuel t = evalABTInPhase q E fuel t) := by
  refine ⟨fun hle sym _ hOpen => hle.2.2.1 sym.id hOpen, ?_⟩
  intro t hNoSeal
  exact phase_invariant_of_no_sealSym E hEnv p.unfoldSet q.unfoldSet fuel t hNoSeal

/-! ### Axis 4: Secrecy (`@Hid` / `@Pub`) Relational Noninterference & Public Transcript Preservation -/

/-- Reuse `Syntax.PhiPubEq` directly (zero parallel twin predicate). -/
abbrev PhiEnvPubEq := @Syntax.PhiPubEq

/-- Reuse `Syntax.DeltaPubEq` directly (zero parallel twin predicate). -/
abbrev DeltaEnvPubEq := @Syntax.DeltaPubEq

/-- Closed zero-hypothesis witness for `PhiEnvPubEq` (`Syntax.PhiPubEq`) with distinct `.hid` secrets (Gate 4). -/
theorem phiEnvPubEq_witness :
    PhiEnvPubEq (Sig := stdAlgSig) (Φ := [(.word 64, .pub), (.word 64, .hid)])
      (.cons 7#64 (.cons 1#64 .nil))
      (.cons 7#64 (.cons 2#64 .nil)) :=
  ⟨rfl, trivial⟩

/-- Closed zero-hypothesis witness for `DeltaEnvPubEq` (`Syntax.DeltaPubEq`) with distinct `.hid` secrets (Gate 4). -/
theorem deltaEnvPubEq_witness :
    DeltaEnvPubEq (Sig := stdAlgSig)
      (Δ := [⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .hid⟩])
      (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega 7#64)
        (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .hid) .omega 1#64) .nil))
      (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega 7#64)
        (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .hid) .omega 2#64) .nil)) :=
  ⟨rfl, trivial⟩

private theorem splitDeltaEnv_pubEq {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} →
    (sp : SplitCtx Δ₁ Δ₂ Δ) → (δ₁ δ₂ : DeltaEnv Δ) →
    DeltaEnvPubEq δ₁ δ₂ →
    DeltaEnvPubEq (splitDeltaEnv sp δ₁).1 (splitDeltaEnv sp δ₂).1 ∧
    DeltaEnvPubEq (splitDeltaEnv sp δ₁).2 (splitDeltaEnv sp δ₂).2
  | _, _, _, .nil, .nil, .nil, _ => ⟨trivial, trivial⟩
  | _, _, _, .cons (sec := .pub) _ _ rest, .cons v₁ r₁, .cons v₂ r₂, hδ => by
    obtain ⟨hV, hR⟩ := hδ
    subst hV
    obtain ⟨hL, hM⟩ := splitDeltaEnv_pubEq rest r₁ r₂ hR
    exact ⟨⟨rfl, hL⟩, ⟨rfl, hM⟩⟩
  | _, _, _, .cons (sec := .hid) _ _ rest, .cons _ r₁, .cons _ r₂, hR =>
    splitDeltaEnv_pubEq rest r₁ r₂ hR

/-- **Expression-Level `@Pub` Phase Noninterference (`expr_pub_phase_noninterference`):**
For any `.pub`-labeled expression `e : Expr Sig Φ Δ ty .pub`, arbitrary perturbations of `.hid`
witnesses in `Φ` or `Δ` leave `evalExpr` strictly invariant. -/
theorem expr_pub_phase_noninterference {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {ty : Ty Sig}
    (e : Expr Sig Φ Δ ty .pub)
    (φ₁ φ₂ : PhiEnv Φ) (hφ : PhiEnvPubEq φ₁ φ₂)
    (δ₁ δ₂ : DeltaEnv Δ) (hδ : DeltaEnvPubEq δ₁ δ₂) :
    evalExpr φ₁ δ₁ e = evalExpr φ₂ δ₂ e :=
  secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ

/-- Multi-step pure DOIT-safe fragment of `Syntax.Term` indexed by `pubTranscript : Bool`:
- when `pubTranscript = true`, every `.shiftCommit` commits a `.pub` value (guaranteeing **strict
  byte-identical `st.transcript` AND identical `MachineState` AND identical `StepObs`**!);
- when `pubTranscript = false`, also permits `.hid` blinded `.shiftCommit`s (whose public
  transcript hiding is governed by the OTP pad-shift bijection `shiftCommit_hid_transcript_hiding`). -/
inductive PurePubTerm {Sig : AlgSig} :
    Bool → {Φ : List (Ty Sig × SecrecyLabel)} → {Δ : List (BindEntry Sig)} →
    {pIn pOut : Nat} → {ty : Ty Sig} →
    Term Sig Φ Δ pIn pOut ty .pub → Prop where
  | ret {b Φ Δ pIn pOut ty} (hPhase : pIn ≤ pOut) (e : Expr Sig Φ Δ ty .pub) :
      PurePubTerm b (.ret hPhase e)
  | letNeed {b Φ Δ₁ Δ₂ Δ pIn pOut a c secA}
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Expr Sig Φ Δ₁ a secA)
      {body : Term Sig Φ (⟨a, g, secA⟩ :: Δ₂) pIn pOut c .pub}
      (hBody : PurePubTerm b body) :
      PurePubTerm b (.letNeed g hg sp rhs body)
  | letPhi {b Φ Δ₁ Δ₂ Δ pIn pMid pOut a c}
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      {rhs : Term Sig Φ Δ₁ pIn pMid a .pub}
      {body : Term Sig ((a, .pub) :: Φ) Δ₂ pMid pOut c .pub}
      (hRhs : PurePubTerm b rhs) (hBody : PurePubTerm b body) :
      PurePubTerm b (.letPhi sp rhs body)
  | letPair {b Φ Δ₁ Δ₂ Δ pIn pOut a₁ a₂ c secP}
      (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .bot) (hg₂ : g₂ ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (scrut : Expr Sig Φ Δ₁ (.prod a₁ a₂) secP)
      {body : Term Sig Φ (⟨a₁, g₁, secP⟩ :: ⟨a₂, g₂, secP⟩ :: Δ₂) pIn pOut c .pub}
      (hBody : PurePubTerm b body) :
      PurePubTerm b (.letPair g₁ g₂ hg₁ hg₂ sp scrut body)
  | shiftCommitPub {b Φ Δ₁ Δ₂ Δ pIn pOut a c}
      (holder : CommitHolder) (tagWord : UInt64)
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Expr Sig Φ Δ₁ a .pub)
      {body : Term Sig Φ (⟨.downPos a, g, .pub⟩ :: Δ₂) pIn pOut c .pub}
      (hBody : PurePubTerm b body) :
      PurePubTerm b (.shiftCommit holder tagWord g hg sp rhs body)
  | shiftCommitHid {Φ Δ₁ Δ₂ Δ pIn pOut a c}
      (holder : CommitHolder) (tagWord : UInt64)
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Expr Sig Φ Δ₁ a .hid)
      {body : Term Sig Φ (⟨.downPos a, g, .hid⟩ :: Δ₂) pIn pOut c .pub}
      (hBody : PurePubTerm false body) :
      PurePubTerm false (.shiftCommit holder tagWord g hg sp rhs body)
  | gammaMux {b Φ Δ₁ Δ₂ Δ pIn pOut c}
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (cond : Expr Sig Φ Δ₁ .bool .pub)
      {thenBr elseBr : Term Sig Φ Δ₂ pIn pOut c .pub}
      (hThen : PurePubTerm b thenBr) (hElse : PurePubTerm b elseBr) :
      PurePubTerm b (.gammaMux sp cond thenBr elseBr)

/-- Closed zero-hypothesis witness for `PurePubTerm true` on a multi-step `.letNeed` + `.shiftCommit` + `.ret` chain (Gate 4). -/
theorem purePubTerm_witness :
    PurePubTerm (Sig := stdAlgSig) true
      (Term.letNeed (Φ := []) (Δ₁ := []) (Δ₂ := []) (Δ := []) (pIn := 0) (pOut := 0)
        (a := .word 64) (b := .word 64) (secA := .hid) (sec := .pub)
        .omega ⟨by decide, by decide⟩ .nil (.litWord 99#64 .nil)
        (.shiftCommit .localProver 1 .omega ⟨by decide, by decide⟩
          (.cons (g₁ := .zero) (g₂ := .zero) (g := .omega) (by decide) (by decide) .nil)
          (.litWord 7#64 (.cons rfl .nil))
          (.ret (Nat.le_refl 0) (.litWord 7#64 (.cons rfl (.cons rfl .nil)))))) :=
  .letNeed .omega ⟨by decide, by decide⟩ .nil (.litWord 99#64 .nil)
    (.shiftCommitPub .localProver 1 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .zero) (g := .omega) (by decide) (by decide) .nil)
      (.litWord 7#64 (.cons rfl .nil))
      (.ret (Nat.le_refl 0) (.litWord 7#64 (.cons rfl (.cons rfl .nil)))))

/-- **Multi-Step `(Φ ; Δ)` Term Noninterference With Public Transcript Preservation (`pureTerm_pub_phase_noninterference`):**
For any multi-step `PurePubTerm pubTx t` chain over `.ret`, `.letNeed`, `.letPhi`, `.letPair`,
`.shiftCommit`, and `.gammaMux`, varying `.hid` witnesses in `Φ` and `Δ` yields:
1. Identical `.pub` return values `v₁ = v₂` (never trapping) and `isDoitSafe = true`;
2. Whenever `pubTx = true` and `st₁ = st₂`, **identical post-state `s₁' = s₂'` (hence byte-identical
   public `s₁'.transcript = s₂'.transcript`!) and identical `StepObs` (`obs₁ = obs₂`)**! -/
theorem pureTerm_pub_phase_noninterference {Sig : AlgSig}
    {pubTx : Bool}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig}
    {t : Term Sig Φ Δ pIn pOut ty .pub}
    (ht : PurePubTerm pubTx t) :
    ∀ (φ₁ φ₂ : PhiEnv Φ), PhiEnvPubEq φ₁ φ₂ →
    ∀ (δ₁ δ₂ : DeltaEnv Δ), DeltaEnvPubEq δ₁ δ₂ →
    ∀ (st₁ st₂ : MachineState),
      (∃ v : ty.denote, ∃ s₁' s₂' : MachineState,
        (evalSem φ₁ δ₁ st₁ t).1 = .ok v s₁' ∧
        (evalSem φ₂ δ₂ st₂ t).1 = .ok v s₂' ∧
        (pubTx = true → st₁ = st₂ → s₁' = s₂' ∧ s₁'.transcript = s₂'.transcript)) ∧
      (evalSem φ₁ δ₁ st₁ t).2.isDoitSafe = true ∧
      (evalSem φ₂ δ₂ st₂ t).2.isDoitSafe = true ∧
      (pubTx = true → st₁ = st₂ → (evalSem φ₁ δ₁ st₁ t).2 = (evalSem φ₂ δ₂ st₂ t).2) := by
  induction ht with
  | ret hPhase e =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    have hVal : evalExpr φ₁ δ₁ e = evalExpr φ₂ δ₂ e :=
      expr_pub_phase_noninterference e φ₁ φ₂ hφ δ₁ δ₂ hδ
    simp only [evalSem, hVal, StepObs.isDoitSafe, StepObs.empty]
    exact ⟨⟨evalExpr φ₂ δ₂ e, st₁, st₂, rfl, rfl, fun _ hSt => ⟨hSt, congrArg MachineState.transcript hSt⟩⟩,
      rfl, rfl, fun _ _ => rfl⟩
  | letNeed (secA := secA) g hg sp rhs hBody ih =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨hD1, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    have hExt : DeltaEnvPubEq
        (.cons (mkEntryVal (sec := secA) g (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)) (splitDeltaEnv sp δ₁).2)
        (.cons (mkEntryVal (sec := secA) g (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)) (splitDeltaEnv sp δ₂).2) := by
      cases secA with
      | pub =>
        have hEq := expr_pub_phase_noninterference rhs φ₁ φ₂ hφ _ _ hD1
        exact ⟨congrArg (mkEntryVal g) hEq, hD2⟩
      | hid =>
        exact hD2
    exact ih φ₁ φ₂ hφ _ _ hExt st₁ st₂
  | letPhi sp hRhs hBody ihRhs ihBody =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨hD1, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    obtain ⟨⟨vRhs, sMid₁, sMid₂, hOut1, hOut2, hMidEq⟩, hDoit1, hDoit2, hObsRhs⟩ :=
      ihRhs φ₁ φ₂ hφ _ _ hD1 st₁ st₂
    have hPhiExt : PhiEnvPubEq (PhiEnv.cons (sec := .pub) vRhs φ₁) (PhiEnv.cons (sec := .pub) vRhs φ₂) :=
      ⟨rfl, hφ⟩
    obtain ⟨⟨vBody, sEnd₁, sEnd₂, hBOut1, hBOut2, hEndEq⟩, hBDoit1, hBDoit2, hObsBody⟩ :=
      ihBody _ _ hPhiExt _ _ hD2 sMid₁ sMid₂
    simp only [evalSem]
    rw [hOut1, hOut2]
    dsimp only
    rw [hBOut1, hBOut2]
    refine ⟨⟨vBody, sEnd₁, sEnd₂, rfl, rfl, fun hPub hSt => hEndEq hPub (hMidEq hPub hSt).1⟩, ?_, ?_, ?_⟩
    · unfold StepObs.isDoitSafe StepObs.append at hDoit1 hBDoit1 ⊢
      simp only [Bool.not_eq_true'] at hDoit1 hBDoit1 ⊢
      rw [hDoit1, hBDoit1]; rfl
    · unfold StepObs.isDoitSafe StepObs.append at hDoit2 hBDoit2 ⊢
      simp only [Bool.not_eq_true'] at hDoit2 hBDoit2 ⊢
      rw [hDoit2, hBDoit2]; rfl
    · intro hPub hSt
      have hMid := (hMidEq hPub hSt).1
      rw [hObsRhs hPub hSt, hObsBody hPub hMid]
  | letPair (secP := secP) g₁ g₂ hg₁ hg₂ sp scrut hBody ih =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨hD1, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    have hExt : DeltaEnvPubEq
        (.cons (mkEntryVal (sec := secP) g₁ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 scrut).1)
          (.cons (mkEntryVal (sec := secP) g₂ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 scrut).2)
            (splitDeltaEnv sp δ₁).2))
        (.cons (mkEntryVal (sec := secP) g₁ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 scrut).1)
          (.cons (mkEntryVal (sec := secP) g₂ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 scrut).2)
            (splitDeltaEnv sp δ₂).2)) := by
      cases secP with
      | pub =>
        have hEq := expr_pub_phase_noninterference scrut φ₁ φ₂ hφ _ _ hD1
        exact ⟨congrArg (fun p => mkEntryVal g₁ p.1) hEq,
               congrArg (fun p => mkEntryVal g₂ p.2) hEq, hD2⟩
      | hid =>
        exact hD2
    exact ih φ₁ φ₂ hφ _ _ hExt st₁ st₂
  | shiftCommitPub (pIn := pIn) holder tagWord g hg sp rhs hBody ih =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨hD1, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    have hRhsEq : evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs =
                  evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs :=
      expr_pub_phase_noninterference rhs φ₁ φ₂ hφ _ _ hD1
    let cell₁ : CommittedCell _ := { val := evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs, phase := pIn }
    let cell₂ : CommittedCell _ := { val := evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs, phase := pIn }
    have hCellEq : cell₁ = cell₂ := by simp only [cell₁, cell₂, hRhsEq]
    have hExt : DeltaEnvPubEq
        (.cons (mkEntryVal (ty := .downPos _) (sec := .pub) g cell₁) (splitDeltaEnv sp δ₁).2)
        (.cons (mkEntryVal (ty := .downPos _) (sec := .pub) g cell₂) (splitDeltaEnv sp δ₂).2) :=
      ⟨congrArg (mkEntryVal g) hCellEq, hD2⟩
    dsimp only [evalSem]
    obtain ⟨⟨vBody, sEnd₁, sEnd₂, hBOut1, hBOut2, hEndEq⟩, hBDoit1, hBDoit2, hObsBody⟩ :=
      ih φ₁ φ₂ hφ _ _ hExt _ _
    have hStStep : st₁ = st₂ →
        (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
          { st₁ with transcript := st₁.transcript ++ (tagWord :: UInt64.ofNat pIn :: _ :: _) }
         else st₁) = st₁ → True := fun _ _ => trivial
    refine ⟨⟨vBody, sEnd₁, sEnd₂, hBOut1, hBOut2, ?_⟩, ?_, ?_, ?_⟩
    · intro hPub hSt
      subst hSt
      have hNextEq :
          (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
            { st₁ with transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)) (st₁.padTape st₁.blindNonce)) }
          else
            { st₁ with
              transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)) (st₁.padTape st₁.blindNonce)),
              blindNonce := st₁.blindNonce + 1 }) =
          (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
            { st₁ with transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)) (st₁.padTape st₁.blindNonce)) }
          else
            { st₁ with
              transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)) (st₁.padTape st₁.blindNonce)),
              blindNonce := st₁.blindNonce + 1 }) := by
        rw [hRhsEq]
      exact hEndEq hPub hNextEq
    · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hBDoit1 ⊢
      simpa using hBDoit1
    · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hBDoit2 ⊢
      simpa using hBDoit2
    · intro hPub hSt
      subst hSt
      have hNextEq :
          (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
            { st₁ with transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)) (st₁.padTape st₁.blindNonce)) }
          else
            { st₁ with
              transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs)) (st₁.padTape st₁.blindNonce)),
              blindNonce := st₁.blindNonce + 1 }) =
          (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
            { st₁ with transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)) (st₁.padTape st₁.blindNonce)) }
          else
            { st₁ with
              transcript := st₁.transcript ++
                (if (SecrecyLabel.pub == .pub && holder == .localProver) = true then
                  tagWord :: UInt64.ofNat pIn :: Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)
                else
                  st₁.blindCommit tagWord pIn holder
                    (Ty.encodeWords _ (evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs)) (st₁.padTape st₁.blindNonce)),
              blindNonce := st₁.blindNonce + 1 }) := by
        rw [hRhsEq]
      have hObsB := hObsBody hPub hNextEq
      rw [hObsB, hRhsEq]
  | shiftCommitHid (pIn := pIn) holder tagWord g hg sp rhs hBody ih =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨_, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    let cell₁ : CommittedCell _ := { val := evalExpr φ₁ (splitDeltaEnv sp δ₁).1 rhs, phase := pIn }
    let cell₂ : CommittedCell _ := { val := evalExpr φ₂ (splitDeltaEnv sp δ₂).1 rhs, phase := pIn }
    have hExt : DeltaEnvPubEq
        (.cons (mkEntryVal (ty := .downPos _) (sec := .hid) g cell₁) (splitDeltaEnv sp δ₁).2)
        (.cons (mkEntryVal (ty := .downPos _) (sec := .hid) g cell₂) (splitDeltaEnv sp δ₂).2) := hD2
    dsimp only [evalSem]
    obtain ⟨⟨vBody, sEnd₁, sEnd₂, hBOut1, hBOut2, _⟩, hBDoit1, hBDoit2, _⟩ :=
      ih φ₁ φ₂ hφ _ _ hExt _ _
    refine ⟨⟨vBody, sEnd₁, sEnd₂, hBOut1, hBOut2, fun hF _ => by cases hF⟩, ?_, ?_, fun hF _ => by cases hF⟩
    · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hBDoit1 ⊢
      simpa using hBDoit1
    · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hBDoit2 ⊢
      simpa using hBDoit2
  | gammaMux sp cond hThen hElse ihThen ihElse =>
    intro φ₁ φ₂ hφ δ₁ δ₂ hδ st₁ st₂
    obtain ⟨hD1, hD2⟩ := splitDeltaEnv_pubEq sp δ₁ δ₂ hδ
    have hCondEq : evalExpr φ₁ (splitDeltaEnv sp δ₁).1 cond =
                   evalExpr φ₂ (splitDeltaEnv sp δ₂).1 cond :=
      expr_pub_phase_noninterference cond φ₁ φ₂ hφ _ _ hD1
    dsimp only [evalSem]
    rw [hCondEq]
    cases evalExpr φ₂ (splitDeltaEnv sp δ₂).1 cond with
    | true =>
      obtain ⟨hVal, hD1', hD2', hObs⟩ := ihThen φ₁ φ₂ hφ _ _ hD2 st₁ st₂
      refine ⟨hVal, ?_, ?_, ?_⟩
      · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hD1' ⊢; simpa using hD1'
      · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hD2' ⊢; simpa using hD2'
      · intro hPub hSt; rw [hObs hPub hSt]
    | false =>
      obtain ⟨hVal, hD1', hD2', hObs⟩ := ihElse φ₁ φ₂ hφ _ _ hD2 st₁ st₂
      refine ⟨hVal, ?_, ?_, ?_⟩
      · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hD1' ⊢; simpa using hD1'
      · unfold StepObs.isDoitSafe StepObs.append StepObs.empty at hD2' ⊢; simpa using hD2'
      · intro hPub hSt; rw [hObs hPub hSt]

/-! ### Axis 5: `calf` Cost-vs-Behavior Projection & `letPhi` Monoid Homomorphism -/

/-- Combined `calf` phase observation of a `Syntax.Term`:
behavior (`evalSem`) is retained iff `ph.keepBehavior = true`, while dynamic WCET and static
circuit cost metrics are always preserved in the cost phase. -/
structure CalfPhaseObs (α : Type) where
  behavior      : Option (StepOutcome α × StepObs)
  dynamicWcet   : Nat
  staticCircuit : CircuitMetrics

@[expose] def projectCalfTerm {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (ph : UnifiedPhase) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term Sig Φ Δ pIn pOut ty sec) : CalfPhaseObs ty.denote where
  behavior      := if ph.keepBehavior then some (evalSem φ δ st t) else none
  dynamicWcet   := costDynamicWcet t
  staticCircuit := costStaticCircuit t

private theorem splitCtx_lengths {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ →
    Δ₁.length = Δ.length ∧ Δ₂.length = Δ.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ _ rest => by
    obtain ⟨h1, h2⟩ := splitCtx_lengths rest
    exact ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩

/-- **Axis 5 — `calf` Cost-Only Phase Homomorphism Across `Syntax.Term.letPhi`:**
Restricting to the cost-only phase (`ph.keepBehavior = false`) erases operational behavior to
`none` while preserving exact monoid composition across `Term.letPhi`:
- `costDynamicWcet (.letPhi sp t₁ t₂) = costDynamicWcet t₁ + costDynamicWcet t₂`;
- `costStaticCircuit (.letPhi sp t₁ t₂)` composes via `CircuitMetrics.seq` with exact degree
  propagation, collapsing to `CircuitMetrics.seq (costStaticCircuit t₁) (costStaticCircuit t₂)`
  whenever `(costStaticCircuit t₁).maxDegree ≤ 1`. -/
theorem calf_letPhi_cost_homomorphism {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    {pIn pMid pOut : Nat} {a b : Ty Sig} {sec : SecrecyLabel}
    (ph : UnifiedPhase) (hCostOnly : ph.keepBehavior = false)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (sp : SplitCtx Δ₁ Δ₂ Δ)
    (t₁ : Term Sig Φ Δ₁ pIn pMid a .pub)
    (t₂ : Term Sig ((a, .pub) :: Φ) Δ₂ pMid pOut b sec) :
    (projectCalfTerm ph φ δ st (.letPhi sp t₁ t₂)).behavior = none ∧
    costDynamicWcet (.letPhi sp t₁ t₂) = costDynamicWcet t₁ + costDynamicWcet t₂ ∧
    costStaticCircuit (.letPhi sp t₁ t₂) =
      CircuitMetrics.seq (costStaticCircuit t₁)
        (costStaticCircuitEnv (Nat.max 1 (costStaticCircuit t₁).maxDegree :: List.replicate Φ.length 1)
          (List.replicate Δ₂.length 1) t₂) ∧
    ((costStaticCircuit t₁).maxDegree ≤ 1 →
      costStaticCircuit (.letPhi sp t₁ t₂) =
        CircuitMetrics.seq (costStaticCircuit t₁) (costStaticCircuit t₂)) := by
  obtain ⟨hLen1, hLen2⟩ := splitCtx_lengths sp
  refine ⟨by simp [projectCalfTerm, hCostOnly], rfl, ?_, ?_⟩
  · simp only [costStaticCircuit, costStaticCircuitEnv, hLen1, hLen2]
  · intro hDeg
    have hMax : Nat.max 1 (costStaticCircuit t₁).maxDegree = 1 :=
      Nat.max_eq_left hDeg
    simp only [costStaticCircuit, costStaticCircuitEnv, hLen1, hLen2] at hMax ⊢
    rw [hMax]
    rfl

/-! ## 5. Strict Graded Left-Module Substitution Metatheory (`UsageGrade ↷ FIPGrade`) Over `(Φ ; Δ)` -/

/-- Lift the strict 4-point `UsageGrade` left-module action (`UsageGrade.act`) pointwise to
substructural contexts `Δ : List (BindEntry Sig)`. -/
@[expose] def scaleDeltaCtx {Sig : AlgSig} (u : UsageGrade)
    (Δ : List (BindEntry Sig)) : List (BindEntry Sig) :=
  Δ.map fun e => { e with grade := u.act e.grade }

/-- **Left-Module Identity (`scaleDeltaCtx_one`):** `1 • Δ = Δ` across every context `Δ`. -/
theorem scaleDeltaCtx_one {Sig : AlgSig} :
    (Δ : List (BindEntry Sig)) → scaleDeltaCtx .one Δ = Δ
  | [] => rfl
  | ⟨_, _, _⟩ :: rest => by
    simp only [scaleDeltaCtx, List.map, UsageGrade.act]
    exact congrArg _ (scaleDeltaCtx_one rest)

/-- **Strict Left-Module Associativity (`scaleDeltaCtx_comp`, 0 exceptions):**
`u • (v • Δ) = (u * v) • Δ` across all `(u, v, Δ)` — completely eliminating the `(.omega, .uniq, .omega)`
skew anomaly of raw `FIPGrade.mul`! -/
theorem scaleDeltaCtx_comp {Sig : AlgSig} (u v : UsageGrade) :
    (Δ : List (BindEntry Sig)) →
    scaleDeltaCtx u (scaleDeltaCtx v Δ) = scaleDeltaCtx (u.mul v) Δ
  | [] => rfl
  | ⟨_, g, _⟩ :: rest => by
    simp only [scaleDeltaCtx, List.map, List.cons.injEq]
    refine ⟨?_, scaleDeltaCtx_comp u v rest⟩
    have hAct : (u.mul v).act g = u.act (v.act g) := UsageGrade.act_assoc u v g
    rw [hAct]

/-- **Zero-Scaling Unused Witness (`scaleDeltaCtx_unused_of_zero`):**
Scaling any context `Δ` by `UsageGrade.zero` produces a context satisfying `Syntax.UnusedCtx`. -/
@[expose] def scaleDeltaCtx_unused_of_zero {Sig : AlgSig} :
    (Δ : List (BindEntry Sig)) → UnusedCtx (scaleDeltaCtx .zero Δ)
  | [] => .nil
  | ⟨_, _, _⟩ :: rest => .cons rfl (scaleDeltaCtx_unused_of_zero rest)

/-- Decidable check that every entry in `Δ` remains non-`.bot` after scaling by `u : UsageGrade`. -/
@[expose] def allScaledNonBot {Sig : AlgSig} (u : UsageGrade) (Δ : List (BindEntry Sig)) : Bool :=
  Δ.all fun e => decide (u.act e.grade ≠ .bot)

private theorem act_preserves_split_grade (u : UsageGrade) {g₁ g₂ g : FIPGrade}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (hScaledNb : u.act g ≠ .bot) :
    (u.act g₁).add (u.act g₂) ≠ .bot ∧
    FIPGrade.SubFIP ((u.act g₁).add (u.act g₂)) (u.act g) := by
  rw [← UsageGrade.act_distrib_grade_add u g₁ g₂]
  have hMono : FIPGrade.SkewLe (u.act g) (u.act (g₁.add g₂)) :=
    UsageGrade.act_bimonotone (UsageGrade.usageLe_refl u) (Or.inr hSub)
  have hSubU : FIPGrade.SubFIP (u.act (g₁.add g₂)) (u.act g) :=
    match hMono with
    | .inl hBot => absurd hBot hScaledNb
    | .inr h => h
  have hActNb : u.act (g₁.add g₂) ≠ .bot := by
    intro hBot
    rw [hBot] at hSubU
    revert hSubU hScaledNb
    cases u.act g <;> decide
  exact ⟨hActNb, hSubU⟩

/-- **Left-Module `SplitCtx` Preservation (`scaleDeltaCtx_splitCtx`):**
Whenever `Δ ↝ Δ₁ ⋈ Δ₂` and scaling `Δ` by `u` respects the closure lock (`allScaledNonBot u Δ = true`),
scaling preserves the 3-index context split `(u • Δ) ↝ (u • Δ₁) ⋈ (u • Δ₂)`. -/
@[expose] def scaleDeltaCtx_splitCtx {Sig : AlgSig} (u : UsageGrade) :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} →
    SplitCtx Δ₁ Δ₂ Δ → allScaledNonBot u Δ = true →
    SplitCtx (scaleDeltaCtx u Δ₁) (scaleDeltaCtx u Δ₂) (scaleDeltaCtx u Δ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons hNb hSub rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    let hScaledNb : u.act _ ≠ .bot := of_decide_eq_true hPair.1
    let hAct := act_preserves_split_grade u hNb hSub hScaledNb
    .cons hAct.1 hAct.2 (scaleDeltaCtx_splitCtx u rest hPair.2)

/-- Concrete positive witness exercising `scaleDeltaCtx_splitCtx` under `.omega`-scaling on a
shared/linear split. -/
theorem scaleDeltaCtx_splitCtx_witness :
    let Δ₁ : List (BindEntry stdAlgSig) := [⟨.word 64, .lin, .pub⟩]
    let Δ₂ : List (BindEntry stdAlgSig) := [⟨.word 64, .lin, .pub⟩]
    let Δ  : List (BindEntry stdAlgSig) := [⟨.word 64, .omega, .pub⟩]
    let sp : SplitCtx Δ₁ Δ₂ Δ := .cons (by decide) (by decide) .nil
    Nonempty (SplitCtx (scaleDeltaCtx .omega Δ₁) (scaleDeltaCtx .omega Δ₂) (scaleDeltaCtx .omega Δ)) :=
  ⟨scaleDeltaCtx_splitCtx .omega sp rfl⟩

/-! ### `Φ`-Weakening (`weakenPhiExpr` & `weakenPhiExpr_eval_eq`) -/

/-- Structural `Φ`-weakening inserting `(ty0, sec0)` at the head of persistent context `Φ`. -/
@[expose] def weakenPhiExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty0 ty : Ty Sig} {sec0 sec : SecrecyLabel} :
    Expr Sig Φ Δ ty sec → Expr Sig ((ty0, sec0) :: Φ) Δ ty sec
  | .litUnit u => .litUnit u
  | .litBool b u => .litBool b u
  | .litWord v u => .litWord v u
  | .litAddr a u => .litAddr a u
  | .litCap c u => .litCap c u
  | .litAlg r x u => .litAlg r x u
  | .phiVar v u => .phiVar (.there v) u
  | .deltaVar v => .deltaVar v
  | .weakenSec hLe e => .weakenSec hLe (weakenPhiExpr e)
  | .bvBin op sp a b => .bvBin op sp (weakenPhiExpr a) (weakenPhiExpr b)
  | .bvUlt sp a b => .bvUlt sp (weakenPhiExpr a) (weakenPhiExpr b)
  | .wordToAddr base => .wordToAddr (weakenPhiExpr base)
  | .addrOffset off base => .addrOffset off (weakenPhiExpr base)
  | .algNeg e => .algNeg (weakenPhiExpr e)
  | .algScale c e => .algScale c (weakenPhiExpr e)
  | .algBin op sp a b => .algBin op sp (weakenPhiExpr a) (weakenPhiExpr b)
  | .pair sp a b => .pair sp (weakenPhiExpr a) (weakenPhiExpr b)
  | .inl e => .inl (weakenPhiExpr e)
  | .inr e => .inr (weakenPhiExpr e)
  | .readCommitted e => .readCommitted (weakenPhiExpr e)
  | .virtLift deg e => .virtLift deg (weakenPhiExpr e)
  | .virtPullbackLin w e => .virtPullbackLin w (weakenPhiExpr e)
  | .virtAdd sp u v => .virtAdd sp (weakenPhiExpr u) (weakenPhiExpr v)
  | .virtMul sp u v => .virtMul sp (weakenPhiExpr u) (weakenPhiExpr v)
  | .forceVirt e => .forceVirt (weakenPhiExpr e)

/-- **`Φ`-Weakening Denotational Preservation (`weakenPhiExpr_eval_eq`):**
Inserting any `(ty0, sec0)` binding into `Φ` preserves `evalExpr` identically. -/
theorem weakenPhiExpr_eval_eq {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty0 ty : Ty Sig} {sec0 sec : SecrecyLabel}
    (v0 : ty0.denote) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    (e : Expr Sig Φ Δ ty sec) →
    evalExpr (PhiEnv.cons (sec := sec0) v0 φ) δ (weakenPhiExpr e) = evalExpr φ δ e
  | .litUnit _ => rfl
  | .litBool _ _ => rfl
  | .litWord _ _ => rfl
  | .litAddr _ _ => rfl
  | .litCap _ _ => rfl
  | .litAlg _ _ _ => rfl
  | .phiVar _ _ => rfl
  | .deltaVar _ => rfl
  | .weakenSec _ e => weakenPhiExpr_eval_eq v0 φ δ e
  | .bvBin _ sp a b => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 a,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 b]; rfl
  | .bvUlt sp a b => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 a,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 b]; rfl
  | .wordToAddr base => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ base]; rfl
  | .addrOffset _ base => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ base]; rfl
  | .algNeg e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .algScale _ e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .algBin _ sp a b => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 a,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 b]; rfl
  | .pair sp a b => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 a,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 b]; rfl
  | .inl e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .inr e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .readCommitted e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]
  | .virtLift _ e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .virtPullbackLin _ e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl
  | .virtAdd sp u v => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 u,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 v]; rfl
  | .virtMul sp u v => by
    simp only [weakenPhiExpr, evalExpr,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).1 u,
      weakenPhiExpr_eval_eq v0 φ (splitDeltaEnv sp δ).2 v]; rfl
  | .forceVirt e => by
    simp only [weakenPhiExpr, evalExpr, weakenPhiExpr_eval_eq v0 φ δ e]; rfl

/-! ### Unused `Δ`-Framing (`frameUnusedDeltaExpr` & `frameUnusedDeltaExpr_eval_eq`) -/

@[expose] def appendUnusedCtx {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → UnusedCtx Δ₁ → UnusedCtx Δ₂ → UnusedCtx (Δ₁ ++ Δ₂)
  | _, _, .nil, u₂ => u₂
  | _, _, .cons h rest, u₂ => .cons h (appendUnusedCtx rest u₂)

@[expose] def appendSplitCtx {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ Δ₁' Δ₂' Δ' : List (BindEntry Sig)} →
    SplitCtx Δ₁ Δ₂ Δ → SplitCtx Δ₁' Δ₂' Δ' →
    SplitCtx (Δ₁ ++ Δ₁') (Δ₂ ++ Δ₂') (Δ ++ Δ')
  | _, _, _, _, _, _, .nil, sp' => sp'
  | _, _, _, _, _, _, .cons hNb hSub rest, sp' => .cons hNb hSub (appendSplitCtx rest sp')

@[expose] def appendDeltaEnv {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → DeltaEnv Δ₁ → DeltaEnv Δ₂ → DeltaEnv (Δ₁ ++ Δ₂)
  | _, _, .nil, δ₂ => δ₂
  | _, _, .cons v rest, δ₂ => .cons v (appendDeltaEnv rest δ₂)

/-- Construct the all-erased `DeltaEnv (zeroizeCtx Δ)` filled with `Unit` values. -/
@[expose] def zeroizeDeltaEnv {Sig : AlgSig} : (Δ : List (BindEntry Sig)) → DeltaEnv (zeroizeCtx Δ)
  | [] => .nil
  | ⟨_, _, _⟩ :: rest => .cons () (zeroizeDeltaEnv rest)

private theorem ne_bot_of_sub_zero {g : FIPGrade} (h : FIPGrade.SubFIP .zero g) : g ≠ .bot := by
  revert h; cases g <;> decide

/-- Split any `UnusedCtx Δ_frame` cleanly as `zeroizeCtx Δ_frame ⋈ Δ_frame` (even when `Δ_frame`
holds `.uniq` entries, avoiding `.uniq + .uniq = .bot`!). -/
@[expose] def splitZeroLeftOfUnused {Sig : AlgSig} :
    {Δ : List (BindEntry Sig)} → UnusedCtx Δ → SplitCtx (zeroizeCtx Δ) Δ Δ
  | _, .nil => .nil
  | _, .cons hZero rest =>
    .cons (ne_bot_of_sub_zero hZero) (FIPGrade.sub_refl _) (splitZeroLeftOfUnused rest)

/-- Frame an unused `Δ_frame` onto the right of a linear variable `DeltaVar Δ ty sec`. -/
@[expose] def frameDeltaVar {Sig : AlgSig} {Δ Δ_frame : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} :
    DeltaVar Δ ty sec → UnusedCtx Δ_frame → DeltaVar (Δ ++ Δ_frame) ty sec
  | .here hLin hSec uRest, uFrame => .here hLin hSec (appendUnusedCtx uRest uFrame)
  | .there hDrop v, uFrame => .there hDrop (frameDeltaVar v uFrame)

/-- **Spatial Framing of Unused `Δ_frame` (`frameUnusedDeltaExpr`):**
Frames any `uFrame : UnusedCtx Δ_frame` onto `Expr Sig Φ Δ ty sec`, producing
`Expr Sig Φ (Δ ++ Δ_frame) ty sec` (with `[] ++ Δ_frame = Δ_frame` definitionally!). -/
@[expose] def frameUnusedDeltaExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ Δ_frame : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (uFrame : UnusedCtx Δ_frame) :
    Expr Sig Φ Δ ty sec → Expr Sig Φ (Δ ++ Δ_frame) ty sec
  | .litUnit u => .litUnit (appendUnusedCtx u uFrame)
  | .litBool b u => .litBool b (appendUnusedCtx u uFrame)
  | .litWord v u => .litWord v (appendUnusedCtx u uFrame)
  | .litAddr a u => .litAddr a (appendUnusedCtx u uFrame)
  | .litCap c u => .litCap c (appendUnusedCtx u uFrame)
  | .litAlg r x u => .litAlg r x (appendUnusedCtx u uFrame)
  | .phiVar v u => .phiVar v (appendUnusedCtx u uFrame)
  | .deltaVar v => .deltaVar (frameDeltaVar v uFrame)
  | .weakenSec hLe e => .weakenSec hLe (frameUnusedDeltaExpr uFrame e)
  | .bvBin op sp a b =>
    .bvBin op (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) a)
      (frameUnusedDeltaExpr uFrame b)
  | .bvUlt sp a b =>
    .bvUlt (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) a)
      (frameUnusedDeltaExpr uFrame b)
  | .wordToAddr base => .wordToAddr (frameUnusedDeltaExpr uFrame base)
  | .addrOffset off base => .addrOffset off (frameUnusedDeltaExpr uFrame base)
  | .algNeg e => .algNeg (frameUnusedDeltaExpr uFrame e)
  | .algScale c e => .algScale c (frameUnusedDeltaExpr uFrame e)
  | .algBin op sp a b =>
    .algBin op (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) a)
      (frameUnusedDeltaExpr uFrame b)
  | .pair sp a b =>
    .pair (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) a)
      (frameUnusedDeltaExpr uFrame b)
  | .inl e => .inl (frameUnusedDeltaExpr uFrame e)
  | .inr e => .inr (frameUnusedDeltaExpr uFrame e)
  | .readCommitted e => .readCommitted (frameUnusedDeltaExpr uFrame e)
  | .virtLift deg e => .virtLift deg (frameUnusedDeltaExpr uFrame e)
  | .virtPullbackLin w e => .virtPullbackLin w (frameUnusedDeltaExpr uFrame e)
  | .virtAdd sp u v =>
    .virtAdd (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) u)
      (frameUnusedDeltaExpr uFrame v)
  | .virtMul sp u v =>
    .virtMul (appendSplitCtx sp (splitZeroLeftOfUnused uFrame))
      (frameUnusedDeltaExpr (unusedOfZeroized Δ_frame) u)
      (frameUnusedDeltaExpr uFrame v)
  | .forceVirt e => .forceVirt (frameUnusedDeltaExpr uFrame e)

private theorem splitDeltaEnv_append {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ Δ₁' Δ₂' Δ' : List (BindEntry Sig)} →
    (sp : SplitCtx Δ₁ Δ₂ Δ) → (sp' : SplitCtx Δ₁' Δ₂' Δ') →
    (δ : DeltaEnv Δ) → (δ' : DeltaEnv Δ') →
    splitDeltaEnv (appendSplitCtx sp sp') (appendDeltaEnv δ δ') =
      (appendDeltaEnv (splitDeltaEnv sp δ).1 (splitDeltaEnv sp' δ').1,
       appendDeltaEnv (splitDeltaEnv sp δ).2 (splitDeltaEnv sp' δ').2)
  | _, _, _, _, _, _, .nil, sp', .nil, δ' => rfl
  | _, _, _, _, _, _, .cons hNb hSub rest, sp', .cons v env, δ' => by
    simp only [appendSplitCtx, appendDeltaEnv, splitDeltaEnv,
      splitDeltaEnv_append rest sp' env δ']

private theorem lookupDelta_frameDeltaVar {Sig : AlgSig}
    {Δ Δ_frame : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (uFrame : UnusedCtx Δ_frame) (δ_frame : DeltaEnv Δ_frame) :
    (δ : DeltaEnv Δ) → (v : DeltaVar Δ ty sec) →
    lookupDelta (appendDeltaEnv δ δ_frame) (frameDeltaVar v uFrame) = lookupDelta δ v
  | .cons _ _, .here _ _ _ => rfl
  | .cons _ rest, .there _ v => lookupDelta_frameDeltaVar uFrame δ_frame rest v

/-- **Spatial Framing Denotational Preservation (`frameUnusedDeltaExpr_eval_eq`):**
Framing an arbitrary unused context `Δ_frame` onto `Δ` preserves `evalExpr` identically. -/
theorem frameUnusedDeltaExpr_eval_eq {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ Δ_frame : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (uFrame : UnusedCtx Δ_frame) (φ : PhiEnv Φ) :
    (δ : DeltaEnv Δ) → (δ_frame : DeltaEnv Δ_frame) →
    (e : Expr Sig Φ Δ ty sec) →
    evalExpr φ (appendDeltaEnv δ δ_frame) (frameUnusedDeltaExpr uFrame e) = evalExpr φ δ e
  | _, _, .litUnit _ => rfl
  | _, _, .litBool _ _ => rfl
  | _, _, .litWord _ _ => rfl
  | _, _, .litAddr _ _ => rfl
  | _, _, .litCap _ _ => rfl
  | _, _, .litAlg _ _ _ => rfl
  | _, _, .phiVar _ _ => rfl
  | δ, δ_frame, .deltaVar v => lookupDelta_frameDeltaVar uFrame δ_frame δ v
  | δ, δ_frame, .weakenSec _ e => frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e
  | δ, δ_frame, .bvBin _ sp a b => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ a,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ b]; rfl
  | δ, δ_frame, .bvUlt sp a b => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ a,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ b]; rfl
  | δ, δ_frame, .wordToAddr base => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame base]; rfl
  | δ, δ_frame, .addrOffset _ base => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame base]; rfl
  | δ, δ_frame, .algNeg e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .algScale _ e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .algBin _ sp a b => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ a,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ b]; rfl
  | δ, δ_frame, .pair sp a b => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ a,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ b]; rfl
  | δ, δ_frame, .inl e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .inr e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .readCommitted e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]
  | δ, δ_frame, .virtLift _ e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .virtPullbackLin _ e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl
  | δ, δ_frame, .virtAdd sp u v => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ u,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ v]; rfl
  | δ, δ_frame, .virtMul sp u v => by
    simp only [frameUnusedDeltaExpr, evalExpr,
      splitDeltaEnv_append sp (splitZeroLeftOfUnused uFrame) δ δ_frame,
      frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_frame) φ _ _ u,
      frameUnusedDeltaExpr_eval_eq uFrame φ _ _ v]; rfl
  | δ, δ_frame, .forceVirt e => by
    simp only [frameUnusedDeltaExpr, evalExpr, frameUnusedDeltaExpr_eval_eq uFrame φ δ δ_frame e]; rfl

/-! ### Simultaneous `Φ`-Substitution (`substPhiExpr` & `substPhiExpr_sound`) -/

/-- Simultaneous persistent substitution `σ : ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec`
into `Expr Sig Φ₁ Δ ty sec`, using `frameUnusedDeltaExpr` at `.phiVar` leaves. -/
@[expose] def substPhiExpr {Sig : AlgSig} {Φ₁ Φ₂ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (σ : ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec) :
    Expr Sig Φ₁ Δ ty sec → Expr Sig Φ₂ Δ ty sec
  | .litUnit u => .litUnit u
  | .litBool b u => .litBool b u
  | .litWord v u => .litWord v u
  | .litAddr a u => .litAddr a u
  | .litCap c u => .litCap c u
  | .litAlg r x u => .litAlg r x u
  | .phiVar v u => frameUnusedDeltaExpr u (σ _ _ v)
  | .deltaVar v => .deltaVar v
  | .weakenSec hLe e => .weakenSec hLe (substPhiExpr σ e)
  | .bvBin op sp a b => .bvBin op sp (substPhiExpr σ a) (substPhiExpr σ b)
  | .bvUlt sp a b => .bvUlt sp (substPhiExpr σ a) (substPhiExpr σ b)
  | .wordToAddr base => .wordToAddr (substPhiExpr σ base)
  | .addrOffset off base => .addrOffset off (substPhiExpr σ base)
  | .algNeg e => .algNeg (substPhiExpr σ e)
  | .algScale c e => .algScale c (substPhiExpr σ e)
  | .algBin op sp a b => .algBin op sp (substPhiExpr σ a) (substPhiExpr σ b)
  | .pair sp a b => .pair sp (substPhiExpr σ a) (substPhiExpr σ b)
  | .inl e => .inl (substPhiExpr σ e)
  | .inr e => .inr (substPhiExpr σ e)
  | .readCommitted e => .readCommitted (substPhiExpr σ e)
  | .virtLift deg e => .virtLift deg (substPhiExpr σ e)
  | .virtPullbackLin w e => .virtPullbackLin w (substPhiExpr σ e)
  | .virtAdd sp u v => .virtAdd sp (substPhiExpr σ u) (substPhiExpr σ v)
  | .virtMul sp u v => .virtMul sp (substPhiExpr σ u) (substPhiExpr σ v)
  | .forceVirt e => .forceVirt (substPhiExpr σ e)

/-- Evaluate a simultaneous `Φ`-substitution `σ` in ambient environment `φ₂` to build `PhiEnv Φ₁`. -/
@[expose] def evalSubstEnv {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)}
    (φ₂ : PhiEnv Φ₂) :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} →
    (∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec) → PhiEnv Φ₁
  | [], _ => .nil
  | (ty, sec) :: _, σ =>
    .cons (evalExpr φ₂ .nil (σ ty sec (.here (SecrecyLabel.le_refl sec))))
      (evalSubstEnv φ₂ (fun t s v => σ t s (.there v)))

/-- First-order `Φ`-substitution environment (`PhiSubstEnv`), guaranteeing automatic secrecy
coherence across `.here hSec` lookups. -/
inductive PhiSubstEnv (Sig : AlgSig) (Φ₂ : List (Ty Sig × SecrecyLabel)) :
    List (Ty Sig × SecrecyLabel) → Type where
  | nil : PhiSubstEnv Sig Φ₂ []
  | cons {ty : Ty Sig} {sec : SecrecyLabel} {Φ₁ : List (Ty Sig × SecrecyLabel)}
      (e : Expr Sig Φ₂ [] ty sec) (rest : PhiSubstEnv Sig Φ₂ Φ₁) :
      PhiSubstEnv Sig Φ₂ ((ty, sec) :: Φ₁)

@[expose] def lookupPhiSubst {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)} :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} → PhiSubstEnv Sig Φ₂ Φ₁ →
    ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec
  | _, .cons e _, _, _, .here hSec => .weakenSec hSec e
  | _, .cons _ rest, _, _, .there v => lookupPhiSubst rest _ _ v

theorem lookupPhi_evalSubstEnv_of_env {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)}
    (φ₂ : PhiEnv Φ₂) :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} → (env : PhiSubstEnv Sig Φ₂ Φ₁) →
    ∀ {ty : Ty Sig} {sec : SecrecyLabel} (v : PhiVar Φ₁ ty sec),
      evalExpr φ₂ .nil (lookupPhiSubst env ty sec v) =
        lookupPhi (evalSubstEnv φ₂ (lookupPhiSubst env)) v
  | _, .cons _ _, _, _, .here _ => rfl
  | _, .cons _ rest, _, _, .there v => lookupPhi_evalSubstEnv_of_env φ₂ rest v

/-- **Simultaneous `Φ`-Substitution Soundness (`substPhiExpr_sound`):**
For any secrecy-coherent simultaneous `Φ`-substitution `σ` (satisfied unconditionally for every
`lookupPhiSubst env`), evaluating `substPhiExpr σ e` in `(φ₂, δ)` equals evaluating `e` in
`(evalSubstEnv φ₂ σ, δ)`. -/
theorem substPhiExpr_sound {Sig : AlgSig} {Φ₁ Φ₂ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ₂ : PhiEnv Φ₂)
    (σ : ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec)
    (hCoh : ∀ ty sec (v : PhiVar Φ₁ ty sec),
      evalExpr φ₂ .nil (σ ty sec v) = lookupPhi (evalSubstEnv φ₂ σ) v) :
    (δ : DeltaEnv Δ) → (e : Expr Sig Φ₁ Δ ty sec) →
    evalExpr φ₂ δ (substPhiExpr σ e) = evalExpr (evalSubstEnv φ₂ σ) δ e
  | _, .litUnit _ => rfl
  | _, .litBool _ _ => rfl
  | _, .litWord _ _ => rfl
  | _, .litAddr _ _ => rfl
  | _, .litCap _ _ => rfl
  | _, .litAlg _ _ _ => rfl
  | δ, .phiVar v u => by
    simp only [substPhiExpr, evalExpr]
    rw [show δ = appendDeltaEnv .nil δ from rfl,
      frameUnusedDeltaExpr_eval_eq u φ₂ .nil δ (σ _ _ v)]
    exact hCoh _ _ v
  | _, .deltaVar _ => rfl
  | δ, .weakenSec _ e => substPhiExpr_sound φ₂ σ hCoh δ e
  | δ, .bvBin _ sp a b => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 a,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 b]; rfl
  | δ, .bvUlt sp a b => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 a,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 b]; rfl
  | δ, .wordToAddr base => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ base]; rfl
  | δ, .addrOffset _ base => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ base]; rfl
  | δ, .algNeg e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .algScale _ e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .algBin _ sp a b => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 a,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 b]; rfl
  | δ, .pair sp a b => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 a,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 b]; rfl
  | δ, .inl e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .inr e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .readCommitted e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]
  | δ, .virtLift _ e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .virtPullbackLin _ e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl
  | δ, .virtAdd sp u v => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 u,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 v]; rfl
  | δ, .virtMul sp u v => by
    simp only [substPhiExpr, evalExpr,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).1 u,
      substPhiExpr_sound φ₂ σ hCoh (splitDeltaEnv sp δ).2 v]; rfl
  | δ, .forceVirt e => by
    simp only [substPhiExpr, evalExpr, substPhiExpr_sound φ₂ σ hCoh δ e]; rfl

/-- Zero-side-condition corollary for any `PhiSubstEnv`. -/
theorem substPhiExpr_env_sound {Sig : AlgSig} {Φ₁ Φ₂ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ₂ : PhiEnv Φ₂) (env : PhiSubstEnv Sig Φ₂ Φ₁) (δ : DeltaEnv Δ)
    (e : Expr Sig Φ₁ Δ ty sec) :
    evalExpr φ₂ δ (substPhiExpr (lookupPhiSubst env) e) =
      evalExpr (evalSubstEnv φ₂ (lookupPhiSubst env)) δ e :=
  substPhiExpr_sound φ₂ (lookupPhiSubst env)
    (fun _ _ v => lookupPhi_evalSubstEnv_of_env φ₂ env v) δ e

/-! ### General Graded Left-Module `Δ`-Head Substitution (`substDeltaHead` & `substDeltaHead_sound`) -/

/-- Decidable check that every entry in `Δ` has a live (non-`.bot`) grade. -/
@[expose] def allNonBot {Sig : AlgSig} (Δ : List (BindEntry Sig)) : Bool :=
  Δ.all fun e => decide (e.grade ≠ .bot)

/-- Decidable check that `g` is a strict single-use linear grade (`.lin` or `.linExact`). -/
@[expose] def isLinearSingleGrade (g : FIPGrade) : Bool :=
  (g == .lin) || (g == .linExact)

/-- Decidable admissibility predicate for substituting a `u`-scaled argument context into a head
binding of grade `g`:
- `u = .zero` covers `g = .zero` (erased head, `0` uses);
- `u = .one` covers `g ∈ {.lin, .linExact}` (exact single use, preserving `.uniq`/`.linExact` in `Δ_arg`);
- `u = .omega` covers ALL non-`.bot` grades `g` (`.zero`, `.lin`, `.linExact`, `.omega`, `.uniq`),
  under the closure lock `allScaledNonBot .omega Δ_arg = true`. -/
@[expose] def usageCoversGrade (u : UsageGrade) (g : FIPGrade) : Bool :=
  match u with
  | .zero => g == .zero
  | .one => (g == .lin) || (g == .linExact)
  | .omega => g != .bot
  | .bot => false

/-- Pointwise sub-context witness `SubCtx Δ₁ Δ₂` (every entry has identical `(ty, sec)` and
`SubFIP g₁ g₂`). -/
inductive SubCtx {Sig : AlgSig} :
    List (BindEntry Sig) → List (BindEntry Sig) → Type where
  | nil : SubCtx [] []
  | cons {ty : Ty Sig} {g₁ g₂ : FIPGrade} {sec : SecrecyLabel}
      {Δ₁ Δ₂ : List (BindEntry Sig)}
      (hSub : FIPGrade.SubFIP g₁ g₂)
      (rest : SubCtx Δ₁ Δ₂) :
      SubCtx (⟨ty, g₁, sec⟩ :: Δ₁) (⟨ty, g₂, sec⟩ :: Δ₂)

/-- Coerce a single `EntryDenote` along `SubFIP g₁ g₂`. -/
@[expose] def coerceEntryVal {Sig : AlgSig} {ty : Ty Sig} {g₁ g₂ : FIPGrade} {sec : SecrecyLabel}
    (hSub : FIPGrade.SubFIP g₁ g₂) (v : EntryDenote (Sig := Sig) ⟨ty, g₂, sec⟩) :
    EntryDenote (Sig := Sig) ⟨ty, g₁, sec⟩ :=
  if h1 : (g₁ == .zero) = true then
    cast (by unfold EntryDenote; rw [h1]; rfl) ()
  else
    have h1f : (g₁ == .zero) = false := Bool.eq_false_iff.mpr h1
    have h2f : (g₂ == .zero) = false := by
      revert h1f hSub; cases g₁ <;> cases g₂ <;> decide
    cast (by unfold EntryDenote; rw [h2f, h1f]) v

/-- Coerce a `DeltaEnv Δ₂` down to `DeltaEnv Δ₁` along `SubCtx Δ₁ Δ₂`. -/
@[expose] def coerceDeltaEnv {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → DeltaEnv Δ₂ → DeltaEnv Δ₁
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons v env => .cons (coerceEntryVal hSub v) (coerceDeltaEnv rest env)

@[expose] def coerceUnusedCtx {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → UnusedCtx Δ₁ → UnusedCtx Δ₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons hZ uRest =>
    .cons (FIPGrade.sub_trans hZ hSub) (coerceUnusedCtx rest uRest)

@[expose] def coerceDeltaVar {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → DeltaVar Δ₁ ty sec → DeltaVar Δ₂ ty sec
  | _, _, .cons hSub rest, .here hLin hSec uRest =>
    .here (FIPGrade.sub_trans hLin hSub) hSec (coerceUnusedCtx rest uRest)
  | _, _, .cons hSub rest, .there hDrop v =>
    .there (FIPGrade.sub_trans hDrop hSub) (coerceDeltaVar rest v)

@[expose] def coerceSplitCtx {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ Δ' : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ → SubCtx Δ Δ' → SplitCtx Δ₁ Δ₂ Δ'
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons hNb hSub rest, .cons hSub' rest' =>
    .cons hNb (FIPGrade.sub_trans hSub hSub') (coerceSplitCtx rest rest')

/-- Coerce an `Expr Sig Φ Δ₁ ty sec` to a stronger supply context `Δ₂` via `SubCtx Δ₁ Δ₂`. -/
@[expose] def coerceExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (sub : SubCtx Δ₁ Δ₂) : Expr Sig Φ Δ₁ ty sec → Expr Sig Φ Δ₂ ty sec
  | .litUnit u => .litUnit (coerceUnusedCtx sub u)
  | .litBool b u => .litBool b (coerceUnusedCtx sub u)
  | .litWord v u => .litWord v (coerceUnusedCtx sub u)
  | .litAddr a u => .litAddr a (coerceUnusedCtx sub u)
  | .litCap c u => .litCap c (coerceUnusedCtx sub u)
  | .litAlg r x u => .litAlg r x (coerceUnusedCtx sub u)
  | .phiVar v u => .phiVar v (coerceUnusedCtx sub u)
  | .deltaVar v => .deltaVar (coerceDeltaVar sub v)
  | .weakenSec hLe e => .weakenSec hLe (coerceExpr sub e)
  | .bvBin op sp a b => .bvBin op (coerceSplitCtx sp sub) a b
  | .bvUlt sp a b => .bvUlt (coerceSplitCtx sp sub) a b
  | .wordToAddr base => .wordToAddr (coerceExpr sub base)
  | .addrOffset off base => .addrOffset off (coerceExpr sub base)
  | .algNeg e => .algNeg (coerceExpr sub e)
  | .algScale c e => .algScale c (coerceExpr sub e)
  | .algBin op sp a b => .algBin op (coerceSplitCtx sp sub) a b
  | .pair sp a b => .pair (coerceSplitCtx sp sub) a b
  | .inl e => .inl (coerceExpr sub e)
  | .inr e => .inr (coerceExpr sub e)
  | .readCommitted e => .readCommitted (coerceExpr sub e)
  | .virtLift deg e => .virtLift deg (coerceExpr sub e)
  | .virtPullbackLin w e => .virtPullbackLin w (coerceExpr sub e)
  | .virtAdd sp u v => .virtAdd (coerceSplitCtx sp sub) u v
  | .virtMul sp u v => .virtMul (coerceSplitCtx sp sub) u v
  | .forceVirt e => .forceVirt (coerceExpr sub e)

private theorem splitEntryVal_coerceEntryVal {Sig : AlgSig} {ty : Ty Sig}
    {g₁ g₂ g g' : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g) (hSub' : FIPGrade.SubFIP g g')
    (v : EntryDenote (Sig := Sig) ⟨ty, g', sec⟩) :
    splitEntryVal hNb (FIPGrade.sub_trans hSub hSub') v =
      splitEntryVal hNb hSub (coerceEntryVal hSub' v) := by
  revert hNb hSub hSub' v
  cases g₁ <;> cases g₂ <;> cases g <;> cases g' <;>
    intro hNb hSub hSub' v <;>
    first | (exfalso; revert hNb hSub hSub'; decide) | rfl

private theorem splitDeltaEnv_coerceSplitCtx {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ Δ' : List (BindEntry Sig)} → (sp : SplitCtx Δ₁ Δ₂ Δ) → (sub : SubCtx Δ Δ') →
    (δ' : DeltaEnv Δ') →
    splitDeltaEnv (coerceSplitCtx sp sub) δ' = splitDeltaEnv sp (coerceDeltaEnv sub δ')
  | _, _, _, _, .nil, .nil, .nil => rfl
  | _, _, _, _, .cons hNb hSub rest, .cons hSub' rest', .cons v env => by
    simp only [coerceSplitCtx, coerceDeltaEnv, splitDeltaEnv,
      splitEntryVal_coerceEntryVal hNb hSub hSub' v,
      splitDeltaEnv_coerceSplitCtx rest rest' env]

private theorem lookupDelta_coerceDeltaVar {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → (sub : SubCtx Δ₁ Δ₂) → (δ₂ : DeltaEnv Δ₂) →
    (v : DeltaVar Δ₁ ty sec) →
    lookupDelta δ₂ (coerceDeltaVar sub v) = lookupDelta (coerceDeltaEnv sub δ₂) v
  | _, _, .cons (g₁ := g₁) (g₂ := g₂) hSub _, .cons val _, .here hLin _ _ => by
    revert hSub hLin val
    cases g₁ <;> cases g₂ <;> intro hSub hLin val <;>
      first | (exfalso; revert hSub hLin; decide) | rfl
  | _, _, .cons _ rest, .cons _ env, .there _ v => lookupDelta_coerceDeltaVar rest env v

private theorem coerceExpr_eval_eq {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (sub : SubCtx Δ₁ Δ₂) (φ : PhiEnv Φ) (δ₂ : DeltaEnv Δ₂) :
    (e : Expr Sig Φ Δ₁ ty sec) →
    evalExpr φ δ₂ (coerceExpr sub e) = evalExpr φ (coerceDeltaEnv sub δ₂) e
  | .litUnit _ => rfl
  | .litBool _ _ => rfl
  | .litWord _ _ => rfl
  | .litAddr _ _ => rfl
  | .litCap _ _ => rfl
  | .litAlg _ _ _ => rfl
  | .phiVar _ _ => rfl
  | .deltaVar v => lookupDelta_coerceDeltaVar sub δ₂ v
  | .weakenSec _ e => coerceExpr_eval_eq sub φ δ₂ e
  | .bvBin _ sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .bvUlt sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .wordToAddr base => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ base]
  | .addrOffset _ base => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ base]
  | .algNeg e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .algScale _ e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .algBin _ sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .pair sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .inl e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .inr e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .readCommitted e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .virtLift _ e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .virtPullbackLin _ e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]
  | .virtAdd sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .virtMul sp _ _ => by simp only [coerceExpr, evalExpr, splitDeltaEnv_coerceSplitCtx sp sub δ₂]
  | .forceVirt e => by simp only [coerceExpr, evalExpr, coerceExpr_eval_eq sub φ δ₂ e]

/-- Pointwise `SubCtx` from `Δ` into `scaleDeltaCtx u Δ` when `u ∈ {.one, .omega}` and
`allScaledNonBot u Δ = true`. -/
@[expose] def subCtxToScaled {Sig : AlgSig} (u : UsageGrade) (hu : u = .one ∨ u = .omega) :
    (Δ : List (BindEntry Sig)) → allScaledNonBot u Δ = true → SubCtx Δ (scaleDeltaCtx u Δ)
  | [], _ => .nil
  | ⟨_, g, _⟩ :: rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hSub : FIPGrade.SubFIP g (u.act g) := by
      have hNb : u.act g ≠ .bot := of_decide_eq_true hPair.1
      revert hu hNb; cases u <;> cases g <;> decide
    .cons hSub (subCtxToScaled u hu rest hPair.2)

/-- Unused witness for `scaleDeltaCtx u Δ` whenever `u ∈ {.zero, .omega}` and `allScaledNonBot u Δ = true`. -/
@[expose] def unusedScaledCtx {Sig : AlgSig} (u : UsageGrade) (hu : u = .zero ∨ u = .omega) :
    (Δ : List (BindEntry Sig)) → allScaledNonBot u Δ = true → UnusedCtx (scaleDeltaCtx u Δ)
  | [], _ => .nil
  | ⟨_, g, _⟩ :: rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hZ : FIPGrade.SubFIP .zero (u.act g) := by
      have hNb : u.act g ≠ .bot := of_decide_eq_true hPair.1
      revert hu hNb; cases u <;> cases g <;> decide
    .cons hZ (unusedScaledCtx u hu rest hPair.2)

/-- Derive `UnusedCtx Δ` from `SplitCtx Δ₁ Δ₂ Δ` + `UnusedCtx Δ₁` + `UnusedCtx Δ₂`. -/
@[expose] def mergeUnusedOfSplit {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} →
    SplitCtx Δ₁ Δ₂ Δ → UnusedCtx Δ₁ → UnusedCtx Δ₂ → UnusedCtx Δ
  | _, _, _, .nil, .nil, .nil => .nil
  | _, _, _, .cons hNb hSub rest, .cons hZ₁ u₁, .cons hZ₂ u₂ =>
    have hZ : FIPGrade.SubFIP .zero _ := by
      revert hNb hSub hZ₁ hZ₂
      cases _ <;> cases _ <;> cases _ <;> decide
    .cons hZ (mergeUnusedOfSplit rest u₁ u₂)

/-- Derive `SubCtx Δ₁ Δ` from `SplitCtx Δ₁ Δ₂ Δ` + `UnusedCtx Δ₂`. -/
@[expose] def subCtxLeftOfSplitUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ → UnusedCtx Δ₂ → SubCtx Δ₁ Δ
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hNb hSub rest, .cons hZ₂ u₂ =>
    have hS : FIPGrade.SubFIP _ _ := by
      revert hNb hSub hZ₂
      cases _ <;> cases _ <;> cases _ <;> decide
    .cons hS (subCtxLeftOfSplitUnused rest u₂)

/-- Derive `SubCtx Δ₂ Δ` from `SplitCtx Δ₁ Δ₂ Δ` + `UnusedCtx Δ₁`. -/
@[expose] def subCtxRightOfSplitUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ → UnusedCtx Δ₁ → SubCtx Δ₂ Δ
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hNb hSub rest, .cons hZ₁ u₁ =>
    have hS : FIPGrade.SubFIP _ _ := by
      revert hNb hSub hZ₁
      cases _ <;> cases _ <;> cases _ <;> decide
    .cons hS (subCtxRightOfSplitUnused rest u₁)

/-- Pointwise addition of two same-length contexts (used to form the intermediate left/right
contexts during graded `SplitCtx` reassociation). -/
@[expose] def addCtx {Sig : AlgSig} :
    List (BindEntry Sig) → List (BindEntry Sig) → List (BindEntry Sig)
  | [], _ => []
  | _, [] => []
  | ⟨ty, g₁, sec⟩ :: r₁, ⟨_, g₂, _⟩ :: r₂ => ⟨ty, g₁.add g₂, sec⟩ :: addCtx r₁ r₂

private theorem split_reassoc_grade {u u₁ u₂ : UsageGrade} {ga d₁ d₂ d t : FIPGrade}
    (hu : u₁.add u₂ = u)
    (hNbRest : d₁.add d₂ ≠ .bot) (hSubRest : FIPGrade.SubFIP (d₁.add d₂) d)
    (hNbTot : (u.act ga).add d ≠ .bot) (hSubTot : FIPGrade.SubFIP ((u.act ga).add d) t) :
    (u₁.act ga).add d₁ ≠ .bot ∧
    (u₂.act ga).add d₂ ≠ .bot ∧
    ((u₁.act ga).add d₁).add ((u₂.act ga).add d₂) ≠ .bot ∧
    FIPGrade.SubFIP (((u₁.act ga).add d₁).add ((u₂.act ga).add d₂)) t := by
  revert hu hNbRest hSubRest hNbTot hSubTot
  cases u <;> cases u₁ <;> cases u₂ <;>
    cases ga <;> cases d₁ <;> cases d₂ <;> cases d <;> cases t <;> decide

/-- Bundled graded `SplitCtx` reassociation triple:
given `u₁ + u₂ = u`, `SplitCtx (u • Δ_arg) Δ_rest Δ_total`, and `SplitCtx Δ₁ Δ₂ Δ_rest`,
produces exact intermediate splits `(u₁ • Δ_arg) ⋈ Δ₁ ↝ Δ_L`, `(u₂ • Δ_arg) ⋈ Δ₂ ↝ Δ_R`,
and `Δ_L ⋈ Δ_R ↝ Δ_total`! -/
structure ReassocSplits {Sig : AlgSig} (u₁ u₂ : UsageGrade)
    (Δ_arg Δ₁ Δ₂ Δ_total : List (BindEntry Sig)) where
  spL  : SplitCtx (scaleDeltaCtx u₁ Δ_arg) Δ₁ (addCtx (scaleDeltaCtx u₁ Δ_arg) Δ₁)
  spR  : SplitCtx (scaleDeltaCtx u₂ Δ_arg) Δ₂ (addCtx (scaleDeltaCtx u₂ Δ_arg) Δ₂)
  spLR : SplitCtx (addCtx (scaleDeltaCtx u₁ Δ_arg) Δ₁) (addCtx (scaleDeltaCtx u₂ Δ_arg) Δ₂) Δ_total

@[expose] def reassocUsageSplits {Sig : AlgSig} {u u₁ u₂ : UsageGrade} (hu : u₁.add u₂ = u) :
    {Δ_arg Δ₁ Δ₂ Δ_rest Δ_total : List (BindEntry Sig)} →
    SplitCtx (scaleDeltaCtx u Δ_arg) Δ_rest Δ_total →
    SplitCtx Δ₁ Δ₂ Δ_rest →
    ReassocSplits u₁ u₂ Δ_arg Δ₁ Δ₂ Δ_total
  | [], _, _, _, _, .nil, .nil => ⟨.nil, .nil, .nil⟩
  | ⟨_, _, _⟩ :: _, _, _, _, _, .cons hNbT hSubT restT, .cons hNbR hSubR restR =>
    let hG := split_reassoc_grade hu hNbR hSubR hNbT hSubT
    let recRes := reassocUsageSplits hu restT restR
    { spL  := .cons hG.1 (FIPGrade.sub_refl _) recRes.spL
      spR  := .cons hG.2.1 (FIPGrade.sub_refl _) recRes.spR
      spLR := .cons hG.2.2.1 hG.2.2.2 recRes.spLR }

private theorem allScaledNonBot_of_add {Sig : AlgSig} {u u₁ u₂ : UsageGrade} (hu : u₁.add u₂ = u) :
    (Δ : List (BindEntry Sig)) → allScaledNonBot u Δ = true →
    allScaledNonBot u₁ Δ = true ∧ allScaledNonBot u₂ Δ = true
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, g, _⟩ :: rest, hAll => by
    have hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hNb : u.act g ≠ .bot := of_decide_eq_true hPair.1
    have hBoth : u₁.act g ≠ .bot ∧ u₂.act g ≠ .bot := by
      revert hu hNb; cases u <;> cases u₁ <;> cases u₂ <;> cases g <;> decide
    obtain ⟨hR1, hR2⟩ := allScaledNonBot_of_add hu rest hPair.2
    exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hBoth.1, hR1⟩,
           Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hBoth.2, hR2⟩⟩

/-- Sub-usage coercion `SubCtx (scaleDeltaCtx u' Δ) (scaleDeltaCtx u Δ)` when `u₁ + u₂ = u`. -/
@[expose] def subCtxScaledLeft {Sig : AlgSig} {u u₁ u₂ : UsageGrade} (hu : u₁.add u₂ = u) :
    (Δ : List (BindEntry Sig)) → allScaledNonBot u Δ = true →
    SubCtx (scaleDeltaCtx u₁ Δ) (scaleDeltaCtx u Δ)
  | [], _ => .nil
  | ⟨_, g, _⟩ :: rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hS : FIPGrade.SubFIP (u₁.act g) (u.act g) := by
      have hNb : u.act g ≠ .bot := of_decide_eq_true hPair.1
      revert hu hNb; cases u <;> cases u₁ <;> cases u₂ <;> cases g <;> decide
    .cons hS (subCtxScaledLeft hu rest hPair.2)

@[expose] def subCtxScaledRight {Sig : AlgSig} {u u₁ u₂ : UsageGrade} (hu : u₁.add u₂ = u) :
    (Δ : List (BindEntry Sig)) → allScaledNonBot u Δ = true →
    SubCtx (scaleDeltaCtx u₂ Δ) (scaleDeltaCtx u Δ)
  | [], _ => .nil
  | ⟨_, g, _⟩ :: rest, hAll =>
    let hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hS : FIPGrade.SubFIP (u₂.act g) (u.act g) := by
      have hNb : u.act g ≠ .bot := of_decide_eq_true hPair.1
      revert hu hNb; cases u <;> cases u₁ <;> cases u₂ <;> cases g <;> decide
    .cons hS (subCtxScaledRight hu rest hPair.2)

private theorem usage_split_choice {u : UsageGrade} {g g₁ g₂ : FIPGrade}
    (hCov : usageCoversGrade u g = true)
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g) :
    (u = .zero ∧ g₁ = .zero ∧ g₂ = .zero) ∨
    (u = .one ∧ g₁ = .zero ∧ usageCoversGrade .one g₂ = true) ∨
    (u = .one ∧ usageCoversGrade .one g₁ = true ∧ g₂ = .zero) ∨
    (u = .omega ∧ usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true) := by
  revert hCov hNb hSub
  cases u <;> cases g <;> cases g₁ <;> cases g₂ <;> decide

private theorem usage_one_or_omega_of_sub_lin {u : UsageGrade} {g : FIPGrade}
    (hCov : usageCoversGrade u g = true) (hLin : FIPGrade.SubFIP .lin g) :
    u = .one ∨ u = .omega := by
  revert hCov hLin; cases u <;> cases g <;> decide

private theorem usage_zero_or_omega_of_sub_zero {u : UsageGrade} {g : FIPGrade}
    (hCov : usageCoversGrade u g = true) (hZ : FIPGrade.SubFIP .zero g) :
    u = .zero ∨ u = .omega := by
  revert hCov hZ; cases u <;> cases g <;> decide

/-- **General Graded Left-Module `Δ`-Head Substitution (`substDeltaHead`):**
Substitutes `e_arg : Expr Sig Φ Δ_arg a secA` scaled by `u ∈ {.zero, .one, .omega}` into ANY
framed consumer `e : Expr Sig Φ (⟨a, g, secA⟩ :: Δ_rest) ty sec` (arbitrary non-empty `Δ_rest`,
arbitrary grade `g` covered by `u`), using `SplitCtx (scaleDeltaCtx u Δ_arg) Δ_rest Δ_total`
to thread resources cleanly through every `SplitCtx` node! -/
@[expose] def substDeltaHead {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (e_arg : Expr Sig Φ Δ_arg a secA) :
    {u : UsageGrade} → {g : FIPGrade} → {Δ_rest Δ_total : List (BindEntry Sig)} →
    {ty : Ty Sig} → {sec : SecrecyLabel} →
    allScaledNonBot u Δ_arg = true →
    usageCoversGrade u g = true →
    SplitCtx (scaleDeltaCtx u Δ_arg) Δ_rest Δ_total →
    Expr Sig Φ (⟨a, g, secA⟩ :: Δ_rest) ty sec →
    Expr Sig Φ Δ_total ty sec
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litUnit (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litUnit (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litBool b (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litBool b (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litWord v (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litWord v (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litAddr ad (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litAddr ad (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litCap c (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litCap c (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .litAlg r x (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .litAlg r x (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .phiVar v (.cons hZ uRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hZ
    .phiVar v (mergeUnusedOfSplit spTot (unusedScaledCtx u hu Δ_arg hNbA) uRest)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .deltaVar (.here hLin hSec uRest) =>
    let hu : u = .one ∨ u = .omega := usage_one_or_omega_of_sub_lin hCov hLin
    let sub1 : SubCtx Δ_arg (scaleDeltaCtx u Δ_arg) := subCtxToScaled u hu Δ_arg hNbA
    let sub2 : SubCtx (scaleDeltaCtx u Δ_arg) _ := subCtxLeftOfSplitUnused spTot uRest
    .weakenSec hSec (coerceExpr sub2 (coerceExpr sub1 e_arg))
  | u, _, _, _, _, _, hNbA, hCov, spTot, .deltaVar (.there hDrop vRest) =>
    let hu : u = .zero ∨ u = .omega := usage_zero_or_omega_of_sub_zero hCov hDrop
    let subR : SubCtx _ _ := subCtxRightOfSplitUnused spTot (unusedScaledCtx u hu Δ_arg hNbA)
    .deltaVar (coerceDeltaVar subR vRest)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .weakenSec hLe e =>
    .weakenSec hLe (substDeltaHead e_arg hNbA hCov spTot e)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .bvBin op (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .bvBin op rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL a')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR b')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .bvBin op rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL a')
          (substDeltaHead e_arg hNbA hC2 rs.spR b')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .bvBin op rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL a')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR b')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .bvBin op rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL a')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR b')
    | .bot => nomatch hCov
  | u, _, _, _, _, _, hNbA, hCov, spTot, .bvUlt (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .bvUlt rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL a')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR b')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .bvUlt rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL a')
          (substDeltaHead e_arg hNbA hC2 rs.spR b')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .bvUlt rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL a')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR b')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .bvUlt rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL a')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR b')
    | .bot => nomatch hCov
  | _, _, _, _, _, _, hNbA, hCov, spTot, .wordToAddr base =>
    .wordToAddr (substDeltaHead e_arg hNbA hCov spTot base)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .addrOffset off base =>
    .addrOffset off (substDeltaHead e_arg hNbA hCov spTot base)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .algNeg e =>
    .algNeg (substDeltaHead e_arg hNbA hCov spTot e)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .algScale c e =>
    .algScale c (substDeltaHead e_arg hNbA hCov spTot e)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .algBin op (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .algBin op rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL a')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR b')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .algBin op rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL a')
          (substDeltaHead e_arg hNbA hC2 rs.spR b')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .algBin op rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL a')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR b')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .algBin op rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL a')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR b')
    | .bot => nomatch hCov
  | u, _, _, _, _, _, hNbA, hCov, spTot, .pair (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .pair rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL a')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR b')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .pair rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL a')
          (substDeltaHead e_arg hNbA hC2 rs.spR b')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .pair rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL a')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR b')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .pair rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL a')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR b')
    | .bot => nomatch hCov
  | _, _, _, _, _, _, hNbA, hCov, spTot, .inl e =>
    .inl (substDeltaHead e_arg hNbA hCov spTot e)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .inr e =>
    .inr (substDeltaHead e_arg hNbA hCov spTot e)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .readCommitted e =>
    .readCommitted (substDeltaHead e_arg hNbA hCov spTot e)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .virtLift deg e =>
    .virtLift deg (substDeltaHead e_arg hNbA hCov spTot e)
  | _, _, _, _, _, _, hNbA, hCov, spTot, .virtPullbackLin w e =>
    .virtPullbackLin w (substDeltaHead e_arg hNbA hCov spTot e)
  | u, _, _, _, _, _, hNbA, hCov, spTot, .virtAdd (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) u' v' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .virtAdd rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL u')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR v')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .virtAdd rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL u')
          (substDeltaHead e_arg hNbA hC2 rs.spR v')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .virtAdd rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL u')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR v')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .virtAdd rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL u')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR v')
    | .bot => nomatch hCov
  | u, _, _, _, _, _, hNbA, hCov, spTot, .virtMul (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) u' v' =>
    match u with
    | .zero =>
      have hZ : g₁ = .zero ∧ g₂ = .zero := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl spTot spRest
      .virtMul rs.spLR
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.1]) rs.spL u')
        (substDeltaHead e_arg hNbA (by simp [usageCoversGrade, hZ.2]) rs.spR v')
    | .one =>
      if h1 : g₁ = .zero then
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => subst h1; cases h.2.1
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .zero) (u₂ := .one) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
        .virtMul rs.spLR
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, h1]) rs.spL u')
          (substDeltaHead e_arg hNbA hC2 rs.spR v')
      else
        have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        let rs := reassocUsageSplits (u := .one) (u₁ := .one) (u₂ := .zero) rfl spTot spRest
        have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
        .virtMul rs.spLR
          (substDeltaHead e_arg hNbA hC1.1 rs.spL u')
          (substDeltaHead e_arg hNb0 (by simp [usageCoversGrade, hC1.2]) rs.spR v')
    | .omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases _ <;> cases g₁ <;> cases g₂ <;> decide
      let rs := reassocUsageSplits (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl spTot spRest
      .virtMul rs.spLR
        (substDeltaHead e_arg hNbA hOm.1 rs.spL u')
        (substDeltaHead e_arg hNbA hOm.2 rs.spR v')
    | .bot => nomatch hCov
  | _, _, _, _, _, _, hNbA, hCov, spTot, .forceVirt e =>
    .forceVirt (substDeltaHead e_arg hNbA hCov spTot e)

private theorem coerceDeltaEnv_leftOfSplitUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → (sp : SplitCtx Δ₁ Δ₂ Δ) → (u₂ : UnusedCtx Δ₂) →
    (δ : DeltaEnv Δ) →
    coerceDeltaEnv (subCtxLeftOfSplitUnused sp u₂) δ = (splitDeltaEnv sp δ).1
  | _, _, _, .nil, .nil, .nil => rfl
  | _, _, _, .cons (g₁ := g₁) (g₂ := g₂) (g := g) hNb hSub rest, .cons hZ₂ u₂, .cons v env => by
    simp only [subCtxLeftOfSplitUnused, coerceDeltaEnv, splitDeltaEnv,
      coerceDeltaEnv_leftOfSplitUnused rest u₂ env]
    congr 1
    revert hNb hSub hZ₂ v
    cases g₁ <;> cases g₂ <;> cases g <;> intro hNb hSub hZ₂ v <;>
      first | (exfalso; revert hNb hSub hZ₂; decide) | rfl

private theorem coerceDeltaEnv_rightOfSplitUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → (sp : SplitCtx Δ₁ Δ₂ Δ) → (u₁ : UnusedCtx Δ₁) →
    (δ : DeltaEnv Δ) →
    coerceDeltaEnv (subCtxRightOfSplitUnused sp u₁) δ = (splitDeltaEnv sp δ).2
  | _, _, _, .nil, .nil, .nil => rfl
  | _, _, _, .cons (g₁ := g₁) (g₂ := g₂) (g := g) hNb hSub rest, .cons hZ₁ u₁, .cons v env => by
    simp only [subCtxRightOfSplitUnused, coerceDeltaEnv, splitDeltaEnv,
      coerceDeltaEnv_rightOfSplitUnused rest u₁ env]
    congr 1
    revert hNb hSub hZ₁ v
    cases g₁ <;> cases g₂ <;> cases g <;> intro hNb hSub hZ₁ v <;>
      first | (exfalso; revert hNb hSub hZ₁; decide) | rfl

private theorem reassocUsageSplits_eval {Sig : AlgSig} {u u₁ u₂ : UsageGrade} (hu : u₁.add u₂ = u) :
    {Δ_arg Δ₁ Δ₂ Δ_rest Δ_total : List (BindEntry Sig)} →
    (hNbA : allScaledNonBot u Δ_arg = true) →
    (spTot : SplitCtx (scaleDeltaCtx u Δ_arg) Δ_rest Δ_total) →
    (spRest : SplitCtx Δ₁ Δ₂ Δ_rest) →
    (δ_total : DeltaEnv Δ_total) →
    let rs := reassocUsageSplits hu spTot spRest
    let (δ_L, δ_R) := splitDeltaEnv rs.spLR δ_total
    let (δ_arg_u, δ_rest) := splitDeltaEnv spTot δ_total
    let (δ₁, δ₂) := splitDeltaEnv spRest δ_rest
    splitDeltaEnv rs.spL δ_L = (coerceDeltaEnv (subCtxScaledLeft hu Δ_arg hNbA) δ_arg_u, δ₁) ∧
    splitDeltaEnv rs.spR δ_R = (coerceDeltaEnv (subCtxScaledRight hu Δ_arg hNbA) δ_arg_u, δ₂)
  | [], _, _, _, _, _, .nil, .nil, .nil => ⟨rfl, rfl⟩
  | ⟨ty, ga, sec⟩ :: restA, _, _, _, _, hAll,
    .cons (g₂ := d) (g := t) hNbT hSubT restT,
    .cons (g₁ := d₁) (g₂ := d₂) hNbR hSubR restR,
    .cons v env => by
    have hPair := Bool.and_eq_true _ _ |>.mp hAll
    have hNbGa : u.act ga ≠ .bot := of_decide_eq_true hPair.1
    obtain ⟨ihL, ihR⟩ := reassocUsageSplits_eval hu hPair.2 restT restR env
    simp only [reassocUsageSplits, splitDeltaEnv, subCtxScaledLeft, subCtxScaledRight, coerceDeltaEnv]
    have hStep :
        let hG := split_reassoc_grade hu hNbR hSubR hNbT hSubT
        let (vL, vR) := splitEntryVal hG.2.2.1 hG.2.2.2 v
        let (vA, vRest) := splitEntryVal hNbT hSubT v
        let (vd1, vd2) := splitEntryVal hNbR hSubR vRest
        splitEntryVal hG.1 (FIPGrade.sub_refl _) vL =
          (coerceEntryVal (by revert hu hNbGa; cases u <;> cases u₁ <;> cases u₂ <;> cases ga <;> decide) vA, vd1) ∧
        splitEntryVal hG.2.1 (FIPGrade.sub_refl _) vR =
          (coerceEntryVal (by revert hu hNbGa; cases u <;> cases u₁ <;> cases u₂ <;> cases ga <;> decide) vA, vd2) := by
      revert hu hNbGa hNbR hSubR hNbT hSubT v
      cases u <;> cases u₁ <;> cases u₂ <;>
        cases ga <;> cases d₁ <;> cases d₂ <;> cases d <;> cases t <;>
        intro hu hNbGa hNbR hSubR hNbT hSubT v <;>
        first | (exfalso; revert hu hNbGa hNbR hSubR hNbT hSubT; decide) | exact ⟨rfl, rfl⟩
    obtain ⟨hSL, hSR⟩ := hStep
    dsimp only at ihL ihR hSL hSR ⊢
    constructor
    · simp only [Prod.mk.injEq] at ihL hSL ⊢
      exact ⟨by rw [hSL.1, ihL.1], by rw [hSL.2, ihL.2]⟩
    · simp only [Prod.mk.injEq] at ihR hSR ⊢
      exact ⟨by rw [hSR.1, ihR.1], by rw [hSR.2, ihR.2]⟩

private theorem coerceDeltaEnv_subCtxToScaled_comp {Sig : AlgSig} {u u' : UsageGrade}
    (hu : u = .one ∨ u = .omega) (hu' : u' = .one ∨ u' = .omega)
    (hAdd : u'.add u'' = u) :
    (Δ : List (BindEntry Sig)) → (hNb : allScaledNonBot u Δ = true) →
    (hNb' : allScaledNonBot u' Δ = true) →
    (δ : DeltaEnv (scaleDeltaCtx u Δ)) →
    coerceDeltaEnv (subCtxToScaled u' hu' Δ hNb') (coerceDeltaEnv (subCtxScaledLeft hAdd Δ hNb) δ) =
      coerceDeltaEnv (subCtxToScaled u hu Δ hNb) δ
  | [], _, _, .nil => rfl
  | ⟨_, ga, _⟩ :: rest, hAll, hAll', .cons v env => by
    have hP := Bool.and_eq_true _ _ |>.mp hAll
    have hP' := Bool.and_eq_true _ _ |>.mp hAll'
    have hNbGa : u.act ga ≠ .bot := of_decide_eq_true hP.1
    simp only [subCtxToScaled, subCtxScaledLeft, coerceDeltaEnv,
      coerceDeltaEnv_subCtxToScaled_comp hu hu' hAdd rest hP.2 hP'.2 env]
    congr 1
    revert hu hu' hAdd hNbGa v
    cases u <;> cases u' <;> cases u'' <;> cases ga <;>
      intro hu hu' hAdd hNbGa v <;>
      first | (exfalso; revert hu hu' hAdd hNbGa; decide) | rfl

private theorem coerceDeltaEnv_subCtxToScaled_comp_right {Sig : AlgSig} {u u' : UsageGrade}
    (hu : u = .one ∨ u = .omega) (hu' : u' = .one ∨ u' = .omega)
    (hAdd : u'''.add u' = u) :
    (Δ : List (BindEntry Sig)) → (hNb : allScaledNonBot u Δ = true) →
    (hNb' : allScaledNonBot u' Δ = true) →
    (δ : DeltaEnv (scaleDeltaCtx u Δ)) →
    coerceDeltaEnv (subCtxToScaled u' hu' Δ hNb') (coerceDeltaEnv (subCtxScaledRight hAdd Δ hNb) δ) =
      coerceDeltaEnv (subCtxToScaled u hu Δ hNb) δ
  | [], _, _, .nil => rfl
  | ⟨_, ga, _⟩ :: rest, hAll, hAll', .cons v env => by
    have hP := Bool.and_eq_true _ _ |>.mp hAll
    have hP' := Bool.and_eq_true _ _ |>.mp hAll'
    have hNbGa : u.act ga ≠ .bot := of_decide_eq_true hP.1
    simp only [subCtxToScaled, subCtxScaledRight, coerceDeltaEnv,
      coerceDeltaEnv_subCtxToScaled_comp_right hu hu' hAdd rest hP.2 hP'.2 env]
    congr 1
    revert hu hu' hAdd hNbGa v
    cases u <;> cases u' <;> cases u''' <;> cases ga <;>
      intro hu hu' hAdd hNbGa v <;>
      first | (exfalso; revert hu hu' hAdd hNbGa; decide) | rfl

/-- Value of the substituted head entry `EntryDenote ⟨a, g, secA⟩`:
for `u = .zero` (`g = .zero`), evaluates cleanly to `()`; for `u ∈ {.one, .omega}`,
evaluates `e_arg` under the coerced argument environment `coerceDeltaEnv (subCtxToScaled ...) δ_arg_u`. -/
@[expose] def headArgEntryVal {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    (u : UsageGrade) (g : FIPGrade) (hNbA : allScaledNonBot u Δ_arg = true)
    (hCov : usageCoversGrade u g = true)
    (δ_arg_u : DeltaEnv (scaleDeltaCtx u Δ_arg)) :
    EntryDenote (Sig := Sig) ⟨a, g, secA⟩ :=
  match u with
  | .zero =>
    have hg : g = .zero := by revert hCov; cases g <;> decide
    cast (by subst hg; rfl) ()
  | .one =>
    mkEntryVal g (evalExpr φ (coerceDeltaEnv (subCtxToScaled .one (Or.inl rfl) Δ_arg hNbA) δ_arg_u) e_arg)
  | .omega =>
    mkEntryVal g (evalExpr φ (coerceDeltaEnv (subCtxToScaled .omega (Or.inr rfl) Δ_arg hNbA) δ_arg_u) e_arg)
  | .bot => nomatch hCov

private theorem splitEntryVal_headArg_zero {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    {g g₁ g₂ : FIPGrade} (hNbA : allScaledNonBot .zero Δ_arg = true)
    (hCov : usageCoversGrade .zero g = true)
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (δ : DeltaEnv (scaleDeltaCtx .zero Δ_arg)) :
    let hZ : g₁ = .zero ∧ g₂ = .zero := by revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
    splitEntryVal hNb hSub (headArgEntryVal φ e_arg .zero g hNbA hCov δ) =
      (headArgEntryVal φ e_arg .zero g₁ hNbA (by simp [usageCoversGrade, hZ.1])
        (coerceDeltaEnv (subCtxScaledLeft (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl Δ_arg hNbA) δ),
       headArgEntryVal φ e_arg .zero g₂ hNbA (by simp [usageCoversGrade, hZ.2])
        (coerceDeltaEnv (subCtxScaledRight (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl Δ_arg hNbA) δ)) := by
  revert hCov hNb hSub
  cases g <;> cases g₁ <;> cases g₂ <;> intro hCov hNb hSub <;>
    first | (exfalso; revert hCov hNb hSub; decide) | rfl

private theorem splitEntryVal_headArg_one_leftZero {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    {g g₂ : FIPGrade} (hNbA : allScaledNonBot .one Δ_arg = true)
    (hCov : usageCoversGrade .one g = true)
    (hNb : FIPGrade.zero.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (FIPGrade.zero.add g₂) g)
    (hC2 : usageCoversGrade .one g₂ = true)
    (δ : DeltaEnv (scaleDeltaCtx .one Δ_arg)) :
    have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA).1
    splitEntryVal hNb hSub (headArgEntryVal φ e_arg .one g hNbA hCov δ) =
      (headArgEntryVal φ e_arg .zero .zero hNb0 rfl
        (coerceDeltaEnv (subCtxScaledLeft (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA) δ),
       headArgEntryVal φ e_arg .one g₂ hNbA hC2
        (coerceDeltaEnv (subCtxScaledRight (u := .one) (u₁ := .zero) (u₂ := .one) rfl Δ_arg hNbA) δ)) := by
  have hComp := coerceDeltaEnv_subCtxToScaled_comp_right (u := .one) (u' := .one) (u''' := .zero)
    (Or.inl rfl) (Or.inl rfl) rfl Δ_arg hNbA hNbA δ
  simp only [headArgEntryVal, hComp]
  revert hCov hNb hSub hC2
  cases g <;> cases g₂ <;> intro hCov hNb hSub hC2 <;>
    first | (exfalso; revert hCov hNb hSub hC2; decide) | rfl

private theorem splitEntryVal_headArg_one_rightZero {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    {g g₁ : FIPGrade} (hNbA : allScaledNonBot .one Δ_arg = true)
    (hCov : usageCoversGrade .one g = true)
    (hNb : g₁.add .zero ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add .zero) g)
    (hC1 : usageCoversGrade .one g₁ = true)
    (δ : DeltaEnv (scaleDeltaCtx .one Δ_arg)) :
    have hNb0 := (allScaledNonBot_of_add (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA).2
    splitEntryVal hNb hSub (headArgEntryVal φ e_arg .one g hNbA hCov δ) =
      (headArgEntryVal φ e_arg .one g₁ hNbA hC1
        (coerceDeltaEnv (subCtxScaledLeft (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA) δ),
       headArgEntryVal φ e_arg .zero .zero hNb0 rfl
        (coerceDeltaEnv (subCtxScaledRight (u := .one) (u₁ := .one) (u₂ := .zero) rfl Δ_arg hNbA) δ)) := by
  have hComp := coerceDeltaEnv_subCtxToScaled_comp (u := .one) (u' := .one) (u'' := .zero)
    (Or.inl rfl) (Or.inl rfl) rfl Δ_arg hNbA hNbA δ
  simp only [headArgEntryVal, hComp]
  revert hCov hNb hSub hC1
  cases g <;> cases g₁ <;> intro hCov hNb hSub hC1 <;>
    first | (exfalso; revert hCov hNb hSub hC1; decide) | rfl

private theorem splitEntryVal_headArg_omega {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    {g g₁ g₂ : FIPGrade} (hNbA : allScaledNonBot .omega Δ_arg = true)
    (hCov : usageCoversGrade .omega g = true)
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (hC1 : usageCoversGrade .omega g₁ = true) (hC2 : usageCoversGrade .omega g₂ = true)
    (δ : DeltaEnv (scaleDeltaCtx .omega Δ_arg)) :
    splitEntryVal hNb hSub (headArgEntryVal φ e_arg .omega g hNbA hCov δ) =
      (headArgEntryVal φ e_arg .omega g₁ hNbA hC1
        (coerceDeltaEnv (subCtxScaledLeft (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl Δ_arg hNbA) δ),
       headArgEntryVal φ e_arg .omega g₂ hNbA hC2
        (coerceDeltaEnv (subCtxScaledRight (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl Δ_arg hNbA) δ)) := by
  have hCompL := coerceDeltaEnv_subCtxToScaled_comp (u := .omega) (u' := .omega) (u'' := .omega)
    (Or.inr rfl) (Or.inr rfl) rfl Δ_arg hNbA hNbA δ
  have hCompR := coerceDeltaEnv_subCtxToScaled_comp_right (u := .omega) (u' := .omega) (u''' := .omega)
    (Or.inr rfl) (Or.inr rfl) rfl Δ_arg hNbA hNbA δ
  simp only [headArgEntryVal, hCompL, hCompR]
  revert hCov hNb hSub hC1 hC2
  cases g <;> cases g₁ <;> cases g₂ <;> intro hCov hNb hSub hC1 hC2 <;>
    first | (exfalso; revert hCov hNb hSub hC1 hC2; decide) | rfl

private theorem lookupDelta_headArg_here {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg Δ_rest : List (BindEntry Sig)} {a : Ty Sig} {secA sec : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA)
    {u : UsageGrade} {g : FIPGrade} (hNbA : allScaledNonBot u Δ_arg = true)
    (hCov : usageCoversGrade u g = true)
    (hLin : FIPGrade.SubFIP .lin g) (hSec : secA.le sec = true) (uRest : UnusedCtx Δ_rest)
    (δ_arg_u : DeltaEnv (scaleDeltaCtx u Δ_arg)) (δ_rest : DeltaEnv Δ_rest) :
    let hu : u = .one ∨ u = .omega := usage_one_or_omega_of_sub_lin hCov hLin
    lookupDelta (.cons (headArgEntryVal φ e_arg u g hNbA hCov δ_arg_u) δ_rest)
      (.here hLin hSec uRest) =
    evalExpr φ (coerceDeltaEnv (subCtxToScaled u hu Δ_arg hNbA) δ_arg_u) e_arg := by
  cases u with
  | zero => exfalso; revert hCov hLin; cases g <;> decide
  | bot => nomatch hCov
  | one =>
    dsimp only [headArgEntryVal]
    revert hCov hLin
    cases g <;> intro hCov hLin <;>
      first | (exfalso; revert hCov hLin; decide) | rfl
  | omega =>
    dsimp only [headArgEntryVal]
    revert hCov hLin
    cases g <;> intro hCov hLin <;>
      first | (exfalso; revert hCov hLin; decide) | rfl

/-- **General Graded Left-Module `Δ`-Head Substitution Soundness (`substDeltaHead_sound`):**
Across ALL usage grades `u ∈ {.zero, .one, .omega}`, ALL covered head grades `g` (`.zero`, `.lin`,
`.linExact`, `.omega`, `.uniq`), and ANY non-empty frame `Δ_rest` split against `scaleDeltaCtx u Δ_arg`
via `spTot`, substituting `e_arg` preserves exact `evalExpr` semantics! -/
theorem substDeltaHead_sound {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a : Ty Sig} {secA : SecrecyLabel}
    (φ : PhiEnv Φ) (e_arg : Expr Sig Φ Δ_arg a secA) :
    {u : UsageGrade} → {g : FIPGrade} → {Δ_rest Δ_total : List (BindEntry Sig)} →
    {ty : Ty Sig} → {sec : SecrecyLabel} →
    (hNbA : allScaledNonBot u Δ_arg = true) →
    (hCov : usageCoversGrade u g = true) →
    (spTot : SplitCtx (scaleDeltaCtx u Δ_arg) Δ_rest Δ_total) →
    (δ_total : DeltaEnv Δ_total) →
    (e : Expr Sig Φ (⟨a, g, secA⟩ :: Δ_rest) ty sec) →
    evalExpr φ δ_total (substDeltaHead e_arg hNbA hCov spTot e) =
      evalExpr φ
        (.cons (headArgEntryVal φ e_arg u g hNbA hCov (splitDeltaEnv spTot δ_total).1)
               (splitDeltaEnv spTot δ_total).2) e
  | _, _, _, _, _, _, _, _, _, _, .litUnit _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .litBool _ _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .litWord _ _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .litAddr _ _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .litCap _ _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .litAlg _ _ _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .phiVar _ _ => rfl
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .deltaVar (.here hLin hSec uRest) => by
    simp only [substDeltaHead, evalExpr,
      coerceExpr_eval_eq (subCtxLeftOfSplitUnused spTot uRest),
      coerceExpr_eval_eq (subCtxToScaled u (usage_one_or_omega_of_sub_lin hCov hLin) Δ_arg hNbA),
      coerceDeltaEnv_leftOfSplitUnused spTot uRest δ_total]
    exact (lookupDelta_headArg_here φ e_arg hNbA hCov hLin hSec uRest _ _).symm
  | u, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .deltaVar (.there hDrop vRest) => by
    simp only [substDeltaHead, evalExpr, lookupDelta,
      lookupDelta_coerceDeltaVar,
      coerceDeltaEnv_rightOfSplitUnused spTot
        (unusedScaledCtx u (usage_zero_or_omega_of_sub_zero hCov hDrop) Δ_arg hNbA) δ_total]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .weakenSec _ e =>
    substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .bvBin op (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .bvUlt (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .wordToAddr base => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total base]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .addrOffset _ base => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total base]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .algNeg e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .algScale _ e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .algBin op (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .pair (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) a' b' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .inl e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .inr e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .readCommitted e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .virtLift _ e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .virtPullbackLin _ e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .virtAdd (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) u' v' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | u, g, _, _, _, _, hNbA, hCov, spTot, δ_total, .virtMul (.cons (g₁ := g₁) (g₂ := g₂) hNb hSub spRest) u' v' => by
    cases u with
    | bot => nomatch hCov
    | zero =>
      have hEval := reassocUsageSplits_eval (u := .zero) (u₁ := .zero) (u₂ := .zero) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_zero φ e_arg hNbA hCov hNb hSub (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
    | one =>
      dsimp only [substDeltaHead]
      by_cases h1 : g₁ = .zero
      · subst h1
        have hC2 : usageCoversGrade .one g₂ = true := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact h.2.2
            | inr h => cases h with
              | inl h => cases h.2.1
              | inr h => cases h.1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .zero) (u₂ := .one) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_leftZero φ e_arg hNbA hCov hNb hSub hC2 (splitDeltaEnv spTot δ_total).1
        simp only [↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
      · have hC1 : usageCoversGrade .one g₁ = true ∧ g₂ = .zero := by
          cases usage_split_choice hCov hNb hSub with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => exact absurd h.2.1 h1
            | inr h => cases h with
              | inl h => exact h.2
              | inr h => cases h.1
        obtain ⟨hC1', rfl⟩ := hC1
        have hEval := reassocUsageSplits_eval (u := .one) (u₁ := .one) (u₂ := .zero) rfl hNbA spTot spRest δ_total
        have hHead := splitEntryVal_headArg_one_rightZero φ e_arg hNbA hCov hNb hSub hC1' (splitDeltaEnv spTot δ_total).1
        simp only [h1, ↓reduceDIte, evalExpr]
        rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
        dsimp only [splitDeltaEnv]
        rw [hEval.1, hEval.2, hHead]
    | omega =>
      have hOm : usageCoversGrade .omega g₁ = true ∧ usageCoversGrade .omega g₂ = true := by
        revert hCov hNb hSub; cases g <;> cases g₁ <;> cases g₂ <;> decide
      have hEval := reassocUsageSplits_eval (u := .omega) (u₁ := .omega) (u₂ := .omega) rfl hNbA spTot spRest δ_total
      have hHead := splitEntryVal_headArg_omega φ e_arg hNbA hCov hNb hSub hOm.1 hOm.2 (splitDeltaEnv spTot δ_total).1
      dsimp only [substDeltaHead, evalExpr]
      rw [substDeltaHead_sound φ e_arg, substDeltaHead_sound φ e_arg]
      dsimp only [splitDeltaEnv]
      rw [hEval.1, hEval.2, hHead]
  | _, _, _, _, _, _, hNbA, hCov, spTot, δ_total, .forceVirt e => by
    simp only [substDeltaHead, evalExpr, substDeltaHead_sound φ e_arg hNbA hCov spTot δ_total e]

/-- Direct corollary specializing `substDeltaHead_sound` to a `UsageGrade.one`-scaled singleton
linear consumer `e : Expr Sig Φ [⟨a, g, secA⟩] ty sec` (`g ∈ {.lin, .linExact}`). -/
@[expose] def substSingleDeltaVar {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a ty : Ty Sig} {secA sec : SecrecyLabel}
    (hNonBot : allScaledNonBot .one Δ_arg = true)
    (arg : Expr Sig Φ Δ_arg a secA)
    {g : FIPGrade} (hg : isLinearSingleGrade g = true)
    (e : Expr Sig Φ [⟨a, g, secA⟩] ty sec) : Expr Sig Φ (scaleDeltaCtx .one Δ_arg) ty sec :=
  have sp : SplitCtx (scaleDeltaCtx .one Δ_arg) (zeroizeCtx Δ_arg) (scaleDeltaCtx .one Δ_arg) :=
    let rec go : (Δ : List (BindEntry Sig)) → allScaledNonBot .one Δ = true →
        SplitCtx (scaleDeltaCtx .one Δ) (zeroizeCtx Δ) (scaleDeltaCtx .one Δ)
      | [], _ => .nil
      | ⟨_, g', _⟩ :: r, hAll =>
        let hP := Bool.and_eq_true _ _ |>.mp hAll
        have hNb : g'.add .zero ≠ .bot := by rw [FIPGrade.zero_add]; exact of_decide_eq_true hP.1
        have hSub : FIPGrade.SubFIP (g'.add .zero) g' := by rw [FIPGrade.zero_add]; exact FIPGrade.sub_refl g'
        .cons hNb hSub (go r hP.2)
    go Δ_arg hNonBot
  substDeltaHead arg hNonBot hg sp (frameUnusedDeltaExpr (unusedOfZeroized Δ_arg) e)

theorem substSingleDeltaVar_sound {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ_arg : List (BindEntry Sig)} {a ty : Ty Sig} {secA sec : SecrecyLabel}
    (hNonBot : allScaledNonBot .one Δ_arg = true)
    (arg : Expr Sig Φ Δ_arg a secA)
    (φ : PhiEnv Φ) (δ_arg : DeltaEnv (scaleDeltaCtx .one Δ_arg))
    {g : FIPGrade} (hg : isLinearSingleGrade g = true)
    (e : Expr Sig Φ [⟨a, g, secA⟩] ty sec) :
    evalExpr φ δ_arg (substSingleDeltaVar hNonBot arg hg e) =
      evalExpr φ
        (.cons (mkEntryVal (ty := a) (sec := secA) g
          (evalExpr φ (coerceDeltaEnv (subCtxToScaled .one (Or.inl rfl) Δ_arg hNonBot) δ_arg) arg)) .nil) e := by
  unfold substSingleDeltaVar
  rw [substDeltaHead_sound]
  rw [show (.cons (headArgEntryVal φ arg .one g hNonBot hg _) _) =
      appendDeltaEnv (.cons (headArgEntryVal φ arg .one g hNonBot hg _) .nil) _ from rfl]
  rw [frameUnusedDeltaExpr_eval_eq (unusedOfZeroized Δ_arg) φ]
  have hSplit :
      (splitDeltaEnv
        ((let rec go : (Δ : List (BindEntry Sig)) → allScaledNonBot .one Δ = true →
            SplitCtx (scaleDeltaCtx .one Δ) (zeroizeCtx Δ) (scaleDeltaCtx .one Δ)
          | [], _ => .nil
          | ⟨_, g', _⟩ :: r, hAll =>
            let hP := Bool.and_eq_true _ _ |>.mp hAll
            have hNb : g'.add .zero ≠ .bot := by rw [FIPGrade.zero_add]; exact of_decide_eq_true hP.1
            have hSub : FIPGrade.SubFIP (g'.add .zero) g' := by rw [FIPGrade.zero_add]; exact FIPGrade.sub_refl g'
            .cons hNb hSub (go r hP.2)
          go Δ_arg hNonBot)) δ_arg).1 = δ_arg := by
    induction Δ_arg with
    | nil => cases δ_arg; rfl
    | cons hd tl ih =>
      cases hd with | mk ty' g' sec' =>
      cases δ_arg with | cons v env =>
      have hP := Bool.and_eq_true _ _ |>.mp hNonBot
      simp only [scaleDeltaCtx, zeroizeCtx, splitDeltaEnv]
      congr 1
      · cases g' <;> rfl
      · exact ih hP.2 env
  rw [hSplit]
  rfl

end Aurora.Meta.PolarizedMetatheory

end
