module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Conversion
public import Aurora.Core.JudgeSpec.ConvTape
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Intrinsic Dependent Polarized Adjoint Judgments Over `ABT(KernelOp)` -/

@[expose] def argStratum (σ : Stratum) (q : FIPGrade) : Stratum :=
  if σ == .zero || q == .zero then .zero else .one

@[expose] def effUsage (σ : Stratum) (q : FIPGrade) : UsageGrade :=
  if σ == .zero then .zero else usageOfGrade q

@[expose] def headDemandOk (σ : Stratum) (d q : FIPGrade) : Bool :=
  match σ with
  | .zero => d == .zero
  | .one  => subDemand d q

mutual
  /-- Intrinsic dependent polarized adjoint typing judgment `Ξ ; σ ; m ; γ ⊢ t : A` directly over
  `Aurora.Core.ABT.ABT` (`KernelOp`) for single-conclusion intuitionistic/substructural/ghost modes
  `m ∈ {.L, .M0, .G}` (`NoCoVars Ξ`). -/
  inductive HasType (E : GlobalEnv) (U : UnfoldSet) :
      DepCtx → Stratum → AuroraMode → FIPVec → ABT → ABT → Prop where
    | var {Ξ : DepCtx} {σ : Stratum} {m m₀ : AuroraMode} {i : Nat}
        {A₀ : ABT} {q₀ g : FIPGrade} {l : Nat} {gProp : Bool}
        (hNoCo : NoCoVars Ξ)
        (hMode : m ≠ .K)
        (hLookup : Ξ[i]? = some (.valVar A₀ m₀ q₀))
        (hSameMode : m₀ = m)
        (hFlow : AuroraMode.CanFlowRuntime m₀ m = true)
        (hqNotBot : q₀ ≠ .bot)
        (hgOk : (match σ with
                 | .zero => g == .zero
                 | .one  => decide (g ≠ .zero) && subDemand g q₀) = true)
        (hWfTy : HasType E U Ξ .zero m (zeroFVec Ξ.length)
                   (ABT.rename (· + (i + 1)) A₀) (mkUniv l gProp)) :
        HasType E U Ξ σ m
          (match σ with | .zero => zeroFVec Ξ.length | .one => unitFVec Ξ.length i g)
          (.bvar i) (ABT.rename (· + (i + 1)) A₀)
    | univ {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} (l : Nat) (isGhost : Bool)
        (hNoCo : NoCoVars Ξ)
        (hMode : m ≠ .K)
        (hGhostMode : (!isGhost || m == .G) = true) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkUniv l isGhost) (mkUniv (l + 1) false)
    | emptyTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkEmptyTy (mkUniv 0 false)
    | unitTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkUnitTy (mkUniv 0 false)
    | boolTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkBoolTy (mkUniv 0 false)
    | word64Ty {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkWord64Ty (mkUniv 0 false)
    | natTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkNatTy (mkUniv 0 false)
    | star {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkStar mkUnitTy
    | boolVal {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) (b : Bool) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkBool b) mkBoolTy
    | primLit {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) (w : UInt64) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkPrimLit w) mkWord64Ty
    | primBin {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec}
        (op : BinPrim64) {a b : ABT}
        (ha : HasType E U Ξ σ m γ₁ a mkWord64Ty)
        (hb : HasType E U Ξ σ m γ₂ b mkWord64Ty)
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ₁ γ₂)) :
        HasType E U Ξ σ m (addFVec γ₁ γ₂) (mkPrimBin op a b) mkWord64Ty
    | natZero {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        (hNoCo : NoCoVars Ξ) (hMode : m ≠ .K) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) mkNatZero mkNatTy
    | natSucc {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {n : ABT}
        (hn : HasType E U Ξ σ m γ n mkNatTy) :
        HasType E U Ξ σ m γ (mkNatSucc n) mkNatTy
    | sumTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {A B : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l₂ g)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkSumTy A B) (mkUniv (Nat.max l₁ l₂) g)
    | inl {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {A B a : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l₂ g))
        (ha : HasType E U Ξ σ m γ a A) :
        HasType E U Ξ σ m γ (mkInl A B a) (mkSumTy A B)
    | inr {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {A B b : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l₂ g))
        (hb : HasType E U Ξ σ m γ b B) :
        HasType E U Ξ σ m γ (mkInr A B b) (mkSumTy A B)
    | pi {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {q : FIPGrade}
        {A B : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkPi q A B) (mkUniv (Nat.max l₁ l₂) g)
    | lam {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {q d : FIPGrade}
        {A B body : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hHead : headDemandOk σ d q = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g))
        (hBody : HasType E U ((.valVar A m q) :: Ξ) σ m (d :: γ) body B) :
        HasType E U Ξ σ m γ (mkLam q A body) (mkPi q A B)
    | app {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
        {A B f a : ABT}
        (hq : q ≠ .bot)
        (hf : HasType E U Ξ σ m γ₁ f (mkPi q A B))
        (ha : HasType E U Ξ (argStratum σ q) m γ₂ a A)
        (hScaleOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂))) :
        HasType E U Ξ σ m (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) (mkApp q f a) (substAt 0 a B)
    | coPi {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {q : FIPGrade}
        {negA negB : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) negA (mkUniv l₁ false))
        (hB : HasType E U ((.valVar (mkCoThunkTy negA) m q) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) negB (mkUniv l₂ g)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkCoPi q negA negB) (mkUniv (Nat.max l₁ l₂) g)
    | coLam {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {q d : FIPGrade}
        {negA negB body : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hHead : headDemandOk σ d q = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) negA (mkUniv l₁ false))
        (hB : HasType E U ((.valVar (mkCoThunkTy negA) m q) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) negB (mkUniv l₂ g))
        (hBody : HasType E U ((.valVar (mkCoThunkTy negA) m q) :: Ξ) σ m (d :: γ) body negB) :
        HasType E U Ξ σ m γ (mkCoLam q negA body) (mkCoPi q negA negB)
    | coApp {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
        {negA negB coProc th : ABT}
        (hq : q ≠ .bot)
        (hf : HasType E U Ξ σ m γ₁ coProc (mkCoPi q negA negB))
        (ha : HasType E U Ξ (argStratum σ q) m γ₂ th (mkCoThunkTy negA))
        (hScaleOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂))) :
        HasType E U Ξ σ m (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂))
          (mkCoApp q coProc th) (substAt 0 th negB)
    | sigma {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {q : FIPGrade}
        {A B : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkSigma q A B) (mkUniv (Nat.max l₁ l₂) g)
    | pair {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
        {A B a b : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hq : q ≠ .bot)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g))
        (ha : HasType E U Ξ (argStratum σ q) m γ₁ a A)
        (hb : HasType E U Ξ σ m γ₂ b (substAt 0 a B))
        (hScaleOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₁))
        (hAddOk : ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ₁) γ₂)) :
        HasType E U Ξ σ m (addFVec (scaleFVec (effUsage σ q) γ₁) γ₂)
          (mkPair q A B a b) (mkSigma q A B)
    | letPair {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_b : FIPVec}
        {pol : SysDPolarity} {q d_a d_b : FIPGrade}
        {A B M scrut body : ABT} {l₁ l₂ l₃ : Nat} {g₁ g₂ : Bool}
        (hDep : m.capabilities.allowsDepElim = true)
        (hq : q ≠ .bot)
        (hHeadA : headDemandOk σ d_a q = true)
        (hHeadB : headDemandOk σ d_b .lin = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g₁))
        (hM : HasType E U ((.valVar (mkSigma q A B) m .lin) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) M (mkUniv l₃ g₂))
        (hScrut : HasType E U Ξ σ m γ_s scrut (mkSigma q A B))
        (hBody : HasType E U
                   ((.valVar B m .lin) :: (.valVar A m q) :: Ξ) σ m
                   (d_b :: d_a :: γ_b) body (pairMotiveABT q A B M))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ_s γ_b)) :
        HasType E U Ξ σ m (addFVec γ_s γ_b) (mkLetPair pol scrut M body) (substAt 0 scrut M)
    | eqTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {A u v : ABT} {l : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l g))
        (hu : HasType E U Ξ .zero m (zeroFVec Ξ.length) u A)
        (hv : HasType E U Ξ .zero m (zeroFVec Ξ.length) v A) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkEq A u v) (mkUniv l g)
    | refl {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {A u : ABT} {l : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l g))
        (hu : HasType E U Ξ .zero m (zeroFVec Ξ.length) u A) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkRefl A u) (mkEq A u u)
    /-- Typed `Word64` polynomial ring certificate (`CertCut 0`):
    `lhs₀` and `rhs₀` are certified `Cut`-free `isPurePrim64Term` ring expressions via
    `Judge.normPolyEq lhs₀ rhs₀ = true` (`normPolyEq_sound`), instantiated by `isSubstSafeABT`
    terms `θ` (permitting pure typed projections such as `mkIProjL m` under full-β reduction
    while statically excluding all effectful mode-`K` `μ`/`μ̃`/`downM0K` processes). -/
    | certRing64 {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {lhs rhs : ABT}
        (hL : HasType E U Ξ .zero m (zeroFVec Ξ.length) lhs mkWord64Ty)
        (hR : HasType E U Ξ .zero m (zeroFVec Ξ.length) rhs mkWord64Ty)
        (hRing : ∃ (lhs₀ rhs₀ : ABT) (θ : Nat → ABT),
                   (∀ i, isSubstSafeABT (θ i) = true) ∧
                   lhs = ABT.subst θ lhs₀ ∧
                   rhs = ABT.subst θ rhs₀ ∧
                   normPolyEq lhs₀ rhs₀ = true) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkCertRing64 lhs rhs) (mkEq mkWord64Ty lhs rhs)
    | eqElim {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {A u v scrutP motive reflBr : ABT} {l₁ l₂ : Nat} {g₁ g₂ : Bool}
        (hDep : m.capabilities.allowsDepElim = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁))
        (hu : HasType E U Ξ .zero m (zeroFVec Ξ.length) u A)
        (hv : HasType E U Ξ .zero m (zeroFVec Ξ.length) v A)
        (hP : HasType E U Ξ .zero m (zeroFVec Ξ.length) scrutP (mkEq A u v))
        (hM : HasType E U ((.valVar A m .zero) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) motive (mkUniv l₂ g₂))
        (hRefl : HasType E U Ξ σ m γ reflBr (substAt 0 u motive)) :
        HasType E U Ξ σ m γ (mkEqElim scrutP motive reflBr) (substAt 0 v motive)
    | isect {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {A B : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m .omega) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkIsect A B) (mkUniv (Nat.max l₁ l₂) g)
    | isectIntro {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {A B w p : ABT} {l₁ l₂ : Nat} {g : Bool}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g))
        (hB : HasType E U ((.valVar A m .omega) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g))
        (hw : HasType E U Ξ σ m γ w A)
        (hp : HasType E U Ξ σ m γ p (substAt 0 w B))
        (hErase : eraseABT w = eraseABT p) :
        HasType E U Ξ σ m γ (mkIPair A B w p) (mkIsect A B)
    | isectProjL {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A B tm : ABT}
        (hm : HasType E U Ξ σ m γ tm (mkIsect A B)) :
        HasType E U Ξ σ m γ (mkIProjL tm) A
    | isectProjR {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A B tm : ABT}
        (hm : HasType E U Ξ σ m γ tm (mkIsect A B)) :
        HasType E U Ξ σ m γ (mkIProjR tm) (substAt 0 (mkIProjL tm) B)
    | absurd {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {scrut C : ABT} {l : Nat} {g : Bool}
        (hScrut : HasType E U Ξ σ m γ scrut mkEmptyTy)
        (hC : HasType E U Ξ .zero m (zeroFVec Ξ.length) C (mkUniv l g)) :
        HasType E U Ξ σ m γ (mkAbsurd scrut (ABT.rename (· + 1) C)) C
    | unitElim {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_b : FIPVec}
        {scrut M starBr : ABT} {l : Nat} {g : Bool}
        (hDep : m.capabilities.allowsDepElim = true)
        (hM : HasType E U ((.valVar mkUnitTy m .omega) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) M (mkUniv l g))
        (hScrut : HasType E U Ξ σ m γ_s scrut mkUnitTy)
        (hBr : HasType E U Ξ σ m γ_b starBr (substAt 0 mkStar M))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ_s γ_b)) :
        HasType E U Ξ σ m (addFVec γ_s γ_b) (mkUnitElim scrut M starBr) (substAt 0 scrut M)
    | boolIf {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
        {pol : SysDPolarity} {scrut C tBr fBr : ABT} {l : Nat} {g : Bool}
        (hC : HasType E U Ξ .zero m (zeroFVec Ξ.length) C (mkUniv l g))
        (hScrut : HasType E U Ξ σ m γ_s scrut mkBoolTy)
        (hT : HasType E U Ξ σ m γ_br tBr C)
        (hF : HasType E U Ξ σ m γ_br fBr C)
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br)) :
        HasType E U Ξ σ m (addFVec γ_s γ_br)
          (mkBoolElim pol scrut (ABT.rename (· + 1) C) tBr fBr) C
    | boolElim {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
        {pol : SysDPolarity} {scrut M tBr fBr : ABT} {l : Nat} {g : Bool}
        (hDep : m.capabilities.allowsDepElim = true)
        (hM : HasType E U ((.valVar mkBoolTy m .omega) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) M (mkUniv l g))
        (hScrut : HasType E U Ξ σ m γ_s scrut mkBoolTy)
        (hT : HasType E U Ξ σ m γ_br tBr (substAt 0 (mkBool true) M))
        (hF : HasType E U Ξ σ m γ_br fBr (substAt 0 (mkBool false) M))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br)) :
        HasType E U Ξ σ m (addFVec γ_s γ_br) (mkBoolElim pol scrut M tBr fBr) (substAt 0 scrut M)
    | sumElim {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
        {pol : SysDPolarity} {d_l d_r : FIPGrade}
        {A B M scrut lBr rBr : ABT} {l₁ l₂ l₃ : Nat} {g₁ g₂ : Bool}
        (hDep : m.capabilities.allowsDepElim = true)
        (hHeadL : headDemandOk σ d_l .lin = true)
        (hHeadR : headDemandOk σ d_r .lin = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁))
        (hB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l₂ g₁))
        (hM : HasType E U ((.valVar (mkSumTy A B) m .lin) :: Ξ) .zero m
                (.zero :: zeroFVec Ξ.length) M (mkUniv l₃ g₂))
        (hScrut : HasType E U Ξ σ m γ_s scrut (mkSumTy A B))
        (hL : HasType E U ((.valVar A m .lin) :: Ξ) σ m (d_l :: γ_br) lBr (inlMotiveABT A B M))
        (hR : HasType E U ((.valVar B m .lin) :: Ξ) σ m (d_r :: γ_br) rBr (inrMotiveABT A B M))
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br)) :
        HasType E U Ξ σ m (addFVec γ_s γ_br) (mkSumElim pol scrut M lBr rBr) (substAt 0 scrut M)
    | cut {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_p γ_c : FIPVec}
        {pol : SysDPolarity} {q d : FIPGrade} {p A B consBody : ABT} {l₁ l₂ : Nat} {g₁ g₂ : Bool}
        (hq : q ≠ .bot)
        (hHead : headDemandOk σ d q = true)
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁))
        (hB : HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g₂))
        (hp : HasType E U Ξ (argStratum σ q) m γ_p p A)
        (hCons : HasType E U ((.valVar A m q) :: Ξ) σ m (d :: γ_c) consBody B)
        (hScaleOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ_p))
        (hAddOk : ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ_p) γ_c)) :
        HasType E U Ξ σ m (addFVec (scaleFVec (effUsage σ q) γ_p) γ_c)
          (mkCut pol p A consBody) (substAt 0 p B)
    | upM0LTy {Ξ : DepCtx} {σ : Stratum} {A : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero .L (zeroFVec Ξ.length) A (mkUniv l false)) :
        HasType E U Ξ σ .M0 (zeroFVec Ξ.length) (mkShift .upM0L A) (mkUniv l false)
    | upM0L {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {t A : ABT}
        (ht : HasType E U Ξ σ .L γ t A) :
        HasType E U Ξ σ .M0 γ (mkShift .upM0L t) (mkShift .upM0L A)
    | downM0L {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {v A : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero .L (zeroFVec Ξ.length) A (mkUniv l false))
        (hv : HasType E U Ξ σ .M0 γ v (mkShift .upM0L A)) :
        HasType E U Ξ σ .L γ (mkShift .downM0L v) A
    | upM0KTy {Ξ : DepCtx} {σ : Stratum} {A : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false)) :
        HasType E U Ξ σ .M0 (zeroFVec Ξ.length) (mkShift .upM0K A) (mkUniv l false)
    | upM0K {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT} {l : Nat}
        (hNoCo : NoCoVars Ξ)
        (hA : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false))
        (hP : HasKProducer E U Ξ σ γ P A) :
        HasType E U Ξ σ .M0 γ (mkShift .upM0K P) (mkShift .upM0K A)
    | coThunkTy {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {negA : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) negA (mkUniv l false)) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (mkCoThunkTy negA) (mkUniv l false)
    | coThunk {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {C negA : ABT} {l : Nat}
        (hNoCo : NoCoVars Ξ)
        (hA : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) negA (mkUniv l false))
        (hC : HasKConsumer E U Ξ σ γ C negA) :
        HasType E U Ξ σ .M0 γ (mkCoThunk C) (mkCoThunkTy negA)
    | upGM0Ty {Ξ : DepCtx} {σ : Stratum} {A : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false)) :
        HasType E U Ξ σ .G (zeroFVec Ξ.length) (mkShift .upGM0 A) (mkUniv l true)
    | upGM0 {Ξ : DepCtx} {σ : Stratum} {t A : ABT} {l : Nat}
        (hA : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false))
        (ht : HasType E U Ξ .zero .M0 (zeroFVec Ξ.length) t A) :
        HasType E U Ξ σ .G (zeroFVec Ξ.length) (mkShift .upGM0 t) (mkShift .upGM0 A)
    | constGlobal {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode}
        {sym : SymRef} {body ty : ABT} {envSealed : Bool}
        (hNoCo : NoCoVars Ξ)
        (hMode : m ≠ .K)
        (hDef : E sym.id = some (body, envSealed))
        (hFlow : AuroraMode.CanFlowRuntime sym.mode m = true)
        (hClosedBody : (summaryOf body).looseB = false)
        (hClosedTy : (summaryOf ty).looseB = false)
        (hBody : HasType E U [] σ m [] body ty) :
        HasType E U Ξ σ m (zeroFVec Ξ.length) (.node (.Const sym) .nil) ty
    | subUsage {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ' γ : FIPVec} {t A : ABT}
        (ht : HasType E U Ξ σ m γ' t A)
        (hSub : SubFVec σ Ξ.length γ' γ) :
        HasType E U Ξ σ m γ t A
    | subType {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
        {t A B : ABT} {l : Nat} {g : Bool}
        (ht : HasType E U Ξ σ m γ t A)
        (hSub : SubTypeABT E U A B)
        (hWfB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l g)) :
        HasType E U Ξ σ m γ t B

  /-- Multi-conclusion classical mode-`K` producer sequent judgment `Ξ ; σ ; γ ⊢_K P ↑ A`
  (where `.coVar` entries in `Ξ` represent the classical right-hand continuation context `Δ`). -/
  inductive HasKProducer (E : GlobalEnv) (U : UnfoldSet) :
      DepCtx → Stratum → FIPVec → ABT → ABT → Prop where
    | valToK {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {v A : ABT}
        (hm : m = .L ∨ m = .M0)
        (hv : HasType E U (eraseCoVarsToZero Ξ) σ m γ v A) :
        HasKProducer E U Ξ σ γ v A
    | forceM0K {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {V A : ABT} {l : Nat}
        (hA : HasType E U (eraseCoVarsToZero Ξ) .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false))
        (hV : HasType E U (eraseCoVarsToZero Ξ) σ .M0 γ V (mkShift .upM0K A)) :
        HasKProducer E U Ξ σ γ (mkShift .downM0K V) A
    | mu {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {A cmd : ABT} {l : Nat}
        (hA : HasType E U (eraseCoVarsToZero Ξ) .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false))
        (hCmd : HasKCmd E U ((.coVar A) :: Ξ) σ (.zero :: γ) cmd) :
        HasKProducer E U Ξ σ γ (mkMu A cmd) A
    | subUsage {Ξ : DepCtx} {σ : Stratum} {γ' γ : FIPVec} {P A : ABT}
        (hP : HasKProducer E U Ξ σ γ' P A)
        (hSub : SubFVec σ Ξ.length γ' γ) :
        HasKProducer E U Ξ σ γ P A

  /-- Multi-conclusion classical mode-`K` consumer sequent judgment `Ξ ; σ ; γ ⊢_K C ↓ A`
  (supporting full right-hand `W_R, C_R` over `.coVar` continuation slots in `Δ` and `μ̃` binding). -/
  inductive HasKConsumer (E : GlobalEnv) (U : UnfoldSet) :
      DepCtx → Stratum → FIPVec → ABT → ABT → Prop where
    | coVar {Ξ : DepCtx} {σ : Stratum} {i : Nat} {A₀ : ABT} {l : Nat}
        (hLookup : Ξ[i]? = some (.coVar A₀))
        (hWfA : HasType E U (eraseCoVarsToZero Ξ) .zero .M0 (zeroFVec Ξ.length)
                  (ABT.rename (· + (i + 1)) A₀) (mkUniv l false)) :
        HasKConsumer E U Ξ σ (zeroFVec Ξ.length) (.bvar i) (ABT.rename (· + (i + 1)) A₀)
    | muTilde {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {q d : FIPGrade} {A cmd : ABT} {l : Nat}
        (hq : q ≠ .bot)
        (hHead : headDemandOk σ d q = true)
        (hA : HasType E U (eraseCoVarsToZero Ξ) .zero .M0 (zeroFVec Ξ.length) A (mkUniv l false))
        (hCmd : HasKCmd E U ((.valVar A .M0 q) :: Ξ) σ (d :: γ) cmd) :
        HasKConsumer E U Ξ σ γ (mkMuTilde A cmd) A
    | subUsage {Ξ : DepCtx} {σ : Stratum} {γ' γ : FIPVec} {C A : ABT}
        (hC : HasKConsumer E U Ξ σ γ' C A)
        (hSub : SubFVec σ Ξ.length γ' γ) :
        HasKConsumer E U Ξ σ γ C A

  /-- Classical mode-`K` $\mu\tilde{\mu}$ command judgment `Ξ ; σ ; γ ⊢_K ⟨P | A : pol | C⟩`. -/
  inductive HasKCmd (E : GlobalEnv) (U : UnfoldSet) :
      DepCtx → Stratum → FIPVec → ABT → Prop where
    | cutCmd {Ξ : DepCtx} {σ : Stratum} {γ₁ γ₂ : FIPVec} {pol : SysDPolarity} {P A C : ABT}
        (hP : HasKProducer E U Ξ σ γ₁ P A)
        (hC : HasKConsumer E U Ξ σ γ₂ C A)
        (hAddOk : ValidFVec σ Ξ.length (addFVec γ₁ γ₂)) :
        HasKCmd E U Ξ σ (addFVec γ₁ γ₂) (mkKCmdCut pol P A C)
    | haltCmd {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P : ABT}
        (hP : HasKProducer E U Ξ σ γ P mkWord64Ty) :
        HasKCmd E U Ξ σ γ (mkKCmdHalt P)
    | subUsage {Ξ : DepCtx} {σ : Stratum} {γ' γ : FIPVec} {cmd : ABT}
        (hCmd : HasKCmd E U Ξ σ γ' cmd)
        (hSub : SubFVec σ Ξ.length γ' γ) :
        HasKCmd E U Ξ σ γ cmd
end

/-- Induction on single-conclusion derivations. Effects under a thunk
are opaque to this eliminator. Specializing the other three motives here
also disambiguates the four separate subUsage cases of the mutual recursor. -/
abbrev HasType.induct {E : GlobalEnv} {U : UnfoldSet}
    {motive : ∀ Ξ σ m γ t A, HasType E U Ξ σ m γ t A → Prop} :=
  fun var univ emptyTy unitTy boolTy word64Ty natTy star boolVal primLit primBin
      natZero natSucc sumTy inl inr pi lam app coPi coLam
      coApp sigma pair letPair eqTy refl certRing64 eqElim isect isectIntro
      isectProjL isectProjR absurd unitElim boolIf boolElim sumElim cut upM0LTy
      upM0L downM0L upM0KTy upM0K coThunkTy coThunk upGM0Ty
      upGM0 constGlobal subUsage subType =>
    @HasType.rec E U motive (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      var univ emptyTy unitTy boolTy word64Ty natTy star boolVal primLit primBin
      natZero natSucc sumTy inl inr pi lam app coPi coLam
      coApp sigma pair letPair eqTy refl certRing64 eqElim isect isectIntro
      isectProjL isectProjR absurd unitElim boolIf boolElim sumElim cut upM0LTy
      upM0L downM0L upM0KTy upM0K coThunkTy coThunk upGM0Ty
      upGM0 constGlobal subUsage subType
      (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)

/-! ### Closed Zero-Binder Witnesses for `aurora-lint` Gate 4 (`dragons-net`) -/

@[expose] def emptyGlobalEnv : GlobalEnv := fun _ => none
@[expose] def emptyUnfoldSet : UnfoldSet := fun _ => false

theorem subFVec_witness : SubFVec .one 1 [.lin] [.omega] :=
  .cons rfl .nil

theorem validFVec_witness : ValidFVec .one 1 [.omega] :=
  .cons rfl .nil

theorem noCoVars_witness : NoCoVars [.valVar mkWord64Ty .M0 .omega] :=
  trivial

theorem stepABT_witness :
    StepABT emptyGlobalEnv emptyUnfoldSet
      (mkPrimBin .add (mkPrimLit 2) (mkPrimLit 3)) (mkPrimLit 5) :=
  .prim64Bin .add 2 3

theorem parRedABT_witness :
    ParRedABT emptyGlobalEnv emptyUnfoldSet mkWord64Ty mkWord64Ty :=
  .refl mkWord64Ty

theorem parRedKids_witness :
    ParRedKids emptyGlobalEnv emptyUnfoldSet (.cons 0 mkWord64Ty .nil) (.cons 0 mkWord64Ty .nil) :=
  .cons 0 (.refl mkWord64Ty) .nil

theorem parStepsABT_witness :
    ParStepsABT emptyGlobalEnv emptyUnfoldSet mkWord64Ty mkWord64Ty :=
  .refl mkWord64Ty

theorem convABT_witness :
    ConvABT emptyGlobalEnv emptyUnfoldSet mkWord64Ty mkWord64Ty :=
  .refl mkWord64Ty

theorem subTypeABT_witness :
    SubTypeABT emptyGlobalEnv emptyUnfoldSet (mkUniv 0 false) (mkUniv 1 false) :=
  .univCumul (.refl _) (.refl _) (Nat.zero_le 1)

theorem hasType_witness :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (mkPrimLit 42) mkWord64Ty :=
  .primLit (Ξ := []) (m := .M0) trivial (by decide) 42

theorem hasKProducer_witness :
    HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] (mkPrimLit 42) mkWord64Ty :=
  .valToK (Or.inr rfl) hasType_witness

theorem hasKConsumer_witness :
    HasKConsumer emptyGlobalEnv emptyUnfoldSet [.coVar mkWord64Ty] .one [.zero] (.bvar 0) mkWord64Ty :=
  .coVar (Ξ := [.coVar mkWord64Ty]) (i := 0) (A₀ := mkWord64Ty) (l := 0) rfl
    (.word64Ty (Ξ := [.valVar mkUnitTy .M0 .zero]) (m := .M0) trivial (by decide))

theorem haltViaCoVar (σ : Stratum) (w : UInt64) :
    HasKCmd emptyGlobalEnv emptyUnfoldSet [.coVar mkWord64Ty] σ [.zero]
      (mkKCmdCut .pos (mkPrimLit w) mkWord64Ty (.bvar 0)) :=
  .cutCmd (γ₁ := [.zero]) (γ₂ := [.zero])
    (.valToK (m := .M0) (.inr rfl)
      (.primLit (Ξ := [.valVar mkUnitTy .M0 .zero]) trivial (by decide) w))
    (.coVar (i := 0) (A₀ := mkWord64Ty) (l := 0) rfl
      (.word64Ty (Ξ := [.valVar mkUnitTy .M0 .zero]) trivial (by decide)))
    (validFVec_zeroFVec σ 1)

theorem hasKCmd_witness :
    HasKCmd emptyGlobalEnv emptyUnfoldSet [.coVar mkWord64Ty] .one [.zero]
      (mkKCmdCut .pos (mkPrimLit 42) mkWord64Ty (.bvar 0)) :=
  haltViaCoVar .one 42

end Aurora.Core.DependentTyping

end
