module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Constructors
public import Aurora.Core.JudgeSpec
public import Aurora.Core.Syntax
import all Aurora.Core.ABTAndCAM

/-!
# Scope-preserving embedding of intrinsic syntax

Both variable spaces use one de Bruijn telescope in the target. Each edge
under a binder shifts the maps for *both* spaces and introduces fresh indices
only in the space the source constructor extends.
-/

public section
namespace Aurora.Core.Levitation
open Aurora.Core Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.DependentTyping
open Aurora.Core.Judge (mkPrimLit mkPrimBin)

@[expose] def shiftScopeMap (k : Nat) (m : List Nat) : List Nat :=
  m.map (· + k)

@[expose] def pushScope1 (m : List Nat) : List Nat :=
  0 :: shiftScopeMap 1 m

@[expose] def pushScope2 (m : List Nat) : List Nat :=
  0 :: 1 :: shiftScopeMap 2 m

/-! ## 4. Collapsing `Aurora.Core.Syntax.{Ty, Expr, Term}` Into `ABT(KernelOp)` -/

/-- Embed all 12 sorts of `Syntax.Ty Sig` into `ABT(KernelOp)` (`regId` indexes `Sig.Regime`). -/
@[expose] def embedSyntaxTyToABT {Sig : AlgSig} (regId : Sig.Regime → Nat) : Syntax.Ty Sig → ABT
  | .unit         => mkUnitTy
  | .bool         => mkBoolTy
  | .word w       => if w == 64 then mkWord64Ty else .node (.Data (700 + w) 0) .nil
  | .addr         => .node (.Data 701 0) .nil
  | .cap          => .node (.Data 702 0) .nil
  | .alg r        => .node (.Data (800 + regId r) 0) .nil
  | .prod a b     => .node (.Data 710 2) (.cons 0 (embedSyntaxTyToABT regId a) (.cons 0 (embedSyntaxTyToABT regId b) .nil))
  | .sum a b      => mkSumTy (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b)
  | .downPos a    => mkShift .downPos (embedSyntaxTyToABT regId a)
  | .upNeg r      => mkShift .upNeg (.node (.Data (800 + regId r) 0) .nil)
  | .sharedNeed a => mkShift .downNeed (embedSyntaxTyToABT regId a)
  | .coCut a b    => .node (.Data 711 2) (.cons 0 (embedSyntaxTyToABT regId a) (.cons 0 (embedSyntaxTyToABT regId b) .nil))

/-- Exact 1-to-1 correspondence between `Syntax.BvBinOp` and `ABT.BinPrim64`. -/
@[expose] def embedBvBinOp : Syntax.BvBinOp → ABT.BinPrim64
  | .add    => .add
  | .sub    => .sub
  | .mul    => .mul
  | .bitXor => .bitXor
  | .bitAnd => .bitAnd

@[expose] def embedAlgBinTag : Syntax.AlgBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2

/-- Positional index of a `PhiVar Φ ty sec` in `Φ`. -/
@[expose] def phiVarToIdx {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → {ty : Syntax.Ty Sig} → {sec : SecrecyLabel} →
    Syntax.PhiVar Φ ty sec → Nat
  | _, _, _, .here _  => 0
  | _, _, _, .there v => phiVarToIdx v + 1

theorem phiVarToIdx_lt {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → {ty : Syntax.Ty Sig} → {sec : SecrecyLabel} →
    (v : Syntax.PhiVar Φ ty sec) → phiVarToIdx v < Φ.length
  | _ :: _, _, _, .here _  => Nat.zero_lt_succ _
  | _ :: _, _, _, .there v => Nat.succ_lt_succ (phiVarToIdx_lt v)

/-- Positional index of a `DeltaVar Δ ty sec` in `Δ`. -/
@[expose] def deltaVarToIdx {Sig : AlgSig} :
    {Δ : List (Syntax.BindEntry Sig)} → {ty : Syntax.Ty Sig} → {sec : SecrecyLabel} →
    Syntax.DeltaVar Δ ty sec → Nat
  | _, _, _, .here _ _ _ => 0
  | _, _, _, .there _ v  => deltaVarToIdx v + 1

theorem deltaVarToIdx_lt {Sig : AlgSig} :
    {Δ : List (Syntax.BindEntry Sig)} → {ty : Syntax.Ty Sig} → {sec : SecrecyLabel} →
    (v : Syntax.DeltaVar Δ ty sec) → deltaVarToIdx v < Δ.length
  | _ :: _, _, _, .here _ _ _ => Nat.zero_lt_succ _
  | _ :: _, _, _, .there _ v  => Nat.succ_lt_succ (deltaVarToIdx_lt v)

theorem splitCtx_lengths {Sig : AlgSig}
    {Δ₁ Δ₂ Δ : List (Syntax.BindEntry Sig)} (sp : Syntax.SplitCtx Δ₁ Δ₂ Δ) :
    Δ₁.length = Δ.length ∧ Δ₂.length = Δ.length := by
  induction sp with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

@[expose] def encodeWordListABT : List UInt64 → ABT
  | [] => .node (.Con 900 0) .nil
  | w :: ws => .node (.Con 901 2) (.cons 0 (mkPrimLit w) (.cons 0 (encodeWordListABT ws) .nil))

/-- Embed all 25 constructors of `Syntax.Expr Sig Φ Δ ty sec` into `ABT(KernelOp)`:
- 64-bit word literals & bitwise/ring binary operations map directly to `KernelOp.Prim64`,
- `(Φ ; Δ)` variables map into `ABT`'s single de Bruijn telescope via `(phiMap, deltaMap)`. -/
@[expose] def embedSyntaxExprToABT {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) : Syntax.Expr Sig Φ Δ ty sec → ABT
  | .litUnit _              => mkStar
  | .litBool b _            => mkBool b
  | .litWord v _            => mkPrimLit (UInt64.ofNat v.toNat)
  | .litAddr a _            => mkPrimLit (UInt64.ofNat a.toNat)
  | .litCap c _             =>
    .node (.Con 910 1) (.cons 0 (encodeWordListABT
      (encodeNatLimbs c.nodeId ++ encodeNatLimbs c.bankId ++ [c.rightsBits.toUInt64] ++
       encodeNatLimbs c.guardBits ++ encodeNatLimbs c.guardLen)) .nil)
  | .litAlg r x _           =>
    .node (.Con (920 + regId r) 1) (.cons 0 (encodeWordListABT (Sig.encodeWords r x)) .nil)
  | .phiVar v _             => .bvar (phiMap.getD (phiVarToIdx v) 0)
  | .deltaVar v             => .bvar (deltaMap.getD (deltaVarToIdx v) 0)
  | .weakenSec _ e          => embedSyntaxExprToABT regId phiMap deltaMap e
  | .bvBin op _ a b         =>
    mkPrimBin (embedBvBinOp op)
      (embedSyntaxExprToABT regId phiMap deltaMap a)
      (embedSyntaxExprToABT regId phiMap deltaMap b)
  | .bvUlt _ a b            =>
    .node (.Obs 911 1)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap a)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap b) .nil))
  | .wordToAddr e           => embedSyntaxExprToABT regId phiMap deltaMap e
  | .addrOffset off base    =>
    mkPrimBin .add (embedSyntaxExprToABT regId phiMap deltaMap base) (mkPrimLit (UInt64.ofNat off.toNat))
  | .algNeg e               =>
    .node (.Obs 912 0) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)
  | .algScale (r := r) c e  =>
    .node (.Obs 913 1)
      (.cons 0 (encodeWordListABT (Sig.encodeWords r c))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil))
  | .algBin op _ a b        =>
    .node (.Obs (920 + embedAlgBinTag op) 1)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap a)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap b) .nil))
  | .pair _ fst snd         =>
    .node (.Con 710 2)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap fst)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap snd) .nil))
  | .inl (a := a) (b := b) e =>
    mkInl (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b)
      (embedSyntaxExprToABT regId phiMap deltaMap e)
  | .inr (a := a) (b := b) e =>
    mkInr (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b)
      (embedSyntaxExprToABT regId phiMap deltaMap e)
  | .readCommitted e        =>
    .node (.Obs 930 0) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)
  | .virtLift deg e         =>
    mkShift .upNeg (.node (.Con (940 + deg) 1)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil))
  | .virtPullbackLin (r := r) w ct =>
    .node (.Obs 931 1)
      (.cons 0 (encodeWordListABT (Sig.encodeWords r w))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap ct) .nil))
  | .virtAdd _ u v          =>
    .node (.Obs 932 1)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap u)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap v) .nil))
  | .virtMul _ u v          =>
    .node (.Obs 933 1)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap u)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap v) .nil))
  | .forceVirt e            =>
    .node (.Obs 934 0) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)

@[expose] def embedRegWriteBatchToABT {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)}
    (phiMap deltaMap : List Nat) :
    {Δ : List (Syntax.BindEntry Sig)} → Syntax.RegWriteBatch Sig Φ Δ → ABT
  | _, .nil _ => .node (.Con 950 0) .nil
  | _, .cons rId _ val rest =>
    .node (.Con (951 + rId) 2)
      (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap val)
        (.cons 0 (embedRegWriteBatchToABT regId phiMap deltaMap rest) .nil))

/-- Embed all 18 constructors of `Syntax.Term Sig Φ Δ pIn pOut ty sec` into `ABT(KernelOp)`:
- `.letNeed` and `.letPhi` compile directly to polarized `KernelOp.Cut` (`mkCut .need` / `mkCut .pos`);
- `.letPair` compiles to `ElimPos .pos [2]` (`mkLetPair`)
- `.caseSum` compiles to `ElimPos .pos [1, 1]` with one fresh payload per arm
- `.gammaMux` compiles to `ElimPos .coneed [0, 0]` (`mkBoolElim`);
- effectful/machine/protocol cuts preserve exact second-order binder valences in `ScopedKids`. -/
@[expose] def embedSyntaxTermToABT {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) : Syntax.Term Sig Φ Δ pIn pOut ty sec → ABT
  | .ret _ e =>
    embedSyntaxExprToABT regId phiMap deltaMap e
  | .letNeed (a := a) _ _ _ rhs body =>
    mkCut .need
      (embedSyntaxExprToABT regId phiMap deltaMap rhs)
      (embedSyntaxTyToABT regId a)
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .letPhi (a := a) _ rhs body =>
    mkCut .pos
      (embedSyntaxTermToABT regId phiMap deltaMap rhs)
      (embedSyntaxTyToABT regId a)
      (embedSyntaxTermToABT regId (pushScope1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .letPair (b := b) _ _ _ _ _ scrut body =>
    mkLetPair .pos
      (embedSyntaxExprToABT regId phiMap deltaMap scrut)
      (embedSyntaxTyToABT regId b)
      (embedSyntaxTermToABT regId (shiftScopeMap 2 phiMap) (pushScope2 deltaMap) body)
  | .shiftCommit (a := a) _ tagWord _ _ _ rhs body =>
    mkCut .pos
      (.node (.Con 960 2) (.cons 0 (mkPrimLit tagWord)
        (.cons 0 (mkShift .downPos (embedSyntaxExprToABT regId phiMap deltaMap rhs)) .nil)))
      (mkShift .downPos (embedSyntaxTyToABT regId a))
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .squeezeChallenge r _ _ body =>
    mkCut .pos
      (.node (.Con (961 + regId r) 0) .nil)
      (.node (.Data (800 + regId r) 0) .nil)
      (embedSyntaxTermToABT regId (pushScope1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .readReg r _ _ body =>
    mkCut .pos (.node (.Con (970 + r) 0) .nil) mkWord64Ty
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .readPc _ _ body =>
    mkCut .pos (.node (.Con 969 0) .nil) (.node (.Data 701 0) .nil)
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .memLoad spc w _ _ _ addr body =>
    mkCut .pos
      (.node (.Obs (980 + spc * 16 + w.byteCount) 0)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap addr) .nil))
      mkWord64Ty
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .memStore spc w _ _ addr val body =>
    mkCut .pos
      (.node (.Obs (990 + spc * 16 + w.byteCount) 1)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap addr)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap val) .nil)))
      mkUnitTy
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .specCapCheck bank rights _ cap onPass =>
    mkCut .pos
      (.node (.Obs (1000 + bank * 256 + rights.toNat) 0)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap cap) .nil))
      mkUnitTy
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (shiftScopeMap 1 deltaMap) onPass)
  | .parCommit _ _ regWrites nextPc _ body =>
    let pcNode : ABT :=
      match nextPc with
      | none => .node (.Con 955 0) .nil
      | some pcE => .node (.Con 956 1) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap pcE) .nil)
    mkCut .pos
      (.node (.Con 957 2)
        (.cons 0 (embedRegWriteBatchToABT regId phiMap deltaMap regWrites) (.cons 0 pcNode .nil)))
      mkUnitTy
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .caseSum (b := b) _ _ _ _ _ scrut left right =>
    mkSumElim .pos
      (embedSyntaxExprToABT regId phiMap deltaMap scrut)
      (embedSyntaxTyToABT regId b)
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) left)
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) right)
  | .gammaMux (b := b) _ cond thenBr elseBr =>
    mkBoolElim .coneed
      (embedSyntaxExprToABT regId phiMap deltaMap cond)
      (embedSyntaxTyToABT regId b)
      (embedSyntaxTermToABT regId phiMap deltaMap thenBr)
      (embedSyntaxTermToABT regId phiMap deltaMap elseBr)
  | .thetaLoop fuel _ init step cont =>
    .node (.Cocase [0, 1, 1])
      (.cons 0 (.node (.Con (1100 + fuel) 1)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap init) .nil))
        (.cons 1 (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) [0] step)
          (.cons 1 (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) cont) .nil)))
  | .bridgeCut (b := b) r₁ r₂ _ _ _ _ _ bits body =>
    mkLetPair .pos
      (.node (.Obs (1200 + regId r₁ * 64 + regId r₂) 0)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap bits) .nil))
      (embedSyntaxTyToABT regId b)
      (embedSyntaxTermToABT regId (shiftScopeMap 2 phiMap) (pushScope2 deltaMap) body)
  | .parkCut slotIdx gen demandTag negDemand _ _ _ posW =>
    .node (.Con (1300 + slotIdx + gen + demandTag) 2)
      (.cons 0 (embedSyntaxTyToABT regId negDemand)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap posW) .nil))
  | .fillCut (outTy := outTy) _ _ _ _ _ _ half plug resumeBody =>
    mkLetPair .pos
      (.node (.Con 1350 2)
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap half)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap plug) .nil)))
      (embedSyntaxTyToABT regId outTy)
      (embedSyntaxTermToABT regId (shiftScopeMap 2 phiMap) (pushScope2 deltaMap) resumeBody)

/-! ### Universal `CamSummary64` Closure & Scope Correspondence (`embedSyntaxTerm_closed_summary_exact`) -/

/-- Exact de Bruijn escape invariant on `CamSummary64`: any loose de Bruijn index in `t` is strictly
below `depth` (so at `depth = 0`, `(summaryOf t).looseB = false`!). -/
@[expose] def SummaryBound (depth : Nat) (t : ABT) : Prop :=
  (summaryOf t).looseB = true → (summaryOf t).maxLooseBVar < depth

theorem summaryBound_witness : SummaryBound 0 mkUnitTy :=
  fun h => by cases h

theorem summaryBound_zero_iff (t : ABT) :
    SummaryBound 0 t ↔ (summaryOf t).looseB = false := by
  constructor
  · intro h
    cases hL : (summaryOf t).looseB with
    | false => rfl
    | true => exfalso; have := h hL; omega
  · intro hF hT; rw [hF] at hT; cases hT

theorem summaryBound_bvar {depth idx : Nat} :
    SummaryBound depth (.bvar idx) ↔ idx < depth :=
  ⟨(fun h => h rfl), (fun h _ => h)⟩

private theorem foldChildSummaries_bound (depth : Nat) :
    (children : List (Nat × CamSummary64)) →
    (∀ k cs, (k, cs) ∈ children → (cs.looseB = true → cs.maxLooseBVar < depth + k)) →
    (CamSummary64.foldChildSummaries children).1 = true →
    (CamSummary64.foldChildSummaries children).2.1 < depth
  | [], _, hLoose => by cases hLoose
  | (k, cs) :: rest, hAll, hLoose => by
    have hHd := hAll k cs (.head _)
    have ih := fun hRL => foldChildSummaries_bound depth rest (fun k' cs' hm => hAll k' cs' (.tail _ hm)) hRL
    dsimp only [CamSummary64.foldChildSummaries] at hLoose ⊢
    cases hLift : CamSummary64.liftBinderScope k cs with
    | mk cLoose cMax =>
      cases hRec : CamSummary64.foldChildSummaries rest with
      | mk rLoose rRest =>
        rcases rRest with ⟨rMax, rG, rS, rH⟩
        rw [hLift, hRec] at hLoose
        rw [hRec] at ih
        dsimp only at hLoose ih ⊢
        have hcBound : cLoose = true → cMax < depth := by
          intro hcT
          unfold CamSummary64.liftBinderScope at hLift
          by_cases hCond : (cs.looseB && decide (k ≤ cs.maxLooseBVar)) = true
          · simp only [hCond, ↓reduceIte, Prod.mk.injEq] at hLift
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            have h1 := hHd hCond.1
            omega
          · simp only [hCond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hLift
            exact False.elim (Bool.false_ne_true (hLift.1.trans hcT))
        cases cLoose with
        | false =>
          cases rLoose with
          | false => cases hLoose
          | true => exact ih rfl
        | true =>
          cases rLoose with
          | false => exact hcBound rfl
          | true =>
            have h1 := hcBound rfl
            have h2 := ih rfl
            change CamSummary64.natMax cMax rMax < depth
            unfold CamSummary64.natMax
            split <;> omega

private theorem summaryBound_node {depth : Nat} (op : KernelOp) (kids : ScopedKids op.valence)
    (hKids : ∀ k cs, (k, cs) ∈ summaryKids kids → (cs.looseB = true → cs.maxLooseBVar < depth + k)) :
    SummaryBound depth (.node op kids) := by
  intro hLoose
  unfold summaryOf CamSummary64.ofNode at hLoose ⊢
  exact foldChildSummaries_bound depth (summaryKids kids) hKids hLoose

private theorem summaryBound_any_depth {t : ABT} (h0 : SummaryBound 0 t) (depth : Nat) :
    SummaryBound depth t := by
  have hF := (summaryBound_zero_iff t).mp h0
  intro hT; rw [hF] at hT; cases hT

theorem embedSyntaxTy_summary_closed {Sig : AlgSig} (regId : Sig.Regime → Nat) :
    (ty : Syntax.Ty Sig) → SummaryBound 0 (embedSyntaxTyToABT regId ty)
  | .unit => fun h => by cases h
  | .bool => fun h => by cases h
  | .word w => by
    unfold embedSyntaxTyToABT
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte]; exact fun h => by cases h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact fun h => by cases h
  | .addr => fun h => by cases h
  | .cap => fun h => by cases h
  | .alg _ => fun h => by cases h
  | .prod a b => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxTy_summary_closed regId a
    · exact embedSyntaxTy_summary_closed regId b
  | .sum a b => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxTy_summary_closed regId a
    · exact embedSyntaxTy_summary_closed regId b
  | .downPos a => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact embedSyntaxTy_summary_closed regId a
  | .upNeg _ => fun h => by cases h
  | .sharedNeed a => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact embedSyntaxTy_summary_closed regId a
  | .coCut a b => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxTy_summary_closed regId a
    · exact embedSyntaxTy_summary_closed regId b

theorem encodeWordListABT_summary_closed :
    (ws : List UInt64) → SummaryBound 0 (encodeWordListABT ws)
  | [] => fun h => by cases h
  | w :: ws => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => by cases h
    · exact encodeWordListABT_summary_closed ws

@[expose] def ValidScopeMap (depth len : Nat) (m : List Nat) : Prop :=
  m.length = len ∧ ∀ i, i < m.length → m.getD i 0 < depth

theorem validScopeMap_empty : ValidScopeMap 0 0 [] :=
  ⟨rfl, fun _ hi => by cases hi⟩

theorem getD_shiftScopeMap (k i : Nat) (m : List Nat) (hi : i < m.length) :
    (shiftScopeMap k m).getD i 0 = m.getD i 0 + k := by
  induction m generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simp at hi; omega)

private theorem validScopeMap_shift (k : Nat) {depth len : Nat} {m : List Nat}
    (h : ValidScopeMap depth len m) : ValidScopeMap (depth + k) len (shiftScopeMap k m) := by
  refine ⟨by simp [shiftScopeMap, h.1], fun i hi => ?_⟩
  simp only [shiftScopeMap, List.length_map] at hi
  rw [getD_shiftScopeMap k i m hi]
  exact Nat.add_lt_add_right (h.2 i hi) k

private theorem validScopeMap_push1 {depth len : Nat} {m : List Nat}
    (h : ValidScopeMap depth len m) : ValidScopeMap (depth + 1) (len + 1) (pushScope1 m) := by
  obtain ⟨hL, hB⟩ := validScopeMap_shift 1 h
  refine ⟨by simp [pushScope1, hL], fun i hi => ?_⟩
  cases i with
  | zero => simp [pushScope1]
  | succ j => exact hB j (by simp [pushScope1] at hi; omega)

private theorem validScopeMap_push2 {depth len : Nat} {m : List Nat}
    (h : ValidScopeMap depth len m) : ValidScopeMap (depth + 2) (len + 2) (pushScope2 m) := by
  obtain ⟨hL, hB⟩ := validScopeMap_shift 2 h
  refine ⟨by simp [pushScope2, hL], fun i hi => ?_⟩
  cases i with
  | zero => simp [pushScope2]
  | succ j =>
    cases j with
    | zero => simp [pushScope2]
    | succ k => exact hB k (by simp [pushScope2] at hi; omega)

private theorem embedSyntaxExpr_summaryBound {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {depth : Nat} {phiMap deltaMap : List Nat}
    (hPhi : ValidScopeMap depth Φ.length phiMap)
    (hDelta : ValidScopeMap depth Δ.length deltaMap)
    (e : Syntax.Expr Sig Φ Δ ty sec) :
    SummaryBound depth (embedSyntaxExprToABT regId phiMap deltaMap e) := by
  induction e with
  | litUnit _ => exact summaryBound_any_depth (fun h => by cases h) depth
  | litBool b _ => exact summaryBound_any_depth (by cases b <;> exact fun h => by cases h) depth
  | litWord _ _ => exact summaryBound_any_depth (fun h => by cases h) depth
  | litAddr _ _ => exact summaryBound_any_depth (fun h => by cases h) depth
  | litCap _ _ | litAlg _ _ _ =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
  | phiVar v _ =>
    exact summaryBound_bvar.mpr (hPhi.2 (phiVarToIdx v) (by rw [hPhi.1]; exact phiVarToIdx_lt v))
  | deltaVar v =>
    exact summaryBound_bvar.mpr (hDelta.2 (deltaVarToIdx v) (by rw [hDelta.1]; exact deltaVarToIdx_lt v))
  | weakenSec _ _ ih => exact ih hDelta
  | bvBin _ sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | bvUlt sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | wordToAddr _ ih => exact ih hDelta
  | addrOffset _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih hDelta
    · exact summaryBound_any_depth (fun h => by cases h) _
  | algNeg _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact ih hDelta
  | algScale _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
    · exact ih hDelta
  | algBin _ sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | pair sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | @inl _ a b _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId a) _
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ih hDelta
  | @inr _ a b _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId a) _
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ih hDelta
  | readCommitted _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact ih hDelta
  | virtLift _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    apply summaryBound_node; intro k' cs' hm'
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
    rcases hm' with ⟨rfl, rfl⟩; exact ih hDelta
  | virtPullbackLin _ _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
    · exact ih hDelta
  | virtAdd sp _ _ ihu ihv =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ihu ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihv ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | virtMul sp _ _ ihu ihv =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ihu ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihv ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | forceVirt _ ih =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact ih hDelta

private theorem embedRegWriteBatch_summaryBound {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {depth : Nat} {phiMap deltaMap : List Nat}
    (hPhi : ValidScopeMap depth Φ.length phiMap)
    (hDelta : ValidScopeMap depth Δ.length deltaMap)
    (rwB : Syntax.RegWriteBatch Sig Φ Δ) :
    SummaryBound depth (embedRegWriteBatchToABT regId phiMap deltaMap rwB) := by
  induction rwB with
  | nil _ => exact summaryBound_any_depth (fun h => by cases h) depth
  | cons _ sp val _ ih =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ val
    · exact ih ⟨hDelta.1.trans h2.symm, hDelta.2⟩

private theorem embedSyntaxTerm_summaryBound {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {depth : Nat} {phiMap deltaMap : List Nat}
    (hPhi : ValidScopeMap depth Φ.length phiMap)
    (hDelta : ValidScopeMap depth Δ.length deltaMap)
    (t : Syntax.Term Sig Φ Δ pIn pOut ty sec) :
    SummaryBound depth (embedSyntaxTermToABT regId phiMap deltaMap t) := by
  induction t generalizing depth phiMap deltaMap with
  | ret _ e => exact embedSyntaxExpr_summaryBound regId hPhi hDelta e
  | @letNeed _ _ _ _ _ _ a _ _ _ _ _ sp rhs _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ rhs
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId a) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | @letPhi _ _ _ _ _ _ _ a _ _ sp _ _ ihRhs ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ihRhs hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId a) _
    · exact ihBody (validScopeMap_push1 hPhi)
        (validScopeMap_shift 1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | @letPair _ _ _ _ _ _ _ _ b _ _ _ _ _ _ sp scrut _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ scrut
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ihBody (validScopeMap_shift 2 hPhi)
        (validScopeMap_push2 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | @shiftCommit _ _ _ _ _ _ a _ _ _ _ _ _ _ sp rhs _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact summaryBound_any_depth (fun h => by cases h) _
      · apply summaryBound_node; intro k'' cs'' hm''
        simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm''
        rcases hm'' with ⟨rfl, rfl⟩
        exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ rhs
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId (.downPos a)) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | squeezeChallenge _ _ _ _ ihBody =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_push1 hPhi) (validScopeMap_shift 1 hDelta)
  | readReg _ _ _ _ ihBody =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_shift 1 hPhi) (validScopeMap_push1 hDelta)
  | readPc _ _ _ ihBody =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_shift 1 hPhi) (validScopeMap_push1 hDelta)
  | memLoad _ _ _ _ sp addr _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩
      exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ addr
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | memStore _ _ spAV spRest addr val _ ihBody =>
    obtain ⟨h12, h3⟩ := splitCtx_lengths spRest
    obtain ⟨h1, h2⟩ := splitCtx_lengths spAV
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans (h1.trans h12).symm, hDelta.2⟩ addr
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans (h2.trans h12).symm, hDelta.2⟩ val
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_shift 1 ⟨hDelta.1.trans h3.symm, hDelta.2⟩)
  | specCapCheck _ _ sp cap _ ihPass =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩
      exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ cap
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihPass (validScopeMap_shift 1 hPhi)
        (validScopeMap_shift 1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | parCommit spRP spRest regWrites nextPc _ _ ihBody =>
    obtain ⟨h12, h3⟩ := splitCtx_lengths spRest
    obtain ⟨h1, h2⟩ := splitCtx_lengths spRP
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact embedRegWriteBatch_summaryBound regId hPhi
          ⟨hDelta.1.trans (h1.trans h12).symm, hDelta.2⟩ regWrites
      · cases nextPc with
        | none => exact summaryBound_any_depth (fun h => by cases h) _
        | some pcE =>
          apply summaryBound_node; intro k'' cs'' hm''
          simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm''
          rcases hm'' with ⟨rfl, rfl⟩
          exact embedSyntaxExpr_summaryBound regId hPhi
            ⟨hDelta.1.trans (h2.trans h12).symm, hDelta.2⟩ pcE
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_shift 1 ⟨hDelta.1.trans h3.symm, hDelta.2⟩)
  | @caseSum _ _ _ _ _ _ _ _ b _ _ _ _ _ _ sp scrut _ _ ihL ihR =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ scrut
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ihL (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
    · exact ihR (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | @gammaMux _ _ _ _ _ _ b _ _ sp cond _ _ ihT ihE =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ cond
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ihT hPhi ⟨hDelta.1.trans h2.symm, hDelta.2⟩
    · exact ihE hPhi ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | thetaLoop _ sp init _ _ ihStep ihCont =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩
      exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ init
    · exact ihStep (validScopeMap_shift 1 hPhi)
        ⟨rfl, fun i hi => by cases i with | zero => simp | succ j => simp at hi⟩
    · exact ihCont (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | @bridgeCut _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ sp bits _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩
      exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ bits
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ihBody (validScopeMap_shift 2 hPhi)
        (validScopeMap_push2 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | parkCut _ _ _ negD _ _ _ posW =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId negD) _
    · exact embedSyntaxExpr_summaryBound regId hPhi hDelta posW
  | @fillCut _ _ _ _ _ _ _ _ _ _ outTy _ _ _ _ _ sp₁ sp₂ half plug _ ihBody =>
    obtain ⟨h1, h23⟩ := splitCtx_lengths sp₁
    obtain ⟨h2, h3⟩ := splitCtx_lengths sp₂
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply summaryBound_node; intro k' cs' hm'
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ half
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans (h2.trans h23).symm, hDelta.2⟩ plug
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId outTy) _
    · exact ihBody (validScopeMap_shift 2 hPhi)
        (validScopeMap_push2 ⟨hDelta.1.trans (h3.trans h23).symm, hDelta.2⟩)

/-- **Universal Closed `CamSummary64` Exactness (`embedSyntaxTerm_closed_summary_exact`):**
Every closed `Syntax.Term Sig [] [] pIn pOut ty sec` (across all 18 `Term` constructors and all 25
`Expr` constructors) embeds into a closed `ABT(KernelOp)` term certified by `CamSummary64.looseB = false`
and hence invariant under `ABT.subst` (`ABT.closed_subst_bypass`)! -/
theorem embedSyntaxTerm_closed_summary_exact {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    (t : Syntax.Term Sig [] [] pIn pOut ty sec) :
    (summaryOf (embedSyntaxTermToABT regId [] [] t)).looseB = false ∧
    (∀ σ : Nat → ABT, ABT.subst σ (embedSyntaxTermToABT regId [] [] t) =
      embedSyntaxTermToABT regId [] [] t) := by
  have hB := embedSyntaxTerm_summaryBound regId (Φ := []) (Δ := [])
    validScopeMap_empty validScopeMap_empty t
  have hClosed := (summaryBound_zero_iff _).mp hB
  exact ⟨hClosed, fun σ => ABT.closed_subst_bypass σ _ hClosed⟩

end Aurora.Core.Levitation
end
