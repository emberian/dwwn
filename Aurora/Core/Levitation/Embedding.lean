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

/-- The child bodies of a scoped spine, in order. -/
@[expose] def kidBodies : {ks : List Nat} → ScopedKids ks → List ABT
  | _, .nil => []
  | _, .cons _ b rest => b :: kidBodies rest

/-- The child bodies of a node (none for a variable). -/
@[expose] def childrenOf : ABT → List ABT
  | .bvar _ => []
  | .node _ kids => kidBodies kids

/-- The word of a 64-bit literal node. -/
@[expose] def litOf? : ABT → Option UInt64
  | .node (.Prim64 (.lit w)) _ => some w
  | _ => none

@[expose] def encodeWordListABT : List UInt64 → ABT
  | [] => .node (.Con 900 0) .nil
  | w :: ws => .node (.Con 901 2) (.cons 0 (mkPrimLit w) (.cons 0 (encodeWordListABT ws) .nil))

@[expose] def decodeWordListABT? : ABT → Option (List UInt64)
  | .bvar _ => none
  | .node op kids =>
    match op with
    | .Con tag ar =>
      match ar with
      | 0 => if tag == 900 then some [] else none
      | 2 =>
        match kids with
        | .cons 0 lit (.cons 0 rest .nil) =>
          if tag == 901 then
            match lit with
            | .node (.Prim64 (.lit w)) _ => (decodeWordListABT? rest).map (w :: ·)
            | _ => none
          else none
      | _ => none
    | _ => none

theorem decodeWordListABT_encodeWordListABT :
    (ws : List UInt64) → decodeWordListABT? (encodeWordListABT ws) = some ws
  | [] => rfl
  | w :: ws => by
    simp only [encodeWordListABT, mkPrimLit]
    unfold decodeWordListABT?
    exact congrArg (Option.map (w :: ·)) (decodeWordListABT_encodeWordListABT ws)

theorem encodeWordListABT_injective : Function.Injective encodeWordListABT := by
  intro xs ys h
  have hDec := congrArg decodeWordListABT? h
  rw [decodeWordListABT_encodeWordListABT, decodeWordListABT_encodeWordListABT] at hDec
  exact Option.some.inj hDec

/-- Self-delimiting `UInt64` metadata encoding for `Syntax.Term.parkCut`, framing
`(slotIdx, gen, demandTag, expectedPlug, demandWords)` injectively without tag-addition collisions. -/
@[expose] def encodeParkCutMetaWords {Sig : AlgSig} (negDemand : Syntax.Ty Sig)
    (slotIdx gen demandTag : Nat)
    (expectedPlug : Option negDemand.denote)
    (demandWords : Option (List UInt64)) : List UInt64 :=
  encodeNatLimbs slotIdx ++
    (encodeNatLimbs gen ++
      (encodeNatLimbs demandTag ++
        Syntax.Ty.cutOption (expectedPlug.map negDemand.encodeWords)
          (Syntax.Ty.cutOption demandWords [])))

theorem encodeParkCutMetaWords_injective {Sig : AlgSig} (negDemand : Syntax.Ty Sig)
    {s₁ g₁ d₁ s₂ g₂ d₂ : Nat}
    {ep₁ ep₂ : Option negDemand.denote}
    {dw₁ dw₂ : Option (List UInt64)}
    (h : encodeParkCutMetaWords negDemand s₁ g₁ d₁ ep₁ dw₁ =
         encodeParkCutMetaWords negDemand s₂ g₂ d₂ ep₂ dw₂) :
    s₁ = s₂ ∧ g₁ = g₂ ∧ d₁ = d₂ ∧
    ep₁.map negDemand.encodeWords = ep₂.map negDemand.encodeWords ∧
    dw₁ = dw₂ := by
  unfold encodeParkCutMetaWords at h
  obtain ⟨hs, h1⟩ := encodeNatLimbs_append_injective h
  obtain ⟨hg, h2⟩ := encodeNatLimbs_append_injective h1
  obtain ⟨hd, h3⟩ := encodeNatLimbs_append_injective h2
  obtain ⟨hep, h4⟩ := Syntax.Ty.cutOption_inj h3
  obtain ⟨hdw, _⟩ := Syntax.Ty.cutOption_inj h4
  exact ⟨hs, hg, hd, hep, hdw⟩

/-- Embed all 12 sorts of `Syntax.Ty Sig` into `ABT(KernelOp)` with provably disjoint
`(descId, idxArity)` spaces and limb-encoded `w` (`w ≠ 64`) and `regId r` so no large bit-width `w`
can ever collide with `.addr`, `.cap`, or `.alg r`. -/
@[expose] def embedSyntaxTyToABT {Sig : AlgSig} (regId : Sig.Regime → Nat) : Syntax.Ty Sig → ABT
  | .unit         => mkUnitTy
  | .bool         => mkBoolTy
  | .word w       =>
    if w == 64 then mkWord64Ty
    else .node (.Data 700 1) (.cons 0 (encodeWordListABT (encodeNatLimbs w)) .nil)
  | .addr         => .node (.Data 690 0) .nil
  | .cap          => .node (.Data 691 0) .nil
  | .alg r        => .node (.Data 800 1) (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r))) .nil)
  | .prod a b     => .node (.Data 710 2) (.cons 0 (embedSyntaxTyToABT regId a) (.cons 0 (embedSyntaxTyToABT regId b) .nil))
  | .sum a b      => mkSumTy (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b)
  | .downPos a    => mkShift .downPos (embedSyntaxTyToABT regId a)
  | .upNeg r      =>
    mkShift .upNeg (.node (.Data 800 1) (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r))) .nil))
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

/-- Embed all 25 constructors of `Syntax.Expr Sig Φ Δ ty sec` into `ABT(KernelOp)`:
- 64-bit word literals & bitwise/ring binary operations map directly to `KernelOp.Prim64`,
- word literals of any other width encode `(w, v.toNat)` as self-delimiting limbs, with no `2^64` wraparound,
- `(Φ ; Δ)` variables map into `ABT`'s single de Bruijn telescope via `(phiMap, deltaMap)`. -/
@[expose] def embedSyntaxExprToABT {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) : Syntax.Expr Sig Φ Δ ty sec → ABT
  | .litUnit _              => mkStar
  | .litBool b _            => mkBool b
  | @Syntax.Expr.litWord _ _ _ w _ v _ =>
    if w == 64 then mkPrimLit (UInt64.ofNat v.toNat)
    else .node (.Con 905 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs w))
        (.cons 0 (encodeWordListABT (encodeNatLimbs v.toNat)) .nil))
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
  | .shiftCommit (a := a) holder tagWord _ _ _ rhs body =>
    mkCut .pos
      (.node (.Con 960 3) (.cons 0 (mkPrimLit holder.tagWord)
        (.cons 0 (mkPrimLit tagWord)
          (.cons 0 (mkShift .downPos (embedSyntaxExprToABT regId phiMap deltaMap rhs)) .nil))))
      (mkShift .downPos (embedSyntaxTyToABT regId a))
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .squeezeChallenge r _ _ body =>
    mkCut .pos
      (.node (.Con (961 + regId r) 0) .nil)
      (embedSyntaxTyToABT regId (.alg r))
      (embedSyntaxTermToABT regId (pushScope1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .readReg r _ _ body =>
    mkCut .pos (.node (.Con (970 + r) 0) .nil) mkWord64Ty
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .readPc _ _ body =>
    mkCut .pos (.node (.Con 969 0) .nil) (embedSyntaxTyToABT regId .addr)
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
  | .parkCut slotIdx gen demandTag negDemand expectedPlug demandWords _ posW =>
    .node (.Con 1300 3)
      (.cons 0 (encodeWordListABT
        (encodeParkCutMetaWords negDemand slotIdx gen demandTag expectedPlug demandWords))
        (.cons 0 (embedSyntaxTyToABT regId negDemand)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap posW) .nil)))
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

theorem encodeWordListABT_summary_closed :
    (ws : List UInt64) → SummaryBound 0 (encodeWordListABT ws)
  | [] => fun h => by cases h
  | _ :: ws => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => by cases h
    · exact encodeWordListABT_summary_closed ws

theorem embedSyntaxTy_summary_closed {Sig : AlgSig} (regId : Sig.Regime → Nat) :
    (ty : Syntax.Ty Sig) → SummaryBound 0 (embedSyntaxTyToABT regId ty)
  | .unit => fun h => by cases h
  | .bool => fun h => by cases h
  | .word w => by
    unfold embedSyntaxTyToABT
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte]; exact fun h => by cases h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      apply summaryBound_node
      intro k cs hm
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact encodeWordListABT_summary_closed _
  | .addr => fun h => by cases h
  | .cap => fun h => by cases h
  | .alg _ => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact encodeWordListABT_summary_closed _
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
  | .upNeg _ => by
    apply summaryBound_node
    intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    apply summaryBound_node
    intro k' cs' hm'
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
    rcases hm' with ⟨rfl, rfl⟩
    exact encodeWordListABT_summary_closed _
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
  | @litWord _ w _ _ _ =>
    dsimp only [embedSyntaxExprToABT]
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte]; exact summaryBound_any_depth (fun h => by cases h) depth
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      apply summaryBound_node; intro k cs hm
      simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
      · exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact summaryBound_any_depth (fun h => by cases h) _
      · exact summaryBound_any_depth (fun h => by cases h) _
      · apply summaryBound_node; intro k'' cs'' hm''
        simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm''
        rcases hm'' with ⟨rfl, rfl⟩
        exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ rhs
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId (.downPos a)) _
    · exact ihBody (validScopeMap_shift 1 hPhi)
        (validScopeMap_push1 ⟨hDelta.1.trans h2.symm, hDelta.2⟩)
  | squeezeChallenge r _ _ _ ihBody =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (fun h => by cases h) _
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId (.alg r)) _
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
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId .addr) _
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
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (encodeWordListABT_summary_closed _) _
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

/-! ### Injectivity of `embedSyntaxTyToABT`, Wide `.litWord`, `.shiftCommit` Holder, & `.parkCut` Metadata -/

private inductive RawSyntaxTy where
  | unit
  | bool
  | word64
  | wordOther (limbs : List UInt64)
  | addr
  | cap
  | alg (limbs : List UInt64)
  | prod (a b : RawSyntaxTy)
  | sum (a b : RawSyntaxTy)
  | downPos (a : RawSyntaxTy)
  | upNeg (limbs : List UInt64)
  | sharedNeed (a : RawSyntaxTy)
  | coCut (a b : RawSyntaxTy)
  deriving DecidableEq

private def toRawSyntaxTy {Sig : AlgSig} (regId : Sig.Regime → Nat) : Syntax.Ty Sig → RawSyntaxTy
  | .unit         => .unit
  | .bool         => .bool
  | .word w       => if w == 64 then .word64 else .wordOther (encodeNatLimbs w)
  | .addr         => .addr
  | .cap          => .cap
  | .alg r        => .alg (encodeNatLimbs (regId r))
  | .prod a b     => .prod (toRawSyntaxTy regId a) (toRawSyntaxTy regId b)
  | .sum a b      => .sum (toRawSyntaxTy regId a) (toRawSyntaxTy regId b)
  | .downPos a    => .downPos (toRawSyntaxTy regId a)
  | .upNeg r      => .upNeg (encodeNatLimbs (regId r))
  | .sharedNeed a => .sharedNeed (toRawSyntaxTy regId a)
  | .coCut a b    => .coCut (toRawSyntaxTy regId a) (toRawSyntaxTy regId b)

private def decodeRawSyntaxTy? : ABT → Option RawSyntaxTy
  | .bvar _ => none
  | .node op kids =>
    match op with
    | .Data tag ar =>
      match ar with
      | 0 =>
        match kids with
        | .nil =>
          if tag == 1 then some .unit
          else if tag == 2 then some .bool
          else if tag == 3 then some .word64
          else if tag == 690 then some .addr
          else if tag == 691 then some .cap
          else none
      | 1 =>
        match kids with
        | .cons 0 sub .nil =>
          if tag == 700 then (decodeWordListABT? sub).map .wordOther
          else if tag == 800 then (decodeWordListABT? sub).map .alg
          else none
      | 2 =>
        match kids with
        | .cons 0 l (.cons 0 r .nil) =>
          match decodeRawSyntaxTy? l, decodeRawSyntaxTy? r with
          | some a, some b =>
            if tag == 710 then some (.prod a b)
            else if tag == 10 then some (.sum a b)
            else if tag == 711 then some (.coCut a b)
            else none
          | _, _ => none
      | _ => none
    | .Shift adj =>
      match kids with
      | .cons 0 sub .nil =>
        match adj with
        | .downPos => (decodeRawSyntaxTy? sub).map .downPos
        | .downNeed => (decodeRawSyntaxTy? sub).map .sharedNeed
        | .upNeg =>
          (decodeRawSyntaxTy? sub).bind fun
            | .alg ls => some (.upNeg ls)
            | _ => none
        | _ => none
    | _ => none

private theorem decodeRawSyntaxTy_embedSyntaxTy {Sig : AlgSig} (regId : Sig.Regime → Nat) :
    (ty : Syntax.Ty Sig) → decodeRawSyntaxTy? (embedSyntaxTyToABT regId ty) = some (toRawSyntaxTy regId ty)
  | .unit => rfl
  | .bool => rfl
  | .word w => by
    unfold embedSyntaxTyToABT toRawSyntaxTy
    by_cases hw : w == 64
    · simp [hw, mkWord64Ty, decodeRawSyntaxTy?]
    · simp [hw, decodeRawSyntaxTy?, decodeWordListABT_encodeWordListABT]
  | .addr => rfl
  | .cap => rfl
  | .alg _ => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, decodeRawSyntaxTy?, decodeWordListABT_encodeWordListABT]
  | .prod a b => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, decodeRawSyntaxTy?,
      decodeRawSyntaxTy_embedSyntaxTy regId a, decodeRawSyntaxTy_embedSyntaxTy regId b]
  | .sum a b => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, mkSumTy, decodeRawSyntaxTy?,
      decodeRawSyntaxTy_embedSyntaxTy regId a, decodeRawSyntaxTy_embedSyntaxTy regId b]
  | .downPos a => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, mkShift, decodeRawSyntaxTy?,
      decodeRawSyntaxTy_embedSyntaxTy regId a]
  | .upNeg _ => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, mkShift, decodeRawSyntaxTy?,
      decodeWordListABT_encodeWordListABT]
  | .sharedNeed a => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, mkShift, decodeRawSyntaxTy?,
      decodeRawSyntaxTy_embedSyntaxTy regId a]
  | .coCut a b => by
    simp [embedSyntaxTyToABT, toRawSyntaxTy, decodeRawSyntaxTy?,
      decodeRawSyntaxTy_embedSyntaxTy regId a, decodeRawSyntaxTy_embedSyntaxTy regId b]

private def RawSyntaxTy.isWord : RawSyntaxTy → Bool
  | .word64 | .wordOther _ => true
  | _ => false

private theorem isWord_toRaw_word {Sig : AlgSig} (regId : Sig.Regime → Nat) (w : Nat) :
    (toRawSyntaxTy regId (.word w)).isWord = true := by
  unfold toRawSyntaxTy
  split <;> rfl

private theorem toRaw_word_ne {Sig : AlgSig} (regId : Sig.Regime → Nat) (w : Nat)
    (t : Syntax.Ty Sig) (ht : ∀ w', t ≠ .word w') :
    toRawSyntaxTy regId (.word w) ≠ toRawSyntaxTy regId t := by
  intro h
  have hw := congrArg RawSyntaxTy.isWord h
  rw [isWord_toRaw_word] at hw
  cases t <;> simp_all [toRawSyntaxTy, RawSyntaxTy.isWord]

private theorem toRawSyntaxTy_injective {Sig : AlgSig} {regId : Sig.Regime → Nat}
    (hReg : Function.Injective regId) : Function.Injective (toRawSyntaxTy regId) := by
  intro t₁
  induction t₁ with
  | word w₁ =>
    intro t₂ h
    cases t₂ with
    | word w₂ =>
      simp only [toRawSyntaxTy] at h
      by_cases h1 : w₁ == 64 <;> by_cases h2 : w₂ == 64
      · rw [eq_of_beq h1, eq_of_beq h2]
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, RawSyntaxTy.wordOther.injEq] at h
        rw [encodeNatLimbs_injective h]
    | _ => exact absurd h (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
  | unit | bool | addr | cap =>
    intro t₂ h
    cases t₂ with
    | word _ => exact absurd h.symm (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
    | _ => first | rfl | simp [toRawSyntaxTy] at h
  | alg r₁ =>
    intro t₂ h
    cases t₂ with
    | alg r₂ =>
      simp only [toRawSyntaxTy, RawSyntaxTy.alg.injEq] at h
      rw [hReg (encodeNatLimbs_injective h)]
    | word _ => exact absurd h.symm (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
    | _ => simp [toRawSyntaxTy] at h
  | upNeg r₁ =>
    intro t₂ h
    cases t₂ with
    | upNeg r₂ =>
      simp only [toRawSyntaxTy, RawSyntaxTy.upNeg.injEq] at h
      rw [hReg (encodeNatLimbs_injective h)]
    | word _ => exact absurd h.symm (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
    | _ => simp [toRawSyntaxTy] at h
  | prod a₁ b₁ iha ihb | sum a₁ b₁ iha ihb | coCut a₁ b₁ iha ihb =>
    intro t₂ h
    cases t₂ with
    | word _ => exact absurd h.symm (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
    | _ =>
      first
      | (simp only [toRawSyntaxTy, RawSyntaxTy.prod.injEq, RawSyntaxTy.sum.injEq,
          RawSyntaxTy.coCut.injEq] at h
         rw [iha h.1, ihb h.2])
      | simp [toRawSyntaxTy] at h
  | downPos a₁ iha | sharedNeed a₁ iha =>
    intro t₂ h
    cases t₂ with
    | word _ => exact absurd h.symm (toRaw_word_ne regId _ _ (fun _ h' => by cases h'))
    | _ =>
      first
      | (simp only [toRawSyntaxTy, RawSyntaxTy.downPos.injEq, RawSyntaxTy.sharedNeed.injEq] at h
         rw [iha h])
      | simp [toRawSyntaxTy] at h

/-- Whenever `regId` is injective on `Sig.Regime`, `embedSyntaxTyToABT regId` is injective across all
12 sorts of `Syntax.Ty Sig` (and across all widths `w : Nat`, never colliding `.word 1` with `.addr`,
`.word 2` with `.cap`, or `.word w` with `.alg r`). -/
theorem embedSyntaxTyToABT_injective {Sig : AlgSig} {regId : Sig.Regime → Nat}
    (hReg : Function.Injective regId) : Function.Injective (embedSyntaxTyToABT regId) := by
  intro t₁ t₂ h
  have hDec := congrArg decodeRawSyntaxTy? h
  rw [decodeRawSyntaxTy_embedSyntaxTy, decodeRawSyntaxTy_embedSyntaxTy] at hDec
  exact toRawSyntaxTy_injective hReg (Option.some.inj hDec)

/-- For every bit-width `w : Nat` (both `w = 64` and `w ≠ 64`, including `w = 65`), `.litWord v₁` and
`.litWord v₂` embed to equal `ABT`s only if `v₁ = v₂` (no `2^64` wraparound). -/
theorem embedSyntaxExprToABT_litWord_injective {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {w : Nat} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) (u₁ u₂ : Syntax.UnusedCtx Δ)
    (v₁ v₂ : BitVec w)
    (hEq : embedSyntaxExprToABT regId phiMap deltaMap (Syntax.Expr.litWord (Φ := Φ) (sec := sec) v₁ u₁) =
           embedSyntaxExprToABT regId phiMap deltaMap (Syntax.Expr.litWord (Φ := Φ) (sec := sec) v₂ u₂)) :
    v₁ = v₂ := by
  dsimp only [embedSyntaxExprToABT] at hEq
  by_cases hw : w == 64
  · simp only [hw, ↓reduceIte, mkPrimLit] at hEq
    have hwEq : w = 64 := eq_of_beq hw
    subst hwEq
    have hLit : UInt64.ofNat v₁.toNat = UInt64.ofNat v₂.toNat := by
      have h := congrArg litOf? hEq
      simpa only [litOf?, Option.some.injEq] using h
    have hNat := congrArg UInt64.toNat hLit
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt v₁.isLt, Nat.mod_eq_of_lt v₂.isLt] at hNat
    exact BitVec.eq_of_toNat_eq hNat
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hEq
    have hSecond : encodeWordListABT (encodeNatLimbs v₁.toNat) =
        encodeWordListABT (encodeNatLimbs v₂.toNat) := by
      have h := congrArg childrenOf hEq
      simp only [childrenOf, kidBodies, List.cons.injEq] at h
      exact h.2.1
    exact BitVec.eq_of_toNat_eq (encodeNatLimbs_injective (encodeWordListABT_injective hSecond))

/-- `0 : BitVec 65` and `(1#65 <<< 64)` embed to distinct `ABT`s under `embedSyntaxExprToABT`. -/
theorem embedSyntaxExprToABT_bv65_high_bit_distinct :
    let regId : Syntax.StdRegime → Nat := fun
      | .gf2 => 0 | .gf2_64 => 1 | .gf2_192 => 2 | .intRing => 3 | .fp61 => 4 | .cycloModQ => 5
    embedSyntaxExprToABT (Sig := Syntax.stdAlgSig) regId [] []
      (Syntax.Expr.litWord (Φ := []) (Δ := []) (sec := .pub) (0 : BitVec 65) .nil) ≠
    embedSyntaxExprToABT (Sig := Syntax.stdAlgSig) regId [] []
      (Syntax.Expr.litWord (Φ := []) (Δ := []) (sec := .pub) (1#65 <<< 64) .nil) := by
  intro regId hEq
  have hBv := embedSyntaxExprToABT_litWord_injective (Sig := Syntax.stdAlgSig) (Φ := []) (Δ := [])
    (sec := .pub) regId [] [] .nil .nil (0 : BitVec 65) (1#65 <<< 64) hEq
  exact (by decide : (0 : BitVec 65) ≠ (1#65 <<< 64)) hBv

/-- Equal `.shiftCommit` embeddings carry the same commit holder and tag word. -/
theorem embedSyntaxTermToABT_shiftCommit_holder_eq {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ₁' Δ₂' Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {a a' b : Syntax.Ty Sig} {secA secA' sec : SecrecyLabel}
    (phiMap deltaMap : List Nat)
    {h₁ h₂ : Syntax.CommitHolder} {tag₁ tag₂ : UInt64}
    {g₁ g₂ : FIPGrade} {hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot} {hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot}
    {sp₁ : Syntax.SplitCtx Δ₁ Δ₂ Δ} {sp₂ : Syntax.SplitCtx Δ₁' Δ₂' Δ}
    {rhs₁ : Syntax.Expr Sig Φ Δ₁ a secA} {rhs₂ : Syntax.Expr Sig Φ Δ₁' a' secA'}
    {body₁ : Syntax.Term Sig Φ (⟨.downPos a, g₁, secA⟩ :: Δ₂) pIn pOut b sec}
    {body₂ : Syntax.Term Sig Φ (⟨.downPos a', g₂, secA'⟩ :: Δ₂') pIn pOut b sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap
             (.shiftCommit h₁ tag₁ g₁ hg₁ sp₁ rhs₁ body₁) =
           embedSyntaxTermToABT regId phiMap deltaMap
             (.shiftCommit h₂ tag₂ g₂ hg₂ sp₂ rhs₂ body₂)) :
    h₁ = h₂ ∧ tag₁ = tag₂ := by
  dsimp only [embedSyntaxTermToABT, mkCut, mkPrimLit] at hEq
  have hWords : h₁.tagWord = h₂.tagWord ∧ tag₁ = tag₂ := by
    have hc := congrArg childrenOf hEq
    simp only [childrenOf, kidBodies, List.cons.injEq] at hc
    have hc2 := congrArg childrenOf hc.1
    simp only [childrenOf, kidBodies, List.cons.injEq] at hc2
    have hw1 := congrArg litOf? hc2.1
    have hw2 := congrArg litOf? hc2.2.1
    simp only [litOf?, Option.some.injEq] at hw1 hw2
    exact ⟨hw1, hw2⟩
  refine ⟨?_, hWords.2⟩
  cases h₁ <;> cases h₂ <;> first | rfl | cases hWords.1

/-- Equal `.parkCut` embeddings carry the same slot, generation, demand tag, encoded expected plug
and demand words. -/
theorem embedSyntaxTermToABT_parkCut_meta_eq {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {posA : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) (negDemand : Syntax.Ty Sig)
    {s₁ g₁ d₁ s₂ g₂ d₂ : Nat}
    {ep₁ ep₂ : Option negDemand.denote} {dw₁ dw₂ : Option (List UInt64)}
    {hp₁ hp₂ : pIn ≤ pOut}
    {pos₁ pos₂ : Syntax.Expr Sig Φ Δ posA sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap
             (.parkCut s₁ g₁ d₁ negDemand ep₁ dw₁ hp₁ pos₁) =
           embedSyntaxTermToABT regId phiMap deltaMap
             (.parkCut s₂ g₂ d₂ negDemand ep₂ dw₂ hp₂ pos₂)) :
    s₁ = s₂ ∧ g₁ = g₂ ∧ d₁ = d₂ ∧
    ep₁.map negDemand.encodeWords = ep₂.map negDemand.encodeWords ∧
    dw₁ = dw₂ := by
  dsimp only [embedSyntaxTermToABT] at hEq
  have hMeta : encodeWordListABT (encodeParkCutMetaWords negDemand s₁ g₁ d₁ ep₁ dw₁) =
      encodeWordListABT (encodeParkCutMetaWords negDemand s₂ g₂ d₂ ep₂ dw₂) := by
    have hc := congrArg childrenOf hEq
    simp only [childrenOf, kidBodies, List.cons.injEq] at hc
    exact hc.1
  exact encodeParkCutMetaWords_injective negDemand (encodeWordListABT_injective hMeta)

end Aurora.Core.Levitation
end
