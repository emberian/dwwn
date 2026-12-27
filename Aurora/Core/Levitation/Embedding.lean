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

@[expose] def embedBvBinTag : Syntax.BvBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .bitXor => 3 | .bitAnd => 4

/-- The five fields of a capability literal, as one self-delimiting word list. -/
@[expose] def capWords (c : Syntax.CapVal) : List UInt64 :=
  encodeNatList [c.nodeId, c.bankId, c.rightsBits.toNat, c.guardBits, c.guardLen]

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

/-- Embed all 25 constructors of `Syntax.Expr Sig Φ Δ ty sec` into `ABT(KernelOp)`. Every constructor
has its own fixed `(KernelOp, arity)`, and every width, regime, degree, opcode and literal field sits in a
self-delimiting word child, so no parameter is ever added to a tag.
- 64-bit word literals and 64-bit bitwise/ring operations map directly to `KernelOp.Prim64`;
- word literals and operations of any other width carry `w` in limbs, with no `2^64` wraparound;
- operations on `.alg r` and `.upNeg r` carry `regId r`, so the ring an operation runs in is in the tree;
- `(Φ ; Δ)` variables map into `ABT`'s single de Bruijn telescope via `(phiMap, deltaMap)`;
- `weakenSec` changes only the secrecy label, which the target does not carry, and erases to its body. -/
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
  | .litAddr a _            => .node (.Con 906 1) (.cons 0 (mkPrimLit (UInt64.ofNat a.toNat)) .nil)
  | .litCap c _             => .node (.Con 910 1) (.cons 0 (encodeWordListABT (capWords c)) .nil)
  | .litAlg r x _           =>
    .node (.Con 920 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (encodeWordListABT (Sig.encodeWords r x)) .nil))
  | .phiVar v _             => .bvar (phiMap.getD (phiVarToIdx v) 0)
  | .deltaVar v             => .bvar (deltaMap.getD (deltaVarToIdx v) 0)
  | .weakenSec _ e          => embedSyntaxExprToABT regId phiMap deltaMap e
  | @Syntax.Expr.bvBin _ _ _ _ _ w _ op _ a b =>
    if w == 64 then
      mkPrimBin (embedBvBinOp op)
        (embedSyntaxExprToABT regId phiMap deltaMap a)
        (embedSyntaxExprToABT regId phiMap deltaMap b)
    else
      .node (.Obs 916 2)
        (.cons 0 (encodeWordListABT (encodeNatList [w, embedBvBinTag op]))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap a)
            (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap b) .nil)))
  | @Syntax.Expr.bvUlt _ _ _ _ _ w _ _ a b =>
    .node (.Obs 911 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs w))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap a)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap b) .nil)))
  | .wordToAddr e           =>
    .node (.Obs 915 0) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)
  | .addrOffset off base    =>
    .node (.Obs 917 1)
      (.cons 0 (mkPrimLit (UInt64.ofNat off.toNat))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap base) .nil))
  | .algNeg (r := r) e      =>
    .node (.Obs 912 1)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil))
  | .algScale (r := r) c e  =>
    .node (.Obs 913 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (encodeWordListABT (Sig.encodeWords r c))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)))
  | .algBin (r := r) op _ a b =>
    .node (.Obs 914 2)
      (.cons 0 (encodeWordListABT (encodeNatList [regId r, embedAlgBinTag op]))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap a)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap b) .nil)))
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
    mkShift .upNeg (.node (.Con 940 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs deg))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)))
  | .virtPullbackLin (r := r) w ct =>
    .node (.Obs 931 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (encodeWordListABT (Sig.encodeWords r w))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap ct) .nil)))
  | .virtAdd (r := r) _ u v =>
    .node (.Obs 932 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap u)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap v) .nil)))
  | .virtMul (r := r) _ u v =>
    .node (.Obs 933 2)
      (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r)))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap u)
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap v) .nil)))
  | .forceVirt e            =>
    .node (.Obs 934 0) (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap e) .nil)

@[expose] def embedRegWriteBatchToABT {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)}
    (phiMap deltaMap : List Nat) :
    {Δ : List (Syntax.BindEntry Sig)} → Syntax.RegWriteBatch Sig Φ Δ → ABT
  | _, .nil _ => .node (.Con 950 0) .nil
  | _, .cons rId _ val rest =>
    .node (.Con 951 3)
      (.cons 0 (encodeWordListABT (encodeNatLimbs rId))
        (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap val)
          (.cons 0 (embedRegWriteBatchToABT regId phiMap deltaMap rest) .nil)))

/-- Embed all 18 constructors of `Syntax.Term Sig Φ Δ pIn pOut ty sec` into `ABT(KernelOp)`.
Each constructor has a fixed head, and its register ids, address spaces, widths, banks, rights, fuel and
regime pairs sit in a word child:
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
      (.node (.Con 961 1) (.cons 0 (encodeWordListABT (encodeNatLimbs (regId r))) .nil))
      (embedSyntaxTyToABT regId (.alg r))
      (embedSyntaxTermToABT regId (pushScope1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .readReg r _ _ body =>
    mkCut .pos (.node (.Con 962 1) (.cons 0 (encodeWordListABT (encodeNatLimbs r)) .nil)) mkWord64Ty
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .readPc _ _ body =>
    mkCut .pos (.node (.Con 963 0) .nil) (embedSyntaxTyToABT regId .addr)
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .memLoad spc w _ _ _ addr body =>
    mkCut .pos
      (.node (.Obs 964 1)
        (.cons 0 (encodeWordListABT (encodeNatList [spc, w.byteCount]))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap addr) .nil)))
      mkWord64Ty
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) body)
  | .memStore spc w _ _ addr val body =>
    mkCut .pos
      (.node (.Obs 965 2)
        (.cons 0 (encodeWordListABT (encodeNatList [spc, w.byteCount]))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap addr)
            (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap val) .nil))))
      mkUnitTy
      (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (shiftScopeMap 1 deltaMap) body)
  | .specCapCheck bank rights _ cap onPass =>
    mkCut .pos
      (.node (.Obs 966 1)
        (.cons 0 (encodeWordListABT (encodeNatList [bank, rights.toNat]))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap cap) .nil)))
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
      (.cons 0 (.node (.Con 1100 2)
        (.cons 0 (encodeWordListABT (encodeNatLimbs fuel))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap init) .nil)))
        (.cons 1 (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) [0] step)
          (.cons 1 (embedSyntaxTermToABT regId (shiftScopeMap 1 phiMap) (pushScope1 deltaMap) cont) .nil)))
  | .bridgeCut (b := b) r₁ r₂ _ _ _ _ _ bits body =>
    mkLetPair .pos
      (.node (.Obs 1200 1)
        (.cons 0 (encodeWordListABT (encodeNatList [regId r₁, regId r₂]))
          (.cons 0 (embedSyntaxExprToABT regId phiMap deltaMap bits) .nil)))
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

/-- Word-list children are closed, so every substitution passes over them. -/
theorem subst_encodeWordListABT (σ : Nat → ABT) (ws : List UInt64) :
    ABT.subst σ (encodeWordListABT ws) = encodeWordListABT ws :=
  ABT.closed_subst_bypass σ _ ((summaryBound_zero_iff _).mp (encodeWordListABT_summary_closed ws))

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

set_option hygiene false in
/-- Peel one node: its kids, each with its binder count. -/
local macro "node_bound" : tactic =>
  `(tactic| (apply summaryBound_node; intro k cs hm
             simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm))

private theorem wordList_bound (d : Nat) (ws : List UInt64) : SummaryBound d (encodeWordListABT ws) :=
  summaryBound_any_depth (encodeWordListABT_summary_closed ws) d

private theorem primLit_bound (d : Nat) (w : UInt64) : SummaryBound d (mkPrimLit w) :=
  summaryBound_any_depth (fun h => by cases h) d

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
    · simp only [hw, ↓reduceIte]; exact primLit_bound _ _
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      node_bound
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact wordList_bound _ _
  | litAddr _ _ => node_bound; rcases hm with ⟨rfl, rfl⟩; exact primLit_bound _ _
  | litCap _ _ => node_bound; rcases hm with ⟨rfl, rfl⟩; exact wordList_bound _ _
  | litAlg _ _ _ => node_bound; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact wordList_bound _ _
  | phiVar v _ =>
    exact summaryBound_bvar.mpr (hPhi.2 (phiVarToIdx v) (by rw [hPhi.1]; exact phiVarToIdx_lt v))
  | deltaVar v =>
    exact summaryBound_bvar.mpr (hDelta.2 (deltaVarToIdx v) (by rw [hDelta.1]; exact deltaVarToIdx_lt v))
  | weakenSec _ _ ih => exact ih hDelta
  | @bvBin _ _ _ w _ _ sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    dsimp only [embedSyntaxExprToABT]
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte]
      node_bound
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
      · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      node_bound
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
      · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
      · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | bvUlt sp _ _ iha ihb | algBin _ sp _ _ iha ihb | virtAdd sp _ _ iha ihb
  | virtMul sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wordList_bound _ _
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | wordToAddr _ ih | readCommitted _ ih | forceVirt _ ih =>
    node_bound; rcases hm with ⟨rfl, rfl⟩; exact ih hDelta
  | addrOffset _ _ ih | algNeg _ ih =>
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · first | exact primLit_bound _ _ | exact wordList_bound _ _
    · exact ih hDelta
  | algScale _ _ ih | virtPullbackLin _ _ ih =>
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wordList_bound _ _
    · exact wordList_bound _ _
    · exact ih hDelta
  | pair sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iha ⟨hDelta.1.trans h1.symm, hDelta.2⟩
    · exact ihb ⟨hDelta.1.trans h2.symm, hDelta.2⟩
  | @inl _ a b _ _ ih | @inr _ a b _ _ ih =>
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId a) _
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId b) _
    · exact ih hDelta
  | virtLift _ _ ih =>
    node_bound; rcases hm with ⟨rfl, rfl⟩
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wordList_bound _ _
    · exact ih hDelta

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
    node_bound
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wordList_bound _ _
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
    · node_bound; rcases hm with ⟨rfl, rfl⟩; exact wordList_bound _ _
    · exact summaryBound_any_depth (embedSyntaxTy_summary_closed regId (.alg r)) _
    · exact ihBody (validScopeMap_push1 hPhi) (validScopeMap_shift 1 hDelta)
  | readReg _ _ _ _ ihBody =>
    apply summaryBound_node; intro k cs hm
    simp only [summaryKids, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · node_bound; rcases hm with ⟨rfl, rfl⟩; exact wordList_bound _ _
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ addr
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ cap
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ init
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
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact wordList_bound _ _
      · exact embedSyntaxExpr_summaryBound regId hPhi ⟨hDelta.1.trans h1.symm, hDelta.2⟩ bits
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

/-! ### Whole-tree decoding of the `Expr` and `Term` embeddings

`decodeRawSyntaxExpr?` and `decodeRawSyntaxTerm?` read an embedded tree back. They are given a partial
inverse of the variable maps, which says which `Φ` or `Δ` position a de Bruijn index names. When the maps
send the variables in scope to distinct indices, decoding an embedding returns `toRawSyntaxExpr` /
`toRawSyntaxTerm` of the source, so equal embeddings have equal raw trees. -/

/-- What `embedSyntaxExprToABT` keeps of an expression: every constructor and variable position, with
each literal, width, regime id, degree and opcode as the closed word-list or literal child that carries it.
It does not keep typing indices, secrecy labels (`weakenSec` erases), or `UnusedCtx` and `SplitCtx`
witnesses. -/
inductive RawSyntaxExpr where
  | unit
  | bool (b : Bool)
  | word64 (x : UInt64)
  | wordN (w v : ABT)
  | addr (x : UInt64)
  | cap (m : ABT)
  | alg (r x : ABT)
  | phi (i : Nat)
  | delta (j : Nat)
  | bin64 (op : ABT.BinPrim64) (a b : RawSyntaxExpr)
  | binN (m : ABT) (a b : RawSyntaxExpr)
  | ult (m : ABT) (a b : RawSyntaxExpr)
  | toAddr (e : RawSyntaxExpr)
  | addrOffset (off : UInt64) (base : RawSyntaxExpr)
  | neg (m : ABT) (e : RawSyntaxExpr)
  | scale (r c : ABT) (e : RawSyntaxExpr)
  | algBin (m : ABT) (a b : RawSyntaxExpr)
  | pair (a b : RawSyntaxExpr)
  | inl (A B : ABT) (e : RawSyntaxExpr)
  | inr (A B : ABT) (e : RawSyntaxExpr)
  | readCommitted (e : RawSyntaxExpr)
  | virtLift (d : ABT) (e : RawSyntaxExpr)
  | pullback (r w : ABT) (e : RawSyntaxExpr)
  | virtAdd (m : ABT) (u v : RawSyntaxExpr)
  | virtMul (m : ABT) (u v : RawSyntaxExpr)
  | force (e : RawSyntaxExpr)

/-- What `embedRegWriteBatchToABT` keeps: each register id (as its limb child) and value, in order. -/
inductive RawRegWriteBatch where
  | nil
  | cons (m : ABT) (val : RawSyntaxExpr) (rest : RawRegWriteBatch)

/-- What `embedSyntaxTermToABT` keeps of a term, with sort annotations as their embedded (closed) trees.
Besides what `RawSyntaxExpr` drops, it does not keep the `FIPGrade` of a binder, phase indices and their
proofs, the challenge codec of `squeezeChallenge` (fixed by the regime), or the `UnusedCtx` producer of
`parCommit`. -/
inductive RawSyntaxTerm where
  | ret (e : RawSyntaxExpr)
  | letNeed (rhs : RawSyntaxExpr) (a : ABT) (body : RawSyntaxTerm)
  | letPhi (rhs : RawSyntaxTerm) (a : ABT) (body : RawSyntaxTerm)
  | letPair (scrut : RawSyntaxExpr) (b : ABT) (body : RawSyntaxTerm)
  | shiftCommit (holder tag : UInt64) (rhs : RawSyntaxExpr) (a : ABT) (body : RawSyntaxTerm)
  | squeeze (m : ABT) (body : RawSyntaxTerm)
  | readReg (m : ABT) (body : RawSyntaxTerm)
  | readPc (body : RawSyntaxTerm)
  | memLoad (m : ABT) (addr : RawSyntaxExpr) (body : RawSyntaxTerm)
  | memStore (m : ABT) (addr val : RawSyntaxExpr) (body : RawSyntaxTerm)
  | specCap (m : ABT) (cap : RawSyntaxExpr) (body : RawSyntaxTerm)
  | parCommit (batch : RawRegWriteBatch) (pc : Option RawSyntaxExpr) (body : RawSyntaxTerm)
  | caseSum (scrut : RawSyntaxExpr) (b : ABT) (l r : RawSyntaxTerm)
  | gammaMux (cond : RawSyntaxExpr) (b : ABT) (t f : RawSyntaxTerm)
  | thetaLoop (m : ABT) (init : RawSyntaxExpr) (step cont : RawSyntaxTerm)
  | bridgeCut (m : ABT) (bits : RawSyntaxExpr) (b : ABT) (body : RawSyntaxTerm)
  | parkCut (m : ABT) (neg : ABT) (w : RawSyntaxExpr)
  | fillCut (half plug : RawSyntaxExpr) (out : ABT) (body : RawSyntaxTerm)

@[expose] def toRawSyntaxExpr {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel} : Syntax.Expr Sig Φ Δ ty sec → RawSyntaxExpr
  | .litUnit _ => .unit
  | .litBool b _ => .bool b
  | @Syntax.Expr.litWord _ _ _ w _ v _ =>
    if w == 64 then .word64 (UInt64.ofNat v.toNat)
    else .wordN (encodeWordListABT (encodeNatLimbs w)) (encodeWordListABT (encodeNatLimbs v.toNat))
  | .litAddr a _ => .addr (UInt64.ofNat a.toNat)
  | .litCap c _ => .cap (encodeWordListABT (capWords c))
  | .litAlg r x _ =>
    .alg (encodeWordListABT (encodeNatLimbs (regId r))) (encodeWordListABT (Sig.encodeWords r x))
  | .phiVar v _ => .phi (phiVarToIdx v)
  | .deltaVar v => .delta (deltaVarToIdx v)
  | .weakenSec _ e => toRawSyntaxExpr regId e
  | @Syntax.Expr.bvBin _ _ _ _ _ w _ op _ a b =>
    if w == 64 then .bin64 (embedBvBinOp op) (toRawSyntaxExpr regId a) (toRawSyntaxExpr regId b)
    else .binN (encodeWordListABT (encodeNatList [w, embedBvBinTag op]))
      (toRawSyntaxExpr regId a) (toRawSyntaxExpr regId b)
  | @Syntax.Expr.bvUlt _ _ _ _ _ w _ _ a b =>
    .ult (encodeWordListABT (encodeNatLimbs w)) (toRawSyntaxExpr regId a) (toRawSyntaxExpr regId b)
  | .wordToAddr e => .toAddr (toRawSyntaxExpr regId e)
  | .addrOffset off base => .addrOffset (UInt64.ofNat off.toNat) (toRawSyntaxExpr regId base)
  | .algNeg (r := r) e => .neg (encodeWordListABT (encodeNatLimbs (regId r))) (toRawSyntaxExpr regId e)
  | .algScale (r := r) c e =>
    .scale (encodeWordListABT (encodeNatLimbs (regId r))) (encodeWordListABT (Sig.encodeWords r c))
      (toRawSyntaxExpr regId e)
  | .algBin (r := r) op _ a b =>
    .algBin (encodeWordListABT (encodeNatList [regId r, embedAlgBinTag op]))
      (toRawSyntaxExpr regId a) (toRawSyntaxExpr regId b)
  | .pair _ a b => .pair (toRawSyntaxExpr regId a) (toRawSyntaxExpr regId b)
  | .inl (a := a) (b := b) e =>
    .inl (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b) (toRawSyntaxExpr regId e)
  | .inr (a := a) (b := b) e =>
    .inr (embedSyntaxTyToABT regId a) (embedSyntaxTyToABT regId b) (toRawSyntaxExpr regId e)
  | .readCommitted e => .readCommitted (toRawSyntaxExpr regId e)
  | .virtLift deg e => .virtLift (encodeWordListABT (encodeNatLimbs deg)) (toRawSyntaxExpr regId e)
  | .virtPullbackLin (r := r) w ct =>
    .pullback (encodeWordListABT (encodeNatLimbs (regId r))) (encodeWordListABT (Sig.encodeWords r w))
      (toRawSyntaxExpr regId ct)
  | .virtAdd (r := r) _ u v =>
    .virtAdd (encodeWordListABT (encodeNatLimbs (regId r))) (toRawSyntaxExpr regId u) (toRawSyntaxExpr regId v)
  | .virtMul (r := r) _ u v =>
    .virtMul (encodeWordListABT (encodeNatLimbs (regId r))) (toRawSyntaxExpr regId u) (toRawSyntaxExpr regId v)
  | .forceVirt e => .force (toRawSyntaxExpr regId e)

@[expose] def toRawRegWriteBatch {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} :
    {Δ : List (Syntax.BindEntry Sig)} → Syntax.RegWriteBatch Sig Φ Δ → RawRegWriteBatch
  | _, .nil _ => .nil
  | _, .cons rId _ val rest =>
    .cons (encodeWordListABT (encodeNatLimbs rId)) (toRawSyntaxExpr regId val) (toRawRegWriteBatch regId rest)

@[expose] def toRawSyntaxTerm {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel} :
    Syntax.Term Sig Φ Δ pIn pOut ty sec → RawSyntaxTerm
  | .ret _ e => .ret (toRawSyntaxExpr regId e)
  | .letNeed (a := a) _ _ _ rhs body =>
    .letNeed (toRawSyntaxExpr regId rhs) (embedSyntaxTyToABT regId a) (toRawSyntaxTerm regId body)
  | .letPhi (a := a) _ rhs body =>
    .letPhi (toRawSyntaxTerm regId rhs) (embedSyntaxTyToABT regId a) (toRawSyntaxTerm regId body)
  | .letPair (b := b) _ _ _ _ _ scrut body =>
    .letPair (toRawSyntaxExpr regId scrut) (embedSyntaxTyToABT regId b) (toRawSyntaxTerm regId body)
  | .shiftCommit (a := a) holder tagWord _ _ _ rhs body =>
    .shiftCommit holder.tagWord tagWord (toRawSyntaxExpr regId rhs) (embedSyntaxTyToABT regId (.downPos a))
      (toRawSyntaxTerm regId body)
  | .squeezeChallenge r _ _ body =>
    .squeeze (encodeWordListABT (encodeNatLimbs (regId r))) (toRawSyntaxTerm regId body)
  | .readReg r _ _ body => .readReg (encodeWordListABT (encodeNatLimbs r)) (toRawSyntaxTerm regId body)
  | .readPc _ _ body => .readPc (toRawSyntaxTerm regId body)
  | .memLoad spc w _ _ _ addr body =>
    .memLoad (encodeWordListABT (encodeNatList [spc, w.byteCount])) (toRawSyntaxExpr regId addr)
      (toRawSyntaxTerm regId body)
  | .memStore spc w _ _ addr val body =>
    .memStore (encodeWordListABT (encodeNatList [spc, w.byteCount])) (toRawSyntaxExpr regId addr)
      (toRawSyntaxExpr regId val) (toRawSyntaxTerm regId body)
  | .specCapCheck bank rights _ cap onPass =>
    .specCap (encodeWordListABT (encodeNatList [bank, rights.toNat])) (toRawSyntaxExpr regId cap)
      (toRawSyntaxTerm regId onPass)
  | .parCommit _ _ regWrites nextPc _ body =>
    .parCommit (toRawRegWriteBatch regId regWrites) (nextPc.map (toRawSyntaxExpr regId))
      (toRawSyntaxTerm regId body)
  | .caseSum (b := b) _ _ _ _ _ scrut left right =>
    .caseSum (toRawSyntaxExpr regId scrut) (embedSyntaxTyToABT regId b) (toRawSyntaxTerm regId left)
      (toRawSyntaxTerm regId right)
  | .gammaMux (b := b) _ cond thenBr elseBr =>
    .gammaMux (toRawSyntaxExpr regId cond) (embedSyntaxTyToABT regId b) (toRawSyntaxTerm regId thenBr)
      (toRawSyntaxTerm regId elseBr)
  | .thetaLoop fuel _ init step cont =>
    .thetaLoop (encodeWordListABT (encodeNatLimbs fuel)) (toRawSyntaxExpr regId init)
      (toRawSyntaxTerm regId step) (toRawSyntaxTerm regId cont)
  | .bridgeCut (b := b) r₁ r₂ _ _ _ _ _ bits body =>
    .bridgeCut (encodeWordListABT (encodeNatList [regId r₁, regId r₂])) (toRawSyntaxExpr regId bits)
      (embedSyntaxTyToABT regId b) (toRawSyntaxTerm regId body)
  | .parkCut slotIdx gen demandTag negDemand expectedPlug demandWords _ posW =>
    .parkCut (encodeWordListABT (encodeParkCutMetaWords negDemand slotIdx gen demandTag expectedPlug demandWords))
      (embedSyntaxTyToABT regId negDemand) (toRawSyntaxExpr regId posW)
  | .fillCut (outTy := outTy) _ _ _ _ _ _ half plug resumeBody =>
    .fillCut (toRawSyntaxExpr regId half) (toRawSyntaxExpr regId plug) (embedSyntaxTyToABT regId outTy)
      (toRawSyntaxTerm regId resumeBody)

/-! #### Inverting the variable maps -/

/-- The variable a de Bruijn index names, given which `Φ` (`true`) or `Δ` (`false`) position it is. -/
@[expose] def rawVar : Bool × Nat → RawSyntaxExpr
  | (true, i) => .phi i
  | (false, j) => .delta j

/-- `inv` inverts `(phiMap, deltaMap)` on the first `nΦ` and `nΔ` positions. -/
@[expose] def ScopeInvOk (inv : Nat → Option (Bool × Nat)) (phiMap deltaMap : List Nat)
    (nΦ nΔ : Nat) : Prop :=
  nΦ ≤ phiMap.length ∧ nΔ ≤ deltaMap.length ∧
  (∀ i, i < nΦ → inv (phiMap.getD i 0) = some (true, i)) ∧
  (∀ j, j < nΔ → inv (deltaMap.getD j 0) = some (false, j))

/-- Under a binder that the source does not see. -/
@[expose] def invShift (inv : Nat → Option (Bool × Nat)) : Nat → Option (Bool × Nat)
  | 0 => none
  | k + 1 => inv k

/-- Under a fresh `Φ` binder. -/
@[expose] def invPushPhi (inv : Nat → Option (Bool × Nat)) : Nat → Option (Bool × Nat)
  | 0 => some (true, 0)
  | k + 1 => (inv k).map fun p => if p.1 then (true, p.2 + 1) else p

/-- Under a fresh `Δ` binder. -/
@[expose] def invPushDelta (inv : Nat → Option (Bool × Nat)) : Nat → Option (Bool × Nat)
  | 0 => some (false, 0)
  | k + 1 => (inv k).map fun p => if p.1 then p else (false, p.2 + 1)

theorem scopeInvOk_empty : ScopeInvOk (fun _ => none) [] [] 0 0 :=
  ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem ScopeInvOk.lenΔ {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b b' : Nat}
    (h : ScopeInvOk inv p d a b) (hb : b' = b) : ScopeInvOk inv p d a b' := hb ▸ h

private theorem getD_pushScope1_succ (m : List Nat) (j : Nat) (hj : j < m.length) :
    (pushScope1 m).getD (j + 1) 0 = m.getD j 0 + 1 := by
  change (shiftScopeMap 1 m).getD j 0 = m.getD j 0 + 1
  exact getD_shiftScopeMap 1 j m hj

private theorem getD_pushScope2_succ2 (m : List Nat) (j : Nat) (hj : j < m.length) :
    (pushScope2 m).getD (j + 2) 0 = m.getD j 0 + 2 := by
  change (shiftScopeMap 2 m).getD j 0 = m.getD j 0 + 2
  exact getD_shiftScopeMap 2 j m hj

private theorem length_shiftScopeMap (k : Nat) (m : List Nat) : (shiftScopeMap k m).length = m.length := by
  simp [shiftScopeMap]

private theorem scopeInvOk_pushDelta {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b : Nat}
    (h : ScopeInvOk inv p d a b) :
    ScopeInvOk (invPushDelta inv) (shiftScopeMap 1 p) (pushScope1 d) a (b + 1) := by
  obtain ⟨hp, hd, hP, hD⟩ := h
  refine ⟨by rw [length_shiftScopeMap]; exact hp,
    by simp only [pushScope1, List.length_cons, length_shiftScopeMap]; omega, fun i hi => ?_, fun j hj => ?_⟩
  · rw [getD_shiftScopeMap 1 i p (by omega)]
    show (inv (p.getD i 0)).map _ = _
    rw [hP i hi]; rfl
  · cases j with
    | zero => rfl
    | succ j =>
      rw [getD_pushScope1_succ d j (by omega)]
      show (inv (d.getD j 0)).map _ = _
      rw [hD j (by omega)]; rfl

private theorem scopeInvOk_pushPhi {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b : Nat}
    (h : ScopeInvOk inv p d a b) :
    ScopeInvOk (invPushPhi inv) (pushScope1 p) (shiftScopeMap 1 d) (a + 1) b := by
  obtain ⟨hp, hd, hP, hD⟩ := h
  refine ⟨by simp only [pushScope1, List.length_cons, length_shiftScopeMap]; omega,
    by rw [length_shiftScopeMap]; exact hd, fun i hi => ?_, fun j hj => ?_⟩
  · cases i with
    | zero => rfl
    | succ i =>
      rw [getD_pushScope1_succ p i (by omega)]
      show (inv (p.getD i 0)).map _ = _
      rw [hP i (by omega)]; rfl
  · rw [getD_shiftScopeMap 1 j d (by omega)]
    show (inv (d.getD j 0)).map _ = _
    rw [hD j hj]; rfl

private theorem scopeInvOk_shift {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b : Nat}
    (h : ScopeInvOk inv p d a b) :
    ScopeInvOk (invShift inv) (shiftScopeMap 1 p) (shiftScopeMap 1 d) a b := by
  obtain ⟨hp, hd, hP, hD⟩ := h
  refine ⟨by rw [length_shiftScopeMap]; exact hp, by rw [length_shiftScopeMap]; exact hd,
    fun i hi => ?_, fun j hj => ?_⟩
  · rw [getD_shiftScopeMap 1 i p (by omega)]; exact hP i hi
  · rw [getD_shiftScopeMap 1 j d (by omega)]; exact hD j hj

private theorem scopeInvOk_pushDelta2 {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b : Nat}
    (h : ScopeInvOk inv p d a b) :
    ScopeInvOk (invPushDelta (invPushDelta inv)) (shiftScopeMap 2 p) (pushScope2 d) a (b + 2) := by
  obtain ⟨hp, hd, hP, hD⟩ := h
  refine ⟨by rw [length_shiftScopeMap]; exact hp,
    by simp only [pushScope2, List.length_cons, length_shiftScopeMap]; omega, fun i hi => ?_, fun j hj => ?_⟩
  · rw [getD_shiftScopeMap 2 i p (by omega)]
    show ((inv (p.getD i 0)).map _).map _ = _
    rw [hP i hi]; rfl
  · match j with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      rw [getD_pushScope2_succ2 d j (by omega)]
      show ((inv (d.getD j 0)).map _).map _ = _
      rw [hD j (by omega)]; rfl

private theorem scopeInvOk_loopStep {inv : Nat → Option (Bool × Nat)} {p d : List Nat} {a b : Nat}
    (h : ScopeInvOk inv p d a b) :
    ScopeInvOk (invPushDelta inv) (shiftScopeMap 1 p) [0] a 1 := by
  obtain ⟨hp, _, hP, _⟩ := h
  refine ⟨by rw [length_shiftScopeMap]; exact hp, Nat.le_refl 1, fun i hi => ?_, fun j hj => ?_⟩
  · rw [getD_shiftScopeMap 1 i p (by omega)]
    show (inv (p.getD i 0)).map _ = _
    rw [hP i hi]; rfl
  · have : j = 0 := by omega
    subst this; rfl

/-! #### Decoders

Each decoder is a two-case recursion that decodes every child, followed by a non-recursive reading of
the node. The reading does all the dispatch on tags, so the recursion's equations stay small. -/

/-- Read one expression node from its operator and its children with their decodings. A `↓⁺` shift is
read through, which is how the producer of a `shiftCommit` is reached; no expression embeds to one. -/
@[expose] def exprNode (op : KernelOp) (ks : List (ABT × Option RawSyntaxExpr)) : Option RawSyntaxExpr :=
  match op, ks with
  | .Con 1 0, [] => some .unit
  | .Con 2 0, [] => some (.bool false)
  | .Con 3 0, [] => some (.bool true)
  | .Con 905 2, [(w, _), (v, _)] => some (.wordN w v)
  | .Con 906 1, [(x, _)] => (litOf? x).map .addr
  | .Con 910 1, [(m, _)] => some (.cap m)
  | .Con 920 2, [(r, _), (x, _)] => some (.alg r x)
  | .Con 710 2, [(_, some a), (_, some b)] => some (.pair a b)
  | .Con 10 3, [(A, _), (B, _), (_, some e)] => some (.inl A B e)
  | .Con 11 3, [(A, _), (B, _), (_, some e)] => some (.inr A B e)
  | .Con 940 2, [(d, _), (_, some e)] => some (.virtLift d e)
  | .Shift .upNeg, [(_, some (.virtLift d e))] => some (.virtLift d e)
  | .Shift .downPos, [(_, some e)] => some e
  | .Prim64 (.lit w), [] => some (.word64 w)
  | .Prim64 (.bin o), [(_, some a), (_, some b)] => some (.bin64 o a b)
  | .Obs 915 0, [(_, some e)] => some (.toAddr e)
  | .Obs 930 0, [(_, some e)] => some (.readCommitted e)
  | .Obs 934 0, [(_, some e)] => some (.force e)
  | .Obs 917 1, [(o, _), (_, some e)] => (litOf? o).map (RawSyntaxExpr.addrOffset · e)
  | .Obs 912 1, [(m, _), (_, some e)] => some (.neg m e)
  | .Obs 913 2, [(r, _), (c, _), (_, some e)] => some (.scale r c e)
  | .Obs 931 2, [(r, _), (w, _), (_, some e)] => some (.pullback r w e)
  | .Obs 916 2, [(m, _), (_, some a), (_, some b)] => some (.binN m a b)
  | .Obs 911 2, [(m, _), (_, some a), (_, some b)] => some (.ult m a b)
  | .Obs 914 2, [(m, _), (_, some a), (_, some b)] => some (.algBin m a b)
  | .Obs 932 2, [(m, _), (_, some a), (_, some b)] => some (.virtAdd m a b)
  | .Obs 933 2, [(m, _), (_, some a), (_, some b)] => some (.virtMul m a b)
  | _, _ => none

mutual
  @[expose] def decodeRawSyntaxExpr? (inv : Nat → Option (Bool × Nat)) : ABT → Option RawSyntaxExpr
    | .bvar k => (inv k).map rawVar
    | .node op kids => exprNode op (decodeExprKids inv kids)

  @[expose] def decodeExprKids (inv : Nat → Option (Bool × Nat)) :
      {ks : List Nat} → ScopedKids ks → List (ABT × Option RawSyntaxExpr)
    | _, .nil => []
    | _, .cons _ b rest => (b, decodeRawSyntaxExpr? inv b) :: decodeExprKids inv rest
end

@[expose] def batchNode (inv : Nat → Option (Bool × Nat)) (op : KernelOp)
    (ks : List (ABT × Option RawRegWriteBatch)) : Option RawRegWriteBatch :=
  match op, ks with
  | .Con 950 0, [] => some .nil
  | .Con 951 3, [(m, _), (v, _), (_, some r)] => (decodeRawSyntaxExpr? inv v).map (.cons m · r)
  | _, _ => none

mutual
  @[expose] def decodeRawRegWriteBatch? (inv : Nat → Option (Bool × Nat)) : ABT → Option RawRegWriteBatch
    | .bvar _ => none
    | .node op kids => batchNode inv op (decodeBatchKids inv kids)

  @[expose] def decodeBatchKids (inv : Nat → Option (Bool × Nat)) :
      {ks : List Nat} → ScopedKids ks → List (ABT × Option RawRegWriteBatch)
    | _, .nil => []
    | _, .cons _ b rest => (b, decodeRawRegWriteBatch? inv b) :: decodeBatchKids inv rest
end

/-- Every child of a node with its decoding as an expression. -/
@[expose] def exprViews (inv : Nat → Option (Bool × Nat)) (x : ABT) : List (ABT × Option RawSyntaxExpr) :=
  (childrenOf x).map fun c => (c, decodeRawSyntaxExpr? inv c)

@[expose] def pcRead (op : KernelOp) (ks : List (ABT × Option RawSyntaxExpr)) : Option (Option RawSyntaxExpr) :=
  match op, ks with
  | .Con 955 0, [] => some none
  | .Con 956 1, [(_, some e)] => some (some e)
  | _, _ => none

/-- The optional next program counter of `parCommit`. -/
@[expose] def decodeRawNextPc? (inv : Nat → Option (Bool × Nat)) (pc : ABT) : Option (Option RawSyntaxExpr) :=
  match pc with
  | .node op _ => pcRead op (exprViews inv pc)
  | .bvar _ => none

/-- Every child of a node with its decodings as an expression, a register batch and a next pc. -/
@[expose] def fullViews (inv : Nat → Option (Bool × Nat)) (x : ABT) :
    List (ABT × Option RawSyntaxExpr × Option RawRegWriteBatch × Option (Option RawSyntaxExpr)) :=
  (childrenOf x).map fun c =>
    (c, decodeRawSyntaxExpr? inv c, decodeRawRegWriteBatch? inv c, decodeRawNextPc? inv c)

/-- Heads that only a machine or protocol cut puts in the producer slot of `Cut .pos`. -/
@[expose] def isCutPosHead (t : ABT) : Bool :=
  match t with
  | .node (.Con tag ar) _ =>
    (tag == 960 && ar == 3) || (tag == 961 && ar == 1) || (tag == 962 && ar == 1) ||
      (tag == 963 && ar == 0) || (tag == 957 && ar == 2)
  | .node (.Obs sel ar) _ => (sel == 964 && ar == 1) || (sel == 965 && ar == 2) || (sel == 966 && ar == 1)
  | _ => false

/-- Heads that only `bridgeCut` and `fillCut` put in the scrutinee slot of `ElimPos .pos [2]`. -/
@[expose] def isLetPairHead (t : ABT) : Bool :=
  match t with
  | .node (.Obs sel ar) _ => sel == 1200 && ar == 1
  | .node (.Con tag ar) _ => tag == 1350 && ar == 2
  | _ => false

/-- Read a machine or protocol cut from its producer's operator and children, its sort child, and its
body decoded under each of the three scope changes such a cut can make. -/
@[expose] def cutPosRead (op : KernelOp)
    (ks : List (ABT × Option RawSyntaxExpr × Option RawRegWriteBatch × Option (Option RawSyntaxExpr)))
    (ty : ABT) (bodyDelta bodyPhi bodyShift : Option RawSyntaxTerm) : Option RawSyntaxTerm :=
  match op, ks with
  | .Con 960 3, [(_, some (.word64 hw), _, _), (_, some (.word64 tg), _, _), (_, some r, _, _)] =>
    bodyDelta.map (.shiftCommit hw tg r ty ·)
  | .Con 961 1, [(m, _, _, _)] => bodyPhi.map (.squeeze m)
  | .Con 962 1, [(m, _, _, _)] => bodyDelta.map (.readReg m)
  | .Con 963 0, [] => bodyDelta.map .readPc
  | .Con 957 2, [(_, _, some b, _), (_, _, _, some p)] => bodyShift.map (.parCommit b p)
  | .Obs 964 1, [(m, _, _, _), (_, some ra, _, _)] => bodyDelta.map (.memLoad m ra)
  | .Obs 965 2, [(m, _, _, _), (_, some ra, _, _), (_, some rv, _, _)] => bodyShift.map (.memStore m ra rv)
  | .Obs 966 1, [(m, _, _, _), (_, some rc, _, _)] => bodyShift.map (.specCap m rc)
  | _, _ => none

@[expose] def cutPosNode (inv : Nat → Option (Bool × Nat)) (x ty : ABT)
    (bodyDelta bodyPhi bodyShift : Option RawSyntaxTerm) : Option RawSyntaxTerm :=
  match x with
  | .node op _ => cutPosRead op (fullViews inv x) ty bodyDelta bodyPhi bodyShift
  | .bvar _ => none

/-- Read `bridgeCut` or `fillCut` from its scrutinee's operator and children. -/
@[expose] def letPairRead (op : KernelOp) (ks : List (ABT × Option RawSyntaxExpr)) (m : ABT)
    (rb : RawSyntaxTerm) : Option RawSyntaxTerm :=
  match op, ks with
  | .Obs 1200 1, [(w, _), (_, some rbits)] => some (.bridgeCut w rbits m rb)
  | .Con 1350 2, [(_, some rh), (_, some rp)] => some (.fillCut rh rp m rb)
  | _, _ => none

@[expose] def letPairHeadNode (inv : Nat → Option (Bool × Nat)) (s m : ABT) (rb : RawSyntaxTerm) :
    Option RawSyntaxTerm :=
  match s with
  | .node op _ => letPairRead op (exprViews inv s) m rb
  | .bvar _ => none

/-- Read `thetaLoop` from its head's operator and children and its decoded step and continuation. -/
@[expose] def thetaRead (op : KernelOp) (ks : List (ABT × Option RawSyntaxExpr))
    (step cont : Option RawSyntaxTerm) : Option RawSyntaxTerm :=
  match op, ks, step, cont with
  | .Con 1100 2, [(f, _), (_, some ri)], some rs, some rc => some (.thetaLoop f ri rs rc)
  | _, _, _, _ => none

@[expose] def thetaNode (inv : Nat → Option (Bool × Nat)) (h : ABT)
    (step cont : Option RawSyntaxTerm) : Option RawSyntaxTerm :=
  match h with
  | .node op _ => thetaRead op (exprViews inv h) step cont
  | .bvar _ => none

/-- Read one term node from its operator, its children with their term decoders, and its children
decoded as expressions. A node with no term head is read as an expression in `ret`. -/
@[expose] def termRead (inv : Nat → Option (Bool × Nat)) (t : ABT) (op : KernelOp)
    (ks : List (ABT × ((Nat → Option (Bool × Nat)) → Option RawSyntaxTerm)))
    (es : List (ABT × Option RawSyntaxExpr)) : Option RawSyntaxTerm :=
  match op, ks, es with
  | .Cut .need, [_, (ty, _), (_, body)], [(_, some r), _, _] =>
    (body (invPushDelta inv)).map (.letNeed r ty ·)
  | .Cut .pos, [(x, dx), (ty, _), (_, body)], _ =>
    if isCutPosHead x then
      cutPosNode inv x ty (body (invPushDelta inv)) (body (invPushPhi inv)) (body (invShift inv))
    else
      match dx inv, body (invPushPhi inv) with
      | some r, some b => some (.letPhi r ty b)
      | _, _ => none
  | .ElimPos .pos [2], [(s, _), (m, _), (_, body)], [(_, ds), _, _] =>
    match body (invPushDelta (invPushDelta inv)) with
    | none => none
    | some rb =>
      if isLetPairHead s then letPairHeadNode inv s m rb
      else ds.map (RawSyntaxTerm.letPair · m rb)
  | .ElimPos .pos [1, 1], [_, (m, _), (_, l), (_, r)], [(_, some rs), _, _, _] =>
    match l (invPushDelta inv), r (invPushDelta inv) with
    | some rl, some rr => some (.caseSum rs m rl rr)
    | _, _ => none
  | .ElimPos .coneed [0, 0], [_, (m, _), (_, tb), (_, fb)], [(_, some rs), _, _, _] =>
    match tb inv, fb inv with
    | some rt, some rf => some (.gammaMux rs m rt rf)
    | _, _ => none
  | .Cocase [0, 1, 1], [(h, _), (_, step), (_, cont)], _ =>
    thetaNode inv h (step (invPushDelta inv)) (cont (invPushDelta inv))
  | .Con 1300 3, [(m, _), (ty, _), _], [_, _, (_, some rw)] => some (.parkCut m ty rw)
  | _, _, _ => (decodeRawSyntaxExpr? inv t).map .ret

@[expose] def termNode (inv : Nat → Option (Bool × Nat)) (t : ABT) (op : KernelOp)
    (ks : List (ABT × ((Nat → Option (Bool × Nat)) → Option RawSyntaxTerm))) : Option RawSyntaxTerm :=
  termRead inv t op ks (exprViews inv t)

mutual
  @[expose] def decodeRawSyntaxTerm? : ABT → (Nat → Option (Bool × Nat)) → Option RawSyntaxTerm
    | .bvar k, inv => (decodeRawSyntaxExpr? inv (.bvar k)).map .ret
    | .node op kids, inv => termNode inv (.node op kids) op (decodeTermKids kids)

  @[expose] def decodeTermKids :
      {ks : List Nat} → ScopedKids ks → List (ABT × ((Nat → Option (Bool × Nat)) → Option RawSyntaxTerm))
    | _, .nil => []
    | _, .cons _ b rest => (b, decodeRawSyntaxTerm? b) :: decodeTermKids rest
end

/-! #### Decoding an embedding returns its raw tree -/

theorem decodeRawSyntaxExpr_embed {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {inv : Nat → Option (Bool × Nat)} {phiMap deltaMap : List Nat}
    (hInv : ScopeInvOk inv phiMap deltaMap Φ.length Δ.length)
    (e : Syntax.Expr Sig Φ Δ ty sec) :
    decodeRawSyntaxExpr? inv (embedSyntaxExprToABT regId phiMap deltaMap e) =
      some (toRawSyntaxExpr regId e) := by
  induction e with
  | litUnit _ => rfl
  | litBool b _ => cases b <;> rfl
  | @litWord _ w _ _ _ =>
    by_cases hw : w = 64
    · subst hw; rfl
    · have hb : (w == 64) = false := by simp [hw]
      simp only [embedSyntaxExprToABT, toRawSyntaxExpr, hb, Bool.false_eq_true, ↓reduceIte]
      rfl
  | litAddr _ _ | litCap _ _ | litAlg _ _ _ => rfl
  | phiVar v _ =>
    simp only [embedSyntaxExprToABT, decodeRawSyntaxExpr?, hInv.2.2.1 _ (phiVarToIdx_lt v)]
    rfl
  | deltaVar v =>
    simp only [embedSyntaxExprToABT, decodeRawSyntaxExpr?, hInv.2.2.2 _ (deltaVarToIdx_lt v)]
    rfl
  | weakenSec _ _ ih => exact ih hInv
  | @bvBin _ _ _ w _ _ sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    have ha := iha (hInv.lenΔ h1)
    have hb := ihb (hInv.lenΔ h2)
    by_cases hw : w = 64
    · subst hw
      simp only [embedSyntaxExprToABT, toRawSyntaxExpr, beq_self_eq_true, ↓reduceIte, mkPrimBin,
        decodeRawSyntaxExpr?, decodeExprKids, ha, hb]
      rfl
    · have hwb : (w == 64) = false := by simp [hw]
      simp only [embedSyntaxExprToABT, toRawSyntaxExpr, hwb, Bool.false_eq_true, ↓reduceIte,
        decodeRawSyntaxExpr?, decodeExprKids, ha, hb]
      rfl
  | bvUlt sp _ _ iha ihb | algBin _ sp _ _ iha ihb | virtAdd sp _ _ iha ihb
  | virtMul sp _ _ iha ihb | pair sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxExprToABT, decodeRawSyntaxExpr?, decodeExprKids, iha (hInv.lenΔ h1),
      ihb (hInv.lenΔ h2)]
    rfl
  | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih | readCommitted _ ih
  | virtPullbackLin _ _ ih | forceVirt _ ih | inl _ ih | inr _ ih =>
    simp only [embedSyntaxExprToABT, mkInl, mkInr, decodeRawSyntaxExpr?, decodeExprKids, ih hInv]
    rfl
  | virtLift _ _ ih =>
    simp only [embedSyntaxExprToABT, mkShift, decodeRawSyntaxExpr?, decodeExprKids, ih hInv]
    rfl

private theorem decodeRawRegWriteBatch_embed {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {inv : Nat → Option (Bool × Nat)} {phiMap deltaMap : List Nat}
    (hInv : ScopeInvOk inv phiMap deltaMap Φ.length Δ.length)
    (b : Syntax.RegWriteBatch Sig Φ Δ) :
    decodeRawRegWriteBatch? inv (embedRegWriteBatchToABT regId phiMap deltaMap b) =
      some (toRawRegWriteBatch regId b) := by
  induction b with
  | nil _ => rfl
  | cons _ sp val _ ih =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedRegWriteBatchToABT, decodeRawRegWriteBatch?, decodeBatchKids, ih (hInv.lenΔ h2),
      batchNode, decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) val]
    rfl

private theorem isCutPosHead_embedExpr {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel} (phiMap deltaMap : List Nat)
    (e : Syntax.Expr Sig Φ Δ ty sec) :
    isCutPosHead (embedSyntaxExprToABT regId phiMap deltaMap e) = false := by
  induction e with
  | weakenSec _ _ ih => exact ih
  | litWord _ _ | bvBin _ _ _ _ _ _ => simp only [embedSyntaxExprToABT]; split <;> rfl
  | litBool b _ => cases b <;> rfl
  | _ => rfl

private theorem isLetPairHead_embedExpr {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel} (phiMap deltaMap : List Nat)
    (e : Syntax.Expr Sig Φ Δ ty sec) :
    isLetPairHead (embedSyntaxExprToABT regId phiMap deltaMap e) = false := by
  induction e with
  | weakenSec _ _ ih => exact ih
  | litWord _ _ | bvBin _ _ _ _ _ _ => simp only [embedSyntaxExprToABT]; split <;> rfl
  | litBool b _ => cases b <;> rfl
  | _ => rfl

/-- An embedded expression decodes as a `ret` term: no expression has a term-only head. -/
private theorem decodeRawSyntaxTerm_embedExpr {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty : Syntax.Ty Sig} {sec : SecrecyLabel} (inv : Nat → Option (Bool × Nat))
    (phiMap deltaMap : List Nat) (e : Syntax.Expr Sig Φ Δ ty sec) :
    decodeRawSyntaxTerm? (embedSyntaxExprToABT regId phiMap deltaMap e) inv =
      (decodeRawSyntaxExpr? inv (embedSyntaxExprToABT regId phiMap deltaMap e)).map .ret := by
  induction e with
  | weakenSec _ _ ih => exact ih
  | litWord _ _ | bvBin _ _ _ _ _ _ => simp only [embedSyntaxExprToABT]; split <;> rfl
  | litBool b _ => cases b <;> rfl
  | _ => rfl

private theorem isCutPosHead_embedTerm {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel} (phiMap deltaMap : List Nat)
    (t : Syntax.Term Sig Φ Δ pIn pOut ty sec) :
    isCutPosHead (embedSyntaxTermToABT regId phiMap deltaMap t) = false := by
  cases t with
  | ret _ e => exact isCutPosHead_embedExpr regId phiMap deltaMap e
  | _ => rfl

theorem decodeRawSyntaxTerm_embed {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {inv : Nat → Option (Bool × Nat)} {phiMap deltaMap : List Nat}
    (hInv : ScopeInvOk inv phiMap deltaMap Φ.length Δ.length)
    (t : Syntax.Term Sig Φ Δ pIn pOut ty sec) :
    decodeRawSyntaxTerm? (embedSyntaxTermToABT regId phiMap deltaMap t) inv =
      some (toRawSyntaxTerm regId t) := by
  induction t generalizing inv phiMap deltaMap with
  | ret _ e =>
    simp only [embedSyntaxTermToABT, toRawSyntaxTerm]
    rw [decodeRawSyntaxTerm_embedExpr, decodeRawSyntaxExpr_embed regId hInv]
    rfl
  | letNeed _ _ sp rhs _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) rhs,
      ihBody (scopeInvOk_pushDelta (hInv.lenΔ h2))]
    rfl
  | letPhi sp _ _ ihRhs ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, isCutPosHead_embedTerm,
      Bool.false_eq_true, ↓reduceIte, ihRhs (hInv.lenΔ h1),
      ihBody (scopeInvOk_pushPhi (hInv.lenΔ h2))]
    rfl
  | letPair _ _ _ _ sp scrut _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkLetPair, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      ihBody (scopeInvOk_pushDelta2 (hInv.lenΔ h2)), isLetPairHead_embedExpr, Bool.false_eq_true,
      ↓reduceIte, decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) scrut]
    rfl
  | shiftCommit _ _ _ _ sp rhs _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkCut, mkShift, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode,
      fullViews, decodeRawSyntaxExpr?, decodeExprKids,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) rhs,
      ihBody (scopeInvOk_pushDelta (hInv.lenΔ h2))]
    rfl
  | squeezeChallenge _ _ _ _ ihBody =>
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      ihBody (scopeInvOk_pushPhi hInv)]
    rfl
  | readReg _ _ _ _ ihBody =>
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      ihBody (scopeInvOk_pushDelta hInv)]
    rfl
  | readPc _ _ _ ihBody =>
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      ihBody (scopeInvOk_pushDelta hInv)]
    rfl
  | memLoad _ _ _ _ sp addr _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) addr,
      ihBody (scopeInvOk_pushDelta (hInv.lenΔ h2))]
    rfl
  | memStore _ _ spAV spRest addr val _ ihBody =>
    obtain ⟨h12, h3⟩ := splitCtx_lengths spRest
    obtain ⟨h1, h2⟩ := splitCtx_lengths spAV
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ (h1.trans h12)) addr,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ (h2.trans h12)) val,
      ihBody (scopeInvOk_shift (hInv.lenΔ h3))]
    rfl
  | specCapCheck _ _ sp cap _ ihPass =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) cap, ihPass (scopeInvOk_shift (hInv.lenΔ h2))]
    rfl
  | parCommit spRP spRest regWrites nextPc _ _ ihBody =>
    obtain ⟨h12, h3⟩ := splitCtx_lengths spRest
    obtain ⟨h1, h2⟩ := splitCtx_lengths spRP
    cases nextPc with
    | none =>
      simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      decodeRawRegWriteBatch_embed regId (hInv.lenΔ (h1.trans h12)) regWrites,
      ihBody (scopeInvOk_shift (hInv.lenΔ h3))]
      rfl
    | some pcE =>
      simp only [embedSyntaxTermToABT, mkCut, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, cutPosNode, fullViews,
      decodeRawNextPc?, decodeRawRegWriteBatch_embed regId (hInv.lenΔ (h1.trans h12)) regWrites,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ (h2.trans h12)) pcE,
      ihBody (scopeInvOk_shift (hInv.lenΔ h3))]
      rfl
  | caseSum _ _ _ _ sp scrut _ _ ihL ihR =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkSumElim, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) scrut,
      ihL (scopeInvOk_pushDelta (hInv.lenΔ h2)), ihR (scopeInvOk_pushDelta (hInv.lenΔ h2))]
    rfl
  | gammaMux sp cond _ _ ihT ihE =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkBoolElim, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) cond, ihT (hInv.lenΔ h2), ihE (hInv.lenΔ h2)]
    rfl
  | thetaLoop _ sp init _ _ ihStep ihCont =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies, thetaNode,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) init, ihStep (scopeInvOk_loopStep hInv),
      ihCont (scopeInvOk_pushDelta (hInv.lenΔ h2))]
    rfl
  | bridgeCut _ _ _ _ _ _ sp bits _ ihBody =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    simp only [embedSyntaxTermToABT, mkLetPair, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      ihBody (scopeInvOk_pushDelta2 (hInv.lenΔ h2)), letPairHeadNode,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) bits]
    rfl
  | parkCut _ _ _ _ _ _ _ posW =>
    simp only [embedSyntaxTermToABT, decodeRawSyntaxTerm?, decodeTermKids, termNode, termRead,
      exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      decodeRawSyntaxExpr_embed regId hInv posW]
    rfl
  | fillCut _ _ _ _ sp₁ sp₂ half plug _ ihBody =>
    obtain ⟨h1, h23⟩ := splitCtx_lengths sp₁
    obtain ⟨h2, h3⟩ := splitCtx_lengths sp₂
    simp only [embedSyntaxTermToABT, mkLetPair, decodeRawSyntaxTerm?, decodeTermKids, termNode,
      termRead, exprViews, List.map_cons, List.map_nil, childrenOf, kidBodies,
      ihBody (scopeInvOk_pushDelta2 (hInv.lenΔ (h3.trans h23))), letPairHeadNode,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ h1) half,
      decodeRawSyntaxExpr_embed regId (hInv.lenΔ (h2.trans h23)) plug]
    rfl

/-! #### Injectivity under injective, disjoint variable maps -/

/-- The variable maps send the `nΦ` persistent and `nΔ` substructural positions in scope to pairwise
distinct de Bruijn indices. -/
@[expose] def ScopeMapsInjective (phiMap deltaMap : List Nat) (nΦ nΔ : Nat) : Prop :=
  nΦ ≤ phiMap.length ∧ nΔ ≤ deltaMap.length ∧
  (∀ i, i < nΦ → ∀ j, j < nΦ → phiMap.getD i 0 = phiMap.getD j 0 → i = j) ∧
  (∀ i, i < nΔ → ∀ j, j < nΔ → deltaMap.getD i 0 = deltaMap.getD j 0 → i = j) ∧
  (∀ i, i < nΦ → ∀ j, j < nΔ → phiMap.getD i 0 ≠ deltaMap.getD j 0)

/-- Two persistent and one substructural variable, interleaved in the telescope. -/
theorem scopeMapsInjective_open_witness : ScopeMapsInjective [2, 0] [1] 2 1 := by
  unfold ScopeMapsInjective; decide

/-- The least position below `n` that `f` sends to `k`. -/
private def findScope (f : Nat → Nat) (k : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match findScope f k n with
    | some i => some i
    | none => if f n = k then some n else none

private theorem findScope_some {f : Nat → Nat} {k : Nat} :
    (n : Nat) → {i : Nat} → findScope f k n = some i → i < n ∧ f i = k
  | 0, _, h => by cases h
  | n + 1, i, h => by
    cases hr : findScope f k n with
    | some j =>
      simp only [findScope, hr] at h
      cases h
      have := findScope_some n hr
      exact ⟨by omega, this.2⟩
    | none =>
      simp only [findScope, hr] at h
      by_cases hfn : f n = k
      · simp only [hfn, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨by omega, hfn⟩
      · simp [hfn] at h

private theorem findScope_none {f : Nat → Nat} {k : Nat} :
    (n : Nat) → findScope f k n = none → ∀ i, i < n → f i ≠ k
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    cases hr : findScope f k n with
    | some j => simp [findScope, hr] at h
    | none =>
      simp only [findScope, hr] at h
      by_cases hfn : f n = k
      · simp [hfn] at h
      · by_cases hin : i = n
        · subst hin; exact hfn
        · exact findScope_none n hr i (by omega)

private theorem findScope_eq {f : Nat → Nat} {n i : Nat} (hi : i < n)
    (hInj : ∀ a, a < n → ∀ b, b < n → f a = f b → a = b) : findScope f (f i) n = some i := by
  cases h : findScope f (f i) n with
  | none => exact absurd rfl (findScope_none n h i hi)
  | some j =>
    obtain ⟨hj, hfj⟩ := findScope_some n h
    rw [hInj j hj i hi hfj]

/-- The inverse that `ScopeMapsInjective` provides. -/
private def scopeInvOf (phiMap deltaMap : List Nat) (nΦ nΔ : Nat) (k : Nat) : Option (Bool × Nat) :=
  match findScope (phiMap.getD · 0) k nΦ with
  | some i => some (true, i)
  | none => (findScope (deltaMap.getD · 0) k nΔ).map ((false, ·))

private theorem scopeInvOk_of_injective {phiMap deltaMap : List Nat} {nΦ nΔ : Nat}
    (h : ScopeMapsInjective phiMap deltaMap nΦ nΔ) :
    ScopeInvOk (scopeInvOf phiMap deltaMap nΦ nΔ) phiMap deltaMap nΦ nΔ := by
  obtain ⟨hp, hd, hPI, hDI, hDisj⟩ := h
  refine ⟨hp, hd, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : findScope (phiMap.getD · 0) (phiMap.getD i 0) nΦ = some i := findScope_eq hi hPI
    simp only [scopeInvOf, h1]
  · have hNone : findScope (phiMap.getD · 0) (deltaMap.getD j 0) nΦ = none := by
      cases hf : findScope (phiMap.getD · 0) (deltaMap.getD j 0) nΦ with
      | none => rfl
      | some i =>
        obtain ⟨hi, hfi⟩ := findScope_some nΦ hf
        exact absurd hfi (hDisj i hi j hj)
    have h2 : findScope (deltaMap.getD · 0) (deltaMap.getD j 0) nΔ = some j := findScope_eq hj hDI
    simp only [scopeInvOf, hNone, h2, Option.map_some]

/-- Equal expression embeddings under maps that keep the variables in scope apart have equal raw
trees: the same constructors, literals, widths, regime ids, degrees, opcodes and variable positions. -/
theorem embedSyntaxExprToABT_eq_raw {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {ty₁ ty₂ : Syntax.Ty Sig} {sec₁ sec₂ : SecrecyLabel} {phiMap deltaMap : List Nat}
    (hMaps : ScopeMapsInjective phiMap deltaMap Φ.length Δ.length)
    (e₁ : Syntax.Expr Sig Φ Δ ty₁ sec₁) (e₂ : Syntax.Expr Sig Φ Δ ty₂ sec₂)
    (hEq : embedSyntaxExprToABT regId phiMap deltaMap e₁ = embedSyntaxExprToABT regId phiMap deltaMap e₂) :
    toRawSyntaxExpr regId e₁ = toRawSyntaxExpr regId e₂ := by
  have h₁ := decodeRawSyntaxExpr_embed regId (scopeInvOk_of_injective hMaps) e₁
  have h₂ := decodeRawSyntaxExpr_embed regId (scopeInvOk_of_injective hMaps) e₂
  rw [hEq] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Equal term embeddings under maps that keep the variables in scope apart have equal raw trees.
Beyond `embedSyntaxExprToABT_eq_raw`, this recovers every binder's sort annotation, register id,
address space and byte width, capability bank and rights, loop fuel, regime pair, commit holder and tag,
and `parkCut` metadata. -/
theorem embedSyntaxTermToABT_eq_raw {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn₁ pOut₁ pIn₂ pOut₂ : Nat} {ty₁ ty₂ : Syntax.Ty Sig} {sec₁ sec₂ : SecrecyLabel}
    {phiMap deltaMap : List Nat}
    (hMaps : ScopeMapsInjective phiMap deltaMap Φ.length Δ.length)
    (t₁ : Syntax.Term Sig Φ Δ pIn₁ pOut₁ ty₁ sec₁) (t₂ : Syntax.Term Sig Φ Δ pIn₂ pOut₂ ty₂ sec₂)
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap t₁ = embedSyntaxTermToABT regId phiMap deltaMap t₂) :
    toRawSyntaxTerm regId t₁ = toRawSyntaxTerm regId t₂ := by
  have h₁ := decodeRawSyntaxTerm_embed regId (scopeInvOk_of_injective hMaps) t₁
  have h₂ := decodeRawSyntaxTerm_embed regId (scopeInvOk_of_injective hMaps) t₂
  rw [hEq] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

/-! #### Typed fields from equal embeddings -/

private theorem encodeNatList_injective {as bs : List Nat} (h : encodeNatList as = encodeNatList bs) :
    as = bs :=
  (encodeNatList_append_injective (xs := []) (ys := []) (by simpa using h)).1

private theorem byteCount_injective : Function.Injective Syntax.ByteWidth.byteCount := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [Syntax.ByteWidth.byteCount] at h)

/-- Equal `.litAlg` embeddings carry the same regime and the same field element, for every injective
regime numbering and injective element encoding. -/
theorem embedSyntaxExprToABT_litAlg_eq {Sig : AlgSig} {regId : Sig.Regime → Nat}
    (hReg : Function.Injective regId) (hEnc : ∀ r, Function.Injective (Sig.encodeWords r))
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) {r₁ r₂ : Sig.Regime} {x₁ : Sig.Carrier r₁} {x₂ : Sig.Carrier r₂}
    {u₁ u₂ : Syntax.UnusedCtx Δ}
    (hEq : embedSyntaxExprToABT regId phiMap deltaMap (Syntax.Expr.litAlg (Φ := Φ) (sec := sec) r₁ x₁ u₁) =
           embedSyntaxExprToABT regId phiMap deltaMap (Syntax.Expr.litAlg (Φ := Φ) (sec := sec) r₂ x₂ u₂)) :
    r₁ = r₂ ∧ HEq x₁ x₂ := by
  dsimp only [embedSyntaxExprToABT] at hEq
  have hc := congrArg childrenOf hEq
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc
  have hr := hReg (encodeNatLimbs_injective (encodeWordListABT_injective hc.1))
  subst hr
  exact ⟨rfl, heq_of_eq (hEnc r₁ (encodeWordListABT_injective hc.2.1))⟩

/-- Equal `.memLoad` embeddings read the same address space at the same byte width. -/
theorem embedSyntaxTermToABT_memLoad_eq {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ₁' Δ₂' Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {b : Syntax.Ty Sig} {sec : SecrecyLabel} (phiMap deltaMap : List Nat)
    {s₁ s₂ : Nat} {w₁ w₂ : Syntax.ByteWidth} {g₁ g₂ : FIPGrade}
    {hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot} {hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot}
    {sp₁ : Syntax.SplitCtx Δ₁ Δ₂ Δ} {sp₂ : Syntax.SplitCtx Δ₁' Δ₂' Δ}
    {addr₁ : Syntax.Expr Sig Φ Δ₁ .addr .pub} {addr₂ : Syntax.Expr Sig Φ Δ₁' .addr .pub}
    {body₁ : Syntax.Term Sig Φ (⟨.word 64, g₁, .pub⟩ :: Δ₂) pIn pOut b sec}
    {body₂ : Syntax.Term Sig Φ (⟨.word 64, g₂, .pub⟩ :: Δ₂') pIn pOut b sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap (.memLoad s₁ w₁ g₁ hg₁ sp₁ addr₁ body₁) =
           embedSyntaxTermToABT regId phiMap deltaMap (.memLoad s₂ w₂ g₂ hg₂ sp₂ addr₂ body₂)) :
    s₁ = s₂ ∧ w₁ = w₂ := by
  dsimp only [embedSyntaxTermToABT, mkCut] at hEq
  have hc := congrArg childrenOf hEq
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc
  have hc2 := congrArg childrenOf hc.1
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc2
  have hl := encodeNatList_injective (encodeWordListABT_injective hc2.1)
  simp only [List.cons.injEq] at hl
  exact ⟨hl.1, byteCount_injective hl.2.1⟩

/-- Equal `.specCapCheck` embeddings check the same bank and the same rights. -/
theorem embedSyntaxTermToABT_specCapCheck_eq {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ₁' Δ₂' Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {b : Syntax.Ty Sig} {sec : SecrecyLabel} (phiMap deltaMap : List Nat)
    {bank₁ bank₂ : Nat} {rights₁ rights₂ : UInt8}
    {sp₁ : Syntax.SplitCtx Δ₁ Δ₂ Δ} {sp₂ : Syntax.SplitCtx Δ₁' Δ₂' Δ}
    {cap₁ : Syntax.Expr Sig Φ Δ₁ .cap .pub} {cap₂ : Syntax.Expr Sig Φ Δ₁' .cap .pub}
    {pass₁ : Syntax.Term Sig Φ Δ₂ pIn pOut b sec} {pass₂ : Syntax.Term Sig Φ Δ₂' pIn pOut b sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap (.specCapCheck bank₁ rights₁ sp₁ cap₁ pass₁) =
           embedSyntaxTermToABT regId phiMap deltaMap (.specCapCheck bank₂ rights₂ sp₂ cap₂ pass₂)) :
    bank₁ = bank₂ ∧ rights₁ = rights₂ := by
  dsimp only [embedSyntaxTermToABT, mkCut] at hEq
  have hc := congrArg childrenOf hEq
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc
  have hc2 := congrArg childrenOf hc.1
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc2
  have hl := encodeNatList_injective (encodeWordListABT_injective hc2.1)
  simp only [List.cons.injEq] at hl
  exact ⟨hl.1, UInt8.toNat.inj hl.2.1⟩

/-- Equal `.thetaLoop` embeddings have the same fuel. -/
theorem embedSyntaxTermToABT_thetaLoop_fuel_eq {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ₁' Δ₂' Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut stride₁ stride₂ : Nat} {a₁ a₂ b₁ b₂ c : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) {fuel₁ fuel₂ : Nat}
    {sp₁ : Syntax.SplitCtx Δ₁ Δ₂ Δ} {sp₂ : Syntax.SplitCtx Δ₁' Δ₂' Δ}
    {init₁ : Syntax.Expr Sig Φ Δ₁ a₁ sec} {init₂ : Syntax.Expr Sig Φ Δ₁' a₂ sec}
    {step₁ : Syntax.Term Sig Φ [⟨a₁, .lin, sec⟩] pIn (pIn + stride₁) (.sum a₁ b₁) sec}
    {step₂ : Syntax.Term Sig Φ [⟨a₂, .lin, sec⟩] pIn (pIn + stride₂) (.sum a₂ b₂) sec}
    {cont₁ : Syntax.Term Sig Φ (⟨b₁, .lin, sec⟩ :: Δ₂) (pIn + fuel₁ * stride₁) pOut c sec}
    {cont₂ : Syntax.Term Sig Φ (⟨b₂, .lin, sec⟩ :: Δ₂') (pIn + fuel₂ * stride₂) pOut c sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap (.thetaLoop fuel₁ sp₁ init₁ step₁ cont₁) =
           embedSyntaxTermToABT regId phiMap deltaMap (.thetaLoop fuel₂ sp₂ init₂ step₂ cont₂)) :
    fuel₁ = fuel₂ := by
  dsimp only [embedSyntaxTermToABT] at hEq
  have hc := congrArg childrenOf hEq
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc
  have hc2 := congrArg childrenOf hc.1
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc2
  exact encodeNatLimbs_injective (encodeWordListABT_injective hc2.1)

/-- Equal `.bridgeCut` embeddings bridge the same pair of regimes, for every injective numbering. -/
theorem embedSyntaxTermToABT_bridgeCut_regimes_eq {Sig : AlgSig} {regId : Sig.Regime → Nat}
    (hReg : Function.Injective regId)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ₁' Δ₂' Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut w₁ w₂ : Nat} {b : Syntax.Ty Sig} {secB₁ secB₂ sec : SecrecyLabel}
    (phiMap deltaMap : List Nat) {r₁ r₂ r₁' r₂' : Sig.Regime} {g₁ g₂ g₁' g₂' : FIPGrade}
    {hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot} {hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot}
    {hg₁' : g₁' ≠ .zero ∧ g₁' ≠ .bot} {hg₂' : g₂' ≠ .zero ∧ g₂' ≠ .bot}
    {sp : Syntax.SplitCtx Δ₁ Δ₂ Δ} {sp' : Syntax.SplitCtx Δ₁' Δ₂' Δ}
    {bits : Syntax.Expr Sig Φ Δ₁ (.word w₁) secB₁} {bits' : Syntax.Expr Sig Φ Δ₁' (.word w₂) secB₂}
    {body : Syntax.Term Sig Φ (⟨.alg r₁, g₁, secB₁⟩ :: ⟨.alg r₂, g₂, secB₁⟩ :: Δ₂) pIn pOut b sec}
    {body' : Syntax.Term Sig Φ (⟨.alg r₁', g₁', secB₂⟩ :: ⟨.alg r₂', g₂', secB₂⟩ :: Δ₂') pIn pOut b sec}
    (hEq : embedSyntaxTermToABT regId phiMap deltaMap (.bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits body) =
           embedSyntaxTermToABT regId phiMap deltaMap (.bridgeCut r₁' r₂' g₁' g₂' hg₁' hg₂' sp' bits' body')) :
    r₁ = r₁' ∧ r₂ = r₂' := by
  dsimp only [embedSyntaxTermToABT, mkLetPair] at hEq
  have hc := congrArg childrenOf hEq
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc
  have hc2 := congrArg childrenOf hc.1
  simp only [childrenOf, kidBodies, List.cons.injEq] at hc2
  have hl := encodeNatList_injective (encodeWordListABT_injective hc2.1)
  simp only [List.cons.injEq] at hl
  exact ⟨hReg hl.1, hReg hl.2.1⟩

/-! #### The three whole-tree collisions of the additive encoding

Each pair below embedded to one tree before tags were fixed: `litAddr a` and `wordToAddr (litWord a)`
were both `mkPrimLit a`; `addrOffset off (wordToAddr x)` and `wordToAddr (bvBin .add x (litWord off))`
were both `mkPrimBin .add x (mkPrimLit off)`; and `bridgeCut` tagged `1200 + 64 * regId r₁ + regId r₂`,
which identifies the regime pairs `(0, 64)` and `(1, 0)`. -/

theorem embedSyntaxExprToABT_litAddr_ne_wordToAddr {Sig : AlgSig} (regId : Sig.Regime → Nat)
    (a : BitVec 64) :
    embedSyntaxExprToABT regId [] []
      (Syntax.Expr.litAddr (Sig := Sig) (Φ := []) (Δ := []) (sec := .pub) a .nil) ≠
    embedSyntaxExprToABT regId [] []
      (Syntax.Expr.wordToAddr (Sig := Sig) (Φ := []) (Δ := []) (sec := .pub) (.litWord a .nil)) := by
  intro h
  cases h

theorem embedSyntaxExprToABT_addrOffset_ne_wordToAddr_add {Sig : AlgSig} (regId : Sig.Regime → Nat)
    (base off : BitVec 64) :
    embedSyntaxExprToABT regId [] []
      (Syntax.Expr.addrOffset (Sig := Sig) (Φ := []) (Δ := []) (sec := .pub) off
        (.wordToAddr (.litWord base .nil))) ≠
    embedSyntaxExprToABT regId [] []
      (Syntax.Expr.wordToAddr (Sig := Sig) (Φ := []) (Δ := []) (sec := .pub)
        (.bvBin .add .nil (.litWord base .nil) (.litWord off .nil))) := by
  intro h
  cases h

theorem embedSyntaxTermToABT_bridgeCut_regime_pairs_distinct :
    let regId : Syntax.StdRegime → Nat := fun
      | .gf2 => 0 | .gf2_64 => 64 | .gf2_192 => 1 | .intRing => 3 | .fp61 => 4 | .cycloModQ => 5
    let hg : FIPGrade.omega ≠ .zero ∧ FIPGrade.omega ≠ .bot := ⟨by decide, by decide⟩
    let bits : Syntax.Expr Syntax.stdAlgSig [] [] (.word 8) .pub := .litWord 0 .nil
    embedSyntaxTermToABT regId [] []
      (Syntax.Term.bridgeCut (Sig := Syntax.stdAlgSig) (pIn := 0) (pOut := 0) (b := .unit) (sec := .pub)
        .gf2 .gf2_64 .omega .omega hg hg .nil bits
        (.ret (Nat.le_refl 0) (.litUnit (.cons (by decide) (.cons (by decide) .nil))))) ≠
    embedSyntaxTermToABT regId [] []
      (Syntax.Term.bridgeCut (Sig := Syntax.stdAlgSig) (pIn := 0) (pOut := 0) (b := .unit) (sec := .pub)
        .gf2_192 .gf2 .omega .omega hg hg .nil bits
        (.ret (Nat.le_refl 0) (.litUnit (.cons (by decide) (.cons (by decide) .nil))))) := by
  intro regId hg bits h
  have hReg : Function.Injective regId := by
    intro x y hxy; cases x <;> cases y <;> first | rfl | (simp [regId] at hxy)
  exact absurd (embedSyntaxTermToABT_bridgeCut_regimes_eq hReg [] [] h).1 (fun h' => by cases h')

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
