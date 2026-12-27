module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.DependentTyping
public import Aurora.Core.Syntax

public import Aurora.Core.Levitation.Description
public import Aurora.Core.Levitation.Embedding

/-! # Evaluation and substitution for the intrinsic syntax embedding

The scope theorem in `Embedding` covers all machine terms. The evaluation
theorem here concerns the pure 64-bit part with persistent and delayed lets.
It compares the kernel's controlled evaluator to `evalSem`, including the
machine state and observations. The substitution theorem covers all
expression sorts. -/

public section

namespace Aurora.Core.Levitation

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.DependentTyping
open Aurora.Core.Judge (mkPrimLit mkPrimBin)
open Aurora.Core.Syntax

/-! ### Full `System D` Sequent Calculus (`ProdD`, `ConsD`, `CmdD`) Embedding Into `ABT(KernelOp)` -/

/-- Closed tag node `.node (.Data tag 0) .nil` placed in valence-0 slot `0` of `.Cocase` arms so
every `ProdD` and `ConsD` copattern constructor has a provably disjoint operator tag while
preserving exact binder valences. -/
@[expose] def mkSysDCocaseTag (tag : Nat) : ABT :=
  .node (.Data tag 0) .nil

mutual
  /-- Embed `System D` producers `ProdD` into `ABT(KernelOp)` under unified `(varMap, covarMap)`
  with disjoint constructor tags across all 16 `ProdD` constructors (`510..517` on `.Cocase`). -/
  @[expose] def embedProdDToABT (varMap covarMap : List Nat) : ProdD → ABT
    | .var i        => .bvar (varMap.getD i i)
    | .mu cmd       => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 510)
                         (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) cmd) .nil))
    | .unitVal      => mkStar
    | .pairVal a b  => .node (.Con 502 2) (.cons 0 (embedProdDToABT varMap covarMap a) (.cons 0 (embedProdDToABT varMap covarMap b) .nil))
    | .inlVal a     => .node (.Con 503 1) (.cons 0 (embedProdDToABT varMap covarMap a) .nil)
    | .inrVal a     => .node (.Con 504 1) (.cons 0 (embedProdDToABT varMap covarMap a) .nil)
    | .subVal c     => .node (.Con 505 1) (.cons 0 (embedConsDToABT varMap covarMap c) .nil)
    | .lamWith a b  => .node (.Cocase [0, 1, 1]) (.cons 0 (mkSysDCocaseTag 511)
                         (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) a)
                           (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) b) .nil)))
    | .lamPar c     => .node (.Cocase [0, 2]) (.cons 0 (mkSysDCocaseTag 512)
                         (.cons 2 (embedCmdDToABT (shiftScopeMap 2 varMap) (pushScope2 covarMap) c) .nil))
    | .lamBot c     => .node (.Cocase [0, 0]) (.cons 0 (mkSysDCocaseTag 513)
                         (.cons 0 (embedCmdDToABT varMap covarMap c) .nil))
    | .lamTop       => .node (.Cocase [0]) (.cons 0 (mkSysDCocaseTag 514) .nil)
    | .lamNot c     => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 515)
                         (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) c) .nil))
    | .downVal a    => mkShift .downPos (embedProdDToABT varMap covarMap a)
    | .lamUp c      => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 516)
                         (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) c) .nil))
    | .liftVal a    => mkShift .downNeed (embedProdDToABT varMap covarMap a)
    | .lamLift c    => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 517)
                         (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) c) .nil))

  /-- Embed `System D` consumers `ConsD` into `ABT(KernelOp)` under unified `(varMap, covarMap)`
  with disjoint constructor tags across all 16 `ConsD` constructors (`540..547` on `.Cocase`). -/
  @[expose] def embedConsDToABT (varMap covarMap : List Nat) : ConsD → ABT
    | .covar i      => .bvar (covarMap.getD i i)
    | .muTilde cmd  => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 540)
                         (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) cmd) .nil))
    | .lamUnit c    => .node (.Cocase [0, 0]) (.cons 0 (mkSysDCocaseTag 541)
                         (.cons 0 (embedCmdDToABT varMap covarMap c) .nil))
    | .lamZero      => .node (.Cocase [0]) (.cons 0 (mkSysDCocaseTag 542) .nil)
    | .lamPair c    => .node (.Cocase [0, 2]) (.cons 0 (mkSysDCocaseTag 543)
                         (.cons 2 (embedCmdDToABT (pushScope2 varMap) (shiftScopeMap 2 covarMap) c) .nil))
    | .casePlus a b => .node (.Cocase [0, 1, 1]) (.cons 0 (mkSysDCocaseTag 544)
                         (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) a)
                           (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) b) .nil)))
    | .lamSub c     => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 545)
                         (.cons 1 (embedCmdDToABT (shiftScopeMap 1 varMap) (pushScope1 covarMap) c) .nil))
    | .proj1 e      => .node (.Obs 501 0) (.cons 0 (embedConsDToABT varMap covarMap e) .nil)
    | .proj2 e      => .node (.Obs 502 0) (.cons 0 (embedConsDToABT varMap covarMap e) .nil)
    | .parObs a b   => .node (.Obs 503 1) (.cons 0 (embedConsDToABT varMap covarMap a) (.cons 0 (embedConsDToABT varMap covarMap b) .nil))
    | .botObs       => .node (.Con 506 0) .nil
    | .notObs p     => .node (.Obs 504 0) (.cons 0 (embedProdDToABT varMap covarMap p) .nil)
    | .lamDown c    => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 546)
                         (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) c) .nil))
    | .upObs e      => mkShift .upNeg (embedConsDToABT varMap covarMap e)
    | .lamLiftPos c => .node (.Cocase [0, 1]) (.cons 0 (mkSysDCocaseTag 547)
                         (.cons 1 (embedCmdDToABT (pushScope1 varMap) (shiftScopeMap 1 covarMap) c) .nil))
    | .liftObs e    => mkShift .upConeed (embedConsDToABT varMap covarMap e)

  /-- Embed `System D` commands `CmdD` into `ABT(KernelOp)`, encoding arbitrary `Nat` terminal tags
  in `.done tag` as self-delimiting limbs (`encodeNatLimbs`), so no two tags collide. -/
  @[expose] def embedCmdDToABT (varMap covarMap : List Nat) : CmdD → ABT
    | .cut p ty pol c =>
      mkKCmdCut pol (embedProdDToABT varMap covarMap p)
        (embedPolFormulaToABT ty) (embedConsDToABT varMap covarMap c)
    | .done tag => mkKCmdHalt (encodeWordListABT (encodeNatLimbs tag))
end

/-- Distinct constructor discriminant (`0..15`) for all 16 `ProdD` constructors. -/
@[expose] def prodDCtorTag : ProdD → Nat
  | .var _       => 0
  | .mu _        => 1
  | .unitVal     => 2
  | .pairVal _ _ => 3
  | .inlVal _    => 4
  | .inrVal _    => 5
  | .subVal _    => 6
  | .lamWith _ _ => 7
  | .lamPar _    => 8
  | .lamBot _    => 9
  | .lamTop      => 10
  | .lamNot _    => 11
  | .downVal _   => 12
  | .lamUp _     => 13
  | .liftVal _   => 14
  | .lamLift _   => 15

/-- Distinct constructor discriminant (`0..15`) for all 16 `ConsD` constructors. -/
@[expose] def consDCtorTag : ConsD → Nat
  | .covar _      => 0
  | .muTilde _    => 1
  | .lamUnit _    => 2
  | .lamZero      => 3
  | .lamPair _    => 4
  | .casePlus _ _ => 5
  | .lamSub _     => 6
  | .proj1 _      => 7
  | .proj2 _      => 8
  | .parObs _ _   => 9
  | .botObs       => 10
  | .notObs _     => 11
  | .lamDown _    => 12
  | .upObs _      => 13
  | .lamLiftPos _ => 14
  | .liftObs _    => 15

/-- Distinct constructor discriminant (`0..1`) for `CmdD` constructors. -/
@[expose] def cmdDCtorTag : CmdD → Nat
  | .cut _ _ _ _ => 0
  | .done _      => 1

private def abtToProdDCtorTag? : ABT → Option Nat
  | .bvar _ => some 0
  | .node op kids =>
    match op with
    | .Con 1 0 => some 2
    | .Con 502 2 => some 3
    | .Con 503 1 => some 4
    | .Con 504 1 => some 5
    | .Con 505 1 => some 6
    | .Shift .downPos => some 12
    | .Shift .downNeed => some 14
    | .Cocase _ =>
      match kids with
      | .cons 0 (.node (.Data tag 0) .nil) _ =>
        if tag == 510 then some 1
        else if tag == 511 then some 7
        else if tag == 512 then some 8
        else if tag == 513 then some 9
        else if tag == 514 then some 10
        else if tag == 515 then some 11
        else if tag == 516 then some 13
        else if tag == 517 then some 15
        else none
      | _ => none
    | _ => none

private def abtToConsDCtorTag? : ABT → Option Nat
  | .bvar _ => some 0
  | .node op kids =>
    match op with
    | .Obs 501 0 => some 7
    | .Obs 502 0 => some 8
    | .Obs 503 1 => some 9
    | .Con 506 0 => some 10
    | .Obs 504 0 => some 11
    | .Shift .upNeg => some 13
    | .Shift .upConeed => some 15
    | .Cocase _ =>
      match kids with
      | .cons 0 (.node (.Data tag 0) .nil) _ =>
        if tag == 540 then some 1
        else if tag == 541 then some 2
        else if tag == 542 then some 3
        else if tag == 543 then some 4
        else if tag == 544 then some 5
        else if tag == 545 then some 6
        else if tag == 546 then some 12
        else if tag == 547 then some 14
        else none
      | _ => none
    | _ => none

private def abtToCmdDCtorTag? : ABT → Option Nat
  | .node (.Obs tag 2) _ =>
    if decide (300 ≤ tag) && decide (tag < 304) then some 0 else none
  | .node (.Obs 310 0) _ => some 1
  | _ => none

private theorem abtToProdDCtorTag_embed (varMap covarMap : List Nat) (p : ProdD) :
    abtToProdDCtorTag? (embedProdDToABT varMap covarMap p) = some (prodDCtorTag p) := by
  cases p <;> rfl

private theorem abtToConsDCtorTag_embed (varMap covarMap : List Nat) (c : ConsD) :
    abtToConsDCtorTag? (embedConsDToABT varMap covarMap c) = some (consDCtorTag c) := by
  cases c <;> rfl

private theorem abtToCmdDCtorTag_embed (varMap covarMap : List Nat) (d : CmdD) :
    abtToCmdDCtorTag? (embedCmdDToABT varMap covarMap d) = some (cmdDCtorTag d) := by
  cases d with
  | cut _ _ pol _ => cases pol <;> rfl
  | done _ => rfl

/-- Equal `ProdD` embeddings come from the same `ProdD` constructor. -/
theorem embedProdDToABT_distinguishes_ctors (varMap covarMap : List Nat) {p₁ p₂ : ProdD}
    (h : embedProdDToABT varMap covarMap p₁ = embedProdDToABT varMap covarMap p₂) :
    prodDCtorTag p₁ = prodDCtorTag p₂ := by
  have hTag := congrArg abtToProdDCtorTag? h
  rw [abtToProdDCtorTag_embed, abtToProdDCtorTag_embed] at hTag
  exact Option.some.inj hTag

/-- Equal `ConsD` embeddings come from the same `ConsD` constructor. -/
theorem embedConsDToABT_distinguishes_ctors (varMap covarMap : List Nat) {c₁ c₂ : ConsD}
    (h : embedConsDToABT varMap covarMap c₁ = embedConsDToABT varMap covarMap c₂) :
    consDCtorTag c₁ = consDCtorTag c₂ := by
  have hTag := congrArg abtToConsDCtorTag? h
  rw [abtToConsDCtorTag_embed, abtToConsDCtorTag_embed] at hTag
  exact Option.some.inj hTag

/-- Equal `CmdD` embeddings come from the same `CmdD` constructor. -/
theorem embedCmdDToABT_distinguishes_ctors (varMap covarMap : List Nat) {d₁ d₂ : CmdD}
    (h : embedCmdDToABT varMap covarMap d₁ = embedCmdDToABT varMap covarMap d₂) :
    cmdDCtorTag d₁ = cmdDCtorTag d₂ := by
  have hTag := congrArg abtToCmdDCtorTag? h
  rw [abtToCmdDCtorTag_embed, abtToCmdDCtorTag_embed] at hTag
  exact Option.some.inj hTag

/-- `.done t` embeds injectively in `t : Nat` (no truncation to 64 bits). -/
theorem embedCmdDToABT_done_injective (varMap covarMap : List Nat) {t₁ t₂ : Nat}
    (h : embedCmdDToABT varMap covarMap (.done t₁) = embedCmdDToABT varMap covarMap (.done t₂)) :
    t₁ = t₂ := by
  dsimp only [embedCmdDToABT, mkKCmdHalt] at h
  have hSub : encodeWordListABT (encodeNatLimbs t₁) = encodeWordListABT (encodeNatLimbs t₂) := by
    have hc := congrArg childrenOf h
    simp only [childrenOf, kidBodies, List.cons.injEq] at hc
    exact hc.1
  exact encodeNatLimbs_injective (encodeWordListABT_injective hSub)

/-- For the closed System D evaluation context `C p := .cut p (.liftNeg .pos .botNeg) .pos (.muTilde (.done 2))`,
`C (.mu (.done 1))` and `C (.lamLift (.done 1))` are both well-typed closed commands (`SysDCmdTyped [] []`),
step deterministically to distinct terminal tags `.done 1` vs `.done 2`, and embed under
`embedCmdDToABT [] []` to provably distinct `ABT`s (and `.done 1` vs `.done (2^64 + 1)` likewise
remain distinct without `2^64` truncation). -/
theorem systemD_mu_vs_lamLift_separation_witness :
    let C : ProdD → CmdD := fun p => .cut p (.liftNeg .pos .botNeg) .pos (.muTilde (.done 2))
    SysDCmdTyped [] [] (C (.mu (.done 1))) ∧
    SysDCmdTyped [] [] (C (.lamLift (.done 1))) ∧
    stepCmdD (C (.mu (.done 1))) = some (.done 1) ∧
    stepCmdD (C (.lamLift (.done 1))) = some (.done 2) ∧
    embedCmdDToABT [] [] (C (.mu (.done 1))) ≠ embedCmdDToABT [] [] (C (.lamLift (.done 1))) ∧
    embedCmdDToABT [] [] (.done 1) ≠ embedCmdDToABT [] [] (.done (2 ^ 64 + 1)) := by
  intro C
  refine ⟨.cut (.liftNeg .botNeg) (.actR .done) (.actL .done),
          .cut (.liftNeg .botNeg) (.liftNegR .done) (.actL .done),
          rfl, rfl, ?_, ?_⟩
  · intro hEq
    dsimp only [C, embedCmdDToABT, mkKCmdCut] at hEq
    have hProd : embedProdDToABT [] [] (.mu (.done 1)) = embedProdDToABT [] [] (.lamLift (.done 1)) := by
      have hc := congrArg childrenOf hEq
      simp only [childrenOf, kidBodies, List.cons.injEq] at hc
      exact hc.1
    have hTag := embedProdDToABT_distinguishes_ctors [] [] hProd
    cases hTag
  · intro hDone
    have hTagEq := embedCmdDToABT_done_injective [] [] hDone
    omega

/-! ### Operational & Substitution Correspondence on 64-Bit Arithmetic & `letNeed`/`letPhi` Staging -/

private theorem uint64_ofNat_bv64_toNat (v : BitVec 64) :
    UInt64.ofNat v.toNat = UInt64.ofBitVec v :=
  UInt64.eq_of_toBitVec_eq (BitVec.ofNat_toNat 64 v)

private theorem embedBvBinOp_eval_eq (op : Syntax.BvBinOp) (a b : BitVec 64) :
    (embedBvBinOp op).eval (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
      UInt64.ofBitVec (Syntax.evalBvBin op a b) := by
  cases op <;> apply UInt64.eq_of_toBitVec_eq <;> rfl

/-- Pure 64-bit word expression fragment of `Syntax.Expr` (`litWord`, `phiVar`, `deltaVar`,
`weakenSec`, `bvBin`). -/
@[expose] def IsWord64PureExpr {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → {Δ : List (Syntax.BindEntry Sig)} →
    {sec : SecrecyLabel} → Syntax.Expr Sig Φ Δ (.word 64) sec → Prop
  | _, _, _, .litWord _ _    => True
  | _, _, _, .phiVar _ _     => True
  | _, _, _, .deltaVar _     => True
  | _, _, _, .weakenSec _ e  => IsWord64PureExpr e
  | _, _, _, .bvBin _ _ a b  => IsWord64PureExpr a ∧ IsWord64PureExpr b
  | _, _, _, .readCommitted _ => False

theorem isWord64PureExpr_witness :
    IsWord64PureExpr
      (Syntax.Expr.litWord (Sig := Syntax.stdAlgSig) (Φ := []) (Δ := []) (sec := .pub) 42#64 .nil) :=
  by simp [IsWord64PureExpr]

@[expose] def word64ExprDepth {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {sec : SecrecyLabel} : Syntax.Expr Sig Φ Δ (.word 64) sec → Nat
  | .weakenSec _ e => word64ExprDepth e
  | .bvBin _ _ a b => Nat.max (word64ExprDepth a) (word64ExprDepth b) + 1
  | _              => 1

private theorem evalControlled_mkPrimLit (E : ABT.GlobalEnv) (U : UnfoldSet) (fuel : Nat) (w : UInt64) :
    ABT.evalControlled E U fuel (mkPrimLit w) = mkPrimLit w := by
  cases fuel <;> rfl

/-- Extract the 64-bit word at positional index `k` in `PhiEnv Φ` when that slot has sort `.word 64`. -/
@[expose] def phiEnvWordAt? {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → Syntax.PhiEnv Φ → Nat → Option (BitVec 64)
  | [], .nil, _ => none
  | (ty, _) :: _, .cons val _, 0 =>
    if h : ty = .word 64 then some (cast (by rw [h]; rfl) val) else none
  | _ :: _, .cons _ rest, k + 1 => phiEnvWordAt? rest k

private theorem phiEnvWordAt_lookupPhi {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {sec : SecrecyLabel}
    (φ : Syntax.PhiEnv Φ) (v : Syntax.PhiVar Φ (.word 64) sec) :
    phiEnvWordAt? φ (phiVarToIdx v) = some (Syntax.lookupPhi φ v) := by
  induction Φ with
  | nil => cases v
  | cons hd tl ih =>
    cases v with
    | here _ =>
      cases φ with
      | cons val _ => simp only [phiVarToIdx, phiEnvWordAt?, Syntax.lookupPhi, ↓reduceDIte]; rfl
    | there v =>
      cases φ with
      | cons _ rest => exact ih rest v

/-- Extract the 64-bit word at positional index `k` in `DeltaEnv Δ` when that slot is live (`grade ≠ .zero`)
and has sort `.word 64`. -/
@[expose] def deltaEnvWordAt? {Sig : AlgSig} :
    {Δ : List (Syntax.BindEntry Sig)} → Syntax.DeltaEnv Δ → Nat → Option (BitVec 64)
  | [], .nil, _ => none
  | ⟨ty, g, _⟩ :: _, .cons val _, 0 =>
    if hg : (g == .zero) = false then
      if hty : ty = .word 64 then
        some (cast (by unfold Syntax.EntryDenote; rw [hg, hty]; rfl) val)
      else none
    else none
  | _ :: _, .cons _ rest, k + 1 => deltaEnvWordAt? rest k

private theorem deltaEnvWordAt_lookupDelta {Sig : AlgSig}
    {Δ : List (Syntax.BindEntry Sig)} {sec : SecrecyLabel}
    (δ : Syntax.DeltaEnv Δ) (v : Syntax.DeltaVar Δ (.word 64) sec) :
    deltaEnvWordAt? δ (deltaVarToIdx v) = some (Syntax.lookupDelta δ v) := by
  induction Δ with
  | nil => cases v
  | cons hd tl ih =>
    cases v with
    | here hLin _ _ =>
      cases δ with
      | cons val _ =>
        have hg := Syntax.grade_ne_zero_of_sub_lin hLin
        simp only [deltaVarToIdx, deltaEnvWordAt?, Syntax.lookupDelta, hg, ↓reduceDIte]; rfl
    | there _ v =>
      cases δ with
      | cons _ rest => exact ih rest v

private theorem deltaEnvWordAt_split_left {Sig : AlgSig}
    {Δ₁ Δ₂ Δ : List (Syntax.BindEntry Sig)}
    (sp : Syntax.SplitCtx Δ₁ Δ₂ Δ) (δ : Syntax.DeltaEnv Δ) :
    ∀ {k : Nat} {w : BitVec 64},
      deltaEnvWordAt? (Syntax.splitDeltaEnv sp δ).1 k = some w →
      deltaEnvWordAt? δ k = some w := by
  induction sp with
  | nil =>
    cases δ with
    | nil => intro _ _ h; cases h
  | @cons ty g₁ g₂ g sec r₁ r₂ r hNb hSub rest ih =>
    cases δ with
    | cons val env =>
      intro k w h
      cases k with
      | zero =>
        simp only [Syntax.splitDeltaEnv, Syntax.splitEntryVal, deltaEnvWordAt?] at h ⊢
        by_cases hg1 : (g₁ == .zero) = false
        · have h1f : ¬ ((g₁ == .zero) = true) := by simp [hg1]
          have hgf : (g == .zero) = false := Syntax.split_left_nonzero hg1 hNb hSub
          simp only [h1f, hgf, ↓reduceDIte] at h ⊢
          by_cases hty : ty = .word 64
          · subst hty
            simp only [↓reduceDIte, Option.some.injEq] at h ⊢
            subst h; simp only [Bool.false_eq_true, ↓reduceDIte, cast_cast]
          · simp [hty] at h
        · have hg1t : (g₁ == .zero) = true := by
            cases hB : (g₁ == .zero) <;> first | rfl | exact absurd hB hg1
          simp [hg1t] at h
      | succ j => exact ih env h

private theorem deltaEnvWordAt_split_right {Sig : AlgSig}
    {Δ₁ Δ₂ Δ : List (Syntax.BindEntry Sig)}
    (sp : Syntax.SplitCtx Δ₁ Δ₂ Δ) (δ : Syntax.DeltaEnv Δ) :
    ∀ {k : Nat} {w : BitVec 64},
      deltaEnvWordAt? (Syntax.splitDeltaEnv sp δ).2 k = some w →
      deltaEnvWordAt? δ k = some w := by
  induction sp with
  | nil =>
    cases δ with
    | nil => intro _ _ h; cases h
  | @cons ty g₁ g₂ g sec r₁ r₂ r hNb hSub rest ih =>
    cases δ with
    | cons val env =>
      intro k w h
      cases k with
      | zero =>
        simp only [Syntax.splitDeltaEnv, Syntax.splitEntryVal, deltaEnvWordAt?] at h ⊢
        by_cases hg2 : (g₂ == .zero) = false
        · have h2f : ¬ ((g₂ == .zero) = true) := by simp [hg2]
          have hgf : (g == .zero) = false := Syntax.split_right_nonzero hg2 hNb hSub
          simp only [h2f, hgf, ↓reduceDIte] at h ⊢
          by_cases hty : ty = .word 64
          · subst hty
            simp only [↓reduceDIte, Option.some.injEq] at h ⊢
            subst h; simp only [Bool.false_eq_true, ↓reduceDIte, cast_cast]
          · simp [hty] at h
        · have hg2t : (g₂ == .zero) = true := by
            cases hB : (g₂ == .zero) <;> first | rfl | exact absurd hB hg2
          simp [hg2t] at h
      | succ j => exact ih env h

/-- Environment agreement predicate matching `(φ, δ)` against an `ABT` substitution `σ`. -/
@[expose] def Word64EnvMatches {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    (φ : Syntax.PhiEnv Φ) (δ : Syntax.DeltaEnv Δ)
    (phiMap deltaMap : List Nat) (σ : Nat → ABT) : Prop :=
  (∀ k w, phiEnvWordAt? φ k = some w →
    σ (phiMap.getD k 0) = mkPrimLit (UInt64.ofBitVec w)) ∧
  (∀ k w, deltaEnvWordAt? δ k = some w →
    σ (deltaMap.getD k 0) = mkPrimLit (UInt64.ofBitVec w))

theorem word64EnvMatches_witness :
    Word64EnvMatches (Sig := Syntax.stdAlgSig) (Φ := []) (Δ := [])
      .nil .nil [] [] ABT.bvar :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

private theorem Word64EnvMatches.left {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {D L R : List (BindEntry Sig)} {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat}
    {σ : Nat → ABT} (h : Word64EnvMatches φ δ p d σ) (s : SplitCtx L R D) :
    Word64EnvMatches φ (splitDeltaEnv s δ).1 p d σ :=
  ⟨h.1, fun k w hk => h.2 k w (deltaEnvWordAt_split_left s δ hk)⟩

private theorem Word64EnvMatches.right {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {D L R : List (BindEntry Sig)} {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat}
    {σ : Nat → ABT} (h : Word64EnvMatches φ δ p d σ) (s : SplitCtx L R D) :
    Word64EnvMatches φ (splitDeltaEnv s δ).2 p d σ :=
  ⟨h.1, fun k w hk => h.2 k w (deltaEnvWordAt_split_right s δ hk)⟩

private theorem exprWordAt {Sig : AlgSig} (regId : Sig.Regime → Nat)
    (E : ABT.GlobalEnv) (U : UnfoldSet)
    {Φ : List (Ty Sig × SecrecyLabel)} {D : List (BindEntry Sig)} {a : Ty Sig} {s : SecrecyLabel}
    {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat} {σ : Nat → ABT}
    (h : Word64EnvMatches φ δ p d σ) (e : Expr Sig Φ D a s) :
    ∀ eq : a = .word 64, let x : Expr Sig Φ D (.word 64) s := eq ▸ e
                         IsWord64PureExpr x → ∀ fuel, word64ExprDepth x ≤ fuel →
                         evalControlled E U fuel (ABT.subst σ (embedSyntaxExprToABT regId p d x)) =
                           mkPrimLit (UInt64.ofBitVec (evalExpr φ δ x)) := by
  induction e with
  | litWord v _ =>
    intro eq; injection eq with hw; subst hw
    simp only [embedSyntaxExprToABT, uint64_ofNat_bv64_toNat, evalExpr]
    intro _ f _
    exact evalControlled_mkPrimLit E U f _
  | phiVar v _ =>
    intro eq; subst eq; dsimp only; intro _ f _
    simp only [embedSyntaxExprToABT, ABT.subst, h.1 _ _ (phiEnvWordAt_lookupPhi φ v),
      evalControlled_mkPrimLit, evalExpr]
  | deltaVar v =>
    intro eq; subst eq; dsimp only; intro _ f _
    simp only [embedSyntaxExprToABT, ABT.subst, h.2 _ _ (deltaEnvWordAt_lookupDelta δ v),
      evalControlled_mkPrimLit, evalExpr]
  | weakenSec _ e ih =>
    intro eq; subst eq
    simp only [IsWord64PureExpr, word64ExprDepth, embedSyntaxExprToABT, evalExpr]
    exact ih h rfl
  | bvBin op sp a b ia ib =>
    intro eq; injection eq with hw; subst hw
    simp only [IsWord64PureExpr, word64ExprDepth, embedSyntaxExprToABT, evalExpr, mkPrimBin,
      beq_self_eq_true, ↓reduceIte, ABT.subst, substKids, liftSubst_zero]
    intro hp fuel enough
    cases fuel with
    | zero => omega
    | succ f =>
      have bound := Nat.le_of_succ_le_succ enough
      have left := ia (h.left sp) rfl hp.1 f (Nat.le_trans (Nat.le_max_left _ _) bound)
      have right := ib (h.right sp) rfl hp.2 f (Nat.le_trans (Nat.le_max_right _ _) bound)
      dsimp only at left right
      change evalPrimBinNode (embedBvBinOp op)
        (.cons 0 (evalControlled E U f (ABT.subst σ (embedSyntaxExprToABT regId p d a)))
          (.cons 0 (evalControlled E U f (ABT.subst σ (embedSyntaxExprToABT regId p d b))) .nil)) = _
      rw [left, right]
      exact congrArg mkPrimLit (embedBvBinOp_eval_eq op
        (evalExpr φ (splitDeltaEnv sp δ).1 a) (evalExpr φ (splitDeltaEnv sp δ).2 b))
  | readCommitted =>
    intro eq; subst eq; dsimp only; intro hp; rw [IsWord64PureExpr] at hp; cases hp
  | _ => intro eq; cases eq

/-- **Operational Correspondence of `embedSyntaxExprToABT` vs `Syntax.evalExpr`
(`embedWord64Expr_evalControlled_correspondence`):**
For every pure 64-bit `Syntax.Expr` (`litWord`, `phiVar`, `deltaVar`, `weakenSec`, `bvBin`) and
every matching `(Φ ; Δ)` environment, `ABT.evalControlled` evaluates `ABT.subst σ (embedSyntaxExprToABT ... e)`
to the exact machine word literal `mkPrimLit (UInt64.ofBitVec (Syntax.evalExpr φ δ e))`! -/
theorem embedWord64Expr_evalControlled_correspondence {Sig : AlgSig}
    (regId : Sig.Regime → Nat) (E : ABT.GlobalEnv) (U : UnfoldSet)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {sec : SecrecyLabel}
    (φ : Syntax.PhiEnv Φ) (δ : Syntax.DeltaEnv Δ)
    (phiMap deltaMap : List Nat) (σ : Nat → ABT)
    (hEnv : Word64EnvMatches φ δ phiMap deltaMap σ)
    (e : Syntax.Expr Sig Φ Δ (.word 64) sec) (hPure : IsWord64PureExpr e)
    (fuel : Nat) (hFuel : word64ExprDepth e ≤ fuel) :
    ABT.evalControlled E U fuel (ABT.subst σ (embedSyntaxExprToABT regId phiMap deltaMap e)) =
      mkPrimLit (UInt64.ofBitVec (Syntax.evalExpr φ δ e)) := by
  exact exprWordAt regId E U hEnv e rfl hPure fuel hFuel

/-- Pure 64-bit word computation fragment of `Syntax.Term` (`ret`, `letNeed`, `letPhi`). -/
@[expose] def IsWord64PureTerm {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → {Δ : List (Syntax.BindEntry Sig)} →
    {pIn pOut : Nat} → {sec : SecrecyLabel} →
    Syntax.Term Sig Φ Δ pIn pOut (.word 64) sec → Prop
  | _, _, _, _, _, .ret _ e => IsWord64PureExpr e
  | _, _, _, _, _, .letNeed (a := a) _ _ _ rhs body =>
    if h : a = .word 64 then
      IsWord64PureExpr (h ▸ rhs) ∧ IsWord64PureTerm body
    else False
  | _, _, _, _, _, .letPhi (a := a) _ rhs body =>
    if h : a = .word 64 then
      IsWord64PureTerm (h ▸ rhs) ∧ IsWord64PureTerm body
    else False
  | _, _, _, _, _, .letPair .. => False
  | _, _, _, _, _, .shiftCommit .. => False
  | _, _, _, _, _, .squeezeChallenge .. => False
  | _, _, _, _, _, .readReg .. => False
  | _, _, _, _, _, .readPc .. => False
  | _, _, _, _, _, .memLoad .. => False
  | _, _, _, _, _, .memStore .. => False
  | _, _, _, _, _, .specCapCheck .. => False
  | _, _, _, _, _, .parCommit .. => False
  | _, _, _, _, _, .gammaMux .. => False
  | _, _, _, _, _, .thetaLoop .. => False
  | _, _, _, _, _, .bridgeCut .. => False
  | _, _, _, _, _, .fillCut .. => False
  | _, _, _, _, _, .caseSum .. => False

theorem isWord64PureTerm_witness :
    IsWord64PureTerm
      (Syntax.Term.ret (Sig := Syntax.stdAlgSig) (Φ := []) (Δ := []) (sec := .pub)
        (Nat.le_refl 0) (.litWord 42#64 .nil)) :=
  by simp [IsWord64PureTerm, IsWord64PureExpr]

@[expose] def word64TermFuel {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Syntax.Ty Sig} {sec : SecrecyLabel} :
    Syntax.Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ e =>
    if h : ty = .word 64 then word64ExprDepth (h ▸ e) else 1
  | .letNeed (a := a) _ _ _ rhs body =>
    (if h : a = .word 64 then word64ExprDepth (h ▸ rhs) else 1) + word64TermFuel body + 1
  | .letPhi _ rhs body =>
    word64TermFuel rhs + word64TermFuel body + 1
  | _ => 1

private theorem phiEnvWordAt_lt {Sig : AlgSig} :
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} → (φ : Syntax.PhiEnv Φ) →
    {k : Nat} → {w : BitVec 64} → phiEnvWordAt? φ k = some w → k < Φ.length
  | [], .nil, _, _, h => by cases h
  | _ :: _, .cons _ _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, .cons _ rest, k + 1, _, h => Nat.succ_lt_succ (phiEnvWordAt_lt rest h)

private theorem deltaEnvWordAt_lt {Sig : AlgSig} :
    {Δ : List (Syntax.BindEntry Sig)} → (δ : Syntax.DeltaEnv Δ) →
    {k : Nat} → {w : BitVec 64} → deltaEnvWordAt? δ k = some w → k < Δ.length
  | [], .nil, _, _, h => by cases h
  | _ :: _, .cons _ _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, .cons _ rest, k + 1, _, h => Nat.succ_lt_succ (deltaEnvWordAt_lt rest h)

private def pushLit (x : BitVec 64) (σ : Nat → ABT) : Nat → ABT
  | 0 => mkPrimLit (UInt64.ofBitVec x)
  | n + 1 => σ n

private theorem Word64EnvMatches.need {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {D : List (BindEntry Sig)} {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat}
    {σ : Nat → ABT} (h : Word64EnvMatches φ δ p d σ)
    (hp : p.length = Φ.length) (hd : d.length = D.length)
    (s : SecrecyLabel) (g : FIPGrade) (x : BitVec 64) :
    Word64EnvMatches φ
      (.cons (e := ⟨.word 64,g,s⟩) (mkEntryVal g x) δ)
      (shiftScopeMap 1 p) (pushScope1 d) (pushLit x σ) := by
  constructor
  · intro i w e
    rw [getD_shiftScopeMap _ _ _ (hp.symm ▸ phiEnvWordAt_lt φ e)]
    exact h.1 i w e
  · intro i w e
    cases i with
    | zero =>
      cases g <;> simp [deltaEnvWordAt?, mkEntryVal] at e <;> subst w <;>
        rfl
    | succ i =>
      change deltaEnvWordAt? δ i = some w at e
      change pushLit x σ ((shiftScopeMap 1 d).getD i 0) = _
      rw [getD_shiftScopeMap _ _ _ (hd.symm ▸ deltaEnvWordAt_lt δ e)]
      exact h.2 i w e

private theorem Word64EnvMatches.phi {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {D : List (BindEntry Sig)} {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat}
    {σ : Nat → ABT} (h : Word64EnvMatches φ δ p d σ)
    (hp : p.length = Φ.length) (hd : d.length = D.length) (x : BitVec 64) :
    Word64EnvMatches (.cons (ty := .word 64) (sec := .pub) x φ) δ
      (pushScope1 p) (shiftScopeMap 1 d) (pushLit x σ) := by
  constructor
  · intro i w e
    cases i with
    | zero =>
      have head := phiEnvWordAt_lookupPhi (PhiEnv.cons (ty := .word 64) (sec := .pub) x φ)
        (PhiVar.here (sUse := .pub) rfl)
      have eq : x = w := Option.some.inj (head.symm.trans e)
      subst w
      rfl
    | succ i =>
      change phiEnvWordAt? φ i = some w at e
      change pushLit x σ ((shiftScopeMap 1 p).getD i 0) = _
      rw [getD_shiftScopeMap _ _ _ (hp.symm ▸ phiEnvWordAt_lt φ e)]
      exact h.1 i w e
  · intro i w e
    rw [getD_shiftScopeMap _ _ _ (hd.symm ▸ deltaEnvWordAt_lt δ e)]
    exact h.2 i w e

private theorem evalWordCut (E : ABT.GlobalEnv) (U : UnfoldSet)
    {a b A x y f} {σ : Nat → ABT} {pol : SysDPolarity} (focused : pol.isProducerFocused = true)
    (left : evalControlled E U f (ABT.subst σ a) = mkPrimLit (UInt64.ofBitVec x))
    (right : evalControlled E U f (ABT.subst (pushLit x σ) b) = mkPrimLit (UInt64.ofBitVec y)) :
    evalControlled E U (f+1) (ABT.subst σ (mkCut pol a A b)) = mkPrimLit (UInt64.ofBitVec y) := by
  have hs : substAt 0 (mkPrimLit (UInt64.ofBitVec x)) (ABT.subst (liftSubst 1 σ) b) =
      ABT.subst (pushLit x σ) b := by
    unfold substAt
    rw [subst_subst]
    apply DependentTyping.subst_ext
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftSubst, show ¬ (j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact substAt0_rename1 _ _
  simp only [mkCut, ABT.subst, substKids, liftSubst_zero, evalControlled, evalKids,
    evalKid, focused, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte, evalControlledHead, unpackCutKids]
  rw [left]
  have allowed : Judge.betaCutAllowed pol (mkPrimLit (UInt64.ofBitVec x)) = true := by
    rw [Judge.betaCutAllowed, ite_eq_left focused]; rfl
  rw [ite_eq_left allowed, substAtFast_eq_substAt, hs]
  exact right

private theorem termWordAt {Sig : AlgSig} (regId : Sig.Regime → Nat)
    (E : ABT.GlobalEnv) (U : UnfoldSet) (st : MachineState)
    {Φ : List (Ty Sig × SecrecyLabel)} {D : List (BindEntry Sig)} {a : Ty Sig}
    {s : SecrecyLabel} {i o : Nat} (t : Term Sig Φ D i o a s) :
    ∀ (eq : a = .word 64) {φ : PhiEnv Φ} {δ : DeltaEnv D} {p d : List Nat}
      {σ : Nat → ABT}, p.length = Φ.length → d.length = D.length →
      Word64EnvMatches φ δ p d σ →
      let x : Term Sig Φ D i o (.word 64) s := eq ▸ t
      IsWord64PureTerm x → ∀ fuel, word64TermFuel x ≤ fuel →
        ∃ w : BitVec 64, evalSem φ δ st x = (.ok w st, StepObs.empty) ∧
          evalControlled E U fuel (ABT.subst σ (embedSyntaxTermToABT regId p d x)) =
            mkPrimLit (UInt64.ofBitVec w) := by
  induction t with
  | ret _ e =>
    intro eq; subst eq
    intro φ δ p d σ hp hd h
    simp only [word64TermFuel, ↓reduceDIte, IsWord64PureTerm]
    intro pure fuel enough
    exact ⟨_, rfl, exprWordAt regId E U h e rfl pure fuel enough⟩
  | @letNeed _ _ _ _ _ _ a _ s _ g _ sp rhs body ih =>
    intro eq; subst eq
    intro φ δ p d σ hp hd h
    dsimp only
    intro pure
    rw [IsWord64PureTerm] at pure
    split at pure
    · rename_i ha
      subst ha
      intro fuel enough
      simp only [word64TermFuel, ↓reduceDIte] at enough ⊢
      cases fuel with
      | zero => omega
      | succ f =>
        have l := exprWordAt regId E U (h.left sp) rhs rfl pure.1 f (by change word64ExprDepth rhs ≤ f; omega)
        let x := evalExpr φ (splitDeltaEnv sp δ).1 rhs
        have rEnv := (h.right sp).need hp (hd.trans (splitCtx_lengths sp).2.symm) s g x
        obtain ⟨w, run, right⟩ := ih rfl
          (by simp [shiftScopeMap, hp])
          (by simp [pushScope1, shiftScopeMap, hd, (splitCtx_lengths sp).2])
          rEnv pure.2 f (by change word64TermFuel body ≤ f; omega)
        refine ⟨w, run, ?_⟩
        rw [embedSyntaxTermToABT]
        exact evalWordCut E U rfl l right
    · cases pure
  | @letPhi _ _ _ _ _ _ _ a _ _ sp rhs body ihRhs ihBody =>
    intro eq; subst eq
    intro φ δ p d σ hp hd h
    dsimp only
    intro pure
    rw [IsWord64PureTerm] at pure
    split at pure
    · rename_i ha
      subst ha
      intro fuel enough
      rw [word64TermFuel] at enough
      cases fuel with
      | zero => omega
      | succ f =>
        obtain ⟨x, runX, left⟩ := ihRhs rfl hp (hd.trans (splitCtx_lengths sp).1.symm)
          (h.left sp) pure.1 f (by change word64TermFuel rhs ≤ f; omega)
        have rEnv := (h.right sp).phi hp (hd.trans (splitCtx_lengths sp).2.symm) x
        obtain ⟨w, run, right⟩ := ihBody rfl
          (by simp [pushScope1, shiftScopeMap, hp])
          (by simp [shiftScopeMap, hd, (splitCtx_lengths sp).2])
          rEnv pure.2 f (by change word64TermFuel body ≤ f; omega)
        refine ⟨w, ?_, ?_⟩
        · simp only [evalSem, runX, run]; rfl
        · rw [embedSyntaxTermToABT]
          exact evalWordCut E U rfl left right
    · cases pure
  | parkCut => intro eq; cases eq
  | _ =>
    intro eq; subst eq
    intro φ δ p d σ hp hd h
    dsimp only
    intro pure
    rw [IsWord64PureTerm] at pure
    cases pure

/-- **Operational Staging Correspondence (`embedWord64Term_evalControlled_correspondence`):**
For every pure 64-bit `Syntax.Term` (`ret`, `letNeed`, `letPhi`), `Syntax.evalSem φ δ st t` succeeds
without trapping (`(.ok res st, StepObs.empty)`), and `ABT.evalControlled` evaluates the embedded
`ABT(KernelOp)` term to `mkPrimLit (UInt64.ofBitVec res)`! -/
theorem embedWord64Term_evalControlled_correspondence {Sig : AlgSig}
    (regId : Sig.Regime → Nat) (E : ABT.GlobalEnv) (U : UnfoldSet)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {sec : SecrecyLabel}
    (φ : Syntax.PhiEnv Φ) (δ : Syntax.DeltaEnv Δ) (st : Syntax.MachineState)
    (phiMap deltaMap : List Nat) (σ : Nat → ABT)
    (hPhiLen : phiMap.length = Φ.length)
    (hDeltaLen : deltaMap.length = Δ.length)
    (hEnv : Word64EnvMatches φ δ phiMap deltaMap σ)
    (t : Syntax.Term Sig Φ Δ pIn pOut (.word 64) sec) (hPure : IsWord64PureTerm t)
    (fuel : Nat) (hFuel : word64TermFuel t ≤ fuel) :
    ∃ res : BitVec 64,
      Syntax.evalSem φ δ st t = (.ok res st, Syntax.StepObs.empty) ∧
      ABT.evalControlled E U fuel (ABT.subst σ (embedSyntaxTermToABT regId phiMap deltaMap t)) =
        mkPrimLit (UInt64.ofBitVec res) := by
  exact termWordAt regId E U st t rfl hPhiLen hDeltaLen hEnv hPure fuel hFuel

/-- **Closed `Syntax.Term` Operational Correspondence (`embedClosedWord64Term_eval_correspondence`):**
For every closed pure 64-bit `Syntax.Term Sig [] [] pIn pOut (.word 64) sec`, `Syntax.evalSem`
and `ABT.evalControlled` produce the identical 64-bit result directly on `embedSyntaxTermToABT`! -/
theorem embedClosedWord64Term_eval_correspondence {Sig : AlgSig}
    (regId : Sig.Regime → Nat) (E : ABT.GlobalEnv) (U : UnfoldSet)
    {pIn pOut : Nat} {sec : SecrecyLabel}
    (st : Syntax.MachineState)
    (t : Syntax.Term Sig [] [] pIn pOut (.word 64) sec) (hPure : IsWord64PureTerm t)
    (fuel : Nat) (hFuel : word64TermFuel t ≤ fuel) :
    ∃ res : BitVec 64,
      Syntax.evalSem .nil .nil st t = (.ok res st, Syntax.StepObs.empty) ∧
      ABT.evalControlled E U fuel (embedSyntaxTermToABT regId [] [] t) =
        mkPrimLit (UInt64.ofBitVec res) := by
  obtain ⟨res, hSem, hEv⟩ := embedWord64Term_evalControlled_correspondence regId E U
    .nil .nil st [] [] ABT.bvar rfl rfl
    ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩ t hPure fuel hFuel
  rw [ABT.subst_id] at hEv
  exact ⟨res, hSem, hEv⟩

/-! ### `Φ`-Substitution Commutation (`substPhi0Expr`, `embedSyntaxExpr_substPhi0_commutes`) -/

/-- Unused inputs can be split into two erased demands, even for unique supplies. -/
@[expose] def splitUnused {Sig : AlgSig} : {Δ : List (BindEntry Sig)} →
    UnusedCtx Δ → SplitCtx (zeroizeCtx Δ) (zeroizeCtx Δ) Δ
  | [], .nil => .nil
  | _ :: _, .cons h u => .cons (g₁ := .zero) (g₂ := .zero) (by decide) h (splitUnused u)

/-- Embed a Δ-closed expression into a context whose inputs all allow weakening. -/
@[expose] def weakenExprDeltaZero {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {Δ : List (Syntax.BindEntry Sig)} (u : Syntax.UnusedCtx Δ) :
    Syntax.Expr Sig Φ [] ty sec → Syntax.Expr Sig Φ Δ ty sec
  | .litUnit _ => .litUnit u
  | .litBool b _ => .litBool b u
  | .litWord v _ => .litWord v u
  | .litAddr a _ => .litAddr a u
  | .litCap c _ => .litCap c u
  | .litAlg r x _ => .litAlg r x u
  | .phiVar v _ => .phiVar v u
  | .deltaVar v => nomatch v
  | .weakenSec hLe e => .weakenSec hLe (weakenExprDeltaZero u e)
  | .bvBin op .nil a b =>
    .bvBin op (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)
  | .wordToAddr e => .wordToAddr (weakenExprDeltaZero u e)
  | .addrOffset off b => .addrOffset off (weakenExprDeltaZero u b)
  | .algNeg e => .algNeg (weakenExprDeltaZero u e)
  | .algScale c e => .algScale c (weakenExprDeltaZero u e)
  | .inl e => .inl (weakenExprDeltaZero u e)
  | .inr e => .inr (weakenExprDeltaZero u e)
  | .readCommitted e => .readCommitted (weakenExprDeltaZero u e)
  | .virtLift d e => .virtLift d (weakenExprDeltaZero u e)
  | .virtPullbackLin w e => .virtPullbackLin w (weakenExprDeltaZero u e)
  | .forceVirt e => .forceVirt (weakenExprDeltaZero u e)
  | .bvUlt .nil a b =>
    .bvUlt (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)
  | .algBin op .nil a b =>
    .algBin op (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)
  | .pair .nil a b =>
    .pair (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)
  | .virtAdd .nil a b =>
    .virtAdd (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)
  | .virtMul .nil a b =>
    .virtMul (splitUnused u)
      (weakenExprDeltaZero (unusedOfZeroized Δ) a) (weakenExprDeltaZero (unusedOfZeroized Δ) b)

private theorem embed_weakenExprDeltaZero {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    {Δ : List (Syntax.BindEntry Sig)} (u : Syntax.UnusedCtx Δ)
    (phiMap deltaMap : List Nat) (e : Syntax.Expr Sig Φ [] ty sec) :
    embedSyntaxExprToABT regId phiMap deltaMap (weakenExprDeltaZero u e) =
      embedSyntaxExprToABT regId phiMap [] e := by
  fun_induction weakenExprDeltaZero u e <;>
    simp_all only [embedSyntaxExprToABT]

/-- Substitute a `Δ`-closed `Syntax.Expr Sig Φ [] a .pub` for the top `Φ`-variable `(a, .pub)`. -/
@[expose] def substPhi0Expr {Sig : AlgSig}
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {a : Syntax.Ty Sig}
    (arg : Syntax.Expr Sig Φ [] a .pub) :
    {Δ : List (Syntax.BindEntry Sig)} → {ty : Syntax.Ty Sig} → {sec : SecrecyLabel} →
    Syntax.Expr Sig ((a, .pub) :: Φ) Δ ty sec → Syntax.Expr Sig Φ Δ ty sec
  | _, _, _, .litUnit u => .litUnit u
  | _, _, _, .litBool b u => .litBool b u
  | _, _, _, .litWord v u => .litWord v u
  | _, _, _, .litAddr ad u => .litAddr ad u
  | _, _, _, .litCap c u => .litCap c u
  | _, _, _, .litAlg r x u => .litAlg r x u
  | _, _, _, .phiVar (.here hSec) u => .weakenSec hSec (weakenExprDeltaZero u arg)
  | _, _, _, .phiVar (.there v) u => .phiVar v u
  | _, _, _, .deltaVar v => .deltaVar v
  | _, _, _, .weakenSec hLe e => .weakenSec hLe (substPhi0Expr arg e)
  | _, _, _, .bvBin op sp e₁ e₂ => .bvBin op sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .bvUlt sp e₁ e₂ => .bvUlt sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .wordToAddr e => .wordToAddr (substPhi0Expr arg e)
  | _, _, _, .addrOffset off e => .addrOffset off (substPhi0Expr arg e)
  | _, _, _, .algNeg e => .algNeg (substPhi0Expr arg e)
  | _, _, _, .algScale c e => .algScale c (substPhi0Expr arg e)
  | _, _, _, .algBin op sp e₁ e₂ => .algBin op sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .pair sp e₁ e₂ => .pair sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .inl e => .inl (substPhi0Expr arg e)
  | _, _, _, .inr e => .inr (substPhi0Expr arg e)
  | _, _, _, .readCommitted e => .readCommitted (substPhi0Expr arg e)
  | _, _, _, .virtLift d e => .virtLift d (substPhi0Expr arg e)
  | _, _, _, .virtPullbackLin w e => .virtPullbackLin w (substPhi0Expr arg e)
  | _, _, _, .virtAdd sp e₁ e₂ => .virtAdd sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .virtMul sp e₁ e₂ => .virtMul sp (substPhi0Expr arg e₁) (substPhi0Expr arg e₂)
  | _, _, _, .forceVirt e => .forceVirt (substPhi0Expr arg e)

private theorem closed_substAt0_eq (arg : ABT) {t : ABT} (h : SummaryBound 0 t) :
    ABT.substAt 0 arg t = t :=
  ABT.closed_subst_bypass _ t ((summaryBound_zero_iff t).mp h)

/-- **`Φ`-Substitution Commutes With `ABT.substAt 0` Across All 25 `Syntax.Expr` Constructors
(`embedSyntaxExpr_substPhi0_commutes`):**
Substituting `arg` for the top `Φ`-binder in `Syntax.Expr` commutes identically with
`ABT.substAt 0` on `embedSyntaxExprToABT`! -/
theorem embedSyntaxExpr_substPhi0_commutes {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Syntax.Ty Sig × SecrecyLabel)} {Δ : List (Syntax.BindEntry Sig)}
    {a ty : Syntax.Ty Sig} {sec : SecrecyLabel}
    (phiMap deltaMap : List Nat)
    (hPhiLen : phiMap.length = Φ.length)
    (hDeltaLen : deltaMap.length = Δ.length)
    (arg : Syntax.Expr Sig Φ [] a .pub)
    (e : Syntax.Expr Sig ((a, .pub) :: Φ) Δ ty sec) :
    embedSyntaxExprToABT regId phiMap deltaMap (substPhi0Expr arg e) =
      ABT.substAt 0 (embedSyntaxExprToABT regId phiMap [] arg)
        (embedSyntaxExprToABT regId (pushScope1 phiMap) (shiftScopeMap 1 deltaMap) e) := by
  induction e with
  | litUnit _ | litBool _ _ | litAddr _ _ =>
    simp only [substPhi0Expr, embedSyntaxExprToABT, mkPrimLit, mkStar, mkBool, substAt, ABT.subst,
      substKids]
  | @litWord _ w _ _ _ =>
    dsimp only [substPhi0Expr, embedSyntaxExprToABT]
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte, mkPrimLit, substAt, ABT.subst, substKids]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, substAt, ABT.subst, substKids, liftSubst_zero,
        subst_encodeWordListABT]
  | litCap _ _ | litAlg _ _ _ =>
    simp only [substPhi0Expr, embedSyntaxExprToABT, substAt, ABT.subst, substKids, liftSubst_zero,
      subst_encodeWordListABT]
  | phiVar v u =>
    cases v with
    | here _ =>
      simp only [substPhi0Expr, embedSyntaxExprToABT, phiVarToIdx, pushScope1, List.getD_cons_zero, embed_weakenExprDeltaZero, DependentTyping.substAt0_bvar0]
    | there v' =>
      have hvLt : phiVarToIdx v' < phiMap.length := by rw [hPhiLen]; exact phiVarToIdx_lt v'
      dsimp only [substPhi0Expr, embedSyntaxExprToABT, phiVarToIdx, pushScope1]
      change .bvar (phiMap.getD (phiVarToIdx v') 0) =
        ABT.substAt 0 _ (.bvar ((shiftScopeMap 1 phiMap).getD (phiVarToIdx v') 0))
      rw [getD_shiftScopeMap 1 _ phiMap hvLt,
          DependentTyping.substAt_bvar_gt 0 _ _ (by omega), Nat.add_sub_cancel]
  | deltaVar v =>
    have hvLt : deltaVarToIdx v < deltaMap.length := by rw [hDeltaLen]; exact deltaVarToIdx_lt v
    dsimp only [substPhi0Expr, embedSyntaxExprToABT]
    rw [getD_shiftScopeMap 1 _ deltaMap hvLt,
        DependentTyping.substAt_bvar_gt 0 _ _ (by omega), Nat.add_sub_cancel]
  | weakenSec _ _ ih => exact ih hDeltaLen
  | @bvBin _ _ _ w _ _ sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    dsimp only [substPhi0Expr, embedSyntaxExprToABT]
    rw [iha (hDeltaLen.trans h1.symm), ihb (hDeltaLen.trans h2.symm)]
    by_cases hw : w == 64
    · simp only [hw, ↓reduceIte, Aurora.Core.Judge.mkPrimBin, substAt, ABT.subst, substKids,
        liftSubst_zero]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, substAt, ABT.subst, substKids, liftSubst_zero,
        subst_encodeWordListABT]
  | bvUlt sp _ _ iha ihb | algBin _ sp _ _ iha ihb | pair sp _ _ iha ihb
  | virtAdd sp _ _ iha ihb | virtMul sp _ _ iha ihb =>
    obtain ⟨h1, h2⟩ := splitCtx_lengths sp
    dsimp only [substPhi0Expr, embedSyntaxExprToABT]
    rw [iha (hDeltaLen.trans h1.symm), ihb (hDeltaLen.trans h2.symm)]
    simp only [substAt, ABT.subst, substKids, liftSubst_zero, subst_encodeWordListABT]
  | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih | readCommitted _ ih
  | virtPullbackLin _ _ ih | forceVirt _ ih =>
    dsimp only [substPhi0Expr, embedSyntaxExprToABT]
    rw [ih hDeltaLen]
    simp only [substAt, ABT.subst, substKids, liftSubst_zero, subst_encodeWordListABT, mkPrimLit]
  | virtLift _ _ ih =>
    dsimp only [substPhi0Expr, embedSyntaxExprToABT, mkShift]
    rw [ih hDeltaLen]
    simp only [substAt, ABT.subst, substKids, liftSubst_zero, subst_encodeWordListABT]
  | @inl _ tA tB _ _ ih | @inr _ tA tB _ _ ih =>
    dsimp only [substPhi0Expr, embedSyntaxExprToABT, mkInl, mkInr]
    rw [ih hDeltaLen]
    unfold ABT.substAt
    simp only [ABT.subst, substKids, liftSubst_zero]
    rw [ABT.closed_subst_bypass _ _ ((summaryBound_zero_iff _).mp (embedSyntaxTy_summary_closed regId tA)),
        ABT.closed_subst_bypass _ _ ((summaryBound_zero_iff _).mp (embedSyntaxTy_summary_closed regId tB))]

/-! ### Content-addressed program identity in the interning arena

An expression or term is stored through its kernel embedding. Under scope
maps that keep the variables in scope apart, the embedding determines the raw
program (`embedSyntaxTermToABT_eq_raw`), and the arena returns one handle per
tree (`HomoiconicArena.internABT?_twice`). So a handle names one raw program,
and a program interned again costs no node. -/

/-- Store an expression's kernel embedding in an interning arena. -/
@[expose] def internSyntaxExpr? {Sig : AlgSig} (regId : Sig.Regime → Nat) (phiMap deltaMap : List Nat)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (A : HomoiconicArena) (e : Expr Sig Φ Δ ty sec) : Option (HomoiconicArena × CamHandle) :=
  A.internABT? (embedSyntaxExprToABT regId phiMap deltaMap e)

/-- Store a term's kernel embedding in an interning arena. -/
@[expose] def internSyntaxTerm? {Sig : AlgSig} (regId : Sig.Regime → Nat) (phiMap deltaMap : List Nat)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig}
    {sec : SecrecyLabel} (A : HomoiconicArena) (t : Term Sig Φ Δ pIn pOut ty sec) :
    Option (HomoiconicArena × CamHandle) :=
  A.internABT? (embedSyntaxTermToABT regId phiMap deltaMap t)

/-- **One handle, one raw expression.** Intern `e₁` and then `e₂`, both over the
scope `(Φ ; Δ)`, into a valid arena. Equal handles mean equal raw expressions.
Equal embeddings give equal handles, and the second call allocates no node. -/
theorem internSyntaxExpr?_identity {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty₁ ty₂ : Ty Sig} {sec₁ sec₂ : SecrecyLabel} {phiMap deltaMap : List Nat}
    (hMaps : ScopeMapsInjective phiMap deltaMap Φ.length Δ.length)
    (e₁ : Expr Sig Φ Δ ty₁ sec₁) (e₂ : Expr Sig Φ Δ ty₂ sec₂)
    {A₀ A₁ A₂ : HomoiconicArena} {h₁ h₂ : CamHandle} (v : A₀.Valid)
    (first : internSyntaxExpr? regId phiMap deltaMap A₀ e₁ = some (A₁, h₁))
    (second : internSyntaxExpr? regId phiMap deltaMap A₁ e₂ = some (A₂, h₂)) :
    (h₁ = h₂ → toRawSyntaxExpr regId e₁ = toRawSyntaxExpr regId e₂) ∧
    (embedSyntaxExprToABT regId phiMap deltaMap e₁ = embedSyntaxExprToABT regId phiMap deltaMap e₂ →
      h₁ = h₂ ∧ A₂ = A₁) := by
  obtain ⟨same, keep⟩ := HomoiconicArena.internABT?_twice v first second
  exact ⟨fun h => embedSyntaxExprToABT_eq_raw regId hMaps e₁ e₂ (same.mp h),
    fun eq => ⟨same.mpr eq, keep eq⟩⟩

/-- **One handle, one raw program.** Intern `t₁` and then `t₂`, both open over the
scope `(Φ ; Δ)`, into a valid arena. Equal handles mean equal raw programs: the
same constructors, literals, widths, regimes, binder annotations, capability
rights, loop fuel and `parkCut` metadata, and the same variable positions.
Equal embeddings give equal handles, and the second call allocates no node. -/
theorem internSyntaxTerm?_identity {Sig : AlgSig} (regId : Sig.Regime → Nat)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn₁ pOut₁ pIn₂ pOut₂ : Nat} {ty₁ ty₂ : Ty Sig} {sec₁ sec₂ : SecrecyLabel}
    {phiMap deltaMap : List Nat}
    (hMaps : ScopeMapsInjective phiMap deltaMap Φ.length Δ.length)
    (t₁ : Term Sig Φ Δ pIn₁ pOut₁ ty₁ sec₁) (t₂ : Term Sig Φ Δ pIn₂ pOut₂ ty₂ sec₂)
    {A₀ A₁ A₂ : HomoiconicArena} {h₁ h₂ : CamHandle} (v : A₀.Valid)
    (first : internSyntaxTerm? regId phiMap deltaMap A₀ t₁ = some (A₁, h₁))
    (second : internSyntaxTerm? regId phiMap deltaMap A₁ t₂ = some (A₂, h₂)) :
    (h₁ = h₂ → toRawSyntaxTerm regId t₁ = toRawSyntaxTerm regId t₂) ∧
    (embedSyntaxTermToABT regId phiMap deltaMap t₁ = embedSyntaxTermToABT regId phiMap deltaMap t₂ →
      h₁ = h₂ ∧ A₂ = A₁) := by
  obtain ⟨same, keep⟩ := HomoiconicArena.internABT?_twice v first second
  exact ⟨fun h => embedSyntaxTermToABT_eq_raw regId hMaps t₁ t₂ (same.mp h),
    fun eq => ⟨same.mpr eq, keep eq⟩⟩

end Aurora.Core.Levitation

end
