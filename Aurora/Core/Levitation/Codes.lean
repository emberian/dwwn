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

/-! # Level-zero description codes and erasure of typing certificates -/

public section

namespace Aurora.Core.Levitation

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.DependentTyping
open Aurora.Core.Judge (mkPrimLit mkPrimBin)
open Aurora.Core.Syntax

/-! ## 1. Level-0 Finitary Description Codes (`LevDescCode`), Universal `RawLevTree`, & Self-Code -/

/-- Finitary Level-0 polynomial description codes (porting `DisplayedSelf.Core.Levitation` with
explicit payload sort tags `paramD tag`):
`voidD | unitD | paramD tag | recD | sumD P Q | prodD P Q`. -/
inductive LevDescCode : Type where
  | voidD  : LevDescCode
  | unitD  : LevDescCode
  | paramD (tag : Nat) : LevDescCode
  | recD   : LevDescCode
  | sumD   (left right : LevDescCode) : LevDescCode
  | prodD  (fst snd : LevDescCode) : LevDescCode
  deriving DecidableEq, Inhabited

/-- Universal Level-0 positive raw container tree with explicit recursive-knot marker `rRoll`
(resets the description cursor back to `dRoot` during `checkWfShape`). -/
inductive RawLevTree (Payload : Type) : Type where
  | rUnit  : RawLevTree Payload
  | rParam (val : Payload) : RawLevTree Payload
  | rInl   (sub : RawLevTree Payload) : RawLevTree Payload
  | rInr   (sub : RawLevTree Payload) : RawLevTree Payload
  | rPair  (fst snd : RawLevTree Payload) : RawLevTree Payload
  | rRoll  (sub : RawLevTree Payload) : RawLevTree Payload
  deriving DecidableEq, Inhabited

/-- Decidable Level-0 displayed well-formedness fiber `checkWfShape dRoot dCur tree`:
verifies at Universe Level 0 that `tree` conforms to `dCur` with recursive knots resetting to `dRoot`. -/
@[expose] def checkWfShape {Payload : Type} (dRoot : LevDescCode) :
    LevDescCode → RawLevTree Payload → Bool
  | .unitD,      .rUnit       => true
  | .paramD _,   .rParam _    => true
  | .sumD P _,   .rInl t      => checkWfShape dRoot P t
  | .sumD _ Q,   .rInr t      => checkWfShape dRoot Q t
  | .prodD P Q,  .rPair t₁ t₂ => checkWfShape dRoot P t₁ && checkWfShape dRoot Q t₂
  | .recD,       .rRoll t     => checkWfShape dRoot dRoot t
  | _,           _            => false

/-- Propositional Level-0 well-formedness predicate `WfLevShape dRoot dCur tree`. -/
@[expose] def WfLevShape {Payload : Type} (dRoot dCur : LevDescCode)
    (tree : RawLevTree Payload) : Prop :=
  checkWfShape dRoot dCur tree = true

/-- Closed non-vacuous witness for `WfLevShape` (satisfies `aurora-lint` Gate 4). -/
theorem wfLevShape_witness :
    WfLevShape .unitD .unitD (RawLevTree.rUnit (Payload := Nat)) :=
  rfl

/-- **The Self-Describing Code (`levDescSelfCode`):**
`LevDescCode` described as an element of `LevDescCode` itself:
`1 + (1 + (Param(0) + (1 + ((Rec × Rec) + (Rec × Rec)))))`. -/
@[expose] def levDescSelfCode : LevDescCode :=
  .sumD .unitD
    (.sumD .unitD
      (.sumD (.paramD 0)
        (.sumD .unitD
          (.sumD (.prodD .recD .recD) (.prodD .recD .recD)))))

/-- Reify any `LevDescCode` into a concrete Level-0 `RawLevTree Nat` conforming to `levDescSelfCode`. -/
@[expose] def reifyLevDesc : LevDescCode → RawLevTree Nat
  | .voidD     => .rInl .rUnit
  | .unitD     => .rInr (.rInl .rUnit)
  | .paramD tg => .rInr (.rInr (.rInl (.rParam tg)))
  | .recD      => .rInr (.rInr (.rInr (.rInl .rUnit)))
  | .sumD P Q  =>
    .rInr (.rInr (.rInr (.rInr (.rInl (.rPair (.rRoll (reifyLevDesc P)) (.rRoll (reifyLevDesc Q)))))))
  | .prodD P Q =>
    .rInr (.rInr (.rInr (.rInr (.rInr (.rPair (.rRoll (reifyLevDesc P)) (.rRoll (reifyLevDesc Q)))))))

/-- Decode a `RawLevTree Nat` back to `LevDescCode`. -/
@[expose] def decodeLevDesc : RawLevTree Nat → Option LevDescCode
  | .rInl .rUnit => some .voidD
  | .rInr (.rInl .rUnit) => some .unitD
  | .rInr (.rInr (.rInl (.rParam tg))) => some (.paramD tg)
  | .rInr (.rInr (.rInr (.rInl .rUnit))) => some .recD
  | .rInr (.rInr (.rInr (.rInr (.rInl (.rPair (.rRoll p) (.rRoll q)))))) =>
    match decodeLevDesc p, decodeLevDesc q with
    | some P, some Q => some (.sumD P Q)
    | _, _ => none
  | .rInr (.rInr (.rInr (.rInr (.rInr (.rPair (.rRoll p) (.rRoll q)))))) =>
    match decodeLevDesc p, decodeLevDesc q with
    | some P, some Q => some (.prodD P Q)
    | _, _ => none
  | _ => none

/-- The reified self-code: `levDescSelfCode` encoded as a Level-0 `RawLevTree Nat`. -/
@[expose] def selfReifiedTree : RawLevTree Nat :=
  reifyLevDesc levDescSelfCode

/-- **Universal Level-0 Well-Formedness of Reified Descriptions (`reifyLevDesc_wfShape`):**
Every `d : LevDescCode` reifies to a `RawLevTree Nat` satisfying `WfLevShape levDescSelfCode levDescSelfCode`. -/
theorem reifyLevDesc_wfShape :
    (d : LevDescCode) → WfLevShape levDescSelfCode levDescSelfCode (reifyLevDesc d)
  | .voidD => rfl
  | .unitD => rfl
  | .paramD _ => rfl
  | .recD => rfl
  | .sumD P Q => by
    unfold WfLevShape reifyLevDesc
    have ihP := reifyLevDesc_wfShape P
    have ihQ := reifyLevDesc_wfShape Q
    unfold WfLevShape at ihP ihQ
    change (checkWfShape levDescSelfCode levDescSelfCode (reifyLevDesc P) &&
            checkWfShape levDescSelfCode levDescSelfCode (reifyLevDesc Q)) = true
    rw [ihP, ihQ]; rfl
  | .prodD P Q => by
    unfold WfLevShape reifyLevDesc
    have ihP := reifyLevDesc_wfShape P
    have ihQ := reifyLevDesc_wfShape Q
    unfold WfLevShape at ihP ihQ
    change (checkWfShape levDescSelfCode levDescSelfCode (reifyLevDesc P) &&
            checkWfShape levDescSelfCode levDescSelfCode (reifyLevDesc Q)) = true
    rw [ihP, ihQ]; rfl

/-- **Exact Level-0 Self-Levitation Roundtrip (`decodeLevDesc_reifyLevDesc_roundtrip`):**
`decodeLevDesc` is a left inverse of `reifyLevDesc` on every description code `d`. -/
theorem decodeLevDesc_reifyLevDesc_roundtrip :
    (d : LevDescCode) → decodeLevDesc (reifyLevDesc d) = some d
  | .voidD => rfl
  | .unitD => rfl
  | .paramD _ => rfl
  | .recD => rfl
  | .sumD P Q => by
    simp only [reifyLevDesc, decodeLevDesc,
      decodeLevDesc_reifyLevDesc_roundtrip P, decodeLevDesc_reifyLevDesc_roundtrip Q]
  | .prodD P Q => by
    simp only [reifyLevDesc, decodeLevDesc,
      decodeLevDesc_reifyLevDesc_roundtrip P, decodeLevDesc_reifyLevDesc_roundtrip Q]

/-- **Self-Code Reflection Theorem (`levDescSelfCode_self_valid`):**
`levDescSelfCode` validates its **own** reified Level-0 code `selfReifiedTree` (`checkWfShape = true`)
and decodes back to `some levDescSelfCode` at Universe Level 0 without any universe bump! -/
theorem levDescSelfCode_self_valid :
    checkWfShape levDescSelfCode levDescSelfCode selfReifiedTree = true ∧
    decodeLevDesc selfReifiedTree = some levDescSelfCode :=
  ⟨reifyLevDesc_wfShape levDescSelfCode, decodeLevDesc_reifyLevDesc_roundtrip levDescSelfCode⟩

/-! ## 2. Concrete Level-0 `GIDesc` for `ABT(KernelOp)` (`abtNodeDesc`) & `Orn₀` Zero-Cost Proof Erasure -/

/-- Helper constructing a non-dependent runtime `.omega` payload field on `GIBranch`. -/
@[expose] def giFieldOmega {I Γ : Type} (A : Type)
    (rest : GIBranch I ((_ : Γ) × A)) : GIBranch I Γ :=
  .field .omega (fun _ => A) rest

/-- Helper constructing a `.zero`-graded compile-time erased invariant/proof field on `GIBranch`. -/
@[expose] def giFieldZero {I Γ : Type} (ProofCarrier : Type)
    (rest : GIBranch I ((_ : Γ) × ProofCarrier)) : GIBranch I Γ :=
  .field .zero (fun _ => ProofCarrier) rest

/-- Concrete Level-0 `GIDesc PUnit` describing all 16 `ABT(KernelOp)` node constructors
(`0`: `bvar`, `1..15`: the 15 `KernelOp` families `Univ`, `Hom`, `Coh`, `Data`, `Con`, `ElimPos`,
`Codata`, `Cocase`, `Obs`, `Isect`, `Shift`, `Cut`, `Const`, `Prim64`, `CertCut`), where variable-arity
child spines are represented via a binary cons-spine pointer (`recur` child/spine slots). -/
@[expose] def abtNodeDesc : GIDesc PUnit where
  branches :=
    [ -- 0: bvar (idx : Nat) -> 1 word
      giFieldOmega Nat (.done (fun _ => ⟨⟩)),
      -- 1: Univ (level : Nat) (isGhostProp : Bool) -> 2 words
      giFieldOmega Nat (giFieldOmega Bool (.done (fun _ => ⟨⟩))),
      -- 2: Hom (A, u, v) -> 3 child pointers (3 words)
      .recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))),
      -- 3: Coh (ctxArity : Nat) (kidsSpine) -> 2 words
      giFieldOmega Nat (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))),
      -- 4: Data (descId : Nat) (idxArity : Nat) (kidsSpine) -> 3 words
      giFieldOmega Nat (giFieldOmega Nat (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))),
      -- 5: Con (tag : Nat) (fieldArity : Nat) (kidsSpine) -> 3 words
      giFieldOmega Nat (giFieldOmega Nat (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))),
      -- 6: ElimPos (pol : SysDPolarity) (branchBinders : List Nat) (scrut, motive, branchesSpine) -> 5 words
      giFieldOmega SysDPolarity (giFieldOmega (List Nat)
        (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))))),
      -- 7: Codata (coDescId : Nat) (paramArity : Nat) (kidsSpine) -> 3 words
      giFieldOmega Nat (giFieldOmega Nat (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))),
      -- 8: Cocase (armBinders : List Nat) (kidsSpine) -> 2 words
      giFieldOmega (List Nat) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))),
      -- 9: Obs (selector : Nat) (argArity : Nat) (head, argsSpine) -> 4 words
      giFieldOmega Nat (giFieldOmega Nat
        (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))))),
      -- 10: Isect (form : IsectForm) (kidsSpine) -> 2 words
      giFieldOmega IsectForm (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))),
      -- 11: Shift (adj : ShiftAdj) (child) -> 2 words
      giFieldOmega ShiftAdj (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))),
      -- 12: Cut (pol : SysDPolarity) (prod, ty, consBody) -> 4 words
      giFieldOmega SysDPolarity
        (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))))),
      -- 13: Const (sym : SymRef) -> 1 word
      giFieldOmega SymRef (.done (fun _ => ⟨⟩)),
      -- 14: Prim64 (prim : PrimOp64) (kidsSpine) -> 2 words
      giFieldOmega PrimOp64 (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩))),
      -- 15: CertCut (judgeId : Nat) (lhs, rhs) -> 3 words
      giFieldOmega Nat (.recur (fun _ => ⟨⟩) (.recur (fun _ => ⟨⟩) (.done (fun _ => ⟨⟩)))) ]

/-- Exact per-constructor physical runtime word count of all 16 `abtNodeDesc` branches. -/
theorem abtNodeDesc_runtimeWords_exact :
    GIDesc.runtimeWords abtNodeDesc = [1, 2, 3, 2, 3, 3, 5, 3, 2, 4, 2, 2, 4, 1, 2, 3] ∧
    abtNodeDesc.branches.length = 16 :=
  ⟨rfl, rfl⟩

/-- Static typing & scope metadata attached at grade `.zero` (`0` physical words!) to every
ornamented `ABT` node in `typedAbtNodeDesc`. -/
structure ErasedTypingCert where
  freeDepthBound : Nat
  inferredMode   : AuroraMode
  hasNoGhostLeak : Bool
  deriving DecidableEq, Inhabited

/-- Pull back a `GIBranch PUnit Γ` along a context projection `π : Γ' → Γ` so an erased `.zero`
prefix field can wrap any existing `GIBranch` cleanly. -/
@[expose] def pullbackBranch {I : Type} :
    {Γ' Γ : Type} → (π : Γ' → Γ) → GIBranch I Γ → GIBranch I Γ'
  | _, _, π, .done out => .done (fun γ' => out (π γ'))
  | _, _, π, .field q A rest =>
    .field q (fun γ' => A (π γ'))
      (pullbackBranch (fun p => ⟨π p.1, p.2⟩) rest)
  | _, _, π, .recur idx rest =>
    .recur (fun γ' => idx (π γ')) (pullbackBranch π rest)

/-- Generic `Orn₀` reflexivity across `pullbackBranch`: pulling back any `GIBranch` along `π`
produces a canonical zero-cost `Orn₀ id π` ornament. -/
@[expose] def orn₀Pullback {I : Type} :
    {Γ' Γ : Type} → (π : Γ' → Γ) → (b : GIBranch I Γ) →
    Orn₀ (fun i : I => i) π (pullbackBranch π b) b
  | _, _, _, .done _ => .done (fun _ => rfl)
  | Γ', Γ, π, .field q A rest =>
    .keep q A (orn₀Pullback (fun p : (γ' : Γ') × A (π γ') => (⟨π p.1, p.2⟩ : (γ : Γ) × A γ)) rest)
  | _, _, π, .recur _ rest =>
    .recur (fun _ => rfl) (orn₀Pullback π rest)

/-- Attach a `.zero`-graded `ErasedTypingCert` field to the head of any `GIBranch PUnit PUnit`. -/
@[expose] def attachZeroCertBranch (b : GIBranch PUnit PUnit) : GIBranch PUnit PUnit :=
  .field .zero (fun _ => ErasedTypingCert) (pullbackBranch Sigma.fst b)

/-- Canonical `Orn₀` witness proving `attachZeroCertBranch b` ornaments `b` at zero physical word cost. -/
@[expose] def attachZeroCertOrn₀ (b : GIBranch PUnit PUnit) :
    Orn₀ (fun u : PUnit => u) (fun u : PUnit => u) (attachZeroCertBranch b) b :=
  .insert (fun _ => ErasedTypingCert) (orn₀Pullback Sigma.fst b)

/-- Ornamented Level-0 `GIDesc` (`typedAbtNodeDesc`) enriching every single one of the 16 `ABT`
branches with a `.zero`-graded `ErasedTypingCert` field. -/
@[expose] def typedAbtNodeDesc : GIDesc PUnit where
  branches := abtNodeDesc.branches.map attachZeroCertBranch

@[expose] def buildMapDescOrn₀ :
    (bs : List (GIBranch PUnit PUnit)) →
    DescOrn₀ (fun u : PUnit => u) (bs.map attachZeroCertBranch) bs
  | [] => .nil
  | b :: rest => .cons (attachZeroCertOrn₀ b) (buildMapDescOrn₀ rest)

/-- Explicit 16-branch `DescOrn₀` ornament from `typedAbtNodeDesc` to `abtNodeDesc`. -/
@[expose] def typedAbtOrn₀ :
    DescOrn₀ (fun u : PUnit => u) typedAbtNodeDesc.branches abtNodeDesc.branches :=
  buildMapDescOrn₀ abtNodeDesc.branches

/-- **Zero-Cost `Orn₀` Physical Layout Invariance on `ABT` (`typedAbtNodeDesc_runtimeWords_eq`):**
Attaching `.zero`-graded `ErasedTypingCert` fields across all 16 `ABT(KernelOp)` branches adds
**zero** physical runtime words (`[1, 2, 3, 2, 3, 3, 5, 3, 2, 4, 2, 2, 4, 1, 2, 3]`), while each
branch carries strictly `1` erased ghost field! -/
theorem typedAbtNodeDesc_runtimeWords_eq :
    GIDesc.runtimeWords typedAbtNodeDesc = GIDesc.runtimeWords abtNodeDesc ∧
    GIDesc.runtimeWords typedAbtNodeDesc = [1, 2, 3, 2, 3, 3, 5, 3, 2, 4, 2, 2, 4, 1, 2, 3] ∧
    (typedAbtNodeDesc.branches.map GIBranch.ghostFields) = List.replicate 16 1 :=
  ⟨orn₀_runtimeWords_invariance (D' := typedAbtNodeDesc) (D := abtNodeDesc) typedAbtOrn₀, rfl, rfl⟩

/-- **Exact Word-Trace Identity Under `Orn₀.forget` (`typedAbtBranch_words_forget_eq`):**
Forgetting the `.zero`-graded `ErasedTypingCert` field on any ornamented `ABT` branch preserves the
exact physical runtime word list `GIBranch.words`. -/
theorem typedAbtBranch_words_forget_eq (X : PUnit → Type) (b : GIBranch PUnit PUnit)
    (layer : GIBranch.Interp X (attachZeroCertBranch b) ⟨⟩) :
    GIBranch.words b ⟨⟩ (Orn₀.forget X (attachZeroCertOrn₀ b) ⟨⟩ layer) =
      (GIBranch.words (attachZeroCertBranch b) ⟨⟩ layer).map (GIBranch.RWord.reindex (fun u => u)) :=
  Orn₀.words_forget X (attachZeroCertOrn₀ b) ⟨⟩ layer

end Aurora.Core.Levitation
end
