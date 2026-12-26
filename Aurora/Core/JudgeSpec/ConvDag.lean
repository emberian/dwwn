module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.Contract

set_option backward.match.sparseCases false

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 2. Environment-Owned Sealing & Arena-Backed `ConvDag` With Full `KernelOp` Congruence -/

/-- Environment-owned global definition table: `.1` is the body `ABT` and `.2` is the authoritative
`isSealed : Bool` flag. Call-site `sym.isSealed` bits are NEVER trusted. -/
abbrev GlobalEnv := Aurora.Core.ABT.GlobalEnv

/-- Safe handle lookup into a `CamArena` without bounds panics. -/
@[expose] def arenaGet? (A : CamArena) (h : Nat) : Option ABT :=
  if hl : h < A.size then some (A.nodeAt ⟨h, hl⟩) else none

/-- Construct a 1-node `CamArena` holding a single `ABT` at handle `0`. -/
@[expose] def singletonCamArena (t : ABT) : CamArena where
  size       := 1
  nodeAt     := fun _ => t
  noDupNodes := fun i j _ => Fin.ext (by omega)

/-- Helper constructor for a 64-bit literal `ABT` node. -/
@[expose] def mkPrimLit (w : UInt64) : ABT :=
  .node (.Prim64 (.lit w)) .nil

/-- Helper constructor for a binary 64-bit primitive `ABT` node. -/
@[expose] def mkPrimBin (op : BinPrim64) (a b : ABT) : ABT :=
  .node (.Prim64 (.bin op)) (.cons 0 a (.cons 0 b .nil))

mutual
  theorem isCutValue_rename (ξ : Nat → Nat) :
      (t : ABT) → isCutValue t = true → isCutValue (ABT.rename ξ t) = true
    | .bvar _, _ => rfl
    | .node op kids, h => by
      cases hh : cutValueHead op with
      | some v => simpa only [ABT.rename, isCutValue, hh] using h
      | none =>
        simp only [ABT.rename, isCutValue, hh] at h ⊢
        exact areCutValues_rename ξ kids h

  theorem areCutValues_rename (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) → areCutValues kids = true →
      areCutValues (renameKids ξ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k t rest, h => by
      simp only [areCutValues, renameKids, Bool.and_eq_true] at h ⊢
      exact ⟨isCutValue_rename (liftRen k ξ) t h.1, areCutValues_rename ξ rest h.2⟩
end

theorem isCutValue_liftSubst (k : Nat) (σ : Nat → ABT)
    (hv : ∀ i, isCutValue (σ i) = true) (i : Nat) : isCutValue (liftSubst k σ i) = true := by
  unfold liftSubst
  split
  · rfl
  · exact isCutValue_rename (· + k) _ (hv _)

mutual
  theorem isCutValue_subst (σ : Nat → ABT) (hv : ∀ i, isCutValue (σ i) = true) :
      (t : ABT) → isCutValue t = true → isCutValue (ABT.subst σ t) = true
    | .bvar i, _ => hv i
    | .node op kids, h => by
      cases hh : cutValueHead op with
      | some v => simpa only [ABT.subst, isCutValue, hh] using h
      | none =>
        simp only [ABT.subst, isCutValue, hh] at h ⊢
        exact areCutValues_subst σ hv kids h

  theorem areCutValues_subst (σ : Nat → ABT) (hv : ∀ i, isCutValue (σ i) = true) :
      {ks : List Nat} → (kids : ScopedKids ks) → areCutValues kids = true →
      areCutValues (substKids σ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k t rest, h => by
      simp only [areCutValues, substKids, Bool.and_eq_true] at h ⊢
      exact ⟨isCutValue_subst (liftSubst k σ) (isCutValue_liftSubst k σ hv) t h.1,
        areCutValues_subst σ hv rest h.2⟩
end

theorem betaCutAllowed_rename (ξ : Nat → Nat) (pol : SysDPolarity) (t : ABT)
    (h : betaCutAllowed pol t = true) : betaCutAllowed pol (ABT.rename ξ t) = true := by
  unfold betaCutAllowed at h ⊢
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    exact isCutValue_rename ξ t h
  · rename_i hf
    rw [ite_eq_right hf]

theorem betaCutAllowed_subst (σ : Nat → ABT) (hv : ∀ i, isCutValue (σ i) = true)
    (pol : SysDPolarity) (t : ABT) (h : betaCutAllowed pol t = true) :
    betaCutAllowed pol (ABT.subst σ t) = true := by
  unfold betaCutAllowed at h ⊢
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    exact isCutValue_subst σ hv t h
  · rename_i hf
    rw [ite_eq_right hf]

/-- Scalar fragment on which the public word-ring laws may be used. Raw ABT
variables denote public words here. A labelled arena must keep hidden leaves
distinct when lowering and validate metadata before invoking this checker.
Bitwise heads are indivisible atoms for ring normalization, but their operands
must satisfy the same recursive purity check. -/
@[expose] def isPurePrim64Term : ABT → Bool
  | .bvar _ => true
  | .node op ks =>
    match op with
    | .Const sym => match sym.mode with | .L => !sym.isSealed | _ => false
    | .Prim64 (.lit _) => true
    | .Prim64 (.bin _) =>
      match ks with
      | .cons _ a (.cons _ b .nil) => isPurePrim64Term a && isPurePrim64Term b
    | _ => false

theorem isPurePrim64Term_bin {a b : ABT} (op : BinPrim64)
    (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true) :
    isPurePrim64Term (mkPrimBin op a b) = true := Bool.and_eq_true_of_eq_true ha hb

theorem isPurePrim64Term_rename (ξ : Nat → Nat) :
    {a : ABT} → isPurePrim64Term a = true → isPurePrim64Term (ABT.rename ξ a) = true
  | .bvar _, _ => rfl
  | .node (.Const _) _, h => h
  | .node (.Prim64 (.lit _)) _, _ => rfl
  | .node (.Prim64 (.bin op)) (.cons _ a (.cons _ b .nil)), h =>
    isPurePrim64Term_bin op
      (isPurePrim64Term_rename (liftRen 0 ξ) (a := a) (Bool.left_eq_true_of_and_eq_true h))
      (isPurePrim64Term_rename (liftRen 0 ξ) (a := b) (Bool.right_eq_true_of_and_eq_true h))
  | .node (.Univ ..) _, h | .node .Hom _, h | .node (.Coh _) _, h
  | .node (.Data ..) _, h | .node (.Con ..) _, h | .node (.ElimPos ..) _, h
  | .node (.Codata ..) _, h | .node (.Cocase _) _, h | .node (.Obs ..) _, h
  | .node (.Isect _) _, h | .node (.Shift _) _, h | .node (.Cut _) _, h
  | .node (.CertCut _) _, h => by cases h

theorem isPurePrim64Term_liftSubst (k : Nat) (σ : Nat → ABT)
    (hσ : ∀ i, isPurePrim64Term (σ i) = true) :
    ∀ i, isPurePrim64Term (liftSubst k σ i) = true := by
  intro i
  unfold liftSubst
  split
  · rfl
  · exact isPurePrim64Term_rename (· + k) (hσ _)

theorem isPurePrim64Term_subst (σ : Nat → ABT) (hσ : ∀ i, isPurePrim64Term (σ i) = true) :
    {a : ABT} → isPurePrim64Term a = true → isPurePrim64Term (ABT.subst σ a) = true
  | .bvar i, _ => hσ i
  | .node (.Const _) _, h => h
  | .node (.Prim64 (.lit _)) _, _ => rfl
  | .node (.Prim64 (.bin op)) (.cons _ a (.cons _ b .nil)), h =>
    let lifted := isPurePrim64Term_liftSubst 0 σ hσ
    isPurePrim64Term_bin op
      (isPurePrim64Term_subst (liftSubst 0 σ) lifted (a := a) (Bool.left_eq_true_of_and_eq_true h))
      (isPurePrim64Term_subst (liftSubst 0 σ) lifted (a := b) (Bool.right_eq_true_of_and_eq_true h))
  | .node (.Univ ..) _, h | .node .Hom _, h | .node (.Coh _) _, h
  | .node (.Data ..) _, h | .node (.Con ..) _, h | .node (.ElimPos ..) _, h
  | .node (.Codata ..) _, h | .node (.Cocase _) _, h | .node (.Obs ..) _, h
  | .node (.Isect _) _, h | .node (.Shift _) _, h | .node (.Cut _) _, h
  | .node (.CertCut _) _, h => by cases h

/-- Side conditions selecting a fragment of the conversion relation.

`ring` enables the commutative-ring laws of `Prim64`. `beta` and `delta` are
additional requirements on the producer of a contracted cut and on the body of
an unfolded definition. The kernel profile imposes none of them and is the
relation replayed by conversion tapes. A stricter profile is included in it
(`ConvRelIn.weaken`). -/
structure ConvGuard where
  ring : Bool
  beta : ABT → Bool
  delta : ABT → Bool

/-- No restriction beyond the constructors' own premises. -/
@[expose] def ConvGuard.kernel : ConvGuard := ⟨true, fun _ => true, fun _ => true⟩

/-- Every side condition of `G₁` is implied by the one of `G₂`. -/
structure ConvGuard.Le (G₂ G₁ : ConvGuard) : Prop where
  ring : G₂.ring = true → G₁.ring = true
  beta : ∀ t, G₂.beta t = true → G₁.beta t = true
  delta : ∀ t, G₂.delta t = true → G₁.delta t = true

theorem ConvGuard.le_kernel (G : ConvGuard) : G.Le .kernel :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

mutual
  /-- Declarative controlled-unfolding $\beta\delta\iota$ conversion relation on `ABT`, with
  authoritative environment-owned sealing, full congruence under all 15 `KernelOp`s, and the
  commutative ring laws of `Prim64` (`UInt64`, $\mathbb{Z}/2^{64}\mathbb{Z}$), indexed by the
  side conditions of a `ConvGuard`. -/
  inductive ConvRelIn (G : ConvGuard) (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
    | refl (t : ABT) : ConvRelIn G E U t t
    | symm {a b : ABT} : ConvRelIn G E U a b → ConvRelIn G E U b a
    | trans {a b c : ABT} : ConvRelIn G E U a b → ConvRelIn G E U b c → ConvRelIn G E U a c
    | congNode (op : KernelOp) {ks₁ ks₂ : ScopedKids op.valence}
        (hKids : ConvRelKidsIn G E U ks₁ ks₂) :
        ConvRelIn G E U (.node op ks₁) (.node op ks₂)
    | betaCut (pol : SysDPolarity) (prod ty consBody : ABT)
        (hAllowed : betaCutAllowed pol prod = true)
        (hGuard : G.beta prod = true := by rfl) :
        ConvRelIn G E U (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil))))
                    (substAt 0 prod consBody)
    | deltaUnfold (sym : SymRef) (body : ABT) (envSealed : Bool)
        (hDef : E sym.id = some (body, envSealed))
        (hAllowed : (if envSealed then U sym.id else true) = true)
        (hGuard : G.delta body = true := by rfl) :
        ConvRelIn G E U (.node (.Const sym) .nil) body
    | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
        ConvRelIn G E U
          (.node (.Prim64 (.bin op))
            (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
              (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil)))
          (.node (.Prim64 (.lit (op.eval w₁ w₂))) .nil)
    | prim64AddComm (a b : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .add a b) (mkPrimBin .add b a)
    | prim64AddAssoc (a b c : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true) (hc : isPurePrim64Term c = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .add (mkPrimBin .add a b) c)
                    (mkPrimBin .add a (mkPrimBin .add b c))
    | prim64AddZero (a : ABT)
        (ha : isPurePrim64Term a = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .add a (mkPrimLit 0)) a
    | prim64MulComm (a b : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .mul a b) (mkPrimBin .mul b a)
    | prim64MulAssoc (a b c : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true) (hc : isPurePrim64Term c = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .mul (mkPrimBin .mul a b) c)
                    (mkPrimBin .mul a (mkPrimBin .mul b c))
    | prim64MulOne (a : ABT)
        (ha : isPurePrim64Term a = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .mul a (mkPrimLit 1)) a
    | prim64MulZero (a : ABT)
        (ha : isPurePrim64Term a = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .mul a (mkPrimLit 0)) (mkPrimLit 0)
    | prim64LeftDistrib (a b c : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true) (hc : isPurePrim64Term c = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .mul a (mkPrimBin .add b c))
                    (mkPrimBin .add (mkPrimBin .mul a b) (mkPrimBin .mul a c))
    | prim64SubAsAddNeg (a b : ABT)
        (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
        (hRing : G.ring = true := by rfl) :
        ConvRelIn G E U (mkPrimBin .sub a b)
                    (mkPrimBin .add a (mkPrimBin .mul (mkPrimLit (0 - 1)) b))

  /-- Pointwise congruence relation on `ScopedKids` spines. -/
  inductive ConvRelKidsIn (G : ConvGuard) (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop where
    | nil : ConvRelKidsIn G E U .nil .nil
    | cons (k : Nat) {ks : List Nat} {b₁ b₂ : ABT} {r₁ r₂ : ScopedKids ks}
        (hHead : ConvRelIn G E U b₁ b₂)
        (hTail : ConvRelKidsIn G E U r₁ r₂) :
        ConvRelKidsIn G E U (.cons k b₁ r₁) (.cons k b₂ r₂)
end

/-- The conversion relation replayed by tapes and the micro-kernel. -/
abbrev ConvRel (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop :=
  ConvRelIn .kernel E U

abbrev ConvRelKids (E : GlobalEnv) (U : UnfoldSet) {ks : List Nat} :
    ScopedKids ks → ScopedKids ks → Prop :=
  ConvRelKidsIn .kernel E U

mutual
  /-- A derivation under stricter side conditions is one under weaker ones. -/
  theorem ConvRelIn.weaken {G₂ G₁ : ConvGuard} (le : G₂.Le G₁) {E : GlobalEnv} {U : UnfoldSet}
      {a b : ABT} : ConvRelIn G₂ E U a b → ConvRelIn G₁ E U a b
    | .refl t => .refl t
    | .symm h => .symm (ConvRelIn.weaken le h)
    | .trans h₁ h₂ => .trans (ConvRelIn.weaken le h₁) (ConvRelIn.weaken le h₂)
    | .congNode op hk => .congNode op (ConvRelKidsIn.weaken le hk)
    | .betaCut pol prod ty body ok g => .betaCut pol prod ty body ok (le.beta _ g)
    | .deltaUnfold sym body envSealed hDef ok g =>
      .deltaUnfold sym body envSealed hDef ok (le.delta _ g)
    | .prim64Bin op w₁ w₂ => .prim64Bin op w₁ w₂
    | .prim64AddComm a b ha hb r => .prim64AddComm a b ha hb (le.ring r)
    | .prim64AddAssoc a b c ha hb hc r => .prim64AddAssoc a b c ha hb hc (le.ring r)
    | .prim64AddZero a ha r => .prim64AddZero a ha (le.ring r)
    | .prim64MulComm a b ha hb r => .prim64MulComm a b ha hb (le.ring r)
    | .prim64MulAssoc a b c ha hb hc r => .prim64MulAssoc a b c ha hb hc (le.ring r)
    | .prim64MulOne a ha r => .prim64MulOne a ha (le.ring r)
    | .prim64MulZero a ha r => .prim64MulZero a ha (le.ring r)
    | .prim64LeftDistrib a b c ha hb hc r => .prim64LeftDistrib a b c ha hb hc (le.ring r)
    | .prim64SubAsAddNeg a b ha hb r => .prim64SubAsAddNeg a b ha hb (le.ring r)

  theorem ConvRelKidsIn.weaken {G₂ G₁ : ConvGuard} (le : G₂.Le G₁) {E : GlobalEnv}
      {U : UnfoldSet} {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ConvRelKidsIn G₂ E U k₁ k₂ → ConvRelKidsIn G₁ E U k₁ k₂
    | .nil => .nil
    | .cons k hb hr => .cons k (ConvRelIn.weaken le hb) (ConvRelKidsIn.weaken le hr)
end

/-- One node in a `CamArena`-backed conversion certificate DAG (`ConvDag`):
terms are addressed by `Nat` handles into `CamArena`, and `.congKids` lifts child conversion
steps across any of the 15 `KernelOp`s. -/
inductive ConvStep where
  | refl (nodeH : Nat)
  | symm (subIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | congKids (op : KernelOp) (childStepIdxs : List Nat)
  | betaCut (pol : SysDPolarity) (prodH tyH consBodyH : Nat)
  | deltaUnfold (sym : SymRef)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64)
  deriving DecidableEq, Repr

/-- Structurally recursive child-spine checker for `.congKids` across arbitrary `KernelOp` valences. -/
@[expose] def checkConvKids (checkOne : Nat → Option (ABT × ABT)) :
    (ks : List Nat) → List Nat → Option (ScopedKids ks × ScopedKids ks)
  | [], [] => some (.nil, .nil)
  | k :: ks, stepIdx :: restIdxs =>
    match checkOne stepIdx, checkConvKids checkOne ks restIdxs with
    | some (b₁, b₂), some (r₁, r₂) => some (.cons k b₁ r₁, .cons k b₂ r₂)
    | _, _ => none
  | _, _ => none

/-- Check one conversion rule with a supplied child lookup. -/
@[expose] def checkConvStep (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (checkOne : Nat → Option (ABT × ABT)) (step : ConvStep) : Option (ABT × ABT) :=
  match step with
  | .refl nodeH =>
    match arenaGet? A nodeH with
    | some t => some (t, t)
    | none => none
  | .symm subIdx =>
    match checkOne subIdx with
    | none => none
    | some (a, b) => some (b, a)
  | .trans leftIdx rightIdx =>
    match checkOne leftIdx, checkOne rightIdx with
    | some (a, b₁), some (b₂, c) =>
      if b₁ == b₂ then some (a, c) else none
    | _, _ => none
  | .congKids op childStepIdxs =>
    match checkConvKids checkOne op.valence childStepIdxs with
    | some (ks₁, ks₂) => some (.node op ks₁, .node op ks₂)
    | none => none
  | .betaCut pol prodH tyH consBodyH =>
    match arenaGet? A prodH, arenaGet? A tyH, arenaGet? A consBodyH with
    | some prod, some ty, some consBody =>
      if betaCutAllowed pol prod then
        some (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil))),
              substAtPackedWord 0 prod consBody)
      else none
    | _, _, _ => none
  | .deltaUnfold sym =>
    match E sym.id with
    | none => none
    | some (body, envSealed) =>
      let allowed := if envSealed then U sym.id else true
      if allowed then
        some (.node (.Const sym) .nil, body)
      else
        none
  | .prim64Bin op w₁ w₂ =>
    some (.node (.Prim64 (.bin op))
            (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
              (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil)),
          .node (.Prim64 (.lit (op.eval w₁ w₂))) .nil)

/-- Search-free arena-backed DAG conversion checker (structurally recursive on `fuel : Nat`),
with authoritative environment-owned sealing and full `KernelOp` congruence. -/
@[expose] def checkConvDag (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : List ConvStep) : Nat → Nat → Option (ABT × ABT)
  | 0, _ => none
  | fuel + 1, idx =>
    match nthStep? dag idx with
    | none => none
    | some step => checkConvStep A E U (checkConvDag A E U dag fuel) step

private theorem checkConvKids_sound (E : GlobalEnv) (U : UnfoldSet)
    (checkOne : Nat → Option (ABT × ABT))
    (ih : ∀ idx lhs rhs, checkOne idx = some (lhs, rhs) → ConvRel E U lhs rhs) :
    (ks : List Nat) → (idxs : List Nat) → {ks₁ ks₂ : ScopedKids ks} →
    checkConvKids checkOne ks idxs = some (ks₁, ks₂) →
    ConvRelKids E U ks₁ ks₂
  | [], [], _, _, h => by
    injection h with hp; injection hp with h1 h2; subst h1; subst h2
    exact .nil
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | k :: ks, stepIdx :: restIdxs, _, _, h => by
    unfold checkConvKids at h
    cases hH : checkOne stepIdx with
    | none => rw [hH] at h; cases h
    | some pH =>
      rcases pH with ⟨b₁, b₂⟩
      rw [hH] at h
      cases hT : checkConvKids checkOne ks restIdxs with
      | none => rw [hT] at h; cases h
      | some pT =>
        rcases pT with ⟨r₁, r₂⟩
        rw [hT] at h
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        exact .cons k (ih stepIdx b₁ b₂ hH) (checkConvKids_sound E U checkOne ih ks restIdxs hT)

/-- **Arena DAG Conversion Soundness (`checkConvDag_sound`):**
Every equation accepted by `checkConvDag` holds in the declarative `ConvRel E U` judgment
with authoritative environment-owned sealing and full `KernelOp` congruence. -/
theorem checkConvDag_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : List ConvStep) :
    (budget idx : Nat) → {lhs rhs : ABT} →
    checkConvDag A E U dag budget idx = some (lhs, rhs) →
    ConvRel E U lhs rhs
  | 0, _, _, _, h => by cases h
  | fuel + 1, idx, _, _, h => by
    unfold checkConvDag at h
    cases hLookup : nthStep? dag idx with
    | none => rw [hLookup] at h; cases h
    | some step =>
      rw [hLookup] at h
      dsimp only [checkConvStep] at h
      cases step with
      | refl nodeH =>
        dsimp only at h
        cases hGet : arenaGet? A nodeH with
        | none => rw [hGet] at h; cases h
        | some t =>
          rw [hGet] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          exact .refl t
      | symm subIdx =>
        dsimp only at h
        cases hSub : checkConvDag A E U dag fuel subIdx with
        | none => rw [hSub] at h; cases h
        | some p =>
          rcases p with ⟨a, b⟩
          rw [hSub] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          exact .symm (checkConvDag_sound A E U dag fuel subIdx hSub)
      | trans lIdx rIdx =>
        dsimp only at h
        cases hL : checkConvDag A E U dag fuel lIdx with
        | none => rw [hL] at h; cases h
        | some pL =>
          rcases pL with ⟨a, b₁⟩
          rw [hL] at h
          cases hR : checkConvDag A E U dag fuel rIdx with
          | none => rw [hR] at h; cases h
          | some pR =>
            rcases pR with ⟨b₂, c⟩
            rw [hR] at h
            dsimp only at h
            cases hEqB : (b₁ == b₂) with
            | false => rw [hEqB] at h; cases h
            | true =>
              rw [hEqB] at h
              simp only [↓reduceIte] at h
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have hb : b₁ = b₂ := eq_of_abtEq hEqB
              subst hb
              exact .trans (checkConvDag_sound A E U dag fuel lIdx hL)
                           (checkConvDag_sound A E U dag fuel rIdx hR)
      | congKids op childStepIdxs =>
        dsimp only at h
        cases hK : checkConvKids (checkConvDag A E U dag fuel) op.valence childStepIdxs with
        | none => rw [hK] at h; cases h
        | some pk =>
          rcases pk with ⟨ks₁, ks₂⟩
          rw [hK] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          exact .congNode op
            (checkConvKids_sound E U (checkConvDag A E U dag fuel)
              (fun i l r hi => checkConvDag_sound A E U dag fuel i hi)
              op.valence childStepIdxs hK)
      | betaCut pol prodH tyH consBodyH =>
        dsimp only at h
        cases hP : arenaGet? A prodH with
        | none => rw [hP] at h; cases h
        | some prod =>
          rw [hP] at h
          cases hT : arenaGet? A tyH with
          | none => rw [hT] at h; cases h
          | some ty =>
            rw [hT] at h
            cases hC : arenaGet? A consBodyH with
            | none => rw [hC] at h; cases h
            | some consBody =>
              rw [hC] at h
              dsimp only at h
              split at h
              · rename_i hAllowed
                injection h with hp; injection hp with h1 h2; subst h1; subst h2
                rw [substAtPackedWord_eq_substAt]
                exact .betaCut pol prod ty consBody hAllowed
              · cases h
      | deltaUnfold sym =>
        dsimp only at h
        cases hDef : E sym.id with
        | none => rw [hDef] at h; cases h
        | some entry =>
          rcases entry with ⟨body, envSealed⟩
          rw [hDef] at h
          dsimp only at h
          cases hAllow : (if envSealed then U sym.id else true) with
          | false => simp [hAllow] at h
          | true =>
            simp only [hAllow, ↓reduceIte] at h
            injection h with hp; injection hp with h1 h2; subst h1; subst h2
            exact .deltaUnfold sym body envSealed hDef hAllow
      | prim64Bin op w₁ w₂ =>
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        exact .prim64Bin op w₁ w₂

/-- **Anti-Spoofing Witness (`deltaUnfold_ignores_callsite_seal_spoof`):**
Even when a forged call-site AST node sets `sym.isSealed := false`, if `GlobalEnv` marks symbol
`sym.id` as sealed (`E sym.id = some (body, true)`) and `U sym.id = false`, `checkConvDag`
unconditionally refuses the unfolding (`none`). -/
theorem deltaUnfold_ignores_callsite_seal_spoof (A : CamArena) (symId : Nat) (body : ABT)
    (fuel : Nat) :
    let spoofedSym : SymRef := { id := symId, isSealed := false, mode := .M0 }
    let E : GlobalEnv := fun q => if q == symId then some (body, true) else none
    let U : UnfoldSet := fun _ => false
    checkConvDag A E U [.deltaUnfold spoofedSym] (fuel + 1) 0 = none := by
  simp [checkConvDag, checkConvStep, nthStep?]

/-- **Non-Degenerate Closed Witness for `ConvRelKids` (`convRelKids_cong_prim64_witness`):**
Exhibits a concrete `.prim64Bin` (`2 + 3 ↝ 5`) step inside a `ScopedKids [0]` spine (NOT bare `.refl`). -/
theorem convRelKids_cong_prim64_witness :
    ConvRelKids (fun _ => none) (fun _ => false)
      (.cons 0
        (.node (.Prim64 (.bin .add))
          (.cons 0 (.node (.Prim64 (.lit 2)) .nil)
            (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil)))
        .nil)
      (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil) :=
  .cons 0 (.prim64Bin .add 2 3) .nil

/-- **Non-Degenerate Closed Witness for `ConvRel` (`convRel_cong_prim64_witness`):**
Lifts `2 + 3 ↝ 5` under `.congNode (.Shift .downPos)` (NOT bare `.refl`). -/
theorem convRel_cong_prim64_witness :
    ConvRel (fun _ => none) (fun _ => false)
      (.node (.Shift .downPos)
        (.cons 0
          (.node (.Prim64 (.bin .add))
            (.cons 0 (.node (.Prim64 (.lit 2)) .nil)
              (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil)))
          .nil))
      (.node (.Shift .downPos)
        (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil)) :=
  .congNode (.Shift .downPos) convRelKids_cong_prim64_witness

/-- **Congruence Witness (`congKids_under_shift_witness`):**
Demonstrates `.congKids` lifting a `prim64Bin` reduction (`2 + 3 = 5`) inside `ABT.node (.Shift .downPos)`. -/
theorem congKids_under_shift_witness (E : GlobalEnv) (U : UnfoldSet) :
    let A := singletonCamArena (.bvar 0)
    let dag : List ConvStep :=
      [ .prim64Bin .add 2 3,
        .congKids (.Shift .downPos) [0] ]
    checkConvDag A E U dag 2 1 =
      some (.node (.Shift .downPos)
              (.cons 0 (.node (.Prim64 (.bin .add))
                (.cons 0 (.node (.Prim64 (.lit 2)) .nil)
                  (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))) .nil),
            .node (.Shift .downPos)
              (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil)) := by
  rfl

private theorem checkConvKids_mono (f₁ f₂ : Nat → Option (ABT × ABT))
    (ih : ∀ idx p, f₁ idx = some p → f₂ idx = some p) :
    (ks : List Nat) → (idxs : List Nat) → {p : ScopedKids ks × ScopedKids ks} →
    checkConvKids f₁ ks idxs = some p →
    checkConvKids f₂ ks idxs = some p
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: ks, stepIdx :: restIdxs, _, h => by
    unfold checkConvKids at h ⊢
    cases hH : f₁ stepIdx with
    | none => rw [hH] at h; cases h
    | some pH =>
      rw [hH] at h
      cases hT : checkConvKids f₁ ks restIdxs with
      | none => rw [hT] at h; cases h
      | some pT =>
        rw [hT] at h
        rw [ih stepIdx pH hH, checkConvKids_mono f₁ f₂ ih ks restIdxs hT]
        exact h

/-- Budget monotonicity for `checkConvDag`: raising fuel never invalidates a verified DAG node. -/
theorem checkConvDag_mono_budget (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : List ConvStep) :
    (b₁ b₂ : Nat) → (hLe : b₁ ≤ b₂) → (idx : Nat) → {p : ABT × ABT} →
    checkConvDag A E U dag b₁ idx = some p →
    checkConvDag A E U dag b₂ idx = some p
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, hLe, _, _, _ => absurd hLe (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hLe, idx, _, h => by
    have hSubLe : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hLe
    unfold checkConvDag at h ⊢
    cases hLookup : nthStep? dag idx with
    | none => rw [hLookup] at h; cases h
    | some step =>
      rw [hLookup] at h
      dsimp only [checkConvStep] at h ⊢
      cases step with
      | refl _ | betaCut _ _ _ _ | deltaUnfold _ | prim64Bin _ _ _ => exact h
      | symm subIdx =>
        dsimp only at h ⊢
        cases hSub : checkConvDag A E U dag f₁ subIdx with
        | none => rw [hSub] at h; cases h
        | some q =>
          rw [hSub] at h
          rw [checkConvDag_mono_budget A E U dag f₁ f₂ hSubLe subIdx hSub]
          exact h
      | trans lIdx rIdx =>
        dsimp only at h ⊢
        cases hL : checkConvDag A E U dag f₁ lIdx with
        | none => rw [hL] at h; cases h
        | some qL =>
          rw [hL] at h
          cases hR : checkConvDag A E U dag f₁ rIdx with
          | none => rw [hR] at h; cases h
          | some qR =>
            rw [hR] at h
            rw [checkConvDag_mono_budget A E U dag f₁ f₂ hSubLe lIdx hL,
                checkConvDag_mono_budget A E U dag f₁ f₂ hSubLe rIdx hR]
            exact h
      | congKids op childStepIdxs =>
        dsimp only at h ⊢
        cases hK : checkConvKids (checkConvDag A E U dag f₁) op.valence childStepIdxs with
        | none => rw [hK] at h; cases h
        | some qK =>
          rw [hK] at h
          rw [checkConvKids_mono (checkConvDag A E U dag f₁) (checkConvDag A E U dag f₂)
                (fun i q hi => checkConvDag_mono_budget A E U dag f₁ f₂ hSubLe i hi)
                op.valence childStepIdxs hK]
          exact h

namespace ConvMemo

/-- Each completed entry records the least sufficient fuel and both endpoints. -/
private abbrev Cache := Array (Option (Nat × ABT × ABT))
private abbrev ReadNode := Nat → Cache → Option (Cache × Nat × ABT × ABT)

/-- Siblings share a memo table but may each spend the full remaining fuel. -/
private def kids (get : ReadNode) :
    (ks : List Nat) → List Nat → Cache → Option (Cache × Nat × ScopedKids ks × ScopedKids ks)
  | [], [], m => some (m, 0, .nil, .nil)
  | k :: ks, i :: ids, m =>
    match get i m with
    | none => none
    | some (m₁, h₁, a, b) =>
      match kids get ks ids m₁ with
      | none => none
      | some (m₂, h₂, u, v) => some (m₂, max h₁ h₂, .cons k a u, .cons k b v)
  | _, _, _ => none

/-- A step returns the maximum height of its children. The caller adds the
current level once. Leaf computations use the same evaluator as the specification. -/
private def step (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) (get : ReadNode) :
    ConvStep → Cache → Option (Cache × Nat × ABT × ABT)
  | .symm i, m =>
    match get i m with
    | none => none
    | some (m', h, a, b) => some (m', h, b, a)
  | .trans i j, m =>
    match get i m with
    | none => none
    | some (m₁, h₁, a, b) =>
      match get j m₁ with
      | none => none
      | some (m₂, h₂, b', c) => if b == b' then some (m₂, max h₁ h₂, a, c) else none
  | .congKids op ids, m =>
    match kids get op.valence ids m with
    | none => none
    | some (m', h, u, v) => some (m', h, .node op u, .node op v)
  | leaf, m => (checkConvStep A E U (fun _ => none) leaf).map fun p => (m, 0, p)

private def fill (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : Array ConvStep) (get : ReadNode) (i : Nat) (m : Cache) :
    Option (Cache × Nat × ABT × ABT) :=
  match dag[i]? with
  | none => none
  | some s =>
    match step A E U get s m with
    | none => none
    | some (m', h, p) =>
      let e := (h + 1, p)
      some (m'.setIfInBounds i (some e), e)

/-- Only reachable steps are checked. Forward edges are allowed. A cycle
cannot publish an entry and its first failing child ends the traversal. -/
private def visit (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : Array ConvStep) : Nat → ReadNode
  | 0, _, _ => none
  | f + 1, i, m =>
    match m[i]? with
    | some (some e) => if e.1 ≤ f + 1 then some (m, e) else none
    | _ => fill A E U dag (visit A E U dag f) i m

private abbrev Check := Nat → Nat → Option (ABT × ABT)

private def Profile (check : Check) (i : Nat) (e : Nat × ABT × ABT) : Prop :=
  ∀ f, check f i = if e.1 ≤ f then some e.2 else none

/-- Failure agrees at the requested budget. Success also identifies the
entire fuel response, including smaller budgets on later, deeper paths. -/
private def Spec {α : Type} (check : Check) (fuel : Nat) (query : Nat → Option α) :
    Option (Cache × Nat × α) → Prop
  | none => query fuel = none
  | some (m, h, p) => DagMemo.Valid (Profile check) m ∧ h ≤ fuel ∧
      ∀ f, query f = if h ≤ f then some p else none

private theorem kids_spec (check : Check) (fuel : Nat) (get : ReadNode)
    (ih : ∀ i m, DagMemo.Valid (Profile check) m →
      Spec check fuel (fun f => check f i) (get i m))
    (ks ids : List Nat) (m : Cache) (ok : DagMemo.Valid (Profile check) m) :
    Spec check fuel (fun f => checkConvKids (check f) ks ids) (kids get ks ids m) := by
  induction ks generalizing ids m with
  | nil =>
    cases ids with
    | nil => exact ⟨ok, Nat.zero_le _, fun f => (ite_eq_left (Nat.zero_le f)).symm⟩
    | cons => rfl
  | cons k ks tail =>
    cases ids with
    | nil => rfl
    | cons i ids =>
      rw [kids]
      have left := ih i m ok
      cases l : get i m with
      | none =>
        rw [l] at left
        change check fuel i = none at left
        change checkConvKids (check fuel) (k :: ks) (i :: ids) = none
        simp only [checkConvKids, left]
      | some x =>
        obtain ⟨m₁, h₁, a, b⟩ := x
        rw [l] at left
        obtain ⟨ok₁, le₁, eq₁⟩ := left
        have right := tail ids m₁ ok₁
        dsimp only
        cases r : kids get ks ids m₁ with
        | none =>
          rw [r] at right
          change checkConvKids (check fuel) ks ids = none at right
          change checkConvKids (check fuel) (k :: ks) (i :: ids) = none
          simp only [checkConvKids, eq₁ fuel, le₁, ↓reduceIte, right]
        | some y =>
          obtain ⟨m₂, h₂, u, v⟩ := y
          rw [r] at right
          obtain ⟨ok₂, le₂, eq₂⟩ := right
          refine ⟨ok₂, Nat.max_le.mpr ⟨le₁, le₂⟩, ?_⟩
          intro f
          by_cases lh : h₁ ≤ f <;> by_cases rh : h₂ ≤ f <;>
            simp only [checkConvKids, eq₁ f, eq₂ f, Nat.max_le, lh, rh, true_and, false_and, ↓reduceIte]

private theorem leaf_spec (check : Check) (fuel : Nat) (m : Cache)
    (ok : DagMemo.Valid (Profile check) m) (v : Option (ABT × ABT)) :
    Spec check fuel (fun _ => v) (v.map fun p => (m, 0, p)) := by
  cases v with
  | none => rfl
  | some p => exact ⟨ok, Nat.zero_le _, fun f => (ite_eq_left (Nat.zero_le f)).symm⟩

private theorem step_spec (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (check : Check) (fuel : Nat) (get : ReadNode)
    (ih : ∀ i m, DagMemo.Valid (Profile check) m →
      Spec check fuel (fun f => check f i) (get i m))
    (s : ConvStep) (m : Cache) (ok : DagMemo.Valid (Profile check) m) :
    Spec check fuel (fun f => checkConvStep A E U (check f) s) (step A E U get s m) := by
  cases s with
  | refl i => exact leaf_spec check fuel m ok (checkConvStep A E U (fun _ => none) (.refl i))
  | betaCut pol a b c =>
    exact leaf_spec check fuel m ok (checkConvStep A E U (fun _ => none) (.betaCut pol a b c))
  | deltaUnfold s =>
    exact leaf_spec check fuel m ok (checkConvStep A E U (fun _ => none) (.deltaUnfold s))
  | prim64Bin op x y =>
    exact leaf_spec check fuel m ok (checkConvStep A E U (fun _ => none) (.prim64Bin op x y))
  | symm i =>
    rw [step]
    have sub := ih i m ok
    cases l : get i m with
    | none =>
      rw [l] at sub
      change check fuel i = none at sub
      simp only [Spec, checkConvStep, sub]
    | some x =>
      obtain ⟨m', h, a, b⟩ := x
      rw [l] at sub
      obtain ⟨ok', le, eq⟩ := sub
      refine ⟨ok', le, ?_⟩
      intro f
      by_cases enough : h ≤ f <;> simp only [checkConvStep, eq f, enough, ↓reduceIte]
  | trans i j =>
    rw [step]
    have left := ih i m ok
    cases l : get i m with
    | none =>
      rw [l] at left
      change check fuel i = none at left
      simp only [Spec, checkConvStep, left]
    | some x =>
      obtain ⟨m₁, h₁, a, b⟩ := x
      rw [l] at left
      obtain ⟨ok₁, le₁, eq₁⟩ := left
      have right := ih j m₁ ok₁
      dsimp only
      cases r : get j m₁ with
      | none =>
        rw [r] at right
        change check fuel j = none at right
        simp only [Spec, checkConvStep, eq₁ fuel, le₁, ↓reduceIte, right]
      | some y =>
        obtain ⟨m₂, h₂, b', c⟩ := y
        rw [r] at right
        obtain ⟨ok₂, le₂, eq₂⟩ := right
        dsimp only
        split
        · rename_i same
          refine ⟨ok₂, Nat.max_le.mpr ⟨le₁, le₂⟩, ?_⟩
          intro f
          by_cases lh : h₁ ≤ f <;> by_cases rh : h₂ ≤ f <;>
            simp only [checkConvStep, eq₁ f, eq₂ f, Nat.max_le, lh, rh, true_and, false_and,
              ite_eq_left same, ↓reduceIte]
        · rename_i diff
          simp only [Spec, checkConvStep, eq₁ fuel, eq₂ fuel, le₁, le₂, ite_eq_right diff, ↓reduceIte]
  | congKids op ids =>
    rw [step]
    have sub := kids_spec check fuel get ih op.valence ids m ok
    cases k : kids get op.valence ids m with
    | none =>
      rw [k] at sub
      change checkConvKids (check fuel) op.valence ids = none at sub
      simp only [Spec, checkConvStep, sub]
    | some x =>
      obtain ⟨m', h, u, v⟩ := x
      rw [k] at sub
      obtain ⟨ok', le, eq⟩ := sub
      refine ⟨ok', le, ?_⟩
      intro f
      by_cases enough : h ≤ f <;> simp only [checkConvStep, eq f, enough, ↓reduceIte]

variable (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) (dag : List ConvStep)

private theorem fill_spec (fuel : Nat) (get : ReadNode)
    (ih : ∀ i m, DagMemo.Valid (Profile (checkConvDag A E U dag)) m →
      Spec (checkConvDag A E U dag) fuel (fun f => checkConvDag A E U dag f i) (get i m))
    (i : Nat) (m : Cache) (ok : DagMemo.Valid (Profile (checkConvDag A E U dag)) m) :
    Spec (checkConvDag A E U dag) (fuel + 1) (fun f => checkConvDag A E U dag f i)
      (fill A E U dag.toArray get i m) := by
  rw [fill, getElem?_toArray_eq_nthStep?]
  cases lookup : nthStep? dag i with
  | none => simp only [Spec, checkConvDag, lookup]
  | some s =>
    have sub := step_spec A E U (checkConvDag A E U dag) fuel get ih s m ok
    dsimp only
    cases result : step A E U get s m with
    | none =>
      rw [result] at sub
      change checkConvStep A E U (checkConvDag A E U dag fuel) s = none at sub
      simp only [Spec, checkConvDag, lookup, sub]
    | some x =>
      obtain ⟨m', h, p⟩ := x
      rw [result] at sub
      obtain ⟨ok', le, eq⟩ := sub
      have row : Profile (checkConvDag A E U dag) i (h + 1, p) := by
        intro f
        cases f with
        | zero => exact (ite_eq_right (Nat.not_succ_le_zero h)).symm
        | succ f =>
          rw [checkConvDag, lookup]
          simpa only [Nat.succ_le_succ_iff] using eq f
      exact ⟨ok'.write row, Nat.succ_le_succ le, row⟩

private theorem visit_spec (fuel i : Nat) (m : Cache)
    (ok : DagMemo.Valid (Profile (checkConvDag A E U dag)) m) :
    Spec (checkConvDag A E U dag) fuel (fun f => checkConvDag A E U dag f i)
      (visit A E U dag.toArray fuel i m) := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih =>
    rw [visit]
    cases hit : m[i]? with
    | none => exact fill_spec A E U dag f _ ih i m ok
    | some slot =>
      cases slot with
      | none => exact fill_spec A E U dag f _ ih i m ok
      | some e =>
        obtain ⟨h, p⟩ := e
        have row := ok i _ hit
        dsimp only
        split
        · exact ⟨ok, ‹h ≤ f + 1›, row⟩
        · exact (row (f + 1)).trans (ite_eq_right ‹¬ h ≤ f + 1›)

end ConvMemo

/-- Index the certificate once and allocate a fresh cache per query. -/
def checkConvDagMemo (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : List ConvStep) : Nat → Nat → Option (ABT × ABT)
  | 0, _ => none
  | f + 1, i =>
    let steps := dag.toArray
    (ConvMemo.visit A E U steps (f + 1) i (Array.replicate steps.size none)).map fun x => x.2.2

@[csimp] theorem checkConvDag_csimp : checkConvDag = checkConvDagMemo := by
  funext A E U dag fuel i
  cases fuel with
  | zero => rfl
  | succ f =>
    have h := ConvMemo.visit_spec A E U dag (f + 1) i _ (DagMemo.Valid.empty _ dag.toArray.size)
    dsimp only [checkConvDagMemo]
    cases hit : ConvMemo.visit A E U dag.toArray (f + 1) i
        (Array.replicate dag.toArray.size none) with
    | none =>
      rw [hit] at h
      exact h
    | some x =>
      obtain ⟨m, depth, endpoints⟩ := x
      rw [hit] at h
      obtain ⟨_, le, row⟩ := h
      exact (row (f + 1)).trans (ite_eq_left le)

@[expose] def runConvJudge (E : GlobalEnv) (U : UnfoldSet)
    (_ : ExecModel) (budget : Nat) (claim : ABT × ABT) (cert : CamArena × List ConvStep × Nat) :
    JudgeVerdict Unit :=
  match checkConvDag cert.1 E U cert.2.1 budget cert.2.2 with
  | some p => if p.1 == claim.1 && p.2 == claim.2 then .ok else .refused ()
  | none => .refused ()

/-- Complete `JudgeSpec` instance for arena-backed `ConvDag` conversion certificates. -/
@[expose] def convDagJudgeSpec (E : GlobalEnv) (U : UnfoldSet) :
    JudgeSpec (ABT × ABT) (CamArena × List ConvStep × Nat) Unit where
  check := runConvJudge E U
  Meaning := fun (lhs, rhs) => ConvRel E U lhs rhs
  sound := by
    intro _ b ⟨cL, cR⟩ ⟨A, dag, root⟩ hOk
    unfold runConvJudge at hOk
    cases hChk : checkConvDag A E U dag b root with
    | none => rw [hChk] at hOk; cases hOk
    | some p =>
      rcases p with ⟨pL, pR⟩
      rw [hChk] at hOk
      dsimp only at hOk
      cases hEq : (pL == cL && pR == cR) with
      | false => rw [hEq] at hOk; cases hOk
      | true =>
        simp only [Bool.and_eq_true] at hEq
        rw [← eq_of_abtEq hEq.1, ← eq_of_abtEq hEq.2]
        exact checkConvDag_sound A E U dag b root hChk
  mono_budget := by
    intro m b₁ b₂ claim ⟨A, dag, root⟩ hLe hOk
    unfold runConvJudge at hOk ⊢
    cases hChk : checkConvDag A E U dag b₁ root with
    | none => rw [hChk] at hOk; cases hOk
    | some p =>
      rw [hChk] at hOk
      rw [checkConvDag_mono_budget A E U dag b₁ b₂ hLe root hChk]
      exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    let t0 : ABT := .bvar 0
    let t1 : ABT := .bvar 1
    let A0 : CamArena := singletonCamArena t0
    refine ⟨(t0, t0), (t0, t1), (A0, [.refl 0], 0), ?_, ?_, ?_⟩
    · intro hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only [t0, t1] at h2
      cases h2
    · exact ⟨.kernelOnly, 1, rfl⟩
    · intro m b
      cases b with
      | zero =>
        intro hOk
        change JudgeVerdict.refused () = JudgeVerdict.ok at hOk
        cases hOk
      | succ f =>
        intro hOk
        change JudgeVerdict.refused () = JudgeVerdict.ok at hOk
        cases hOk
  inhabited_good :=
    ⟨.kernelOnly, 1, (.bvar 0, .bvar 0), (singletonCamArena (.bvar 0), [.refl 0], 0), rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 0, (.bvar 0, .bvar 1), (singletonCamArena (.bvar 0), [], 0), (), rfl⟩

end Aurora.Core.Judge

end
