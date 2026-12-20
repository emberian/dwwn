module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.PresSquares

/-!
# `Aurora.Core.JudgeSpec` — Complete `JudgeSpec` Registry, Arena `ConvDag` + Congruence, & Semantic `DerivDag`

Mechanizes search-free conversion DAGs, schematic derivation DAGs, and reflective trust accounting
with **zero** opaque host `Prop` closures:

1. **Execution Trust Lattice (`ExecModel`) & Complete `JudgeSpec`**:
   Every `JudgeSpec` bundles `sound`, `mono_budget`, `mono_trust`, `bindsClaim` (refuting
   claim-ignoring certificates), `inhabited_good` (non-empty fragment), and `planted_bad`
   (live refusal path).

2. **Environment-Owned Sealing (`GlobalEnv`) & Arena-Backed `ConvDag` With Congruence**:
   - `GlobalEnv := Nat → Option (ABT × Bool)` owns `isSealed` in `.2`, **never** trusting call-site
     `sym.isSealed` on AST nodes (`deltaUnfold_ignores_callsite_seal_spoof`);
   - `ConvStep` indexes terms over `Aurora.Proof.PresSquares.CamArena` handles `Nat` AND includes
     `.congKids (op : KernelOp) (childSteps : List Nat)` supporting full congruence under `ABT.node`
     across all 15 `KernelOp`s (`checkConvDag_sound`, `checkConvDag_mono_budget`, `convDagJudgeSpec`).

3. **Semantically Grounded `DerivDag` (`SoundRules`, `checkDerivDag_sound`, `lob_cost_necessary`)**:
   - `checkDerivDag_sound` is parameterized over an arbitrary ground semantic truth predicate
     `Sem : GroundTerm → Prop` and a rule-soundness hypothesis `SoundRules Sem rules maxTrust`,
     proving genuine semantic truth `Sem concl` (not mere syntactic derivability);
   - Preserves the reflective Löb sharpness witness `lob_cost_necessary`.
-/

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 1. Execution Trust Lattice (`ExecModel`) & Complete `JudgeSpec` Contract -/

/-- Four-tier execution trust ceiling for certificate checkers (`kernelOnly ⊑ compiledExtractor ⊑ externalFFI ⊑ unverifiedHint`). -/
inductive ExecModel where
  | kernelOnly
  | compiledExtractor
  | externalFFI
  | unverifiedHint
  deriving DecidableEq, Repr, Inhabited

namespace ExecModel

@[expose] def rank : ExecModel → Nat
  | .kernelOnly        => 0
  | .compiledExtractor => 1
  | .externalFFI       => 2
  | .unverifiedHint    => 3

@[expose] def le (a b : ExecModel) : Bool :=
  decide (a.rank ≤ b.rank)

theorem le_refl (m : ExecModel) : m.le m = true := by
  cases m <;> rfl

theorem le_trans {a b c : ExecModel} : a.le b = true → b.le c = true → a.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

end ExecModel

/-- Explicit acceptance or diagnostic refusal verdict of a registered judge. -/
inductive JudgeVerdict (Err : Type) where
  | ok
  | refused (err : Err)
  deriving DecidableEq, Repr

/-- Complete anti-cosplay certificate judge specification (`JudgeSpec`):
bundles soundness, budget/trust monotonicity, claim binding, inhabitedness, and planted refusal. -/
structure JudgeSpec (Claim Cert Err : Type) where
  check          : ExecModel → Nat → Claim → Cert → JudgeVerdict Err
  Meaning        : Claim → Prop
  sound          : ∀ m b c cert, check m b c cert = .ok → Meaning c
  mono_budget    : ∀ m b₁ b₂ c cert, b₁ ≤ b₂ → check m b₁ c cert = .ok → check m b₂ c cert = .ok
  mono_trust     : ∀ m₁ m₂ b c cert, m₁.le m₂ = true → check m₁ b c cert = .ok → check m₂ b c cert = .ok
  bindsClaim     : ∃ c₁ c₂ cert, c₁ ≠ c₂ ∧
                     (∃ m b, check m b c₁ cert = .ok) ∧
                     (∀ m b, check m b c₂ cert ≠ .ok)
  inhabited_good : ∃ m b c cert, check m b c cert = .ok
  planted_bad    : ∃ m b c cert err, check m b c cert = .refused err

/-! ## 2. Environment-Owned Sealing & Arena-Backed `ConvDag` With Full `KernelOp` Congruence -/

/-- Environment-owned global definition table: `.1` is the body `ABT` and `.2` is the authoritative
`isSealed : Bool` flag. Call-site `sym.isSealed` bits are NEVER trusted. -/
abbrev GlobalEnv := Nat → Option (ABT × Bool)

/-- Safe handle lookup into a `CamArena` without bounds panics. -/
@[expose] def arenaGet? (A : CamArena) (h : Nat) : Option ABT :=
  if hl : h < A.size then some (A.nodeAt ⟨h, hl⟩) else none

/-- Construct a 1-node `CamArena` holding a single `ABT` at handle `0`. -/
@[expose] def singletonCamArena (t : ABT) : CamArena where
  size       := 1
  nodeAt     := fun _ => t
  noDupNodes := fun i j _ => Fin.ext (by omega)

mutual
  /-- Declarative controlled-unfolding $\beta\delta\iota$ conversion relation on `ABT`, with
  authoritative environment-owned sealing and full congruence under all 15 `KernelOp`s. -/
  inductive ConvRel (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
    | refl (t : ABT) : ConvRel E U t t
    | symm {a b : ABT} : ConvRel E U a b → ConvRel E U b a
    | trans {a b c : ABT} : ConvRel E U a b → ConvRel E U b c → ConvRel E U a c
    | congNode (op : KernelOp) {ks₁ ks₂ : ScopedKids op.valence}
        (hKids : ConvRelKids E U ks₁ ks₂) :
        ConvRel E U (.node op ks₁) (.node op ks₂)
    | betaCut (pol : SysDPolarity) (prod ty consBody : ABT) :
        ConvRel E U (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil))))
                    (substAt 0 prod consBody)
    | deltaUnfold (sym : SymRef) (body : ABT) (envSealed : Bool)
        (hDef : E sym.id = some (body, envSealed))
        (hAllowed : (if envSealed then U sym.id else true) = true) :
        ConvRel E U (.node (.Const sym) .nil) body
    | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
        ConvRel E U
          (.node (.Prim64 (.bin op))
            (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
              (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil)))
          (.node (.Prim64 (.lit (op.eval w₁ w₂))) .nil)

  /-- Pointwise congruence relation on `ScopedKids` spines. -/
  inductive ConvRelKids (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop where
    | nil : ConvRelKids E U .nil .nil
    | cons (k : Nat) {ks : List Nat} {b₁ b₂ : ABT} {r₁ r₂ : ScopedKids ks}
        (hHead : ConvRel E U b₁ b₂)
        (hTail : ConvRelKids E U r₁ r₂) :
        ConvRelKids E U (.cons k b₁ r₁) (.cons k b₂ r₂)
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

/-- Total list lookup without bounds panics. -/
@[expose] def nthStep? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nthStep? xs i

/-- Structurally recursive child-spine checker for `.congKids` across arbitrary `KernelOp` valences. -/
@[expose] def checkConvKids (checkOne : Nat → Option (ABT × ABT)) :
    (ks : List Nat) → List Nat → Option (ScopedKids ks × ScopedKids ks)
  | [], [] => some (.nil, .nil)
  | k :: ks, stepIdx :: restIdxs =>
    match checkOne stepIdx, checkConvKids checkOne ks restIdxs with
    | some (b₁, b₂), some (r₁, r₂) => some (.cons k b₁ r₁, .cons k b₂ r₂)
    | _, _ => none
  | _, _ => none

/-- Search-free arena-backed DAG conversion checker (structurally recursive on `fuel : Nat`),
with authoritative environment-owned sealing and full `KernelOp` congruence. -/
@[expose] def checkConvDag (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (dag : List ConvStep) : Nat → Nat → Option (ABT × ABT)
  | 0, _ => none
  | fuel + 1, idx =>
    match nthStep? dag idx with
    | none => none
    | some step =>
      match step with
      | .refl nodeH =>
        match arenaGet? A nodeH with
        | some t => some (t, t)
        | none => none
      | .symm subIdx =>
        match checkConvDag A E U dag fuel subIdx with
        | none => none
        | some (a, b) => some (b, a)
      | .trans leftIdx rightIdx =>
        match checkConvDag A E U dag fuel leftIdx, checkConvDag A E U dag fuel rightIdx with
        | some (a, b₁), some (b₂, c) =>
          if b₁ == b₂ then some (a, c) else none
        | _, _ => none
      | .congKids op childStepIdxs =>
        match checkConvKids (checkConvDag A E U dag fuel) op.valence childStepIdxs with
        | some (ks₁, ks₂) => some (.node op ks₁, .node op ks₂)
        | none => none
      | .betaCut pol prodH tyH consBodyH =>
        match arenaGet? A prodH, arenaGet? A tyH, arenaGet? A consBodyH with
        | some prod, some ty, some consBody =>
          some (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil))),
                substAt 0 prod consBody)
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
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              exact .betaCut pol prod ty consBody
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
  simp [checkConvDag, nthStep?]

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

/-! ## 3. Finite First-Order Schematic `RuleSchema`, Semantic `SoundRules`, & `LobCost` Sharpness -/

/-- First-order schematic formula/judgment pattern with explicit metavariables `.mvar v`
(`0` host `Prop` closures, compilable directly to `L` / `ZkAurora`). -/
inductive SchemaTerm : Type where
  | mvar (v : Nat) : SchemaTerm
  | sym  (tag : Nat) (args : List SchemaTerm) : SchemaTerm
  deriving Repr, Inhabited

/-- Ground judgment term (`0` metavariables). -/
inductive GroundTerm : Type where
  | sym (tag : Nat) (args : List GroundTerm) : GroundTerm
  deriving Repr, Inhabited

mutual
  @[expose] def groundTermEq : GroundTerm → GroundTerm → Bool
    | .sym t₁ as₁, .sym t₂ as₂ => (t₁ == t₂) && groundTermListEq as₁ as₂

  @[expose] def groundTermListEq : List GroundTerm → List GroundTerm → Bool
    | [], [] => true
    | a :: as, b :: bs => groundTermEq a b && groundTermListEq as bs
    | _, _ => false
end

mutual
  theorem groundTermEq_refl : (g : GroundTerm) → groundTermEq g g = true
    | .sym t as => by
      simp [groundTermEq, groundTermListEq_refl as]

  theorem groundTermListEq_refl : (gs : List GroundTerm) → groundTermListEq gs gs = true
    | [] => rfl
    | g :: gs => by
      simp [groundTermListEq, groundTermEq_refl g, groundTermListEq_refl gs]
end

mutual
  theorem eq_of_groundTermEq : {a b : GroundTerm} → groundTermEq a b = true → a = b
    | .sym t₁ as₁, .sym t₂ as₂, h => by
      simp only [groundTermEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, eq_of_groundTermListEq h.2]

  theorem eq_of_groundTermListEq :
      {as bs : List GroundTerm} → groundTermListEq as bs = true → as = bs
    | [], [], _ => rfl
    | _ :: _, [], h => by cases h
    | [], _ :: _, h => by cases h
    | a :: as, b :: bs, h => by
      simp only [groundTermListEq, Bool.and_eq_true] at h
      rw [eq_of_groundTermEq h.1, eq_of_groundTermListEq h.2]
end

instance : BEq GroundTerm := ⟨groundTermEq⟩

instance : DecidableEq GroundTerm := fun a b =>
  if h : groundTermEq a b = true then
    isTrue (eq_of_groundTermEq h)
  else
    isFalse (fun hab => h (hab ▸ groundTermEq_refl a))

@[expose] def lookupBinding : List (Nat × GroundTerm) → Nat → Option GroundTerm
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else lookupBinding rest q

mutual
  /-- Instantiate all schematic metavariables in a `SchemaTerm` from an explicit finite table `σ`. -/
  @[expose] def instSchema (σ : List (Nat × GroundTerm)) : SchemaTerm → Option GroundTerm
    | .mvar v => lookupBinding σ v
    | .sym tag args =>
      match instSchemaList σ args with
      | some gArgs => some (.sym tag gArgs)
      | none => none

  @[expose] def instSchemaList (σ : List (Nat × GroundTerm)) : List SchemaTerm → Option (List GroundTerm)
    | [] => some []
    | s :: ss =>
      match instSchema σ s, instSchemaList σ ss with
      | some g, some gs => some (g :: gs)
      | _, _ => none
end

/-- Finite schematic inference rule entry:
- `minTrust`: minimum trust tier permitted to discharge this rule;
- `lobStepCost`: reflective Löb step cost (`≥ 1` for reflective `□P → P` rules, `0` for object rules);
- `premises` / `conclusion`: schematic `SchemaTerm` patterns. -/
structure RuleSchema where
  ruleId      : Nat
  minTrust    : ExecModel
  lobStepCost : Nat
  premises    : List SchemaTerm
  conclusion  : SchemaTerm
  deriving Repr

/-- One step in a finite replayable derivation DAG (`DerivDag`). -/
structure DerivStep where
  ruleIdx      : Nat
  bindings     : List (Nat × GroundTerm)
  premiseNodes : List Nat
  deriving Repr

/-- Semantic soundness hypothesis for a schematic rule set `rules` up to trust ceiling `maxTrust`:
every rule admitted within `maxTrust` preserves ground semantic truth `Sem : GroundTerm → Prop`
under every well-scoped metavariable instantiation `σ`. -/
@[expose] def SoundRules (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel) : Prop :=
  ∀ (ruleIdx : Nat) (rule : RuleSchema) (σ : List (Nat × GroundTerm))
    (premTerms : List GroundTerm) (concl : GroundTerm),
    nthStep? rules ruleIdx = some rule →
    rule.minTrust.le maxTrust = true →
    instSchemaList σ rule.premises = some premTerms →
    instSchema σ rule.conclusion = some concl →
    (∀ g, g ∈ premTerms → Sem g) →
    Sem concl

/-- Structurally recursive premise-node checker for `checkDerivDag`. -/
@[expose] def checkDerivPremises (checkOne : Nat → Option GroundTerm) :
    List Nat → Option (List GroundTerm)
  | [] => some []
  | nIdx :: rest =>
    match checkOne nIdx, checkDerivPremises checkOne rest with
    | some g, some gs => some (g :: gs)
    | _, _ => none

/-- Pure finite first-order DAG derivation checker (structurally recursive on `fuel : Nat`,
`0` host closures). -/
@[expose] def checkDerivDag (rules : List RuleSchema) (maxTrust : ExecModel)
    (dag : List DerivStep) : Nat → Nat → Nat → Option GroundTerm
  | 0, _, _ => none
  | fuel + 1, lobBudget, nodeIdx =>
    match nthStep? dag nodeIdx with
    | none => none
    | some st =>
      match nthStep? rules st.ruleIdx with
      | none => none
      | some rule =>
        if rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobBudget) then
          let lobRem := lobBudget - rule.lobStepCost
          match instSchemaList st.bindings rule.premises,
                instSchema st.bindings rule.conclusion,
                checkDerivPremises (checkDerivDag rules maxTrust dag fuel lobRem) st.premiseNodes with
          | some expectedPrems, some concl, some actualPrems =>
            if groundTermListEq actualPrems expectedPrems then
              some concl
            else
              none
          | _, _, _ => none
        else
          none

private theorem checkDerivPremises_sound (Sem : GroundTerm → Prop)
    (checkOne : Nat → Option GroundTerm)
    (ih : ∀ idx g, checkOne idx = some g → Sem g) :
    (nodes : List Nat) → {gs : List GroundTerm} →
    checkDerivPremises checkOne nodes = some gs →
    ∀ g, g ∈ gs → Sem g
  | [], _, h, _, hMem => by
    injection h with hNil; subst hNil; cases hMem
  | nIdx :: rest, _, h, q, hMem => by
    unfold checkDerivPremises at h
    cases hHead : checkOne nIdx with
    | none => rw [hHead] at h; cases h
    | some gHead =>
      rw [hHead] at h
      cases hTail : checkDerivPremises checkOne rest with
      | none => rw [hTail] at h; cases h
      | some gsTail =>
        rw [hTail] at h
        injection h with hCons; subst hCons
        cases List.mem_cons.mp hMem with
        | inl hEq =>
          subst hEq
          exact ih nIdx q hHead
        | inr hTl =>
          exact checkDerivPremises_sound Sem checkOne ih rest hTail q hTl

/-- **Semantic `DerivDag` Soundness (`checkDerivDag_sound`):**
Under any ground semantic interpretation `Sem : GroundTerm → Prop` validated by `SoundRules Sem rules maxTrust`,
every derivation DAG accepted by `checkDerivDag` establishes genuine **semantic truth** `Sem concl`
(not merely syntactic derivability in `rules`). -/
theorem checkDerivDag_sound (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (dag : List DerivStep) :
    (fuel lobBudget nodeIdx : Nat) → {concl : GroundTerm} →
    checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
    Sem concl
  | 0, _, _, _, h => by cases h
  | fuel + 1, lobBudget, nodeIdx, _, h => by
    unfold checkDerivDag at h
    cases hStep : nthStep? dag nodeIdx with
    | none => rw [hStep] at h; cases h
    | some st =>
      rw [hStep] at h
      dsimp only at h
      cases hRule : nthStep? rules st.ruleIdx with
      | none => rw [hRule] at h; cases h
      | some rule =>
        rw [hRule] at h
        dsimp only at h
        cases hGuard : (rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobBudget)) with
        | false => rw [hGuard] at h; cases h
        | true =>
          rw [hGuard] at h
          simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
          obtain ⟨hTr, _⟩ := hGuard
          cases hExp : instSchemaList st.bindings rule.premises with
          | none => rw [hExp] at h; cases h
          | some expectedPrems =>
            rw [hExp] at h
            cases hCon : instSchema st.bindings rule.conclusion with
            | none => rw [hCon] at h; cases h
            | some cOut =>
              rw [hCon] at h
              cases hAct : checkDerivPremises (checkDerivDag rules maxTrust dag fuel (lobBudget - rule.lobStepCost)) st.premiseNodes with
              | none => rw [hAct] at h; cases h
              | some actualPrems =>
                rw [hAct] at h
                dsimp only at h
                cases hMatch : groundTermListEq actualPrems expectedPrems with
                | false => rw [hMatch] at h; cases h
                | true =>
                  rw [hMatch] at h
                  simp only [↓reduceIte] at h
                  injection h with hc; subst hc
                  have hEqPrems : actualPrems = expectedPrems := eq_of_groundTermListEq hMatch
                  subst hEqPrems
                  exact hRules st.ruleIdx rule st.bindings actualPrems cOut hRule hTr hExp hCon
                    (checkDerivPremises_sound Sem
                      (checkDerivDag rules maxTrust dag fuel (lobBudget - rule.lobStepCost))
                      (fun idx g hG => checkDerivDag_sound Sem rules maxTrust hRules dag fuel (lobBudget - rule.lobStepCost) idx hG)
                      st.premiseNodes hAct)

/-- **Sharpness Witness (`lob_cost_necessary`):**
Consider a schematic reflective Löb elimination rule `□(?0) ⊢ ?0` (`lobStepCost := 1`) alongside an
axiom schema `⊢ □(A)` (`lobStepCost := 0`):
- At `lobBudget = 0`, `checkDerivDag` **refuses** the reflective step (`none`);
- At `lobBudget = 1`, `checkDerivDag` **accepts** the 1-step guarded reflection (`some A`). -/
theorem lob_cost_necessary :
    let boxTag := 10
    let atomA  := GroundTerm.sym 1 []
    let axBoxA : RuleSchema :=
      { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
        premises := [], conclusion := .sym boxTag [.sym 1 []] }
    let lobElim : RuleSchema :=
      { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
        premises := [.sym boxTag [.mvar 0]], conclusion := .mvar 0 }
    let rules := [axBoxA, lobElim]
    let dag : List DerivStep :=
      [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
        { ruleIdx := 1, bindings := [(0, atomA)], premiseNodes := [0] } ]
    checkDerivDag rules .kernelOnly dag 3 0 1 = none ∧
    checkDerivDag rules .kernelOnly dag 3 1 1 = some atomA :=
  ⟨rfl, rfl⟩

end Aurora.Core.Judge

end
