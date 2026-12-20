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

/-- Five-tier execution trust ceiling for certificate checkers
(`kernelOnly ⊑ leanKernel ⊑ compiledExtractor ⊑ externalFFI ⊑ unverifiedHint`). -/
inductive ExecModel where
  | kernelOnly
  | leanKernel
  | compiledExtractor
  | externalFFI
  | unverifiedHint
  deriving DecidableEq, Repr, Inhabited

namespace ExecModel

@[expose] def rank : ExecModel → Nat
  | .kernelOnly        => 0
  | .leanKernel        => 1
  | .compiledExtractor => 2
  | .externalFFI       => 3
  | .unverifiedHint    => 4

@[expose] def le (a b : ExecModel) : Bool :=
  decide (a.rank ≤ b.rank)

theorem le_refl (m : ExecModel) : m.le m = true := by
  cases m <;> rfl

theorem le_trans {a b c : ExecModel} : a.le b = true → b.le c = true → a.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

end ExecModel

/-- Trust preorder predicate `trustLe a b := a.le b` (`kernelOnly ⊑ leanKernel ⊑ ... ⊑ unverifiedHint`). -/
@[expose] def trustLe (a b : ExecModel) : Bool :=
  a.le b

theorem trustLe_refl (m : ExecModel) : trustLe m m = true :=
  ExecModel.le_refl m

theorem trustLe_trans {a b c : ExecModel} :
    trustLe a b = true → trustLe b c = true → trustLe a c = true :=
  ExecModel.le_trans

theorem trustLe_leanKernel_mono {m₁ m₂ : ExecModel}
    (h1 : trustLe .leanKernel m₁ = true) (h12 : trustLe m₁ m₂ = true) :
    trustLe .leanKernel m₂ = true :=
  trustLe_trans h1 h12

/-- Explicit acceptance or diagnostic refusal verdict of a registered judge. -/
inductive JudgeVerdict (Err : Type) where
  | ok
  | refused (err : Err)
  deriving DecidableEq, Repr

/-- Complete anti-cosplay certificate judge specification (`JudgeSpec`):
bundles soundness, budget/trust monotonicity, claim binding, inhabitedness, planted refusal,
and optional sound refutation clauses (`refutes` / `refuted`). -/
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
  refutes        : Err → Bool := fun _ => false
  refuted        : ∀ m b c cert err,
                     check m b c cert = .refused err → refutes err = true → ¬ Meaning c :=
                   by intro _ _ _ _ _ _ h; cases h

/-- **Anti-Cosplay Unregistrability (`trivial_unregistrable`):**
No rubber-stamp checker satisfying `∀ m b c cert, check m b c cert = .ok` can ever inhabit
`JudgeSpec`: `planted_bad` strictly refutes it. -/
theorem trivial_unregistrable {Claim Cert Err : Type}
    (J : JudgeSpec Claim Cert Err)
    (hTriv : ∀ m b c cert, J.check m b c cert = .ok) : False := by
  obtain ⟨m, b, c, cert, err, hRef⟩ := J.planted_bad
  rw [hTriv m b c cert] at hRef
  cases hRef

/-- Structure-preserving translation between two registered `JudgeSpec`s (`mapObj`, `mapCert`,
`mapClause`) transporting both acceptance soundness and live refusal clauses. -/
structure JudgeTranslation {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    (J₁ : JudgeSpec Claim₁ Cert₁ Err₁)
    (J₂ : JudgeSpec Claim₂ Cert₂ Err₂) where
  mapObj          : Claim₁ → Claim₂
  mapCert         : Cert₁ → Cert₂
  mapClause       : Err₁ → Err₂
  ok_sim          : ∀ m b c cert,
                      J₁.check m b c cert = .ok →
                      J₂.check m b (mapObj c) (mapCert cert) = .ok
  ref_sim         : ∀ m b c cert err,
                      J₁.check m b c cert = .refused err →
                      J₂.check m b (mapObj c) (mapCert cert) = .refused (mapClause err)
  meaning_reflect : ∀ c, J₂.Meaning (mapObj c) → J₁.Meaning c

namespace JudgeTranslation

@[expose] def id {Claim Cert Err : Type} (J : JudgeSpec Claim Cert Err) :
    JudgeTranslation J J where
  mapObj c := c
  mapCert cert := cert
  mapClause err := err
  ok_sim _ _ _ _ h := h
  ref_sim _ _ _ _ _ h := h
  meaning_reflect _ h := h

@[expose] def comp {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ Claim₃ Cert₃ Err₃ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁}
    {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    {J₃ : JudgeSpec Claim₃ Cert₃ Err₃}
    (T₁ : JudgeTranslation J₁ J₂) (T₂ : JudgeTranslation J₂ J₃) :
    JudgeTranslation J₁ J₃ where
  mapObj c := T₂.mapObj (T₁.mapObj c)
  mapCert cert := T₂.mapCert (T₁.mapCert cert)
  mapClause err := T₂.mapClause (T₁.mapClause err)
  ok_sim m b c cert h := T₂.ok_sim m b (T₁.mapObj c) (T₁.mapCert cert) (T₁.ok_sim m b c cert h)
  ref_sim m b c cert err h :=
    T₂.ref_sim m b (T₁.mapObj c) (T₁.mapCert cert) (T₁.mapClause err) (T₁.ref_sim m b c cert err h)
  meaning_reflect c h := T₁.meaning_reflect c (T₂.meaning_reflect (T₁.mapObj c) h)

/-- **Judge Translation Soundness (`JudgeTranslation.sound`):**
Every claim accepted by `J₁` translates into a semantically true claim in both `J₂` and `J₁`. -/
theorem sound {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁} {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    (T : JudgeTranslation J₁ J₂) (m : ExecModel) (b : Nat) (c : Claim₁) (cert : Cert₁)
    (hOk : J₁.check m b c cert = .ok) :
    J₂.Meaning (T.mapObj c) ∧ J₁.Meaning c := by
  have h2 := T.ok_sim m b c cert hOk
  have hm2 := J₂.sound m b (T.mapObj c) (T.mapCert cert) h2
  exact ⟨hm2, T.meaning_reflect c hm2⟩

/-- **Judge Translation Preserves Planted Refusal (`JudgeTranslation.preserves_planted_bad`):**
Transports `J₁.planted_bad` into a live refusal of `J₂` at `T.mapClause err`. -/
theorem preserves_planted_bad {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁} {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    (T : JudgeTranslation J₁ J₂) :
    ∃ m b c cert err,
      J₂.check m b (T.mapObj c) (T.mapCert cert) = .refused (T.mapClause err) := by
  obtain ⟨m, b, c, cert, err, hRef⟩ := J₁.planted_bad
  exact ⟨m, b, c, cert, err, T.ref_sim m b c cert err hRef⟩

end JudgeTranslation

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

/-- Helper constructor for a 64-bit literal `ABT` node. -/
@[expose] def mkPrimLit (w : UInt64) : ABT :=
  .node (.Prim64 (.lit w)) .nil

/-- Helper constructor for a binary 64-bit primitive `ABT` node. -/
@[expose] def mkPrimBin (op : BinPrim64) (a b : ABT) : ABT :=
  .node (.Prim64 (.bin op)) (.cons 0 a (.cons 0 b .nil))

mutual
  /-- Declarative controlled-unfolding $\beta\delta\iota$ conversion relation on `ABT`, with
  authoritative environment-owned sealing, full congruence under all 15 `KernelOp`s, and the
  commutative ring laws of `Prim64` (`UInt64`, $\mathbb{Z}/2^{64}\mathbb{Z}$). -/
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
    | prim64AddComm (a b : ABT) :
        ConvRel E U (mkPrimBin .add a b) (mkPrimBin .add b a)
    | prim64AddAssoc (a b c : ABT) :
        ConvRel E U (mkPrimBin .add (mkPrimBin .add a b) c)
                    (mkPrimBin .add a (mkPrimBin .add b c))
    | prim64AddZero (a : ABT) :
        ConvRel E U (mkPrimBin .add a (mkPrimLit 0)) a
    | prim64MulComm (a b : ABT) :
        ConvRel E U (mkPrimBin .mul a b) (mkPrimBin .mul b a)
    | prim64MulAssoc (a b c : ABT) :
        ConvRel E U (mkPrimBin .mul (mkPrimBin .mul a b) c)
                    (mkPrimBin .mul a (mkPrimBin .mul b c))
    | prim64MulOne (a : ABT) :
        ConvRel E U (mkPrimBin .mul a (mkPrimLit 1)) a
    | prim64MulZero (a : ABT) :
        ConvRel E U (mkPrimBin .mul a (mkPrimLit 0)) (mkPrimLit 0)
    | prim64LeftDistrib (a b c : ABT) :
        ConvRel E U (mkPrimBin .mul a (mkPrimBin .add b c))
                    (mkPrimBin .add (mkPrimBin .mul a b) (mkPrimBin .mul a c))
    | prim64SubAsAddNeg (a b : ABT) :
        ConvRel E U (mkPrimBin .sub a b)
                    (mkPrimBin .add a (mkPrimBin .mul (mkPrimLit (0 - 1)) b))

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
  deriving Inhabited

/-- Ground judgment term (`0` metavariables). -/
inductive GroundTerm : Type where
  | sym (tag : Nat) (args : List GroundTerm) : GroundTerm
  deriving Inhabited

mutual
  /-- Total structurally recursive `Std.Format` renderer for `SchemaTerm` (`structural recursion`). -/
  @[expose] def schemaTermToFormat : SchemaTerm → Std.Format
    | .mvar v => Std.Format.text s!"?{v}"
    | .sym tag args =>
      Std.Format.text s!"sym({tag}, [" ++ schemaTermListToFormat args ++ Std.Format.text "])"

  @[expose] def schemaTermListToFormat : List SchemaTerm → Std.Format
    | [] => Std.Format.nil
    | [s] => schemaTermToFormat s
    | s :: ss => schemaTermToFormat s ++ Std.Format.text ", " ++ schemaTermListToFormat ss
end

instance : Repr SchemaTerm where
  reprPrec s _ := schemaTermToFormat s

mutual
  /-- Total structurally recursive `Std.Format` renderer for `GroundTerm` (`structural recursion`). -/
  @[expose] def groundTermToFormat : GroundTerm → Std.Format
    | .sym tag args =>
      Std.Format.text s!"gsym({tag}, [" ++ groundTermListToFormat args ++ Std.Format.text "])"

  @[expose] def groundTermListToFormat : List GroundTerm → Std.Format
    | [] => Std.Format.nil
    | [g] => groundTermToFormat g
    | g :: gs => groundTermToFormat g ++ Std.Format.text ", " ++ groundTermListToFormat gs
end

instance : Repr GroundTerm where
  reprPrec g _ := groundTermToFormat g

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

/-! ## 4. Monotonicity, `.leanKernel` Rule Admission, Non-Degenerate `SoundRules` Witness, & `derivDagJudgeSpec` -/

private theorem checkDerivPremises_mono (f₁ f₂ : Nat → Option GroundTerm)
    (ih : ∀ idx g, f₁ idx = some g → f₂ idx = some g) :
    (nodes : List Nat) → {gs : List GroundTerm} →
    checkDerivPremises f₁ nodes = some gs →
    checkDerivPremises f₂ nodes = some gs
  | [], _, h => h
  | nIdx :: rest, _, h => by
    unfold checkDerivPremises at h ⊢
    cases hH : f₁ nIdx with
    | none => rw [hH] at h; cases h
    | some g =>
      rw [hH] at h
      cases hT : checkDerivPremises f₁ rest with
      | none => rw [hT] at h; cases h
      | some gs =>
        rw [hT] at h
        rw [ih nIdx g hH, checkDerivPremises_mono f₁ f₂ ih rest hT]
        exact h

/-- Budget & trust monotonicity for `checkDerivDag`: raising fuel, Löb budget, or trust ceiling
never invalidates an accepted derivation DAG. -/
theorem checkDerivDag_mono (rules : List RuleSchema) (dag : List DerivStep) :
    (m₁ m₂ : ExecModel) → (hM : m₁.le m₂ = true) →
    (f₁ f₂ : Nat) → (hF : f₁ ≤ f₂) →
    (l₁ l₂ : Nat) → (hL : l₁ ≤ l₂) →
    (idx : Nat) → {concl : GroundTerm} →
    checkDerivDag rules m₁ dag f₁ l₁ idx = some concl →
    checkDerivDag rules m₂ dag f₂ l₂ idx = some concl
  | _, _, _, 0, _, _, _, _, _, _, _, h => by cases h
  | _, _, _, _ + 1, 0, hF, _, _, _, _, _, _ => absurd hF (Nat.not_succ_le_zero _)
  | m₁, m₂, hM, f₁ + 1, f₂ + 1, hF, l₁, l₂, hL, idx, _, h => by
    have hSubF : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hF
    unfold checkDerivDag at h ⊢
    cases hStep : nthStep? dag idx with
    | none => rw [hStep] at h; cases h
    | some st =>
      rw [hStep] at h
      dsimp only at h ⊢
      cases hRule : nthStep? rules st.ruleIdx with
      | none => rw [hRule] at h; cases h
      | some rule =>
        rw [hRule] at h
        dsimp only at h ⊢
        cases hGuard : (rule.minTrust.le m₁ && decide (rule.lobStepCost ≤ l₁)) with
        | false => rw [hGuard] at h; cases h
        | true =>
          rw [hGuard] at h
          simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
          obtain ⟨hTr1, hLob1⟩ := hGuard
          have hTr2 : rule.minTrust.le m₂ = true := ExecModel.le_trans hTr1 hM
          have hLob2 : rule.lobStepCost ≤ l₂ := Nat.le_trans hLob1 hL
          have hGuard2 : (rule.minTrust.le m₂ && decide (rule.lobStepCost ≤ l₂)) = true := by
            simp [hTr2, hLob2]
          simp only [hGuard2, ↓reduceIte]
          cases hExp : instSchemaList st.bindings rule.premises with
          | none => rw [hExp] at h; cases h
          | some expectedPrems =>
            rw [hExp] at h
            cases hCon : instSchema st.bindings rule.conclusion with
            | none => rw [hCon] at h; cases h
            | some cOut =>
              rw [hCon] at h
              cases hAct : checkDerivPremises
                  (checkDerivDag rules m₁ dag f₁ (l₁ - rule.lobStepCost)) st.premiseNodes with
              | none => rw [hAct] at h; cases h
              | some actualPrems =>
                rw [hAct] at h
                have hSubL : l₁ - rule.lobStepCost ≤ l₂ - rule.lobStepCost :=
                  Nat.sub_le_sub_right hL rule.lobStepCost
                rw [checkDerivPremises_mono
                  (checkDerivDag rules m₁ dag f₁ (l₁ - rule.lobStepCost))
                  (checkDerivDag rules m₂ dag f₂ (l₂ - rule.lobStepCost))
                  (fun i g hi => checkDerivDag_mono rules dag m₁ m₂ hM f₁ f₂ hSubF
                    (l₁ - rule.lobStepCost) (l₂ - rule.lobStepCost) hSubL i hi)
                  st.premiseNodes hAct]
                exact h

/-- Register a proved host Lean schematic theorem into a `RuleSchema` tagged with
`ExecModel.leanKernel` (`lobStepCost := 0`). -/
@[expose] def admitLeanKernelTheorem (Sem : GroundTerm → Prop)
    (ruleId : Nat) (premises : List SchemaTerm) (conclusion : SchemaTerm)
    (_hHostTheorem :
      ∀ (σ : List (Nat × GroundTerm)) (premTerms : List GroundTerm) (concl : GroundTerm),
        instSchemaList σ premises = some premTerms →
        instSchema σ conclusion = some concl →
        (∀ g, g ∈ premTerms → Sem g) →
        Sem concl) : RuleSchema where
  ruleId      := ruleId
  minTrust    := .leanKernel
  lobStepCost := 0
  premises    := premises
  conclusion  := conclusion

/-- **`.leanKernel` Admission Soundness (`admitLeanKernelTheorem_soundRules`):**
Consing an admitted host Lean theorem onto a sound rule table preserves `SoundRules Sem` at any
trust ceiling `maxTrust` (inactive at `.kernelOnly`, active at `.leanKernel` and above via
`trustLe .leanKernel maxTrust`). -/
theorem admitLeanKernelTheorem_soundRules (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (ruleId : Nat) (premises : List SchemaTerm) (conclusion : SchemaTerm)
    (hHostTheorem :
      ∀ (σ : List (Nat × GroundTerm)) (premTerms : List GroundTerm) (concl : GroundTerm),
        instSchemaList σ premises = some premTerms →
        instSchema σ conclusion = some concl →
        (∀ g, g ∈ premTerms → Sem g) →
        Sem concl) :
    SoundRules Sem (admitLeanKernelTheorem Sem ruleId premises conclusion hHostTheorem :: rules)
      maxTrust := by
  intro rIdx rule σ premTerms concl hLookup hTr hPrems hConcl hSemPrems
  cases rIdx with
  | zero =>
    unfold nthStep? at hLookup
    injection hLookup with hEq
    subst hEq
    exact hHostTheorem σ premTerms concl hPrems hConcl hSemPrems
  | succ k =>
    exact hRules k rule σ premTerms concl hLookup hTr hPrems hConcl hSemPrems

/-- **`.leanKernel` Admission Trust Monotonicity (`admitLeanKernelTheorem_mono_trust`):**
Any derivation DAG verified using an admitted `.leanKernel` rule under `m₁` (with
`trustLe .leanKernel m₁ = true`) remains valid under every higher trust ceiling `m₂` with
`trustLe m₁ m₂ = true`. -/
theorem admitLeanKernelTheorem_mono_trust
    (rules : List RuleSchema) (dag : List DerivStep)
    (m₁ m₂ : ExecModel) (hLean : trustLe .leanKernel m₁ = true) (hLe : trustLe m₁ m₂ = true)
    (fuel lobBudget nodeIdx : Nat) {concl : GroundTerm}
    (hOk : checkDerivDag rules m₁ dag fuel lobBudget nodeIdx = some concl) :
    trustLe .leanKernel m₂ = true ∧
    checkDerivDag rules m₂ dag fuel lobBudget nodeIdx = some concl :=
  ⟨trustLe_leanKernel_mono hLean hLe,
   checkDerivDag_mono rules dag m₁ m₂ hLe fuel fuel (Nat.le_refl _) lobBudget lobBudget (Nat.le_refl _) nodeIdx hOk⟩

/-! ### Non-Degenerate Concrete `SoundRules` Witness (`eqGroundSem`, Transitivity Schema) & `derivDagJudgeSpec` -/

/-- Tag of the binary congruence judgment `eq(a, b)` in our concrete `SoundRules` witness. -/
@[expose] def eqJudgTag : Nat := 100

/-- Concrete ground value class (`tag % 4`) for a `GroundTerm`: distinct ground atoms (`1`, `5`, `9`)
share value class `1`, while atom `2` has distinct value class `2`. -/
@[expose] def groundTermClass : GroundTerm → Nat
  | .sym tag _ => tag % 4

/-- Non-trivial ground semantics `eqGroundSem : GroundTerm → Prop`:
holds on `eq(a, b)` iff `groundTermClass a = groundTermClass b`, and is `False` on unequal pairs
or malformed terms (NEVER `fun _ => True`). -/
@[expose] def eqGroundSem : GroundTerm → Prop
  | .sym tag [a, b] => tag = eqJudgTag ∧ groundTermClass a = groundTermClass b
  | _ => False

/-- Decidable refuter for `eqGroundSem`: returns `true` iff `g` is provably false in `eqGroundSem`. -/
@[expose] def refuteEqGroundSem : GroundTerm → Bool
  | .sym tag [a, b] => !(tag == eqJudgTag && groundTermClass a == groundTermClass b)
  | _ => true

theorem refuteEqGroundSem_sound (g : GroundTerm) (hRef : refuteEqGroundSem g = true) :
    ¬ eqGroundSem g := by
  cases g with
  | sym tag args =>
    cases args with
    | nil => intro h; cases h
    | cons a rest =>
      cases rest with
      | nil => intro h; cases h
      | cons b tail =>
        cases tail with
        | nil =>
          intro hSem
          rcases hSem with ⟨hTag, hCls⟩
          unfold refuteEqGroundSem at hRef
          simp [hTag, hCls] at hRef
        | cons _ _ => intro h; cases h

/-- Non-triviality witness: `eqGroundSem` separates equal-class pairs from unequal-class pairs. -/
theorem eqGroundSem_nontrivial :
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 5 []]) ∧
    ¬ eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 2 []]) :=
  ⟨⟨rfl, rfl⟩, fun h => by rcases h with ⟨_, hEq⟩; cases hEq⟩

/-- Schematic transitivity rule `[eq(?0, ?1), eq(?1, ?2)] ⊢ eq(?0, ?2)` plus two distinct ground
equivalence axioms `⊢ eq(1, 5)` and `⊢ eq(5, 9)` (witnessing non-trivial transitivity on three
distinct ground terms `1 ≠ 5 ≠ 9`). -/
@[expose] def eqAx15Rule : RuleSchema :=
  { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [], conclusion := .sym eqJudgTag [.sym 1 [], .sym 5 []] }

@[expose] def eqAx59Rule : RuleSchema :=
  { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [], conclusion := .sym eqJudgTag [.sym 5 [], .sym 9 []] }

@[expose] def eqTransRule : RuleSchema :=
  { ruleId := 2, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [.sym eqJudgTag [.mvar 0, .mvar 1], .sym eqJudgTag [.mvar 1, .mvar 2]],
    conclusion := .sym eqJudgTag [.mvar 0, .mvar 2] }

@[expose] def eqRuleSet : List RuleSchema :=
  [eqAx15Rule, eqAx59Rule, eqTransRule]

/-- **Non-Degenerate Closed Witness for `SoundRules` (`eqRuleSet_soundRules_witness`):**
Proves `SoundRules eqGroundSem eqRuleSet maxTrust` for every `maxTrust : ExecModel` over the
non-trivial semantics `eqGroundSem` and schematic transitivity rule `[eq(X, Y), eq(Y, Z)] ⊢ eq(X, Z)`. -/
theorem eqRuleSet_soundRules_all (maxTrust : ExecModel) :
    SoundRules eqGroundSem eqRuleSet maxTrust := by
  intro ruleIdx rule σ premTerms concl hLookup _ hPrems hConcl hSemPrems
  cases ruleIdx with
  | zero =>
    unfold nthStep? eqRuleSet at hLookup
    injection hLookup with hEq; subst hEq
    simp only [eqAx15Rule, instSchema, instSchemaList] at hConcl
    injection hConcl with hC; subst hC
    exact ⟨rfl, rfl⟩
  | succ k =>
    cases k with
    | zero =>
      unfold nthStep? eqRuleSet at hLookup
      injection hLookup with hEq; subst hEq
      simp only [eqAx59Rule, instSchema, instSchemaList] at hConcl
      injection hConcl with hC; subst hC
      exact ⟨rfl, rfl⟩
    | succ k' =>
      cases k' with
      | zero =>
        unfold nthStep? eqRuleSet at hLookup
        injection hLookup with hEq; subst hEq
        simp only [eqTransRule, instSchema, instSchemaList] at hPrems hConcl
        cases h0 : lookupBinding σ 0 with
        | none => simp [h0] at hPrems
        | some g0 =>
          simp only [h0] at hPrems hConcl
          cases h1 : lookupBinding σ 1 with
          | none => simp [h1] at hPrems
          | some g1 =>
            simp only [h1] at hPrems
            cases h2 : lookupBinding σ 2 with
            | none => simp [h2] at hPrems
            | some g2 =>
              simp only [h2] at hPrems hConcl
              injection hPrems with hP; subst hP
              injection hConcl with hC; subst hC
              have h01 := hSemPrems (.sym eqJudgTag [g0, g1]) (.head _)
              have h12 := hSemPrems (.sym eqJudgTag [g1, g2]) (.tail _ (.head _))
              exact ⟨rfl, h01.2.trans h12.2⟩
      | succ _ =>
        unfold nthStep? eqRuleSet at hLookup
        cases hLookup

/-- Closed zero-argument `SoundRules` witness theorem for Gate 4. -/
theorem eqRuleSet_soundRules_witness : SoundRules eqGroundSem eqRuleSet .kernelOnly :=
  eqRuleSet_soundRules_all .kernelOnly

/-- Concrete 3-step derivation DAG applying `eqTransRule` to `eq(1, 5)` and `eq(5, 9)` to derive
`eq(1, 9)`. -/
@[expose] def eqTransSampleDag : List DerivStep :=
  [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
    { ruleIdx := 1, bindings := [], premiseNodes := [] },
    { ruleIdx := 2,
      bindings := [(0, .sym 1 []), (1, .sym 5 []), (2, .sym 9 [])],
      premiseNodes := [0, 1] } ]

/-- **Closed End-to-End `checkDerivDag` + `SoundRules` Witness (`eqDerivDag_check_and_sound`):**
Runs `checkDerivDag` to `some eq(1, 9)` and deduces genuine semantic truth `eqGroundSem eq(1, 9)`
via `checkDerivDag_sound` and `eqRuleSet_soundRules_witness`. -/
theorem eqDerivDag_check_and_sound :
    checkDerivDag eqRuleSet .kernelOnly eqTransSampleDag 3 0 2 =
      some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) ∧
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := by
  have hChk :
      checkDerivDag eqRuleSet .kernelOnly eqTransSampleDag 3 0 2 =
        some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := rfl
  exact ⟨hChk, checkDerivDag_sound eqGroundSem eqRuleSet .kernelOnly
    eqRuleSet_soundRules_witness eqTransSampleDag 3 0 2 hChk⟩

/-- Diagnostic refusal clauses for `derivDagJudgeSpec`. -/
inductive DerivJudgeErr where
  | claimRefuted
  | derivationFailed
  | conclusionMismatch
  deriving DecidableEq, Repr

/-- Certificate payload for `derivDagJudgeSpec`: `(dag, lobBudget, rootNodeIdx)`. -/
structure DerivDagCert where
  dag       : List DerivStep
  lobBudget : Nat
  rootIdx   : Nat
  deriving Repr

/-- Checker backing `derivDagJudgeSpec`:
1. If `refuteEqGroundSem claim = true`, immediately refuses with `.refused .claimRefuted`
   (a sound refutation clause proving `¬ eqGroundSem claim`);
2. Otherwise runs `checkDerivDag eqRuleSet m cert.dag budget (Nat.min budget cert.lobBudget) cert.rootIdx`
   and verifies the derived conclusion matches `claim`. -/
@[expose] def runDerivDagJudge (m : ExecModel) (budget : Nat)
    (claim : GroundTerm) (cert : DerivDagCert) : JudgeVerdict DerivJudgeErr :=
  if refuteEqGroundSem claim then
    .refused .claimRefuted
  else
    match checkDerivDag eqRuleSet m cert.dag budget (Nat.min budget cert.lobBudget) cert.rootIdx with
    | none => .refused .derivationFailed
    | some derived =>
      if groundTermEq derived claim then .ok else .refused .conclusionMismatch

/-- **Complete `JudgeSpec` for `checkDerivDag` (`derivDagJudgeSpec`):**
Wraps `checkDerivDag` over `eqRuleSet` and `eqGroundSem` with non-trivial refutation clause
(`refutes .claimRefuted = true`), `sound`, `mono_budget`, `mono_trust`, `bindsClaim`,
`inhabited_good` (our 3-step transitivity DAG), and `planted_bad` hitting `.refused .claimRefuted`. -/
@[expose] def derivDagJudgeSpec : JudgeSpec GroundTerm DerivDagCert DerivJudgeErr where
  check   := runDerivDagJudge
  Meaning := eqGroundSem
  refutes := fun
    | .claimRefuted => true
    | .derivationFailed | .conclusionMismatch => false
  refuted := by
    intro m b claim cert err hRef hRefFlag
    cases err with
    | claimRefuted =>
      unfold runDerivDagJudge at hRef
      cases hChkRef : refuteEqGroundSem claim with
      | true => exact refuteEqGroundSem_sound claim hChkRef
      | false =>
        rw [hChkRef] at hRef
        simp only [Bool.false_eq_true, ↓reduceIte] at hRef
        cases hDag : checkDerivDag eqRuleSet m cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
        | none => rw [hDag] at hRef; cases hRef
        | some derived =>
          rw [hDag] at hRef
          dsimp only at hRef
          cases hEq : groundTermEq derived claim <;> simp [hEq] at hRef
    | derivationFailed => cases hRefFlag
    | conclusionMismatch => cases hRefFlag
  sound := by
    intro m b claim cert hOk
    unfold runDerivDagJudge at hOk
    cases hChkRef : refuteEqGroundSem claim with
    | true => rw [hChkRef] at hOk; cases hOk
    | false =>
      rw [hChkRef] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hDag : checkDerivDag eqRuleSet m cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        dsimp only at hOk
        cases hEq : groundTermEq derived claim with
        | false => rw [hEq] at hOk; cases hOk
        | true =>
          have hSame : derived = claim := eq_of_groundTermEq hEq
          subst hSame
          exact checkDerivDag_sound eqGroundSem eqRuleSet m (eqRuleSet_soundRules_all m)
            cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx hDag
  mono_budget := by
    intro m b₁ b₂ claim cert hLe hOk
    unfold runDerivDagJudge at hOk ⊢
    cases hChkRef : refuteEqGroundSem claim with
    | true => simp [hChkRef] at hOk
    | false =>
      simp only [hChkRef, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hDag : checkDerivDag eqRuleSet m cert.dag b₁ (Nat.min b₁ cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        have hMinLe : Nat.min b₁ cert.lobBudget ≤ Nat.min b₂ cert.lobBudget := by
          simp only [Nat.min_def]; split <;> split <;> omega
        rw [checkDerivDag_mono eqRuleSet cert.dag m m (ExecModel.le_refl m)
          b₁ b₂ hLe (Nat.min b₁ cert.lobBudget) (Nat.min b₂ cert.lobBudget) hMinLe cert.rootIdx hDag]
        exact hOk
  mono_trust := by
    intro m₁ m₂ b claim cert hM hOk
    unfold runDerivDagJudge at hOk ⊢
    cases hChkRef : refuteEqGroundSem claim with
    | true => simp [hChkRef] at hOk
    | false =>
      simp only [hChkRef, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hDag : checkDerivDag eqRuleSet m₁ cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        rw [checkDerivDag_mono eqRuleSet cert.dag m₁ m₂ hM
          b b (Nat.le_refl b) (Nat.min b cert.lobBudget) (Nat.min b cert.lobBudget) (Nat.le_refl _)
          cert.rootIdx hDag]
        exact hOk
  bindsClaim := by
    let cGood : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 9 []]
    let cBad  : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 2 []]
    let cert  : DerivDagCert := { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }
    refine ⟨cGood, cBad, cert, ?_, ?_, ?_⟩
    · intro hEq
      have hR : refuteEqGroundSem cGood = refuteEqGroundSem cBad := congrArg refuteEqGroundSem hEq
      cases hR
    · exact ⟨.kernelOnly, 3, rfl⟩
    · intro m b hOk
      have hRef : runDerivDagJudge m b cBad cert = .refused .claimRefuted := rfl
      rw [hRef] at hOk
      cases hOk
  inhabited_good :=
    ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 9 []],
     { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }, rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 2 []],
     { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }, .claimRefuted, rfl⟩

/-- Concrete witness that `derivDagJudgeSpec` has a live sound refutation clause
(`refutes .claimRefuted = true`) refuting `eq(1, 2)`. -/
theorem derivDagJudgeSpec_refutes_unequal_witness :
    derivDagJudgeSpec.refutes .claimRefuted = true ∧
    ¬ derivDagJudgeSpec.Meaning (.sym eqJudgTag [.sym 1 [], .sym 2 []]) :=
  ⟨rfl, derivDagJudgeSpec.refuted .kernelOnly 3
    (.sym eqJudgTag [.sym 1 [], .sym 2 []])
    { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }
    .claimRefuted rfl rfl⟩

/-- Concrete witness of `JudgeTranslation` preserving planted refusal on `derivDagJudgeSpec`. -/
theorem derivDagJudge_id_translation_preserves_bad :
    ∃ m b c cert err,
      derivDagJudgeSpec.check m b
        ((JudgeTranslation.id derivDagJudgeSpec).mapObj c)
        ((JudgeTranslation.id derivDagJudgeSpec).mapCert cert) =
      .refused ((JudgeTranslation.id derivDagJudgeSpec).mapClause err) :=
  (JudgeTranslation.id derivDagJudgeSpec).preserves_planted_bad

/-! ## 5. Linear-Time $O(|C|)$ Bottom-Up `Array`-Backed Memoized `ConvTape` Checker -/

/-- One instruction in an $O(|C|)$ bottom-up memoized conversion tape (`ConvTape`).
Every back-reference `prevIdx` / `leftIdx` / `rightIdx` / `childTapeIdxs` may ONLY address
strictly earlier verified tape entries `j < i` (`0` fuel required, $O(1)$ `Array` lookup
`verified[j]?`, and $O(1)$ `CamArena` handle equality in `.trans`), eliminating $\Omega(2^D)$
exponential diamond-DAG re-traversal. Also supports `300×` collapse opcodes:
- `.sweepCong lhsH rhsH`: implicit 1-pass bottom-up union-find congruence closure over the arena
  seeded from all earlier verified pairs (`0` `.refl` / `0` `.congKids` boilerplate);
- `.normEval lhsH rhsH fuel`: reflective closed `Prim64` ground tree evaluator;
- `.normPolyEq lhsH rhsH`: reflective `Prim64` commutative-ring polynomial normalizer. -/
inductive ConvTapeStep where
  | refl (nodeH : Nat)
  | symm (prevIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | congKids (op : KernelOp) (lhsH rhsH : Nat) (childTapeIdxs : List Nat)
  | betaCut (pol : SysDPolarity) (lhsH rhsH prodH tyH consBodyH : Nat)
  | deltaUnfold (sym : SymRef) (lhsH rhsH : Nat)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) (lhsH rhsH : Nat)
  | sweepCong (lhsH rhsH : Nat)
  | normEval (lhsH rhsH fuel : Nat)
  | normPolyEq (lhsH rhsH : Nat)
  deriving DecidableEq, Repr

/-! ### 5a. Union-Find & Implicit 1-Pass Bottom-Up Arena Congruence (`.sweepCong`) -/

/-- Initialize a union-find parent table of length `n` with `parent[i] = i`
(pure structural recursion on `n` so kernel `rfl` reduces cleanly). -/
@[expose] def ufInit : Nat → Array Nat
  | 0 => #[]
  | n + 1 => (ufInit n).push n

theorem ufInit_size : (n : Nat) → (ufInit n).size = n
  | 0 => rfl
  | n + 1 => by simp [ufInit, ufInit_size n]

theorem ufInit_getElem? : (n h : Nat) → h < n → (ufInit n)[h]? = some h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hLt => by
    unfold ufInit
    by_cases hN : h < n
    · rw [Array.getElem?_push_lt (by rw [ufInit_size]; exact hN),
          ← Array.getElem?_eq_getElem (by rw [ufInit_size]; exact hN)]
      exact ufInit_getElem? n h hN
    · have hEq : h = n := by omega
      subst hEq
      have hSz : (ufInit h).size = h := ufInit_size h
      simpa [hSz] using (Array.getElem?_push_size (xs := ufInit h) (x := h))

/-- Bounded root lookup in a union-find parent table (structurally recursive on `fuel`). -/
@[expose] def ufFind (parent : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    match parent[x]? with
    | none => x
    | some p => if p == x then x else ufFind parent fuel p

/-- Union the equivalence classes of `x` and `y` in `parent` (linking `root(x) ↦ root(y)`). -/
@[expose] def ufUnion (parent : Array Nat) (fuel x y : Nat) : Array Nat :=
  let rx := ufFind parent fuel x
  let ry := ufFind parent fuel y
  if rx == ry then
    parent
  else if hRx : rx < parent.size then
    if ry < parent.size then
      parent.set rx ry hRx
    else
      parent
  else
    parent

/-- Seed a union-find parent table over `0 .. A.size - 1` from all verified pairs in `verified`. -/
@[expose] def ufSeedPairsLoop (A : CamArena) (verified : Array (Nat × Nat)) :
    Nat → Array Nat → Array Nat
  | 0, parent => parent
  | rem + 1, parent =>
    let idx := verified.size - (rem + 1)
    match verified[idx]? with
    | none => parent
    | some (hL, hR) =>
      let parent' :=
        if hL < A.size && hR < A.size then
          ufUnion parent A.size hL hR
        else
          parent
      ufSeedPairsLoop A verified rem parent'

@[expose] def ufSeedPairs (A : CamArena) (verified : Array (Nat × Nat)) : Array Nat :=
  ufSeedPairsLoop A verified verified.size (ufInit A.size)

/-- Scan `0 .. A.size - 1` for the unique handle storing `t` in `A`. -/
@[expose] def findArenaHandleLoop (A : CamArena) (t : ABT) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    let idx := A.size - (rem + 1)
    match arenaGet? A idx with
    | some u => if abtEq u t then some idx else findArenaHandleLoop A t rem
    | none => findArenaHandleLoop A t rem

@[expose] def findArenaHandle (A : CamArena) (t : ABT) : Option Nat :=
  findArenaHandleLoop A t A.size

/-- Check whether `lhs` and `rhs` both appear in `A` and share a union-find canonical root. -/
@[expose] def ufHitCond (A : CamArena) (parent : Array Nat) (lhs rhs : ABT) : Bool :=
  match findArenaHandle A lhs, findArenaHandle A rhs with
  | some hL, some hR => ufFind parent A.size hL == ufFind parent A.size hR
  | _, _ => false

mutual
  /-- Congruence checker modulo union-find equivalence classes in `parent`:
  returns `true` without needing `.refl` or `.congKids` boilerplate whenever `lhs` and `rhs`
  are identical, share a union-find canonical leader, or have the same `KernelOp` with congruent
  child spines. -/
  @[expose] def abtCongUnderUF (A : CamArena) (parent : Array Nat) : ABT → ABT → Bool
    | lhs, rhs =>
      if abtEq lhs rhs then
        true
      else if ufHitCond A parent lhs rhs then
        true
      else
        match lhs, rhs with
        | .node op₁ ks₁, .node op₂ ks₂ =>
          if hOp : op₁ = op₂ then
            abtKidsCongUnderUF A parent (hOp ▸ ks₁) ks₂
          else
            false
        | _, _ => false

  @[expose] def abtKidsCongUnderUF (A : CamArena) (parent : Array Nat) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Bool
    | _, .nil, .nil => true
    | _, .cons _ b₁ r₁, .cons _ b₂ r₂ =>
      abtCongUnderUF A parent b₁ b₂ && abtKidsCongUnderUF A parent r₁ r₂
end

/-- Find an earlier arena node `j < limit` whose `ABT` is directly congruent to `t` under `parent`. -/
@[expose] def findCongRepLoop (A : CamArena) (parent : Array Nat) (t : ABT) : Nat → Option Nat
  | 0 => none
  | j + 1 =>
    match arenaGet? A j with
    | some u => if abtCongUnderUF A parent u t then some j else findCongRepLoop A parent t j
    | none => findCongRepLoop A parent t j

/-- 1-pass bottom-up arena congruence closure sweep across nodes `0 .. A.size - 1`. -/
@[expose] def ufSweepArenaLoop (A : CamArena) : Nat → Array Nat → Array Nat
  | 0, parent => parent
  | rem + 1, parent =>
    let idx := A.size - (rem + 1)
    let parent' :=
      match arenaGet? A idx with
      | none => parent
      | some t =>
        match findCongRepLoop A parent t idx with
        | some repIdx => ufUnion parent A.size idx repIdx
        | none => parent
    ufSweepArenaLoop A rem parent'

@[expose] def ufSweepArena (A : CamArena) (verified : Array (Nat × Nat)) : Array Nat :=
  ufSweepArenaLoop A A.size (ufSeedPairs A verified)

/-- Complete `.sweepCong` decision procedure: runs the 1-pass bottom-up union-find congruence sweep
and checks whether `lhsH` and `rhsH` share a canonical leader or are congruent under the
seeded or swept union-find equivalence classes. -/
@[expose] def checkSweepCong (A : CamArena) (verified : Array (Nat × Nat))
    (lhsH rhsH : Nat) : Bool :=
  match arenaGet? A lhsH, arenaGet? A rhsH with
  | some lhs, some rhs =>
    let seeded := ufSeedPairs A verified
    let parent := ufSweepArenaLoop A A.size seeded
    (ufFind parent A.size lhsH == ufFind parent A.size rhsH) ||
      abtCongUnderUF A seeded lhs rhs ||
      abtCongUnderUF A parent lhs rhs
  | _, _ => false

/-! ### 5b. Reflective Closed `Prim64` Evaluator (`.normEval`) -/

/-- Structurally recursive evaluator for closed ground `Prim64` expression trees. -/
@[expose] def evalPrim64 : Nat → ABT → Option UInt64
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .bvar _ => none
    | .node op ks =>
      match op with
      | .Prim64 p =>
        match p, ks with
        | .lit w, .nil => some w
        | .bin bop, .cons _ a (.cons _ b .nil) =>
          match evalPrim64 fuel a, evalPrim64 fuel b with
          | some w₁, some w₂ => some (bop.eval w₁ w₂)
          | _, _ => none
      | _ => none

/-! ### 5c. Reflective `Prim64` Commutative-Ring Polynomial Normalizer (`.normPolyEq`) -/

mutual
  /-- Deterministic structural comparator on `ABT` atoms used to canonicalize monomials and sums. -/
  @[expose] def abtCmp : ABT → ABT → Ordering
    | .bvar i, .bvar j => compare i j
    | .bvar _, .node _ _ => .lt
    | .node _ _, .bvar _ => .gt
    | .node op₁ ks₁, .node op₂ ks₂ =>
      -- Distinct atoms can share a 64-bit mix. Compare the full fields,
      -- including binder counts and arbitrarily large constructor IDs.
      match compare (AuroraOp.kernelFields op₁) (AuroraOp.kernelFields op₂) with
      | .eq => scopedKidsCmp ks₁ ks₂
      | o => o

  @[expose] def scopedKidsCmp :
      {ks₁ ks₂ : List Nat} → ScopedKids ks₁ → ScopedKids ks₂ → Ordering
    | _, _, .nil, .nil => .eq
    | _, _, .nil, .cons _ _ _ => .lt
    | _, _, .cons _ _ _, .nil => .gt
    | _, _, .cons _ b₁ r₁, .cons _ b₂ r₂ =>
      match abtCmp b₁ b₂ with
      | .eq => scopedKidsCmp r₁ r₂
      | o => o
end

/-- Monomial equality (`List ABT`) using constructive `abtEq`. -/
@[expose] def monoEq : List ABT → List ABT → Bool
  | [], [] => true
  | a :: as, b :: bs => abtEq a b && monoEq as bs
  | _, _ => false

/-- Lexicographic monomial ordering for canonical polynomial sorting. -/
@[expose] def monoLt : List ABT → List ABT → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match abtCmp a b with
    | .lt => true
    | .gt => false
    | .eq => monoLt as bs

/-- Insert an atom into a sorted monomial product list. -/
@[expose] def insertMonoAtom (a : ABT) : List ABT → List ABT
  | [] => [a]
  | b :: bs =>
    match abtCmp a b with
    | .gt => b :: insertMonoAtom a bs
    | _ => a :: b :: bs

/-- Multiply two canonical monomials by sorted insertion. -/
@[expose] def mulMono : List ABT → List ABT → List ABT
  | [], m₂ => m₂
  | a :: as, m₂ => insertMonoAtom a (mulMono as m₂)

/-- Canonical ring polynomial: list of `(coeff : UInt64, monomial : List ABT)` terms. -/
abbrev PrimPoly := List (UInt64 × List ABT)

/-- Add a single term `(c, m)` into a canonical polynomial, coalescing equal monomials and
dropping zero-coefficient terms. -/
@[expose] def addPolyTerm (c : UInt64) (m : List ABT) : PrimPoly → PrimPoly
  | [] => if c == 0 then [] else [(c, m)]
  | (c₀, m₀) :: rest =>
    if c == 0 then
      (c₀, m₀) :: rest
    else if monoEq m m₀ then
      let c' := c + c₀
      if c' == 0 then rest else (c', m₀) :: rest
    else if monoLt m m₀ then
      (c, m) :: (c₀, m₀) :: rest
    else
      (c₀, m₀) :: addPolyTerm c m rest

/-- Add two canonical polynomials. -/
@[expose] def addPoly : PrimPoly → PrimPoly → PrimPoly
  | [], p₂ => p₂
  | (c, m) :: rest, p₂ => addPolyTerm c m (addPoly rest p₂)

/-- Multiply a canonical polynomial by a single term `(c, m)`. -/
@[expose] def mulPolyTerm (c : UInt64) (m : List ABT) : PrimPoly → PrimPoly
  | [] => []
  | (c₀, m₀) :: rest => addPolyTerm (c * c₀) (mulMono m m₀) (mulPolyTerm c m rest)

/-- Multiply two canonical polynomials. -/
@[expose] def mulPoly : PrimPoly → PrimPoly → PrimPoly
  | [], _ => []
  | (c, m) :: rest, p₂ => addPoly (mulPolyTerm c m p₂) (mulPoly rest p₂)

/-- Reify a monomial back into a `Prim64` product `ABT`. -/
@[expose] def monoToABT : List ABT → ABT
  | [] => mkPrimLit 1
  | a :: ms => mkPrimBin .mul a (monoToABT ms)

/-- Reify a polynomial term `(c, m)` into `c * monoToABT m`. -/
@[expose] def polyTermToABT (c : UInt64) (m : List ABT) : ABT :=
  mkPrimBin .mul (mkPrimLit c) (monoToABT m)

/-- Reify a canonical polynomial back into a `Prim64` sum-of-products `ABT`. -/
@[expose] def polyToABT : PrimPoly → ABT
  | [] => mkPrimLit 0
  | (c, m) :: rest => mkPrimBin .add (polyTermToABT c m) (polyToABT rest)

/-- Normalize any `ABT` built from `Prim64` `lit`/`add`/`mul`/`sub` and arbitrary opaque `ABT`
atoms into its canonical `PrimPoly` normal form. -/
@[expose] def normPoly : ABT → PrimPoly
  | .bvar i => [(1, [.bvar i])]
  | .node op ks =>
    match op with
    | .Prim64 (.lit w) => addPolyTerm w [] []
    | .Prim64 (.bin .add) =>
      match ks with
      | .cons _ a (.cons _ b .nil) => addPoly (normPoly a) (normPoly b)
    | .Prim64 (.bin .mul) =>
      match ks with
      | .cons _ a (.cons _ b .nil) => mulPoly (normPoly a) (normPoly b)
    | .Prim64 (.bin .sub) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        addPoly (normPoly a) (mulPolyTerm (0 - 1) [] (normPoly b))
    | other => [(1, [.node other ks])]

/-- Decidable equality on canonical `PrimPoly` values. -/
@[expose] def polyEq : PrimPoly → PrimPoly → Bool
  | [], [] => true
  | (c₁, m₁) :: p₁, (c₂, m₂) :: p₂ => (c₁ == c₂) && monoEq m₁ m₂ && polyEq p₁ p₂
  | _, _ => false

/-- Verify each child pair of a `.congKids` step against already-memoized tape slots in `verified`. -/
@[expose] def checkConvTapeKids (A : CamArena) (verified : Array (Nat × Nat)) :
    {ks : List Nat} → ScopedKids ks → ScopedKids ks → List Nat → Bool
  | _, .nil, .nil, idxs => idxs.isEmpty
  | _, .cons _ b₁ r₁, .cons _ b₂ r₂, idxs =>
    match idxs with
    | [] => false
    | idx :: restIdxs =>
      match verified[idx]? with
      | none => false
      | some (cL, cR) =>
        match arenaGet? A cL, arenaGet? A cR with
        | some tL, some tR =>
          (tL == b₁) && (tR == b₂) && checkConvTapeKids A verified r₁ r₂ restIdxs
        | _, _ => false

/-- Check one `ConvTapeStep` in a single bottom-up pass against previously verified handles `verified`.
Note `.trans` compares intermediate `CamArena` handles `b1H == b2H` in $O(1)$ without deep `abtEq`,
`.sweepCong` runs 1-pass bottom-up union-find congruence closure, `.normEval` evaluates closed
`Prim64` trees reflectively, and `.normPolyEq` checks commutative-ring polynomial normal forms. -/
@[expose] def checkConvTapeStep (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat)) (step : ConvTapeStep) : Option (Nat × Nat) :=
  match step with
  | .refl nodeH =>
    match arenaGet? A nodeH with
    | some _ => some (nodeH, nodeH)
    | none => none
  | .symm prevIdx =>
    match verified[prevIdx]? with
    | some (aH, bH) => some (bH, aH)
    | none => none
  | .trans leftIdx rightIdx =>
    match verified[leftIdx]?, verified[rightIdx]? with
    | some (aH, b1H), some (b2H, cH) =>
      if b1H == b2H then some (aH, cH) else none
    | _, _ => none
  | .congKids op lhsH rhsH childTapeIdxs =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some (.node op₁ ks₁), some (.node op₂ ks₂) =>
      if h1 : op₁ = op then
        if h2 : op₂ = op then
          if checkConvTapeKids A verified (h1 ▸ ks₁) (h2 ▸ ks₂) childTapeIdxs then
            some (lhsH, rhsH)
          else
            none
        else none
      else none
    | _, _ => none
  | .betaCut pol lhsH rhsH prodH tyH consBodyH =>
    match arenaGet? A prodH, arenaGet? A tyH, arenaGet? A consBodyH,
          arenaGet? A lhsH, arenaGet? A rhsH with
    | some prod, some ty, some consBody, some lhs, some rhs =>
      let expL : ABT := .node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil)))
      let expR : ABT := substAt 0 prod consBody
      if (lhs == expL) && (rhs == expR) then some (lhsH, rhsH) else none
    | _, _, _, _, _ => none
  | .deltaUnfold sym lhsH rhsH =>
    match E sym.id, arenaGet? A lhsH, arenaGet? A rhsH with
    | some (body, envSealed), some lhs, some rhs =>
      let allowed := if envSealed then U sym.id else true
      if allowed && (lhs == .node (.Const sym) .nil) && (rhs == body) then
        some (lhsH, rhsH)
      else
        none
    | _, _, _ => none
  | .prim64Bin op w₁ w₂ lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      let expL : ABT :=
        .node (.Prim64 (.bin op))
          (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
            (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil))
      let expR : ABT := .node (.Prim64 (.lit (op.eval w₁ w₂))) .nil
      if (lhs == expL) && (rhs == expR) then some (lhsH, rhsH) else none
    | _, _ => none
  | .sweepCong lhsH rhsH =>
    if checkSweepCong A verified lhsH rhsH then some (lhsH, rhsH) else none
  | .normEval lhsH rhsH fuel =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      match evalPrim64 fuel lhs, evalPrim64 fuel rhs with
      | some w₁, some w₂ => if w₁ == w₂ then some (lhsH, rhsH) else none
      | _, _ => none
    | _, _ => none
  | .normPolyEq lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      if polyEq (normPoly lhs) (normPoly rhs) then some (lhsH, rhsH) else none
    | _, _ => none

/-- Linear single-pass bottom-up loop over `tape : Array ConvTapeStep`, verifying step `i` once
and pushing its validated `(lhsH, rhsH)` handle pair onto `verified` (`0` fuel parameter). -/
@[expose] def runConvTapeLoop (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Nat → Array (Nat × Nat) → Option (Array (Nat × Nat))
  | 0, verified => some verified
  | rem + 1, verified =>
    let idx := tape.size - (rem + 1)
    match tape[idx]? with
    | none => none
    | some step =>
      match checkConvTapeStep A E U verified step with
      | none => none
      | some pair => runConvTapeLoop A E U tape rem (verified.push pair)

/-- **$O(|C|)$ Bottom-Up Memoized `Array` Conversion Tape Checker (`checkConvTape`):**
Verifies every tape instruction exactly once in bottom-up topological order (`j < i`), returning
the final `(lhsH, rhsH)` `CamArena` handle pair on acceptance. -/
@[expose] def checkConvTape (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Option (Nat × Nat) :=
  match runConvTapeLoop A E U tape tape.size #[] with
  | none => none
  | some verified => verified.back?

/-! ### 5d. Soundness Proofs for `.sweepCong`, `.normEval`, and `.normPolyEq` -/

private theorem arenaGet?_some_lt {A : CamArena} {h : Nat} {t : ABT}
    (hGet : arenaGet? A h = some t) :
    ∃ (hl : h < A.size), A.nodeAt ⟨h, hl⟩ = t := by
  unfold arenaGet? at hGet
  split at hGet
  · rename_i hl
    injection hGet with ht
    exact ⟨hl, ht⟩
  · cases hGet

private def UFSound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) (parent : Array Nat) : Prop :=
  parent.size = A.size ∧
  ∀ (h : Nat) (hl : h < A.size),
    ∃ (p : Nat) (hp : p < A.size),
      parent[h]? = some p ∧ ConvRel E U (A.nodeAt ⟨h, hl⟩) (A.nodeAt ⟨p, hp⟩)

private theorem ufInit_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) :
    UFSound A E U (ufInit A.size) := by
  refine ⟨ufInit_size A.size, ?_⟩
  intro h hl
  exact ⟨h, hl, ufInit_getElem? A.size h hl, .refl _⟩

private theorem ufFind_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A E U parent) :
    (fuel h : Nat) → (hl : h < A.size) →
    ∃ (hr : ufFind parent fuel h < A.size),
      ConvRel E U (A.nodeAt ⟨h, hl⟩) (A.nodeAt ⟨ufFind parent fuel h, hr⟩)
  | 0, h, hl => ⟨hl, .refl _⟩
  | fuel + 1, h, hl => by
    obtain ⟨p, hp, hGet, hRel⟩ := hUF.2 h hl
    have hStep : ufFind parent (fuel + 1) h =
        if (p == h) = true then h else ufFind parent fuel p := by
      conv => lhs; unfold ufFind
      rw [hGet]
    cases hEq : (p == h) with
    | true =>
      have hRes : ufFind parent (fuel + 1) h = h := by
        rw [hStep, hEq]; simp only [↓reduceIte]
      refine ⟨hRes.symm ▸ hl, ?_⟩
      have hNode : A.nodeAt ⟨ufFind parent (fuel + 1) h, hRes.symm ▸ hl⟩ = A.nodeAt ⟨h, hl⟩ := by
        congr 1; exact Fin.ext hRes
      rw [hNode]
      exact .refl _
    | false =>
      have hRes : ufFind parent (fuel + 1) h = ufFind parent fuel p := by
        rw [hStep, hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr, hRel2⟩ := ufFind_sound A E U parent hUF fuel p hp
      refine ⟨hRes.symm ▸ hr, ?_⟩
      have hNode : A.nodeAt ⟨ufFind parent (fuel + 1) h, hRes.symm ▸ hr⟩ =
          A.nodeAt ⟨ufFind parent fuel p, hr⟩ := by
        congr 1; exact Fin.ext hRes
      rw [hNode]
      exact .trans hRel hRel2

private theorem ufUnion_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A E U parent)
    (fuel x y : Nat) (hx : x < A.size) (hy : y < A.size)
    (hRelXY : ConvRel E U (A.nodeAt ⟨x, hx⟩) (A.nodeAt ⟨y, hy⟩)) :
    UFSound A E U (ufUnion parent fuel x y) := by
  unfold ufUnion
  dsimp only
  cases hSame : (ufFind parent fuel x == ufFind parent fuel y) with
  | true => simp only [↓reduceIte]; exact hUF
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hRxA, hRelX⟩ := ufFind_sound A E U parent hUF fuel x hx
    obtain ⟨hRyA, hRelY⟩ := ufFind_sound A E U parent hUF fuel y hy
    have hRxP : ufFind parent fuel x < parent.size := hUF.1.symm ▸ hRxA
    have hRyP : ufFind parent fuel y < parent.size := hUF.1.symm ▸ hRyA
    simp only [hRxP, hRyP, ↓reduceDIte, ↓reduceIte]
    refine ⟨by rw [Array.size_set, hUF.1], ?_⟩
    intro h hl
    by_cases hEq : ufFind parent fuel x = h
    · refine ⟨ufFind parent fuel y, hRyA, ?_, ?_⟩
      · have hLt : h < (parent.set (ufFind parent fuel x) (ufFind parent fuel y) hRxP).size := by
          rw [Array.size_set]; exact hUF.1.symm ▸ hl
        rw [Array.getElem?_eq_getElem hLt]
        subst hEq
        rw [Array.getElem_set_self]
      · have hNode : A.nodeAt ⟨h, hl⟩ = A.nodeAt ⟨ufFind parent fuel x, hRxA⟩ := by
          congr 1; exact Fin.ext hEq.symm
        rw [hNode]
        exact .trans (.symm hRelX) (.trans hRelXY hRelY)
    · obtain ⟨p, hp, hGet, hRelH⟩ := hUF.2 h hl
      refine ⟨p, hp, ?_, hRelH⟩
      have hLt1 : h < parent.size := hUF.1.symm ▸ hl
      have hLt2 : h < (parent.set (ufFind parent fuel x) (ufFind parent fuel y) hRxP).size := by
        rw [Array.size_set]; exact hLt1
      rw [Array.getElem?_eq_getElem hLt2, Array.getElem_set_ne hRxP hLt1 hEq]
      rwa [Array.getElem?_eq_getElem hLt1] at hGet

private theorem ufSeedPairsLoop_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs) :
    (rem : Nat) → (parent : Array Nat) → UFSound A E U parent →
    UFSound A E U (ufSeedPairsLoop A verified rem parent)
  | 0, parent, hUF => hUF
  | rem + 1, parent, hUF => by
    unfold ufSeedPairsLoop
    dsimp only
    cases hV : verified[verified.size - (rem + 1)]? with
    | none => exact hUF
    | some pair =>
      rcases pair with ⟨hL, hR⟩
      dsimp only
      have hUF' : UFSound A E U
          (if hL < A.size && hR < A.size then ufUnion parent A.size hL hR else parent) := by
        cases hIn : (decide (hL < A.size) && decide (hR < A.size)) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨lhs, rhs, hAL, hAR, hRel⟩ := hValid (verified.size - (rem + 1)) (hL, hR) hV
          obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
          obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
          rw [← hEqL, ← hEqR] at hRel
          exact ufUnion_sound A E U parent hUF A.size hL hR hLx hRx hRel
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hUF
      exact ufSeedPairsLoop_sound A E U verified hValid rem _ hUF'

private theorem findArenaHandleLoop_sound (A : CamArena) (t : ABT) :
    (rem : Nat) → {h : Nat} → findArenaHandleLoop A t rem = some h →
    arenaGet? A h = some t
  | 0, _, hF => by cases hF
  | rem + 1, h, hF => by
    unfold findArenaHandleLoop at hF
    dsimp only at hF
    cases hGet : arenaGet? A (A.size - (rem + 1)) with
    | none =>
      rw [hGet] at hF
      exact findArenaHandleLoop_sound A t rem hF
    | some u =>
      rw [hGet] at hF
      dsimp only at hF
      cases hEq : abtEq u t with
      | true =>
        simp only [hEq, ↓reduceIte, Option.some.injEq] at hF
        subst hF
        rw [eq_of_abtEq hEq] at hGet
        exact hGet
      | false =>
        simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hF
        exact findArenaHandleLoop_sound A t rem hF

mutual
  private theorem abtCongUnderUF_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
      (parent : Array Nat) (hUF : UFSound A E U parent) :
      (lhs rhs : ABT) → abtCongUnderUF A parent lhs rhs = true → ConvRel E U lhs rhs
    | lhs, rhs, hOk => by
      unfold abtCongUnderUF at hOk
      cases hEq : abtEq lhs rhs with
      | true =>
        rw [eq_of_abtEq hEq]
        exact .refl rhs
      | false =>
        simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hHit : ufHitCond A parent lhs rhs with
        | true =>
          unfold ufHitCond at hHit
          cases hFL : findArenaHandle A lhs with
          | none => rw [hFL] at hHit; cases hHit
          | some hL =>
            rw [hFL] at hHit
            cases hFR : findArenaHandle A rhs with
            | none => rw [hFR] at hHit; cases hHit
            | some hR =>
              rw [hFR] at hHit
              have hAL := findArenaHandleLoop_sound A lhs A.size hFL
              have hAR := findArenaHandleLoop_sound A rhs A.size hFR
              obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
              obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
              obtain ⟨hRL, hRelL⟩ := ufFind_sound A E U parent hUF A.size hL hLx
              obtain ⟨hRR, hRelR⟩ := ufFind_sound A E U parent hUF A.size hR hRx
              have hSameRoot : ufFind parent A.size hL = ufFind parent A.size hR := beq_iff_eq.mp hHit
              rw [hEqL] at hRelL
              rw [hEqR] at hRelR
              have hNodeEq : A.nodeAt ⟨ufFind parent A.size hL, hRL⟩ =
                  A.nodeAt ⟨ufFind parent A.size hR, hRR⟩ := by
                congr 1; exact Fin.ext hSameRoot
              rw [hNodeEq] at hRelL
              exact .trans hRelL (.symm hRelR)
        | false =>
          rw [hHit] at hOk
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          cases lhs with
          | bvar _ => cases hOk
          | node op₁ ks₁ =>
            cases rhs with
            | bvar _ => cases hOk
            | node op₂ ks₂ =>
              dsimp only at hOk
              by_cases hOp : op₁ = op₂
              · subst hOp
                simp only [↓reduceDIte] at hOk
                exact .congNode op₁ (abtKidsCongUnderUF_sound A E U parent hUF ks₁ ks₂ hOk)
              · simp [hOp] at hOk

  private theorem abtKidsCongUnderUF_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
      (parent : Array Nat) (hUF : UFSound A E U parent) :
      {ks : List Nat} → (ks₁ ks₂ : ScopedKids ks) →
      abtKidsCongUnderUF A parent ks₁ ks₂ = true → ConvRelKids E U ks₁ ks₂
    | _, .nil, .nil, _ => .nil
    | _, .cons k b₁ r₁, .cons _ b₂ r₂, hOk => by
      unfold abtKidsCongUnderUF at hOk
      simp only [Bool.and_eq_true] at hOk
      exact .cons k (abtCongUnderUF_sound A E U parent hUF b₁ b₂ hOk.1)
        (abtKidsCongUnderUF_sound A E U parent hUF r₁ r₂ hOk.2)
end

private theorem findCongRepLoop_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A E U parent) (t : ABT) :
    (limit : Nat) → {repIdx : Nat} → findCongRepLoop A parent t limit = some repIdx →
    ∃ u, arenaGet? A repIdx = some u ∧ ConvRel E U u t
  | 0, _, hF => by cases hF
  | j + 1, repIdx, hF => by
    unfold findCongRepLoop at hF
    cases hGet : arenaGet? A j with
    | none =>
      rw [hGet] at hF
      exact findCongRepLoop_sound A E U parent hUF t j hF
    | some u =>
      rw [hGet] at hF
      dsimp only at hF
      cases hC : abtCongUnderUF A parent u t with
      | true =>
        simp only [hC, ↓reduceIte, Option.some.injEq] at hF
        subst hF
        exact ⟨u, hGet, abtCongUnderUF_sound A E U parent hUF u t hC⟩
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hF
        exact findCongRepLoop_sound A E U parent hUF t j hF

private theorem ufSweepArenaLoop_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) :
    (rem : Nat) → (parent : Array Nat) → UFSound A E U parent →
    UFSound A E U (ufSweepArenaLoop A rem parent)
  | 0, parent, hUF => hUF
  | rem + 1, parent, hUF => by
    unfold ufSweepArenaLoop
    dsimp only
    have hUF' : UFSound A E U
        (match arenaGet? A (A.size - (rem + 1)) with
         | none => parent
         | some t =>
           match findCongRepLoop A parent t (A.size - (rem + 1)) with
           | some repIdx => ufUnion parent A.size (A.size - (rem + 1)) repIdx
           | none => parent) := by
      cases hGet : arenaGet? A (A.size - (rem + 1)) with
      | none => exact hUF
      | some t =>
        dsimp only
        cases hRep : findCongRepLoop A parent t (A.size - (rem + 1)) with
        | none => exact hUF
        | some repIdx =>
          dsimp only
          obtain ⟨u, hRepGet, hRelUT⟩ := findCongRepLoop_sound A E U parent hUF t _ hRep
          obtain ⟨hIx, hEqT⟩ := arenaGet?_some_lt hGet
          obtain ⟨hRx, hEqU⟩ := arenaGet?_some_lt hRepGet
          rw [← hEqU, ← hEqT] at hRelUT
          exact ufUnion_sound A E U parent hUF A.size _ repIdx hIx hRx (.symm hRelUT)
    exact ufSweepArenaLoop_sound A E U rem _ hUF'

/-- **1-Pass Bottom-Up Arena Congruence Soundness (`sweepCong_sound`):**
Every `(lhsH, rhsH)` pair accepted by `checkSweepCong` (with `0` `.refl` / `0` `.congKids` steps)
resolves in `A : CamArena` to terms satisfying `ConvRel E U lhs rhs`. -/
theorem sweepCong_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRel E U lhs rhs := by
  unfold checkSweepCong at hOk
  cases hAL : arenaGet? A lhsH with
  | none => rw [hAL] at hOk; cases hOk
  | some lhs =>
    rw [hAL] at hOk
    cases hAR : arenaGet? A rhsH with
    | none => rw [hAR] at hOk; cases hOk
    | some rhs =>
      rw [hAR] at hOk
      dsimp only at hOk
      have hSeeded : UFSound A E U (ufSeedPairs A verified) :=
        ufSeedPairsLoop_sound A E U verified hValid verified.size _ (ufInit_sound A E U)
      have hUF : UFSound A E U (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) :=
        ufSweepArenaLoop_sound A E U A.size _ hSeeded
      simp only [Bool.or_eq_true] at hOk
      refine ⟨lhs, rhs, rfl, rfl, ?_⟩
      cases hOk with
      | inl hOr1 =>
        cases hOr1 with
        | inl hRoot =>
          obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
          obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
          obtain ⟨hRL, hRelL⟩ := ufFind_sound A E U _ hUF A.size lhsH hLx
          obtain ⟨hRR, hRelR⟩ := ufFind_sound A E U _ hUF A.size rhsH hRx
          have hSame : ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size lhsH =
              ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size rhsH :=
            beq_iff_eq.mp hRoot
          rw [hEqL] at hRelL
          rw [hEqR] at hRelR
          have hNodeEq : A.nodeAt ⟨ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size lhsH, hRL⟩ =
              A.nodeAt ⟨ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size rhsH, hRR⟩ := by
            congr 1; exact Fin.ext hSame
          rw [hNodeEq] at hRelL
          exact .trans hRelL (.symm hRelR)
        | inr hCongSeed =>
          exact abtCongUnderUF_sound A E U _ hSeeded lhs rhs hCongSeed
      | inr hCong =>
        exact abtCongUnderUF_sound A E U _ hUF lhs rhs hCong

theorem checkSweepCong_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRel E U lhs rhs :=
  sweepCong_sound A E U verified hValid lhsH rhsH hOk

/-- **Closed `Prim64` Evaluator Soundness (`evalPrim64_sound`):**
Every ground `Prim64` expression tree evaluated to `w : UInt64` is `ConvRel`-equivalent to `lit w`. -/
theorem evalPrim64_sound (E : GlobalEnv) (U : UnfoldSet) :
    (fuel : Nat) → (t : ABT) → {w : UInt64} →
    evalPrim64 fuel t = some w →
    ConvRel E U t (mkPrimLit w)
  | 0, _, _, h => by cases h
  | fuel + 1, .bvar _, _, h => by cases h
  | fuel + 1, .node op ks, _, h => by
    cases op with
    | Prim64 p =>
      cases p with
      | lit w₀ =>
        cases ks with
        | nil =>
          injection h with hw; subst hw
          exact .refl _
      | bin bop =>
        cases ks with
        | cons _ a rest =>
          cases rest with
          | cons _ b tail =>
            cases tail with
            | nil =>
              change (match evalPrim64 fuel a, evalPrim64 fuel b with
                | some w₁, some w₂ => some (bop.eval w₁ w₂)
                | _, _ => none) = some _ at h
              cases hA : evalPrim64 fuel a with
              | none => rw [hA] at h; cases h
              | some w₁ =>
                rw [hA] at h
                cases hB : evalPrim64 fuel b with
                | none => rw [hB] at h; cases h
                | some w₂ =>
                  rw [hB] at h
                  injection h with hw; subst hw
                  have hRelA := evalPrim64_sound E U fuel a hA
                  have hRelB := evalPrim64_sound E U fuel b hB
                  exact .trans (.congNode (.Prim64 (.bin bop)) (.cons 0 hRelA (.cons 0 hRelB .nil)))
                    (.prim64Bin bop w₁ w₂)
    | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
    | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | Cut _
    | Const _ | CertCut _ => cases h

/-- **Reflective `.normEval` Soundness (`normEval_sound`):**
Two ground `Prim64` trees evaluating to the same `UInt64` are `ConvRel E U`-convertible. -/
theorem normEval_sound (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (lhs rhs : ABT)
    {w₁ w₂ : UInt64}
    (hL : evalPrim64 fuel lhs = some w₁)
    (hR : evalPrim64 fuel rhs = some w₂)
    (hEq : w₁ = w₂) :
    ConvRel E U lhs rhs := by
  subst hEq
  exact .trans (evalPrim64_sound E U fuel lhs hL) (.symm (evalPrim64_sound E U fuel rhs hR))

private theorem convRel_bin {E : GlobalEnv} {U : UnfoldSet} {op : BinPrim64} {a a' b b' : ABT}
    (hA : ConvRel E U a a') (hB : ConvRel E U b b') :
    ConvRel E U (mkPrimBin op a b) (mkPrimBin op a' b') :=
  .congNode (.Prim64 (.bin op)) (.cons 0 hA (.cons 0 hB .nil))

private theorem convRel_add_zero_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT) :
    ConvRel E U (mkPrimBin .add (mkPrimLit 0) a) a :=
  .trans (.prim64AddComm (mkPrimLit 0) a) (.prim64AddZero a)

private theorem convRel_mul_zero_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT) :
    ConvRel E U (mkPrimBin .mul (mkPrimLit 0) a) (mkPrimLit 0) :=
  .trans (.prim64MulComm (mkPrimLit 0) a) (.prim64MulZero a)

private theorem convRel_mul_one_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT) :
    ConvRel E U (mkPrimBin .mul (mkPrimLit 1) a) a :=
  .trans (.prim64MulComm (mkPrimLit 1) a) (.prim64MulOne a)

private theorem convRel_right_distrib {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT) :
    ConvRel E U (mkPrimBin .mul (mkPrimBin .add a b) c)
                (mkPrimBin .add (mkPrimBin .mul a c) (mkPrimBin .mul b c)) :=
  .trans (.prim64MulComm (mkPrimBin .add a b) c)
    (.trans (.prim64LeftDistrib c a b)
      (convRel_bin (.prim64MulComm c a) (.prim64MulComm c b)))

private theorem convRel_add_swap12 {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT) :
    ConvRel E U (mkPrimBin .add a (mkPrimBin .add b c))
                (mkPrimBin .add b (mkPrimBin .add a c)) :=
  .trans (.symm (.prim64AddAssoc a b c))
    (.trans (convRel_bin (.prim64AddComm a b) (.refl c)) (.prim64AddAssoc b a c))

private theorem convRel_mul_swap12 {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT) :
    ConvRel E U (mkPrimBin .mul a (mkPrimBin .mul b c))
                (mkPrimBin .mul b (mkPrimBin .mul a c)) :=
  .trans (.symm (.prim64MulAssoc a b c))
    (.trans (convRel_bin (.prim64MulComm a b) (.refl c)) (.prim64MulAssoc b a c))

private theorem convRel_mul_swap23 {E : GlobalEnv} {U : UnfoldSet} (a b c d : ABT) :
    ConvRel E U (mkPrimBin .mul (mkPrimBin .mul a b) (mkPrimBin .mul c d))
                (mkPrimBin .mul (mkPrimBin .mul a c) (mkPrimBin .mul b d)) :=
  .trans (.prim64MulAssoc a b (mkPrimBin .mul c d))
    (.trans (convRel_bin (.refl a) (convRel_mul_swap12 b c d))
      (.symm (.prim64MulAssoc a c (mkPrimBin .mul b d))))

private theorem eq_of_monoEq : {m₁ m₂ : List ABT} → monoEq m₁ m₂ = true → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    unfold monoEq at h
    simp only [Bool.and_eq_true] at h
    rw [eq_of_abtEq h.1, eq_of_monoEq h.2]

private theorem eq_of_polyEq : {p₁ p₂ : PrimPoly} → polyEq p₁ p₂ = true → p₁ = p₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (c₁, m₁) :: p₁, (c₂, m₂) :: p₂, h => by
    unfold polyEq at h
    simp only [Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1, eq_of_monoEq h.1.2, eq_of_polyEq h.2]

private theorem insertMonoAtom_sound (E : GlobalEnv) (U : UnfoldSet) (a : ABT) :
    (m : List ABT) →
    ConvRel E U (monoToABT (insertMonoAtom a m)) (mkPrimBin .mul a (monoToABT m))
  | [] => .refl _
  | b :: bs => by
    unfold insertMonoAtom
    cases abtCmp a b with
    | lt | eq => exact .refl _
    | gt =>
      unfold monoToABT
      exact .trans (convRel_bin (.refl b) (insertMonoAtom_sound E U a bs))
        (convRel_mul_swap12 b a (monoToABT bs))

private theorem mulMono_sound (E : GlobalEnv) (U : UnfoldSet) :
    (m₁ m₂ : List ABT) →
    ConvRel E U (monoToABT (mulMono m₁ m₂)) (mkPrimBin .mul (monoToABT m₁) (monoToABT m₂))
  | [], m₂ => .symm (convRel_mul_one_l (monoToABT m₂))
  | a :: as, m₂ =>
    .trans (insertMonoAtom_sound E U a (mulMono as m₂))
      (.trans (convRel_bin (.refl a) (mulMono_sound E U as m₂))
        (.symm (.prim64MulAssoc a (monoToABT as) (monoToABT m₂))))

private theorem addPolyTerm_sound (E : GlobalEnv) (U : UnfoldSet) (c : UInt64) (m : List ABT) :
    (p : PrimPoly) →
    ConvRel E U (polyToABT (addPolyTerm c m p)) (mkPrimBin .add (polyTermToABT c m) (polyToABT p))
  | [] => by
    unfold addPolyTerm
    cases hc : (c == 0) with
    | true =>
      simp only [↓reduceIte]
      have hcz : c = 0 := beq_iff_eq.mp hc
      subst hcz
      exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m)) (.refl _)) (.prim64AddZero _))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .refl _
  | (c₀, m₀) :: rest => by
    unfold addPolyTerm
    cases hc : (c == 0) with
    | true =>
      simp only [↓reduceIte]
      have hcz : c = 0 := beq_iff_eq.mp hc
      subst hcz
      exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m)) (.refl _))
        (convRel_add_zero_l _))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hm : monoEq m m₀ with
      | true =>
        simp only [↓reduceIte]
        have hmeq : m = m₀ := eq_of_monoEq hm
        subst hmeq
        have hCombine :
            ConvRel E U
              (mkPrimBin .add (polyTermToABT (c + c₀) m) (polyToABT rest))
              (mkPrimBin .add (polyTermToABT c m) (polyToABT ((c₀, m) :: rest))) := by
          have hSum : ConvRel E U (mkPrimLit (c + c₀)) (mkPrimBin .add (mkPrimLit c) (mkPrimLit c₀)) :=
            .symm (.prim64Bin .add c c₀)
          have hDist :
              ConvRel E U
                (mkPrimBin .mul (mkPrimLit (c + c₀)) (monoToABT m))
                (mkPrimBin .add (mkPrimBin .mul (mkPrimLit c) (monoToABT m))
                                (mkPrimBin .mul (mkPrimLit c₀) (monoToABT m))) :=
            .trans (convRel_bin hSum (.refl _))
              (convRel_right_distrib (mkPrimLit c) (mkPrimLit c₀) (monoToABT m))
          exact .trans (convRel_bin hDist (.refl (polyToABT rest)))
            (.prim64AddAssoc (polyTermToABT c m) (polyTermToABT c₀ m) (polyToABT rest))
        cases hcz : ((c + c₀) == 0) with
        | true =>
          simp only [↓reduceIte]
          have hz : c + c₀ = 0 := beq_iff_eq.mp hcz
          have hZeroDrop :
              ConvRel E U (polyToABT rest)
                (mkPrimBin .add (polyTermToABT (c + c₀) m) (polyToABT rest)) := by
            rw [hz]
            exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m)) (.refl _))
              (convRel_add_zero_l _))
          exact .trans hZeroDrop hCombine
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hCombine
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlt : monoLt m m₀ with
        | true =>
          simp only [↓reduceIte]
          exact .refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .trans (convRel_bin (.refl _) (addPolyTerm_sound E U c m rest))
            (convRel_add_swap12 (polyTermToABT c₀ m₀) (polyTermToABT c m) (polyToABT rest))

private theorem addPoly_sound (E : GlobalEnv) (U : UnfoldSet) :
    (p₁ p₂ : PrimPoly) →
    ConvRel E U (polyToABT (addPoly p₁ p₂)) (mkPrimBin .add (polyToABT p₁) (polyToABT p₂))
  | [], p₂ => .symm (convRel_add_zero_l (polyToABT p₂))
  | (c, m) :: rest, p₂ =>
    .trans (addPolyTerm_sound E U c m (addPoly rest p₂))
      (.trans (convRel_bin (.refl _) (addPoly_sound E U rest p₂))
        (.symm (.prim64AddAssoc (polyTermToABT c m) (polyToABT rest) (polyToABT p₂))))

private theorem mulPolyTerm_sound (E : GlobalEnv) (U : UnfoldSet) (c : UInt64) (m : List ABT) :
    (p : PrimPoly) →
    ConvRel E U (polyToABT (mulPolyTerm c m p)) (mkPrimBin .mul (polyTermToABT c m) (polyToABT p))
  | [] => .symm (.prim64MulZero (polyTermToABT c m))
  | (c₀, m₀) :: rest => by
    have hHead :
        ConvRel E U (polyTermToABT (c * c₀) (mulMono m m₀))
          (mkPrimBin .mul (polyTermToABT c m) (polyTermToABT c₀ m₀)) := by
      have hCoeff : ConvRel E U (mkPrimLit (c * c₀)) (mkPrimBin .mul (mkPrimLit c) (mkPrimLit c₀)) :=
        .symm (.prim64Bin .mul c c₀)
      exact .trans (convRel_bin hCoeff (mulMono_sound E U m m₀))
        (.symm (convRel_mul_swap23 (mkPrimLit c) (monoToABT m) (mkPrimLit c₀) (monoToABT m₀)))
    exact .trans (addPolyTerm_sound E U (c * c₀) (mulMono m m₀) (mulPolyTerm c m rest))
      (.trans (convRel_bin hHead (mulPolyTerm_sound E U c m rest))
        (.symm (.prim64LeftDistrib (polyTermToABT c m) (polyTermToABT c₀ m₀) (polyToABT rest))))

private theorem mulPoly_sound (E : GlobalEnv) (U : UnfoldSet) :
    (p₁ p₂ : PrimPoly) →
    ConvRel E U (polyToABT (mulPoly p₁ p₂)) (mkPrimBin .mul (polyToABT p₁) (polyToABT p₂))
  | [], p₂ => .symm (convRel_mul_zero_l (polyToABT p₂))
  | (c, m) :: rest, p₂ =>
    .trans (addPoly_sound E U (mulPolyTerm c m p₂) (mulPoly rest p₂))
      (.trans (convRel_bin (mulPolyTerm_sound E U c m p₂) (mulPoly_sound E U rest p₂))
        (.symm (convRel_right_distrib (polyTermToABT c m) (polyToABT rest) (polyToABT p₂))))

/-- **Polynomial Normalization Soundness (`normPoly_sound`):**
Every `ABT` term `t` is `ConvRel E U`-convertible to the reification `polyToABT (normPoly t)`
of its canonical commutative-ring polynomial normal form. -/
theorem normPoly_sound (E : GlobalEnv) (U : UnfoldSet) :
    (t : ABT) → ConvRel E U t (polyToABT (normPoly t))
  | .bvar i =>
    .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
  | .node op ks =>
    match op, ks with
    | .Prim64 (.lit w), .nil => by
      have hT := addPolyTerm_sound E U w [] []
      have hSimpl : ConvRel E U
          (mkPrimBin .add (mkPrimBin .mul (mkPrimLit w) (mkPrimLit 1)) (mkPrimLit 0))
          (mkPrimLit w) :=
        .trans (.prim64AddZero _) (.prim64MulOne _)
      exact .trans (.symm hSimpl) (.symm hT)
    | .Prim64 (.bin .add), .cons 0 a (.cons 0 b .nil) =>
      .trans (convRel_bin (normPoly_sound E U a) (normPoly_sound E U b))
        (.symm (addPoly_sound E U (normPoly a) (normPoly b)))
    | .Prim64 (.bin .mul), .cons 0 a (.cons 0 b .nil) =>
      .trans (convRel_bin (normPoly_sound E U a) (normPoly_sound E U b))
        (.symm (mulPoly_sound E U (normPoly a) (normPoly b)))
    | .Prim64 (.bin .sub), .cons 0 a (.cons 0 b .nil) => by
      have hSub : ConvRel E U (mkPrimBin .sub a b)
          (mkPrimBin .add a (mkPrimBin .mul (mkPrimLit (0 - 1)) b)) :=
        .prim64SubAsAddNeg a b
      have hNegTerm : ConvRel E U (mkPrimLit (0 - 1)) (polyTermToABT (0 - 1) []) :=
        .symm (.prim64MulOne (mkPrimLit (0 - 1)))
      have hNegB : ConvRel E U (mkPrimBin .mul (mkPrimLit (0 - 1)) b)
          (polyToABT (mulPolyTerm (0 - 1) [] (normPoly b))) :=
        .trans (convRel_bin hNegTerm (normPoly_sound E U b))
          (.symm (mulPolyTerm_sound E U (0 - 1) [] (normPoly b)))
      exact .trans hSub
        (.trans (convRel_bin (normPoly_sound E U a) hNegB)
          (.symm (addPoly_sound E U (normPoly a) (mulPolyTerm (0 - 1) [] (normPoly b)))))
    | .Prim64 (.bin .bitXor), _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Prim64 (.bin .bitAnd), _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Univ _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Hom, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Coh _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Data _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Con _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .ElimPos _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Codata _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Cocase _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Obs _ _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Isect _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Shift _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Cut _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .Const _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))
    | .CertCut _, _ =>
      .symm (.trans (.prim64AddZero _) (.trans (convRel_mul_one_l _) (.prim64MulOne _)))

/-- **Reflective `.normPolyEq` Soundness (`normPolyEq_sound`):**
Two `ABT` terms whose canonical commutative-ring polynomials agree are `ConvRel E U`-convertible. -/
theorem normPolyEq_sound (E : GlobalEnv) (U : UnfoldSet) (lhs rhs : ABT)
    (hEq : polyEq (normPoly lhs) (normPoly rhs) = true) :
    ConvRel E U lhs rhs := by
  have hSame : normPoly lhs = normPoly rhs := eq_of_polyEq hEq
  have hL := normPoly_sound E U lhs
  have hR := normPoly_sound E U rhs
  rw [hSame] at hL
  exact .trans hL (.symm hR)

private theorem checkConvTapeKids_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs) :
    {ks : List Nat} → (ks₁ ks₂ : ScopedKids ks) → (idxs : List Nat) →
    checkConvTapeKids A verified ks₁ ks₂ idxs = true →
    ConvRelKids E U ks₁ ks₂
  | _, .nil, .nil, [], _ => .nil
  | _, .nil, .nil, _ :: _, h => by cases h
  | _, .cons _ _ _, .cons _ _ _, [], h => by cases h
  | _, .cons k b₁ r₁, .cons _ b₂ r₂, idx :: restIdxs, h => by
    change (match verified[idx]? with
      | none => false
      | some (cL, cR) =>
        match arenaGet? A cL, arenaGet? A cR with
        | some tL, some tR =>
          (tL == b₁) && (tR == b₂) && checkConvTapeKids A verified r₁ r₂ restIdxs
        | _, _ => false) = true at h
    cases hGet : verified[idx]? with
    | none => rw [hGet] at h; cases h
    | some pair =>
      rcases pair with ⟨cL, cR⟩
      rw [hGet] at h
      dsimp only at h
      cases hL : arenaGet? A cL with
      | none => rw [hL] at h; cases h
      | some tL =>
        rw [hL] at h
        cases hR : arenaGet? A cR with
        | none => rw [hR] at h; cases h
        | some tR =>
          rw [hR] at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hEqL, hEqR⟩, hTail⟩ := h
          obtain ⟨lhs, rhs, hAL, hAR, hRel⟩ := hValid idx (cL, cR) hGet
          rw [hL] at hAL; injection hAL with h1; subst h1
          rw [hR] at hAR; injection hAR with h2; subst h2
          rw [← eq_of_abtEq hEqL, ← eq_of_abtEq hEqR]
          exact .cons k hRel (checkConvTapeKids_sound A E U verified hValid r₁ r₂ restIdxs hTail)

private theorem checkConvTapeStep_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs)
    (step : ConvTapeStep) {p : Nat × Nat}
    (hStep : checkConvTapeStep A E U verified step = some p) :
    ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs := by
  cases step with
  | refl nodeH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hGet : arenaGet? A nodeH with
    | none => rw [hGet] at hStep; cases hStep
    | some t =>
      rw [hGet] at hStep
      injection hStep with hp; subst hp
      exact ⟨t, t, hGet, hGet, .refl t⟩
  | symm prevIdx =>
    dsimp only [checkConvTapeStep] at hStep
    cases hGet : verified[prevIdx]? with
    | none => rw [hGet] at hStep; cases hStep
    | some q =>
      rcases q with ⟨aH, bH⟩
      rw [hGet] at hStep
      injection hStep with hp; subst hp
      obtain ⟨a, b, hA, hB, hRel⟩ := hValid prevIdx (aH, bH) hGet
      exact ⟨b, a, hB, hA, .symm hRel⟩
  | trans leftIdx rightIdx =>
    dsimp only [checkConvTapeStep] at hStep
    cases hL : verified[leftIdx]? with
    | none => rw [hL] at hStep; cases hStep
    | some qL =>
      rcases qL with ⟨aH, b1H⟩
      rw [hL] at hStep
      cases hR : verified[rightIdx]? with
      | none => rw [hR] at hStep; cases hStep
      | some qR =>
        rcases qR with ⟨b2H, cH⟩
        rw [hR] at hStep
        dsimp only at hStep
        cases hEq : (b1H == b2H) with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          have hSameH : b1H = b2H := beq_iff_eq.mp hEq
          subst hSameH
          obtain ⟨a, b₁, hA, hB1, hRelL⟩ := hValid leftIdx (aH, b1H) hL
          obtain ⟨b₂, c, hB2, hC, hRelR⟩ := hValid rightIdx (b1H, cH) hR
          rw [hB1] at hB2; injection hB2 with hEqB; subst hEqB
          exact ⟨a, c, hA, hC, .trans hRelL hRelR⟩
  | congKids op lhsH rhsH childTapeIdxs =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some tL =>
      rw [hAL] at hStep
      cases tL with
      | bvar _ => cases hStep
      | node op₁ ks₁ =>
        cases hAR : arenaGet? A rhsH with
        | none => rw [hAR] at hStep; cases hStep
        | some tR =>
          rw [hAR] at hStep
          cases tR with
          | bvar _ => cases hStep
          | node op₂ ks₂ =>
            dsimp only at hStep
            by_cases h1 : op₁ = op
            · subst op
              simp only [↓reduceDIte] at hStep
              by_cases h2 : op₂ = op₁
              · subst op₂
                simp only [↓reduceDIte] at hStep
                cases hKids : checkConvTapeKids A verified ks₁ ks₂ childTapeIdxs with
                | false => simp [hKids] at hStep
                | true =>
                  simp only [hKids, ↓reduceIte, Option.some.injEq] at hStep
                  subst hStep
                  exact ⟨.node op₁ ks₁, .node op₁ ks₂, hAL, hAR,
                    .congNode op₁ (checkConvTapeKids_sound A E U verified hValid ks₁ ks₂ childTapeIdxs hKids)⟩
              · simp [h2] at hStep
            · simp [h1] at hStep
  | betaCut pol lhsH rhsH prodH tyH consBodyH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hP : arenaGet? A prodH with
    | none => rw [hP] at hStep; cases hStep
    | some prod =>
      rw [hP] at hStep
      cases hT : arenaGet? A tyH with
      | none => rw [hT] at hStep; cases hStep
      | some ty =>
        rw [hT] at hStep
        cases hC : arenaGet? A consBodyH with
        | none => rw [hC] at hStep; cases hStep
        | some consBody =>
          rw [hC] at hStep
          cases hAL : arenaGet? A lhsH with
          | none => rw [hAL] at hStep; cases hStep
          | some lhs =>
            rw [hAL] at hStep
            cases hAR : arenaGet? A rhsH with
            | none => rw [hAR] at hStep; cases hStep
            | some rhs =>
              rw [hAR] at hStep
              dsimp only at hStep
              cases hEq : ((lhs == ABT.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil)))) &&
                           (rhs == substAt 0 prod consBody)) with
              | false => simp [hEq] at hStep
              | true =>
                simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                simp only [Bool.and_eq_true] at hEq
                rw [eq_of_abtEq hEq.1] at hAL
                rw [eq_of_abtEq hEq.2] at hAR
                exact ⟨_, _, hAL, hAR, .betaCut pol prod ty consBody⟩
  | deltaUnfold sym lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hDef : E sym.id with
    | none => rw [hDef] at hStep; cases hStep
    | some entry =>
      rcases entry with ⟨body, envSealed⟩
      rw [hDef] at hStep
      cases hAL : arenaGet? A lhsH with
      | none => rw [hAL] at hStep; cases hStep
      | some lhs =>
        rw [hAL] at hStep
        cases hAR : arenaGet? A rhsH with
        | none => rw [hAR] at hStep; cases hStep
        | some rhs =>
          rw [hAR] at hStep
          dsimp only at hStep
          cases hCond : (((if envSealed then U sym.id else true) &&
                          (lhs == ABT.node (.Const sym) .nil)) && (rhs == body)) with
          | false => rw [hCond] at hStep; cases hStep
          | true =>
            simp only [hCond, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            simp only [Bool.and_eq_true] at hCond
            obtain ⟨⟨hAllow, hEqL⟩, hEqR⟩ := hCond
            rw [eq_of_abtEq hEqL] at hAL
            rw [eq_of_abtEq hEqR] at hAR
            exact ⟨_, _, hAL, hAR, .deltaUnfold sym body envSealed hDef hAllow⟩
  | prim64Bin op w₁ w₂ lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEq : ((lhs == ABT.node (.Prim64 (.bin op))
                              (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
                                (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil))) &&
                     (rhs == ABT.node (.Prim64 (.lit (op.eval w₁ w₂))) .nil)) with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          simp only [Bool.and_eq_true] at hEq
          rw [eq_of_abtEq hEq.1] at hAL
          rw [eq_of_abtEq hEq.2] at hAR
          exact ⟨_, _, hAL, hAR, .prim64Bin op w₁ w₂⟩
  | sweepCong lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hSw : checkSweepCong A verified lhsH rhsH with
    | false => simp [hSw] at hStep
    | true =>
      simp only [hSw, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact sweepCong_sound A E U verified hValid lhsH rhsH hSw
  | normEval lhsH rhsH fuel =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEL : evalPrim64 fuel lhs with
        | none => rw [hEL] at hStep; cases hStep
        | some w₁ =>
          rw [hEL] at hStep
          cases hER : evalPrim64 fuel rhs with
          | none => rw [hER] at hStep; cases hStep
          | some w₂ =>
            rw [hER] at hStep
            dsimp only at hStep
            cases hEq : (w₁ == w₂) with
            | false => simp [hEq] at hStep
            | true =>
              simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
              subst hStep
              exact ⟨lhs, rhs, hAL, hAR, normEval_sound E U fuel lhs rhs hEL hER (beq_iff_eq.mp hEq)⟩
  | normPolyEq lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEq : polyEq (normPoly lhs) (normPoly rhs) with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          exact ⟨lhs, rhs, hAL, hAR, normPolyEq_sound E U lhs rhs hEq⟩

private theorem runConvTapeLoop_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) :
    (rem : Nat) → (verified finalArr : Array (Nat × Nat)) →
    (∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs) →
    runConvTapeLoop A E U tape rem verified = some finalArr →
    ∀ (idx : Nat) (p : Nat × Nat), finalArr[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs
  | 0, verified, finalArr, hValid, hRun => by
    unfold runConvTapeLoop at hRun
    injection hRun with hEq; subst hEq
    exact hValid
  | rem + 1, verified, finalArr, hValid, hRun => by
    unfold runConvTapeLoop at hRun
    dsimp only at hRun
    cases hTape : tape[tape.size - (rem + 1)]? with
    | none => rw [hTape] at hRun; cases hRun
    | some step =>
      rw [hTape] at hRun
      dsimp only at hRun
      cases hStep : checkConvTapeStep A E U verified step with
      | none => rw [hStep] at hRun; cases hRun
      | some pair =>
        rw [hStep] at hRun
        have hPairSound := checkConvTapeStep_sound A E U verified hValid step hStep
        have hPushValid : ∀ (idx : Nat) (p : Nat × Nat), (verified.push pair)[idx]? = some p →
            ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs := by
          intro idx p hIdx
          by_cases hLt : idx < verified.size
          · rw [Array.getElem?_push_lt hLt, ← Array.getElem?_eq_getElem hLt] at hIdx
            exact hValid idx p hIdx
          · by_cases hEq : idx = verified.size
            · subst hEq
              rw [Array.getElem?_push_size] at hIdx
              injection hIdx with hp; subst hp
              exact hPairSound
            · have hGt : verified.size < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hEq)
              have hGe : (verified.push pair).size ≤ idx := by
                simp only [Array.size_push]; omega
              rw [Array.getElem?_eq_none hGe] at hIdx
              cases hIdx
        exact runConvTapeLoop_sound A E U tape rem (verified.push pair) finalArr hPushValid hRun

/-- **$O(|C|)$ Bottom-Up Conversion Tape Soundness (`checkConvTape_sound`):**
Every `(lhsH, rhsH)` handle pair accepted by `checkConvTape` resolves in `A : CamArena` to
valid terms `(lhs, rhs)` satisfying `ConvRel E U lhs rhs` — verified in a single linear pass
with `0` exponential diamond re-traversal. -/
theorem checkConvTape_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) {lhsH rhsH : Nat}
    (hOk : checkConvTape A E U tape = some (lhsH, rhsH)) :
    ∃ lhs rhs,
      arenaGet? A lhsH = some lhs ∧
      arenaGet? A rhsH = some rhs ∧
      ConvRel E U lhs rhs := by
  unfold checkConvTape at hOk
  cases hLoop : runConvTapeLoop A E U tape tape.size #[] with
  | none => rw [hLoop] at hOk; cases hOk
  | some finalArr =>
    rw [hLoop] at hOk
    have hEmptyValid : ∀ (idx : Nat) (p : Nat × Nat), (#[] : Array (Nat × Nat))[idx]? = some p →
        ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs := by
      intro idx p h; cases h
    have hAll := runConvTapeLoop_sound A E U tape tape.size #[] finalArr hEmptyValid hLoop
    unfold Array.back? at hOk
    exact hAll (finalArr.size - 1) (lhsH, rhsH) hOk

/-- 5-node concrete `CamArena` hosting a shared diamond conversion `(2 + 3) + (2 + 3) ↝ 5 + 5 ↝ 10`. -/
@[expose] def diamondConvArena : CamArena where
  size := 5
  nodeAt := fun i =>
    let lit2 : ABT := .node (.Prim64 (.lit 2)) .nil
    let lit3 : ABT := .node (.Prim64 (.lit 3)) .nil
    let lit5 : ABT := .node (.Prim64 (.lit 5)) .nil
    let lit10 : ABT := .node (.Prim64 (.lit 10)) .nil
    let add23 : ABT := .node (.Prim64 (.bin .add)) (.cons 0 lit2 (.cons 0 lit3 .nil))
    let add55 : ABT := .node (.Prim64 (.bin .add)) (.cons 0 lit5 (.cons 0 lit5 .nil))
    let addDiamond : ABT := .node (.Prim64 (.bin .add)) (.cons 0 add23 (.cons 0 add23 .nil))
    match i.val with
    | 0 => add23
    | 1 => lit5
    | 2 => addDiamond
    | 3 => add55
    | _ => lit10
  noDupNodes := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => cases hEq
    | _ + 5, _ => omega
    | _, _ + 5 => omega

/-- **Closed Non-Degenerate Diamond-Sharing Witness (`convTape_diamond_sharing_witness`):**
Step 0 verifies `2 + 3 ↝ 5` ONCE; Step 1 reuses Step 0 **twice** (`[0, 0]`) via $O(1)$ array lookup
to prove `(2 + 3) + (2 + 3) ↝ 5 + 5`; Step 2 proves `5 + 5 ↝ 10`; Step 3 links them by $O(1)$
handle equality (`3 == 3`) to establish `ConvRel (fun _ => none) (fun _ => false) (2+3)+(2+3) 10`. -/
theorem convTape_diamond_sharing_witness :
    let tape : Array ConvTapeStep :=
      #[ .prim64Bin .add 2 3 0 1,
         .congKids (.Prim64 (.bin .add)) 2 3 [0, 0],
         .prim64Bin .add 5 5 3 4,
         .trans 1 2 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have h0 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[]
        (.prim64Bin .add 2 3 0 1) = some (0, 1) := by
    unfold checkConvTapeStep; dsimp only
    have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
    have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
    rw [hA0, hA1]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨0, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 2)) .nil) (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨1, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 2 3))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h1 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1)]
        (.congKids (.Prim64 (.bin .add)) 2 3 [0, 0]) = some (2, 3) := by
    unfold checkConvTapeStep; dsimp only
    let add23 : ABT := diamondConvArena.nodeAt ⟨0, by decide⟩
    let lit5  : ABT := diamondConvArena.nodeAt ⟨1, by decide⟩
    have hA2 : arenaGet? diamondConvArena 2 =
        some (ABT.node (.Prim64 (.bin .add)) (.cons 0 add23 (.cons 0 add23 .nil))) := rfl
    have hA3 : arenaGet? diamondConvArena 3 =
        some (ABT.node (.Prim64 (.bin .add)) (.cons 0 lit5 (.cons 0 lit5 .nil))) := rfl
    rw [hA2, hA3]
    simp only [↓reduceDIte]
    have hKids :
        checkConvTapeKids diamondConvArena #[(0, 1)]
          (.cons 0 add23 (.cons 0 add23 .nil))
          (.cons 0 lit5 (.cons 0 lit5 .nil))
          [0, 0] = true := by
      have hG0 : (#[(0, 1)] : Array (Nat × Nat))[0]? = some (0, 1) := rfl
      have hA0 : arenaGet? diamondConvArena 0 = some add23 := rfl
      have hA1 : arenaGet? diamondConvArena 1 = some lit5 := rfl
      have he0 : (add23 == add23) = true := abtEq_refl _
      have he1 : (lit5 == lit5) = true := abtEq_refl _
      change (match (#[(0, 1)] : Array (Nat × Nat))[0]? with
        | none => false
        | some (cL, cR) =>
          match arenaGet? diamondConvArena cL, arenaGet? diamondConvArena cR with
          | some tL, some tR =>
            (tL == add23) && (tR == lit5) &&
              checkConvTapeKids diamondConvArena #[(0, 1)] (.cons 0 add23 .nil) (.cons 0 lit5 .nil) [0]
          | _, _ => false) = true
      rw [hG0]; dsimp only; rw [hA0, hA1]; dsimp only; rw [he0, he1]
      simp only [Bool.and_self, Bool.true_and]
      change (match (#[(0, 1)] : Array (Nat × Nat))[0]? with
        | none => false
        | some (cL, cR) =>
          match arenaGet? diamondConvArena cL, arenaGet? diamondConvArena cR with
          | some tL, some tR =>
            (tL == add23) && (tR == lit5) &&
              checkConvTapeKids diamondConvArena #[(0, 1)] .nil .nil []
          | _, _ => false) = true
      rw [hG0]; dsimp only; rw [hA0, hA1]; dsimp only; rw [he0, he1]
      rfl
    exact ite_eq_left_iff.mpr (fun hF => absurd hKids hF)
  have h2 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3)]
        (.prim64Bin .add 5 5 3 4) = some (3, 4) := by
    unfold checkConvTapeStep; dsimp only
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    have hA4 : arenaGet? diamondConvArena 4 = some (diamondConvArena.nodeAt ⟨4, by decide⟩) := rfl
    rw [hA3, hA4]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨3, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 5)) .nil) (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨4, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 5 5))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h3 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3), (3, 4)]
        (.trans 1 2) = some (2, 4) := rfl
  let tape : Array ConvTapeStep :=
    #[ .prim64Bin .add 2 3 0 1,
       .congKids (.Prim64 (.bin .add)) 2 3 [0, 0],
       .prim64Bin .add 5 5 3 4,
       .trans 1 2 ]
  have ht0 : tape[tape.size - 4]? = some (.prim64Bin .add 2 3 0 1) := rfl
  have ht1 : tape[tape.size - 3]? = some (.congKids (.Prim64 (.bin .add)) 2 3 [0, 0]) := rfl
  have ht2 : tape[tape.size - 2]? = some (.prim64Bin .add 5 5 3 4) := rfl
  have ht3 : tape[tape.size - 1]? = some (.trans 1 2) := rfl
  have hp1 : (#[] : Array (Nat × Nat)).push (0, 1) = #[(0, 1)] := rfl
  have hp2 : (#[(0, 1)] : Array (Nat × Nat)).push (2, 3) = #[(0, 1), (2, 3)] := rfl
  have hp3 : (#[(0, 1), (2, 3)] : Array (Nat × Nat)).push (3, 4) = #[(0, 1), (2, 3), (3, 4)] := rfl
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) := by
    unfold checkConvTape
    change (match runConvTapeLoop diamondConvArena (fun _ => none) (fun _ => false) tape 4 #[] with
      | none => none
      | some verified => verified.back?) = some (2, 4)
    unfold runConvTapeLoop; dsimp only; rw [ht0]; dsimp only; rw [h0]; dsimp only; rw [hp1]
    unfold runConvTapeLoop; dsimp only; rw [ht1]; dsimp only; rw [h1]; dsimp only; rw [hp2]
    unfold runConvTapeLoop; dsimp only; rw [ht2]; dsimp only; rw [h2]; dsimp only; rw [hp3]
    unfold runConvTapeLoop; dsimp only; rw [ht3]; dsimp only; rw [h3]; dsimp only
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  have hL2 : lhs = diamondConvArena.nodeAt ⟨2, by decide⟩ := by
    unfold arenaGet? at hL
    have hlt : 2 < diamondConvArena.size := by decide
    simp only [hlt, ↓reduceDIte, Option.some.injEq] at hL
    exact hL.symm
  have hR4 : rhs = diamondConvArena.nodeAt ⟨4, by decide⟩ := by
    unfold arenaGet? at hR
    have hlt : 4 < diamondConvArena.size := by decide
    simp only [hlt, ↓reduceDIte, Option.some.injEq] at hR
    exact hR.symm
  rw [← hL2, ← hR4]
  exact hRel

/-- **Closed `.sweepCong` Witness (`convTape_sweepCong_diamond_witness`):**
Replaces `.congKids` + `.refl` boilerplate on `diamondConvArena` with ONE `.sweepCong 2 3` opcode
after verifying `2 + 3 ↝ 5` once. -/
theorem convTape_sweepCong_diamond_witness :
    let tape : Array ConvTapeStep :=
      #[ .prim64Bin .add 2 3 0 1,
         .sweepCong 2 3,
         .prim64Bin .add 5 5 3 4,
         .trans 1 2 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have h0 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[]
        (.prim64Bin .add 2 3 0 1) = some (0, 1) := by
    unfold checkConvTapeStep; dsimp only
    have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
    have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
    rw [hA0, hA1]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨0, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 2)) .nil) (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨1, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 2 3))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have hSw : checkSweepCong diamondConvArena #[(0, 1)] 2 3 = true := by
    unfold checkSweepCong
    have hA2 : arenaGet? diamondConvArena 2 = some (diamondConvArena.nodeAt ⟨2, by decide⟩) := rfl
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    rw [hA2, hA3]; dsimp only
    have hCong23 : abtCongUnderUF diamondConvArena (ufSeedPairs diamondConvArena #[(0, 1)])
        (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) = true := by
      have hSeed : ufSeedPairs diamondConvArena #[(0, 1)] = #[1, 1, 2, 3, 4] := rfl
      rw [hSeed]
      have hKid : abtCongUnderUF diamondConvArena #[1, 1, 2, 3, 4]
          (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = true := by
        unfold abtCongUnderUF
        have hNe : abtEq (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = false := by
          cases h : abtEq (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) with
          | false => rfl
          | true => cases eq_of_abtEq h
        rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hF0 : findArenaHandle diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) = some 0 := by
          change findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 5 = some 0
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 0 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨0, by decide⟩) = true then some 0
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 4
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 4) = some 0
          have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
          rw [hA0]; dsimp only; rw [abtEq_refl]; rfl
        have hF1 : findArenaHandle diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) = some 1 := by
          change findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 5 = some 1
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 0 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨1, by decide⟩) = true then some 0
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 4
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 4) = some 1
          have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
          have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
          rw [hA0]; dsimp only; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 1 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨1, by decide⟩) = true then some 1
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 3
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 3) = some 1
          rw [hA1]; dsimp only; rw [abtEq_refl]; rfl
        have hHit01 : ufHitCond diamondConvArena #[1, 1, 2, 3, 4]
            (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = true := by
          unfold ufHitCond; rw [hF0, hF1]; rfl
        rw [hHit01]; rfl
      unfold abtCongUnderUF
      have hNe23 : abtEq (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) = false := by
        cases h : abtEq (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) with
        | false => rfl
        | true => cases eq_of_abtEq h
      rw [hNe23]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases ufHitCond diamondConvArena #[1, 1, 2, 3, 4]
          (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hN2 : diamondConvArena.nodeAt ⟨2, by decide⟩ =
            ABT.node (.Prim64 (.bin .add))
              (.cons 0 (diamondConvArena.nodeAt ⟨0, by decide⟩)
                (.cons 0 (diamondConvArena.nodeAt ⟨0, by decide⟩) .nil)) := rfl
        have hN3 : diamondConvArena.nodeAt ⟨3, by decide⟩ =
            ABT.node (.Prim64 (.bin .add))
              (.cons 0 (diamondConvArena.nodeAt ⟨1, by decide⟩)
                (.cons 0 (diamondConvArena.nodeAt ⟨1, by decide⟩) .nil)) := rfl
        rw [hN2, hN3]
        simp only [↓reduceDIte]
        have hStep1 :
            ∀ {ks : List Nat} (k : Nat) (b₁ b₂ : ABT) (r₁ r₂ : ScopedKids ks),
              abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] (.cons k b₁ r₁) (.cons k b₂ r₂) =
                (abtCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] b₁ b₂ &&
                 abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] r₁ r₂) := by
          intro ks k b₁ b₂ r₁ r₂; rfl
        have hStep0 : abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] .nil .nil = true := rfl
        exact (hStep1 0 _ _ _ _).trans
          (by rw [hKid, Bool.true_and]; exact (hStep1 0 _ _ _ _).trans (by rw [hKid, hStep0]; rfl))
    simp only [hCong23, Bool.or_true, Bool.true_or]
  have h1 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1)]
        (.sweepCong 2 3) = some (2, 3) := by
    unfold checkConvTapeStep; dsimp only; rw [hSw]; rfl
  have h2 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3)]
        (.prim64Bin .add 5 5 3 4) = some (3, 4) := by
    unfold checkConvTapeStep; dsimp only
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    have hA4 : arenaGet? diamondConvArena 4 = some (diamondConvArena.nodeAt ⟨4, by decide⟩) := rfl
    rw [hA3, hA4]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨3, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 5)) .nil) (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨4, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 5 5))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h3 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3), (3, 4)]
        (.trans 1 2) = some (2, 4) := rfl
  let tape : Array ConvTapeStep :=
    #[ .prim64Bin .add 2 3 0 1,
       .sweepCong 2 3,
       .prim64Bin .add 5 5 3 4,
       .trans 1 2 ]
  have ht0 : tape[tape.size - 4]? = some (.prim64Bin .add 2 3 0 1) := rfl
  have ht1 : tape[tape.size - 3]? = some (.sweepCong 2 3) := rfl
  have ht2 : tape[tape.size - 2]? = some (.prim64Bin .add 5 5 3 4) := rfl
  have ht3 : tape[tape.size - 1]? = some (.trans 1 2) := rfl
  have hp1 : (#[] : Array (Nat × Nat)).push (0, 1) = #[(0, 1)] := rfl
  have hp2 : (#[(0, 1)] : Array (Nat × Nat)).push (2, 3) = #[(0, 1), (2, 3)] := rfl
  have hp3 : (#[(0, 1), (2, 3)] : Array (Nat × Nat)).push (3, 4) = #[(0, 1), (2, 3), (3, 4)] := rfl
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) := by
    unfold checkConvTape
    change (match runConvTapeLoop diamondConvArena (fun _ => none) (fun _ => false) tape 4 #[] with
      | none => none
      | some verified => verified.back?) = some (2, 4)
    unfold runConvTapeLoop; dsimp only; rw [ht0]; dsimp only; rw [h0]; dsimp only; rw [hp1]
    unfold runConvTapeLoop; dsimp only; rw [ht1]; dsimp only; rw [h1]; dsimp only; rw [hp2]
    unfold runConvTapeLoop; dsimp only; rw [ht2]; dsimp only; rw [h2]; dsimp only; rw [hp3]
    unfold runConvTapeLoop; dsimp only; rw [ht3]; dsimp only; rw [h3]; dsimp only
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL2⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR4⟩ := arenaGet?_some_lt hR
  rw [hL2, hR4]
  exact hRel

/-- **Closed 1-Step `.normEval` Collapse Witness (`convTape_normEval_witness`):**
Collapses the entire `(2 + 3) + (2 + 3) ↝ 10` diamond derivation into ONE `.normEval 2 4 4` step. -/
theorem convTape_normEval_witness :
    let tape : Array ConvTapeStep := #[ .normEval 2 4 4 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) #[ .normEval 2 4 4 ] =
        some (2, 4) := by
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL2⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR4⟩ := arenaGet?_some_lt hR
  rw [hL2, hR4]
  exact hRel

/-- 2-node symbolic `CamArena` hosting open ring terms `(x + y) * z` and `z * y + z * x` over
opaque variables `.bvar 0, .bvar 1, .bvar 2`. -/
@[expose] def polyRingArena : CamArena where
  size := 2
  nodeAt := fun i =>
    let x : ABT := .bvar 0
    let y : ABT := .bvar 1
    let z : ABT := .bvar 2
    let lhs : ABT := mkPrimBin .mul (mkPrimBin .add x y) z
    let rhs : ABT := mkPrimBin .add (mkPrimBin .mul z y) (mkPrimBin .mul z x)
    match i.val with
    | 0 => lhs
    | _ => rhs
  noDupNodes := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => cases hEq
    | _ + 2, _ => omega
    | _, _ + 2 => omega

/-- **Closed 1-Step `.normPolyEq` Ring Witness (`convTape_normPolyEq_witness`):**
Proves open symbolic ring identity `(x + y) * z ≡ z * y + z * x` in ONE `.normPolyEq 0 1` opcode. -/
theorem convTape_normPolyEq_witness :
    let tape : Array ConvTapeStep := #[ .normPolyEq 0 1 ]
    checkConvTape polyRingArena (fun _ => none) (fun _ => false) tape = some (0, 1) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (polyRingArena.nodeAt ⟨0, by decide⟩)
      (polyRingArena.nodeAt ⟨1, by decide⟩) := by
  have hOk :
      checkConvTape polyRingArena (fun _ => none) (fun _ => false) #[ .normPolyEq 0 1 ] =
        some (0, 1) := by
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound polyRingArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL0⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR1⟩ := arenaGet?_some_lt hR
  rw [hL0, hR1]
  exact hRel

/-! ## 6. `CamHandle`-Indexed `GroundArena` & `ArenaDerivTape` (`8 B` Bindings, `0` Fuel) -/

/-- One hash-consed ground term node inside a `GroundArena`: stores its symbol tag and flat
`Array Nat` of child handles (`c < nodeIdx` topological acyclicity). -/
structure GroundNode where
  symTag       : Nat
  childHandles : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- Flat hash-consed arena of ground terms: structural equality of two arbitrarily deep
ground terms reduces to ONE `Nat` handle comparison `h₁ == h₂` (`0` tree copying). -/
structure GroundArena where
  nodes : Array GroundNode
  deriving DecidableEq, Repr, Inhabited

/-- Check all child handles in a list are strictly `< idx`. -/
@[expose] def allHandlesLt (idx : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => decide (c < idx) && allHandlesLt idx cs

/-- Check topological acyclicity of all child handles in `G` (`∀ i, ∀ c ∈ G.nodes[i].childHandles, c < i`)
in one linear pass. -/
@[expose] def groundArenaWellFormedLoop (G : GroundArena) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let idx := G.nodes.size - (rem + 1)
    match G.nodes[idx]? with
    | none => false
    | some nd =>
      allHandlesLt idx nd.childHandles.toList && groundArenaWellFormedLoop G rem

@[expose] def groundArenaWellFormed (G : GroundArena) : Bool :=
  groundArenaWellFormedLoop G G.nodes.size

/-- Structurally recursive `List` option-mapper (avoids `WellFounded.fix` so `rfl` reduces cleanly). -/
@[expose] def mapOptionList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOptionList f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- Fuel-bounded canonical decoder from a `GroundArena` handle `h` to a `GroundTerm`,
enforcing strict topological child descent `c < parentH` (pure structural recursion on `fuel`). -/
@[expose] def groundArenaDecodeAt (G : GroundArena) : Nat → Nat → Option GroundTerm
  | 0, _ => none
  | fuel + 1, h =>
    match G.nodes[h]? with
    | none => none
    | some nd =>
      match mapOptionList (fun c => if c < h then groundArenaDecodeAt G fuel c else none)
              nd.childHandles.toList with
      | some args => some (.sym nd.symTag args)
      | none => none

/-- Canonical fuel-free decoder `groundArenaDecode : GroundArena → Nat → Option GroundTerm`. -/
@[expose] def groundArenaDecode (G : GroundArena) (h : Nat) : Option GroundTerm :=
  groundArenaDecodeAt G (h + 1) h

/-- Compact handle-indexed metavariable substitution (`8 B` per `(varId, groundHandle)` binding,
zero recursive `GroundTerm` spine copying). -/
abbrev HandleSubst := List (Nat × Nat)

@[expose] def lookupHandle : HandleSubst → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else lookupHandle rest q

mutual
  /-- Match a schematic `SchemaTerm` directly against a `GroundArena` handle `h` using `σ : HandleSubst`:
  metavariables `?v` check ONE handle comparison `boundH == h` without traversing the ground tree. -/
  @[expose] def matchSchemaHandle (G : GroundArena) (σ : HandleSubst) :
      SchemaTerm → Nat → Bool
    | .mvar v, h =>
      match lookupHandle σ v with
      | some boundH => (boundH == h) && decide (h < G.nodes.size)
      | none => false
    | .sym tag args, h =>
      match G.nodes[h]? with
      | none => false
      | some nd =>
        (nd.symTag == tag) && matchSchemaHandleList G σ h args nd.childHandles.toList

  @[expose] def matchSchemaHandleList (G : GroundArena) (σ : HandleSubst) (parentH : Nat) :
      List SchemaTerm → List Nat → Bool
    | [], [] => true
    | s :: ss, c :: cs =>
      decide (c < parentH) && matchSchemaHandle G σ s c &&
        matchSchemaHandleList G σ parentH ss cs
    | _, _ => false
end

/-- One bottom-up step in a `CamHandle`-indexed `ArenaDerivTape`:
every `pIdx ∈ premIndices` MUST satisfy `pIdx < idx` (acyclic with `0` fuel), and bindings are
flat `(varId, groundHandle)` pairs. -/
structure DerivTapeEntry where
  ruleIdx     : Nat
  bindings    : HandleSubst
  premIndices : List Nat
  conclHandle : Nat
  deriving DecidableEq, Repr

/-- Check all premise patterns of a `DerivTapeEntry` against strictly earlier verified tape handles. -/
@[expose] def checkArenaDerivPrems (G : GroundArena) (σ : HandleSubst)
    (verified : Array Nat) : List SchemaTerm → List Nat → Bool
  | [], [] => true
  | s :: ss, pIdx :: ps =>
    match verified[pIdx]? with
    | none => false
    | some premH =>
      matchSchemaHandle G σ s premH && checkArenaDerivPrems G σ verified ss ps
  | _, _ => false

/-- Check one bottom-up `DerivTapeEntry` against `verified`, returning `(conclHandle, lobRem')`. -/
@[expose] def checkArenaDerivStep (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (verified : Array Nat) (lobRem : Nat)
    (entry : DerivTapeEntry) : Option (Nat × Nat) :=
  match nthStep? rules entry.ruleIdx with
  | none => none
  | some rule =>
    if rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobRem) then
      if checkArenaDerivPrems G entry.bindings verified rule.premises entry.premIndices &&
         matchSchemaHandle G entry.bindings rule.conclusion entry.conclHandle then
        some (entry.conclHandle, lobRem - rule.lobStepCost)
      else
        none
    else
      none

/-- Single-pass bottom-up loop over `tape : Array DerivTapeEntry` (`0` fuel parameter). -/
@[expose] def runArenaDerivLoop (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (tape : Array DerivTapeEntry) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, verified => some verified
  | rem + 1, lobRem, verified =>
    let idx := tape.size - (rem + 1)
    match tape[idx]? with
    | none => none
    | some entry =>
      match checkArenaDerivStep G rules maxTrust verified lobRem entry with
      | none => none
      | some (conclH, lobRem') =>
        runArenaDerivLoop G rules maxTrust tape rem lobRem' (verified.push conclH)

/-- **$O(|G| + |C|)$ `CamHandle`-Indexed Bottom-Up Derivation Tape Checker (`checkArenaDerivTape`):**
Validates `GroundArena` acyclicity once, then verifies every `DerivTapeEntry` in a single
bottom-up pass (`0` fuel, `8 B` handle bindings, `O(1)` handle matching on metavariables). -/
@[expose] def checkArenaDerivTape (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (lobBudget : Nat) (tape : Array DerivTapeEntry) : Option Nat :=
  if groundArenaWellFormed G then
    match runArenaDerivLoop G rules maxTrust tape tape.size lobBudget #[] with
    | none => none
    | some verified => verified.back?
  else
    none

private theorem mapOptionList_congr {α β : Type} {f g : α → Option β} :
    (xs : List α) → (∀ x, x ∈ xs → f x = g x) →
    mapOptionList f xs = mapOptionList g xs
  | [], _ => rfl
  | x :: xs, h => by
    unfold mapOptionList
    rw [h x (.head _), mapOptionList_congr xs (fun y hy => h y (.tail _ hy))]

private theorem groundArenaDecodeAt_indep (G : GroundArena) :
    (f₁ f₂ h : Nat) → h < f₁ → h < f₂ →
    groundArenaDecodeAt G f₁ h = groundArenaDecodeAt G f₂ h
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, h, h1, h2 => by
    unfold groundArenaDecodeAt
    cases hN : G.nodes[h]? with
    | none => rfl
    | some nd =>
      dsimp only
      have hKids :
          mapOptionList (fun c => if c < h then groundArenaDecodeAt G f₁ c else none) nd.childHandles.toList =
          mapOptionList (fun c => if c < h then groundArenaDecodeAt G f₂ c else none) nd.childHandles.toList := by
        apply mapOptionList_congr
        intro c _
        by_cases hlt : c < h
        · simp only [hlt, ↓reduceIte]
          exact groundArenaDecodeAt_indep G f₁ f₂ c (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]
      rw [hKids]

private theorem allHandlesLt_mem (idx : Nat) :
    (cs : List Nat) → allHandlesLt idx cs = true → ∀ c, c ∈ cs → c < idx
  | [], _, _, hMem => by cases hMem
  | c :: cs, hAll, x, hMem => by
    unfold allHandlesLt at hAll
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAll
    cases List.mem_cons.mp hMem with
    | inl hEq => subst hEq; exact hAll.1
    | inr hTl => exact allHandlesLt_mem idx cs hAll.2 x hTl

private theorem groundArenaWellFormedLoop_mem (G : GroundArena) :
    (rem : Nat) → groundArenaWellFormedLoop G rem = true →
    ∀ (idx : Nat), G.nodes.size - rem ≤ idx → idx < G.nodes.size →
      ∃ nd, G.nodes[idx]? = some nd ∧
        ∀ c, c ∈ nd.childHandles.toList → c < idx
  | 0, _, idx, hGe, hLt => by omega
  | rem + 1, hWF, idx, hGe, hLt => by
    unfold groundArenaWellFormedLoop at hWF
    dsimp only at hWF
    cases hGet : G.nodes[G.nodes.size - (rem + 1)]? with
    | none => rw [hGet] at hWF; cases hWF
    | some nd =>
      rw [hGet] at hWF
      simp only [Bool.and_eq_true] at hWF
      by_cases hEq : idx = G.nodes.size - (rem + 1)
      · subst hEq
        exact ⟨nd, hGet, allHandlesLt_mem _ nd.childHandles.toList hWF.1⟩
      · have hGe' : G.nodes.size - rem ≤ idx := by omega
        exact groundArenaWellFormedLoop_mem G rem hWF.2 idx hGe' hLt

private theorem groundArenaWellFormed_decode_aux (G : GroundArena)
    (hWF : groundArenaWellFormed G = true) :
    (fuel h : Nat) → h < fuel → h < G.nodes.size →
    ∃ g, groundArenaDecodeAt G fuel h = some g
  | 0, _, hLt, _ => absurd hLt (Nat.not_lt_zero _)
  | fuel + 1, h, hLt, hSize => by
    have hNode := groundArenaWellFormedLoop_mem G G.nodes.size hWF h (by omega) hSize
    obtain ⟨nd, hGet, hKidsLt⟩ := hNode
    unfold groundArenaDecodeAt
    rw [hGet]
    dsimp only
    have hDecList : ∀ (cs : List Nat), (∀ c, c ∈ cs → c < h) →
        ∃ gs, mapOptionList (fun c => if c < h then groundArenaDecodeAt G fuel c else none) cs = some gs := by
      intro cs hCs
      induction cs with
      | nil => exact ⟨[], rfl⟩
      | cons c rest ih =>
        unfold mapOptionList
        have hcH : c < h := hCs c (.head _)
        simp only [hcH, ↓reduceIte]
        obtain ⟨g, hg⟩ := groundArenaWellFormed_decode_aux G hWF fuel c (by omega) (by omega)
        obtain ⟨gs, hgs⟩ := ih (fun x hx => hCs x (.tail _ hx))
        rw [hg, hgs]
        exact ⟨g :: gs, rfl⟩
    obtain ⟨gs, hgs⟩ := hDecList nd.childHandles.toList hKidsLt
    rw [hgs]
    exact ⟨.sym nd.symTag gs, rfl⟩

/-- Every handle `h < G.nodes.size` in a well-formed `GroundArena` canonically decodes to a
unique `GroundTerm`. -/
theorem groundArenaWellFormed_decode (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (h : Nat) (hLt : h < G.nodes.size) :
    ∃ g, groundArenaDecode G h = some g :=
  groundArenaWellFormed_decode_aux G hWF (h + 1) h (Nat.lt_succ_self h) hLt

private def decodeHandleSubst (G : GroundArena) : HandleSubst → List (Nat × GroundTerm)
  | [] => []
  | (k, h) :: rest =>
    match groundArenaDecode G h with
    | some g => (k, g) :: decodeHandleSubst G rest
    | none => decodeHandleSubst G rest

private theorem lookupBinding_decodeHandleSubst (G : GroundArena)
    (hWF : groundArenaWellFormed G = true) :
    (σ : HandleSubst) → (v h : Nat) →
    lookupHandle σ v = some h → h < G.nodes.size →
    lookupBinding (decodeHandleSubst G σ) v = groundArenaDecode G h
  | [], _, _, hL, _ => by cases hL
  | (k, hk) :: rest, v, h, hL, hSize => by
    unfold lookupHandle at hL
    cases hEq : (k == v) with
    | true =>
      rw [hEq] at hL; simp only [↓reduceIte, Option.some.injEq] at hL
      subst hL
      obtain ⟨g, hg⟩ := groundArenaWellFormed_decode G hWF hk hSize
      unfold decodeHandleSubst
      rw [hg]
      unfold lookupBinding
      simp only [hEq, ↓reduceIte]
    | false =>
      rw [hEq] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
      unfold decodeHandleSubst
      cases hDec : groundArenaDecode G hk with
      | none =>
        exact lookupBinding_decodeHandleSubst G hWF rest v h hL hSize
      | some g =>
        unfold lookupBinding
        simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact lookupBinding_decodeHandleSubst G hWF rest v h hL hSize

mutual
  private theorem matchSchemaHandle_sound (G : GroundArena)
      (hWF : groundArenaWellFormed G = true) (σ : HandleSubst) :
      (s : SchemaTerm) → (h : Nat) →
      matchSchemaHandle G σ s h = true →
      ∃ g, groundArenaDecode G h = some g ∧ instSchema (decodeHandleSubst G σ) s = some g
    | .mvar v, h, hM => by
      unfold matchSchemaHandle at hM
      cases hLk : lookupHandle σ v with
      | none => rw [hLk] at hM; cases hM
      | some boundH =>
        rw [hLk] at hM
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
        have hEq : boundH = h := beq_iff_eq.mp hM.1
        subst hEq
        obtain ⟨g, hg⟩ := groundArenaWellFormed_decode G hWF boundH hM.2
        refine ⟨g, hg, ?_⟩
        unfold instSchema
        rw [lookupBinding_decodeHandleSubst G hWF σ v boundH hLk hM.2, hg]
    | .sym tag args, h, hM => by
      unfold matchSchemaHandle at hM
      cases hGet : G.nodes[h]? with
      | none => rw [hGet] at hM; cases hM
      | some nd =>
        rw [hGet] at hM
        simp only [Bool.and_eq_true] at hM
        have hTag : nd.symTag = tag := beq_iff_eq.mp hM.1
        subst hTag
        obtain ⟨gs, hDecKids, hInstKids⟩ :=
          matchSchemaHandleList_sound G hWF σ h args nd.childHandles.toList hM.2
        refine ⟨.sym nd.symTag gs, ?_, ?_⟩
        · unfold groundArenaDecode groundArenaDecodeAt
          rw [hGet]
          dsimp only
          rw [hDecKids]
        · unfold instSchema
          rw [hInstKids]

  private theorem matchSchemaHandleList_sound (G : GroundArena)
      (hWF : groundArenaWellFormed G = true) (σ : HandleSubst) (parentH : Nat) :
      (ss : List SchemaTerm) → (cs : List Nat) →
      matchSchemaHandleList G σ parentH ss cs = true →
      ∃ gs, mapOptionList (fun c => if c < parentH then groundArenaDecodeAt G parentH c else none) cs = some gs ∧
        instSchemaList (decodeHandleSubst G σ) ss = some gs
    | [], [], _ => ⟨[], rfl, rfl⟩
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
    | s :: ss, c :: cs, h => by
      unfold matchSchemaHandleList at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hcLt, hHead⟩, hTail⟩ := h
      obtain ⟨g, hgDec, hgInst⟩ := matchSchemaHandle_sound G hWF σ s c hHead
      obtain ⟨gs, hgsDec, hgsInst⟩ := matchSchemaHandleList_sound G hWF σ parentH ss cs hTail
      refine ⟨g :: gs, ?_, ?_⟩
      · unfold mapOptionList
        simp only [hcLt, ↓reduceIte]
        have hInd := groundArenaDecodeAt_indep G parentH (c + 1) c hcLt (Nat.lt_succ_self c)
        unfold groundArenaDecode at hgDec
        rw [hInd, hgDec, hgsDec]
      · unfold instSchemaList
        rw [hgInst, hgsInst]
end

private theorem checkArenaDerivPrems_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (σ : HandleSubst) (verified : Array Nat)
    (hValid : ∀ (idx h : Nat), verified[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g) :
    (ss : List SchemaTerm) → (pIdxs : List Nat) →
    checkArenaDerivPrems G σ verified ss pIdxs = true →
    ∃ gs, instSchemaList (decodeHandleSubst G σ) ss = some gs ∧ ∀ g, g ∈ gs → Sem g
  | [], [], _ => ⟨[], rfl, fun _ hm => by cases hm⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | s :: ss, pIdx :: ps, h => by
    unfold checkArenaDerivPrems at h
    cases hGet : verified[pIdx]? with
    | none => rw [hGet] at h; cases h
    | some premH =>
      rw [hGet] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨gV, hDecV, hSemV⟩ := hValid pIdx premH hGet
      obtain ⟨gM, hDecM, hInstM⟩ := matchSchemaHandle_sound G hWF σ s premH h.1
      rw [hDecV] at hDecM
      injection hDecM with hEqG
      subst hEqG
      obtain ⟨gs, hInstTail, hSemTail⟩ :=
        checkArenaDerivPrems_sound Sem G hWF σ verified hValid ss ps h.2
      refine ⟨gV :: gs, ?_, ?_⟩
      · unfold instSchemaList
        rw [hInstM, hInstTail]
      · intro g hMem
        cases List.mem_cons.mp hMem with
        | inl hHead => subst hHead; exact hSemV
        | inr hTl => exact hSemTail g hTl

private theorem runArenaDerivLoop_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (tape : Array DerivTapeEntry) :
    (rem lobRem : Nat) → (verified finalArr : Array Nat) →
    (∀ (idx h : Nat), verified[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g) →
    runArenaDerivLoop G rules maxTrust tape rem lobRem verified = some finalArr →
    ∀ (idx h : Nat), finalArr[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g
  | 0, _, verified, finalArr, hValid, hRun => by
    unfold runArenaDerivLoop at hRun
    injection hRun with hEq; subst hEq
    exact hValid
  | rem + 1, lobRem, verified, finalArr, hValid, hRun => by
    unfold runArenaDerivLoop at hRun
    dsimp only at hRun
    cases hEntry : tape[tape.size - (rem + 1)]? with
    | none => rw [hEntry] at hRun; cases hRun
    | some entry =>
      rw [hEntry] at hRun
      dsimp only at hRun
      cases hStep : checkArenaDerivStep G rules maxTrust verified lobRem entry with
      | none => rw [hStep] at hRun; cases hRun
      | some res =>
        rcases res with ⟨conclH, lobRem'⟩
        rw [hStep] at hRun
        unfold checkArenaDerivStep at hStep
        cases hRule : nthStep? rules entry.ruleIdx with
        | none => rw [hRule] at hStep; cases hStep
        | some rule =>
          rw [hRule] at hStep
          dsimp only at hStep
          cases hGuard : (rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobRem)) with
          | false => rw [hGuard] at hStep; cases hStep
          | true =>
            rw [hGuard] at hStep
            simp only [↓reduceIte] at hStep
            simp only [Bool.and_eq_true] at hGuard
            cases hMatch : (checkArenaDerivPrems G entry.bindings verified rule.premises entry.premIndices &&
                matchSchemaHandle G entry.bindings rule.conclusion entry.conclHandle) with
            | false => rw [hMatch] at hStep; cases hStep
            | true =>
              rw [hMatch] at hStep
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
              obtain ⟨hConclEq, _⟩ := hStep
              subst hConclEq
              simp only [Bool.and_eq_true] at hMatch
              obtain ⟨premTerms, hInstPrems, hSemPrems⟩ :=
                checkArenaDerivPrems_sound Sem G hWF entry.bindings verified hValid
                  rule.premises entry.premIndices hMatch.1
              obtain ⟨conclTerm, hDecConcl, hInstConcl⟩ :=
                matchSchemaHandle_sound G hWF entry.bindings rule.conclusion entry.conclHandle hMatch.2
              have hSemConcl : Sem conclTerm :=
                hRules entry.ruleIdx rule (decodeHandleSubst G entry.bindings)
                  premTerms conclTerm hRule hGuard.1 hInstPrems hInstConcl hSemPrems
              have hPushValid : ∀ (idx h : Nat), (verified.push entry.conclHandle)[idx]? = some h →
                  ∃ g, groundArenaDecode G h = some g ∧ Sem g := by
                intro idx h hIdx
                by_cases hLt : idx < verified.size
                · rw [Array.getElem?_push_lt hLt, ← Array.getElem?_eq_getElem hLt] at hIdx
                  exact hValid idx h hIdx
                · by_cases hEq : idx = verified.size
                  · subst hEq
                    rw [Array.getElem?_push_size] at hIdx
                    injection hIdx with hh; subst hh
                    exact ⟨conclTerm, hDecConcl, hSemConcl⟩
                  · have hGe : (verified.push entry.conclHandle).size ≤ idx := by
                      simp only [Array.size_push]; omega
                    rw [Array.getElem?_eq_none hGe] at hIdx
                    cases hIdx
              exact runArenaDerivLoop_sound Sem G hWF rules maxTrust hRules tape rem lobRem'
                (verified.push entry.conclHandle) finalArr hPushValid hRun

/-- **`CamHandle`-Indexed `ArenaDerivTape` Soundness (`checkArenaDerivTape_sound`):**
Under any semantically sound schematic rule set `SoundRules Sem rules maxTrust`, every derivation
tape accepted by `checkArenaDerivTape` (in one bottom-up pass with `0` fuel and `8 B` handle
bindings) decodes to a ground conclusion satisfying genuine semantic truth `Sem concl`. -/
theorem checkArenaDerivTape_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (lobBudget : Nat) (tape : Array DerivTapeEntry) {conclH : Nat}
    (hOk : checkArenaDerivTape G rules maxTrust lobBudget tape = some conclH) :
    ∃ concl, groundArenaDecode G conclH = some concl ∧ Sem concl := by
  unfold checkArenaDerivTape at hOk
  cases hWF : groundArenaWellFormed G with
  | false => simp [hWF] at hOk
  | true =>
    simp only [hWF, ↓reduceIte] at hOk
    cases hLoop : runArenaDerivLoop G rules maxTrust tape tape.size lobBudget #[] with
    | none => rw [hLoop] at hOk; cases hOk
    | some finalArr =>
      rw [hLoop] at hOk
      have hEmptyValid : ∀ (idx h : Nat), (#[] : Array Nat)[idx]? = some h →
          ∃ g, groundArenaDecode G h = some g ∧ Sem g := by
        intro _ _ h; cases h
      have hAll := runArenaDerivLoop_sound Sem G hWF rules maxTrust hRules tape
        tape.size lobBudget #[] finalArr hEmptyValid hLoop
      unfold Array.back? at hOk
      exact hAll (finalArr.size - 1) conclH hOk

/-- Concrete 7-node hash-consed `GroundArena` hosting `1`, `5`, `9`, `eq(1,5)`, `eq(5,9)`, `eq(1,9)`,
and `eq(5,5)` with handle-only children (`c < idx`). -/
@[expose] def eqSampleGroundArena : GroundArena where
  nodes :=
    #[ { symTag := 1, childHandles := #[] },           -- 0: sym 1 []
       { symTag := 5, childHandles := #[] },           -- 1: sym 5 []
       { symTag := 9, childHandles := #[] },           -- 2: sym 9 []
       { symTag := eqJudgTag, childHandles := #[0, 1] }, -- 3: eq(1, 5)
       { symTag := eqJudgTag, childHandles := #[1, 2] }, -- 4: eq(5, 9)
       { symTag := eqJudgTag, childHandles := #[0, 2] }, -- 5: eq(1, 9)
       { symTag := eqJudgTag, childHandles := #[1, 1] }  -- 6: eq(5, 5)
     ]

/-- **Closed Non-Degenerate `ArenaDerivTape` Diamond Witness (`arenaDerivTape_diamond_witness`):**
Verifies `eq(1,5)`, `eq(5,9)`, and `eq(1,9)` using `8 B` handle bindings `[(0,0), (1,1), (2,2)]`
and reuses tape entry `0` & `1` in bottom-up order (`0` fuel), establishing `eqGroundSem eq(1, 9)`. -/
theorem arenaDerivTape_diamond_witness :
    let tape : Array DerivTapeEntry :=
      #[ { ruleIdx := 0, bindings := [], premIndices := [], conclHandle := 3 },
         { ruleIdx := 1, bindings := [], premIndices := [], conclHandle := 4 },
         { ruleIdx := 2, bindings := [(0, 0), (1, 1), (2, 2)], premIndices := [0, 1], conclHandle := 5 } ]
    checkArenaDerivTape eqSampleGroundArena eqRuleSet .kernelOnly 0 tape = some 5 ∧
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := by
  have hOk :
      checkArenaDerivTape eqSampleGroundArena eqRuleSet .kernelOnly 0
        #[ { ruleIdx := 0, bindings := [], premIndices := [], conclHandle := 3 },
           { ruleIdx := 1, bindings := [], premIndices := [], conclHandle := 4 },
           { ruleIdx := 2, bindings := [(0, 0), (1, 1), (2, 2)], premIndices := [0, 1], conclHandle := 5 } ] =
        some 5 := rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨concl, hDec, hSem⟩ :=
    checkArenaDerivTape_sound eqGroundSem eqSampleGroundArena eqRuleSet .kernelOnly
      eqRuleSet_soundRules_witness 0 _ hOk
  have hEq : concl = .sym eqJudgTag [.sym 1 [], .sym 9 []] := by
    have hD5 : groundArenaDecode eqSampleGroundArena 5 =
        some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := rfl
    rw [hD5] at hDec
    injection hDec with h
    exact h.symm
  rw [← hEq]
  exact hSem


/-- The initial forest on a concrete, nonempty arena witnesses the sweep invariant. -/
private theorem ufSound_diamond_witness :
    UFSound diamondConvArena (fun _ => none) (fun _ => false) (ufInit diamondConvArena.size) :=
  ufInit_sound _ _ _

/-- A replay request declares its own trust and Löb limits. The caller bounds both.
The tape length is charged separately against the caller's step limit. -/
structure ArenaDerivCert where
  arena : GroundArena
  tape : Array DerivTapeEntry
  trust : ExecModel
  lobBudget : Nat

@[expose] def ArenaDerivCert.conclusion? (c : ArenaDerivCert) : Option GroundTerm :=
  (checkArenaDerivTape c.arena eqRuleSet c.trust c.lobBudget c.tape).bind
    (groundArenaDecode c.arena)

@[expose] def runArenaDerivJudge (m : ExecModel) (budget : Nat)
    (claim : GroundTerm) (cert : ArenaDerivCert) : JudgeVerdict DerivJudgeErr :=
  if refuteEqGroundSem claim then .refused .claimRefuted
  else if cert.trust.le m && decide (cert.tape.size + cert.lobBudget ≤ budget) then
    match cert.conclusion? with
    | none => .refused .derivationFailed
    | some g => if groundTermEq g claim then .ok else .refused .conclusionMismatch
  else .refused .derivationFailed

private theorem arenaJudge_ok (m : ExecModel) (b : Nat) (g : GroundTerm) (c : ArenaDerivCert) :
    runArenaDerivJudge m b g c = .ok ↔
      refuteEqGroundSem g = false ∧ c.trust.le m = true ∧ c.tape.size + c.lobBudget ≤ b ∧
      ∃ t, c.conclusion? = some t ∧ groundTermEq t g = true := by
  unfold runArenaDerivJudge
  cases c.conclusion? <;> cases refuteEqGroundSem g <;>
    cases c.trust.le m <;> by_cases hb : c.tape.size + c.lobBudget ≤ b <;> simp [hb]

@[expose] def eqArenaCert : ArenaDerivCert :=
  ⟨eqSampleGroundArena, #[⟨0, [], [], 3⟩, ⟨1, [], [], 4⟩,
    ⟨2, [(0, 0), (1, 1), (2, 2)], [0, 1], 5⟩], .kernelOnly, 0⟩

/-- Registered handle-based transitivity judge, including a semantic refutation clause. -/
@[expose] def arenaDerivTapeJudgeSpec : JudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr where
  check := runArenaDerivJudge
  Meaning := eqGroundSem
  sound := by
    intro m b g c h
    obtain ⟨_, _, _, t, ht, he⟩ := (arenaJudge_ok m b g c).mp h
    rw [← eq_of_groundTermEq he]
    unfold ArenaDerivCert.conclusion? at ht
    cases hd : checkArenaDerivTape c.arena eqRuleSet c.trust c.lobBudget c.tape with
    | none => rw [hd] at ht; cases ht
    | some i =>
      obtain ⟨v, hv, hs⟩ := checkArenaDerivTape_sound eqGroundSem c.arena eqRuleSet c.trust
        (eqRuleSet_soundRules_all c.trust) c.lobBudget c.tape hd
      rw [hd] at ht
      change groundArenaDecode c.arena i = some t at ht
      rw [hv] at ht
      cases ht
      exact hs
  mono_budget := by
    intro m b b' g c h ok
    obtain ⟨r, t, l, e⟩ := (arenaJudge_ok m b g c).mp ok
    exact (arenaJudge_ok m b' g c).mpr ⟨r, t, Nat.le_trans l h, e⟩
  mono_trust := by
    intro m m' b g c h ok
    obtain ⟨r, t, l, e⟩ := (arenaJudge_ok m b g c).mp ok
    exact (arenaJudge_ok m' b g c).mpr ⟨r, ExecModel.le_trans t h, l, e⟩
  bindsClaim := by
    let g : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 9 []]
    let other : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 5 []]
    refine ⟨g, other, eqArenaCert, ?_, ⟨.kernelOnly, 3, rfl⟩, ?_⟩
    · intro h
      have bad : true = false := congrArg (groundTermEq g) h
      cases bad
    · intro m b h
      obtain ⟨_, _, _, v, hv, he⟩ := (arenaJudge_ok m b other eqArenaCert).mp h
      change some g = some v at hv
      cases hv
      cases he
  inhabited_good := ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 9 []], eqArenaCert, rfl⟩
  planted_bad := ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 2 []],
    eqArenaCert, .claimRefuted, rfl⟩
  refutes := fun | .claimRefuted => true | _ => false
  refuted := by
    intro m b g c err h flag
    cases err with
    | claimRefuted =>
      apply refuteEqGroundSem_sound
      unfold runArenaDerivJudge at h
      split at h
      · assumption
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h
    | derivationFailed | conclusionMismatch => cases flag

end Aurora.Core.Judge

end
