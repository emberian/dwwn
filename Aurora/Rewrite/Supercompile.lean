module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap.Lemmas
public import Aurora.Prelude.Basic
public import Aurora.Core.Syntax
public import Aurora.Core.CostModel
public import Aurora.Proof.MBP
public import Aurora.Choreo.Core
public import Aurora.Rewrite.Cert

/-!
# `Aurora.Rewrite.Supercompile` — `turchin` Positive/Negative Driving, Homeomorphic-Embedding Whistle, Binary-Tower CSE, Multi-D `eq` Hoisting, & `workSlop` Monotonicity

Mechanizes Aurora's supercompilation and algebraic simplification passes on top of
`Aurora.Rewrite.Cert` and `Aurora.Core.CostModel` (`0` Mathlib, `0 Classical.choice`,
`0` compiler-trust tactics, `0` partial recursion):

1. **`turchin` Positive & Negative Driving (`GuardCond`, `Restrictions`, `DriveExpr`, `driveWithRestrictions`)**:
   - Propagates positive equality facts `(var = val)` into `then` branches and negative
     disequalities `(var ≠ val)` into `else` branches, pruning redundant tests immediately;
   - Proves **`driveWithRestrictions_sound`** and **`driveWithRestrictions_size_le`** plus
     concrete positive/negative branch-pruning theorems.

2. **Homeomorphic Embedding Whistle & Most Specific Generalization (`TreeTerm`, `homeoEmbed`, `msgGeneralize`)**:
   - Decidable Kruskal/Higman homeomorphic embedding (diving + coupling) with structural
     termination, proved reflexive (**`homeoEmbed_refl`**) and transitive (**`homeoEmbed_trans`**);
   - Constructive Most Specific Generalization `msgGeneralize` extracting a common `SymExpr R`
     skeleton and residual substitutions, proving **`msgGeneralize_sound`** and bridging directly
     into `Aurora.Rewrite.symRun_subst` (`msgGeneralize_eval_eq`).

3. **`GF2_64 ↪ GF2_192` Subfield Tower CSE & Multi-D `eq(p, ρ)` Prefix Hoisting**:
   - Defines `embedGF2_64` and proves **`embedGF2_64_add`**, **`embedGF2_64_mul`** (cutting `9`
     base-field muls to `1`), and **`scaleGF2_64_mul_eq`** (cutting `9` base-field muls to `3`),
     packaged as `Aurora.Rewrite.RewriteCert` certificates (`subfieldTowerMul_cert`,
     `subfieldTowerScale_cert`);
   - Proves 2D (**`hoist2DEqSum_eq`**, **`hoist2DEqSum_cert`**) and arbitrary $k$-D
     (**`hoistMultiDEqSum_eq`**, **`hoistMultiDEq_muls_le`**) factored `eq` prefix hoisting,
     cutting multiplications from $k \cdot 2^k$ down to $2^{k+1} - 2$.

4. **4-Tier `CostModel` `workSlop` Monotonicity (`supercompile_shrinks_workSlop`)**:
   - Connects `Aurora.Core.CostModel` (`TheoryCostVector`, `ImplRecord.workSlopRatioMilli`) with
     `Aurora.Rewrite.RewriteCert`, proving monotonic collapse of `workSlop` toward the $1.0\times$
     (`1000` milli-×) theoretical floor.

5. **Residual graphs** carry open symbolic configurations and guard facts.
   `residualize?` generates checked cycles for arithmetic and one live guard.
   `checkResidualGraph_simulates_steps` covers arbitrary accepted finite graphs.
-/

public section

namespace Aurora.Rewrite.Supercompile

-- Sparse matcher bitset proofs import choice even for purely structural code.
set_option backward.match.sparseCases false

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.CostModel
open Aurora.Proof.MBP
open Aurora.Choreo
open Aurora.Rewrite

/-! ## 1. `turchin` Positive & Negative Driving (`GuardCond`, `Restrictions`, `DriveExpr`) -/

@[expose] section
/-- Atomic positive (`varIdx = val`) or negative (`varIdx ≠ val`) path restriction. -/
inductive GuardCond where
  | eqConst (varIdx : Nat) (val : UInt64)
  | neConst (varIdx : Nat) (val : UInt64)
  deriving DecidableEq, Repr

/-- Path-condition context accumulated while driving `DriveExpr` branches. -/
structure Restrictions where
  conds : List GuardCond
  deriving DecidableEq, Repr, Inhabited

end

/-- Compare words using their constructive equality decision. The default
Boolean instance imports classical lemmas through its bitwise implementation. -/
@[expose] def guardEq (a b : UInt64) : Bool := decide (a = b)

theorem guardEq_eq_beq (a b : UInt64) : guardEq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [guardEq, decide_eq_true_eq, beq_iff_eq]

namespace Restrictions

@[expose] def empty : Restrictions := ⟨[]⟩

@[expose] def addEq (r : Restrictions) (varIdx : Nat) (val : UInt64) : Restrictions :=
  ⟨.eqConst varIdx val :: r.conds⟩

@[expose] def addNe (r : Restrictions) (varIdx : Nat) (val : UInt64) : Restrictions :=
  ⟨.neConst varIdx val :: r.conds⟩

/-- Semantic satisfaction of every positive and negative guard in `r` under `env`. -/
@[expose] def Holds (env : Nat → UInt64) (r : Restrictions) : Prop :=
  ∀ c ∈ r.conds,
    match c with
    | .eqConst v k => env v = k
    | .neConst v k => env v ≠ k

/-- Decidable path-condition query for the branch test `varIdx == testVal`:
- `some true`  when `r` entails `env varIdx = testVal`;
- `some false` when `r` entails `env varIdx ≠ testVal`;
- `none`       when undetermined. -/
@[expose] def query (r : Restrictions) (varIdx : Nat) (testVal : UInt64) : Option Bool :=
  let rec go : List GuardCond → Option Bool
    | [] => none
    | .eqConst v k :: rest =>
        if v == varIdx then some (guardEq k testVal) else go rest
    | .neConst v k :: rest =>
        if v == varIdx && guardEq k testVal then some false else go rest
  go r.conds

private theorem query_go_sound (env : Nat → UInt64) (varIdx : Nat) (testVal : UInt64) :
    (cs : List GuardCond) →
    Restrictions.Holds env ⟨cs⟩ →
    (query.go varIdx testVal cs = some true → env varIdx = testVal) ∧
    (query.go varIdx testVal cs = some false → env varIdx ≠ testVal)
  | [], _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .eqConst v k :: rest, hHolds => by
      have hHead : env v = k := hHolds (.eqConst v k) (.head _)
      have hRest : Restrictions.Holds env ⟨rest⟩ := fun c hc => hHolds c (.tail _ hc)
      have ih := query_go_sound env varIdx testVal rest hRest
      unfold query.go
      simp only [guardEq_eq_beq]
      by_cases hv : (v == varIdx) = true
      · simp only [hv, ↓reduceIte]
        have hvEq : v = varIdx := beq_iff_eq.mp hv
        subst hvEq
        constructor
        · intro hT
          injection hT with hK
          have hkEq : k = testVal := beq_iff_eq.mp hK
          rw [hHead, hkEq]
        · intro hF
          injection hF with hK
          have hkNe : k ≠ testVal := beq_eq_false_iff_ne.mp hK
          rw [hHead]
          exact hkNe
      · simp only [hv]
        exact ih
  | .neConst v k :: rest, hHolds => by
      have hHead : env v ≠ k := hHolds (.neConst v k) (.head _)
      have hRest : Restrictions.Holds env ⟨rest⟩ := fun c hc => hHolds c (.tail _ hc)
      have ih := query_go_sound env varIdx testVal rest hRest
      unfold query.go
      simp only [guardEq_eq_beq]
      by_cases hBoth : (v == varIdx && k == testVal) = true
      · simp only [hBoth, ↓reduceIte]
        have ⟨hvB, hkB⟩ := Bool.and_eq_true_iff.mp hBoth
        have hvEq : v = varIdx := beq_iff_eq.mp hvB
        have hkEq : k = testVal := beq_iff_eq.mp hkB
        subst hvEq; subst hkEq
        exact ⟨(fun h => by cases h), (fun _ => hHead)⟩
      · simp only [hBoth]
        exact ih

/-- **Soundness of `Restrictions.query` (`Restrictions.query_sound`):**
When every positive and negative guard in `r` holds under `env`, `r.query v k = some true`
entails `env v = k` and `r.query v k = some false` entails `env v ≠ k`. -/
theorem query_sound {env : Nat → UInt64} {r : Restrictions} {v : Nat} {k : UInt64}
    (hHolds : r.Holds env) :
    (r.query v k = some true → env v = k) ∧
    (r.query v k = some false → env v ≠ k) :=
  query_go_sound env v k r.conds hHolds

end Restrictions

@[expose] section
/-- A guard decision tree. Arithmetic, substitution and evaluation at its
leaves all use the same symbolic terms as the loop driver and MSG. -/
inductive DriveExpr (R : Type) where
  | arm (body : SymExpr R)
  | ite (varIdx : Nat) (testVal : UInt64) (thenBr elseBr : DriveExpr R)
  deriving DecidableEq
end

namespace DriveExpr
variable {R : Type}

@[expose] def var (i : Nat) : DriveExpr R := .arm (.var i)
@[expose] def const (x : R) : DriveExpr R := .arm (.const x)

@[expose] def mapArms (f : SymExpr R → SymExpr R) : DriveExpr R → DriveExpr R
  | .arm a => .arm (f a)
  | .ite v k t e => .ite v k (mapArms f t) (mapArms f e)

/-- Distribute a binary operation through the controls to build arithmetic
arms. An arithmetic-only tree allocates just one symbolic operation. -/
@[expose] def mapArms₂ (f : SymExpr R → SymExpr R → SymExpr R) :
    DriveExpr R → DriveExpr R → DriveExpr R
  | .arm x, y => mapArms (f x) y
  | .ite v k t e, y => .ite v k (mapArms₂ f t y) (mapArms₂ f e y)

@[expose] def add (x y : DriveExpr R) := mapArms₂ .add x y
@[expose] def mul (x y : DriveExpr R) := mapArms₂ .mul x y
end DriveExpr

@[expose] def evalDriveExpr {R : Type} (C : CommRingModel R)
    (rEnv : Nat → R) (uEnv : Nat → UInt64) : DriveExpr R → R
  | .arm a => evalSymExpr C rEnv a
  | .ite v k t e =>
      if guardEq (uEnv v) k then evalDriveExpr C rEnv uEnv t else evalDriveExpr C rEnv uEnv e

theorem evalDriveExpr_mapArms₂ {R : Type} (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) (f : SymExpr R → SymExpr R → SymExpr R)
    (op : R → R → R) (hf : ∀ a b, evalSymExpr C ρ (f a b) = op (evalSymExpr C ρ a) (evalSymExpr C ρ b))
    (x y : DriveExpr R) :
    evalDriveExpr C ρ u (x.mapArms₂ f y) = op (evalDriveExpr C ρ u x) (evalDriveExpr C ρ u y) := by
  induction x with
  | arm a =>
    induction y with
    | arm b => exact hf a b
    | ite v k l r hl hr =>
      cases h : (u v == k) <;>
        simp only [DriveExpr.mapArms₂, DriveExpr.mapArms, evalDriveExpr, guardEq_eq_beq, h, Bool.false_eq_true,
          ↓reduceIte] at hl hr ⊢ <;> assumption
  | ite v k l r hl hr =>
    cases h : (u v == k) <;>
      simp only [DriveExpr.mapArms₂, evalDriveExpr, guardEq_eq_beq, h, Bool.false_eq_true, ↓reduceIte] <;> assumption

@[expose] def symSize {R : Type} : SymExpr R → Nat
  | .var _ | .const _ => 1
  | .add a b | .mul a b => 1 + symSize a + symSize b

/-- Size including all arithmetic leaves. -/
@[expose] def driveSize {R : Type} : DriveExpr R → Nat
  | .arm a => symSize a
  | .ite _ _ t e => 1 + driveSize t + driveSize e

/-- **`turchin` Positive & Negative Driving (`driveWithRestrictions`):**
Prunes branches already decided by positive (`var = val`) or negative (`var ≠ val`) restrictions,
and pushes `var = testVal` into `thenBr` and `var ≠ testVal` into `elseBr` on live branches. -/
@[expose] def driveWithRestrictions {R : Type} (r : Restrictions) : DriveExpr R → DriveExpr R
  | .arm a => .arm a
  | .ite v k t e =>
      match r.query v k with
      | some true  => driveWithRestrictions r t
      | some false => driveWithRestrictions r e
      | none       => .ite v k (driveWithRestrictions (r.addEq v k) t)
                               (driveWithRestrictions (r.addNe v k) e)

/-- **Soundness of Positive & Negative Driving (`driveWithRestrictions_sound`):**
Under every guard valuation `uEnv` satisfying `r.Holds uEnv`, driving preserves exact
denotational semantics over any `CommRingModel R`. -/
theorem driveWithRestrictions_sound {R : Type} (C : CommRingModel R)
    (rEnv : Nat → R) (uEnv : Nat → UInt64) :
    (r : Restrictions) → (e : DriveExpr R) →
    r.Holds uEnv →
    evalDriveExpr C rEnv uEnv (driveWithRestrictions r e) = evalDriveExpr C rEnv uEnv e
  | _, .arm _, _ => rfl
  | r, .ite v k t e, hHolds => by
      unfold driveWithRestrictions
      cases hQ : r.query v k with
      | some b =>
          cases b with
          | true =>
              have hEq : uEnv v = k := (Restrictions.query_sound hHolds).1 hQ
              have hBeq : (uEnv v == k) = true := beq_iff_eq.mpr hEq
              simp only [evalDriveExpr, guardEq_eq_beq, hBeq, ↓reduceIte]
              exact driveWithRestrictions_sound C rEnv uEnv r t hHolds
          | false =>
              have hNe : uEnv v ≠ k := (Restrictions.query_sound hHolds).2 hQ
              have hBeq : (uEnv v == k) = false := beq_eq_false_iff_ne.mpr hNe
              simp only [evalDriveExpr, guardEq_eq_beq, hBeq, Bool.false_eq_true, ↓reduceIte]
              exact driveWithRestrictions_sound C rEnv uEnv r e hHolds
      | none =>
          simp only [evalDriveExpr, guardEq_eq_beq]
          cases hTest : (uEnv v == k) with
          | true =>
              simp only [↓reduceIte]
              have hEq : uEnv v = k := beq_iff_eq.mp hTest
              have hPos : (r.addEq v k).Holds uEnv := fun c hc => by
                cases List.mem_cons.mp hc with
                | inl hHead => subst hHead; exact hEq
                | inr hTail => exact hHolds c hTail
              exact driveWithRestrictions_sound C rEnv uEnv (r.addEq v k) t hPos
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hNe : uEnv v ≠ k := beq_eq_false_iff_ne.mp hTest
              have hNeg : (r.addNe v k).Holds uEnv := fun c hc => by
                cases List.mem_cons.mp hc with
                | inl hHead => subst hHead; exact hNe
                | inr hTail => exact hHolds c hTail
              exact driveWithRestrictions_sound C rEnv uEnv (r.addNe v k) e hNeg

/-- **Monotonic Size Shrinking (`driveWithRestrictions_size_le`):**
Driving never increases AST size (`driveSize (driveWithRestrictions r e) ≤ driveSize e`). -/
theorem driveWithRestrictions_size_le {R : Type} :
    (r : Restrictions) → (e : DriveExpr R) →
    driveSize (driveWithRestrictions r e) ≤ driveSize e
  | _, .arm _ => Nat.le_refl _
  | r, .ite v k t e => by
      unfold driveWithRestrictions
      cases r.query v k with
      | some b =>
          cases b with
          | true =>
              have ht := driveWithRestrictions_size_le r t
              dsimp only [driveSize]
              omega
          | false =>
              have he := driveWithRestrictions_size_le r e
              dsimp only [driveSize]
              omega
      | none =>
          dsimp only [driveSize]
          have ht := driveWithRestrictions_size_le (r.addEq v k) t
          have he := driveWithRestrictions_size_le (r.addNe v k) e
          omega

/-- Concrete positive- and negative-driving pruning demonstration:
- positive driving eliminates a redundant nested `v == k` inside the `then` branch;
- negative driving eliminates a duplicate `v == k` test inside the `else` branch. -/
theorem driveWithRestrictions_pos_neg_prune_demo {R : Type} (v : Nat) (k : UInt64)
    (a b c : R) :
    driveWithRestrictions Restrictions.empty
      (.ite v k (.ite v k (.const a) (.const b)) (.ite v k (.const b) (.const c))) =
      .ite v k (.const a) (.const c) := by
  simp [driveWithRestrictions, DriveExpr.const, Restrictions.empty, Restrictions.addEq, Restrictions.addNe,
    Restrictions.query, Restrictions.query.go, guardEq_eq_beq]

/-! ## 2. Homeomorphic Embedding Whistle (`TreeTerm`, `homeoEmbed`) & MSG (`msgGeneralize`) -/

/-- First-order tagged configuration trees for Kruskal/Higman whistle termination checks. -/
inductive TreeTerm where
  | leaf  (tag : Nat)
  | unary (tag : Nat) (child : TreeTerm)
  | bin   (tag : Nat) (left right : TreeTerm)
  deriving DecidableEq

/-- Decidable Kruskal/Higman homeomorphic embedding `s ⊴ t` (diving + coupling), structurally
recursive on `t` (`0` `WellFounded.fix`, `0 Classical.choice`). -/
@[expose] def homeoEmbed (s : TreeTerm) : TreeTerm → Bool
  | .leaf b =>
      match s with
      | .leaf a => a == b
      | _       => false
  | .unary b t₁ =>
      let dive := homeoEmbed s t₁
      match s with
      | .unary a s₁ => (a == b && homeoEmbed s₁ t₁) || dive
      | _           => dive
  | .bin b t₁ t₂ =>
      let dive := homeoEmbed s t₁ || homeoEmbed s t₂
      match s with
      | .bin a s₁ s₂ => (a == b && homeoEmbed s₁ t₁ && homeoEmbed s₂ t₂) || dive
      | _            => dive

private theorem homeoEmbed_dive_unary {s t₁ : TreeTerm} {b : Nat}
    (h : homeoEmbed s t₁ = true) : homeoEmbed s (.unary b t₁) = true := by
  cases s with
  | leaf _ => exact h
  | unary _ _ => simp [homeoEmbed, h]
  | bin _ _ _ => exact h

private theorem homeoEmbed_dive_bin_left {s t₁ t₂ : TreeTerm} {b : Nat}
    (h : homeoEmbed s t₁ = true) : homeoEmbed s (.bin b t₁ t₂) = true := by
  cases s with
  | leaf _ => simp [homeoEmbed, h]
  | unary _ _ => simp [homeoEmbed, h]
  | bin _ _ _ => simp [homeoEmbed, h]

private theorem homeoEmbed_dive_bin_right {s t₁ t₂ : TreeTerm} {b : Nat}
    (h : homeoEmbed s t₂ = true) : homeoEmbed s (.bin b t₁ t₂) = true := by
  cases s with
  | leaf _ => simp [homeoEmbed, h]
  | unary _ _ => simp [homeoEmbed, h]
  | bin _ _ _ => simp [homeoEmbed, h]

/-- **Reflexivity of Homeomorphic Embedding (`homeoEmbed_refl`):**
Every configuration tree embeds into itself (`t ⊴ t`). -/
theorem homeoEmbed_refl : (t : TreeTerm) → homeoEmbed t t = true
  | .leaf a => by simp [homeoEmbed]
  | .unary a t₁ => by simp [homeoEmbed, homeoEmbed_refl t₁]
  | .bin a t₁ t₂ => by simp [homeoEmbed, homeoEmbed_refl t₁, homeoEmbed_refl t₂]

/-- **Transitivity of Homeomorphic Embedding (`homeoEmbed_trans`):**
`homeoEmbed` forms a preorder on `TreeTerm` (`a ⊴ b → b ⊴ c → a ⊴ c`). -/
theorem homeoEmbed_trans :
    (c : TreeTerm) → (a b : TreeTerm) →
    homeoEmbed a b = true → homeoEmbed b c = true → homeoEmbed a c = true
  | .leaf tc, a, b, hab, hbc => by
      cases b with
      | leaf tb =>
          cases a with
          | leaf ta =>
              simp only [homeoEmbed, beq_iff_eq] at hab hbc ⊢
              exact hab.trans hbc
          | unary _ _ => simp [homeoEmbed] at hab
          | bin _ _ _ => simp [homeoEmbed] at hab
      | unary _ _ => simp [homeoEmbed] at hbc
      | bin _ _ _ => simp [homeoEmbed] at hbc
  | .unary tc c₁, a, b, hab, hbc => by
      cases b with
      | leaf _ =>
          exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ a _ hab hbc)
      | bin _ _ _ =>
          exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ a _ hab hbc)
      | unary tb b₁ =>
          dsimp only [homeoEmbed] at hbc
          cases Bool.or_eq_true_iff.mp hbc with
          | inr hDive =>
              exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ a (.unary tb b₁) hab hDive)
          | inl hCouple =>
              obtain ⟨hTag, hB1C1⟩ := Bool.and_eq_true_iff.mp hCouple
              have hTagEq : tb = tc := beq_iff_eq.mp hTag
              cases a with
              | leaf _ =>
                  exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ _ b₁ hab hB1C1)
              | bin _ _ _ =>
                  exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ _ b₁ hab hB1C1)
              | unary ta a₁ =>
                  dsimp only [homeoEmbed] at hab
                  cases Bool.or_eq_true_iff.mp hab with
                  | inr hADive =>
                      exact homeoEmbed_dive_unary (homeoEmbed_trans c₁ (.unary ta a₁) b₁ hADive hB1C1)
                  | inl hACouple =>
                      obtain ⟨hATag, hA1B1⟩ := Bool.and_eq_true_iff.mp hACouple
                      have hATagEq : ta = tb := beq_iff_eq.mp hATag
                      have hA1C1 := homeoEmbed_trans c₁ a₁ b₁ hA1B1 hB1C1
                      have hEq : (ta == tc) = true := beq_iff_eq.mpr (hATagEq.trans hTagEq)
                      simp [homeoEmbed, hEq, hA1C1]
  | .bin tc c₁ c₂, a, b, hab, hbc => by
      cases b with
      | leaf _ =>
          dsimp only [homeoEmbed] at hbc
          cases Bool.or_eq_true_iff.mp hbc with
          | inl h1 => exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ a _ hab h1)
          | inr h2 => exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ a _ hab h2)
      | unary _ _ =>
          dsimp only [homeoEmbed] at hbc
          cases Bool.or_eq_true_iff.mp hbc with
          | inl h1 => exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ a _ hab h1)
          | inr h2 => exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ a _ hab h2)
      | bin tb b₁ b₂ =>
          dsimp only [homeoEmbed] at hbc
          cases Bool.or_eq_true_iff.mp hbc with
          | inr hDive =>
              cases Bool.or_eq_true_iff.mp hDive with
              | inl h1 =>
                  exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ a (.bin tb b₁ b₂) hab h1)
              | inr h2 =>
                  exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ a (.bin tb b₁ b₂) hab h2)
          | inl hCouple =>
              obtain ⟨hLeft, hB2C2⟩ := Bool.and_eq_true_iff.mp hCouple
              obtain ⟨hTag, hB1C1⟩ := Bool.and_eq_true_iff.mp hLeft
              have hTagEq : tb = tc := beq_iff_eq.mp hTag
              cases a with
              | leaf _ =>
                  dsimp only [homeoEmbed] at hab
                  cases Bool.or_eq_true_iff.mp hab with
                  | inl h1 => exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ _ b₁ h1 hB1C1)
                  | inr h2 => exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ _ b₂ h2 hB2C2)
              | unary _ _ =>
                  dsimp only [homeoEmbed] at hab
                  cases Bool.or_eq_true_iff.mp hab with
                  | inl h1 => exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ _ b₁ h1 hB1C1)
                  | inr h2 => exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ _ b₂ h2 hB2C2)
              | bin ta a₁ a₂ =>
                  dsimp only [homeoEmbed] at hab
                  cases Bool.or_eq_true_iff.mp hab with
                  | inr hADive =>
                      cases Bool.or_eq_true_iff.mp hADive with
                      | inl h1 =>
                          exact homeoEmbed_dive_bin_left (homeoEmbed_trans c₁ (.bin ta a₁ a₂) b₁ h1 hB1C1)
                      | inr h2 =>
                          exact homeoEmbed_dive_bin_right (homeoEmbed_trans c₂ (.bin ta a₁ a₂) b₂ h2 hB2C2)
                  | inl hACouple =>
                      obtain ⟨hALeft, hA2B2⟩ := Bool.and_eq_true_iff.mp hACouple
                      obtain ⟨hATag, hA1B1⟩ := Bool.and_eq_true_iff.mp hALeft
                      have hATagEq : ta = tb := beq_iff_eq.mp hATag
                      have hA1C1 := homeoEmbed_trans c₁ a₁ b₁ hA1B1 hB1C1
                      have hA2C2 := homeoEmbed_trans c₂ a₂ b₂ hA2B2 hB2C2
                      have hEq : (ta == tc) = true := beq_iff_eq.mpr (hATagEq.trans hTagEq)
                      simp [homeoEmbed, hEq, hA1C1, hA2C2]

/-- Number of nodes, shared with the termination argument in Wqo. -/
@[expose] def _root_.Aurora.Rewrite.Wqo.treeSize : TreeTerm → Nat
  | .leaf _ => 1
  | .unary _ c => 1 + treeSize c
  | .bin _ l r => 1 + treeSize l + treeSize r

open Aurora.Rewrite.Wqo

/-- Every strict embedding either dives past a node or is strict in a child. -/
theorem homeoEmbed_size {s t : TreeTerm} (h : homeoEmbed s t = true) :
    s = t ∨ treeSize s < treeSize t := by
  induction t generalizing s with
  | leaf b =>
    cases s <;> simp [homeoEmbed] at h
    exact .inl (by rw [h])
  | unary b c ih =>
    have dive (h : homeoEmbed s c = true) : treeSize s < treeSize (.unary b c) := by
      rw [treeSize]
      rcases ih h with rfl | lt <;> omega
    cases s with
    | leaf | bin => exact .inr (dive h)
    | unary a x =>
      rcases Bool.or_eq_true_iff.mp h with hc | hd
      · obtain ⟨hab,hx⟩ := Bool.and_eq_true_iff.mp hc
        rcases ih hx with rfl | lt
        · exact .inl (by rw [beq_iff_eq.mp hab])
        · right; simp only [treeSize]; omega
      · exact .inr (dive hd)
  | bin b u v iu iv =>
    have dive (h : (homeoEmbed s u || homeoEmbed s v) = true) :
        treeSize s < treeSize (.bin b u v) := by
      rw [treeSize]
      rcases Bool.or_eq_true_iff.mp h with l | r
      · rcases iu l with rfl | lt <;> omega
      · rcases iv r with rfl | lt <;> omega
    cases s with
    | leaf | unary => exact .inr (dive h)
    | bin a x y =>
      rcases Bool.or_eq_true_iff.mp h with hc | hd
      · obtain ⟨hl,hy⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨hab,hx⟩ := Bool.and_eq_true_iff.mp hl
        rcases iu hx with rfl | lx <;> rcases iv hy with rfl | ly
        · exact .inl (by rw [beq_iff_eq.mp hab])
        all_goals right; simp only [treeSize]; omega
      · exact .inr (dive hd)

/- Each target subtree gets one column of the embedding table, indexed
by the postorder positions of the source. Only child columns survive
until their parent is computed. Reading a child root needs no subtree
size traversal: it is the last position just written for that child. -/
namespace Embedding

private def fill (t : TreeTerm) (l r : Array Bool) : TreeTerm → Array Bool → Array Bool
  | .leaf a, acc =>
    acc.push (match t with
      | .leaf b => a == b
      | .unary .. => l.getD acc.size false
      | .bin .. => l.getD acc.size false || r.getD acc.size false)
  | .unary a x, acc =>
    let u := fill t l r x acc
    u.push (match t with
      | .leaf _ => false
      | .unary b _ => (a == b && l.getD (u.size - 1) false) || l.getD u.size false
      | .bin .. => l.getD u.size false || r.getD u.size false)
  | .bin a x y, acc =>
    let u := fill t l r x acc
    let i := u.size - 1
    let v := fill t l r y u
    v.push (match t with
      | .leaf _ => false
      | .unary .. => l.getD v.size false
      | .bin b _ _ => (a == b && l.getD i false && r.getD (v.size - 1) false) ||
          (l.getD v.size false || r.getD v.size false))

private def column (s : TreeTerm) : TreeTerm → Array Bool
  | t@(.leaf _) => fill t #[] #[] s #[]
  | t@(.unary _ x) => fill t (column s x) #[] s #[]
  | t@(.bin _ x y) => fill t (column s x) (column s y) s #[]

/-- Strict descendants, in postorder. Used only in the correctness proof. -/
private def below : TreeTerm → List TreeTerm
  | .leaf _ => []
  | .unary _ x => below x ++ [x]
  | .bin _ x y => (below x ++ [x]) ++ (below y ++ [y])

private def answers (ts : List TreeTerm) (t : TreeTerm) :=
  (ts.map (fun s => homeoEmbed s t)).toArray

private theorem read (t : TreeTerm) (pre post : List TreeTerm) (s : TreeTerm) (i : Nat)
    (h : i = pre.length) :
    (answers (pre ++ s :: post) t).getD i false = homeoEmbed s t := by
  subst i
  simp only [answers, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private def correct (ts : List TreeTerm) (l r : Array Bool) : TreeTerm → Prop
  | .leaf _ => True
  | .unary _ x => l = answers ts x
  | .bin _ x y => l = answers ts x ∧ r = answers ts y

private theorem fill_eq (t : TreeTerm) (l r : Array Bool) (s : TreeTerm)
    (pre post : List TreeTerm) (h : correct (pre ++ (below s ++ s :: post)) l r t) :
    fill t l r s (answers pre t) = answers ((pre ++ below s) ++ [s]) t := by
  have push (xs : List TreeTerm) (z : TreeTerm) :
      answers (xs ++ [z]) t = (answers xs t).push (homeoEmbed z t) := by
    simp [answers]
  have sz (xs : List TreeTerm) : (answers xs t).size = xs.length := by simp [answers]
  induction s generalizing pre post with
  | leaf a =>
    rw [push]
    simp only [below, List.nil_append, List.append_nil, fill, sz] at h ⊢
    cases t with
    | leaf => rfl
    | unary b x => rw [show l = _ from h, read _ _ _ _ _ rfl]; rfl
    | bin b x y => rw [h.1, h.2, read _ _ _ _ _ rfl, read _ _ _ _ _ rfl]; rfl
  | unary a x ih =>
    let z := TreeTerm.unary a x
    have child := ih pre (z :: post) (by simpa only [z, below, List.append_assoc,
      List.cons_append, List.nil_append] using h)
    rw [push]
    simp only [fill]
    rw [child, below, ← List.append_assoc]
    simp only [sz]
    have now (u : TreeTerm) : (answers (pre ++ (below z ++ z :: post)) u).getD
        ((pre ++ below x) ++ [x]).length false = homeoEmbed z u := by
      rw [← List.append_assoc]
      apply read
      simp [z, below]
    have prev (u : TreeTerm) : (answers (pre ++ (below z ++ z :: post)) u).getD
        (((pre ++ below x) ++ [x]).length - 1) false = homeoEmbed x u := by
      rw [show below z = below x ++ [x] from rfl, List.append_assoc (below x),
        ← List.append_assoc pre]
      apply read
      simp
    cases t with
    | leaf => rfl
    | unary b u => rw [show l = _ from h, prev, now]; rfl
    | bin b u v => rw [h.1, h.2, now, now]; rfl
  | bin a x y ix iy =>
    let z := TreeTerm.bin a x y
    let mid := (pre ++ below x) ++ [x]
    let last := (mid ++ below y) ++ [y]
    have left := ix pre (below y ++ y :: z :: post) (by simpa only [z, below, List.append_assoc,
      List.cons_append, List.nil_append] using h)
    have right := iy mid (z :: post) (by simpa only [mid, z, below, List.append_assoc,
      List.cons_append, List.nil_append] using h)
    rw [push]
    simp only [fill]
    rw [left, right, show pre ++ below (.bin a x y) = last by
      simp only [last, mid, below, List.append_assoc]]
    simp only [sz]
    have now (u : TreeTerm) : (answers (pre ++ (below z ++ z :: post)) u).getD
        last.length false = homeoEmbed z u := by
      rw [← List.append_assoc]
      apply read
      simp only [last, mid, z, below, List.append_assoc]
    have fst (u : TreeTerm) : (answers (pre ++ (below z ++ z :: post)) u).getD
        (mid.length - 1) false = homeoEmbed x u := by
      rw [show pre ++ (below z ++ z :: post) =
        (pre ++ below x) ++ x :: (below y ++ y :: z :: post) by simp [z, below]]
      apply read
      simp [mid]
    have snd (u : TreeTerm) : (answers (pre ++ (below z ++ z :: post)) u).getD
        (last.length - 1) false = homeoEmbed y u := by
      rw [show pre ++ (below z ++ z :: post) =
        (mid ++ below y) ++ y :: z :: post by simp [z, mid, below]]
      apply read
      simp [last]
    cases t with
    | leaf => rfl
    | unary b u => rw [show l = _ from h, now]; rfl
    | bin b u v => rw [h.1, h.2, fst, snd, now, now]; rfl

private theorem column_eq (s t : TreeTerm) : column s t = answers (below s ++ [s]) t := by
  induction t with
  | leaf b => exact fill_eq _ _ _ _ [] [] trivial
  | unary b x ih => exact fill_eq _ _ _ _ [] [] ih
  | bin b x y ix iy => exact fill_eq _ _ _ _ [] [] ⟨ix, iy⟩

end Embedding
open Embedding in
def homeoEmbedFast (s t : TreeTerm) : Bool :=
  if treeSize s < treeSize t then (column s t).back?.getD false
  else decide (s = t)

open Embedding in
@[csimp] theorem homeoEmbed_csimp : homeoEmbed = homeoEmbedFast := by
  funext s t
  unfold homeoEmbedFast
  split
  · simp [column_eq, answers]
  · rename_i ge
    exact Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((homeoEmbed_size h).resolve_right ge),
      fun h => by cases of_decide_eq_true h; exact homeoEmbed_refl _⟩

/-! ### 2.1 Most Specific Generalization (`msgGeneralize`) on `Aurora.Rewrite.SymExpr` -/

/-- Strict upper bound on all variable indices appearing in `e : SymExpr R`. -/
@[expose] def nextFreshVar {R : Type} : SymExpr R → Nat
  | .var idx  => idx + 1
  | .const _  => 0
  | .add a b  => Nat.max (nextFreshVar a) (nextFreshVar b)
  | .mul a b  => Nat.max (nextFreshVar a) (nextFreshVar b)

section
variable {R : Type} [DecidableEq R]

/-- First pass of Turchin's ordered-pair memo (Positive.lean, msgVar).
Matching heads descend in lockstep, so even nested disagreements are shared. -/
@[expose] def msgDisagreements : SymExpr R → SymExpr R → List (SymExpr R × SymExpr R)
  | .add a b, .add c d | .mul a b, .mul c d =>
      msgDisagreements a c ++ msgDisagreements b d
  | a, b => if a = b then [] else [(a,b)]

/-- The first occurrence of a disagreement fixes its variable for the whole tree. -/
@[expose] def msgShape (base : Nat) (memo : List (SymExpr R × SymExpr R)) :
    SymExpr R → SymExpr R → SymExpr R
  | .add a b, .add c d => .add (msgShape base memo a c) (msgShape base memo b d)
  | .mul a b, .mul c d => .mul (msgShape base memo a c) (msgShape base memo b d)
  | a, b => if a = b then a else .var (base + memo.idxOf (a,b))

@[expose] def msgNumber (base : Nat) :
    List (SymExpr R × SymExpr R) → List (Nat × SymExpr R × SymExpr R)
  | [] => []
  | p :: ps => (base, p) :: msgNumber (base+1) ps

/-- Use one dense slot per distinct disagreement. `base` is the caller's
freshness bound, shared by all components of a machine configuration. -/
@[expose] def msgGeneralizeAux (base : Nat) (a b : SymExpr R) :
    SymExpr R × List (Nat × SymExpr R × SymExpr R) × Nat :=
  let memo := (msgDisagreements a b).eraseDups
  (msgShape base memo a b, msgNumber base memo, base + memo.length)

end

/-- **Most Specific Generalization (`msgGeneralize`):**
Extracts the maximal shared `SymExpr R` skeleton and fresh binder map
`List (Nat × SymExpr R × SymExpr R)` from two symbolic expressions `(t₁, t₂)`
(feeding `Aurora.Rewrite.LoopRelationCert` generalization). -/
@[expose] def msgGeneralize {R : Type} [DecidableEq R] (t₁ t₂ : SymExpr R) :
    SymExpr R × List (Nat × SymExpr R × SymExpr R) :=
  let start := Nat.max (nextFreshVar t₁) (nextFreshVar t₂)
  let (skel, binds, _) := msgGeneralizeAux start t₁ t₂
  (skel, binds)

/-- Left residual substitution `σ₁` extracted from `msgGeneralize` bindings. -/
@[expose] def substLeftOfBinds {R : Type} :
    List (Nat × SymExpr R × SymExpr R) → Nat → SymExpr R
  | [], idx => .var idx
  | (k, e₁, _) :: rest, idx => if k == idx then e₁ else substLeftOfBinds rest idx

/-- Right residual substitution `σ₂` extracted from `msgGeneralize` bindings. -/
@[expose] def substRightOfBinds {R : Type} :
    List (Nat × SymExpr R × SymExpr R) → Nat → SymExpr R
  | [], idx => .var idx
  | (k, _, e₂) :: rest, idx => if k == idx then e₂ else substRightOfBinds rest idx

/- Share the indexed substitution across all occurrences in the skeleton.
The key can be sparse and the first binding wins even for an arbitrary
caller-supplied list. -/
@[expose] def projections {R : Type} (ps : List (Nat × SymExpr R × SymExpr R)) :=
  ps.foldr (fun p (m : Std.TreeMap Nat (SymExpr R × SymExpr R)) =>
    m.insert p.1 p.2) ∅

@[macro_inline, expose] def substLeftFast {R : Type} (ps : List (Nat × SymExpr R × SymExpr R)) :
    Nat → SymExpr R :=
  let m := projections ps
  fun i => (m[i]?.map Prod.fst).getD (.var i)

@[macro_inline, expose] def substRightFast {R : Type} (ps : List (Nat × SymExpr R × SymExpr R)) :
    Nat → SymExpr R :=
  let m := projections ps
  fun i => (m[i]?.map Prod.snd).getD (.var i)

private theorem projections_eq {R : Type} (ps : List (Nat × SymExpr R × SymExpr R)) (i : Nat) :
    substLeftOfBinds ps i = substLeftFast ps i ∧
    substRightOfBinds ps i = substRightFast ps i := by
  induction ps with
  | nil => simp [substLeftFast, substRightFast, substLeftOfBinds, substRightOfBinds, projections]
  | cons p ps ih =>
    rcases p with ⟨k, a, b⟩
    simp only [substLeftFast, substRightFast, projections, List.foldr_cons,
      Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, substLeftOfBinds,
      substRightOfBinds, beq_iff_eq] at ih ⊢
    by_cases h : k = i
    · simp [h]
    · simpa only [h, ↓reduceIte] using ih

@[csimp] theorem substLeftOfBinds_csimp : @substLeftOfBinds = @substLeftFast := by
  funext R ps i
  exact (projections_eq ps i).1

@[csimp] theorem substRightOfBinds_csimp : @substRightOfBinds = @substRightFast := by
  funext R ps i
  exact (projections_eq ps i).2

private theorem substSymExpr_id_below {R : Type} (σ : Nat → SymExpr R) (bound : Nat)
    (hId : ∀ i < bound, σ i = .var i) :
    (e : SymExpr R) → nextFreshVar e ≤ bound → substSymExpr σ e = e
  | .var idx, hLt => hId idx (by dsimp only [nextFreshVar] at hLt; omega)
  | .const _, _ => rfl
  | .add a b, hLt => by
      dsimp only [nextFreshVar] at hLt
      have ha : nextFreshVar a ≤ bound := Nat.le_trans (Nat.le_max_left _ _) hLt
      have hb : nextFreshVar b ≤ bound := Nat.le_trans (Nat.le_max_right _ _) hLt
      simp only [substSymExpr, substSymExpr_id_below σ bound hId a ha,
        substSymExpr_id_below σ bound hId b hb]
  | .mul a b, hLt => by
      dsimp only [nextFreshVar] at hLt
      have ha : nextFreshVar a ≤ bound := Nat.le_trans (Nat.le_max_left _ _) hLt
      have hb : nextFreshVar b ≤ bound := Nat.le_trans (Nat.le_max_right _ _) hLt
      simp only [substSymExpr, substSymExpr_id_below σ bound hId a ha,
        substSymExpr_id_below σ bound hId b hb]

section
variable {R : Type}

private theorem msgNumber_below (ps : List (SymExpr R × SymExpr R))
    (i base : Nat) (h : i < base) :
    substLeftOfBinds (msgNumber base ps) i = .var i ∧
    substRightOfBinds (msgNumber base ps) i = .var i := by
  induction ps generalizing base with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp only [msgNumber, substLeftOfBinds, substRightOfBinds, beq_iff_eq, ite_eq_right (Nat.ne_of_gt h)]
    exact ih _ (Nat.lt_succ_of_lt h)

variable [DecidableEq R]

private theorem msgNumber_at (ps : List (SymExpr R × SymExpr R))
    (p : SymExpr R × SymExpr R) (mem : p ∈ ps) (base : Nat) :
    substLeftOfBinds (msgNumber base ps) (base + ps.idxOf p) = p.1 ∧
    substRightOfBinds (msgNumber base ps) (base + ps.idxOf p) = p.2 := by
  induction ps generalizing base with
  | nil => contradiction
  | cons q ps ih =>
    by_cases h : q = p
    · subst q
      simp [msgNumber, substLeftOfBinds, substRightOfBinds]
    · have hi := ih (by simpa [Ne.symm h] using mem) (base+1)
      rw [List.idxOf_cons]
      simp only [msgNumber, substLeftOfBinds, substRightOfBinds, beq_iff_eq, h,
        ↓reduceIte]
      rw [show base + (ps.idxOf p + 1) = base+1 + ps.idxOf p by omega,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hi

private theorem msgShape_sound (base : Nat) (memo : List (SymExpr R × SymExpr R))
    (a b : SymExpr R) (ha : nextFreshVar a ≤ base)
    (covers : ∀ p ∈ msgDisagreements a b, p ∈ memo) :
    substSymExpr (substLeftOfBinds (msgNumber base memo)) (msgShape base memo a b) = a ∧
    substSymExpr (substRightOfBinds (msgNumber base memo)) (msgShape base memo a b) = b := by
  have leaf (x y : SymExpr R) (hx : nextFreshVar x ≤ base)
      (hs : ∀ p ∈ (if x = y then [] else [(x,y)]), p ∈ memo) :
      let g := if x = y then x else SymExpr.var (base + memo.idxOf (x,y))
      substSymExpr (substLeftOfBinds (msgNumber base memo)) g = x ∧
      substSymExpr (substRightOfBinds (msgNumber base memo)) g = y := by
    by_cases he : x = y
    · subst y
      simp only [↓reduceIte]
      exact ⟨substSymExpr_id_below _ base (fun i hi => (msgNumber_below memo i base hi).1) x hx,
        substSymExpr_id_below _ base (fun i hi => (msgNumber_below memo i base hi).2) x hx⟩
    · simp only [ite_eq_right he, substSymExpr]
      exact msgNumber_at memo (x,y) (hs _ (by simp [he])) base
  induction a generalizing b with
  | var i => exact leaf _ _ ha covers
  | const c => exact leaf _ _ ha covers
  | add x y ix iy | mul x y ix iy =>
    cases b <;> first
    | exact leaf _ _ ha covers
    | simp only [nextFreshVar, Nat.max_le] at ha
      simp only [msgDisagreements, List.mem_append] at covers
      rename_i u v
      obtain ⟨lx,rx⟩ := ix u ha.1 (fun p hp => covers p (.inl hp))
      obtain ⟨ly,ry⟩ := iy v ha.2 (fun p hp => covers p (.inr hp))
      simp only [msgShape, substSymExpr, lx, rx, ly, ry, and_self]

/-- Both projections of the memo reconstruct their corresponding inputs. -/
theorem msgGeneralize_sound (t₁ t₂ : SymExpr R) :
    let res := msgGeneralize t₁ t₂
    substSymExpr (substLeftOfBinds res.2) res.1 = t₁ ∧
    substSymExpr (substRightOfBinds res.2) res.1 = t₂ :=
  msgShape_sound _ (msgDisagreements t₁ t₂).eraseDups t₁ t₂ (Nat.le_max_left _ _)
    (fun _ hp => List.mem_eraseDups.mpr hp)

private theorem msgShape_subst (base : Nat) (memo : List (SymExpr R × SymExpr R))
    (l r : Nat → SymExpr R) (g : SymExpr R) :
    substSymExpr (fun i => msgShape base memo (l i) (r i)) g =
      msgShape base memo (substSymExpr l g) (substSymExpr r g) := by
  induction g <;> simp_all only [substSymExpr, msgShape, ↓reduceIte]

/-- Variables outside the support are unconstrained by a substitution equation.
On the support, constructor injectivity forces every image uniquely. -/
@[expose] def symVars : SymExpr R → List Nat
  | .var i => [i]
  | .const _ => []
  | .add x y | .mul x y => symVars x ++ symVars y

omit [DecidableEq R] in
private theorem subst_inj_on (g : SymExpr R) (ρ σ : Nat → SymExpr R)
    (eq : substSymExpr ρ g = substSymExpr σ g) : ∀ i ∈ symVars g, ρ i = σ i := by
  induction g with
  | const => simp [symVars]
  | var => simpa [symVars, substSymExpr] using eq
  | add _ _ ix iy | mul _ _ ix iy =>
    injection eq with hx hy
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact ix hx i h
    · exact iy hy i h

/-- Every common generalization factors through the computed skeleton. The
factor is unique on the variables of the proposed generalization. -/
theorem msgGeneralize_most_specific (a b g : SymExpr R) (l r : Nat → SymExpr R)
    (hl : substSymExpr l g = a) (hr : substSymExpr r g = b) :
    ∃ ρ : Nat → SymExpr R, substSymExpr ρ g = (msgGeneralize a b).1 ∧
      ∀ σ, substSymExpr σ g = (msgGeneralize a b).1 → ∀ i ∈ symVars g, σ i = ρ i := by
  let base := Nat.max (nextFreshVar a) (nextFreshVar b)
  let memo := (msgDisagreements a b).eraseDups
  let ρ := fun i => msgShape base memo (l i) (r i)
  have h : substSymExpr ρ g = (msgGeneralize a b).1 := by
    unfold ρ
    rw [msgShape_subst, hl, hr]
    rfl
  exact ⟨ρ,h,fun σ hs => subst_inj_on g σ ρ (hs.trans h.symm)⟩

theorem msgGeneralize_shared_disagreement :
    msgGeneralize (R := Nat) (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1)) =
      (.add (.var 2) (.var 2), [(2,.var 0,.var 1)]) := by decide

end

/-- **Bridge from MSG to `Aurora.Rewrite.symRun_subst` (`msgGeneralize_eval_eq`):**
Evaluating the generalized skeleton in the substituted loop-state environments reproduces both
`evalSymExpr C env t₁` and `evalSymExpr C env t₂` identically. -/
theorem msgGeneralize_eval_eq {R : Type} [DecidableEq R]
    (C : CommRingModel R) (env : Nat → R) (t₁ t₂ : SymExpr R) :
    let res := msgGeneralize t₁ t₂
    evalSymExpr C (fun k => evalSymExpr C env (substLeftOfBinds res.2 k)) res.1 =
      evalSymExpr C env t₁ ∧
    evalSymExpr C (fun k => evalSymExpr C env (substRightOfBinds res.2 k)) res.1 =
      evalSymExpr C env t₂ := by
  have ⟨h1, h2⟩ := msgGeneralize_sound t₁ t₂
  refine ⟨?_, ?_⟩
  · rw [← symRun_subst C env (substLeftOfBinds (msgGeneralize t₁ t₂).2) (msgGeneralize t₁ t₂).1, h1]
  · rw [← symRun_subst C env (substRightOfBinds (msgGeneralize t₁ t₂).2) (msgGeneralize t₁ t₂).1, h2]

/-! ## 3. `GF2_64 ↪ GF2_192` Subfield Tower CSE & Multi-D `eq(p, ρ)` Prefix Hoisting -/

/-- Canonical subfield embedding `GF2_64 ↪ GF2_192` (`x ↦ x + 0·Z + 0·Z²`). -/
@[expose] def embedGF2_64 (x : GF2_64) : GF2_192 :=
  { c0 := x, c1 := GF2_64.zero, c2 := GF2_64.zero }

/-- **`GF2_64 ↪ GF2_192` Additive Homomorphism (`embedGF2_64_add`).** -/
theorem embedGF2_64_add (x y : GF2_64) :
    GF2_192.add (embedGF2_64 x) (embedGF2_64 y) = embedGF2_64 (GF2_64.add x y) := by
  simp only [embedGF2_64, GF2_192.add, GF2_64.add_zero]

/-- **`GF2_64 ↪ GF2_192` Multiplicative Homomorphism (`embedGF2_64_mul`):**
Collapses a full 9-mul `GF2_192.mul` of two embedded subfield elements into **1** `GF2_64.mul`. -/
theorem embedGF2_64_mul (x y : GF2_64) :
    GF2_192.mul (embedGF2_64 x) (embedGF2_64 y) = embedGF2_64 (GF2_64.mul x y) := by
  simp only [embedGF2_64, GF2_192.mul, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]

/-- **Subfield-Scalar Multiplication Collapse (`scaleGF2_64_mul_eq`):**
Multiplying any `z : GF2_192` by an embedded subfield scalar `s : GF2_64` collapses `9` base-field
multiplications down to **3** independent `GF2_64.mul`s. -/
theorem scaleGF2_64_mul_eq (s : GF2_64) (z : GF2_192) :
    GF2_192.mul (embedGF2_64 s) z =
      ⟨GF2_64.mul s z.c0, GF2_64.mul s z.c1, GF2_64.mul s z.c2⟩ := by
  cases z
  simp only [embedGF2_64, GF2_192.mul, GF2_64.zero_mul, GF2_64.add_zero]

/-- Subfield-tower multiplication rewrite forms packaged as `Aurora.Rewrite.RewriteCert`. -/
inductive TowerMulForm where
  | extMul    (x y : GF2_64)
  | baseMul   (x y : GF2_64)
  | extScale  (s : GF2_64) (z : GF2_192)
  | baseScale (s : GF2_64) (z : GF2_192)
  deriving DecidableEq, Repr

@[expose] def evalTowerMulForm : TowerMulForm → GF2_192
  | .extMul x y    => GF2_192.mul (embedGF2_64 x) (embedGF2_64 y)
  | .baseMul x y   => embedGF2_64 (GF2_64.mul x y)
  | .extScale s z  => GF2_192.mul (embedGF2_64 s) z
  | .baseScale s z => ⟨GF2_64.mul s z.c0, GF2_64.mul s z.c1, GF2_64.mul s z.c2⟩

@[expose] def costTowerMulForm : TowerMulForm → CostVector3
  | .extMul _ _    => { clearOps := 9, theoryOps := 9, implCycles := 36 }
  | .baseMul _ _   => { clearOps := 1, theoryOps := 1, implCycles := 4 }
  | .extScale _ _  => { clearOps := 9, theoryOps := 9, implCycles := 36 }
  | .baseScale _ _ => { clearOps := 3, theoryOps := 3, implCycles := 12 }

@[expose] def towerMulObj : RewriteObj where
  ExprTy := TowerMulForm
  Env    := Unit
  Out    := GF2_192
  Wit    := fun _ => Unit
  eval   := fun e _ => evalTowerMulForm e
  ValidW := fun _ _ => True
  costOf := costTowerMulForm

/-- **Verified Subfield-Product CSE Certificate (`subfieldTowerMul_cert`):**
Lowers `GF2_192.mul (embedGF2_64 x) (embedGF2_64 y)` to `embedGF2_64 (GF2_64.mul x y)`
(`9 → 1` base-field multiplications, `0` RBR delta). -/
@[expose] def subfieldTowerMul_cert (x y : GF2_64) :
    RewriteCert towerMulObj (.extMul x y) (.baseMul x y) where
  sem_eq        := fun _ => embedGF2_64_mul x y
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    dsimp only [towerMulObj, costTowerMulForm, CostLe]
    decide

/-- **Verified Subfield-Scalar CSE Certificate (`subfieldTowerScale_cert`):**
Lowers `GF2_192.mul (embedGF2_64 s) z` to 3 scalar `GF2_64.mul`s (`9 → 3`, `0` RBR delta). -/
@[expose] def subfieldTowerScale_cert (s : GF2_64) (z : GF2_192) :
    RewriteCert towerMulObj (.extScale s z) (.baseScale s z) where
  sem_eq        := fun _ => scaleGF2_64_mul_eq s z
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    dsimp only [towerMulObj, costTowerMulForm, CostLe]
    decide

/-! ### 3.1 2D & Multi-D Factored `eq(p, ρ)` Prefix Hoisting -/

/-- Unhoisted 2D `eq` sum computing `(eq₀(b₀) * eq₁(b₁)) * f(b₀, b₁)` per point (`8` muls). -/
@[expose] def sum2DEqUnhoisted {R : Type} (C : CommRingModel R)
    (eq0 eq1 : Bool → R) (f : Bool → Bool → R) : R :=
  C.add
    (C.add (C.mul (C.mul (eq0 false) (eq1 false)) (f false false))
           (C.mul (C.mul (eq0 false) (eq1 true))  (f false true)))
    (C.add (C.mul (C.mul (eq0 true)  (eq1 false)) (f true false))
           (C.mul (C.mul (eq0 true)  (eq1 true))  (f true true)))

/-- Prefix-hoisted 2D `eq` sum factoring `eq₀(b₀)` outside the inner `b₁` sum (`6` muls). -/
@[expose] def sum2DEqHoisted {R : Type} (C : CommRingModel R)
    (eq0 eq1 : Bool → R) (f : Bool → Bool → R) : R :=
  C.add
    (C.mul (eq0 false)
      (C.add (C.mul (eq1 false) (f false false)) (C.mul (eq1 true) (f false true))))
    (C.mul (eq0 true)
      (C.add (C.mul (eq1 false) (f true false))  (C.mul (eq1 true) (f true true))))

/-- **2D Factored `eq` Prefix Hoisting Identity (`hoist2DEqSum_eq`):**
Over every `CommRingModel R`, hoisting `eq₀(b₀)` outside the inner `b₁` sum preserves the 2D
sumcheck sum identically while cutting multiplications from `8` down to `6`. -/
theorem hoist2DEqSum_eq {R : Type} (C : CommRingModel R)
    (eq0 eq1 : Bool → R) (f : Bool → Bool → R) :
    sum2DEqUnhoisted C eq0 eq1 f = sum2DEqHoisted C eq0 eq1 f := by
  unfold sum2DEqUnhoisted sum2DEqHoisted
  rw [C.mul_assoc (eq0 false) (eq1 false), C.mul_assoc (eq0 false) (eq1 true),
      C.mul_assoc (eq0 true) (eq1 false), C.mul_assoc (eq0 true) (eq1 true),
      ← C.left_distrib (eq0 false), ← C.left_distrib (eq0 true)]

inductive Eq2DForm (R : Type) where
  | unhoisted (eq0 eq1 : Bool → R) (f : Bool → Bool → R)
  | hoisted   (eq0 eq1 : Bool → R) (f : Bool → Bool → R)

@[expose] def evalEq2DForm {R : Type} (C : CommRingModel R) : Eq2DForm R → R
  | .unhoisted eq0 eq1 f => sum2DEqUnhoisted C eq0 eq1 f
  | .hoisted eq0 eq1 f   => sum2DEqHoisted C eq0 eq1 f

@[expose] def costEq2DForm {R : Type} : Eq2DForm R → CostVector3
  | .unhoisted _ _ _ => { clearOps := 8, theoryOps := 8, implCycles := 32 }
  | .hoisted _ _ _   => { clearOps := 6, theoryOps := 6, implCycles := 24 }

@[expose] def eq2DObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := Eq2DForm R
  Env    := Unit
  Out    := R
  Wit    := fun _ => Unit
  eval   := fun e _ => evalEq2DForm C e
  ValidW := fun _ _ => True
  costOf := costEq2DForm

/-- **Verified 2D Factored `eq` Prefix Hoisting Certificate (`hoist2DEqSum_cert`):**
Cuts 2D `eq` multiplications from `8` down to `6` at `0` RBR delta. -/
@[expose] def hoist2DEqSum_cert {R : Type} (C : CommRingModel R)
    (eq0 eq1 : Bool → R) (f : Bool → Bool → R) :
    RewriteCert (eq2DObj C) (.unhoisted eq0 eq1 f) (.hoisted eq0 eq1 f) where
  sem_eq        := fun _ => hoist2DEqSum_eq C eq0 eq1 f
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := RatBound.zero
  costDom       := by
    dsimp only [eq2DObj, costEq2DForm, CostLe]
    decide

/-- Hypercube summation $\sum_{x \in \{0,1\}^k} g(x)$ over any `CommRingModel R`. -/
@[expose] def sumCube {R : Type} (C : CommRingModel R) :
    {k : Nat} → ((Fin k → Bool) → R) → R
  | 0, g => g emptyFinVec
  | _ + 1, g =>
      C.add (sumCube C (fun tl => g (consFin false tl)))
            (sumCube C (fun tl => g (consFin true tl)))

private theorem mul_sumCube {R : Type} (C : CommRingModel R) (c : R) :
    {k : Nat} → (g : (Fin k → Bool) → R) →
    C.mul c (sumCube C g) = sumCube C (fun x => C.mul c (g x))
  | 0, _ => rfl
  | _ + 1, g => by
      dsimp only [sumCube]
      rw [C.left_distrib, mul_sumCube C c _, mul_sumCube C c _]

/-- Tensor product of `k` per-coordinate `eq` factors $\prod_{i=0}^{k-1} \mathrm{eq}_i(x_i)$. -/
@[expose] def eqTensorProd {R : Type} (C : CommRingModel R) :
    {k : Nat} → (Fin k → Bool → R) → (Fin k → Bool) → R
  | 0, _, _ => C.one
  | _ + 1, eqs, x => C.mul (headFin eqs (headFin x)) (eqTensorProd C (tailFin eqs) (tailFin x))

/-- An equality-weighted cube fold, interpreted either in the coefficient ring
or in gate counts. The unhoisted schedule pushes multiplication down to
leaves, the hoisted schedule pays once per branch. Neither emits a unit gate. -/
@[expose] def eqCubeFold {R : Type} (add mul : R → R → R) (hoist : Bool) :
    {k : Nat} → (Fin k → Bool → R) → ((Fin k → Bool) → R) → R
  | 0, _, f => f emptyFinVec
  | _+1, eqs, f =>
    let branch := fun b =>
      let w := headFin eqs b
      if hoist then mul w (eqCubeFold add mul hoist (tailFin eqs) (fun t => f (consFin b t)))
      else eqCubeFold add mul hoist (tailFin eqs) (fun t => mul w (f (consFin b t)))
    add (branch false) (branch true)

@[expose] def sumMultiDEqUnhoisted {R : Type} (C : CommRingModel R) {k : Nat}
    (eqs : Fin k → Bool → R) (f : (Fin k → Bool) → R) : R :=
  eqCubeFold C.add C.mul false eqs f

@[expose] def sumMultiDEqHoisted {R : Type} (C : CommRingModel R) {k : Nat}
    (eqs : Fin k → Bool → R) (f : (Fin k → Bool) → R) : R :=
  eqCubeFold C.add C.mul true eqs f

/-- The normalized schedule computes the original tensor product specification,
including the empty product at dimension zero. -/
theorem sumMultiDEqUnhoisted_spec {R : Type} (C : CommRingModel R) :
    {k : Nat} → (eqs : Fin k → Bool → R) → (f : (Fin k → Bool) → R) →
    sumMultiDEqUnhoisted C eqs f =
      sumCube C (fun x => C.mul (eqTensorProd C eqs x) (f x))
  | 0, _, f => (C.one_mul (f emptyFinVec)).symm
  | k+1, eqs, f => by
    have branch (b : Bool) :
        sumMultiDEqUnhoisted C (tailFin eqs) (fun t => C.mul (headFin eqs b) (f (consFin b t))) =
        sumCube C (fun t : Fin k → Bool =>
          C.mul (eqTensorProd C eqs (consFin b t)) (f (consFin b t))) := by
      rw [sumMultiDEqUnhoisted_spec]
      apply congrArg (sumCube C)
      funext t
      rw [← C.mul_assoc, C.mul_comm (eqTensorProd C (tailFin eqs) t)]
      rfl
    have both := congr (congrArg C.add (branch false)) (branch true)
    exact both

theorem hoistMultiDEqSum_eq {R : Type} (C : CommRingModel R) :
    {k : Nat} → (eqs : Fin k → Bool → R) → (f : (Fin k → Bool) → R) →
    sumMultiDEqUnhoisted C eqs f = sumMultiDEqHoisted C eqs f
  | 0, _, _ => rfl
  | k+1, eqs, f => by
    have branch (b : Bool) :
        sumMultiDEqUnhoisted C (tailFin eqs) (fun t => C.mul (headFin eqs b) (f (consFin b t))) =
        C.mul (headFin eqs b) (sumMultiDEqHoisted C (tailFin eqs) (fun t => f (consFin b t))) := by
      rw [← hoistMultiDEqSum_eq, sumMultiDEqUnhoisted_spec, sumMultiDEqUnhoisted_spec, mul_sumCube]
      apply congrArg (sumCube C)
      funext t
      rw [← C.mul_assoc, C.mul_comm (eqTensorProd C (tailFin eqs) t), C.mul_assoc]
    have both := congr (congrArg C.add (branch false)) (branch true)
    exact both

/-- Exact multiplication count of unhoisted $k$-D `eq` sum (`k * 2^k`). -/
@[expose] def multiDEqUnhoistedMuls (k : Nat) : Nat := k * 2 ^ k

/-- Exact multiplication count of hoisted $k$-D `eq` sum (`2^(k+1) - 2`). -/
@[expose] def multiDEqHoistedMuls : Nat → Nat
  | 0 => 0
  | k + 1 => 2 + 2 * multiDEqHoistedMuls k

/-- Interpret the very same schedule with input wires free and each
multiplication contributing a gate, before any additional CSE. -/
theorem eqCubeFold_muls (k : Nat) :
    eqCubeFold (k := k) Nat.add (fun x y => x+y+1) false (fun _ _ => 0) (fun _ => 0) =
      multiDEqUnhoistedMuls k ∧
    eqCubeFold (k := k) Nat.add (fun x y => x+y+1) true (fun _ _ => 0) (fun _ => 0) =
      multiDEqHoistedMuls k := by
  have cost (n : Nat) :
      (∀ d, eqCubeFold (k := n) Nat.add (fun x y => x+y+1) false
        (fun _ _ => 0) (fun _ => d) = (n+d)*2^n) ∧
      eqCubeFold (k := n) Nat.add (fun x y => x+y+1) true
        (fun _ _ => 0) (fun _ => 0) = multiDEqHoistedMuls n := by
    induction n with
    | zero => simp [eqCubeFold, multiDEqHoistedMuls]
    | succ n ih =>
      constructor
      · intro d
        let sub := eqCubeFold (k := n) Nat.add (fun x y => x+y+1) false
          (fun _ _ => 0) (fun _ => 0+d+1)
        change sub + sub = _
        unfold sub
        rw [ih.1, Nat.zero_add, Nat.pow_succ, show n+1+d = n+(d+1) by omega, ← Nat.mul_assoc, Nat.mul_two]
      · let sub := eqCubeFold (k := n) Nat.add (fun x y => x+y+1) true
          (fun _ _ => 0) (fun _ => 0)
        change (0+sub+1) + (0+sub+1) = _
        unfold sub
        rw [ih.2, multiDEqHoistedMuls]
        omega
  exact ⟨(cost k).1 0, (cost k).2⟩

/-- Closed form `multiDEqHoistedMuls k = 2^(k+1) - 2` and dominance `2^(k+1) - 2 ≤ k * 2^k`. -/
theorem hoistMultiDEq_muls_le :
    (k : Nat) →
    multiDEqHoistedMuls k + 2 = 2 ^ (k + 1) ∧
    multiDEqHoistedMuls k ≤ multiDEqUnhoistedMuls k
  | 0 => ⟨rfl, Nat.le_refl 0⟩
  | k + 1 => by
      have ⟨hClosed, hLe⟩ := hoistMultiDEq_muls_le k
      dsimp only [multiDEqHoistedMuls, multiDEqUnhoistedMuls]
      have hPow1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hClosed' : 2 + 2 * multiDEqHoistedMuls k + 2 = 2 ^ (k + 2) := by omega
      have hDom : 2 + 2 * multiDEqHoistedMuls k ≤ (k + 1) * 2 ^ (k + 1) := by
        cases k with
        | zero => decide
        | succ k' =>
            dsimp only [multiDEqUnhoistedMuls] at hLe
            have hPowPos : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by decide)
            have hPowK : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hStep : (k' + 2) * (2 * 2 ^ (k' + 1)) =
                2 * ((k' + 1) * 2 ^ (k' + 1)) + 2 * 2 ^ (k' + 1) := by
              rw [Nat.mul_left_comm (k' + 2) 2 (2 ^ (k' + 1)),
                  Nat.add_mul (k' + 1) 1 (2 ^ (k' + 1)), Nat.one_mul, Nat.mul_add]
            rw [hPowK, hStep]
            omega
      exact ⟨hClosed', hDom⟩

/-! ## 4. 4-Tier `CostModel` `workSlop` Monotonicity (`supercompile_shrinks_workSlop`) -/

/-- Exact milli-× `workSlop` ratio `⌊realizedWork * 1000 / theoryWork⌋` (`1000` = $1.0\times$ floor). -/
@[expose] def workSlopMilli (realizedWork theoryWork : Nat) : Nat :=
  if theoryWork == 0 then 1000 else (realizedWork * 1000) / theoryWork

/-- Combine a `TheoryCostVector`'s base and extension multiplications at parameter assignment `env`. -/
@[expose] def theoryWorkOfVector (env : String → Nat) (tcv : TheoryCostVector) : Nat :=
  CostExpr.eval env tcv.baseMuls + CostExpr.eval env tcv.extMuls

/-- Update an `Aurora.Core.CostModel.ImplRecord` with realized `newImplCycles` against `theoryWork`. -/
@[expose] def applyRewriteToImplRecord (rec : ImplRecord)
    (theoryWork newImplCycles : Nat) : ImplRecord :=
  { rec with workSlopRatioMilli := workSlopMilli newImplCycles theoryWork }

/-- **4-Tier `CostModel` `workSlop` Monotonicity (`supercompile_shrinks_workSlop`):**
Applying ANY verified `RewriteCert O lhs rhs` (preserving theoretical baseline `theoryWork > 0`
while lowering realized `implCycles`) monotonically lowers `ImplRecord.workSlopRatioMilli`
toward the $1.0\times$ (`1000` milli-×) theoretical floor, never drops below `1000` when
`theoryWork ≤ realized`, and hits `1000` identically when `realized = theoryWork`. -/
theorem supercompile_shrinks_workSlop {O : RewriteObj} {lhs rhs : O.ExprTy}
    (cert : RewriteCert O lhs rhs) (theoryWork : Nat) (hTheoryPos : 0 < theoryWork)
    (rec : ImplRecord)
    (hCalib : rec.workSlopRatioMilli = workSlopMilli (O.costOf lhs).implCycles theoryWork) :
    let rec' := applyRewriteToImplRecord rec theoryWork (O.costOf rhs).implCycles
    rec'.workSlopRatioMilli ≤ rec.workSlopRatioMilli ∧
    (theoryWork ≤ (O.costOf rhs).implCycles → 1000 ≤ rec'.workSlopRatioMilli) ∧
    ((O.costOf rhs).implCycles = theoryWork → rec'.workSlopRatioMilli = 1000) := by
  intro rec'
  have hNe0 : (theoryWork == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hTheoryPos)
  have hCyclesLe : (O.costOf rhs).implCycles ≤ (O.costOf lhs).implCycles := cert.costDom.2.2
  dsimp only [rec', applyRewriteToImplRecord, workSlopMilli]
  rw [hCalib]
  dsimp only [workSlopMilli]
  rw [hNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_right 1000 hCyclesLe), ?_, ?_⟩
  · intro hGe
    have hMul : theoryWork * 1000 ≤ (O.costOf rhs).implCycles * 1000 :=
      Nat.mul_le_mul_right 1000 hGe
    have hDiv := Nat.div_le_div_right (c := theoryWork) hMul
    rw [Nat.mul_div_right 1000 hTheoryPos] at hDiv
    exact hDiv
  · intro hEq
    rw [hEq, Nat.mul_div_right 1000 hTheoryPos]

/-- **Strict `workSlop` Collapse Corollary (`supercompile_strictly_shrinks_workSlop`):**
Whenever a rewrite shaves at least `theoryWork / 1000` cycles (`rhs * 1000 + theoryWork ≤ lhs * 1000`),
`workSlopRatioMilli` drops strictly toward `1000`. -/
theorem supercompile_strictly_shrinks_workSlop {O : RewriteObj} {lhs rhs : O.ExprTy}
    (_cert : RewriteCert O lhs rhs) (theoryWork : Nat) (hTheoryPos : 0 < theoryWork)
    (rec : ImplRecord)
    (hCalib : rec.workSlopRatioMilli = workSlopMilli (O.costOf lhs).implCycles theoryWork)
    (hGap : (O.costOf rhs).implCycles * 1000 + theoryWork ≤ (O.costOf lhs).implCycles * 1000) :
    (applyRewriteToImplRecord rec theoryWork (O.costOf rhs).implCycles).workSlopRatioMilli <
      rec.workSlopRatioMilli := by
  have hNe0 : (theoryWork == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hTheoryPos)
  dsimp only [applyRewriteToImplRecord, workSlopMilli]
  rw [hCalib]
  dsimp only [workSlopMilli]
  rw [hNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hStep : ((O.costOf rhs).implCycles * 1000 + theoryWork) / theoryWork =
      (O.costOf rhs).implCycles * 1000 / theoryWork + 1 :=
    Nat.add_div_right _ hTheoryPos
  have hLe := Nat.div_le_div_right (c := theoryWork) hGap
  rw [hStep] at hLe
  omega

/-! ## 5. `turchin` Paid Back-Edge Residual Process Graph (`checkResidualGraph`) & Ranked Whistle Signature -/

/-- Ranked signature `(maxTag, maxArity)` matching the exact Kruskal WQO precondition on
`TreeTerm` (unranked unbounded-arity signatures admit infinite antichains). -/
structure RankedTreeSig where
  maxTag   : Nat
  maxArity : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `TreeTerm` inside a finite ranked signature `sig`. -/
@[expose] def InRankedTreeSig (sig : RankedTreeSig) : TreeTerm → Prop
  | .leaf tag       => tag < sig.maxTag
  | .unary tag c    => tag < sig.maxTag ∧ 1 ≤ sig.maxArity ∧ InRankedTreeSig sig c
  | .bin tag l r    => tag < sig.maxTag ∧ 2 ≤ sig.maxArity ∧
                       InRankedTreeSig sig l ∧ InRankedTreeSig sig r

/-! ## Checked residual process graphs

The source iterates an open guarded expression. Variable zero is the evolving
accumulator. Other ring inputs and guard registers are loop invariant. A node
represents the current accumulator by a symbolic expression in its own frame.
A transition always consumes one source contraction, including on a return edge.
The checker reconstructs the driven expression independently of the edge. -/

variable {R : Type}

@[expose] def plugAcc (a : SymExpr R) : DriveExpr R → DriveExpr R :=
  DriveExpr.mapArms (substSymExpr (fun i => if i = 0 then a else .var i))

@[expose] def sourceStep (C : CommRingModel R) (u : Nat → UInt64)
    (body : DriveExpr R) (ρ : Nat → R) (x : R) : R :=
  evalDriveExpr C (fun i => if i = 0 then x else ρ i) u body

private theorem plugAcc_eval (C : CommRingModel R) (ρ : Nat → R) (u : Nat → UInt64)
    (a : SymExpr R) (body : DriveExpr R) :
    evalDriveExpr C ρ u (plugAcc a body) = sourceStep C u body ρ (evalSymExpr C ρ a) := by
  unfold sourceStep plugAcc
  induction body with
  | arm e =>
    rw [DriveExpr.mapArms, evalDriveExpr, evalDriveExpr, symRun_subst]
    congr 1
    funext i
    cases i <;> rfl
  | ite => simp_all only [DriveExpr.mapArms, evalDriveExpr]

/-- A direct child keeps the frame. A fold passes simultaneous actual
arguments to the target. Missing arguments denote the identity renaming. -/
inductive ResidualEdge (R : Type) where
  | drive (child : Nat)
  | fold (target : Nat) (args : List (Nat × SymExpr R))
  deriving DecidableEq

@[expose] def ResidualEdge.dest : ResidualEdge R → Nat
  | .drive i | .fold i _ => i

@[expose] def ResidualEdge.subst : ResidualEdge R → Nat → SymExpr R
  | .drive _, i => .var i
  | .fold _ σ, i => (σ.lookup i).getD (.var i)

@[expose] def ResidualEdge.frame (e : ResidualEdge R) (C : CommRingModel R)
    (ρ : Nat → R) (i : Nat) := evalSymExpr C ρ (e.subst i)

/-- A fold may change temporary slots, but never the source's free parameters. -/
@[expose] def preservesArm [DecidableEq R] (e : ResidualEdge R) : SymExpr R → Bool
  | .const _ | .var 0 => true
  | .var (i+1) => decide (e.subst (i+1) = .var (i+1))
  | .add a b | .mul a b => preservesArm e a && preservesArm e b

@[expose] def preservesParams [DecidableEq R] (e : ResidualEdge R) : DriveExpr R → Bool
  | .arm a => preservesArm e a
  | .ite _ _ a b => preservesParams e a && preservesParams e b

private theorem preservesParams_sound [DecidableEq R] (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) (e : ResidualEdge R) (body : DriveExpr R)
    (h : preservesParams e body = true) :
    sourceStep C u body (e.frame C ρ) = sourceStep C u body ρ := by
  funext x
  unfold sourceStep
  induction body with
  | ite _ _ _ _ ha hb =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [evalDriveExpr, ha hl, hb hr]
  | arm a =>
    change preservesArm e a = true at h
    simp only [evalDriveExpr]
    induction a with
    | const => rfl
    | var i =>
      cases i with
      | zero => rfl
      | succ i =>
        have he : e.subst (i+1) = .var (i+1) := of_decide_eq_true h
        simp [ResidualEdge.frame, he, evalSymExpr]
    | add _ _ ha hb | mul _ _ ha hb =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [evalSymExpr, ha hl, hb hr]

inductive ResidualStep (R : Type) where
  | arithmetic (edge : ResidualEdge R)
  | split (reg : Nat) (value : UInt64) (yes no : ResidualEdge R)
  deriving DecidableEq

structure ResidualNode (R : Type) where
  config : SymExpr R
  facts : Restrictions
  step : ResidualStep R
  deriving DecidableEq

structure ResidualGraph (R : Type) where
  source : DriveExpr R
  root : ResidualNode R
  children : List (ResidualNode R)
  deriving DecidableEq

@[expose] def ResidualGraph.nodes (g : ResidualGraph R) := g.root :: g.children

@[expose] def checkEdge [DecidableEq R] (g : ResidualGraph R) (a : SymExpr R)
    (facts : Restrictions) (e : ResidualEdge R) : Bool :=
  match (g.nodes.drop e.dest).head? with
  | none => false
  | some dst =>
    (dst.facts.conds.all fun c => facts.conds.contains c) &&
      preservesParams e g.source &&
      decide (driveWithRestrictions facts (plugAcc a g.source) =
        DriveExpr.arm (substSymExpr e.subst dst.config))

@[expose] def checkNode [DecidableEq R] (g : ResidualGraph R) (nd : ResidualNode R) : Bool :=
  match nd.step with
  | .arithmetic e => checkEdge g nd.config nd.facts e
  | .split v k t f =>
    checkEdge g nd.config (nd.facts.addEq v k) t &&
    checkEdge g nd.config (nd.facts.addNe v k) f

/-- Require an actual arithmetic contraction or guard test. There is no
untrusted flag that can authorize an unpaid variable-to-variable cycle. -/
@[expose] def hasContraction : DriveExpr R → Bool
  | .arm (.add ..) | .arm (.mul ..) | .ite .. => true
  | _ => false

@[expose] def checkResidualGraph [DecidableEq R] (g : ResidualGraph R) : Bool :=
  hasContraction g.source && g.nodes.all (checkNode g)

theorem checkResidualGraph_rejects_unpaid_cycle [DecidableEq R] (g : ResidualGraph R)
    (h : hasContraction g.source = false) : checkResidualGraph g = false := by
  rw [checkResidualGraph, h, Bool.false_and]

@[expose] def selectEdge (u : Nat → UInt64) : ResidualStep R → ResidualEdge R
  | .arithmetic e => e
  | .split v k t f => if guardEq (u v) k then t else f

/-- Execute just the residual code. The source and the checker are never
consulted. A dangling transition fails even on the last tick. -/
@[expose] def evalResidualLoop (C : CommRingModel R) (u : Nat → UInt64)
    (g : ResidualGraph R) : Nat → ResidualNode R → (Nat → R) → Option R
  | 0, nd, ρ => some (evalSymExpr C ρ nd.config)
  | n+1, nd, ρ =>
    let e := selectEdge u nd.step
    match (g.nodes.drop e.dest).head? with
    | none => none
    | some dst => evalResidualLoop C u g n dst (e.frame C ρ)

/- A fold stores one memoized thunk per override. Thus x := x + x
performs at most one addition per tick, and an unused actual costs
no arithmetic even if it would build an enormous value. All actuals
read the same incoming frame. Writing right to left gives the first entry priority even on unchecked input. -/
namespace ResidualEdge

private def read (base : Nat → R) (fr : Std.TreeMap Nat (Thunk R)) (i : Nat) : R :=
  match fr[i]? with
  | some v => v.get
  | none => base i

private def advance (C : CommRingModel R) (base : Nat → R) (fr : Std.TreeMap Nat (Thunk R)) :
    ResidualEdge R → Std.TreeMap Nat (Thunk R)
  | .drive _ => fr
  | .fold _ args =>
    args.foldr (fun p out => out.insert p.1 (Thunk.mk fun _ => evalSymExpr C (read base fr) p.2)) fr

private theorem read_advance (C : CommRingModel R) (base : Nat → R) (fr : Std.TreeMap Nat (Thunk R))
    (e : ResidualEdge R) :
    read base (advance C base fr e) = e.frame C (read base fr) := by
  funext i
  cases e with
  | drive => rfl
  | fold d args =>
    induction args with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨k, v⟩
      simp only [advance, read, frame, subst, List.foldr_cons, List.lookup_cons,
        Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq] at ih ⊢
      by_cases h : k = i
      · simp [h, Thunk.get]
      · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr (Ne.symm h)]
        exact ih

private def run (C : CommRingModel R) (u : Nat → UInt64) (nodes : Array (ResidualNode R))
    (base : Nat → R) : Nat → ResidualNode R → Std.TreeMap Nat (Thunk R) → Option R
  | 0, nd, fr => some (evalSymExpr C (read base fr) nd.config)
  | n+1, nd, fr =>
    let e := selectEdge u nd.step
    match nodes[e.dest]? with
    | none => none
    | some dst => run C u nodes base n dst (advance C base fr e)

private theorem run_eq (C : CommRingModel R) (u : Nat → UInt64) (g : ResidualGraph R)
    (base : Nat → R) (n : Nat) (nd : ResidualNode R) (fr : Std.TreeMap Nat (Thunk R)) :
    run C u g.nodes.toArray base n nd fr = evalResidualLoop C u g n nd (read base fr) := by
  induction n generalizing nd fr with
  | zero => rfl
  | succ n ih =>
    simp only [run, evalResidualLoop, List.head?_drop, List.getElem?_toArray]
    split
    · rfl
    · rw [ih, read_advance]

end ResidualEdge

def evalResidualLoopFast (C : CommRingModel R) (u : Nat → UInt64) (g : ResidualGraph R)
    (n : Nat) (nd : ResidualNode R) (ρ : Nat → R) : Option R :=
  ResidualEdge.run C u g.nodes.toArray ρ n nd ∅

@[csimp] theorem evalResidualLoop_csimp : @evalResidualLoop = @evalResidualLoopFast := by
  funext R C u g n nd ρ
  rw [evalResidualLoopFast, ResidualEdge.run_eq]
  have h : ResidualEdge.read ρ ∅ = ρ := by
    funext i
    simp [ResidualEdge.read]
  rw [h]

private theorem selected_checked [DecidableEq R] (g : ResidualGraph R) (nd : ResidualNode R)
    (u : Nat → UInt64) (hh : nd.facts.Holds u) (ok : checkNode g nd = true) :
    ∃ facts : Restrictions, facts.Holds u ∧
      checkEdge g nd.config facts (selectEdge u nd.step) = true := by
  unfold checkNode at ok
  cases hs : nd.step with
  | arithmetic e => exact ⟨nd.facts, hh, by simpa only [hs, selectEdge] using ok⟩
  | split v k t f =>
    simp only [hs, Bool.and_eq_true] at ok
    cases ht : (u v == k) with
    | true =>
      refine ⟨nd.facts.addEq v k, ?_, by simpa only [selectEdge, guardEq_eq_beq, ht, ↓reduceIte] using ok.1⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact beq_iff_eq.mp ht
      · exact hh c hm
    | false =>
      refine ⟨nd.facts.addNe v k, ?_, by
        simpa only [selectEdge, guardEq_eq_beq, ht, Bool.false_eq_true, ↓reduceIte] using ok.2⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact beq_eq_false_iff_ne.mp ht
      · exact hh c hm

private theorem residual_sim [DecidableEq R] (C : CommRingModel R) (g : ResidualGraph R)
    (ok : checkResidualGraph g = true) (u : Nat → UInt64) :
    (n : Nat) → (nd : ResidualNode R) → nd ∈ g.nodes → nd.facts.Holds u → (ρ : Nat → R) →
    evalResidualLoop C u g n nd ρ =
      some (iterLoop (sourceStep C u g.source ρ) n (evalSymExpr C ρ nd.config))
  | 0, _, _, _, _ => rfl
  | n+1, nd, hm, hh, ρ => by
    have hn := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 nd hm
    obtain ⟨facts, hf, hc⟩ := selected_checked g nd u hh hn
    let e := selectEdge u nd.step
    unfold checkEdge at hc
    cases hd : (g.nodes.drop e.dest).head? with
    | none =>
      change (g.nodes.drop (selectEdge u nd.step).dest).head? = none at hd
      simp only [hd, Bool.false_eq_true] at hc
    | some dst =>
      change (g.nodes.drop (selectEdge u nd.step).dest).head? = some dst at hd
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hdst : dst.facts.Holds u := fun c h =>
        hf c (List.contains_iff_mem.mp (List.all_eq_true.mp hc.1.1 c h))
      have commute : evalSymExpr C (e.frame C ρ) dst.config =
          sourceStep C u g.source ρ (evalSymExpr C ρ nd.config) := by
        unfold ResidualEdge.frame
        rw [← symRun_subst]
        change evalDriveExpr C ρ u (.arm (substSymExpr e.subst dst.config)) = _
        rw [← hc.2,
          driveWithRestrictions_sound C ρ u facts _ hf, plugAcc_eval]
      simp only [evalResidualLoop, hd]
      have mem := List.mem_of_getElem? (show g.nodes[e.dest]? = some dst by
        rw [← List.head?_drop]
        exact hd)
      rw [residual_sim C g ok u n dst mem hdst,
        preservesParams_sound C ρ u e g.source hc.1.2, commute, iterLoop_step_first]

/-- Every finite prefix of a checked run returns exactly the source accumulator.
No branch fuel, graph-size bound, or hypothesis about the number of folds. -/
theorem checkResidualGraph_simulates_steps [DecidableEq R] (C : CommRingModel R)
    (g : ResidualGraph R) (ok : checkResidualGraph g = true)
    (u : Nat → UInt64) (hh : g.root.facts.Holds u) (ρ : Nat → R) (n : Nat) :
    evalResidualLoop C u g n g.root ρ =
      some (iterLoop (sourceStep C u g.source ρ) n (evalSymExpr C ρ g.root.config)) :=
  residual_sim C g ok u n g.root (.head _) hh ρ

/-- Unresolved guards cannot be passed as ring substitutions. -/
@[expose] def arithmeticArm? : DriveExpr R → Option (SymExpr R)
  | .arm a => some a
  | .ite .. => none

/-- With one live guard, make two specialized nodes. Each computes
its next frame and returns to the header. Without a live guard the
arithmetic expression itself supplies the self-call argument. -/
@[expose] def residualStep? (body : DriveExpr R) (facts : Restrictions) :
    Option (ResidualStep R × List (ResidualNode R)) := do
  match driveWithRestrictions facts body with
  | .ite v k t f =>
    let a ← arithmeticArm? t
    let b ← arithmeticArm? f
    let child (x : SymExpr R) (r : Restrictions) := ResidualNode.mk x r
      (.arithmetic (.fold 0 [(0, substSymExpr (fun i => if i = 0 then x else .var i) x)]))
    return (.split v k (.drive 1) (.drive 2),
      [child a (facts.addEq v k), child b (facts.addNe v k)])
  | .arm a =>
    return (.arithmetic (.fold 0 [(0, a)]), [])

/-- Candidate synthesis is outside the trust boundary. Reject any
unresolved guard or candidate that fails independent graph checking. -/
@[expose] def residualize? [DecidableEq R] (body : DriveExpr R) (facts : Restrictions) :
    Option (ResidualGraph R) :=
  match residualStep? body facts with
  | none => none
  | some (step, children) =>
    let g : ResidualGraph R := ⟨body, ⟨.var 0, facts, step⟩, children⟩
    if checkResidualGraph g then some g else none

theorem residualize?_sound [DecidableEq R] (C : CommRingModel R) (body : DriveExpr R)
    (facts : Restrictions) (g : ResidualGraph R) (ok : residualize? body facts = some g)
    (u : Nat → UInt64) (hh : facts.Holds u) (ρ : Nat → R) (n : Nat) :
    evalResidualLoop C u g n g.root ρ = some (iterLoop (sourceStep C u body ρ) n (ρ 0)) := by
  unfold residualize? at ok
  split at ok
  · cases ok
  · dsimp only at ok
    split at ok
    · rename_i checked
      injection ok with he
      subst g
      exact checkResidualGraph_simulates_steps C _ checked u hh ρ n
    · cases ok

/-- Synthesize an accumulator self-call with the increment extracted by driving. -/
@[expose] def affineCycle (body : DriveExpr R) (facts : Restrictions) (d : R) : ResidualGraph R :=
  ⟨body, ⟨.var 0, facts, .arithmetic (.fold 0 [(0, .add (.var 0) (.const d))])⟩, []⟩

/-- Derive the source loop relation from the checked one-tick return edge. -/
theorem checkResidualGraph_to_loopRelationCert [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (facts : Restrictions) (d : R)
    (ok : checkResidualGraph (affineCycle body facts d) = true)
    (u : Nat → UInt64) (hh : facts.Holds u) (ρ : Nat → R) :
    ∃ cert : LoopRelationCert R (sourceStep C u body ρ) (fun n x => C.add x (ringNatScale C n d)),
      ∀ n, cert.Inv n (ρ 0) (iterLoop (sourceStep C u body ρ) n (ρ 0)) ∧
        evalResidualLoop C u (affineCycle body facts d) n (affineCycle body facts d).root ρ =
          some (C.add (ρ 0) (ringNatScale C n d)) := by
  have hs : sourceStep C u body ρ = fun x => C.add x d := by
    funext x
    let ρ' := fun i => if i = 0 then x else ρ i
    have h := checkResidualGraph_simulates_steps C _ ok u hh ρ' 1
    have h1 : C.add x d = sourceStep C u body ρ' x := Option.some.inj h
    have he : sourceStep C u body ρ' x = sourceStep C u body ρ x := by
      unfold sourceStep
      congr 1
      funext i
      by_cases hi : i = 0 <;> simp [ρ', hi]
    exact he.symm.trans h1.symm
  have run (n : Nat) := checkResidualGraph_simulates_steps C _ ok u hh ρ n
  change ∀ n, _ = some (iterLoop (sourceStep C u body ρ) n (ρ 0)) at run
  rw [hs] at run ⊢
  refine ⟨affAccumLoopCert C d, fun n => ?_⟩
  have rel := turchin_loopRelation_sound (affAccumLoopCert C d) n (ρ 0)
  exact ⟨rel.1, (run n).trans (congrArg some rel.2)⟩

/-- Split once, specialize the two arithmetic children, then fold each
two-tick path back to the root. The positive arm reads a free parameter. -/
@[expose] def splitCycle : ResidualGraph Int :=
  let a : SymExpr Int := .add (.var 0) (.var 1)
  let b : SymExpr Int := .mul (.var 0) (.const 2)
  ⟨.ite 0 1 (.arm a) (.arm b),
    ⟨.var 0, .empty, .split 0 1 (.drive 1) (.drive 2)⟩,
    [⟨a, Restrictions.empty.addEq 0 1, .arithmetic (.fold 0 [(0, .add a (.var 1))])⟩,
     ⟨b, Restrictions.empty.addNe 0 1, .arithmetic (.fold 0 [(0, .mul b (.const 2))])⟩]⟩

theorem residualize_splitCycle :
    residualize? splitCycle.source .empty = some splitCycle := by decide

theorem residualGraph_examples :
    let ρ := fun i : Nat => if i = 0 then (2 : Int) else 3
    checkResidualGraph splitCycle = true ∧
    evalResidualLoop intRingModel (fun _ => 1) splitCycle 3 splitCycle.root ρ = some 11 ∧
    evalResidualLoop intRingModel (fun _ => 0) splitCycle 3 splitCycle.root ρ = some 16 ∧
    checkResidualGraph { splitCycle with children := [] } = false ∧
    checkResidualGraph (affineCycle (.add (.var 0) (.const (7 : Int))) .empty 8) = false ∧
    checkResidualGraph (affineCycle (.var 0) .empty (0 : Int)) = false ∧
    checkResidualGraph (affineCycle (.add (.var 0) (.const (7 : Int))) .empty 7) = true := by
  decide

/-! ## 6. Closed 0-Binder Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder inhabitedness witness establishing every `Prop` predicate defined in
`Aurora.Rewrite.Supercompile` (`Restrictions.Holds`, `InRankedTreeSig`). -/
theorem supercompile_predicates_witnessed :
    Restrictions.Holds (fun _ => 0) Restrictions.empty ∧
    InRankedTreeSig { maxTag := 4, maxArity := 2 } (.leaf 0) ∧
    LoopRelationCert.Inv (affAccumLoopCert intRingModel 3) 2 10 16 :=
  ⟨(fun _ hc => by cases hc), (by change 0 < 4; decide), rfl⟩

end Aurora.Rewrite.Supercompile

end
