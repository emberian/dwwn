module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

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

5. **Closed 0-Binder Inhabitedness Witnesses (`supercompile_predicates_witnessed`)**.
-/

public section

namespace Aurora.Rewrite.Supercompile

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
        if v == varIdx then some (k == testVal) else go rest
    | .neConst v k :: rest =>
        if v == varIdx && k == testVal then some false else go rest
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
/-- First-order ring expressions with constant-equality branching for `turchin` driving. -/
inductive DriveExpr (R : Type) where
  | const (v : R)
  | var   (idx : Nat)
  | add   (a b : DriveExpr R)
  | mul   (a b : DriveExpr R)
  | ite   (varIdx : Nat) (testVal : UInt64) (thenBr elseBr : DriveExpr R)
  deriving DecidableEq

end

/-- Evaluate a `DriveExpr R` over `CommRingModel R` with ring valuation `rEnv` and guard environment `uEnv`. -/
@[expose] def evalDriveExpr {R : Type} (C : CommRingModel R)
    (rEnv : Nat → R) (uEnv : Nat → UInt64) : DriveExpr R → R
  | .const v => v
  | .var idx => rEnv idx
  | .add a b => C.add (evalDriveExpr C rEnv uEnv a) (evalDriveExpr C rEnv uEnv b)
  | .mul a b => C.mul (evalDriveExpr C rEnv uEnv a) (evalDriveExpr C rEnv uEnv b)
  | .ite v k t e =>
      if uEnv v == k then evalDriveExpr C rEnv uEnv t else evalDriveExpr C rEnv uEnv e

/-- AST node count of a `DriveExpr R`. -/
@[expose] def driveSize {R : Type} : DriveExpr R → Nat
  | .const _     => 1
  | .var _       => 1
  | .add a b     => 1 + driveSize a + driveSize b
  | .mul a b     => 1 + driveSize a + driveSize b
  | .ite _ _ t e => 1 + driveSize t + driveSize e

/-- **`turchin` Positive & Negative Driving (`driveWithRestrictions`):**
Prunes branches already decided by positive (`var = val`) or negative (`var ≠ val`) restrictions,
and pushes `var = testVal` into `thenBr` and `var ≠ testVal` into `elseBr` on live branches. -/
@[expose] def driveWithRestrictions {R : Type} (r : Restrictions) : DriveExpr R → DriveExpr R
  | .const v => .const v
  | .var idx => .var idx
  | .add a b => .add (driveWithRestrictions r a) (driveWithRestrictions r b)
  | .mul a b => .mul (driveWithRestrictions r a) (driveWithRestrictions r b)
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
  | _, .const _, _ => rfl
  | _, .var _, _ => rfl
  | r, .add a b, hHolds => by
      simp only [driveWithRestrictions, evalDriveExpr,
        driveWithRestrictions_sound C rEnv uEnv r a hHolds,
        driveWithRestrictions_sound C rEnv uEnv r b hHolds]
  | r, .mul a b, hHolds => by
      simp only [driveWithRestrictions, evalDriveExpr,
        driveWithRestrictions_sound C rEnv uEnv r a hHolds,
        driveWithRestrictions_sound C rEnv uEnv r b hHolds]
  | r, .ite v k t e, hHolds => by
      unfold driveWithRestrictions
      cases hQ : r.query v k with
      | some b =>
          cases b with
          | true =>
              have hEq : uEnv v = k := (Restrictions.query_sound hHolds).1 hQ
              have hBeq : (uEnv v == k) = true := beq_iff_eq.mpr hEq
              simp only [evalDriveExpr, hBeq, ↓reduceIte]
              exact driveWithRestrictions_sound C rEnv uEnv r t hHolds
          | false =>
              have hNe : uEnv v ≠ k := (Restrictions.query_sound hHolds).2 hQ
              have hBeq : (uEnv v == k) = false := beq_eq_false_iff_ne.mpr hNe
              simp only [evalDriveExpr, hBeq, Bool.false_eq_true, ↓reduceIte]
              exact driveWithRestrictions_sound C rEnv uEnv r e hHolds
      | none =>
          simp only [evalDriveExpr]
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
  | _, .const _ => Nat.le_refl 1
  | _, .var _ => Nat.le_refl 1
  | r, .add a b => by
      dsimp only [driveWithRestrictions, driveSize]
      have ha := driveWithRestrictions_size_le r a
      have hb := driveWithRestrictions_size_le r b
      omega
  | r, .mul a b => by
      dsimp only [driveWithRestrictions, driveSize]
      have ha := driveWithRestrictions_size_le r a
      have hb := driveWithRestrictions_size_le r b
      omega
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
  simp [driveWithRestrictions, Restrictions.empty, Restrictions.addEq, Restrictions.addNe,
    Restrictions.query, Restrictions.query.go]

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

/-! ### 2.1 Most Specific Generalization (`msgGeneralize`) on `Aurora.Rewrite.SymExpr` -/

/-- Strict upper bound on all variable indices appearing in `e : SymExpr R`. -/
@[expose] def nextFreshVar {R : Type} : SymExpr R → Nat
  | .var idx  => idx + 1
  | .const _  => 0
  | .add a b  => Nat.max (nextFreshVar a) (nextFreshVar b)
  | .mul a b  => Nat.max (nextFreshVar a) (nextFreshVar b)

/-- Stateful Most Specific Generalization over `SymExpr R` introducing fresh binders starting at `nv`. -/
@[expose] def msgGeneralizeAux {R : Type} [DecidableEq R] (nv : Nat) :
    SymExpr R → SymExpr R → SymExpr R × List (Nat × SymExpr R × SymExpr R) × Nat
  | .add a₁ b₁, .add a₂ b₂ =>
      let (sa, bindsA, nv1) := msgGeneralizeAux nv a₁ a₂
      let (sb, bindsB, nv2) := msgGeneralizeAux nv1 b₁ b₂
      (.add sa sb, bindsA ++ bindsB, nv2)
  | .mul a₁ b₁, .mul a₂ b₂ =>
      let (sa, bindsA, nv1) := msgGeneralizeAux nv a₁ a₂
      let (sb, bindsB, nv2) := msgGeneralizeAux nv1 b₁ b₂
      (.mul sa sb, bindsA ++ bindsB, nv2)
  | t₁, t₂ =>
      if t₁ = t₂ then (t₁, [], nv)
      else (.var nv, [(nv, t₁, t₂)], nv + 1)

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

private theorem msgGeneralizeAux_leaf_inv {R : Type} [DecidableEq R]
    (t₁ t₂ : SymExpr R) (base nv : Nat)
    (h1 : nextFreshVar t₁ ≤ base) (_h2 : nextFreshVar t₂ ≤ base) :
    let res := if t₁ = t₂ then (t₁, ([] : List (Nat × SymExpr R × SymExpr R)), nv)
               else (.var nv, [(nv, t₁, t₂)], nv + 1)
    nv ≤ res.2.2 ∧
    (∀ p ∈ res.2.1, nv ≤ p.1 ∧ p.1 < res.2.2) ∧
    (∀ p q, p ∈ res.2.1 → q ∈ res.2.1 → p.1 = q.1 → p.2 = q.2) ∧
    (∀ (σ₁ σ₂ : Nat → SymExpr R),
      (∀ i < base, σ₁ i = .var i ∧ σ₂ i = .var i) →
      (∀ k e₁ e₂, (k, e₁, e₂) ∈ res.2.1 → σ₁ k = e₁ ∧ σ₂ k = e₂) →
      substSymExpr σ₁ res.1 = t₁ ∧ substSymExpr σ₂ res.1 = t₂) := by
  by_cases hEq : t₁ = t₂
  · subst hEq
    simp only [↓reduceIte]
    refine ⟨Nat.le_refl nv, (fun _ hp => by cases hp), (fun _ _ hp => by cases hp), ?_⟩
    intro σ₁ σ₂ hId _
    exact ⟨substSymExpr_id_below σ₁ base (fun i hi => (hId i hi).1) t₁ h1,
           substSymExpr_id_below σ₂ base (fun i hi => (hId i hi).2) t₁ h1⟩
  · simp only [hEq, ↓reduceIte]
    refine ⟨Nat.le_succ nv, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨Nat.le_refl nv, Nat.lt_succ_self nv⟩
    · intro p q hp hq _
      rcases List.mem_singleton.mp hp with rfl
      rcases List.mem_singleton.mp hq with rfl
      rfl
    · intro σ₁ σ₂ _ hBinds
      exact hBinds nv t₁ t₂ (.head _)

private theorem msgGeneralizeAux_inv {R : Type} [DecidableEq R] :
    (t₁ t₂ : SymExpr R) → (base nv : Nat) →
    nextFreshVar t₁ ≤ base → nextFreshVar t₂ ≤ base → base ≤ nv →
    let res := msgGeneralizeAux nv t₁ t₂
    nv ≤ res.2.2 ∧
    (∀ p ∈ res.2.1, nv ≤ p.1 ∧ p.1 < res.2.2) ∧
    (∀ p q, p ∈ res.2.1 → q ∈ res.2.1 → p.1 = q.1 → p.2 = q.2) ∧
    (∀ (σ₁ σ₂ : Nat → SymExpr R),
      (∀ i < base, σ₁ i = .var i ∧ σ₂ i = .var i) →
      (∀ k e₁ e₂, (k, e₁, e₂) ∈ res.2.1 → σ₁ k = e₁ ∧ σ₂ k = e₂) →
      substSymExpr σ₁ res.1 = t₁ ∧ substSymExpr σ₂ res.1 = t₂)
  | .add a₁ b₁, .add a₂ b₂, base, nv, h1, h2, hBase => by
      dsimp only [nextFreshVar] at h1 h2
      have ha1 : nextFreshVar a₁ ≤ base := Nat.le_trans (Nat.le_max_left _ _) h1
      have hb1 : nextFreshVar b₁ ≤ base := Nat.le_trans (Nat.le_max_right _ _) h1
      have ha2 : nextFreshVar a₂ ≤ base := Nat.le_trans (Nat.le_max_left _ _) h2
      have hb2 : nextFreshVar b₂ ≤ base := Nat.le_trans (Nat.le_max_right _ _) h2
      obtain ⟨hNv1, hRangeA, hUniqA, hSubA⟩ := msgGeneralizeAux_inv a₁ a₂ base nv ha1 ha2 hBase
      obtain ⟨hNv2, hRangeB, hUniqB, hSubB⟩ :=
        msgGeneralizeAux_inv b₁ b₂ base (msgGeneralizeAux nv a₁ a₂).2.2 hb1 hb2
          (Nat.le_trans hBase hNv1)
      dsimp only [msgGeneralizeAux]
      refine ⟨Nat.le_trans hNv1 hNv2, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hpA | hpB
        · have ⟨hLo, hHi⟩ := hRangeA p hpA
          exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNv2⟩
        · have ⟨hLo, hHi⟩ := hRangeB p hpB
          exact ⟨Nat.le_trans hNv1 hLo, hHi⟩
      · intro p q hp hq hKey
        rcases List.mem_append.mp hp with hpA | hpB <;>
        rcases List.mem_append.mp hq with hqA | hqB
        · exact hUniqA p q hpA hqA hKey
        · have hHi := (hRangeA p hpA).2; have hLo := (hRangeB q hqB).1; omega
        · have hLo := (hRangeB p hpB).1; have hHi := (hRangeA q hqA).2; omega
        · exact hUniqB p q hpB hqB hKey
      · intro σ₁ σ₂ hId hBinds
        have hA := hSubA σ₁ σ₂ hId
          (fun k e₁ e₂ hk => hBinds k e₁ e₂ (List.mem_append_left _ hk))
        have hB := hSubB σ₁ σ₂ hId
          (fun k e₁ e₂ hk => hBinds k e₁ e₂ (List.mem_append_right _ hk))
        exact ⟨by simp only [substSymExpr, hA.1, hB.1],
               by simp only [substSymExpr, hA.2, hB.2]⟩
  | .mul a₁ b₁, .mul a₂ b₂, base, nv, h1, h2, hBase => by
      dsimp only [nextFreshVar] at h1 h2
      have ha1 : nextFreshVar a₁ ≤ base := Nat.le_trans (Nat.le_max_left _ _) h1
      have hb1 : nextFreshVar b₁ ≤ base := Nat.le_trans (Nat.le_max_right _ _) h1
      have ha2 : nextFreshVar a₂ ≤ base := Nat.le_trans (Nat.le_max_left _ _) h2
      have hb2 : nextFreshVar b₂ ≤ base := Nat.le_trans (Nat.le_max_right _ _) h2
      obtain ⟨hNv1, hRangeA, hUniqA, hSubA⟩ := msgGeneralizeAux_inv a₁ a₂ base nv ha1 ha2 hBase
      obtain ⟨hNv2, hRangeB, hUniqB, hSubB⟩ :=
        msgGeneralizeAux_inv b₁ b₂ base (msgGeneralizeAux nv a₁ a₂).2.2 hb1 hb2
          (Nat.le_trans hBase hNv1)
      dsimp only [msgGeneralizeAux]
      refine ⟨Nat.le_trans hNv1 hNv2, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hpA | hpB
        · have ⟨hLo, hHi⟩ := hRangeA p hpA
          exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNv2⟩
        · have ⟨hLo, hHi⟩ := hRangeB p hpB
          exact ⟨Nat.le_trans hNv1 hLo, hHi⟩
      · intro p q hp hq hKey
        rcases List.mem_append.mp hp with hpA | hpB <;>
        rcases List.mem_append.mp hq with hqA | hqB
        · exact hUniqA p q hpA hqA hKey
        · have hHi := (hRangeA p hpA).2; have hLo := (hRangeB q hqB).1; omega
        · have hLo := (hRangeB p hpB).1; have hHi := (hRangeA q hqA).2; omega
        · exact hUniqB p q hpB hqB hKey
      · intro σ₁ σ₂ hId hBinds
        have hA := hSubA σ₁ σ₂ hId
          (fun k e₁ e₂ hk => hBinds k e₁ e₂ (List.mem_append_left _ hk))
        have hB := hSubB σ₁ σ₂ hId
          (fun k e₁ e₂ hk => hBinds k e₁ e₂ (List.mem_append_right _ hk))
        exact ⟨by simp only [substSymExpr, hA.1, hB.1],
               by simp only [substSymExpr, hA.2, hB.2]⟩
  | .var _, t₂, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.var _) t₂ base nv h1 h2
  | .const _, t₂, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.const _) t₂ base nv h1 h2
  | .add _ _, .var _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.add _ _) (.var _) base nv h1 h2
  | .add _ _, .const _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.add _ _) (.const _) base nv h1 h2
  | .add _ _, .mul _ _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.add _ _) (.mul _ _) base nv h1 h2
  | .mul _ _, .var _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.mul _ _) (.var _) base nv h1 h2
  | .mul _ _, .const _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.mul _ _) (.const _) base nv h1 h2
  | .mul _ _, .add _ _, base, nv, h1, h2, _ => msgGeneralizeAux_leaf_inv (.mul _ _) (.add _ _) base nv h1 h2

private theorem substBinds_id_of_not_mem {R : Type} (idx : Nat) :
    (binds : List (Nat × SymExpr R × SymExpr R)) →
    (∀ p ∈ binds, p.1 ≠ idx) →
    substLeftOfBinds binds idx = .var idx ∧ substRightOfBinds binds idx = .var idx
  | [], _ => ⟨rfl, rfl⟩
  | (k, e₁, e₂) :: rest, hNot => by
      have hNe : k ≠ idx := hNot (k, e₁, e₂) (.head _)
      have hBeq : (k == idx) = false := beq_eq_false_iff_ne.mpr hNe
      simp only [substLeftOfBinds, substRightOfBinds, hBeq, Bool.false_eq_true, ↓reduceIte]
      exact substBinds_id_of_not_mem idx rest (fun p hp => hNot p (.tail _ hp))

private theorem substBinds_lookup_of_uniq {R : Type} (k : Nat) (e₁ e₂ : SymExpr R) :
    (binds : List (Nat × SymExpr R × SymExpr R)) →
    (k, e₁, e₂) ∈ binds →
    (∀ p q, p ∈ binds → q ∈ binds → p.1 = q.1 → p.2 = q.2) →
    substLeftOfBinds binds k = e₁ ∧ substRightOfBinds binds k = e₂
  | [], hMem, _ => by cases hMem
  | (k', a₁, a₂) :: rest, hMem, hUniq => by
      by_cases hEq : k' = k
      · subst hEq
        have hBeq : (k' == k') = true := beq_iff_eq.mpr rfl
        simp only [substLeftOfBinds, substRightOfBinds, hBeq, ↓reduceIte]
        have hPair : (a₁, a₂) = (e₁, e₂) := hUniq (k', a₁, a₂) (k', e₁, e₂) (.head _) hMem rfl
        injection hPair with hL hR
        exact ⟨hL, hR⟩
      · have hBeq : (k' == k) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [substLeftOfBinds, substRightOfBinds, hBeq, Bool.false_eq_true, ↓reduceIte]
        have hMemRest : (k, e₁, e₂) ∈ rest := by
          cases List.mem_cons.mp hMem with
          | inl hHd => injection hHd with hkEq _; exact absurd hkEq.symm hEq
          | inr hTl => exact hTl
        exact substBinds_lookup_of_uniq k e₁ e₂ rest hMemRest
          (fun p q hp hq => hUniq p q (.tail _ hp) (.tail _ hq))

/-- **Most Specific Generalization Soundness (`msgGeneralize_sound`):**
Applying the left and right extracted residual substitutions `(σ₁, σ₂)` to the generalized
skeleton `skel` recovers `t₁` and `t₂` identically. -/
theorem msgGeneralize_sound {R : Type} [DecidableEq R] (t₁ t₂ : SymExpr R) :
    let res := msgGeneralize t₁ t₂
    substSymExpr (substLeftOfBinds res.2) res.1 = t₁ ∧
    substSymExpr (substRightOfBinds res.2) res.1 = t₂ := by
  unfold msgGeneralize
  let start := Nat.max (nextFreshVar t₁) (nextFreshVar t₂)
  obtain ⟨_, hRange, hUniq, hSub⟩ :=
    msgGeneralizeAux_inv t₁ t₂ start start
      (Nat.le_max_left _ _) (Nat.le_max_right _ _) (Nat.le_refl start)
  refine hSub (substLeftOfBinds (msgGeneralizeAux start t₁ t₂).2.1)
              (substRightOfBinds (msgGeneralizeAux start t₁ t₂).2.1) ?_ ?_
  · intro i hi
    exact substBinds_id_of_not_mem i _ (fun p hp => by
      have hGe := (hRange p hp).1; omega)
  · intro k e₁ e₂ hk
    exact substBinds_lookup_of_uniq k e₁ e₂ _ hk hUniq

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

/-- Unhoisted $k$-D `eq` sum multiplying each leaf by the full `eqTensorProd` (`k * 2^k` muls). -/
@[expose] def sumMultiDEqUnhoisted {R : Type} (C : CommRingModel R) {k : Nat}
    (eqs : Fin k → Bool → R) (f : (Fin k → Bool) → R) : R :=
  sumCube C (fun x => C.mul (eqTensorProd C eqs x) (f x))

/-- Prefix-hoisted $k$-D `eq` sum factoring each dimension's `eq_i(b_i)` outward (`2^(k+1) - 2` muls). -/
@[expose] def sumMultiDEqHoisted {R : Type} (C : CommRingModel R) :
    {k : Nat} → (Fin k → Bool → R) → ((Fin k → Bool) → R) → R
  | 0, _, f => f emptyFinVec
  | _ + 1, eqs, f =>
      C.add
        (C.mul (headFin eqs false) (sumMultiDEqHoisted C (tailFin eqs) (fun tl => f (consFin false tl))))
        (C.mul (headFin eqs true)  (sumMultiDEqHoisted C (tailFin eqs) (fun tl => f (consFin true tl))))

/-- **Inductive $k$-D Factored `eq` Prefix Hoisting Theorem (`hoistMultiDEqSum_eq`):**
For every dimension `k` and every `CommRingModel R`, recursively hoisting `eq` prefixes out of
the $k$-dimensional hypercube sum yields the exact same ring element. -/
theorem hoistMultiDEqSum_eq {R : Type} (C : CommRingModel R) :
    {k : Nat} → (eqs : Fin k → Bool → R) → (f : (Fin k → Bool) → R) →
    sumMultiDEqUnhoisted C eqs f = sumMultiDEqHoisted C eqs f
  | 0, _, f => by
      dsimp only [sumMultiDEqUnhoisted, sumMultiDEqHoisted, sumCube, eqTensorProd]
      exact C.one_mul (f emptyFinVec)
  | k + 1, eqs, f => by
      dsimp only [sumMultiDEqUnhoisted, sumMultiDEqHoisted, sumCube]
      have hStep : ∀ (b : Bool),
          sumCube C (fun tl => C.mul (eqTensorProd C eqs (consFin b tl)) (f (consFin b tl))) =
          C.mul (headFin eqs b)
            (sumMultiDEqHoisted C (tailFin eqs) (fun tl => f (consFin b tl))) := by
        intro b
        have hEqFn :
            (fun tl : Fin k → Bool =>
              C.mul (eqTensorProd C eqs (consFin b tl)) (f (consFin b tl))) =
            (fun tl : Fin k → Bool =>
              C.mul (headFin eqs b)
                (C.mul (eqTensorProd C (tailFin eqs) tl) (f (consFin b tl)))) := by
          funext tl
          dsimp only [eqTensorProd, headFin, tailFin, consFin]
          exact C.mul_assoc (eqs ⟨0, Nat.zero_lt_succ k⟩ b) _ _
        rw [hEqFn, ← mul_sumCube C (headFin eqs b)]
        exact congrArg (C.mul (headFin eqs b))
          (hoistMultiDEqSum_eq C (tailFin eqs) (fun tl => f (consFin b tl)))
      rw [hStep false, hStep true]

/-- Exact multiplication count of unhoisted $k$-D `eq` sum (`k * 2^k`). -/
@[expose] def multiDEqUnhoistedMuls (k : Nat) : Nat := k * 2 ^ k

/-- Exact multiplication count of hoisted $k$-D `eq` sum (`2^(k+1) - 2`). -/
@[expose] def multiDEqHoistedMuls : Nat → Nat
  | 0 => 0
  | k + 1 => 2 + 2 * multiDEqHoistedMuls k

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

@[expose] def asDrive : SymExpr R → DriveExpr R
  | .var i => .var i
  | .const c => .const c
  | .add x y => .add (asDrive x) (asDrive y)
  | .mul x y => .mul (asDrive x) (asDrive y)

@[expose] def plugAcc (a : SymExpr R) : DriveExpr R → DriveExpr R
  | .var 0 => asDrive a
  | .var (i+1) => .var (i+1)
  | .const c => .const c
  | .add x y => .add (plugAcc a x) (plugAcc a y)
  | .mul x y => .mul (plugAcc a x) (plugAcc a y)
  | .ite v k t e => .ite v k (plugAcc a t) (plugAcc a e)

@[expose] def sourceStep (C : CommRingModel R) (u : Nat → UInt64)
    (body : DriveExpr R) (ρ : Nat → R) (x : R) : R :=
  evalDriveExpr C (fun i => if i = 0 then x else ρ i) u body

private theorem asDrive_eval (C : CommRingModel R) (ρ : Nat → R) (u : Nat → UInt64)
    (a : SymExpr R) : evalDriveExpr C ρ u (asDrive a) = evalSymExpr C ρ a := by
  induction a <;> simp_all only [asDrive, evalDriveExpr, evalSymExpr]

private theorem plugAcc_eval (C : CommRingModel R) (ρ : Nat → R) (u : Nat → UInt64)
    (a : SymExpr R) (body : DriveExpr R) :
    evalDriveExpr C ρ u (plugAcc a body) = sourceStep C u body ρ (evalSymExpr C ρ a) := by
  unfold sourceStep
  induction body with
  | var i => cases i <;> simp [plugAcc, evalDriveExpr, asDrive_eval]
  | _ => simp_all only [plugAcc, evalDriveExpr]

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
@[expose] def preservesParams [DecidableEq R] (e : ResidualEdge R) : DriveExpr R → Bool
  | .const _ | .var 0 => true
  | .var (i+1) => decide (e.subst (i+1) = .var (i+1))
  | .add a b | .mul a b | .ite _ _ a b => preservesParams e a && preservesParams e b

private theorem preservesParams_sound [DecidableEq R] (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) (e : ResidualEdge R) (body : DriveExpr R)
    (h : preservesParams e body = true) :
    sourceStep C u body (e.frame C ρ) = sourceStep C u body ρ := by
  funext x
  unfold sourceStep
  induction body with
  | const => rfl
  | var i =>
    cases i with
    | zero => rfl
    | succ i =>
      have he : e.subst (i+1) = .var (i+1) := of_decide_eq_true h
      simp [evalDriveExpr, ResidualEdge.frame, he, evalSymExpr]
  | add _ _ ha hb | mul _ _ ha hb | ite _ _ _ _ ha hb =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [evalDriveExpr, ha hl, hb hr]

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
  match g.nodes[e.dest]? with
  | none => false
  | some dst =>
    (dst.facts.conds.all fun c => facts.conds.contains c) &&
      preservesParams e g.source &&
      decide (driveWithRestrictions facts (plugAcc a g.source) =
        asDrive (substSymExpr e.subst dst.config))

@[expose] def checkNode [DecidableEq R] (g : ResidualGraph R) (nd : ResidualNode R) : Bool :=
  match nd.step with
  | .arithmetic e => checkEdge g nd.config nd.facts e
  | .split v k t f =>
    checkEdge g nd.config (nd.facts.addEq v k) t &&
    checkEdge g nd.config (nd.facts.addNe v k) f

/-- Require an actual arithmetic contraction or guard test. There is no
untrusted flag that can authorize an unpaid variable-to-variable cycle. -/
@[expose] def hasContraction : DriveExpr R → Bool
  | .add .. | .mul .. | .ite .. => true
  | _ => false

@[expose] def checkResidualGraph [DecidableEq R] (g : ResidualGraph R) : Bool :=
  hasContraction g.source && g.nodes.all (checkNode g)

theorem checkResidualGraph_rejects_unpaid_cycle [DecidableEq R] (g : ResidualGraph R)
    (h : hasContraction g.source = false) : checkResidualGraph g = false := by
  rw [checkResidualGraph, h, Bool.false_and]

@[expose] def selectEdge (u : Nat → UInt64) : ResidualStep R → ResidualEdge R
  | .arithmetic e => e
  | .split v k t f => if u v == k then t else f

/-- Execute just the residual code. The source and the checker are never
consulted. A dangling transition fails even on the last tick. -/
@[expose] def evalResidualLoop (C : CommRingModel R) (u : Nat → UInt64)
    (g : ResidualGraph R) : Nat → ResidualNode R → (Nat → R) → Option R
  | 0, nd, ρ => some (evalSymExpr C ρ nd.config)
  | n+1, nd, ρ =>
    let e := selectEdge u nd.step
    match g.nodes[e.dest]? with
    | none => none
    | some dst => evalResidualLoop C u g n dst (e.frame C ρ)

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
      refine ⟨nd.facts.addEq v k, ?_, by simpa only [selectEdge, ht, ↓reduceIte] using ok.1⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact beq_iff_eq.mp ht
      · exact hh c hm
    | false =>
      refine ⟨nd.facts.addNe v k, ?_, by
        simpa only [selectEdge, ht, Bool.false_eq_true, ↓reduceIte] using ok.2⟩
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
    cases hd : g.nodes[e.dest]? with
    | none =>
      change g.nodes[(selectEdge u nd.step).dest]? = none at hd
      simp only [hd, Bool.false_eq_true] at hc
    | some dst =>
      change g.nodes[(selectEdge u nd.step).dest]? = some dst at hd
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hdst : dst.facts.Holds u := fun c h =>
        hf c (List.contains_iff_mem.mp (List.all_eq_true.mp hc.1.1 c h))
      have commute : evalSymExpr C (e.frame C ρ) dst.config =
          sourceStep C u g.source ρ (evalSymExpr C ρ nd.config) := by
        unfold ResidualEdge.frame
        rw [← symRun_subst, ← asDrive_eval C ρ u, ← hc.2,
          driveWithRestrictions_sound C ρ u facts _ hf, plugAcc_eval]
      simp only [evalResidualLoop, hd]
      rw [residual_sim C g ok u n dst (List.mem_of_getElem? hd) hdst,
        preservesParams_sound C ρ u e g.source hc.1.2, commute, iterLoop_step_first]

/-- Every finite prefix of a checked run returns exactly the source accumulator.
No branch fuel, graph-size bound, or hypothesis about the number of folds. -/
theorem checkResidualGraph_simulates_steps [DecidableEq R] (C : CommRingModel R)
    (g : ResidualGraph R) (ok : checkResidualGraph g = true)
    (u : Nat → UInt64) (hh : g.root.facts.Holds u) (ρ : Nat → R) (n : Nat) :
    evalResidualLoop C u g n g.root ρ =
      some (iterLoop (sourceStep C u g.source ρ) n (evalSymExpr C ρ g.root.config)) :=
  residual_sim C g ok u n g.root (.head _) hh ρ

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
  ⟨.ite 0 1 (asDrive a) (asDrive b),
    ⟨.var 0, .empty, .split 0 1 (.drive 1) (.drive 2)⟩,
    [⟨a, Restrictions.empty.addEq 0 1, .arithmetic (.fold 0 [(0, .add a (.var 1))])⟩,
     ⟨b, Restrictions.empty.addNe 0 1, .arithmetic (.fold 0 [(0, .mul b (.const 2))])⟩]⟩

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
