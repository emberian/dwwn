module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.PrimSound
import all Aurora.Core.ABTAndCAM.Kernel

/-!
# A word-valued model of conversion

Every term denotes a 64-bit word under an environment of words. Literals and
the five binary operators have their machine meaning, a cut is a `let`, a
constant has the value the model assigns to it, and every other operator is
interpreted by an arbitrary function of its children's denotations. A child
under `k` binders denotes a function of `k` words.

Conversion in any guard profile preserves the denotation in every model that
satisfies the unfoldable definitions of the environment. Hence conversion
cannot identify distinct literals, closed arithmetic terms with different
values, or terms that some interpretation of the free operators separates.

The hypothesis on the environment is necessary. A definition with an open
body, or a recursive definition of a public word constant, makes every pair of
literals convertible (`open_definition_collapses`, `cyclic_definition_collapses`).
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT

/-- Interpretation of constants and of the operators that conversion treats
as free constructors. -/
structure WordModel where
  const : SymRef → UInt64
  op : KernelOp → List (List UInt64 → UInt64) → UInt64

/-- Bind the `k` innermost variables to the first `k` entries of `args`. -/
@[expose] def bindWords (k : Nat) (args : List UInt64) (ρ : Nat → UInt64) (i : Nat) : UInt64 :=
  if i < k then args.getD i 0 else ρ (i - k)

theorem bindWords_zero (args : List UInt64) (ρ : Nat → UInt64) : bindWords 0 args ρ = ρ := by
  funext i
  simp [bindWords]

namespace WordModel

/-- Operators with a meaning fixed by the conversion rules. All others are
delegated to the model. -/
@[expose] def apply (M : WordModel) : KernelOp → List (List UInt64 → UInt64) → UInt64
  | .Prim64 (.lit w), _ => w
  | .Prim64 (.bin op), [a, b] => op.eval (a []) (b [])
  | .Cut _, [p, _, c] => c [p []]
  | .Const sym, _ => M.const sym
  | op, kids => M.op op kids

mutual
  @[expose] def den (M : WordModel) : ABT → (Nat → UInt64) → UInt64
    | .bvar i, ρ => ρ i
    | .node op kids, ρ => M.apply op (denKids M kids ρ)

  @[expose] def denKids (M : WordModel) :
      {ks : List Nat} → ScopedKids ks → (Nat → UInt64) → List (List UInt64 → UInt64)
    | _, .nil, _ => []
    | _, .cons k body rest, ρ =>
      (fun args => den M body (bindWords k args ρ)) :: denKids M rest ρ
end

@[simp] theorem den_lit (M : WordModel) (w : UInt64) (ρ : Nat → UInt64) :
    M.den (mkPrimLit w) ρ = w := rfl

@[simp] theorem den_bin (M : WordModel) (op : BinPrim64) (a b : ABT) (ρ : Nat → UInt64) :
    M.den (mkPrimBin op a b) ρ = op.eval (M.den a ρ) (M.den b ρ) := by
  simp only [mkPrimBin, den, denKids, apply, bindWords_zero]

theorem den_cut (M : WordModel) (pol : SysDPolarity) (prod ty body : ABT) (ρ : Nat → UInt64) :
    M.den (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 body .nil)))) ρ =
      M.den body (bindWords 1 [M.den prod ρ] ρ) := by
  simp only [den, denKids, apply, bindWords_zero]

theorem den_const (M : WordModel) (sym : SymRef) (ρ : Nat → UInt64) :
    M.den (.node (.Const sym) .nil) ρ = M.const sym := rfl

private theorem bind_liftRen (k : Nat) (args : List UInt64) (ρ : Nat → UInt64) (ξ : Nat → Nat) :
    (fun i => bindWords k args ρ (liftRen k ξ i)) = bindWords k args (fun i => ρ (ξ i)) := by
  funext i
  unfold bindWords liftRen
  by_cases h : i < k
  · simp [h]
  · have hk : ¬ (ξ (i - k) + k < k) := Nat.not_lt.mpr (Nat.le_add_left k _)
    simp [h, hk]

mutual
  theorem den_rename (M : WordModel) (ξ : Nat → Nat) :
      (t : ABT) → (ρ : Nat → UInt64) → M.den (rename ξ t) ρ = M.den t (fun i => ρ (ξ i))
    | .bvar _, _ => rfl
    | .node op kids, ρ => by
      simp only [rename, den]
      rw [denKids_rename M ξ kids ρ]

  theorem denKids_rename (M : WordModel) (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) → (ρ : Nat → UInt64) →
        M.denKids (renameKids ξ kids) ρ = M.denKids kids (fun i => ρ (ξ i))
    | _, .nil, _ => rfl
    | _, .cons k body rest, ρ => by
      simp only [renameKids, denKids]
      rw [denKids_rename M ξ rest ρ]
      congr 1
      funext args
      rw [den_rename M (liftRen k ξ) body, bind_liftRen]
end

private theorem bind_liftSubst (M : WordModel) (k : Nat) (args : List UInt64) (ρ : Nat → UInt64)
    (σ : Nat → ABT) :
    (fun i => M.den (liftSubst k σ i) (bindWords k args ρ)) =
      bindWords k args (fun i => M.den (σ i) ρ) := by
  funext i
  unfold liftSubst
  by_cases h : i < k
  · simp [h, den, bindWords]
  · simp only [h, ↓reduceIte, den_rename]
    have shift : (fun j => bindWords k args ρ (j + k)) = ρ := by
      funext j
      have hk : ¬ (j + k < k) := Nat.not_lt.mpr (Nat.le_add_left k j)
      simp [bindWords, hk]
    rw [shift]
    simp [bindWords, h]

mutual
  /-- Substitution is composition with the denotations of the substituted terms. -/
  theorem den_subst (M : WordModel) (σ : Nat → ABT) :
      (t : ABT) → (ρ : Nat → UInt64) →
        M.den (subst σ t) ρ = M.den t (fun i => M.den (σ i) ρ)
    | .bvar _, _ => rfl
    | .node op kids, ρ => by
      simp only [subst, den]
      rw [denKids_subst M σ kids ρ]

  theorem denKids_subst (M : WordModel) (σ : Nat → ABT) :
      {ks : List Nat} → (kids : ScopedKids ks) → (ρ : Nat → UInt64) →
        M.denKids (substKids σ kids) ρ = M.denKids kids (fun i => M.den (σ i) ρ)
    | _, .nil, _ => rfl
    | _, .cons k body rest, ρ => by
      simp only [substKids, denKids]
      rw [denKids_subst M σ rest ρ]
      congr 1
      funext args
      rw [den_subst M (liftSubst k σ) body, bind_liftSubst]
end

/-- Contracting a cut is a `let`. -/
theorem den_substAt_zero (M : WordModel) (prod body : ABT) (ρ : Nat → UInt64) :
    M.den (substAt 0 prod body) ρ = M.den body (bindWords 1 [M.den prod ρ] ρ) := by
  unfold substAt
  rw [den_subst]
  congr 1
  funext i
  cases i with
  | zero =>
    simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, den_rename, bindWords, Nat.zero_lt_one,
      List.getD_cons_zero]
    rfl
  | succ j => simp [substAtEnv, den, bindWords]

/-- The model assigns to every unfoldable constant the value of its body. -/
@[expose] def Satisfies (M : WordModel) (E : GlobalEnv) (U : UnfoldSet) : Prop :=
  ∀ (sym : SymRef) (body : ABT) (envSealed : Bool),
    E sym.id = some (body, envSealed) → (if envSealed then U sym.id else true) = true →
      ∀ ρ, M.den body ρ = M.const sym

/-- The model in which constants and free operators denote zero. -/
@[expose] def zero : WordModel := ⟨fun _ => 0, fun _ _ => 0⟩

/-- Every model satisfies an environment with no definitions. -/
theorem satisfies_of_undefined (M : WordModel) {E : GlobalEnv} (U : UnfoldSet)
    (undefined : ∀ id, E id = none) : M.Satisfies E U := by
  intro sym body envSealed hDef
  rw [undefined] at hDef
  cases hDef

end WordModel

private theorem sub_as_add_neg (a b : UInt64) : a - b = a + (0 - 1) * b := by
  rw [UInt64.sub_eq_add_neg, UInt64.zero_sub, UInt64.neg_mul, UInt64.one_mul]

mutual
  /-- Conversion, in any guard profile, preserves the word denotation in every
  model of the environment. -/
  theorem ConvRelIn.den_eq (M : WordModel) {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
      (sat : M.Satisfies E U) {a b : ABT} :
      ConvRelIn G E U a b → ∀ ρ, M.den a ρ = M.den b ρ
    | .refl _, _ => rfl
    | .symm h, ρ => (ConvRelIn.den_eq M sat h ρ).symm
    | .trans h₁ h₂, ρ => (ConvRelIn.den_eq M sat h₁ ρ).trans (ConvRelIn.den_eq M sat h₂ ρ)
    | .congNode op hk, ρ => by
      simp only [WordModel.den]
      rw [ConvRelKidsIn.denKids_eq M sat hk ρ]
    | .betaCut pol prod ty body _ _, ρ => by
      rw [WordModel.den_cut, WordModel.den_substAt_zero]
    | .deltaUnfold sym body envSealed hDef ok _, ρ => by
      rw [WordModel.den_const]
      exact (sat sym body envSealed hDef ok ρ).symm
    | .prim64Bin op w₁ w₂, _ => rfl
    | .prim64AddComm a b _ _ _, ρ => by
      simp only [WordModel.den_bin, BinPrim64.eval]
      exact UInt64.add_comm _ _
    | .prim64AddAssoc a b c _ _ _ _, ρ => by
      simp only [WordModel.den_bin, BinPrim64.eval]
      exact UInt64.add_assoc _ _ _
    | .prim64AddZero a _ _, ρ => by
      simp only [WordModel.den_bin, WordModel.den_lit, BinPrim64.eval]
      exact UInt64.add_zero _
    | .prim64MulComm a b _ _ _, ρ => by
      simp only [WordModel.den_bin, BinPrim64.eval]
      exact UInt64.mul_comm _ _
    | .prim64MulAssoc a b c _ _ _ _, ρ => by
      simp only [WordModel.den_bin, BinPrim64.eval]
      exact UInt64.mul_assoc _ _ _
    | .prim64MulOne a _ _, ρ => by
      simp only [WordModel.den_bin, WordModel.den_lit, BinPrim64.eval]
      exact UInt64.mul_one _
    | .prim64MulZero a _ _, ρ => by
      simp only [WordModel.den_bin, WordModel.den_lit, BinPrim64.eval]
      exact UInt64.mul_zero
    | .prim64LeftDistrib a b c _ _ _ _, ρ => by
      simp only [WordModel.den_bin, BinPrim64.eval]
      exact UInt64.mul_add
    | .prim64SubAsAddNeg a b _ _ _, ρ => by
      simp only [WordModel.den_bin, WordModel.den_lit, BinPrim64.eval]
      exact sub_as_add_neg _ _

  theorem ConvRelKidsIn.denKids_eq (M : WordModel) {G : ConvGuard} {E : GlobalEnv}
      {U : UnfoldSet} (sat : M.Satisfies E U) {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ConvRelKidsIn G E U k₁ k₂ → ∀ ρ, M.denKids k₁ ρ = M.denKids k₂ ρ
    | .nil, _ => rfl
    | .cons k hb hr, ρ => by
      simp only [WordModel.denKids]
      rw [ConvRelKidsIn.denKids_eq M sat hr ρ]
      congr 1
      funext args
      exact ConvRelIn.den_eq M sat hb _
end

/-- Two terms that some model of the environment separates are not convertible. -/
theorem not_convRelIn_of_separated (M : WordModel) {G : ConvGuard} {E : GlobalEnv}
    {U : UnfoldSet} (sat : M.Satisfies E U) {a b : ABT} (ρ : Nat → UInt64)
    (separated : M.den a ρ ≠ M.den b ρ) : ¬ ConvRelIn G E U a b :=
  fun h => separated (ConvRelIn.den_eq M sat h ρ)

/-! ## Literals and closed arithmetic -/

/-- A model exists that satisfies the environment. -/
@[expose] def HasWordModel (E : GlobalEnv) (U : UnfoldSet) : Prop :=
  ∃ M : WordModel, M.Satisfies E U

theorem hasWordModel_of_undefined {E : GlobalEnv} (U : UnfoldSet)
    (undefined : ∀ id, E id = none) : HasWordModel E U :=
  ⟨⟨fun _ => 0, fun _ _ => 0⟩, WordModel.satisfies_of_undefined _ U undefined⟩

/-- Convertible literals are equal, in every environment that has a model. -/
theorem convRelIn_lit_inj {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
    (model : HasWordModel E U) {v w : UInt64}
    (h : ConvRelIn G E U (mkPrimLit v) (mkPrimLit w)) : v = w := by
  obtain ⟨M, sat⟩ := model
  exact ConvRelIn.den_eq M sat h (fun _ => 0)

/-- With no definitions, the kernel's conversion relation does not identify
the literals zero and one. -/
theorem not_convRel_zero_one (U : UnfoldSet) :
    ¬ ConvRel (fun _ => none) U (mkPrimLit 0) (mkPrimLit 1) := by
  intro h
  have eq := convRelIn_lit_inj (hasWordModel_of_undefined U (fun _ => rfl)) h
  exact absurd eq (by decide)

/-- The closed evaluator computes the denotation, in every model. -/
theorem evalPrim64_den (M : WordModel) (ρ : Nat → UInt64) :
    (fuel : Nat) → (t : ABT) → {w : UInt64} → evalPrim64 fuel t = some w → M.den t ρ = w
  | 0, _, _, h => by cases h
  | _ + 1, .bvar _, _, h => by cases h
  | fuel + 1, .node op ks, _, h => by
    cases op with
    | Prim64 p =>
      cases p with
      | lit w₀ =>
        cases ks with
        | nil =>
          injection h with hw
      | bin bop =>
        match ks with
        | .cons _ a (.cons _ b .nil) =>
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
              injection h with hw
              subst hw
              change M.den (mkPrimBin bop a b) ρ = _
              rw [WordModel.den_bin, evalPrim64_den M ρ fuel a hA, evalPrim64_den M ρ fuel b hB]
    | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
    | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | Cut _
    | Const _ | CertCut _ => cases h

/-- Convertible closed arithmetic terms evaluate to the same word. -/
theorem convRelIn_evalPrim64_eq {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
    (model : HasWordModel E U) {a b : ABT} (h : ConvRelIn G E U a b)
    {fa fb : Nat} {v w : UInt64}
    (ha : evalPrim64 fa a = some v) (hb : evalPrim64 fb b = some w) : v = w := by
  obtain ⟨M, sat⟩ := model
  have eq := ConvRelIn.den_eq M sat h (fun _ => 0)
  rwa [evalPrim64_den M _ fa a ha, evalPrim64_den M _ fb b hb] at eq

/-! ## Free operators -/

/-- Operators whose meaning no conversion rule constrains. -/
@[expose] def isFreeHead : KernelOp → Bool
  | .Prim64 _ | .Cut _ | .Const _ => false
  | _ => true

theorem WordModel.apply_free (M : WordModel) {op : KernelOp} (free : isFreeHead op = true)
    (kids : List (List UInt64 → UInt64)) : M.apply op kids = M.op op kids := by
  cases op with
  | Prim64 _ | Cut _ | Const _ => cases free
  | _ => rfl

/-- With no definitions, terms with different free heads are never convertible. -/
theorem not_convRelIn_of_free_heads_ne {G : ConvGuard} {E : GlobalEnv} (U : UnfoldSet)
    (undefined : ∀ id, E id = none) {op₁ op₂ : KernelOp}
    (free₁ : isFreeHead op₁ = true) (free₂ : isFreeHead op₂ = true) (ne : op₁ ≠ op₂)
    (ks₁ : ScopedKids op₁.valence) (ks₂ : ScopedKids op₂.valence) :
    ¬ ConvRelIn G E U (.node op₁ ks₁) (.node op₂ ks₂) := by
  let M : WordModel := ⟨fun _ => 0, fun op _ => if op = op₁ then 0 else 1⟩
  apply not_convRelIn_of_separated M (M.satisfies_of_undefined U undefined) (fun _ => 0)
  simp only [WordModel.den, M.apply_free free₁, M.apply_free free₂]
  simp [M, Ne.symm ne]

/-- With no definitions, a free head is never convertible to a literal. -/
theorem not_convRelIn_free_head_lit {G : ConvGuard} {E : GlobalEnv} (U : UnfoldSet)
    (undefined : ∀ id, E id = none) {op : KernelOp} (free : isFreeHead op = true)
    (ks : ScopedKids op.valence) (w : UInt64) :
    ¬ ConvRelIn G E U (.node op ks) (mkPrimLit w) := by
  let M : WordModel := ⟨fun _ => 0, fun _ _ => if w = 0 then 1 else 0⟩
  apply not_convRelIn_of_separated M (M.satisfies_of_undefined U undefined) (fun _ => 0)
  simp only [WordModel.den, M.apply_free free, WordModel.den_lit]
  change (if w = 0 then (1 : UInt64) else 0) ≠ w
  intro eq
  by_cases hw : w = 0
  · rw [ite_eq_left hw, hw] at eq
    exact absurd eq (by decide)
  · rw [ite_eq_right hw] at eq
    exact hw eq.symm

/-- With no definitions, a mode shift is injective on literal payloads up to
conversion: the free operators do not collapse their arguments. -/
theorem convRelIn_shift_lit_inj {G : ConvGuard} {E : GlobalEnv} (U : UnfoldSet)
    (undefined : ∀ id, E id = none) (adj : ShiftAdj) {v w : UInt64}
    (h : ConvRelIn G E U (.node (.Shift adj) (.cons 0 (mkPrimLit v) .nil))
      (.node (.Shift adj) (.cons 0 (mkPrimLit w) .nil))) : v = w := by
  let M : WordModel := ⟨fun _ => 0, fun _ kids => match kids with | [k] => k [] | _ => 0⟩
  exact ConvRelIn.den_eq M (M.satisfies_of_undefined U undefined) h (fun _ => 0)

/-! ## Environments without a model -/

private theorem const_conv_lit {E : GlobalEnv} {U : UnfoldSet} {sym : SymRef} {envSealed : Bool}
    (hDef : E sym.id = some (.bvar 0, envSealed))
    (ok : (if envSealed then U sym.id else true) = true) (w : UInt64) :
    ConvRel E U (.node (.Const sym) .nil) (mkPrimLit w) := by
  have unfold : ConvRel E U (.node (.Const sym) .nil) (.bvar 0) :=
    .deltaUnfold sym (.bvar 0) envSealed hDef ok
  have keep : ConvRel E U
      (.node (.Cut .pos) (.cons 0 (mkPrimLit w) (.cons 0 (mkPrimLit 0)
        (.cons 1 (.node (.Const sym) .nil) .nil))))
      (.node (.Const sym) .nil) :=
    .betaCut .pos (mkPrimLit w) (mkPrimLit 0) (.node (.Const sym) .nil) rfl
  have take : ConvRel E U
      (.node (.Cut .pos) (.cons 0 (mkPrimLit w) (.cons 0 (mkPrimLit 0) (.cons 1 (.bvar 0) .nil))))
      (mkPrimLit w) :=
    .betaCut .pos (mkPrimLit w) (mkPrimLit 0) (.bvar 0) rfl
  exact .trans (.symm keep)
    (.trans (.congNode (.Cut .pos) (.cons 0 (.refl _) (.cons 0 (.refl _) (.cons 1 unfold .nil))))
      take)

/-- An unfoldable definition whose body is a free variable makes all literals
convertible. The closedness of definition bodies is not optional. -/
theorem open_definition_collapses {E : GlobalEnv} {U : UnfoldSet} {sym : SymRef}
    {envSealed : Bool} (hDef : E sym.id = some (.bvar 0, envSealed))
    (ok : (if envSealed then U sym.id else true) = true) (v w : UInt64) :
    ConvRel E U (mkPrimLit v) (mkPrimLit w) :=
  .trans (.symm (const_conv_lit hDef ok v)) (const_conv_lit hDef ok w)

/-- Consequently such an environment has no word model. -/
theorem not_hasWordModel_of_open_definition {E : GlobalEnv} {U : UnfoldSet} {sym : SymRef}
    {envSealed : Bool} (hDef : E sym.id = some (.bvar 0, envSealed))
    (ok : (if envSealed then U sym.id else true) = true) : ¬ HasWordModel E U := by
  intro model
  exact absurd (convRelIn_lit_inj model (open_definition_collapses hDef ok 0 1)) (by decide)

private theorem conv_bin {E : GlobalEnv} {U : UnfoldSet} (op : BinPrim64) {a a' b b' : ABT}
    (ha : ConvRel E U a a') (hb : ConvRel E U b b') :
    ConvRel E U (mkPrimBin op a b) (mkPrimBin op a' b') :=
  .congNode (.Prim64 (.bin op)) (.cons 0 ha (.cons 0 hb .nil))

/-- A public word constant defined as its own successor makes zero and one
convertible, through the ring laws. Definitions must be well founded. -/
theorem cyclic_definition_collapses {E : GlobalEnv} {U : UnfoldSet} {sym : SymRef}
    {envSealed : Bool} (pure : isPurePrim64Term (.node (.Const sym) .nil) = true)
    (hDef : E sym.id =
      some (mkPrimBin .add (.node (.Const sym) .nil) (mkPrimLit 1), envSealed))
    (ok : (if envSealed then U sym.id else true) = true) :
    ConvRel E U (mkPrimLit 0) (mkPrimLit 1) := by
  let x : ABT := .node (.Const sym) .nil
  let m : ABT := mkPrimLit (0 - 1)
  have px : isPurePrim64Term x = true := pure
  have pm : isPurePrim64Term m = true := rfl
  have p1 : isPurePrim64Term (mkPrimLit 1) = true := rfl
  have pmx : isPurePrim64Term (mkPrimBin .mul m x) = true := isPurePrim64Term_bin .mul pm px
  have step : ConvRel E U x (mkPrimBin .add x (mkPrimLit 1)) :=
    .deltaUnfold sym _ envSealed hDef ok
  have fold : ConvRel E U (mkPrimBin .add (mkPrimLit 1) m) (mkPrimLit 0) :=
    .prim64Bin .add 1 (0 - 1)
  have zero : ConvRel E U (mkPrimBin .add x (mkPrimBin .mul m x)) (mkPrimLit 0) :=
    .trans (conv_bin .add (.symm (.prim64MulOne x px)) (.prim64MulComm m x pm px))
      (.trans (.symm (.prim64LeftDistrib x (mkPrimLit 1) m px p1 pm))
        (.trans (conv_bin .mul (.refl x) fold) (.prim64MulZero x px)))
  have one : ConvRel E U
      (mkPrimBin .add (mkPrimBin .add x (mkPrimLit 1)) (mkPrimBin .mul m x)) (mkPrimLit 1) :=
    .trans (conv_bin .add (.prim64AddComm x (mkPrimLit 1) px p1) (.refl _))
      (.trans (.prim64AddAssoc (mkPrimLit 1) x (mkPrimBin .mul m x) p1 px pmx)
        (.trans (conv_bin .add (.refl _) zero) (.prim64AddZero (mkPrimLit 1) p1)))
  exact .trans (.symm zero) (.trans (conv_bin .add step (.refl _)) one)

theorem not_hasWordModel_of_cyclic_definition {E : GlobalEnv} {U : UnfoldSet} {sym : SymRef}
    {envSealed : Bool} (pure : isPurePrim64Term (.node (.Const sym) .nil) = true)
    (hDef : E sym.id =
      some (mkPrimBin .add (.node (.Const sym) .nil) (mkPrimLit 1), envSealed))
    (ok : (if envSealed then U sym.id else true) = true) : ¬ HasWordModel E U := by
  intro model
  exact absurd (convRelIn_lit_inj model (cyclic_definition_collapses pure hDef ok)) (by decide)

/-! ## Grounded environments have a model

A definition settles in round `n + 1` when its body is closed and every
constant in the body is either not unfoldable or settled in round `n`. An
environment is grounded when one round count settles every unfoldable
definition. The values of the constants are then computed by the same rounds. -/

mutual
  /-- Every constant occurring in the term satisfies `p`. -/
  @[expose] def constsAllB (p : SymRef → Bool) : ABT → Bool
    | .bvar _ => true
    | .node op kids => (match op with | .Const sym => p sym | _ => true) && constsAllKidsB p kids

  @[expose] def constsAllKidsB (p : SymRef → Bool) : {ks : List Nat} → ScopedKids ks → Bool
    | _, .nil => true
    | _, .cons _ body rest => constsAllB p body && constsAllKidsB p rest
end

mutual
  theorem constsAllB_mono {p q : SymRef → Bool} (le : ∀ s, p s = true → q s = true) :
      (t : ABT) → constsAllB p t = true → constsAllB q t = true
    | .bvar _, _ => rfl
    | .node op kids, h => by
      simp only [constsAllB, Bool.and_eq_true] at h ⊢
      refine ⟨?_, constsAllKidsB_mono le kids h.2⟩
      cases op with
      | Const sym => exact le sym h.1
      | _ => rfl

  theorem constsAllKidsB_mono {p q : SymRef → Bool} (le : ∀ s, p s = true → q s = true) :
      {ks : List Nat} → (kids : ScopedKids ks) → constsAllKidsB p kids = true →
        constsAllKidsB q kids = true
    | _, .nil, _ => rfl
    | _, .cons _ body rest, h => by
      simp only [constsAllKidsB, Bool.and_eq_true] at h ⊢
      exact ⟨constsAllB_mono le body h.1, constsAllKidsB_mono le rest h.2⟩
end

private theorem apply_congr (c c' : SymRef → UInt64)
    (o : KernelOp → List (List UInt64 → UInt64) → UInt64) (op : KernelOp)
    (same : ∀ sym, op = .Const sym → c sym = c' sym) (kids : List (List UInt64 → UInt64)) :
    (⟨c, o⟩ : WordModel).apply op kids = (⟨c', o⟩ : WordModel).apply op kids := by
  cases op with
  | Const sym => exact same sym rfl
  | Prim64 prim =>
    cases prim with
    | lit _ => rfl
    | bin _ => rcases kids with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  | Cut _ => rcases kids with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl
  | _ => rfl

mutual
  /-- The denotation depends only on the values of the constants that occur. -/
  theorem WordModel.den_congr (c c' : SymRef → UInt64)
      (o : KernelOp → List (List UInt64 → UInt64) → UInt64) (p : SymRef → Bool)
      (agree : ∀ s, p s = true → c s = c' s) :
      (t : ABT) → constsAllB p t = true → ∀ ρ,
        (⟨c, o⟩ : WordModel).den t ρ = (⟨c', o⟩ : WordModel).den t ρ
    | .bvar _, _, _ => rfl
    | .node op kids, h, ρ => by
      simp only [constsAllB, Bool.and_eq_true] at h
      simp only [WordModel.den]
      rw [WordModel.denKids_congr c c' o p agree kids h.2 ρ]
      apply apply_congr
      intro sym eq
      subst eq
      exact agree sym h.1

  theorem WordModel.denKids_congr (c c' : SymRef → UInt64)
      (o : KernelOp → List (List UInt64 → UInt64) → UInt64) (p : SymRef → Bool)
      (agree : ∀ s, p s = true → c s = c' s) :
      {ks : List Nat} → (kids : ScopedKids ks) → constsAllKidsB p kids = true → ∀ ρ,
        (⟨c, o⟩ : WordModel).denKids kids ρ = (⟨c', o⟩ : WordModel).denKids kids ρ
    | _, .nil, _, _ => rfl
    | _, .cons k body rest, h, ρ => by
      simp only [constsAllKidsB, Bool.and_eq_true] at h
      simp only [WordModel.denKids]
      rw [WordModel.denKids_congr c c' o p agree rest h.2 ρ]
      congr 1
      funext args
      exact WordModel.den_congr c c' o p agree body h.1 _
end

/-- A closed term denotes the same word under every environment. -/
theorem WordModel.den_closed (M : WordModel) {t : ABT} (closed : (summaryOf t).looseB = false)
    (ρ ρ' : Nat → UInt64) : M.den t ρ = M.den t ρ' := by
  have fixed : ∀ ρ, M.den t ρ = M.den t (fun _ => 0) := by
    intro ρ
    have h := M.den_subst (fun _ => mkPrimLit 0) t ρ
    rw [closed_subst_bypass _ t closed] at h
    exact h
  rw [fixed ρ, fixed ρ']

/-- The body the environment lets conversion unfold a symbol id to. -/
@[expose] def unfoldBody? (E : GlobalEnv) (U : UnfoldSet) (id : Nat) : Option ABT :=
  match E id with
  | some (body, envSealed) => if (if envSealed then U id else true) then some body else none
  | none => none

theorem unfoldBody?_of_def {E : GlobalEnv} {U : UnfoldSet} {id : Nat} {body : ABT}
    {envSealed : Bool} (hDef : E id = some (body, envSealed))
    (ok : (if envSealed then U id else true) = true) : unfoldBody? E U id = some body := by
  simp only [unfoldBody?, hDef, ok, ↓reduceIte]

/-- The symbol id settles within `n` rounds. -/
@[expose] def settlesAt (E : GlobalEnv) (U : UnfoldSet) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, id =>
    match unfoldBody? E U id with
    | none => false
    | some body =>
      !(summaryOf body).looseB &&
        constsAllB (fun s => (unfoldBody? E U s.id).isNone || settlesAt E U n s.id) body

/-- One round count settles every unfoldable definition. -/
@[expose] def Grounded (E : GlobalEnv) (U : UnfoldSet) : Prop :=
  ∃ rounds : Nat, ∀ id body, unfoldBody? E U id = some body → settlesAt E U rounds id = true

/-- Value of a symbol id after `n` rounds, with all free operators at zero. -/
@[expose] def constAt (E : GlobalEnv) (U : UnfoldSet) : Nat → Nat → UInt64
  | 0, _ => 0
  | n + 1, id =>
    match unfoldBody? E U id with
    | none => 0
    | some body =>
      (⟨fun s => constAt E U n s.id, fun _ _ => 0⟩ : WordModel).den body (fun _ => 0)

private theorem constAt_free {E : GlobalEnv} {U : UnfoldSet} {id : Nat}
    (free : unfoldBody? E U id = none) : ∀ n, constAt E U n id = 0
  | 0 => rfl
  | n + 1 => by simp only [constAt, free]

private theorem constAt_succ {E : GlobalEnv} {U : UnfoldSet} {id : Nat} {body : ABT}
    (hb : unfoldBody? E U id = some body) (n : Nat) :
    constAt E U (n + 1) id =
      (⟨fun s => constAt E U n s.id, fun _ _ => 0⟩ : WordModel).den body (fun _ => 0) := by
  rw [constAt]
  simp only [hb]

private theorem settlesAt_intro {E : GlobalEnv} {U : UnfoldSet} {n id : Nat} {body : ABT}
    (hb : unfoldBody? E U id = some body) (closed : (summaryOf body).looseB = false)
    (consts : constsAllB
      (fun s => (unfoldBody? E U s.id).isNone || settlesAt E U n s.id) body = true) :
    settlesAt E U (n + 1) id = true := by
  rw [settlesAt]
  simp only [hb, closed, consts, Bool.not_false, Bool.and_self]

private theorem settlesAt_succ {E : GlobalEnv} {U : UnfoldSet} {n id : Nat}
    (h : settlesAt E U (n + 1) id = true) :
    ∃ body, unfoldBody? E U id = some body ∧ (summaryOf body).looseB = false ∧
      constsAllB (fun s => (unfoldBody? E U s.id).isNone || settlesAt E U n s.id) body = true := by
  unfold settlesAt at h
  cases hb : unfoldBody? E U id with
  | none => rw [hb] at h; cases h
  | some body =>
    rw [hb] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨body, rfl, h.1, h.2⟩

/-- Once settled, the value of a definition no longer changes. -/
private theorem constAt_stable {E : GlobalEnv} {U : UnfoldSet} :
    (n : Nat) → (id : Nat) → settlesAt E U n id = true →
      ∀ m, n ≤ m → constAt E U m id = constAt E U n id
  | 0, _, h, _, _ => by cases h
  | n + 1, id, h, m, le => by
    obtain ⟨body, hb, _, consts⟩ := settlesAt_succ h
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero n)
    | succ m =>
      rw [constAt_succ hb m, constAt_succ hb n]
      apply WordModel.den_congr _ _ _ _ _ body consts
      intro s hs
      cases free : unfoldBody? E U s.id with
      | none => rw [constAt_free free, constAt_free free]
      | some _ =>
        rw [free] at hs
        exact constAt_stable n s.id (by simpa using hs) m (Nat.le_of_succ_le_succ le)

/-- A grounded environment has a word model: its unfoldable constants take
the values computed by the settling rounds. -/
theorem hasWordModel_of_grounded {E : GlobalEnv} {U : UnfoldSet} (grounded : Grounded E U) :
    HasWordModel E U := by
  obtain ⟨rounds, settled⟩ := grounded
  refine ⟨⟨fun s => constAt E U rounds s.id, fun _ _ => 0⟩, ?_⟩
  intro sym body envSealed hDef ok ρ
  have hb := unfoldBody?_of_def hDef ok
  have hs := settled sym.id body hb
  cases rounds with
  | zero => cases hs
  | succ n =>
    obtain ⟨body', hb', closed, consts⟩ := settlesAt_succ hs
    cases Option.some.inj (hb.symm.trans hb')
    rw [WordModel.den_closed _ closed ρ (fun _ => 0)]
    change _ = constAt E U (n + 1) sym.id
    rw [constAt_succ hb n]
    apply WordModel.den_congr _ _ _ _ _ body consts
    intro s hsOk
    cases free : unfoldBody? E U s.id with
    | none => rw [constAt_free free, constAt_free free]
    | some _ =>
      rw [free] at hsOk
      exact constAt_stable n s.id (by simpa using hsOk) (n + 1) (Nat.le_succ n)

/-- Under a grounded environment convertible literals are equal. -/
theorem convRelIn_lit_inj_of_grounded {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
    (grounded : Grounded E U) {v w : UInt64}
    (h : ConvRelIn G E U (mkPrimLit v) (mkPrimLit w)) : v = w :=
  convRelIn_lit_inj (hasWordModel_of_grounded grounded) h

theorem not_convRel_zero_one_of_grounded {E : GlobalEnv} {U : UnfoldSet}
    (grounded : Grounded E U) : ¬ ConvRel E U (mkPrimLit 0) (mkPrimLit 1) :=
  fun h => absurd (convRelIn_lit_inj_of_grounded grounded h) (by decide)

/-- The rank formulation: every unfoldable definition has a closed body whose
constants are not unfoldable or of strictly lower rank, and ranks are bounded. -/
theorem grounded_of_rank {E : GlobalEnv} {U : UnfoldSet} (rank : Nat → Nat) (bound : Nat)
    (ranked : ∀ id body, unfoldBody? E U id = some body →
      rank id < bound ∧ (summaryOf body).looseB = false ∧
        constsAllB (fun s => (unfoldBody? E U s.id).isNone || decide (rank s.id < rank id))
          body = true) :
    Grounded E U := by
  have settle : ∀ r id body, unfoldBody? E U id = some body → rank id ≤ r →
      settlesAt E U (r + 1) id = true := by
    intro r
    induction r with
    | zero =>
      intro id body hb le
      obtain ⟨_, closed, consts⟩ := ranked id body hb
      refine settlesAt_intro hb closed (constsAllB_mono ?_ body consts)
      intro s hs
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
      rcases hs with free | lt
      · exact .inl free
      · omega
    | succ r ih =>
      intro id body hb le
      obtain ⟨_, closed, consts⟩ := ranked id body hb
      refine settlesAt_intro hb closed (constsAllB_mono ?_ body consts)
      intro s hs
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
      rcases hs with free | lt
      · exact .inl free
      · cases hsb : unfoldBody? E U s.id with
        | none => exact .inl rfl
        | some sbody => exact .inr (ih s.id sbody hsb (by omega))
  refine ⟨bound, fun id body hb => ?_⟩
  have lt := (ranked id body hb).1
  have h := settle (bound - 1) id body hb (by omega)
  rwa [show bound - 1 + 1 = bound by omega] at h

/-! ### A Boolean check on an explicit list of unfoldable definitions -/

/-- First body listed for a symbol id. -/
@[expose] def lookupDef (defs : List (Nat × ABT)) (id : Nat) : Option ABT :=
  (defs.find? (fun d => d.1 == id)).map (·.2)

/-- The rounds of `settlesAt`, reading definitions from the list. -/
@[expose] def settlesIn (defs : List (Nat × ABT)) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, id =>
    match lookupDef defs id with
    | none => false
    | some body =>
      !(summaryOf body).looseB &&
        constsAllB (fun s => (lookupDef defs s.id).isNone || settlesIn defs n s.id) body

/-- Every listed definition settles within `rounds` rounds. -/
@[expose] def checkGrounded (defs : List (Nat × ABT)) (rounds : Nat) : Bool :=
  defs.all (fun d => settlesIn defs rounds d.1)

private theorem settlesIn_eq {E : GlobalEnv} {U : UnfoldSet} {defs : List (Nat × ABT)}
    (lists : ∀ id, unfoldBody? E U id = lookupDef defs id) :
    ∀ n id, settlesIn defs n id = settlesAt E U n id
  | 0, _ => rfl
  | n + 1, id => by
    have ih : (fun s : SymRef => (lookupDef defs s.id).isNone || settlesIn defs n s.id) =
        (fun s : SymRef => (unfoldBody? E U s.id).isNone || settlesAt E U n s.id) := by
      funext s
      rw [lists s.id, settlesIn_eq lists n s.id]
    rw [settlesIn, settlesAt, ih, lists id]

/-- If the list holds exactly the unfoldable definitions of the environment
and the check accepts, the environment is grounded. -/
theorem grounded_of_checkGrounded {E : GlobalEnv} {U : UnfoldSet} (defs : List (Nat × ABT))
    (rounds : Nat) (lists : ∀ id, unfoldBody? E U id = lookupDef defs id)
    (ok : checkGrounded defs rounds = true) : Grounded E U := by
  refine ⟨rounds, fun id body hb => ?_⟩
  rw [lists id] at hb
  unfold lookupDef at hb
  cases hf : defs.find? (fun d => d.1 == id) with
  | none => rw [hf] at hb; cases hb
  | some d =>
    have mem := List.mem_of_find?_eq_some hf
    have same : d.1 = id := by simpa using List.find?_some hf
    have settled := List.all_eq_true.mp ok d mem
    rw [same, settlesIn_eq lists] at settled
    exact settled

/-- The accepted list therefore gives a word model of the environment. -/
theorem hasWordModel_of_checkGrounded {E : GlobalEnv} {U : UnfoldSet} (defs : List (Nat × ABT))
    (rounds : Nat) (lists : ∀ id, unfoldBody? E U id = lookupDef defs id)
    (ok : checkGrounded defs rounds = true) : HasWordModel E U :=
  hasWordModel_of_grounded (grounded_of_checkGrounded defs rounds lists ok)

/-- More rounds settle at least as much. -/
theorem settlesAt_mono {E : GlobalEnv} {U : UnfoldSet} :
    (n : Nat) → (id : Nat) → settlesAt E U n id = true → settlesAt E U (n + 1) id = true
  | 0, _, h => by cases h
  | n + 1, id, h => by
    obtain ⟨body, hb, closed, consts⟩ := settlesAt_succ h
    refine settlesAt_intro hb closed (constsAllB_mono ?_ body consts)
    intro s hs
    simp only [Bool.or_eq_true] at hs ⊢
    exact hs.imp (fun free => free) (settlesAt_mono n s.id)

end Aurora.Core.Judge

end
