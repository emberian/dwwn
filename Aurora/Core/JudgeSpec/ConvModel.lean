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

end Aurora.Core.Judge

end
