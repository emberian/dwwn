module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvTape

-- Match the executable’s eliminators in the reduction proofs below.
set_option backward.match.sparseCases false

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-- **Closed `Prim64` Evaluator Soundness (`evalPrim64_sound`):**
Every ground `Prim64` expression tree evaluated to `w : UInt64` is `ConvRel`-equivalent to `lit w`. -/
theorem evalPrim64_sound {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet) :
    (fuel : Nat) → (t : ABT) → {w : UInt64} →
    evalPrim64 fuel t = some w →
    ConvRelIn G E U t (mkPrimLit w)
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
                  have hRelA := evalPrim64_sound (G := G) E U fuel a hA
                  have hRelB := evalPrim64_sound (G := G) E U fuel b hB
                  exact .trans (.congNode (.Prim64 (.bin bop)) (.cons 0 hRelA (.cons 0 hRelB .nil)))
                    (.prim64Bin bop w₁ w₂)
    | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
    | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | Cut _
    | Const _ | CertCut _ => cases h

/-- **Reflective `.normEval` Soundness (`normEval_sound`):**
Two ground `Prim64` trees evaluating to the same `UInt64` are `ConvRelIn G E U`-convertible. -/
theorem normEval_sound {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (lhs rhs : ABT)
    {w₁ w₂ : UInt64}
    (hL : evalPrim64 fuel lhs = some w₁)
    (hR : evalPrim64 fuel rhs = some w₂)
    (hEq : w₁ = w₂) :
    ConvRelIn G E U lhs rhs := by
  subst hEq
  exact .trans (evalPrim64_sound E U fuel lhs hL) (.symm (evalPrim64_sound E U fuel rhs hR))

/-- The ring laws with congruence and literal folding, and nothing else. Every
profile that enables the ring laws contains it. -/
@[expose] def ConvGuard.ringOnly : ConvGuard := ⟨true, fun _ => false, fun _ => false⟩

theorem ConvGuard.ringOnly_le {G : ConvGuard} (ring : G.ring = true) : ConvGuard.ringOnly.Le G :=
  ⟨fun _ => ring, fun _ h => absurd h Bool.false_ne_true, fun _ h => absurd h Bool.false_ne_true⟩

private theorem primAtom_eq {x y : PrimAtom} (h : x.term = y.term) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem convRel_bin {E : GlobalEnv} {U : UnfoldSet} {op : BinPrim64} {a a' b b' : ABT}
    (hA : ConvRelIn .ringOnly E U a a') (hB : ConvRelIn .ringOnly E U b b') :
    ConvRelIn .ringOnly E U (mkPrimBin op a b) (mkPrimBin op a' b') :=
  .congNode (.Prim64 (.bin op)) (.cons 0 hA (.cons 0 hB .nil))

private theorem pureMono : (m : List PrimAtom) → isPurePrim64Term (monoToABT m) = true
  | [] => rfl
  | a :: as => isPurePrim64Term_bin .mul a.isPure (pureMono as)

private theorem pureTerm (c : UInt64) (m : List PrimAtom) :
    isPurePrim64Term (polyTermToABT c m) = true :=
  isPurePrim64Term_bin .mul (a := mkPrimLit c) rfl (pureMono m)

private theorem purePoly : (p : PrimPoly) → isPurePrim64Term (polyToABT p) = true
  | [] => rfl
  | (c, m) :: rest => isPurePrim64Term_bin .add (pureTerm c m) (purePoly rest)

private theorem convRel_add_zero_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT)
    (ha : isPurePrim64Term a = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .add (mkPrimLit 0) a) a :=
  .trans (.prim64AddComm (mkPrimLit 0) a rfl ha) (.prim64AddZero a ha)

private theorem convRel_mul_zero_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT)
    (ha : isPurePrim64Term a = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .mul (mkPrimLit 0) a) (mkPrimLit 0) :=
  .trans (.prim64MulComm (mkPrimLit 0) a rfl ha) (.prim64MulZero a ha)

private theorem convRel_mul_one_l {E : GlobalEnv} {U : UnfoldSet} (a : ABT)
    (ha : isPurePrim64Term a = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .mul (mkPrimLit 1) a) a :=
  .trans (.prim64MulComm (mkPrimLit 1) a rfl ha) (.prim64MulOne a ha)

private theorem convRel_right_distrib {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT)
    (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
    (hc : isPurePrim64Term c = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .mul (mkPrimBin .add a b) c)
                (mkPrimBin .add (mkPrimBin .mul a c) (mkPrimBin .mul b c)) :=
  .trans (.prim64MulComm (mkPrimBin .add a b) c (isPurePrim64Term_bin .add ha hb) hc)
    (.trans (.prim64LeftDistrib c a b hc ha hb)
      (convRel_bin (.prim64MulComm c a hc ha) (.prim64MulComm c b hc hb)))

private theorem convRel_add_swap12 {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT)
    (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
    (hc : isPurePrim64Term c = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .add a (mkPrimBin .add b c))
                (mkPrimBin .add b (mkPrimBin .add a c)) :=
  .trans (.symm (.prim64AddAssoc a b c ha hb hc))
    (.trans (convRel_bin (.prim64AddComm a b ha hb) (.refl c)) (.prim64AddAssoc b a c hb ha hc))

private theorem convRel_mul_swap12 {E : GlobalEnv} {U : UnfoldSet} (a b c : ABT)
    (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
    (hc : isPurePrim64Term c = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .mul a (mkPrimBin .mul b c))
                (mkPrimBin .mul b (mkPrimBin .mul a c)) :=
  .trans (.symm (.prim64MulAssoc a b c ha hb hc))
    (.trans (convRel_bin (.prim64MulComm a b ha hb) (.refl c)) (.prim64MulAssoc b a c hb ha hc))

private theorem convRel_mul_swap23 {E : GlobalEnv} {U : UnfoldSet} (a b c d : ABT)
    (ha : isPurePrim64Term a = true) (hb : isPurePrim64Term b = true)
    (hc : isPurePrim64Term c = true) (hd : isPurePrim64Term d = true) :
    ConvRelIn .ringOnly E U (mkPrimBin .mul (mkPrimBin .mul a b) (mkPrimBin .mul c d))
                (mkPrimBin .mul (mkPrimBin .mul a c) (mkPrimBin .mul b d)) :=
  .trans (.prim64MulAssoc a b (mkPrimBin .mul c d) ha hb (isPurePrim64Term_bin .mul hc hd))
    (.trans (convRel_bin (.refl a) (convRel_mul_swap12 b c d hb hc hd))
      (.symm (.prim64MulAssoc a c (mkPrimBin .mul b d) ha hc (isPurePrim64Term_bin .mul hb hd))))

private theorem eq_of_monoEq : {m₁ m₂ : List PrimAtom} → monoEq m₁ m₂ = true → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    unfold monoEq at h
    simp only [Bool.and_eq_true] at h
    rw [primAtom_eq (eq_of_abtEq h.1), eq_of_monoEq h.2]

private theorem eq_of_polyEq : {p₁ p₂ : PrimPoly} → polyEq p₁ p₂ = true → p₁ = p₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (c₁, m₁) :: p₁, (c₂, m₂) :: p₂, h => by
    unfold polyEq at h
    simp only [Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1, eq_of_monoEq h.1.2, eq_of_polyEq h.2]

private theorem insertMonoAtom_sound (E : GlobalEnv) (U : UnfoldSet) (a : PrimAtom) :
    (m : List PrimAtom) →
    ConvRelIn .ringOnly E U (monoToABT (insertMonoAtom a m)) (mkPrimBin .mul a.term (monoToABT m))
  | [] => .refl _
  | b :: bs => by
    unfold insertMonoAtom
    cases abtCmp a.term b.term with
    | lt | eq => exact .refl _
    | gt =>
      unfold monoToABT
      exact .trans (convRel_bin (.refl b.term) (insertMonoAtom_sound E U a bs))
        (convRel_mul_swap12 b.term a.term (monoToABT bs) b.isPure a.isPure (pureMono bs))

private theorem mulMono_sound (E : GlobalEnv) (U : UnfoldSet) :
    (m₁ m₂ : List PrimAtom) →
    ConvRelIn .ringOnly E U (monoToABT (mulMono m₁ m₂)) (mkPrimBin .mul (monoToABT m₁) (monoToABT m₂))
  | [], m₂ => .symm (convRel_mul_one_l (monoToABT m₂) (pureMono m₂))
  | a :: as, m₂ =>
    .trans (insertMonoAtom_sound E U a (mulMono as m₂))
      (.trans (convRel_bin (.refl a.term) (mulMono_sound E U as m₂))
        (.symm (.prim64MulAssoc a.term (monoToABT as) (monoToABT m₂) a.isPure (pureMono as) (pureMono m₂))))

private theorem addPolyTerm_sound (E : GlobalEnv) (U : UnfoldSet) (c : UInt64) (m : List PrimAtom) :
    (p : PrimPoly) →
    ConvRelIn .ringOnly E U (polyToABT (addPolyTerm c m p)) (mkPrimBin .add (polyTermToABT c m) (polyToABT p))
  | [] => by
    unfold addPolyTerm
    cases hc : decide (c = 0) with
    | true =>
      simp only [↓reduceIte]
      have hcz : c = 0 := of_decide_eq_true hc
      subst hcz
      exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m) (pureMono m)) (.refl _)) (.prim64AddZero _ rfl))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .refl _
  | (c₀, m₀) :: rest => by
    unfold addPolyTerm
    cases hc : decide (c = 0) with
    | true =>
      simp only [↓reduceIte]
      have hcz : c = 0 := of_decide_eq_true hc
      subst hcz
      exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m) (pureMono m)) (.refl _))
        (convRel_add_zero_l _ (purePoly ((c₀, m₀) :: rest))))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hm : monoEq m m₀ with
      | true =>
        simp only [↓reduceIte]
        have hmeq : m = m₀ := eq_of_monoEq hm
        subst hmeq
        have hCombine :
            ConvRelIn .ringOnly E U
              (mkPrimBin .add (polyTermToABT (c + c₀) m) (polyToABT rest))
              (mkPrimBin .add (polyTermToABT c m) (polyToABT ((c₀, m) :: rest))) := by
          have hSum : ConvRelIn .ringOnly E U (mkPrimLit (c + c₀)) (mkPrimBin .add (mkPrimLit c) (mkPrimLit c₀)) :=
            .symm (.prim64Bin .add c c₀)
          have hDist :
              ConvRelIn .ringOnly E U
                (mkPrimBin .mul (mkPrimLit (c + c₀)) (monoToABT m))
                (mkPrimBin .add (mkPrimBin .mul (mkPrimLit c) (monoToABT m))
                                (mkPrimBin .mul (mkPrimLit c₀) (monoToABT m))) :=
            .trans (convRel_bin hSum (.refl _))
              (convRel_right_distrib (mkPrimLit c) (mkPrimLit c₀) (monoToABT m) rfl rfl (pureMono m))
          exact .trans (convRel_bin hDist (.refl (polyToABT rest)))
            (.prim64AddAssoc (polyTermToABT c m) (polyTermToABT c₀ m) (polyToABT rest)
              (pureTerm c m) (pureTerm c₀ m) (purePoly rest))
        cases hcz : decide (c + c₀ = 0) with
        | true =>
          simp only [↓reduceIte]
          have hz : c + c₀ = 0 := of_decide_eq_true hcz
          have hZeroDrop :
              ConvRelIn .ringOnly E U (polyToABT rest)
                (mkPrimBin .add (polyTermToABT (c + c₀) m) (polyToABT rest)) := by
            rw [hz]
            exact .symm (.trans (convRel_bin (convRel_mul_zero_l (monoToABT m) (pureMono m)) (.refl _))
              (convRel_add_zero_l _ (purePoly rest)))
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
            (convRel_add_swap12 (polyTermToABT c₀ m₀) (polyTermToABT c m) (polyToABT rest)
              (pureTerm c₀ m₀) (pureTerm c m) (purePoly rest))

private theorem addPoly_sound (E : GlobalEnv) (U : UnfoldSet) :
    (p₁ p₂ : PrimPoly) →
    ConvRelIn .ringOnly E U (polyToABT (addPoly p₁ p₂)) (mkPrimBin .add (polyToABT p₁) (polyToABT p₂))
  | [], p₂ => .symm (convRel_add_zero_l (polyToABT p₂) (purePoly p₂))
  | (c, m) :: rest, p₂ =>
    .trans (addPolyTerm_sound E U c m (addPoly rest p₂))
      (.trans (convRel_bin (.refl _) (addPoly_sound E U rest p₂))
        (.symm (.prim64AddAssoc (polyTermToABT c m) (polyToABT rest) (polyToABT p₂)
          (pureTerm c m) (purePoly rest) (purePoly p₂))))

private theorem mulPolyTerm_sound (E : GlobalEnv) (U : UnfoldSet) (c : UInt64) (m : List PrimAtom) :
    (p : PrimPoly) →
    ConvRelIn .ringOnly E U (polyToABT (mulPolyTerm c m p)) (mkPrimBin .mul (polyTermToABT c m) (polyToABT p))
  | [] => .symm (.prim64MulZero (polyTermToABT c m) (pureTerm c m))
  | (c₀, m₀) :: rest => by
    have hHead :
        ConvRelIn .ringOnly E U (polyTermToABT (c * c₀) (mulMono m m₀))
          (mkPrimBin .mul (polyTermToABT c m) (polyTermToABT c₀ m₀)) := by
      have hCoeff : ConvRelIn .ringOnly E U (mkPrimLit (c * c₀)) (mkPrimBin .mul (mkPrimLit c) (mkPrimLit c₀)) :=
        .symm (.prim64Bin .mul c c₀)
      exact .trans (convRel_bin hCoeff (mulMono_sound E U m m₀))
        (.symm (convRel_mul_swap23 (mkPrimLit c) (monoToABT m) (mkPrimLit c₀) (monoToABT m₀)
          rfl (pureMono m) rfl (pureMono m₀)))
    exact .trans (addPolyTerm_sound E U (c * c₀) (mulMono m m₀) (mulPolyTerm c m rest))
      (.trans (convRel_bin hHead (mulPolyTerm_sound E U c m rest))
        (.symm (.prim64LeftDistrib (polyTermToABT c m) (polyTermToABT c₀ m₀) (polyToABT rest)
          (pureTerm c m) (pureTerm c₀ m₀) (purePoly rest))))

private theorem mulPoly_sound (E : GlobalEnv) (U : UnfoldSet) :
    (p₁ p₂ : PrimPoly) →
    ConvRelIn .ringOnly E U (polyToABT (mulPoly p₁ p₂)) (mkPrimBin .mul (polyToABT p₁) (polyToABT p₂))
  | [], p₂ => .symm (convRel_mul_zero_l (polyToABT p₂) (purePoly p₂))
  | (c, m) :: rest, p₂ =>
    .trans (addPoly_sound E U (mulPolyTerm c m p₂) (mulPoly rest p₂))
      (.trans (convRel_bin (mulPolyTerm_sound E U c m p₂) (mulPoly_sound E U rest p₂))
        (.symm (convRel_right_distrib (polyTermToABT c m) (polyToABT rest) (polyToABT p₂)
          (pureTerm c m) (purePoly rest) (purePoly p₂))))

private theorem atomNorm_sound (E : GlobalEnv) (U : UnfoldSet) (a : PrimAtom) :
    ConvRelIn .ringOnly E U a.term (polyToABT [(1, [a])]) :=
  .symm (.trans (.prim64AddZero _ (pureTerm 1 [a]))
    (.trans (convRel_mul_one_l _ (pureMono [a])) (.prim64MulOne _ a.isPure)))

private theorem normPolyOfPure_sound (E : GlobalEnv) (U : UnfoldSet) :
    (t : ABT) → (ht : isPurePrim64Term t = true) → ConvRelIn .ringOnly E U t (polyToABT (normPolyOfPure t ht))
  | .bvar i, _ => atomNorm_sound E U (.bvar i)
  | .node (.Const sym) ks, ht => atomNorm_sound E U ⟨.node (.Const sym) ks, ht⟩
  | .node (.Prim64 (.lit w)) .nil, _ => by
    have hT := addPolyTerm_sound E U w [] []
    have hSimpl : ConvRelIn .ringOnly E U
        (mkPrimBin .add (mkPrimBin .mul (mkPrimLit w) (mkPrimLit 1)) (mkPrimLit 0))
        (mkPrimLit w) :=
      .trans (.prim64AddZero _ rfl) (.prim64MulOne _ rfl)
    exact .trans (.symm hSimpl) (.symm hT)
  | .node (.Prim64 (.bin bop)) (.cons _ a (.cons _ b .nil)), ht => by
    have ha : isPurePrim64Term a = true := Bool.left_eq_true_of_and_eq_true ht
    have hb : isPurePrim64Term b = true := Bool.right_eq_true_of_and_eq_true ht
    let pa := normPolyOfPure a ha
    let pb := normPolyOfPure b hb
    have hA := normPolyOfPure_sound E U a ha
    have hB := normPolyOfPure_sound E U b hb
    cases bop with
    | add => exact .trans (convRel_bin hA hB) (.symm (addPoly_sound E U pa pb))
    | mul => exact .trans (convRel_bin hA hB) (.symm (mulPoly_sound E U pa pb))
    | sub =>
      have hNegTerm : ConvRelIn .ringOnly E U (mkPrimLit (0 - 1)) (polyTermToABT (0 - 1) []) :=
        .symm (.prim64MulOne (mkPrimLit (0 - 1)) rfl)
      have hNegB : ConvRelIn .ringOnly E U (mkPrimBin .mul (mkPrimLit (0 - 1)) b)
          (polyToABT (mulPolyTerm (0 - 1) [] pb)) :=
        .trans (convRel_bin hNegTerm hB) (.symm (mulPolyTerm_sound E U (0 - 1) [] pb))
      exact .trans (.prim64SubAsAddNeg a b ha hb)
        (.trans (convRel_bin hA hNegB)
          (.symm (addPoly_sound E U pa (mulPolyTerm (0 - 1) [] pb))))
    | bitXor => exact atomNorm_sound E U ⟨mkPrimBin .bitXor a b, ht⟩
    | bitAnd => exact atomNorm_sound E U ⟨mkPrimBin .bitAnd a b, ht⟩
  | .node (.Univ ..) _, h | .node .Hom _, h | .node (.Coh _) _, h
  | .node (.Data ..) _, h | .node (.Con ..) _, h | .node (.ElimPos ..) _, h
  | .node (.Codata ..) _, h | .node (.Cocase _) _, h | .node (.Obs ..) _, h
  | .node (.Isect _) _, h | .node (.Shift _) _, h | .node (.Cut _) _, h
  | .node (.CertCut _) _, h => by cases h

/-- Successful normalization both establishes scalar purity and derives the
equation between the input and its reified normal form, in every profile
with the ring laws. -/
theorem normPoly_sound_in {G : ConvGuard} (ring : G.ring = true) (E : GlobalEnv) (U : UnfoldSet)
    (t : ABT) {p : PrimPoly} (h : normPoly t = some p) :
    isPurePrim64Term t = true ∧ ConvRelIn G E U t (polyToABT p) := by
  unfold normPoly at h
  split at h
  · rename_i ht
    cases h
    exact ⟨ht, (normPolyOfPure_sound E U t ht).weaken (ConvGuard.ringOnly_le ring)⟩
  · cases h

theorem normPoly_sound (E : GlobalEnv) (U : UnfoldSet) (t : ABT) {p : PrimPoly}
    (h : normPoly t = some p) :
    isPurePrim64Term t = true ∧ ConvRel E U t (polyToABT p) :=
  normPoly_sound_in rfl E U t h

/-- Ring reflection compares two successful results. Two refusals never
establish an equation, even if both have the same reason for refusal. -/
theorem normPolyEq_sound_in {G : ConvGuard} (ring : G.ring = true) (E : GlobalEnv)
    (U : UnfoldSet) (lhs rhs : ABT) (hEq : normPolyEq lhs rhs = true) :
    ConvRelIn G E U lhs rhs := by
  unfold normPolyEq at hEq
  cases hl : normPoly lhs with
  | none => rw [hl] at hEq; cases hEq
  | some p =>
    rw [hl] at hEq
    cases hr : normPoly rhs with
    | none => rw [hr] at hEq; cases hEq
    | some q =>
      rw [hr] at hEq
      have he : p = q := eq_of_polyEq hEq
      cases he
      exact .trans (normPoly_sound_in ring E U lhs hl).2
        (.symm (normPoly_sound_in ring E U rhs hr).2)

theorem normPolyEq_sound (E : GlobalEnv) (U : UnfoldSet) (lhs rhs : ABT)
    (hEq : normPolyEq lhs rhs = true) :
    ConvRel E U lhs rhs :=
  normPolyEq_sound_in rfl E U lhs rhs hEq

theorem normPolyEq_pure {lhs rhs : ABT} (ok : normPolyEq lhs rhs = true) :
    isPurePrim64Term lhs = true ∧ isPurePrim64Term rhs = true := by
  rw [← normPoly_isSome, ← normPoly_isSome]
  unfold normPolyEq at ok
  cases hl : normPoly lhs with
  | none => rw [hl] at ok; cases ok
  | some _ =>
    rw [hl] at ok
    cases hr : normPoly rhs with
    | none => rw [hr] at ok; cases ok
    | some _ => exact ⟨rfl, rfl⟩

theorem normPolyEq_word_cancel :
    let a := mkPrimBin .bitXor (.node (.Const ⟨42, false, .L⟩) .nil) (.bvar 7)
    normPolyEq (mkPrimBin .sub a a) (mkPrimLit 0) = true := by
  let a : PrimAtom := ⟨mkPrimBin .bitXor (.node (.Const ⟨42, false, .L⟩) .nil) (.bvar 7), rfl⟩
  have hm : monoEq [a] [a] = true := by
    change (abtEq a.term a.term && true) = true
    rw [abtEq_refl]
    rfl
  change polyEq (addPolyTerm 1 [a] [(0 - 1, [a])]) [] = true
  unfold addPolyTerm
  rw [hm]
  rfl

theorem normPolyEq_universe_rejected :
    normPolyEq (mkPrimBin .mul (mkPrimLit 0) (.node (.Univ 0 false) .nil)) (mkPrimLit 0) = false := rfl

theorem normPolyEq_bitwise_impurity_rejected :
    let bad := mkPrimBin .bitAnd (.node (.Const ⟨42, true, .L⟩) .nil) (mkPrimLit 3)
    normPolyEq (mkPrimBin .sub bad bad) (mkPrimLit 0) = false := rfl

end Aurora.Core.Judge

end
