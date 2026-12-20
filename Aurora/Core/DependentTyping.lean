module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.JudgeSpec

/-!
# `Aurora.Core.DependentTyping` — Intrinsic Dependent Polarized Adjoint Typing & Bidirectional Checker Over `ABT(KernelOp)`

Equips `Aurora.Core.ABT.ABT` (`KernelOp`) directly — with **zero** side-ASTs — with its full
dependent, polarized, resource-graded type theory across the four-mode preorder
`(L_SkewRig ⇄ K_μ~μ) < M_0 < G`:

1. **Single-Conclusion Dependent `M_0`, Substructural `L`, & Isolated Ghost `G` Over `ABT(KernelOp)`**:
   - Stratified cumulative `Univ ℓ isGhostProp` (`isGhostProp = true` isolated to `G` with
     `ghost_no_downward_runtime_flow`);
   - Dependent products `Π (x :^q A) B(x)` (`Codata`) and dependent sums `Σ (x :^q A) B(x)` (`Data`)
     where `B` sits inside a genuine `Scope 1` `ABT` binder (`mkScope1`) depending on `bvar 0`;
   - Propositional / Forded equality `Eq A u v` (`Hom`), reflexivity `refl A u` (`Coh 2`),
     reflective `Word64` ring certificates (`CertCut 0`), and dependent `mkEqElim` (`ElimPos`);
   - Extrinsic **syntactic** dependent intersection `Isect (x : A) B(x)` (`eraseABT w = eraseABT p`),
     supporting Kopylov–Sterling–Harper zero-cost linear refinements `mkRefined A P`
     (`eraseABT (mkRefineIntro A P w h) = eraseABT w` by `rfl`) while avoiding the closed
     `D₃ = (λ x. x x x)(λ x. x x x)` erased-conversion completeness obstruction
     (`rD3_cdIter_never_converges`);
   - Exact `UsageGrade ↷ FIPGrade` resource tracking enforcing `.zero` runtime erasure,
     `.lin`/`.linExact` non-droppability, `.uniq` non-duplicability, and the many-shot `.omega`
     closure lock (`closure_lock_rejects_uniq_and_linExact`).

2. **Hăvărneanu / Pédrot–Tabareau Fire-Triangle Resolution on `ABT` Itself**:
   - Classical multi-conclusion `K` sequent judgments (`HasKProducer`, `HasKConsumer`, `HasKCmd`
     with `μ α : A. c` and `μ̃ x : A. c`) share `ABT`'s single de Bruijn space via polarized
     `BinderSlot` telescopes (`valVar` vs `coVar`);
   - Dependent index substitution in `M_0` is restricted to `isSubstSafeABT` single-conclusion
     terms: raw active `mkMu` processes cannot substitute directly into `B(x)`
     (`raw_mu_rejected_as_dep_index`), whereas `↑^{M_0}_K P` (`Shift .upM0K P`) is a pure inert
     `M_0` value that legitimately indexes dependent `M_0` families (`thunked_mu_indexes_dep_family`).

3. **True Dependent Negative Co-Telescopes ($\Pi^\perp_{\alpha : A^-} B^-(\hat{\alpha})$)**:
   - Formalizes consumer-indexed negative co-telescopes `mkCoPi q negA negB` (`Codata`) where the
     residual co-state type `negB` genuinely depends on `bvar 0 : ↑^{M_0}_{K^-} A^-`, together with
     co-abstraction `mkCoLam`, observation `mkCoApp`, and a worked facet-dependent protocol witness
     (`coPi_facet_dependent_protocol_typed`).

4. **Confluent Parallel Conversion, Substitution Soundness, Type Preservation, & `checkCore_sound`**:
   - Proves Takahashi complete-development confluence (`convABT_confluence`) and type-former
     injectivity (`pi_conv_inj`, `sigma_conv_inj`, `coPi_conv_inj`, `eq_conv_inj`, `isect_conv_inj`),
     capture-avoiding weakening (`weakenAt_hasType`), dependent substitution soundness
     (`substAt_hasType`, `subst0_hasType`, `subst2_hasType`), and operational type preservation
     (`stepABT_preserves_hasType`) directly on `ABT(KernelOp)`;
   - Implements the fuel-bounded bidirectional typechecker `inferCore` / `checkCore` with
     `checkCore_sound`, checking explicit dependent theorems *inside* `ABT`.
-/

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 1. Canonical `ABT(KernelOp)` Smart Constructors & `Scope 1` Dependent Spines -/

@[expose] def gradeToCode : FIPGrade → Nat
  | .zero     => 0
  | .uniq     => 1
  | .lin      => 2
  | .linExact => 3
  | .omega    => 4
  | .bot      => 5

@[expose] def gradeOfCode? : Nat → Option FIPGrade
  | 0 => some .zero
  | 1 => some .uniq
  | 2 => some .lin
  | 3 => some .linExact
  | 4 => some .omega
  | 5 => some .bot
  | _ => none

theorem gradeOfCode_gradeToCode (q : FIPGrade) :
    gradeOfCode? (gradeToCode q) = some q := by
  cases q <;> rfl

theorem gradeToCode_inj {q₁ q₂ : FIPGrade} (h : gradeToCode q₁ = gradeToCode q₂) :
    q₁ = q₂ := by
  have h1 := congrArg gradeOfCode? h
  rw [gradeOfCode_gradeToCode, gradeOfCode_gradeToCode] at h1
  exact Option.some.inj h1

/-- Canonical 1-binder scope carrier inside `ABT(KernelOp)` (`.Cocase [1]`). -/
@[expose] def mkScope1 (body : ABT) : ABT :=
  .node (.Cocase [1]) (.cons 1 body .nil)

/-- Closed `Data` tag node used as grade discriminant inside `.Cocase [0, 0, 1]`. -/
@[expose] def mkGradeTagNode (base : Nat) (q : FIPGrade) : ABT :=
  .node (.Data (base + gradeToCode q) 0) .nil

@[expose] def mkUniv (lvl : Nat) (isGhost : Bool := false) : ABT :=
  .node (.Univ lvl isGhost) .nil

@[expose] def mkEq (A u v : ABT) : ABT :=
  .node .Hom (.cons 0 A (.cons 0 u (.cons 0 v .nil)))

@[expose] def mkRefl (A u : ABT) : ABT :=
  .node (.Coh 2) (.cons 0 A (.cons 0 u .nil))

@[expose] def mkCertRing64 (lhs rhs : ABT) : ABT :=
  .node (.CertCut 0) (.cons 0 lhs (.cons 0 rhs .nil))

@[expose] def mkEmptyTy  : ABT := .node (.Data 0 0) .nil
@[expose] def mkUnitTy   : ABT := .node (.Data 1 0) .nil
@[expose] def mkBoolTy   : ABT := .node (.Data 2 0) .nil
@[expose] def mkWord64Ty : ABT := .node (.Data 3 0) .nil
@[expose] def mkNatTy    : ABT := .node (.Data 4 0) .nil

@[expose] def mkSumTy (A B : ABT) : ABT :=
  .node (.Data 10 2) (.cons 0 A (.cons 0 B .nil))

@[expose] def mkSigma (q : FIPGrade) (A B : ABT) : ABT :=
  .node (.Data (100 + gradeToCode q) 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkStar : ABT := .node (.Con 1 0) .nil
@[expose] def mkBool (b : Bool) : ABT := .node (.Con (if b then 3 else 2) 0) .nil
@[expose] def mkNatZero : ABT := .node (.Con 4 0) .nil
@[expose] def mkNatSucc (n : ABT) : ABT := .node (.Con 5 1) (.cons 0 n .nil)

@[expose] def mkInl (A B a : ABT) : ABT :=
  .node (.Con 10 3) (.cons 0 A (.cons 0 B (.cons 0 a .nil)))

@[expose] def mkInr (A B b : ABT) : ABT :=
  .node (.Con 11 3) (.cons 0 A (.cons 0 B (.cons 0 b .nil)))

@[expose] def mkPair (q : FIPGrade) (A B a b : ABT) : ABT :=
  .node (.Con (100 + gradeToCode q) 4)
    (.cons 0 A (.cons 0 (mkScope1 B) (.cons 0 a (.cons 0 b .nil))))

@[expose] def mkPi (q : FIPGrade) (A B : ABT) : ABT :=
  .node (.Codata (100 + gradeToCode q) 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkCoPi (q : FIPGrade) (negA negB : ABT) : ABT :=
  .node (.Codata (200 + gradeToCode q) 2) (.cons 0 negA (.cons 0 (mkScope1 negB) .nil))

@[expose] def mkLam (q : FIPGrade) (A body : ABT) : ABT :=
  .node (.Cocase [0, 0, 1])
    (.cons 0 (mkGradeTagNode 100 q) (.cons 0 A (.cons 1 body .nil)))

@[expose] def mkCoLam (q : FIPGrade) (negA body : ABT) : ABT :=
  .node (.Cocase [0, 0, 1])
    (.cons 0 (mkGradeTagNode 200 q) (.cons 0 negA (.cons 1 body .nil)))

@[expose] def mkMu (A cmd : ABT) : ABT :=
  .node (.Cocase [0, 1]) (.cons 0 A (.cons 1 cmd .nil))

@[expose] def mkMuTilde (A cmd : ABT) : ABT :=
  .node (.Cocase [1, 0]) (.cons 1 cmd (.cons 0 A .nil))

@[expose] def mkApp (q : FIPGrade) (f a : ABT) : ABT :=
  .node (.Obs (100 + gradeToCode q) 1) (.cons 0 f (.cons 0 a .nil))

@[expose] def mkCoApp (q : FIPGrade) (coProc thunkArg : ABT) : ABT :=
  .node (.Obs (200 + gradeToCode q) 1) (.cons 0 coProc (.cons 0 thunkArg .nil))

@[expose] def mkIsect (A B : ABT) : ABT :=
  .node (.Isect .ty) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkIPair (A B w p : ABT) : ABT :=
  .node (.Isect .ipair)
    (.cons 0 (mkIsect A B)
      (.cons 0 (.node (.Isect .ipair) (.cons 0 w (.cons 0 p .nil))) .nil))

@[expose] def mkIProjL (m : ABT) : ABT :=
  .node (.Isect .iprojL) (.cons 0 m .nil)

@[expose] def mkIProjR (m : ABT) : ABT :=
  .node (.Isect .iprojR) (.cons 0 m .nil)

@[expose] def mkAbsurd (scrut motive : ABT) : ABT :=
  .node (.ElimPos .pos []) (.cons 0 scrut (.cons 1 motive .nil))

@[expose] def mkUnitElim (scrut motive starBr : ABT) : ABT :=
  .node (.ElimPos .pos [0]) (.cons 0 scrut (.cons 1 motive (.cons 0 starBr .nil)))

@[expose] def mkEqElim (scrutP motive reflBr : ABT) : ABT :=
  .node (.ElimPos .neg [0]) (.cons 0 scrutP (.cons 1 motive (.cons 0 reflBr .nil)))

@[expose] def mkBoolElim (pol : SysDPolarity) (scrut motive tBr fBr : ABT) : ABT :=
  .node (.ElimPos pol [0, 0])
    (.cons 0 scrut (.cons 1 motive (.cons 0 tBr (.cons 0 fBr .nil))))

@[expose] def mkSumElim (pol : SysDPolarity) (scrut motive lBr rBr : ABT) : ABT :=
  .node (.ElimPos pol [1, 1])
    (.cons 0 scrut (.cons 1 motive (.cons 1 lBr (.cons 1 rBr .nil))))

@[expose] def mkLetPair (pol : SysDPolarity) (scrut motive body : ABT) : ABT :=
  .node (.ElimPos pol [2])
    (.cons 0 scrut (.cons 1 motive (.cons 2 body .nil)))

@[expose] def mkShift (adj : ShiftAdj) (t : ABT) : ABT :=
  .node (.Shift adj) (.cons 0 t .nil)

@[expose] def mkCut (pol : SysDPolarity) (prod ty consBody : ABT) : ABT :=
  .node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil)))

@[expose] def polToCode : SysDPolarity → Nat
  | .pos => 0 | .neg => 1 | .need => 2 | .coneed => 3

@[expose] def mkKCmdCut (pol : SysDPolarity) (prod ty cons : ABT) : ABT :=
  .node (.Obs (300 + polToCode pol) 2) (.cons 0 prod (.cons 0 ty (.cons 0 cons .nil)))

@[expose] def mkRefined (A P : ABT) : ABT :=
  mkIsect A (mkSigma .zero P (rename (· + 2) A))

@[expose] def mkRefineIntro (A P w h : ABT) : ABT :=
  mkIPair A (mkSigma .zero P (rename (· + 2) A)) w
    (mkPair .zero (substAt 0 w P) (rename (· + 1) A) h w)

@[expose] def mkBoolNot (b : ABT) : ABT :=
  mkBoolElim .pos b mkBoolTy (mkBool false) (mkBool true)

/-! ### `ABT` Renaming & Substitution Commutation Helpers -/

theorem rename_ext {ξ₁ ξ₂ : Nat → Nat} (t : ABT) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rename ξ₁ t = rename ξ₂ t := by
  have hfn : ξ₁ = ξ₂ := funext h
  rw [hfn]

theorem subst_ext {σ₁ σ₂ : Nat → ABT} (t : ABT) (h : ∀ i, σ₁ i = σ₂ i) :
    subst σ₁ t = subst σ₂ t := by
  have hfn : σ₁ = σ₂ := funext h
  rw [hfn]

theorem rename_add_zero (t : ABT) : rename (· + 0) t = t :=
  (rename_ext t (fun _ => rfl)).trans (rename_id t)

theorem substAt_bvar_lt (c i : Nat) (arg : ABT) (h : i < c) :
    substAt c arg (.bvar i) = .bvar i := by
  simp [substAt, subst, substAtEnv, h]

theorem substAt_bvar_eq (c : Nat) (arg : ABT) :
    substAt c arg (.bvar c) = rename (· + c) arg := by
  simp [substAt, subst, substAtEnv]

theorem substAt0_bvar0 (arg : ABT) :
    substAt 0 arg (.bvar 0) = arg := by
  rw [substAt_bvar_eq, rename_add_zero]

theorem substAt_bvar_gt (c i : Nat) (arg : ABT) (h : c < i) :
    substAt c arg (.bvar i) = .bvar (i - 1) := by
  have hnl : ¬ (i < c) := Nat.not_lt.mpr (Nat.le_of_lt h)
  have hne : i ≠ c := Ne.symm (Nat.ne_of_lt h)
  simp [substAt, subst, substAtEnv, hnl, hne]

theorem substAt_rename_cancel (c : Nat) (arg t : ABT) :
    substAt c arg (rename (liftRen c (· + 1)) t) = t := by
  unfold substAt
  rw [subst_rename]
  refine (subst_ext t ?_).trans (subst_id t)
  intro i
  unfold liftRen substAtEnv
  by_cases hi : i < c
  · simp [hi]
  · have hnl : ¬ ((i - c) + 1 + c < c) := by omega
    have hne : (i - c) + 1 + c ≠ c := by omega
    have hsub : ((i - c) + 1 + c) - 1 = i := by omega
    simp [hi, hnl, hne, hsub]

theorem substAt0_rename1 (arg t : ABT) :
    substAt 0 arg (rename (· + 1) t) = t := by
  have hEq : rename (· + 1) t = rename (liftRen 0 (· + 1)) t :=
    rename_ext t (fun _ => by simp [liftRen])
  rw [hEq]
  exact substAt_rename_cancel 0 arg t

theorem liftRen_liftRen_shift1 (k c : Nat) :
    liftRen k (liftRen c (· + 1)) = liftRen (c + k) (· + 1) := by
  funext i
  unfold liftRen
  by_cases hik : i < k
  · have hick : i < c + k := by omega
    simp [hik, hick]
  · by_cases hic : i - k < c
    · have hick : i < c + k := by omega
      have hsub : (i - k) + k = i := by omega
      simp [hik, hic, hick, hsub]
    · have hnick : ¬ (i < c + k) := by omega
      have hadd : (i - k - c + 1 + c) + k = i - (c + k) + 1 + (c + k) := by omega
      simp [hik, hic, hnick, hadd]

theorem rename_shift_substAt_ge (c d : Nat) (hcd : c ≤ d) (arg B : ABT) :
    rename (liftRen d (· + 1)) (substAt c arg B) =
      substAt c (rename (liftRen (d - c) (· + 1)) arg) (rename (liftRen (d + 1) (· + 1)) B) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  by_cases hic : i < c
  · have hid1 : i < d + 1 := by omega
    have hid : i < d := by omega
    simp [substAtEnv, liftRen, hic, hid1, hid, rename]
  · by_cases hieq : i = c
    · subst hieq
      have hid1 : i < d + 1 := by omega
      simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, liftRen, hid1, rename_rename]
      apply rename_ext
      intro x
      unfold liftRen
      by_cases hxd : x < d - i
      · have hxi : x + i < d := by omega
        simp [hxd, hxi]
      · have hnxi : ¬ (x + i < d) := by omega
        have harith : (x + i - d) + 1 + d = (x - (d - i) + 1 + (d - i)) + i := by omega
        simp [hxd, hnxi, harith]
    · have hgt : c < i := by omega
      by_cases hid1 : i < d + 1
      · have hi1d : i - 1 < d := by omega
        have hnl : ¬ (i < c) := by omega
        simp [substAtEnv, liftRen, hid1, hi1d, hnl, hieq, rename]
      · have hni1d : ¬ (i - 1 < d) := by omega
        have hnl : ¬ (i < c) := by omega
        have hnl2 : ¬ ((i - (d + 1) + 1 + (d + 1)) < c) := by omega
        have hne2 : (i - (d + 1) + 1 + (d + 1)) ≠ c := by omega
        have harith : (i - 1 - d) + 1 + d = (i - (d + 1) + 1 + (d + 1)) - 1 := by omega
        simp [substAtEnv, liftRen, hid1, hni1d, hnl, hieq, hnl2, hne2, rename, harith]

theorem rename_shift_substAt_le (d c : Nat) (hdc : d ≤ c) (arg B : ABT) :
    rename (liftRen d (· + 1)) (substAt c arg B) =
      substAt (c + 1) (rename (liftRen d (· + 1)) arg) (rename (liftRen d (· + 1)) B) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  by_cases hid : i < d
  · have hic : i < c := by omega
    have hic1 : i < c + 1 := by omega
    simp [substAtEnv, liftRen, hid, hic, hic1, rename]
  · by_cases hic : i < c
    · have hsh_lt : (i - d + 1 + d) < c + 1 := by omega
      have hsh_eq : i - d + 1 + d = i + 1 := by omega
      simp [substAtEnv, liftRen, hid, hic, hsh_lt, hsh_eq, rename]
    · by_cases hieq : i = c
      · subst hieq
        have hsh_eq : i - d + 1 + d = i + 1 := by omega
        simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, liftRen, hid, hsh_eq, rename_rename]
        apply rename_ext
        intro x
        unfold liftRen
        by_cases hxd : x < d
        · simp [hxd]
        · have hnx : ¬ (x + i < d) := by omega
          have harith : (x + i - d) + 1 + d = (x - d + 1 + d) + (i + 1) := by omega
          simp [hxd, hnx, harith]
      · have hgt : c < i := by omega
        have hi1_ge : ¬ (i - 1 < d) := by omega
        have hsh_eq : i - d + 1 + d = i + 1 := by omega
        have hnl : ¬ (i + 1 < c + 1) := by omega
        have hne : i + 1 ≠ c + 1 := by omega
        have harith : (i - 1 - d) + 1 + d = (i + 1) - 1 := by omega
        simp [substAtEnv, liftRen, hid, hic, hieq, hi1_ge, hsh_eq, hnl, hne, rename, harith]

theorem substAt_substAt0_comm (c : Nat) (u v B : ABT) :
    substAt c u (substAt 0 v B) =
      substAt 0 (substAt c u v) (substAt (c + 1) u B) := by
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero =>
    simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, rename_add_zero, Nat.zero_lt_succ, subst]
  | succ j =>
    have hnl0 : ¬ (j + 1 < 0) := by omega
    have hne0 : j + 1 ≠ 0 := by omega
    simp only [substAtEnv, hnl0, hne0, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hjc : j < c
    · have hj1 : j + 1 < c + 1 := by omega
      simp [hj1, hjc, subst]
    · by_cases hjeq : j = c
      · subst hjeq
        have hnl1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        simp only [hnl1, Nat.lt_irrefl, ↓reduceIte]
        rw [subst_rename]
        refine (subst_ext u ?_).trans (rename_ext u (fun _ => rfl)).symm
        intro x
        have hnx0 : ¬ (x + (j + 1) < 0) := by omega
        have hnxne : x + (j + 1) ≠ 0 := by omega
        have hsub : x + (j + 1) - 1 = x + j := by omega
        simp [substAtEnv, hnx0, hnxne, hsub]
      · have hgt : c < j := by omega
        have hnl1 : ¬ (j + 1 < c + 1) := by omega
        have hne1 : j + 1 ≠ c + 1 := by omega
        have hnlj : ¬ (j < 0) := by omega
        have hnej : j ≠ 0 := by omega
        simp [hnl1, hne1, hjc, hjeq, subst, substAtEnv, hnlj, hnej]

/-- Simultaneous 2-variable substitution `body[b/0, a/1] := substAt 0 b (substAt 1 a body)`. -/
@[expose] def subst2ABT (a b body : ABT) : ABT :=
  substAt 0 b (substAt 1 a body)

theorem subst2ABT_bvar0 (a b : ABT) : subst2ABT a b (.bvar 0) = b := by
  simp [subst2ABT, substAt_bvar_lt 1 0 a (by decide), substAt0_bvar0]

theorem subst2ABT_bvar1 (a b : ABT) : subst2ABT a b (.bvar 1) = a := by
  simp [subst2ABT, substAt_bvar_eq 1 a, substAt0_rename1]

@[expose] def pairMotiveABT (q : FIPGrade) (A B C : ABT) : ABT :=
  let pairTerm := mkPair q (rename (· + 2) A) (rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0)
  substAt 0 pairTerm (rename (liftRen 1 (· + 2)) C)

theorem subst2ABT_pairMotive (q : FIPGrade) (A B C a b : ABT) :
    subst2ABT a b (pairMotiveABT q A B C) = substAt 0 (mkPair q A B a b) C := by
  unfold subst2ABT pairMotiveABT
  rw [substAt_substAt0_comm 1 a _ (rename (liftRen 1 (· + 2)) C),
      substAt_substAt0_comm 0 b _ (substAt 2 a (rename (liftRen 1 (· + 2)) C))]
  have hA : substAt 0 b (substAt 1 a (rename (· + 2) A)) = A := by
    have hEq : rename (· + 2) A = rename (liftRen 1 (· + 1)) (rename (· + 1) A) := by
      rw [rename_rename]
      apply rename_ext; intro x; unfold liftRen; omega
    rw [hEq, substAt_rename_cancel 1 a (rename (· + 1) A), substAt0_rename1]
  have hB : substAt 0 b (substAt 1 a (mkScope1 (rename (liftRen 1 (· + 2)) B))) = mkScope1 B := by
    change mkScope1 (subst (liftSubst 1 (substAtEnv 0 b))
      (subst (liftSubst 1 (substAtEnv 1 a)) (rename (liftRen 1 (· + 2)) B))) = mkScope1 B
    rw [liftSubst_substAtEnv 1 0 b, liftSubst_substAtEnv 1 1 a]
    congr 1
    rw [subst_subst, subst_rename]
    refine (subst_ext B ?_).trans (subst_id B)
    intro i
    unfold liftRen
    cases i with
    | zero => simp [substAtEnv, subst]
    | succ j =>
      have hnl2 : ¬ (j + 2 + 1 < 2) := by omega
      have hne2 : j + 2 + 1 ≠ 2 := by omega
      have hsub1 : (j + 2 + 1) - 1 = j + 2 := by omega
      have hnl1 : ¬ (j + 2 < 1) := by omega
      have hne1 : j + 2 ≠ 1 := by omega
      simp [substAtEnv, hnl2, hne2, hsub1, subst, hnl1, hne1]
  have hPair :
      substAt 0 b (substAt 1 a
        (mkPair q (rename (· + 2) A) (rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0))) =
      mkPair q A B a b := by
    have hv1 : substAt 0 b (substAt 1 a (.bvar 1)) = a := subst2ABT_bvar1 a b
    have hv0 : substAt 0 b (substAt 1 a (.bvar 0)) = b := subst2ABT_bvar0 a b
    change ABT.node (.Con (100 + gradeToCode q) 4)
      (.cons 0 (substAt 0 b (substAt 1 a (rename (· + 2) A)))
        (.cons 0 (substAt 0 b (substAt 1 a (mkScope1 (rename (liftRen 1 (· + 2)) B))))
          (.cons 0 (substAt 0 b (substAt 1 a (.bvar 1)))
            (.cons 0 (substAt 0 b (substAt 1 a (.bvar 0))) .nil)))) = mkPair q A B a b
    rw [hA, hB, hv1, hv0]
    rfl
  have hC : substAt 1 b (substAt 2 a (rename (liftRen 1 (· + 2)) C)) = C := by
    unfold substAt
    rw [subst_subst, subst_rename]
    refine (subst_ext C ?_).trans (subst_id C)
    intro i
    unfold liftRen
    cases i with
    | zero => simp [substAtEnv, subst]
    | succ j =>
      have hnl2 : ¬ (j + 2 + 1 < 2) := by omega
      have hne2 : j + 2 + 1 ≠ 2 := by omega
      have hsub1 : (j + 2 + 1) - 1 = j + 2 := by omega
      have hnl1 : ¬ (j + 2 < 1) := by omega
      have hne1 : j + 2 ≠ 1 := by omega
      simp [substAtEnv, hnl2, hne2, hsub1, subst, hnl1, hne1]
  rw [hPair, hC]

@[expose] def inlMotiveABT (A B C : ABT) : ABT :=
  substAt 0 (mkInl (rename (· + 1) A) (rename (· + 1) B) (.bvar 0))
    (rename (liftRen 1 (· + 1)) C)

@[expose] def inrMotiveABT (A B C : ABT) : ABT :=
  substAt 0 (mkInr (rename (· + 1) A) (rename (· + 1) B) (.bvar 0))
    (rename (liftRen 1 (· + 1)) C)

theorem substAt0_inlMotive (A B C a : ABT) :
    substAt 0 a (inlMotiveABT A B C) = substAt 0 (mkInl A B a) C := by
  unfold inlMotiveABT
  rw [substAt_substAt0_comm 0 a _ (rename (liftRen 1 (· + 1)) C)]
  have hInl : substAt 0 a (mkInl (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) = mkInl A B a := by
    change mkInl (substAt 0 a (rename (· + 1) A)) (substAt 0 a (rename (· + 1) B))
      (substAt 0 a (.bvar 0)) = mkInl A B a
    rw [substAt0_rename1, substAt0_rename1, substAt0_bvar0]
  rw [hInl, substAt_rename_cancel 1 a C]

theorem substAt0_inrMotive (A B C b : ABT) :
    substAt 0 b (inrMotiveABT A B C) = substAt 0 (mkInr A B b) C := by
  unfold inrMotiveABT
  rw [substAt_substAt0_comm 0 b _ (rename (liftRen 1 (· + 1)) C)]
  have hInr : substAt 0 b (mkInr (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) = mkInr A B b := by
    change mkInr (substAt 0 b (rename (· + 1) A)) (substAt 0 b (rename (· + 1) B))
      (substAt 0 b (.bvar 0)) = mkInr A B b
    rw [substAt0_rename1, substAt0_rename1, substAt0_bvar0]
  rw [hInr, substAt_rename_cancel 1 b C]

/-! ## 2. Untyped Runtime Erasure (`RABT`, `eraseABT`) & Closed `D₃` Completeness Obstruction -/

inductive RABT : Type where
  | rVar     (idx : Nat)
  | rUnit
  | rBool    (b : Bool)
  | rWord64  (w : UInt64)
  | rWordBin (op : BinPrim64) (a b : RABT)
  | rLam     (body : RABT)
  | rApp     (f a : RABT)
  | rPair    (a b : RABT)
  | rInl     (a : RABT)
  | rInr     (b : RABT)
  | rLet     (rhs body : RABT)
  | rLetPair (scrut body : RABT)
  | rIf      (cond tBr fBr : RABT)
  | rCaseSum (scrut lBr rBr : RABT)
  | rThunk   (body : RABT)
  | rForce   (th : RABT)
  deriving DecidableEq, Repr, Inhabited

@[expose] def rRename (ξ : Nat → Nat) : RABT → RABT
  | .rVar i          => .rVar (ξ i)
  | .rUnit           => .rUnit
  | .rBool b         => .rBool b
  | .rWord64 w       => .rWord64 w
  | .rWordBin o a b  => .rWordBin o (rRename ξ a) (rRename ξ b)
  | .rLam body       => .rLam (rRename (liftRen 1 ξ) body)
  | .rApp f a        => .rApp (rRename ξ f) (rRename ξ a)
  | .rPair a b       => .rPair (rRename ξ a) (rRename ξ b)
  | .rInl a          => .rInl (rRename ξ a)
  | .rInr b          => .rInr (rRename ξ b)
  | .rLet r b        => .rLet (rRename ξ r) (rRename (liftRen 1 ξ) b)
  | .rLetPair s b    => .rLetPair (rRename ξ s) (rRename (liftRen 2 ξ) b)
  | .rIf c t f       => .rIf (rRename ξ c) (rRename ξ t) (rRename ξ f)
  | .rCaseSum s l r  => .rCaseSum (rRename ξ s) (rRename (liftRen 1 ξ) l) (rRename (liftRen 1 ξ) r)
  | .rThunk b        => .rThunk (rRename ξ b)
  | .rForce t        => .rForce (rRename ξ t)

@[expose] def rLiftSubst (k : Nat) (σ : Nat → RABT) (i : Nat) : RABT :=
  if i < k then .rVar i else rRename (· + k) (σ (i - k))

@[expose] def rSubst (σ : Nat → RABT) : RABT → RABT
  | .rVar i          => σ i
  | .rUnit           => .rUnit
  | .rBool b         => .rBool b
  | .rWord64 w       => .rWord64 w
  | .rWordBin o a b  => .rWordBin o (rSubst σ a) (rSubst σ b)
  | .rLam body       => .rLam (rSubst (rLiftSubst 1 σ) body)
  | .rApp f a        => .rApp (rSubst σ f) (rSubst σ a)
  | .rPair a b       => .rPair (rSubst σ a) (rSubst σ b)
  | .rInl a          => .rInl (rSubst σ a)
  | .rInr b          => .rInr (rSubst σ b)
  | .rLet r b        => .rLet (rSubst σ r) (rSubst (rLiftSubst 1 σ) b)
  | .rLetPair s b    => .rLetPair (rSubst σ s) (rSubst (rLiftSubst 2 σ) b)
  | .rIf c t f       => .rIf (rSubst σ c) (rSubst σ t) (rSubst σ f)
  | .rCaseSum s l r  => .rCaseSum (rSubst σ s) (rSubst (rLiftSubst 1 σ) l) (rSubst (rLiftSubst 1 σ) r)
  | .rThunk b        => .rThunk (rSubst σ b)
  | .rForce t        => .rForce (rSubst σ t)

@[expose] def rSubst0 (arg body : RABT) : RABT :=
  rSubst (fun | 0 => arg | i + 1 => .rVar i) body

@[expose] def eraseABT : ABT → RABT
  | .bvar i => .rVar i
  | .node op kids =>
    match op, kids with
    | .Prim64 (.lit w), .nil => .rWord64 w
    | .Prim64 (.bin bop), .cons 0 a (.cons 0 b .nil) => .rWordBin bop (eraseABT a) (eraseABT b)
    | .Con 1 0, .nil => .rUnit
    | .Con 2 0, .nil => .rBool false
    | .Con 3 0, .nil => .rBool true
    | .Con 4 0, .nil => .rInl .rUnit
    | .Con 5 1, .cons 0 n .nil => .rInr (eraseABT n)
    | .Con 10 3, .cons 0 _ (.cons 0 _ (.cons 0 a .nil)) => .rInl (eraseABT a)
    | .Con 11 3, .cons 0 _ (.cons 0 _ (.cons 0 b .nil)) => .rInr (eraseABT b)
    | .Con tag 4, .cons 0 _ (.cons 0 _ (.cons 0 a (.cons 0 b .nil))) =>
      if tag == 100 then eraseABT b else .rPair (eraseABT a) (eraseABT b)
    | .Cocase [0, 0, 1], .cons 0 tagNode (.cons 0 _ (.cons 1 body .nil)) =>
      match tagNode with
      | .node (.Data 100 0) .nil => rSubst0 .rUnit (eraseABT body)
      | .node (.Data 200 0) .nil => rSubst0 .rUnit (eraseABT body)
      | _                        => .rLam (eraseABT body)
    | .Obs sel 1, .cons 0 f (.cons 0 a .nil) =>
      if sel == 100 || sel == 200 then eraseABT f
      else .rApp (eraseABT f) (eraseABT a)
    | .Isect .ipair, .cons 0 _ (.cons 0 inner .nil) =>
      match inner with
      | .node (.Isect .ipair) (.cons 0 w (.cons 0 _ .nil)) => eraseABT w
      | _ => eraseABT inner
    | .Isect .iprojL, .cons 0 m .nil => eraseABT m
    | .Isect .iprojR, .cons 0 m .nil => eraseABT m
    | .ElimPos .neg [0], .cons 0 _ (.cons 1 _ (.cons 0 reflBr .nil)) => eraseABT reflBr
    | .ElimPos .pos [0], .cons 0 s (.cons 1 _ (.cons 0 starBr .nil)) =>
      .rLet (eraseABT s) (rRename (· + 1) (eraseABT starBr))
    | .ElimPos _ [0, 0], .cons 0 s (.cons 1 _ (.cons 0 tBr (.cons 0 fBr .nil))) =>
      .rIf (eraseABT s) (eraseABT tBr) (eraseABT fBr)
    | .ElimPos _ [1, 1], .cons 0 s (.cons 1 _ (.cons 1 lBr (.cons 1 rBr .nil))) =>
      .rCaseSum (eraseABT s) (eraseABT lBr) (eraseABT rBr)
    | .ElimPos _ [2], .cons 0 s (.cons 1 _ (.cons 2 body .nil)) =>
      .rLetPair (eraseABT s) (eraseABT body)
    | .Shift .upM0K, .cons 0 t .nil => .rThunk (eraseABT t)
    | .Shift .downM0K, .cons 0 t .nil => .rForce (eraseABT t)
    | .Shift .upGM0, .cons 0 _ .nil => .rUnit
    | .Shift _, .cons 0 t .nil => eraseABT t
    | .Cut _, .cons 0 prod (.cons 0 _ (.cons 1 consBody .nil)) =>
      .rLet (eraseABT prod) (eraseABT consBody)
    | _, _ => .rUnit

theorem eraseABT_refineIntro_eq (A P w h : ABT) :
    eraseABT (mkRefineIntro A P w h) = eraseABT w ∧
    eraseABT (mkPair .zero (substAt 0 w P) (rename (· + 1) A) h w) = eraseABT w ∧
    eraseABT (mkIProjL (mkRefineIntro A P w h)) = eraseABT w :=
  ⟨rfl, rfl, rfl⟩

@[expose] def rCompleteDev : RABT → RABT
  | .rApp (.rLam body) a => rSubst0 (rCompleteDev a) (rCompleteDev body)
  | .rApp f a            => .rApp (rCompleteDev f) (rCompleteDev a)
  | .rLam body           => .rLam (rCompleteDev body)
  | t                    => t

@[expose] def rCdIter : Nat → RABT → RABT
  | 0, t     => t
  | k + 1, t => rCdIter k (rCompleteDev t)

@[expose] def rL : RABT := .rLam (.rApp (.rApp (.rVar 0) (.rVar 0)) (.rVar 0))
@[expose] def rD3 : RABT := .rApp rL rL

@[expose] def rAppDepth : RABT → Nat
  | .rApp f a => rAppDepth f + rAppDepth a + 1
  | _         => 0

private theorem rCdIter_succ_outer : (k : Nat) → (t : RABT) →
    rCdIter (k + 1) t = rCompleteDev (rCdIter k t)
  | 0, _     => rfl
  | k + 1, t => rCdIter_succ_outer k (rCompleteDev t)

private theorem rCdIter_rD3_shape : (n : Nat) →
    rCdIter (n + 1) rD3 = .rApp (rCdIter n rD3) rL ∧
    ∃ f a, rCdIter n rD3 = .rApp f a
  | 0 => ⟨rfl, rL, rL, rfl⟩
  | n + 1 => by
    obtain ⟨ihEq, f, a, hShape⟩ := rCdIter_rD3_shape n
    refine ⟨?_, rCdIter n rD3, rL, ihEq⟩
    calc rCdIter (n + 2) rD3
        = rCompleteDev (rCdIter (n + 1) rD3) := rCdIter_succ_outer (n + 1) rD3
      _ = rCompleteDev (.rApp (rCdIter n rD3) rL) := by rw [ihEq]
      _ = .rApp (rCompleteDev (rCdIter n rD3)) rL := by rw [hShape]; rfl
      _ = .rApp (rCdIter (n + 1) rD3) rL := by rw [← rCdIter_succ_outer n rD3]

/-- **Closed `D₃` Erased-Conversion Obstruction (`rD3_cdIter_never_converges`):**
`rCompleteDev rD3 = .rApp rD3 rL`, yet `rCdIter fuel` separates `rD3` and `.rApp rD3 rL` at
**every** finite fuel `fuel : Nat`. -/
theorem rD3_cdIter_never_converges (fuel : Nat) :
    rCompleteDev rD3 = .rApp rD3 rL ∧
    rCdIter fuel rD3 ≠ rCdIter fuel (.rApp rD3 rL) := by
  refine ⟨rfl, ?_⟩
  have hStep : rCdIter fuel (.rApp rD3 rL) = rCdIter (fuel + 1) rD3 := rfl
  rw [hStep, (rCdIter_rD3_shape fuel).1]
  intro hEq
  have hSz := congrArg rAppDepth hEq
  change rAppDepth (rCdIter fuel rD3) = rAppDepth (rCdIter fuel rD3) + 0 + 1 at hSz
  omega

/-! ## 3. Polarized Telescopes (`BinderSlot`), `UsageGrade ↷ FIPGrade` Algebra, & Fire-Triangle Gate -/

inductive Stratum where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited

/-- Unified polarized de Bruijn context entry on `ABT`:
- `valVar ty mode grade`: left-hand hypothesis $x :^q_m A$ in $\Gamma$;
- `coVar ty`: right-hand classical continuation hypothesis $\alpha : A^\perp$ in $\Delta$ (mode `.K` only). -/
inductive BinderSlot where
  | valVar (ty : ABT) (mode : AuroraMode) (grade : FIPGrade)
  | coVar  (ty : ABT)
  deriving DecidableEq, Repr

abbrev DepCtx := List BinderSlot
abbrev FIPVec := List FIPGrade

@[expose] def zeroFVec (n : Nat) : FIPVec := List.replicate n .zero

@[expose] def unitFVec (n idx : Nat) (g : FIPGrade) : FIPVec :=
  match n with
  | 0 => []
  | m + 1 =>
    match idx with
    | 0 => g :: zeroFVec m
    | j + 1 => .zero :: unitFVec m j g

@[expose] def addFVec : FIPVec → FIPVec → FIPVec
  | [], _ => []
  | _, [] => []
  | g₁ :: r₁, g₂ :: r₂ => g₁.add g₂ :: addFVec r₁ r₂

@[expose] def scaleFVec (u : UsageGrade) (γ : FIPVec) : FIPVec :=
  γ.map u.act

@[expose] def usageOfGrade : FIPGrade → UsageGrade
  | .zero => .zero
  | .uniq | .lin | .linExact => .one
  | .omega => .omega
  | .bot => .bot

/-- Unpolarized sub-demand relation `subDemand d' d`:
- `.zero` supplies `.zero`;
- `.lin` supplies `.lin`;
- `.linExact` supplies `{.lin, .linExact}`;
- `.uniq` supplies `{.lin, .linExact, .uniq}` (forbidding silent unpolarized `uniq ⟶ omega` duplication);
- `.omega` supplies `{.zero, .lin, .omega}`;
- `.bot` supplies nothing. -/
@[expose] def subDemand (d' d : FIPGrade) : Bool :=
  match d with
  | .zero     => d' == .zero
  | .lin      => d' == .lin
  | .linExact => d' == .lin || d' == .linExact
  | .uniq     => d' == .lin || d' == .linExact || d' == .uniq
  | .omega    => d' == .zero || d' == .lin || d' == .omega
  | .bot      => false

@[expose] def slotSupply : BinderSlot → FIPGrade
  | .valVar _ _ q => q
  | .coVar _      => .zero

@[expose] def slotValidAt (σ : Stratum) (s : BinderSlot) (d : FIPGrade) : Bool :=
  match σ with
  | .zero => d == .zero
  | .one  => subDemand d (slotSupply s)

/-- Context-aware pointwise sub-demand relation `SubCtxDemand σ Ξ γ' γ`. -/
inductive SubCtxDemand (σ : Stratum) : DepCtx → FIPVec → FIPVec → Prop where
  | nil : SubCtxDemand σ [] [] []
  | cons {s : BinderSlot} {Ξ : DepCtx} {d' d : FIPGrade} {γ' γ : FIPVec}
      (hSub : (match σ with | .zero => d' == .zero && d == .zero
                            | .one => subDemand d' d && subDemand d (slotSupply s)) = true)
      (hTail : SubCtxDemand σ Ξ γ' γ) :
      SubCtxDemand σ (s :: Ξ) (d' :: γ') (d :: γ)

/-- Valid context-compatible demand vector `ValidCtxDemand σ Ξ γ` (`SubCtxDemand σ Ξ γ γ`). -/
@[expose] def ValidCtxDemand (σ : Stratum) (Ξ : DepCtx) (γ : FIPVec) : Prop :=
  SubCtxDemand σ Ξ γ γ

theorem subDemand_refl_iff (d : FIPGrade) : subDemand d d = (d != .bot) := by
  cases d <;> rfl

theorem subDemand_trans {a b c : FIPGrade} :
    subDemand a b = true → subDemand b c = true → subDemand a c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem subDemand_add_mono {a' a b' b : FIPGrade} :
    subDemand a' a = true → subDemand b' b = true → a.add b ≠ .bot →
    subDemand (a'.add b') (a.add b) = true := by
  cases a' <;> cases a <;> cases b' <;> cases b <;> decide

theorem subDemand_non_omega_same_usage {d' d q : FIPGrade}
    (h1 : subDemand d' d = true) (h2 : subDemand d q = true)
    (hq : q = .lin ∨ q = .linExact ∨ q = .uniq) :
    usageOfGrade d' = .one ∧ usageOfGrade d = .one := by
  revert h1 h2 hq
  cases d' <;> cases d <;> cases q <;> decide

theorem subDemand_omega_act {d' d g : FIPGrade}
    (h1 : subDemand d' d = true) (h2 : subDemand d .omega = true)
    (hg : g = .zero ∨ g = .lin ∨ g = .omega) :
    subDemand ((usageOfGrade d').act g) ((usageOfGrade d).act g) = true ∧
    subDemand ((usageOfGrade d).act g) .omega = true := by
  revert h1 h2 hg
  cases d' <;> cases d <;> cases g <;> decide

theorem subCtxDemand_lengths {σ : Stratum} {Ξ : DepCtx} {γ' γ : FIPVec}
    (h : SubCtxDemand σ Ξ γ' γ) : γ'.length = Ξ.length ∧ γ.length = Ξ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem subCtxDemand_trans {σ : Stratum} {Ξ : DepCtx} {γ₁ γ₂ γ₃ : FIPVec}
    (h₁ : SubCtxDemand σ Ξ γ₁ γ₂) (h₂ : SubCtxDemand σ Ξ γ₂ γ₃) :
    SubCtxDemand σ Ξ γ₁ γ₃ := by
  induction h₁ generalizing γ₃ with
  | nil => cases h₂; exact .nil
  | cons hHd₁ _ ih =>
    cases h₂ with
    | cons hHd₂ hTl₂ =>
      refine .cons ?_ (ih hTl₂)
      cases σ with
      | zero =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hHd₁ hHd₂ ⊢
        exact ⟨hHd₁.1, hHd₂.2⟩
      | one =>
        simp only [Bool.and_eq_true] at hHd₁ hHd₂ ⊢
        exact ⟨subDemand_trans hHd₁.1 hHd₂.1, hHd₂.2⟩

theorem subCtxDemand_left_valid {σ : Stratum} {Ξ : DepCtx} {γ₁ γ₂ : FIPVec}
    (h : SubCtxDemand σ Ξ γ₁ γ₂) : ValidCtxDemand σ Ξ γ₁ := by
  induction h with
  | nil => exact .nil
  | @cons s _ d' d _ _ hHd _ ih =>
    refine .cons ?_ ih
    cases σ with
    | zero =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hHd ⊢
      exact ⟨hHd.1, hHd.1⟩
    | one =>
      simp only [Bool.and_eq_true] at hHd ⊢
      have hRefl : subDemand d' d' = true := by
        have htr := subDemand_trans hHd.1 hHd.2
        revert htr; cases d' <;> cases slotSupply s <;> decide
      exact ⟨hRefl, subDemand_trans hHd.1 hHd.2⟩

theorem subCtxDemand_right_valid {σ : Stratum} {Ξ : DepCtx} {γ₁ γ₂ : FIPVec}
    (h : SubCtxDemand σ Ξ γ₁ γ₂) : ValidCtxDemand σ Ξ γ₂ := by
  induction h with
  | nil => exact .nil
  | @cons s _ d' d _ _ hHd _ ih =>
    refine .cons ?_ ih
    cases σ with
    | zero =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hHd ⊢
      exact ⟨hHd.2, hHd.2⟩
    | one =>
      simp only [Bool.and_eq_true] at hHd ⊢
      have hRefl : subDemand d d = true := by
        have h2 := hHd.2
        revert h2; cases d <;> cases slotSupply s <;> decide
      exact ⟨hRefl, hHd.2⟩

/-- Single-conclusion context invariant: zero open classical `.coVar` conclusions (`Δ = []`). -/
@[expose] def NoCoVars : DepCtx → Prop
  | [] => True
  | .valVar _ _ _ :: rest => NoCoVars rest
  | .coVar _ :: _ => False

@[expose] def noCoVarsB : DepCtx → Bool
  | [] => true
  | .valVar _ _ _ :: rest => noCoVarsB rest
  | .coVar _ :: _ => false

theorem noCoVars_of_bool {Ξ : DepCtx} (h : noCoVarsB Ξ = true) : NoCoVars Ξ := by
  induction Ξ with
  | nil => trivial
  | cons s rest ih =>
    cases s with
    | valVar _ _ _ => exact ih h
    | coVar _ => cases h

/-- Fire-Triangle Substitution Safety Gate on `ABT` (`isSubstSafeABT`):
returns `false` iff an unshifted classical `mkMu` (`.Cocase [0, 1]`) or `mkMuTilde` (`.Cocase [1, 0]`)
occurs outside of an inert `Shift .upM0K` / `Shift .upGM0` thunk. -/
mutual
  @[expose] def isSubstSafeABT : ABT → Bool
    | .bvar _ => true
    | .node (.Shift .upM0K) _ => true
    | .node (.Shift .upGM0) _ => true
    | .node (.Shift .downM0K) _ => false
    | .node (.Cocase [0, 1]) _ => false
    | .node (.Cocase [1, 0]) _ => false
    | .node _ kids => isSubstSafeKids kids

  @[expose] def isSubstSafeKids : {ks : List Nat} → ScopedKids ks → Bool
    | _, .nil => true
    | _, .cons _ body rest => isSubstSafeABT body && isSubstSafeKids rest
end

/-- Inert weak-head value predicate on `ABT` (`Shift .upM0K P` is a pure inert `M_0` value!). -/
@[expose] def isInertValABT : ABT → Bool
  | .bvar _ => true
  | .node (.Univ _ _) _ => true
  | .node .Hom _ => true
  | .node (.Coh _) _ => true
  | .node (.Data _ _) _ => true
  | .node (.Codata _ _) _ => true
  | .node (.Isect .ty) _ => true
  | .node (.Isect .ipair) _ => true
  | .node (.Prim64 (.lit _)) _ => true
  | .node (.Shift .upM0K) _ => true
  | .node (.Shift .upGM0) _ => true
  | .node (.Shift .upM0L) _ => true
  | .node (.Con _ _) _ => true
  | .node (.Cocase [0, 0, 1]) _ => true
  | _ => false

private theorem isSubstSafe_node_eq (op : KernelOp) (kids : ScopedKids op.valence)
    (hNoShift : op ≠ .Shift .upM0K ∧ op ≠ .Shift .upGM0 ∧ op ≠ .Shift .downM0K)
    (hNoMu : op ≠ .Cocase [0, 1] ∧ op ≠ .Cocase [1, 0]) :
    isSubstSafeABT (.node op kids) = isSubstSafeKids kids := by
  cases op with
  | Shift adj =>
    cases adj <;>
      first | rfl | exact absurd rfl hNoShift.1 | exact absurd rfl hNoShift.2.1 | exact absurd rfl hNoShift.2.2
  | Cocase arms =>
    cases arms with
    | nil => rfl
    | cons a0 r1 =>
      cases a0 with
      | zero =>
        cases r1 with
        | nil => rfl
        | cons a1 r2 =>
          cases a1 with
          | zero => rfl
          | succ a1' =>
            cases a1' with
            | zero =>
              cases r2 with
              | nil => exact absurd rfl hNoMu.1
              | cons _ _ => rfl
            | succ _ => rfl
      | succ a0' =>
        cases a0' with
        | zero =>
          cases r1 with
          | nil => rfl
          | cons a1 r2 =>
            cases a1 with
            | zero =>
              cases r2 with
              | nil => exact absurd rfl hNoMu.2
              | cons _ _ => rfl
            | succ _ => rfl
        | succ _ => rfl
  | _ => rfl

mutual
  theorem isSubstSafe_rename (ξ : Nat → Nat) :
      (t : ABT) → isSubstSafeABT t = true → isSubstSafeABT (rename ξ t) = true
    | .bvar _, _ => rfl
    | .node op kids, h => by
      by_cases hSh1 : op = .Shift .upM0K
      · subst hSh1; rfl
      · by_cases hSh2 : op = .Shift .upGM0
        · subst hSh2; rfl
        · by_cases hSh3 : op = .Shift .downM0K
          · subst hSh3; cases h
          · by_cases hMu1 : op = .Cocase [0, 1]
            · subst hMu1; cases h
            · by_cases hMu2 : op = .Cocase [1, 0]
              · subst hMu2; cases h
              · rw [isSubstSafe_node_eq op kids ⟨hSh1, hSh2, hSh3⟩ ⟨hMu1, hMu2⟩] at h
                simp only [rename]
                rw [isSubstSafe_node_eq op (renameKids ξ kids) ⟨hSh1, hSh2, hSh3⟩ ⟨hMu1, hMu2⟩]
                exact isSubstSafeKids_rename ξ kids h

  theorem isSubstSafeKids_rename (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      isSubstSafeKids kids = true → isSubstSafeKids (renameKids ξ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k body rest, h => by
      simp only [isSubstSafeKids, Bool.and_eq_true, renameKids] at h ⊢
      exact ⟨isSubstSafe_rename (liftRen k ξ) body h.1, isSubstSafeKids_rename ξ rest h.2⟩
end

mutual
  theorem isSubstSafe_subst (σ : Nat → ABT) (hσ : ∀ i, isSubstSafeABT (σ i) = true) :
      (t : ABT) → isSubstSafeABT t = true → isSubstSafeABT (subst σ t) = true
    | .bvar i, _ => hσ i
    | .node op kids, h => by
      by_cases hSh1 : op = .Shift .upM0K
      · subst hSh1; rfl
      · by_cases hSh2 : op = .Shift .upGM0
        · subst hSh2; rfl
        · by_cases hSh3 : op = .Shift .downM0K
          · subst hSh3; cases h
          · by_cases hMu1 : op = .Cocase [0, 1]
            · subst hMu1; cases h
            · by_cases hMu2 : op = .Cocase [1, 0]
              · subst hMu2; cases h
              · rw [isSubstSafe_node_eq op kids ⟨hSh1, hSh2, hSh3⟩ ⟨hMu1, hMu2⟩] at h
                simp only [subst]
                rw [isSubstSafe_node_eq op (substKids σ kids) ⟨hSh1, hSh2, hSh3⟩ ⟨hMu1, hMu2⟩]
                exact isSubstSafeKids_subst σ hσ kids h

  theorem isSubstSafeKids_subst (σ : Nat → ABT) (hσ : ∀ i, isSubstSafeABT (σ i) = true) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      isSubstSafeKids kids = true → isSubstSafeKids (substKids σ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k body rest, h => by
      have hLift : ∀ j, isSubstSafeABT (liftSubst k σ j) = true := by
        intro j; unfold liftSubst
        by_cases hjk : j < k
        · simp [hjk, isSubstSafeABT]
        · simp only [hjk, ↓reduceIte]
          exact isSubstSafe_rename (· + k) (σ (j - k)) (hσ (j - k))
      simp only [isSubstSafeKids, Bool.and_eq_true, substKids] at h ⊢
      exact ⟨isSubstSafe_subst (liftSubst k σ) hLift body h.1,
             isSubstSafeKids_subst σ hσ rest h.2⟩
end

theorem isSubstSafe_substAt (c : Nat) {arg t : ABT}
    (hArg : isSubstSafeABT arg = true) (hT : isSubstSafeABT t = true) :
    isSubstSafeABT (substAt c arg t) = true := by
  apply isSubstSafe_subst (substAtEnv c arg) _ t hT
  intro i
  unfold substAtEnv
  by_cases hlt : i < c
  · simp [hlt, isSubstSafeABT]
  · by_cases heq : i = c
    · simp [hlt, heq, isSubstSafe_rename (· + c) arg hArg]
    · simp [hlt, heq, isSubstSafeABT]

/-! ## 4. Operational Reduction (`StepABT`), Confluent Parallel Reduction (`ParRedABT`), & `ConvABT` -/

/-- Polarized small-step operational reduction on `ABT(KernelOp)`. -/
inductive StepABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
  | betaApp (q : FIPGrade) (A body a : ABT) (hSafe : isSubstSafeABT a = true) :
      StepABT E U (mkApp q (mkLam q A body) a) (substAt 0 a body)
  | betaCoApp (q : FIPGrade) (negA body th : ABT) (hSafe : isSubstSafeABT th = true) :
      StepABT E U (mkCoApp q (mkCoLam q negA body) th) (substAt 0 th body)
  | betaCutPos (pol : SysDPolarity) (v A consBody : ABT)
      (hPos : pol.isProducerFocused = true) (hVal : isInertValABT v = true)
      (hSafe : isSubstSafeABT v = true) :
      StepABT E U (mkCut pol v A consBody) (substAt 0 v consBody)
  | betaCutNeg (pol : SysDPolarity) (p A consBody : ABT)
      (hNeg : pol.isProducerFocused = false) (hSafe : isSubstSafeABT p = true) :
      StepABT E U (mkCut pol p A consBody) (substAt 0 p consBody)
  | betaDownUpK (P : ABT) :
      StepABT E U (mkShift .downM0K (mkShift .upM0K P)) P
  | betaDownUpL (t : ABT) :
      StepABT E U (mkShift .downM0L (mkShift .upM0L t)) t
  | betaIProjL (A B w p : ABT) :
      StepABT E U (mkIProjL (mkIPair A B w p)) w
  | betaIProjR (A B w p : ABT) :
      StepABT E U (mkIProjR (mkIPair A B w p)) p
  | iotaUnit (M starBr : ABT) :
      StepABT E U (mkUnitElim mkStar M starBr) starBr
  | iotaEqRefl (A u M reflBr : ABT) :
      StepABT E U (mkEqElim (mkRefl A u) M reflBr) reflBr
  | iotaBoolTrue (pol : SysDPolarity) (M tBr fBr : ABT) :
      StepABT E U (mkBoolElim pol (mkBool true) M tBr fBr) tBr
  | iotaBoolFalse (pol : SysDPolarity) (M tBr fBr : ABT) :
      StepABT E U (mkBoolElim pol (mkBool false) M tBr fBr) fBr
  | iotaSumInl (pol : SysDPolarity) (A B a M lBr rBr : ABT) (hSafe : isSubstSafeABT a = true) :
      StepABT E U (mkSumElim pol (mkInl A B a) M lBr rBr) (substAt 0 a lBr)
  | iotaSumInr (pol : SysDPolarity) (A B b M lBr rBr : ABT) (hSafe : isSubstSafeABT b = true) :
      StepABT E U (mkSumElim pol (mkInr A B b) M lBr rBr) (substAt 0 b rBr)
  | iotaLetPair (pol : SysDPolarity) (q : FIPGrade) (A B a b M body : ABT)
      (hSafeA : isSubstSafeABT a = true) (hSafeB : isSubstSafeABT b = true) :
      StepABT E U (mkLetPair pol (mkPair q A B a b) M body) (subst2ABT a b body)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
      StepABT E U (mkPrimBin op (mkPrimLit w₁) (mkPrimLit w₂)) (mkPrimLit (op.eval w₁ w₂))
  | deltaConst (sym : SymRef) (body : ABT) (envSealed : Bool)
      (hDef : E sym.id = some (body, envSealed))
      (hClosed : (summaryOf body).looseB = false)
      (hSafe : isSubstSafeABT body = true)
      (hAllowed : (if envSealed then U sym.id else true) = true) :
      StepABT E U (.node (.Const sym) .nil) body
  | appFun {q : FIPGrade} {f f' a : ABT} (h : StepABT E U f f') :
      StepABT E U (mkApp q f a) (mkApp q f' a)
  | coAppFun {q : FIPGrade} {f f' a : ABT} (h : StepABT E U f f') :
      StepABT E U (mkCoApp q f a) (mkCoApp q f' a)
  | iprojLCong {m m' : ABT} (h : StepABT E U m m') :
      StepABT E U (mkIProjL m) (mkIProjL m')
  | boolElimScrut {pol : SysDPolarity} {s s' M tBr fBr : ABT}
      (h : StepABT E U s s') (hSafe : isSubstSafeABT s' = true) :
      StepABT E U (mkBoolElim pol s M tBr fBr) (mkBoolElim pol s' M tBr fBr)
  | primBinL {op : BinPrim64} {a a' b : ABT} (h : StepABT E U a a') :
      StepABT E U (mkPrimBin op a b) (mkPrimBin op a' b)
  | primBinR {op : BinPrim64} {a b b' : ABT} (h : StepABT E U b b') :
      StepABT E U (mkPrimBin op a b) (mkPrimBin op a b')

/-- Orthogonal one-step parallel $\beta\delta\iota$-reduction on `ABT(KernelOp)`:
preserves all type-former heads (`Univ`, `Hom`, `Data`, `Codata`, `Isect .ty`, `Shift .upM0K`,
`Shift .upM0L`, `Shift .upGM0`) and satisfies Takahashi's triangle property! -/
mutual
  inductive ParRedABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
    | bvar (i : Nat) : ParRedABT E U (.bvar i) (.bvar i)
    | congNode (op : KernelOp) {ks₁ ks₂ : ScopedKids op.valence}
        (hKids : ParRedKids E U ks₁ ks₂) :
        ParRedABT E U (.node op ks₁) (.node op ks₂)
    | betaApp (q : FIPGrade) {A body body' a a' : ABT}
        (hSafe : isSubstSafeABT a = true)
        (hBody : ParRedABT E U body body')
        (hArg : ParRedABT E U a a') :
        ParRedABT E U (mkApp q (mkLam q A body) a) (substAt 0 a' body')
    | betaCoApp (q : FIPGrade) {negA body body' th th' : ABT}
        (hSafe : isSubstSafeABT th = true)
        (hBody : ParRedABT E U body body')
        (hArg : ParRedABT E U th th') :
        ParRedABT E U (mkCoApp q (mkCoLam q negA body) th) (substAt 0 th' body')
    | betaCut (pol : SysDPolarity) {p p' A consBody consBody' : ABT}
        (hSafe : isSubstSafeABT p = true)
        (hProd : ParRedABT E U p p')
        (hCons : ParRedABT E U consBody consBody') :
        ParRedABT E U (mkCut pol p A consBody) (substAt 0 p' consBody')
    | betaDownUpK {P P' : ABT} (hP : ParRedABT E U P P') :
        ParRedABT E U (mkShift .downM0K (mkShift .upM0K P)) P'
    | betaDownUpL {t t' : ABT} (ht : ParRedABT E U t t') :
        ParRedABT E U (mkShift .downM0L (mkShift .upM0L t)) t'
    | betaIProjL {T w w' p : ABT} (hw : ParRedABT E U w w') :
        ParRedABT E U
          (mkIProjL (.node (.Isect .ipair) (.cons 0 T (.cons 0 (.node (.Isect .ipair) (.cons 0 w (.cons 0 p .nil))) .nil))))
          w'
    | betaIProjR {T w p p' : ABT} (hp : ParRedABT E U p p') :
        ParRedABT E U
          (mkIProjR (.node (.Isect .ipair) (.cons 0 T (.cons 0 (.node (.Isect .ipair) (.cons 0 w (.cons 0 p .nil))) .nil))))
          p'
    | iotaUnit {M starBr starBr' : ABT} (hBr : ParRedABT E U starBr starBr') :
        ParRedABT E U (mkUnitElim mkStar M starBr) starBr'
    | iotaEqRefl {A u M reflBr reflBr' : ABT} (hBr : ParRedABT E U reflBr reflBr') :
        ParRedABT E U (mkEqElim (mkRefl A u) M reflBr) reflBr'
    | iotaBoolTrue (pol : SysDPolarity) {M tBr tBr' fBr : ABT}
        (hT : ParRedABT E U tBr tBr') :
        ParRedABT E U (mkBoolElim pol (mkBool true) M tBr fBr) tBr'
    | iotaBoolFalse (pol : SysDPolarity) {M tBr fBr fBr' : ABT}
        (hF : ParRedABT E U fBr fBr') :
        ParRedABT E U (mkBoolElim pol (mkBool false) M tBr fBr) fBr'
    | iotaSumInl (pol : SysDPolarity) {A B a a' M lBr lBr' rBr : ABT}
        (hSafe : isSubstSafeABT a = true)
        (ha : ParRedABT E U a a') (hl : ParRedABT E U lBr lBr') :
        ParRedABT E U (mkSumElim pol (mkInl A B a) M lBr rBr) (substAt 0 a' lBr')
    | iotaSumInr (pol : SysDPolarity) {A B b b' M lBr rBr rBr' : ABT}
        (hSafe : isSubstSafeABT b = true)
        (hb : ParRedABT E U b b') (hr : ParRedABT E U rBr rBr') :
        ParRedABT E U (mkSumElim pol (mkInr A B b) M lBr rBr) (substAt 0 b' rBr')
    | iotaLetPair (pol : SysDPolarity) (q : FIPGrade) {A B a a' b b' M body body' : ABT}
        (hSafeA : isSubstSafeABT a = true) (hSafeB : isSubstSafeABT b = true)
        (ha : ParRedABT E U a a') (hb : ParRedABT E U b b') (hBody : ParRedABT E U body body') :
        ParRedABT E U (mkLetPair pol (mkPair q A B a b) M body) (subst2ABT a' b' body')
    | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
        ParRedABT E U (mkPrimBin op (mkPrimLit w₁) (mkPrimLit w₂)) (mkPrimLit (op.eval w₁ w₂))
    | deltaConst (sym : SymRef) (body : ABT) (envSealed : Bool)
        (hDef : E sym.id = some (body, envSealed))
        (hClosed : (summaryOf body).looseB = false)
        (hSafe : isSubstSafeABT body = true)
        (hAllowed : (if envSealed then U sym.id else true) = true) :
        ParRedABT E U (.node (.Const sym) .nil) body

  inductive ParRedKids (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop where
    | nil : ParRedKids E U .nil .nil
    | cons (k : Nat) {ks : List Nat} {b₁ b₂ : ABT} {r₁ r₂ : ScopedKids ks}
        (hHead : ParRedABT E U b₁ b₂)
        (hTail : ParRedKids E U r₁ r₂) :
        ParRedKids E U (.cons k b₁ r₁) (.cons k b₂ r₂)
end

mutual
  theorem ParRedABT.refl {E : GlobalEnv} {U : UnfoldSet} : (t : ABT) → ParRedABT E U t t
    | .bvar i => .bvar i
    | .node op kids => .congNode op (ParRedKids.refl kids)

  theorem ParRedKids.refl {E : GlobalEnv} {U : UnfoldSet} :
      {ks : List Nat} → (kids : ScopedKids ks) → ParRedKids E U kids kids
    | _, .nil => .nil
    | _, .cons k b r => .cons k (ParRedABT.refl b) (ParRedKids.refl r)
end

/-- Reflexive-transitive closure of `ParRedABT`. -/
inductive ParStepsABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
  | refl (t : ABT) : ParStepsABT E U t t
  | step {a b c : ABT} : ParRedABT E U a b → ParStepsABT E U b c → ParStepsABT E U a c

theorem ParStepsABT.single {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ParRedABT E U a b) : ParStepsABT E U a b :=
  .step h (.refl b)

theorem ParStepsABT.trans {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h₁ : ParStepsABT E U a b) (h₂ : ParStepsABT E U b c) : ParStepsABT E U a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Joinability-based definitional conversion `ConvABT E U A B`: two `ABT` terms are definitionally
convertible iff they join to a common reduct under `ParStepsABT E U`. -/
@[expose] def ConvABT (E : GlobalEnv) (U : UnfoldSet) (A B : ABT) : Prop :=
  ∃ C : ABT, ParStepsABT E U A C ∧ ParStepsABT E U B C

theorem ConvABT.refl {E : GlobalEnv} {U : UnfoldSet} (t : ABT) : ConvABT E U t t :=
  ⟨t, .refl t, .refl t⟩

theorem ConvABT.symm {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U b a :=
  let ⟨C, h₁, h₂⟩ := h; ⟨C, h₂, h₁⟩

theorem StepABT.toParRed {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : StepABT E U a b) : ParRedABT E U a b := by
  induction h with
  | betaApp q A body a hS => exact .betaApp q hS (.refl body) (.refl a)
  | betaCoApp q negA body th hS => exact .betaCoApp q hS (.refl body) (.refl th)
  | betaCutPos pol v A consBody _ _ hS => exact .betaCut pol hS (.refl v) (.refl consBody)
  | betaCutNeg pol p A consBody _ hS => exact .betaCut pol hS (.refl p) (.refl consBody)
  | betaDownUpK P => exact .betaDownUpK (.refl P)
  | betaDownUpL t => exact .betaDownUpL (.refl t)
  | betaIProjL A B w p => exact .betaIProjL (.refl w)
  | betaIProjR A B w p => exact .betaIProjR (.refl p)
  | iotaUnit M starBr => exact .iotaUnit (.refl starBr)
  | iotaEqRefl A u M reflBr => exact .iotaEqRefl (.refl reflBr)
  | iotaBoolTrue pol M tBr fBr => exact .iotaBoolTrue pol (.refl tBr)
  | iotaBoolFalse pol M tBr fBr => exact .iotaBoolFalse pol (.refl fBr)
  | iotaSumInl pol A B a M lBr rBr hS => exact .iotaSumInl pol hS (.refl a) (.refl lBr)
  | iotaSumInr pol A B b M lBr rBr hS => exact .iotaSumInr pol hS (.refl b) (.refl rBr)
  | iotaLetPair pol q A B a b M body hSa hSb =>
    exact .iotaLetPair pol q hSa hSb (.refl a) (.refl b) (.refl body)
  | prim64Bin op w₁ w₂ => exact .prim64Bin op w₁ w₂
  | deltaConst sym body envSealed hDef hCl hS hAllow =>
    exact .deltaConst sym body envSealed hDef hCl hS hAllow
  | appFun _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | coAppFun _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | iprojLCong _ ih => exact .congNode _ (.cons 0 ih .nil)
  | boolElimScrut _ _ ih =>
    exact .congNode _ (.cons 0 ih (.cons 1 (.refl _) (.cons 0 (.refl _) (.cons 0 (.refl _) .nil))))
  | primBinL _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | primBinR _ ih => exact .congNode _ (.cons 0 (.refl _) (.cons 0 ih .nil))

theorem StepABT.toConv {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : StepABT E U a b) : ConvABT E U a b :=
  ⟨b, .single h.toParRed, .refl b⟩

/-! ### Closure of `ParRedABT` Under Renaming & Parallel Substitution -/

mutual
  theorem ParRedABT.preserves_isSubstSafe {E : GlobalEnv} {U : UnfoldSet} {a b : ABT} :
      ParRedABT E U a b → isSubstSafeABT a = true → isSubstSafeABT b = true
    | .bvar _, h => h
    | .congNode op hk, h => by
      by_cases hSh1 : op = .Shift .upM0K
      · subst hSh1; rfl
      · by_cases hSh2 : op = .Shift .upGM0
        · subst hSh2; rfl
        · by_cases hSh3 : op = .Shift .downM0K
          · subst hSh3; cases h
          · by_cases hMu1 : op = .Cocase [0, 1]
            · subst hMu1; cases h
            · by_cases hMu2 : op = .Cocase [1, 0]
              · subst hMu2; cases h
              · rw [isSubstSafe_node_eq op _ ⟨hSh1, hSh2, hSh3⟩ ⟨hMu1, hMu2⟩] at h ⊢
                exact ParRedKids.preserves_isSubstSafe hk h
    | .betaApp _ hSa hBody hArg, h => by
      simp only [mkApp, mkLam, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hArg hSa)
        (ParRedABT.preserves_isSubstSafe hBody h.1.2.2.1)
    | .betaCoApp _ hSa hBody hArg, h => by
      simp only [mkCoApp, mkCoLam, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hArg hSa)
        (ParRedABT.preserves_isSubstSafe hBody h.1.2.2.1)
    | .betaCut _ hSp hProd hCons, h => by
      simp only [mkCut, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hProd hSp)
        (ParRedABT.preserves_isSubstSafe hCons h.2.2.1)
    | .betaDownUpK _, h => by cases h
    | .betaDownUpL ht, h => by
      simp only [mkShift, isSubstSafeABT, isSubstSafeKids, Bool.and_true] at h
      exact ParRedABT.preserves_isSubstSafe ht h
    | .betaIProjL hw, h => by
      simp only [mkIProjL, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hw h.1.2.1.1
    | .betaIProjR hp, h => by
      simp only [mkIProjR, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hp h.1.2.1.2.1
    | .iotaUnit hBr, h => by
      simp only [mkUnitElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hBr h.2.2.1
    | .iotaEqRefl hBr, h => by
      simp only [mkEqElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hBr h.2.2.1
    | .iotaBoolTrue _ hT, h => by
      simp only [mkBoolElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hT h.2.2.1
    | .iotaBoolFalse _ hF, h => by
      simp only [mkBoolElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hF h.2.2.2.1
    | .iotaSumInl _ hSa ha hl, h => by
      simp only [mkSumElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe ha hSa)
        (ParRedABT.preserves_isSubstSafe hl h.2.2.1)
    | .iotaSumInr _ hSb hb hr, h => by
      simp only [mkSumElim, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hb hSb)
        (ParRedABT.preserves_isSubstSafe hr h.2.2.2.1)
    | .iotaLetPair _ _ hSa hSb ha hb hBody, h => by
      simp only [mkLetPair, isSubstSafeABT, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hb hSb)
        (isSubstSafe_substAt 1 (ParRedABT.preserves_isSubstSafe ha hSa)
          (ParRedABT.preserves_isSubstSafe hBody h.2.2.1))
    | .prim64Bin _ _ _, _ => rfl
    | .deltaConst _ _ _ _ _ hSafe _, _ => hSafe

  theorem ParRedKids.preserves_isSubstSafe {E : GlobalEnv} {U : UnfoldSet}
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → isSubstSafeKids k₁ = true → isSubstSafeKids k₂ = true
    | .nil, _ => rfl
    | .cons _ hb hr, h => by
      simp only [isSubstSafeKids, Bool.and_eq_true] at h ⊢
      exact ⟨ParRedABT.preserves_isSubstSafe hb h.1, ParRedKids.preserves_isSubstSafe hr h.2⟩
end

private theorem closed_rename_eq (ξ : Nat → Nat) {t : ABT} (hCl : (summaryOf t).looseB = false) :
    rename ξ t = t := by
  have hSub : rename ξ t = subst (fun i => .bvar (ξ i)) t := by
    rw [← subst_id (rename ξ t), subst_rename]; rfl
  rw [hSub]
  exact closed_subst_bypass _ t hCl

private theorem rename_substAt0_comm (ξ : Nat → Nat) (a body : ABT) :
    rename ξ (substAt 0 a body) = substAt 0 (rename ξ a) (rename (liftRen 1 ξ) body) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftRen, rename_add_zero]
  | succ j =>
    have hnl : ¬ (j + 1 < 0) := by omega
    have hne : j + 1 ≠ 0 := by omega
    have hnl2 : ¬ (ξ j + 1 < 0) := by omega
    have hne2 : ξ j + 1 ≠ 0 := by omega
    simp [substAtEnv, liftRen, hnl, hne, hnl2, hne2, rename]

private theorem rename_subst2_comm (ξ : Nat → Nat) (a b body : ABT) :
    rename ξ (subst2ABT a b body) =
      subst2ABT (rename ξ a) (rename ξ b) (rename (liftRen 2 ξ) body) := by
  unfold subst2ABT
  rw [rename_substAt0_comm]
  congr 1
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftRen, rename]
  | succ j =>
    cases j with
    | zero =>
      simp only [substAtEnv, show ¬ (1 < 1) by decide, ↓reduceIte,
        liftRen, show 1 < 2 by decide, rename_rename]
      apply rename_ext
      intro x; unfold liftRen; simp
    | succ k =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      have h3 : ¬ (k + 2 < 2) := by omega
      have h4 : ¬ (ξ k + 2 < 1) := by omega
      have h5 : ξ k + 2 ≠ 1 := by omega
      have h6 : ¬ (k + 1 < 1) := by omega
      have hsub1 : (k + 2) - 1 = k + 1 := rfl
      have hsub2 : (k + 2) - 2 = k := rfl
      have hsub3 : (ξ k + 2) - 1 = ξ k + 1 := rfl
      simp [substAtEnv, liftRen, h1, h2, h3, h4, h5, h6, hsub1, hsub2, hsub3, rename]

private theorem subst_substAt0_comm (σ : Nat → ABT) (a body : ABT) :
    subst σ (substAt 0 a body) = substAt 0 (subst σ a) (subst (liftSubst 1 σ) body) := by
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftSubst, rename_add_zero, subst]
  | succ j =>
    have hnl : ¬ (j + 1 < 0) := by omega
    have hne : j + 1 ≠ 0 := by omega
    have hnl1 : ¬ (j + 1 < 1) := by omega
    simp only [substAtEnv, hnl, hne, ↓reduceIte, Nat.add_sub_cancel, liftSubst, hnl1, subst_rename]
    refine ((subst_ext (σ j) ?_).trans (subst_id (σ j))).symm
    intro k
    have hnlk : ¬ (k + 1 < 0) := by omega
    have hnek : k + 1 ≠ 0 := by omega
    simp [substAtEnv, hnlk, hnek]

private theorem subst_subst2_comm (σ : Nat → ABT) (a b body : ABT) :
    subst σ (subst2ABT a b body) =
      subst2ABT (subst σ a) (subst σ b) (subst (liftSubst 2 σ) body) := by
  unfold subst2ABT
  rw [subst_substAt0_comm]
  congr 1
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftSubst, subst]
  | succ j =>
    cases j with
    | zero =>
      have hL : subst (liftSubst 1 σ) (substAtEnv 1 a 1) = rename (· + 1) (subst σ a) := by
        change subst (liftSubst 1 σ) (rename (· + 1) a) = rename (· + 1) (subst σ a)
        rw [subst_rename, rename_subst]
        apply subst_ext
        intro k
        have hnl1 : ¬ (k + 1 < 1) := by omega
        simp [liftSubst, hnl1]
      have hR : subst (substAtEnv 1 (subst σ a)) (liftSubst 2 σ 1) = rename (· + 1) (subst σ a) := by
        simp [liftSubst, subst, substAtEnv]
      exact hL.trans hR.symm
    | succ k =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      have h3 : ¬ (k + 2 < 2) := by omega
      have hsub1 : (k + 2) - 1 = k + 1 := rfl
      have hsub2 : (k + 2) - 2 = k := rfl
      simp only [substAtEnv, h1, h2, ↓reduceIte, hsub1, liftSubst, h3, hsub2, subst_rename]
      have hnl1 : ¬ (k + 1 < 1) := by omega
      simp only [hnl1, ↓reduceIte, Nat.add_sub_cancel]
      symm
      rw [rename_subst]
      apply subst_ext
      intro x
      have hx1 : ¬ (x + 2 < 1) := by omega
      have hx2 : x + 2 ≠ 1 := by omega
      simp [substAtEnv, hx1, hx2, rename]

mutual
  theorem ParRedABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT} :
      ParRedABT E U a b → ParRedABT E U (ABT.rename ξ a) (ABT.rename ξ b)
    | .bvar i => .bvar (ξ i)
    | .congNode op hk => .congNode op (ParRedKids.rename ξ hk)
    | .betaApp q hSa hBody hArg => by
      rw [rename_substAt0_comm]
      exact .betaApp q (isSubstSafe_rename ξ _ hSa)
        (ParRedABT.rename (liftRen 1 ξ) hBody) (ParRedABT.rename ξ hArg)
    | .betaCoApp q hSa hBody hArg => by
      rw [rename_substAt0_comm]
      exact .betaCoApp q (isSubstSafe_rename ξ _ hSa)
        (ParRedABT.rename (liftRen 1 ξ) hBody) (ParRedABT.rename ξ hArg)
    | .betaCut pol hSp hProd hCons => by
      rw [rename_substAt0_comm]
      exact .betaCut pol (isSubstSafe_rename ξ _ hSp)
        (ParRedABT.rename ξ hProd) (ParRedABT.rename (liftRen 1 ξ) hCons)
    | .betaDownUpK hP => .betaDownUpK (ParRedABT.rename ξ hP)
    | .betaDownUpL ht => .betaDownUpL (ParRedABT.rename ξ ht)
    | .betaIProjL hw => .betaIProjL (ParRedABT.rename ξ hw)
    | .betaIProjR hp => .betaIProjR (ParRedABT.rename ξ hp)
    | .iotaUnit hBr => .iotaUnit (ParRedABT.rename ξ hBr)
    | .iotaEqRefl hBr => .iotaEqRefl (ParRedABT.rename ξ hBr)
    | .iotaBoolTrue pol hT => .iotaBoolTrue pol (ParRedABT.rename ξ hT)
    | .iotaBoolFalse pol hF => .iotaBoolFalse pol (ParRedABT.rename ξ hF)
    | .iotaSumInl pol hSa ha hl => by
      rw [rename_substAt0_comm]
      exact .iotaSumInl pol (isSubstSafe_rename ξ _ hSa)
        (ParRedABT.rename ξ ha) (ParRedABT.rename (liftRen 1 ξ) hl)
    | .iotaSumInr pol hSb hb hr => by
      rw [rename_substAt0_comm]
      exact .iotaSumInr pol (isSubstSafe_rename ξ _ hSb)
        (ParRedABT.rename ξ hb) (ParRedABT.rename (liftRen 1 ξ) hr)
    | .iotaLetPair pol q hSa hSb ha hb hBody => by
      rw [rename_subst2_comm]
      exact .iotaLetPair pol q (isSubstSafe_rename ξ _ hSa) (isSubstSafe_rename ξ _ hSb)
        (ParRedABT.rename ξ ha) (ParRedABT.rename ξ hb)
        (ParRedABT.rename (liftRen 2 ξ) hBody)
    | .prim64Bin op w₁ w₂ => .prim64Bin op w₁ w₂
    | .deltaConst sym body envSealed hDef hCl hSafe hAllow => by
      rw [closed_rename_eq ξ hCl]
      exact .deltaConst sym body envSealed hDef hCl hSafe hAllow

  theorem ParRedKids.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat)
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → ParRedKids E U (renameKids ξ k₁) (renameKids ξ k₂)
    | .nil => .nil
    | .cons k hb hr => .cons k (ParRedABT.rename (liftRen k ξ) hb) (ParRedKids.rename ξ hr)
end

theorem ParStepsABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT}
    (h : ParStepsABT E U a b) : ParStepsABT E U (ABT.rename ξ a) (ABT.rename ξ b) := by
  induction h with
  | refl t => exact .refl _
  | step hs _ ih => exact .step (hs.rename ξ) ih

theorem ConvABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U (ABT.rename ξ a) (ABT.rename ξ b) :=
  let ⟨C, h₁, h₂⟩ := h; ⟨ABT.rename ξ C, h₁.rename ξ, h₂.rename ξ⟩

private theorem liftSubst_parRed {E : GlobalEnv} {U : UnfoldSet} (k : Nat)
    {σ₁ σ₂ : Nat → ABT}
    (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
    (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i)) :
    (∀ j, isSubstSafeABT (liftSubst k σ₁ j) = true) ∧
    (∀ j, ParRedABT E U (liftSubst k σ₁ j) (liftSubst k σ₂ j)) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · unfold liftSubst
    by_cases hjk : j < k
    · simp [hjk, isSubstSafeABT]
    · simp [hjk, isSubstSafe_rename (· + k) _ (hSafe (j - k))]
  · unfold liftSubst
    by_cases hjk : j < k
    · simp [hjk]; exact .bvar j
    · simp [hjk]; exact (hRed (j - k)).rename (· + k)

mutual
  theorem ParRedABT.subst {E : GlobalEnv} {U : UnfoldSet} {σ₁ σ₂ : Nat → ABT}
      (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
      (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i)) {a b : ABT} :
      ParRedABT E U a b → ParRedABT E U (ABT.subst σ₁ a) (ABT.subst σ₂ b)
    | .bvar i => hRed i
    | .congNode op hk => .congNode op (ParRedKids.subst hSafe hRed hk)
    | .betaApp q hSa hBody hArg => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      exact .betaApp q (isSubstSafe_subst σ₁ hSafe _ hSa)
        (ParRedABT.subst hS1 hR1 hBody) (ParRedABT.subst hSafe hRed hArg)
    | .betaCoApp q hSa hBody hArg => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      exact .betaCoApp q (isSubstSafe_subst σ₁ hSafe _ hSa)
        (ParRedABT.subst hS1 hR1 hBody) (ParRedABT.subst hSafe hRed hArg)
    | .betaCut pol hSp hProd hCons => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      exact .betaCut pol (isSubstSafe_subst σ₁ hSafe _ hSp)
        (ParRedABT.subst hSafe hRed hProd) (ParRedABT.subst hS1 hR1 hCons)
    | .betaDownUpK hP => .betaDownUpK (ParRedABT.subst hSafe hRed hP)
    | .betaDownUpL ht => .betaDownUpL (ParRedABT.subst hSafe hRed ht)
    | .betaIProjL hw => .betaIProjL (ParRedABT.subst hSafe hRed hw)
    | .betaIProjR hp => .betaIProjR (ParRedABT.subst hSafe hRed hp)
    | .iotaUnit hBr => .iotaUnit (ParRedABT.subst hSafe hRed hBr)
    | .iotaEqRefl hBr => .iotaEqRefl (ParRedABT.subst hSafe hRed hBr)
    | .iotaBoolTrue pol hT => .iotaBoolTrue pol (ParRedABT.subst hSafe hRed hT)
    | .iotaBoolFalse pol hF => .iotaBoolFalse pol (ParRedABT.subst hSafe hRed hF)
    | .iotaSumInl pol hSa ha hl => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      exact .iotaSumInl pol (isSubstSafe_subst σ₁ hSafe _ hSa)
        (ParRedABT.subst hSafe hRed ha) (ParRedABT.subst hS1 hR1 hl)
    | .iotaSumInr pol hSb hb hr => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      exact .iotaSumInr pol (isSubstSafe_subst σ₁ hSafe _ hSb)
        (ParRedABT.subst hSafe hRed hb) (ParRedABT.subst hS1 hR1 hr)
    | .iotaLetPair pol q hSa hSb ha hb hBody => by
      rw [subst_subst2_comm]
      obtain ⟨hS2, hR2⟩ := liftSubst_parRed 2 hSafe hRed
      exact .iotaLetPair pol q (isSubstSafe_subst σ₁ hSafe _ hSa) (isSubstSafe_subst σ₁ hSafe _ hSb)
        (ParRedABT.subst hSafe hRed ha) (ParRedABT.subst hSafe hRed hb)
        (ParRedABT.subst hS2 hR2 hBody)
    | .prim64Bin op w₁ w₂ => .prim64Bin op w₁ w₂
    | .deltaConst sym body envSealed hDef hCl hSb hAllow => by
      rw [closed_subst_bypass σ₂ body hCl]
      exact .deltaConst sym body envSealed hDef hCl hSb hAllow

  theorem ParRedKids.subst {E : GlobalEnv} {U : UnfoldSet} {σ₁ σ₂ : Nat → ABT}
      (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
      (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i))
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → ParRedKids E U (substKids σ₁ k₁) (substKids σ₂ k₂)
    | .nil => .nil
    | .cons k hb hr => by
      obtain ⟨hSk, hRk⟩ := liftSubst_parRed k hSafe hRed
      exact .cons k (ParRedABT.subst hSk hRk hb) (ParRedKids.subst hSafe hRed hr)
end

theorem ParRedABT.substAt0 {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ b₁ b₂ : ABT}
    (hSafeA : isSubstSafeABT a₁ = true)
    (ha : ParRedABT E U a₁ a₂) (hb : ParRedABT E U b₁ b₂) :
    ParRedABT E U (substAt 0 a₁ b₁) (substAt 0 a₂ b₂) := by
  refine hb.subst (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => simpa [substAtEnv, rename_add_zero] using hSafeA
    | succ j => rfl
  · cases i with
    | zero => simpa [substAtEnv, rename_add_zero] using ha
    | succ j => exact .bvar j

theorem ParRedABT.subst2 {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ b₁ b₂ c₁ c₂ : ABT}
    (hSa : isSubstSafeABT a₁ = true) (hSb : isSubstSafeABT b₁ = true)
    (ha : ParRedABT E U a₁ a₂) (hb : ParRedABT E U b₁ b₂) (hc : ParRedABT E U c₁ c₂) :
    ParRedABT E U (subst2ABT a₁ b₁ c₁) (subst2ABT a₂ b₂ c₂) := by
  apply ParRedABT.substAt0 hSb hb
  refine hc.subst (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact isSubstSafe_rename (· + 1) a₁ hSa
      | succ _ => rfl
  · cases i with
    | zero => exact .bvar 0
    | succ j =>
      cases j with
      | zero => exact ha.rename (· + 1)
      | succ k => exact .bvar (k + 1)

theorem ParStepsABT.subst_fixed {E : GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
    (hSafe : ∀ i, isSubstSafeABT (σ i) = true) {a b : ABT}
    (h : ParStepsABT E U a b) : ParStepsABT E U (ABT.subst σ a) (ABT.subst σ b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.subst hSafe (fun i => .refl (σ i))) ih

theorem ConvABT.subst_fixed {E : GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
    (hSafe : ∀ i, isSubstSafeABT (σ i) = true) {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U (ABT.subst σ a) (ABT.subst σ b) :=
  let ⟨C, h₁, h₂⟩ := h
  ⟨ABT.subst σ C, h₁.subst_fixed σ hSafe, h₂.subst_fixed σ hSafe⟩

theorem ParStepsABT.substAt0_arg {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ : ABT}
    (hSa : isSubstSafeABT a₁ = true) (ha : ParStepsABT E U a₁ a₂) (B : ABT) :
    ParStepsABT E U (substAt 0 a₁ B) (substAt 0 a₂ B) := by
  induction ha with
  | refl _ => exact .refl _
  | @step x y _ hxy _ ih =>
    have hSy : isSubstSafeABT y = true := hxy.preserves_isSubstSafe hSa
    exact .step (ParRedABT.substAt0 hSa hxy (.refl B)) (ih hSy)

theorem ConvABT.substAt0_arg {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ : ABT}
    (hSa₁ : isSubstSafeABT a₁ = true) (hSa₂ : isSubstSafeABT a₂ = true)
    (ha : ConvABT E U a₁ a₂) (B : ABT) :
    ConvABT E U (substAt 0 a₁ B) (substAt 0 a₂ B) :=
  let ⟨C, h₁, h₂⟩ := ha
  ⟨substAt 0 C B, h₁.substAt0_arg hSa₁ B, h₂.substAt0_arg hSa₂ B⟩

/-! ### Takahashi Complete Development (`completeDevABT`) & Church–Rosser Confluence (`convABT_confluence`) -/

/-- Decode a grade tag `base + qCode` (`qCode < 6`) back to `q` when `n` lies in `[base, base + 5]`. -/
@[expose] def decodeGradeAt (base n : Nat) : Option FIPGrade :=
  if base ≤ n && n < base + 6 then gradeOfCode? (n - base) else none

theorem decodeGradeAt_exact (base : Nat) (q : FIPGrade) :
    decodeGradeAt base (base + gradeToCode q) = some q := by
  have hlt : gradeToCode q < 6 := by cases q <;> decide
  have h1 : base ≤ base + gradeToCode q := Nat.le_add_right _ _
  have h2 : base + gradeToCode q < base + 6 := Nat.add_lt_add_left hlt base
  have h3 : (base + gradeToCode q) - base = gradeToCode q := Nat.add_sub_cancel_left _ _
  simp [decodeGradeAt, h1, h2, h3, gradeOfCode_gradeToCode]

theorem eq_of_decodeGradeAt {base n : Nat} {q : FIPGrade}
    (h : decodeGradeAt base n = some q) : n = base + gradeToCode q := by
  unfold decodeGradeAt at h
  by_cases hCond : base ≤ n ∧ n < base + 6
  · simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte] at h
    have hDiff : n - base < 6 := by omega
    revert h
    generalize hd : n - base = d at hDiff
    have hn : n = base + d := by omega
    subst hn
    cases d with
    | zero => intro h; cases h; rfl
    | succ d1 =>
      cases d1 with
      | zero => intro h; cases h; rfl
      | succ d2 =>
        cases d2 with
        | zero => intro h; cases h; rfl
        | succ d3 =>
          cases d3 with
          | zero => intro h; cases h; rfl
          | succ d4 =>
            cases d4 with
            | zero => intro h; cases h; rfl
            | succ d5 =>
              cases d5 with
              | zero => intro h; cases h; rfl
              | succ _ => omega
  · have hF : (decide (base ≤ n) && decide (n < base + 6)) = false := by
      cases h1 : decide (base ≤ n)
      · rfl
      · cases h2 : decide (n < base + 6)
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hCond
    simp [hF] at h

/-- 1-level head dispatcher for Takahashi complete development: inspects original `kids` to detect
root redexes and extracts already-developed subterms directly from `cdKids` (`0` nested recursion!). -/
@[expose] def completeDevHead (E : GlobalEnv) (U : UnfoldSet) :
    (op : KernelOp) → ScopedKids op.valence → ScopedKids op.valence → ABT
  | .Obs sel 1, .cons 0 f (.cons 0 a .nil), .cons 0 cdf (.cons 0 cda .nil) =>
    match decodeGradeAt 100 sel with
    | some q =>
      match f, cdf with
      | .node (.Cocase [0, 0, 1]) (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 _ (.cons 1 _ .nil))),
        .node (.Cocase [0, 0, 1]) (.cons 0 _ (.cons 0 _ (.cons 1 cdBody .nil))) =>
        if tag == 100 + gradeToCode q && isSubstSafeABT a then
          substAt 0 cda cdBody
        else
          .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
      | _, _ => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
    | none =>
      match decodeGradeAt 200 sel with
      | some q =>
        match f, cdf with
        | .node (.Cocase [0, 0, 1]) (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 _ (.cons 1 _ .nil))),
          .node (.Cocase [0, 0, 1]) (.cons 0 _ (.cons 0 _ (.cons 1 cdBody .nil))) =>
          if tag == 200 + gradeToCode q && isSubstSafeABT a then
            substAt 0 cda cdBody
          else
            .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
        | _, _ => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
      | none => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
  | .Cut pol, .cons 0 p (.cons 0 _ (.cons 1 _ .nil)),
              .cons 0 cdp (.cons 0 cdA (.cons 1 cdCons .nil)) =>
    if isSubstSafeABT p then
      substAt 0 cdp cdCons
    else
      .node (.Cut pol) (.cons 0 cdp (.cons 0 cdA (.cons 1 cdCons .nil)))
  | .Shift .downM0K, .cons 0 inner .nil, .cons 0 cdInner .nil =>
    match inner, cdInner with
    | .node (.Shift .upM0K) (.cons 0 _ .nil), .node (.Shift .upM0K) (.cons 0 cdP .nil) => cdP
    | _, _ => .node (.Shift .downM0K) (.cons 0 cdInner .nil)
  | .Shift .downM0L, .cons 0 inner .nil, .cons 0 cdInner .nil =>
    match inner, cdInner with
    | .node (.Shift .upM0L) (.cons 0 _ .nil), .node (.Shift .upM0L) (.cons 0 cdT .nil) => cdT
    | _, _ => .node (.Shift .downM0L) (.cons 0 cdInner .nil)
  | .Isect .iprojL, .cons 0 m .nil, .cons 0 cdm .nil =>
    match m, cdm with
    | .node (.Isect .ipair) (.cons 0 _ (.cons 0 (.node (.Isect .ipair) (.cons 0 _ (.cons 0 _ .nil))) .nil)),
      .node (.Isect .ipair) (.cons 0 _ (.cons 0 (.node (.Isect .ipair) (.cons 0 cdw (.cons 0 _ .nil))) .nil)) =>
      cdw
    | _, _ => .node (.Isect .iprojL) (.cons 0 cdm .nil)
  | .Isect .iprojR, .cons 0 m .nil, .cons 0 cdm .nil =>
    match m, cdm with
    | .node (.Isect .ipair) (.cons 0 _ (.cons 0 (.node (.Isect .ipair) (.cons 0 _ (.cons 0 _ .nil))) .nil)),
      .node (.Isect .ipair) (.cons 0 _ (.cons 0 (.node (.Isect .ipair) (.cons 0 _ (.cons 0 cdp .nil))) .nil)) =>
      cdp
    | _, _ => .node (.Isect .iprojR) (.cons 0 cdm .nil)
  | .ElimPos .pos [0], .cons 0 s (.cons 1 _ (.cons 0 _ .nil)),
                       .cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)) =>
    match s with
    | .node (.Con 1 0) .nil => cdBr
    | _ => .node (.ElimPos .pos [0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)))
  | .ElimPos .neg [0], .cons 0 s (.cons 1 _ (.cons 0 _ .nil)),
                       .cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)) =>
    match s with
    | .node (.Coh 2) (.cons 0 _ (.cons 0 _ .nil)) => cdBr
    | _ => .node (.ElimPos .neg [0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)))
  | .ElimPos pol [0, 0], .cons 0 s (.cons 1 _ (.cons 0 _ (.cons 0 _ .nil))),
                         .cons 0 cds (.cons 1 cdM (.cons 0 cdT (.cons 0 cdF .nil))) =>
    match s with
    | .node (.Con 3 0) .nil => cdT
    | .node (.Con 2 0) .nil => cdF
    | _ => .node (.ElimPos pol [0, 0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdT (.cons 0 cdF .nil))))
  | .ElimPos pol [1, 1], .cons 0 s (.cons 1 _ (.cons 1 _ (.cons 1 _ .nil))),
                         .cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))) =>
    match s, cds with
    | .node (.Con 10 3) (.cons 0 _ (.cons 0 _ (.cons 0 a .nil))),
      .node (.Con 10 3) (.cons 0 _ (.cons 0 _ (.cons 0 cda .nil))) =>
      if isSubstSafeABT a then substAt 0 cda cdL
      else .node (.ElimPos pol [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))
    | .node (.Con 11 3) (.cons 0 _ (.cons 0 _ (.cons 0 b .nil))),
      .node (.Con 11 3) (.cons 0 _ (.cons 0 _ (.cons 0 cdb .nil))) =>
      if isSubstSafeABT b then substAt 0 cdb cdR
      else .node (.ElimPos pol [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))
    | _, _ => .node (.ElimPos pol [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))
  | .ElimPos pol [2], .cons 0 s (.cons 1 _ (.cons 2 _ .nil)),
                      .cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)) =>
    match s, cds with
    | .node (.Con tag 4) (.cons 0 _ (.cons 0 (.node (.Cocase [1]) (.cons 1 _ .nil)) (.cons 0 a (.cons 0 b .nil)))),
      .node (.Con _ 4) (.cons 0 _ (.cons 0 _ (.cons 0 cda (.cons 0 cdb .nil)))) =>
      match decodeGradeAt 100 tag with
      | some _ =>
        if isSubstSafeABT a && isSubstSafeABT b then subst2ABT cda cdb cdBody
        else .node (.ElimPos pol [2]) (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)))
      | none => .node (.ElimPos pol [2]) (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)))
    | _, _ => .node (.ElimPos pol [2]) (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)))
  | .Prim64 (.bin bop), .cons 0 a₁ (.cons 0 a₂ .nil), .cons 0 cda₁ (.cons 0 cda₂ .nil) =>
    match a₁, a₂ with
    | .node (.Prim64 (.lit w₁)) .nil, .node (.Prim64 (.lit w₂)) .nil =>
      mkPrimLit (bop.eval w₁ w₂)
    | _, _ => .node (.Prim64 (.bin bop)) (.cons 0 cda₁ (.cons 0 cda₂ .nil))
  | .Const sym, .nil, .nil =>
    match E sym.id with
    | some (body, envSealed) =>
      if (if envSealed then U sym.id else true) && !(summaryOf body).looseB && isSubstSafeABT body then
        body
      else
        .node (.Const sym) .nil
    | none => .node (.Const sym) .nil
  | op, _, cdKids => .node op cdKids

mutual
  /-- 1-level structurally recursive Takahashi complete development on `ABT(KernelOp)`. -/
  @[expose] def completeDevABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT
    | .bvar i => .bvar i
    | .node op kids => completeDevHead E U op kids (completeDevKids E U kids)

  @[expose] def completeDevKids (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks
    | _, .nil => .nil
    | _, .cons k body rest => .cons k (completeDevABT E U body) (completeDevKids E U rest)
end

/-- Iterated complete development `cdIterABT E U fuel t`. -/
@[expose] def cdIterABT (E : GlobalEnv) (U : UnfoldSet) : Nat → ABT → ABT
  | 0, t => t
  | fuel + 1, t => cdIterABT E U fuel (completeDevABT E U t)

/-! ### Non-Redex Inversion Lemmas on `ParRedABT` -/

private theorem parRedKids_nil_inv {E : GlobalEnv} {U : UnfoldSet} {k₂ : ScopedKids []}
    (h : ParRedKids E U .nil k₂) : k₂ = .nil := by
  cases h; rfl

private theorem parRedKids_cons_inv {E : GlobalEnv} {U : UnfoldSet} {k : Nat} {ks : List Nat}
    {b₁ : ABT} {r₁ : ScopedKids ks} {k₂ : ScopedKids (k :: ks)}
    (h : ParRedKids E U (.cons k b₁ r₁) k₂) :
    ∃ b₂ r₂, k₂ = .cons k b₂ r₂ ∧ ParRedABT E U b₁ b₂ ∧ ParRedKids E U r₁ r₂ := by
  cases h with
  | cons _ hb hr => exact ⟨_, _, rfl, hb, hr⟩

private theorem parRed_scope1_inv {E : GlobalEnv} {U : UnfoldSet} {B t : ABT}
    (h : ParRedABT E U (mkScope1 B) t) :
    ∃ B', t = mkScope1 B' ∧ ParRedABT E U B B' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨B', r1, rfl, hB, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨B', rfl, hB⟩

private theorem parRed_data0_inv {E : GlobalEnv} {U : UnfoldSet} {d : Nat} {t : ABT}
    (h : ParRedABT E U (.node (.Data d 0) .nil) t) :
    t = .node (.Data d 0) .nil := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

private theorem parRed_lam_inv {E : GlobalEnv} {U : UnfoldSet} {q : FIPGrade} {A body t : ABT}
    (h : ParRedABT E U (mkLam q A body) t) :
    ∃ A' body', t = mkLam q A' body' ∧ ParRedABT E U A A' ∧ ParRedABT E U body body' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨tg', r1, rfl, htg, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨A', r2, rfl, hA, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨body', r3, rfl, hB, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    rw [parRed_data0_inv htg]
    exact ⟨A', body', rfl, hA, hB⟩

private theorem parRed_coLam_inv {E : GlobalEnv} {U : UnfoldSet} {q : FIPGrade} {A body t : ABT}
    (h : ParRedABT E U (mkCoLam q A body) t) :
    ∃ A' body', t = mkCoLam q A' body' ∧ ParRedABT E U A A' ∧ ParRedABT E U body body' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨tg', r1, rfl, htg, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨A', r2, rfl, hA, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨body', r3, rfl, hB, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    rw [parRed_data0_inv htg]
    exact ⟨A', body', rfl, hA, hB⟩

private theorem parRed_upM0K_inv {E : GlobalEnv} {U : UnfoldSet} {P t : ABT}
    (h : ParRedABT E U (mkShift .upM0K P) t) :
    ∃ P', t = mkShift .upM0K P' ∧ ParRedABT E U P P' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨P', r1, rfl, hP, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨P', rfl, hP⟩

private theorem parRed_upM0L_inv {E : GlobalEnv} {U : UnfoldSet} {s t : ABT}
    (h : ParRedABT E U (mkShift .upM0L s) t) :
    ∃ s', t = mkShift .upM0L s' ∧ ParRedABT E U s s' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨s', r1, rfl, hs, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨s', rfl, hs⟩

private theorem parRed_ipair_raw_inv {E : GlobalEnv} {U : UnfoldSet} {T w p t : ABT}
    (h : ParRedABT E U (.node (.Isect .ipair) (.cons 0 T (.cons 0 (.node (.Isect .ipair) (.cons 0 w (.cons 0 p .nil))) .nil))) t) :
    ∃ T' w' p',
      t = .node (.Isect .ipair) (.cons 0 T' (.cons 0 (.node (.Isect .ipair) (.cons 0 w' (.cons 0 p' .nil))) .nil)) ∧
      ParRedABT E U T T' ∧ ParRedABT E U w w' ∧ ParRedABT E U p p' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨T', r1, rfl, hT, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨in', r2, rfl, hin, hr2⟩ := parRedKids_cons_inv hr1
    cases parRedKids_nil_inv hr2
    cases hin with
    | congNode _ hkIn =>
      obtain ⟨w', s1, rfl, hw, hs1⟩ := parRedKids_cons_inv hkIn
      obtain ⟨p', s2, rfl, hp, hs2⟩ := parRedKids_cons_inv hs1
      cases parRedKids_nil_inv hs2
      exact ⟨T', w', p', rfl, hT, hw, hp⟩

private theorem parRed_con0_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {t : ABT}
    (h : ParRedABT E U (.node (.Con tag 0) .nil) t) :
    t = .node (.Con tag 0) .nil := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

private theorem parRed_refl_inv {E : GlobalEnv} {U : UnfoldSet} {A u t : ABT}
    (h : ParRedABT E U (mkRefl A u) t) :
    ∃ A' u', t = mkRefl A' u' ∧ ParRedABT E U A A' ∧ ParRedABT E U u u' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨u', r2, rfl, hu, hr2⟩ := parRedKids_cons_inv hr1
    cases parRedKids_nil_inv hr2
    exact ⟨A', u', rfl, hA, hu⟩

private theorem parRed_con3_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {A B a t : ABT}
    (h : ParRedABT E U (.node (.Con tag 3) (.cons 0 A (.cons 0 B (.cons 0 a .nil)))) t) :
    ∃ A' B' a', t = .node (.Con tag 3) (.cons 0 A' (.cons 0 B' (.cons 0 a' .nil))) ∧
      ParRedABT E U A A' ∧ ParRedABT E U B B' ∧ ParRedABT E U a a' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨B', r2, rfl, hB, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨a', r3, rfl, ha, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    exact ⟨A', B', a', rfl, hA, hB, ha⟩

private theorem parRed_pair_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {A B a b t : ABT}
    (h : ParRedABT E U (.node (.Con tag 4) (.cons 0 A (.cons 0 (mkScope1 B) (.cons 0 a (.cons 0 b .nil))))) t) :
    ∃ A' B' a' b',
      t = .node (.Con tag 4) (.cons 0 A' (.cons 0 (mkScope1 B') (.cons 0 a' (.cons 0 b' .nil)))) ∧
      ParRedABT E U A A' ∧ ParRedABT E U B B' ∧ ParRedABT E U a a' ∧ ParRedABT E U b b' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨sc', r2, rfl, hsc, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨a', r3, rfl, ha, hr3⟩ := parRedKids_cons_inv hr2
    obtain ⟨b', r4, rfl, hb, hr4⟩ := parRedKids_cons_inv hr3
    cases parRedKids_nil_inv hr4
    obtain ⟨B', rfl, hB⟩ := parRed_scope1_inv hsc
    exact ⟨A', B', a', b', rfl, hA, hB, ha, hb⟩

private theorem parRed_primLit_inv {E : GlobalEnv} {U : UnfoldSet} {w : UInt64} {t : ABT}
    (h : ParRedABT E U (mkPrimLit w) t) : t = mkPrimLit w := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

end Aurora.Core.DependentTyping

end
