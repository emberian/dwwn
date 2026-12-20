module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Meta.Stage
public import Aurora.Meta.ContextualFold

/-!
# `Aurora.Meta.HigherOrderNbe` — Wood/Kovács 2LTT LNL NbE, `Poly_D` Compiler, & `.linExact` Effect Staging

Grounded directly in Wood (TYPES 2025, *NbE for LNL via Adjoint Meta-modalities*) and Kovács
(ICFP 2024, *Closure-Free Functional Programming in a Two-Level Type Theory*), extending
`Aurora.Meta.Stage` with zero duplicate AST twins (reusing `Stage.AffForm`, `Stage.QuadTerm`,
`Stage.QuadAffForm`, `Stage.QuadCellSpill`, and `Stage.QuadStagedSlab` directly):

1. **Wood (TYPES 2025) LNL Adjoint Meta-Modalities & Separated Environments**:
   - Meta-modalities `WoodMetaF` / `WoodMetaG` (Def. 1) with $\Delta = []$ closure lock;
   - Functional intuitionistic environments `IntEnv` (`Θ =⇒_I Λ`, Def. 3, and `PhiLift` / `2I`
     world weakening) vs inductive linear environments `LinEnv` (`Γ =⇒_L Δ` over `SplitCtx`, Def. 4);
   - Adjoint conversion (`wood_lemma5_G_to_F`) and environment weakening/closure lock
     (`wood_lemma6_unused`, `wood_closure_lock_rejects_linExact`).

2. **Open Multi-Sorted `(Φ ; Δ)` `Poly_D` Compilation to `Aurora.Core.Syntax.Term`**:
   - Compiles `QuadHubSlab` / `QuadHubSlab3` directly into genuine `Aurora.Core.Syntax.Term`,
     pruning zero-coefficient gates during reification;
   - Proves `reifyQuadSlabToCoreTerm_eval_sound`, `reifyQuadSlabToCoreTerm_cells_eq`, and
     `reifyQuadSlabToCoreTerm_maxDegree_le_two`.

3. **Zero-`.omega`, `.linExact`-Threaded Effect Staging with Kovács §3.5 Join-Point Mux (`CmdSem`)**:
   - Threads a genuine non-droppable, non-duplicable `.linExact` lease/journal token alongside
     `.lin` single-use register/memory reads (physically erased to `.zero` after consumption);
   - Uses `.letPhi` join-point binding on `emitCmdMuxZero64` (Kovács 2024 §3.5 `MonadJoin`) so
     `k` muxes have strictly $O(k)$ linear code size and **`countBlindedCommits = 1`** (zero $2^k$
     branch duplication!).

4. **Unified Higher-Order Mode-`M_s` 2LTT NbE (`HoMTy`, `HoMTerm`, `evalHoM_rel`, `stageHoMCmd_sound`)**:
   - Supports `mUnit`, `mBool`, `mNat`, `mWord64`, `mRing`, polymorphic `mRingDict`, `mProd`,
     sums `mSum` + `caseSum`, higher-order functions `mArr`, Kovács `HoGenM` / `HoStateGenM` /
     `HoStateT` / `HoWriterT` / `HoReaderT` / `HoContT`, open-`Φ` `code t`, Kovács §3.2 let-insertion
     (`codeLetHub3`), AND deep `.codeCmd` statement combinators — ALL proved ONCE in `evalHoM_rel`!

5. **Flagship `(t1)` — Higher-Order `M_s`-Staged `GF(2^192)` Karatsuba (`3` Cells) vs Schoolbook (`9` Cells)**:
   - BOTH `gf192PolyDTerm` (`3` cells, `maxDegree = 2`) and `gf192Aff1Term` (`9` cells, `maxDegree = 2`)
     are compiled end-to-end by `stageHoM3ToCoreTerm` from deep `HoMTerm`s (`karatsubaExt3HoM` and
     `schoolbookExt3HoM`), proving `karatsuba_polyD_gf192_committedCells_eq_three`,
     `karatsuba_polyD_gf192_maxDegree_eq_two`, `schoolbook_aff1_gf192_committedCells_eq_nine`,
     `karatsuba_polyD_gf192_evalSem_eq_mul`, and `schoolbook_aff1_gf192_evalSem_eq_mul`!
-/

public section

-- Use direct eliminators, avoiding the dependency of sparse dispatch on Nat.land.
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Meta.Stage
open Aurora.Meta.ContextualDeLaM

/-! ## 1. Wood (TYPES 2025) LNL Adjoint Meta-Modalities (`F`/`G`) & Separated `IntEnv` / `LinEnv` -/

/-- Wood (Def. 1) permits promotion only when every slot is intuitionistic.
An erased slot carries no variable to project and uniqueness is not shareability. -/
structure WoodMetaF {Sig : AlgSig} (T : IntCtx Sig → Type) (Δ : LinCtx Sig) : Type where
  hPure : ∀ e ∈ Δ, e.grade = .omega ∧ e.ty.mustBeExact = false
  val   : T (Δ.map fun e => (e.ty, e.sec))

/-- Wood (TYPES 2025, Def. 1) right-adjoint meta-modality `G : LFam → IFam`: enforces the LNL
closure lock $\Delta = []$ when suspending linear/effectful code into intuitionistic Mode `M_s`. -/
structure WoodMetaG {Sig : AlgSig} (T : LinCtx Sig → Type) (Φ : IntCtx Sig) : Type where
  locked : T []

/-- Wood (TYPES 2025, Def. 3) functional intuitionistic environment `Θ =⇒_I Λ`. -/
abbrev IntEnv {Sig : AlgSig}
    (ValI : IntCtx Sig → Ty Sig → SecrecyLabel → Type)
    (Θ Λ : IntCtx Sig) : Type :=
  ∀ {ty : Ty Sig} {sec : SecrecyLabel}, PhiVar Λ ty sec → ValI Θ ty sec

/-- Wood (TYPES 2025, Def. 3 & `2I`) intuitionistic variable renaming / world weakening `Φ ⊆ Φ'`. -/
abbrev PhiLift {Sig : AlgSig} (Φ Φ' : IntCtx Sig) : Type :=
  IntEnv (fun Ψ ty sec => PhiVar Ψ ty sec) Φ' Φ

/-- Copying an intuitionistic environment `IntEnv` is unrestricted (structural contraction). -/
@[expose] def intEnvDup {Sig : AlgSig}
    {ValI : IntCtx Sig → Ty Sig → SecrecyLabel → Type} {Θ Λ : IntCtx Sig}
    (ρ : IntEnv ValI Θ Λ) : IntEnv ValI Θ Λ × IntEnv ValI Θ Λ :=
  (ρ, ρ)

/-- Wood (TYPES 2025, Def. 4) inductive linear environment `Γ =⇒_L Δ` over `SplitCtx` (`∗`). -/
inductive LinEnv {Sig : AlgSig}
    (ValL : LinCtx Sig → BindEntry Sig → Type) :
    LinCtx Sig → LinCtx Sig → Type where
  | nil {Γ : LinCtx Sig} (u : UnusedCtx Γ) : LinEnv ValL Γ []
  | cons {Γ₁ Γ₂ Γ : LinCtx Sig} {e : BindEntry Sig} {Δ : LinCtx Sig}
      (sp : SplitCtx Γ₁ Γ₂ Γ) (rest : LinEnv ValL Γ₁ Δ) (v : ValL Γ₂ e) :
      LinEnv ValL Γ (e :: Δ)

/-- Wood (TYPES 2025, Lemma 5): adjoint conversion from `G`-thunked linear family into `F`-guarded
purely intuitionistic linear context (valid at $\Delta = []$ with `UnusedCtx`). -/
@[expose] def wood_lemma5_G_to_F {Sig : AlgSig}
    {T : LinCtx Sig → Type} {Φ : IntCtx Sig}
    (gVal : WoodMetaG T Φ) : @WoodMetaF Sig (fun _ => T []) [] :=
  ⟨(fun _ h => nomatch h), gVal.locked⟩

/-- Wood (TYPES 2025, Lemma 6 — weakening half): if `LinEnv ValL Γ Δ` maps into an all-erased `Δ`
and `ValL` on every `SubFIP .zero e.grade` entry carries `UnusedCtx`, then `Γ` itself satisfies
`UnusedCtx Γ` (zero live linear/unique obligations escape). -/
@[expose] def wood_lemma6_unused {Sig : AlgSig}
    {ValL : LinCtx Sig → BindEntry Sig → Type}
    (hDropVal : ∀ {Γ' : LinCtx Sig} {e : BindEntry Sig},
      FIPGrade.SubFIP .zero e.grade → ValL Γ' e → UnusedCtx Γ') :
    {Γ Δ : LinCtx Sig} → LinEnv ValL Γ Δ → UnusedCtx Δ → UnusedCtx Γ
  | _, [], .nil u, .nil => u
  | _, _ :: _, .cons sp rest v, .cons hZ uRest =>
    splitCtx_unused_of_both sp (wood_lemma6_unused hDropVal rest uRest) (hDropVal hZ v)

/-- **Wood Closure-Lock Rejection of `.linExact` (`wood_closure_lock_rejects_linExact`):**
A live `.linExact` lease/journal token in `Δ` cannot inhabit `WoodMetaF`, statically enforcing
Wood's LNL closure lock so exclusive linear tokens never leak across shared closures. -/
theorem wood_closure_lock_rejects_linExact {Sig : AlgSig}
    (T : IntCtx Sig → Type) (ty : Ty Sig) (sec : SecrecyLabel)
    (w : WoodMetaF T [⟨ty, .linExact, sec⟩]) : False :=
  nomatch (w.hPure _ List.mem_cons_self).1

theorem wood_closure_lock_rejects_uniq {Sig : AlgSig}
    (T : IntCtx Sig → Type) (ty : Ty Sig) (sec : SecrecyLabel) (Γ Δ : LinCtx Sig)
    (w : WoodMetaF T (Γ ++ ⟨ty, .uniq, sec⟩ :: Δ)) : False := by
  have h := w.hPure ⟨ty, .uniq, sec⟩ (List.mem_append_right Γ List.mem_cons_self)
  cases h.1

theorem wood_closure_lock_rejects_ticket {Sig : AlgSig}
    (T : IntCtx Sig → Type) (a b : Ty Sig) (sec : SecrecyLabel) (Γ Δ : LinCtx Sig)
    (w : WoodMetaF T (Γ ++ ⟨.coCut a b, .omega, sec⟩ :: Δ)) : False := by
  have h := w.hPure ⟨.coCut a b, .omega, sec⟩ (List.mem_append_right Γ List.mem_cons_self)
  cases h.2

/-! ## 2. Open Multi-Sorted `Φ` Indexing, Secrecy-Polymorphic `Δ` Hubs, & `QuadAffForm` Extensions -/

/-- Extract the slot valuation for regime `r` at index `idx` from any multi-sorted open `PhiEnv Φ`
whose secrecy flows to `sec` (`sEntry.le sec = true`). Non-matching slots evaluate to `C.zero`. -/
@[expose] def phiSlotVal {Sig : AlgSig} (r : Sig.Regime) (sec : SecrecyLabel) :
    {Φ : List (Ty Sig × SecrecyLabel)} → PhiEnv Φ → Nat → Sig.Carrier r
  | [], .nil, _ => (Sig.ring r).zero
  | _ :: _, .cons _ rest, idx + 1 => phiSlotVal r sec rest idx
  | (ty, sEntry) :: _, .cons val _, 0 =>
    match ty, val with
    | .alg r', v =>
      if sEntry.le sec then
        match Sig.decEqRegime r' r with
        | isTrue h => h ▸ v
        | isFalse _ => (Sig.ring r).zero
      else
        (Sig.ring r).zero
    | _, _ => (Sig.ring r).zero

/-- Look up the `idx`-th open `Φ` variable as a typed `PhiVar Φ (.alg r) sec`, or `none` if the
slot has a different sort, different regime, higher secrecy, or is out of range. -/
@[expose] def nthPhiAlgVar (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (Φ : List (Ty Sig × SecrecyLabel)) → Nat → Option (PhiVar Φ (.alg r) sec)
  | [], _ => none
  | _ :: rest, idx + 1 => (nthPhiAlgVar Sig r sec rest idx).map PhiVar.there
  | (ty, sEntry) :: _, 0 =>
    match ty with
    | .alg r' =>
      if hSec : sEntry.le sec = true then
        match Sig.decEqRegime r' r with
        | isTrue h => some (h ▸ PhiVar.here hSec)
        | isFalse _ => none
      else
        none
    | _ => none

/-- De Bruijn position of a `PhiVar` inside `Φ`. -/
@[expose] def phiVarIdx {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} : PhiVar Φ ty sec → Nat
  | .here _ => 0
  | .there v => phiVarIdx v + 1

private theorem phiVarIdx_lt {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} : (v : PhiVar Φ ty sec) → phiVarIdx v < Φ.length
  | .here _ => Nat.zero_lt_succ _
  | .there v => Nat.succ_lt_succ (phiVarIdx_lt v)

private theorem phiSlotVal_of_phiVar {Sig : AlgSig} (r : Sig.Regime) (sec : SecrecyLabel) :
    {Φ : List (Ty Sig × SecrecyLabel)} → (φ : PhiEnv Φ) → (v : PhiVar Φ (.alg r) sec) →
    phiSlotVal r sec φ (phiVarIdx v) = lookupPhi φ v
  | (.alg r, sEntry) :: _, .cons val _, .here hSec => by
    simp only [phiVarIdx, phiSlotVal, hSec, ↓reduceIte, lookupPhi]
    cases hDec : Sig.decEqRegime r r with
    | isFalse hNe => exact absurd rfl hNe
    | isTrue hEq => rfl
  | _ :: _, .cons _ rest, .there v => phiSlotVal_of_phiVar r sec rest v

private theorem lookupPhi_nthPhiAlgVar_spec {Sig : AlgSig} (r : Sig.Regime) (sec : SecrecyLabel) :
    {Φ : List (Ty Sig × SecrecyLabel)} → (φ : PhiEnv Φ) → (idx : Nat) →
    match nthPhiAlgVar Sig r sec Φ idx with
    | some v => lookupPhi φ v = phiSlotVal r sec φ idx
    | none   => phiSlotVal r sec φ idx = (Sig.ring r).zero
  | [], .nil, _ => rfl
  | (ty, sEntry) :: _, .cons val _, 0 => by
    cases ty with
    | alg r' =>
      unfold nthPhiAlgVar phiSlotVal
      by_cases hSec : sEntry.le sec = true
      · simp only [hSec, ↓reduceDIte, ↓reduceIte]
        cases hDec : Sig.decEqRegime r' r with
        | isFalse _ => rfl
        | isTrue hEq =>
          subst hEq
          rfl
      · simp only [hSec, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    | unit | bool | word _ | addr | cap | prod _ _ | sum _ _ | downPos _ | upNeg _ | sharedNeed _ | coCut _ _ =>
      rfl
  | _ :: _, .cons _ rest, idx + 1 => by
    have ih := lookupPhi_nthPhiAlgVar_spec r sec rest idx
    simp only [nthPhiAlgVar, phiSlotVal]
    cases hSub : nthPhiAlgVar Sig r sec _ idx with
    | none =>
      rw [hSub] at ih
      exact ih
    | some v =>
      rw [hSub] at ih
      simpa [Option.map, lookupPhi] using ih

/-- Substructural `Δ` context holding `k` committed `.downPos (.alg r)` hub cells at secrecy `sec`. -/
@[expose] def mkCellDeltaCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    Nat → List (BindEntry Sig)
  | 0 => []
  | k + 1 => ⟨.downPos (.alg r), .omega, sec⟩ :: mkCellDeltaCtxSec Sig r sec k

@[expose] def omegaUnusedCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) → UnusedCtx (mkCellDeltaCtxSec Sig r sec k)
  | 0 => .nil
  | k + 1 => .cons rfl (omegaUnusedCtxSec Sig r sec k)

@[expose] def omegaSplitCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) →
    SplitCtx (mkCellDeltaCtxSec Sig r sec k)
             (mkCellDeltaCtxSec Sig r sec k)
             (mkCellDeltaCtxSec Sig r sec k)
  | 0 => .nil
  | k + 1 => .cons (by decide) (by decide) (omegaSplitCtxSec Sig r sec k)

@[expose] def nthCellDeltaVarSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k offset : Nat) → Option (DeltaVar (mkCellDeltaCtxSec Sig r sec k) (.downPos (.alg r)) sec)
  | 0, _ => none
  | k + 1, 0 => some (.here rfl (SecrecyLabel.le_refl sec) (omegaUnusedCtxSec Sig r sec k))
  | k + 1, o + 1 => (nthCellDeltaVarSec Sig r sec k o).map (DeltaVar.there rfl)

@[expose] def buildCellDeltaEnvSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel)
    (env : Nat → Sig.Carrier r) (n pIn : Nat) :
    (k : Nat) → DeltaEnv (mkCellDeltaCtxSec Sig r sec k)
  | 0 => .nil
  | k + 1 =>
    .cons (mkEntryVal (ty := .downPos (.alg r)) (sec := sec) .omega
      { val := env (n + k), phase := pIn })
      (buildCellDeltaEnvSec Sig r sec env n pIn k)

private theorem splitDeltaEnv_omegaSplitCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) → (δ : DeltaEnv (mkCellDeltaCtxSec Sig r sec k)) →
    splitDeltaEnv (omegaSplitCtxSec Sig r sec k) δ = (δ, δ)
  | 0, .nil => rfl
  | k + 1, .cons v rest => by
    have ih := splitDeltaEnv_omegaSplitCtxSec Sig r sec k rest
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .downPos (.alg r))
         (g₁ := .omega) (g₂ := .omega) (g := .omega) (sec := sec) (by decide) (by decide) v
       let (e₁, e₂) := splitDeltaEnv (omegaSplitCtxSec Sig r sec k) rest
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) = (DeltaEnv.cons v rest, DeltaEnv.cons v rest)
    rw [ih]
    rfl

private theorem lookupDelta_nthCellDeltaVarSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel)
    (env : Nat → Sig.Carrier r) (n pIn : Nat) :
    (k offset : Nat) → (hLt : offset < k) →
    ∃ v : DeltaVar (mkCellDeltaCtxSec Sig r sec k) (.downPos (.alg r)) sec,
      nthCellDeltaVarSec Sig r sec k offset = some v ∧
      (lookupDelta (buildCellDeltaEnvSec Sig r sec env n pIn k) v).val = env (n + (k - 1 - offset))
  | 0, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    refine ⟨.here rfl (SecrecyLabel.le_refl sec) (omegaUnusedCtxSec Sig r sec k), rfl, ?_⟩
    have hK : k + 1 - 1 - 0 = k := by omega
    rw [hK]
    rfl
  | k + 1, o + 1, hLt => by
    obtain ⟨vSub, hSome, hVal⟩ :=
      lookupDelta_nthCellDeltaVarSec Sig r sec env n pIn k o (Nat.lt_of_succ_lt_succ hLt)
    refine ⟨.there rfl vSub, ?_, ?_⟩
    · simp only [nthCellDeltaVarSec, hSome]; rfl
    · change (lookupDelta (buildCellDeltaEnvSec Sig r sec env n pIn k) vSub).val =
        env (n + ((k + 1) - 1 - (o + 1)))
      rw [hVal]
      have hIdx : k - 1 - o = (k + 1) - 1 - (o + 1) := by omega
      rw [hIdx]

private theorem buildCellDeltaEnvSec_agree (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel)
    (env₁ env₂ : Nat → Sig.Carrier r) (n pIn : Nat) :
    (k : Nat) → (∀ i < n + k, env₁ i = env₂ i) →
    buildCellDeltaEnvSec Sig r sec env₁ n pIn k = buildCellDeltaEnvSec Sig r sec env₂ n pIn k
  | 0, _ => rfl
  | k + 1, hAg => by
    simp only [buildCellDeltaEnvSec]
    have hTop : env₁ (n + k) = env₂ (n + k) := hAg (n + k) (by omega)
    have hRec := buildCellDeltaEnvSec_agree Sig r sec env₁ env₂ n pIn k (fun i hi => hAg i (by omega))
    rw [hTop, hRec]

/-- Negation on `Stage.QuadAffForm` (`0` committed cells). -/
@[expose] def quadAffNeg {R : Type} (C : CommRingModel R) {m : Nat}
    (q : QuadAffForm R m) : QuadAffForm R m :=
  { affPart   := AffForm.neg C q.affPart
    quadTerms := q.quadTerms.map fun t => { t with coeff := C.neg t.coeff } }

/-- Subtraction on `Stage.QuadAffForm` (`0` committed cells). -/
@[expose] def quadAffSub {R : Type} (C : CommRingModel R) {m : Nat}
    (a b : QuadAffForm R m) : QuadAffForm R m :=
  QuadAffForm.add C a (quadAffNeg C b)

private theorem ring_mul_neg_left {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  have h0 : C.add (C.mul (C.neg a) b) (C.mul a b) = C.zero := by
    rw [← C.right_distrib, C.add_left_neg, C.zero_mul]
  have h1 := congrArg (fun z => C.add z (C.neg (C.mul a b))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1

private theorem ring_neg_add_distrib {R : Type} (C : CommRingModel R) (a b : R) :
    C.add (C.neg a) (C.neg b) = C.neg (C.add a b) := by
  have h0 : C.add (C.add (C.neg a) (C.neg b)) (C.add a b) = C.zero := by
    rw [C.add_four_interchange (C.neg a) a (C.neg b) b, C.add_left_neg, C.add_left_neg, C.zero_add]
  have h1 := congrArg (fun z => C.add z (C.neg (C.add a b))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1

private theorem evalQuad_neg {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (xs : List (QuadTerm R)) →
    QuadAffForm.evalQuad C env (xs.map fun t => { t with coeff := C.neg t.coeff }) =
      C.neg (QuadAffForm.evalQuad C env xs)
  | [] => by simp [QuadAffForm.evalQuad, C.neg_zero]
  | t :: rest => by
    simp only [List.map, QuadAffForm.evalQuad, ring_mul_neg_left C,
      evalQuad_neg C env rest, ring_neg_add_distrib C]

theorem quadAffNeg_eval {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (q : QuadAffForm R m) :
    QuadAffForm.eval C env (quadAffNeg C q) = C.neg (QuadAffForm.eval C env q) := by
  simp only [QuadAffForm.eval, quadAffNeg, AffForm.eval_neg, evalQuad_neg, ring_neg_add_distrib C]

theorem quadAffSub_eval {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a b : QuadAffForm R m) :
    QuadAffForm.eval C env (quadAffSub C a b) =
      C.add (QuadAffForm.eval C env a) (C.neg (QuadAffForm.eval C env b)) := by
  simp only [quadAffSub, QuadAffForm.eval_add, quadAffNeg_eval]

/-! ## 3. Direct Compilation of `Stage.QuadAffForm` & `Stage.QuadCellSpill` into `Syntax.Term` -/

/-- Reify a single atom index `idx` into an `Expr` of algebraic degree $\le 1$:
indices `< Φ.length` read open inputs in `Φ`; indices `≥ Φ.length` read committed `.downPos` hubs in `Δ`. -/
@[expose] def reifyAtomToCoreExpr (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (k idx : Nat) :
    Expr Sig Φ (mkCellDeltaCtxSec Sig r sec k) (.alg r) sec :=
  if idx < Φ.length then
    match nthPhiAlgVar Sig r sec Φ idx with
    | none => .litAlg r (Sig.ring r).zero (omegaUnusedCtxSec Sig r sec k)
    | some v => .phiVar v (omegaUnusedCtxSec Sig r sec k)
  else
    match nthCellDeltaVarSec Sig r sec k ((Φ.length + k - 1) - idx) with
    | none => .litAlg r (Sig.ring r).zero (omegaUnusedCtxSec Sig r sec k)
    | some v => .readCommitted (.deltaVar v)

/-- Reify `AffForm.coeffs` over an arbitrary multi-sorted open `Φ` and `k` committed `Δ` hubs,
pruning zero-coefficient entries so emitted `Syntax.Expr`s contain zero dead gates. -/
@[expose] def reifyAffLinearOpen (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (k : Nat) :
    Nat → List (Sig.Carrier r) → Expr Sig Φ (mkCellDeltaCtxSec Sig r sec k) (.alg r) sec
  | _, [] => .litAlg r (Sig.ring r).zero (omegaUnusedCtxSec Sig r sec k)
  | idx, c :: cs =>
    let tailE := reifyAffLinearOpen Sig r Φ sec k (idx + 1) cs
    match Sig.decEqCarrier r c (Sig.ring r).zero with
    | isTrue _ => tailE
    | isFalse _ =>
      let atomE := reifyAtomToCoreExpr Sig r Φ sec k idx
      .algBin .add (omegaSplitCtxSec Sig r sec k) (.algScale c atomE) tailE

/-- Reify a `Stage.AffForm` into a degree-$\le 1$ `Syntax.Expr` over `(Φ ; mkCellDeltaCtxSec)`. -/
@[expose] def reifyAffOpenToCoreExpr (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (k : Nat) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) :
    Expr Sig Φ (mkCellDeltaCtxSec Sig r sec k) (.alg r) sec :=
  match Sig.decEqCarrier r a.constTerm (Sig.ring r).zero with
  | isTrue _ => reifyAffLinearOpen Sig r Φ sec k 0 a.coeffs
  | isFalse _ =>
    .algBin .add (omegaSplitCtxSec Sig r sec k)
      (.litAlg r a.constTerm (omegaUnusedCtxSec Sig r sec k))
      (reifyAffLinearOpen Sig r Φ sec k 0 a.coeffs)

/-- Reify a list of `Stage.QuadTerm`s into a degree-$\le 2$ `Syntax.Expr` sum of scaled atom products,
pruning zero-coefficient monomials. -/
@[expose] def reifyQuadTermsOpen (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (k : Nat) :
    List (QuadTerm (Sig.Carrier r)) → Expr Sig Φ (mkCellDeltaCtxSec Sig r sec k) (.alg r) sec
  | [] => .litAlg r (Sig.ring r).zero (omegaUnusedCtxSec Sig r sec k)
  | t :: rest =>
    let tailE := reifyQuadTermsOpen Sig r Φ sec k rest
    match Sig.decEqCarrier r t.coeff (Sig.ring r).zero with
    | isTrue _ => tailE
    | isFalse _ =>
      let lhsE := reifyAtomToCoreExpr Sig r Φ sec k t.idxL
      let rhsE := reifyAtomToCoreExpr Sig r Φ sec k t.idxR
      let termE := .algScale t.coeff (.algBin .mul (omegaSplitCtxSec Sig r sec k) lhsE rhsE)
      .algBin .add (omegaSplitCtxSec Sig r sec k) termE tailE

/-- Reify any `Stage.QuadAffForm` into a degree-$\le 2$ `Syntax.Expr` over `(Φ ; mkCellDeltaCtxSec)`. -/
@[expose] def reifyQuadToCoreExpr (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (k : Nat) {m : Nat}
    (q : QuadAffForm (Sig.Carrier r) m) :
    Expr Sig Φ (mkCellDeltaCtxSec Sig r sec k) (.alg r) sec :=
  .algBin .add (omegaSplitCtxSec Sig r sec k)
    (reifyAffOpenToCoreExpr Sig r Φ sec k q.affPart)
    (reifyQuadTermsOpen Sig r Φ sec k q.quadTerms)

private theorem phiVarDeg_replicate_le_one {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (m : Nat) → (v : PhiVar Φ ty sec) → phiVarDeg (List.replicate m 1) v ≤ 1
  | _, _, _, 0, .here _ => Nat.le_refl 1
  | _, _, _, _ + 1, .here _ => Nat.le_refl 1
  | _, _, _, 0, .there _ => Nat.le_refl 1
  | _, _, _, m + 1, .there v => phiVarDeg_replicate_le_one m v

private theorem exprDegreeEnv_reifyAtom_le_one (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (mPhi mDelta k idx : Nat) :
    exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
      (reifyAtomToCoreExpr Sig r Φ sec k idx) ≤ 1 := by
  unfold reifyAtomToCoreExpr
  split
  · cases nthPhiAlgVar Sig r sec Φ idx with
    | none => exact Nat.zero_le 1
    | some v => exact phiVarDeg_replicate_le_one mPhi v
  · cases nthCellDeltaVarSec Sig r sec k ((Φ.length + k - 1) - idx) with
    | none => exact Nat.zero_le 1
    | some _ => exact Nat.le_refl 1

private theorem exprDegreeEnv_reifyAffLinear_le_one (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (mPhi mDelta k : Nat) :
    (idx : Nat) → (cs : List (Sig.Carrier r)) →
    exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
      (reifyAffLinearOpen Sig r Φ sec k idx cs) ≤ 1
  | _, [] => Nat.zero_le 1
  | idx, c :: cs => by
    unfold reifyAffLinearOpen
    cases Sig.decEqCarrier r c (Sig.ring r).zero with
    | isTrue _ => exact exprDegreeEnv_reifyAffLinear_le_one Sig r Φ sec mPhi mDelta k (idx + 1) cs
    | isFalse _ =>
      simp only [exprDegreeEnv]
      exact Nat.max_le.mpr
        ⟨exprDegreeEnv_reifyAtom_le_one Sig r Φ sec mPhi mDelta k idx,
         exprDegreeEnv_reifyAffLinear_le_one Sig r Φ sec mPhi mDelta k (idx + 1) cs⟩

private theorem exprDegreeEnv_reifyAffOpen_le_one (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (mPhi mDelta k : Nat) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) :
    exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
      (reifyAffOpenToCoreExpr Sig r Φ sec k a) ≤ 1 := by
  unfold reifyAffOpenToCoreExpr
  cases Sig.decEqCarrier r a.constTerm (Sig.ring r).zero with
  | isTrue _ => exact exprDegreeEnv_reifyAffLinear_le_one Sig r Φ sec mPhi mDelta k 0 a.coeffs
  | isFalse _ =>
    simp only [exprDegreeEnv]
    exact Nat.max_le.mpr ⟨Nat.zero_le 1, exprDegreeEnv_reifyAffLinear_le_one Sig r Φ sec mPhi mDelta k 0 a.coeffs⟩

private theorem exprDegreeEnv_reifyQuadTerms_le_two (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (mPhi mDelta k : Nat) :
    (ts : List (QuadTerm (Sig.Carrier r))) →
    exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
      (reifyQuadTermsOpen Sig r Φ sec k ts) ≤ 2
  | [] => Nat.zero_le 2
  | t :: rest => by
    unfold reifyQuadTermsOpen
    cases Sig.decEqCarrier r t.coeff (Sig.ring r).zero with
    | isTrue _ => exact exprDegreeEnv_reifyQuadTerms_le_two Sig r Φ sec mPhi mDelta k rest
    | isFalse _ =>
      simp only [exprDegreeEnv]
      have hL := exprDegreeEnv_reifyAtom_le_one Sig r Φ sec mPhi mDelta k t.idxL
      have hR := exprDegreeEnv_reifyAtom_le_one Sig r Φ sec mPhi mDelta k t.idxR
      have hProd : exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
          (reifyAtomToCoreExpr Sig r Φ sec k t.idxL) +
        exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
          (reifyAtomToCoreExpr Sig r Φ sec k t.idxR) ≤ 2 := by omega
      exact Nat.max_le.mpr ⟨hProd, exprDegreeEnv_reifyQuadTerms_le_two Sig r Φ sec mPhi mDelta k rest⟩

/-- Every reified `Stage.QuadAffForm` has `exprDegreeEnv ≤ 2` under unit-degree ambient bindings. -/
theorem exprDegreeEnv_reifyQuad_le_two (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (sec : SecrecyLabel) (mPhi mDelta k : Nat) {m : Nat}
    (q : QuadAffForm (Sig.Carrier r) m) :
    exprDegreeEnv (List.replicate mPhi 1) (List.replicate mDelta 1)
      (reifyQuadToCoreExpr Sig r Φ sec k q) ≤ 2 := by
  simp only [reifyQuadToCoreExpr, exprDegreeEnv]
  have hA := exprDegreeEnv_reifyAffOpen_le_one Sig r Φ sec mPhi mDelta k q.affPart
  have hQ := exprDegreeEnv_reifyQuadTerms_le_two Sig r Φ sec mPhi mDelta k q.quadTerms
  exact Nat.max_le.mpr ⟨Nat.le_trans hA (by decide), hQ⟩

/-- Well-scopedness bound for a `Stage.QuadAffForm`: all affine coefficients and quadratic atom
indices lie strictly below `bound`. -/
@[expose] def QuadBoundedBy {R : Type} (bound : Nat) {m : Nat} (q : QuadAffForm R m) : Prop :=
  q.affPart.coeffs.length ≤ bound ∧
  ∀ t ∈ q.quadTerms, t.idxL < bound ∧ t.idxR < bound

/-- Well-scopedness of a sequential list of `Stage.QuadCellSpill`s starting at slot `cur`. -/
@[expose] def QuadSpillsWellScoped {R : Type} : Nat → List (QuadCellSpill R) → Prop
  | cur, [] => cur = cur
  | cur, sp :: rest =>
    sp.slotIdx = cur ∧
    QuadBoundedBy cur sp.body ∧
    QuadSpillsWellScoped (cur + 1) rest

/-- Closed zero-hypothesis witness for `QuadBoundedBy` on a genuine degree-2 `QuadAffForm`. -/
theorem quadBoundedBy_concrete_witness :
    QuadBoundedBy 2
      (QuadAffForm.mulAff GF2_64.ringModel
        (AffForm.var GF2_64.ringModel 2 0)
        (AffForm.var GF2_64.ringModel 2 1)) := by
  refine ⟨by decide, ?_⟩
  intro t ht
  simp only [QuadAffForm.mulAff, AffForm.var, AffForm.basisCoeffs, QuadAffForm.crossQuadTerms,
    QuadAffForm.crossQuadRow, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> decide

/-- Closed zero-hypothesis witness for `QuadSpillsWellScoped` on a non-empty `QuadCellSpill` list. -/
theorem quadSpillsWellScoped_concrete_witness :
    QuadSpillsWellScoped 2
      [ { slotIdx := 2
          tagWord := 0xE300
          body := QuadAffForm.mulAff GF2_64.ringModel
            (AffForm.var GF2_64.ringModel 2 0)
            (AffForm.var GF2_64.ringModel 2 1) } ] :=
  ⟨rfl, quadBoundedBy_concrete_witness, rfl⟩

private theorem quadBoundedBy_mono {R : Type} {b₁ b₂ m : Nat} {q : QuadAffForm R m}
    (h : QuadBoundedBy b₁ q) (hLe : b₁ ≤ b₂) : QuadBoundedBy b₂ q :=
  ⟨Nat.le_trans h.1 hLe, fun t ht =>
    let ⟨hl, hr⟩ := h.2 t ht
    ⟨Nat.lt_of_lt_of_le hl hLe, Nat.lt_of_lt_of_le hr hLe⟩⟩

private theorem quadSpillsWellScoped_append {R : Type} :
    (cur : Nat) → (s₁ s₂ : List (QuadCellSpill R)) →
    QuadSpillsWellScoped cur s₁ →
    QuadSpillsWellScoped (cur + s₁.length) s₂ →
    QuadSpillsWellScoped cur (s₁ ++ s₂)
  | cur, [], s₂, _, h₂ => by simpa using h₂
  | cur, sp :: rest, s₂, h₁, h₂ => by
    obtain ⟨hIdx, hBnd, hRest⟩ := h₁
    refine ⟨hIdx, hBnd, ?_⟩
    apply quadSpillsWellScoped_append (cur + 1) rest s₂ hRest
    have hEq : cur + 1 + rest.length = cur + (sp :: rest).length := by simp; omega
    rwa [hEq]

private theorem execQuadSpills_append {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (s₁ s₂ : List (QuadCellSpill R)) →
    execQuadSpills C env (s₁ ++ s₂) = execQuadSpills C (execQuadSpills C env s₁) s₂
  | [], _ => rfl
  | _ :: rest, s₂ => execQuadSpills_append C _ rest s₂

private theorem reifyAtomToCoreExpr_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (sec : SecrecyLabel) (k pIn idx : Nat)
    (φ : PhiEnv Φ) (env : Nat → Sig.Carrier r)
    (hPhiAg : ∀ i < Φ.length, env i = phiSlotVal r sec φ i)
    (hIdxLt : idx < Φ.length + k) :
    evalExpr φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn k)
      (reifyAtomToCoreExpr Sig r Φ sec k idx) = env idx := by
  unfold reifyAtomToCoreExpr
  by_cases hLtPhi : idx < Φ.length
  · simp only [hLtPhi, ↓reduceIte]
    have hSpec := lookupPhi_nthPhiAlgVar_spec r sec φ idx
    cases hVar : nthPhiAlgVar Sig r sec Φ idx with
    | none =>
      rw [hVar] at hSpec
      simp only [evalExpr]
      rw [hPhiAg idx hLtPhi, hSpec]
    | some v =>
      rw [hVar] at hSpec
      simp only [evalExpr]
      rw [hSpec, ← hPhiAg idx hLtPhi]
  · simp only [hLtPhi, ↓reduceIte]
    have hOffLt : (Φ.length + k - 1) - idx < k := by omega
    obtain ⟨v, hSome, hLook⟩ :=
      lookupDelta_nthCellDeltaVarSec Sig r sec env Φ.length pIn k ((Φ.length + k - 1) - idx) hOffLt
    have hIdxEq : Φ.length + (k - 1 - ((Φ.length + k - 1) - idx)) = idx := by omega
    rw [hIdxEq] at hLook
    simp only [hSome, evalExpr]
    exact hLook

private theorem reifyAffLinearOpen_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (sec : SecrecyLabel) (k pIn : Nat)
    (φ : PhiEnv Φ) (env : Nat → Sig.Carrier r)
    (hPhiAg : ∀ i < Φ.length, env i = phiSlotVal r sec φ i) :
    (cs : List (Sig.Carrier r)) → (idx : Nat) →
    idx + cs.length ≤ Φ.length + k →
    evalExpr φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn k)
      (reifyAffLinearOpen Sig r Φ sec k idx cs) =
      AffForm.evalLinear (Sig.ring r) env idx cs
  | [], _, _ => rfl
  | c :: cs, idx, hBnd => by
    simp only [List.length] at hBnd
    have hIdxLt : idx < Φ.length + k := by omega
    have hTailBnd : (idx + 1) + cs.length ≤ Φ.length + k := by omega
    have hTail := reifyAffLinearOpen_sound Sig r sec k pIn φ env hPhiAg cs (idx + 1) hTailBnd
    unfold reifyAffLinearOpen
    cases hZ : Sig.decEqCarrier r c (Sig.ring r).zero with
    | isTrue hEq =>
      subst hEq
      simp only [AffForm.evalLinear, (Sig.ring r).zero_mul, (Sig.ring r).zero_add]
      exact hTail
    | isFalse _ =>
      simp only [evalExpr, splitDeltaEnv_omegaSplitCtxSec, evalAlgBin,
        reifyAtomToCoreExpr_sound Sig r sec k pIn idx φ env hPhiAg hIdxLt, hTail,
        AffForm.evalLinear]
      rfl

private theorem reifyAffOpenToCoreExpr_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (sec : SecrecyLabel) (k pIn : Nat) {m : Nat}
    (φ : PhiEnv Φ) (env : Nat → Sig.Carrier r)
    (hPhiAg : ∀ i < Φ.length, env i = phiSlotVal r sec φ i)
    (a : AffForm (Sig.Carrier r) m) (hBnd : a.coeffs.length ≤ Φ.length + k) :
    evalExpr φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn k)
      (reifyAffOpenToCoreExpr Sig r Φ sec k a) =
      AffForm.eval (Sig.ring r) env a := by
  have hLin := reifyAffLinearOpen_sound Sig r sec k pIn φ env hPhiAg a.coeffs 0 (by omega)
  unfold reifyAffOpenToCoreExpr
  cases hZ : Sig.decEqCarrier r a.constTerm (Sig.ring r).zero with
  | isTrue hEq =>
    simp only [AffForm.eval, hEq, (Sig.ring r).zero_add]
    exact hLin
  | isFalse _ =>
    simp only [evalExpr, splitDeltaEnv_omegaSplitCtxSec, evalAlgBin, hLin, AffForm.eval]
    rfl

private theorem reifyQuadTermsOpen_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (sec : SecrecyLabel) (k pIn : Nat)
    (φ : PhiEnv Φ) (env : Nat → Sig.Carrier r)
    (hPhiAg : ∀ i < Φ.length, env i = phiSlotVal r sec φ i) :
    (ts : List (QuadTerm (Sig.Carrier r))) →
    (∀ t ∈ ts, t.idxL < Φ.length + k ∧ t.idxR < Φ.length + k) →
    evalExpr φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn k)
      (reifyQuadTermsOpen Sig r Φ sec k ts) =
      QuadAffForm.evalQuad (Sig.ring r) env ts
  | [], _ => rfl
  | t :: rest, hBnd => by
    have hHead := hBnd t List.mem_cons_self
    have hRest : ∀ u ∈ rest, u.idxL < Φ.length + k ∧ u.idxR < Φ.length + k :=
      fun u hu => hBnd u (List.mem_cons_of_mem t hu)
    have hTail := reifyQuadTermsOpen_sound Sig r sec k pIn φ env hPhiAg rest hRest
    unfold reifyQuadTermsOpen
    cases hZ : Sig.decEqCarrier r t.coeff (Sig.ring r).zero with
    | isTrue hEq =>
      simp only [QuadAffForm.evalQuad, hEq, (Sig.ring r).zero_mul, (Sig.ring r).zero_add]
      exact hTail
    | isFalse _ =>
      simp only [evalExpr, splitDeltaEnv_omegaSplitCtxSec, evalAlgBin,
        reifyAtomToCoreExpr_sound Sig r sec k pIn t.idxL φ env hPhiAg hHead.1,
        reifyAtomToCoreExpr_sound Sig r sec k pIn t.idxR φ env hPhiAg hHead.2,
        hTail, QuadAffForm.evalQuad]
      rfl

/-- Soundness of reifying any bounded `Stage.QuadAffForm` over an open multi-sorted `Φ` and `k` hubs. -/
theorem reifyQuadToCoreExpr_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (sec : SecrecyLabel) (k pIn : Nat) {m : Nat}
    (φ : PhiEnv Φ) (env : Nat → Sig.Carrier r)
    (hPhiAg : ∀ i < Φ.length, env i = phiSlotVal r sec φ i)
    (q : QuadAffForm (Sig.Carrier r) m) (hBnd : QuadBoundedBy (Φ.length + k) q) :
    evalExpr φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn k)
      (reifyQuadToCoreExpr Sig r Φ sec k q) =
      QuadAffForm.eval (Sig.ring r) env q := by
  simp only [reifyQuadToCoreExpr, evalExpr, splitDeltaEnv_omegaSplitCtxSec, evalAlgBin,
    reifyAffOpenToCoreExpr_sound Sig r sec k pIn φ env hPhiAg q.affPart hBnd.1,
    reifyQuadTermsOpen_sound Sig r sec k pIn φ env hPhiAg q.quadTerms hBnd.2,
    QuadAffForm.eval]
  rfl

/-- Single-output degree-2 hub slab: `hubSpills` (each a `Stage.QuadCellSpill`) plus output `Stage.QuadAffForm`. -/
structure QuadHubSlab (R : Type) (n : Nat) where
  totalVars : Nat
  hubSpills : List (QuadCellSpill R)
  outForm   : QuadAffForm R totalVars
  deriving DecidableEq, Repr

/-- Operational valuation of a `QuadHubSlab`. -/
@[expose] def evalQuadHubSlab {R : Type} (C : CommRingModel R) {n : Nat}
    (env : Nat → R) (slab : QuadHubSlab R n) : R :=
  QuadAffForm.eval C (execQuadSpills C env slab.hubSpills) slab.outForm

/-- Compile a list of `Stage.QuadCellSpill`s plus final degree-$\le 2$ `outForm` into a chain of
`.shiftCommit` nodes ending in `.ret` in `Aurora.Core.Syntax.Term`. -/
@[expose] def compileQuadSpillsToTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (outForm : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → List (QuadCellSpill (Sig.Carrier r)) →
    Term Sig Φ (mkCellDeltaCtxSec Sig r sec curK) pIn pIn (.alg r) sec
  | curK, [] =>
    .ret (Nat.le_refl pIn) (reifyQuadToCoreExpr Sig r Φ sec curK outForm)
  | curK, sp :: rest =>
    let rhsE := reifyQuadToCoreExpr Sig r Φ sec curK sp.body
    let body := compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm (curK + 1) rest
    .shiftCommit holder sp.tagWord .omega ⟨by decide, by decide⟩
      (omegaSplitCtxSec Sig r sec curK) rhsE body

/-- **Master `Poly_D` -> `Syntax.Term` Compiler (`reifyQuadSlabToCoreTerm`):**
Compiles any `QuadHubSlab (Sig.Carrier r) Φ.length` directly into a genuine closed-`Δ`
`Aurora.Core.Syntax.Term Sig Φ [] pIn pIn (.alg r) sec` with `slab.hubSpills.length` `.shiftCommit`
hub cells and `maxDegree ≤ 2`. -/
@[expose] def reifyQuadSlabToCoreTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab (Sig.Carrier r) Φ.length) :
    Term Sig Φ [] pIn pIn (.alg r) sec :=
  compileQuadSpillsToTerm Sig r Φ pIn holder sec slab.outForm 0 slab.hubSpills

private theorem compileQuadSpillsToTerm_cells_env (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (outForm : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → (spills : List (QuadCellSpill (Sig.Carrier r))) →
    (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm curK spills)).committedCells =
      spills.length
  | _, [] => rfl
  | curK, _ :: rest => by
    have ih := compileQuadSpillsToTerm_cells_env Sig r Φ pIn holder sec outForm (curK + 1) rest
    change 1 + (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate (curK + 1) 1)
      (compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm (curK + 1) rest)).committedCells =
      rest.length + 1
    rw [ih, Nat.add_comm]

private theorem compileQuadSpillsToTerm_maxDeg_env (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (outForm : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → (spills : List (QuadCellSpill (Sig.Carrier r))) →
    (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm curK spills)).maxDegree ≤ 2
  | curK, [] =>
    exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK outForm
  | curK, sp :: rest => by
    have hRhs := exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK sp.body
    have hRest := compileQuadSpillsToTerm_maxDeg_env Sig r Φ pIn holder sec outForm (curK + 1) rest
    change Nat.max (Nat.max 1 (exprDegreeEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (reifyQuadToCoreExpr Sig r Φ sec curK sp.body)))
      (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate (curK + 1) 1)
        (compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm (curK + 1) rest)).maxDegree ≤ 2
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, hRhs⟩, hRest⟩

private theorem compileQuadSpillsToTerm_evalSem (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (outForm : QuadAffForm (Sig.Carrier r) mOut) :
    (spills : List (QuadCellSpill (Sig.Carrier r))) → (curK : Nat) →
    QuadSpillsWellScoped (Φ.length + curK) spills →
    QuadBoundedBy (Φ.length + curK + spills.length) outForm →
    (φ : PhiEnv Φ) → (env : Nat → Sig.Carrier r) →
    (∀ i < Φ.length, env i = phiSlotVal r sec φ i) →
    (st : MachineState) →
    match (evalSem φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn curK) st
      (compileQuadSpillsToTerm Sig r Φ pIn holder sec outForm curK spills)).1 with
    | .ok v _ => v = QuadAffForm.eval (Sig.ring r) (execQuadSpills (Sig.ring r) env spills) outForm
    | .trapped _ _ => False
  | [], curK, _, hOutBnd, φ, env, hPhiAg, st => by
    simp only [compileQuadSpillsToTerm, evalSem, execQuadSpills]
    exact reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg outForm (by simpa using hOutBnd)
  | sp :: rest, curK, hWs, hOutBnd, φ, env, hPhiAg, st => by
    obtain ⟨hIdx, hBodyBnd, hRestWs⟩ := hWs
    simp only [compileQuadSpillsToTerm, evalSem, splitDeltaEnv_omegaSplitCtxSec, execQuadSpills]
    rw [reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg sp.body (hIdx ▸ hBodyBnd)]
    let cellVal := QuadAffForm.eval (Sig.ring r) env sp.body
    let env' : Nat → Sig.Carrier r := fun q => if q == sp.slotIdx then cellVal else env q
    have hAgBelow : ∀ i < Φ.length + curK, env' i = env i := by
      intro i hi
      dsimp only [env']
      rw [hIdx]
      have hNe : (i == Φ.length + curK) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hNe]
    have hPhiAg' : ∀ i < Φ.length, env' i = phiSlotVal r sec φ i :=
      fun i hi => (hAgBelow i (by omega)).trans (hPhiAg i hi)
    have hTop : env' (Φ.length + curK) = cellVal := by
      dsimp only [env']
      rw [hIdx, beq_self_eq_true]
      rfl
    have hDeltaEq :
        DeltaEnv.cons
          (mkEntryVal (ty := .downPos (.alg r)) (sec := sec) .omega { val := cellVal, phase := pIn })
          (buildCellDeltaEnvSec Sig r sec env Φ.length pIn curK) =
        buildCellDeltaEnvSec Sig r sec env' Φ.length pIn (curK + 1) := by
      simp only [buildCellDeltaEnvSec, hTop]
      rw [buildCellDeltaEnvSec_agree Sig r sec env env' Φ.length pIn curK (fun i hi => (hAgBelow i hi).symm)]
    rw [hDeltaEq]
    have hWsNext : QuadSpillsWellScoped (Φ.length + (curK + 1)) rest := by
      have hE : Φ.length + (curK + 1) = Φ.length + curK + 1 := by omega
      rwa [hE]
    have hOutNext : QuadBoundedBy (Φ.length + (curK + 1) + rest.length) outForm := by
      have hE : Φ.length + (curK + 1) + rest.length = Φ.length + curK + (sp :: rest).length := by
        simp; omega
      rwa [hE]
    exact compileQuadSpillsToTerm_evalSem Sig r pIn holder sec outForm rest (curK + 1)
      hWsNext hOutNext φ env' hPhiAg' _

/-- **Master Theorem 1 (`reifyQuadSlabToCoreTerm_eval_sound`):**
Evaluating `reifyQuadSlabToCoreTerm` under `Syntax.evalSem` on any open multi-sorted `φ : PhiEnv Φ`
and `st : MachineState` never traps and returns the exact `evalQuadHubSlab` ring value! -/
theorem reifyQuadSlabToCoreTerm_eval_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab (Sig.Carrier r) Φ.length)
    (hWs : QuadSpillsWellScoped Φ.length slab.hubSpills)
    (hOut : QuadBoundedBy (Φ.length + slab.hubSpills.length) slab.outForm)
    (φ : PhiEnv Φ) (st : MachineState) :
    match (evalSem φ .nil st (reifyQuadSlabToCoreTerm Sig r Φ pIn holder sec slab)).1 with
    | .ok v _ => v = evalQuadHubSlab (Sig.ring r) (phiSlotVal r sec φ) slab
    | .trapped _ _ => False := by
  exact compileQuadSpillsToTerm_evalSem Sig r pIn holder sec slab.outForm slab.hubSpills 0
    (by simpa using hWs) (by simpa using hOut) φ (phiSlotVal r sec φ) (fun _ _ => rfl) st

/-- **Master Theorem 2 (`reifyQuadSlabToCoreTerm_cells_eq`):**
`costStaticCircuit` of `reifyQuadSlabToCoreTerm` commits strictly `slab.hubSpills.length` cells. -/
theorem reifyQuadSlabToCoreTerm_cells_eq (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab (Sig.Carrier r) Φ.length) :
    (costStaticCircuit (reifyQuadSlabToCoreTerm Sig r Φ pIn holder sec slab)).committedCells =
      slab.hubSpills.length :=
  compileQuadSpillsToTerm_cells_env Sig r Φ pIn holder sec slab.outForm 0 slab.hubSpills

/-- **Master Theorem 3 (`reifyQuadSlabToCoreTerm_maxDegree_le_two`):**
`costStaticCircuit` of `reifyQuadSlabToCoreTerm` has `maxDegree ≤ 2` (`0` RBR degree blowup). -/
theorem reifyQuadSlabToCoreTerm_maxDegree_le_two (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab (Sig.Carrier r) Φ.length) :
    (costStaticCircuit (reifyQuadSlabToCoreTerm Sig r Φ pIn holder sec slab)).maxDegree ≤ 2 :=
  compileQuadSpillsToTerm_maxDeg_env Sig r Φ pIn holder sec slab.outForm 0 slab.hubSpills

/-- 3-output degree-2 hub slab (powering cubic extension field `GF(2^192)` limb triples). -/
structure QuadHubSlab3 (R : Type) (n : Nat) where
  totalVars : Nat
  hubSpills : List (QuadCellSpill R)
  out0      : QuadAffForm R totalVars
  out1      : QuadAffForm R totalVars
  out2      : QuadAffForm R totalVars
  deriving DecidableEq, Repr

@[expose] def compileQuadSpills3ToTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (o0 o1 o2 : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → List (QuadCellSpill (Sig.Carrier r)) →
    Term Sig Φ (mkCellDeltaCtxSec Sig r sec curK) pIn pIn
      (.prod (.alg r) (.prod (.alg r) (.alg r))) sec
  | curK, [] =>
    let e0 := reifyQuadToCoreExpr Sig r Φ sec curK o0
    let e1 := reifyQuadToCoreExpr Sig r Φ sec curK o1
    let e2 := reifyQuadToCoreExpr Sig r Φ sec curK o2
    let sp := omegaSplitCtxSec Sig r sec curK
    .ret (Nat.le_refl pIn) (.pair sp e0 (.pair sp e1 e2))
  | curK, sp :: rest =>
    let rhsE := reifyQuadToCoreExpr Sig r Φ sec curK sp.body
    let body := compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 (curK + 1) rest
    .shiftCommit holder sp.tagWord .omega ⟨by decide, by decide⟩
      (omegaSplitCtxSec Sig r sec curK) rhsE body

/-- Compile a 3-output `QuadHubSlab3` into a genuine `Syntax.Term` returning a 3-limb product. -/
@[expose] def reifyQuadSlab3ToCoreTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab3 (Sig.Carrier r) Φ.length) :
    Term Sig Φ [] pIn pIn (.prod (.alg r) (.prod (.alg r) (.alg r))) sec :=
  compileQuadSpills3ToTerm Sig r Φ pIn holder sec slab.out0 slab.out1 slab.out2 0 slab.hubSpills

private theorem compileQuadSpills3ToTerm_cells_env (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (o0 o1 o2 : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → (spills : List (QuadCellSpill (Sig.Carrier r))) →
    (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 curK spills)).committedCells =
      spills.length
  | _, [] => rfl
  | curK, _ :: rest => by
    have ih := compileQuadSpills3ToTerm_cells_env Sig r Φ pIn holder sec o0 o1 o2 (curK + 1) rest
    change 1 + (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate (curK + 1) 1)
      (compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 (curK + 1) rest)).committedCells =
      rest.length + 1
    rw [ih, Nat.add_comm]

private theorem compileQuadSpills3ToTerm_maxDeg_env (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (o0 o1 o2 : QuadAffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → (spills : List (QuadCellSpill (Sig.Carrier r))) →
    (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 curK spills)).maxDegree ≤ 2
  | curK, [] => by
    have h0 := exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK o0
    have h1 := exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK o1
    have h2 := exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK o2
    change Nat.max _ (Nat.max _ _) ≤ 2
    exact Nat.max_le.mpr ⟨h0, Nat.max_le.mpr ⟨h1, h2⟩⟩
  | curK, sp :: rest => by
    have hRhs := exprDegreeEnv_reifyQuad_le_two Sig r Φ sec Φ.length curK curK sp.body
    have hRest := compileQuadSpills3ToTerm_maxDeg_env Sig r Φ pIn holder sec o0 o1 o2 (curK + 1) rest
    change Nat.max (Nat.max 1 (exprDegreeEnv (List.replicate Φ.length 1) (List.replicate curK 1)
      (reifyQuadToCoreExpr Sig r Φ sec curK sp.body)))
      (costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate (curK + 1) 1)
        (compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 (curK + 1) rest)).maxDegree ≤ 2
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, hRhs⟩, hRest⟩

private theorem compileQuadSpills3ToTerm_evalSem (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel) {mOut : Nat}
    (o0 o1 o2 : QuadAffForm (Sig.Carrier r) mOut) :
    (spills : List (QuadCellSpill (Sig.Carrier r))) → (curK : Nat) →
    QuadSpillsWellScoped (Φ.length + curK) spills →
    QuadBoundedBy (Φ.length + curK + spills.length) o0 →
    QuadBoundedBy (Φ.length + curK + spills.length) o1 →
    QuadBoundedBy (Φ.length + curK + spills.length) o2 →
    (φ : PhiEnv Φ) → (env : Nat → Sig.Carrier r) →
    (∀ i < Φ.length, env i = phiSlotVal r sec φ i) →
    (st : MachineState) →
    match (evalSem φ (buildCellDeltaEnvSec Sig r sec env Φ.length pIn curK) st
      (compileQuadSpills3ToTerm Sig r Φ pIn holder sec o0 o1 o2 curK spills)).1 with
    | .ok (v0, v1, v2) _ =>
      let fEnv := execQuadSpills (Sig.ring r) env spills
      v0 = QuadAffForm.eval (Sig.ring r) fEnv o0 ∧
      v1 = QuadAffForm.eval (Sig.ring r) fEnv o1 ∧
      v2 = QuadAffForm.eval (Sig.ring r) fEnv o2
    | .trapped _ _ => False
  | [], curK, _, h0, h1, h2, φ, env, hPhiAg, st => by
    simp only [compileQuadSpills3ToTerm, evalSem, evalExpr, splitDeltaEnv_omegaSplitCtxSec, execQuadSpills]
    exact ⟨reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg o0 (by simpa using h0),
           reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg o1 (by simpa using h1),
           reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg o2 (by simpa using h2)⟩
  | sp :: rest, curK, hWs, h0, h1, h2, φ, env, hPhiAg, st => by
    obtain ⟨hIdx, hBodyBnd, hRestWs⟩ := hWs
    simp only [compileQuadSpills3ToTerm, evalSem, splitDeltaEnv_omegaSplitCtxSec, execQuadSpills]
    rw [reifyQuadToCoreExpr_sound Sig r sec curK pIn φ env hPhiAg sp.body (hIdx ▸ hBodyBnd)]
    let cellVal := QuadAffForm.eval (Sig.ring r) env sp.body
    let env' : Nat → Sig.Carrier r := fun q => if q == sp.slotIdx then cellVal else env q
    have hAgBelow : ∀ i < Φ.length + curK, env' i = env i := by
      intro i hi
      dsimp only [env']
      rw [hIdx]
      have hNe : (i == Φ.length + curK) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hNe]
    have hPhiAg' : ∀ i < Φ.length, env' i = phiSlotVal r sec φ i :=
      fun i hi => (hAgBelow i (by omega)).trans (hPhiAg i hi)
    have hTop : env' (Φ.length + curK) = cellVal := by
      dsimp only [env']
      rw [hIdx, beq_self_eq_true]
      rfl
    have hDeltaEq :
        DeltaEnv.cons
          (mkEntryVal (ty := .downPos (.alg r)) (sec := sec) .omega { val := cellVal, phase := pIn })
          (buildCellDeltaEnvSec Sig r sec env Φ.length pIn curK) =
        buildCellDeltaEnvSec Sig r sec env' Φ.length pIn (curK + 1) := by
      simp only [buildCellDeltaEnvSec, hTop]
      rw [buildCellDeltaEnvSec_agree Sig r sec env env' Φ.length pIn curK (fun i hi => (hAgBelow i hi).symm)]
    rw [hDeltaEq]
    have hStep : Φ.length + (curK + 1) = Φ.length + curK + 1 := by omega
    have hOutStep : Φ.length + (curK + 1) + rest.length = Φ.length + curK + (sp :: rest).length := by
      simp; omega
    exact compileQuadSpills3ToTerm_evalSem Sig r pIn holder sec o0 o1 o2 rest (curK + 1)
      (hStep ▸ hRestWs) (hOutStep ▸ h0) (hOutStep ▸ h1) (hOutStep ▸ h2) φ env' hPhiAg' _

theorem reifyQuadSlab3ToCoreTerm_eval_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : List (Ty Sig × SecrecyLabel)} (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab3 (Sig.Carrier r) Φ.length)
    (hWs : QuadSpillsWellScoped Φ.length slab.hubSpills)
    (h0 : QuadBoundedBy (Φ.length + slab.hubSpills.length) slab.out0)
    (h1 : QuadBoundedBy (Φ.length + slab.hubSpills.length) slab.out1)
    (h2 : QuadBoundedBy (Φ.length + slab.hubSpills.length) slab.out2)
    (φ : PhiEnv Φ) (st : MachineState) :
    match (evalSem φ .nil st (reifyQuadSlab3ToCoreTerm Sig r Φ pIn holder sec slab)).1 with
    | .ok (v0, v1, v2) _ =>
      let fEnv := execQuadSpills (Sig.ring r) (phiSlotVal r sec φ) slab.hubSpills
      v0 = QuadAffForm.eval (Sig.ring r) fEnv slab.out0 ∧
      v1 = QuadAffForm.eval (Sig.ring r) fEnv slab.out1 ∧
      v2 = QuadAffForm.eval (Sig.ring r) fEnv slab.out2
    | .trapped _ _ => False :=
  compileQuadSpills3ToTerm_evalSem Sig r pIn holder sec slab.out0 slab.out1 slab.out2
    slab.hubSpills 0 (by simpa using hWs) (by simpa using h0) (by simpa using h1)
    (by simpa using h2) φ (phiSlotVal r sec φ) (fun _ _ => rfl) st

theorem reifyQuadSlab3ToCoreTerm_cells_eq (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab3 (Sig.Carrier r) Φ.length) :
    (costStaticCircuit (reifyQuadSlab3ToCoreTerm Sig r Φ pIn holder sec slab)).committedCells =
      slab.hubSpills.length :=
  compileQuadSpills3ToTerm_cells_env Sig r Φ pIn holder sec slab.out0 slab.out1 slab.out2 0 slab.hubSpills

theorem reifyQuadSlab3ToCoreTerm_maxDegree_le_two (Sig : AlgSig) (r : Sig.Regime)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn : Nat)
    (holder : CommitHolder) (sec : SecrecyLabel)
    (slab : QuadHubSlab3 (Sig.Carrier r) Φ.length) :
    (costStaticCircuit (reifyQuadSlab3ToCoreTerm Sig r Φ pIn holder sec slab)).maxDegree ≤ 2 :=
  compileQuadSpills3ToTerm_maxDeg_env Sig r Φ pIn holder sec slab.out0 slab.out1 slab.out2 0 slab.hubSpills

/-! ## 4. `QuadGenM` & `QuadGenM3`: Degree-2 Hub Let-Insertion Monad (Kovács §3.2 `letHub`) -/

/-- Semantic domain of `.code (.alg r)` during Mode-`M_s` NbE: threads next hub-cell counter
`curVars`, emits degree-$\le 2$ `Stage.QuadCellSpill` hubs, and returns a virtual `Stage.QuadAffForm`. -/
abbrev QuadGenM (R : Type) : Type :=
  (curVars : Nat) → Sigma (fun nextVars : Nat => List (QuadCellSpill R) × QuadAffForm R nextVars)

/-- Semantic domain of `.codeAlg3 r` (3-limb algebraic tuple sharing spilled hubs via `codeLetHub3`). -/
abbrev QuadGenM3 (R : Type) : Type :=
  (curVars : Nat) →
    Sigma (fun nextVars : Nat =>
      List (QuadCellSpill R) × (QuadAffForm R nextVars × QuadAffForm R nextVars × QuadAffForm R nextVars))

@[expose] def quadConst {R : Type} (c : R) : QuadGenM R :=
  fun curVars => ⟨curVars, ([], QuadAffForm.ofAff (AffForm.const curVars c))⟩

@[expose] def quadAtom {R : Type} (C : CommRingModel R) (idx : Nat) : QuadGenM R :=
  fun curVars => ⟨curVars, ([], QuadAffForm.ofAff (AffForm.var C curVars idx))⟩

@[expose] def quadAdd {R : Type} (C : CommRingModel R) (a b : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    let ⟨v₂, (sp₂, qb)⟩ := b v₁
    ⟨v₂, (sp₁ ++ sp₂, QuadAffForm.add C (QuadAffForm.castGrow v₂ qa) qb)⟩

@[expose] def quadNeg {R : Type} (C : CommRingModel R) (a : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    ⟨v₁, (sp₁, quadAffNeg C qa)⟩

@[expose] def quadSub {R : Type} (C : CommRingModel R) (a b : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    let ⟨v₂, (sp₂, qb)⟩ := b v₁
    ⟨v₂, (sp₁ ++ sp₂, quadAffSub C (QuadAffForm.castGrow v₂ qa) qb)⟩

@[expose] def quadScale {R : Type} (C : CommRingModel R) (k : R) (a : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    ⟨v₁, (sp₁, QuadAffForm.scale C k qa)⟩

/-- Explicit degree-2 hub spill: commits a single `.shiftCommit` cell *above* an affine sum of
products and returns the fresh degree-1 atom referencing that hub wire. -/
@[expose] def quadCommitHub {R : Type} (C : CommRingModel R) (tag : UInt64)
    (a : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    let spill : QuadCellSpill R := { slotIdx := v₁, tagWord := tag, body := qa }
    ⟨v₁ + 1, (sp₁ ++ [spill], QuadAffForm.ofAff (AffForm.var C (v₁ + 1) v₁))⟩

/-- Ensure a `QuadAffForm` is degree $\le 1$: if `quadTerms = []`, returns `affPart` with `0` spills;
otherwise automatically spills it as a single degree-2 hub cell and returns the fresh degree-1 atom. -/
@[expose] def quadEnsureLin {R : Type} (C : CommRingModel R) (tag : UInt64)
    (curVars : Nat) (q : QuadAffForm R curVars) :
    Sigma (fun nextVars : Nat => List (QuadCellSpill R) × AffForm R nextVars) :=
  match q.quadTerms with
  | [] => ⟨curVars, ([], q.affPart)⟩
  | _ :: _ =>
    let spill : QuadCellSpill R := { slotIdx := curVars, tagWord := tag, body := q }
    ⟨curVars + 1, ([spill], AffForm.var C (curVars + 1) curVars)⟩

/-- Automatic degree-2 multiplication: `0` spills on degree-1 inputs, automatic `1`-cell hub spill
on any degree-2 operand so output degree stays $\le 2$. -/
@[expose] def quadMulAuto {R : Type} (C : CommRingModel R) (tagL tagR : UInt64)
    (a b : QuadGenM R) : QuadGenM R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qa)⟩ := a curVars
    let ⟨v₂, (spL, linA)⟩ := quadEnsureLin C tagL v₁ qa
    let ⟨v₃, (sp₂, qb)⟩ := b v₂
    let ⟨v₄, (spR, linB)⟩ := quadEnsureLin C tagR v₃ qb
    ⟨v₄, (sp₁ ++ spL ++ sp₂ ++ spR, QuadAffForm.mulAff C (AffForm.castGrow v₄ linA) linB)⟩

/-- Pack three `QuadGenM`s into one shared `QuadGenM3` threading hub-cell counters sequentially. -/
@[expose] def quadMk3 {R : Type} (a b c : QuadGenM R) : QuadGenM3 R :=
  fun curVars =>
    let ⟨v1, (sp1, q0)⟩ := a curVars
    let ⟨v2, (sp2, q1)⟩ := b v1
    let ⟨v3, (sp3, q2)⟩ := c v2
    ⟨v3, (sp1 ++ sp2 ++ sp3, (QuadAffForm.castGrow v3 q0, QuadAffForm.castGrow v3 q1, q2))⟩

/-- Kovács §3.2 let-insertion for shared degree-2 hubs: commits `rhs` strictly ONCE at `v₁`,
binds the pure zero-spill degree-1 atom `quadAtom C v₁`, and runs `body` from `v₁ + 1`. -/
@[expose] def quadLetHub3 {R : Type} (C : CommRingModel R) (tag : UInt64)
    (rhs : QuadGenM R) (body : QuadGenM R → QuadGenM3 R) : QuadGenM3 R :=
  fun curVars =>
    let ⟨v₁, (sp₁, qRhs)⟩ := rhs curVars
    let spill : QuadCellSpill R := { slotIdx := v₁, tagWord := tag, body := qRhs }
    let ⟨v₂, (sp₂, outs)⟩ := body (quadAtom C v₁) (v₁ + 1)
    ⟨v₂, (sp₁ ++ [spill] ++ sp₂, outs)⟩

/-- Kripke world for `QuadGenM` / `QuadGenM3` let-insertion: tracks the current allocated hub
ceiling `ceil ≥ Φ.length` and the semantic valuation of all committed slots `< ceil`. -/
structure QuadWorld (Sig : AlgSig) (Φ : IntCtx Sig) where
  ceil    : Nat
  hCeil   : Φ.length ≤ ceil
  slotEnv : (r : Sig.Regime) → PhiEnv Φ → Nat → Sig.Carrier r
  hPhi    : ∀ (r : Sig.Regime) (φ : PhiEnv Φ) (i : Nat), i < Φ.length →
              slotEnv r φ i = phiSlotVal r .pub φ i

/-- Initial Kripke world at `ceil = Φ.length` with open `Φ` slot valuations. -/
@[expose] def initQuadWorld (Sig : AlgSig) (Φ : IntCtx Sig) : QuadWorld Sig Φ where
  ceil    := Φ.length
  hCeil   := Nat.le_refl _
  slotEnv := fun r φ => phiSlotVal r .pub φ
  hPhi    := fun _ _ _ _ => rfl

/-- Kripke world monotonicity (`W₁ ≤ W₂`): future worlds preserve all slots `< W₁.ceil`. -/
@[expose] def QuadWorldExt {Sig : AlgSig} {Φ : IntCtx Sig}
    (W₁ W₂ : QuadWorld Sig Φ) : Prop :=
  W₁.ceil ≤ W₂.ceil ∧
  ∀ (r : Sig.Regime) (φ : PhiEnv Φ) (i : Nat), i < W₁.ceil →
    W₂.slotEnv r φ i = W₁.slotEnv r φ i

/-- Closed zero-hypothesis witness for `QuadWorldExt`. -/
theorem quadWorldExt_concrete_witness :
    QuadWorldExt (initQuadWorld stdAlgSig []) (initQuadWorld stdAlgSig []) :=
  ⟨Nat.le_refl 0, fun _ _ _ _ => rfl⟩

private theorem quadWorldExt_refl {Sig : AlgSig} {Φ : IntCtx Sig} (W : QuadWorld Sig Φ) :
    QuadWorldExt W W :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl⟩

private theorem quadWorldExt_trans {Sig : AlgSig} {Φ : IntCtx Sig}
    {W₁ W₂ W₃ : QuadWorld Sig Φ} (h12 : QuadWorldExt W₁ W₂) (h23 : QuadWorldExt W₂ W₃) :
    QuadWorldExt W₁ W₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun r φ i hi =>
    (h23.2 r φ i (Nat.lt_of_lt_of_le hi h12.1)).trans (h12.2 r φ i hi)⟩

/-- Kripke adequacy invariant for a `QuadGenM` computation at world `W`. -/
@[expose] def QuadCompValidAt (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (comp : QuadGenM (Sig.Carrier r)) (den : PhiEnv Φ → Sig.Carrier r) : Prop :=
  ∀ (W' : QuadWorld Sig Φ), QuadWorldExt W W' →
    let res := comp W'.ceil
    res.1 = W'.ceil + res.2.1.length ∧
    QuadBoundedBy res.1 res.2.2 ∧
    QuadSpillsWellScoped W'.ceil res.2.1 ∧
    (∀ env : Nat → Sig.Carrier r, ∀ i < W'.ceil, execQuadSpills (Sig.ring r) env res.2.1 i = env i) ∧
    (∀ φ : PhiEnv Φ,
      QuadAffForm.eval (Sig.ring r) (execQuadSpills (Sig.ring r) (W'.slotEnv r φ) res.2.1) res.2.2 = den φ)

/-- Kripke adequacy invariant for a 3-output `QuadGenM3` computation at world `W`. -/
@[expose] def QuadComp3ValidAt (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (comp : QuadGenM3 (Sig.Carrier r))
    (den : (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r)) : Prop :=
  ∀ (W' : QuadWorld Sig Φ), QuadWorldExt W W' →
    let res := comp W'.ceil
    res.1 = W'.ceil + res.2.1.length ∧
    QuadBoundedBy res.1 res.2.2.1 ∧
    QuadBoundedBy res.1 res.2.2.2.1 ∧
    QuadBoundedBy res.1 res.2.2.2.2 ∧
    QuadSpillsWellScoped W'.ceil res.2.1 ∧
    (∀ env : Nat → Sig.Carrier r, ∀ i < W'.ceil, execQuadSpills (Sig.ring r) env res.2.1 i = env i) ∧
    (∀ φ : PhiEnv Φ,
      let fEnv := execQuadSpills (Sig.ring r) (W'.slotEnv r φ) res.2.1
      QuadAffForm.eval (Sig.ring r) fEnv res.2.2.1 = den.1 φ ∧
      QuadAffForm.eval (Sig.ring r) fEnv res.2.2.2.1 = den.2.1 φ ∧
      QuadAffForm.eval (Sig.ring r) fEnv res.2.2.2.2 = den.2.2 φ)

private theorem basisCoeffs_len {R : Type} (C : CommRingModel R) :
    (idx : Nat) → (AffForm.basisCoeffs C idx).length = idx + 1
  | 0 => rfl
  | idx + 1 => by simp [AffForm.basisCoeffs, basisCoeffs_len C idx]

private theorem zipAddCoeffs_len_le {R : Type} (C : CommRingModel R) :
    (xs ys : List R) → (bound : Nat) →
    xs.length ≤ bound → ys.length ≤ bound →
    (AffForm.zipAddCoeffs C xs ys).length ≤ bound
  | [], ys, _, _, hY => hY
  | xs, [], _, hX, _ => by cases xs <;> exact hX
  | _ :: _, _ :: _, 0, hX, _ => absurd hX (Nat.not_succ_le_zero _)
  | _ :: xs, _ :: ys, b + 1, hX, hY => by
    simp only [AffForm.zipAddCoeffs, List.length] at hX hY ⊢
    exact Nat.succ_le_succ
      (zipAddCoeffs_len_le C xs ys b (Nat.le_of_succ_le_succ hX) (Nat.le_of_succ_le_succ hY))

private theorem evalLinear_agree_lt {R : Type} (C : CommRingModel R)
    (env₁ env₂ : Nat → R) :
    (cs : List R) → (base bound : Nat) →
    base + cs.length ≤ bound →
    (∀ i < bound, env₁ i = env₂ i) →
    AffForm.evalLinear C env₁ base cs = AffForm.evalLinear C env₂ base cs
  | [], _, _, _, _ => rfl
  | _ :: cs, base, bound, hLen, hAgree => by
    simp only [List.length] at hLen
    have hLt : base < bound := by omega
    have hRec : (base + 1) + cs.length ≤ bound := by omega
    simp only [AffForm.evalLinear, hAgree base hLt,
      evalLinear_agree_lt C env₁ env₂ cs (base + 1) bound hRec hAgree]

private theorem evalQuad_agree_lt {R : Type} (C : CommRingModel R)
    (env₁ env₂ : Nat → R) (bound : Nat)
    (hAgree : ∀ i < bound, env₁ i = env₂ i) :
    (ts : List (QuadTerm R)) →
    (∀ t ∈ ts, t.idxL < bound ∧ t.idxR < bound) →
    QuadAffForm.evalQuad C env₁ ts = QuadAffForm.evalQuad C env₂ ts
  | [], _ => rfl
  | t :: rest, hBnd => by
    have hH := hBnd t List.mem_cons_self
    have hR : ∀ u ∈ rest, u.idxL < bound ∧ u.idxR < bound :=
      fun u hu => hBnd u (List.mem_cons_of_mem t hu)
    simp only [QuadAffForm.evalQuad, hAgree t.idxL hH.1, hAgree t.idxR hH.2,
      evalQuad_agree_lt C env₁ env₂ bound hAgree rest hR]

private theorem evalQuadAff_agree_lt {R : Type} (C : CommRingModel R) {m : Nat}
    (env₁ env₂ : Nat → R) (q : QuadAffForm R m) (bound : Nat)
    (hBnd : QuadBoundedBy bound q)
    (hAgree : ∀ i < bound, env₁ i = env₂ i) :
    QuadAffForm.eval C env₁ q = QuadAffForm.eval C env₂ q := by
  have hLen : 0 + q.affPart.coeffs.length ≤ bound := by
    have h1 := hBnd.1; omega
  simp only [QuadAffForm.eval, AffForm.eval,
    evalLinear_agree_lt C env₁ env₂ q.affPart.coeffs 0 bound hLen hAgree,
    evalQuad_agree_lt C env₁ env₂ bound hAgree q.quadTerms hBnd.2]

private theorem crossQuadRow_bounded {R : Type} (C : CommRingModel R) (i bound : Nat) (ci : R)
    (hi : i < bound) :
    (bs : List R) → (j : Nat) → j + bs.length ≤ bound →
    ∀ t ∈ QuadAffForm.crossQuadRow C i ci j bs, t.idxL < bound ∧ t.idxR < bound
  | [], _, _, _, h => by cases h
  | _ :: bs, j, hLen, t, ht => by
    simp only [List.length] at hLen
    simp only [QuadAffForm.crossQuadRow, List.mem_cons] at ht
    rcases ht with rfl | hMem
    · dsimp only; exact ⟨hi, by omega⟩
    · exact crossQuadRow_bounded C i bound ci hi bs (j + 1) (by omega) t hMem

private theorem crossQuadTerms_bounded {R : Type} (C : CommRingModel R) (bound : Nat) (bs : List R)
    (hBs : bs.length ≤ bound) :
    (as : List R) → (i : Nat) → i + as.length ≤ bound →
    ∀ t ∈ QuadAffForm.crossQuadTerms C i as bs, t.idxL < bound ∧ t.idxR < bound
  | [], _, _, _, h => by cases h
  | ci :: as, i, hLen, t, ht => by
    simp only [List.length] at hLen
    simp only [QuadAffForm.crossQuadTerms, List.mem_append] at ht
    rcases ht with hRow | hRest
    · exact crossQuadRow_bounded C i bound ci (by omega) bs 0 (by omega) t hRow
    · exact crossQuadTerms_bounded C bound bs hBs as (i + 1) (by omega) t hRest

private theorem mulAff_bounded {R : Type} (C : CommRingModel R) {m : Nat} (bound : Nat)
    (a b : AffForm R m) (hA : a.coeffs.length ≤ bound) (hB : b.coeffs.length ≤ bound) :
    QuadBoundedBy bound (QuadAffForm.mulAff C a b) := by
  refine ⟨?_, ?_⟩
  · unfold QuadAffForm.mulAff AffForm.add AffForm.scale
    dsimp only
    exact zipAddCoeffs_len_le C (b.coeffs.map (C.mul a.constTerm))
      (a.coeffs.map (C.mul b.constTerm)) bound
      (by rw [List.length_map]; exact hB) (by rw [List.length_map]; exact hA)
  · exact crossQuadTerms_bounded C bound b.coeffs hB a.coeffs 0 (by omega)

/-- Extend a `QuadWorld` along a spill sequence in regime `r` (preserving all slots `< W.ceil`). -/
private def extendQuadWorld {Sig : AlgSig} {Φ : IntCtx Sig} (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (newCeil : Nat) (hGrow : W.ceil ≤ newCeil)
    (spills : List (QuadCellSpill (Sig.Carrier r)))
    (hPres : ∀ env : Nat → Sig.Carrier r, ∀ i < W.ceil, execQuadSpills (Sig.ring r) env spills i = env i) :
    QuadWorld Sig Φ where
  ceil := newCeil
  hCeil := Nat.le_trans W.hCeil hGrow
  slotEnv := fun r' φ =>
    match Sig.decEqRegime r' r with
    | isTrue h => h ▸ execQuadSpills (Sig.ring r) (W.slotEnv r φ) spills
    | isFalse _ => W.slotEnv r' φ
  hPhi := fun r' φ i hi => by
    cases hDec : Sig.decEqRegime r' r with
    | isFalse _ => exact W.hPhi r' φ i hi
    | isTrue hEq =>
      subst hEq
      exact (hPres (W.slotEnv r' φ) i (Nat.lt_of_lt_of_le hi W.hCeil)).trans (W.hPhi r' φ i hi)

private theorem extendQuadWorld_ext {Sig : AlgSig} {Φ : IntCtx Sig} (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (newCeil : Nat) (hGrow : W.ceil ≤ newCeil)
    (spills : List (QuadCellSpill (Sig.Carrier r)))
    (hPres : ∀ env : Nat → Sig.Carrier r, ∀ i < W.ceil, execQuadSpills (Sig.ring r) env spills i = env i) :
    QuadWorldExt W (extendQuadWorld r W newCeil hGrow spills hPres) := by
  refine ⟨hGrow, fun r' φ i hi => ?_⟩
  dsimp only [extendQuadWorld]
  cases hDec : Sig.decEqRegime r' r with
  | isFalse _ => rfl
  | isTrue hEq =>
    subst hEq
    exact hPres (W.slotEnv r' φ) i hi

private theorem extendQuadWorld_slotEnv_self {Sig : AlgSig} {Φ : IntCtx Sig} (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (newCeil : Nat) (hGrow : W.ceil ≤ newCeil)
    (spills : List (QuadCellSpill (Sig.Carrier r)))
    (hPres : ∀ env : Nat → Sig.Carrier r, ∀ i < W.ceil, execQuadSpills (Sig.ring r) env spills i = env i)
    (φ : PhiEnv Φ) :
    (extendQuadWorld r W newCeil hGrow spills hPres).slotEnv r φ =
      execQuadSpills (Sig.ring r) (W.slotEnv r φ) spills := by
  dsimp only [extendQuadWorld]
  cases hDec : Sig.decEqRegime r r with
  | isFalse hNe => exact absurd rfl hNe
  | isTrue _ => rfl

private theorem quadConst_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (c : Sig.Carrier r) :
    QuadCompValidAt Sig Φ r W (quadConst c) (fun _ => c) := by
  intro W' _
  refine ⟨(Nat.add_zero W'.ceil).symm, ⟨Nat.zero_le _, fun _ h => by cases h⟩, rfl,
    fun _ _ _ => rfl, ?_⟩
  intro φ
  simp [quadConst, execQuadSpills, QuadAffForm.eval, QuadAffForm.ofAff, QuadAffForm.evalQuad,
    AffForm.eval_const, (Sig.ring r).add_zero]

private theorem quadPhiVar_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    (W : QuadWorld Sig Φ) (v : PhiVar Φ (.alg r) .pub) :
    QuadCompValidAt Sig Φ r W (quadAtom (Sig.ring r) (phiVarIdx v)) (fun φ => lookupPhi φ v) := by
  intro W' _
  have hLt : phiVarIdx v < Φ.length := phiVarIdx_lt v
  refine ⟨(Nat.add_zero W'.ceil).symm, ?_, rfl, fun _ _ _ => rfl, ?_⟩
  · refine ⟨?_, fun _ h => by cases h⟩
    simp only [quadAtom, QuadAffForm.ofAff, AffForm.var, basisCoeffs_len]
    have hC := W'.hCeil; omega
  · intro φ
    simp only [quadAtom, execQuadSpills, QuadAffForm.eval, QuadAffForm.ofAff, QuadAffForm.evalQuad,
      AffForm.eval_var, (Sig.ring r).add_zero]
    rw [W'.hPhi r φ (phiVarIdx v) hLt, phiSlotVal_of_phiVar r .pub φ v]

private theorem quadAdd_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} {a b : QuadGenM (Sig.Carrier r)} {da db : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) (hb : QuadCompValidAt Sig Φ r W b db) :
    QuadCompValidAt Sig Φ r W (quadAdd (Sig.ring r) a b) (fun φ => (Sig.ring r).add (da φ) (db φ)) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v₁ := by omega
  let W1 := extendQuadWorld r W' v₁ hLe1 sp₁ hPres1
  have hExt1 : QuadWorldExt W W1 := quadWorldExt_trans hExt (extendQuadWorld_ext r W' v₁ hLe1 sp₁ hPres1)
  obtain ⟨hV2, hB2, hWs2, hPres2, hEval2⟩ := hb W1 hExt1
  rcases hB : b v₁ with ⟨v₂, sp₂, qb⟩
  change _ at hV2 hB2 hWs2 hPres2 hEval2
  have hCeil1 : W1.ceil = v₁ := rfl
  rw [hCeil1, hB] at hV2 hB2 hWs2 hPres2 hEval2
  dsimp only at hV2 hB2 hWs2 hPres2 hEval2
  have hLe2 : v₁ ≤ v₂ := by omega
  dsimp only [quadAdd]
  rw [hA]; dsimp only; rw [hB]; dsimp only
  refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨zipAddCoeffs_len_le (Sig.ring r) qa.affPart.coeffs qb.affPart.coeffs v₂
      (Nat.le_trans hB1.1 hLe2) hB2.1, ?_⟩
    intro t ht
    simp only [QuadAffForm.add, QuadAffForm.castGrow, List.mem_append] at ht
    rcases ht with h1 | h2
    · exact (quadBoundedBy_mono hB1 hLe2).2 t h1
    · exact hB2.2 t h2
  · exact quadSpillsWellScoped_append W'.ceil sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
  · intro env i hi
    rw [execQuadSpills_append, hPres2 _ i (Nat.lt_of_lt_of_le hi hLe1), hPres1 env i hi]
  · intro φ
    let env₁ := execQuadSpills (Sig.ring r) (W'.slotEnv r φ) sp₁
    let env₂ := execQuadSpills (Sig.ring r) env₁ sp₂
    rw [execQuadSpills_append, QuadAffForm.eval_add, QuadAffForm.eval_castGrow]
    have hQaPres : QuadAffForm.eval (Sig.ring r) env₂ qa = QuadAffForm.eval (Sig.ring r) env₁ qa :=
      evalQuadAff_agree_lt (Sig.ring r) env₂ env₁ qa v₁ hB1 (fun i hi => hPres2 env₁ i hi)
    have hSlot1 : W1.slotEnv r φ = env₁ := extendQuadWorld_slotEnv_self r W' v₁ hLe1 sp₁ hPres1 φ
    have hE2 := hEval2 φ
    rw [hSlot1] at hE2
    rw [hQaPres, hEval1 φ, hE2]

private theorem quadNeg_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} {a : QuadGenM (Sig.Carrier r)} {da : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) :
    QuadCompValidAt Sig Φ r W (quadNeg (Sig.ring r) a) (fun φ => (Sig.ring r).neg (da φ)) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only [quadNeg]
  rw [hA]; dsimp only
  refine ⟨hV1, ?_, hWs1, hPres1, ?_⟩
  · refine ⟨by simp [quadAffNeg, AffForm.neg]; exact hB1.1, ?_⟩
    intro t ht
    simp only [quadAffNeg, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact hB1.2 u hu
  · intro φ; rw [quadAffNeg_eval, hEval1 φ]

private theorem quadSub_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} {a b : QuadGenM (Sig.Carrier r)} {da db : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) (hb : QuadCompValidAt Sig Φ r W b db) :
    QuadCompValidAt Sig Φ r W (quadSub (Sig.ring r) a b)
      (fun φ => (Sig.ring r).add (da φ) ((Sig.ring r).neg (db φ))) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v₁ := by omega
  let W1 := extendQuadWorld r W' v₁ hLe1 sp₁ hPres1
  have hExt1 : QuadWorldExt W W1 := quadWorldExt_trans hExt (extendQuadWorld_ext r W' v₁ hLe1 sp₁ hPres1)
  obtain ⟨hV2, hB2, hWs2, hPres2, hEval2⟩ := hb W1 hExt1
  rcases hB : b v₁ with ⟨v₂, sp₂, qb⟩
  have hCeil1 : W1.ceil = v₁ := rfl
  rw [hCeil1, hB] at hV2 hB2 hWs2 hPres2 hEval2
  dsimp only at hV2 hB2 hWs2 hPres2 hEval2
  have hLe2 : v₁ ≤ v₂ := by omega
  dsimp only [quadSub]
  rw [hA]; dsimp only; rw [hB]; dsimp only
  refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨zipAddCoeffs_len_le (Sig.ring r) qa.affPart.coeffs (qb.affPart.coeffs.map (Sig.ring r).neg) v₂
      (Nat.le_trans hB1.1 hLe2) (by rw [List.length_map]; exact hB2.1), ?_⟩
    intro t ht
    simp only [quadAffSub, QuadAffForm.add, quadAffNeg, QuadAffForm.castGrow, List.mem_append, List.mem_map] at ht
    rcases ht with h1 | ⟨u, hu, rfl⟩
    · exact (quadBoundedBy_mono hB1 hLe2).2 t h1
    · exact hB2.2 u hu
  · exact quadSpillsWellScoped_append W'.ceil sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
  · intro env i hi
    rw [execQuadSpills_append, hPres2 _ i (Nat.lt_of_lt_of_le hi hLe1), hPres1 env i hi]
  · intro φ
    let env₁ := execQuadSpills (Sig.ring r) (W'.slotEnv r φ) sp₁
    let env₂ := execQuadSpills (Sig.ring r) env₁ sp₂
    rw [execQuadSpills_append, quadAffSub_eval, QuadAffForm.eval_castGrow]
    have hQaPres : QuadAffForm.eval (Sig.ring r) env₂ qa = QuadAffForm.eval (Sig.ring r) env₁ qa :=
      evalQuadAff_agree_lt (Sig.ring r) env₂ env₁ qa v₁ hB1 (fun i hi => hPres2 env₁ i hi)
    have hSlot1 : W1.slotEnv r φ = env₁ := extendQuadWorld_slotEnv_self r W' v₁ hLe1 sp₁ hPres1 φ
    have hE2 := hEval2 φ
    rw [hSlot1] at hE2
    rw [hQaPres, hEval1 φ, hE2]

private theorem quadScale_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} (k : Sig.Carrier r)
    {a : QuadGenM (Sig.Carrier r)} {da : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) :
    QuadCompValidAt Sig Φ r W (quadScale (Sig.ring r) k a) (fun φ => (Sig.ring r).mul k (da φ)) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only [quadScale]
  rw [hA]; dsimp only
  refine ⟨hV1, ?_, hWs1, hPres1, ?_⟩
  · refine ⟨by simp [QuadAffForm.scale, AffForm.scale]; exact hB1.1, ?_⟩
    intro t ht
    simp only [QuadAffForm.scale, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact hB1.2 u hu
  · intro φ; rw [QuadAffForm.eval_scale, hEval1 φ]

private theorem quadCommitHub_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} (tag : UInt64)
    {a : QuadGenM (Sig.Carrier r)} {da : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) :
    QuadCompValidAt Sig Φ r W (quadCommitHub (Sig.ring r) tag a) da := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v₁ := by omega
  dsimp only [quadCommitHub]
  rw [hA]; dsimp only
  refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [QuadAffForm.ofAff, AffForm.var, basisCoeffs_len], fun _ h => by cases h⟩
  · apply quadSpillsWellScoped_append W'.ceil sp₁ _ hWs1
    rw [← hV1]
    exact ⟨rfl, hB1, rfl⟩
  · intro env i hi
    rw [execQuadSpills_append]
    simp only [execQuadSpills]
    have hNe : (i == v₁) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact hPres1 env i hi
  · intro φ
    rw [execQuadSpills_append]
    simp only [execQuadSpills, QuadAffForm.eval, QuadAffForm.ofAff, QuadAffForm.evalQuad,
      AffForm.eval_var, beq_self_eq_true, ↓reduceIte, (Sig.ring r).add_zero]
    exact hEval1 φ

private theorem quadEnsureLin_spec {R : Type} (C : CommRingModel R) (tag : UInt64)
    (curVars : Nat) (q : QuadAffForm R curVars) (hBnd : QuadBoundedBy curVars q) :
    let res := quadEnsureLin C tag curVars q
    res.1 = curVars + res.2.1.length ∧
    res.2.2.coeffs.length ≤ res.1 ∧
    QuadSpillsWellScoped curVars res.2.1 ∧
    (∀ env : Nat → R, ∀ i < curVars, execQuadSpills C env res.2.1 i = env i) ∧
    (∀ env : Nat → R, AffForm.eval C (execQuadSpills C env res.2.1) res.2.2 = QuadAffForm.eval C env q) := by
  unfold quadEnsureLin
  cases hQ : q.quadTerms with
  | nil =>
    refine ⟨(Nat.add_zero curVars).symm, hBnd.1, rfl, fun _ _ _ => rfl, ?_⟩
    intro env
    simp only [execQuadSpills, QuadAffForm.eval, hQ, QuadAffForm.evalQuad, C.add_zero]
  | cons t ts =>
    refine ⟨rfl, by simp [AffForm.var, basisCoeffs_len], ⟨rfl, hBnd, rfl⟩, ?_, ?_⟩
    · intro env i hi
      simp only [execQuadSpills]
      have hNe : (i == curVars) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hi)
      simp [hNe]
    · intro env
      simp only [execQuadSpills, AffForm.eval_var, beq_self_eq_true, ↓reduceIte]

private theorem quadMulAuto_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} (tagL tagR : UInt64)
    {a b : QuadGenM (Sig.Carrier r)} {da db : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da) (hb : QuadCompValidAt Sig Φ r W b db) :
    QuadCompValidAt Sig Φ r W (quadMulAuto (Sig.ring r) tagL tagR a b)
      (fun φ => (Sig.ring r).mul (da φ) (db φ)) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v₁, sp₁, qa⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v₁ := by omega
  obtain ⟨hV2, hLenL, hWsL, hPresL, hEvalL⟩ := quadEnsureLin_spec (Sig.ring r) tagL v₁ qa hB1
  rcases hEL : quadEnsureLin (Sig.ring r) tagL v₁ qa with ⟨v₂, spL, linA⟩
  rw [hEL] at hV2 hLenL hWsL hPresL hEvalL
  dsimp only at hV2 hLenL hWsL hPresL hEvalL
  have hLe2 : v₁ ≤ v₂ := by omega
  have hPres1L : ∀ env : Nat → Sig.Carrier r, ∀ i < W'.ceil,
      execQuadSpills (Sig.ring r) env (sp₁ ++ spL) i = env i := by
    intro env i hi
    rw [execQuadSpills_append, hPresL _ i (by omega), hPres1 env i hi]
  let W2 := extendQuadWorld r W' v₂ (Nat.le_trans hLe1 hLe2) (sp₁ ++ spL) hPres1L
  have hExt2 : QuadWorldExt W W2 :=
    quadWorldExt_trans hExt (extendQuadWorld_ext r W' v₂ (Nat.le_trans hLe1 hLe2) (sp₁ ++ spL) hPres1L)
  obtain ⟨hV3, hB3, hWs2, hPres2, hEval2⟩ := hb W2 hExt2
  rcases hB : b v₂ with ⟨v₃, sp₂, qb⟩
  have hCeil2 : W2.ceil = v₂ := rfl
  rw [hCeil2, hB] at hV3 hB3 hWs2 hPres2 hEval2
  dsimp only at hV3 hB3 hWs2 hPres2 hEval2
  have hLe3 : v₂ ≤ v₃ := by omega
  obtain ⟨hV4, hLenR, hWsR, hPresR, hEvalR⟩ := quadEnsureLin_spec (Sig.ring r) tagR v₃ qb hB3
  rcases hER : quadEnsureLin (Sig.ring r) tagR v₃ qb with ⟨v₄, spR, linB⟩
  rw [hER] at hV4 hLenR hWsR hPresR hEvalR
  dsimp only at hV4 hLenR hWsR hPresR hEvalR
  have hLe4 : v₃ ≤ v₄ := by omega
  dsimp only [quadMulAuto]
  rw [hA]; dsimp only; rw [hEL]; dsimp only; rw [hB]; dsimp only; rw [hER]; dsimp only
  refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
  · exact mulAff_bounded (Sig.ring r) v₄ (AffForm.castGrow v₄ linA) linB
      (Nat.le_trans hLenL (Nat.le_trans hLe3 hLe4)) hLenR
  · have hWs1L : QuadSpillsWellScoped W'.ceil (sp₁ ++ spL) :=
      quadSpillsWellScoped_append W'.ceil sp₁ spL hWs1 (hV1 ▸ hWsL)
    have hWs1L2 : QuadSpillsWellScoped W'.ceil (sp₁ ++ spL ++ sp₂) := by
      apply quadSpillsWellScoped_append W'.ceil (sp₁ ++ spL) sp₂ hWs1L
      have hE : W'.ceil + (sp₁ ++ spL).length = v₂ := by simp [List.length_append]; omega
      rwa [hE]
    apply quadSpillsWellScoped_append W'.ceil (sp₁ ++ spL ++ sp₂) spR hWs1L2
    have hE : W'.ceil + (sp₁ ++ spL ++ sp₂).length = v₃ := by simp [List.length_append]; omega
    rwa [hE]
  · intro env i hi
    rw [execQuadSpills_append, execQuadSpills_append, execQuadSpills_append]
    rw [hPresR _ i (by omega), hPres2 _ i (by omega), hPresL _ i (by omega), hPres1 _ i hi]
  · intro φ
    let env₁ := execQuadSpills (Sig.ring r) (W'.slotEnv r φ) sp₁
    let env₂ := execQuadSpills (Sig.ring r) env₁ spL
    let env₃ := execQuadSpills (Sig.ring r) env₂ sp₂
    let env₄ := execQuadSpills (Sig.ring r) env₃ spR
    rw [execQuadSpills_append, execQuadSpills_append, execQuadSpills_append,
        QuadAffForm.eval_mulAff, AffForm.eval_castGrow]
    have hLinAPres : AffForm.eval (Sig.ring r) env₄ linA = AffForm.eval (Sig.ring r) env₂ linA := by
      unfold AffForm.eval
      congr 1
      apply evalLinear_agree_lt (Sig.ring r) env₄ env₂ linA.coeffs 0 v₂ (by omega)
      intro i hi
      exact (hPresR env₃ i (by omega)).trans (hPres2 env₂ i hi)
    have hSlot2 : W2.slotEnv r φ = env₂ := by
      rw [extendQuadWorld_slotEnv_self, execQuadSpills_append]
    have hE2 := hEval2 φ
    rw [hSlot2] at hE2
    rw [hLinAPres, hEvalL env₁, hEval1 φ, hEvalR env₃, hE2]

private theorem quadMk3_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ}
    {a b c : QuadGenM (Sig.Carrier r)} {da db dc : PhiEnv Φ → Sig.Carrier r}
    (ha : QuadCompValidAt Sig Φ r W a da)
    (hb : QuadCompValidAt Sig Φ r W b db)
    (hc : QuadCompValidAt Sig Φ r W c dc) :
    QuadComp3ValidAt Sig Φ r W (quadMk3 a b c) (da, db, dc) := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := ha W' hExt
  rcases hA : a W'.ceil with ⟨v1, sp1, q0⟩
  rw [hA] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v1 := by omega
  let W1 := extendQuadWorld r W' v1 hLe1 sp1 hPres1
  have hExt1 : QuadWorldExt W W1 := quadWorldExt_trans hExt (extendQuadWorld_ext r W' v1 hLe1 sp1 hPres1)
  obtain ⟨hV2, hB2, hWs2, hPres2, hEval2⟩ := hb W1 hExt1
  rcases hB : b v1 with ⟨v2, sp2, q1⟩
  have hC1 : W1.ceil = v1 := rfl
  rw [hC1, hB] at hV2 hB2 hWs2 hPres2 hEval2
  dsimp only at hV2 hB2 hWs2 hPres2 hEval2
  have hLe2 : v1 ≤ v2 := by omega
  let W2 := extendQuadWorld r W1 v2 hLe2 sp2 hPres2
  have hExt2 : QuadWorldExt W W2 := quadWorldExt_trans hExt1 (extendQuadWorld_ext r W1 v2 hLe2 sp2 hPres2)
  obtain ⟨hV3, hB3, hWs3, hPres3, hEval3⟩ := hc W2 hExt2
  rcases hC : c v2 with ⟨v3, sp3, q2⟩
  have hC2 : W2.ceil = v2 := rfl
  rw [hC2, hC] at hV3 hB3 hWs3 hPres3 hEval3
  dsimp only at hV3 hB3 hWs3 hPres3 hEval3
  have hLe3 : v2 ≤ v3 := by omega
  dsimp only [quadMk3]
  rw [hA]; dsimp only; rw [hB]; dsimp only; rw [hC]; dsimp only
  refine ⟨by simp [List.length_append]; omega,
    quadBoundedBy_mono hB1 (Nat.le_trans hLe2 hLe3),
    quadBoundedBy_mono hB2 hLe3,
    hB3, ?_, ?_, ?_⟩
  · have hWs12 := quadSpillsWellScoped_append W'.ceil sp1 sp2 hWs1 (hV1 ▸ hWs2)
    apply quadSpillsWellScoped_append W'.ceil (sp1 ++ sp2) sp3 hWs12
    have hE : W'.ceil + (sp1 ++ sp2).length = v2 := by simp [List.length_append]; omega
    rwa [hE]
  · intro env i hi
    rw [execQuadSpills_append, execQuadSpills_append,
        hPres3 _ i (by omega), hPres2 _ i (by omega), hPres1 env i hi]
  · intro φ
    let env1 := execQuadSpills (Sig.ring r) (W'.slotEnv r φ) sp1
    let env2 := execQuadSpills (Sig.ring r) env1 sp2
    let env3 := execQuadSpills (Sig.ring r) env2 sp3
    have hExec : execQuadSpills (Sig.ring r) (W'.slotEnv r φ) (sp1 ++ sp2 ++ sp3) = env3 := by
      rw [execQuadSpills_append, execQuadSpills_append]
    have hS1 : W1.slotEnv r φ = env1 := extendQuadWorld_slotEnv_self r W' v1 hLe1 sp1 hPres1 φ
    have hS2 : W2.slotEnv r φ = env2 := by
      exact (extendQuadWorld_slotEnv_self r W1 v2 hLe2 sp2 hPres2 φ).trans
        (congrArg (fun env => execQuadSpills (Sig.ring r) env sp2) hS1)
    have hE2 := hEval2 φ
    have hE3 := hEval3 φ
    rw [hS1] at hE2
    rw [hS2] at hE3
    rw [hExec, QuadAffForm.eval_castGrow, QuadAffForm.eval_castGrow]
    have hQ0 : QuadAffForm.eval (Sig.ring r) env3 q0 = QuadAffForm.eval (Sig.ring r) env1 q0 :=
      evalQuadAff_agree_lt (Sig.ring r) env3 env1 q0 v1 hB1
        (fun i hi => (hPres3 env2 i (by omega)).trans (hPres2 env1 i hi))
    have hQ1 : QuadAffForm.eval (Sig.ring r) env3 q1 = QuadAffForm.eval (Sig.ring r) env2 q1 :=
      evalQuadAff_agree_lt (Sig.ring r) env3 env2 q1 v2 hB2 (fun i hi => hPres3 env2 i hi)
    exact ⟨hQ0.trans (hEval1 φ), hQ1.trans hE2, hE3⟩

/-- Closed zero-hypothesis witness for `QuadCompValidAt` on a concrete `quadCommitHub` computation. -/
theorem quadCompValidAt_concrete_witness :
    QuadCompValidAt stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig [])
      (quadCommitHub GF2_64.ringModel 0x42 (quadConst GF2_64.one))
      (fun _ => GF2_64.one) :=
  quadCommitHub_valid stdAlgSig [] StdRegime.gf2_64 0x42
    (quadConst_valid stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig []) GF2_64.one)

/-- Closed zero-hypothesis witness for `QuadComp3ValidAt`. -/
theorem quadComp3ValidAt_concrete_witness :
    QuadComp3ValidAt stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig [])
      (quadMk3 (quadConst GF2_64.one) (quadConst GF2_64.zero) (quadConst GF2_64.one))
      (fun _ => GF2_64.one, fun _ => GF2_64.zero, fun _ => GF2_64.one) :=
  quadMk3_valid stdAlgSig [] StdRegime.gf2_64
    (quadConst_valid stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig []) GF2_64.one)
    (quadConst_valid stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig []) GF2_64.zero)
    (quadConst_valid stdAlgSig [] StdRegime.gf2_64 (initQuadWorld stdAlgSig []) GF2_64.one)

private theorem quadLetHub3_valid (Sig : AlgSig) (Φ : IntCtx Sig) (r : Sig.Regime)
    {W : QuadWorld Sig Φ} (tag : UInt64)
    {rhs : QuadGenM (Sig.Carrier r)} {drhs : PhiEnv Φ → Sig.Carrier r}
    {body : QuadGenM (Sig.Carrier r) → QuadGenM3 (Sig.Carrier r)}
    {dbody : (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r)}
    (hrhs : QuadCompValidAt Sig Φ r W rhs drhs)
    (hbody : ∀ (W1 : QuadWorld Sig Φ), QuadWorldExt W W1 →
      ∀ (x : QuadGenM (Sig.Carrier r)), QuadCompValidAt Sig Φ r W1 x drhs →
        QuadComp3ValidAt Sig Φ r W1 (body x) dbody) :
    QuadComp3ValidAt Sig Φ r W (quadLetHub3 (Sig.ring r) tag rhs body) dbody := by
  intro W' hExt
  obtain ⟨hV1, hB1, hWs1, hPres1, hEval1⟩ := hrhs W' hExt
  rcases hR : rhs W'.ceil with ⟨v₁, sp₁, qRhs⟩
  rw [hR] at hV1 hB1 hWs1 hPres1 hEval1
  dsimp only at hV1 hB1 hWs1 hPres1 hEval1
  have hLe1 : W'.ceil ≤ v₁ := by omega
  let spill : QuadCellSpill (Sig.Carrier r) := { slotIdx := v₁, tagWord := tag, body := qRhs }
  have hPresSp : ∀ env : Nat → Sig.Carrier r, ∀ i < W'.ceil,
      execQuadSpills (Sig.ring r) env (sp₁ ++ [spill]) i = env i := by
    intro env i hi
    rw [execQuadSpills_append]
    simp only [execQuadSpills, spill]
    have hNe : (i == v₁) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact hPres1 env i hi
  let W1 := extendQuadWorld r W' (v₁ + 1) (by omega) (sp₁ ++ [spill]) hPresSp
  have hExt1 : QuadWorldExt W W1 :=
    quadWorldExt_trans hExt (extendQuadWorld_ext r W' (v₁ + 1) (by omega) (sp₁ ++ [spill]) hPresSp)
  have hAtomValid : QuadCompValidAt Sig Φ r W1 (quadAtom (Sig.ring r) v₁) drhs := by
    intro W2 hExt2
    refine ⟨(Nat.add_zero W2.ceil).symm, ?_, rfl, fun _ _ _ => rfl, ?_⟩
    · refine ⟨?_, fun _ h => by cases h⟩
      simp only [quadAtom, QuadAffForm.ofAff, AffForm.var, basisCoeffs_len]
      exact hExt2.1
    · intro φ
      simp only [quadAtom, execQuadSpills, QuadAffForm.eval, QuadAffForm.ofAff, QuadAffForm.evalQuad,
        AffForm.eval_var, (Sig.ring r).add_zero]
      have hW2v1 : W2.slotEnv r φ v₁ = W1.slotEnv r φ v₁ := hExt2.2 r φ v₁ (Nat.lt_succ_self v₁)
      rw [hW2v1, extendQuadWorld_slotEnv_self, execQuadSpills_append]
      simp only [execQuadSpills, spill, beq_self_eq_true, ↓reduceIte]
      exact hEval1 φ
  obtain ⟨hV2, hB0, hB1', hB2', hWs2, hPres2, hEval2⟩ :=
    hbody W1 hExt1 (quadAtom (Sig.ring r) v₁) hAtomValid W1 (quadWorldExt_refl W1)
  rcases hB : body (quadAtom (Sig.ring r) v₁) (v₁ + 1) with ⟨v₂, sp₂, o0, o1, o2⟩
  have hC1 : W1.ceil = v₁ + 1 := rfl
  rw [hC1, hB] at hV2 hB0 hB1' hB2' hWs2 hPres2 hEval2
  dsimp only at hV2 hB0 hB1' hB2' hWs2 hPres2 hEval2
  dsimp only [quadLetHub3]
  rw [hR]; dsimp only; rw [hB]; dsimp only
  refine ⟨by simp [List.length_append]; omega, hB0, hB1', hB2', ?_, ?_, ?_⟩
  · have hWs1s : QuadSpillsWellScoped W'.ceil (sp₁ ++ [spill]) := by
      apply quadSpillsWellScoped_append W'.ceil sp₁ [spill] hWs1
      rw [← hV1]
      exact ⟨rfl, hB1, rfl⟩
    apply quadSpillsWellScoped_append W'.ceil (sp₁ ++ [spill]) sp₂ hWs1s
    have hE : W'.ceil + (sp₁ ++ [spill]).length = v₁ + 1 := by simp [List.length_append]; omega
    rwa [hE]
  · intro env i hi
    rw [execQuadSpills_append, hPres2 _ i (by omega), hPresSp env i hi]
  · intro φ
    have hSlot1 : W1.slotEnv r φ = execQuadSpills (Sig.ring r) (W'.slotEnv r φ) (sp₁ ++ [spill]) :=
      extendQuadWorld_slotEnv_self r W' (v₁ + 1) (by omega) (sp₁ ++ [spill]) hPresSp φ
    have hE2 := hEval2 φ
    rw [hSlot1] at hE2
    simpa only [execQuadSpills_append] using hE2

/-! ## 5. Zero-`.omega`, `.linExact`-Threaded Effect Context & Kovács §3.5 Join-Point Mux (`CmdSem`) -/

/-- Substructural `Δ` context with `k` physically-erased `.zero` slots above ONE live
non-droppable, non-duplicable `.linExact` 64-bit lease/journal token (`0` `.omega` grades!). -/
@[expose] def mkLinTokenDelta (Sig : AlgSig) : Nat → List (BindEntry Sig)
  | 0 => [⟨.word 64, .linExact, .pub⟩]
  | k + 1 => ⟨.word 64, .zero, .pub⟩ :: mkLinTokenDelta Sig k

/-- All-`.zero` shadow context matching the length of `mkLinTokenDelta Sig k`. -/
@[expose] def mkZeroTokenDelta (Sig : AlgSig) : Nat → List (BindEntry Sig)
  | 0 => [⟨.word 64, .zero, .pub⟩]
  | k + 1 => ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k

@[expose] def unusedZeroTokenDelta (Sig : AlgSig) :
    (k : Nat) → UnusedCtx (mkZeroTokenDelta Sig k)
  | 0 => .cons rfl .nil
  | k + 1 => .cons rfl (unusedZeroTokenDelta Sig k)

@[expose] def splitZeroZeroToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkZeroTokenDelta Sig k) (mkZeroTokenDelta Sig k) (mkZeroTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitZeroZeroToken Sig k)

@[expose] def splitZeroLinToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkZeroTokenDelta Sig k) (mkLinTokenDelta Sig k) (mkLinTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitZeroLinToken Sig k)

@[expose] def splitLinZeroToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkLinTokenDelta Sig k) (mkZeroTokenDelta Sig k) (mkLinTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitLinZeroToken Sig k)

/-- Exact-once linear variable consuming the live `.linExact` lease token at depth `k`. -/
@[expose] def linTokenDeltaVar (Sig : AlgSig) :
    (k : Nat) → DeltaVar (mkLinTokenDelta Sig k) (.word 64) .pub
  | 0 => .here (by decide) rfl .nil
  | k + 1 => .there rfl (linTokenDeltaVar Sig k)

/-- Runtime `DeltaEnv` for `mkLinTokenDelta Sig k` holding `k` erased `()` units and `lease : BitVec 64`. -/
@[expose] def mkLinTokenDeltaEnv (Sig : AlgSig) :
    (k : Nat) → BitVec 64 → DeltaEnv (mkLinTokenDelta Sig k)
  | 0, lease => .cons (mkEntryVal (ty := .word 64) (sec := .pub) .linExact lease) .nil
  | k + 1, lease =>
    .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) (mkLinTokenDeltaEnv Sig k lease)

@[expose] def mkZeroTokenDeltaEnv (Sig : AlgSig) :
    (k : Nat) → DeltaEnv (mkZeroTokenDelta Sig k)
  | 0 => .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) .nil
  | k + 1 =>
    .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) (mkZeroTokenDeltaEnv Sig k)

private theorem splitDeltaEnv_splitZeroLinToken (Sig : AlgSig) :
    (k : Nat) → (lease : BitVec 64) →
    splitDeltaEnv (splitZeroLinToken Sig k) (mkLinTokenDeltaEnv Sig k lease) =
      (mkZeroTokenDeltaEnv Sig k, mkLinTokenDeltaEnv Sig k lease)
  | 0, _ => rfl
  | k + 1, lease => by
    have ih := splitDeltaEnv_splitZeroLinToken Sig k lease
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .word 64)
         (g₁ := .zero) (g₂ := .zero) (g := .zero) (sec := .pub) (by decide) (by decide)
         (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64)
       let (e₁, e₂) := splitDeltaEnv (splitZeroLinToken Sig k) (mkLinTokenDeltaEnv Sig k lease)
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) =
      (mkZeroTokenDeltaEnv Sig (k + 1), mkLinTokenDeltaEnv Sig (k + 1) lease)
    rw [ih]; rfl

private theorem splitDeltaEnv_splitLinZeroToken (Sig : AlgSig) :
    (k : Nat) → (lease : BitVec 64) →
    splitDeltaEnv (splitLinZeroToken Sig k) (mkLinTokenDeltaEnv Sig k lease) =
      (mkLinTokenDeltaEnv Sig k lease, mkZeroTokenDeltaEnv Sig k)
  | 0, _ => rfl
  | k + 1, lease => by
    have ih := splitDeltaEnv_splitLinZeroToken Sig k lease
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .word 64)
         (g₁ := .zero) (g₂ := .zero) (g := .zero) (sec := .pub) (by decide) (by decide)
         (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64)
       let (e₁, e₂) := splitDeltaEnv (splitLinZeroToken Sig k) (mkLinTokenDeltaEnv Sig k lease)
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) =
      (mkLinTokenDeltaEnv Sig (k + 1) lease, mkZeroTokenDeltaEnv Sig (k + 1))
    rw [ih]; rfl

private theorem splitDeltaEnv_splitZeroZeroToken (Sig : AlgSig) :
    (k : Nat) →
    splitDeltaEnv (splitZeroZeroToken Sig k) (mkZeroTokenDeltaEnv Sig k) =
      (mkZeroTokenDeltaEnv Sig k, mkZeroTokenDeltaEnv Sig k)
  | 0 => rfl
  | k + 1 => by
    have ih := splitDeltaEnv_splitZeroZeroToken Sig k
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .word 64)
         (g₁ := .zero) (g₂ := .zero) (g := .zero) (sec := .pub) (by decide) (by decide)
         (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64)
       let (e₁, e₂) := splitDeltaEnv (splitZeroZeroToken Sig k) (mkZeroTokenDeltaEnv Sig k)
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) =
      (mkZeroTokenDeltaEnv Sig (k + 1), mkZeroTokenDeltaEnv Sig (k + 1))
    rw [ih]; rfl

private theorem lookupDelta_linTokenDeltaVar (Sig : AlgSig) :
    (k : Nat) → (lease : BitVec 64) →
    lookupDelta (mkLinTokenDeltaEnv Sig k lease) (linTokenDeltaVar Sig k) = lease
  | 0, _ => rfl
  | k + 1, lease => lookupDelta_linTokenDeltaVar Sig k lease

/-- Semantic domain for `.codeCmd`: Wood `2I`-monotone (polymorphic in `PhiLift Φ Φ'`) family of
zero-`.omega`, `.linExact`-threaded `Syntax.Term`s returning `(outputWord, leaseXorJournal)`. -/
abbrev CmdSem (Sig : AlgSig) (Φ : IntCtx Sig) : Type :=
  ∀ (Φ' : IntCtx Sig), PhiLift Φ Φ' → (k : Nat) →
    Term Sig Φ' (mkLinTokenDelta Sig k) 0 0 (.prod (.word 64) (.word 64)) .pub

/-- Mathematical denotation domain for `.codeCmd`: direct state/observation transformer over
`(φ, lease, st)`. -/
abbrev CmdDen (Sig : AlgSig) (Φ : IntCtx Sig) : Type :=
  PhiEnv Φ → BitVec 64 → MachineState → StepOutcome (BitVec 64 × BitVec 64) × StepObs

/-- Agreement of an extended intuitionistic environment `φ' : PhiEnv Φ'` with `φ : PhiEnv Φ`
along a Wood `IntEnv` renaming `w : PhiLift Φ Φ'`. -/
@[expose] def PhiEnvRespects {Sig : AlgSig} {Φ Φ' : IntCtx Sig}
    (w : PhiLift Φ Φ') (φ : PhiEnv Φ) (φ' : PhiEnv Φ') : Prop :=
  ∀ {ty : Ty Sig} {sec : SecrecyLabel} (v : PhiVar Φ ty sec),
    lookupPhi φ' (w v) = lookupPhi φ v

/-- Closed zero-hypothesis witness for `PhiEnvRespects`. -/
theorem phiEnvRespects_concrete_witness :
    PhiEnvRespects (Sig := stdAlgSig) (Φ := []) (Φ' := []) (fun v => v) .nil .nil :=
  fun v => nomatch v

/-- Deterministic `BitVec 64` `xor`/`add` rolling journal mixer. -/
@[expose] def journalMix64 (acc stepTag : BitVec 64) : BitVec 64 :=
  BitVec.add (staticBin .bitXor acc stepTag) 0x9e3779b97f4a7c15#64

theorem journalMix64_eq (acc stepTag : BitVec 64) :
    journalMix64 acc stepTag = BitVec.add (bvXor acc stepTag) 0x9e3779b97f4a7c15#64 := by
  rw [journalMix64, staticBin_eq]
  rfl

/-- Emit a `.lin`-graded `add64` or `xor64` register ALU step preserving the `.linExact` lease token. -/
@[expose] def emitCmdBinReg {Sig : AlgSig} {Φ : IntCtx Sig}
    (op : BvBinOp) (dst s1 s2 : Nat) (cont : CmdSem Sig Φ) : CmdSem Sig Φ :=
  fun Φ' w k =>
    let spRest := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
        (splitZeroLinToken Sig k))
    let spRP := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
        (splitZeroZeroToken Sig k))
    let spBatch := spRP
    let spBin := SplitCtx.cons (g₁ := .zero) (g₂ := .lin) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
        (splitZeroZeroToken Sig k))
    let uZero2 : UnusedCtx (⟨.word 64, .zero, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) :=
      .cons rfl (.cons rfl (unusedZeroTokenDelta Sig k))
    let v1 : DeltaVar (⟨.word 64, .zero, .pub⟩ :: ⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .there rfl (.here rfl rfl (unusedZeroTokenDelta Sig k))
    let v2 : DeltaVar (⟨.word 64, .lin, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (.cons rfl (unusedZeroTokenDelta Sig k))
    let binExpr := Expr.bvBin op spBin (.deltaVar v1) (.deltaVar v2)
    let rwBatch := RegWriteBatch.cons dst spBatch binExpr (.nil uZero2)
    .readReg s1 .lin ⟨by decide, by decide⟩
      (.readReg s2 .lin ⟨by decide, by decide⟩
        (.parCommit spRP spRest rwBatch none (fun _ => uZero2) (cont Φ' w (k + 2))))

/-- Emit a `.lin`-graded `memLoad` + register writeback step preserving the `.linExact` lease token. -/
@[expose] def emitCmdLoad64 {Sig : AlgSig} {Φ : IntCtx Sig}
    (dst addrReg space : Nat) (cont : CmdSem Sig Φ) : CmdSem Sig Φ :=
  fun Φ' w k =>
    let spLoad := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (splitZeroLinToken Sig k)
    let vAddr : DeltaVar (⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (unusedZeroTokenDelta Sig k)
    let spRest := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .zero) (g₂ := .zero) (g := .zero) (by decide) (by decide)
        (splitZeroLinToken Sig k))
    let spRP := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .zero) (g₂ := .zero) (g := .zero) (by decide) (by decide)
        (splitZeroZeroToken Sig k))
    let uZero2 : UnusedCtx (⟨.word 64, .zero, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) :=
      .cons rfl (.cons rfl (unusedZeroTokenDelta Sig k))
    let vLoaded : DeltaVar (⟨.word 64, .lin, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (.cons rfl (unusedZeroTokenDelta Sig k))
    let rwBatch := RegWriteBatch.cons dst spRP (.deltaVar vLoaded) (.nil uZero2)
    .readReg addrReg .lin ⟨by decide, by decide⟩
      (.memLoad space .b8 .lin ⟨by decide, by decide⟩ spLoad (.wordToAddr (.deltaVar vAddr))
        (.parCommit spRP spRest rwBatch none (fun _ => uZero2) (cont Φ' w (k + 2))))

/-- Emit a `.lin`-graded `memStore` step preserving the `.linExact` lease token. -/
@[expose] def emitCmdStore64 {Sig : AlgSig} {Φ : IntCtx Sig}
    (addrReg valReg space : Nat) (cont : CmdSem Sig Φ) : CmdSem Sig Φ :=
  fun Φ' w k =>
    let spRest := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
        (splitZeroLinToken Sig k))
    let spAV := SplitCtx.cons (g₁ := .zero) (g₂ := .lin) (g := .lin) (by decide) (by decide)
      (SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
        (splitZeroZeroToken Sig k))
    let vAddr : DeltaVar (⟨.word 64, .zero, .pub⟩ :: ⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .there rfl (.here rfl rfl (unusedZeroTokenDelta Sig k))
    let vVal : DeltaVar (⟨.word 64, .lin, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (.cons rfl (unusedZeroTokenDelta Sig k))
    .readReg addrReg .lin ⟨by decide, by decide⟩
      (.readReg valReg .lin ⟨by decide, by decide⟩
        (.memStore space .b8 spAV spRest (.wordToAddr (.deltaVar vAddr)) (.deltaVar vVal) (cont Φ' w (k + 2))))

/-- **Kovács (ICFP 2024, §3.5) Join-Point `emitCmdMuxZero64` (`0` Exponential Branch Duplication!):**
Evaluates `.gammaMux` strictly inside `.letPhi` to bind the chosen 64-bit word once in `Φ'`,
commits `dst` once via `.parCommit`, and invokes `cont` **STRICTLY ONCE** (giving $O(|prog|)$
linear circuit size and `countBlindedCommits = 1` for ANY number of `muxZero64` instructions!). -/
@[expose] def emitCmdMuxZero64 {Sig : AlgSig} {Φ : IntCtx Sig}
    (dst condReg zeroReg nonzeroReg : Nat) (cont : CmdSem Sig Φ) : CmdSem Sig Φ :=
  fun Φ' w k =>
    let spMux := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (splitZeroZeroToken Sig k)
    let uZero1 : UnusedCtx (⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) :=
      .cons rfl (unusedZeroTokenDelta Sig k)
    let vCond : DeltaVar (⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (unusedZeroTokenDelta Sig k)
    let condExpr : Expr Sig Φ' (⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) .bool .pub :=
      .bvUlt spMux (.deltaVar vCond) (.litWord 1#64 uZero1)
    let mkBranch (srcReg : Nat) :
        Term Sig Φ' (⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) 0 0 (.word 64) .pub :=
      let vSrc : DeltaVar
          (⟨.word 64, .lin, .pub⟩ :: ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
        .here rfl rfl uZero1
      .readReg srcReg .lin ⟨by decide, by decide⟩ (.ret (Nat.le_refl 0) (.deltaVar vSrc))
    let muxRhs : Term Sig Φ' (mkZeroTokenDelta Sig k) 0 0 (.word 64) .pub :=
      .readReg condReg .lin ⟨by decide, by decide⟩
        (.gammaMux spMux condExpr (mkBranch zeroReg) (mkBranch nonzeroReg))
    let chosenExpr : Expr Sig ((.word 64, .pub) :: Φ') (mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .phiVar (.here rfl) (unusedZeroTokenDelta Sig k)
    let rwBatch := RegWriteBatch.cons dst (splitZeroZeroToken Sig k) chosenExpr
      (.nil (unusedZeroTokenDelta Sig k))
    let w' : PhiLift Φ ((.word 64, .pub) :: Φ') := fun v => .there (w v)
    .letPhi (splitZeroLinToken Sig k) muxRhs
      (.parCommit (splitZeroZeroToken Sig k) (splitZeroLinToken Sig k)
        rwBatch none (fun _ => unusedZeroTokenDelta Sig k)
        (cont ((.word 64, .pub) :: Φ') w' k))

/-- Emit a `Syntax.Term.specCapCheck` capability gate preserving the `.linExact` lease token. -/
@[expose] def emitCmdSpecCapCheck {Sig : AlgSig} {Φ : IntCtx Sig}
    (bank : Nat) (rights : UInt8) (capVar : PhiVar Φ .cap .pub) (onPass : CmdSem Sig Φ) :
    CmdSem Sig Φ :=
  fun Φ' w k =>
    .specCapCheck bank rights (splitZeroLinToken Sig k)
      (.phiVar (w capVar) (unusedZeroTokenDelta Sig k))
      (onPass Φ' w k)

/-- Emit the final Layer-4 `shiftCommit .blindedTwoParty` cut consuming BOTH `reg[outReg]` (at `.lin`)
AND the live `.linExact` lease token (EXACTLY ONCE, XOR-bound with `finalJournal`), binding the
sealed committed cell at grade `.linExact`! -/
@[expose] def emitCmdShiftCommitHiding {Sig : AlgSig} {Φ : IntCtx Sig}
    (outReg : Nat) (tagWord : UInt64) (finalJournal : BitVec 64) : CmdSem Sig Φ :=
  fun Φ' _ k =>
    let spCommit := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (splitLinZeroToken Sig k)
    let spPair := SplitCtx.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
      (splitZeroLinToken Sig k)
    let spXor := SplitCtx.cons (g₁ := .zero) (g₂ := .zero) (g := .zero) (by decide) (by decide)
      (splitLinZeroToken Sig k)
    let uZero1 : UnusedCtx (⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k) :=
      .cons rfl (unusedZeroTokenDelta Sig k)
    let vOut : DeltaVar (⟨.word 64, .lin, .pub⟩ :: mkZeroTokenDelta Sig k) (.word 64) .pub :=
      .here rfl rfl (unusedZeroTokenDelta Sig k)
    let vLease : DeltaVar (⟨.word 64, .zero, .pub⟩ :: mkLinTokenDelta Sig k) (.word 64) .pub :=
      .there rfl (linTokenDeltaVar Sig k)
    let sealExpr : Expr Sig Φ' (⟨.word 64, .lin, .pub⟩ :: mkLinTokenDelta Sig k)
        (.prod (.word 64) (.word 64)) .pub :=
      .pair spPair (.deltaVar vOut)
        (.bvBin .bitXor spXor (.deltaVar vLease) (.litWord finalJournal uZero1))
    let vCom : DeltaVar
        (⟨.downPos (.prod (.word 64) (.word 64)), .linExact, .pub⟩ ::
          ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k)
        (.downPos (.prod (.word 64) (.word 64))) .pub :=
      .here (by decide) rfl uZero1
    .readReg outReg .lin ⟨by decide, by decide⟩
      (.shiftCommit .blindedTwoParty tagWord .linExact ⟨by decide, by decide⟩
        spCommit sealExpr
        (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar vCom))))

private theorem lookupDelta_below_zero {Sig : AlgSig} {Δ : LinCtx Sig}
    {ty : Ty Sig} {sec : SecrecyLabel} (v : DeltaVar Δ ty sec) (δ : DeltaEnv Δ)
    (x : EntryDenote (Sig := Sig) ⟨.word 64, .zero, .pub⟩) :
    lookupDelta (.cons (e := ⟨.word 64, .zero, .pub⟩) x δ) (.there rfl v) = lookupDelta δ v := rfl

private theorem stepObs_append_empty_l (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o; simp [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty]

private theorem stepObs_append_empty_r (o : StepObs) : StepObs.append o StepObs.empty = o := by
  cases o; simp [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty]

private theorem bv64_ult_one_iff_zero (x : BitVec 64) : BitVec.ult x 1#64 = (x == 0#64) := by
  unfold BitVec.ult
  cases h : (x == 0#64) with
  | true =>
    have hx : x = 0#64 := beq_iff_eq.mp h
    subst hx; rfl
  | false =>
    have hNe : x ≠ 0#64 := beq_eq_false_iff_ne.mp h
    have hPos : 0 < x.toNat := by
      cases hNat : x.toNat with
      | zero => exfalso; exact hNe (BitVec.eq_of_toNat_eq hNat)
      | succ _ => exact Nat.succ_pos _
    have hNotLt : ¬ (x.toNat < (1#64 : BitVec 64).toNat) := by
      change ¬ (x.toNat < 1); omega
    exact decide_eq_false hNotLt

/-! ## 6. Unified Higher-Order Mode-`M_s` 2LTT NbE (`HoMTy`, `HoMTerm`, `evalHoM_rel`, `stageHoMCmd_sound`) -/

/-- First-class Mode-`M_s` polymorphic ring dictionary value (vanishes 100% during NbE). -/
structure RingDictVal (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R

@[expose] def RingDictVal.ofModel {R : Type} (C : CommRingModel R) : RingDictVal R where
  zero := C.zero
  one  := C.one
  add  := C.add
  neg  := C.neg
  mul  := C.mul

/-- Rich higher-order Mode-`M_s` type universe (`0` downward functor into `Syntax.Ty`):
supports meta primitives (`mUnit`, `mBool`, `mNat`, `mWord64`), static rings & polymorphic ring
dictionaries (`mRing`, `mRingDict`), products (`mProd`), sums (`mSum`), higher-order functions
(`mArr`), Kovács staged monads (`HoGenM`, `HoStateGenM`, `HoStateT`, `HoWriterT`, `HoReaderT`,
`HoContT`), open-`Φ` object code (`code t`), shared 3-limb algebraic code (`codeAlg3 r`),
and `.linExact`-threaded command code (`codeCmd`). -/
inductive HoMTy (Sig : AlgSig) : Type where
  | mUnit
  | mBool
  | mNat
  | mWord64
  | mRing     (r : Sig.Regime)
  | mRingDict (r : Sig.Regime)
  | mProd     (a b : HoMTy Sig)
  | mSum      (a b : HoMTy Sig)
  | mArr      (dom cod : HoMTy Sig)
  | code      (t : Ty Sig)
  | codeAlg3  (r : Sig.Regime)
  | codeCmd
  /-- Quoted open syntax with its own object world. The host world need not extend it. -/
  | box (Ψ : IntCtx Sig) (Δ : LinCtx Sig) (p q : Nat) (a : Ty Sig) (s : SecrecyLabel)
  deriving DecidableEq

/-- Derived Mode-`M_s` `StateT` monad type (`S ⇒ A × S`), erased completely by NbE. -/
abbrev HoStateT {Sig : AlgSig} (S A : HoMTy Sig) : HoMTy Sig :=
  .mArr S (.mProd A S)

/-- Derived Mode-`M_s` `WriterT` monad type (`A × W`), erased completely by NbE. -/
abbrev HoWriterT {Sig : AlgSig} (W A : HoMTy Sig) : HoMTy Sig :=
  .mProd A W

/-- Derived Mode-`M_s` `ReaderT` monad type (`E ⇒ A`), erased completely by NbE. -/
abbrev HoReaderT {Sig : AlgSig} (E A : HoMTy Sig) : HoMTy Sig :=
  .mArr E A

/-- Derived Mode-`M_s` `ContT` / CPS monad type (`(A ⇒ R) ⇒ R`), erased completely by NbE. -/
abbrev HoContT {Sig : AlgSig} (R A : HoMTy Sig) : HoMTy Sig :=
  .mArr (.mArr A R) R

/-- Kovács (ICFP 2024, §3.2) meta-level CPS code generation monad `Gen A := (A ⇒ codeCmd) ⇒ codeCmd`. -/
abbrev HoGenM {Sig : AlgSig} (A : HoMTy Sig) : HoMTy Sig :=
  HoContT .codeCmd A

/-- Kovács (ICFP 2024, §3.4) meta-level staged state transformer `StateTM S Gen A := S ⇒ Gen (A × S)`. -/
abbrev HoStateGenM {Sig : AlgSig} (S A : HoMTy Sig) : HoMTy Sig :=
  .mArr S (HoGenM (.mProd A S))

/-- Predicate separating strictly meta-level `M_s` types (closures, sums, ring dictionaries, monad
stacks) that have NO representation in `Syntax.Ty` from lifted object code types. -/
@[expose] def HoMTy.isMetaOnly {Sig : AlgSig} : HoMTy Sig → Bool
  | .code _     => false
  | .codeAlg3 _ => false
  | .codeCmd    => false
  | _ => true

/-- Typed de Bruijn variable into a Mode-`M_s` context `Γ : List (HoMTy Sig)`. -/
inductive HoMVar (Sig : AlgSig) : List (HoMTy Sig) → HoMTy Sig → Type where
  | here  {τ : HoMTy Sig} {Γ : List (HoMTy Sig)} : HoMVar Sig (τ :: Γ) τ
  | there {hd τ : HoMTy Sig} {Γ : List (HoMTy Sig)} (v : HoMVar Sig Γ τ) :
      HoMVar Sig (hd :: Γ) τ
  deriving DecidableEq

/-- Intrinsically-typed higher-order Mode-`M_s` 2LTT meta-calculus over open multi-sorted `Φ`. -/
inductive HoMTerm (Sig : AlgSig) (Φ : IntCtx Sig) :
    List (HoMTy Sig) → HoMTy Sig → Type where
  | var {Γ τ} (v : HoMVar Sig Γ τ) : HoMTerm Sig Φ Γ τ
  | litUnit   {Γ} : HoMTerm Sig Φ Γ .mUnit
  | litBool   {Γ} (b : Bool) : HoMTerm Sig Φ Γ .mBool
  | litNat    {Γ} (n : Nat) : HoMTerm Sig Φ Γ .mNat
  | addNat    {Γ} (a b : HoMTerm Sig Φ Γ .mNat) : HoMTerm Sig Φ Γ .mNat
  | litWord64 {Γ} (w : BitVec 64) : HoMTerm Sig Φ Γ .mWord64
  | mixWord64 {Γ} (a b : HoMTerm Sig Φ Γ .mWord64) : HoMTerm Sig Φ Γ .mWord64
  | litRing   {Γ} (r : Sig.Regime) (x : Sig.Carrier r) : HoMTerm Sig Φ Γ (.mRing r)
  | ringDictOf {Γ} (r : Sig.Regime) : HoMTerm Sig Φ Γ (.mRingDict r)
  | dictZero {Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictOne  {Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictAdd  {Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a b : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictNeg  {Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictMul  {Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a b : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | lam {Γ dom cod} (body : HoMTerm Sig Φ (dom :: Γ) cod) : HoMTerm Sig Φ Γ (.mArr dom cod)
  | app {Γ dom cod} (fn : HoMTerm Sig Φ Γ (.mArr dom cod))
      (arg : HoMTerm Sig Φ Γ dom) : HoMTerm Sig Φ Γ cod
  | pair {Γ a b} (fst : HoMTerm Sig Φ Γ a) (snd : HoMTerm Sig Φ Γ b) :
      HoMTerm Sig Φ Γ (.mProd a b)
  | fst {Γ a b} (p : HoMTerm Sig Φ Γ (.mProd a b)) : HoMTerm Sig Φ Γ a
  | snd {Γ a b} (p : HoMTerm Sig Φ Γ (.mProd a b)) : HoMTerm Sig Φ Γ b
  | inl {Γ a b} (x : HoMTerm Sig Φ Γ a) : HoMTerm Sig Φ Γ (.mSum a b)
  | inr {Γ a b} (y : HoMTerm Sig Φ Γ b) : HoMTerm Sig Φ Γ (.mSum a b)
  | caseSum {Γ a b c} (scrut : HoMTerm Sig Φ Γ (.mSum a b))
      (onLeft : HoMTerm Sig Φ (a :: Γ) c) (onRight : HoMTerm Sig Φ (b :: Γ) c) :
      HoMTerm Sig Φ Γ c
  | iteBool {Γ τ} (cond : HoMTerm Sig Φ Γ .mBool)
      (tBr eBr : HoMTerm Sig Φ Γ τ) : HoMTerm Sig Φ Γ τ
  | foldNat {Γ τ} (n : Nat) (init : HoMTerm Sig Φ Γ τ)
      (step : HoMTerm Sig Φ Γ (.mArr τ τ)) : HoMTerm Sig Φ Γ τ
  -- 2LTT Open-`Φ` Algebraic (`Poly_D`) & Pure Object Code Builders:
  | codePhiVar {Γ r} (v : PhiVar Φ (.alg r) .pub) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeConst  {Γ r} (c : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeAdd    {Γ r} (a b : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeNeg    {Γ r} (a : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeSub    {Γ r} (a b : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeScale  {Γ r} (k : HoMTerm Sig Φ Γ (.mRing r))
      (a : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeMulAuto {Γ r} (tagL tagR : UInt64)
      (a b : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeCommitHub {Γ r} (tag : UInt64)
      (a : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.code (.alg r))
  | codeMk3 {Γ r} (a b c : HoMTerm Sig Φ Γ (.code (.alg r))) : HoMTerm Sig Φ Γ (.codeAlg3 r)
  | codeLetHub3 {Γ r} (tag : UInt64)
      (rhs : HoMTerm Sig Φ Γ (.code (.alg r)))
      (body : HoMTerm Sig Φ (.code (.alg r) :: Γ) (.codeAlg3 r)) :
      HoMTerm Sig Φ Γ (.codeAlg3 r)
  /-- Unlike generative code, quotation retains the original syntax and all binder indices. -/
  | boxQuote {Γ Ψ Δ p q a s} (t : Term Sig Ψ Δ p q a s) :
      HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)
  /-- The only residual rewrite is the certified pass. No user callback receives raw syntax. -/
  | boxMap {Γ Ψ Δ p q a s} (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)) :
      HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)
  /-- Fold over the public binder structure. Even a public result may have hidden operands. -/
  | boxInspect {Γ Ψ Δ p q a}
      (f : NatAlgebra Sig) (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a .pub)) :
      HoMTerm Sig Φ Γ .mNat
  | codeQuoteWord {Γ w} (e : Expr Sig Φ [] (.word w) .pub) : HoMTerm Sig Φ Γ (.code (.word w))
  | codeQuoteBool {Γ} (e : Expr Sig Φ [] .bool .pub) : HoMTerm Sig Φ Γ (.code .bool)
  | codeQuoteCap  {Γ} (e : Expr Sig Φ [] .cap .pub) : HoMTerm Sig Φ Γ (.code .cap)
  -- 2LTT Open-`Φ`, `.linExact`-Threaded Effect/Statement Code Combinators:
  | codeCmdAdd64 {Γ} (dst s1 s2 : Nat) (cont : HoMTerm Sig Φ Γ .codeCmd) :
      HoMTerm Sig Φ Γ .codeCmd
  | codeCmdXor64 {Γ} (dst s1 s2 : Nat) (cont : HoMTerm Sig Φ Γ .codeCmd) :
      HoMTerm Sig Φ Γ .codeCmd
  | codeCmdLoad64 {Γ} (dst addrReg space : Nat) (cont : HoMTerm Sig Φ Γ .codeCmd) :
      HoMTerm Sig Φ Γ .codeCmd
  | codeCmdStore64 {Γ} (addrReg valReg space : Nat) (cont : HoMTerm Sig Φ Γ .codeCmd) :
      HoMTerm Sig Φ Γ .codeCmd
  | codeCmdMuxZero64 {Γ} (dst condReg zeroReg nonzeroReg : Nat) (cont : HoMTerm Sig Φ Γ .codeCmd) :
      HoMTerm Sig Φ Γ .codeCmd
  | codeCmdSpecCapCheck {Γ} (bank : Nat) (rights : UInt8) (capVar : PhiVar Φ .cap .pub)
      (onPass : HoMTerm Sig Φ Γ .codeCmd) : HoMTerm Sig Φ Γ .codeCmd
  | codeCmdShiftCommitHiding {Γ} (outReg : Nat) (tagWord : UInt64)
      (finalJournal : HoMTerm Sig Φ Γ .mWord64) : HoMTerm Sig Φ Γ .codeCmd

/-- Semantic domain for `.code t`: `.alg r` uses `QuadGenM`; other object sorts carry quoted `Expr`s. -/
@[expose] def CodeSem (Sig : AlgSig) (Φ : IntCtx Sig) : Ty Sig → Type
  | .alg r => QuadGenM (Sig.Carrier r)
  | t      => Expr Sig Φ [] t .pub

/-- Higher-order Mode-`M_s` NbE semantic domain: closures, sums, ring dictionaries, and Kovács
monad stacks live purely at Mode `M_s` and vanish 100% during normalization into `Syntax.Term`. -/
@[expose] def HoSem (Sig : AlgSig) (Φ : IntCtx Sig) : HoMTy Sig → Type
  | .mUnit       => Unit
  | .mBool       => Bool
  | .mNat        => Nat
  | .mWord64     => BitVec 64
  | .mRing r     => Sig.Carrier r
  | .mRingDict r => RingDictVal (Sig.Carrier r)
  | .mProd a b   => HoSem Sig Φ a × HoSem Sig Φ b
  | .mSum a b    => Sum (HoSem Sig Φ a) (HoSem Sig Φ b)
  | .mArr a b    => HoSem Sig Φ a → HoSem Sig Φ b
  | .code t      => CodeSem Sig Φ t
  | .codeAlg3 r  => QuadGenM3 (Sig.Carrier r)
  | .codeCmd     => CmdSem Sig Φ
  | .box Ψ Δ p q a s => Term Sig Ψ Δ p q a s

inductive HoSemEnv (Sig : AlgSig) (Φ : IntCtx Sig) :
    List (HoMTy Sig) → Type where
  | nil : HoSemEnv Sig Φ []
  | cons {τ : HoMTy Sig} {Γ : List (HoMTy Sig)}
      (v : HoSem Sig Φ τ) (rest : HoSemEnv Sig Φ Γ) : HoSemEnv Sig Φ (τ :: Γ)

@[expose] def lookupHoSem {Sig : AlgSig} {Φ : IntCtx Sig}
    {Γ : List (HoMTy Sig)} {τ : HoMTy Sig} :
    HoSemEnv Sig Φ Γ → HoMVar Sig Γ τ → HoSem Sig Φ τ
  | .cons v _, .here => v
  | .cons _ rest, .there idx => lookupHoSem rest idx

/-- Higher-order Mode-`M_s` NbE evaluator normalizing all lambdas, sums, ring dictionaries,
Kovács `HoGenM`/`HoStateGenM` monad transformers, and static folds completely away at compile time. -/
@[expose] def evalHoM {Sig : AlgSig} {Φ : IntCtx Sig}
    {Γ : List (HoMTy Sig)} {τ : HoMTy Sig}
    (ρ : HoSemEnv Sig Φ Γ) : HoMTerm Sig Φ Γ τ → HoSem Sig Φ τ
  | .var v => lookupHoSem ρ v
  | .litUnit => ()
  | .litBool b => b
  | .litNat n => n
  | .addNat a b => Nat.add (evalHoM ρ a) (evalHoM ρ b)
  | .litWord64 w => w
  | .mixWord64 a b => journalMix64 (evalHoM ρ a) (evalHoM ρ b)
  | .litRing _ x => x
  | .ringDictOf r => RingDictVal.ofModel (Sig.ring r)
  | .dictZero d => (evalHoM ρ d).zero
  | .dictOne d => (evalHoM ρ d).one
  | .dictAdd d a b => (evalHoM ρ d).add (evalHoM ρ a) (evalHoM ρ b)
  | .dictNeg d a => (evalHoM ρ d).neg (evalHoM ρ a)
  | .dictMul d a b => (evalHoM ρ d).mul (evalHoM ρ a) (evalHoM ρ b)
  | .lam body => fun x => evalHoM (.cons x ρ) body
  | .app fn arg => (evalHoM ρ fn) (evalHoM ρ arg)
  | .pair a b => (evalHoM ρ a, evalHoM ρ b)
  | .fst p => (evalHoM ρ p).1
  | .snd p => (evalHoM ρ p).2
  | .inl x => .inl (evalHoM ρ x)
  | .inr y => .inr (evalHoM ρ y)
  | .caseSum scrut onL onR =>
    match evalHoM ρ scrut with
    | .inl x => evalHoM (.cons x ρ) onL
    | .inr y => evalHoM (.cons y ρ) onR
  | .iteBool cond tBr eBr =>
    match evalHoM ρ cond with
    | true => evalHoM ρ tBr
    | false => evalHoM ρ eBr
  | .foldNat n init step => iterateN n (evalHoM ρ step) (evalHoM ρ init)
  | .codePhiVar (r := r) v => quadAtom (Sig.ring r) (phiVarIdx v)
  | .codeConst c => quadConst (evalHoM ρ c)
  | .codeAdd (r := r) a b => quadAdd (Sig.ring r) (evalHoM ρ a) (evalHoM ρ b)
  | .codeNeg (r := r) a => quadNeg (Sig.ring r) (evalHoM ρ a)
  | .codeSub (r := r) a b => quadSub (Sig.ring r) (evalHoM ρ a) (evalHoM ρ b)
  | .codeScale (r := r) k a => quadScale (Sig.ring r) (evalHoM ρ k) (evalHoM ρ a)
  | .codeMulAuto (r := r) tl tr a b => quadMulAuto (Sig.ring r) tl tr (evalHoM ρ a) (evalHoM ρ b)
  | .codeCommitHub (r := r) tag a => quadCommitHub (Sig.ring r) tag (evalHoM ρ a)
  | .codeMk3 a b c => quadMk3 (evalHoM ρ a) (evalHoM ρ b) (evalHoM ρ c)
  | .codeLetHub3 (r := r) tag rhs body =>
    quadLetHub3 (Sig.ring r) tag (evalHoM ρ rhs) (fun x => evalHoM (.cons (τ := .code (.alg r)) x ρ) body)
  | .boxQuote t => t
  | .boxMap x => (optimizeOpenBoxTerm ⟨evalHoM ρ x⟩).unbox
  | .boxInspect f x => foldBoxTerm f (evalHoM ρ x)
  | .codeQuoteWord e => e
  | .codeQuoteBool e => e
  | .codeQuoteCap e => e
  | .codeCmdAdd64 dst s1 s2 cont => emitCmdBinReg .add dst s1 s2 (evalHoM ρ cont)
  | .codeCmdXor64 dst s1 s2 cont => emitCmdBinReg .bitXor dst s1 s2 (evalHoM ρ cont)
  | .codeCmdLoad64 dst ar sp cont => emitCmdLoad64 dst ar sp (evalHoM ρ cont)
  | .codeCmdStore64 ar vr sp cont => emitCmdStore64 ar vr sp (evalHoM ρ cont)
  | .codeCmdMuxZero64 dst c z nz cont => emitCmdMuxZero64 dst c z nz (evalHoM ρ cont)
  | .codeCmdSpecCapCheck bank rights capVar onPass =>
    emitCmdSpecCapCheck bank rights capVar (evalHoM ρ onPass)
  | .codeCmdShiftCommitHiding outReg tagWord j =>
    emitCmdShiftCommitHiding outReg tagWord (evalHoM ρ j)

/-- **2LTT CwF `quote`/`splice` Laws Directly Over `HoMTerm` Constructors (`hom_quote_splice_laws`):**
Quoting a pure `Syntax.Expr` into `HoMTerm` and unstaging via `evalHoM` is the exact identity
(Kovács ICFP 2024 §2.3 `∼⟨t⟩ ≡ t`), while meta-level closures and Kovács staged monads stay strictly
in `isMetaOnly = true` (zero downward functor into `Syntax.Ty`). -/
theorem hom_quote_splice_laws {Sig : AlgSig} {Φ : IntCtx Sig} {w : Nat}
    (eW : Expr Sig Φ [] (.word w) .pub) (eB : Expr Sig Φ [] .bool .pub)
    (eC : Expr Sig Φ [] .cap .pub) :
    evalHoM .nil (HoMTerm.codeQuoteWord eW) = eW ∧
    evalHoM .nil (HoMTerm.codeQuoteBool eB) = eB ∧
    evalHoM .nil (HoMTerm.codeQuoteCap eC) = eC ∧
    HoMTy.isMetaOnly (Sig := Sig) (.mArr (.code (.word w)) (.code (.word w))) = true ∧
    HoMTy.isMetaOnly (Sig := Sig) (HoStateGenM (Sig := Sig) .mWord64 .mUnit) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section PublicInspection

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {Γ : List (HoMTy Sig)}
  {L R Δ : LinCtx Sig} {p q : Nat} {a b : Ty Sig}

/-- Repeated certified optimization followed by an arbitrary public structural fold. -/
@[expose] def inspectAfterMaps (F : NatAlgebra Sig) (n : Nat)
    (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a .pub)) : HoMTerm Sig Φ Γ .mNat :=
  .boxInspect F (.foldNat n x (.lam (.boxMap (.var .here))))

private theorem iterateN_step {X : Type} (n : Nat) (f : X → X) (x : X) :
    iterateN (n + 1) f x = iterateN n f (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- A hidden right-hand side cannot be read, even when a public result is
optimized repeatedly before being inspected. Both the body and the algebra
are arbitrary. The two expressions need not have the same syntax or value. -/
theorem inspectAfterMaps_hidden_need (ρ : HoSemEnv Sig Φ Γ) (F : NatAlgebra Sig)
    (n : Nat) (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot) (sp : SplitCtx L R Δ)
    (x y : Expr Sig Ψ L a .hid) (k : Term Sig Ψ (⟨a, g, .hid⟩ :: R) p q b .pub) :
    evalHoM ρ (inspectAfterMaps F n (.boxQuote (.letNeed g hg sp x k))) =
      evalHoM ρ (inspectAfterMaps F n (.boxQuote (.letNeed g hg sp y k))) := by
  change foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.letNeed g hg sp x k)) =
    foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.letNeed g hg sp y k))
  induction n generalizing x y k with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_step, iterateN_step]
    exact ih (elimBoxExpr optimize (.refl Ψ) x) (elimBoxExpr optimize (.refl Ψ) y)
      (walk optimize (.refl Ψ) k)

/-- The optimizer only selects branches on public literals. Hidden tests with
the same footprint stay indistinguishable to every public algebra. -/
theorem inspectAfterMaps_hidden_mux (ρ : HoSemEnv Sig Φ Γ) (F : NatAlgebra Sig)
    (n : Nat) (sp : SplitCtx L R Δ) (x y : Expr Sig Ψ L .bool .hid)
    (yes no : Term Sig Ψ R p q b .pub) :
    evalHoM ρ (inspectAfterMaps F n (.boxQuote (.gammaMux sp x yes no))) =
      evalHoM ρ (inspectAfterMaps F n (.boxQuote (.gammaMux sp y yes no))) := by
  change foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.gammaMux sp x yes no)) =
    foldBoxTerm F (iterateN n (walk optimize (.refl Ψ)) (.gammaMux sp y yes no))
  induction n generalizing x y yes no with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_step, iterateN_step]
    exact ih (elimBoxExpr optimize (.refl Ψ) x) (elimBoxExpr optimize (.refl Ψ) y)
      (walk optimize (.refl Ψ) yes) (walk optimize (.refl Ψ) no)

end PublicInspection

/-- Direct mathematical denotation domain for `HoMTy`. -/
@[expose] def HoDen (Sig : AlgSig) (Φ : IntCtx Sig) : HoMTy Sig → Type
  | .mUnit       => Unit
  | .mBool       => Bool
  | .mNat        => Nat
  | .mWord64     => BitVec 64
  | .mRing r     => Sig.Carrier r
  | .mRingDict r => RingDictVal (Sig.Carrier r)
  | .mProd a b   => HoDen Sig Φ a × HoDen Sig Φ b
  | .mSum a b    => Sum (HoDen Sig Φ a) (HoDen Sig Φ b)
  | .mArr a b    => HoDen Sig Φ a → HoDen Sig Φ b
  | .code t      => PhiEnv Φ → t.denote
  | .codeAlg3 r  => (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r) × (PhiEnv Φ → Sig.Carrier r)
  | .codeCmd     => CmdDen Sig Φ
  | .box Ψ Δ p q a s => Term Sig Ψ Δ p q a s

inductive HoDenEnv (Sig : AlgSig) (Φ : IntCtx Sig) :
    List (HoMTy Sig) → Type where
  | nil : HoDenEnv Sig Φ []
  | cons {τ : HoMTy Sig} {Γ : List (HoMTy Sig)}
      (v : HoDen Sig Φ τ) (rest : HoDenEnv Sig Φ Γ) : HoDenEnv Sig Φ (τ :: Γ)

@[expose] def lookupHoDen {Sig : AlgSig} {Φ : IntCtx Sig}
    {Γ : List (HoMTy Sig)} {τ : HoMTy Sig} :
    HoDenEnv Sig Φ Γ → HoMVar Sig Γ τ → HoDen Sig Φ τ
  | .cons v _, .here => v
  | .cons _ rest, .there idx => lookupHoDen rest idx

/-- Direct mathematical denotation of a higher-order `HoMTerm Sig Φ Γ τ` (`evalExpr` uncorrupted). -/
@[expose] def denoteHoM {Sig : AlgSig} {Φ : IntCtx Sig}
    {Γ : List (HoMTy Sig)} {τ : HoMTy Sig}
    (ρ : HoDenEnv Sig Φ Γ) : HoMTerm Sig Φ Γ τ → HoDen Sig Φ τ
  | .var v => lookupHoDen ρ v
  | .litUnit => ()
  | .litBool b => b
  | .litNat n => n
  | .addNat a b => Nat.add (denoteHoM ρ a) (denoteHoM ρ b)
  | .litWord64 w => w
  | .mixWord64 a b => journalMix64 (denoteHoM ρ a) (denoteHoM ρ b)
  | .litRing _ x => x
  | .ringDictOf r => RingDictVal.ofModel (Sig.ring r)
  | .dictZero d => (denoteHoM ρ d).zero
  | .dictOne d => (denoteHoM ρ d).one
  | .dictAdd d a b => (denoteHoM ρ d).add (denoteHoM ρ a) (denoteHoM ρ b)
  | .dictNeg d a => (denoteHoM ρ d).neg (denoteHoM ρ a)
  | .dictMul d a b => (denoteHoM ρ d).mul (denoteHoM ρ a) (denoteHoM ρ b)
  | .lam body => fun x => denoteHoM (.cons x ρ) body
  | .app fn arg => (denoteHoM ρ fn) (denoteHoM ρ arg)
  | .pair a b => (denoteHoM ρ a, denoteHoM ρ b)
  | .fst p => (denoteHoM ρ p).1
  | .snd p => (denoteHoM ρ p).2
  | .inl x => .inl (denoteHoM ρ x)
  | .inr y => .inr (denoteHoM ρ y)
  | .caseSum scrut onL onR =>
    match denoteHoM ρ scrut with
    | .inl x => denoteHoM (.cons x ρ) onL
    | .inr y => denoteHoM (.cons y ρ) onR
  | .iteBool cond tBr eBr =>
    match denoteHoM ρ cond with
    | true => denoteHoM ρ tBr
    | false => denoteHoM ρ eBr
  | .foldNat n init step => iterateN n (denoteHoM ρ step) (denoteHoM ρ init)
  | .codePhiVar v => fun φ => lookupPhi φ v
  | .codeConst c => fun _ => denoteHoM ρ c
  | .codeAdd (r := r) a b => fun φ => (Sig.ring r).add (denoteHoM ρ a φ) (denoteHoM ρ b φ)
  | .codeNeg (r := r) a => fun φ => (Sig.ring r).neg (denoteHoM ρ a φ)
  | .codeSub (r := r) a b => fun φ => (Sig.ring r).add (denoteHoM ρ a φ) ((Sig.ring r).neg (denoteHoM ρ b φ))
  | .codeScale (r := r) k a => fun φ => (Sig.ring r).mul (denoteHoM ρ k) (denoteHoM ρ a φ)
  | .codeMulAuto (r := r) _ _ a b => fun φ => (Sig.ring r).mul (denoteHoM ρ a φ) (denoteHoM ρ b φ)
  | .codeCommitHub _ a => denoteHoM ρ a
  | .codeMk3 a b c => (denoteHoM ρ a, denoteHoM ρ b, denoteHoM ρ c)
  | .codeLetHub3 _ rhs body => denoteHoM (.cons (denoteHoM ρ rhs) ρ) body
  | .boxQuote t => t
  | .boxMap x => (optimizeOpenBoxTerm ⟨denoteHoM ρ x⟩).unbox
  | .boxInspect f x => foldBoxTerm f (denoteHoM ρ x)
  | .codeQuoteWord e => fun φ => evalExpr φ .nil e
  | .codeQuoteBool e => fun φ => evalExpr φ .nil e
  | .codeQuoteCap e => fun φ => evalExpr φ .nil e
  | .codeCmdAdd64 dst s1 s2 cont =>
    fun φ lease st =>
      let v := BitVec.add (st.regs s1) (st.regs s2)
      let st' := { st with regs := fun q => if q == dst then v else st.regs q }
      denoteHoM ρ cont φ lease st'
  | .codeCmdXor64 dst s1 s2 cont =>
    fun φ lease st =>
      let v := bvXor (st.regs s1) (st.regs s2)
      let st' := { st with regs := fun q => if q == dst then v else st.regs q }
      denoteHoM ρ cont φ lease st'
  | .codeCmdLoad64 dst addrReg space cont =>
    fun φ lease st =>
      if st.meter == 0 then
        (.trapped .outOfMeter st, StepObs.empty)
      else
        let a := st.regs addrReg
        let loaded := st.mem space a
        let st' := { st with regs := fun q => if q == dst then loaded else st.regs q, meter := st.meter - 1 }
        let ev : MemAccess := { space := space, addr := a, byteCount := 8, isWrite := false }
        let (out, obs) := denoteHoM ρ cont φ lease st'
        (out, StepObs.append { StepObs.empty with memAccesses := [ev] } obs)
  | .codeCmdStore64 addrReg valReg space cont =>
    fun φ lease st =>
      if st.meter == 0 then
        (.trapped .outOfMeter st, StepObs.empty)
      else
        let a := st.regs addrReg
        let w := st.regs valReg
        let st' := { st with mem := fun spc adr => if spc == space && adr == a then w else st.mem spc adr,
                             meter := st.meter - 1 }
        let ev : MemAccess := { space := space, addr := a, byteCount := 8, isWrite := true }
        let (out, obs) := denoteHoM ρ cont φ lease st'
        (out, StepObs.append { StepObs.empty with memAccesses := [ev] } obs)
  | .codeCmdMuxZero64 dst condReg zeroReg nonzeroReg cont =>
    fun φ lease st =>
      let chosen := if st.regs condReg == 0#64 then st.regs zeroReg else st.regs nonzeroReg
      let st' := { st with regs := fun q => if q == dst then chosen else st.regs q }
      denoteHoM ρ cont φ lease st'
  | .codeCmdSpecCapCheck bank rights capVar onPass =>
    fun φ lease st =>
      let c := lookupPhi φ capVar
      if c.bankId == bank && (u8And c.rightsBits rights == rights) then
        denoteHoM ρ onPass φ lease st
      else
        (.trapped .capFault st, StepObs.empty)
  | .codeCmdShiftCommitHiding outReg tagWord j =>
    fun _ lease st =>
      let outVal := st.regs outReg
      let sealWord := bvXor lease (denoteHoM ρ j)
      let payload := (Ty.prod (Sig := Sig) (.word 64) (.word 64)).encodeWords (outVal, sealWord)
      let absorbed := st.blindCommit tagWord 0 .blindedTwoParty payload (st.padTape st.blindNonce)
      let st' := { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
      (.ok (outVal, sealWord) st', { StepObs.empty with transcriptCount := absorbed.length })

/-- Logical relation on `.code t` at Kripke world `W`. -/
@[expose] def RelHoCode (Sig : AlgSig) (Φ : IntCtx Sig) (W : QuadWorld Sig Φ) :
    (t : Ty Sig) → CodeSem Sig Φ t → (PhiEnv Φ → t.denote) → Prop
  | .alg r, s, d => QuadCompValidAt Sig Φ r W s d
  | .unit, s, d | .bool, s, d | .word _, s, d | .addr, s, d | .cap, s, d
  | .prod _ _, s, d | .sum _ _, s, d | .downPos _, s, d | .upNeg _, s, d
  | .sharedNeed _, s, d | .coCut _ _, s, d => ∀ φ : PhiEnv Φ, evalExpr φ .nil s = d φ

/-- Logical relation on `.codeCmd` (Wood `2I`-monotone across all `PhiLift Φ Φ'`). -/
@[expose] def RelHoCmd (Sig : AlgSig) (Φ : IntCtx Sig)
    (sem : CmdSem Sig Φ) (den : CmdDen Sig Φ) : Prop :=
  ∀ (Φ' : IntCtx Sig) (w : PhiLift Φ Φ') (k : Nat)
    (φ : PhiEnv Φ) (φ' : PhiEnv Φ'),
    PhiEnvRespects w φ φ' →
    ∀ (lease : BitVec 64) (st : MachineState),
      evalSem φ' (mkLinTokenDeltaEnv Sig k lease) st (sem Φ' w k) = den φ lease st

/-- Kripke logical relation `RelHoM` across all higher-order `HoMTy`s at world `W`. -/
@[expose] def RelHoM (Sig : AlgSig) (Φ : IntCtx Sig) (W : QuadWorld Sig Φ) :
    (τ : HoMTy Sig) → HoSem Sig Φ τ → HoDen Sig Φ τ → Prop
  | .mUnit, s, d => s = d
  | .mBool, s, d => s = d
  | .mNat, s, d => s = d
  | .mWord64, s, d => s = d
  | .mRing _, s, d => s = d
  | .mRingDict _, s, d => s = d
  | .mProd a b, s, d => RelHoM Sig Φ W a s.1 d.1 ∧ RelHoM Sig Φ W b s.2 d.2
  | .mSum a b, s, d =>
    match s, d with
    | .inl sx, .inl dx => RelHoM Sig Φ W a sx dx
    | .inr sy, .inr dy => RelHoM Sig Φ W b sy dy
    | _, _ => False
  | .mArr a b, f, g =>
    ∀ (W' : QuadWorld Sig Φ), QuadWorldExt W W' →
      ∀ x y, RelHoM Sig Φ W' a x y → RelHoM Sig Φ W' b (f x) (g y)
  | .code t, s, d => RelHoCode Sig Φ W t s d
  | .codeAlg3 r, s, d => QuadComp3ValidAt Sig Φ r W s d
  | .codeCmd, s, d => RelHoCmd Sig Φ s d
  | .box .., s, d => s = d

@[expose] def RelHoEnv (Sig : AlgSig) (Φ : IntCtx Sig) (W : QuadWorld Sig Φ) :
    {Γ : List (HoMTy Sig)} → HoSemEnv Sig Φ Γ → HoDenEnv Sig Φ Γ → Prop
  | [], .nil, .nil => W.ceil = W.ceil
  | τ :: _, .cons s ss, .cons d ds => RelHoM Sig Φ W τ s d ∧ RelHoEnv Sig Φ W ss ds

/-- Closed zero-hypothesis witness for `RelHoCode`. -/
theorem relHoCode_concrete_witness :
    RelHoCode stdAlgSig [] (initQuadWorld stdAlgSig []) (.alg StdRegime.gf2_64)
      (quadCommitHub GF2_64.ringModel 0x42 (quadConst GF2_64.one))
      (fun _ => GF2_64.one) :=
  quadCompValidAt_concrete_witness

/-- Closed zero-hypothesis witness for `RelHoCmd`. -/
theorem relHoCmd_concrete_witness :
    RelHoCmd stdAlgSig []
      (emitCmdShiftCommitHiding 0 0x42 0#64)
      (fun _ lease st =>
        let outVal := st.regs 0
        let sealWord := bvXor lease 0#64
        let payload := (Ty.prod (Sig := stdAlgSig) (.word 64) (.word 64)).encodeWords (outVal, sealWord)
        let absorbed := st.blindCommit 0x42 0 .blindedTwoParty payload (st.padTape st.blindNonce)
        let st' := { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
        (.ok (outVal, sealWord) st', { StepObs.empty with transcriptCount := absorbed.length })) := by
  intro Φ' w k φ φ' _ lease st
  simp only [emitCmdShiftCommitHiding, evalSem, splitDeltaEnv, splitDeltaEnv_splitLinZeroToken,
    splitDeltaEnv_splitZeroLinToken, evalExpr, evalBvBin, lookupDelta_below_zero, lookupDelta_linTokenDeltaVar,
    show (CommitHolder.blindedTwoParty == CommitHolder.localProver) = false from rfl,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, stepObs_append_empty_r]
  rfl

/-- Closed zero-hypothesis witness for `RelHoM`. -/
theorem relHoM_concrete_witness :
    RelHoM stdAlgSig [] (initQuadWorld stdAlgSig [])
      (.mArr (.code (.alg StdRegime.gf2_64)) (.code (.alg StdRegime.gf2_64)))
      (fun x => quadCommitHub GF2_64.ringModel 0x42 x)
      (fun d => d) :=
  fun _ _ _ _ hxy => quadCommitHub_valid stdAlgSig [] StdRegime.gf2_64 0x42 hxy

/-- Closed zero-hypothesis witness for `RelHoEnv`. -/
theorem relHoEnv_concrete_witness :
    RelHoEnv stdAlgSig [] (initQuadWorld stdAlgSig [])
      (HoSemEnv.cons (Sig := stdAlgSig) (Φ := []) (τ := .mRingDict StdRegime.gf2_64)
        (RingDictVal.ofModel GF2_64.ringModel) .nil)
      (HoDenEnv.cons (Sig := stdAlgSig) (Φ := []) (τ := .mRingDict StdRegime.gf2_64)
        (RingDictVal.ofModel GF2_64.ringModel) .nil) :=
  ⟨rfl, rfl⟩

private theorem relHoCode_mono {Sig : AlgSig} {Φ : IntCtx Sig}
    {W₁ W₂ : QuadWorld Sig Φ} (hExt : QuadWorldExt W₁ W₂) :
    (t : Ty Sig) → {s : CodeSem Sig Φ t} → {d : PhiEnv Φ → t.denote} →
    RelHoCode Sig Φ W₁ t s d → RelHoCode Sig Φ W₂ t s d
  | .alg _, _, _, h => fun W₃ h23 => h W₃ (quadWorldExt_trans hExt h23)
  | .unit, _, _, h | .bool, _, _, h | .word _, _, _, h | .addr, _, _, h | .cap, _, _, h
  | .prod _ _, _, _, h | .sum _ _, _, _, h | .downPos _, _, _, h | .upNeg _, _, _, h
  | .sharedNeed _, _, _, h | .coCut _ _, _, _, h => h

private theorem relHoM_mono {Sig : AlgSig} {Φ : IntCtx Sig}
    {W₁ W₂ : QuadWorld Sig Φ} (hExt : QuadWorldExt W₁ W₂) :
    (τ : HoMTy Sig) → {s : HoSem Sig Φ τ} → {d : HoDen Sig Φ τ} →
    RelHoM Sig Φ W₁ τ s d → RelHoM Sig Φ W₂ τ s d
  | .mUnit, _, _, h => h
  | .mBool, _, _, h => h
  | .mNat, _, _, h => h
  | .mWord64, _, _, h => h
  | .mRing _, _, _, h => h
  | .mRingDict _, _, _, h => h
  | .mProd a b, _, _, h => ⟨relHoM_mono hExt a h.1, relHoM_mono hExt b h.2⟩
  | .mSum a b, s, d, h => by
    cases s <;> cases d
    · exact relHoM_mono hExt a h
    · exact False.elim h
    · exact False.elim h
    · exact relHoM_mono hExt b h
  | .mArr _ _, _, _, h => fun W₃ h23 => h W₃ (quadWorldExt_trans hExt h23)
  | .code t, _, _, h => relHoCode_mono hExt t h
  | .codeAlg3 _, _, _, h => fun W₃ h23 => h W₃ (quadWorldExt_trans hExt h23)
  | .codeCmd, _, _, h => h
  | .box .., _, _, h => h

private theorem relHoEnv_mono {Sig : AlgSig} {Φ : IntCtx Sig}
    {W₁ W₂ : QuadWorld Sig Φ} (hExt : QuadWorldExt W₁ W₂) :
    {Γ : List (HoMTy Sig)} → {ρs : HoSemEnv Sig Φ Γ} → {ρd : HoDenEnv Sig Φ Γ} →
    RelHoEnv Sig Φ W₁ ρs ρd → RelHoEnv Sig Φ W₂ ρs ρd
  | [], .nil, .nil, _ => rfl
  | τ :: _, .cons _ _, .cons _ _, h => ⟨relHoM_mono hExt τ h.1, relHoEnv_mono hExt h.2⟩

private theorem relHoEnv_lookup {Sig : AlgSig} {Φ : IntCtx Sig} {W : QuadWorld Sig Φ} :
    {Γ : List (HoMTy Sig)} → {τ : HoMTy Sig} →
    (ρs : HoSemEnv Sig Φ Γ) → (ρd : HoDenEnv Sig Φ Γ) →
    RelHoEnv Sig Φ W ρs ρd → (v : HoMVar Sig Γ τ) →
    RelHoM Sig Φ W τ (lookupHoSem ρs v) (lookupHoDen ρd v)
  | _ :: _, _, .cons _ _, .cons _ _, hRel, .here => hRel.1
  | _ :: _, _, .cons _ rs, .cons _ rd, hRel, .there v => relHoEnv_lookup rs rd hRel.2 v

private theorem iterateN_relHoM {Sig : AlgSig} {Φ : IntCtx Sig} {W : QuadWorld Sig Φ} {τ : HoMTy Sig} :
    (n : Nat) → {fs : HoSem Sig Φ τ → HoSem Sig Φ τ} → {fd : HoDen Sig Φ τ → HoDen Sig Φ τ} →
    (∀ x y, RelHoM Sig Φ W τ x y → RelHoM Sig Φ W τ (fs x) (fd y)) →
    {xs : HoSem Sig Φ τ} → {xd : HoDen Sig Φ τ} →
    RelHoM Sig Φ W τ xs xd →
    RelHoM Sig Φ W τ (iterateN n fs xs) (iterateN n fd xd)
  | 0, _, _, _, _, _, hInit => hInit
  | n + 1, _, _, hStep, _, _, hInit => hStep _ _ (iterateN_relHoM n hStep hInit)

/-- **Unified Fundamental Theorem of Higher-Order Mode-`M_s` 2LTT NbE (`evalHoM_rel`):**
Proved ONCE for ALL `HoMTerm`s — covering `Poly_D` algebraic staging (`code (.alg r)`),
shared Kovács §3.2 let-insertion (`codeLetHub3` / `codeAlg3 r`), AND `.linExact`-threaded
join-point effect staging (`codeCmd`) across arbitrary higher-order lambdas, sums, ring
dictionaries, and Kovács `HoGenM`/`HoStateGenM` monad transformer towers! -/
theorem evalHoM_rel {Sig : AlgSig} {Φ : IntCtx Sig}
    {Γ : List (HoMTy Sig)} {τ : HoMTy Sig} (t : HoMTerm Sig Φ Γ τ) :
    ∀ (W : QuadWorld Sig Φ) (ρs : HoSemEnv Sig Φ Γ) (ρd : HoDenEnv Sig Φ Γ),
      RelHoEnv Sig Φ W ρs ρd →
      RelHoM Sig Φ W τ (evalHoM ρs t) (denoteHoM ρd t) := by
  induction t with
  | var v => intro W ρs ρd hEnv; exact relHoEnv_lookup ρs ρd hEnv v
  | litUnit => intro _ _ _ _; rfl
  | litBool _ => intro _ _ _ _; rfl
  | litNat _ => intro _ _ _ _; rfl
  | addNat _ _ iha ihb =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [iha W ρs ρd hEnv, ihb W ρs ρd hEnv]
  | litWord64 _ => intro _ _ _ _; rfl
  | mixWord64 _ _ iha ihb =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [iha W ρs ρd hEnv, ihb W ρs ρd hEnv]
  | litRing _ _ => intro _ _ _ _; rfl
  | ringDictOf _ => intro _ _ _ _; rfl
  | dictZero _ ih =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [ih W ρs ρd hEnv]
  | dictOne _ ih =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [ih W ρs ρd hEnv]
  | dictAdd _ _ _ ihd iha ihb =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [ihd W ρs ρd hEnv, iha W ρs ρd hEnv, ihb W ρs ρd hEnv]
  | dictNeg _ _ ihd iha =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [ihd W ρs ρd hEnv, iha W ρs ρd hEnv]
  | dictMul _ _ _ ihd iha ihb =>
    intro W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM]
    rw [ihd W ρs ρd hEnv, iha W ρs ρd hEnv, ihb W ρs ρd hEnv]
  | lam _ ih =>
    intro W ρs ρd hEnv W' hExt x y hxy
    exact ih W' (.cons x ρs) (.cons y ρd) ⟨hxy, relHoEnv_mono hExt hEnv⟩
  | app _ _ ihf iha =>
    intro W ρs ρd hEnv
    exact ihf W ρs ρd hEnv W (quadWorldExt_refl W) _ _ (iha W ρs ρd hEnv)
  | pair _ _ iha ihb =>
    intro W ρs ρd hEnv
    exact ⟨iha W ρs ρd hEnv, ihb W ρs ρd hEnv⟩
  | fst _ ih => intro W ρs ρd hEnv; exact (ih W ρs ρd hEnv).1
  | snd _ ih => intro W ρs ρd hEnv; exact (ih W ρs ρd hEnv).2
  | inl _ ih => intro W ρs ρd hEnv; exact ih W ρs ρd hEnv
  | inr _ ih => intro W ρs ρd hEnv; exact ih W ρs ρd hEnv
  | caseSum scrut onL onR ihs ihl ihr =>
    intro W ρs ρd hEnv
    have hs := ihs W ρs ρd hEnv
    simp only [evalHoM, denoteHoM]
    cases hsVal : evalHoM ρs scrut with
    | inl sx =>
      cases hdVal : denoteHoM ρd scrut with
      | inl dx =>
        rw [hsVal, hdVal] at hs
        exact ihl W (.cons sx ρs) (.cons dx ρd) ⟨hs, hEnv⟩
      | inr dy =>
        rw [hsVal, hdVal] at hs
        exact False.elim hs
    | inr sy =>
      cases hdVal : denoteHoM ρd scrut with
      | inl dx =>
        rw [hsVal, hdVal] at hs
        exact False.elim hs
      | inr dy =>
        rw [hsVal, hdVal] at hs
        exact ihr W (.cons sy ρs) (.cons dy ρd) ⟨hs, hEnv⟩
  | iteBool cond tBr eBr ihc iht ihe =>
    intro W ρs ρd hEnv
    have hc : evalHoM ρs cond = denoteHoM ρd cond := ihc W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, hc]
    cases denoteHoM ρd cond with
    | true => exact iht W ρs ρd hEnv
    | false => exact ihe W ρs ρd hEnv
  | foldNat n _ _ ihi ihs =>
    intro W ρs ρd hEnv
    exact iterateN_relHoM n (ihs W ρs ρd hEnv W (quadWorldExt_refl W)) (ihi W ρs ρd hEnv)
  | codePhiVar v =>
    intro W _ _ _
    exact quadPhiVar_valid Sig Φ _ W v
  | codeConst c ih =>
    intro W ρs ρd hEnv
    have hc : evalHoM ρs c = denoteHoM ρd c := ih W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM, RelHoCode, hc]
    exact quadConst_valid Sig Φ _ W _
  | codeAdd _ _ iha ihb =>
    intro W ρs ρd hEnv
    exact quadAdd_valid Sig Φ _ (iha W ρs ρd hEnv) (ihb W ρs ρd hEnv)
  | codeNeg _ ih =>
    intro W ρs ρd hEnv
    exact quadNeg_valid Sig Φ _ (ih W ρs ρd hEnv)
  | codeSub _ _ iha ihb =>
    intro W ρs ρd hEnv
    exact quadSub_valid Sig Φ _ (iha W ρs ρd hEnv) (ihb W ρs ρd hEnv)
  | codeScale k a ihk iha =>
    intro W ρs ρd hEnv
    have hk : evalHoM ρs k = denoteHoM ρd k := ihk W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, RelHoM, RelHoCode, hk]
    exact quadScale_valid Sig Φ _ _ (iha W ρs ρd hEnv)
  | codeMulAuto tl tr _ _ iha ihb =>
    intro W ρs ρd hEnv
    exact quadMulAuto_valid Sig Φ _ tl tr (iha W ρs ρd hEnv) (ihb W ρs ρd hEnv)
  | codeCommitHub tag _ ih =>
    intro W ρs ρd hEnv
    exact quadCommitHub_valid Sig Φ _ tag (ih W ρs ρd hEnv)
  | codeMk3 _ _ _ iha ihb ihc =>
    intro W ρs ρd hEnv
    exact quadMk3_valid Sig Φ _ (iha W ρs ρd hEnv) (ihb W ρs ρd hEnv) (ihc W ρs ρd hEnv)
  | @codeLetHub3 Γ r tag rhs body ihr ihb =>
    intro W ρs ρd hEnv
    exact quadLetHub3_valid Sig Φ r tag
      (body := fun x => evalHoM (.cons (τ := .code (.alg r)) x ρs) body)
      (dbody := denoteHoM (.cons (denoteHoM ρd rhs) ρd) body) (ihr W ρs ρd hEnv)
      (fun W1 hExt1 x hx => ihb W1 (.cons x ρs) (.cons (denoteHoM ρd rhs) ρd)
        ⟨hx, relHoEnv_mono hExt1 hEnv⟩)
  | boxQuote _ => intro _ _ _ _; rfl
  | boxMap _ ih =>
    intro W ρs ρd hEnv
    exact congrArg (walk optimize (.refl _)) (ih W ρs ρd hEnv)
  | boxInspect f _ ih =>
    intro W ρs ρd hEnv
    exact congrArg (foldBoxTerm f) (ih W ρs ρd hEnv)
  | codeQuoteWord _ => intro _ _ _ _ _; rfl
  | codeQuoteBool _ => intro _ _ _ _ _; rfl
  | codeQuoteCap _ => intro _ _ _ _ _; rfl
  | codeCmdAdd64 dst s1 s2 cont ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdBinReg, evalSem, splitDeltaEnv,
      splitDeltaEnv_splitZeroLinToken, splitDeltaEnv_splitZeroZeroToken,
      evalExpr, evalBvBin, evalRegWriteBatch, applyRegUpdates,
      regWriteIds, listNodupNat, List.contains_nil, Bool.not_false, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hRec := ih W ρs ρd hEnv Φ' w (k + 2) φ φ' hResp lease
      { st with regs := fun q => if q == dst then BitVec.add (st.regs s1) (st.regs s2) else st.regs q }
    change (let (out, obs) := (evalSem φ' (mkLinTokenDeltaEnv Sig (k + 2) lease)
        { st with regs := fun q => if q == dst then BitVec.add (st.regs s1) (st.regs s2) else st.regs q }
        (evalHoM ρs cont Φ' w (k + 2))); (out, StepObs.append StepObs.empty obs)) = _
    rw [hRec]
    rcases denoteHoM ρd cont φ lease
        { st with regs := fun q => if q == dst then BitVec.add (st.regs s1) (st.regs s2) else st.regs q } with
      ⟨out, obs⟩
    exact congrArg (Prod.mk out) (stepObs_append_empty_l obs)
  | codeCmdXor64 dst s1 s2 cont ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdBinReg, evalSem, splitDeltaEnv,
      splitDeltaEnv_splitZeroLinToken, splitDeltaEnv_splitZeroZeroToken,
      evalExpr, evalBvBin, evalRegWriteBatch, applyRegUpdates,
      regWriteIds, listNodupNat, List.contains_nil, Bool.not_false, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hRec := ih W ρs ρd hEnv Φ' w (k + 2) φ φ' hResp lease
      { st with regs := fun q => if q == dst then bvXor (st.regs s1) (st.regs s2) else st.regs q }
    change (let (out, obs) := (evalSem φ' (mkLinTokenDeltaEnv Sig (k + 2) lease)
        { st with regs := fun q => if q == dst then bvXor (st.regs s1) (st.regs s2) else st.regs q }
        (evalHoM ρs cont Φ' w (k + 2))); (out, StepObs.append StepObs.empty obs)) = _
    rw [hRec]
    rcases denoteHoM ρd cont φ lease
        { st with regs := fun q => if q == dst then bvXor (st.regs s1) (st.regs s2) else st.regs q } with
      ⟨out, obs⟩
    exact congrArg (Prod.mk out) (stepObs_append_empty_l obs)
  | codeCmdLoad64 dst addrReg space cont ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdLoad64, evalSem]
    cases hMeter : (st.meter == 0) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, splitDeltaEnv,
        splitDeltaEnv_splitZeroLinToken, splitDeltaEnv_splitZeroZeroToken,
        evalExpr, ByteWidth.maskWord64, ByteWidth.byteCount,
        evalRegWriteBatch, applyRegUpdates, regWriteIds, listNodupNat,
        List.contains_nil, Bool.not_false, Bool.and_self, Bool.not_true]
      have hRec := ih W ρs ρd hEnv Φ' w (k + 2) φ φ' hResp lease
        { st with regs := fun q => if q == dst then st.mem space (st.regs addrReg) else st.regs q,
                  meter := st.meter - 1 }
      change
        (let (out, obs) := evalSem φ' (mkLinTokenDeltaEnv Sig (k + 2) lease)
          { st with regs := fun q => if q == dst then st.mem space (st.regs addrReg) else st.regs q,
                    meter := st.meter - 1 }
          (evalHoM ρs cont Φ' w (k + 2))
         (out, StepObs.append
           { StepObs.empty with memAccesses := [{ space := space, addr := st.regs addrReg, byteCount := 8, isWrite := false }] }
           (StepObs.append StepObs.empty obs))) = _
      rw [hRec]
      rcases denoteHoM ρd cont φ lease
          { st with regs := fun q => if q == dst then st.mem space (st.regs addrReg) else st.regs q,
                    meter := st.meter - 1 } with ⟨out, obs⟩
      simp only [stepObs_append_empty_l] <;> rfl
  | codeCmdStore64 addrReg valReg space cont ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdStore64, evalSem]
    cases hMeter : (st.meter == 0) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, splitDeltaEnv,
        splitDeltaEnv_splitZeroLinToken, splitDeltaEnv_splitZeroZeroToken,
        evalExpr, ByteWidth.maskWord64, ByteWidth.byteCount]
      have hRec := ih W ρs ρd hEnv Φ' w (k + 2) φ φ' hResp lease
        { st with mem := fun spc adr => if spc == space && adr == st.regs addrReg then st.regs valReg else st.mem spc adr,
                  meter := st.meter - 1 }
      change
        (let (out, obs) := evalSem φ' (mkLinTokenDeltaEnv Sig (k + 2) lease)
          { st with mem := fun spc adr => if spc == space && adr == st.regs addrReg then st.regs valReg else st.mem spc adr,
                    meter := st.meter - 1 }
          (evalHoM ρs cont Φ' w (k + 2))
         (out, StepObs.append
           { StepObs.empty with memAccesses := [{ space := space, addr := st.regs addrReg, byteCount := 8, isWrite := true }] }
           obs)) = _
      rw [hRec]
      rfl
  | codeCmdMuxZero64 dst condReg zeroReg nonzeroReg cont ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdMuxZero64, evalSem, splitDeltaEnv,
      splitDeltaEnv_splitZeroLinToken, splitDeltaEnv_splitZeroZeroToken,
      evalExpr]
    erw [bv64_ult_one_iff_zero (st.regs condReg)]
    cases hZero : (st.regs condReg == 0#64) with
    | true =>
      simp only [↓reduceIte, evalExpr, evalRegWriteBatch, applyRegUpdates,
        regWriteIds, listNodupNat, List.contains_nil, Bool.not_false, Bool.and_self,
        Bool.not_true, Bool.false_eq_true]
      let chosen := st.regs zeroReg
      have hResp' : PhiEnvRespects (fun v => PhiVar.there (w v)) φ (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') :=
        fun v => hResp v
      have hRec := ih W ρs ρd hEnv ((.word 64, .pub) :: Φ') (fun v => .there (w v)) k φ
        (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') hResp' lease
        { st with regs := fun q => if q == dst then chosen else st.regs q }
      change
        (let (out, obs) := evalSem (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') (mkLinTokenDeltaEnv Sig k lease)
          { st with regs := fun q => if q == dst then chosen else st.regs q }
          (evalHoM ρs cont ((.word 64, .pub) :: Φ') (fun v => .there (w v)) k)
         (out, StepObs.append (StepObs.append StepObs.empty StepObs.empty)
           (StepObs.append StepObs.empty obs))) = _
      rw [hRec]
      rcases denoteHoM ρd cont φ lease
          { st with regs := fun q => if q == dst then chosen else st.regs q } with ⟨out, obs⟩
      simp only [stepObs_append_empty_l] <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, evalRegWriteBatch, applyRegUpdates,
        regWriteIds, listNodupNat, List.contains_nil, Bool.not_false, Bool.and_self,
        Bool.not_true]
      let chosen := st.regs nonzeroReg
      have hResp' : PhiEnvRespects (fun v => PhiVar.there (w v)) φ (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') :=
        fun v => hResp v
      have hRec := ih W ρs ρd hEnv ((.word 64, .pub) :: Φ') (fun v => .there (w v)) k φ
        (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') hResp' lease
        { st with regs := fun q => if q == dst then chosen else st.regs q }
      change
        (let (out, obs) := evalSem (PhiEnv.cons (ty := .word 64) (sec := .pub) chosen φ') (mkLinTokenDeltaEnv Sig k lease)
          { st with regs := fun q => if q == dst then chosen else st.regs q }
          (evalHoM ρs cont ((.word 64, .pub) :: Φ') (fun v => .there (w v)) k)
         (out, StepObs.append (StepObs.append StepObs.empty StepObs.empty)
           (StepObs.append StepObs.empty obs))) = _
      rw [hRec]
      rcases denoteHoM ρd cont φ lease
          { st with regs := fun q => if q == dst then chosen else st.regs q } with ⟨out, obs⟩
      simp only [stepObs_append_empty_l] <;> rfl
  | codeCmdSpecCapCheck bank rights capVar onPass ih =>
    intro W ρs ρd hEnv Φ' w k φ φ' hResp lease st
    simp only [evalHoM, denoteHoM, emitCmdSpecCapCheck, evalSem,
      splitDeltaEnv_splitZeroLinToken, evalExpr, hResp capVar]
    cases hCap : ((lookupPhi φ capVar).bankId == bank &&
        (u8And (lookupPhi φ capVar).rightsBits rights == rights)) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      exact ih W ρs ρd hEnv Φ' w k φ φ' hResp lease st
  | codeCmdShiftCommitHiding outReg tagWord j ihj =>
    intro W ρs ρd hEnv Φ' w k φ φ' _ lease st
    have hj : evalHoM ρs j = denoteHoM ρd j := ihj W ρs ρd hEnv
    simp only [evalHoM, denoteHoM, emitCmdShiftCommitHiding, hj, evalSem, splitDeltaEnv,
      splitDeltaEnv_splitLinZeroToken, splitDeltaEnv_splitZeroLinToken,
      evalExpr, evalBvBin, lookupDelta_below_zero, lookupDelta_linTokenDeltaVar,
      show (CommitHolder.blindedTwoParty == CommitHolder.localProver) = false from rfl,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, stepObs_append_empty_r]
    rfl

/-- Stage any closed-`Γ`, open-`Φ` higher-order `HoMTerm` of type `.codeCmd` directly into a
zero-`.omega`, `.linExact`-threaded, join-point-fused `Aurora.Core.Syntax.Term`! -/
@[expose] def stageHoMCmd {Sig : AlgSig} {Φ : IntCtx Sig}
    (t : HoMTerm Sig Φ [] .codeCmd) :
    Term Sig Φ (mkLinTokenDelta Sig 0) 0 0 (.prod (.word 64) (.word 64)) .pub :=
  evalHoM .nil t Φ (fun v => v) 0

/-- **Once-Proved Deep Command NbE Soundness (`stageHoMCmd_sound`):**
Every closed-`Γ` higher-order `HoMTerm Sig Φ [] .codeCmd` (built using arbitrary nested lambdas,
sums, Kovács `HoGenM`/`HoStateGenM` monad transformers, and open handlers) compiles via `stageHoMCmd`
to a closure-free, zero-`.omega`, `.linExact`-threaded `Syntax.Term` whose `evalSem` equals
`denoteHoM .nil t φ lease st` identically! -/
theorem stageHoMCmd_sound {Sig : AlgSig} {Φ : IntCtx Sig}
    (t : HoMTerm Sig Φ [] .codeCmd)
    (φ : PhiEnv Φ) (lease : BitVec 64) (st : MachineState) :
    evalSem φ (mkLinTokenDeltaEnv Sig 0 lease) st (stageHoMCmd t) =
      denoteHoM .nil t φ lease st :=
  evalHoM_rel t (initQuadWorld Sig Φ) .nil .nil rfl Φ (fun v => v) 0 φ φ (fun _ => rfl) lease st

/-- Normalize a closed-`Γ`, open-`Φ` higher-order `HoMTerm` of type `.code (.alg r)` into a
degree-$\le 2$ `QuadHubSlab`. -/
@[expose] def stageHoM {Sig : AlgSig} {Φ : IntCtx Sig} {r : Sig.Regime}
    (t : HoMTerm Sig Φ [] (.code (.alg r))) : QuadHubSlab (Sig.Carrier r) Φ.length :=
  let ⟨totalVars, (spills, outForm)⟩ := evalHoM .nil t Φ.length
  { totalVars := totalVars, hubSpills := spills, outForm := outForm }

/-- End-to-end higher-order Mode-`M_s` NbE compiler emitting a genuine `Aurora.Core.Syntax.Term`
over open multi-sorted `Φ` with `maxDegree ≤ 2` and `0` runtime closures. -/
@[expose] def stageHoMToCoreTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : IntCtx Sig) (pIn : Nat) (holder : CommitHolder) (sec : SecrecyLabel)
    (t : HoMTerm Sig Φ [] (.code (.alg r))) :
    Term Sig Φ [] pIn pIn (.alg r) sec :=
  reifyQuadSlabToCoreTerm Sig r Φ pIn holder sec (stageHoM t)

/-- **End-to-End Higher-Order Mode-`M_s` NbE Soundness (`stageHoM_sound`):** -/
theorem stageHoM_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : IntCtx Sig} (pIn : Nat) (holder : CommitHolder)
    (t : HoMTerm Sig Φ [] (.code (.alg r)))
    (φ : PhiEnv Φ) (st : MachineState) :
    let term := stageHoMToCoreTerm Sig r Φ pIn holder .pub t
    (match (evalSem φ .nil st term).1 with
     | .ok v _ => v = denoteHoM .nil t φ
     | .trapped _ _ => False) ∧
    (costStaticCircuit term).committedCells = (stageHoM t).hubSpills.length ∧
    (costStaticCircuit term).maxDegree ≤ 2 := by
  let W0 := initQuadWorld Sig Φ
  have hRel := evalHoM_rel t W0 .nil .nil rfl
  obtain ⟨hV, hBnd, hWs, _, hEval⟩ := hRel W0 (quadWorldExt_refl W0)
  dsimp only [stageHoMToCoreTerm, stageHoM]
  rcases hRun : evalHoM .nil t Φ.length with ⟨tv, sp, out⟩
  change _ at hV hBnd hWs hEval
  have hC0 : W0.ceil = Φ.length := rfl
  rw [hC0, hRun] at hV hBnd hWs hEval
  dsimp only at hV hBnd hWs hEval ⊢
  let slab : QuadHubSlab (Sig.Carrier r) Φ.length :=
    { totalVars := tv, hubSpills := sp, outForm := out }
  refine ⟨?_, reifyQuadSlabToCoreTerm_cells_eq Sig r Φ pIn holder .pub slab,
          reifyQuadSlabToCoreTerm_maxDegree_le_two Sig r Φ pIn holder .pub slab⟩
  have hCore := reifyQuadSlabToCoreTerm_eval_sound Sig r pIn holder .pub slab
    hWs (hV ▸ hBnd) φ st
  cases hSem : (evalSem φ .nil st (reifyQuadSlabToCoreTerm Sig r Φ pIn holder .pub slab)).1 with
  | trapped _ _ => rw [hSem] at hCore; exact hCore
  | ok v _ =>
    rw [hSem] at hCore
    exact hCore.trans (hEval φ)

/-- Stage a closed-`Γ`, open-`Φ` higher-order `HoMTerm` of type `.codeAlg3 r` into a `QuadHubSlab3`. -/
@[expose] def stageHoM3 {Sig : AlgSig} {Φ : IntCtx Sig} {r : Sig.Regime}
    (t : HoMTerm Sig Φ [] (.codeAlg3 r)) : QuadHubSlab3 (Sig.Carrier r) Φ.length :=
  let ⟨totalVars, (spills, (o0, o1, o2))⟩ := evalHoM .nil t Φ.length
  { totalVars := totalVars, hubSpills := spills, out0 := o0, out1 := o1, out2 := o2 }

@[expose] def stageHoM3ToCoreTerm (Sig : AlgSig) (r : Sig.Regime)
    (Φ : IntCtx Sig) (pIn : Nat) (holder : CommitHolder) (sec : SecrecyLabel)
    (t : HoMTerm Sig Φ [] (.codeAlg3 r)) :
    Term Sig Φ [] pIn pIn (.prod (.alg r) (.prod (.alg r) (.alg r))) sec :=
  reifyQuadSlab3ToCoreTerm Sig r Φ pIn holder sec (stageHoM3 t)

/-- **End-to-End 3-Limb `stageHoM3` Soundness (`stageHoM3_sound`):** -/
theorem stageHoM3_sound (Sig : AlgSig) (r : Sig.Regime)
    {Φ : IntCtx Sig} (pIn : Nat) (holder : CommitHolder)
    (t : HoMTerm Sig Φ [] (.codeAlg3 r))
    (φ : PhiEnv Φ) (st : MachineState) :
    let term := stageHoM3ToCoreTerm Sig r Φ pIn holder .pub t
    (match (evalSem φ .nil st term).1 with
     | .ok (v0, v1, v2) _ =>
       let (d0, d1, d2) := denoteHoM .nil t
       v0 = d0 φ ∧ v1 = d1 φ ∧ v2 = d2 φ
     | .trapped _ _ => False) ∧
    (costStaticCircuit term).committedCells = (stageHoM3 t).hubSpills.length ∧
    (costStaticCircuit term).maxDegree ≤ 2 := by
  let W0 := initQuadWorld Sig Φ
  have hRel := evalHoM_rel t W0 .nil .nil rfl
  obtain ⟨hV, hB0, hB1, hB2, hWs, _, hEval⟩ := hRel W0 (quadWorldExt_refl W0)
  dsimp only [stageHoM3ToCoreTerm, stageHoM3]
  rcases hRun : evalHoM .nil t Φ.length with ⟨tv, sp, o0, o1, o2⟩
  have hC0 : W0.ceil = Φ.length := rfl
  rw [hC0, hRun] at hV hB0 hB1 hB2 hWs hEval
  dsimp only at hV hB0 hB1 hB2 hWs hEval ⊢
  let slab : QuadHubSlab3 (Sig.Carrier r) Φ.length :=
    { totalVars := tv, hubSpills := sp, out0 := o0, out1 := o1, out2 := o2 }
  refine ⟨?_, reifyQuadSlab3ToCoreTerm_cells_eq Sig r Φ pIn holder .pub slab,
          reifyQuadSlab3ToCoreTerm_maxDegree_le_two Sig r Φ pIn holder .pub slab⟩
  have hCore := reifyQuadSlab3ToCoreTerm_eval_sound Sig r pIn holder .pub slab
    hWs (hV ▸ hB0) (hV ▸ hB1) (hV ▸ hB2) φ st
  cases hSem : (evalSem φ .nil st (reifyQuadSlab3ToCoreTerm Sig r Φ pIn holder .pub slab)).1 with
  | trapped _ _ => rw [hSem] at hCore; exact hCore
  | ok val _ =>
    rcases val with ⟨v0, v1, v2⟩
    rw [hSem] at hCore
    obtain ⟨hv0, hv1, hv2⟩ := hCore
    obtain ⟨he0, he1, he2⟩ := hEval φ
    exact ⟨hv0.trans he0, hv1.trans he1, hv2.trans he2⟩

/-! ## 7. Derived `M_s` Monad Combinators (`HoStateT`, `HoContT`, `mSum`) & Auto-Spill Witness -/

@[expose] def hoStatePure {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {S A : HoMTy Sig} (a : HoMTerm Sig Φ (S :: Γ) A) : HoMTerm Sig Φ Γ (HoStateT S A) :=
  .lam (.pair a (.var .here))

@[expose] def hoContPure {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {R A : HoMTy Sig} (a : HoMTerm Sig Φ (.mArr A R :: Γ) A) : HoMTerm Sig Φ Γ (HoContT R A) :=
  .lam (.app (.var .here) a)

@[expose] def hoContRunId {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {A : HoMTy Sig} (m : HoMTerm Sig Φ Γ (HoContT A A)) : HoMTerm Sig Φ Γ A :=
  .app m (.lam (.var .here))

@[expose] def autoSpillPhiCtx : IntCtx stdAlgSig :=
  mkAlgPhiCtx stdAlgSig StdRegime.gf2_64 5

@[expose] def autoSpillCpsHoM : HoMTerm stdAlgSig autoSpillPhiCtx [] (.code (.alg StdRegime.gf2_64)) :=
  let codeTy : HoMTy stdAlgSig := .code (.alg StdRegime.gf2_64)
  let innerΓ : List (HoMTy stdAlgSig) := [.mRing StdRegime.gf2_64, .mArr codeTy codeTy]
  let x0 : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy := .codePhiVar (.here rfl)
  let x1 : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy := .codePhiVar (.there (.here rfl))
  let x2 : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy := .codePhiVar (.there (.there (.here rfl)))
  let x3 : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy := .codePhiVar (.there (.there (.there (.here rfl))))
  let x4In : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy := .codePhiVar (.there (.there (.there (.there (.here rfl)))))
  let x4Out : HoMTerm stdAlgSig autoSpillPhiCtx [] codeTy := .codePhiVar (.there (.there (.there (.there (.here rfl)))))
  let sumProd : HoMTerm stdAlgSig autoSpillPhiCtx innerΓ codeTy :=
    .codeAdd (.codeMulAuto 0x10 0x11 x0 x1) (.codeMulAuto 0x12 0x13 x2 x3)
  let cpsSumProd : HoMTerm stdAlgSig autoSpillPhiCtx [] (HoContT codeTy codeTy) :=
    hoContPure (.caseSum
      (.inl (b := .mRing StdRegime.gf2_64) (.dictOne (.ringDictOf StdRegime.gf2_64)))
      (.codeScale (.var .here) sumProd)
      (.codeScale (.var .here) x4In))
  .codeMulAuto 0x20 0x21 (hoContRunId cpsSumProd) x4Out

private theorem gf64_one_ne_zero : GF2_64.one ≠ GF2_64.zero :=
  fun h => (show (1#64 : BitVec 64) ≠ 0#64 by decide) (congrArg GF2_64.val h)

/-- A surviving monomial with two degree-one inputs gives a lower bound on the emitted
syntax, independently of how many zero coefficients the reifier prunes. -/
private theorem liveProductDegree (Sig : AlgSig) (r : Sig.Regime) (Φ : IntCtx Sig)
    (t : QuadTerm (Sig.Carrier r)) (hne : t.coeff ≠ (Sig.ring r).zero)
    (hdeg : exprDegreeEnv (List.replicate Φ.length 1) [] (reifyAtomToCoreExpr Sig r Φ .pub 0 t.idxL) +
      exprDegreeEnv (List.replicate Φ.length 1) [] (reifyAtomToCoreExpr Sig r Φ .pub 0 t.idxR) = 2) :
    (ts : List (QuadTerm (Sig.Carrier r))) → t ∈ ts →
    2 ≤ exprDegreeEnv (List.replicate Φ.length 1) [] (reifyQuadTermsOpen Sig r Φ .pub 0 ts)
  | [], h => by cases h
  | x :: xs, h => by
    rw [reifyQuadTermsOpen]
    cases hz : Sig.decEqCarrier r x.coeff (Sig.ring r).zero with
    | isTrue he =>
      exact liveProductDegree Sig r Φ t hne hdeg xs
        ((List.mem_cons.mp h).resolve_left (fun h => hne (h ▸ he)))
    | isFalse _ =>
      rcases List.mem_cons.mp h with h | h
      · subst x
        exact Nat.le_trans (Nat.le_of_eq hdeg.symm) (Nat.le_max_left _ _)
      · exact Nat.le_trans (liveProductDegree Sig r Φ t hne hdeg xs h) (Nat.le_max_right _ _)

/-- Project a live product through the additive affine part and the leading commit. -/
private theorem leadingHubDegree (Sig : AlgSig) (r : Sig.Regime) (Φ : IntCtx Sig)
    (sp : QuadCellSpill (Sig.Carrier r)) (nextDegree : Nat)
    (h : 2 ≤ exprDegreeEnv (List.replicate Φ.length 1) []
      (reifyQuadTermsOpen Sig r Φ .pub 0 sp.body.quadTerms)) :
    2 ≤ Nat.max (Nat.max 1 (exprDegreeEnv (List.replicate Φ.length 1) []
      (reifyQuadToCoreExpr Sig r Φ .pub 0 sp.body))) nextDegree :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans h (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    (Nat.le_max_left _ _)

/-- **Automatic Degree-2 Hub Spilling + CPS/Sum/RingDict Elimination Witness (`quadMulAuto_auto_spill_witness`):** -/
theorem quadMulAuto_auto_spill_witness :
    let term := stageHoMToCoreTerm stdAlgSig StdRegime.gf2_64 autoSpillPhiCtx 0 .localProver .pub autoSpillCpsHoM
    (costStaticCircuit term).committedCells = 1 ∧
    (costStaticCircuit term).maxDegree = 2 := by
  let slab := stageHoM autoSpillCpsHoM
  let sp := slab.hubSpills.head (by decide)
  let t : QuadTerm GF2_64 := ⟨GF2_64.mul GF2_64.one (GF2_64.mul GF2_64.one GF2_64.one), 0, 1⟩
  have hmem : sp.body.quadTerms[1]? = some t := rfl
  have hne : t.coeff ≠ GF2_64.zero := by
    simp only [t, GF2_64.one_mul]
    exact gf64_one_ne_zero
  refine ⟨rfl, ?_⟩
  refine Nat.le_antisymm (reifyQuadSlabToCoreTerm_maxDegree_le_two stdAlgSig StdRegime.gf2_64
    autoSpillPhiCtx 0 .localProver .pub slab) ?_
  exact leadingHubDegree stdAlgSig StdRegime.gf2_64 autoSpillPhiCtx sp
    (costStaticCircuit (compileQuadSpillsToTerm stdAlgSig StdRegime.gf2_64 autoSpillPhiCtx 0 .localProver .pub
      slab.outForm 1 slab.hubSpills.tail)).maxDegree
    (liveProductDegree stdAlgSig StdRegime.gf2_64 autoSpillPhiCtx t hne rfl _ (List.mem_of_getElem? hmem))

/-! ## 8. Flagship `(t1)`: Higher-Order `M_s`-Staged `GF(2^192)` Karatsuba (`3` Cells) vs Schoolbook (`9` Cells) -/

/-- Open 6-input `Φ` context `(a0, a1, a2, b0, b1, b2)` for `GF(2^192)` limb multiplication. -/
@[expose] def ext3PhiCtx : IntCtx stdAlgSig :=
  mkAlgPhiCtx stdAlgSig StdRegime.gf2_64 6

/-- Populate `ext3PhiCtx` from any two `GF2_192` field elements `a` and `b`. -/
@[expose] def ext3PhiEnv (a b : GF2_192) : PhiEnv ext3PhiCtx :=
  .cons a.c0 (.cons a.c1 (.cons a.c2 (.cons b.c0 (.cons b.c1 (.cons b.c2 .nil)))))

/-- Higher-order `M_s` Karatsuba cross-term combinator (`u0 ⇒ u1 ⇒ v0 ⇒ v1 ⇒ (u0+u1)*(v0+v1) + u0*v0 + u1*v1`). -/
@[expose] def karatsubaCrossHoM {Φ : IntCtx stdAlgSig} {Γ : List (HoMTy stdAlgSig)} :
    HoMTerm stdAlgSig Φ Γ
      (.mArr (.code (.alg StdRegime.gf2_64))
        (.mArr (.code (.alg StdRegime.gf2_64))
          (.mArr (.code (.alg StdRegime.gf2_64))
            (.mArr (.code (.alg StdRegime.gf2_64)) (.code (.alg StdRegime.gf2_64)))))) :=
  let u0 : HoMTerm stdAlgSig Φ _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there .here)))
  let u1 : HoMTerm stdAlgSig Φ _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there .here))
  let v0 : HoMTerm stdAlgSig Φ _ (.code (.alg StdRegime.gf2_64)) := .var (.there .here)
  let v1 : HoMTerm stdAlgSig Φ _ (.code (.alg StdRegime.gf2_64)) := .var .here
  .lam (.lam (.lam (.lam
    (.codeAdd
      (.codeAdd
        (.codeMulAuto 0xC0 0xC1 (.codeAdd u0 u1) (.codeAdd v0 v1))
        (.codeMulAuto 0xC2 0xC3 u0 v0))
      (.codeMulAuto 0xC4 0xC5 u1 v1)))))

/-- **Higher-Order `M_s` `GF(2^192)` Karatsuba Program (`karatsubaExt3HoM`):**
Commits strictly **3** degree-2 affine-sum hub cells (`0xE300`, `0xE301`, `0xE302`) via `Poly_D`. -/
@[expose] def karatsubaExt3HoM :
    HoMTerm stdAlgSig ext3PhiCtx [] (.codeAlg3 StdRegime.gf2_64) :=
  let crossTy : HoMTy stdAlgSig :=
    .mArr (.code (.alg StdRegime.gf2_64))
      (.mArr (.code (.alg StdRegime.gf2_64))
        (.mArr (.code (.alg StdRegime.gf2_64))
          (.mArr (.code (.alg StdRegime.gf2_64)) (.code (.alg StdRegime.gf2_64)))))
  let a0 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.here rfl)
  let a1 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.here rfl))
  let a2 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.here rfl)))
  let b0 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.here rfl))))
  let b1 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.there (.here rfl)))))
  let b2 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.there (.there (.here rfl))))))
  let crossFn : HoMTerm stdAlgSig ext3PhiCtx [crossTy] crossTy := .var .here
  let applyCross (x0 x1 y0 y1 : HoMTerm stdAlgSig ext3PhiCtx [crossTy] (.code (.alg StdRegime.gf2_64))) :=
    .app (.app (.app (.app crossFn x0) x1) y0) y1
  let p00 := HoMTerm.codeMulAuto 0xD0 0xD1 a0 b0
  let p11 := HoMTerm.codeMulAuto 0xD2 0xD3 a1 b1
  let p22 := HoMTerm.codeMulAuto 0xD4 0xD5 a2 b2
  let k01 := applyCross a0 a1 b0 b1
  let k02 := applyCross a0 a2 b0 b2
  let k12 := applyCross a1 a2 b1 b2
  let c0 := HoMTerm.codeCommitHub 0xE300 (.codeAdd p00 k12)
  let c1 := HoMTerm.codeCommitHub 0xE301 (.codeAdd (.codeAdd k01 k12) p22)
  let c2 := HoMTerm.codeCommitHub 0xE302 (.codeAdd (.codeAdd k02 p11) p22)
  .app (.lam (.codeMk3 c0 c1 c2)) karatsubaCrossHoM

/-- **Higher-Order `M_s` `GF(2^192)` Schoolbook `Aff_1` Program (`schoolbookExt3HoM`):**
Uses 9 nested Kovács §3.2 `codeLetHub3` let-insertions to commit each pairwise product `aᵢ * bⱼ`
strictly ONCE (`9` committed cells, `maxDegree = 2`), compiled end-to-end by `stageHoM3ToCoreTerm`! -/
@[expose] def schoolbookExt3HoM :
    HoMTerm stdAlgSig ext3PhiCtx [] (.codeAlg3 StdRegime.gf2_64) :=
  let a0 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.here rfl)
  let a1 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.here rfl))
  let a2 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.here rfl)))
  let b0 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.here rfl))))
  let b1 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.there (.here rfl)))))
  let b2 {Γ} : HoMTerm stdAlgSig ext3PhiCtx Γ (.code (.alg StdRegime.gf2_64)) := .codePhiVar (.there (.there (.there (.there (.there (.here rfl))))))
  .codeLetHub3 0xF00 (.codeMulAuto 0x1 0x2 a0 b0) <|
  .codeLetHub3 0xF01 (.codeMulAuto 0x1 0x2 a0 b1) <|
  .codeLetHub3 0xF02 (.codeMulAuto 0x1 0x2 a0 b2) <|
  .codeLetHub3 0xF10 (.codeMulAuto 0x1 0x2 a1 b0) <|
  .codeLetHub3 0xF11 (.codeMulAuto 0x1 0x2 a1 b1) <|
  .codeLetHub3 0xF12 (.codeMulAuto 0x1 0x2 a1 b2) <|
  .codeLetHub3 0xF20 (.codeMulAuto 0x1 0x2 a2 b0) <|
  .codeLetHub3 0xF21 (.codeMulAuto 0x1 0x2 a2 b1) <|
  .codeLetHub3 0xF22 (.codeMulAuto 0x1 0x2 a2 b2) <|
    let p22 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var .here
    let p21 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there .here)
    let p20 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there .here))
    let p12 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there .here)))
    let p11 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there (.there .here))))
    let p10 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there (.there (.there .here)))))
    let p02 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there (.there (.there (.there .here))))))
    let p01 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there (.there (.there (.there (.there .here)))))))
    let p00 : HoMTerm stdAlgSig ext3PhiCtx _ (.code (.alg StdRegime.gf2_64)) := .var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
    .codeMk3
      (.codeAdd (.codeAdd p00 p12) p21)
      (.codeAdd (.codeAdd (.codeAdd (.codeAdd p01 p10) p12) p21) p22)
      (.codeAdd (.codeAdd (.codeAdd p02 p11) p20) p22)

/-- Real compiled `Aurora.Core.Syntax.Term` produced by staging `karatsubaExt3HoM` (`3` cells, `maxDegree = 2`). -/
@[expose] def gf192PolyDTerm :
    Term stdAlgSig ext3PhiCtx [] 0 0
      (.prod (.alg StdRegime.gf2_64) (.prod (.alg StdRegime.gf2_64) (.alg StdRegime.gf2_64))) .pub :=
  stageHoM3ToCoreTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0 .localProver .pub karatsubaExt3HoM

/-- Real compiled `Aurora.Core.Syntax.Term` produced by staging `schoolbookExt3HoM` (`9` cells, `maxDegree = 2`). -/
@[expose] def gf192Aff1Term :
    Term stdAlgSig ext3PhiCtx [] 0 0
      (.prod (.alg StdRegime.gf2_64) (.prod (.alg StdRegime.gf2_64) (.alg StdRegime.gf2_64))) .pub :=
  stageHoM3ToCoreTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0 .localProver .pub schoolbookExt3HoM

/-- Both compilers commit the product of limbs 0 and 3 in the first hub. -/
private theorem ext3_first_product_degree (slab : QuadHubSlab3 GF2_64 ext3PhiCtx.length)
    (hsp : slab.hubSpills ≠ [])
    (hmem : (slab.hubSpills.head hsp).body.quadTerms[3]? =
      some ⟨GF2_64.mul GF2_64.one GF2_64.one, 0, 3⟩) :
    (costStaticCircuit (reifyQuadSlab3ToCoreTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0
      .localProver .pub slab)).maxDegree = 2 := by
  rcases slab with ⟨n, _ | ⟨sp, rest⟩, a, b, c⟩
  · exact False.elim (hsp rfl)
  let slab : QuadHubSlab3 GF2_64 ext3PhiCtx.length := ⟨n, sp :: rest, a, b, c⟩
  let t : QuadTerm GF2_64 := ⟨GF2_64.mul GF2_64.one GF2_64.one, 0, 3⟩
  have hne : t.coeff ≠ GF2_64.zero := by
    simp only [t, GF2_64.one_mul]
    exact gf64_one_ne_zero
  refine Nat.le_antisymm (reifyQuadSlab3ToCoreTerm_maxDegree_le_two stdAlgSig StdRegime.gf2_64
    ext3PhiCtx 0 .localProver .pub slab) ?_
  exact leadingHubDegree stdAlgSig StdRegime.gf2_64 ext3PhiCtx (slab.hubSpills.head hsp)
    (costStaticCircuit (compileQuadSpills3ToTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0 .localProver .pub
      slab.out0 slab.out1 slab.out2 1 slab.hubSpills.tail)).maxDegree
    (liveProductDegree stdAlgSig StdRegime.gf2_64 ext3PhiCtx t hne rfl _ (List.mem_of_getElem? hmem))

/-- **Flagship Metric 1 (`karatsuba_polyD_gf192_committedCells_eq_three`):**
Higher-order `M_s`-staged `Poly_D` `GF(2^192)` Karatsuba commits strictly **`3` cells** in `Syntax.Term`. -/
theorem karatsuba_polyD_gf192_committedCells_eq_three :
    (costStaticCircuit gf192PolyDTerm).committedCells = 3 := by
  rfl

/-- **Flagship Metric 2 (`karatsuba_polyD_gf192_maxDegree_eq_two`):**
Higher-order `M_s`-staged `Poly_D` `GF(2^192)` Karatsuba stays at **`maxDegree = 2`** (`0` RBR loss). -/
theorem karatsuba_polyD_gf192_maxDegree_eq_two :
    (costStaticCircuit gf192PolyDTerm).maxDegree = 2 := by
  exact ext3_first_product_degree (stageHoM3 karatsubaExt3HoM) (by decide) rfl

/-- **Flagship Metric 3 (`schoolbook_aff1_gf192_committedCells_eq_nine`):**
Higher-order `M_s`-staged `Aff_1` schoolbook `GF(2^192)` commits **`9` cells** (`3.0×` more than
`Poly_D`) at identical `maxDegree = 2`. -/
theorem schoolbook_aff1_gf192_committedCells_eq_nine :
    (costStaticCircuit gf192Aff1Term).committedCells = 9 ∧
    (costStaticCircuit gf192Aff1Term).maxDegree = 2 := by
  exact ⟨rfl, ext3_first_product_degree (stageHoM3 schoolbookExt3HoM) (by decide) rfl⟩

private theorem gf2_64_karatsuba_cross_id (u₀ u₁ v₀ v₁ : GF2_64) :
    GF2_64.add
      (GF2_64.add (GF2_64.mul (GF2_64.add u₀ u₁) (GF2_64.add v₀ v₁)) (GF2_64.mul u₀ v₀))
      (GF2_64.mul u₁ v₁) =
    GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.mul u₁ v₀) := by
  rw [GF2_64.right_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
  have h1 :
      GF2_64.add
        (GF2_64.add (GF2_64.add (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁))
          (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)))
        (GF2_64.mul u₀ v₀) =
      GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) := by
    rw [GF2_64.add_comm (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₀),
        GF2_64.add_comm (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) (GF2_64.mul u₀ v₀),
        ← GF2_64.add_assoc (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₀),
        GF2_64.char2_add_self, GF2_64.zero_add]
  rw [h1, GF2_64.add_assoc, GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]

/-- **Flagship Soundness Theorem (`karatsuba_polyD_gf192_evalSem_eq_mul`):**
For ALL `a b : GF2_192` and ANY `st : MachineState`, executing the real compiled `Syntax.Term`
`gf192PolyDTerm` under `Syntax.evalSem (ext3PhiEnv a b) .nil st` never traps and returns the exact
3 limbs of `GF2_192.mul a b`! -/
theorem karatsuba_polyD_gf192_evalSem_eq_mul (a b : GF2_192) (st : MachineState) :
    match (evalSem (ext3PhiEnv a b) .nil st gf192PolyDTerm).1 with
    | .ok (c0, c1, c2) _ => (⟨c0, c1, c2⟩ : GF2_192) = GF2_192.mul a b
    | .trapped _ _ => False := by
  have hS := (stageHoM3_sound stdAlgSig StdRegime.gf2_64 0 .localProver karatsubaExt3HoM (ext3PhiEnv a b) st).1
  dsimp only [gf192PolyDTerm]
  cases hRun : (evalSem (ext3PhiEnv a b) .nil st
      (stageHoM3ToCoreTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0 .localProver .pub karatsubaExt3HoM)).1 with
  | trapped _ _ => rw [hRun] at hS; exact hS
  | ok val _ =>
    rcases val with ⟨c0, c1, c2⟩
    rw [hRun] at hS
    obtain ⟨hc0, hc1, hc2⟩ := hS
    simp only [karatsubaCrossHoM, denoteHoM, ext3PhiEnv,
      stdAlgSig, GF2_64.ringModel] at hc0 hc1 hc2
    rw [hc0, hc1, hc2]
    let cross (u v x y : GF2_64) :=
      GF2_64.add (GF2_64.add (GF2_64.mul (GF2_64.add u v) (GF2_64.add x y))
        (GF2_64.mul u x)) (GF2_64.mul v y)
    change (⟨GF2_64.add (GF2_64.mul a.c0 b.c0) (cross a.c1 a.c2 b.c1 b.c2),
      GF2_64.add (GF2_64.add (cross a.c0 a.c1 b.c0 b.c1) (cross a.c1 a.c2 b.c1 b.c2)) (GF2_64.mul a.c2 b.c2),
      GF2_64.add (GF2_64.add (cross a.c0 a.c2 b.c0 b.c2) (GF2_64.mul a.c1 b.c1)) (GF2_64.mul a.c2 b.c2)⟩ :
        GF2_192) = GF2_192.mul a b
    unfold cross
    rw [gf2_64_karatsuba_cross_id a.c1 a.c2 b.c1 b.c2,
        gf2_64_karatsuba_cross_id a.c0 a.c1 b.c0 b.c1,
        gf2_64_karatsuba_cross_id a.c0 a.c2 b.c0 b.c2]
    unfold GF2_192.mul
    congr 1
    · rw [← GF2_64.add_assoc]
    · rw [← GF2_64.add_assoc (GF2_64.add (GF2_64.mul a.c0 b.c1) (GF2_64.mul a.c1 b.c0))]
    · rw [GF2_64.add_assoc (GF2_64.mul a.c0 b.c2),
          GF2_64.add_comm (GF2_64.mul a.c2 b.c0) (GF2_64.mul a.c1 b.c1),
          ← GF2_64.add_assoc (GF2_64.mul a.c0 b.c2)]

/-- **Schoolbook Soundness Theorem (`schoolbook_aff1_gf192_evalSem_eq_mul`):**
For ALL `a b : GF2_192` and ANY `st : MachineState`, `gf192Aff1Term` (`9` cells) evaluates to the
exact same `GF2_192.mul a b` as `gf192PolyDTerm` (`3` cells, `3.0×` cell reduction at degree `2`)! -/
theorem schoolbook_aff1_gf192_evalSem_eq_mul (a b : GF2_192) (st : MachineState) :
    match (evalSem (ext3PhiEnv a b) .nil st gf192Aff1Term).1 with
    | .ok (c0, c1, c2) _ => (⟨c0, c1, c2⟩ : GF2_192) = GF2_192.mul a b
    | .trapped _ _ => False := by
  have hS := (stageHoM3_sound stdAlgSig StdRegime.gf2_64 0 .localProver schoolbookExt3HoM (ext3PhiEnv a b) st).1
  dsimp only [gf192Aff1Term]
  cases hRun : (evalSem (ext3PhiEnv a b) .nil st
      (stageHoM3ToCoreTerm stdAlgSig StdRegime.gf2_64 ext3PhiCtx 0 .localProver .pub schoolbookExt3HoM)).1 with
  | trapped _ _ => rw [hRun] at hS; exact hS
  | ok val _ =>
    rcases val with ⟨c0, c1, c2⟩
    rw [hRun] at hS
    obtain ⟨hc0, hc1, hc2⟩ := hS
    simp only [denoteHoM, ext3PhiEnv,
      stdAlgSig, GF2_64.ringModel] at hc0 hc1 hc2
    rw [hc0, hc1, hc2]
    rfl

end Aurora.Meta.HigherOrderNbe

end
