module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.PolarizedReduction

/-!
# Dependent elimination and synchronized projections
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

/-! ## 2. Herbelin's projections

A lazy pair is observed through the two projections of negative with.
The inner throw in the second clause skips its own continuation (index
zero) and calls the outer one (index one). The positive booleans are
the two injections of unit. -/

@[expose] def boolD : SysDTy := .plus .unitPos .unitPos
@[expose] def lazyPairD : SysDTy :=
  .withNeg (.liftPos .neg boolD) (.liftPos .neg .unitPos)

@[expose] def truePairD : ProdD :=
  .lamWith
    (.cut (.liftVal (.inrVal .unitVal)) (.liftPos .neg boolD) .neg (.covar 0))
    (.cut (.liftVal .unitVal) (.liftPos .neg .unitPos) .neg (.covar 0))

@[expose] def herbelinBacktrackTerm : ProdD :=
  .mu (.cut
    (.lamWith
      (.cut (.liftVal (.inlVal .unitVal)) (.liftPos .neg boolD) .neg (.covar 0))
      (.cut truePairD lazyPairD .neg (.covar 1)))
    lazyPairD .neg (.covar 0))

@[expose] def readBoolD : ConsD :=
  .lamLiftPos (.cut (.var 0) boolD .pos (.casePlus (.done 0) (.done 1)))

@[expose] def readUnitD : ConsD :=
  .lamLiftPos (.cut (.var 0) .unitPos .pos (.lamUnit (.done 1)))

theorem herbelin_local_reductions :
    SysDProdTyped [] [] false herbelinBacktrackTerm lazyPairD ∧
    runCuts 6 (.cut herbelinBacktrackTerm lazyPairD .neg (.proj1 readBoolD)) = (.done 0,0) ∧
    runCuts 6 (.cut herbelinBacktrackTerm lazyPairD .neg (.proj2 readUnitD)) = (.done 1,1) := by
  have kb : SysDTyKinded boolD .pos := .plus .unitPos .unitPos
  have kp : SysDTyKinded lazyPairD .neg := .withNeg (.liftPos kb) (.liftPos .unitPos)
  refine ⟨.actR (.cut kp (.withR ?_ ?_) (.covarL rfl)), rfl, rfl⟩
  · exact .cut (.liftPos kb) (.liftPosR (.inlR .unitR)) (.covarL rfl)
  · exact .cut kp (.withR
      (.cut (.liftPos kb) (.liftPosR (.inrR .unitR)) (.covarL rfl))
      (.cut (.liftPos .unitPos) (.liftPosR .unitR) (.covarL rfl))) (.covarL rfl)

/-- Answer-polymorphic interpretation of a pair with a suspended second
field. Quantifying over answers prevents supplying a spurious closed abort. -/
abbrev KProc (R A : Type) := (A → R) → R

@[expose] def kRet {R A : Type} (x : A) : KProc R A := fun k => k x
@[expose] def kBind {R A B : Type} (m : KProc R A) (f : A → KProc R B) : KProc R B :=
  fun k => m (fun a => f a k)

abbrev DelayedSigma (P : Bool → Type) (R : Type) := Sigma fun b => KProc R (P b)

@[expose] def backtrack {P : Bool → Type} (w : P true) (R : Type) :
    KProc R (DelayedSigma P R) :=
  fun α => α ⟨false, fun _ => α ⟨true,kRet w⟩⟩

/-- Pushing any continuation frame under μ. -/
theorem beta_mu_frame {A B R : Type} (body : (A → R) → R)
    (frame : A → KProc R B) (k : B → R) :
    kBind body frame k = body (fun a => frame a k) := rfl

@[expose] def projectIndex {P : Bool → Type} (u : ∀ R : Type, KProc R (DelayedSigma P R)) :
    Bool := kBind (u Bool) (fun z => kRet z.1) id

@[expose] def projectWitness {P : Bool → Type} (u : ∀ R : Type, KProc R (DelayedSigma P R)) :
    Sigma P := kBind (u (Sigma P)) (fun z => kBind z.2 (fun w => kRet ⟨z.1,w⟩)) id

theorem projection_disagreement {P : Bool → Type} (w : P true) :
    projectIndex (backtrack w) = false ∧ projectWitness (backtrack w) = ⟨true,w⟩ := by
  unfold projectIndex projectWitness
  rw [beta_mu_frame, beta_mu_frame]
  exact ⟨rfl,rfl⟩

/-- The unrestricted dependent projection would turn the second
observation into evidence at the index obtained from the first one. -/
theorem herbelin_fire_triangle_inconsistent :
    ¬ (∀ (P : Bool → Type) (u : ∀ R : Type, KProc R (DelayedSigma P R)),
        Nonempty (P (projectIndex u))) := by
  intro snd
  let P : Bool → Type := fun b => PLift (b = true)
  let w : P true := ⟨rfl⟩
  have h := snd P (backtrack w)
  rw [(projection_disagreement w).1] at h
  obtain ⟨⟨he⟩⟩ := h
  cases he

/-- The safe projection returns both coordinates from the same execution. -/
@[expose] def syncSigma {R : Type} {P : Bool → Type}
    (u : KProc R (DelayedSigma P R)) : KProc R (Sigma P) :=
  kBind u (fun z => kBind z.2 (fun w => kRet ⟨z.1,w⟩))

theorem syncSigma_backtrack {R : Type} {P : Bool → Type} (w : P true) :
    syncSigma (backtrack w R) = kRet ⟨true,w⟩ := rfl

/-- Compatibility with all continuations on suspended computations
(Pédrot–Tabareau §3.5). -/
@[expose] def isThunkable {R A : Type} (m : KProc R A) : Prop :=
  ∀ (X : Type) (f : KProc R A → KProc R X), kBind m (fun x => f (kRet x)) = f m

theorem kRet_isThunkable {R A : Type} (a : A) : isThunkable (R := R) (kRet a) :=
  fun _ _ => rfl

theorem isThunkable_witness : isThunkable (R := Bool) (kRet (DCBPVVal.lit 1)) :=
  kRet_isThunkable _

theorem kAbort_not_thunkable :
    ¬ isThunkable (R := Bool) (A := DCBPVVal) (fun _ => false) := by
  intro h
  have he := congrFun (h Bool (fun _ => kRet true)) id
  cases he

/-- Observe the index separately and again when the dependent witness
is forced. Pédrot–Tabareau §3.5, Definitions 5 and 7 require compatibility
with this continuation in particular. -/
@[expose] def projectionProbe {P : Bool → Type}
    (m : KProc Bool (DelayedSigma P Bool)) : KProc Bool Bool :=
  kBind m fun x => kBind (syncSigma m) fun y => kRet (x.1 == y.1)

theorem projectionProbe_return {P : Bool → Type} (b : Bool) (x : P b) :
    projectionProbe (P := P) (kRet ⟨b, kRet x⟩) = kRet true := by
  cases b <;> rfl

/-- Check a necessary instance of thunkability at an open force. An
unbound variable or a different head yields no verdict. A successful
test alone does not certify compatibility with every continuation. -/
@[expose] def checkForceProjection {P : Bool → Type}
    (ρ : List (KProc Bool (DelayedSigma P Bool))) : DCBPVComp → Option Bool
  | .force (.bvar i) =>
    if h : i < ρ.length then
      let m := ρ[i]
      some (kBind m (fun x => projectionProbe (kRet x)) id == projectionProbe m id)
    else none
  | _ => none

theorem thunkable_passes_projection {P : Bool → Type}
    {m : KProc Bool (DelayedSigma P Bool)} (hm : isThunkable m) :
    checkForceProjection [m] (.force (.bvar 0)) = some true := by
  change some (kBind m (fun x => projectionProbe (kRet x)) id == projectionProbe m id) = _
  rw [hm Bool projectionProbe]
  cases projectionProbe m id <;> rfl

/-- The delayed field is a suspended proof that its index is one.
The synchronized projection forces this field and returns both values
from the same pair. -/
@[expose] def indexOne : DCBPVVal := .eqTy .word (.bvar 0) (.lit 1)
@[expose] def delayedPairTy : DCBPVVal := .sigma .word (.U (.F indexOne))
@[expose] def syncPairMotive : DCBPVComp :=
  .lam delayedPairTy (.F (.sigma .word indexOne))

@[expose] def syncPairBody : DCBPVComp :=
  .recPair (.bvar 0) syncPairMotive
    (.lam .word (.lam (.U (.F indexOne))
      (.letSync (.force (.bvar 0)) (.ret (.pair (.bvar 2) (.bvar 0))))))

private theorem indexOne_typed {Γ : List DCBPVVal} :
    DCBPVValTyped (.word :: Γ) indexOne (.univ 0) :=
  .eqTy .word (.var .here) .lit

private theorem syncPairMotive_typed {Γ : List DCBPVVal} :
    DCBPVCompTyped Γ syncPairMotive (.pi delayedPairTy (.univ 0)) :=
  .lam (.sigma .word (.U (.F indexOne_typed))) (.F (.sigma .word indexOne_typed))

theorem syncPairBody_typed {Γ : List DCBPVVal} :
    DCBPVCompTyped (delayedPairTy :: Γ) syncPairBody (.app syncPairMotive (.bvar 0)) := by
  refine .recPair (.var .here) syncPairMotive_typed
    (.lam .word (.lam (.U (.F indexOne_typed)) ?_))
  refine .expand .beta (.app syncPairMotive_typed
    (.pair (.sigma .word (.U (.F indexOne_typed))) (.var (.there .here)) (.var .here))) ?_
  exact .letSync (.force (.var .here)) (.F (.sigma .word indexOne_typed))
    (.ret (.pair (.sigma .word indexOne_typed) (.var (.there (.there .here))) (.var .here)))

/-- For every typed step of the scrutinee, both the dependent let and
its type step, and the reduct has the reduced type. -/
theorem synchronized_dependent_let {Γ : List DCBPVVal} {A : DCBPVVal}
    {s s' X b : DCBPVComp} {i : Nat} (hs : DCBPVCompTyped Γ s (.F A))
    (hX : DCBPVCompTyped (A::Γ) X (.univ i)) (hb : DCBPVCompTyped (A::Γ) b X)
    (h : DCRed s s') :
    DCBPVCompTyped Γ (.dlet s b) (.letSync s X) ∧
    DCRed (.dlet s b) (.dlet s' b) ∧ DCRed (.letSync s X) (.letSync s' X) ∧
    DCBPVCompTyped Γ (.dlet s' b) (.letSync s' X) :=
  ⟨.dlet hs hX hb, .dbind h, .bind h, .dlet (dc_preservation hs h) hX hb⟩

theorem dependent_return_beta {Γ : List DCBPVVal} {A v : DCBPVVal}
    {X b : DCBPVComp} {i : Nat} (hv : DCBPVValTyped Γ v A)
    (hX : DCBPVCompTyped (A::Γ) X (.univ i)) (hb : DCBPVCompTyped (A::Γ) b X) :
    stepDCBPV (.dlet (.ret v) b) = some (substDCBPVComp 0 v b) ∧
    stepDCBPV (.letSync (.ret v) X) = some (substDCBPVComp 0 v X) ∧
    DCBPVCompTyped Γ (substDCBPVComp 0 v b) (substDCBPVComp 0 v X) ∧
    DCBPVCompTyped Γ (substDCBPVComp 0 v X) (.univ i) ∧
    isThunkable (R := Bool) (kRet v) :=
  ⟨rfl, letSync_return_beta v X, subDCBPVComp_typed (dcSingle_typed hv) hb,
    subDCBPVComp_typed (dcSingle_typed hv) hX, kRet_isThunkable v⟩

/-- Closed equality values can only be reflexivity. In particular no
returning computation of this type can finish in a false equality. -/
theorem closed_word_equality {v : DCBPVVal} {x y : UInt64}
    (hv : DCBPVValTyped [] v (.eqTy .word (.lit x) (.lit y))) : x = y :=
  dcbpv_closed_word_equality hv

theorem true_ne_false_consistency :
    ¬ ∃ v, DCBPVValTyped [] v (.eqTy .word (.lit 1) (.lit 0)) := by
  rintro ⟨v,h⟩
  exact (by decide : (1 : UInt64) ≠ 0) (closed_word_equality h)

/-- The two Boolean tags of the backtracking example denote the core
word literals 0 and 1. Evidence is an actual closed value at the
substituted second-field type of delayedPairTy. -/
@[expose] def indexFiber (b : Bool) : DCBPVVal :=
  substDCBPVVal 0 (.lit (if b then 1 else 0)) indexOne

abbrev IndexEvidence (b : Bool) := {v : DCBPVVal // DCBPVValTyped [] v (indexFiber b)}

/-- The core has no closed control primitive. The open force reads a
thunk supplied by the continuation model. Herbelin's backtracking thunk
fails the projection test and its separately observed index admits no
typed returned witness. Synchronizing the observations returns index 1. -/
theorem dcbpv_effectful_not_thunkable_blocks_herbelin :
    let w : IndexEvidence true := ⟨.refl, .refl .lit⟩
    let u := backtrack (P := IndexEvidence) w
    let m := u Bool
    let purePair : KProc Bool (DelayedSigma IndexEvidence Bool) := kRet ⟨true, kRet w⟩
    let Γ := [DCBPVVal.U (.F delayedPairTy)]
    let c := DCBPVComp.force (.bvar 0)
    DCBPVCompTyped Γ c (.F delayedPairTy) ∧
    DCBPVCompTyped Γ (.dlet c syncPairBody) (.letSync c (.app syncPairMotive (.bvar 0))) ∧
    checkForceProjection [m] c = some false ∧ ¬ isThunkable m ∧
    (¬ ∃ v, DCBPVCompTyped [] (.ret v) (.F (indexFiber (projectIndex u)))) ∧
    syncSigma m = kRet ⟨true,w⟩ ∧ checkForceProjection [purePair] c = some true := by
  intro w u m purePair Γ c
  have hc : DCBPVCompTyped Γ c (.F delayedPairTy) := .force (.var .here)
  have bad : checkForceProjection [m] c = some false := rfl
  refine ⟨hc, .dlet hc (.app syncPairMotive_typed (.var .here)) syncPairBody_typed,
    bad, ?_, ?_, syncSigma_backtrack (P := IndexEvidence) w,
    thunkable_passes_projection (kRet_isThunkable _)⟩
  · intro hm
    exact Bool.noConfusion (Option.some.inj (bad.symm.trans (thunkable_passes_projection hm)))
  · rintro ⟨v,hv⟩
    have hIndex : projectIndex u = false := (projection_disagreement (P := IndexEvidence) w).1
    rw [hIndex] at hv
    exact (by decide : (0 : UInt64) ≠ 1) (closed_word_equality (x := 0) (y := 1) (dc_ret_inv hv))

/-- Substitution of a pure pair into the same open program runs the
dependent projection all the way to a pair with a typed second field. -/
theorem syncPairBody_return_witness :
    let arg := DCBPVVal.thunk (.ret (.pair (.lit 1) (.thunk (.ret .refl))))
    let c := DCBPVComp.force (.bvar 0)
    let result := DCBPVVal.pair (.lit 1) .refl
    DCBPVValTyped [] arg (.U (.F delayedPairTy)) ∧
    DCSteps (substDCBPVComp 0 arg (.dlet c syncPairBody)) (.ret result) ∧
    DCBPVValTyped [] result (.sigma .word indexOne) := by
  intro arg c result
  refine ⟨.thunk (.ret (.pair (.sigma .word (.U (.F indexOne_typed))) .lit
    (.thunk (.ret (.refl .lit))))), ?_, .pair (.sigma .word indexOne_typed) .lit (.refl .lit)⟩
  exact .next (.dbind .force) (.next .dletRet (.next .pair
    (.next (.head .beta) (.next .beta (.next (.bind .force) (.next .letRet .refl))))))

theorem synchronized_let_witness :
    let s := DCBPVComp.force (.thunk (.ret (.lit 1)))
    let X := DCBPVComp.F (.eqTy .word (.bvar 0) (.bvar 0))
    DCBPVCompTyped [] (.dlet s (.ret .refl)) (.letSync s X) ∧
    DCRed (.dlet s (.ret .refl)) (.dlet (.ret (.lit 1)) (.ret .refl)) ∧
    DCRed (.letSync s X) (.letSync (.ret (.lit 1)) X) ∧
    DCBPVCompTyped [] (.dlet (.ret (.lit 1)) (.ret .refl)) (.letSync (.ret (.lit 1)) X) := by
  intro s X
  exact synchronized_dependent_let (A := .word) (i := 0)
    (.force (.thunk (.ret .lit))) (.F (.eqTy .word (.var .here) (.var .here)))
    (.ret (.refl (.var .here))) .force

abbrev ThunkK := ThunkValK

theorem polarized_thunk_model_consistent {S : AlgSig} {a : Ty S}
    (th : ThunkK S a) (tag i j : Nat) :
    AuroraMode.modeLe .L .K = true ∧ AuroraMode.modeLe .K .L = true ∧
    AuroraMode.modeLe .K .M0 = true ∧ AuroraMode.modeLe .M0 .K = false ∧
    DCBPVUniv.valUniv i ≠ DCBPVUniv.compUniv j ∧
    Nonempty (AdjointTyped S .M0 (.depFamily (.thunkK a) tag)) ∧
    (∀ k : AdjointSort S, ¬ Nonempty (AdjointTyped S .K (.depFamily k tag))) ∧
    (¬ Nonempty (AdjointTyped S .M0 (.depFamily (.negCoterm a) tag))) ∧
    (¬ ∃ v, DCBPVValTyped [] v (.eqTy .word (.lit 1) (.lit 0))) := by
  refine ⟨rfl,rfl,rfl,rfl,dcbpv_universes_distinct i j,
    ⟨thunkValK_enables_M0_dep_indexing th tag⟩, ?_, ?_, true_ne_false_consistency⟩
  · rintro k ⟨d⟩
    exact bare_K_cannot_index_dep_family d
  · rintro ⟨d⟩
    cases d with
    | depIndex _ idx _ => cases idx

/-- The System D erasure realizes both observations of the delayed
dependent pair. A second projection reports the tag of the pair whose
witness was actually returned, even though the first projection saw zero. -/
theorem backtrack_observations {P : Bool → Type} (w : P true) :
    let c := fun k => CmdD.cut herbelinBacktrackTerm lazyPairD .neg k
    SysDBetaEta (c (.proj1 readBoolD)) (.done (projectIndex (backtrack w)).toNat) ∧
    SysDBetaEta (c (.proj2 readUnitD)) (.done (projectWitness (backtrack w)).1.toNat) := by
  intro c
  have h₁ := runCuts_beta 6 (c (.proj1 readBoolD))
  have h₂ := runCuts_beta 6 (c (.proj2 readUnitD))
  unfold c at *
  rw [herbelin_local_reductions.2.1] at h₁
  rw [herbelin_local_reductions.2.2] at h₂
  rw [(projection_disagreement w).1, (projection_disagreement w).2]
  exact ⟨h₁,h₂⟩


theorem dependent_return_beta_witness :
    let X := DCBPVComp.F (.eqTy .word (.bvar 0) (.bvar 0))
    DCBPVCompTyped [] (.ret .refl) (substDCBPVComp 0 (.lit 1) X) ∧
      isThunkable (R := Bool) (kRet (DCBPVVal.lit 1)) := by
  intro X
  obtain ⟨_,_,ht,_,hv⟩ := dependent_return_beta (Γ := []) (A := .word) (v := .lit 1)
    (X := X) (b := .ret .refl) (i := 0) .lit
    (.F (.eqTy .word (.var .here) (.var .here))) (.ret (.refl (.var .here)))
  exact ⟨ht,hv⟩


end Aurora.Meta.PolarizedMetatheory
end
