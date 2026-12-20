module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTTJudgments
public import Aurora.Core.DependentTyping.Constructors
public import Aurora.Core.ABTAndCAM.KernelIntern

/-!
# CaTT on the kernel's valence-indexed ABTs

Names index free slots in a sparse environment. The pasting telescope and
return type are local to a coherence (Benjamin–Finster–Mimram §4.2). Quote
their slots as closed labels, so ambient ABT substitution can see only the
arguments. The first two children of Coh are this signature. Every valid
pasting scheme has at least one argument, disjoint from kernel reflexivity.
-/
public section
namespace Aurora.Core.Polygraph

open Aurora.Core.ABT Aurora.Core.DependentTyping

abbrev CaTTArenaTele := List (Nat × ABT)

private theorem liftZero (σ : Nat → ABT) : liftSubst 0 σ = σ := by
  funext i
  simpa only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    using rename_id (σ i)

private def slot (x : Nat) : ABT := .node (.Data x 0) .nil

private def signatureTele : CaTTArenaTele → ABT
  | [] => .node (.Coh 0) .nil
  | (x,A)::Γ => .node (.Coh 3)
      (.cons 0 (slot x) (.cons 0 (subst slot A) (.cons 0 (signatureTele Γ) .nil)))

private def packArgs : (xs : List ABT) → ScopedKids (List.replicate xs.length 0)
  | [] => .nil
  | x::xs => .cons 0 x (packArgs xs)

/-- A coherence signature followed by its ordered argument spine. -/
def mkCaTTCoh (Γ : CaTTArenaTele) (A : ABT) (xs : List ABT) : ABT :=
  .node (.Coh (xs.length + 2))
    (.cons 0 (signatureTele Γ) (.cons 0 (subst slot A) (packArgs xs)))

private theorem subst_signature (σ : Nat → ABT) :
    (Γ : CaTTArenaTele) → subst σ (signatureTele Γ) = signatureTele Γ
  | [] => rfl
  | (_,_)::Γ => by
    simp only [signatureTele, subst, substKids, liftZero, subst_subst, subst_signature σ Γ]
    rfl

private theorem subst_coh (σ : Nat → ABT) (Γ : CaTTArenaTele) (A : ABT) (xs : List ABT) :
    subst σ (mkCaTTCoh Γ A xs) = mkCaTTCoh Γ A (xs.map (subst σ)) := by
  have pack : ∀ (xs : List ABT), HEq (substKids σ (packArgs xs)) (packArgs (xs.map (subst σ))) := by
    intro ys
    induction ys with
    | nil => exact HEq.rfl
    | cons y ys ih =>
      simp only [packArgs, substKids, liftZero]
      congr 1
      all_goals first | exact ih | simp
  simp only [mkCaTTCoh, subst, substKids, liftZero, subst_signature, subst_subst]
  have hp := pack xs
  have hl := List.length_map (f := subst σ) (as := xs)
  generalize xs.map (subst σ) = ys at *
  generalize packArgs ys = zs at *
  generalize ys.length = n at *
  subst n
  rw [← eq_of_heq hp]
  rfl

mutual
  @[expose] def interpCaTTToABT : CaTTTerm → ABT
    | .var x => .bvar x
    | .coh Γ A σ => mkCaTTCoh (interpCaTTContext Γ) (interpCaTTTy A) ((interpCaTTArgs σ).map Prod.snd)

  @[expose] def interpCaTTTy : CaTTTy → ABT
    | .star => mkUniv 0
    | .arr A s t => mkEq (interpCaTTTy A) (interpCaTTToABT s) (interpCaTTToABT t)

  @[expose] def interpCaTTContext : CaTTTele → CaTTArenaTele
    | [] => []
    | (x,A)::Γ => (x,interpCaTTTy A)::interpCaTTContext Γ

  @[expose] def interpCaTTArgs : GlobSubst → CaTTArenaTele
    | [] => []
    | (x,t)::σ => (x,interpCaTTToABT t)::interpCaTTArgs σ
end

/-- The ambient substitution is total outside its finite support. -/
@[expose] def arenaEnv (xs : CaTTArenaTele) (i : Nat) : ABT :=
  (lookupCell xs i).getD (.bvar i)

private theorem lookup_env (σ : GlobSubst) (i : Nat) :
    interpCaTTToABT ((lookupCell σ i).getD (.var i)) = arenaEnv (interpCaTTArgs σ) i := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    rcases p with ⟨x,t⟩
    unfold arenaEnv at *
    simp only [interpCaTTArgs, lookupCell]
    split
    · rfl
    · exact ih

mutual
  /-- Substitution commutes even for open, partially supplied terms.
  Both sides substitute into arguments but never into the binding signature. -/
  theorem interpCaTT_subst_commutes (σ : GlobSubst) (t : CaTTTerm) :
      interpCaTTToABT (applyGlobSubstTerm σ t) =
        subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTToABT t) := by
    cases t with
    | var x => exact lookup_env σ x
    | coh Γ A τ =>
      simp only [applyGlobSubstTerm, interpCaTTToABT, subst_coh, interpArgs_compose σ τ]

  theorem interpArgs_compose (σ τ : GlobSubst) :
      (interpCaTTArgs (composeGlobSubst σ τ)).map Prod.snd =
        ((interpCaTTArgs τ).map Prod.snd).map (subst (arenaEnv (interpCaTTArgs σ))) := by
    cases τ with
    | nil => rfl
    | cons p τ =>
      rcases p with ⟨x,t⟩
      simp only [composeGlobSubst, interpCaTTArgs, List.map_cons,
        interpCaTT_subst_commutes σ t, interpArgs_compose σ τ]
end

theorem interpCaTTTy_subst_commutes (σ : GlobSubst) : (A : CaTTTy) →
    interpCaTTTy (applyGlobSubstTy σ A) =
      subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTTy A)
  | .star => rfl
  | .arr A _ _ => by
    simp only [applyGlobSubstTy, interpCaTTTy, mkEq, subst, substKids, liftZero,
      interpCaTT_subst_commutes, interpCaTTTy_subst_commutes σ A]

mutual
  /-- Inspect the hom tower, rejecting every other head in the type. -/
  @[expose] def arenaDim : ABT → Option Nat
    | .node (.Univ 0 false) _ => some 0
    | .node .Hom ts => (homDomainDim ts).map Nat.succ
    | _ => none

  @[expose] def homDomainDim : {ks : List Nat} → ScopedKids ks → Option Nat
    | _, .nil => none
    | _, .cons _ A _ => arenaDim A
end

theorem interpCaTT_dim : (A : CaTTTy) → arenaDim (interpCaTTTy A) = some A.dim
  | .star => rfl
  | .arr A _ _ => by
    simp only [interpCaTTTy, mkEq, arenaDim, homDomainDim, interpCaTT_dim A, Option.map_some,
      CaTTTy.dim]

theorem interpCaTT_endpoints (σ : GlobSubst) (A : CaTTTy) (s t : CaTTTerm) :
    interpCaTTTy (applyGlobSubstTy σ (.arr A s t)) =
      mkEq (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTTy A))
        (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTToABT s))
        (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTToABT t)) := by
  simp only [applyGlobSubstTy, interpCaTTTy, interpCaTTTy_subst_commutes, interpCaTT_subst_commutes]

/- The free slots of a globular ABT are precisely the variables reachable
on zero-valence edges. Local labels in the two signature children are closed. -/
mutual
  @[expose] def arenaSlots : ABT → List Nat
    | .bvar i => [i]
    | .node _ kids => arenaKidSlots kids
  @[expose] def arenaKidSlots : {ks : List Nat} → ScopedKids ks → List Nat
    | _, .nil => []
    | _, .cons 0 t ts => arenaSlots t ++ arenaKidSlots ts
    | _, .cons (_+1) _ ts => arenaKidSlots ts
end

mutual
  private theorem slot_closed : (t : ABT) → arenaSlots (subst slot t) = []
    | .bvar _ => rfl
    | .node _ kids => slots_closed kids
  private theorem slots_closed :
      {ks : List Nat} → (ts : ScopedKids ks) → arenaKidSlots (substKids slot ts) = []
    | _, .nil => rfl
    | _, .cons 0 t ts => by
      simp only [substKids, liftZero, arenaKidSlots, slot_closed t, slots_closed ts, List.nil_append]
    | _, .cons (_+1) _ ts => slots_closed ts
end

private theorem signature_closed : (Γ : CaTTArenaTele) → arenaSlots (signatureTele Γ) = []
  | [] => rfl
  | (_,_)::Γ => by
    simp only [signatureTele, arenaSlots, arenaKidSlots, slot_closed, signature_closed Γ, List.nil_append]
    rfl

private theorem args_open (Γ : CaTTArenaTele) (A : ABT) (xs : List ABT) :
    arenaSlots (mkCaTTCoh Γ A xs) = xs.flatMap arenaSlots := by
  have h : arenaKidSlots (packArgs xs) = xs.flatMap arenaSlots := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [packArgs, arenaKidSlots, List.flatMap_cons, ih]
  simp only [mkCaTTCoh, arenaSlots, arenaKidSlots, signature_closed, slot_closed, List.nil_append, h]

private theorem context_map (Γ : CaTTTele) :
    interpCaTTContext Γ = Γ.map (fun p => (p.1,interpCaTTTy p.2)) := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => cases p; simp only [interpCaTTContext, ih, List.map_cons]

private theorem args_map (σ : GlobSubst) :
    interpCaTTArgs σ = σ.map (fun p => (p.1,interpCaTTToABT p.2)) := by
  induction σ with
  | nil => rfl
  | cons p σ ih => cases p; simp only [interpCaTTArgs, ih, List.map_cons]

theorem interpCaTT_names (Γ : CaTTTele) : names (interpCaTTContext Γ) = names Γ := by
  simp only [names, context_map, List.map_map]
  rfl

private theorem args_snoc (σ : GlobSubst) (x : Nat) (t : CaTTTerm) :
    interpCaTTArgs (σ ++ [(x,t)]) = interpCaTTArgs σ ++ [(x,interpCaTTToABT t)] := by
  simp only [args_map, List.map_append, List.map_cons, List.map_nil]

private theorem snoc_size {α : Type} [SizeOf α] (xs : List α) (x : α) :
    sizeOf (xs ++ [x]) = sizeOf xs + sizeOf x + 1 := by
  induction xs with
  | nil => simp <;> omega
  | cons _ _ ih => simp [ih] <;> omega

mutual
  theorem CaTTTyping.arena_support {Δ t A} (h : CaTTTyping Δ t A) :
      arenaSlots (interpCaTTToABT t) = freeVarsTerm t := by
    match h with
    | .var .. => rfl
    | @CaTTTyping.coh _ Γ B σ _ hB _ hσ =>
      have closed : (freeVarsTy B).filter (fun x => !(memNat x (names Γ))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [(memNat_eq_true_iff _ _).mpr (hB.support _ hx)]
      simp only [interpCaTTToABT, args_open, hσ.arena_support, freeVarsTerm, closed, List.nil_append]
  termination_by sizeOf t

  theorem CaTTSubstTyping.arena_support {Δ Γ σ} (h : CaTTSubstTyping Δ Γ σ) :
      ((interpCaTTArgs σ).map Prod.snd).flatMap arenaSlots = freeVarsSub σ := by
    match h with
    | .empty .. => rfl
    | @CaTTSubstTyping.snoc _ _ σ x _ t hs _ _ ht =>
      have hs' : freeVarsSub (σ ++ [(x,t)]) = freeVarsSub σ ++ freeVarsTerm t := by
        clear hs ht
        induction σ with
        | nil => simp [freeVarsSub]
        | cons p σ ih => cases p; simp only [List.cons_append, freeVarsSub, ih, List.append_assoc]
      simp only [args_snoc, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hs.arena_support, ht.arena_support, hs']
  termination_by sizeOf σ
  decreasing_by all_goals simp only [snoc_size, Prod.mk.sizeOf_spec]; omega
end

theorem CaTTTyTyping.arena_support {Γ A} (h : CaTTTyTyping Γ A) :
    arenaSlots (interpCaTTTy A) = freeVarsTy A := by
  match h with
  | .star .. => rfl
  | .arr hA hs ht =>
    simp only [interpCaTTTy, mkEq, arenaSlots, arenaKidSlots, hA.arena_support, hs.arena_support,
      ht.arena_support, List.append_nil, freeVarsTy, List.append_assoc]
termination_by sizeOf A

/-- The directed rule tests *typed* endpoints against their respective
faces. The other rule checks the entire Hom against the pasting telescope. -/
inductive ArenaBoundary (Γ : CaTTTele) : ABT → Prop where
  | directed {A s t k} :
      arenaDim A = some k → k + 1 = teleDim Γ →
      (∀ i, i ∈ arenaSlots s ++ arenaSlots A ↔ i ∈ names (interpCaTTContext (sourceBoundaryCtx k Γ))) →
      (∀ i, i ∈ arenaSlots t ++ arenaSlots A ↔ i ∈ names (interpCaTTContext (targetBoundaryCtx k Γ))) →
      ArenaBoundary Γ (mkEq A s t)
  | full {A s t} :
      (∀ i, i ∈ arenaSlots (mkEq A s t) ↔ i ∈ names (interpCaTTContext Γ)) →
      ArenaBoundary Γ (mkEq A s t)

theorem CaTTBoundary.interp {Γ A} (hb : CaTTBoundary Γ A) (hA : CaTTTyTyping Γ A) :
    ArenaBoundary Γ (interpCaTTTy A) := by
  cases hb with
  | directed hd hl hr =>
    cases hA with
    | arr hA hs ht =>
      exact .directed (interpCaTT_dim _) hd
        (by simpa only [hs.arena_support, hA.arena_support, interpCaTT_names] using hl)
        (by simpa only [ht.arena_support, hA.arena_support, interpCaTT_names] using hr)
  | full h =>
    have he := hA.arena_support
    rw [interpCaTTTy] at he ⊢
    exact .full (by simpa only [he, interpCaTT_names] using h)

/- This is the globular fragment's typing on ABT. It keeps the pasting and
boundary certificates with the coherence signature. The core equality
checker has a different rule for Coh 2, namely reflexivity. -/
mutual
  inductive ArenaCtx : CaTTArenaTele → Prop where
    | empty : ArenaCtx []
    | snoc {Γ x A} : ArenaCtx Γ → x ∉ names Γ → ArenaTy Γ A → ArenaCtx (Γ ++ [(x,A)])

  inductive ArenaTy : CaTTArenaTele → ABT → Prop where
    | star {Γ} : ArenaCtx Γ → ArenaTy Γ (mkUniv 0)
    | hom {Γ A s t} : ArenaTy Γ A → ArenaTerm Γ s A → ArenaTerm Γ t A →
        ArenaTy Γ (mkEq A s t)

  inductive ArenaTerm : CaTTArenaTele → ABT → ABT → Prop where
    | var {Γ x A} : ArenaCtx Γ → (x,A) ∈ Γ → ArenaTerm Γ (.bvar x) A
    | coh {Δ Γ A σ} : PsValid Γ → ArenaTy (interpCaTTContext Γ) A → ArenaBoundary Γ A →
        ArenaArgs Δ (interpCaTTContext Γ) σ →
        ArenaTerm Δ (mkCaTTCoh (interpCaTTContext Γ) A (σ.map Prod.snd)) (subst (arenaEnv σ) A)

  inductive ArenaArgs : CaTTArenaTele → CaTTArenaTele → CaTTArenaTele → Prop where
    | empty {Δ} : ArenaCtx Δ → ArenaArgs Δ [] []
    | snoc {Δ Γ σ x A t} : ArenaArgs Δ Γ σ → x ∉ names Γ → ArenaTy Γ A →
        ArenaTerm Δ t (subst (arenaEnv σ) A) →
        ArenaArgs Δ (Γ ++ [(x,A)]) (σ ++ [(x,t)])
end

private theorem context_snoc (Γ : CaTTTele) (x : Nat) (A : CaTTTy) :
    interpCaTTContext (Γ ++ [(x,A)]) = interpCaTTContext Γ ++ [(x,interpCaTTTy A)] := by
  simp only [context_map, List.map_append, List.map_cons, List.map_nil]

mutual
  theorem CaTTCtxTyping.interp {Γ} (h : CaTTCtxTyping Γ) : ArenaCtx (interpCaTTContext Γ) := by
    match h with
    | .empty => exact .empty
    | .snoc hΓ hx hA =>
      rw [context_snoc]
      exact .snoc hΓ.interp (by rwa [interpCaTT_names]) hA.interp
  termination_by sizeOf Γ
  decreasing_by all_goals simp only [snoc_size, Prod.mk.sizeOf_spec]; omega

  theorem CaTTTyTyping.interp {Γ A} (h : CaTTTyTyping Γ A) :
      ArenaTy (interpCaTTContext Γ) (interpCaTTTy A) := by
    match h with
    | .star hΓ => exact .star hΓ.interp
    | .arr hA hs ht => exact .hom hA.interp hs.interp ht.interp
  termination_by sizeOf Γ + sizeOf A
  decreasing_by all_goals simp <;> omega

  theorem CaTTTyping.interp {Δ t A} (h : CaTTTyping Δ t A) :
      ArenaTerm (interpCaTTContext Δ) (interpCaTTToABT t) (interpCaTTTy A) := by
    match h with
    | .var hΔ hx =>
      apply ArenaTerm.var hΔ.interp
      rw [context_map]
      exact List.mem_map.mpr ⟨_,hx,rfl⟩
    | .coh hp hA hb hσ =>
      rw [interpCaTTTy_subst_commutes]
      exact .coh hp hA.interp (hb.interp hA) hσ.interp
  termination_by sizeOf Δ + sizeOf t
  decreasing_by all_goals simp <;> omega

  theorem CaTTSubstTyping.interp {Δ Γ σ} (h : CaTTSubstTyping Δ Γ σ) :
      ArenaArgs (interpCaTTContext Δ) (interpCaTTContext Γ) (interpCaTTArgs σ) := by
    match h with
    | .empty hΔ => exact .empty hΔ.interp
    | .snoc hσ hx hA ht =>
      rw [context_snoc, args_snoc]
      exact .snoc hσ.interp (by rwa [interpCaTT_names]) hA.interp
        (by rw [← interpCaTTTy_subst_commutes]; exact ht.interp)
  termination_by sizeOf Δ + sizeOf Γ + sizeOf σ
  decreasing_by all_goals simp only [snoc_size, Prod.mk.sizeOf_spec, List.nil.sizeOf_spec]; omega
end

/-- A valid pasting application cannot be confused with Coh 2 (refl). -/
theorem interpCaTT_coh_arity {Δ Γ A σ B} (ht : CaTTTyping Δ (.coh Γ A σ) B) :
    ∃ n, 2 < n ∧ ∃ kids, interpCaTTToABT (.coh Γ A σ) = .node (.Coh n) kids := by
  cases ht with
  | coh hp _ _ hs =>
    have hΓ : Γ ≠ [] := by
      intro h
      subst Γ
      exact Bool.false_ne_true ((psValid_iff_isValidPsTele _).mp hp)
    refine ⟨((interpCaTTArgs σ).map Prod.snd).length + 2, ?_, _, rfl⟩
    have hn : σ.length = Γ.length := by
      simpa only [names, List.length_map] using congrArg List.length hs.names_eq
    rw [args_map, List.length_map, List.length_map, hn]
    have : 0 < Γ.length := by
      cases Γ with
      | nil => contradiction
      | cons => exact Nat.succ_pos _
    omega

/-- Check the term in its ambient context before allocating a handle. -/
@[expose] def internCaTT (a : HomoiconicArena) (Γ : CaTTTele) (t : CaTTTerm) :=
  if checkCaTTTerm Γ t then a.internABT? (interpCaTTToABT t) else none

theorem internCaTT_success (a : HomoiconicArena) (Γ : CaTTTele) (t : CaTTTerm) :
    (internCaTT a Γ t).isSome = true ↔
      (∃ A, CaTTTyping Γ t A) ∧
      a.nodes.size + HomoiconicArena.nodeCount (interpCaTTToABT t) < 2147483648 := by
  simp only [internCaTT, checkCaTTTerm, HomoiconicArena.internABT?,
    ← inferCaTT_eq_some_iff_typing]
  rw [← Option.isSome_iff_exists]
  by_cases h : (inferCaTT Γ t).isSome = true
  · by_cases k : a.nodes.size + HomoiconicArena.nodeCount (interpCaTTToABT t) < 2147483648 <;>
      simp [h,k]
  · simp [h]

theorem internCaTT_subst_checked {Γ Δ t A σ} (ht : inferCaTT Γ t = some A)
    (hs : checkTelescopicSubst Δ Γ σ = true) {a b : HomoiconicArena} (va : a.Valid)
    {h : CamHandle} (ok : internCaTT a Δ (applyGlobSubstTerm σ t) = some (b,h)) :
    b.Valid ∧
    b.uninternABT b.nodes.size h = some (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTToABT t)) ∧
    ArenaTerm (interpCaTTContext Δ) (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTToABT t))
      (subst (arenaEnv (interpCaTTArgs σ)) (interpCaTTTy A)) := by
  rw [← interpCaTT_subst_commutes, ← interpCaTTTy_subst_commutes]
  simp only [internCaTT, checkCaTTTerm, inferCaTT_subst_preserves_type ht hs, Option.isSome_some,
    ↓reduceIte] at ok
  obtain ⟨vb,read,_⟩ := a.internABT_checked_roundtrip va _ b h ok
  exact ⟨vb,read,(inferCaTT_eq_some_iff_typing.mp (inferCaTT_subst_preserves_type ht hs)).interp⟩

/-- Exercise a non-reflexive boundary with a nested composition and identity. -/
theorem catt_left_unitor_arena :
    ArenaTerm (interpCaTTContext oneCellTele)
      (interpCaTTToABT (.coh oneCellTele leftUnitorTy (idSub oneCellTele)))
      (interpCaTTTy leftUnitorTy) ∧
    arenaDim (interpCaTTTy leftUnitorTy) = some 2 :=
  ⟨catt_typing_witness.2.2.2.2.interp, interpCaTT_dim leftUnitorTy⟩

end Aurora.Core.Polygraph
end
