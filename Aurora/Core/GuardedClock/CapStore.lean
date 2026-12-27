module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Stratified

public section

namespace Aurora.Core.GuardedClock

/-! ## 3. Step-Indexed Higher-Order Capability Store (`CapStore ≃ FinMap CapId (▷ SemPred CapStore)`) -/

/-- Capability identifier indexing entries in `CapStore`. -/
abbrev CapId := Nat

/-- Constructive finite association map `FinMap K V` (`0` Mathlib, `0 Classical.choice`). -/
structure FinMap (K V : Type) where
  entries : List (K × V)
  deriving DecidableEq, Repr

namespace FinMap

@[expose] def empty {K V : Type} : FinMap K V := ⟨[]⟩

@[expose] def lookup? {V : Type} (m : FinMap CapId V) (k : CapId) : Option V :=
  let rec go : List (CapId × V) → Option V
    | [] => none
    | (k', v) :: rest => if k' == k then some v else go rest
  go m.entries

@[expose] def insert {V : Type} (m : FinMap CapId V) (k : CapId) (v : V) : FinMap CapId V :=
  ⟨(k, v) :: m.entries.filter (fun p => p.1 != k)⟩

@[expose] def mapVal {K V₁ V₂ : Type} (f : V₁ → V₂) (m : FinMap K V₁) : FinMap K V₂ :=
  ⟨m.entries.map (fun p => (p.1, f p.2))⟩

theorem mapVal_id {K V : Type} (m : FinMap K V) : m.mapVal (fun x => x) = m := by
  cases m
  simp [mapVal]

theorem mapVal_comp {K V₁ V₂ V₃ : Type} (g : V₂ → V₃) (f : V₁ → V₂) (m : FinMap K V₁) :
    (m.mapVal f).mapVal g = m.mapVal (fun x => g (f x)) := by
  cases m
  simp only [mapVal, List.map_map]
  rfl

theorem lookup?_mapVal {V₁ V₂ : Type} (f : V₁ → V₂) (m : FinMap CapId V₁) (k : CapId) :
    (m.mapVal f).lookup? k = (m.lookup? k).map f := by
  cases m with
  | mk es =>
    dsimp only [mapVal, lookup?]
    induction es with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      dsimp only [List.map, lookup?.go]
      cases k' == k
      · exact ih
      · rfl

theorem mapVal_commute {K X Y X' Y' : Type}
    (f : X → Y) (g : X' → Y') (r : X → X') (t : Y → Y')
    (h : ∀ x, t (f x) = g (r x)) (m : FinMap K X) (m' : FinMap K X')
    (hm : m.mapVal r = m') : (m.mapVal f).mapVal t = m'.mapVal g := by
  subst m'
  rw [mapVal_comp, mapVal_comp, funext h]

private theorem mapVal_inverse {K X Y : Type} (f : X → Y) (g : Y → X)
    (h : ∀ x, g (f x) = x) (m : FinMap K X) : (m.mapVal f).mapVal g = m := by
  rw [mapVal_comp, show (fun x => g (f x)) = (fun x => x) from funext h, mapVal_id]

theorem key_mapVal {X Y : Type} (f : X → Y) (m : FinMap CapId X) (k : CapId) :
    ((m.mapVal f).lookup? k).isSome = (m.lookup? k).isSome := by
  rw [lookup?_mapVal]
  cases m.lookup? k <;> rfl

end FinMap

/-- Lift `FinMap K` functorially to any `StratFamily`. -/
@[expose] def finMapStratFamily (K : Type) (A : StratFamily) : StratFamily where
  Carrier  := fun n => FinMap K (A.Carrier n)
  restrict := @fun _ m => m.mapVal A.restrict

/-- Hereditary step-`(n + 1)` semantic predicate extending a step-`n` predicate `prevPred : P₀`
along the store restriction `restS : S₁ → S₀`. -/
structure NextSemPred {S₁ S₀ P₀ : Type}
    (restS : S₁ → S₀) (holds₀ : P₀ → S₀ → Prop) where
  holdsNow   : S₁ → Prop
  prevPred   : P₀
  hereditary : ∀ s₁ : S₁, holdsNow s₁ → holds₀ prevPred (restS s₁)

/-- Stage-`n` data resolving `CapStore_n = FinMap CapId (▷ SemPred)_n` constructively in `Type 0`. -/
structure CapStageData : Type 1 where
  LaterPred : Type
  SemPred   : Type
  restLater : SemPred → LaterPred
  holdsAt   : SemPred → FinMap CapId LaterPred → Prop

/-- Pure structural recursion constructing `CapStore` and `SemPred CapStore` simultaneously across
all stages `n : Nat` (`0` axioms, `0` universe bumps, `CapStore_n : Type 0`). -/
@[expose] def capStage : Nat → CapStageData
  | 0 =>
    { LaterPred := PUnit
      SemPred   := FinMap CapId PUnit → Prop
      restLater := fun _ => PUnit.unit
      holdsAt   := fun P s => P s }
  | n + 1 =>
    let d := capStage n
    let NextP := NextSemPred (FinMap.mapVal (K := CapId) d.restLater) d.holdsAt
    { LaterPred := d.SemPred
      SemPred   := NextP
      restLater := fun P => P.prevPred
      holdsAt   := fun P s => P.holdsNow s }

/-- Stratified presheaf family `semPredCapStoreFamily` (`SemPred CapStore`). -/
@[expose] def semPredCapStoreFamily : StratFamily where
  Carrier  := fun n => (capStage n).SemPred
  restrict := @fun _ P => P.prevPred

/-- Stratified presheaf family `capStoreFamily` (`CapStore`). -/
@[expose] def capStoreFamily : StratFamily where
  Carrier  := fun n => FinMap CapId (capStage n).LaterPred
  restrict := @fun n s => s.mapVal (capStage n).restLater

/-- **Higher-Order Step-Indexed Capability Store (`CapStore`)**:
coherent tower of finite maps of delayed stage predicates. -/
abbrev CapStore := Tower capStoreFamily

/-- A tower of hereditary predicates on finite stage stores. -/
abbrev SemPredCapStore := Tower semPredCapStoreFamily

/-- Stagewise conversion `(capStage n).LaterPred → (LaterFamily semPredCapStoreFamily).Carrier n`. -/
@[expose] def laterPredToFamily :
    (n : Nat) → (capStage n).LaterPred → (LaterFamily semPredCapStoreFamily).Carrier n
  | 0,     x => x
  | _ + 1, x => x

/-- Inverse stagewise conversion `(LaterFamily semPredCapStoreFamily).Carrier n → (capStage n).LaterPred`. -/
@[expose] def familyToLaterPred :
    (n : Nat) → (LaterFamily semPredCapStoreFamily).Carrier n → (capStage n).LaterPred
  | 0,     x => x
  | _ + 1, x => x

private theorem laterPred_roundtrip_left :
    (n : Nat) → (x : (capStage n).LaterPred) →
    familyToLaterPred n (laterPredToFamily n x) = x
  | 0,     _ => rfl
  | _ + 1, _ => rfl

private theorem laterPred_roundtrip_right :
    (n : Nat) → (y : (LaterFamily semPredCapStoreFamily).Carrier n) →
    laterPredToFamily n (familyToLaterPred n y) = y
  | 0,     _ => rfl
  | _ + 1, _ => rfl

theorem laterPredToFamily_comm_restrict :
    (n : Nat) → (x : (capStage (n + 1)).LaterPred) →
    (LaterFamily semPredCapStoreFamily).restrict (laterPredToFamily (n + 1) x) =
      laterPredToFamily n ((capStage n).restLater x)
  | 0,     _ => rfl
  | _ + 1, _ => rfl

theorem familyToLaterPred_comm_restrict :
    (n : Nat) → (y : (LaterFamily semPredCapStoreFamily).Carrier (n + 1)) →
    (capStage n).restLater (familyToLaterPred (n + 1) y) =
      familyToLaterPred n ((LaterFamily semPredCapStoreFamily).restrict y)
  | 0,     _ => rfl
  | _ + 1, _ => rfl

/-- **Unfold `CapStore → Tower (FinMap CapId (▷ SemPred CapStore))` (`unfoldCapStore`).** -/
@[expose] def unfoldCapStore (s : CapStore) :
    Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily)) where
  atStage  := fun n => (s.atStage n).mapVal (laterPredToFamily n)
  coherent := fun n =>
    FinMap.mapVal_commute (laterPredToFamily (n + 1)) (laterPredToFamily n)
      (capStage n).restLater ((LaterFamily semPredCapStoreFamily).restrict (n := n))
      (laterPredToFamily_comm_restrict n) (s.atStage (n + 1)) (s.atStage n) (s.coherent n)

/-- **Fold `Tower (FinMap CapId (▷ SemPred CapStore)) → CapStore` (`foldCapStore`).** -/
@[expose] def foldCapStore
    (m : Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily))) : CapStore where
  atStage  := fun n => (m.atStage n).mapVal (familyToLaterPred n)
  coherent := fun n =>
    FinMap.mapVal_commute (familyToLaterPred (n + 1)) (familyToLaterPred n)
      ((LaterFamily semPredCapStoreFamily).restrict (n := n)) (capStage n).restLater
      (familyToLaterPred_comm_restrict n) (m.atStage (n + 1)) (m.atStage n) (m.coherent n)

/-- These two conversions just expose the stagewise definition of
`capStoreFamily`. They commute with restriction, including at zero. -/
theorem capStore_iso_roundtrip :
    (∀ s : CapStore, foldCapStore (unfoldCapStore s) = s) ∧
    (∀ m : Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily)),
      unfoldCapStore (foldCapStore m) = m) := by
  constructor
  · intro s
    apply Tower.ext
    intro n
    exact FinMap.mapVal_inverse (laterPredToFamily n) (familyToLaterPred n)
      (laterPred_roundtrip_left n) (s.atStage n)
  · intro m
    apply Tower.ext
    intro n
    exact FinMap.mapVal_inverse (familyToLaterPred n) (laterPredToFamily n)
      (laterPred_roundtrip_right n) (m.atStage n)

/-- Pack a concrete finite map `FinMap CapId (▷ SemPred CapStore)` directly into a `CapStore`. -/
@[expose] def packCapStore
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))) : CapStore :=
  foldCapStore
    { atStage  := fun n => m.mapVal (fun t => t.atStage n)
      coherent := fun n => by
        dsimp only [finMapStratFamily]
        rw [FinMap.mapVal_comp]
        have hEq : (fun t : Tower (LaterFamily semPredCapStoreFamily) =>
            (LaterFamily semPredCapStoreFamily).restrict (t.atStage (n + 1))) =
            (fun t => t.atStage n) :=
          funext (fun t => t.coherent n)
        rw [hEq] }

/-- Every stage recovers the entire input map observed at that stage,
including the order and multiplicity of its entries. -/
theorem unfoldCapStore_packCapStore
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))) (n : Nat) :
    (unfoldCapStore (packCapStore m)).atStage n = m.mapVal (fun t => t.atStage n) := by
  unfold packCapStore
  rw [capStore_iso_roundtrip.2]

private theorem entries_ext {A : StratFamily} {K : Type}
    (xs ys : List (K × Tower A))
    (h : ∀ n, xs.map (fun p => (p.1, p.2.atStage n)) =
      ys.map (fun p => (p.1, p.2.atStage n))) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h 0
  | cons x xs ih =>
    cases ys with
    | nil => cases h 0
    | cons y ys =>
      have heads := fun n => List.cons.inj (h n) |>.1
      have k : x.1 = y.1 := (Prod.mk.inj (heads 0)).1
      have t : x.2 = y.2 := Tower.ext (fun n => (Prod.mk.inj (heads n)).2)
      have xy : x = y := Prod.ext k t
      rw [xy, ih ys (fun n => (List.cons.inj (h n)).2)]

/-- In particular this covers every duplicate-free canonical map. Positional
comparison proves more than lookup equality, even with shadowed keys. -/
theorem packCapStore_injective
    {m m' : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))}
    (eq : packCapStore m = packCapStore m') : m = m' := by
  cases m with
  | mk xs =>
    cases m' with
    | mk ys =>
      apply congrArg FinMap.mk
      apply entries_ext
      intro n
      have same := congrArg (fun s => (unfoldCapStore s).atStage n) eq
      rw [unfoldCapStore_packCapStore, unfoldCapStore_packCapStore] at same
      exact congrArg FinMap.entries same

private theorem unfold_entries_length (s : CapStore) :
    (n : Nat) → ((unfoldCapStore s).atStage n).entries.length =
      ((unfoldCapStore s).atStage 0).entries.length
  | 0 => rfl
  | n + 1 => by
    have h := congrArg (fun m => m.entries.length) ((unfoldCapStore s).coherent n)
    change (((unfoldCapStore s).atStage (n + 1)).entries.map _).length = _ at h
    rw [List.length_map] at h
    exact h.trans (unfold_entries_length s n)

private theorem unfold_entries_fst (s : CapStore) :
    (n i : Nat) → (hi : i < ((unfoldCapStore s).atStage 0).entries.length) →
      (((unfoldCapStore s).atStage n).entries[i]'(by rw [unfold_entries_length s n]; exact hi)).1 =
      (((unfoldCapStore s).atStage 0).entries[i]'hi).1
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    have h := congrArg (fun m => m.entries[i]?) ((unfoldCapStore s).coherent n)
    change ((((unfoldCapStore s).atStage (n + 1)).entries.map _)[i]?) = _ at h
    have hi1 : i < ((unfoldCapStore s).atStage (n + 1)).entries.length := by
      rw [unfold_entries_length s (n + 1)]; exact hi
    have hin : i < ((unfoldCapStore s).atStage n).entries.length := by
      rw [unfold_entries_length s n]; exact hi
    rw [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hin,
      Option.map_some] at h
    exact ((Prod.mk.inj (Option.some.inj h)).1).trans (unfold_entries_fst s n i hi)

/-- Constructive inverse of `packCapStore`: extracts a coherent tower for each slot
of `s` in exact positional order (`0` axioms, `0 Classical.choice`). -/
@[expose] def unpackCapStore (s : CapStore) :
    FinMap CapId (Tower (LaterFamily semPredCapStoreFamily)) :=
  let base := ((unfoldCapStore s).atStage 0).entries
  ⟨List.ofFn fun i : Fin base.length =>
    (base[i].1,
     { atStage := fun n =>
         (((unfoldCapStore s).atStage n).entries[i.val]'(by
           rw [unfold_entries_length s n]; exact i.isLt)).2
       coherent := fun n => by
         have h := congrArg (fun m => m.entries[i.val]?) ((unfoldCapStore s).coherent n)
         change ((((unfoldCapStore s).atStage (n + 1)).entries.map _)[i.val]?) = _ at h
         have hi1 : i.val < ((unfoldCapStore s).atStage (n + 1)).entries.length := by
           rw [unfold_entries_length s (n + 1)]; exact i.isLt
         have hin : i.val < ((unfoldCapStore s).atStage n).entries.length := by
           rw [unfold_entries_length s n]; exact i.isLt
         rw [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hin,
           Option.map_some] at h
         exact (Prod.mk.inj (Option.some.inj h)).2 })⟩

/-- `packCapStore` and `unpackCapStore` form a two-sided constructive isomorphism
`FinMap CapId (Tower (LaterFamily semPredCapStoreFamily)) ≃ CapStore`. -/
theorem packCapStore_unpackCapStore (s : CapStore) :
    packCapStore (unpackCapStore s) = s := by
  have hUnfold : unfoldCapStore (packCapStore (unpackCapStore s)) = unfoldCapStore s := by
    apply Tower.ext
    intro n
    rw [unfoldCapStore_packCapStore]
    have hEntries :
        ((unpackCapStore s).mapVal (fun t => t.atStage n)).entries =
          ((unfoldCapStore s).atStage n).entries := by
      apply List.ext_getElem
      · simp only [unpackCapStore, FinMap.mapVal, List.length_map, List.length_ofFn]
        exact (unfold_entries_length s n).symm
      · intro i hi1 hi2
        simp only [unpackCapStore, FinMap.mapVal, List.getElem_map, List.getElem_ofFn]
        have hi0 : i < ((unfoldCapStore s).atStage 0).entries.length := by
          rw [← unfold_entries_length s n]; exact hi2
        exact Prod.ext (unfold_entries_fst s n i hi0).symm rfl
    cases hm : (unpackCapStore s).mapVal (fun t => t.atStage n)
    cases hs : (unfoldCapStore s).atStage n
    rw [hm, hs] at hEntries
    exact congrArg FinMap.mk hEntries
  have hFold := congrArg foldCapStore hUnfold
  rw [capStore_iso_roundtrip.1, capStore_iso_roundtrip.1] at hFold
  exact hFold

theorem unpackCapStore_packCapStore
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))) :
    unpackCapStore (packCapStore m) = m :=
  packCapStore_injective (packCapStore_unpackCapStore (packCapStore m))

/-- Look up the guarded semantic predicate `▷ SemPred CapStore` at `cid` inside `s : CapStore`
when `cid` is present at stage `1` (hence at every stage `n + 1` by coherence). -/
theorem lookup_packCapStore_eq
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily)))
    (cid : CapId) (n : Nat) :
    ((unfoldCapStore (packCapStore m)).atStage n).lookup? cid =
      (m.lookup? cid).map (fun t => t.atStage n) := by
  rw [unfoldCapStore_packCapStore, FinMap.lookup?_mapVal]

end Aurora.Core.GuardedClock

end
