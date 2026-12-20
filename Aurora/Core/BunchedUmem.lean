module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades

/-!
# `Aurora.Core.BunchedUmem` — Two-Zone `(Φ ; Δ)` 16-Ary Fixed-Guard `UmemView` & $O(|S|)$ Splitting

Mechanizes the hash-erased 16-ary (`Nib := Fin 16`) guarded-radix spatial context algebra unifying
`SkewRig` ownership, KeyKOS `Sensory` persistent mounts, and search-free `DeLaM` context splitting:

1. **16-Ary Fixed-Guard `UmemView` & Partial Commutative Monoid (`viewOp`, `SplitView`)**:
   - `viewOp_hole_left`, `viewOp_hole_right`, `viewOp_comm`, `viewOp_assoc`,
   - `roSensory_idempotent` (persistent `!roShoutPage` leaves duplicate freely),
   - `exclLeaf_self_disjoint` (exclusive cells, `rwTwistPage`s, `SoonSlot`s, and DMA `InFlightLease`s
     refuse aliasing).

2. **Iris Persistent Core (`pcmCore`)**:
   Strips all `exclLeaf` holdings to `.hole` recursively across 16-ary `capNode`s while keeping
   `.hole` and `.roSensory` fixed:
   - `pcmCore_idem`, `viewOp_self_pcmCore`, `pcmCore_eq_self_iff_no_excl`.

3. **Deterministic $O(|S|)$ Nibble-Path Support Splitting (`restrictView`, `complementView`)**:
   Short-circuits untouched subtrees (`S = []`) in $O(1)$ without traversing `Δ`, proving
   `splitView_of_support` with **zero QTT usage-vector search**.
-/

public section

namespace Aurora.Core.Umem

/-- Constructive `Bool` existential check over `Fin n` (`0 Classical.choice`). -/
@[expose] def anyFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f =>
    f ⟨0, Nat.zero_lt_succ n⟩ ||
      anyFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

theorem anyFin_eq_false_iff :
    {n : Nat} → (f : Fin n → Bool) → (anyFin f = false ↔ ∀ i : Fin n, f i = false)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    simp only [anyFin, Bool.or_eq_false_iff,
      anyFin_eq_false_iff (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
    constructor
    · rintro ⟨h0, hRest⟩ ⟨k, hk⟩
      cases k with
      | zero => exact h0
      | succ k' => exact hRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
    · intro hAll
      exact ⟨hAll ⟨0, Nat.zero_lt_succ n⟩,
        fun j => hAll ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

/-- Constructive decidability of `∀ i : Fin n, P i` without `Classical.choice`. -/
@[expose] def decForallFin :
    {n : Nat} → {P : Fin n → Prop} → ((i : Fin n) → Decidable (P i)) → Decidable (∀ i : Fin n, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, decP =>
    match decP ⟨0, Nat.zero_lt_succ n⟩ with
    | isFalse h0 => isFalse (fun hall => h0 (hall ⟨0, Nat.zero_lt_succ n⟩))
    | isTrue h0 =>
      match decForallFin (P := fun j : Fin n => P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => decP ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | isFalse hRest =>
        isFalse (fun hall => hRest (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
      | isTrue hRest =>
        isTrue (fun ⟨k, hk⟩ =>
          match k with
          | 0 => h0
          | k' + 1 => hRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩)

/-! ## 2. 16-Ary Fixed-Guard `UmemView` Carrier & Exclusive Resource Kinds -/

/-- 4-bit radix nibble (`0..15`). -/
abbrev Nib := Fin 16

/-- Nibble-addressed path down a 16-ary guarded `UmemView` capability radix tree. -/
abbrev NibPath := List Nib

/-- Exclusive spatial leaf payloads (`uniq` / `linExact` resources in the `*`-zone `Δ`). -/
inductive ExclKind where
  | anchoredCell  (digest : ByteArray)
  | rwTwistPage   (logWords : Nat)
  | soonSlot      (slotIdx : Nat) (gen : Nat)
  | inFlightLease (bufIdx : Nat) (gen : Nat)
  | reuseCredit   (wordArity : Nat)
  deriving DecidableEq

/-- Hash-erased 16-ary fixed-guard spatial ownership view (`emp_* = .hole`). -/
inductive UmemView where
  | hole
  | roSensory (digest : ByteArray)
  | exclLeaf  (kind : ExclKind)
  | capNode   (guardBits : Nat) (guardLen : Nat) (bank : Nat) (slots : Fin 16 → UmemView)

/-! ## 3. Partial Commutative Monoid (`viewOp`) & 3-Index Relational Split (`SplitView`) -/

/-- Single-pass short-circuiting traversal of `Fin n → Option α`, evaluating `f i` at most once
per index `i` (eliminating duplicate recursive calls across tree depths). -/
@[expose] def traverseFin {α : Type} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some (fun i => Fin.elim0 i)
  | n + 1, f =>
    match f ⟨0, Nat.zero_lt_succ n⟩ with
    | none => none
    | some x₀ =>
      match traverseFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => none
      | some xs =>
        some (fun ⟨k, hk⟩ =>
          match k with
          | 0 => x₀
          | k' + 1 => xs ⟨k', Nat.lt_of_succ_lt_succ hk⟩)

theorem traverseFin_of_all_some {α : Type} :
    {n : Nat} → (f : Fin n → Option α) → (g : Fin n → α) →
    (∀ i : Fin n, f i = some (g i)) → traverseFin f = some g
  | 0, _, g, _ => by
    refine congrArg some ?_
    funext i
    exact Fin.elim0 i
  | n + 1, f, g, h => by
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = some (g ⟨0, Nat.zero_lt_succ n⟩) :=
      h ⟨0, Nat.zero_lt_succ n⟩
    have hRest :
        traverseFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          some (fun j : Fin n => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
      traverseFin_of_all_some
        (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j : Fin n => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    simp only [traverseFin, h0, hRest]
    refine congrArg some ?_
    funext ⟨k, hk⟩
    cases k <;> rfl

theorem traverseFin_eq_some_imp {α : Type} :
    {n : Nat} → {f : Fin n → Option α} → {g : Fin n → α} →
    traverseFin f = some g → ∀ i : Fin n, f i = some (g i)
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, f, _, h, ⟨k, hk⟩ => by
    unfold traverseFin at h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
    | none => rw [h0] at h; cases h
    | some x₀ =>
      rw [h0] at h
      dsimp only at h
      cases hRest : traverseFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => rw [hRest] at h; cases h
      | some xs =>
        rw [hRest] at h
        injection h with hg
        subst hg
        cases k with
        | zero => exact h0
        | succ k' => exact traverseFin_eq_some_imp hRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩

private theorem option_eq_some_get {α : Type} {o : Option α} (hSome : o.isSome = true) :
    o = some (o.get hSome) := by
  cases o with
  | none => cases hSome
  | some _ => rfl

/-- Partial disjoint merge `viewOp` on 16-ary `UmemView`:
- `.hole` is the two-sided spatial identity (`emp_*`);
- identical `.roSensory` mounts merge idempotently;
- `.exclLeaf` is strictly non-duplicable;
- `.capNode`s with matching `(guardBits, guardLen, bank)` merge slot-wise across `Fin 16`
  in a single short-circuiting pass via `traverseFin`. -/
@[expose] def viewOp (a b : UmemView) : Option UmemView :=
  match a with
  | .hole => some b
  | .roSensory d₁ =>
    match b with
    | .hole => some (.roSensory d₁)
    | .roSensory d₂ => if d₁ = d₂ then some (.roSensory d₁) else none
    | .exclLeaf _ | .capNode _ _ _ _ => none
  | .exclLeaf k₁ =>
    match b with
    | .hole => some (.exclLeaf k₁)
    | .roSensory _ | .exclLeaf _ | .capNode _ _ _ _ => none
  | .capNode gb₁ gl₁ b₁ s₁ =>
    match b with
    | .hole => some (.capNode gb₁ gl₁ b₁ s₁)
    | .roSensory _ | .exclLeaf _ => none
    | .capNode gb₂ gl₂ b₂ s₂ =>
      if gb₁ = gb₂ ∧ gl₁ = gl₂ ∧ b₁ = b₂ then
        match traverseFin (fun i => viewOp (s₁ i) (s₂ i)) with
        | some s => some (.capNode gb₁ gl₁ b₁ s)
        | none => none
      else
        none

/-- 3-index Day-convolution relational split `SplitView Δ Δ₁ Δ₂` (`Δ ≡ Δ₁ * Δ₂`). -/
@[expose] def SplitView (Δ Δ₁ Δ₂ : UmemView) : Prop :=
  viewOp Δ₁ Δ₂ = some Δ

/-- Closed concrete witness establishing `SplitView` on an exclusive reuse-credit leaf. -/
theorem splitView_concrete_witness :
    SplitView (.exclLeaf (.reuseCredit 1)) (.exclLeaf (.reuseCredit 1)) .hole :=
  rfl

@[simp] theorem viewOp_hole_left (v : UmemView) : viewOp .hole v = some v :=
  rfl

@[simp] theorem viewOp_hole_right (v : UmemView) : viewOp v .hole = some v := by
  cases v <;> rfl

/-- Persistent KeyKOS `Sensory` mounts are duplicable (`op x x = some x`). -/
theorem roSensory_idempotent (digest : ByteArray) :
    viewOp (.roSensory digest) (.roSensory digest) = some (.roSensory digest) := by
  simp only [viewOp, ↓reduceIte]

/-- Exclusive spatial leaves strictly refuse aliasing (`op x x = none`). -/
theorem exclLeaf_self_disjoint (kind : ExclKind) :
    viewOp (.exclLeaf kind) (.exclLeaf kind) = none :=
  rfl

theorem exclLeaf_disjoint (k₁ k₂ : ExclKind) :
    viewOp (.exclLeaf k₁) (.exclLeaf k₂) = none :=
  rfl

/-- Slotwise constructor lemma for merging two compatible `capNode`s. -/
theorem viewOp_capNode_of_slots (gb gl bank : Nat) (s₁ s₂ s : Fin 16 → UmemView)
    (hSlots : ∀ i : Fin 16, viewOp (s₁ i) (s₂ i) = some (s i)) :
    viewOp (.capNode gb gl bank s₁) (.capNode gb gl bank s₂) =
      some (.capNode gb gl bank s) := by
  simp only [viewOp, and_self, ↓reduceIte]
  rw [traverseFin_of_all_some (fun i => viewOp (s₁ i) (s₂ i)) s hSlots]

/-- Slotwise inversion lemma for `viewOp` on two `capNode`s. -/
theorem viewOp_capNode_eq_some_iff (gb₁ gl₁ b₁ : Nat) (s₁ : Fin 16 → UmemView)
    (gb₂ gl₂ b₂ : Nat) (s₂ : Fin 16 → UmemView) (v : UmemView) :
    viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) = some v ↔
      gb₁ = gb₂ ∧ gl₁ = gl₂ ∧ b₁ = b₂ ∧
      ∃ s : Fin 16 → UmemView,
        (∀ i : Fin 16, viewOp (s₁ i) (s₂ i) = some (s i)) ∧
        v = .capNode gb₁ gl₁ b₁ s := by
  constructor
  · intro h
    if hHdr : gb₁ = gb₂ ∧ gl₁ = gl₂ ∧ b₁ = b₂ then
      rcases hHdr with ⟨rfl, rfl, rfl⟩
      simp only [viewOp, and_self, ↓reduceIte] at h
      cases hTrav : traverseFin (fun i => viewOp (s₁ i) (s₂ i)) with
      | none =>
        rw [hTrav] at h
        cases h
      | some s =>
        rw [hTrav] at h
        injection h with hv
        exact ⟨rfl, rfl, rfl, s, traverseFin_eq_some_imp hTrav, hv.symm⟩
    else
      simp only [viewOp, hHdr, ↓reduceIte] at h
      cases h
  · rintro ⟨rfl, rfl, rfl, s, hSlots, rfl⟩
    exact viewOp_capNode_of_slots gb₁ gl₁ b₁ s₁ s₂ s hSlots

/-- **Commutativity of `viewOp` (`viewOp_comm`).** -/
theorem viewOp_comm (a b : UmemView) : viewOp a b = viewOp b a := by
  induction a generalizing b with
  | hole => exact (viewOp_hole_right b).symm
  | roSensory d₁ =>
    cases b with
    | hole => rfl
    | roSensory d₂ =>
      if h : d₁ = d₂ then
        subst h; rfl
      else
        have h' : d₂ ≠ d₁ := fun e => h e.symm
        simp only [viewOp, h, h', ↓reduceIte]
    | exclLeaf _ | capNode _ _ _ _ => rfl
  | exclLeaf _ =>
    cases b <;> rfl
  | capNode gb₁ gl₁ b₁ s₁ ih =>
    cases b with
    | hole => rfl
    | roSensory _ | exclLeaf _ => rfl
    | capNode gb₂ gl₂ b₂ s₂ =>
      cases hL : viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) with
      | some v =>
        obtain ⟨rfl, rfl, rfl, s, hSlots, rfl⟩ :=
          (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ v).mp hL
        symm
        exact viewOp_capNode_of_slots gb₁ gl₁ b₁ s₂ s₁ s
          (fun i => (ih i (s₂ i)).symm.trans (hSlots i))
      | none =>
        cases hR : viewOp (.capNode gb₂ gl₂ b₂ s₂) (.capNode gb₁ gl₁ b₁ s₁) with
        | none => rfl
        | some v =>
          obtain ⟨rfl, rfl, rfl, s, hSlots, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb₂ gl₂ b₂ s₂ gb₁ gl₁ b₁ s₁ v).mp hR
          have hL' : viewOp (.capNode gb₂ gl₂ b₂ s₁) (.capNode gb₂ gl₂ b₂ s₂) =
              some (.capNode gb₂ gl₂ b₂ s) :=
            viewOp_capNode_of_slots gb₂ gl₂ b₂ s₁ s₂ s
              (fun i => (ih i (s₂ i)).trans (hSlots i))
          rw [hL] at hL'
          cases hL'

/-- **Associativity of `viewOp` (`viewOp_assoc`).** -/
theorem viewOp_assoc (a b c : UmemView) :
    (viewOp a b).bind (fun ab => viewOp ab c) =
    (viewOp b c).bind (fun bc => viewOp a bc) := by
  induction a generalizing b c with
  | hole =>
    rw [viewOp_hole_left b, Option.bind_some]
    cases hbc : viewOp b c <;> simp only [Option.bind_some, Option.bind_none, viewOp_hole_left]
  | roSensory d₁ =>
    cases b with
    | hole =>
      rw [viewOp_hole_right, viewOp_hole_left]
      simp only [Option.bind_some]
    | exclLeaf k₂ =>
      have hL : viewOp (.roSensory d₁) (.exclLeaf k₂) = none := rfl
      rw [hL, Option.bind_none]
      cases c with
      | hole => simp only [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory _ | exclLeaf _ | capNode _ _ _ _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
    | capNode gb₂ gl₂ b₂ s₂ =>
      have hL : viewOp (.roSensory d₁) (.capNode gb₂ gl₂ b₂ s₂) = none := rfl
      rw [hL, Option.bind_none]
      cases c with
      | hole => simp only [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory _ | exclLeaf _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
      | capNode gb₃ gl₃ b₃ s₃ =>
        cases h23 : viewOp (.capNode gb₂ gl₂ b₂ s₂) (.capNode gb₃ gl₃ b₃ s₃) with
        | none => rw [Option.bind_none]
        | some v23 =>
          obtain ⟨_, _, _, _, _, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb₂ gl₂ b₂ s₂ gb₃ gl₃ b₃ s₃ v23).mp h23
          rw [Option.bind_some]
          rfl
    | roSensory d₂ =>
      cases c with
      | hole =>
        rw [viewOp_hole_right]
        simp only [Option.bind_some]
        cases viewOp (.roSensory d₁) (.roSensory d₂) with
        | none => rw [Option.bind_none]
        | some ab => rw [Option.bind_some, viewOp_hole_right]
      | exclLeaf _ =>
        change _ = Option.bind none _
        rw [Option.bind_none]
        if h12 : d₁ = d₂ then
          subst h12
          rw [roSensory_idempotent d₁, Option.bind_some]
          rfl
        else
          have hNone : viewOp (.roSensory d₁) (.roSensory d₂) = none := by
            simp only [viewOp, h12, ↓reduceIte]
          rw [hNone, Option.bind_none]
      | capNode _ _ _ _ =>
        change _ = Option.bind none _
        rw [Option.bind_none]
        if h12 : d₁ = d₂ then
          subst h12
          rw [roSensory_idempotent d₁, Option.bind_some]
          rfl
        else
          have hNone : viewOp (.roSensory d₁) (.roSensory d₂) = none := by
            simp only [viewOp, h12, ↓reduceIte]
          rw [hNone, Option.bind_none]
      | roSensory d₃ =>
        if h12 : d₁ = d₂ then
          subst h12
          rw [roSensory_idempotent d₁, Option.bind_some]
          if h13 : d₁ = d₃ then
            subst h13
            rw [roSensory_idempotent d₁, Option.bind_some, roSensory_idempotent d₁]
          else
            have hNone : viewOp (.roSensory d₁) (.roSensory d₃) = none := by
              simp only [viewOp, h13, ↓reduceIte]
            rw [hNone, Option.bind_none]
        else
          have hNone12 : viewOp (.roSensory d₁) (.roSensory d₂) = none := by
            simp only [viewOp, h12, ↓reduceIte]
          rw [hNone12, Option.bind_none]
          if h23 : d₂ = d₃ then
            subst h23
            rw [roSensory_idempotent d₂, Option.bind_some, hNone12]
          else
            have hNone23 : viewOp (.roSensory d₂) (.roSensory d₃) = none := by
              simp only [viewOp, h23, ↓reduceIte]
            rw [hNone23, Option.bind_none]
  | exclLeaf k₁ =>
    cases b with
    | hole =>
      rw [viewOp_hole_right, viewOp_hole_left]
      simp only [Option.bind_some]
    | roSensory d₂ =>
      change Option.bind none _ = _
      rw [Option.bind_none]
      cases c with
      | hole => rw [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory d₃ =>
        if h23 : d₂ = d₃ then
          subst h23
          rw [roSensory_idempotent d₂, Option.bind_some]
          rfl
        else
          have hNone23 : viewOp (.roSensory d₂) (.roSensory d₃) = none := by
            simp only [viewOp, h23, ↓reduceIte]
          rw [hNone23, Option.bind_none]
      | exclLeaf _ | capNode _ _ _ _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
    | exclLeaf _ =>
      change Option.bind none _ = _
      rw [Option.bind_none]
      cases c with
      | hole => rw [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory _ | exclLeaf _ | capNode _ _ _ _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
    | capNode gb₂ gl₂ b₂ s₂ =>
      change Option.bind none _ = _
      rw [Option.bind_none]
      cases c with
      | hole => rw [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory _ | exclLeaf _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
      | capNode gb₃ gl₃ b₃ s₃ =>
        cases h23 : viewOp (.capNode gb₂ gl₂ b₂ s₂) (.capNode gb₃ gl₃ b₃ s₃) with
        | none => rw [Option.bind_none]
        | some v23 =>
          obtain ⟨_, _, _, _, _, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb₂ gl₂ b₂ s₂ gb₃ gl₃ b₃ s₃ v23).mp h23
          rw [Option.bind_some]
          rfl
  | capNode gb₁ gl₁ b₁ s₁ ih =>
    cases b with
    | hole =>
      rw [viewOp_hole_right, viewOp_hole_left]
      simp only [Option.bind_some]
    | roSensory d₂ =>
      change Option.bind none _ = _
      rw [Option.bind_none]
      cases c with
      | hole => rw [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory d₃ =>
        if h23 : d₂ = d₃ then
          subst h23
          rw [roSensory_idempotent d₂, Option.bind_some]
          rfl
        else
          have hNone23 : viewOp (.roSensory d₂) (.roSensory d₃) = none := by
            simp only [viewOp, h23, ↓reduceIte]
          rw [hNone23, Option.bind_none]
      | exclLeaf _ | capNode _ _ _ _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
    | exclLeaf _ =>
      change Option.bind none _ = _
      rw [Option.bind_none]
      cases c with
      | hole => rw [viewOp_hole_right, Option.bind_some]; rfl
      | roSensory _ | exclLeaf _ | capNode _ _ _ _ =>
        change none = Option.bind none _
        rw [Option.bind_none]
    | capNode gb₂ gl₂ b₂ s₂ =>
      cases c with
      | hole =>
        rw [viewOp_hole_right, Option.bind_some]
        cases viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) with
        | none => rw [Option.bind_none]
        | some ab => rw [Option.bind_some, viewOp_hole_right]
      | roSensory _ =>
        change _ = Option.bind none _
        rw [Option.bind_none]
        cases h12 : viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) with
        | none => rw [Option.bind_none]
        | some v12 =>
          obtain ⟨_, _, _, _, _, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ v12).mp h12
          rw [Option.bind_some]
          rfl
      | exclLeaf _ =>
        change _ = Option.bind none _
        rw [Option.bind_none]
        cases h12 : viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) with
        | none => rw [Option.bind_none]
        | some v12 =>
          obtain ⟨_, _, _, _, _, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ v12).mp h12
          rw [Option.bind_some]
          rfl
      | capNode gb₃ gl₃ b₃ s₃ =>
        cases hL : (viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂)).bind
            (fun ab => viewOp ab (.capNode gb₃ gl₃ b₃ s₃)) with
        | some v =>
          cases h12 : viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₂ gl₂ b₂ s₂) with
          | none => rw [h12, Option.bind_none] at hL; cases hL
          | some v12 =>
            rw [h12, Option.bind_some] at hL
            obtain ⟨rfl, rfl, rfl, s12, hs12, rfl⟩ :=
              (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ v12).mp h12
            obtain ⟨rfl, rfl, rfl, s123, hs123, rfl⟩ :=
              (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s12 gb₃ gl₃ b₃ s₃ v).mp hL
            have hSlotR : ∀ i : Fin 16,
                (viewOp (s₂ i) (s₃ i)).bind (fun bc => viewOp (s₁ i) bc) = some (s123 i) := by
              intro i
              rw [← ih i (s₂ i) (s₃ i), hs12 i, Option.bind_some]
              exact hs123 i
            have h23Some : ∀ i : Fin 16, (viewOp (s₂ i) (s₃ i)).isSome = true := by
              intro i
              have hi := hSlotR i
              cases h23i : viewOp (s₂ i) (s₃ i) with
              | none => rw [h23i, Option.bind_none] at hi; cases hi
              | some _ => rfl
            let s23 : Fin 16 → UmemView := fun i => (viewOp (s₂ i) (s₃ i)).get (h23Some i)
            have hs23 : ∀ i : Fin 16, viewOp (s₂ i) (s₃ i) = some (s23 i) :=
              fun i => option_eq_some_get (h23Some i)
            have hs1_23 : ∀ i : Fin 16, viewOp (s₁ i) (s23 i) = some (s123 i) := by
              intro i
              have hi := hSlotR i
              rw [hs23 i, Option.bind_some] at hi
              exact hi
            have h23 : viewOp (.capNode gb₁ gl₁ b₁ s₂) (.capNode gb₁ gl₁ b₁ s₃) =
                some (.capNode gb₁ gl₁ b₁ s23) :=
              viewOp_capNode_of_slots gb₁ gl₁ b₁ s₂ s₃ s23 hs23
            rw [h23, Option.bind_some]
            exact (viewOp_capNode_of_slots gb₁ gl₁ b₁ s₁ s23 s123 hs1_23).symm
        | none =>
          cases hR : (viewOp (.capNode gb₂ gl₂ b₂ s₂) (.capNode gb₃ gl₃ b₃ s₃)).bind
              (fun bc => viewOp (.capNode gb₁ gl₁ b₁ s₁) bc) with
          | none => rfl
          | some v =>
            cases h23 : viewOp (.capNode gb₂ gl₂ b₂ s₂) (.capNode gb₃ gl₃ b₃ s₃) with
            | none => rw [h23, Option.bind_none] at hR; cases hR
            | some v23 =>
              rw [h23, Option.bind_some] at hR
              obtain ⟨rfl, rfl, rfl, s23, hs23, rfl⟩ :=
                (viewOp_capNode_eq_some_iff gb₂ gl₂ b₂ s₂ gb₃ gl₃ b₃ s₃ v23).mp h23
              obtain ⟨rfl, rfl, rfl, s123, hs123, rfl⟩ :=
                (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s23 v).mp hR
              have hSlotL : ∀ i : Fin 16,
                  (viewOp (s₁ i) (s₂ i)).bind (fun ab => viewOp ab (s₃ i)) = some (s123 i) := by
                intro i
                rw [ih i (s₂ i) (s₃ i), hs23 i, Option.bind_some]
                exact hs123 i
              have h12Some : ∀ i : Fin 16, (viewOp (s₁ i) (s₂ i)).isSome = true := by
                intro i
                have hi := hSlotL i
                cases h12i : viewOp (s₁ i) (s₂ i) with
                | none => rw [h12i, Option.bind_none] at hi; cases hi
                | some _ => rfl
              let s12 : Fin 16 → UmemView := fun i => (viewOp (s₁ i) (s₂ i)).get (h12Some i)
              have hs12 : ∀ i : Fin 16, viewOp (s₁ i) (s₂ i) = some (s12 i) :=
                fun i => option_eq_some_get (h12Some i)
              have hs12_3 : ∀ i : Fin 16, viewOp (s12 i) (s₃ i) = some (s123 i) := by
                intro i
                have hi := hSlotL i
                rw [hs12 i, Option.bind_some] at hi
                exact hi
              have h12 : viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₁ gl₁ b₁ s₂) =
                  some (.capNode gb₁ gl₁ b₁ s12) :=
                viewOp_capNode_of_slots gb₁ gl₁ b₁ s₁ s₂ s12 hs12
              have hL' : (viewOp (.capNode gb₁ gl₁ b₁ s₁) (.capNode gb₁ gl₁ b₁ s₂)).bind
                  (fun ab => viewOp ab (.capNode gb₁ gl₁ b₁ s₃)) =
                  some (.capNode gb₁ gl₁ b₁ s123) := by
                rw [h12, Option.bind_some]
                exact viewOp_capNode_of_slots gb₁ gl₁ b₁ s12 s₃ s123 hs12_3
              rw [hL] at hL'
              cases hL'

/-! ## 4. Iris Persistent Core (`pcmCore`) & Exclusive Capability Absence -/

/-- Persistent core comonad `pcmCore` (`!` / KeyKOS deep `Sensory` projection):
retains `.hole` and `.roSensory`, stripping every `.exclLeaf` to `.hole` recursively across `capNode`s. -/
@[expose] def pcmCore : UmemView → UmemView
  | .hole => .hole
  | .roSensory d => .roSensory d
  | .exclLeaf _ => .hole
  | .capNode gb gl bank slots => .capNode gb gl bank (fun i => pcmCore (slots i))

/-- Constructive check returning `true` iff `v` holds at least one `.exclLeaf` at any depth. -/
@[expose] def hasExcl : UmemView → Bool
  | .hole => false
  | .roSensory _ => false
  | .exclLeaf _ => true
  | .capNode _ _ _ slots => anyFin (fun i => hasExcl (slots i))

theorem hasExcl_capNode_eq_false_iff (gb gl bank : Nat) (slots : Fin 16 → UmemView) :
    hasExcl (.capNode gb gl bank slots) = false ↔
      ∀ i : Fin 16, hasExcl (slots i) = false :=
  anyFin_eq_false_iff (fun i => hasExcl (slots i))

/-- **Core Law 1 (`pcmCore_idem`):** `pcmCore (pcmCore v) = pcmCore v`. -/
theorem pcmCore_idem : (v : UmemView) → pcmCore (pcmCore v) = pcmCore v
  | .hole => rfl
  | .roSensory _ => rfl
  | .exclLeaf _ => rfl
  | .capNode gb gl bank slots => by
    refine congrArg (UmemView.capNode gb gl bank) ?_
    funext i
    exact pcmCore_idem (slots i)

/-- **Core Law 2 (`viewOp_self_pcmCore`):** every view composes with its persistent core (`v * !v = v`). -/
theorem viewOp_self_pcmCore : (v : UmemView) → viewOp v (pcmCore v) = some v
  | .hole => rfl
  | .roSensory d => roSensory_idempotent d
  | .exclLeaf _ => rfl
  | .capNode gb gl bank slots =>
    viewOp_capNode_of_slots gb gl bank slots (fun i => pcmCore (slots i)) slots
      (fun i => viewOp_self_pcmCore (slots i))

/-- **Core Law 3 (`pcmCore_eq_self_iff_no_excl`):** `v` is persistent (`pcmCore v = v`) iff it holds
zero exclusive leaves at any depth (`hasExcl v = false`). -/
theorem pcmCore_eq_self_iff_no_excl : (v : UmemView) → pcmCore v = v ↔ hasExcl v = false
  | .hole => ⟨fun _ => rfl, fun _ => rfl⟩
  | .roSensory _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .exclLeaf _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .capNode gb gl bank slots => by
    rw [hasExcl_capNode_eq_false_iff]
    constructor
    · intro h i
      have hSlots : (fun j => pcmCore (slots j)) = slots := by
        injection h with _ _ _ hs
      exact (pcmCore_eq_self_iff_no_excl (slots i)).mp (congrFun hSlots i)
    · intro hAll
      refine congrArg (UmemView.capNode gb gl bank) ?_
      funext i
      exact (pcmCore_eq_self_iff_no_excl (slots i)).mpr (hAll i)

/-! ## 5. Nibble-Path Support `SupportSet` & Deterministic $O(|S|)$ Context Splitting -/

/-- Finite set of nibble paths specifying the spatial support `supp_*(e)` of an open `L` term. -/
abbrev SupportSet := List NibPath

/-- True iff `[] ∈ S` (the root of the current subtree is directly selected). -/
@[expose] def hasRootPath (S : SupportSet) : Bool :=
  S.any List.isEmpty

/-- Brzozowski path derivative `i⁻¹ S = { rest | (i :: rest) ∈ S }` for nibble child `i : Fin 16`. -/
@[expose] def stepSupport (i : Nib) (S : SupportSet) : SupportSet :=
  S.filterMap fun p =>
    match p with
    | [] => none
    | j :: rest => if j = i then some rest else none

/-- Whether path `p` lies inside the selected cone of `S` (`S` selects a prefix of `p` or `p` itself). -/
@[expose] def pathSelected (S : SupportSet) : NibPath → Bool
  | [] => hasRootPath S
  | i :: rest => hasRootPath S || pathSelected (stepSupport i S) rest

private theorem pathSelected_nil_support : (p : NibPath) → pathSelected [] p = false
  | [] => rfl
  | _ :: rest => pathSelected_nil_support rest

/-- Query the exclusive leaf (`ExclKind`) located at nibble path `p` in `v`, if any. -/
@[expose] def exclAt (p : NibPath) (v : UmemView) : Option ExclKind :=
  match p with
  | [] =>
    match v with
    | .exclLeaf k => some k
    | .hole | .roSensory _ | .capNode _ _ _ _ => none
  | i :: rest =>
    match v with
    | .capNode _ _ _ slots => exclAt rest (slots i)
    | .hole | .roSensory _ | .exclLeaf _ => none

@[simp] theorem exclAt_hole (p : NibPath) : exclAt p .hole = none := by
  cases p <;> rfl

@[simp] theorem exclAt_roSensory (p : NibPath) (d : ByteArray) :
    exclAt p (.roSensory d) = none := by
  cases p <;> rfl

@[simp] theorem exclAt_pcmCore (p : NibPath) (v : UmemView) : exclAt p (pcmCore v) = none := by
  induction v generalizing p with
  | hole | roSensory _ | exclLeaf _ =>
    cases p <;> rfl
  | capNode _ _ _ _ ih =>
    cases p with
    | nil => rfl
    | cons i rest => exact ih i rest

/-- **Deterministic $O(|S|)$ Left Support Projection (`restrictView S Δ`):**
Short-circuits immediately to `.hole` whenever `S` is `[]` ($O(1)$ on untouched subtrees!),
retains `.roSensory` persistently when visited, and projects exclusive leaves in `S`. -/
@[expose] def restrictView (S : SupportSet) (Δ : UmemView) : UmemView :=
  match S with
  | [] => .hole
  | _ :: _ =>
    match Δ with
    | .hole => .hole
    | .roSensory d => .roSensory d
    | .exclLeaf k => if hasRootPath S then .exclLeaf k else .hole
    | .capNode gb gl bank slots =>
      if hasRootPath S then
        .capNode gb gl bank slots
      else
        .capNode gb gl bank (fun i => restrictView (stepSupport i S) (slots i))

/-- **Deterministic $O(|S|)$ Right Complement Projection (`complementView S Δ`):**
Short-circuits immediately to `Δ` whenever `S` is `[]` ($O(1)$ on untouched subtrees!),
retains `.roSensory` persistently, and keeps exclusive leaves outside `S`. -/
@[expose] def complementView (S : SupportSet) (Δ : UmemView) : UmemView :=
  match S with
  | [] => Δ
  | _ :: _ =>
    match Δ with
    | .hole => .hole
    | .roSensory d => .roSensory d
    | .exclLeaf k => if hasRootPath S then .hole else .exclLeaf k
    | .capNode gb gl bank slots =>
      if hasRootPath S then
        pcmCore (.capNode gb gl bank slots)
      else
        .capNode gb gl bank (fun i => complementView (stepSupport i S) (slots i))

/-- Validity of deterministic $O(|S|)$ context splitting for arbitrary `S` and `Δ`. -/
theorem splitView_support_valid (S : SupportSet) (Δ : UmemView) :
    SplitView Δ (restrictView S Δ) (complementView S Δ) := by
  induction Δ generalizing S with
  | hole =>
    cases S <;> rfl
  | roSensory d =>
    cases S with
    | nil => rfl
    | cons _ _ => exact roSensory_idempotent d
  | exclLeaf k =>
    cases S with
    | nil => rfl
    | cons q qs =>
      dsimp only [SplitView, restrictView, complementView]
      cases hasRootPath (q :: qs) <;> rfl
  | capNode gb gl bank slots ih =>
    cases S with
    | nil => rfl
    | cons q qs =>
      dsimp only [SplitView, restrictView, complementView]
      cases hasRootPath (q :: qs) with
      | true => exact viewOp_self_pcmCore (.capNode gb gl bank slots)
      | false =>
        exact viewOp_capNode_of_slots gb gl bank _ _ slots (fun i => ih i (stepSupport i (q :: qs)))

/-- Exact pathwise characterization of `restrictView` on exclusive leaves. -/
theorem exclAt_restrictView (S : SupportSet) (Δ : UmemView) (p : NibPath) :
    exclAt p (restrictView S Δ) = (if pathSelected S p then exclAt p Δ else none) := by
  induction Δ generalizing S p with
  | hole =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      exact exclAt_hole p
    | cons q qs =>
      change exclAt p .hole = _
      rw [exclAt_hole p]
      cases pathSelected (q :: qs) p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | roSensory d =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      exact exclAt_hole p
    | cons q qs =>
      change exclAt p (.roSensory d) = _
      rw [exclAt_roSensory p d]
      cases pathSelected (q :: qs) p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | exclLeaf k =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      exact exclAt_hole p
    | cons q qs =>
      cases p with
      | nil =>
        cases hRoot : hasRootPath (q :: qs) <;>
          simp only [restrictView, pathSelected, hRoot, Bool.false_eq_true, ↓reduceIte, exclAt]
      | cons i rest =>
        cases hRoot : hasRootPath (q :: qs) <;>
          cases hSel : pathSelected (q :: qs) (i :: rest) <;>
          simp only [restrictView, hRoot, Bool.false_eq_true, ↓reduceIte, exclAt]
  | capNode gb gl bank slots ih =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      exact exclAt_hole p
    | cons q qs =>
      cases p with
      | nil =>
        cases hRoot : hasRootPath (q :: qs) <;>
          simp only [restrictView, pathSelected, hRoot, Bool.false_eq_true, ↓reduceIte, exclAt]
      | cons i rest =>
        cases hRoot : hasRootPath (q :: qs) with
        | true =>
          simp only [restrictView, pathSelected, hRoot, Bool.true_or, ↓reduceIte]
        | false =>
          simp only [restrictView, pathSelected, hRoot, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, exclAt]
          exact ih i (stepSupport i (q :: qs)) rest

/-- Exact pathwise characterization of `complementView` on exclusive leaves. -/
theorem exclAt_complementView (S : SupportSet) (Δ : UmemView) (p : NibPath) :
    exclAt p (complementView S Δ) = (if pathSelected S p then none else exclAt p Δ) := by
  induction Δ generalizing S p with
  | hole =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      rfl
    | cons q qs =>
      change exclAt p .hole = _
      rw [exclAt_hole p]
      cases pathSelected (q :: qs) p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | roSensory d =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      rfl
    | cons q qs =>
      change exclAt p (.roSensory d) = _
      rw [exclAt_roSensory p d]
      cases pathSelected (q :: qs) p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | exclLeaf k =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      rfl
    | cons q qs =>
      cases p with
      | nil =>
        cases hRoot : hasRootPath (q :: qs) <;>
          simp only [complementView, pathSelected, hRoot, Bool.false_eq_true, ↓reduceIte, exclAt]
      | cons i rest =>
        cases hRoot : hasRootPath (q :: qs) <;>
          cases hSel : pathSelected (q :: qs) (i :: rest) <;>
          simp only [complementView, hRoot, Bool.false_eq_true, ↓reduceIte, exclAt]
  | capNode gb gl bank slots ih =>
    cases S with
    | nil =>
      rw [pathSelected_nil_support p]
      rfl
    | cons q qs =>
      cases p with
      | nil =>
        cases hRoot : hasRootPath (q :: qs) <;>
          simp only [complementView, pathSelected, hRoot, Bool.false_eq_true, ↓reduceIte,
            pcmCore, exclAt]
      | cons i rest =>
        cases hRoot : hasRootPath (q :: qs) with
        | true =>
          simp only [complementView, pathSelected, hRoot, Bool.true_or, ↓reduceIte,
            pcmCore, exclAt, exclAt_pcmCore]
        | false =>
          simp only [complementView, pathSelected, hRoot, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, exclAt]
          exact ih i (stepSupport i (q :: qs)) rest

/-- Fundamental non-duplication partition law: across ANY valid `SplitView Δ Δ₁ Δ₂`, every path
`p` either holds no exclusive leaf in `Δ, Δ₁, Δ₂`, or routes `Δ`'s exclusive leaf to *exactly one*
of `Δ₁` or `Δ₂`. -/
theorem splitView_exclAt_partition (p : NibPath) {Δ Δ₁ Δ₂ : UmemView}
    (hSplit : SplitView Δ Δ₁ Δ₂) :
    match exclAt p Δ with
    | none => exclAt p Δ₁ = none ∧ exclAt p Δ₂ = none
    | some k =>
      (exclAt p Δ₁ = some k ∧ exclAt p Δ₂ = none) ∨
      (exclAt p Δ₁ = none ∧ exclAt p Δ₂ = some k) := by
  induction Δ₁ generalizing p Δ Δ₂ with
  | hole =>
    injection hSplit with hEq
    subst hEq
    rw [exclAt_hole p]
    cases exclAt p Δ₂ with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact Or.inr ⟨rfl, rfl⟩
  | roSensory d₁ =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      rw [exclAt_roSensory p d₁, exclAt_hole p]
      exact ⟨rfl, rfl⟩
    | roSensory d₂ =>
      if hd : d₁ = d₂ then
        subst hd
        have hIdem := roSensory_idempotent d₁
        unfold SplitView at hSplit
        rw [hIdem] at hSplit
        injection hSplit with hEq
        subst hEq
        rw [exclAt_roSensory p d₁]
        exact ⟨rfl, rfl⟩
      else
        simp only [SplitView, viewOp, hd, ↓reduceIte] at hSplit
        cases hSplit
    | exclLeaf _ | capNode _ _ _ _ => cases hSplit
  | exclLeaf k =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      cases p with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons _ _ => exact ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ | capNode _ _ _ _ => cases hSplit
  | capNode gb₁ gl₁ b₁ s₁ ih =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      cases p with
      | nil => exact ⟨rfl, rfl⟩
      | cons i rest =>
        dsimp only [exclAt]
        cases exclAt rest (s₁ i) with
        | none => exact ⟨rfl, rfl⟩
        | some _ => exact Or.inl ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ => cases hSplit
    | capNode gb₂ gl₂ b₂ s₂ =>
      obtain ⟨_, _, _, s, hSlots, rfl⟩ :=
        (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ Δ).mp hSplit
      cases p with
      | nil => exact ⟨rfl, rfl⟩
      | cons i rest => exact ih i rest (hSlots i)

/-- **Deterministic $O(|S|)$ Context Splitting Without QTT Search (`splitView_of_support`):**
For any support set `S` and bunched view `Δ`:
1. `(restrictView S Δ, complementView S Δ)` forms a valid `SplitView Δ` in $O(|S|)$ steps;
2. `restrictView S Δ` and `complementView S Δ` partition every exclusive leaf of `Δ` according to
   `pathSelected S`; and
3. **Uniqueness:** any `SplitView Δ Δ₁ Δ₂` whose left exclusive support agrees with `S` has the
   **exact same** exclusive ownership map `(exclAt p Δ₁, exclAt p Δ₂)` at every path `p : NibPath`
   as `(restrictView S Δ, complementView S Δ)`. -/
theorem splitView_of_support (S : SupportSet) (Δ : UmemView) :
    SplitView Δ (restrictView S Δ) (complementView S Δ) ∧
    (∀ p : NibPath,
      exclAt p (restrictView S Δ) = (if pathSelected S p then exclAt p Δ else none) ∧
      exclAt p (complementView S Δ) = (if pathSelected S p then none else exclAt p Δ)) ∧
    (∀ (Δ₁ Δ₂ : UmemView),
      SplitView Δ Δ₁ Δ₂ →
      (∀ p : NibPath, (exclAt p Δ₁).isSome = (pathSelected S p && (exclAt p Δ).isSome)) →
      ∀ p : NibPath,
        exclAt p Δ₁ = exclAt p (restrictView S Δ) ∧
        exclAt p Δ₂ = exclAt p (complementView S Δ)) := by
  refine ⟨splitView_support_valid S Δ,
    fun p => ⟨exclAt_restrictView S Δ p, exclAt_complementView S Δ p⟩, ?_⟩
  intro Δ₁ Δ₂ hSplit hSel p
  rw [exclAt_restrictView S Δ p, exclAt_complementView S Δ p]
  have hPart := splitView_exclAt_partition p hSplit
  have hSelP := hSel p
  cases hΔ : exclAt p Δ with
  | none =>
    rw [hΔ] at hPart
    cases pathSelected S p <;> exact hPart
  | some k =>
    rw [hΔ] at hPart hSelP
    cases hS : pathSelected S p with
    | true =>
      rw [hS] at hSelP
      cases hPart with
      | inl hL => exact hL
      | inr hR =>
        rw [hR.1] at hSelP
        cases hSelP
    | false =>
      rw [hS] at hSelP
      cases hPart with
      | inl hL =>
        rw [hL.1] at hSelP
        cases hSelP
      | inr hR => exact hR

/-- Two-Zone Bunched Guarded-Radix Context `Γ = (Φ ; Δ)`:
- `phi`: persistent `;`-zone (`pcmCore phi = phi`), broadcast identically across subterms;
- `delta`: spatial `*`-bunch split deterministically in $O(|S|)$ via `restrictView`/`complementView`. -/
structure BunchedCtx where
  phi       : UmemView
  delta     : UmemView
  phi_pers  : pcmCore phi = phi

namespace BunchedCtx

/-- Deterministic $O(|S|)$ two-zone context split `(Φ ; Δ) ↦ ((Φ ; π_S(Δ)), (Φ ; π_{¬S}(Δ)))`. -/
@[expose] def splitBySupport (S : SupportSet) (Γ : BunchedCtx) : BunchedCtx × BunchedCtx :=
  ( { phi := Γ.phi, delta := restrictView S Γ.delta, phi_pers := Γ.phi_pers }
  , { phi := Γ.phi, delta := complementView S Γ.delta, phi_pers := Γ.phi_pers } )

theorem splitBySupport_valid (S : SupportSet) (Γ : BunchedCtx) :
    let (Γ₁, Γ₂) := splitBySupport S Γ
    Γ₁.phi = Γ.phi ∧ Γ₂.phi = Γ.phi ∧ SplitView Γ.delta Γ₁.delta Γ₂.delta :=
  ⟨rfl, rfl, splitView_support_valid S Γ.delta⟩

end BunchedCtx

end Aurora.Core.Umem

end
