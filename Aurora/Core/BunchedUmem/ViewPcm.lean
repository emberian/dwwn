module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Prelude.Basic
public import Std.Data.TreeSet.Lemmas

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

-- The checked merge computes identity equality in downstream modules.
@[expose] public section
/-- Exclusive spatial leaf payloads (`uniq` / `linExact` resources in the `*`-zone `Δ`). -/
inductive ExclKind where
  | anchoredCell  (digest : ByteArray)
  | rwTwistPage   (logWords : Nat)
  | soonSlot      (slotIdx : Nat) (gen : Nat)
  | inFlightLease (bufIdx : Nat) (gen : Nat)
  | reuseCredit   (wordArity : Nat)
  | parkedSlot    (slotIdx : Nat) (gen : Nat)
  | padTicket     (nonce : Nat)
  | retiredPad    (nonce : Nat)
  deriving DecidableEq
end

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

/-- Tickets and leases name global resources. Other leaves have only
path-local identity (e.g. two pages may have the same size). -/
@[expose] def resourceIds : UmemView → List ExclKind
  | .exclLeaf (.inFlightLease i g) => [.inFlightLease i g]
  | .exclLeaf (.soonSlot i g) => [.soonSlot i g]
  | .exclLeaf (.parkedSlot i g) => [.soonSlot i g]
  | .exclLeaf (.padTicket n) | .exclLeaf (.retiredPad n) => [.padTicket n]
  | .capNode _ _ _ slots => (List.ofFn fun i => resourceIds (slots i)).flatten
  | _ => []

@[expose] def uniqueResourceIds (v : UmemView) : Bool :=
  decide (resourceIds v).Nodup

/-- Only a whole with distinct global resource IDs may be admitted. -/
@[expose] def checkedViewOp (a b : UmemView) : Option UmemView :=
  (viewOp a b).filter uniqueResourceIds

theorem checkedViewOp_rejects_lease_alias :
    let slot (i : Nib) := UmemView.capNode 0 0 0
      (fun j => if j = i then .exclLeaf (.inFlightLease 5 0) else .hole)
    checkedViewOp (slot 1) (slot 2) = none := by rfl

/-! ### A tree-set check for distinct resource IDs

`uniqueResourceIds` decides `List.Nodup` by pairwise comparison. `checkResourceIdsUnique`
collects the same IDs in one pass and inserts their keys into a `Std.TreeSet`, stopping at the
first repeat; the `@[csimp]` lemma below makes compiled callers of `uniqueResourceIds` run it. -/

section ResourceIdTreeSet

/-- Ordered key `(tag, idx, gen)` of a global resource identity. -/
abbrev ResourceIdKey := Nat × Nat × Nat

attribute [local instance] lexOrd

set_option backward.match.sparseCases false in
/-- Total order key on global resource identities, collapsing `.parkedSlot` with `.soonSlot`
and `.retiredPad` with `.padTicket` identically to `resourceIds`. -/
@[expose] def resourceIdOrderKey : ExclKind → ResourceIdKey
  | .inFlightLease i g => (0, i, g)
  | .soonSlot i g      => (1, i, g)
  | .parkedSlot i g    => (1, i, g)
  | .padTicket n       => (2, n, 0)
  | .retiredPad n      => (2, n, 0)
  | .anchoredCell _    => (3, 0, 0)
  | .rwTwistPage w     => (4, w, 0)
  | .reuseCredit k     => (5, k, 0)

/-- Right-to-left structural fold over `Fin n`, building no intermediate list. -/
@[expose] def foldrFin {α : Type} : {n : Nat} → (Fin n → α → α) → α → α
  | 0, _, acc => acc
  | _ + 1, f, acc => f 0 (foldrFin (fun j => f j.succ) acc)

private theorem foldrFin_append_eq_flatten {α : Type} :
    {n : Nat} → (g : Fin n → List α) → (acc : List α) →
    foldrFin (fun i a => g i ++ a) acc = (List.ofFn g).flatten ++ acc
  | 0, _, _ => rfl
  | _ + 1, g, acc => by
    simp only [foldrFin, List.ofFn_succ, List.flatten_cons, List.append_assoc]
    rw [foldrFin_append_eq_flatten (fun j => g j.succ) acc]

set_option backward.match.sparseCases false in
/-- `resourceIds v ++ acc`, accumulated in one pass over the view. -/
@[expose] def collectResourceIdsAux : UmemView → List ExclKind → List ExclKind
  | .hole, acc => acc
  | .roSensory _, acc => acc
  | .exclLeaf (.anchoredCell _), acc => acc
  | .exclLeaf (.rwTwistPage _), acc => acc
  | .exclLeaf (.reuseCredit _), acc => acc
  | .exclLeaf (.inFlightLease i g), acc => .inFlightLease i g :: acc
  | .exclLeaf (.soonSlot i g), acc => .soonSlot i g :: acc
  | .exclLeaf (.parkedSlot i g), acc => .soonSlot i g :: acc
  | .exclLeaf (.padTicket n), acc => .padTicket n :: acc
  | .exclLeaf (.retiredPad n), acc => .padTicket n :: acc
  | .capNode _ _ _ slots, acc => foldrFin (fun i a => collectResourceIdsAux (slots i) a) acc

theorem collectResourceIdsAux_eq :
    (v : UmemView) → (acc : List ExclKind) →
    collectResourceIdsAux v acc = resourceIds v ++ acc
  | .hole, _ => rfl
  | .roSensory _, _ => rfl
  | .exclLeaf k, _ => by cases k <;> rfl
  | .capNode _ _ _ slots, acc => by
    unfold collectResourceIdsAux resourceIds
    have hFn : (fun i : Nib => fun a => collectResourceIdsAux (slots i) a) =
        (fun i : Nib => fun a => resourceIds (slots i) ++ a) := by
      funext i a
      exact collectResourceIdsAux_eq (slots i) a
    rw [hFn, foldrFin_append_eq_flatten]

/-- Inserts each ID's key into `seen` and fails at the first key already present. -/
@[expose] def distinctResourceIdsFrom : Std.TreeSet ResourceIdKey → List ExclKind → Bool
  | _, [] => true
  | seen, x :: xs =>
    let step := seen.containsThenInsert (resourceIdOrderKey x)
    !step.1 && distinctResourceIdsFrom step.2 xs

/-- Distinct global resource IDs, decided with `O(R)` tree-set insertions after one pass over
the view. -/
@[expose] def checkResourceIdsUnique (v : UmemView) : Bool :=
  distinctResourceIdsFrom ∅ (collectResourceIdsAux v [])

set_option backward.match.sparseCases false in
private def IsCanonicalResourceId : ExclKind → Prop
  | .inFlightLease _ _ => True
  | .soonSlot _ _      => True
  | .padTicket _       => True
  | .anchoredCell _    => False
  | .rwTwistPage _     => False
  | .reuseCredit _     => False
  | .parkedSlot _ _    => False
  | .retiredPad _      => False

private theorem resourceIdOrderKey_eq_iff {x y : ExclKind}
    (hx : IsCanonicalResourceId x) (hy : IsCanonicalResourceId y) :
    resourceIdOrderKey x = resourceIdOrderKey y ↔ x = y := by
  cases x <;> cases y <;> simp [IsCanonicalResourceId, resourceIdOrderKey] at hx hy ⊢

private theorem mem_resourceIds_canonical :
    (v : UmemView) → ∀ x ∈ resourceIds v, IsCanonicalResourceId x
  | .hole, _, h => by cases h
  | .roSensory _, _, h => by cases h
  | .exclLeaf k, x, h => by
    cases k <;> simp [resourceIds, IsCanonicalResourceId] at h ⊢ <;> subst h <;> trivial
  | .capNode _ _ _ slots, x, h => by
    unfold resourceIds at h
    rcases List.mem_flatten.mp h with ⟨l, hl, hx⟩
    rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
    exact mem_resourceIds_canonical (slots i) x hx

private theorem distinctResourceIdsFrom_iff (seen : Std.TreeSet ResourceIdKey) (xs : List ExclKind)
    (hCanon : ∀ x ∈ xs, IsCanonicalResourceId x) :
    distinctResourceIdsFrom seen xs = true ↔
      xs.Nodup ∧ ∀ x ∈ xs, resourceIdOrderKey x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [distinctResourceIdsFrom]
  | cons x xs ih =>
    have hx : IsCanonicalResourceId x := hCanon x List.mem_cons_self
    have hxs : ∀ y ∈ xs, IsCanonicalResourceId y :=
      fun y hy => hCanon y (List.mem_cons_of_mem _ hy)
    have hStep : distinctResourceIdsFrom seen (x :: xs) = true ↔
        resourceIdOrderKey x ∉ seen ∧
          distinctResourceIdsFrom (seen.insert (resourceIdOrderKey x)) xs = true := by
      have hc : seen.contains (resourceIdOrderKey x) = false ↔ resourceIdOrderKey x ∉ seen := by
        cases hcon : seen.contains (resourceIdOrderKey x) with
        | false =>
          constructor
          · intro _ hm
            rw [Std.TreeSet.mem_iff_contains, hcon] at hm
            cases hm
          · intro _
            rfl
        | true =>
          constructor
          · intro h
            cases h
          · intro hn
            exact absurd (Std.TreeSet.mem_iff_contains.mpr hcon) hn
      simp [distinctResourceIdsFrom, hc]
    have hIns : ∀ y ∈ xs, (resourceIdOrderKey y ∈ seen.insert (resourceIdOrderKey x) ↔
        x = y ∨ resourceIdOrderKey y ∈ seen) := fun y hy => by
      rw [Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
        resourceIdOrderKey_eq_iff hx (hxs y hy)]
    rw [hStep, ih _ hxs, List.nodup_cons]
    constructor
    · rintro ⟨fresh, nd, rest⟩
      refine ⟨⟨fun hxMem => rest x hxMem ((hIns x hxMem).mpr (Or.inl rfl)), nd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fresh
      · exact fun hm => rest y hy ((hIns y hy).mpr (Or.inr hm))
    · rintro ⟨⟨new, nd⟩, all⟩
      refine ⟨all x List.mem_cons_self, nd, fun y hy hm => ?_⟩
      rcases (hIns y hy).mp hm with rfl | hm
      · exact new hy
      · exact all y (List.mem_cons_of_mem _ hy) hm

/-- The tree-set check decides `(resourceIds v).Nodup` for every view. -/
theorem checkResourceIdsUnique_eq_decide_nodup (v : UmemView) :
    checkResourceIdsUnique v = decide (resourceIds v).Nodup := by
  unfold checkResourceIdsUnique
  rw [collectResourceIdsAux_eq, List.append_nil]
  apply Bool.eq_iff_iff.mpr
  rw [distinctResourceIdsFrom_iff ∅ (resourceIds v) (mem_resourceIds_canonical v),
    decide_eq_true_eq]
  simp

theorem checkResourceIdsUnique_eq_uniqueResourceIds (v : UmemView) :
    checkResourceIdsUnique v = uniqueResourceIds v :=
  checkResourceIdsUnique_eq_decide_nodup v

/-- Compiled code that admits a view through `uniqueResourceIds` (`checkedViewOp`, the soon-slot
kernel) runs the tree-set check. -/
@[csimp] theorem uniqueResourceIds_csimp : @uniqueResourceIds = @checkResourceIdsUnique :=
  funext fun v => (checkResourceIdsUnique_eq_uniqueResourceIds v).symm

end ResourceIdTreeSet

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
              fun i => (Option.some_get (h23Some i)).symm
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
                fun i => (Option.some_get (h12Some i)).symm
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

/-! ## 6. Guard-Prefix-Aware Resolution & LCP-PATRICIA `CapNode` Splitting -/

/-- Decode a packed `(guardBits, guardLen)` compressed prefix into `guardLen` MSB-first 4-bit nibbles. -/
@[expose] def guardBitsToNibs : Nat → Nat → NibPath
  | _, 0 => []
  | guardBits, len + 1 =>
    let pow := 16 ^ len
    let topNib : Nib := ⟨(guardBits / pow) % 16, Nat.mod_lt _ (by decide)⟩
    topNib :: guardBitsToNibs (guardBits % pow) len

/-- Pack a `NibPath` of 4-bit nibbles MSB-first into a natural-number `guardBits` integer. -/
@[expose] def nibsToGuardBits : NibPath → Nat
  | [] => 0
  | n :: rest => n.val * (16 ^ rest.length) + nibsToGuardBits rest

theorem nibsToGuardBits_lt : (ns : NibPath) → nibsToGuardBits ns < 16 ^ ns.length
  | [] => Nat.zero_lt_one
  | n :: rest => by
    unfold nibsToGuardBits
    simp only [List.length_cons, Nat.pow_succ]
    have hRest := nibsToGuardBits_lt rest
    have hn : n.val ≤ 15 := Nat.le_of_lt_succ n.isLt
    have hPowPos : 0 < 16 ^ rest.length := Nat.pow_pos (by decide)
    have hMul : n.val * 16 ^ rest.length ≤ 15 * 16 ^ rest.length := Nat.mul_le_mul_right _ hn
    have hStep : n.val * 16 ^ rest.length + nibsToGuardBits rest <
        15 * 16 ^ rest.length + 16 ^ rest.length := Nat.add_lt_add_of_le_of_lt hMul hRest
    have hEq : 15 * 16 ^ rest.length + 16 ^ rest.length = 16 ^ rest.length * 16 := by omega
    rwa [hEq] at hStep

/-- Exact MSB-first roundtrip: decoding `nibsToGuardBits ns` at length `ns.length` recovers `ns`. -/
theorem guardBitsToNibs_nibsToGuardBits :
    (ns : NibPath) → guardBitsToNibs (nibsToGuardBits ns) ns.length = ns
  | [] => rfl
  | n :: rest => by
    unfold nibsToGuardBits
    simp only [List.length_cons, guardBitsToNibs]
    have hPowPos : 0 < 16 ^ rest.length := Nat.pow_pos (by decide)
    have hRestLt : nibsToGuardBits rest < 16 ^ rest.length := nibsToGuardBits_lt rest
    have hDiv : (n.val * 16 ^ rest.length + nibsToGuardBits rest) / 16 ^ rest.length = n.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hRestLt, Nat.zero_add]
    have hMod : (n.val * 16 ^ rest.length + nibsToGuardBits rest) % 16 ^ rest.length =
        nibsToGuardBits rest := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRestLt]
    have hTop : (⟨((n.val * 16 ^ rest.length + nibsToGuardBits rest) / 16 ^ rest.length) % 16,
        Nat.mod_lt _ (by decide)⟩ : Nib) = n := by
      apply Fin.ext
      simp only [hDiv, Nat.mod_eq_of_lt n.isLt]
    rw [hTop, hMod, guardBitsToNibs_nibsToGuardBits rest]

/-- Strip a multi-nibble compressed guard prefix `prefixNibs` from `path` (unifying `BunchedUmem`
with `OS/Kernel.lean`'s `stripGuardPrefix`). -/
@[expose] def stripGuardNibs : NibPath → NibPath → Option NibPath
  | [], path => some path
  | _ :: _, [] => none
  | g :: gs, p :: ps => if g.val = p.val then stripGuardNibs gs ps else none

theorem stripGuardNibs_append_self (gNibs rest : NibPath) :
    stripGuardNibs gNibs (gNibs ++ rest) = some rest := by
  induction gNibs with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, stripGuardNibs, ↓reduceIte, ih]

/-- Guard-prefix-aware resolution on `UmemView`, stripping compressed `(guardBits, guardLen)`
multi-nibble prefixes at every `.capNode` before indexing into `slots`. -/
@[expose] def resolveGuardedView (path : NibPath) : UmemView → Option UmemView
  | .hole => none
  | .roSensory d => if path.isEmpty then some (.roSensory d) else none
  | .exclLeaf k => if path.isEmpty then some (.exclLeaf k) else none
  | .capNode gb gl bank slots =>
    match stripGuardNibs (guardBitsToNibs gb gl) path with
    | none => none
    | some [] => some (.capNode gb gl bank slots)
    | some (idx :: rest) => resolveGuardedView rest (slots idx)

/-- **Compressed-Guard Resolution Agreement (`resolveGuardedView_strips_compressed_guard`):**
Resolving `gNibs ++ idx :: rest` against a `.capNode` carrying compressed prefix
`(nibsToGuardBits gNibs, gNibs.length)` strips the full multi-nibble guard and continues at
`slots idx` on `rest`. -/
theorem resolveGuardedView_strips_compressed_guard
    (gNibs rest : NibPath) (idx : Nib) (bank : Nat) (slots : Fin 16 → UmemView) :
    resolveGuardedView (gNibs ++ idx :: rest)
      (.capNode (nibsToGuardBits gNibs) gNibs.length bank slots) =
    resolveGuardedView rest (slots idx) := by
  conv => lhs; unfold resolveGuardedView
  rw [guardBitsToNibs_nibsToGuardBits gNibs, stripGuardNibs_append_self gNibs (idx :: rest)]

/-- Longest Common Prefix (LCP) decomposition of two nibble paths `(pre, rem₁, rem₂)`. -/
@[expose] def lcpNibs : NibPath → NibPath → NibPath × NibPath × NibPath
  | x :: xs, y :: ys =>
    if x == y then
      let (pre, rx, ry) := lcpNibs xs ys
      (x :: pre, rx, ry)
    else
      ([], x :: xs, y :: ys)
  | xs, ys => ([], xs, ys)

theorem lcpNibs_comm :
    (xs ys : NibPath) →
    let (pre, rx, ry) := lcpNibs xs ys
    lcpNibs ys xs = (pre, ry, rx)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold lcpNibs
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      have ih := lcpNibs_comm xs ys
      rcases hRec : lcpNibs xs ys with ⟨pre, rx, ry⟩
      rw [hRec] at ih
      simp only [ih]
    · have h1 : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
      have h2 : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxy)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem lcpNibs_divergent_ne :
    {xs ys pre t₁ t₂ : NibPath} → {n₁ n₂ : Nib} →
    lcpNibs xs ys = (pre, n₁ :: t₁, n₂ :: t₂) → n₁ ≠ n₂
  | [], _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | x :: xs, y :: ys, pre, t₁, t₂, n₁, n₂, h => by
    unfold lcpNibs at h
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases hRec : lcpNibs xs ys with ⟨pre', rx, ry⟩
      rw [hRec] at h
      injection h with _ hR
      injection hR with hRx hRy
      subst hRx; subst hRy
      exact lcpNibs_divergent_ne hRec
    · have h1 : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      injection h with _ hR
      injection hR with hRx hRy
      injection hRx with hx _
      injection hRy with hy _
      subst hx; subst hy
      exact hxy

theorem lcpNibs_reconstruct :
    (xs ys : NibPath) →
    let (pre, rx, ry) := lcpNibs xs ys
    pre ++ rx = xs ∧ pre ++ ry = ys
  | [], [] => ⟨rfl, rfl⟩
  | [], _ :: _ => ⟨rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl⟩
  | x :: xs, y :: ys => by
    unfold lcpNibs
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      have ih := lcpNibs_reconstruct xs ys
      rcases hRec : lcpNibs xs ys with ⟨pre, rx, ry⟩
      rw [hRec] at ih
      exact ⟨congrArg (x :: ·) ih.1, congrArg (x :: ·) ih.2⟩
    · have h1 : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl⟩

/-- **3-Way LCP-PATRICIA `CapNode` Split/Merge (`lcpSplitCapNodes`):**
Unifies two `.capNode`s with potentially divergent compressed `(guardBits, guardLen)` prefixes
within the same `SpaceBank` at their Longest Common Prefix nibble:
- identical guard prefixes merge slotwise via `traverseFin`/`viewOp`;
- strict-prefix containment injects the deeper node into the matching slot via `viewOp`;
- divergent prefixes `(pre, n₁ :: tail₁, n₂ :: tail₂)` split cleanly at `pre` with distinct
  children at slots `n₁ ≠ n₂`. -/
@[expose] def lcpSplitCapNodes
    (gb₁ gl₁ bank₁ : Nat) (s₁ : Fin 16 → UmemView)
    (gb₂ gl₂ bank₂ : Nat) (s₂ : Fin 16 → UmemView) : Option UmemView :=
  if !(bank₁ == bank₂) then
    none
  else
    let nibs₁ := guardBitsToNibs gb₁ gl₁
    let nibs₂ := guardBitsToNibs gb₂ gl₂
    match lcpNibs nibs₁ nibs₂ with
    | (pre, [], []) =>
      match traverseFin (fun i => viewOp (s₁ i) (s₂ i)) with
      | some s => some (.capNode (nibsToGuardBits pre) pre.length bank₁ s)
      | none => none
    | (pre, [], n₂ :: tail₂) =>
      let child₂ : UmemView := .capNode (nibsToGuardBits tail₂) tail₂.length bank₁ s₂
      match viewOp (s₁ n₂) child₂ with
      | some merged =>
        some (.capNode (nibsToGuardBits pre) pre.length bank₁
          (fun i => if i == n₂ then merged else s₁ i))
      | none => none
    | (pre, n₁ :: tail₁, []) =>
      let child₁ : UmemView := .capNode (nibsToGuardBits tail₁) tail₁.length bank₁ s₁
      match viewOp (s₂ n₁) child₁ with
      | some merged =>
        some (.capNode (nibsToGuardBits pre) pre.length bank₁
          (fun i => if i == n₁ then merged else s₂ i))
      | none => none
    | (pre, n₁ :: tail₁, n₂ :: tail₂) =>
      let child₁ : UmemView := .capNode (nibsToGuardBits tail₁) tail₁.length bank₁ s₁
      let child₂ : UmemView := .capNode (nibsToGuardBits tail₂) tail₂.length bank₁ s₂
      some (.capNode (nibsToGuardBits pre) pre.length bank₁
        (fun i => if i == n₁ then child₁ else if i == n₂ then child₂ else .hole))

/-- **Commutativity of LCP-PATRICIA Split/Merge (`lcpSplitCapNodes_comm`):**
Splitting or merging two `.capNode`s at their Longest Common Prefix nibble is strictly commutative
for all compressed guard prefixes, lengths, banks, and slot tables. -/
theorem lcpSplitCapNodes_comm
    (gb₁ gl₁ bank₁ : Nat) (s₁ : Fin 16 → UmemView)
    (gb₂ gl₂ bank₂ : Nat) (s₂ : Fin 16 → UmemView) :
    lcpSplitCapNodes gb₁ gl₁ bank₁ s₁ gb₂ gl₂ bank₂ s₂ =
    lcpSplitCapNodes gb₂ gl₂ bank₂ s₂ gb₁ gl₁ bank₁ s₁ := by
  unfold lcpSplitCapNodes
  by_cases hBank : bank₁ = bank₂
  · subst hBank
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hComm := lcpNibs_comm (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂)
    cases hLcp : lcpNibs (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂) with
    | mk pre rem =>
      cases rem with
      | mk rx ry =>
        rw [hLcp] at hComm
        rw [hComm]
        cases rx with
        | nil =>
          cases ry with
          | nil =>
            have hFn : (fun i => viewOp (s₁ i) (s₂ i)) = (fun i => viewOp (s₂ i) (s₁ i)) := by
              funext i; exact viewOp_comm (s₁ i) (s₂ i)
            rw [hFn]
          | cons n₂ tail₂ => rfl
        | cons n₁ tail₁ =>
          cases ry with
          | nil => rfl
          | cons n₂ tail₂ =>
            have hNe : n₁ ≠ n₂ := lcpNibs_divergent_ne hLcp
            dsimp only
            congr 2
            funext i
            by_cases hi1 : i = n₁
            · subst hi1
              have h12 : (i == n₂) = false := beq_eq_false_iff_ne.mpr hNe
              simp [h12]
            · by_cases hi2 : i = n₂
              · subst hi2
                have h21 : (i == n₁) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
                simp [h21]
              · have h1 : (i == n₁) = false := beq_eq_false_iff_ne.mpr hi1
                have h2 : (i == n₂) = false := beq_eq_false_iff_ne.mpr hi2
                simp [h1, h2]
  · have h1 : (bank₁ == bank₂) = false := beq_eq_false_iff_ne.mpr hBank
    have h2 : (bank₂ == bank₁) = false := beq_eq_false_iff_ne.mpr (Ne.symm hBank)
    simp only [h1, h2, Bool.not_false, ↓reduceIte]

/-- **Resolution Preservation Under Divergent LCP Split (`resolveGuardedView_lcpSplit_divergent`):**
After splitting two divergent compressed-guard `.capNode`s at `(pre, n₁ :: tail₁, n₂ :: tail₂)`,
`resolveGuardedView` routes paths under `g₁` directly to `s₁` and paths under `g₂` directly to `s₂`. -/
theorem resolveGuardedView_lcpSplit_divergent
    (gb₁ gl₁ gb₂ gl₂ bank : Nat) (s₁ s₂ : Fin 16 → UmemView)
    (pre tail₁ tail₂ : NibPath) (n₁ n₂ : Nib)
    (hLcp : lcpNibs (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂) =
            (pre, n₁ :: tail₁, n₂ :: tail₂))
    (idx : Nib) (rest : NibPath) :
    match lcpSplitCapNodes gb₁ gl₁ bank s₁ gb₂ gl₂ bank s₂ with
    | some merged =>
      resolveGuardedView (guardBitsToNibs gb₁ gl₁ ++ idx :: rest) merged =
        resolveGuardedView rest (s₁ idx) ∧
      resolveGuardedView (guardBitsToNibs gb₂ gl₂ ++ idx :: rest) merged =
        resolveGuardedView rest (s₂ idx)
    | none => False := by
  have hRec := lcpNibs_reconstruct (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂)
  rw [hLcp] at hRec
  have hNe : n₁ ≠ n₂ := lcpNibs_divergent_ne hLcp
  unfold lcpSplitCapNodes
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLcp]
  constructor
  · rw [← hRec.1, List.append_assoc, List.cons_append]
    rw [resolveGuardedView_strips_compressed_guard]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact resolveGuardedView_strips_compressed_guard tail₁ rest idx bank s₁
  · rw [← hRec.2, List.append_assoc, List.cons_append]
    rw [resolveGuardedView_strips_compressed_guard]
    have h21 : (n₂ == n₁) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
    simp only [h21, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact resolveGuardedView_strips_compressed_guard tail₂ rest idx bank s₂

end Aurora.Core.Umem

end
