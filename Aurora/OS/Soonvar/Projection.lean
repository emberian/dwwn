module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax

public section

namespace Aurora.OS.Soonvar

open Aurora.Core
open Aurora.Core.Syntax

/-! ## 0. Full-Width 256-Bit Cryptographic Carrier (Re-Exported from `Aurora.Core.Syntax`) -/

export Aurora.Prelude
  (Hash256 Hash256.mk Hash256.w0 Hash256.w1 Hash256.w2 Hash256.w3
   MerkleStep256 MerkleStep256.mk MerkleStep256.sibling MerkleStep256.isRight
   computeMerkleRoot256 verifyMerklePath256)

/-! ## 1. Unifying Kernel Theorem: `MonotoneRecordedProjection` & `LVarLattice` -/

/-- Keep the directory API transparent to callers of the shared frame laws. -/
abbrev agreesOnKeys {Key Val : Type} (s₁ s₂ : Key → Val) (keys : List Key) : Prop :=
  Aurora.Prelude.agreesOnKeys s₁ s₂ keys

abbrev updateKey {Key Val : Type} [DecidableEq Key]
    (s : Key → Val) (k : Key) (v : Val) : Key → Val :=
  Aurora.Prelude.updateKey s k v

/-- Closed non-vacuous witness establishing `agreesOnKeys`. -/
theorem agreesOnKeys_witness :
    agreesOnKeys (fun _ : Nat => (7 : Nat)) (fun _ : Nat => (7 : Nat)) [0, 1] := by
  intro _ _
  rfl

theorem agreesOnKeys_refl {Key Val : Type} (s : Key → Val) (keys : List Key) :
    agreesOnKeys s s keys :=
  fun _ _ => rfl

theorem agreesOnKeys_symm {Key Val : Type} {s₁ s₂ : Key → Val} {keys : List Key}
    (h : agreesOnKeys s₁ s₂ keys) : agreesOnKeys s₂ s₁ keys :=
  fun k hk => (h k hk).symm

theorem agreesOnKeys_update_disjoint {Key Val : Type} [DecidableEq Key]
    (s : Key → Val) (keys : List Key) (k : Key) (v : Val) (hNotMem : k ∉ keys) :
    agreesOnKeys s (updateKey s k v) keys := by
  intro x hx
  have hne : x ≠ k := fun h => hNotMem (h ▸ hx)
  simp only [updateKey, Aurora.Prelude.updateKey, hne, ↓reduceIte]

/-- A subscription can only observe the directory through a causal read
tree. Its exact footprint may depend on earlier observations. -/
abbrev RecordedProjection := Umem.CausalReadProjection

abbrev RecordedProjection.eval {Key Val α : Type} (P : RecordedProjection Key Val α) :=
  P.evalWithLog

theorem RecordedProjection.sound {Key Val α : Type}
    (P : RecordedProjection Key Val α) (s₁ s₂ : Key → Val)
    (h : agreesOnKeys s₁ s₂ (P.eval s₁).2) :
    (P.eval s₁).1 = (P.eval s₂).1 :=
  congrArg Prod.fst (Umem.recordedProjection_frame_invariance P s₁ s₂ h)

theorem recordedProjection_frame_invariant {Key Val α : Type} [DecidableEq Key]
    (P : RecordedProjection Key Val α) (s : Key → Val) (k : Key) (v : Val)
    (hNotMem : k ∉ (P.eval s).2) :
    (P.eval (updateKey s k v)).1 = (P.eval s).1 :=
  congrArg Prod.fst (P.tree.evalWithLog_updateKey s k v hNotMem)

/-- Bounded join-semilattice `(L, ⊥, ⊔)` backing `@confluent` `LVar` monotonic narrowing. -/
structure LVarLattice (L : Type) where
  bot        : L
  join       : L → L → L
  join_comm  : ∀ a b : L, join a b = join b a
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)
  join_idem  : ∀ a : L, join a a = a
  bot_join   : ∀ a : L, join bot a = a
  /-- An upward closed error region. Lattices without conflicting ordinary
  puts still have the separate conflict on a frozen value. -/
  isTop      : L → Bool := fun _ => false
  bot_valid  : isTop bot = false := by rfl
  top_closed : ∀ a b : L, isTop a = true → isTop (join a b) = true := by
    intros
    contradiction

namespace LVarLattice

/-- Semilattice information order `a ⊑ b` defined as `a ⊔ b = b`. -/
@[expose] def le {L : Type} (lat : LVarLattice L) (a b : L) : Prop :=
  lat.join a b = b

theorem le_refl {L : Type} (lat : LVarLattice L) (a : L) : lat.le a a :=
  lat.join_idem a

theorem le_trans {L : Type} (lat : LVarLattice L) {a b c : L}
    (hab : lat.le a b) (hbc : lat.le b c) : lat.le a c := by
  unfold le at hab hbc ⊢
  calc
    lat.join a c = lat.join a (lat.join b c) := by rw [hbc]
    _ = lat.join (lat.join a b) c := (lat.join_assoc a b c).symm
    _ = lat.join b c := by rw [hab]
    _ = c := hbc

theorem le_antisymm {L : Type} (lat : LVarLattice L) {a b : L}
    (hab : lat.le a b) (hba : lat.le b a) : a = b := by
  unfold le at hab hba
  calc
    a = lat.join b a := hba.symm
    _ = lat.join a b := lat.join_comm b a
    _ = b := hab

theorem bot_le {L : Type} (lat : LVarLattice L) (a : L) : lat.le lat.bot a :=
  lat.bot_join a

theorem le_join_left {L : Type} (lat : LVarLattice L) (a b : L) :
    lat.le a (lat.join a b) := by
  unfold le
  rw [← lat.join_assoc, lat.join_idem]

theorem le_join_right {L : Type} (lat : LVarLattice L) (a b : L) :
    lat.le b (lat.join a b) := by
  rw [lat.join_comm]
  exact lat.le_join_left b a

theorem join_le_of_le {L : Type} (lat : LVarLattice L) {a b c : L}
    (hac : lat.le a c) (hbc : lat.le b c) : lat.le (lat.join a b) c := by
  unfold le at hac hbc ⊢
  rw [lat.join_assoc, hbc, hac]

end LVarLattice

/-- Concrete `Nat` max-semilattice (`⊥ = 0`, `a ⊔ b = Nat.max a b`) for monotone lower bounds. -/
@[expose] def natMaxLattice : LVarLattice Nat where
  bot        := 0
  join       := Nat.max
  join_comm  := Nat.max_comm
  join_assoc := Nat.max_assoc
  join_idem  := fun a => Nat.max_eq_left (Nat.le_refl a)
  bot_join   := fun a => Nat.max_eq_right (Nat.zero_le a)

/-- Closed non-vacuous witness establishing `LVarLattice.le`. -/
theorem lvarLattice_le_witness : natMaxLattice.le 3 7 :=
  rfl

/-- Unified monotone recorded-read projection with a semilattice-monotone threshold trigger:
supports both zero-recomputation frame caching on unrelated keys and irreversible trigger firing
under monotone `LVar` updates. -/
structure MonotoneRecordedProjection (Key L α : Type) where
  lat          : LVarLattice L
  proj         : RecordedProjection Key L α
  trigger      : α → Bool
  trigger_mono : ∀ s₁ s₂ : Key → L,
                   (∀ k : Key, lat.le (s₁ k) (s₂ k)) →
                   trigger (proj.eval s₁).1 = true →
                   trigger (proj.eval s₂).1 = true

/-- **Unifying Kernel Theorem (`monotoneRecordedProjection_frame_and_threshold`):**
For any `MonotoneRecordedProjection`:
1. Mutating a key outside the recorded read set preserves both the projected value and trigger.
2. Any pointwise monotone `LVar` update `s' k = s k ⊔ δ k` preserves an already-fired trigger. -/
theorem monotoneRecordedProjection_frame_and_threshold {Key L α : Type} [DecidableEq Key]
    (M : MonotoneRecordedProjection Key L α) (s : Key → L) :
    (∀ (k : Key) (v : L), k ∉ (M.proj.eval s).2 →
      (M.proj.eval (updateKey s k v)).1 = (M.proj.eval s).1 ∧
      M.trigger (M.proj.eval (updateKey s k v)).1 = M.trigger (M.proj.eval s).1) ∧
    (∀ (δ : Key → L),
      M.trigger (M.proj.eval s).1 = true →
      M.trigger (M.proj.eval (fun k => M.lat.join (s k) (δ k))).1 = true) := by
  constructor
  · intro k v hNotMem
    have hEq := recordedProjection_frame_invariant M.proj s k v hNotMem
    exact ⟨hEq, congrArg M.trigger hEq⟩
  · intro δ hFired
    exact M.trigger_mono s (fun k => M.lat.join (s k) (δ k))
      (fun k => M.lat.le_join_left (s k) (δ k)) hFired

end Aurora.OS.Soonvar

end
