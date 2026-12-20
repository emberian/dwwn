module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.BoundedXor

/-! # Reduced row echelon form for two-coordinate XOR systems

Each pivot column is expressed directly against the largest index of its
component. Inserting a row eliminates the smaller of its two free columns
from *every* previously solved column. Offsets are simultaneous right hand
sides over the bits of the word. A contradictory system has a unique false
row. At width zero every equation is a tautology. -/

public section
namespace Aurora.Rewrite.Presheaf

/-- Inter-slot XOR constraint. A zero difference means equality. -/
structure SlotEqRel (n w : Nat) where
  lhs  : Fin n
  rhs  : Fin n
  diff : BitVec w
  deriving DecidableEq, Repr

namespace SlotEqRel

open Aurora.Prelude.BoundedXor

variable {n w : Nat}

local infixl:58 " ⊕ᵇ " => bvXor

@[local simp] private theorem self_xor {x : BitVec w} : x ⊕ᵇ x = 0#w := bvXor_self x

@[local simp] private theorem zero_left {x : BitVec w} : 0#w ⊕ᵇ x = x := by
  have h := bvXor_shift_shift x x
  rwa [self_xor] at h

@[local simp] private theorem zero_right {x : BitVec w} : x ⊕ᵇ 0#w = x :=
  (bvXor_comm _ _).trans zero_left

private theorem left_inj {x y : BitVec w} (z : BitVec w) :
    x ⊕ᵇ z = y ⊕ᵇ z ↔ x = y := by
  constructor
  · intro h
    simpa only [bvXor_shift_shift] using congrArg (fun a => bvXor a z) h
  · intro h; rw [h]

private theorem right_inj {x y : BitVec w} (z : BitVec w) :
    z ⊕ᵇ x = z ⊕ᵇ y ↔ x = y := by
  rw [bvXor_comm z, bvXor_comm z, left_inj]


@[expose] def Models (rs : List (SlotEqRel n w)) (σ : Fin n → BitVec w) : Prop :=
  ∀ r ∈ rs, σ r.lhs ⊕ᵇ σ r.rhs = r.diff

@[expose] def Entails (rs : List (SlotEqRel n w)) (r : SlotEqRel n w) : Prop :=
  ∀ σ, Models rs σ → σ r.lhs ⊕ᵇ σ r.rhs = r.diff

abbrev Basis (n w : Nat) := Fin n → Fin n × BitVec w

@[expose] def Solved (f : Basis n w) : Prop :=
  ∀ i, i ≤ (f i).1 ∧ f (f i).1 = ((f i).1, 0#w)

@[expose] def Realizes (f : Basis n w) (σ : Fin n → BitVec w) : Prop :=
  ∀ i, σ i ⊕ᵇ σ (f i).1 = (f i).2

@[expose] def pivot (f : Basis n w) (a b : Fin n) (d : BitVec w) : Basis n w :=
  fun i => let p := f i
           if p.1 = a then (b, bvXor p.2 d) else p

private theorem solved_pivot {f : Basis n w} (hf : Solved f)
    {a b : Fin n} (lt : a < b) (hb : f b = (b, 0#w)) (d : BitVec w) :
    Solved (pivot f a b d) := by
  intro i
  obtain ⟨hi, hr⟩ := hf i
  by_cases h : (f i).1 = a
  · have hn : b ≠ a := Ne.symm (Fin.ne_of_lt lt)
    rw [h] at hi
    simp [pivot, h, hb, hn, show i ≤ b from Fin.le_trans hi (Fin.le_of_lt lt)]
  · simp [pivot, h, hi, hr]

private theorem chain {a b c x y : BitVec w} (h : a ⊕ᵇ b = x) (k : b ⊕ᵇ c = y) :
    a ⊕ᵇ c = x ⊕ᵇ y := by
  subst x; subst y
  rw [bvXor_assoc, ← bvXor_assoc b, self_xor, zero_left]

private theorem realizes_pivot {f : Basis n w} {a b : Fin n}
    (ha : f a = (a, 0#w)) (d : BitVec w) (σ : Fin n → BitVec w) :
    Realizes (pivot f a b d) σ ↔ Realizes f σ ∧ σ a ⊕ᵇ σ b = d := by
  constructor
  · intro h
    have hab : σ a ⊕ᵇ σ b = d := by simpa [pivot, ha] using h a
    refine ⟨fun i => ?_, hab⟩
    by_cases hi : (f i).1 = a
    · rw [hi]
      have h' : σ i ⊕ᵇ σ b = (f i).2 ⊕ᵇ d := by simpa [pivot, hi] using h i
      have k := chain h' ((bvXor_comm _ _).trans hab)
      simpa [bvXor_assoc] using k
    · simpa [pivot, hi] using h i
  · rintro ⟨h, hab⟩ i
    by_cases hi : (f i).1 = a
    · have hh := h i
      rw [hi] at hh
      simpa [pivot, hi] using chain hh hab
    · simpa [pivot, hi] using h i

@[expose] def insert (f : Basis n w) (r : SlotEqRel n w) : Option (Basis n w) :=
  let a := f r.lhs
  let b := f r.rhs
  let d := bvXor a.2 (bvXor r.diff b.2)
  if a.1 = b.1 then if d = 0#w then some f else none
  else if a.1 < b.1 then some (pivot f a.1 b.1 d)
  else some (pivot f b.1 a.1 d)

@[expose] def solve : List (SlotEqRel n w) → Option (Basis n w)
  | [] => some (fun i => (i, 0#w))
  | r :: rs => (solve rs).bind (fun f => insert f r)

private theorem solve_solved (rs : List (SlotEqRel n w)) {f : Basis n w}
    (h : solve rs = some f) : Solved f := by
  induction rs generalizing f with
  | nil => injection h with he; subst f; exact fun i => ⟨Fin.le_refl i, rfl⟩
  | cons r rs ih =>
    obtain ⟨g, hg, hi⟩ := Option.bind_eq_some_iff.mp h
    have hs := ih hg
    unfold insert at hi
    dsimp only at hi
    split at hi
    · split at hi
      · injection hi with he; exact he ▸ hs
      · contradiction
    · next hne =>
      split at hi
      · next lt =>
        injection hi with he
        subst f
        exact solved_pivot hs lt (hs r.rhs).2 _
      · next hlt =>
        injection hi with he
        subst f
        exact solved_pivot hs (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun eq => hne (Fin.ext eq.symm))) (hs r.lhs).2 _

private theorem residual {f : Basis n w} {σ : Fin n → BitVec w} (hs : Realizes f σ)
    (r : SlotEqRel n w) :
    σ (f r.lhs).1 ⊕ᵇ σ (f r.rhs).1 = (f r.lhs).2 ⊕ᵇ (r.diff ⊕ᵇ (f r.rhs).2) ↔
    σ r.lhs ⊕ᵇ σ r.rhs = r.diff := by
  have hl := (bvXor_comm _ _).trans (hs r.lhs)
  rw [chain hl (chain rfl (hs r.rhs)), right_inj, left_inj]

@[expose] def Accepts (o : Option (Basis n w)) (σ : Fin n → BitVec w) : Prop :=
  match o with
  | none => False
  | some f => Realizes f σ

private theorem insert_exact {f : Basis n w} (hf : Solved f) (r : SlotEqRel n w)
    (σ : Fin n → BitVec w) :
    Accepts (insert f r) σ ↔ Realizes f σ ∧ σ r.lhs ⊕ᵇ σ r.rhs = r.diff := by
  have h : Realizes f σ ∧ σ r.lhs ⊕ᵇ σ r.rhs = r.diff ↔
      Realizes f σ ∧ σ (f r.lhs).1 ⊕ᵇ σ (f r.rhs).1 =
        (f r.lhs).2 ⊕ᵇ (r.diff ⊕ᵇ (f r.rhs).2) :=
    and_congr_right fun hs => (residual hs r).symm
  rw [h]
  unfold insert
  dsimp only
  split
  · next he =>
    rw [he, self_xor]
    split
    · next hd => simp [Accepts, hd]
    · next hd => simp [Accepts, Ne.symm hd]
  · split
    · exact realizes_pivot (hf r.lhs).2 _ _
    · rw [bvXor_comm (σ (f r.lhs).1)]
      exact realizes_pivot (hf r.rhs).2 _ _

private theorem solve_exact (rs : List (SlotEqRel n w)) (σ : Fin n → BitVec w) :
    Accepts (solve rs) σ ↔ Models rs σ := by
  induction rs with
  | nil => simp [solve, Accepts, Realizes, Models]
  | cons r rs ih =>
    have cons : Models (r :: rs) σ ↔ Models rs σ ∧ σ r.lhs ⊕ᵇ σ r.rhs = r.diff := by
      simp only [Models, List.forall_mem_cons, and_comm]
    rw [cons, ← ih, solve]
    cases hs : solve rs with
    | none => simp [Accepts]
    | some f => exact insert_exact (solve_solved rs hs) r σ

@[expose] def rows (f : Basis n w) : List (SlotEqRel n w) :=
  (List.finRange n).filterMap fun i =>
    let p := f i
    if i = p.1 then none else some ⟨i, p.1, p.2⟩

private theorem rows_exact {f : Basis n w} (hf : Solved f) (σ : Fin n → BitVec w) :
    Models (rows f) σ ↔ Realizes f σ := by
  constructor
  · intro h i
    by_cases hi : i = (f i).1
    · have he : f i = (i, 0#w) := by rw [hi]; exact (hf i).2
      simp [he]
    · exact h ⟨i, (f i).1, (f i).2⟩
        (List.mem_filterMap.mpr ⟨i, List.mem_finRange _, by simp [hi]⟩)
  · intro h e he
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
    dsimp only at hi
    split at hi
    · contradiction
    · injection hi with heq; subst e; exact h i

private theorem one_ne (hw : 0 < w) : 0#w ≠ 1#w := by
  intro h
  have he := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))] at he
  contradiction

/-- The false row is only needed when both dimensions are positive. -/
@[expose] def bottomRows (n w : Nat) : List (SlotEqRel n w) :=
  if h : 0 < n then [⟨⟨0,h⟩, ⟨0,h⟩, 1#w⟩] else []

@[expose] def rref (rs : List (SlotEqRel n w)) : List (SlotEqRel n w) :=
  if w = 0 then [] else
    match solve rs with
    | some f => rows f
    | none => bottomRows n w

private theorem width_zero (rs : List (SlotEqRel n 0)) (σ : Fin n → BitVec 0) :
    Models rs σ := by
  intro r _
  apply BitVec.eq_of_toNat_eq
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (BitVec.isLt _))).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (BitVec.isLt _))).symm

theorem models_rref (rs : List (SlotEqRel n w)) (σ : Fin n → BitVec w) :
    Models (rref rs) σ ↔ Models rs σ := by
  unfold rref
  split
  · next hw => subst w; exact iff_of_true (width_zero _ _) (width_zero _ _)
  · next hw =>
    rw [← solve_exact rs]
    cases hs : solve rs with
    | some f => exact rows_exact (solve_solved rs hs) σ
    | none =>
      have hn : 0 < n := by
        cases rs with
        | nil => contradiction
        | cons r _ => exact Nat.zero_lt_of_lt r.lhs.isLt
      simp [bottomRows, hn, Models, Accepts, one_ne (Nat.pos_of_ne_zero hw)]

/-- Assign free columns arbitrarily. Every such assignment is a solution. -/
@[expose] def assign (f : Basis n w) (ρ : Fin n → BitVec w) (i : Fin n) : BitVec w :=
  bvXor (f i).2 (ρ (f i).1)

private theorem assign_realizes {f : Basis n w} (hf : Solved f) (ρ : Fin n → BitVec w) :
    Realizes f (assign f ρ) := by
  intro i
  simp [assign, (hf i).2, bvXor_assoc]

private theorem realizes_iff {f : Basis n w} (hf : Solved f) (hw : 0 < w)
    (r : SlotEqRel n w) :
    (∀ σ, Realizes f σ → σ r.lhs ⊕ᵇ σ r.rhs = r.diff) ↔
      (f r.lhs).1 = (f r.rhs).1 ∧ (f r.lhs).2 ⊕ᵇ (f r.rhs).2 = r.diff := by
  constructor
  · intro h
    have hd := h _ (assign_realizes hf (fun _ => 0#w))
    simp only [assign, zero_right] at hd
    refine ⟨?_, hd⟩
    by_cases he : (f r.lhs).1 = (f r.rhs).1
    · exact he
    · have hi := h _ (assign_realizes hf (fun i => if i = (f r.lhs).1 then 1#w else 0#w))
      simp only [assign, Ne.symm he, ↓reduceIte, zero_right, ← hd,
        left_inj] at hi
      have hz : 1#w = 0#w := (right_inj (f r.lhs).2).mp
        (hi.trans zero_right.symm)
      exact (one_ne hw hz.symm).elim
  · rintro ⟨hr, hd⟩ σ hs
    have hl := hs r.lhs
    rw [hr] at hl
    exact (chain hl ((bvXor_comm _ _).trans (hs r.rhs))).trans hd

private theorem entails_iff {f : Basis n w} {rs : List (SlotEqRel n w)}
    (h : solve rs = some f) (hw : 0 < w) (r : SlotEqRel n w) :
    Entails rs r ↔ (f r.lhs).1 = (f r.rhs).1 ∧ (f r.lhs).2 ⊕ᵇ (f r.rhs).2 = r.diff := by
  rw [← realizes_iff (solve_solved rs h) hw]
  simp only [Entails, ← solve_exact rs, h, Accepts]

private theorem roots_bound {f g : Basis n w} (hf : Solved f) (hw : 0 < w)
    (h : ∀ σ, Realizes f σ → Realizes g σ) (i : Fin n) :
    (g i).1 ≤ (f i).1 := by
  have he := ((realizes_iff hf hw ⟨i, (g i).1, (g i).2⟩).mp fun σ hs => h σ hs i).1
  exact (show (f i).1 = (f (g i).1).1 from he) ▸ (hf (g i).1).1

/-- Every pair of equivalent presentations gives literally the same rows. -/
theorem rref_ext {rs ts : List (SlotEqRel n w)} (h : ∀ σ, Models rs σ ↔ Models ts σ) :
    rref rs = rref ts := by
  unfold rref
  by_cases hw : w = 0
  · simp [hw]
  simp only [hw, ↓reduceIte]
  have h' : ∀ σ, Accepts (solve rs) σ ↔ Accepts (solve ts) σ := by
    intro σ
    rw [solve_exact, solve_exact, h]
  cases hs : solve rs <;> cases ht : solve ts <;> simp only [hs, ht, Accepts] at h' ⊢
  · exact ((h' _).mpr (assign_realizes (solve_solved ts ht) (fun _ => 0#w))).elim
  · exact ((h' _).mp (assign_realizes (solve_solved rs hs) (fun _ => 0#w))).elim
  · next f g =>
    have hf := solve_solved rs hs
    have hg := solve_solved ts ht
    have pos := Nat.pos_of_ne_zero hw
    apply congrArg rows
    funext i
    have he := Fin.le_antisymm (roots_bound hg pos (fun σ => (h' σ).mpr) i)
      (roots_bound hf pos (fun σ => (h' σ).mp) i)
    apply Prod.ext he
    have hm := assign_realizes hf (fun _ => 0#w)
    have hn := (h' _).mp hm i
    rw [← he, hm i] at hn
    exact hn

theorem models_append (rs ts : List (SlotEqRel n w)) (σ : Fin n → BitVec w) :
    Models (rs ++ ts) σ ↔ Models rs σ ∧ Models ts σ := by
  simp only [Models, List.forall_mem_append]

/-- Scan for every common equation before reducing. This preserves implied
equations even when the two inputs chose different free columns. -/
@[expose] def common (f g : Basis n w) : List (SlotEqRel n w) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      let d := bvXor (f i).2 (f j).2
      if (f i).1 = (f j).1 ∧ (g i).1 = (g j).1 ∧ bvXor (g i).2 (g j).2 = d then
        some ⟨i,j,d⟩ else none

@[expose] def hullOr (rs ts : List (SlotEqRel n w)) : List (SlotEqRel n w) :=
  match solve rs, solve ts with
  | none, _ => rref ts
  | _, none => rref rs
  | some f, some g => rref (common f g)

private theorem mem_common {f g : Basis n w} {r : SlotEqRel n w} :
    r ∈ common f g ↔
    ((f r.lhs).1 = (f r.rhs).1 ∧ (f r.lhs).2 ⊕ᵇ (f r.rhs).2 = r.diff) ∧
    ((g r.lhs).1 = (g r.rhs).1 ∧ (g r.lhs).2 ⊕ᵇ (g r.rhs).2 = r.diff) := by
  constructor
  · intro hin
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hin
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    dsimp only at hj
    split at hj
    · next h =>
      injection hj with he
      subst r
      exact ⟨⟨h.1, rfl⟩, h.2⟩
    · contradiction
  · rintro ⟨⟨h, hd⟩, hg⟩
    exact List.mem_flatMap.mpr ⟨r.lhs, List.mem_finRange _, List.mem_filterMap.mpr
      ⟨r.rhs, List.mem_finRange _, by simp [h, hd, hg]⟩⟩

theorem models_hullOr (rs ts : List (SlotEqRel n w)) (σ : Fin n → BitVec w) :
    Models rs σ ∨ Models ts σ → Models (hullOr rs ts) σ := by
  by_cases hw : w = 0
  · subst w; exact fun _ => width_zero _ _
  unfold hullOr
  cases hs : solve rs <;> cases ht : solve ts <;> rw [models_rref]
  · simp [← solve_exact rs, hs, Accepts]
  · simp [← solve_exact rs, hs, Accepts]
  · simp [← solve_exact ts, ht, Accepts]
  · intro h r hr
    obtain ⟨hf,hg⟩ := mem_common.mp hr
    cases h with
    | inl h => exact (entails_iff hs (Nat.pos_of_ne_zero hw) r).mpr hf σ h
    | inr h => exact (entails_iff ht (Nat.pos_of_ne_zero hw) r).mpr hg σ h

theorem entails_hullOr (rs ts : List (SlotEqRel n w)) (r : SlotEqRel n w) :
    Entails (hullOr rs ts) r ↔ Entails rs r ∧ Entails ts r := by
  constructor
  · intro h
    exact ⟨fun σ hσ => h _ (models_hullOr rs ts σ (.inl hσ)),
           fun σ hσ => h _ (models_hullOr rs ts σ (.inr hσ))⟩
  · rintro ⟨hr, ht⟩ σ hσ
    by_cases hw : w = 0
    · subst w; exact width_zero [r] σ r (by simp)
    unfold hullOr at hσ
    cases hs : solve rs <;> cases hu : solve ts <;> simp only [hs, hu, models_rref] at hσ
    · exact ht σ hσ
    · exact ht σ hσ
    · exact hr σ hσ
    · exact hσ r (mem_common.mpr ⟨(entails_iff hs (Nat.pos_of_ne_zero hw) _).mp hr,
                                 (entails_iff hu (Nat.pos_of_ne_zero hw) _).mp ht⟩)

theorem rref_hullOr (rs ts : List (SlotEqRel n w)) :
    rref (hullOr rs ts) = hullOr rs ts := by
  have idem (xs : List (SlotEqRel n w)) := rref_ext (models_rref xs)
  unfold hullOr
  cases solve rs <;> cases solve ts <;> exact idem _

theorem rref_eq_of_entails {rs ts : List (SlotEqRel n w)}
    (h : ∀ r, Entails rs r ↔ Entails ts r) : rref rs = rref ts := by
  apply rref_ext
  intro σ
  exact ⟨fun hσ r hr => (h r).mpr (fun _ e => e r hr) _ hσ,
         fun hσ r hr => (h r).mp (fun _ e => e r hr) _ hσ⟩

/-- Every consistent basis is enumerated by ascending pivot index. The
free column of any emitted row lies strictly to its right and has no pivot. -/
theorem rref_pivot {rs : List (SlotEqRel n w)} {σ : Fin n → BitVec w}
    (hs : Models rs σ) (r : SlotEqRel n w) (hr : r ∈ rref rs) :
    r.lhs < r.rhs ∧ ∀ t ∈ rref rs, t.lhs ≠ r.rhs ∧ (t.lhs = r.lhs → t = r) := by
  have h := (solve_exact rs σ).mpr hs
  unfold rref at hr ⊢
  split at hr
  · contradiction
  · next hw =>
    simp only [hw, ↓reduceIte]
    cases he : solve rs with
    | none => rw [he] at h; exact False.elim h
    | some f =>
      have hf := solve_solved rs he
      rw [he] at hr
      have mem (e : SlotEqRel n w) (hm : e ∈ rows f) :
          f e.lhs = (e.rhs, e.diff) ∧ e.lhs ≠ e.rhs := by
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hm
        dsimp only at hi
        split at hi
        · contradiction
        · next hn =>
          injection hi with heq
          subst e
          exact ⟨rfl, hn⟩
      obtain ⟨heq, hn⟩ := mem r hr
      obtain ⟨hl, hh⟩ := hf r.lhs
      rw [heq] at hl hh
      refine ⟨Nat.lt_of_le_of_ne hl (fun eq => hn (Fin.ext eq)), fun t ht => ?_⟩
      obtain ⟨het, hnt⟩ := mem t ht
      change f r.rhs = (r.rhs, 0#w) at hh
      constructor
      · intro he'
        rw [he'] at het
        exact hnt (he'.trans (congrArg Prod.fst (hh.symm.trans het)))
      · intro he'
        rw [he'] at het
        have hp := het.symm.trans heq
        cases r; cases t
        simp only [Prod.mk.injEq] at hp
        rw [SlotEqRel.mk.injEq]
        exact ⟨he', hp⟩

/-- Reversed endpoints and a redundant equation leave the same two pivots.
The hull also recovers an implied equation absent from either reduced row
of the first argument. -/
theorem pivot_and_hull_witness :
    let rs : List (SlotEqRel 3 8) := [⟨0,1,3⟩, ⟨1,2,5⟩]
    let ts : List (SlotEqRel 3 8) := [⟨1,0,3⟩]
    let σ := fun i : Fin 3 => if i = 0 then 6#8 else if i = 1 then 5#8 else 0#8
    Models rs σ ∧ Entails rs ⟨0,2,6⟩ ∧
    (∃ f, solve rs = some f ∧ Solved f ∧ Realizes f σ ∧ Accepts (solve rs) σ) ∧
    rref (ts ++ rs) = [⟨0,2,6⟩, ⟨1,2,5⟩] ∧ hullOr (rref rs) ts = [⟨0,1,3⟩] := by
  intro rs ts σ
  have h : Models rs σ := by
    intro r hr
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel
  refine ⟨h, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro τ ht
    exact (chain (ht ⟨0,1,3⟩ (by simp [rs])) (ht ⟨1,2,5⟩ (by simp [rs]))).trans (by decide +kernel)
  · have hh := (solve_exact rs σ).mpr h
    cases he : solve rs with
    | none => rw [he] at hh; exact False.elim hh
    | some f =>
      rw [he] at hh
      exact ⟨f, rfl, solve_solved rs he, hh, hh⟩

theorem models_native (rs : List (SlotEqRel n w)) (σ : Fin n → BitVec w) :
    Models rs σ ↔ ∀ r ∈ rs, σ r.lhs ^^^ σ r.rhs = r.diff := by
  simp only [Models, bvXor_eq_native]

end SlotEqRel
end Aurora.Rewrite.Presheaf
