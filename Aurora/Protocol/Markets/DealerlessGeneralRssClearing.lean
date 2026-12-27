module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Protocol.Markets.DealerlessTrioFlowClearing
public import Aurora.Protocol.Custody.JortsAndPir

/-!
# Replicated preprocessing for a variable clearing roster

The public index is the *excluded* set. The only private arguments of local multiplication
and conversion are functions on indices held by that seat. A single round of corrections
while the committee is present makes products usable by any later quorum. The bijections
are for independent ring pads. Seed expansion and signature security are separate assumptions.
-/
set_option autoImplicit false

public section
namespace Aurora.Protocol.Markets.DealerlessGeneralRssClearing
open Aurora.Prelude Aurora.Protocol.Markets.DealerlessTrioFlowClearing

variable {N d : Nat} {R A B : Type}

/-! ## Canonical subsets in committee order -/

/-- Pascal recursion, including the empty exclusion at threshold one. -/
@[expose] def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k+1)

@[expose] def selections : List A → Nat → List (List A)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: xs, k + 1 => (selections xs k).map (a :: ·) ++ selections xs (k+1)

theorem mem_selections {xs ys : List A} {k : Nat} :
    ys ∈ selections xs k ↔ ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing ys k with
  | nil =>
    cases ys <;> cases k <;> simp [selections]
  | cons a xs ih =>
    cases k with
    | zero => cases ys <;> simp [selections]
    | succ k =>
      rw [selections, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨h,l⟩)
        · obtain ⟨sub,len⟩ := ih.mp hr
          exact ⟨.inr ⟨r,rfl,sub⟩, by simp [len]⟩
        · exact ⟨.inl h,l⟩
      · rintro ⟨h | ⟨r,rfl,h⟩,l⟩
        · exact .inr ⟨h,l⟩
        · exact .inl ⟨r, ih.mpr ⟨h, Nat.succ.inj l⟩, rfl⟩

theorem selections_nodup {xs : List A} (hn : xs.Nodup) (k : Nat) :
    (selections xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selections]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    cases k with
    | zero => simp [selections]
    | succ k =>
      rw [selections, List.nodup_append]
      refine ⟨?_,ih ht _,?_⟩
      · unfold List.Nodup
        rw [List.pairwise_map]
        exact (ih ht k).imp fun h e => h (List.cons.inj e).2
      · intro y hy z hz e
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
        subst z
        exact ha (List.mem_of_cons_sublist (mem_selections.mp hz).1)

@[expose] def allDSubsets (N d : Nat) := selections (List.finRange N) d

theorem allDSubsets_nodup (N d : Nat) : (allDSubsets N d).Nodup :=
  selections_nodup (List.nodup_finRange N) d

theorem allDSubsets_count (N d : Nat) : (allDSubsets N d).length = choose N d := by
  have count (xs : List (Fin N)) (k : Nat) : (selections xs k).length = choose xs.length k := by
    induction xs generalizing k with
    | nil => cases k <;> rfl
    | cons a xs ih => cases k <;> simp [selections, choose, ih]
  simpa only [allDSubsets,List.length_finRange] using count (List.finRange N) d

abbrev Excluded (d N : Nat) := {t // t ∈ allDSubsets N d}

theorem excluded_size (t : Excluded d N) : t.val.length = d :=
  (mem_selections.mp t.property).2

theorem excluded_sorted (t : Excluded d N) : t.val.Pairwise (· < ·) :=
  (List.pairwise_lt_finRange N).sublist (mem_selections.mp t.property).1

theorem indices_nodup (d N : Nat) : (allDSubsets N d).attach.Nodup := by
  have h := allDSubsets_nodup N d
  rw [← List.attach_map_subtype_val (allDSubsets N d), List.Nodup, List.pairwise_map] at h
  exact h.imp fun ne e => ne (congrArg Subtype.val e)

/-- Pad a coalition to size d avoiding a public forbidden list (in particular the sender).
Filtering the committee last canonicalizes arbitrary coalition permutations. -/
@[expose] def extend (C ban : List (Fin N)) (hn : C.Nodup) (hc : C.length ≤ d)
    (room : d + ban.length ≤ N) (ok : ∀ i ∈ C, i ∉ ban) :
    {t : Excluded d N // C ⊆ t.val ∧ ∀ i ∈ t.val, i ∉ ban} := by
  let pool := (List.finRange N).filter fun i => decide (i ∉ C ∧ i ∉ ban)
  have avail : d - C.length ≤ pool.length := by
    have sub : List.finRange N ⊆ C ++ ban ++ pool := by
      intro i hi
      by_cases a : i ∈ C
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl a)))
      by_cases b : i ∈ ban
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr b)))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hi, decide_eq_true ⟨a,b⟩⟩))
    have le := (List.nodup_finRange N).length_le_of_subset sub
    simp only [List.length_append, List.length_finRange] at le
    omega
  let extra := pool.take (d - C.length)
  have good : ∀ i ∈ extra, i ∉ C ∧ i ∉ ban := by
    intro i hi
    have h : i ∈ pool := (List.take_sublist _ _).subset hi
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have nd : (C ++ extra).Nodup := by
    have np : pool.Nodup := (List.nodup_finRange N).filter _
    exact List.nodup_append.mpr ⟨hn, np.sublist (List.take_sublist _ _),
      fun i hi j hj e => (good j hj).1 (e ▸ hi)⟩
  let t := (List.finRange N).filter fun i => decide (i ∈ C ++ extra)
  have mem (i : Fin N) : i ∈ t ↔ i ∈ C ++ extra :=
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
     fun h => List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩⟩
  have len : t.length = (C ++ extra).length :=
    Nat.le_antisymm (List.Nodup.length_le_of_subset
      ((List.nodup_finRange N).filter _) (fun {i} => (mem i).mp))
      (nd.length_le_of_subset (fun {i} => (mem i).mpr))
  have size : t.length = d := by
    rw [len, List.length_append, List.length_take, Nat.min_eq_left avail]
    omega
  refine ⟨⟨t,mem_selections.mpr ⟨List.filter_sublist,size⟩⟩,
    fun {i} hi => (mem i).mpr (List.mem_append.mpr (.inl hi)), ?_⟩
  intro i hi
  exact (List.mem_append.mp ((mem i).mp hi)).elim (ok i) (fun h => (good i h).2)

/-- First eligible holder in roster order. Taking the head is total by cardinality,
even for overlapping exclusions (we count the concatenation, an upper bound). -/
@[expose] def firstIn (H T : List (Fin N)) (hn : H.Nodup) (room : T.length < H.length) :
    {i // i ∈ H ∧ i ∉ T} := by
  let xs := H.filter fun i => decide (i ∉ T)
  have ne : xs ≠ [] := by
    intro h
    apply Nat.not_le_of_lt room
    apply hn.length_le_of_subset
    intro i hi
    by_cases e : i ∈ T
    · exact e
    have hi' : i ∈ xs := List.mem_filter.mpr ⟨hi, decide_eq_true e⟩
    rw [h] at hi'
    cases hi'
  have m := List.mem_filter.mp (List.head_mem ne)
  exact ⟨xs.head ne, m.1, of_decide_eq_true m.2⟩


/-! ## Ring sums and a one-coordinate translation -/

abbrev GeneralRss (d N : Nat) (R : Type) := Excluded d N → R
abbrev SeatView (d N : Nat) (R : Type) (i : Fin N) :=
  (t : Excluded d N) → i ∉ t.val → R

@[expose] def view (x : GeneralRss d N R) (i : Fin N) : SeatView d N R i :=
  fun t _ => x t

variable (K : CommRingModel R)

@[expose] def total (xs : List A) (f : A → R) : R :=
  xs.foldr (fun a r => K.add (f a) r) K.zero

private theorem total_congr {xs : List A} {f g : A → R} (h : ∀ i ∈ xs, f i = g i) :
    total K xs f = total K xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change K.add (f a) (total K xs f) = K.add (g a) (total K xs g)
    rw [h a (.head _), ih fun i hi => h i (.tail _ hi)]

private theorem total_zero (xs : List A) : total K xs (fun _ => K.zero) = K.zero := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (K.zero_add _).trans ih

private theorem total_add (xs : List A) (f g : A → R) :
    total K xs (fun a => K.add (f a) (g a)) = K.add (total K xs f) (total K xs g) := by
  induction xs with
  | nil => exact (K.zero_add _).symm
  | cons a xs ih =>
    exact (congrArg (K.add (K.add (f a) (g a))) ih).trans (K.add_four_interchange _ _ _ _)

private theorem swap (xs : List A) (ys : List B) (f : A → B → R) :
    total K xs (fun a => total K ys (f a)) =
    total K ys (fun b => total K xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (total_zero K ys).symm
  | cons a xs ih =>
    exact (congrArg (K.add (total K ys (f a))) ih).trans
      (total_add K ys (f a) (fun b => total K xs (fun i => f i b))).symm

private theorem single [DecidableEq A] (xs : List A) (hn : xs.Nodup)
    (a : A) (ha : a ∈ xs) (v : R) :
    total K xs (fun i => if i = a then v else K.zero) = v := by
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    change K.add (if b = a then v else _) (total K xs _) = v
    by_cases e : b = a
    · subst b
      rw [ite_eq_left rfl, total_congr K (g := fun _ => K.zero)
        (fun i hi => ite_eq_right (fun eq : i = a => hb (eq ▸ hi))), total_zero, K.add_zero]
    · rw [ite_eq_right e, K.zero_add]
      exact ih ht ((List.mem_cons.mp ha).resolve_left (Ne.symm e))

@[expose] def reconstruct (x : GeneralRss d N R) :=
  total K (allDSubsets N d).attach x

@[expose] def shift (t : Excluded d N) (δ : R) (x : GeneralRss d N R) : GeneralRss d N R :=
  fun u => K.add (x u) (if u = t then δ else K.zero)

theorem shift_sum (t : Excluded d N) (δ : R) (x : GeneralRss d N R) :
    reconstruct K (shift K t δ x) = K.add (reconstruct K x) δ := by
  unfold reconstruct shift
  rw [total_add, single K _ (indices_nodup d N) t (List.mem_attach _ t)]

theorem shift_inverse (t : Excluded d N) (δ : R) (x : GeneralRss d N R) :
    shift K t (K.neg δ) (shift K t δ x) = x ∧
    shift K t δ (shift K t (K.neg δ) x) = x := by
  constructor <;> funext u <;> by_cases h : u = t <;>
    simp [shift,h,K.add_assoc,K.add_zero,K.add_left_neg,K.add_right_neg]

theorem shift_hidden (t : Excluded d N) (δ : R) (x : GeneralRss d N R)
    {i : Fin N} (hi : i ∈ t.val) : view (shift K t δ x) i = view x i := by
  funext u hu
  have ne : u ≠ t := fun e => hu (e.symm ▸ hi)
  simp [view,shift,ne,K.add_zero]

private theorem add_diff (x y : R) : K.add x (K.ringSub y x) = y := by
  rw [K.add_comm, CommRingModel.ringSub, K.add_assoc, K.add_left_neg, K.add_zero]

/-- A bijection between entire fibres over s and target, preserving the joint view.
When fewer than d seats collude there can be many completions of the same view. -/
theorem generalRss_d_colluder_bijection (hd : d < N) (C : List (Fin N))
    (hn : C.Nodup) (hc : C.length ≤ d) (s target : R) :
    ∃ t : Excluded d N, C ⊆ t.val ∧
      let δ := K.ringSub target s
      ∀ x : GeneralRss d N R,
        (shift K t (K.neg δ) (shift K t δ x) = x ∧ shift K t δ (shift K t (K.neg δ) x) = x) ∧
        (reconstruct K x = s ↔ reconstruct K (shift K t δ x) = target) ∧
        ∀ i ∈ C, view (shift K t δ x) i = view x i := by
  obtain ⟨t,h,_⟩ := extend C [] hn hc (by simp; omega) (by simp)
  refine ⟨t,h, fun x => ⟨shift_inverse K t _ x, ?_, fun i hi => shift_hidden K t _ x (h hi)⟩⟩
  rw [shift_sum]
  constructor
  · intro e
    rw [e, add_diff]
  · intro e
    have eq := congrArg (fun z => K.add z (K.neg (K.ringSub target s)))
      (e.trans (add_diff K s target).symm)
    simpa only [K.add_assoc,K.add_right_neg,K.add_zero] using eq

structure Quorum (d N : Nat) where
  roster : List (Fin N)
  distinct : roster.Nodup
  enough : d + 1 ≤ roster.length

@[expose] def owner (H : Quorum d N) (t : Excluded d N) :
    {i // i ∈ H.roster ∧ i ∉ t.val} :=
  firstIn H.roster t.val H.distinct (by rw [excluded_size]; exact H.enough)

theorem generalRss_d_plus_one_reconstructs (H : Quorum d N) :
    (∀ T : List (Fin N), T.length = d → ∃ i ∈ H.roster, i ∉ T) ∧
    ∀ x y : GeneralRss d N R, (∀ i ∈ H.roster, view x i = view y i) →
      x = y ∧ reconstruct K x = reconstruct K y := by
  constructor
  · intro T h
    obtain ⟨i,hi⟩ := firstIn H.roster T H.distinct (by rw [h]; exact H.enough)
    exact ⟨i,hi⟩
  · intro x y h
    have eq : x = y := by
      funext t
      let i := owner H t
      exact congrArg (fun f : SeatView d N R i.val => f t i.property.2) (h i.val i.property.1)
    exact ⟨eq, congrArg (reconstruct K) eq⟩

/-- A local fold. Its arguments contain no communication or offline-seat input. -/
@[expose] def projectWith (zero : R) (add : R → R → R) (H : Quorum d N)
    (i : Fin N) (v : SeatView d N R i) : R :=
  (allDSubsets N d).attach.foldr (fun t acc =>
    add (if e : i = (owner H t).val then v t (e.symm ▸ (owner H t).property.2) else zero) acc) zero

@[expose] def projectToQuorum (H : Quorum d N) (i : Fin N) (v : SeatView d N R i) : R :=
  projectWith K.zero K.add H i v

@[expose] def projectedShare (H : Quorum d N) (x : GeneralRss d N R) (i : Fin N) :=
  projectToQuorum K H i (view x i)

theorem projectToQuorum_sum_eq (H : Quorum d N) (x : GeneralRss d N R) :
    total K H.roster (projectedShare K H x) = reconstruct K x := by
  change total K H.roster (fun i => total K (allDSubsets N d).attach
    (fun t => if i = (owner H t).val then x t else K.zero)) = _
  rw [swap]
  exact total_congr K fun t _ =>
    single K H.roster H.distinct _ (owner H t).property.1 (x t)

theorem projectToQuorum_preserves_d_privacy (H : Quorum d N) (C : List (Fin N))
    (hn : C.Nodup) (hc : C.length ≤ d) (δ : R) :
    ∃ t : Excluded d N, C ⊆ t.val ∧ (owner H t).val ∈ H.roster ∧ (owner H t).val ∉ C ∧
      ∀ x : GeneralRss d N R,
        (shift K t (K.neg δ) (shift K t δ x) = x ∧ shift K t δ (shift K t (K.neg δ) x) = x) ∧
        total K H.roster (projectedShare K H (shift K t δ x)) = K.add (reconstruct K x) δ ∧
        ∀ i ∈ C, view (shift K t δ x) i = view x i ∧
          projectedShare K H (shift K t δ x) i = projectedShare K H x i := by
  have len := H.distinct.length_le_of_subset (l₂ := List.finRange N)
    (fun {i} _ => List.mem_finRange i)
  rw [List.length_finRange] at len
  obtain ⟨t,h,_⟩ := extend C [] hn hc (by have := H.enough; simp; omega) (by simp)
  refine ⟨t,h,(owner H t).property.1,fun e => (owner H t).property.2 (h e),
    fun x => ⟨shift_inverse K t δ x, ?_, ?_⟩⟩
  · rw [projectToQuorum_sum_eq,shift_sum]
  · intro i hi
    have e := shift_hidden K t δ x (h hi)
    exact ⟨e,congrArg (projectToQuorum K H i) e⟩


/-- For a full coalition the hidden index is unique, even when C is permuted. -/
theorem unique_hidden_index (C : List (Fin N)) (hn : C.Nodup) (hc : C.length = d)
    (t : Excluded d N) (h : C ⊆ t.val) :
    t.val = (List.finRange N).filter (fun i => decide (i ∈ C)) := by
  have sub : t.val ⊆ C := by
    intro i hi
    by_cases e : i ∈ C
    · exact e
    have le := (List.nodup_cons.mpr ⟨e,hn⟩).length_le_of_subset (l₂ := t.val)
      (fun {j} hj => (List.mem_cons.mp hj).elim (fun eq => eq.symm ▸ hi) (fun m => h m))
    rw [List.length_cons, hc, excluded_size] at le
    omega
  apply List.Sublist.eq_of_length_le
  · exact List.sublist_filter_iff.mpr ⟨t.val,(mem_selections.mp t.property).1,
      (List.filter_eq_self.mpr fun _ m => decide_eq_true (sub m)).symm⟩
  · apply List.Nodup.length_le_of_subset ((List.nodup_finRange N).filter _)
    exact fun {i} hi => h (of_decide_eq_true (List.mem_filter.mp hi).2)

/-! ## Local degree two and one parallel round of degree reduction -/

@[expose] def minOwner (h : 2*d < N) (t u : Excluded d N) :
    {i : Fin N // i ∉ t.val ∧ i ∉ u.val} := by
  let p := firstIn (List.finRange N) (t.val ++ u.val) (List.nodup_finRange N)
    (by rw [List.length_finRange,List.length_append,excluded_size,excluded_size]; omega)
  exact ⟨p.val, fun e => p.property.2 (List.mem_append.mpr (.inl e)),
    fun e => p.property.2 (List.mem_append.mpr (.inr e))⟩

@[expose] def localBilinear (mul : R → R → R) (h : 2*d < N) (i : Fin N) (x y : SeatView d N R i) : R :=
  total K (allDSubsets N d).attach fun t =>
    total K (allDSubsets N d).attach fun u =>
      if e : i = (minOwner h t u).val then
        mul (x t (e.symm ▸ (minOwner h t u).property.1))
          (y u (e.symm ▸ (minOwner h t u).property.2))
      else K.zero

@[expose] def localMulShare (h : 2*d < N) (i : Fin N) (x y : SeatView d N R i) :=
  localBilinear K K.mul h i x y

@[expose] def products (h : 2*d < N) (x y : GeneralRss d N R) (i : Fin N) :=
  localMulShare K h i (view x i) (view y i)

private theorem map_total (f : R → R) (zero : f K.zero = K.zero)
    (add : ∀ a b, f (K.add a b) = K.add (f a) (f b)) (xs : List A) (g : A → R) :
    f (total K xs g) = total K xs (fun a => f (g a)) := by
  induction xs with
  | nil => exact zero
  | cons b xs ih =>
    exact (add (g b) (total K xs g)).trans (congrArg (K.add _) ih)

theorem bilinear_sum_eq (mul : R → R → R)
    (left : ∀ a b c, mul a (K.add b c) = K.add (mul a b) (mul a c))
    (right : ∀ a b c, mul (K.add a b) c = K.add (mul a c) (mul b c))
    (h : 2*d < N) (x y : GeneralRss d N R) :
    total K (List.finRange N) (fun i => localBilinear K mul h i (view x i) (view y i)) =
      mul (reconstruct K x) (reconstruct K y) := by
  have z (r : R) (eq : r = K.add r r) : r = K.zero := by
    have e := congrArg (K.add (K.neg r)) eq
    rwa [K.add_left_neg,← K.add_assoc,K.add_left_neg,K.zero_add,eq_comm] at e
  have zl (b : R) : mul K.zero b = K.zero := z _ (by
    simpa only [K.add_zero] using right K.zero K.zero b)
  have zr (a : R) : mul a K.zero = K.zero := z _ (by
    simpa only [K.add_zero] using left a K.zero K.zero)
  let ts := (allDSubsets N d).attach
  change total K (List.finRange N) (fun i => total K ts fun t => total K ts fun u =>
    if i = (minOwner h t u).val then mul (x t) (y u) else K.zero) =
    mul (total K ts x) (total K ts y)
  rw [swap,map_total K (fun a => mul a (total K ts y)) (zl _) (fun a b => right a b _) ts x]
  apply total_congr
  intro t _
  rw [swap,map_total K (mul (x t)) (zr _) (left _) ts y]
  exact total_congr K fun u _ =>
    single K _ (List.nodup_finRange N) _ (List.mem_finRange _) _

theorem generalRss_localMul_sum_eq (h : 2*d < N) (x y : GeneralRss d N R) :
    total K (List.finRange N) (products K h x y) =
      K.mul (reconstruct K x) (reconstruct K y) :=
  bilinear_sum_eq K K.mul K.left_distrib K.right_distrib h x y

/-- 128 parallel binary lanes. This supplies the additive group for MACs.
The field product below uses the trio engine's polynomial multiplication. -/
@[expose] def lanes128 : CommRingModel (BitVec 128) where
  zero := 0#128
  one := BitVec.allOnes 128
  add := (· ^^^ ·)
  mul := (· &&& ·)
  neg := id
  add_assoc := BitVec.xor_assoc
  add_comm := BitVec.xor_comm
  zero_add _ := BitVec.zero_xor
  add_zero _ := BitVec.xor_zero
  add_left_neg _ := BitVec.xor_self
  mul_assoc := BitVec.and_assoc
  mul_comm := BitVec.and_comm
  one_mul _ := BitVec.allOnes_and
  mul_one _ := BitVec.and_allOnes
  zero_mul _ := BitVec.zero_and
  mul_zero _ := BitVec.and_zero
  left_distrib a b c := by
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD k <;> simp
  right_distrib a b c := by
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases c.getLsbD k <;> simp

theorem gf128_localMul_sum_eq (h : 2*d < N) (x y : GeneralRss d N (BitVec 128)) :
    total lanes128 (List.finRange N)
      (fun i => localBilinear lanes128 gf128Mul h i (view x i) (view y i)) =
      gf128Mul (reconstruct lanes128 x) (reconstruct lanes128 y) :=
  bilinear_sum_eq lanes128 gf128Mul gf128Mul_xor_right gf128Mul_xor_left h x y

/-- The correction index is public and always held by the sender. -/
@[expose] def correctionIndex (hd : d < N) (i : Fin N) :
    {t : Excluded d N // i ∉ t.val} := by
  let t := extend (d := d) [] [i] (by simp) (by simp) (by simp; omega) (by simp)
  exact ⟨t.val, fun e => t.property.2 i e (.head _)⟩

/-- Source-local PRG streams. In the ideal model every (sender,index) has an
independent pad available to all holders of the index. -/
@[expose] def padRow (hd : d < N) (i : Fin N) (p : SeatView d N R i) :
    GeneralRss d N R := fun t =>
  if hi : i ∉ t.val then
    if t = (correctionIndex hd i).val then K.zero else p t hi
  else K.zero

@[expose] def correction (hd : d < N) (i : Fin N) (z : R) (p : SeatView d N R i) :=
  K.ringSub z (reconstruct K (padRow K hd i p))

/-- A sender emits exactly one correction value, privately multicast to its other
holders. All other components are locally derived or zero. -/
@[expose] def reshareTerm (hd : d < N) (i : Fin N) (z : R) (p : SeatView d N R i) :=
  shift K (correctionIndex hd i).val (correction K hd i z p) (padRow K hd i p)

@[expose] def correctionFor (hd : d < N) (i j : Fin N) (z : R) (p : SeatView d N R i) :
    Option R :=
  if j = i ∨ j ∈ (correctionIndex hd i).val.val then none else some (correction K hd i z p)

theorem reshareTerm_sum_eq (hd : d < N) (i : Fin N) (z : R) (p : SeatView d N R i) :
    reconstruct K (reshareTerm K hd i z p) = z := by
  unfold reshareTerm correction
  rw [shift_sum,add_diff]

@[expose] def reshareToGeneralRss (hd : d < N) (z : Fin N → R)
    (pads : Fin N → GeneralRss d N R) : GeneralRss d N R := fun t =>
  total K (List.finRange N) fun i => reshareTerm K hd i (z i) (view (pads i) i) t

/-- Receive one held component from a sender. The sender uses its own local
correction. Other holders must supply the wire value, and a missing one aborts. -/
@[expose] def receiveTerm (hd : d < N) (j i : Fin N) (own : R)
    (pads : SeatView d N R j) (wire : Option R) : SeatView d N (Option R) j :=
  fun t hj =>
    if t = (correctionIndex hd i).val then
      if j = i then some own else wire
    else if i ∉ t.val then some (pads t hj) else some K.zero

theorem receiveTerm_exact (hd : d < N) (j i : Fin N) (z : Fin N → R)
    (pads : Fin N → GeneralRss d N R) (t : Excluded d N) (hj : j ∉ t.val) :
    receiveTerm K hd j i (correction K hd j (z j) (view (pads j) j))
      (view (pads i) j) (correctionFor K hd i j (z i) (view (pads i) i)) t hj =
      some (reshareTerm K hd i (z i) (view (pads i) i) t) := by
  by_cases e : t = (correctionIndex hd i).val
  · subst t
    by_cases eq : j = i
    · subst j
      simp [receiveTerm,reshareTerm,shift,padRow,K.zero_add]
    · simp [receiveTerm,reshareTerm,shift,padRow,eq,correctionFor,hj,K.zero_add]
  · by_cases hi : i ∉ t.val <;>
      simp [receiveTerm,reshareTerm,shift,padRow,e,hi,view,K.add_zero]

/-- One incoming option per peer. Only corrections addressed to this seat are read. -/
@[expose] def receiveRound (hd : d < N) (j : Fin N) (zj : R)
    (pads : Fin N → SeatView d N R j) (inbox : Fin N → Option R) :
    SeatView d N (Option R) j :=
  let own := correction K hd j zj (pads j)
  fun t hj => (List.finRange N).foldr (fun i acc => do
    let v ← receiveTerm K hd j i own (pads i) (inbox i) t hj
    return K.add v (← acc)) (some K.zero)

theorem receiveRound_exact (hd : d < N) (j : Fin N) (z : Fin N → R)
    (pads : Fin N → GeneralRss d N R) (t : Excluded d N) (hj : j ∉ t.val) :
    receiveRound K hd j (z j) (fun i => view (pads i) j)
      (fun i => correctionFor K hd i j (z i) (view (pads i) i)) t hj =
      some (view (reshareToGeneralRss K hd z pads) j t hj) := by
  unfold receiveRound reshareToGeneralRss view total
  dsimp only
  induction List.finRange N with
  | nil => rfl
  | cons i xs ih =>
    have step := receiveTerm_exact K hd j i z pads t hj
    unfold view at step
    rw [List.foldr_cons,List.foldr_cons,ih,step]
    rfl

theorem reshareToGeneralRss_sum_eq (hd : d < N) (z : Fin N → R)
    (pads : Fin N → GeneralRss d N R) :
    reconstruct K (reshareToGeneralRss K hd z pads) = total K (List.finRange N) z := by
  unfold reconstruct reshareToGeneralRss
  rw [swap]
  exact total_congr K fun i _ => reshareTerm_sum_eq K hd i _ _

@[expose] def mulAndReshare (h : 2*d < N) (x y : GeneralRss d N R)
    (pads : Fin N → GeneralRss d N R) :=
  reshareToGeneralRss K (by omega) (products K h x y) pads

theorem mulAndReshare_exact (h : 2*d < N) (x y : GeneralRss d N R)
    (pads : Fin N → GeneralRss d N R) :
    reconstruct K (mulAndReshare K h x y pads) =
    K.mul (reconstruct K x) (reconstruct K y) := by
  rw [mulAndReshare,reshareToGeneralRss_sum_eq,generalRss_localMul_sum_eq]

private theorem sub_add_same (a b δ : R) :
    K.ringSub (K.add a δ) (K.add b δ) = K.ringSub a b := by
  unfold CommRingModel.ringSub
  rw [K.ringNeg_add_distrib,K.add_four_interchange,K.add_right_neg,K.add_zero]

private theorem sender_hidden (hd : d < N) (i j : Fin N) (t : Excluded d N)
    (ht : i ∉ t.val) (hjt : j ∈ t.val) (z δ : R) (p : GeneralRss d N R) :
    let p' := shift K t δ p
    view p' j = view p j ∧
    correctionFor K hd i j (K.add z δ) (view p' i) = correctionFor K hd i j z (view p i) ∧
    view (reshareTerm K hd i (K.add z δ) (view p' i)) j =
      view (reshareTerm K hd i z (view p i)) j := by
  dsimp only
  have hidden := shift_hidden K t δ p hjt
  have stable (nt : t ≠ (correctionIndex hd i).val) :
      correction K hd i (K.add z δ) (view (shift K t δ p) i) =
        correction K hd i z (view p i) := by
    have pad : padRow K hd i (view (shift K t δ p) i) =
        shift K t δ (padRow K hd i (view p i)) := by
      funext a
      by_cases ea : a = t
      · subst a
        simp [padRow,view,shift,ht,nt]
      · simp [padRow,view,shift,ea,K.add_zero]
    rw [correction,correction,pad,shift_sum,sub_add_same]
  refine ⟨hidden, ?_, ?_⟩
  · unfold correctionFor
    split
    · rfl
    next e => rw [stable (fun eq => e (.inr (eq ▸ hjt)))]
  · funext u hu
    have ne : u ≠ t := fun eq => hu (eq.symm ▸ hjt)
    by_cases eu : u = (correctionIndex hd i).val
    · unfold reshareTerm
      rw [stable (fun e => ne (eu.trans e.symm))]
      simp [view,shift,ne,padRow,K.add_zero]
    · simp [view,reshareTerm,shift,eu,ne,padRow,K.add_zero]

/-- If the coalition misses the correction, its pad at that index is unused.
Otherwise a hidden *used* pad cancels the change to the additive input. -/
theorem reshare_d_colluder_bijection (hd : d < N) (i : Fin N) (C : List (Fin N))
    (hn : C.Nodup) (hc : C.length ≤ d) (hi : i ∉ C) (z δ : R) :
    ∃ t : Excluded d N, C ⊆ t.val ∧ i ∉ t.val ∧
      ∀ p : GeneralRss d N R,
        let p' := shift K t δ p
        (shift K t (K.neg δ) p' = p ∧ shift K t δ (shift K t (K.neg δ) p) = p) ∧
        ∀ j ∈ C, view p' j = view p j ∧
          correctionFor K hd i j (K.add z δ) (view p' i) = correctionFor K hd i j z (view p i) ∧
          view (reshareTerm K hd i (K.add z δ) (view p' i)) j =
            view (reshareTerm K hd i z (view p i)) j := by
  obtain ⟨t,hsub,hban⟩ := extend C [i] hn hc (by simp; omega)
    (fun j hj e => hi ((List.mem_singleton.mp e) ▸ hj))
  have ht : i ∉ t.val := fun e => hban i e (.head _)
  refine ⟨t,hsub,ht,fun p => ⟨shift_inverse K t δ p, ?_⟩⟩
  intro j hj
  have hjt := hsub hj
  exact sender_hidden K hd i j t ht hjt z δ p

/-- Change all sender pads in parallel. The translation has no dependence on
the original pad values, including those visible to corrupted seats. -/
@[expose] def retarget (t : Excluded d N) (δ : Fin N → R)
    (pads : Fin N → GeneralRss d N R) (i : Fin N) :=
  shift K t (δ i) (pads i)

/-- Joint privacy of the multiplication transcript. Pick t covering the coalition
using generalRss_d_colluder_bijection. Every colluder's views of both inputs,
local pads, additive term, incoming messages and projected output stay unchanged even as the two secrets vary independently. -/
theorem mulAndReshare_private (h : 2*d < N) (H : Quorum d N) (t : Excluded d N)
    (x y : GeneralRss d N R) (a b : R) (p : Fin N → GeneralRss d N R) :
    let x' := shift K t a x
    let y' := shift K t b y
    let z := products K h x y
    let z' := products K h x' y'
    let δ := fun i => K.ringSub (z' i) (z i)
    let p' := retarget K t δ p
    let hd : d < N := by omega
    retarget K t (fun i => K.neg (δ i)) p' = p ∧
    retarget K t δ (retarget K t (fun i => K.neg (δ i)) p) = p ∧
    reconstruct K (mulAndReshare K h x' y' p') =
      K.mul (K.add (reconstruct K x) a) (K.add (reconstruct K y) b) ∧
    ∀ j ∈ t.val, view x' j = view x j ∧ view y' j = view y j ∧ z' j = z j ∧
      (∀ i, view (p' i) j = view (p i) j ∧
        correctionFor K hd i j (z' i) (view (p' i) i) =
          correctionFor K hd i j (z i) (view (p i) i)) ∧
      view (mulAndReshare K h x' y' p') j = view (mulAndReshare K h x y p) j ∧
      projectedShare K H (mulAndReshare K h x' y' p') j =
        projectedShare K H (mulAndReshare K h x y p) j := by
  intro x' y' z z' δ p' hd
  refine ⟨funext fun i => (shift_inverse K t (δ i) (p i)).1,
    funext fun i => (shift_inverse K t (δ i) (p i)).2, ?_, ?_⟩
  · rw [mulAndReshare_exact]
    unfold x' y'
    rw [shift_sum,shift_sum]
  have same (j : Fin N) (hj : j ∈ t.val) : z' j = z j := by
    unfold z' z products x' y'
    rw [shift_hidden K t a x hj,shift_hidden K t b y hj]
  intro j hj
  have rows (i : Fin N) :
      view (p' i) j = view (p i) j ∧
      correctionFor K hd i j (z' i) (view (p' i) i) =
        correctionFor K hd i j (z i) (view (p i) i) ∧
      view (reshareTerm K hd i (z' i) (view (p' i) i)) j =
        view (reshareTerm K hd i (z i) (view (p i) i)) j := by
    by_cases hi : i ∈ t.val
    · have ep : p' i = p i := by
        funext u
        simp [p',retarget,shift,δ,same i hi,K.ringSub_self,K.add_zero]
      rw [ep,same i hi]
      exact ⟨rfl,rfl,rfl⟩
    · have step := sender_hidden K hd i j t hi hj (z i) (δ i) (p i)
      have eq : K.add (z i) (δ i) = z' i := add_diff K _ _
      dsimp only at step
      rw [eq] at step
      exact step
  have out : view (mulAndReshare K h x' y' p') j = view (mulAndReshare K h x y p) j := by
    funext u hu
    apply total_congr
    intro i _
    exact congrArg (fun f : SeatView d N R j => f u hu) (rows i).2.2
  exact ⟨shift_hidden K t a x hj,shift_hidden K t b y hj,same j hj,
    fun i => ⟨(rows i).1,(rows i).2.1⟩,out,congrArg (projectToQuorum K H j) out⟩

/-! ## Public court

A context identifies one recipient stream (including the broadcast channel). The verifier
is indexed by the accused's public key. Only a discarded batch's seed is opened. A timeout
or an unsigned complaint supplies neither form of evidence.
-/

open Aurora.Protocol.CustodyAndSettlement (leBytes leBytes_cancel)
open Aurora.Exec.KeccakDuplexMerkle (hash256ToBytes sha3_256Bytes)

structure Context where
  epoch : UInt64
  slot : UInt64
  round : UInt64
  recipient : UInt64
  deriving DecidableEq

/-- Four fixed-width fields and a kind, with exactly one variable-length suffix. -/
@[expose] def signedBytes (c : Context) (kind : UInt8) (body : ByteArray) : ByteArray :=
  ("aurora/rss/dispute/v1".toUTF8.data.toList ++ kind ::
    (leBytes 8 c.epoch.toNat ++ leBytes 8 c.slot.toNat ++ leBytes 8 c.round.toNat ++
      leBytes 8 c.recipient.toNat ++ body.data.toList)).toByteArray

theorem signedBytes_injective {c c' : Context} {k k' : UInt8} {b b' : ByteArray}
    (h : signedBytes c k b = signedBytes c' k' b') : c = c' ∧ k = k' ∧ b = b' := by
  simp only [signedBytes,List.toByteArray_inj,List.append_cancel_left_eq,
    List.cons.injEq,List.append_assoc] at h
  obtain ⟨hk,h⟩ := h
  obtain ⟨he,h⟩ := leBytes_cancel h c.epoch.toNat_lt c'.epoch.toNat_lt
  obtain ⟨hs,h⟩ := leBytes_cancel h c.slot.toNat_lt c'.slot.toNat_lt
  obtain ⟨hr,h⟩ := leBytes_cancel h c.round.toNat_lt c'.round.toNat_lt
  obtain ⟨hp,hb⟩ := leBytes_cancel h c.recipient.toNat_lt c'.recipient.toNat_lt
  refine ⟨?_,hk,?_⟩
  · cases c; cases c'
    simp_all only [UInt64.toNat_inj]
  · cases b; cases b'
    exact congrArg ByteArray.mk (Array.toList_inj.mp hb)

/-- Opening (0), stream commitment (1), ciphertext/view (2), seed commitment (3).
The stream is the trio engine's deterministic pairwise block under this context. -/
@[expose] def seedRoot (c : Context) (seed : ByteArray) :=
  hash256ToBytes (sha3_256Bytes (signedBytes c 0 seed))

@[expose] def replay (c : Context) (seed : ByteArray) :=
  let block := pairwiseHash (signedBytes c 1 ByteArray.empty) seed 1 0
  hash256ToBytes (sha3_256Bytes (hash256ToBytes block))

variable {Sig : Type}
abbrev VerifySig (N : Nat) (Sig : Type) := Fin N → ByteArray → Sig → Bool

inductive Evidence (Sig : Type) where
  | equivocation (kind : UInt8) (a b : ByteArray) (sa sb : Sig)
  | mismatch (seed claim : ByteArray) (rootSig openSig claimSig : Sig)

structure Dispute (N : Nat) (Sig : Type) where
  accused : Fin N
  ctx : Context
  evidence : Evidence Sig

@[expose] def verifyDisputeEvidence (verify : VerifySig N Sig)
    (j : Fin N) (c : Context) : Evidence Sig → Bool
  | .equivocation k a b sa sb =>
    decide (a ≠ b) && verify j (signedBytes c k a) sa && verify j (signedBytes c k b) sb
  | .mismatch seed claim sr so sc =>
    decide (seed.size = 32) && verify j (signedBytes c 3 (seedRoot c seed)) sr &&
    verify j (signedBytes c 0 seed) so && verify j (signedBytes c 1 claim) sc &&
    decide (claim ≠ replay c seed)

@[expose] def verifyDisputeClaim (verify : VerifySig N Sig) (e : Dispute N Sig) : Option (Fin N) :=
  if verifyDisputeEvidence verify e.accused e.ctx e.evidence then some e.accused else none

/-- Ideal signature provenance for signatures available to the adversary. -/
def UnforgeableSig (verify : VerifySig N Sig) (i : Fin N) (signed : ByteArray → Prop) : Prop :=
  ∀ b s, verify i b s = true → signed b

/-- The honest signing log can be partial. For a fixed context, openings and
commitments come from the same seed, and each other kind has a single payload. -/
def HonestLog (signed : ByteArray → Prop) : Prop :=
  ∃ (seeds : Context → ByteArray) (other : Context → UInt8 → ByteArray),
    ∀ b, signed b → ∃ c k, b = signedBytes c k
      (if k = 0 then seeds c else if k = 1 then replay c (seeds c)
       else if k = 3 then seedRoot c (seeds c) else other c k)

/-- No assumptions about any of the other N-1 signing keys or about the submitter. -/
theorem honest_seat_never_slashed (verify : VerifySig N Sig) (i : Fin N)
    (signed : ByteArray → Prop) (auth : UnforgeableSig verify i signed)
    (honest : HonestLog signed) (e : Dispute N Sig) : verifyDisputeClaim verify e ≠ some i := by
  obtain ⟨seeds,other,log⟩ := honest
  have policy (c : Context) (k : UInt8) (b : ByteArray) (s : Sig)
      (h : verify i (signedBytes c k b) s = true) :
      b = (if k = 0 then seeds c else if k = 1 then replay c (seeds c)
       else if k = 3 then seedRoot c (seeds c) else other c k) := by
    obtain ⟨c',k',eq⟩ := log _ (auth _ _ h)
    obtain ⟨rfl,rfl,hb⟩ := signedBytes_injective eq
    exact hb
  obtain ⟨j,c,ev⟩ := e
  unfold verifyDisputeClaim
  dsimp only
  split
  next yes =>
    intro eq
    cases Option.some.inj eq
    cases ev with
    | equivocation k a b sa sb =>
      simp only [verifyDisputeEvidence,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact yes.1.1 ((policy c k a sa yes.1.2).trans (policy c k b sb yes.2).symm)
    | mismatch seed claim sr so sc =>
      simp only [verifyDisputeEvidence,Bool.and_eq_true,decide_eq_true_eq] at yes
      have hs : seed = seeds c := policy c 0 seed so yes.1.1.2
      have hc : claim = replay c (seeds c) := policy c 1 claim sc yes.1.2
      exact yes.2 (hs.symm ▸ hc)
  next => simp

theorem dispute_attributes_cheater (verify : VerifySig N Sig) (j : Fin N) (c : Context)
    (seed claim : ByteArray) (sr so sc : Sig) (size : seed.size = 32)
    (root : verify j (signedBytes c 3 (seedRoot c seed)) sr = true)
    (opened : verify j (signedBytes c 0 seed) so = true)
    (committed : verify j (signedBytes c 1 claim) sc = true)
    (wrong : claim ≠ replay c seed) (i : Fin N) :
    verifyDisputeClaim verify ⟨j,c,.mismatch seed claim sr so sc⟩ = some i ↔ j = i := by
  simp [verifyDisputeClaim,verifyDisputeEvidence,size,root,opened,committed,wrong]

theorem dispute_attributes_equivocation (verify : VerifySig N Sig) (j : Fin N) (c : Context)
    (k : UInt8) (a b : ByteArray) (sa sb : Sig) (diff : a ≠ b)
    (ha : verify j (signedBytes c k a) sa = true) (hb : verify j (signedBytes c k b) sb = true)
    (i : Fin N) :
    verifyDisputeClaim verify ⟨j,c,.equivocation k a b sa sb⟩ = some i ↔ j = i := by
  simp [verifyDisputeClaim,verifyDisputeEvidence,diff,ha,hb]


/-! ## Buffered shares to the existing compact seat wire

One component holds one column of the buffer for every wire. The public dimensions
are fixed before projection. The terminal at index four is only present with reserve.
-/

structure MaskColumn where
  valueQ1 : Fin Q1
  bits : Fin 61 → AuthBit

structure Column (reserve : Bool) (n₁ n₂ : Nat) where
  delta : BitVec 128
  alpha0 : Fin Q1
  alpha1 : Fin Q1
  gaps : Fin GAP_COUNT → MaskColumn
  terminals : Fin (if reserve then 5 else 4) → MaskColumn
  da : Fin GAP_COUNT → DaBitShare
  first : Fin n₁ → BeaverTripleShare
  second : Fin n₂ → BeaverTripleShare

variable {reserve : Bool} {n₁ n₂ : Nat}

@[expose] def q1 (a : Nat) : Fin Q1 := ⟨a % Q1,Nat.mod_lt _ q1_pos⟩

@[expose] def projectField (H : Quorum d N) (i : Fin N) (v : SeatView d N A i)
    (f : A → R) := projectToQuorum K H i (fun t h => f (v t h))

@[expose] def projectAuth (H : Quorum d N) (i : Fin N) (v : SeatView d N A i)
    (f : A → AuthBit) : AuthBit :=
  ⟨projectField gf2RingModel H i v (fun a => (f a).share),
   projectField lanes128 H i v (fun a => (f a).mac)⟩

@[expose] def projectMask (H : Quorum d N) (i : Fin N) (v : SeatView d N A i)
    (f : A → MaskColumn) : BitMask61Share :=
  ⟨(projectField fpQ1RingModel H i v (fun a => (f a).valueQ1)).val,
    Array.ofFn (n := 61) fun b => projectAuth H i v fun a => (f a).bits b⟩

@[expose] def projectDa (H : Quorum d N) (i : Fin N) (v : SeatView d N A i)
    (f : A → DaBitShare) : DaBitShare :=
  ⟨projectAuth H i v (fun a => (f a).bit),
   (projectField fpQ1RingModel H i v (fun a => q1 (f a).q1Share)).val,
   (projectField fpQ1RingModel H i v (fun a => q1 (f a).q1Mac0)).val,
   (projectField fpQ1RingModel H i v (fun a => q1 (f a).q1Mac1)).val⟩

@[expose] def projectTriple (H : Quorum d N) (i : Fin N) (v : SeatView d N A i)
    (f : A → BeaverTripleShare) : BeaverTripleShare :=
  ⟨projectAuth H i v (fun a => (f a).a),projectAuth H i v (fun a => (f a).b),
   projectAuth H i v (fun a => (f a).c)⟩

@[expose] def projectPrep (H : Quorum d N) (i : Fin N)
    (v : SeatView d N (Column reserve n₁ n₂) i) : ZeroLeakSeatPrep :=
  { seat := i.val
    isLead := H.roster.head? == some i
    deltaMac := projectField lanes128 H i v Column.delta
    alphaQ1_0 := (projectField fpQ1RingModel H i v Column.alpha0).val
    alphaQ1_1 := (projectField fpQ1RingModel H i v Column.alpha1).val
    gapMasks := Array.ofFn fun m => projectMask H i v fun a => a.gaps m
    termMasks := Array.ofFn fun k => projectMask H i v fun a => a.terminals k
    daBits := Array.ofFn fun m => projectDa H i v fun a => a.da m
    phase1Triples := Array.ofFn fun k => projectTriple H i v fun a => a.first k
    phase2Triples := Array.ofFn fun k => projectTriple H i v fun a => a.second k }

@[expose] def maskAt (ms : Array BitMask61Share) (k : Nat) : Fin Q1 :=
  q1 (ms[k]!).valueQ1

/-- Reading the actual prep arrays after projection recovers the buffered values. -/
theorem projected_prep_masks (H : Quorum d N)
    (x : GeneralRss d N (Column reserve n₁ n₂)) :
    (∀ m : Fin GAP_COUNT,
      total fpQ1RingModel H.roster (fun i => maskAt (projectPrep H i (view x i)).gapMasks m.val) =
        reconstruct fpQ1RingModel (fun t => ((x t).gaps m).valueQ1)) ∧
    (∀ k : Fin (if reserve then 5 else 4),
      total fpQ1RingModel H.roster (fun i => maskAt (projectPrep H i (view x i)).termMasks k.val) =
        reconstruct fpQ1RingModel (fun t => ((x t).terminals k).valueQ1)) := by
  have reduce (a : Fin Q1) : q1 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  constructor <;> intro m <;> rw [← projectToQuorum_sum_eq _ H] <;>
    apply total_congr <;> intro i _ <;>
    simp [maskAt,projectPrep, getElem!_pos, m.isLt, projectMask,reduce] <;> rfl

/-- Public metadata, key shares and every authenticated stock entry are taken
from this seat's view, in order, with the roster head as the only lead. -/
theorem projected_prep_fields (H : Quorum d N) (i : Fin N)
    (v : SeatView d N (Column reserve n₁ n₂) i) :
    let p := projectPrep H i v
    p.seat = i.val ∧ (p.isLead = true ↔ H.roster.head? = some i) ∧
    p.deltaMac = projectToQuorum lanes128 H i (fun t h => (v t h).delta) ∧
    p.alphaQ1_0 = (projectToQuorum fpQ1RingModel H i (fun t h => (v t h).alpha0)).val ∧
    p.alphaQ1_1 = (projectToQuorum fpQ1RingModel H i (fun t h => (v t h).alpha1)).val ∧
    (∀ k : Fin GAP_COUNT, p.daBits[k.val]? = some (projectDa H i v fun a => a.da k)) ∧
    (∀ k : Fin n₁, p.phase1Triples[k.val]? = some (projectTriple H i v fun a => a.first k)) ∧
    (∀ k : Fin n₂, p.phase2Triples[k.val]? = some (projectTriple H i v fun a => a.second k)) := by
  refine ⟨rfl,beq_iff_eq,rfl,rfl,rfl,?_,?_,?_⟩ <;>
    intro k <;> simp [projectPrep,k.isLt]

/-- Check the two key domains at the actual prep boundary. -/
theorem projected_keys_sum (H : Quorum d N) (x : GeneralRss d N (Column reserve n₁ n₂)) :
    let p := fun i => projectPrep H i (view x i)
    total lanes128 H.roster (fun i => (p i).deltaMac) =
      reconstruct lanes128 (fun t => (x t).delta) ∧
    total fpQ1RingModel H.roster (fun i => q1 (p i).alphaQ1_0) =
      reconstruct fpQ1RingModel (fun t => (x t).alpha0) ∧
    total fpQ1RingModel H.roster (fun i => q1 (p i).alphaQ1_1) =
      reconstruct fpQ1RingModel (fun t => (x t).alpha1) := by
  have reduce (a : Fin Q1) : q1 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  refine ⟨projectToQuorum_sum_eq lanes128 H (fun t => (x t).delta),?_,?_⟩ <;>
    rw [← projectToQuorum_sum_eq _ H] <;> apply total_congr <;> intro i _ <;>
    simp only [projectPrep,reduce] <;> rfl

@[expose] def active : Quorum 2 5 := ⟨[1,3,4],by decide,by decide⟩

/-- The online engine reads only the three projected seat preps. -/
@[expose] def clearProjected (prep : Fin 5 → ZeroLeakSeatPrep) : ZeroLeakOutcome :=
  clear48OrdersMasked demo48Orders demoLadder false
    (fun _ => 0) (fun m => canonicalCrtProjection (gapAt demo48Orders m.val) 0)
    (fun m => total fpQ1RingModel active.roster fun i => maskAt (prep i).gapMasks m.val)
    (fun _ => 0)
    (fun t => canonicalCrtProjection (buyDemandAt demo48Orders t : Int) 0)
    (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders t : Int) 0)
    (fun t => canonicalCrtProjection (buyDemandAt demo48Orders (t + 1) : Int) 0)
    (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders (t - 1) : Int) 0)
    (canonicalCrtProjection (buyDemandAt demo48Orders 0 : Int) 0)
    (fun k => if k.val < 4 then total fpQ1RingModel active.roster
      (fun i => maskAt (prep i).termMasks k.val) else q1 0)

theorem clearProjected_matches_walrasian (prep : Fin 5 → ZeroLeakSeatPrep) :
    clearProjected prep = referenceFlowClearing demo48Orders demoLadder false ∧
    (clearProjected prep).tick = walrasianClearingTick demo48Orders := by
  have spec := clear48Orders_matches_walrasian demo48Orders demoLadder false
    demo48Orders_joint_witness.1 demo48Orders_joint_witness.2.1
    (fun _ => 0) (fun _ => by decide) (fun m => canonicalCrtProjection (gapAt demo48Orders m.val) 0)
    (fun m => total fpQ1RingModel active.roster fun i => maskAt (prep i).gapMasks m.val)
    (fun _ => 0) (fun _ => by decide)
    (fun t => canonicalCrtProjection (buyDemandAt demo48Orders t : Int) 0)
    (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders t : Int) 0)
    (fun t => canonicalCrtProjection (buyDemandAt demo48Orders (t + 1) : Int) 0)
    (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders (t - 1) : Int) 0)
    (canonicalCrtProjection (buyDemandAt demo48Orders 0 : Int) 0)
    (fun k => if k.val < 4 then total fpQ1RingModel active.roster
      (fun i => maskAt (prep i).termMasks k.val) else q1 0)
  exact ⟨spec.1,spec.2.1⟩


/-! ## Executable known-answer vectors

The mask and daBit vectors below have public, deterministic answers. They exercise the
buffer interface, not a source of production entropy. The Beaver products and their
MACs go through the five-sender multiplication and degree-reduction path.
-/

namespace Fixture

abbrev Five (A : Type) := GeneralRss 2 5 A

@[expose] def index (t : Excluded 2 5) : Nat :=
  t.val.foldl (fun a i => 5 * a + i.val) 0

@[expose] def stream (tag ctr : Nat) (t : Excluded 2 5) : Hash256 :=
  pairwiseHash "aurora/rss/fixture".toUTF8 (mkPairSeed (UInt8.ofNat (index t))) tag ctr

/-- Keep construction separate from function application. Returning a curried
function here would rebuild the entire table for every single component read. -/
structure Cached (A : Type) where
  read : Five A
  entries : Nat

@[noinline, expose] def materialize (f : Five A) : Cached A :=
  let table := (allDSubsets 5 2).attach.map fun t => (t, f t)
  ⟨fun t => match table.lookup t with
    | some v => v
    | none => f t, table.length⟩

theorem materialize_exact (f : Five A) :
    (materialize f).read = f ∧ (materialize f).entries = 10 := by
  refine ⟨?_,by simp only [materialize,List.length_map,List.length_attach,allDSubsets_count]; decide⟩
  funext t
  have get (xs : List (Excluded 2 5)) (h : t ∈ xs) :
      (xs.map fun u => (u, f u)).lookup t = some (f t) := by
    induction xs with
    | nil => cases h
    | cons a xs ih =>
      by_cases e : t = a
      · subst a; simp
      · simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr e]
        exact ih ((List.mem_cons.mp h).resolve_left e)
  simp only [materialize,get _ (List.mem_attach _ t)]

@[expose] def buffer (f : Five A) : Five A := (materialize f).read

@[expose] def delta := (materialize (fun t => hashToU128 (stream 1 0 t))).read
@[expose] def α₀ := (materialize (fun t => hashToFinQ1 (stream 2 0 t))).read
@[expose] def α₁ := (materialize (fun t => hashToFinQ1 (stream 3 0 t))).read

@[expose] def known (v : R) (x : Five R) : Five R :=
  let pivot := (correctionIndex (d := 2) (N := 5) (by decide) 0).val
  shift K pivot (K.ringSub v (reconstruct K x)) x

theorem known_exact (v : R) (x : Five R) : reconstruct K (known K v x) = v := by
  unfold known
  rw [shift_sum,add_diff]

@[expose] def knownQ (tag k : Nat) (v : Nat) : Five (Fin Q1) :=
  known fpQ1RingModel (q1 v) (fun t => hashToFinQ1 (stream tag k t))

/-- Every mask has 61 bit shares and 61 authentication shares. The public expected
bit contributes its multiple of each key component, blinded by a zero sharing. -/
@[noinline, expose] def maskTable (k : Nat) : Cached MaskColumn :=
  let target := hashToFinQ1 (stream 4 k (correctionIndex (d := 2) (by decide) 1).val)
  let q := knownQ 5 k target.val
  let b := known lanes128 (BitVec.ofNat 128 target.val) fun t => hashToU128 (stream 6 k t)
  let macs := Array.ofFn (n := 61) fun j =>
    let raw := materialize (fun t => hashToU128 (stream 7 (61*k + j.val) t))
    known lanes128 0#128 raw.read
  materialize fun t =>
    let packed := b t
    let key := delta t
    let bits := Array.ofFn (n := 61) fun j =>
      AuthBit.mk (packed.getLsbD j.val)
        (macs[j.val]! t ^^^ (if target.val.testBit j.val then key else 0#128))
    ⟨q t,fun j => bits[j.val]'(by simp [bits,j.isLt])⟩

@[expose] def knownMask (k : Nat) : Five MaskColumn := (maskTable k).read

@[expose] def knownDa (k : Nat) : Five DaBitShare :=
  let b := (materialize fun t => hashToBool (stream 8 k t)).read
  let v := reconstruct gf2RingModel b
  let q := knownQ 9 k v.toNat
  let mac := known lanes128 0#128 fun t => hashToU128 (stream 10 k t)
  let m₀ := knownQ 11 k 0
  let m₁ := knownQ 12 k 0
  fun t => ⟨⟨b t,mac t ^^^ (if v then delta t else 0#128)⟩,(q t).val,
    addQ1 (m₀ t).val (if v then (α₀ t).val else 0),
    addQ1 (m₁ t).val (if v then (α₁ t).val else 0)⟩

/-- Multiplication by a binary share in GF(2^128) is lane-wise gating. -/
@[expose] def auth (k : Nat) (b : Five Bool) : Five AuthBit :=
  let gate : Five (BitVec 128) := fun t => if b t then BitVec.allOnes 128 else 0#128
  let mac := mulAndReshare lanes128 (by decide) delta gate
    (fun i t => hashToU128 (stream (20+i.val) k t))
  fun t => ⟨b t,mac t⟩

@[expose] def tripleTable (k : Nat) : Cached BeaverTripleShare :=
  let a := (materialize fun t => hashToBool (stream 13 k t)).read
  let b := (materialize fun t => hashToBool (stream 14 k t)).read
  let c := (materialize (mulAndReshare gf2RingModel (by decide) a b
    (fun i t => hashToBool (stream (15+i.val) k t)))).read
  let ma := auth (3*k) a
  let mb := auth (3*k+1) b
  let mc := auth (3*k+2) c
  materialize fun t => ⟨ma t,mb t,mc t⟩

@[expose] def triple (k : Nat) : Five BeaverTripleShare := (tripleTable k).read

@[noinline, expose] def batchTable (slot : Nat) : Cached (Column false 2 2) :=
  let gaps := Array.ofFn (n := GAP_COUNT) fun m => maskTable (131*slot + m.val)
  let terms := Array.ofFn (n := 4) fun m => maskTable (131*slot + GAP_COUNT + m.val)
  let da := Array.ofFn (n := GAP_COUNT) fun m => materialize (knownDa (GAP_COUNT*slot + m.val))
  let triples := Array.ofFn (n := 4) fun m => tripleTable (4*slot + m.val)
  materialize fun t => ⟨delta t,α₀ t,α₁ t,fun m => (gaps[m.val]'(by simp [gaps,m.isLt])).read t,
    fun m => (terms[m.val]'(by simp; exact m.isLt)).read t,fun m => (da[m.val]'(by simp [da,m.isLt])).read t,
    fun k => (triples[k.val]'(by simp [triples]; omega)).read t,
    fun k => (triples[k.val+2]'(by simp [triples]; omega)).read t⟩

@[expose] def batch (slot : Nat) : Five (Column false 2 2) := (batchTable slot).read

@[expose] def stock (p : ZeroLeakSeatPrep) : ZeroLeakSeatStock :=
  ⟨p.seat,false,2,2,#[⟨#[1,3,4],0,p⟩]⟩

@[expose] def roundTrip (p : ZeroLeakSeatPrep) : Bool :=
  ZeroLeakSeatStock.fromBytes? (stock p).toBytes == some (stock p)

/-- A finite signing log for the anti-framing witness and executable court tests.
A signature is a position in this public test log. -/
@[expose] def ctx : Context := ⟨7,11,2,4⟩
@[expose] def seed := mkPairSeed 0x31
@[expose] def opening := signedBytes ctx 0 seed
@[expose] def root := signedBytes ctx 3 (seedRoot ctx seed)
@[expose] def good := signedBytes ctx 1 (replay ctx seed)
@[expose] def bad := signedBytes ctx 1 (mkPairSeed 0x22)

@[expose] def record (i : Fin 5) (s : Nat) : Option ByteArray :=
  match s with
  | 0 => some root
  | 1 => some opening
  | 2 => some good
  | _ => if i = 2 then some bad else none

@[expose] def verify : VerifySig 5 Nat := fun i b s => decide (record i s = some b)

def signed (b : ByteArray) : Prop := b = root ∨ b = opening ∨ b = good

theorem honest_log_witness : UnforgeableSig verify 1 signed ∧ HonestLog signed := by
  constructor
  · intro b s h
    have eq : record 1 s = some b := of_decide_eq_true h
    match s with
    | 0 => exact .inl (Option.some.inj eq).symm
    | 1 => exact .inr (.inl (Option.some.inj eq).symm)
    | 2 => exact .inr (.inr (Option.some.inj eq).symm)
    | _ + 3 => contradiction
  · refine ⟨fun _ => seed,fun _ _ => ByteArray.empty,?_⟩
    rintro b (rfl|rfl|rfl)
    · exact ⟨ctx,3,rfl⟩
    · exact ⟨ctx,0,rfl⟩
    · exact ⟨ctx,1,rfl⟩

theorem record_extra_signature (i : Fin 5) (k : Nat) :
    record i (k+3) = some bad ↔ i = 2 := by
  simp [record]

@[expose] def courtCheck : Bool :=
  let mismatch := Evidence.mismatch seed (mkPairSeed 0x22) 0 1 3
  let pair := Evidence.equivocation 1 (replay ctx seed) (mkPairSeed 0x22) 2 3
  verifyDisputeClaim verify ⟨2,ctx,mismatch⟩ == some 2 &&
  verifyDisputeClaim verify ⟨2,ctx,pair⟩ == some 2 &&
  verifyDisputeClaim verify ⟨2,{ctx with slot := 12},pair⟩ == none &&
  verifyDisputeClaim verify ⟨1,ctx,pair⟩ == none &&
  verifyDisputeClaim verify ⟨1,ctx,mismatch⟩ == none &&
  verifyDisputeClaim verify ⟨1,ctx,.mismatch seed (replay ctx seed) 0 1 2⟩ == none

end Fixture


/-- Project exactly the live seats. The lookup is used only on the public roster. -/
@[expose] def livePreps (x : GeneralRss 2 5 (Column false n₁ n₂)) : Fin 5 → ZeroLeakSeatPrep :=
  let p₁ := projectPrep active 1 (view x 1)
  let p₃ := projectPrep active 3 (view x 3)
  let p₄ := projectPrep active 4 (view x 4)
  fun i => if i = 1 then p₁ else if i = 3 then p₃ else if i = 4 then p₄ else default

theorem livePreps_online (x : GeneralRss 2 5 (Column false n₁ n₂)) (i : Fin 5)
    (hi : i ∈ active.roster) : livePreps x i = projectPrep active i (view x i) := by
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

theorem livePreps_offline (x : GeneralRss 2 5 (Column false n₁ n₂)) (i : Fin 5)
    (hi : i ∉ active.roster) : livePreps x i = default := by
  simp [active] at hi
  simp [livePreps,hi]

theorem general48_matches_walrasian (x : GeneralRss 2 5 (Column false n₁ n₂)) :
    let p := livePreps x
    (∀ m : Fin GAP_COUNT,
      total fpQ1RingModel active.roster (fun i => maskAt (p i).gapMasks m.val) =
        reconstruct fpQ1RingModel (fun t => ((x t).gaps m).valueQ1)) ∧
    (∀ k : Fin 4,
      total fpQ1RingModel active.roster (fun i => maskAt (p i).termMasks k.val) =
        reconstruct fpQ1RingModel (fun t => ((x t).terminals k).valueQ1)) ∧
    clearProjected p = referenceFlowClearing demo48Orders demoLadder false ∧
    (clearProjected p).tick = walrasianClearingTick demo48Orders := by
  have masks := projected_prep_masks active x
  refine ⟨fun m => ?_,fun k => ?_,clearProjected_matches_walrasian (livePreps x)⟩
  · rw [← masks.1 m]
    exact total_congr _ fun i hi => by rw [livePreps_online x i hi]
  · rw [← masks.2 k]
    exact total_congr _ fun i hi => by rw [livePreps_online x i hi]

-- The explicit fixture index keeps the audit out of library initialization.
set_option compiler.extract_closed false in
@[noinline, expose] def dealerlessGeneralRssAuditCheck (slot : Nat := 0) : Bool :=
  let x := Fixture.batchTable slot
  let preps := Array.ofFn (livePreps x.read)
  let p := fun i : Fin 5 => preps[i.val]!
  let out := clearProjected p
  x.entries == 10 &&
    (p 1).isLead && !(p 3).isLead && !(p 4).isLead &&
    verifyTrioStockConsistency (p 1) (p 3) (p 4) &&
    active.roster.all (fun i => (p i).seat == i.val && Fixture.roundTrip (p i)) &&
    out.tick == 60 && out.matchedLots == 500 && out.candidates.length == 2 &&
    out == referenceFlowClearing demo48Orders demoLadder false && Fixture.courtCheck

end Aurora.Protocol.Markets.DealerlessGeneralRssClearing
end
