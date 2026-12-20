module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop
public import Aurora.Protocol.Custody.DarkCowClearing

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-! Two-tick clearing, following *Graph-free uniform-price clearing and conditional
auction locks*, Propositions 1–3. The venue freezes the grid and binds a unique
priority key per order at admission. No timestamp participates in tie breaking. -/

structure FlowOrder where
  order : DarkCowOrder
  maxRatePerSlot : Nat
  deriving DecidableEq, Repr

@[expose] def FlowOrder.cap (o : FlowOrder) (slots : Nat) :=
  min o.order.quantity (o.maxRatePerSlot * slots)

variable {n : Nat}

@[expose] def tickSupply (slots : Nat) (book : Fin n → FlowOrder) (t : Nat) :=
  ((List.finRange n).map fun i =>
    if (book i).order.isBuy = false ∧ (book i).order.limitPrice ≤ t
    then (book i).cap slots else 0).sum

@[expose] def tickDemand (slots : Nat) (book : Fin n → FlowOrder) (t : Nat) :=
  ((List.finRange n).map fun i =>
    if (book i).order.isBuy = true ∧ t ≤ (book i).order.limitPrice
    then (book i).cap slots else 0).sum

@[expose] def volumeAtTick (slots : Nat) (book : Fin n → FlowOrder) (t : Nat) :=
  min (tickSupply slots book t) (tickDemand slots book t)

/-- Specification and small-book oracle only. The verifier reads a bounded
number of points of the curves, even on a grid of 2^64 ticks. -/
@[expose] def scanTwoTick (slots grid : Nat) (book : Fin n → FlowOrder) : TwoTickCert :=
  (List.range grid).foldl (fun c t =>
    let s := tickSupply slots book t
    let b := tickDemand slots book t
    let next := tickDemand slots book (t+1)
    let v := min s b
    ⟨if c.volume < v then t else c.priceTick,
     if c.refTick = grid ∧ next ≤ s then t else c.refTick, max c.volume v, grid⟩)
    ⟨grid, grid, 0, grid⟩

/-- Check the two adjacent inequalities at the first crossing, and the
earliest volume maximizer. At zero volume only the sentinel is legal. -/
@[expose] def verifyTickKkt (slots grid : Nat) (book : Fin n → FlowOrder) (c : TwoTickCert) :=
  let d := c.refTick
  let p := c.priceTick
  let v := c.volume
  let s := tickSupply slots book
  let b := tickDemand slots book
  decide (c.gridSize = grid ∧ d < grid ∧
    (d = 0 ∨ s (d-1) < b d) ∧ b (d+1) ≤ s d ∧ min (s d) (b d) = v ∧
    (v = 0 → p = grid) ∧
    (0 < v → p < grid ∧ min (s p) (b p) = v ∧ (p = 0 ∨ s (p-1) < v)))

private theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat) (le : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (le x) ih

private theorem supply_mono (slots : Nat) (book : Fin n → FlowOrder) {i j : Nat} (h : i ≤ j) :
    tickSupply slots book i ≤ tickSupply slots book j := by
  apply sum_mono
  intro x
  split
  · next guard => rw [ite_eq_left ⟨guard.1,Nat.le_trans guard.2 h⟩]; exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem demand_anti (slots : Nat) (book : Fin n → FlowOrder) {i j : Nat} (h : i ≤ j) :
    tickDemand slots book j ≤ tickDemand slots book i := by
  apply sum_mono
  intro x
  split
  · next guard => rw [ite_eq_left ⟨guard.1,Nat.le_trans h guard.2⟩]; exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem demand_end (slots grid : Nat) (book : Fin n → FlowOrder)
    (valid : ∀ i, (book i).order.limitPrice < grid) :
    tickDemand slots book grid = 0 := by
  unfold tickDemand
  induction List.finRange n with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons, ite_eq_right (fun h => Nat.not_le_of_gt (valid i) h.2),
      Nat.zero_add, ih]

private theorem earliestPeak (grid : Nat) (v : Nat → Nat) (step : TwoTickCert → Nat → TwoTickCert)
    (sv : ∀ c t, (step c t).volume = max c.volume (v t))
    (sp : ∀ c t, (step c t).priceTick = if c.volume < v t then t else c.priceTick)
    (k : Nat) :
    let r := (List.range k).foldl step ⟨grid, grid, 0, grid⟩
    (∀ t < k, v t ≤ r.volume) ∧ (r.volume = 0 → r.priceTick = grid) ∧
    (0 < r.volume → r.priceTick < k ∧ v r.priceTick = r.volume ∧
      ∀ t < r.priceTick, v t < r.volume) := by
  induction k with
  | zero =>
    exact ⟨fun t h => False.elim (Nat.not_lt_zero t h), fun _ => rfl,
      fun h => False.elim (Nat.not_lt_zero 0 h)⟩
  | succ k ih =>
    let c := (List.range k).foldl step ⟨grid, grid, 0, grid⟩
    dsimp only at ih
    rw [List.range_succ, List.foldl_append]
    change (∀ t < k+1, v t ≤ (step c k).volume) ∧
      ((step c k).volume = 0 → (step c k).priceTick = grid) ∧
      (0 < (step c k).volume → (step c k).priceTick < k+1 ∧
        v (step c k).priceTick = (step c k).volume ∧
        ∀ t < (step c k).priceTick, v t < (step c k).volume)
    rw [sv, sp]
    constructor
    · intro t ht
      cases Nat.lt_succ_iff_lt_or_eq.mp ht with
      | inl h => exact Nat.le_trans (ih.1 t h) (Nat.le_max_left _ _)
      | inr h => rw [h]; exact Nat.le_max_right _ _
    cases Nat.lt_or_ge c.volume (v k) with
    | inl h =>
      rw [ite_eq_left h, Nat.max_eq_right (Nat.le_of_lt h)]
      exact ⟨fun hz => False.elim (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) hz),
        fun _ => ⟨Nat.lt_succ_self _, rfl, fun t ht => Nat.lt_of_le_of_lt (ih.1 t ht) h⟩⟩
    | inr h =>
      rw [ite_eq_right (Nat.not_lt_of_ge h), Nat.max_eq_left h]
      exact ⟨ih.2.1, fun hp => ⟨Nat.lt_succ_of_lt (ih.2.2 hp).1, (ih.2.2 hp).2⟩⟩

private theorem scan_peak (slots grid : Nat) (book : Fin n → FlowOrder) :
    let c := scanTwoTick slots grid book
    (∀ t < grid, volumeAtTick slots book t ≤ c.volume) ∧ (c.volume = 0 → c.priceTick = grid) ∧
    (0 < c.volume → c.priceTick < grid ∧ volumeAtTick slots book c.priceTick = c.volume ∧
      ∀ t < c.priceTick, volumeAtTick slots book t < c.volume) := by
  unfold scanTwoTick
  apply earliestPeak
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

private theorem cross_scan (grid : Nat) (P : Nat → Prop) [DecidablePred P]
    (step : TwoTickCert → Nat → TwoTickCert)
    (spec : ∀ c t, (step c t).refTick = if c.refTick = grid ∧ P t then t else c.refTick)
    (size : ∀ c t, (step c t).gridSize = grid)
    (k : Nat) (h : k ≤ grid) :
    let c := (List.range k).foldl step ⟨grid,grid,0,grid⟩
    c.gridSize = grid ∧ ((c.refTick = grid ∧ ∀ i < k, ¬ P i) ∨
      (c.refTick < k ∧ P c.refTick ∧ ∀ i < c.refTick, ¬ P i)) := by
  induction k with
  | zero => exact ⟨rfl,.inl ⟨rfl,fun i lt => (Nat.not_lt_zero i lt).elim⟩⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    let c := (List.range k).foldl step ⟨grid,grid,0,grid⟩
    change (step c k).gridSize = grid ∧ _
    refine ⟨size _ _, ?_⟩
    simp only [List.foldl_cons,List.foldl_nil,spec]
    rcases (ih (Nat.le_of_lt h)).2 with ⟨none,neg⟩ | ⟨lt,yes,neg⟩
    · rw [none]
      if yes : P k then
        rw [ite_eq_left ⟨rfl,yes⟩]
        exact .inr ⟨Nat.lt_succ_self _,yes,neg⟩
      else
        rw [ite_eq_right (fun t => yes t.2)]
        refine .inl ⟨rfl,fun i ilt => ?_⟩
        exact (Nat.lt_succ_iff_lt_or_eq.mp ilt).elim (neg i) (fun e => e.symm ▸ yes)
    · rw [ite_eq_right (fun t => Nat.ne_of_lt (Nat.lt_trans lt h) t.1)]
      exact .inr ⟨Nat.lt_succ_of_lt lt,yes,neg⟩

private theorem scan_cross (slots grid : Nat) (book : Fin n → FlowOrder)
    (pos : 0 < grid) (valid : ∀ i, (book i).order.limitPrice < grid) :
    let c := scanTwoTick slots grid book
    c.gridSize = grid ∧ c.refTick < grid ∧
      tickDemand slots book (c.refTick+1) ≤ tickSupply slots book c.refTick ∧
      ∀ i < c.refTick, tickSupply slots book i < tickDemand slots book (i+1) := by
  let s := tickSupply slots book
  let b := tickDemand slots book
  let step := fun (c : TwoTickCert) t =>
    let v := min (s t) (b t)
    (⟨if c.volume < v then t else c.priceTick,
     if c.refTick = grid ∧ b (t+1) ≤ s t then t else c.refTick, max c.volume v, grid⟩ : TwoTickCert)
  obtain ⟨size,h⟩ := cross_scan grid (fun t => b (t+1) ≤ s t) step (fun _ _ => rfl)
    (fun _ _ => rfl) grid (Nat.le_refl _)
  refine ⟨size,?_⟩
  rcases h with ⟨_,miss⟩ | ⟨lt,yes,neg⟩
  · have z : b (grid - 1 + 1) = 0 := by
      rw [Nat.sub_add_cancel pos]; exact demand_end slots grid book valid
    exact (miss _ (Nat.sub_one_lt (Nat.ne_of_gt pos)) (Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _))).elim
  · exact ⟨lt,yes,fun i ilt => Nat.lt_of_not_ge (neg i ilt)⟩

private theorem cross_peak (slots : Nat) (book : Fin n → FlowOrder) (d : Nat)
    (left : d = 0 ∨ tickSupply slots book (d-1) < tickDemand slots book d)
    (right : tickDemand slots book (d+1) ≤ tickSupply slots book d) (i : Nat) :
    volumeAtTick slots book i ≤ volumeAtTick slots book d := by
  let s := tickSupply slots book
  let b := tickDemand slots book
  rcases Nat.lt_trichotomy i d with lt | eq | gt
  · have lt' : i ≤ d-1 := Nat.le_sub_one_of_lt lt
    have prev := left.resolve_left (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (supply_mono slots book (Nat.le_of_lt lt)),
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (supply_mono slots book lt') (Nat.le_of_lt prev))⟩
  · exact eq ▸ Nat.le_refl _
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (demand_anti slots book gt) right),
      Nat.le_trans (Nat.min_le_right _ _) (demand_anti slots book (Nat.le_of_lt gt))⟩

private theorem earlier_low (slots : Nat) (book : Fin n → FlowOrder) {p v : Nat}
    (eq : volumeAtTick slots book p = v)
    (low : ∀ t < p, volumeAtTick slots book t < v) :
    p = 0 ∨ tickSupply slots book (p-1) < v := by
  rcases Nat.eq_zero_or_pos p with z | pos
  · exact .inl z
  · right
    apply Nat.lt_of_not_ge
    intro bad
    have lt := Nat.sub_one_lt (Nat.ne_of_gt pos)
    exact Nat.not_le_of_gt (low _ lt) (Nat.le_min.mpr ⟨bad,
      Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_trans (Nat.min_le_right _ _)
        (demand_anti slots book (Nat.le_of_lt lt)))⟩)

private theorem low_unique (slots : Nat) (book : Fin n → FlowOrder) {p v q : Nat}
    (low : p = 0 ∨ tickSupply slots book (p-1) < v)
    (eq : volumeAtTick slots book q = v) : p ≤ q := by
  apply Nat.le_of_not_lt
  intro lt
  have prev := low.resolve_left (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  exact Nat.not_le_of_gt prev (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_trans
    (Nat.min_le_left _ _) (supply_mono slots book (Nat.le_sub_one_of_lt lt))))

private theorem cross_unique (slots : Nat) (book : Fin n → FlowOrder) {p q : Nat}
    (left : p = 0 ∨ tickSupply slots book (p-1) < tickDemand slots book p)
    (right : tickDemand slots book (q+1) ≤ tickSupply slots book q) : p ≤ q := by
  apply Nat.le_of_not_lt
  intro lt
  have prev := left.resolve_left (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  exact Nat.not_le_of_gt prev (Nat.le_trans (demand_anti slots book lt)
    (Nat.le_trans right (supply_mono slots book (Nat.le_sub_one_of_lt lt))))

private theorem scan_kkt (slots grid : Nat) (book : Fin n → FlowOrder)
    (pos : 0 < grid) (valid : ∀ i, (book i).order.limitPrice < grid) :
    verifyTickKkt slots grid book (scanTwoTick slots grid book) = true := by
  let c := scanTwoTick slots grid book
  obtain ⟨size,lt,right,early⟩ := scan_cross slots grid book pos valid
  obtain ⟨bound,sentinel,first⟩ := scan_peak slots grid book
  have left : c.refTick = 0 ∨ tickSupply slots book (c.refTick-1) < tickDemand slots book c.refTick := by
    rcases Nat.eq_zero_or_pos c.refTick with z | nz
    · exact .inl z
    · have prev := early _ (Nat.sub_one_lt (Nat.ne_of_gt nz))
      rw [Nat.sub_add_cancel nz] at prev
      exact .inr prev
  apply decide_eq_true
  refine ⟨size,lt,left,right,Nat.le_antisymm (bound _ lt) ?_,sentinel,fun h =>
    ⟨(first h).1,(first h).2.1,earlier_low slots book (first h).2.1 (first h).2.2⟩⟩
  rcases Nat.eq_zero_or_pos c.volume with z | nz
  · exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
  · exact Nat.le_trans (Nat.le_of_eq (first nz).2.1.symm)
      (cross_peak slots book c.refTick left right _)

private theorem kkt_unique (slots grid : Nat) (book : Fin n → FlowOrder)
    (a b : TwoTickCert)
    (ha : verifyTickKkt slots grid book a = true) (hb : verifyTickKkt slots grid book b = true) :
    a = b := by
  obtain ⟨ag,_,al,ar,av,az,ap⟩ := of_decide_eq_true ha
  obtain ⟨bg,_,bl,br,bv,bz,bp⟩ := of_decide_eq_true hb
  have d := Nat.le_antisymm (cross_unique slots book al br) (cross_unique slots book bl ar)
  rw [d] at av
  have v := av.symm.trans bv
  have p : a.priceTick = b.priceTick := by
    rcases Nat.eq_zero_or_pos a.volume with z | nz
    · exact (az z).trans (bz (v.symm.trans z)).symm
    · obtain ⟨_,ax,ay⟩ := ap nz
      obtain ⟨_,bx,by'⟩ := bp (Nat.lt_of_lt_of_eq nz v)
      exact Nat.le_antisymm (low_unique slots book ay (bx.trans v.symm))
        (low_unique slots book by' (ax.trans v))
  have g := ag.trans bg.symm
  cases a; cases b
  simp only [TwoTickCert.mk.injEq]
  exact ⟨p,d,v,g⟩

/-- On every well-formed ordered book the four local comparisons and the
two volume equalities accept exactly the full scan's canonical triple. -/
theorem verifyTickKkt_iff_scan (slots grid : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (pos : 0 < grid) (valid : ∀ i, (book i).order.limitPrice < grid) :
    verifyTickKkt slots grid book c = true ↔ c = scanTwoTick slots grid book := by
  have h := scan_kkt slots grid book pos valid
  exact ⟨fun a => kkt_unique slots grid book c _ a h, fun e => e.symm ▸ h⟩

section Clearing

@[expose] def tickMargin (d : Nat) (o : FlowOrder) : Int :=
  let gap := (o.order.limitPrice : Int) - d
  if o.order.isBuy then gap else -gap

@[expose] def strictCap (slots d : Nat) (buy : Bool) (o : FlowOrder) :=
  if o.order.isBuy = buy ∧ 0 < tickMargin d o then o.cap slots else 0

@[expose] def marginalCap (slots d : Nat) (buy : Bool) (o : FlowOrder) :=
  if o.order.isBuy = buy ∧ o.order.limitPrice = d then o.cap slots else 0

@[expose] def marginalBefore (slots d : Nat) (buy : Bool) (book : Fin n → FlowOrder)
    (xs : List (Fin n)) (i : Fin n) :=
  (xs.map fun j => if (book j).order.orderId.toNat < (book i).order.orderId.toNat
    then marginalCap slots d buy (book j) else 0).sum

@[expose] def strictBefore (slots d : Nat) (buy : Bool) (book : Fin n → FlowOrder) :=
  ((List.finRange n).map fun j => strictCap slots d buy (book j)).sum

@[expose] def fillAfter (slots : Nat) (c : TwoTickCert) (o : FlowOrder) (ahead : Nat) :=
  if 0 < tickMargin c.refTick o then o.cap slots
  else if tickMargin c.refTick o < 0 then 0
  else min (o.cap slots) (c.volume - ahead)

/-- Specification of a single fill. The batch verifier instead threads the
two prefix sums through one radix-ordered pass, including marginal ties. -/
@[expose] def priorityFill (slots : Nat) (book : Fin n → FlowOrder) (c : TwoTickCert)
    (i : Fin n) : Nat :=
  fillAfter slots c (book i)
    (strictBefore slots c.refTick (book i).order.isBuy book +
      marginalBefore slots c.refTick (book i).order.isBuy book (List.finRange n) i)

@[expose] def priorityRows (slots : Nat) (book : Fin n → FlowOrder) (c : TwoTickCert)
    (fills : Fin n → Nat) : List (Fin n) → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | i :: xs, lo, bids, asks =>
    let o := book i
    let id := o.order.orderId.toNat
    decide (lo ≤ id ∧ fills i = fillAfter slots c o (if o.order.isBuy then bids else asks)) &&
      priorityRows slots book c fills xs (id+1)
        (bids + marginalCap slots c.refTick true o) (asks + marginalCap slots c.refTick false o)

@[expose] def checkPriority (slots : Nat) (book : Fin n → FlowOrder) (c : TwoTickCert)
    (fills : Fin n → Nat) :=
  priorityRows slots book c fills
    (sortById (fun i => (book i).order.orderId) 64 0 (List.finRange n)) 0
    (strictBefore slots c.refTick true book) (strictBefore slots c.refTick false book)

private theorem marginal_none (slots d : Nat) (buy : Bool) (book : Fin n → FlowOrder)
    (xs : List (Fin n)) (i : Fin n)
    (h : ∀ j ∈ xs, (book i).order.orderId.toNat ≤ (book j).order.orderId.toNat) :
    marginalBefore slots d buy book xs i = 0 := by
  unfold marginalBefore
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons, ite_eq_right (Nat.not_lt_of_ge (h j List.mem_cons_self)),
      Nat.zero_add, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem priorityRows_sound (slots : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (fills : Fin n → Nat) (xs : List (Fin n)) (lo bids asks : Nat)
    (ok : priorityRows slots book c fills xs lo bids asks = true) :
    let id := fun i => (book i).order.orderId
    (∀ j ∈ xs, lo ≤ (id j).toNat) ∧ (xs.map id).Nodup ∧
    ∀ i ∈ xs, fills i = fillAfter slots c (book i)
      ((if (book i).order.isBuy then bids else asks) +
        marginalBefore slots c.refTick (book i).order.isBuy book xs i) := by
  induction xs generalizing lo bids asks with
  | nil => exact ⟨fun j h => (List.not_mem_nil h).elim, .nil, fun i h => (List.not_mem_nil h).elim⟩
  | cons j xs ih =>
    simp only [priorityRows, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨bound,nd,values⟩ := ih _ _ _ ok.2
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ok.1.1
      · exact Nat.le_trans ok.1.1 (Nat.le_of_lt (bound i m))
    · intro mem
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
      exact Nat.ne_of_lt (bound i hi) (congrArg UInt64.toNat eq.symm)
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · rw [marginal_none, Nat.add_zero]
        · exact ok.1.2
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (bound _ hk)
      · rw [values i m]
        unfold marginalBefore
        rw [List.map_cons, List.sum_cons, ite_eq_left (show (book j).order.orderId.toNat <
          (book i).order.orderId.toNat from bound _ m), ← Nat.add_assoc]
        cases (book i).order.isBuy <;> rfl

private theorem checkPriority_sound (slots : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (fills : Fin n → Nat)
    (ok : checkPriority slots book c fills = true) :
    ((List.finRange n).map fun i => (book i).order.orderId).Nodup ∧
    ∀ i, fills i = priorityFill slots book c i := by
  let key := fun i => (book i).order.orderId
  have perm := (sortById_spec key 64 0 (List.finRange n)
    (fun i _ => ⟨Nat.zero_le _, (key i).toNat_lt⟩)).1
  obtain ⟨_,nd,values⟩ := priorityRows_sound slots book c fills _ _ _ _ ok
  refine ⟨(perm.map key).nodup_iff.mp nd,fun i => ?_⟩
  rw [values i (perm.symm.subset (List.mem_finRange i))]
  unfold priorityFill marginalBefore
  rw [(perm.map (fun j => if (book j).order.orderId.toNat < (book i).order.orderId.toNat
     then marginalCap slots c.refTick (book i).order.isBuy (book j) else 0)).sum_nat]
  cases (book i).order.isBuy <;> rfl


private theorem priorityRows_complete (slots : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (fills : Fin n → Nat) (xs : List (Fin n)) (lo bids asks : Nat)
    (ordered : xs.Pairwise (fun a b => (book a).order.orderId.toNat < (book b).order.orderId.toNat))
    (bound : ∀ j ∈ xs, lo ≤ (book j).order.orderId.toNat)
    (values : ∀ i ∈ xs, fills i = fillAfter slots c (book i)
      ((if (book i).order.isBuy then bids else asks) +
        marginalBefore slots c.refTick (book i).order.isBuy book xs i)) :
    priorityRows slots book c fills xs lo bids asks = true := by
  induction xs generalizing lo bids asks with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    rw [priorityRows, Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨bound j List.mem_cons_self, ?_⟩,ih _ _ _ rest first ?_⟩
    · have eq := values j List.mem_cons_self
      have h : ∀ x ∈ j :: xs, (book j).order.orderId.toNat ≤ (book x).order.orderId.toNat := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (first _ hx)
      rw [marginal_none _ _ _ _ _ _ h, Nat.add_zero] at eq
      exact eq
    · intro i m
      have eq := values i (List.mem_cons_of_mem _ m)
      unfold marginalBefore at eq
      rw [List.map_cons, List.sum_cons, ite_eq_left (first _ m), ← Nat.add_assoc] at eq
      unfold marginalBefore
      rw [eq]
      cases (book i).order.isBuy <;> rfl

private theorem checkPriority_complete (slots : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (fills : Fin n → Nat)
    (unique : ((List.finRange n).map fun i => (book i).order.orderId).Nodup)
    (allocated : ∀ i, fills i = priorityFill slots book c i) :
    checkPriority slots book c fills = true := by
  let key := fun i => (book i).order.orderId
  obtain ⟨perm,sorted⟩ := sortById_spec key 64 0 (List.finRange n)
    (fun i _ => ⟨Nat.zero_le _, (key i).toNat_lt⟩)
  have diff : (sortById key 64 0 (List.finRange n)).Pairwise (fun a b => key a ≠ key b) :=
    List.pairwise_map.mp ((perm.map key).nodup_iff.mpr unique)
  have strict := (sorted.and diff).imp
    (fun h => Nat.lt_of_le_of_ne h.1 (fun e => h.2 (UInt64.toNat_inj.mp e)))
  apply priorityRows_complete _ _ _ _ _ _ _ _ strict (fun _ _ => Nat.zero_le _)
  intro i _
  rw [allocated i]
  unfold priorityFill marginalBefore
  rw [(perm.map (fun j => if (book j).order.orderId.toNat < (book i).order.orderId.toNat
     then marginalCap slots c.refTick (book i).order.isBuy (book j) else 0)).sum_nat]
  cases (book i).order.isBuy <;> rfl

@[expose] def goodFlow (o : FlowOrder) (f : Nat) : Int :=
  if o.order.isBuy then (f : Int) else -(f : Int)

@[expose] def quoteFlow (c : TwoTickCert) (o : FlowOrder) (f : Nat) : Int :=
  -(c.priceTick : Int) * goodFlow o f

@[expose] def reserveFlow (o : FlowOrder) : Nat × Nat :=
  if o.order.isBuy then (0, o.order.quantity * o.order.limitPrice)
  else (o.order.quantity, 0)

@[expose] def issueFlow (c : TwoTickCert) (o : FlowOrder) (f : Nat) : Nat × Nat :=
  if o.order.isBuy then (f, o.order.quantity * o.order.limitPrice - f * c.priceTick)
  else (o.order.quantity - f, f * c.priceTick)

/-- Bounded passes over the book. All conjuncts involving fills are computed
in slot order except priority, which uses the 64-bit sealed-key radix order.
No list or loop has a bound supplied by the tick grid. -/
@[expose] def checkTwoTickClearing (slots grid : Nat) (book : Fin n → FlowOrder)
    (c : TwoTickCert) (fills : Fin n → Nat) : Bool :=
  verifyTickKkt slots grid book c && decide (checkPriority slots book c fills = true ∧
      ((List.finRange n).map fun i => if (book i).order.isBuy then fills i else 0).sum = c.volume ∧
      ((List.finRange n).map fun i => goodFlow (book i) (fills i)).sum = 0 ∧
      ∀ i, (book i).order.limitPrice < grid ∧
        (0 < fills i → c.priceTick < grid ∧
          if (book i).order.isBuy then c.priceTick ≤ (book i).order.limitPrice
          else (book i).order.limitPrice ≤ c.priceTick))

theorem checkTwoTickClearing.facts {slots grid : Nat} {book : Fin n → FlowOrder}
    {c : TwoTickCert} {fills : Fin n → Nat}
    (ok : checkTwoTickClearing slots grid book c fills = true) :
    0 < grid ∧ c = scanTwoTick slots grid book ∧
    ((List.finRange n).map fun i => (book i).order.orderId).Nodup ∧
    ((List.finRange n).map fun i => if (book i).order.isBuy then fills i else 0).sum = c.volume ∧
    ((List.finRange n).map fun i => goodFlow (book i) (fills i)).sum = 0 ∧
    ∀ i, fills i = priorityFill slots book c i ∧ (book i).order.limitPrice < grid ∧
      (0 < fills i → c.priceTick < grid ∧
        if (book i).order.isBuy then c.priceTick ≤ (book i).order.limitPrice
        else (book i).order.limitPrice ≤ c.priceTick) := by
  simp only [checkTwoTickClearing,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨kkt,priority,volume,balanced,legal⟩ := ok
  obtain ⟨nodup,allocated⟩ := checkPriority_sound _ _ _ _ priority
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true kkt).2.1
  have canon := (verifyTickKkt_iff_scan slots grid book c pos (fun i => (legal i).1)).mp kkt
  exact ⟨pos,canon,nodup,volume,balanced,fun i => ⟨allocated i,legal i⟩⟩

/-- Exact refinement of the original full-grid and per-row specification.
This direction also rules out a fast checker that rejects legal allocations. -/
theorem checkTwoTickClearing.iff_scan {slots grid : Nat} {book : Fin n → FlowOrder}
    {c : TwoTickCert} {fills : Fin n → Nat} :
    checkTwoTickClearing slots grid book c fills = true ↔
    0 < grid ∧ c = scanTwoTick slots grid book ∧
    ((List.finRange n).map fun i => (book i).order.orderId).Nodup ∧
    ((List.finRange n).map fun i => if (book i).order.isBuy then fills i else 0).sum = c.volume ∧
    ((List.finRange n).map fun i => goodFlow (book i) (fills i)).sum = 0 ∧
    ∀ i, fills i = priorityFill slots book c i ∧ (book i).order.limitPrice < grid ∧
      (0 < fills i → c.priceTick < grid ∧
        if (book i).order.isBuy then c.priceTick ≤ (book i).order.limitPrice
        else (book i).order.limitPrice ≤ c.priceTick) := by
  refine ⟨checkTwoTickClearing.facts, ?_⟩
  rintro ⟨pos,canon,unique,vol,bal,legal⟩
  exact Bool.and_eq_true_iff.mpr ⟨(verifyTickKkt_iff_scan slots grid book c pos
    (fun i => (legal i).2.1)).mpr canon, decide_eq_true
      ⟨checkPriority_complete _ _ _ _ unique (fun i => (legal i).1),vol,bal,fun i => (legal i).2⟩⟩

variable {slots grid : Nat} {book : Fin n → FlowOrder} {c c' : TwoTickCert}
  {fills fills' : Fin n → Nat}

theorem twoTick_unique_fills (ok : checkTwoTickClearing slots grid book c fills = true)
    (ok' : checkTwoTickClearing slots grid book c' fills' = true) :
    c = c' ∧ fills = fills' := by
  have a := checkTwoTickClearing.facts ok
  have b := checkTwoTickClearing.facts ok'
  have he := a.2.1.trans b.2.1.symm
  refine ⟨he, funext fun i => ?_⟩
  rw [(a.2.2.2.2.2 i).1, (b.2.2.2.2.2 i).1, he]

theorem twoTick_rate (ok : checkTwoTickClearing slots grid book c fills = true) (i : Fin n) :
    fills i ≤ min (book i).order.quantity ((book i).maxRatePerSlot * slots) := by
  rw [((checkTwoTickClearing.facts ok).2.2.2.2.2 i).1]
  unfold priorityFill fillAfter
  split
  · exact Nat.le_refl _
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

private theorem flowSum_scale (k : Int) (f : Fin n → Int) (is : List (Fin n)) :
    (is.map fun i => k * f i).sum = k * (is.map f).sum := by
  induction is with
  | nil => exact (Int.mul_zero _).symm
  | cons i is ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.mul_add]

private theorem flowSum_add (f g : Fin n → Int) (is : List (Fin n)) :
    (is.map fun i => f i + g i).sum = (is.map f).sum + (is.map g).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.add_assoc, Int.add_left_comm (g i), ← Int.add_assoc]

theorem twoTick_conserves (ok : checkTwoTickClearing slots grid book c fills = true) :
    ((List.finRange n).map fun i => goodFlow (book i) (fills i)).sum = 0 ∧
    ((List.finRange n).map fun i => quoteFlow c (book i) (fills i)).sum = 0 := by
  have h := (checkTwoTickClearing.facts ok).2.2.2.2.1
  refine ⟨h, ?_⟩
  unfold quoteFlow
  rw [flowSum_scale, h, Int.mul_zero]

@[expose] def reportedSurplus (orders : Fin n → FlowOrder) (x : Fin n → Nat) : Int :=
  ((List.finRange n).map fun i =>
    ((orders i).order.limitPrice : Int) * goodFlow (orders i) (x i)).sum

/-- Common-denominator representation of every nonnegative rational vector on this
finite book. Competitors have no price, priority, integrality or fixed-volume rule. -/
def RationalCompetitor (elapsed : Nat) (orders : Fin n → FlowOrder)
    (den : Nat) (x : Fin n → Nat) : Prop :=
  0 < den ∧ (∀ i, x i ≤ den * (orders i).cap elapsed) ∧
  ((List.finRange n).map fun i => goodFlow (orders i) (x i)).sum = 0

private theorem shiftedSurplus (d : Nat) (x : Fin n → Nat)
    (net : ((List.finRange n).map fun i => goodFlow (book i) (x i)).sum = 0) :
    reportedSurplus book x =
      ((List.finRange n).map fun i => tickMargin d (book i) * (x i : Int)).sum := by
  have shift (i : Fin n) :
      ((book i).order.limitPrice : Int) * goodFlow (book i) (x i) =
      tickMargin d (book i) * (x i : Int) + (d : Int) * goodFlow (book i) (x i) := by
    cases h : (book i).order.isBuy <;>
      simp only [tickMargin, goodFlow, h, Bool.false_eq_true, ↓reduceIte, Int.mul_neg,
        Int.neg_mul, ← Int.neg_add, Int.sub_mul, Int.sub_add_cancel]
  unfold reportedSurplus
  simp only [shift]
  rw [flowSum_add, flowSum_scale (d : Int), net, Int.mul_zero, Int.add_zero]

private theorem flowSum_le (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) (is : List (Fin n)) :
    (is.map f).sum ≤ (is.map g).sum := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih => exact Int.add_le_add (h i) ih

/-- Subtract the same dual price times net flow on each side. Each strict
positive margin takes its cap and each strict negative margin takes zero. -/
theorem twoTick_maximal_surplus (ok : checkTwoTickClearing slots grid book c fills = true) :
    ∀ den x, RationalCompetitor slots book den x →
      reportedSurplus book x ≤ (den : Int) * reportedSurplus book fills := by
  intro den x hx
  rw [shiftedSurplus c.refTick x hx.2.2, shiftedSurplus c.refTick fills (twoTick_conserves ok).1,
    ← flowSum_scale]
  apply flowSum_le
  intro i
  have hf := ((checkTwoTickClearing.facts ok).2.2.2.2.2 i).1
  rw [Int.mul_left_comm (den : Int), hf]
  unfold priorityFill fillAfter
  rcases Int.lt_trichotomy 0 (tickMargin c.refTick (book i)) with h | h | h
  · rw [ite_eq_left h]
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hx.2.1 i)) (Int.le_of_lt h)
  · rw [← h, Int.zero_mul, Int.zero_mul]
    exact Int.le_refl _
  · rw [ite_eq_right (Int.lt_asymm h), ite_eq_left h, Int.ofNat_zero, Int.mul_zero, Int.mul_zero]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h) (Int.natCast_nonneg _)

/-- In particular, buyer change and seller residuals in natural units
never underflow. The quote payment is exactly the uniform tick times fill. -/
theorem twoTick_issue (ok : checkTwoTickClearing slots grid book c fills = true) (i : Fin n) :
    ((issueFlow c (book i) (fills i)).1 : Int) =
      ((reserveFlow (book i)).1 : Int) + goodFlow (book i) (fills i) ∧
    ((issueFlow c (book i) (fills i)).2 : Int) =
      ((reserveFlow (book i)).2 : Int) + quoteFlow c (book i) (fills i) := by
  have cap := Nat.le_trans (twoTick_rate ok i) (Nat.min_le_left _ _)
  cases h : (book i).order.isBuy
  · simp only [issueFlow, reserveFlow, goodFlow, quoteFlow, h, Bool.false_eq_true, ↓reduceIte,
      Int.ofNat_sub cap, Int.ofNat_zero, Int.zero_add, Int.neg_mul_neg, Int.ofNat_mul_ofNat,
      Nat.mul_comm c.priceTick, Int.sub_eq_add_neg]
    exact ⟨True.intro, True.intro⟩
  · have paid : fills i * c.priceTick ≤ (book i).order.quantity * (book i).order.limitPrice := by
      cases Nat.eq_zero_or_pos (fills i) with
      | inl hz => rw [hz, Nat.zero_mul]; exact Nat.zero_le _
      | inr hp =>
        have limit := (((checkTwoTickClearing.facts ok).2.2.2.2.2 i).2.2 hp).2
        rw [h, ite_eq_left rfl] at limit
        exact Nat.mul_le_mul cap limit
    simp only [issueFlow, reserveFlow, goodFlow, quoteFlow, h, ↓reduceIte, Int.ofNat_sub paid,
      Int.ofNat_zero, Int.zero_add, Int.neg_mul, Int.ofNat_mul_ofNat, Nat.mul_comm c.priceTick,
      Int.sub_eq_add_neg]
    exact ⟨True.intro, True.intro⟩

/-- Exact equality of total receipts and funded holdings in each asset. -/
theorem twoTick_funded (ok : checkTwoTickClearing slots grid book c fills = true) :
    ((List.finRange n).map fun i => ((issueFlow c (book i) (fills i)).1 : Int)).sum =
      ((List.finRange n).map fun i => ((reserveFlow (book i)).1 : Int)).sum ∧
    ((List.finRange n).map fun i => ((issueFlow c (book i) (fills i)).2 : Int)).sum =
      ((List.finRange n).map fun i => ((reserveFlow (book i)).2 : Int)).sum := by
  obtain ⟨g,q⟩ := twoTick_conserves ok
  constructor
  · simp only [fun i => (twoTick_issue ok i).1, flowSum_add, g, Int.add_zero]
  · simp only [fun i => (twoTick_issue ok i).2, flowSum_add, q, Int.add_zero]

end Clearing

/-- Earlier list position loses to the smaller frozen key on a rationed bid.
Both bids beat the price, so price-only slackness rejects this correct fill. -/
@[expose] def twoTickTieBook (i : Fin 3) : FlowOrder :=
  if i.val = 0 then ⟨⟨2, 1, false, 0, 0⟩, 1⟩
  else if i.val = 1 then ⟨⟨5, 2, true, 2, 0⟩, 1⟩
  else ⟨⟨5, 1, true, 1, 0⟩, 1⟩

theorem twoTick_tie_accepted :
    checkTwoTickClearing 1 6 twoTickTieBook ⟨2, 5, 1, 6⟩
      (fun i => if i.val = 1 then 0 else 1) = true := by
  unfold checkTwoTickClearing
  exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true ⟨rfl, by decide⟩⟩

theorem twoTick_rational_witness :
    RationalCompetitor 1 twoTickTieBook 2 (fun i => if i.val = 0 then 2 else 1) := by
  unfold RationalCompetitor
  decide

/-- The scan rules out a solver choosing a higher price among equal peaks. -/
theorem twoTick_lowest_maximizer {n slots grid : Nat} {book : Fin n → FlowOrder}
    {c : TwoTickCert} {fills : Fin n → Nat}
    (ok : checkTwoTickClearing slots grid book c fills = true) :
    (∀ t < grid, volumeAtTick slots book t ≤ c.volume) ∧ (c.volume = 0 → c.priceTick = grid) ∧
    (0 < c.volume → c.priceTick < grid ∧ volumeAtTick slots book c.priceTick = c.volume ∧
      ∀ t < c.priceTick, volumeAtTick slots book t < c.volume) := by
  rw [(checkTwoTickClearing.facts ok).2.1]
  exact scan_peak slots grid book

theorem twoTick_grid {n slots grid : Nat} {book : Fin n → FlowOrder}
    {c : TwoTickCert} {fills : Fin n → Nat}
    (ok : checkTwoTickClearing slots grid book c fills = true) : c.gridSize = grid := by
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1

/-- An enormous grid costs exactly the same number of book passes. -/
theorem twoTick_full_width_witness :
    checkTwoTickClearing 1 (2^64) twoTickTieBook ⟨2,5,1,2^64⟩
      (fun i => if i.val = 1 then 0 else 1) = true ∧
    checkTwoTickClearing 1 (2^64) twoTickTieBook ⟨3,5,1,2^64⟩
      (fun i => if i.val = 1 then 0 else 1) = false := by
  decide

end Aurora.Protocol.DreggFiSpine

end
