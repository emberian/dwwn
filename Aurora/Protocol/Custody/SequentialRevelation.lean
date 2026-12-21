module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-!
# Sequential revelation on finite supports

Matheus V. X. Ferreira (2609.27402), Definition 4.1, Algorithm 3 and §7.1.
The ledger registers finite ordinal rankings before accepting commitments.
Positive ranks encode the *whole* comparison of Definition 2.8 (ironed virtual
value, ironed bid, public priority), zero denotes failure to clear the reserve.
Below, the WDG is an ideal functionality. Its public output omits the price.
-/

set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.SRA
open Aurora.Prelude (Hash256)

/-- Each pair is a price and its ordinal rank, in increasing price order. -/
abbrev Schedule := List (Nat × Nat)

@[expose] def threshold (table : Schedule) (bar : Nat) : Nat :=
  ((table.dropWhile fun p => decide (p.2 ≤ bar)).headD (0,0)).1

@[expose] def payment (table : Schedule) (rank other floor : Nat) : Nat :=
  if max other floor < rank then threshold table (max other floor) else 0

@[expose] def abortCut (rank other cut : Nat) : Bool := decide (max other rank ≤ cut)

/-- Expected-value calculations use this projection of the SRA execution.
`cuts` lists shill ranks to hide on winning, in descending order. The floor
is the greatest rank of any always-revealed shill (zero for an empty set).
Outputs are one real bidder's transfer and the number of forfeitures. -/
@[expose] def deviation (table : Schedule) (rank other floor : Nat) : List Nat → Nat × Nat
  | [] => (payment table rank other floor, 0)
  | cut :: cuts =>
    if abortCut rank other cut then
      let d := deviation table rank other floor cuts
      (d.1, d.2 + 1)
    else (payment table rank other cut, 0)

/-- Whenever a bid wins, its threshold is attained, affordable and minimal. -/
theorem threshold_least (table : Schedule) (bar p r : Nat)
    (sorted : table.Pairwise fun x y => x.1 < y.1 ∧ x.2 ≤ y.2)
    (bid : (p,r) ∈ table) (wins : bar < r) :
    threshold table bar ≤ p ∧ ∃ s, (threshold table bar,s) ∈ table ∧ bar < s := by
  induction table with
  | nil => cases bid
  | cons a xs ih =>
    obtain ⟨before, ordered⟩ := List.pairwise_cons.mp sorted
    by_cases low : a.2 ≤ bar
    · have tail : (p,r) ∈ xs := by
        rcases List.mem_cons.mp bid with h | h
        · subst a; exact absurd low (Nat.not_le.mpr wins)
        · exact h
      have eq : threshold (a :: xs) bar = threshold xs bar := by
        simp only [threshold, List.dropWhile_cons, decide_eq_true_eq, low, ↓reduceIte]
      rw [eq]
      obtain ⟨le, s, mem, gt⟩ := ih ordered tail
      exact ⟨le, s, List.mem_cons_of_mem _ mem, gt⟩
    · have eq : threshold (a :: xs) bar = a.1 := by
        simp only [threshold, List.dropWhile_cons, decide_eq_true_eq, low, ↓reduceIte, List.headD_cons]
      rw [eq]
      refine ⟨?_, a.2, List.mem_cons_self, Nat.lt_of_not_le low⟩
      rcases List.mem_cons.mp bid with h | h
      · subst a; exact Nat.le_refl _
      · exact Nat.le_of_lt (before _ h).1

/-- The registration, deposit and commitment are ledger inputs. Openings are
private inputs to the WDG. The same commitments survive every restart. -/
structure Ticket where
  who : Nat
  table : Schedule
  collateral : Nat
  commitment : Hash256

structure Opening where
  price : Nat
  salt : Hash256

abbrev Commit := Nat → Nat → Hash256 → Hash256
abbrev Openings := Nat → Option Opening

/-- Distinct positive ranks across bidders implement deterministic tie
priority even when a bidder's own schedule is flat on an ironed interval. -/
@[expose] def registrationOK (κ : Nat) (book : List Ticket) : Bool :=
  decide (book.map Ticket.who).Nodup &&
  book.all (fun t => t.collateral == κ && decide
    (t.table.Pairwise fun x y => x.1 < y.1 ∧ x.2 ≤ y.2)) &&
  book.all (fun t => book.all fun u => t.who == u.who ||
    t.table.all fun p => p.2 == 0 || u.table.all fun q => p.2 != q.2)

structure Bid where
  who : Nat
  table : Schedule
  price : Nat
  rank : Nat
  deriving DecidableEq

@[expose] def checkOpening (commit : Commit) (inputs : Openings) (t : Ticket) : Option Bid := do
  let o ← inputs t.who
  guard (commit t.who o.price o.salt == t.commitment)
  let p ← t.table.find? fun row => row.1 == o.price
  return ⟨t.who, t.table, o.price, p.2⟩

/-- Bids that fail opening verification are absent, with identities reported. -/
structure Screened where
  live : List Bid
  excluded : List Nat

@[expose] def screen (commit : Commit) (inputs : Openings) : List Ticket → Screened
  | [] => ⟨[], []⟩
  | t :: ts =>
    let tail := screen commit inputs ts
    match checkOpening commit inputs t with
    | some b => {tail with live := b :: tail.live}
    | none => {tail with excluded := t.who :: tail.excluded}

@[expose] def topRank : Option Bid → Nat
  | none => 0
  | some w => w.rank

@[expose] def pick : List Bid → Option Bid
  | [] => none
  | x :: xs =>
    let w := pick xs
    if 0 < x.rank ∧ topRank w ≤ x.rank then some x else w

@[expose] def best (xs : List Bid) : Nat := topRank (pick xs)

theorem best_cons (x : Bid) (xs : List Bid) : best (x :: xs) = max x.rank (best xs) := by
  change topRank (if 0 < x.rank ∧ best xs ≤ x.rank then some x else pick xs) = _
  split
  · rename_i h; exact (Nat.max_eq_left h.2).symm
  · rename_i h
    exact (Nat.max_eq_right (by omega : x.rank ≤ best xs)).symm

theorem best_append (xs ys : List Bid) : best (xs ++ ys) = max (best xs) (best ys) := by
  induction xs with
  | nil => exact (Nat.zero_max _).symm
  | cons x xs ih => rw [List.cons_append, best_cons, best_cons, ih, Nat.max_assoc]

theorem pick_mem {xs : List Bid} {w : Bid} (win : pick xs = some w) :
    w ∈ xs ∧ best xs = w.rank ∧ 0 < w.rank := by
  refine ⟨?_, by rw [best, win, topRank], ?_⟩
  · induction xs with
    | nil => cases win
    | cons a tail ih =>
      simp only [pick] at win
      split at win
      · cases win; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih win)
  · induction xs with
    | nil => cases win
    | cons a tail ih =>
      simp only [pick] at win
      split at win
      · rename_i h; cases win; exact h.1
      · exact ih win

/-- Public WDG output, before there is any deposit of the winning bid. -/
structure Verdict where
  winner : Option Nat
  excluded : List Nat
  deriving DecidableEq

@[expose] def winnerDeterminationGadget (κ : Nat) (commit : Commit)
    (book : List Ticket) (inputs : Openings) : Option Verdict :=
  if registrationOK κ book then
    let s := screen commit inputs book
    some ⟨(pick s.live).map Bid.who, s.excluded⟩
  else none

/-- Winner refusal precedes all losing openings. The loser decision may
depend on the revealed winner and deposit but cannot trigger a restart. -/
structure Plan where
  deposit : Nat → Bool
  reveal : Nat → Nat → Nat → Bool

structure Receipt where
  winner : Option Nat
  deposit : Nat
  price : Nat
  burned : List Nat
  deriving DecidableEq

@[expose] def Receipt.refund (s : Receipt) : Nat := s.deposit - s.price
@[expose] def Receipt.forfeited (s : Receipt) (κ : Nat) : Nat := κ * s.burned.length
@[expose] def Receipt.paidBy (s : Receipt) (i : Nat) : Nat :=
  if s.winner == some i then s.price else 0

@[expose] def exclude (who : Nat) (xs : List Bid) : List Bid :=
  xs.filter (fun x => x.who != who)

@[expose] def settle (w : Bid) (xs : List Bid) (plan : Plan) : Receipt :=
  let losers := exclude w.who xs
  let opens := fun b : Bid => plan.reveal w.who w.price b.who
  let others := best (losers.filter opens)
  ⟨some w.who, w.price, payment w.table w.rank others 0,
    (losers.filter fun b => !(opens b)).map Bid.who⟩

private theorem exclude_shorter {xs : List Bid} {w : Bid} (win : pick xs = some w) :
    (exclude w.who xs).length < xs.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨w, (pick_mem win).1, by simp⟩

/-- Re-evaluate the winner on each refusal with the original private inputs
and one fewer bidder. Only a deposited winner reaches the payment code. -/
@[expose] def run (plan : Plan) (xs : List Bid) : Receipt :=
  match _picked : pick xs with
  | none => ⟨none,0,0,[]⟩
  | some w =>
    if plan.deposit w.who then settle w xs plan
    else
      let r := run plan (exclude w.who xs)
      {r with burned := w.who :: r.burned}
termination_by xs.length
decreasing_by
  apply exclude_shorter
  assumption

@[expose] def sequentialRevelation (κ : Nat) (commit : Commit)
    (book : List Ticket) (inputs : Openings) (plan : Plan) : Option Receipt :=
  if registrationOK κ book then
    let s := screen commit inputs book
    let r := run plan s.live
    some {r with burned := s.excluded ++ r.burned}
  else none

/-! ## Projection of committed execution to the deterministic cases of §7.1 -/

/-- All outbid shills open. Only provisional winners can cause a restart. -/
@[expose] def refined (deposit : Nat → Bool) : Plan := ⟨deposit, fun _ _ _ => true⟩

private theorem pick_none_of_zero {xs : List Bid} (h : best xs = 0) : pick xs = none := by
  cases hw : pick xs with
  | none => rfl
  | some w =>
    obtain ⟨_, eq, gt⟩ := pick_mem hw
    omega

private theorem pick_cons (x : Bid) (xs : List Bid) :
    pick (x :: xs) = if 0 < x.rank ∧ best xs ≤ x.rank then some x else pick xs := rfl

/-- The WDG on a union compares the two maximum ranks. A tie between
positive ranks of distinct participants is rejected at registration. -/
theorem pick_append (xs ys : List Bid) :
    pick (xs ++ ys) = if best xs < best ys then pick ys else pick xs := by
  induction xs with
  | nil =>
    change pick ys = if 0 < best ys then pick ys else none
    split
    · rfl
    · exact pick_none_of_zero (by omega)
  | cons x xs ih =>
    rw [List.cons_append, pick_cons, best_append, ih, pick_cons, best_cons]
    by_cases high : best xs < best ys
    · rw [ite_eq_left high, Nat.max_eq_right (Nat.le_of_lt high)]
      split <;> split <;> first | rfl | omega | split <;> first | rfl | omega
    · rw [ite_eq_right high, Nat.max_eq_left (Nat.le_of_not_lt high),
        ite_eq_right (by omega : ¬max x.rank (best xs) < best ys)]

private theorem best_single (x : Bid) : best [x] = x.rank := by
  rw [best_cons]
  exact Nat.max_zero _

private theorem pick_single {x : Bid} (pos : 0 < x.rank) : pick [x] = some x := by
  rw [pick_cons, ite_eq_left ⟨pos, Nat.zero_le _⟩]

private theorem exclude_other {xs : List Bid} {i : Nat} (h : i ∉ xs.map Bid.who) :
    exclude i xs = xs := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact bne_iff_ne.mpr (fun e => h (List.mem_map.mpr ⟨a, ha, e⟩))

private theorem settled (w : Bid) (xs : List Bid) (pay : Nat → Bool)
    (win : pick xs = some w) (h : pay w.who = true) :
    run (refined pay) xs =
      ⟨some w.who, w.price, payment w.table w.rank (best (exclude w.who xs)) 0, []⟩ := by
  have all := List.filter_eq_self (p := fun _ : Bid => true) (l := exclude w.who xs) |>.mpr
    (fun _ _ => rfl)
  have none := List.filter_eq_nil_iff (p := fun _ : Bid => false) (l := exclude w.who xs) |>.mpr
    (fun _ _ => Bool.false_ne_true)
  rw [run]
  split
  · rename_i hw; rw [win] at hw; cases hw
  · rename_i hw; rw [win] at hw; cases hw
    simp only [refined, h, ↓reduceIte, settle, all, Bool.not_true, none, List.map_nil]

private theorem refused (w : Bid) (xs : List Bid) (pay : Nat → Bool)
    (win : pick xs = some w) (h : pay w.who = false) :
    run (refined pay) xs =
      let r := run (refined pay) (exclude w.who xs)
      {r with burned := w.who :: r.burned} := by
  rw [run]
  split
  · rename_i hw; rw [win] at hw; cases hw
  · rename_i hw; rw [win] at hw; cases hw
    simp only [refined, h, Bool.false_eq_true, ↓reduceIte]

/-- If the selected winner deposits, the transfer of any participant is
exactly her threshold transfer against the other participants. -/
theorem clearing_payment (x : Bid) (xs : List Bid) (pay : Nat → Bool)
    (fresh : x.who ∉ xs.map Bid.who)
    (reveals : ∀ w, pick (xs ++ [x]) = some w → pay w.who = true) :
    let r := run (refined pay) (xs ++ [x])
    (r.paidBy x.who, r.burned.length) = (payment x.table x.rank (best xs) 0, 0) := by
  have choose := pick_append xs [x]
  rw [best_single] at choose
  by_cases wins : best xs < x.rank
  · rw [ite_eq_left wins, pick_single (Nat.lt_of_le_of_lt (Nat.zero_le _) wins)] at choose
    have other : exclude x.who (xs ++ [x]) = xs := by
      rw [exclude, List.filter_append, show xs.filter (fun t => t.who != x.who) = xs from
        exclude_other fresh]
      simp
    dsimp only
    rw [settled _ _ _ choose (reveals _ choose), other]
    simp only [Receipt.paidBy, beq_self_eq_true, ↓reduceIte, List.length_nil]
  · rw [ite_eq_right wins] at choose
    have zero : payment x.table x.rank (best xs) 0 = 0 := by
      rw [payment, Nat.max_zero, ite_eq_right wins]
    dsimp only
    rw [zero]
    cases hw : pick xs with
    | none =>
      rw [hw] at choose
      rw [run]
      split
      · rfl
      · rename_i hp; rw [choose] at hp; cases hp
    | some w =>
      rw [hw] at choose
      have diff : w.who ≠ x.who := fun e => fresh (List.mem_map.mpr ⟨w, (pick_mem hw).1, e⟩)
      rw [settled _ _ _ choose (reveals _ choose)]
      simp only [Receipt.paidBy, beq_iff_eq, Option.some.injEq, diff, ↓reduceIte, List.length_nil]

/-- From top to bottom, each shill outranks every remaining shill,
including those that would always reveal. -/
@[expose] def descending (floor : Nat) : List Bid → Bool
  | [] => true
  | s :: ss => decide (max (best ss) floor < s.rank) && descending floor ss

private theorem rank_le_best {s : Bid} {xs : List Bid} (h : s ∈ xs) : s.rank ≤ best xs := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    rw [best_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

/-- Project the ordering checked by the interpreter proof to the cut
ordering used by the product-distribution bound. -/
theorem descending_order (floor : Nat) (cuts : List Bid) (ok : descending floor cuts = true) :
    (cuts.map Bid.rank ++ [floor]).Pairwise (· ≥ ·) := by
  induction cuts with
  | nil => exact List.pairwise_singleton _ _
  | cons s ss ih =>
    simp only [descending, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.map_cons, List.cons_append, List.pairwise_cons]
    refine ⟨?_, ih ok.2⟩
    obtain ⟨left, right⟩ := Nat.max_le.mp (Nat.le_of_lt ok.1)
    intro i hi
    rcases List.mem_append.mp hi with fromCut | fromFloor
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp fromCut
      exact Nat.le_trans (rank_le_best hb) left
    · cases List.mem_singleton.mp fromFloor
      exact right

/-- Pointwise operational form of Lemma 7.3. In the screened book, `cuts`
are the shills to hide on winning, `fixed` are the shills to reveal, and
`others` are the other real bidders. Every refusal in the projected count
has an actual collateral burn in the SRA receipt. -/
theorem run_deviation (x : Bid) (others fixed cuts : List Bid) (pay : Nat → Bool)
    (order : descending (best fixed) cuts = true)
    (unique : ((cuts ++ fixed ++ others ++ [x]).map Bid.who).Nodup)
    (hide : ∀ s ∈ cuts, pay s.who = false)
    (openAll : ∀ w ∈ fixed ++ others ++ [x], pay w.who = true) :
    let r := run (refined pay) (cuts ++ fixed ++ others ++ [x])
    (r.paidBy x.who, r.burned.length) =
      deviation x.table x.rank (best others) (best fixed) (cuts.map Bid.rank) := by
  have fresh : x.who ∉ (cuts ++ fixed ++ others).map Bid.who := by
    rw [List.map_append, List.map_singleton, List.nodup_append] at unique
    exact fun h => unique.2.2 _ h _ List.mem_cons_self rfl
  induction cuts with
  | nil =>
    simp only [List.nil_append, List.map_nil, deviation] at fresh ⊢
    rw [clearing_payment x _ pay fresh (fun w hw => openAll w (pick_mem hw).1),
      best_append, Nat.max_comm]
    simp only [payment, Nat.max_zero]
  | cons s ss ih =>
    simp only [descending, Bool.and_eq_true, decide_eq_true_eq] at order
    obtain ⟨gt, desc⟩ := order
    have bound : best (ss ++ fixed) < s.rank := by rw [best_append]; exact gt
    have real : best (others ++ [x]) = max (best others) x.rank := by
      rw [best_append, best_single]
    have top : best (s :: ss ++ fixed) = s.rank := by
      rw [List.cons_append, best_cons, Nat.max_eq_left (Nat.le_of_lt bound)]
    dsimp only
    rw [List.map_cons, deviation]
    split
    · rename_i abort
      have le : max (best others) x.rank ≤ s.rank := of_decide_eq_true abort
      have win : pick (s :: ss ++ fixed ++ others ++ [x]) = some s := by
        rw [List.cons_append, List.cons_append, List.cons_append, pick_cons]
        rw [ite_eq_left]
        exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) bound, by
          rw [List.append_assoc, best_append, real]
          exact Nat.max_le.mpr ⟨Nat.le_of_lt bound, le⟩⟩
      simp only [List.cons_append, List.map_cons, List.nodup_cons] at unique
      have tail : exclude s.who (s :: ss ++ fixed ++ others ++ [x]) =
          ss ++ fixed ++ others ++ [x] := by
        simp only [List.cons_append, exclude, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte]
        exact exclude_other unique.1
      rw [refused _ _ _ win (hide _ List.mem_cons_self), tail]
      have recStep := ih desc unique.2 (fun a ha => hide a (List.mem_cons_of_mem _ ha))
        (fun h => fresh (List.mem_cons_of_mem _ h))
      exact congrArg (fun p : Nat × Nat => (p.1, p.2 + 1)) recStep
    · rename_i notAbort
      have lt : s.rank < max (best others) x.rank :=
        Nat.lt_of_not_le (fun h => notAbort (decide_eq_true h))
      have payWinner : ∀ w, pick (s :: ss ++ fixed ++ others ++ [x]) = some w →
          pay w.who = true := by
        intro w hw
        rw [List.append_assoc, pick_append, top, real, ite_eq_left lt] at hw
        exact openAll w (List.mem_append_right fixed (pick_mem hw).1 |>
          fun h => (List.append_assoc fixed others [x]).symm ▸ h)
      rw [clearing_payment x _ pay fresh payWinner, best_append, top, Nat.max_comm]
      simp only [payment, Nat.max_zero]

/-! ## Opening soundness and end-to-end execution -/

theorem screen_live (commit : Commit) (inputs : Openings) (book : List Ticket) (b : Bid) :
    b ∈ (screen commit inputs book).live ↔
      ∃ t ∈ book, checkOpening commit inputs t = some b := by
  induction book with
  | nil => simp [screen]
  | cons t ts ih =>
    rw [screen]
    cases e : checkOpening commit inputs t with
    | none => simp [ih, e]
    | some bid => simp [ih, e, eq_comm]

theorem screen_excluded (commit : Commit) (inputs : Openings) (book : List Ticket) (i : Nat) :
    i ∈ (screen commit inputs book).excluded ↔
      ∃ t ∈ book, t.who = i ∧ checkOpening commit inputs t = none := by
  induction book with
  | nil => simp [screen]
  | cons t ts ih =>
    rw [screen]
    cases e : checkOpening commit inputs t with
    | none => simp [ih, e, eq_comm]
    | some bid => simp [ih, e]

theorem checked_bid (commit : Commit) (inputs : Openings) (t : Ticket) (b : Bid)
    (ok : checkOpening commit inputs t = some b) :
    b.who = t.who ∧ b.table = t.table ∧ (b.price,b.rank) ∈ t.table ∧
      ∃ ρ, inputs t.who = some ⟨b.price,ρ⟩ ∧ commit t.who b.price ρ = t.commitment := by
  unfold checkOpening at ok
  cases h : inputs t.who with
  | none => simp [h] at ok
  | some o =>
    by_cases hc : commit t.who o.price o.salt = t.commitment
    · cases hf : t.table.find? (fun row => row.1 == o.price) with
      | none => simp [h, hc, hf, guard] at ok
      | some p =>
        simp [h, hc, hf, guard] at ok
        subst b
        have hp := List.find?_some hf
        have first : p.1 = o.price := eq_of_beq hp
        exact ⟨rfl, rfl, by rw [← first]; exact List.mem_of_find?_eq_some hf, o.salt, rfl, hc⟩
    · simp [h, hc, guard] at ok
      cases ok

/-- A public provisional winner exists only for an opened commitment on
the registered schedule, and attains the greatest eligible rank. -/
theorem wdg_winner (κ : Nat) (commit : Commit) (book : List Ticket) (inputs : Openings)
    (i : Nat) (invalid : List Nat)
    (ok : winnerDeterminationGadget κ commit book inputs = some ⟨some i,invalid⟩) :
    let s := screen commit inputs book
    invalid = s.excluded ∧ 0 < best s.live ∧ ∃ t ∈ book, t.who = i ∧
      ∃ p ρ, inputs i = some ⟨p,ρ⟩ ∧ commit i p ρ = t.commitment ∧ (p,best s.live) ∈ t.table := by
  unfold winnerDeterminationGadget at ok
  split at ok
  · dsimp only at ok ⊢
    cases hw : pick (screen commit inputs book).live with
    | none => simp [hw] at ok
    | some w =>
      simp only [hw, Option.map_some, Option.some.injEq, Verdict.mk.injEq] at ok
      obtain ⟨hi, rfl⟩ := ok
      obtain ⟨mem, high, pos⟩ := pick_mem hw
      obtain ⟨t, ht, checked⟩ := (screen_live _ _ _ _).mp mem
      obtain ⟨id, _, onTable, salt, op, bound⟩ := checked_bid _ _ _ _ checked
      rw [high, ← hi, id]
      exact ⟨rfl,pos,t,ht,rfl,w.price,salt,op,bound,onTable⟩
  · cases ok

private theorem same_ticket {book : List Ticket} {t u : Ticket} (keys : (book.map Ticket.who).Nodup)
    (ht : t ∈ book) (hu : u ∈ book) (eq : t.who = u.who) : t = u := by
  induction book with
  | nil => cases ht
  | cons head tail ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp keys
    rcases List.mem_cons.mp ht with rfl | ht' <;> rcases List.mem_cons.mp hu with rfl | hu'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨u,hu',eq.symm⟩) fresh
    · exact absurd (List.mem_map.mpr ⟨t,ht',eq⟩) fresh
    · exact ih unique ht' hu'

private theorem live_keys (commit : Commit) (inputs : Openings) (book : List Ticket) :
    ((screen commit inputs book).live.map Bid.who).Sublist (book.map Ticket.who) := by
  induction book with
  | nil => exact List.Sublist.refl _
  | cons t ts ih =>
    rw [screen, List.map_cons]
    cases h : checkOpening commit inputs t with
    | none => exact ih.cons _
    | some b =>
      dsimp only
      rw [List.map_cons, (checked_bid _ _ _ _ h).1]
      exact ih.cons_cons _

/-- The rank of every eligible provisional winner identifies a unique
participant, independently of opening order. -/
theorem registered_ranks (κ : Nat) (commit : Commit) (inputs : Openings) (book : List Ticket)
    (ok : registrationOK κ book = true) :
    let s := screen commit inputs book
    (s.live.map Bid.who).Nodup ∧
      ∀ a ∈ s.live, ∀ b ∈ s.live, 0 < a.rank → a.rank = b.rank → a = b := by
  simp only [registrationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨keys, _⟩, apart⟩ := ok
  refine ⟨keys.sublist (live_keys _ _ _), ?_⟩
  intro a ha b hb pos eq
  obtain ⟨t, ht, va⟩ := (screen_live _ _ _ _).mp ha
  obtain ⟨u, hu, vb⟩ := (screen_live _ _ _ _).mp hb
  rcases apart t ht u hu with same | diff
  · cases same_ticket keys ht hu same
    exact Option.some.inj (va.symm.trans vb)
  · have rowA := (checked_bid _ _ _ _ va).2.2.1
    have rowB := (checked_bid _ _ _ _ vb).2.2.1
    exact absurd eq ((diff _ rowA).resolve_left (Nat.ne_of_gt pos) _ rowB)

theorem best_perm {xs ys : List Bid} (perm : xs.Perm ys) : best xs = best ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [best_cons, best_cons, ih]
  | swap => simp only [best_cons]; exact Nat.max_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pick_perm {xs ys : List Bid} (perm : xs.Perm ys)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, 0 < a.rank → a.rank = b.rank → a = b) :
    pick xs = pick ys := by
  have eq := best_perm perm
  cases hx : pick xs with
  | none =>
    have z : best xs = 0 := by rw [best,hx,topRank]
    exact (pick_none_of_zero (eq.symm.trans z)).symm
  | some a =>
    obtain ⟨ha, high, pos⟩ := pick_mem hx
    cases hy : pick ys with
    | none =>
      have z : best ys = 0 := by rw [best,hy,topRank]
      omega
    | some b =>
      obtain ⟨hb, high', _⟩ := pick_mem hy
      exact congrArg some (sep a ha b (perm.mem_iff.mpr hb) pos (high.symm.trans (eq.trans high')))

/-- Refinement makes the full receipt permutation-invariant. The winner
and the *sequence* of forfeitures are independent of arrival order. -/
theorem run_perm (pay : Nat → Bool) {xs ys : List Bid} (perm : xs.Perm ys)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, 0 < a.rank → a.rank = b.rank → a = b) :
    run (refined pay) xs = run (refined pay) ys := by
  have picked := pick_perm perm sep
  cases hx : pick xs with
  | none =>
    have noSale : ∀ zs, pick zs = none → run (refined pay) zs = ⟨none,0,0,[]⟩ := by
      intro zs hz
      rw [run]
      split
      · rfl
      · rename_i h; rw [hz] at h; cases h
    exact (noSale xs hx).trans (noSale ys (picked.symm.trans hx)).symm
  | some w =>
    have hy := picked.symm.trans hx
    have rest : (exclude w.who xs).Perm (exclude w.who ys) := perm.filter _
    cases hw : pay w.who with
    | true => rw [settled w xs pay hx hw, settled w ys pay hy hw, best_perm rest]
    | false =>
      have eq := run_perm pay rest (fun a ha b hb => sep a (List.mem_filter.mp ha).1 b
        (List.mem_filter.mp hb).1)
      rw [refused w xs pay hx hw, refused w ys pay hy hw]
      dsimp only
      rw [eq]
termination_by xs.length
decreasing_by
  apply exclude_shorter
  assumption

/-- The transfer and penalty count of the final receipt, including any
inconsistent openings excluded before the first provisional winner. -/
theorem sequentialRevelation_deviation (κ : Nat) (commit : Commit) (book : List Ticket)
    (inputs : Openings) (pay : Nat → Bool) (receipt : Receipt)
    (x : Bid) (others fixed cuts : List Bid)
    (live : (screen commit inputs book).live.Perm (cuts ++ fixed ++ others ++ [x]))
    (order : descending (best fixed) cuts = true)
    (hide : ∀ s ∈ cuts, pay s.who = false)
    (openAll : ∀ w ∈ fixed ++ others ++ [x], pay w.who = true)
    (ok : sequentialRevelation κ commit book inputs (refined pay) = some receipt) :
    let d := deviation x.table x.rank (best others) (best fixed) (cuts.map Bid.rank)
    receipt.paidBy x.who = d.1 ∧
    receipt.forfeited κ = κ * ((screen commit inputs book).excluded.length + d.2) := by
  unfold sequentialRevelation at ok
  split at ok
  · rename_i setup
    obtain ⟨unique, sep⟩ := registered_ranks κ commit inputs book setup
    have eq := run_deviation x others fixed cuts pay order ((live.map _).nodup unique) hide openAll
    dsimp only at ok
    rw [run_perm pay live sep] at ok
    cases ok
    exact ⟨congrArg Prod.fst eq, congrArg (fun n => κ * n)
      ((List.length_append).trans (congrArg (_ + ·) (congrArg Prod.snd eq)))⟩
  · cases ok

private theorem run_affordable (plan : Plan) (xs : List Bid)
    (ok : ∀ b ∈ xs, (b.price,b.rank) ∈ b.table ∧
      b.table.Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≤ y.2)) :
    (run plan xs).price ≤ (run plan xs).deposit := by
  rw [run]
  split
  · exact Nat.le_refl _
  · rename_i w hw
    split
    · obtain ⟨mem, sorted⟩ := ok w (pick_mem hw).1
      dsimp only [settle, payment]
      split
      · rename_i wins
        exact (threshold_least _ _ _ _ sorted mem wins).1
      · exact Nat.zero_le _
    · exact run_affordable plan (exclude w.who xs)
        (fun b hb => ok b (List.mem_filter.mp hb).1)
termination_by xs.length
decreasing_by
  apply exclude_shorter
  assumption

/-- Depositing the bid first suffices even for non-refined plans, arbitrary
loser refusals, invalid openings, and any number of restarts. -/
theorem escrow_conservation (κ : Nat) (commit : Commit) (book : List Ticket)
    (inputs : Openings) (plan : Plan) (receipt : Receipt)
    (ok : sequentialRevelation κ commit book inputs plan = some receipt) :
    receipt.price + receipt.refund = receipt.deposit := by
  unfold sequentialRevelation at ok
  split at ok
  · rename_i setup
    simp only [registrationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at setup
    cases ok
    apply Nat.add_sub_of_le
    apply run_affordable
    intro b hb
    obtain ⟨t, ht, accepted⟩ := (screen_live _ _ _ _).mp hb
    obtain ⟨_, eq, row, _⟩ := checked_bid _ _ _ _ accepted
    rw [eq]
    exact ⟨row, (setup.1.2 t ht).2⟩
  · cases ok

/-! ## Discrete analogue of §8 for a single bidder

The two equally likely prices (v,2v) both earn the same monopoly revenue
(v). The low type's virtual value is zero and the high type's is (2v).
A shill ranked between them hides on winning and sets a price floor on
losing. The choice to abort depends solely on the provisional identity.
-/

@[expose] def lowType (v : Nat) : Bid := ⟨0,[(v,1),(v+v,3)],v,1⟩
@[expose] def highType (v : Nat) : Bid := ⟨0,[(v,1),(v+v,3)],v+v,3⟩
@[expose] def probe (v : Nat) : Bid := ⟨1,[(v,2)],v,2⟩

private theorem probe_low (v : Nat) : run (refined (· == 0)) [probe v, lowType v] = ⟨some 0,v,v,[1]⟩ := by
  rw [refused (probe v) _ _ rfl rfl,
    show exclude (probe v).who [probe v, lowType v] = [lowType v] from rfl,
    settled (lowType v) _ _ rfl rfl]
  rfl

/-- For every bond below the monopoly revenue, the shill profit is
strictly positive. Both expectations are multiplied by two. -/
theorem low_bond_profitable (v κ : Nat) (cheap : κ < v) :
    let plan := refined (· == 0)
    let low := run plan [probe v, lowType v]
    let high := run plan [probe v, highType v]
    (∀ p : Nat, (if p ≤ v then p else 0) + (if p ≤ v + v then p else 0) ≤ v + v) ∧
    low.burned = [1] ∧ high.burned = [] ∧
    v + v + (low.forfeited κ + high.forfeited κ) < low.paidBy 0 + high.paidBy 0 := by
  have lo := probe_low v
  have hi : run (refined (· == 0)) [probe v, highType v] = ⟨some 0,v+v,v+v,[]⟩ := by
    rw [settled (highType v) _ _ rfl rfl]
    rfl
  dsimp only
  rw [lo, hi]
  refine ⟨fun p => ?_, rfl, rfl, ?_⟩
  · split <;> split <;> omega
  · change v + v + (κ * 1 + κ * 0) < v + (v + v)
    omega

/-- A missing opening (identity 2) and a winning shill (identity 1)
each lose their collateral. Only the second round sells to identity 0.
The registered commitment function and opening salt are arbitrary. -/
theorem revealed_after_restart (commit : Commit) (salt : Hash256) :
    let book : List Ticket := [⟨1,[(4,2)],4,commit 1 4 salt⟩,
      ⟨2,[(10,4)],4,commit 2 10 salt⟩,⟨0,[(4,1),(8,3)],4,commit 0 4 salt⟩]
    let inputs : Openings := fun i => if i == 2 then none else some ⟨4,salt⟩
    winnerDeterminationGadget 4 commit book inputs = some ⟨some 1,[2]⟩ ∧
    sequentialRevelation 4 commit book inputs (refined (· == 0)) = some ⟨some 0,4,4,[2,1]⟩ := by
  intro book inputs
  have certified : registrationOK 4 book = true := rfl
  have live : screen commit inputs book = ⟨[probe 4,lowType 4],[2]⟩ := by
    simp [screen, checkOpening, inputs, book, guard, probe, lowType]
  simp only [winnerDeterminationGadget, sequentialRevelation, certified, ↓reduceIte, live, probe_low]
  exact ⟨rfl,rfl⟩

end Aurora.Protocol.CustodyAndSettlement.SRA
end
