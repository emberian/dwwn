module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init.Data.Queue
public import Aurora.Protocol.DreggFi.SeniorShares

set_option autoImplicit false
public section

namespace Aurora.Protocol.DreggFiSpine
open Aurora.Proof.MBP Aurora.Proof.LatticeBackends

/-! ## Prepaid rolling Harberger lease

Adams, Moallemi, Reynolds and Robinson (arXiv:2403.03367, §2) fix the manager
and rent K slots ahead. Here a sorted slot auction supplies at most one
authenticated challenger per slot. It displaces the *unbooked* high bid.
The immutable K-slot queue takes the place of cancellation and deposit cuts.
Each displaced bidder receives the entire unbooked remainder, even when
there are several successive raises inside a single delay window.

Rent uses a designated senior share asset. A passive LP holding u of the
fixed M units owns u/M of the accumulated pool, without per-slot rounding.
These are rent rebates, with no assumption about realized arbitrage profits.
Slot progression, authentication of bidder and fee signer, and exclusive
custody of the initial balances belong to the ledger adapter. -/

structure LeaseTerms where
  delay : Nat
  minRaise : ShareAmount
  lpUnits : Nat
  floorBps : Nat
  capBps : Nat

structure RentSeat (n : Nat) where
  manager : Fin n
  rate : ShareAmount
  deriving DecidableEq, Repr

structure RentBid (n : Nat) where
  seat : RentSeat n
  slots : Nat
  deriving DecidableEq, Repr

/-- Standard two-stack queue with a checked size cache. Only settlements
that exhaust the front reverse the rear stack. The list view is for
accounting and inspection, never traversed on the slot path. -/
structure LeaseCalendar (n : Nat) where
  queue : Std.Queue (Option (RentSeat n))
  count : Nat
  sized : (queue.dList ++ queue.eList.reverse).length = count

namespace LeaseCalendar
variable {n : Nat}

@[expose] def view (c : LeaseCalendar n) := c.queue.dList ++ c.queue.eList.reverse

@[expose] def current (c : LeaseCalendar n) :=
  match c.queue.dList with
  | [] => c.queue.eList.reverse.head?.join
  | r :: _ => r

theorem current_view (c : LeaseCalendar n) : c.current = c.view.head?.join := by
  unfold current view
  cases c.queue.dList <;> rfl

@[expose] def rotate (q : Std.Queue (Option (RentSeat n))) (r : Option (RentSeat n)) :
    Std.Queue (Option (RentSeat n)) :=
  match q.dList with
  | [] => ⟨[r], q.eList.reverse.tail⟩
  | _ :: rs => ⟨r :: q.eList, rs⟩

private theorem rotate_view (q : Std.Queue (Option (RentSeat n))) (r : Option (RentSeat n)) :
    (rotate q r).dList ++ (rotate q r).eList.reverse =
      (q.dList ++ q.eList.reverse).tail ++ [r] := by
  unfold rotate
  cases q.dList with
  | nil => rfl
  | cons _ rs => simp only [List.reverse_cons, List.cons_append, List.tail_cons, List.append_assoc]

@[expose] def step (c : LeaseCalendar n) (r : Option (RentSeat n)) : LeaseCalendar n :=
  ⟨rotate c.queue r, c.count - 1 + 1, by
    rw [rotate_view, List.length_append, List.length_tail, c.sized]; rfl⟩

theorem step_view (c : LeaseCalendar n) (r : Option (RentSeat n)) :
    (c.step r).view = c.view.tail ++ [r] := rotate_view _ _

end LeaseCalendar

structure LeaseState (n : Nat) where
  liquid : Fin n → ShareAmount
  calendar : LeaseCalendar n
  tailBid : Option (RentBid n)
  lpAssets : ShareAmount
  fees : Nat × Nat

structure LeaseAction (n : Nat) where
  bid : Option (RentBid n)
  quote : Option (Fin n × Nat × Nat)

variable {n : Nat}

@[expose] def leaseTermsOk (t : LeaseTerms) : Bool :=
  decide (0 < t.delay ∧ 0 < t.minRaise ∧ 0 < t.lpUnits ∧ t.floorBps ≤ t.capBps ∧ t.capBps < 10000)

@[expose] def startLease (t : LeaseTerms) (liquid : Fin n → ShareAmount)
    (assets : ShareAmount) : LeaseState n :=
  ⟨liquid, ⟨⟨[], List.replicate t.delay none⟩, t.delay, by
    simp only [List.reverse_nil,List.append_nil,List.length_replicate]⟩,
    none, assets, t.floorBps, t.floorBps⟩

@[expose] def LeaseState.plan (s : LeaseState n) := s.calendar.view
@[expose] def LeaseState.active (s : LeaseState n) := s.calendar.current

@[expose] def seatRent (seat : Option (RentSeat n)) : ShareAmount :=
  match seat with
  | some r => r.rate
  | none => 0

@[expose] def RentBid.deposit (b : RentBid n) := b.seat.rate * b.slots

@[expose] def tailDeposit (bid : Option (RentBid n)) : ShareAmount :=
  match bid with
  | some b => b.deposit
  | none => 0

@[expose] def leaseAdmitted (t : LeaseTerms) (s : LeaseState n) (b : RentBid n) : Bool :=
  leaseTermsOk t && decide (s.calendar.count = t.delay ∧ t.delay ≤ b.slots ∧
    seatRent (s.tailBid.map RentBid.seat) + t.minRaise ≤ b.seat.rate ∧
    b.deposit ≤ s.liquid b.seat.manager)

@[expose] def refundTail (v : Fin n → ShareAmount) (old : Option (RentBid n)) :=
  match old with
  | none => v
  | some b => addAt v b.seat.manager b.deposit

/-- An invalid message cannot interrupt service or deplete the incumbent. -/
@[expose] def leaseOffer (t : LeaseTerms) (s : LeaseState n) (bid : Option (RentBid n)) :=
  match bid with
  | none => (s.liquid, s.tailBid)
  | some b =>
    if leaseAdmitted t s b then
      (refundTail (subAt s.liquid b.seat.manager b.deposit) s.tailBid, some b)
    else (s.liquid, s.tailBid)

/-- Split off exactly one prepaid slot. Zero remaining slots have no rights. -/
@[expose] def reserveSeat (o : Option (RentBid n)) :
    Option (RentSeat n) × Option (RentBid n) :=
  match o with
  | none => (none, none)
  | some b =>
    match b.slots with
    | 0 => (none, none)
    | 1 => (some b.seat, none)
    | k + 2 => (some b.seat, some ⟨b.seat,k+1⟩)

/-- The signer must hold the *next* slot. No valid update means the floor
in both directions, including when there is no manager. -/
@[expose] def leaseFees (t : LeaseTerms) (seat : Option (RentSeat n))
    (quote : Option (Fin n × Nat × Nat)) : Nat × Nat :=
  let base := (t.floorBps, t.floorBps)
  match seat with
  | none => base
  | some r =>
    match quote with
    | none => base
    | some q =>
      if q.1 = r.manager ∧ t.floorBps ≤ q.2.1 ∧ q.2.1 ≤ t.capBps ∧
          t.floorBps ≤ q.2.2 ∧ q.2.2 ≤ t.capBps then q.2 else base

@[expose] def leaseStep (t : LeaseTerms) (s : LeaseState n)
    (bid : Option (RentBid n)) (quote : Option (Fin n × Nat × Nat)) : LeaseState n :=
  let a := leaseOffer t s bid
  let u := reserveSeat a.2
  let plan := s.calendar.step u.1
  ⟨a.1, plan, u.2, s.lpAssets + seatRent s.active, leaseFees t plan.current quote⟩

@[expose] def runLease (t : LeaseTerms) (s : LeaseState n) (ops : List (LeaseAction n)) :=
  ops.foldl (fun z op => leaseStep t z op.bid op.quote) s

@[expose] def leaseTotal (s : LeaseState n) :=
  (finSumNat s.liquid + tailDeposit s.tailBid) + (s.plan.map seatRent).sum + s.lpAssets

theorem lease_liquid_credit (v : Fin n → Nat) (i : Fin n) (x : Nat) :
    finSumNat (addAt v i x) = finSumNat v + x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finSumNat, finSumNat]
    cases i using Fin.cases with
    | zero =>
      have tl : tailFin (addAt v 0 x) = tailFin v := by
        funext j
        change addAt v 0 x j.succ = v j.succ
        exact ite_eq_right (Fin.succ_ne_zero j)
      rw [tl]
      change addAt v 0 x 0 + _ = v 0 + _ + x
      rw [addAt, ite_eq_left rfl, Nat.add_right_comm]
    | succ i =>
      have tl : tailFin (addAt v i.succ x) = addAt (tailFin v) i x := by
        funext j
        change addAt v i.succ x j.succ = addAt (tailFin v) i x j
        simp only [addAt, Fin.succ_inj]
        rfl
      rw [tl, ih]
      change addAt v i.succ x 0 + _ = v 0 + _ + x
      rw [addAt, ite_eq_right (Ne.symm (Fin.succ_ne_zero i)), Nat.add_assoc]

theorem lease_liquid_debit (v : Fin n → Nat) (i : Fin n) (x : Nat) (h : x ≤ v i) :
    finSumNat (subAt v i x) + x = finSumNat v := by
  rw [← lease_liquid_credit _ i x]
  apply congrArg finSumNat
  funext j
  unfold addAt subAt
  if e : j = i then
    subst j
    simp only [↓reduceIte, Nat.sub_add_cancel h]
  else rw [ite_eq_right e, ite_eq_right e]

private theorem refund_total (v : Fin n → Nat) (old : Option (RentBid n)) :
    finSumNat (refundTail v old) = finSumNat v + tailDeposit old := by
  cases old with
  | none => rfl
  | some b => exact lease_liquid_credit v _ _

private theorem offer_total (t : LeaseTerms) (s : LeaseState n) (bid : Option (RentBid n)) :
    finSumNat (leaseOffer t s bid).1 + tailDeposit (leaseOffer t s bid).2 =
      finSumNat s.liquid + tailDeposit s.tailBid := by
  cases bid with
  | none => rfl
  | some b =>
    simp only [leaseOffer]
    split
    · next h =>
      have funded := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).2.2.2
      change finSumNat (refundTail _ _) + b.deposit = _
      rw [refund_total, Nat.add_right_comm, lease_liquid_debit _ _ _ funded]
    · rfl

private theorem seat_total (o : Option (RentBid n)) :
    tailDeposit (reserveSeat o).2 + seatRent (reserveSeat o).1 = tailDeposit o := by
  cases o with
  | none => rfl
  | some b =>
    obtain ⟨r, k⟩ := b
    cases k with
    | zero => exact (Nat.mul_zero r.rate).symm
    | succ k =>
      cases k with
      | zero => exact (Nat.zero_add r.rate).trans (Nat.mul_one r.rate).symm
      | succ k => exact (Nat.mul_succ r.rate (k+1)).symm

private theorem plan_total (s : LeaseState n) :
    seatRent s.active + (s.plan.tail.map seatRent).sum = (s.plan.map seatRent).sum := by
  rw [LeaseState.active, LeaseCalendar.current_view]
  unfold LeaseState.plan
  cases s.calendar.view <;> rfl

/-- The four compartments are the bidder balances, unbooked deposit,
immutable slot payments and LP backing. No transfer requires fresh issuance. -/
theorem amAmm_rent_conserved (t : LeaseTerms) (s : LeaseState n)
    (bid : Option (RentBid n)) (q : Option (Fin n × Nat × Nat)) :
    leaseTotal (leaseStep t s bid q) = leaseTotal s := by
  let a := leaseOffer t s bid
  let u := reserveSeat a.2
  change finSumNat a.1 + tailDeposit u.2 + ((s.calendar.step u.1).view.map seatRent).sum +
    (s.lpAssets + seatRent s.active) = _
  rw [LeaseCalendar.step_view, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  calc
    _ = (finSumNat a.1 + (tailDeposit u.2 + seatRent u.1)) +
        (seatRent s.active + (s.plan.tail.map seatRent).sum) + s.lpAssets := by
          simp only [LeaseState.plan, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = _ := by rw [seat_total, offer_total, plan_total]; rfl

@[expose] def leaseRevenueFrom (t : LeaseTerms) (s : LeaseState n) (ops : List (LeaseAction n))
    (income : ShareAmount) :=
  (ops.foldl (fun z op => (leaseStep t z.1 op.bid op.quote, z.2 + seatRent z.1.active))
    (s, income)).2

@[expose] def leaseRevenue (t : LeaseTerms) (s : LeaseState n) (ops : List (LeaseAction n)) :=
  leaseRevenueFrom t s ops 0

private theorem revenue_shift (t : LeaseTerms) (s : LeaseState n) (ops : List (LeaseAction n))
    (a b : ShareAmount) :
    leaseRevenueFrom t s ops (a + b) = a + leaseRevenueFrom t s ops b := by
  induction ops generalizing s b with
  | nil => rfl
  | cons op tail ih =>
    change leaseRevenueFrom t (leaseStep t s op.bid op.quote) tail (a + b + seatRent s.active) = _
    rw [Nat.add_assoc, ih]; rfl

/-- The income is exactly the sum of matured slot payments through the
trace. In particular, all pre-existing LP claims increase by their pro
rata share of this income, in addition to the underlying lending accrual.
The last identity uses common denominator lpUnits times the ray scale. -/
theorem amAmm_harberger_rent_monotone_lp_index (t : LeaseTerms) (s : LeaseState n)
    (ops : List (LeaseAction n)) (terms : leaseTermsOk t = true) :
    let z := runLease t s ops
    0 < t.lpUnits ∧ leaseTotal z = leaseTotal s ∧
    z.lpAssets = s.lpAssets + leaseRevenue t s ops ∧
    s.lpAssets * t.lpUnits ≤ z.lpAssets * t.lpUnits ∧
    ∀ (u early late : Nat), early ≤ late →
      u * seniorValueRay late z.lpAssets = u * seniorValueRay early s.lpAssets +
        u * (s.lpAssets * (late - early) + seniorValueRay late (leaseRevenue t s ops)) := by
  have accum : leaseTotal (runLease t s ops) = leaseTotal s ∧
      (runLease t s ops).lpAssets = s.lpAssets + leaseRevenue t s ops := by
    induction ops generalizing s with
    | nil => exact ⟨rfl,rfl⟩
    | cons op tail ih =>
      obtain ⟨bal, paid⟩ := ih (leaseStep t s op.bid op.quote)
      refine ⟨bal.trans (amAmm_rent_conserved _ _ _ _), paid.trans ?_⟩
      let z := leaseStep t s op.bid op.quote
      change s.lpAssets + seatRent s.active + leaseRevenue t z tail =
        s.lpAssets + leaseRevenueFrom t z tail (0 + seatRent s.active)
      rw [Nat.add_assoc, Nat.add_comm 0, revenue_shift]
      rfl
  refine ⟨(of_decide_eq_true terms).2.2.1, accum.1, accum.2, ?_, ?_⟩
  · rw [accum.2]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · intro u early late growth
    rw [accum.2, seniorValueRay_add, senior_earns early late s.lpAssets growth,
      Nat.add_assoc, Nat.mul_add]

/-- The manager and rent already promised i slots ahead. -/
@[expose] def bookedAt (plan : List (Option (RentSeat n))) : Nat → Option (RentSeat n)
  | 0 => plan.head?.join
  | i+1 => bookedAt plan.tail i

private theorem booked_before (xs : List (Option (RentSeat n)))
    (r : Option (RentSeat n)) (i : Nat) (lt : i < xs.length) :
    bookedAt (xs ++ [r]) i = bookedAt xs i := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ lt)
    | cons _ _ => rfl
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ lt)
    | cons _ tail => exact ih tail (Nat.lt_of_succ_lt_succ lt)

private theorem booked_last (xs : List (Option (RentSeat n))) (r : RentSeat n) :
    bookedAt (xs ++ [some r]) xs.length = some r := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Every previously booked seat runs in order, regardless of new bids. -/
theorem amAmm_booked_slots_immutable (t : LeaseTerms) (s : LeaseState n)
    (ops : List (LeaseAction n)) (within : ops.length < s.plan.length) :
    (runLease t s ops).active = bookedAt s.plan ops.length := by
  induction ops generalizing s with
  | nil => exact LeaseCalendar.current_view s.calendar
  | cons op tail ih =>
    cases hp : s.plan with
    | nil => rw [hp] at within; exact False.elim (Nat.not_lt_zero _ within)
    | cons r rs =>
      rw [List.length_cons, hp, List.length_cons] at within
      have lt := Nat.lt_of_succ_lt_succ within
      let z := leaseStep t s op.bid op.quote
      have zz : z.plan = rs ++ [(reserveSeat (leaseOffer t s op.bid).2).1] := by
        exact (LeaseCalendar.step_view _ _).trans (by
          change s.plan.tail ++ _ = _
          rw [hp]; rfl)
      have h : tail.length < z.plan.length := by
        rw [zz, List.length_append]
        exact Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)
      change (runLease t z tail).active = _
      rw [ih _ h, zz, booked_before _ _ _ lt]
      rfl

private theorem admitted_ticket {t : LeaseTerms} {s : LeaseState n} {b : RentBid n}
    (admit : leaseAdmitted t s b = true) :
    (reserveSeat (leaseOffer t s (some b)).2).1 = some b.seat := by
  have bounds := Bool.and_eq_true_iff.mp admit
  have pos := Nat.lt_of_lt_of_le (of_decide_eq_true bounds.1).1
    (of_decide_eq_true bounds.2).2.1
  simp only [leaseOffer, admit, ↓reduceIte]
  cases hb : b.slots with
  | zero => rw [hb] at pos; exact False.elim (Nat.lt_irrefl _ pos)
  | succ k =>
    cases k <;> simp only [reserveSeat, hb]

/-- Suppose a funded competitive bid gets included after at most C < K
slots. No subsequent bids, fee changes or manager silences can postpone
its first active slot. Absolute time is measured since submission, assuming
the ledger advances once per slot, including when no bid is broadcast. -/
theorem amAmm_censorship_bounded_takeover (t : LeaseTerms) (s : LeaseState n)
    (b : RentBid n) (q : Option (Fin n × Nat × Nat))
    (earlier later : List (LeaseAction n)) (c : Nat)
    (inclusion : earlier.length ≤ c) (bound : c < t.delay)
    (admit : leaseAdmitted t (runLease t s earlier) b = true)
    (advance : later.length + 1 = t.delay) :
    let ops := earlier ++ ⟨some b,q⟩ :: later
    let z := runLease t s ops
    z.active = some b.seat ∧ ops.length = earlier.length + t.delay ∧
    ops.length ≤ c + t.delay ∧ ops.length < 2 * t.delay ∧
    b.seat.rate * t.delay ≤ b.deposit ∧
    ∀ bid fees, (leaseStep t z bid fees).lpAssets = z.lpAssets + b.seat.rate := by
  let y := runLease t s earlier
  let x := leaseStep t y (some b) q
  have gate := of_decide_eq_true (Bool.and_eq_true_iff.mp admit).2
  have len : y.plan.length = t.delay := y.calendar.sized.trans gate.1
  have ht : y.plan.tail.length = later.length := by
    rw [List.length_tail, len, ← advance, Nat.add_sub_cancel]
  have hz : x.plan = y.plan.tail ++ [some b.seat] := by
    have eq := LeaseCalendar.step_view y.calendar (reserveSeat (leaseOffer t y (some b)).2).1
    exact eq.trans (by rw [admitted_ticket admit]; rfl)
  have active : (runLease t s (earlier ++ ⟨some b,q⟩ :: later)).active = some b.seat := by
    rw [runLease, List.foldl_append, List.foldl_cons]
    change (runLease t x later).active = _
    have covered : later.length < x.plan.length := by
      rw [hz, List.length_append, ht]
      exact Nat.lt_succ_self _
    rw [amAmm_booked_slots_immutable _ _ _ covered, hz, ← ht, booked_last]
  have elapsed : (earlier ++ ⟨some b,q⟩ :: later).length = earlier.length + t.delay := by
    rw [List.length_append, List.length_cons, advance]
  refine ⟨active, elapsed, ?_, ?_, Nat.mul_le_mul_left _ gate.2.1, ?_⟩
  · rw [elapsed]
    exact Nat.add_le_add_right inclusion _
  · rw [elapsed, Nat.two_mul]
    exact Nat.add_lt_add_right (Nat.lt_of_le_of_lt inclusion bound) _
  · intro bid fees
    dsimp only [leaseStep]
    rw [active]; rfl

/-! ## Directional manager fees and constant-product settlement

Orient the pair so the taker always spends the first asset. The boolean
selects the fee direction in the canonical listing. The two reserves have
distinct asset ids. The ledger pays any manager receipt in the input asset.
At idle slots the same fee stays in the pool. -/

@[expose] def LeaseState.bps (s : LeaseState n) (buy : Bool) :=
  if buy then s.fees.1 else s.fees.2

private theorem fee_bounds {t : LeaseTerms} (seat : Option (RentSeat n))
    (quote : Option (Fin n × Nat × Nat)) (ok : leaseTermsOk t = true) :
    let f := leaseFees t seat quote
    t.floorBps ≤ f.1 ∧ f.1 ≤ t.capBps ∧ t.floorBps ≤ f.2 ∧ f.2 ≤ t.capBps := by
  have le := (of_decide_eq_true ok).2.2.2.1
  have base := And.intro (Nat.le_refl t.floorBps) (And.intro le
    (And.intro (Nat.le_refl t.floorBps) le))
  cases seat with
  | none => exact base
  | some seat =>
    cases quote with
    | none => exact base
    | some q =>
      obtain ⟨signer,buy,sell⟩ := q
      simp only [leaseFees]
      split
      · next bounds => exact bounds.2
      · exact base

theorem amAmm_directional_cap (t : LeaseTerms) (s : LeaseState n)
    (ops : List (LeaseAction n)) (terms : leaseTermsOk t = true)
    (initial : ∀ d, t.floorBps ≤ s.bps d ∧ s.bps d ≤ t.capBps) (d : Bool) :
    let f := (runLease t s ops).bps d
    t.floorBps ≤ f ∧ f ≤ t.capBps ∧ f < 10000 := by
  have band : t.floorBps ≤ (runLease t s ops).bps d ∧
      (runLease t s ops).bps d ≤ t.capBps := by
    induction ops generalizing s with
    | nil => exact initial d
    | cons op tail ih =>
      refine ih (leaseStep t s op.bid op.quote) ?_
      intro dir
      have b := fee_bounds (leaseStep t s op.bid op.quote).active op.quote terms
      cases dir
      · exact b.2.2
      · exact ⟨b.1,b.2.1⟩
  exact ⟨band.1,band.2,Nat.lt_of_le_of_lt band.2 (of_decide_eq_true terms).2.2.2.2⟩

/-- The order of the two fee directions is authenticated with the signer. -/
theorem amAmm_fee_authorized (t : LeaseTerms) (s : LeaseState n)
    (bid : Option (RentBid n)) (q : Option (Fin n × Nat × Nat)) :
    let z := leaseStep t s bid q
    z.fees = (t.floorBps, t.floorBps) ∨
      ∃ r, z.active = some r ∧ q = some (r.manager, z.fees) := by
  let z := leaseStep t s bid q
  change leaseFees t z.active q = _ ∨ ∃ r, z.active = some r ∧
    q = some (r.manager, leaseFees t z.active q)
  cases z.active with
  | none => exact .inl rfl
  | some seat =>
    cases q with
    | none => exact .inl rfl
    | some q =>
      obtain ⟨signer,buy,sell⟩ := q
      simp only [leaseFees]
      split
      · next h => exact .inr ⟨seat,rfl,congrArg (fun i => some (i,buy,sell)) h.1⟩
      · exact .inl rfl

@[expose] def leaseFeeSplit (s : LeaseState n) (buy : Bool) (input : ShareAmount) :
    ShareAmount × ShareAmount × Option (Fin n) :=
  let fee := input * s.bps buy / 10000
  (input - fee, fee, s.active.map RentSeat.manager)

structure LeaseFill (n : Nat) where
  poolIn : ShareAmount
  poolOut : ShareAmount
  clientIn : ShareAmount
  clientOut : ShareAmount
  manager : Option (Fin n)
  payout : ShareAmount
  deriving DecidableEq, Repr

/-- Check the exact largest integral output. Even at idle slots the taker
quote uses the post-fee input. Any retained fee increases pool liquidity. -/
@[expose] def leaseSwap (s : LeaseState n) (buy : Bool)
    (x y pay get gross out : ShareAmount) : Option (LeaseFill n) :=
  let p := leaseFeeSplit s buy gross
  if s.bps buy < 10000 ∧ 0 < x ∧ gross ≤ pay ∧ 0 < out ∧ out < y ∧
      x*y ≤ (x + p.1) * (y - out) ∧ (x + p.1) * (y - out - 1) < x*y then
    let fee := if p.2.2.isSome then p.2.1 else 0
    some ⟨x + (gross - fee), y - out, pay - gross, get + out, p.2.2, fee⟩
  else none

/-- Conservation includes the manager's separate, directed fee receipt.
Each underlying claim is preserved at its own senior index. -/
theorem amAmm_swap_funded {s : LeaseState n} {buy : Bool}
    {x y pay get gross out : ShareAmount} {z : LeaseFill n}
    (ok : leaseSwap s buy x y pay get gross out = some z) :
    let f := gross * s.bps buy / 10000
    z.manager = s.active.map RentSeat.manager ∧
    z.payout = (if z.manager.isSome then f else 0) ∧
    z.poolIn + z.payout + z.clientIn = x + pay ∧ z.poolOut + z.clientOut = y + get ∧
    x*y ≤ z.poolIn*z.poolOut ∧ (x + (gross - f)) * (z.poolOut - 1) < x*y ∧
    ∀ i j, seniorValueRay i z.poolIn + seniorValueRay i z.payout +
        seniorValueRay i z.clientIn = seniorValueRay i x + seniorValueRay i pay ∧
      seniorValueRay j z.poolOut + seniorValueRay j z.clientOut =
        seniorValueRay j y + seniorValueRay j get := by
  unfold leaseSwap at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    let p := leaseFeeSplit s buy gross
    let fee := if p.2.2.isSome then p.2.1 else 0
    have le : fee ≤ p.2.1 := by unfold fee; split; exact Nat.le_refl _; exact Nat.zero_le _
    have funded : p.2.1 ≤ gross := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm gross]
      exact Nat.mul_le_mul_right gross (Nat.le_of_lt h.1)
    have a : x + (gross - fee) + fee + (pay - gross) = x + pay := by
      rw [Nat.add_assoc x, Nat.sub_add_cancel (Nat.le_trans le funded),
        Nat.add_assoc, Nat.add_sub_of_le h.2.2.1]
    have b : y - out + (get + out) = y + get := by
      rw [Nat.add_comm get, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt h.2.2.2.2.1)]
    refine ⟨rfl,rfl,a,b,?_,h.2.2.2.2.2.2,?_⟩
    · exact Nat.le_trans h.2.2.2.2.2.1 (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.sub_le_sub_left le gross) x))
    · intro i j
      rw [← seniorValueRay_add, ← seniorValueRay_add, ← seniorValueRay_add i x,
        ← seniorValueRay_add, ← seniorValueRay_add j y]
      exact ⟨congrArg (seniorValueRay i) a,congrArg (seniorValueRay j) b⟩
  · cases ok

/-- A first manager prepays four slots. A raise one slot later refunds
three slots without moving the existing booking. An underfunded third
raise fails. A foreign signer cannot set the second manager's fees. -/
theorem amAmm_rolling_witness :
    let t : LeaseTerms := ⟨2,2,10,100,300⟩
    let s : LeaseState 2 := startLease t (fun _ => 30) 100
    let b : RentBid 2 := ⟨⟨0,3⟩,4⟩
    let a := leaseStep t s (some b) none
    let r : RentBid 2 := ⟨⟨1,5⟩,2⟩
    let z := leaseStep t a (some r) (some (0,200,300))
    let bad : RentBid 2 := ⟨⟨0,7⟩,4⟩
    let w := leaseStep t z (some bad) (some (0,300,200))
    leaseTermsOk t = true ∧ leaseAdmitted t s b = true ∧
    leaseAdmitted t a r = true ∧ leaseAdmitted t z bad = false ∧
    z.liquid 0 = 27 ∧ z.liquid 1 = 20 ∧ z.active = some b.seat ∧ z.fees = (200,300) ∧
    w.active = some r.seat ∧ w.fees = (100,100) ∧ w.lpAssets = 103 ∧
    leaseSwap z true 100 100 100 0 100 49 = some ⟨198,51,0,49,some 0,2⟩ ∧
    leaseSwap s true 100 100 100 0 100 49 = some ⟨200,51,0,49,none,0⟩ ∧
    leaseSwap z true 100 100 100 0 100 50 = none ∧
    leaseSwap z true 100 100 100 0 100 48 = none := by decide

/-- The challenger waits a full slot for inclusion and is itself outbid.
Its promised slot and signed fee still go through. -/
theorem amAmm_preemption_witness :
    let t : LeaseTerms := ⟨2,2,10,100,300⟩
    let s : LeaseState 2 := startLease t (fun _ => 30) 100
    let b : RentBid 2 := ⟨⟨0,3⟩,4⟩
    let r : RentBid 2 := ⟨⟨1,5⟩,2⟩
    let ops : List (LeaseAction 2) :=
      [⟨none,none⟩, ⟨some b,none⟩, ⟨some r,some (0,200,300)⟩]
    let z := runLease t s ops
    z.active = some b.seat ∧ z.bps true = 200 ∧ z.bps true ≤ t.capBps ∧
    (leaseStep t z none none).lpAssets = z.lpAssets + b.seat.rate ∧
    leaseTotal z = leaseTotal s := by
  intro t s b r ops z
  have takeover := amAmm_censorship_bounded_takeover t s b none [⟨none,none⟩]
    [⟨some r,some (0,200,300)⟩] 1 (Nat.le_refl _) (by decide +revert) rfl rfl
  have cap := amAmm_directional_cap t s ops rfl
    (fun d => by cases d <;> exact ⟨Nat.le_refl _, (by decide : 100 ≤ 300)⟩) true
  exact ⟨takeover.1, rfl, cap.2.1, takeover.2.2.2.2.2 _ _,
    (amAmm_harberger_rent_monotone_lp_index t s ops rfl).2.1⟩

end Aurora.Protocol.DreggFiSpine
end
