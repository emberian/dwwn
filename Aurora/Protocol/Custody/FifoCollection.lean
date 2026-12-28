module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.ChainSealedFifoClearing
import all Aurora.Protocol.Custody.ChainSealedFifoClearing

/-!
# Collecting an accepted FIFO outcome

The signed book and the FIFO reserves account for different obligations.
The adapter below retains a private order of withdrawals from the reserve
outflow and unused input escrow. It neither issues nor redeems bearer cells.
The ledger must commit a successful update and its two transfers atomically.
-/

set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.Markets

/-- Installed before admission. Enumerate pending slots at genesis because
an arbitrary function on commitments does not support a reverse lookup of
a spend tag. JoinSplit and collection both preserve that pending table. -/
structure Venue where
  instanceId : Hash256
  base : Hash256
  cash : Hash256
  distinct : base ≠ cash
  pending : List (Hash256 × PendingNote)

@[expose] def Venue.pendingTags (v : Venue) : List Hash256 :=
  v.pending.map fun (cm, n) =>
    deriveNoteNullifier defaultCompress256 cm n.spendTag (.recipientClaim n.claimKey)

/-- A private receipt and the complete transfer instruction. No limit,
order quantity, opening packet or spending key is published by migration. -/
structure Payment where
  instanceId : Hash256
  height : Nat
  funding : Hash256
  dest : CollectionAddress
  outputAsset : Hash256
  proceeds : Nat
  inputAsset : Hash256
  refund : Nat
  deriving DecidableEq

@[expose] def payment (v : Venue) (k : Nat) (a : Admission) (r : Outcome) : Payment :=
  ⟨v.instanceId, k, a.spend.nullifierHash, a.collectTo,
    if r.source.order.isBuy then v.base else v.cash, r.proceeds,
    if r.source.order.isBuy then v.cash else v.base, r.refund⟩

/-- Keep the authenticated market, including its single Pool5 spent set.
Only the representation of the ordered payout table varies. -/
structure Store (Rows : Type) where
  venue : Venue
  market : SealedFifoMarketState
  rows : Rows

abbrev Ordered := Store (List Payment)
abbrev Indexed := Store (Array Payment)

@[expose] def start (v : Venue) (pool : Pool) (book : SignedBook) (l : NullifierLedger) :
    Ordered :=
  ⟨v, ⟨Pipeline.start pool, book, l⟩, []⟩

variable {C : Committee} {m r n : Nat}

@[expose] def includeBlock (p : Market C) (c : Chain C) (s : Ordered) : Option Ordered :=
  (includeNext p c s.market.pipeline).map fun t =>
    {s with market := {s.market with pipeline := t}}

@[expose] def tags (rows : List Payment) := rows.map fun x => x.dest.tag

/-- An old tag may already be spent, but the new JoinSplit must not consume
a live withdrawal. New tags must be fresh in the *post*-JoinSplit ledger.
The two funding and collection namespaces are disjoint across all batches. -/
@[expose] def reserve (s : Ordered) (next : NullifierLedger) (add : List Payment) : Bool :=
  let all := s.rows ++ add
  decide (tags all ++ all.map Payment.funding).Nodup &&
    (tags all).all (fun t => decide (t ∉ s.venue.pendingTags)) &&
    (tags s.rows).all (fun t => next.spent t == s.market.ledger.spent t) &&
    (tags add).all (fun t => !next.spent t)

/-- This is the settlement entry point for a collecting venue. The signed
market transition is tentative until the complete table can be installed. -/
@[expose] def settle (p : Market C) (c : Chain C) (val : FifoMarketValuation m r n)
    (s : Ordered) (xs : Packets C) (lock : Nat) (auth : DebitAuthority) : Option Ordered :=
  match settleSealedFifoMarketBatch p c val s.market xs lock auth with
  | none => none
  | some (t, rs) =>
    let k := s.market.pipeline.clearCursor
    let add := (c.batch k).zipWith (payment s.venue k) rs
    if reserve s t.ledger add then some ⟨s.venue, t, s.rows ++ add⟩ else none

/-- The claimant keeps the receipt, its global logical position and the
private opening of its destination. A request cannot redirect the output. -/
structure Evidence where
  index : Nat
  due : Payment
  key : Hash256

@[expose] def Authenticated (row : Option Payment) (w : Evidence) : Prop :=
  row = some w.due ∧ pool5Owner defaultCompress256 w.key = w.due.dest.owner

instance (row : Option Payment) (w : Evidence) : Decidable (Authenticated row w) :=
  inferInstanceAs (Decidable (row = some w.due ∧
    pool5Owner defaultCompress256 w.key = w.due.dest.owner))

variable {α : Type}

@[expose] def burn (s : Store α) (tag : Hash256) : Store α :=
  let l := s.market.ledger
  {s with market := {s.market with ledger :=
    {l with spent := fun t => l.spent t || (t == tag)}}}

private def collectAt (s : Store α) (row : Option Payment) (w : Evidence) :
    Option (Store α × Payment) :=
  if Authenticated row w ∧ s.market.ledger.spent w.due.dest.tag = false then
    some (burn s w.due.dest.tag, w.due)
  else none

/-- Count constructor inspections on the actual list walk, including a
terminal nil on a miss. The array uses a single bounds-checked probe. -/
@[expose] def walk : List Payment → Nat → Option Payment × Nat
  | [], _ => (none, 1)
  | x :: _, 0 => (some x, 1)
  | _ :: xs, i+1 =>
    let (row, cost) := walk xs i
    (row, cost+1)

theorem walk_spec (rows : List Payment) (i : Nat) :
    walk rows i = (rows[i]?, min i rows.length + 1) := by
  induction rows generalizing i with
  | nil => simp [walk]
  | cons a rows ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [walk, ih, List.getElem?_cons_succ, List.length_cons]
      simp only [Nat.succ_min_succ]

def collectOrdered (s : Ordered) (w : Evidence) :=
  collectAt s (walk s.rows w.index).1 w

def collect (s : Indexed) (w : Evidence) :=
  collectAt s s.rows[w.index]? w

theorem ordered_rule (s : Ordered) (w : Evidence) :
    collectOrdered s w =
      if Authenticated s.rows[w.index]? w ∧ s.market.ledger.spent w.due.dest.tag = false then
        some (burn s w.due.dest.tag, w.due) else none := by
  rw [collectOrdered, walk_spec]; rfl

/-- There is no state update or payout on any failed check. -/
@[expose] def attempt (s : Store α) (result : Option (Store α × Payment)) :
    Store α × Option Payment :=
  match result with
  | none => (s, none)
  | some (t, pay) => (t, some pay)

theorem collect_iff (s t : Indexed) (w : Evidence) (pay : Payment) :
    collect s w = some (t, pay) ↔
      Authenticated s.rows[w.index]? w ∧ s.market.ledger.spent w.due.dest.tag = false ∧
      t = burn s w.due.dest.tag ∧ pay = w.due := by
  unfold collect collectAt
  split
  · next h => simp only [Option.some.injEq, Prod.mk.injEq, h.1, h.2, true_and, eq_comm]
  · next h =>
    exact iff_of_false (by intro e; cases e) (fun g => h ⟨g.1, g.2.1⟩)

theorem collect_refused (s : Indexed) (w : Evidence) :
    attempt s (collect s w) = (s, none) ↔
      ¬ (Authenticated s.rows[w.index]? w ∧ s.market.ledger.spent w.due.dest.tag = false) := by
  unfold collect collectAt
  split
  · next h => exact iff_of_false (by intro e; cases congrArg Prod.snd e) (fun g => g h)
  · next h => exact iff_of_true rfl h

/-- A collection cannot be repeated through another index or another key.
No other tag changes, and neither the book nor the pool moves again. -/
theorem collected (s t : Indexed) (w : Evidence) (pay : Payment)
    (ok : collect s w = some (t, pay)) :
    t.market.book = s.market.book ∧ t.market.pipeline = s.market.pipeline ∧
    t.rows = s.rows ∧ t.market.ledger.spent pay.dest.tag = true ∧
    (∀ u : Evidence, u.due.dest.tag = pay.dest.tag → collect t u = none) ∧
    ∀ tag, tag ≠ pay.dest.tag → t.market.ledger.spent tag = s.market.ledger.spent tag := by
  obtain ⟨_, _, rfl, rfl⟩ := (collect_iff s t w pay).mp ok
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [burn, beq_self_eq_true, Bool.or_true]
  · intro u e
    simp only [collect, collectAt, burn, e, beq_self_eq_true, Bool.or_true,
      Bool.true_eq_false, and_false, ↓reduceIte]
  · intro tag h
    simp only [burn, beq_eq_false_iff_ne.mpr h, Bool.or_false]

/-! ## Provenance in a reachable market -/

/-- Positions are derived only from the signed FIFO entry point. Include
arbitrary earlier settlements and collections in the old implementation. -/
inductive History (p : Market C) (c : Chain C) (g : Pool) : Ordered → Prop
  | initial (v : Venue) (b root spent now nextLeaf) :
      History p c g (start v g b ⟨root, spent, now, fun cm => List.lookup cm v.pending, nextLeaf⟩)
  | included {s t} (prev : History p c g s) (ok : includeBlock p c s = some t) :
      History p c g t
  | settled {s t m r n} (prev : History p c g s)
      (val : FifoMarketValuation m r n) (xs : Packets C) (lock : Nat) (auth : DebitAuthority)
      (ok : settle p c val s xs lock auth = some t) : History p c g t
  | paid {s t w q} (prev : History p c g s) (ok : collectOrdered s w = some (t, q)) :
      History p c g t

variable {p : Market C} {c : Chain C} {g : Pool}

/-- Count actual admissions, including zero for an empty physical batch. -/
@[expose] def frontier (c : Chain C) : Nat → Nat
  | 0 => 0
  | k+1 => frontier c k + (c.batch k).length

/-- The funded position at a logical index is also located within its
physical batch. The witness includes the actual signed run, reservation,
guarded opening, source and settlement, even after subsequent claims. -/
def Issued (law : OpeningLaw p) (c : Chain C) (g : Pool) (v : Venue)
    (i : Nat) (q : Payment) : Prop :=
  ∃ (s t : SealedFifoMarketState) (m r n : Nat) (val : FifoMarketValuation m r n)
    (xs : Packets C) (lock : Nat) (auth : DebitAuthority) (rs : List Outcome)
    (j : Nat) (a : Admission) (o : Outcome),
    let k := s.pipeline.clearCursor
    ValidRun p c g s.pipeline ∧
    settleSealedFifoMarketBatch p c val s xs lock auth = some (t, rs) ∧
    t.book.home.lockedCollateral = lock ∧ t.book.signedNet = 0 ∧
    applyPool5JoinSplit s.ledger (val.tx s.book s.pipeline.pool rs) = some t.ledger ∧
    i = frontier c k + j ∧ (c.batch k)[j]? = some a ∧ rs[j]? = some o ∧
    p.verifySpend k a = true ∧ o.source = law.decode k a ∧
    law.reserved a.spend.nullifierHash = some (o.source.order.isBuy, o.source.escrow) ∧
    o.SettledAt s.pipeline.pool.price ∧ q = payment v k a o

structure Facts (law : OpeningLaw p) (c : Chain C) (g : Pool) (s : Ordered) : Prop where
  run : ValidRun p c g s.market.pipeline
  pending : s.market.ledger.pending = fun cm => List.lookup cm s.venue.pending
  width : s.rows.length = frontier c s.market.pipeline.clearCursor
  unique : (tags s.rows).Nodup
  apart : ∀ t ∈ tags s.rows, t ∉ s.venue.pendingTags
  issued : ∀ i q, s.rows[i]? = some q → Issued law c g s.venue i q

theorem settle_iff (p : Market C) (c : Chain C) (val : FifoMarketValuation m r n)
    (s t : Ordered) (xs : Packets C) (lock : Nat) (auth : DebitAuthority) :
    settle p c val s xs lock auth = some t ↔
      ∃ z rs, let k := s.market.pipeline.clearCursor
              let add := (c.batch k).zipWith (payment s.venue k) rs
              settleSealedFifoMarketBatch p c val s.market xs lock auth = some (z, rs) ∧
              reserve s z.ledger add = true ∧ t = ⟨s.venue, z, s.rows ++ add⟩ := by
  constructor
  · intro ok
    unfold settle at ok
    split at ok
    · cases ok
    · rename_i z rs h
      dsimp only at ok
      split at ok
      · rename_i fresh
        exact ⟨z, rs, h, fresh, (Option.some.inj ok).symm⟩
      · cases ok
  · rintro ⟨z, rs, run, fresh, rfl⟩
    simp only [settle, run, fresh, ↓reduceIte]

theorem signed_refusal (p : Market C) (c : Chain C) (val : FifoMarketValuation m r n)
    (s : Ordered) (xs : Packets C) (lock : Nat) (auth : DebitAuthority)
    (bad : settleSealedFifoMarketBatch p c val s.market xs lock auth = none) :
    (settle p c val s xs lock auth).getD s = s ∧
    trySettleSealedFifoMarketBatch p c val s.market xs lock auth = (s.market, []) := by
  exact ⟨by rw [settle, bad]; rfl,
    (trySettleSealedFifoMarketBatch_atomic p c val s.market xs lock auth).1 bad⟩

private theorem afterSettlement (law : OpeningLaw p) {s t : Ordered}
    (prev : Facts law c g s) (val : FifoMarketValuation m r n) (xs : Packets C)
    (lock : Nat) (auth : DebitAuthority) (ok : settle p c val s xs lock auth = some t) :
    Facts law c g t := by
  obtain ⟨z, rs, accept, safe, rfl⟩ := (settle_iff p c val s t xs lock auth).mp ok
  let k := s.market.pipeline.clearCursor
  let add := (c.batch k).zipWith (payment s.venue k) rs
  obtain ⟨⟨_, ready, run, cursor, _, exactRun, src, _, _⟩,
      ⟨_, _, locked, _⟩, ⟨net, _, _, _, _, _, _, _, _, _, joined⟩⟩ :=
    settleSealedFifoMarketBatch_sound law g c val s.market z xs lock auth rs prev.run accept
  have pending := (applyPool5JoinSplit_effects defaultCompress256 _ _ _ joined).2.2.2.1
  simp only [reserve, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at safe
  have len : rs.length = (c.batch k).length := by
    simpa only [List.length_map, OpeningLaw.book] using congrArg List.length src
  refine ⟨run, pending.trans prev.pending, ?_, (List.nodup_append.mp safe.1.1.1).1,
    safe.1.1.2, ?_⟩
  · change (s.rows ++ add).length = frontier c z.pipeline.clearCursor
    rw [cursor, frontier, List.length_append, prev.width]
    simp only [add, List.length_zipWith, len, Nat.min_self, k]
  · intro i q found
    change (s.rows ++ add)[i]? = some q at found
    by_cases early : i < s.rows.length
    · rw [List.getElem?_append_left early] at found
      exact prev.issued i q found
    rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at found
    let j := i - s.rows.length
    change ((c.batch k).zipWith (payment s.venue k) rs)[j]? = some q at found
    rw [List.getElem?_zipWith] at found
    cases ha : (c.batch k)[j]? with
    | none => rw [ha] at found; cases found
    | some a =>
      cases ho : rs[j]? with
      | none => rw [ha, ho] at found; cases found
      | some o =>
        rw [ha, ho] at found
        have source := congrArg (fun ls => ls[j]?) src
        change (rs.map Outcome.source)[j]? = ((c.batch k).map (law.decode k))[j]? at source
        rw [List.getElem?_map, List.getElem?_map, ha, ho] at source
        have eq : o.source = law.decode k a := Option.some.inj source
        have verified := ((certified_spec p c k ready.1).2.2.1 a
          (List.mem_iff_getElem?.mpr ⟨j, ha⟩)).2
        have paid := (settleBatch_no_loss (logical g (law.book c) k) (law.book c k)).2
        have ordered : rs = (settleBatch (logical g (law.book c) k) (law.book c k)).2 :=
          congrArg Prod.snd exactRun
        refine ⟨s.market, z, m, r, n, val, xs, lock, auth, rs, j, a, o, prev.run, accept,
          locked, net, joined, ?_, ha, ho, verified, eq, ?_, ?_, (Option.some.inj found).symm⟩
        · rw [← prev.width]
          exact (Nat.add_sub_of_le (Nat.le_of_not_lt early)).symm
        · rw [eq]; exact law.funded k a verified
        · rw [(prev.run.reachable law).pool_eq]
          exact paid o (by rw [← ordered]; exact List.mem_iff_getElem?.mpr ⟨j, ho⟩)

theorem History.facts (law : OpeningLaw p) {s : Ordered} (h : History p c g s) :
    Facts law c g s := by
  induction h with
  | initial v b root spent now nextLeaf =>
    exact ⟨.start, rfl, rfl, .nil, by simp [tags, start], by simp [start]⟩
  | included _ ok ih =>
    obtain ⟨t, inc, rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨.includeBlock ih.run inc, ih.pending, ?_, ih.unique, ih.apart, ih.issued⟩
    unfold includeNext at inc
    split at inc
    · cases inc; exact ih.width
    · cases inc
  | settled _ val xs lock auth ok ih => exact afterSettlement law ih val xs lock auth ok
  | paid _ ok ih =>
    unfold collectOrdered collectAt at ok
    split at ok
    · cases ok
      exact ⟨ih.run, ih.pending, ih.width, ih.unique, ih.apart, ih.issued⟩
    · cases ok

/-- The converse direction to provenance. No funded admission disappears
in the zip, and the first receipt for it is fresh in the post-signed ledger.
An older collection keeps its precise status across this settlement. -/
theorem recorded (law : OpeningLaw p) {s t : Ordered} (history : History p c g s)
    (val : FifoMarketValuation m r n) (xs : Packets C) (lock : Nat) (auth : DebitAuthority)
    (ok : settle p c val s xs lock auth = some t) :
    let k := s.market.pipeline.clearCursor
    (∀ tag ∈ tags s.rows, t.market.ledger.spent tag = s.market.ledger.spent tag) ∧
    ∀ j a, (c.batch k)[j]? = some a →
      ∃ o, (settleBatch s.market.pipeline.pool (law.book c k)).2[j]? = some o ∧
        o.source = law.decode k a ∧ o.SettledAt s.market.pipeline.pool.price ∧
        t.rows[frontier c k + j]? = some (payment s.venue k a o) ∧
        t.market.ledger.spent a.collectTo.tag = false := by
  intro k
  obtain ⟨z, rs, accept, safe, rfl⟩ := (settle_iff p c val s t xs lock auth).mp ok
  have facts := history.facts law
  obtain ⟨⟨_, _, _, _, _, exactRun, src, _⟩, _⟩ :=
    settleSealedFifoMarketBatch_sound law g c val s.market z xs lock auth rs facts.run accept
  have ordered : rs = (settleBatch s.market.pipeline.pool (law.book c k)).2 := by
    rw [(facts.run.reachable law).pool_eq]
    exact congrArg Prod.snd exactRun
  simp only [reserve, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe
  refine ⟨safe.1.2, ?_⟩
  intro j a ha
  have source := congrArg (fun ls => ls[j]?) src
  change (rs.map Outcome.source)[j]? = ((c.batch k).map (law.decode k))[j]? at source
  rw [List.getElem?_map, List.getElem?_map, ha, Option.map_some] at source
  obtain ⟨o, ho, eq⟩ := Option.map_eq_some_iff.mp source
  have found : ((c.batch k).zipWith (payment s.venue k) rs)[j]? =
      some (payment s.venue k a o) := by
    rw [List.getElem?_zipWith, ha, ho]
  have pos : frontier c k = s.rows.length := facts.width.symm
  refine ⟨o, ordered ▸ ho, eq, (settleBatch_no_loss s.market.pipeline.pool (law.book c k)).2 o ?_, ?_, ?_⟩
  · rw [← ordered]; exact List.mem_iff_getElem?.mpr ⟨j, ho⟩
  · dsimp only
    rw [pos, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact found
  · exact safe.2 _ (List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨j, found⟩, rfl⟩)

/-- The recipient and reclaim branches have the same tag, so exclusion
against the pending table covers either direction. -/
theorem Facts.pending_apart (law : OpeningLaw p) {s : Ordered} (f : Facts law c g s)
    (q : Payment) (mem : q ∈ s.rows) (cm : Hash256) (a : PendingNote)
    (present : s.market.ledger.pending cm = some a) (path : NoteClaimPath) :
    q.dest.tag ≠ deriveNoteNullifier defaultCompress256 cm a.spendTag path := by
  rw [f.pending] at present
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp present
  intro same
  apply f.apart q.dest.tag (List.mem_map.mpr ⟨q, mem, rfl⟩)
  exact List.mem_map.mpr ⟨(cm, a), by rw [eq]; exact List.mem_append_right _ (.head _), same.symm⟩

theorem Facts.separate (law : OpeningLaw p) {s : Ordered} (f : Facts law c g s)
    {a b : Evidence} (ha : Authenticated s.rows[a.index]? a)
    (hb : Authenticated s.rows[b.index]? b) (ne : a.index ≠ b.index) :
    a.due.dest.tag ≠ b.due.dest.tag := by
  have read (w : Evidence) (ok : Authenticated s.rows[w.index]? w) :
      (tags s.rows)[w.index]? = some w.due.dest.tag := by
    rw [tags, List.getElem?_map, ok.1]; rfl
  obtain ⟨ia, ea⟩ := List.getElem?_eq_some_iff.mp (read a ha)
  obtain ⟨ib, eb⟩ := List.getElem?_eq_some_iff.mp (read b hb)
  exact fun eq => ne (List.nodup_iff_eq_of_getElem_eq.mp f.unique _ _ ia ib
    (ea.trans (eq.trans eb.symm)))

@[expose] def index (s : Ordered) : Indexed := ⟨s.venue, s.market, s.rows.toArray⟩

@[expose] def unpack (s : Indexed) : Ordered := ⟨s.venue, s.market, s.rows.toList⟩

@[simp] theorem unpack_index (s : Ordered) : unpack (index s) = s := by
  simp only [unpack, index, List.toList_toArray]

/-- Exact agreement even on missing, forged or already used receipts. -/
theorem collect_index (s : Ordered) (w : Evidence) :
    collect (index s) w = (collectOrdered s w).map (fun (t, q) => (index t, q)) := by
  simp only [collect, collectOrdered, collectAt, index, walk_spec, List.getElem?_toArray]
  split <;> rfl

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection
end
