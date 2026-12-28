module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoClaimJournal
import all Aurora.Protocol.Markets.SignedRightsAndHullClearing

/-!
# Continuing signed settlement with an installed FIFO journal

The issuance base and the complete committed prefix are separate. Advance
the base and retain the prefix. Recovery must then give the same state as
advancing the live market after those withdrawals.
-/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.Markets

/-- The inclusion is tentative until the signed head settlement and
reservation succeed. Claim lookup remains indexed between batches. -/
@[expose] def advance {C : Committee} {m r n : Nat} (p : Market C) (c : Chain C)
    (val : FifoMarketValuation m r n) (base : Indexed) (xs : Packets C)
    (lock : Nat) (auth : DebitAuthority) : Option Indexed := do
  let ready ← includeBlock p c (unpack base)
  let updated ← settle p c val ready xs lock auth
  return index updated

variable {C : Committee} {m r n : Nat} {p : Market C} {c : Chain C}
  {val : FifoMarketValuation m r n} {base next live : Indexed} {xs : Packets C}
  {lock : Nat} {auth : DebitAuthority} {g : Pool} {prior : List Nat}

theorem advance_iff :
    advance p c val base xs lock auth = some next ↔
      ∃ ready, includeBlock p c (unpack base) = some ready ∧
        settle p c val ready xs lock auth = some (unpack next) := by
  constructor
  · intro ok
    obtain ⟨ready, inc, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨done, paid, eq⟩ := Option.bind_eq_some_iff.mp rest
    have e : index done = next := Option.some.inj eq
    subst next
    exact ⟨_, inc, by rw [unpack_index, paid]⟩
  · rintro ⟨ready, inc, paid⟩
    simp only [advance, inc, bind, Option.bind_some, paid, index_unpack, pure]

theorem advance_refused :
    advance p c val base xs lock auth = none ↔
      includeBlock p c (unpack base) = none ∨
      ∃ ready, includeBlock p c (unpack base) = some ready ∧
        settle p c val ready xs lock auth = none := by
  cases inc : includeBlock p c (unpack base) with
  | none => simp [advance, inc]
  | some ready =>
    cases paid : settle p c val ready xs lock auth <;> simp [advance, inc, paid]

/-- The trusted parent and the successful transition suffice to recover
the full provenance of the new issuance table. -/
theorem advance_history (history : History p c g (unpack base))
    (ok : advance p c val base xs lock auth = some next) :
    History p c g (unpack next) := by
  obtain ⟨ready, inc, paid⟩ := advance_iff.mp ok
  exact .settled (.included history inc) val xs lock auth paid

/-- The prefix and its tag states are enforced by the settlement guard
even without an opening law or a reachability assumption. -/
theorem advance_frame (ok : advance p c val base xs lock auth = some next) :
    next.venue = base.venue ∧
    (∃ add, next.rows.toList = base.rows.toList ++ add ∧
      ∀ tag ∈ tags add, next.market.ledger.spent tag = false) ∧
    ∀ tag ∈ tags base.rows.toList,
      next.market.ledger.spent tag = base.market.ledger.spent tag := by
  obtain ⟨ready, inc, paid⟩ := advance_iff.mp ok
  obtain ⟨pipe, _, rfl⟩ := Option.map_eq_some_iff.mp inc
  obtain ⟨z, rs, _, safe, eq⟩ := (settle_iff _ _ _ _ _ _ _ _).mp paid
  simp only [reserve, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe
  have e := congrArg index eq
  rw [index_unpack] at e
  subst next
  exact ⟨rfl, ⟨_, List.toList_toArray, safe.2⟩, safe.1.2⟩

theorem advance_old {i : Nat} {q : Payment}
    (ok : advance p c val base xs lock auth = some next) (row : base.rows[i]? = some q) :
    next.rows[i]? = some q ∧
      next.market.ledger.spent q.dest.tag = base.market.ledger.spent q.dest.tag := by
  obtain ⟨_, ⟨_, rows, _⟩, frame⟩ := advance_frame ok
  rw [← Array.getElem?_toList] at row
  refine ⟨?_, frame _ (List.mem_map.mpr ⟨q, List.mem_iff_getElem?.mpr ⟨i, row⟩, rfl⟩)⟩
  rw [← Array.getElem?_toList, rows,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).choose, row]

/-- Every admission in the cleared head gets its exact new global index.
This also rules out a vacuous extension on a nonempty batch. -/
theorem advance_recorded (law : OpeningLaw p) (history : History p c g (unpack base))
    (ok : advance p c val base xs lock auth = some next) :
    let k := base.market.pipeline.clearCursor
    ∀ j a, (c.batch k)[j]? = some a →
      ∃ o, (settleBatch base.market.pipeline.pool (law.book c k)).2[j]? = some o ∧
        o.source = law.decode k a ∧ o.SettledAt base.market.pipeline.pool.price ∧
        next.rows[base.rows.size + j]? = some (payment base.venue k a o) ∧
        next.market.ledger.spent a.collectTo.tag = false := by
  obtain ⟨ready, inc, paid⟩ := advance_iff.mp ok
  have issued := (recorded law (.included history inc) val xs lock auth paid).2
  obtain ⟨pipe, step, rfl⟩ := Option.map_eq_some_iff.mp inc
  unfold includeNext at step
  split at step
  · cases step
    have width := (history.facts law).width
    simp only [unpack, Array.length_toList] at width
    intro k j a ha
    obtain ⟨o, pos, src, settled, found, unused⟩ := issued j a ha
    refine ⟨o, pos, src, settled, ?_, unused⟩
    rw [← Array.getElem?_toList, width]
    exact found
  · contradiction

/-! ## Commuting an old collection with the signed transition -/

/-- The guard on the *post*-JoinSplit ledger rules out the collection
tag at every input. Thus the same spend checks pass after burning it.
Output insertion is unchanged, and the two updates to the spent function
commute pointwise. This allows arbitrary nonempty inputs and outputs. -/
private theorem join_burn {l k : NullifierLedger} {tx : Pool5JoinSplitTx} {tag : Hash256}
    (ok : applyPool5JoinSplit l tx = some k) (free : k.spent tag = false) :
    applyPool5JoinSplit {l with spent := fun t => l.spent t || (t == tag)} tx =
      some {k with spent := fun t => k.spent t || (t == tag)} := by
  obtain ⟨_, _, _, _, _, effect⟩ := applyPool5JoinSplit_effects defaultCompress256 l k tx ok
  have apart (x : Pool5Spend) (mem : x ∈ tx.inputs) : x.nullifier ≠ tag := by
    intro eq
    have used : tag ∈ tx.nullifiers := List.mem_map.mpr ⟨x, mem, eq⟩
    rw [effect, List.contains_iff_mem.mpr used, Bool.or_true] at free
    contradiction
  unfold applyPool5JoinSplit applyPool5JoinSplitWith at ok ⊢
  split at ok
  · rename_i valid
    have accept : pool5TransactionOk defaultCompress256
        {l with spent := fun t => l.spent t || (t == tag)} tx = true := by
      simp only [pool5TransactionOk, Bool.and_eq_true, List.all_eq_true] at valid ⊢
      refine ⟨⟨⟨⟨valid.1.1.1.1, ?_⟩, valid.1.1.2⟩, valid.1.2⟩, valid.2⟩
      intro x mem
      have checked := valid.1.1.1.2 x mem
      simp only [pool5SpendOk, beq_eq_false_iff_ne.mpr (apart x mem), Bool.or_false]
      exact checked
    rw [ite_eq_left accept]
    obtain ⟨root, inserted, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [inserted, Option.map_some]
    have same : (fun t => l.spent t || (t == tag) || tx.nullifiers.contains t) =
        (fun t => l.spent t || tx.nullifiers.contains t || (t == tag)) := by
      funext t
      rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (t == tag)]
    rw [same]
  · contradiction

private theorem signed_burn {a : MarketTerms m r n} {v : MarketProposal m r n} {w}
    {l k : NullifierLedger} {tx : Pool5JoinSplitTx} {b : SignedBook} {tag : Hash256}
    (ok : settleSignedMarket a v w l lock auth tx = some (b, k)) (free : k.spent tag = false) :
    settleSignedMarket a v w {l with spent := fun t => l.spent t || (t == tag)} lock auth tx =
      some (b, {k with spent := fun t => k.spent t || (t == tag)}) := by
  have joined := (settleSignedMarket_backed _ _ _ _ _ _ _ _ _ ok).2.2.2.2.2.2
  unfold settleSignedMarket at ok ⊢
  split at ok
  · rename_i sat
    rw [ite_eq_left sat]
    unfold applySignedBatch at ok ⊢
    split at ok
    · rename_i gate
      rw [ite_eq_left gate, join_burn joined free, Option.map_some]
      rw [joined, Option.map_some] at ok
      cases ok
      rfl
    · contradiction
  · contradiction

private theorem sealed_burn {s z : SealedFifoMarketState} {rs : List Outcome} {tag : Hash256}
    (ok : settleSealedFifoMarketBatch p c val s xs lock auth = some (z, rs))
    (free : z.ledger.spent tag = false) :
    settleSealedFifoMarketBatch p c val
      {s with ledger := {s.ledger with spent := fun t => s.ledger.spent t || (t == tag)}}
      xs lock auth =
      some ({z with ledger := {z.ledger with spent := fun t => z.ledger.spent t || (t == tag)}},
        rs) := by
  cases cleared : clearHead p c s.pipeline xs with
  | none => simp [settleSealedFifoMarketBatch, cleared] at ok
  | some pair =>
    obtain ⟨pipe, out⟩ := pair
    simp only [settleSealedFifoMarketBatch, cleared] at ok ⊢
    split at ok
    · rename_i gate
      rw [ite_eq_left gate]
      split at ok
      · contradiction
      · rename_i b l run
        cases ok
        rw [signed_burn run free]
    · contradiction

/-- The new batch cannot assign the burned tag to a new payment. The
old comparison is preserved by applying the same burn on both sides. -/
private theorem reserve_burn {s : Ordered} {k : NullifierLedger} {add : List Payment}
    {tag : Hash256} (safe : reserve s k add = true) (mem : tag ∈ tags s.rows) :
    reserve (burn s tag) {k with spent := fun t => k.spent t || (t == tag)} add = true := by
  simp only [reserve, burn, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at safe ⊢
  refine ⟨⟨safe.1.1, fun x hx => by rw [safe.1.2 x hx]⟩, ?_⟩
  have unique := (List.nodup_append.mp (of_decide_eq_true safe.1.1.1)).1
  rw [show tags (s.rows ++ add) = tags s.rows ++ tags add from List.map_append] at unique
  intro x hx
  have ne := Ne.symm ((List.nodup_append.mp unique).2.2 tag mem x hx)
  rw [safe.2 x hx, beq_eq_false_iff_ne.mpr ne]
  rfl

private theorem settle_burn {s t : Ordered} {tag : Hash256}
    (ok : settle p c val s xs lock auth = some t)
    (mem : tag ∈ tags s.rows) (free : s.market.ledger.spent tag = false) :
    settle p c val (burn s tag) xs lock auth = some (burn t tag) := by
  obtain ⟨z, rs, run, safe, rfl⟩ := (settle_iff _ _ _ _ _ _ _ _).mp ok
  have same := safe
  simp only [reserve, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at same
  have post := (same.1.2 tag mem).trans free
  exact (settle_iff _ _ _ _ _ _ _ _).mpr
    ⟨_, rs, sealed_burn run post, reserve_burn safe mem, rfl⟩

theorem advance_burn {i : Nat} {q : Payment}
    (ok : advance p c val base xs lock auth = some next)
    (row : base.rows[i]? = some q) (free : base.market.ledger.spent q.dest.tag = false) :
    advance p c val (burn base q.dest.tag) xs lock auth = some (burn next q.dest.tag) := by
  have mem : q.dest.tag ∈ tags base.rows.toList :=
    List.mem_map.mpr ⟨q, List.mem_iff_getElem?.mpr
      ⟨i, by rw [Array.getElem?_toList, row]⟩, rfl⟩
  obtain ⟨ready, inc, paid⟩ := advance_iff.mp ok
  obtain ⟨pipe, step, rfl⟩ := Option.map_eq_some_iff.mp inc
  apply advance_iff.mpr
  refine ⟨_, Option.map_eq_some_iff.mpr ⟨pipe, step, rfl⟩, ?_⟩
  exact settle_burn paid mem free

/-- The same key, row, receipt and pin pay exactly the same entitlement.
Both orders of the operations produce the very same indexed market. -/
theorem advance_redeem {w : Evidence} {pin raw : ByteArray} {q : Payment}
    (ok : advance p c val base xs lock auth = some next)
    (claim : redeem base w pin raw = some (live, q)) :
    advance p c val live xs lock auth = some (burn next q.dest.tag) ∧
      redeem next w pin raw = some (burn next q.dest.tag, q) := by
  obtain ⟨proof, success⟩ := (redeem_iff _ _ _ _ _ _).mp claim
  obtain ⟨owned, free, rfl, rfl⟩ := (collect_iff _ _ _ _).mp success
  obtain ⟨old, status⟩ := advance_old ok owned.1
  exact ⟨advance_burn ok owned.1 free, (redeem_iff _ _ _ _ _ _).mpr ⟨proof,
    (collect_iff _ _ _ _).mpr ⟨⟨old, owned.2⟩, status.trans free, rfl, rfl⟩⟩⟩

/-- Reuse every actual redemption of the complete committed prefix,
including its original proof bytes. No evidence is derived from indices. -/
theorem advance_committed (ok : advance p c val base xs lock auth = some next)
    (run : Committed base prior live) :
    ∃ u, advance p c val live xs lock auth = some u ∧ Committed next prior u := by
  induction run with
  | start => exact ⟨_, ok, .start⟩
  | append prev paid ih =>
    obtain ⟨_, adv, kept⟩ := ih
    obtain ⟨go, again⟩ := advance_redeem adv paid
    exact ⟨_, go, kept.append again⟩

theorem advance_restore (ok : advance p c val base xs lock auth = some next)
    (run : Committed base prior live) :
    advance p c val live xs lock auth = restore next prior := by
  obtain ⟨_, go, kept⟩ := advance_committed ok run
  exact go.trans kept.recover.symm


/-- Every submission for an original position has the same decision.
No correctness assumptions on the submitted key, payment, pin or proof.
Out-of-range indices can become valid when the new rows are appended. -/
theorem advance_resume (ok : advance p c val base xs lock auth = some next)
    (run : Committed base prior live) (w : Evidence) (pin raw : ByteArray)
    (old : w.index < base.rows.size) :
    resumeClaim next prior w pin raw = resumeClaim base prior w pin raw := by
  obtain ⟨u, go, kept⟩ := advance_committed ok run
  obtain ⟨q, row⟩ : ∃ q, base.rows[w.index]? = some q :=
    ⟨_, Array.getElem?_eq_getElem old⟩
  have orig : live.rows[w.index]? = some q := by rw [(restore_spec run.recover).1, row]
  obtain ⟨now, status⟩ := advance_old go orig
  apply Option.ext
  rintro ⟨flag, pay⟩
  cases flag with
  | false =>
    rw [ack_iff kept.recover, ack_iff run.recover, (advance_old ok row).1, row]
  | true =>
    rw [fresh_iff kept.recover, fresh_iff run.recover]
    simp only [redeem_iff, collect_iff, Authenticated, now, orig, Option.some.injEq,
      exists_and_left, exists_eq_left]
    by_cases eq : q = w.due
    · subst q
      rw [status]
    · simp [eq]

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
end
