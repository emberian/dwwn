module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoClaimReceipt

/-!
# Recovering FIFO collections after a lost reply

The receiver supplies the exact installed state, the complete committed
sequence since installation and the independently retained pin for this row.
A writer serializes recovery, decision and commit. Only a fresh result adds
the index and payment to durable storage, together and before replying.
An interruption leaves either the prior prefix or that extended prefix.

Recovery checks the structure of the log. Indices alone cannot authenticate
a writer, detect rollback or attest that earlier proofs were checked.
-/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal

open Aurora.Prelude (Hash256)

/-- Recover only the effects of prior commits. A missing row or a tag
already spent, including by a different index, invalidates the whole log. -/
def restore (base : Indexed) : List Nat → Option Indexed
  | [] => some base
  | i :: tail =>
    match base.rows[i]? with
    | none => none
    | some p =>
      if base.market.ledger.spent p.dest.tag then none
      else restore (burn base p.dest.tag) tail

/-- A true flag requests one atomic commit. A false flag acknowledges an
existing payment. Neither a refusal nor an acknowledgement writes a row. -/
def resumeClaim (base : Indexed) (prior : List Nat) (w : Evidence) (pin raw : ByteArray) :
    Option (Bool × Payment) := do
  let live ← restore base prior
  if w.index ∈ prior then
    if Authenticated live.rows[w.index]? w ∧ (check w.index w.due pin raw).isSome = true then
      some (false, w.due)
    else none
  else
    (redeem live w pin raw).map fun result => (true, result.2)

/-- Provenance of the supplied indices. Earlier keys and receipts occur
only in the proof of a committed step, never in the stored sequence. -/
inductive Committed (base : Indexed) : List Nat → Indexed → Prop
  | start : Committed base [] base
  | append {prior live next w pin raw p}
      (prev : Committed base prior live)
      (paid : redeem live w pin raw = some (next, p)) :
      Committed base (prior ++ [w.index]) next

variable {base live next : Indexed} {prior : List Nat} {w : Evidence}
  {pin raw : ByteArray} {p : Payment}

theorem restore_cons {i : Nat} :
    restore base (i :: prior) = some live ↔
      ∃ q, base.rows[i]? = some q ∧ base.market.ledger.spent q.dest.tag = false ∧
        restore (burn base q.dest.tag) prior = some live := by
  rw [restore]
  cases row : base.rows[i]? with
  | none => simp
  | some q => cases base.market.ledger.spent q.dest.tag <;> simp_all

theorem restore_append (base : Indexed) (xs ys : List Nat) :
    restore base (xs ++ ys) = (restore base xs).bind (fun t => restore t ys) := by
  induction xs generalizing base with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append, restore, restore]
    cases h : base.rows[i]? with
    | none => rfl
    | some q =>
      cases used : base.market.ledger.spent q.dest.tag <;> simp [used, ih]

/-- Exact recovery of an arbitrary sequence of successful redemptions.
In particular this includes the original book, reserves and prior burns. -/
theorem Committed.recover (run : Committed base prior live) :
    restore base prior = some live := by
  induction run with
  | start => rfl
  | append prev paid ih =>
    obtain ⟨auth, fresh, rfl, _⟩ :=
      (collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp paid).2
    rw [restore_append, ih, Option.bind_some]
    exact restore_cons.mpr ⟨_, auth.1, fresh, rfl⟩

/-- All rows stay in place. A bit is set exactly when it was initially
set or an index in the log designates that tag. Each recorded index
exists and was fresh at installation. -/
theorem restore_spec (ok : restore base prior = some live) :
    live.rows = base.rows ∧
    (∀ tag : Hash256, live.market.ledger.spent tag = true ↔
      base.market.ledger.spent tag = true ∨
        ∃ i ∈ prior, ∃ q, base.rows[i]? = some q ∧ tag = q.dest.tag) ∧
    ∀ i ∈ prior, ∃ q, base.rows[i]? = some q ∧ base.market.ledger.spent q.dest.tag = false := by
  induction prior generalizing base with
  | nil =>
    change some base = some live at ok
    cases ok
    simp
  | cons i tail ih =>
    obtain ⟨q, row, fresh, rest⟩ := restore_cons.mp ok
    obtain ⟨rows, spent, initial⟩ := ih rest
    refine ⟨rows, ?_, ?_⟩
    · intro tag
      rw [spent]
      simp only [burn, Bool.or_eq_true, beq_iff_eq, List.mem_cons, or_and_right,
        exists_or, exists_eq_left, row, Option.some.injEq, exists_eq_left', or_assoc]
    · intro j mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨_, row, fresh⟩
      obtain ⟨r, read, free⟩ := initial j inside
      exact ⟨_, read, (Bool.or_eq_false_iff.mp free).1⟩

theorem recorded_tag (ok : restore base prior = some live) {i : Nat}
    (mem : i ∈ prior) (row : base.rows[i]? = some p) :
    base.market.ledger.spent p.dest.tag = false ∧ live.market.ledger.spent p.dest.tag = true := by
  obtain ⟨_, spent, initial⟩ := restore_spec ok
  obtain ⟨q, read, fresh⟩ := initial i mem
  cases Option.some.inj (row.symm.trans read)
  exact ⟨fresh, (spent _).mpr (.inr ⟨i, mem, p, row, rfl⟩)⟩

/-- Even two different indices cannot record a single tag twice. -/
theorem duplicate {xs ys : List Nat} {i j : Nat} {q : Payment}
    (a : base.rows[i]? = some p) (b : base.rows[j]? = some q)
    (same : p.dest.tag = q.dest.tag) : restore base (i :: (xs ++ j :: ys)) = none := by
  cases h : restore base (i :: (xs ++ j :: ys)) with
  | none => rfl
  | some z =>
    obtain ⟨_, read, _, rest⟩ := restore_cons.mp h
    cases Option.some.inj (a.symm.trans read)
    have fresh := (recorded_tag rest (List.mem_append_right _ List.mem_cons_self)
      (p := q) b).1
    simp [burn, same] at fresh

private theorem not_recorded (ok : restore base prior = some live)
    (paid : redeem live w pin raw = some (next, p)) : w.index ∉ prior := by
  obtain ⟨auth, fresh, _⟩ :=
    (collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp paid).2
  rw [(restore_spec ok).1] at auth
  intro mem
  have used := (recorded_tag ok mem auth.1).2
  rw [fresh] at used
  contradiction

/-- In both directions, the fresh decision is ordinary redemption on
the recovered state, with exactly the original payment. -/
theorem fresh_iff (ok : restore base prior = some live) :
    resumeClaim base prior w pin raw = some (true, p) ↔
      ∃ t, redeem live w pin raw = some (t, p) := by
  simp only [resumeClaim, ok, bind, Option.bind_some]
  by_cases mem : w.index ∈ prior
  · rw [if_pos mem]
    refine iff_of_false ?_ ?_
    · split <;> simp
    · rintro ⟨_, paid⟩
      exact not_recorded ok paid mem
  · rw [if_neg mem]
    cases redeem live w pin raw with
    | none => simp
    | some pair => cases pair; simp

/-- The acknowledgement requires renewed authentication against the
original row and an accepted proof for the receiver's pin. -/
theorem ack_iff (ok : restore base prior = some live) :
    resumeClaim base prior w pin raw = some (false, p) ↔
      w.index ∈ prior ∧ Authenticated base.rows[w.index]? w ∧
        (check w.index w.due pin raw).isSome = true ∧ p = w.due := by
  simp only [resumeClaim, ok, bind, Option.bind_some, (restore_spec ok).1]
  by_cases mem : w.index ∈ prior
  · rw [if_pos mem]
    split
    · next yes => simp [mem, yes.1, yes.2, eq_comm]
    · next no => simp [mem, ← and_assoc, no]
  · rw [if_neg mem]
    cases redeem live w pin raw <;> simp [mem]

theorem invalid (bad : restore base prior = none) :
    resumeClaim base prior w pin raw = none := by
  simp [resumeClaim, bad]

/-- The only requested append is a new redemption. Recovery after the
append reconstructs its precise successor. -/
theorem commit (run : Committed base prior live)
    (fresh : resumeClaim base prior w pin raw = some (true, p)) :
    w.index ∉ prior ∧ p = w.due ∧
    Committed base (prior ++ [w.index]) (burn live p.dest.tag) ∧
    restore base (prior ++ [w.index]) = some (burn live p.dest.tag) := by
  obtain ⟨next, paid⟩ := (fresh_iff run.recover).mp fresh
  have out := not_recorded run.recover paid
  obtain ⟨_, _, rfl, rfl⟩ :=
    (collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp paid).2
  have extended := run.append paid
  exact ⟨out, rfl, extended, extended.recover⟩

/-- Even without trusting the writer, neither result can authorize a
payment that was already spent before this installation. -/
theorem original {flag : Bool}
    (result : resumeClaim base prior w pin raw = some (flag, p)) :
    redeem base w pin raw = some (burn base w.due.dest.tag, p) ∧
    flag = decide (w.index ∉ prior) := by
  cases ok : restore base prior with
  | none => rw [invalid ok] at result; contradiction
  | some t =>
    cases flag with
    | false =>
      obtain ⟨mem, auth, proof, rfl⟩ := (ack_iff ok).mp result
      have fresh := (recorded_tag ok mem auth.1).1
      exact ⟨(redeem_iff _ _ _ _ _ _).mpr ⟨proof,
        (collect_iff _ _ _ _).mpr ⟨auth, fresh, rfl, rfl⟩⟩, by simp [mem]⟩
    | true =>
      obtain ⟨u, paid⟩ := (fresh_iff ok).mp result
      obtain ⟨proof, received⟩ := (redeem_iff _ _ _ _ _ _).mp paid
      obtain ⟨auth, fresh, _, rfl⟩ := (collect_iff _ _ _ _).mp received
      obtain ⟨rows, spent, _⟩ := restore_spec ok
      rw [rows] at auth
      have unused : base.market.ledger.spent w.due.dest.tag = false := by
        apply Bool.eq_false_iff.mpr
        intro used
        have h := (spent _).mpr (.inl used)
        rw [fresh] at h
        contradiction
      exact ⟨(redeem_iff _ _ _ _ _ _).mpr ⟨proof,
        (collect_iff _ _ _ _).mpr ⟨auth, unused, rfl, rfl⟩⟩,
        (decide_eq_true (not_recorded ok paid)).symm⟩

theorem initially_spent (used : base.market.ledger.spent w.due.dest.tag = true) :
    resumeClaim base prior w pin raw = none := by
  cases result : resumeClaim base prior w pin raw with
  | none => rfl
  | some pair =>
    obtain ⟨flag, pay⟩ := pair
    have received := ((redeem_iff _ _ _ _ _ _).mp (original result).1).2
    have fresh := ((collect_iff _ _ _ _).mp received).2.1
    rw [used] at fresh
    contradiction

/-- A lost reply can be recovered after any number of later commits.
The original index can no longer return a fresh result. -/
theorem retry {later : List Nat}
    (first : resumeClaim base prior w pin raw = some (true, p))
    (after : Committed base (prior ++ [w.index] ++ later) live) :
    resumeClaim base (prior ++ [w.index] ++ later) w pin raw = some (false, p) := by
  obtain ⟨proof, pay⟩ := (redeem_iff _ _ _ _ _ _).mp (original first).1
  obtain ⟨auth, _, _, eq⟩ := (collect_iff _ _ _ _).mp pay
  exact (ack_iff after.recover).mpr ⟨by simp, auth, proof, eq⟩

/-- At a reachable cut, the ordinary receipt rule on the original
installation still determines the exact payment. Later commits change
only the decision for their own index. -/
theorem decision {C : Committee} {m : Market C} {c : Chain C} {g : Pool}
    (law : OpeningLaw m) {s : Ordered} {h : Header} {flag : Bool}
    (history : History m c g s) (cut : install s h = .inr base)
    (run : Committed base prior live) :
    resumeClaim base prior w pin raw = some (flag, p) ↔
      redeem base w pin raw = some (burn base w.due.dest.tag, p) ∧
      flag = decide (w.index ∉ prior) := by
  refine ⟨original, ?_⟩
  rintro ⟨claim, rfl⟩
  obtain ⟨proof, received⟩ := (redeem_iff _ _ _ _ _ _).mp claim
  obtain ⟨auth, free, _, rfl⟩ := (collect_iff _ _ _ _).mp received
  by_cases mem : w.index ∈ prior
  · rw [decide_eq_false (not_not_intro mem)]
    exact (ack_iff run.recover).mpr ⟨mem, auth, proof, rfl⟩
  rw [decide_eq_true mem]
  obtain ⟨_, rfl⟩ := (installed_iff s h base).mp cut
  have still : live.market.ledger.spent w.due.dest.tag = false := by
    induction run with
    | start => exact free
    | @append xs t u other op bytes q prev paid ih =>
      obtain ⟨outside, diff⟩ : w.index ∉ xs ∧ w.index ≠ other.index := by
        simpa only [List.mem_append, List.mem_singleton, not_or] using mem
      have step := ((redeem_iff _ _ _ _ _ _).mp paid).2
      obtain ⟨key, _, _, rfl⟩ := (collect_iff _ _ _ _).mp step
      rw [(restore_spec prev.recover).1] at key
      have apart := (history.facts law).separate law
        ((index_auth s w).mp auth) ((index_auth s other).mp key) diff
      obtain ⟨_, _, _, _, _, frame⟩ := collected _ _ _ _ step
      exact (frame _ apart).trans (ih outside)
  exact (fresh_iff run.recover).mpr ⟨_, (redeem_iff _ _ _ _ _ _).mpr ⟨proof,
    (collect_iff _ _ _ _).mpr ⟨by rw [(restore_spec run.recover).1]; exact auth,
      still, rfl, rfl⟩⟩⟩

/-- If the host attempts to append this successful result, the extended
prefix restores precisely on a fresh result. Appending an acknowledgement
would invalidate the log, even if the original reply was lost. -/
theorem append_result {flag : Bool} (run : Committed base prior live)
    (ok : resumeClaim base prior w pin raw = some (flag, p)) :
    restore base (prior ++ [w.index]) =
      if flag then some (burn live p.dest.tag) else none := by
  cases flag with
  | true => exact (commit run ok).2.2.2
  | false =>
    obtain ⟨mem, auth, _⟩ := (ack_iff run.recover).mp ok
    have used := (recorded_tag run.recover mem auth.1).2
    rw [restore_append, run.recover, Option.bind_some, restore]
    simp only [(restore_spec run.recover).1, auth.1, used]
    rfl

/-- One honest issuance on the ordered settlement works after *every*
committed prefix on the indexed installation. Previous payments change
whether the receiver commits or acknowledges, never the transfer itself. -/
theorem resume_honest {C : Committee} {m : Market C} {c : Chain C} {g : Pool}
    (law : OpeningLaw m) {s : Ordered} {h : Header} {seeds : List Aurora.Prelude.Digest384}
    (history : History m c g s) (cut : install s h = .inr base)
    (owned : Authenticated s.rows[w.index]? w)
    (fresh : s.market.ledger.spent w.due.dest.tag = false)
    (fit : w.index < UInt64.size ∧ w.due.height < UInt64.size ∧
      w.due.proceeds < UInt64.size ∧ w.due.refund < UInt64.size)
    (six : seeds.length = 6)
    (nz : ∀ src, source w.index w.due seeds = some src →
      (Aurora.Proof.ArbitraryVkTreePcd.Shared.proposeTreeFS384 registry [] src.prove).1.nonzero = true) :
    ∃ pin raw, issue s w.index seeds = some (pin, raw) ∧
      ∀ {xs t}, Committed base xs t →
        resumeClaim base xs w pin raw = some (decide (w.index ∉ xs), w.due) := by
  obtain ⟨src, _, made, paid, _⟩ := redeem_honest owned fresh fit six nz cut
  refine ⟨sourcePin src, sourceProof src, made, ?_⟩
  intro xs t run
  exact (decision law history cut run).mpr ⟨paid, rfl⟩

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
end
