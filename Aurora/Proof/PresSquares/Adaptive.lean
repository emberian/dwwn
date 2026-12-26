module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

set_option autoImplicit false

public section

namespace Aurora.Proof.BridgeCut

/-- Total RBR bad-coin sum `∑_{i < N} badCard i`. -/
@[expose] def sumBadCard (bad : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBadCard bad n + bad n

end Aurora.Proof.BridgeCut

namespace Aurora.Proof.PresSquares

open Aurora.Proof.BridgeCut (sumBadCard)

/-- Cartesian product in chronological order, with the empty tape at depth zero. -/
@[expose] def coinDraws {C : Type} (coins : List C) (n : Nat) :=
  (List.ofFn (fun _ : Fin n => coins)).foldr
    (fun s (d : List (List C)) => s.flatMap fun c => d.map (c :: ·)) [[]]

theorem coinDraws_succ {α : Type} (xs : List α) (n : Nat) :
    coinDraws xs (n + 1) = xs.flatMap fun c => (coinDraws xs n).map (c :: ·) := by
  unfold coinDraws
  rw [List.ofFn, Fin.foldr_succ, List.foldr_cons]
  rfl

theorem mem_coinDraws {α : Type} (xs : List α) :
    ∀ (k : Nat) (v : List α), v ∈ coinDraws xs k ↔ v.length = k ∧ ∀ x, x ∈ v → x ∈ xs
  | 0, v => by
    show v ∈ [[]] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ h => nomatch h⟩
    · intro h
      exact List.length_eq_zero_iff.mp h.1
  | k + 1, v => by
    rw [coinDraws_succ, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hv⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hl, hall⟩ := (mem_coinDraws xs k u).mp hu
      refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hall x hx
    · rintro ⟨hl, hall⟩
      cases v with
      | nil => cases hl
      | cons c u =>
        exact ⟨c, hall c (.head _), List.mem_map.mpr ⟨u,
          (mem_coinDraws xs k u).mpr ⟨Nat.succ.inj hl, fun x hx => hall x (.tail _ hx)⟩, rfl⟩⟩

theorem nodup_coinDraws {α : Type} {xs : List α} (h : xs.Nodup) :
    ∀ k : Nat, (coinDraws xs k).Nodup
  | 0 => List.nodup_cons.mpr ⟨fun h => (nomatch h), List.nodup_nil⟩
  | k + 1 => by
    rw [coinDraws_succ]
    refine List.pairwise_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun u u' hne heq => hne (List.cons.inj heq).2)
        (nodup_coinDraws h k)
    · refine List.Pairwise.imp (fun {c c'} hne u hu u' hu' heq => ?_) h
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hu'
      exact hne (List.cons.inj heq).1

/-- Build the transcript in reverse order, with one cons per challenge and a
single reversal at the end. A sender can use either a constant-size accumulator
or the shared reverse history. Its message is computed before its next coin. -/
@[expose] def playState {C M S : Type}
    (send : S → List (M × C) → M) (step : S → M → C → S) :
    S → List (M × C) → List C → List (M × C)
  | _, rev, [] => rev.reverse
  | st, rev, c :: cs =>
    let m := send st rev
    playState send step (step st m c) ((m,c) :: rev) cs

/-- Compatibility for an arbitrary sender observing the full chronological
prefix. Materializing all such observations still costs the sum of their
lengths. Stateful senders can avoid that cost by using `playState` directly. -/
@[expose] def playFrom {C M : Type} (send : List (M × C) → M)
    (pref : List (M × C)) (cs : List C) :=
  playState (fun _ p => send p.reverse) (fun _ _ _ => ()) () pref.reverse cs

theorem playFrom_nil {C M : Type} (send : List (M × C) → M) (p : List (M × C)) :
    playFrom send p [] = p :=
  List.reverse_reverse p

theorem playFrom_cons {C M : Type} (send : List (M × C) → M) (p : List (M × C))
    (c : C) (cs : List C) :
    playFrom send p (c :: cs) = playFrom send (p ++ [(send p,c)]) cs := by
  rw [playFrom, playState, playFrom, List.reverse_append, List.reverse_reverse]
  rfl

/-- State refinement for every starting prefix and challenge tape. The
abstract sender can be adaptive, and the concrete update may observe the
message as well as the challenge. -/
theorem playState_eq {C M S : Type} (msg : S → M) (step : S → M → C → S)
    (state : List (M × C) → S) (send : List (M × C) → M)
    (emit : ∀ p, msg (state p) = send p)
    (advance : ∀ p c, step (state p) (send p) c = state (p ++ [(send p,c)]))
    (p : List (M × C)) (cs : List C) :
    playState (fun st _ => msg st) step (state p) p.reverse cs = playFrom send p cs := by
  induction cs generalizing p with
  | nil => rw [playFrom_nil]; exact List.reverse_reverse _
  | cons c cs ih =>
    rw [playState, playFrom_cons]
    dsimp only
    rw [emit, advance, ← ih, List.reverse_append]
    rfl

theorem playFrom_coins {C M : Type} (send : List (M × C) → M)
    (p : List (M × C)) (cs : List C) :
    (playFrom send p cs).map Prod.snd = p.map Prod.snd ++ cs := by
  induction cs generalizing p with
  | nil => rw [playFrom_nil, List.append_nil]
  | cons c cs ih =>
    rw [playFrom_cons, ih, List.map_append, List.append_assoc]
    rfl

@[expose] def play {C M : Type} (send : List (M × C) → M) (cs : List C) :=
  playFrom send [] cs

/-- A family of equally long rows, flattened, has `xs.length * n` entries. -/
private theorem count_rows {C : Type} (xs : List C) (rows : C → List (List C))
    (n : Nat) (size : ∀ c, (rows c).length = n) :
    (xs.flatMap rows).length = xs.length * n := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, size, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- Count every suffix of an expensive branch. For the rest, the clean allowance
is charged once per branch. The test is on natural numbers even if liveness is
an arbitrary (potentially undecidable) proposition. -/
private theorem count_expensive {C : Type} (xs : List C) (rows : C → List (List C))
    (test : List C → Bool) (weight clean limit : Nat)
    (cap : ∀ c, (rows c).length * weight ≤ limit) :
    ((xs.flatMap rows).filter test).length * weight ≤
      (xs.filter (fun c => decide (clean < ((rows c).filter test).length * weight))).length *
        limit + xs.length * clean := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.filter_nil, List.length_nil, Nat.zero_mul, Nat.add_zero,
      Nat.le_refl]
  | cons c cs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, Nat.add_mul,
      List.length_cons, Nat.succ_mul]
    cases h : decide (clean < ((rows c).filter test).length * weight) with
    | false =>
      rw [List.filter_cons_of_neg (by exact Bool.not_eq_true _ |>.mpr h), ← Nat.add_assoc,
        Nat.add_comm _ clean]
      exact Nat.add_le_add (Nat.le_of_not_lt (of_decide_eq_false h)) ih
    | true =>
      rw [List.filter_cons_of_pos (by exact h), List.length_cons, Nat.succ_mul, Nat.add_comm _ limit,
        Nat.add_assoc]
      have hc := Nat.le_trans (Nat.mul_le_mul_right weight (List.length_filter_le test (rows c)))
        (cap c)
      exact Nat.add_le_add hc (by rw [← Nat.add_assoc]; exact Nat.le_add_right_of_le ih)

/-- The first coin splits the tapes of length `n + 1` into `coins.length` blocks of equal size. -/
theorem length_coinDraws_succ {C : Type} (coins : List C) (n : Nat) :
    (coinDraws coins (n + 1)).length = coins.length * (coinDraws coins n).length := by
  rw [coinDraws_succ]
  exact count_rows coins _ _ (fun _ => List.length_map _)

/-- First-coin decomposition of a tape count. Call a first coin expensive when more than `clean`
(scaled by `coins.length`) of its continuations pass `test`. The tapes passing `test` are then
at most the expensive coins times a full block, plus `clean` per coin. This is the step behind
`adaptive_tape_bound`, stated for callers that sum over a first challenge themselves. -/
theorem coinDraws_first_coin_count {C : Type} (coins : List C) (n : Nat)
    (test : List C → Bool) (clean : Nat) :
    ((coinDraws coins (n + 1)).filter test).length * coins.length ≤
      (coins.filter fun c => decide (clean <
        ((coinDraws coins n).filter fun cs => test (c :: cs)).length * coins.length)).length *
          (coins.length * (coinDraws coins n).length) + coins.length * clean := by
  have hRow : ∀ c, (((coinDraws coins n).map (c :: ·)).filter test).length =
      ((coinDraws coins n).filter fun cs => test (c :: cs)).length := by
    intro c
    rw [List.filter_map, List.length_map]
    rfl
  have h := count_expensive coins (fun c => (coinDraws coins n).map (c :: ·)) test coins.length
    clean (coins.length * (coinDraws coins n).length)
    (by intro c; rw [List.length_map, Nat.mul_comm]; exact Nat.le_refl _)
  have hEq : (fun c => decide (clean <
        (((coinDraws coins n).map (c :: ·)).filter test).length * coins.length)) =
      (fun c => decide (clean <
        ((coinDraws coins n).filter fun cs => test (c :: cs)).length * coins.length)) :=
    funext fun c => by rw [hRow]
  rw [hEq] at h
  rw [coinDraws_succ]
  exact h

private theorem sum_shift (bad : Nat → Nat) (k n : Nat) :
    sumBadCard (fun j => bad (k + j)) (n + 1) =
      bad k + sumBadCard (fun j => bad (k + 1 + j)) n := by
  induction n with
  | zero => rw [sumBadCard, sumBadCard, sumBadCard, Nat.add_zero, Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    rw [sumBadCard, ih, sumBadCard, Nat.add_assoc, Nat.add_right_comm k 1, Nat.add_succ k n]

/-- Constructive finite-tree count from an arbitrary dead prefix. An expensive child
cannot be dead by the induction hypothesis. This is precisely the double negation
needed by the per-round bound, with no decision procedure for `Live`. -/
theorem adaptive_tape_bound {C M : Type} (N : Nat) (bad : Nat → Nat)
    (Live : List (M × C) → Prop) (send : List (M × C) → M)
    (coins : List C) (accept : List (M × C) → Bool)
    (finalLive : ∀ p, p.length = N → accept p = true → Live p)
    (flips : ∀ p, p.length < N → ¬ Live p → ∀ test : C → Bool,
      (∀ c, test c = true → ¬¬ Live (p ++ [(send p, c)])) →
      (coins.filter test).length ≤ bad p.length)
    (n : Nat) (p : List (M × C)) (len : p.length + n = N) (dead : ¬ Live p) :
    ((coinDraws coins n).filter (fun cs => accept (playFrom send p cs))).length *
      coins.length ≤
      sumBadCard (fun j => bad (p.length + j)) n * (coinDraws coins n).length := by
  induction n generalizing p with
  | zero =>
    have no : accept p ≠ true := fun h => dead (finalLive p len h)
    change ([([] : List C)].filter (fun cs => accept (playFrom send p cs))).length *
      coins.length ≤ _
    rw [List.filter_cons_of_neg (by rw [playFrom_nil]; exact no), List.filter_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    let d := coinDraws coins n
    let rows := fun c : C => d.map (c :: ·)
    let test := fun cs => accept (playFrom send p cs)
    let rest := sumBadCard (fun j => bad (p.length + 1 + j)) n
    have size : ∀ c, (rows c).length = d.length := fun _ => List.length_map _
    have lt : p.length < N := len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    have excess := flips p lt dead (fun c =>
      decide (rest * d.length < ((rows c).filter test).length * coins.length)) (by
        intro c h notLive
        have len' : (p ++ [(send p,c)]).length + n = N := by
          rw [List.length_append, List.length_singleton, Nat.add_right_comm p.length 1]
          exact len
        have hc := ih _ len' notLive
        rw [List.length_append, List.length_singleton] at hc
        apply Nat.not_lt_of_ge _ (of_decide_eq_true h)
        dsimp only [rows]
        rw [List.filter_map, List.length_map]
        have row : d.filter (test ∘ (c :: ·)) =
            d.filter (fun cs => accept (playFrom send (p ++ [(send p,c)]) cs)) :=
          List.filter_congr (fun cs _ => congrArg accept (playFrom_cons send p c cs))
        rw [row]
        exact hc)
    have card : coinDraws coins (n + 1) = coins.flatMap rows := coinDraws_succ coins n
    rw [card, count_rows coins rows d.length size, sum_shift]
    apply Nat.le_trans (count_expensive coins rows test coins.length (rest * d.length)
      (coins.length * d.length) (by
        intro c
        rw [size, Nat.mul_comm]
        exact Nat.le_refl _))
    rw [Nat.add_mul (bad p.length), Nat.mul_left_comm coins.length rest]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ excess) _

end Aurora.Proof.PresSquares

end
