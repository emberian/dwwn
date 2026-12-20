module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init

/-!
# Realized Fiat–Shamir queries

The counting experiment assigns an independent finite tape cell to every scheduled
query. The actual strategy only sees earlier answers. On a repeated address the
oracle keeps the first observation and discards that tape cell. A failed choice
or an out-of-range or mis-sized tape has no realized trace.

A successful execution embeds into a single total counting plan, fixed before
the tape is chosen. Each realized branch occurs in order among that plan's
queries. This lets the counting theorem overapproximate the revival event
without treating repeated addresses as independent oracle outputs.
-/

set_option autoImplicit false

public section

namespace Aurora.Proof.QromDuplex

/-- Transcript prefix for a public-coin protocol with `Nat`-encoded coins. -/
abbrev TranscriptPrefix (Msg : Type) := List (Msg × Nat)

/-- Retired interface, retained only to state the regression below.
Requiring a prefix of the scheduled length on *every* history containing
the empty prefix made the second round uninhabitable. -/
structure FsQueryStep (Msg : Type) (rN : Nat) (round : Fin rN) where
  choosePrefix : List (TranscriptPrefix Msg) → TranscriptPrefix Msg
  chooseMsg    : List (TranscriptPrefix Msg) → Msg
  prefix_len   : ∀ hist, (choosePrefix hist).length = round.val
  prefix_mem   : ∀ hist, [] ∈ hist → choosePrefix hist ∈ hist

/-- Retiring the old interface is necessary even on schedules that skip
round one. Its universal length law forces the index to zero and every
choice on every history to be the empty branch. -/
theorem fsQueryStep_round_zero {M : Type} {n : Nat} {i : Fin n}
    (s : FsQueryStep M n i) : i.val = 0 ∧ ∀ h, s.choosePrefix h = [] := by
  have he := List.mem_singleton.mp (s.prefix_mem [[]] (.head _))
  have hz : i.val = 0 := (s.prefix_len [[]]).symm.trans (congrArg List.length he)
  exact ⟨hz, fun h => List.length_eq_zero_iff.mp ((s.prefix_len h).trans hz)⟩

/-- Each query selects a prefix of the scheduled length. Membership is
checked on the realized execution, so later rounds need no length-i
element in a history containing only the empty prefix. -/
abbrev FsPlan (Msg : Type) (rN : Nat) :=
  (i : Fin rN) → List (TranscriptPrefix Msg) →
    {p : TranscriptPrefix Msg // p.length = i.val} × Msg

/-- Log each prefix extension, including its actual coin. The plan chooses
the prefix and message before the current reply is read. -/
@[expose] def fsQueries {Msg : Type} {n : Nat} (card : Nat → Nat) (plan : FsPlan Msg n) :
    List (Fin n) → List (TranscriptPrefix Msg) → List Nat →
    List (TranscriptPrefix Msg × Msg × Nat)
  | [], _, _ => []
  | _ :: _, _, [] => []
  | i :: rest, hist, c :: cs =>
    let st := plan i hist
    let p := st.1.val
    let ch := c % card i.val
    (p, st.2, ch) :: fsQueries card plan rest ((p ++ [(st.2, ch)]) :: hist) cs

/-- Unlike the total counting plan, every positive answer carries a proof
of membership in the particular history *at the time of the query*. -/
abbrev SeenChoice (M : Type) (i : Nat) (h : List (TranscriptPrefix M)) :=
  {p : TranscriptPrefix M // p ∈ h ∧ p.length = i} × M

abbrev SeenPlan (M : Type) (n : Nat) :=
  (i : Fin n) → (h : List (TranscriptPrefix M)) → Option (SeenChoice M i.val h)

variable {M K : Type} {n : Nat}

/-- An ordinary plan becomes a partial strategy by checking membership
at each history. No default branch is supplied to the actual interpreter. -/
@[expose] def checkSeen [DecidableEq M] (plan : FsPlan M n) : SeenPlan M n :=
  fun i hist =>
    let s := plan i hist
    if mem : s.1.val ∈ hist then some (⟨s.1.val, mem, s.1.property⟩, s.2)
    else none

/-- No strategy can issue a noninitial query on the initial history. -/
theorem no_premature_choice (s : SeenPlan M n) (i : Fin n) (hi : i.val ≠ 0) :
    s i [[]] = none := by
  cases s i [[]] with
  | none => rfl
  | some a =>
    exact False.elim (hi (a.1.property.2.symm.trans
      (congrArg List.length (List.mem_singleton.mp a.1.property.1))))

abbrev QueryKey (M K : Type) := TranscriptPrefix M → M → K

variable [DecidableEq K] (addr : QueryKey M K)

/-- The key is computed before the answer. For repeated public addresses
retain the original observation, including any pre-challenge metadata. -/
@[expose] def cacheHit (k : K) (t : TranscriptPrefix M) : Bool :=
  match t.getLast? with
  | none => false
  | some (m, _) => decide (addr t.dropLast m = k)

@[expose] def cacheStep (hist : List (TranscriptPrefix M))
    (p : TranscriptPrefix M) (mc : M × Nat) : TranscriptPrefix M :=
  (hist.find? (cacheHit addr (addr p mc.1))).getD (p ++ [mc])

-- Structural list laws keep the finite experiment independent of choice.
private theorem last_snoc {α : Type} {p : List α} {a : α} :
    (p ++ [a]).getLast? = some a := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => rfl
    | cons y ys => exact ih

private theorem take_snoc {α : Type} {l₁ l₂ : List α} {i : Nat} (h : i ≤ l₁.length) :
    (l₁ ++ l₂).take i = l₁.take i := by
  induction i generalizing l₁ with
  | zero => rfl
  | succ i ih =>
    cases l₁ with
    | nil => exact False.elim (Nat.not_lt_zero i h)
    | cons a l => exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ h))

theorem cacheStep_repeat (hist : List (TranscriptPrefix M)) (p q : TranscriptPrefix M)
    (m u : M) (c d e : Nat) (seen : p ++ [(m, c)] ∈ hist) (eq : addr p m = addr q u) :
    cacheStep addr hist q (u,d) = cacheStep addr hist q (u,e) := by
  unfold cacheStep
  dsimp only
  cases h : hist.find? (cacheHit addr (addr q u)) with
  | some x => rfl
  | none =>
    apply False.elim
    apply List.find?_eq_none.mp h _ seen
    simp only [cacheHit, last_snoc, List.dropLast_concat, eq, decide_eq_true_eq]

/-- The list is newest-first. Recover the actual history from independent
tape entries by replaying the cache oldest-first. -/
@[expose] def visibleHistory : List (TranscriptPrefix M) → List (TranscriptPrefix M)
  | [] => []
  | t :: raw =>
    let h := visibleHistory raw
    match t.getLast? with
    | none => [] :: h
    | some mc => cacheStep addr h t.dropLast mc :: h

theorem visibleHistory_extend (raw : List (TranscriptPrefix M)) (p : TranscriptPrefix M)
    (mc : M × Nat) :
    visibleHistory addr ((p ++ [mc]) :: raw) =
      cacheStep addr (visibleHistory addr raw) p mc :: visibleHistory addr raw := by
  rw [visibleHistory, last_snoc, List.dropLast_concat]

/-- Complete the strategy on unavailable histories solely for the counting
experiment. The same plan works for all tapes and any fallback message. -/
@[expose] def SeenPlan.toPlan (s : SeenPlan M n) (fallback : M) : FsPlan M n :=
  fun i raw =>
    match s i (visibleHistory addr raw) with
    | some a => (⟨a.1.val, a.1.property.2⟩, a.2)
    | none => (⟨List.replicate i.val (fallback, 0), List.length_replicate⟩, fallback)

/-- Strict finite-tape interpreter. A fresh cell is reserved even on cache
hits, so all executions on a schedule have a common counting space. -/
@[expose] def runSeen? (card : Nat → Nat) (s : SeenPlan M n) :
    List (Fin n) → List (TranscriptPrefix M) → List Nat → Option (List (TranscriptPrefix M))
  | [], h, [] => some h
  | i :: rest, h, c :: cs =>
    match s i h with
    | none => none
    | some a =>
      if c < card i.val then
        runSeen? card s rest (cacheStep addr h a.1.val (a.2,c) :: h) cs
      else none
  | [], _, _ :: _ => none
  | _ :: _, _, [] => none

/-- Every challenge on one branch was recorded after all its predecessors.
The log may also contain queries on unrelated branches or unused tape cells. -/
inductive QueriedInOrder : TranscriptPrefix M → List (TranscriptPrefix M × M × Nat) → Prop where
  | nil : QueriedInOrder [] []
  | skip {p log q} : QueriedInOrder p log → QueriedInOrder p (log ++ [q])
  | extend {p log mc} : QueriedInOrder p log → QueriedInOrder (p ++ [mc]) (log ++ [(p, mc)])

theorem QueriedInOrder.mem {p : TranscriptPrefix M} {log : List (TranscriptPrefix M × M × Nat)}
    (ordered : QueriedInOrder p log) (k : Nat) (hk : k < p.length) :
    (p.take k, p[k]) ∈ log := by
  induction ordered with
  | nil => exact False.elim (Nat.not_lt_zero k hk)
  | skip _ ih => exact List.mem_append_left _ (ih hk)
  | @extend p log mc _ ih =>
    apply List.mem_append.mpr
    cases Nat.lt_or_ge k p.length with
    | inl lt =>
      rw [take_snoc (Nat.le_of_lt lt), List.getElem_append_left lt]
      exact Or.inl (ih lt)
    | inr ge =>
      have le : k ≤ p.length := by
        rw [List.length_append, List.length_singleton] at hk
        exact Nat.le_of_lt_succ hk
      have keq := Nat.le_antisymm le ge
      subst k
      simp only [take_snoc (Nat.le_refl _), List.take_length,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact Or.inr (.head _)

private theorem ordered_aux (card : Nat → Nat) (s : SeenPlan M n) (fallback : M)
    (sched : List (Fin n)) (cs : List Nat) (raw out : List (TranscriptPrefix M))
    (prior : List (TranscriptPrefix M × M × Nat))
    (covered : ∀ t ∈ visibleHistory addr raw, QueriedInOrder t prior)
    (run : runSeen? addr card s sched (visibleHistory addr raw) cs = some out) :
    ∀ t ∈ out, QueriedInOrder t (prior ++ fsQueries card (s.toPlan addr fallback) sched raw cs) := by
  induction sched generalizing cs raw prior with
  | nil =>
    cases cs with
    | nil =>
      rw [runSeen?, Option.some.injEq] at run
      rw [← run, fsQueries, List.append_nil]
      exact covered
    | cons => cases run
  | cons i rest ih =>
    cases cs with
    | nil => cases run
    | cons c cs =>
      rw [runSeen?] at run
      cases h : s i (visibleHistory addr raw) with
      | none => rw [h] at run; cases run
      | some a =>
        rw [h] at run
        dsimp only at run
        split at run
        case isFalse => cases run
        rename_i hc
        have step : (s.toPlan addr fallback) i raw = (⟨a.1.val, a.1.property.2⟩, a.2) := by
          simp only [SeenPlan.toPlan, h]
        rw [fsQueries, step, Nat.mod_eq_of_lt hc]
        dsimp only
        let t := a.1.val ++ [(a.2,c)]
        let q := (a.1.val,a.2,c)
        have next : runSeen? addr card s rest (visibleHistory addr (t :: raw)) cs = some out := by
          dsimp only [t]
          rw [visibleHistory_extend]
          exact run
        rw [← List.singleton_append, ← List.append_assoc]
        apply ih cs (t :: raw) (prior ++ [q]) _ next
        dsimp only [t]
        rw [visibleHistory_extend]
        intro u hu
        rcases List.mem_cons.mp hu with rfl | old
        · unfold cacheStep
          cases found : (visibleHistory addr raw).find? _ with
          | none => exact .extend (covered _ a.1.property.1)
          | some v => exact .skip (covered v (List.mem_of_find?_eq_some found))
        · exact .skip (covered _ old)

/-- Ordered trace embedding for *any* adaptive strategy, including
repeated and out-of-order round indices. -/
theorem seen_queries_in_order (card : Nat → Nat) (s : SeenPlan M n) (fallback : M)
    (sched : List (Fin n)) (cs : List Nat) (out : List (TranscriptPrefix M))
    (run : runSeen? addr card s sched [[]] cs = some out) (t : TranscriptPrefix M)
    (ht : t ∈ out) :
    QueriedInOrder t (fsQueries card (s.toPlan addr fallback) sched [[]] cs) := by
  have init : ∀ t ∈ visibleHistory addr [[]], QueriedInOrder t [] := by
    intro p hp
    have eq : p = [] := List.mem_singleton.mp hp
    rw [eq]
    exact .nil
  exact ordered_aux addr card s fallback sched cs [[]] out [] init run t ht

/-- The second round uses the first answer. The return to round zero
reuses the first answer even though the third tape cell differs. -/
@[expose] def seenExample : SeenPlan Unit 2 :=
  checkSeen (fun i h =>
    let t := h.headD []
    (if e : t.length = i.val then ⟨t,e⟩ else ⟨List.replicate i.val ((),0), List.length_replicate⟩, ()))

theorem fs_state_restoration_witness :
    let key := fun (p : TranscriptPrefix Unit) (_ : Unit) => p
    let card := fun _ : Nat => 2
    let a : TranscriptPrefix Unit := [((),1)]
    let b : TranscriptPrefix Unit := [((),1),((),0)]
    runSeen? key card seenExample [0,1,0] [[]] [1,0,0] = some [a,b,a,[]] ∧
    runSeen? key card seenExample [1] [[]] [0] = none ∧
    runSeen? key card seenExample [0] [[]] [2] = none ∧
    QueriedInOrder b (fsQueries card (seenExample.toPlan key ()) [0,1,0] [[]] [1,0,0]) := by
  intro key card a b
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact seen_queries_in_order key card seenExample () [0,1,0] [1,0,0] [a,b,a,[]] rfl b
    (.tail _ (.head _))

end Aurora.Proof.QromDuplex

end
