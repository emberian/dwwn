module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore
public import Aurora.Proof.FsPlan

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## State restoration and the finite tape experiment -/

private theorem listNodup_of_vecNodup {α : Type} [DecidableEq α] :
    {l : List α} → VecNodup l → ListNodup l
  | [], .nil => trivial
  | _ :: _, .cons hNot hTl => ⟨hNot, listNodup_of_vecNodup hTl⟩

private theorem vecNodup_filter {α : Type} (p : α → Bool) :
    {l : List α} → VecNodup l → VecNodup (l.filter p)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    unfold List.filter
    cases p x with
    | false => exact vecNodup_filter p hTl
    | true =>
      refine .cons ?_ (vecNodup_filter p hTl)
      intro hMem
      exact hNot (List.mem_filter.mp hMem).1

private theorem vecNodup_map_finVal {n : Nat} :
    {l : List (Fin n)} → VecNodup l → VecNodup (l.map Fin.val)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (vecNodup_map_finVal hTl)
    intro hIn
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
    exact hNot (Fin.ext hyEq ▸ hy)

/-- **Per-Step Oracle-Squeezed Revival Count Bound (`oracleSqueezed_fs_revival_count_le`):**
For any doomed transcript prefix `¬ g.Live stmt pref` (`pref.length < r.N`) and any prover
message `m`, the exact count of random-oracle replies `ch : Fin (coinCard pref.length)` reviving
liveness `g.Live stmt (pref ++ [(m, ch.val)])` is bounded by `g.badCard pref.length`. -/
theorem oracleSqueezed_fs_revival_count_le {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt) (pref : TranscriptPrefix Msg) (m : Msg)
    (hLt : pref.length < r.N)
    (hDoom : ¬ g.Live stmt pref)
    (liveB : Fin (coinCard pref.length) → Bool)
    (hSound : ∀ ch : Fin (coinCard pref.length),
      liveB ch = true → g.Live stmt (pref ++ [(m, ch.val)])) :
    ((finRange (coinCard pref.length)).filter liveB).length ≤ g.badCard pref.length := by
  let revCoins := (finRange (coinCard pref.length)).filter liveB
  let revNats : List Nat := revCoins.map Fin.val
  have hNodup : ListNodup revNats :=
    listNodup_of_vecNodup (vecNodup_map_finVal (vecNodup_filter liveB (nodup_finRange _)))
  have hAllLive : ∀ c ∈ revNats, ¬¬ g.Live stmt (pref ++ [(m, c)]) := by
    intro c hc
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
    have hT : liveB ch = true := (List.mem_filter.mp hch).2
    exact fun hNot => hNot (hSound ch hT)
  have hBound := g.flip_bound stmt pref m hLt hDoom revNats hNodup hAllLive
  rwa [List.length_map] at hBound

/-- Total cardinality $\prod_{t < T} \mathsf{coinCard}(r_t)$ of the product oracle reply space. -/
@[expose] def schedSpaceCard {rN : Nat} (coinCard : Nat → Nat) : List (Fin rN) → Nat
  | [] => 1
  | i :: rest => coinCard i.val * schedSpaceCard coinCard rest

/-- Exact rational sum $\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$
stored as `(num, den)` (`0` Mathlib). -/
@[expose] def fsCumulativeBound {rN : Nat} (badCard coinCard : Nat → Nat) :
    List (Fin rN) → Nat × Nat
  | [] => (0, 1)
  | i :: rest =>
    let (nRest, dRest) := fsCumulativeBound badCard coinCard rest
    (badCard i.val * dRest + coinCard i.val * nRest, coinCard i.val * dRest)

/-- Computable exact count of oracle reply tuples in $\prod_{t < T} \mathrm{Fin}(\mathsf{coinCard}(r_t))$
on which an adaptive adversary triggers at least one revival step (parameterized by a sound
Boolean liveness oracle `liveDec`). -/
@[expose] def planRevivalCount {Msg : Type} {rN : Nat} (coinCard : Nat → Nat)
    (liveDec : TranscriptPrefix Msg → Bool)
    (stepAt : FsPlan Msg rN) :
    (sched : List (Fin rN)) → List (TranscriptPrefix Msg) → Nat
  | [], _ => 0
  | i :: rest, hist =>
    let st := stepAt i hist
    let pref := st.1.val
    let m := st.2
    let prefDoom := !liveDec pref
    sumNat ((finRange (coinCard i.val)).map fun ch =>
      let nextPref := pref ++ [(m, ch.val)]
      if prefDoom && liveDec nextPref then
        schedSpaceCard coinCard rest
      else
        planRevivalCount coinCard liveDec stepAt rest (nextPref :: hist))

private theorem sumNat_map_le_local {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.add_le_add (h a (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem sumNat_map_add_local {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map fun x => f x + g x) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumNat, ih, Nat.add_assoc]
    rw [Nat.add_left_comm (g a)]

private theorem sumNat_map_const_local {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ as ih =>
    simp only [List.map_cons, List.length_cons, sumNat, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem sumNat_map_mul_right_local {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNat (l.map fun x => f x * c) = sumNat (l.map f) * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a as ih => simp only [List.map_cons, sumNat, ih, Nat.add_mul]

private theorem finRange_len_local : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | k + 1 => by simp only [finRange, List.length_cons, List.length_map, finRange_len_local k]

private theorem filter_len_eq_sum_local {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumNat (l.map fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter, List.map_cons, sumNat]
    cases p a <;> simp [ih, Nat.add_comm]

/-- **Bridge 2 — Exact Zero-Rewinding Oracle-Squeezed Fiat–Shamir Soundness Bound
(`oracleSqueezed_fs_bad_bound_plan`):**
Across ANY adaptive `T`-query schedule `sched : List (Fin r.N)`, the exact fraction of oracle
reply tuples causing a revival step (and hence any false acceptance) is bounded by
$\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$ with **zero rewinding**! -/
theorem oracleSqueezed_fs_bad_bound_plan {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt)
    (liveDec : TranscriptPrefix Msg → Bool)
    (hLiveIff : ∀ pref, liveDec pref = true ↔ g.Live stmt pref)
    (stepAt : FsPlan Msg r.N) :
    (sched : List (Fin r.N)) → (hist : List (TranscriptPrefix Msg)) →
    planRevivalCount coinCard liveDec stepAt sched hist *
      (fsCumulativeBound g.badCard coinCard sched).2 ≤
    (fsCumulativeBound g.badCard coinCard sched).1 * schedSpaceCard coinCard sched
  | [], _ => Nat.le_refl 0
  | i :: rest, hist => by
    rw [planRevivalCount, fsCumulativeBound, schedSpaceCard]
    dsimp only
    let st := stepAt i hist
    let pref := st.1.val
    let m := st.2
    let prefDoom := !liveDec pref
    let bRest := fsCumulativeBound g.badCard coinCard rest
    let nRest := bRest.1
    let dRest := bRest.2
    let spRest := schedSpaceCard coinCard rest
    -- Split each `ch : Fin (coinCard i.val)` into step-0 revival contribution + rest contribution.
    have hSplit :
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          if prefDoom && liveDec (pref ++ [(m, ch.val)]) then spRest
          else planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) ≤
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          (if prefDoom && liveDec (pref ++ [(m, ch.val)]) then 1 else 0) * spRest +
          planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) := by
      apply sumNat_map_le_local
      intro ch _
      cases (prefDoom && liveDec (pref ++ [(m, ch.val)])) with
      | true =>
        simp only [↓reduceIte, Nat.one_mul]
        exact Nat.le_add_right _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        exact Nat.le_refl _
    rw [sumNat_map_add_local, sumNat_map_mul_right_local, ← filter_len_eq_sum_local] at hSplit
    -- Step-0 revival count is `≤ g.badCard i.val`.
    have hStep0Count :
        ((finRange (coinCard i.val)).filter fun ch =>
          prefDoom && liveDec (pref ++ [(m, ch.val)])).length ≤ g.badCard i.val := by
      cases hPD : liveDec pref with
      | true =>
        have hF : prefDoom = false := by simp [prefDoom, hPD]
        have hEmpty : ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length = 0 := by
          rw [filter_len_eq_sum_local]
          simp only [hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            sumNat_map_const_local, Nat.mul_zero]
        rw [hEmpty]
        exact Nat.zero_le _
      | false =>
        have hT : prefDoom = true := by simp [prefDoom, hPD]
        have hDoom : ¬ g.Live stmt pref := fun hL => by
          have := (hLiveIff pref).mpr hL
          rw [hPD] at this; cases this
        have hPrefLen : pref.length = i.val := st.1.property
        have hLt : pref.length < r.N := hPrefLen ▸ i.isLt
        have hFilterEq :
            ((finRange (coinCard i.val)).filter fun ch =>
              prefDoom && liveDec (pref ++ [(m, ch.val)])).length =
            ((finRange (coinCard pref.length)).filter fun ch =>
              liveDec (pref ++ [(m, ch.val)])).length := by
          rw [← hPrefLen]
          simp only [hT, Bool.true_and]
        rw [hFilterEq, ← hPrefLen]
        exact oracleSqueezed_fs_revival_count_le g coinCard stmt pref m hLt hDoom
          (fun ch => liveDec (pref ++ [(m, ch.val)]))
          (fun ch h => (hLiveIff _).mp h)
    -- Multiply `hSplit` by `coinCard i.val * dRest`.
    have hMul := Nat.mul_le_mul_right (coinCard i.val * dRest) hSplit
    rw [Nat.add_mul] at hMul
    -- Bound Term 1: `count0 * spRest * (C * dRest) ≤ (badCard * dRest) * (C * spRest)`.
    have hTerm1 :
        ((finRange (coinCard i.val)).filter fun ch =>
          prefDoom && liveDec (pref ++ [(m, ch.val)])).length * spRest *
            (coinCard i.val * dRest) ≤
        g.badCard i.val * dRest * (coinCard i.val * spRest) := by
      have hSc := Nat.mul_le_mul_right (dRest * (coinCard i.val * spRest)) hStep0Count
      have hL :
          ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length *
            (dRest * (coinCard i.val * spRest)) =
          ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length * spRest *
            (coinCard i.val * dRest) := by
        simp only [Nat.mul_assoc]
        congr 1
        calc dRest * (coinCard i.val * spRest)
            = (dRest * coinCard i.val) * spRest := (Nat.mul_assoc _ _ _).symm
          _ = spRest * (dRest * coinCard i.val) := Nat.mul_comm _ _
          _ = spRest * (coinCard i.val * dRest) := by rw [Nat.mul_comm dRest (coinCard i.val)]
      have hR :
          g.badCard i.val * (dRest * (coinCard i.val * spRest)) =
          g.badCard i.val * dRest * (coinCard i.val * spRest) := by
        rw [← Nat.mul_assoc]
      rwa [hL, hR] at hSc
    -- Bound Term 2 via IH on `rest` for every `ch : Fin (coinCard i.val)`.
    have hTerm2 :
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) *
            (coinCard i.val * dRest) ≤
        coinCard i.val * nRest * (coinCard i.val * spRest) := by
      rw [← sumNat_map_mul_right_local]
      have hEach :
          sumNat ((finRange (coinCard i.val)).map fun ch =>
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              (coinCard i.val * dRest)) ≤
          sumNat ((finRange (coinCard i.val)).map fun _ => nRest * spRest * coinCard i.val) := by
        apply sumNat_map_le_local
        intro ch _
        have hIH := oracleSqueezed_fs_bad_bound_plan g coinCard stmt liveDec hLiveIff stepAt rest
          ((pref ++ [(m, ch.val)]) :: hist)
        have hSc := Nat.mul_le_mul_right (coinCard i.val) hIH
        have hSwap :
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              (coinCard i.val * dRest) =
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              dRest * coinCard i.val := by
          rw [Nat.mul_comm (coinCard i.val) dRest, ← Nat.mul_assoc]
        rwa [hSwap]
      refine Nat.le_trans hEach ?_
      rw [sumNat_map_const_local, finRange_len_local]
      have hEq :
          coinCard i.val * (nRest * spRest * coinCard i.val) =
          coinCard i.val * nRest * (coinCard i.val * spRest) := by
        simp only [Nat.mul_assoc]
        congr 1; congr 1
        exact Nat.mul_comm spRest (coinCard i.val)
      exact Nat.le_of_eq hEq
    refine Nat.le_trans hMul ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add hTerm1 hTerm2

/-! ### 3.3 Counting on the actual reply tree -/

open Aurora.Proof.FoldCore
open Aurora.Proof.Soundcalc (ExactRat)

@[expose] def queryRevives {Msg : Type} (live : TranscriptPrefix Msg → Bool)
    (q : TranscriptPrefix Msg × Msg × Nat) : Bool :=
  !live q.1 && live (q.1 ++ [q.2])

/-- Count an event over all tuples of independent uniform replies. -/
@[expose] def replyCount {n : Nat} (card : Nat → Nat) :
    List (Fin n) → (List Nat → Nat) → Nat
  | [], f => f []
  | i :: rest, f =>
    sumNat ((finRange (card i.val)).map fun c => replyCount card rest (fun cs => f (c.val :: cs)))

private theorem replyCount_one {n : Nat} (card : Nat → Nat) (sched : List (Fin n)) :
    replyCount card sched (fun _ => 1) = schedSpaceCard card sched := by
  induction sched with
  | nil => rfl
  | cons i rest ih =>
    simp only [replyCount, ih, sumNat_map_const_local, finRange_len_local, schedSpaceCard]

private theorem countRevival {Msg : Type} {n : Nat} (card : Nat → Nat)
    (live : TranscriptPrefix Msg → Bool) (plan : FsPlan Msg n)
    (sched : List (Fin n)) (hist : List (TranscriptPrefix Msg)) :
    replyCount card sched (fun cs =>
      if (fsQueries card plan sched hist cs).any (queryRevives live) then 1 else 0) =
      planRevivalCount card live plan sched hist := by
  induction sched generalizing hist with
  | nil => rfl
  | cons i rest ih =>
    rw [replyCount, planRevivalCount]
    apply congrArg sumNat
    apply congrArg (fun f => (finRange (card i.val)).map f)
    funext c
    simp only [fsQueries, List.any_cons, Nat.mod_eq_of_lt c.isLt, queryRevives]
    cases h : (!live (plan i hist).1.val &&
      live ((plan i hist).1.val ++ [((plan i hist).2, c.val)])) <;>
      simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, replyCount_one, ih]

private theorem replyCount_cover {n : Nat} (card : Nat → Nat) (sched : List (Fin n))
    (a b c d : List Nat → Nat) (h : ∀ cs, a cs ≤ b cs + c cs + d cs) :
    replyCount card sched a ≤ replyCount card sched b +
      replyCount card sched c + replyCount card sched d := by
  induction sched generalizing a b c d with
  | nil => exact h []
  | cons i rest ih =>
    simp only [replyCount, ← sumNat_map_add_local]
    apply sumNat_map_le_local
    intro x hx
    exact ih _ _ _ _ (fun cs => h (x.val :: cs))

theorem schedSpaceCard_pos {n : Nat} (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) : 0 < schedSpaceCard card sched := by
  induction sched with
  | nil => exact Nat.zero_lt_one
  | cons i rest ih => exact Nat.mul_pos (hp i.val) ih

private theorem fsDen {n : Nat} (bad card : Nat → Nat) (sched : List (Fin n)) :
    (fsCumulativeBound bad card sched).2 = schedSpaceCard card sched := by
  induction sched with
  | nil => rfl
  | cons i rest ih => simp only [fsCumulativeBound, schedSpaceCard, ih]

/-- Exact state-restoration, interior-capacity and Merkle error sum.
This union bound requires no independence between events. -/
@[expose] def bcsTotalErrorBound (εsr εcap εmerkle : ExactRat) : ExactRat :=
  (εsr.add εcap).add εmerkle

@[expose] def fsError {n : Nat} (bad card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) : ExactRat :=
  ⟨(fsCumulativeBound bad card sched).1, schedSpaceCard card sched,
    schedSpaceCard_pos card hp sched⟩

@[expose] def replyMass {n : Nat} (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) (event : List Nat → Bool) : ExactRat :=
  ⟨replyCount card sched (fun cs => if event cs then 1 else 0),
    schedSpaceCard card sched, schedSpaceCard_pos card hp sched⟩

private theorem sumRat_le {n : Nat} (hn : 0 < n) (a b c d : Nat) (h : a ≤ b + c + d) :
    (ExactRat.mkPos a n hn).le (bcsTotalErrorBound (ExactRat.mkPos b n hn)
      (ExactRat.mkPos c n hn) (ExactRat.mkPos d n hn)) := by
  unfold bcsTotalErrorBound ExactRat.mkPos ExactRat.add ExactRat.le
  dsimp only
  have t := Nat.mul_le_mul_right (n * (n * n)) h
  simp only [Nat.add_mul, Nat.mul_assoc] at t ⊢
  exact t

/-- The finite experiment charges exactly the union of revival tuples,
capacity events and failed prefix extraction. External estimates for
the latter two must apply to this same experiment. -/
theorem fsPlan_union_bound {Msg : Type} {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (plan : FsPlan Msg r.N) (sched : List (Fin r.N)) (live : TranscriptPrefix Msg → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p)
    (accepted cap merkle : List Nat → Bool)
    (cover : ∀ cs, accepted cs = true →
      (fsQueries card plan sched [[]] cs).any (queryRevives live) = true ∨
        cap cs = true ∨ merkle cs = true)
    (εcap εmerkle : ExactRat) (hc : (replyMass card hp sched cap).le εcap)
    (hm : (replyMass card hp sched merkle).le εmerkle) :
    (replyMass card hp sched accepted).le
      (bcsTotalErrorBound (fsError g.badCard card hp sched) εcap εmerkle) := by
  let rev := fun cs => (fsQueries card plan sched [[]] cs).any (queryRevives live)
  have hr : (replyMass card hp sched rev).le (fsError g.badCard card hp sched) := by
    have h := oracleSqueezed_fs_bad_bound_plan g card a live hl plan sched [[]]
    rw [fsDen, ← countRevival] at h
    exact h
  refine Aurora.Prelude.ratBound_le_trans ?_
    (Aurora.Prelude.ratBound_add_le_add (Aurora.Prelude.ratBound_add_le_add hr hc) hm)
  apply sumRat_le (schedSpaceCard_pos card hp sched)
  apply replyCount_cover
  intro cs
  cases h : accepted cs with
  | false => exact Nat.zero_le _
  | true =>
    rcases cover cs h with hit | hit | hit <;> simp only [rev, hit, ↓reduceIte]
    · exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    · exact Nat.le_add_right_of_le (Nat.le_add_left _ _)
    · exact Nat.le_add_left _ _

/-- The first live prefix on an accepted branch is an actual logged revival.
Only decidable liveness is used to locate the flip. -/
theorem fs_accept_requires_revival_step {M : Type} {P Q : PresObj}
    {r : Recv Nat M P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (a : P.Stmt) (dead : ¬ P.Meaning a)
    (live : TranscriptPrefix M → Bool) (hl : ∀ p, live p = true ↔ g.Live a p)
    (tr : TranscriptPrefix M) (b : Q.Stmt) (log : List (TranscriptPrefix M × M × Nat))
    (ordered : QueriedInOrder tr log)
    (len : tr.length = r.N) (run : r.run a tr = some b) (out : Q.Meaning b) :
    log.any (queryRevives live) = true := by
  obtain ⟨k, hk, before, after⟩ :=
    rbr_state_restoration_first_flip g a dead live hl tr b len run out
  rw [List.take_succ_eq_append_getElem hk] at after
  refine List.any_eq_true.mpr ⟨_, ordered.mem k hk, ?_⟩
  rw [queryRevives, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact ⟨fun h => before ((hl _).mp h), (hl _).mpr after⟩

private theorem replyCount_mono {n : Nat} (card : Nat → Nat) (sched : List (Fin n))
    (a b : List Nat → Nat) (h : ∀ cs, a cs ≤ b cs) :
    replyCount card sched a ≤ replyCount card sched b := by
  induction sched generalizing a b with
  | nil => exact h []
  | cons i rest ih =>
    simp only [replyCount]
    apply sumNat_map_le_local
    exact fun x _ => ih _ _ (fun cs => h (x.val :: cs))

/-- Actual false acceptance mass for an adaptive, cached strategy on
independent finite tapes. There is no membership hypothesis for arbitrary
histories. Only a successful execution returning the accepted branch is
required, and the fallback cannot be selected on that execution. -/
theorem oracleSqueezed_fs_bad_bound {M K : Type} [DecidableEq K] {P Q : PresObj}
    {r : Recv Nat M P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (a : P.Stmt) (dead : ¬ P.Meaning a)
    (live : TranscriptPrefix M → Bool) (hl : ∀ p, live p = true ↔ g.Live a p)
    (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (addr : QueryKey M K) (s : SeenPlan M r.N) (fallback : M)
    (sched : List (Fin r.N)) (accepted : List Nat → Bool)
    (realized : ∀ cs, accepted cs = true → ∃ hist tr b,
      runSeen? addr card s sched [[]] cs = some hist ∧ tr ∈ hist ∧
      tr.length = r.N ∧ r.run a tr = some b ∧ Q.Meaning b) :
    (replyMass card hp sched accepted).le (fsError g.badCard card hp sched) := by
  let plan := s.toPlan addr fallback
  have bound := oracleSqueezed_fs_bad_bound_plan g card a live hl plan sched [[]]
  rw [fsDen, ← countRevival] at bound
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) bound
  apply replyCount_mono
  intro cs
  cases h : accepted cs with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨hist, tr, b, run, ht, len, hr, out⟩ := realized cs h
    have ordered := seen_queries_in_order addr card s fallback sched cs hist run tr ht
    have hit := fs_accept_requires_revival_step g a dead live hl tr b _ ordered len hr out
    simp only [plan, hit, ↓reduceIte, Nat.le_refl]

/-- Give the strategy credit for *any* realized complete branch on which
the actual receiver returns a successful terminal statement. -/
@[expose] def seenAccepted {M K A B : Type} [DecidableEq K]
    (r : Recv Nat M A B) (a : A) (terminal : B → Bool)
    (addr : QueryKey M K) (card : Nat → Nat) (s : SeenPlan M r.N)
    (sched : List (Fin r.N)) (cs : List Nat) : Bool :=
  match runSeen? addr card s sched [[]] cs with
  | none => false
  | some h => h.any fun tr =>
    decide (tr.length = r.N) && ((r.run a tr).map terminal).getD false

/-- The direct receiver experiment discharges realization from execution,
with no trace-coverage hypothesis. -/
theorem seenAccepted_bound {M K : Type} [DecidableEq K] {P Q : PresObj}
    {r : Recv Nat M P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (a : P.Stmt) (dead : ¬ P.Meaning a)
    (live : TranscriptPrefix M → Bool) (hl : ∀ p, live p = true ↔ g.Live a p)
    (terminal : Q.Stmt → Bool) (ht : ∀ b, terminal b = true → Q.Meaning b)
    (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (addr : QueryKey M K) (s : SeenPlan M r.N) (fallback : M) (sched : List (Fin r.N)) :
    (replyMass card hp sched (seenAccepted r a terminal addr card s sched)).le
      (fsError g.badCard card hp sched) := by
  apply oracleSqueezed_fs_bad_bound g a dead live hl card hp addr s fallback
  intro cs ok
  unfold seenAccepted at ok
  cases run : runSeen? addr card s sched [[]] cs with
  | none => rw [run] at ok; cases ok
  | some h =>
    rw [run] at ok
    obtain ⟨tr, mem, good⟩ := List.any_eq_true.mp ok
    obtain ⟨len, pass⟩ := Bool.and_eq_true_iff.mp good
    cases hr : r.run a tr with
    | none => rw [hr] at pass; cases pass
    | some b =>
      rw [hr] at pass
      exact ⟨h, tr, b, rfl, mem, of_decide_eq_true len, hr, ht b pass⟩

/-- A false statement passes only on the two-coin sequence `1,0`.
Returning to the initial address cannot create a second first answer. -/
@[expose] def seenExampleRecv : Recv Nat Unit Bool Unit :=
  ⟨2, fun a p => if a = false ∨ p = [((),1),((),0)] then some () else none⟩

@[expose] def seenExampleGhost : RbrGhost bitZeroPres trivialTargetPres seenExampleRecv where
  Live a p := a = false ∨ p = [((),1),((),0)]
  badCard i := if i = 0 then 0 else 1
  doomed_init _ dead live := by
    rcases live with h | h
    · exact dead h
    · cases h
  accept_live _ _ _ _ run _ := by
    unfold seenExampleRecv at run
    dsimp only at run
    split at run
    · assumption
    · cases run
  flip_bound a p m _ dead l nd flip := by
    have good : ∀ c ∈ l, p ++ [(m,c)] = [((),1),((),0)] := by
      intro c hc
      apply Decidable.byContradiction
      exact fun bad => flip c hc (fun live => live.elim (fun h => dead (Or.inl h)) bad)
    cases l with
    | nil => exact Nat.zero_le _
    | cons c cs =>
      have h := good c (.head _)
      cases cs with
      | nil =>
        cases p with
        | nil => cases h
        | cons => exact Nat.le_refl _
      | cons d ds =>
        have eq := List.append_cancel_left (h.trans (good d (.tail _ (.head _))).symm)
        have cd : c = d := congrArg Prod.snd (List.cons.inj eq).1
        exact False.elim (nd.1 (by rw [cd]; exact .head _))
  pullWit _ _ _ _ _ := ()

/-- Two of eight independent tapes accept, and the third cell is
discarded on both. Instantiate the universal false-acceptance bound. -/
theorem seenAccepted_witness :
    let key := fun (p : TranscriptPrefix Unit) (_ : Unit) => p
    let card := fun _ : Nat => 2
    let hp : ∀ i, 0 < card i := fun _ => Nat.zero_lt_succ _
    let sched : List (Fin 2) := [0,1,0]
    let ok := seenAccepted seenExampleRecv true (fun _ => true) key card seenExample sched
    ok [1,0,0] = true ∧ ok [0,0,1] = false ∧
    (replyMass card hp sched ok).num = 2 ∧ (replyMass card hp sched ok).den = 8 ∧
    (replyMass card hp sched ok).le (fsError seenExampleGhost.badCard card hp sched) := by
  intro key card hp sched ok
  refine ⟨rfl, rfl, by decide +kernel, rfl, ?_⟩
  exact seenAccepted_bound seenExampleGhost true (by intro h; cases h)
    (fun p => decide (true = false ∨ p = [((),1),((),0)])) (fun _ => iff_of_eq decide_eq_true_eq)
    (fun _ => true) (fun _ _ => trivial) card hp key seenExample () sched

end Aurora.Proof.QromDuplex

end
