module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.BeltLatchWal
public import Aurora.Prob.OwlAgility.Emulation

/-!
# Single puncture in a binary ticket tree

The two children of a seed are two distinct inputs of one public random
oracle. The holder of the punctured state has one sibling seed per level.
The distinguishing game includes the entire resulting latch and grants
adaptive access to that same oracle. Its bound is for classical queries.
-/

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Hash256)
open Aurora.Prob.FinProb Aurora.Prob.OwlAgility

set_option autoImplicit false

variable {n : Nat}

abbrev TicketHash (n : Nat) := (Fin n × Fin 2) → Fin n
abbrev TicketCoPath (n : Nat) := List (Bool × Fin n)

structure GgmTicketTree (n : Nat) where
  root : Fin n

@[expose] def ticketBranch (b : Bool) : Fin 2 := if b then 1 else 0

@[expose] def evalTicket (H : TicketHash n) : Fin n → List Bool → Fin n
  | k, [] => k
  | k, b :: bs => evalTicket H (H (k, ticketBranch b)) bs

/-- Each pair records the direction of the erased child and the seed of the other child. -/
@[expose] def punctureAt (H : TicketHash n) : GgmTicketTree n → List Bool → TicketCoPath n
  | _, [] => []
  | t, b :: bs =>
    (b, H (t.root, ticketBranch (!b))) :: punctureAt H ⟨H (t.root, ticketBranch b)⟩ bs

/-- Descend from the unique sibling at the first differing bit. -/
@[expose] def evalAtCoPath (H : TicketHash n) : TicketCoPath n → List Bool → Option (Fin n)
  | (b, sibling) :: rest, c :: cs =>
    if b = c then evalAtCoPath H rest cs
    else if rest.length = cs.length then some (evalTicket H sibling cs) else none
  | _, _ => none

theorem punctureAt_length (H : TicketHash n) (t : GgmTicketTree n) (i : List Bool) :
    (punctureAt H t i).length = i.length := by
  induction i generalizing t with
  | nil => rfl
  | cons b bs ih => simp only [punctureAt, List.length_cons, ih]

theorem evalAtCoPath_exact (H : TicketHash n) (t : GgmTicketTree n) (i j : List Bool) :
    evalAtCoPath H (punctureAt H t i) j =
      if i.length = j.length ∧ i ≠ j then some (evalTicket H t.root j) else none := by
  induction i generalizing t j with
  | nil => cases j <;> simp [punctureAt, evalAtCoPath]
  | cons b bs ih =>
    cases j with
    | nil => simp [punctureAt, evalAtCoPath]
    | cons c cs =>
      by_cases h : b = c
      · subst c
        simp [punctureAt, evalAtCoPath, ih, evalTicket]
      · have hc : (!b) = c := by cases b <;> cases c <;> first | rfl | exact False.elim (h rfl)
        simp [punctureAt, evalAtCoPath, h, hc, punctureAt_length, evalTicket]

/-- Most significant bit first. The depth fixes the width of the index. -/
@[expose] def ticketIndex : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2^bs.length else 0) + ticketIndex bs

/-- Complete persistent state after approval. The latch contains only public
message digests, counters and storage status. Its next index is the incarnation. -/
structure TicketApproval (n : Nat) where
  latch : BeltLatchState
  coPath : TicketCoPath n

@[expose] def ticketReady (s : BeltLatchState) (msg : Hash256) (idx : List Bool) : Bool :=
  s.ready && decide (s.nextLeafIdx = ticketIndex idx) && (s.burn msg).ready

/-- Rule 1 advances the incarnation at approval. Rule P retains just the
co-path and the checkpointed log before releasing the volatile leaf.
The transition assumes replacement of the original secret storage. -/
@[expose] def approveTicket (H : TicketHash n) (tree : GgmTicketTree n)
    (s : BeltLatchState) (msg : Hash256) (idx : List Bool) :
    Option (TicketApproval n × Fin n) :=
  if ticketReady s msg idx then
    let saved : TicketApproval n := ⟨s.burn msg, punctureAt H tree idx⟩
    some (saved, evalTicket H tree.root idx)
  else none

theorem approveTicket_sound (H : TicketHash n) (tree : GgmTicketTree n) (s : BeltLatchState)
    (msg : Hash256) (idx : List Bool) (saved : TicketApproval n) (leaf : Fin n)
    (ok : approveTicket H tree s msg idx = some (saved, leaf)) :
    leaf = evalTicket H tree.root idx ∧ saved.latch.ready = true ∧
    saved.latch.nextLeafIdx = s.nextLeafIdx + 1 ∧
    (∀ mode, (saved.latch.crash mode).wal.anchorGen = ticketIndex idx + 1) ∧
    evalAtCoPath H saved.coPath idx = none ∧
    ∀ j, idx.length = j.length → idx ≠ j →
      evalAtCoPath H saved.coPath j = some (evalTicket H tree.root j) := by
  unfold approveTicket at ok
  split at ok
  · rename_i ready
    simp only [ticketReady, Bool.and_eq_true, decide_eq_true_eq] at ready
    cases ok
    refine ⟨rfl, ready.2, rfl, ?_, ?_, ?_⟩
    · intro mode
      rw [BeltLatchState.crash_anchor, ← ready.1.2]
      rfl
    · simp [evalAtCoPath_exact]
    · intro j len ne
      exact (evalAtCoPath_exact H tree idx j).trans (ite_eq_left ⟨len, ne⟩)
  · contradiction

abbrev TicketOracle (n : Nat) :=
  OracleComp (Fin n × Fin 2) (fun _ => Fin n) Bool

namespace TicketGame

abbrev Observer (n : Nat) := TicketCoPath n → Fin n → TicketOracle n
abbrev SeedGame (n : Nat) := OracleComp (PrfRoIn n 2) (PrfRoOut n 2 n) Bool

/-- The challenger queries the sibling before the path child and discloses
only the former seed and the recursively generated view to the observer. -/
@[expose] def walk : Fin n → List Bool → Observer n → TicketOracle n
  | k, [], A => A [] k
  | k, b :: bs, A =>
    .query (k, ticketBranch (!b)) fun sibling =>
      .query (k, ticketBranch b) fun child =>
        walk child bs (fun cp leaf => A ((b, sibling) :: cp) leaf)

@[expose] def liftPublic : TicketOracle n → SeedGame n
  | .pure a => .pure a
  | .query op k => .query (.inr op) (fun v => liftPublic (k v))

/-- The syntax-tree challenger computes exactly the co-path and leaf of the
deterministic implementation for every fixed public function table. -/
theorem walk_table (F : Fin 2 → Fin n) (H : Fin (n * 2) → Fin n)
    (k : Fin n) (idx : List Bool) (A : Observer n) :
    let hash : TicketHash n := fun p => H (packSeedDom p.1 p.2)
    runPrfOnTables F H (liftPublic (walk k idx A)) =
      runPrfOnTables F H (liftPublic (A (punctureAt hash ⟨k⟩ idx) (evalTicket hash k idx))) := by
  induction idx generalizing A k with
  | nil => rfl
  | cons b bs ih =>
    dsimp only [walk, liftPublic, runPrfOnTables, punctureAt, evalTicket]
    exact ih _ (fun cp leaf => A ((b, H (packSeedDom k (ticketBranch (!b)))) :: cp) leaf)

private theorem walk_budget (q : Nat) (idx : List Bool) (A : Observer n)
    (budget : ∀ cp leaf, WithinTotalQueries q (A cp leaf)) (k : Fin n) :
    WithinTotalQueries (q + 2 * idx.length) (walk k idx A) := by
  induction idx generalizing A k with
  | nil => exact budget [] k
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    exact .query _ _ fun sibling => .query _ _ fun child =>
      ih (fun cp leaf => A ((b, sibling) :: cp) leaf) (fun _ _ => budget _ _) child

private theorem lift_budget {q : Nat} {t : TicketOracle n} (budget : WithinTotalQueries q t) :
    WithinBudget ⟨0, q⟩ (liftPublic t) := by
  induction budget with
  | pure => exact .pure _ _
  | query op cont _ ih => exact .queryRight op _ ih

private theorem lift_route (k : Fin n) (t : TicketOracle n) :
    routePrfReal k (liftPublic t) = routePairToFlat t := by
  induction t with
  | pure => rfl
  | query op cont ih =>
    obtain ⟨s, x⟩ := op
    simp only [liftPublic, routePrfReal, routePairToFlat]
    exact congrArg (OracleComp.query (packSeedDom s x)) (funext ih)

private def project {I : Type} {O : I → Type} (H : OracleHandler I O)
    (s : H.State) (t : OracleComp I O Bool) := (H.evalFrom s t).map Prod.snd

private theorem projectionStep {α β σ τ : Type} (d : SampleDist α) (f : α → β)
    (g : β → SampleDist (σ × Bool)) (h : α → SampleDist (τ × Bool))
    (agree : ∀ a, (SampleDist.tv ((g (f a)).map Prod.snd) ((h a).map Prod.snd)).num = 0) :
    (SampleDist.tv (((d.map f).bind g).map Prod.snd) ((d.bind h).map Prod.snd)).num = 0 := by
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ _) ?_
  refine tv_zero_trans (sampleDist_map_bind_tv_zero _ _ _) ?_
  refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero _ _ _))
  exact sampleDist_bind_inner_congr_tv_zero d (fun a _ => agree a)

private theorem realRoute (hn : 0 < n) (k : Fin n) (c : RoCache (n * 2) n)
    (t : SeedGame n) :
    (SampleDist.tv (project (realSeededRoPrf n 2 n hn hn) (k,c) t)
      (project (lazyRoHandler (n * 2) n hn) c (routePrfReal k t))).num = 0 := by
  induction t generalizing c with
  | pure => exact sampleDist_tv_self _
  | query op cont ih =>
    let R := realSeededRoPrf n 2 n hn hn
    let P := lazyRoHandler (n * 2) n hn
    cases op with
    | inl x =>
      have step : R.handle (k,c) (.inl x) =
          (P.handle c (packSeedDom k x)).map (fun p => ((k,p.1),p.2)) := by
        dsimp only [R, P, realSeededRoPrf, lazyRoHandler]
        cases c (packSeedDom k x) <;> rfl
      change (SampleDist.tv
        (((R.handle (k,c) (.inl x)).bind (fun p => R.evalFrom p.1 (cont p.2))).map Prod.snd)
        (((P.handle c (packSeedDom k x)).bind (fun p =>
          P.evalFrom p.1 (routePrfReal k (cont p.2)))).map Prod.snd)).num = 0
      rw [step]
      apply projectionStep
      exact fun p => ih p.2 p.1
    | inr p =>
      obtain ⟨s,x⟩ := p
      have step : R.handle (k,c) (.inr (s,x)) =
          (P.handle c (packSeedDom s x)).map (fun p => ((k,p.1),p.2)) := by
        dsimp only [R, P, realSeededRoPrf, lazyRoHandler]
        cases c (packSeedDom s x) <;> rfl
      change (SampleDist.tv
        (((R.handle (k,c) (.inr (s,x))).bind (fun p => R.evalFrom p.1 (cont p.2))).map Prod.snd)
        (((P.handle c (packSeedDom s x)).bind (fun p =>
          P.evalFrom p.1 (routePrfReal k (cont p.2)))).map Prod.snd)).num = 0
      rw [step]
      apply projectionStep
      exact fun p => ih p.2 p.1

private theorem idealPublic (hn : 0 < n) (l : RoCache 2 n) (c : RoCache (n * 2) n)
    (t : TicketOracle n) :
    (SampleDist.tv (project (idealIndepRoPrf n 2 n hn) (l,c) (liftPublic t))
      (project (lazyRoHandler (n * 2) n hn) c (routePairToFlat t))).num = 0 := by
  induction t generalizing c with
  | pure => exact sampleDist_tv_self _
  | query op cont ih =>
    obtain ⟨s,x⟩ := op
    have step : (idealIndepRoPrf n 2 n hn).handle (l,c) (.inr (s,x)) =
        ((lazyRoHandler (n * 2) n hn).handle c (packSeedDom s x)).map
          (fun p => ((l,p.1),p.2)) := rfl
    let I := idealIndepRoPrf n 2 n hn
    let P := lazyRoHandler (n * 2) n hn
    change (SampleDist.tv
      (((I.handle (l,c) (.inr (s,x))).bind (fun p =>
        I.evalFrom p.1 (liftPublic (cont p.2)))).map Prod.snd)
      (((P.handle c (packSeedDom s x)).bind (fun p =>
        P.evalFrom p.1 (routePairToFlat (cont p.2)))).map Prod.snd)).num = 0
    rw [step]
    apply projectionStep
    exact fun p => ih p.2 p.1

private theorem idealFresh (hn : 0 < n) (l : RoCache 2 n) (c : RoCache (n * 2) n)
    (x : Fin 2) (fresh : l x = none) (t : Fin n → SeedGame n) :
    (SampleDist.tv (project (idealIndepRoPrf n 2 n hn) (l,c) (.query (.inl x) t))
      ((uniformFin n hn).bind fun a =>
        project (idealIndepRoPrf n 2 n hn) (l.insert x a, c) (t a))).num = 0 := by
  have step : (idealIndepRoPrf n 2 n hn).handle (l,c) (.inl x) =
      (uniformFin n hn).map (fun a => ((l.insert x a,c),a)) := by
    dsimp only [idealIndepRoPrf, parHandler, lazyRoHandler]
    rw [fresh] <;> rfl
  let I := idealIndepRoPrf n 2 n hn
  change (SampleDist.tv
    (((I.handle (l,c) (.inl x)).bind (fun p => I.evalFrom p.1 (t p.2))).map Prod.snd)
    ((uniformFin n hn).bind fun a => (I.evalFrom (l.insert x a, c) (t a)).map Prod.snd)).num = 0
  rw [step]
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ _) ?_
  exact sampleDist_map_bind_tv_zero _ _ _


/-- One hidden-key game for the first branching, with all later child
expansions and observer queries routed to the public oracle. -/
@[expose] def branchGame (b : Bool) (bs : List Bool) (A : Observer n) : SeedGame n :=
  .query (.inl (ticketBranch (!b))) fun sibling =>
    .query (.inl (ticketBranch b)) fun child =>
      liftPublic (walk child bs fun cp leaf => A ((b,sibling) :: cp) leaf)

@[expose] def pathGame (hn : 0 < n) (idx : List Bool) (A : Observer n) : SampleDist Bool :=
  (uniformFin n hn).bind fun k =>
    ((lazyRoHandler (n * 2) n hn).evalFrom (fun _ => none)
      (routePairToFlat (walk k idx A))).map Prod.snd

@[expose] def independentBranch (hn : 0 < n) (b : Bool) (bs : List Bool) (A : Observer n) :=
  (uniformFin n hn).bind fun sibling =>
    pathGame hn bs (fun cp leaf => A ((b,sibling) :: cp) leaf)

private theorem branchReal (hn : 0 < n) (b : Bool) (bs : List Bool) (A : Observer n) :
    (SampleDist.tv ((realSeededRoPrf n 2 n hn hn).evalDist (branchGame b bs A))
      (pathGame hn (b :: bs) A)).num = 0 := by
  unfold OracleHandler.evalDist pathGame
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ _) ?_
  refine tv_zero_trans (sampleDist_product_bind_tv_zero (uniformFin n hn)
    (SampleDist.pure (fun _ : Fin (n * 2) => (none : Option (Fin n)))) _) ?_
  refine sampleDist_bind_inner_congr_tv_zero (uniformFin n hn) ?_
  intro k _
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  have route : routePrfReal k (branchGame b bs A) = routePairToFlat (walk k (b :: bs) A) := by
    simp only [branchGame, walk, routePrfReal, routePairToFlat, lift_route]
  have h := realRoute hn k (fun _ => none) (branchGame b bs A)
  rw [route] at h
  exact h

private theorem branchIdeal (hn : 0 < n) (b : Bool) (bs : List Bool) (A : Observer n) :
    (SampleDist.tv ((idealIndepRoPrf n 2 n hn).evalDist (branchGame b bs A))
      (independentBranch hn b bs A)).num = 0 := by
  have empty : (idealIndepRoPrf n 2 n hn).initDist =
      SampleDist.pure ((fun _ => none), (fun _ => none)) := rfl
  unfold OracleHandler.evalDist independentBranch branchGame
  rw [empty]
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ _) ?_
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  refine tv_zero_trans (idealFresh hn _ _ (ticketBranch (!b)) rfl _) ?_
  refine sampleDist_bind_inner_congr_tv_zero (uniformFin n hn) ?_
  intro sibling _
  have fresh : (RoCache.insert (fun _ => none) (ticketBranch (!b)) sibling)
      (ticketBranch b) = none := by cases b <;> rfl
  refine tv_zero_trans (idealFresh hn _ _ _ fresh _) ?_
  refine sampleDist_bind_inner_congr_tv_zero (uniformFin n hn) ?_
  intro child _
  exact idealPublic hn _ _ (walk child bs (fun cp leaf => A ((b,sibling) :: cp) leaf))

private theorem hop (hn : 0 < n) (q : Nat) (b : Bool) (bs : List Bool) (A : Observer n)
    (budget : ∀ cp leaf, WithinTotalQueries q (A cp leaf)) :
    QProb.le (SampleDist.tv (pathGame hn (b :: bs) A) (independentBranch hn b bs A))
      (roPrfAdvBound (q + 2 * bs.length) n hn) := by
  let t := branchGame b bs A
  have cost : WithinBudget ⟨2, q + 2 * bs.length⟩ t := by
    exact .queryLeft _ _ fun sibling => .queryLeft _ _ fun child =>
      lift_budget (walk_budget q bs (fun cp leaf => A ((b,sibling) :: cp) leaf)
        (fun _ _ => budget _ _) child)
  have bound := roPrf_tv_le_of_withinBudget n 2 n hn (by decide) hn 2 _ t cost
  exact sampleDist_tv_le_of_zero_left (sampleDist_tv_zero_symm (branchReal hn b bs A))
    (sampleDist_tv_le_of_zero_right (branchIdeal hn b bs A) bound)

/-- Both games draw an independent challenge coin. Only the fresh game uses
it. The key, public oracle, punctured path and observer are unchanged. -/
@[expose] def experiment (hn : 0 < n) (idx : List Bool) (A : Observer n) (real : Bool) :=
  (uniformFin n hn).bind fun fresh =>
    pathGame hn idx (fun cp leaf => A cp (if real then leaf else fresh))

@[expose] def advantage (hn : 0 < n) (q : Nat) : Nat → QProb
  | 0 => QProb.zero
  | L+1 =>
    let δ := roPrfAdvBound (q + 2 * L) n hn
    QProb.add δ (QProb.add (advantage hn q L) δ)

private theorem tv_reverse {α : Type} [DecidableEq α] {d e : SampleDist α} {δ : QProb}
    (h : QProb.le (SampleDist.tv d e) δ) : QProb.le (SampleDist.tv e d) δ := by
  have num : (SampleDist.tv e d).num = (SampleDist.tv d e).num := by
    unfold SampleDist.tv
    dsimp only
    have flip (a b : Nat) : absDiff a b = absDiff b a := Nat.add_comm _ _
    rw [listSumNat_map_eq_of_support _ (dedupList (e.vals ++ d.vals))
      (dedupList (d.vals ++ e.vals)) (nodup_dedupList _) (nodup_dedupList _)
      (fun x _ => by rw [mem_dedupList_iff, mem_dedupList_iff, List.mem_append,
        List.mem_append, or_comm])]
    exact congrArg listSumNat (List.map_congr_left fun _ _ => flip _ _)
  have den : (SampleDist.tv e d).den = (SampleDist.tv d e).den := Nat.mul_right_comm _ _ _
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at h ⊢
  rwa [num, den]

private theorem step (hn : 0 < n) (q : Nat) (b : Bool) (bs : List Bool) (A : Observer n)
    (budget : ∀ cp leaf, WithinTotalQueries q (A cp leaf)) (real : Bool) :
    QProb.le (SampleDist.tv (experiment hn (b :: bs) A real)
      ((uniformFin n hn).bind fun sibling =>
        experiment hn bs (fun cp leaf => A ((b,sibling) :: cp) leaf) real))
      (roPrfAdvBound (q + 2 * bs.length) n hn) := by
  let U := uniformFin n hn
  refine sampleDist_tv_le_of_zero_right (sampleDist_bind_comm_tv_zero U U
    (fun fresh sibling => pathGame hn bs (fun cp leaf =>
      A ((b,sibling) :: cp) (if real then leaf else fresh)))) ?_
  refine sampleDist_tv_bind_le_of_pointwise U _ _ _ ?_
  intro fresh _
  exact hop hn q b bs (fun cp leaf => A cp (if real then leaf else fresh))
    (fun _ _ => budget _ _)

/-- Replace two children at a time on the punctured path. Each replacement
is charged once in each game so that the fresh game still gives the
observer the real, correlated sibling roots. -/
theorem hybrid (hn : 0 < n) (q : Nat) (idx : List Bool) (A : Observer n)
    (budget : ∀ cp leaf, WithinTotalQueries q (A cp leaf)) :
    QProb.le (SampleDist.tv (experiment hn idx A true) (experiment hn idx A false))
      (advantage hn q idx.length) := by
  induction idx generalizing A with
  | nil =>
    apply sampleDist_tv_zero_le
    exact sampleDist_bind_comm_tv_zero (uniformFin n hn) (uniformFin n hn)
      (fun _ k => ((lazyRoHandler (n * 2) n hn).evalFrom (fun _ => none)
        (routePairToFlat (A [] k))).map Prod.snd)
  | cons b bs ih =>
    let mid (real : Bool) := (uniformFin n hn).bind fun sibling =>
      experiment hn bs (fun cp leaf => A ((b,sibling) :: cp) leaf) real
    have inner : QProb.le (SampleDist.tv (mid true) (mid false))
        (advantage hn q bs.length) := by
      refine sampleDist_tv_bind_le_of_pointwise (uniformFin n hn) _ _ _ ?_
      intro sibling _
      exact ih (fun cp leaf => A ((b,sibling) :: cp) leaf) (fun _ _ => budget _ _)
    rw [List.length_cons, advantage]
    exact QProb.le_trans (sampleDistTv_triangle _ (mid true) _)
      (QProb.add_le_add (step hn q b bs A budget true)
        (QProb.le_trans (sampleDistTv_triangle (mid true) (mid false) _)
          (QProb.add_le_add inner (tv_reverse (step hn q b bs A budget false)))))

end TicketGame

/-- The public digest and counter are fixed before drawing the root. After
successful approval the observer receives the complete persistent state
and either the erased ticket or an independent uniform value. The bound is
twice the sum of (q + 2i)/n for 0 ≤ i < L. Only queries to the public
oracle count. At each level the two child requests belong to the keyed
interface, while all subsequent requests use the public oracle. -/
theorem leave_out_ticket_stays_uniform (hn : 0 < n) (q : Nat) (idx : List Bool)
    (s : BeltLatchState) (msg : Hash256) (ready : ticketReady s msg idx = true)
    (A : TicketApproval n → Fin n → TicketOracle n)
    (budget : ∀ saved leaf, WithinTotalQueries q (A saved leaf)) :
    let view : TicketGame.Observer n := fun cp leaf => A ⟨s.burn msg, cp⟩ leaf
    (∀ (H : TicketHash n) (tree : GgmTicketTree n),
      approveTicket H tree s msg idx =
        some (⟨s.burn msg, punctureAt H tree idx⟩, evalTicket H tree.root idx)) ∧
    QProb.le (SampleDist.tv (TicketGame.experiment hn idx view true)
      (TicketGame.experiment hn idx view false)) (TicketGame.advantage hn q idx.length) := by
  intro view
  exact ⟨fun H tree => by simp [approveTicket, ready],
    TicketGame.hybrid hn q idx view (fun _ _ => budget _ _)⟩

theorem ticket_depth_two_witness :
    let idx := [true,false]
    let s := BeltLatchState.init 7 2 default
    let H : TicketHash 256 := fun p => 2 * p.1 + (if p.2 = 0 then 0 else 1)
    let cp := punctureAt H ⟨30⟩ idx
    ticketReady s default idx = true ∧ cp = [(true,60),(false,123)] ∧
    evalAtCoPath H cp idx = none ∧ evalAtCoPath H cp [false,false] = some 120 ∧
    evalAtCoPath H cp [false,true] = some 121 ∧ evalAtCoPath H cp [true,true] = some 123 ∧
    QProb.eq (TicketGame.advantage (n := 256) (by decide) 1 2) ⟨8,256,by decide⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Aurora.Protocol.CustodyAndSettlement
end
