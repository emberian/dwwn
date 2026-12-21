module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.SequentialRevelation
public import Aurora.Protocol.Custody.DarkCowClearing
public import Aurora.Protocol.Custody.DarkCowRing

/-!
# Finite information leakage and shill collateral

Ferreira et al., 2609.27402 §§6–7. Prices and ranks are distinct. Ticket
multiplicities give exact rational probabilities, with a common denominator
N. Each expectation below is multiplied by the number of joint draws.
This avoids both rounding and division by the mass of an impossible event.

For fixed opponents, moving the floor from rank j to j+1 removes exactly
the atom j+1. The difference in posted revenues is its discrete virtual
surplus, including the entire atom in the case of an ironed tie. Summing
these differences on the winning part of the abort event telescopes.
-/

set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.SRA

@[expose] def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun a => k * f a) = k * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero k).symm
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

private theorem total_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem total_zero {α : Type} (xs : List α) :
    total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢; exact ih

private theorem total_one {α : Type} (xs : List α) :
    total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- A finite marginal. Each sample records the price and rank of its private
type under the registered schedule. Repeated draws represent its mass. -/
structure Marginal where
  table : Schedule
  samples : Schedule
  deriving Repr

@[expose] def Marginal.draws (m : Marginal) := m.samples.map Prod.snd

@[expose] def beats (bar rank : Nat) : Nat := if bar < rank then 1 else 0

@[expose] def Marginal.tailMass (m : Marginal) (bar : Nat) := total m.draws (beats bar)

@[expose] def Marginal.curve (m : Marginal) (bar : Nat) :=
  threshold m.table bar * m.tailMass bar

/-- Registration condition on the revenue curve. Rank zero excludes the
negative virtual values. All remaining rank blocks have nonnegative
marginal revenue. In particular curve 0 is optimal among committed floors. -/
def Marginal.Registered (m : Marginal) (N : Nat) : Prop :=
  m.draws.length = N ∧
  (m.table.Pairwise fun x y => x.1 < y.1 ∧ x.2 ≤ y.2) ∧
  (∀ s ∈ m.samples, s ∈ m.table) ∧
  (∀ a b, a ≤ b → m.curve b ≤ m.curve a)

@[expose] def Marginal.virtualAtom (m : Marginal) (j : Nat) := m.curve j - m.curve (j+1)

/-- Reference sum of the virtual atoms, used only in the proof. -/
@[expose] def Marginal.virtualInterval (m : Marginal) (lo n : Nat) :=
  total (List.range n) fun i => m.virtualAtom (lo + i)

theorem virtualInterval_telescope (m : Marginal) (N lo n : Nat) (reg : m.Registered N) :
    m.virtualInterval lo n + m.curve (lo+n) = m.curve lo := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    have step : m.virtualInterval lo (n+1) = m.virtualInterval lo n + m.virtualAtom (lo+n) := by
      simp only [Marginal.virtualInterval, total, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    rw [step, Marginal.virtualAtom, ← Nat.add_assoc lo n 1,
      Nat.add_assoc, Nat.sub_add_cancel (reg.2.2.2 _ _ (Nat.le_succ _)), ih]

/-- Compute the interval mass from its two endpoints. Cost is independent
of gaps in the rank numbering. -/
@[expose] def Marginal.vs (m : Marginal) (other floor cut : Nat) :=
  let lo := max other floor
  m.curve lo - m.curve (lo + (cut - lo))

theorem virtualSurplus_eq_sum (m : Marginal) (N other floor cut : Nat) (reg : m.Registered N) :
    m.vs other floor cut = m.virtualInterval (max other floor) (cut - max other floor) := by
  have h := virtualInterval_telescope m N (max other floor) (cut - max other floor) reg
  dsimp only [Marginal.vs]
  omega

@[expose] def Marginal.paid (m : Marginal) (other floor : Nat) :=
  total m.draws (fun r => payment m.table r other floor)

private theorem paid_eq (m : Marginal) (other floor : Nat) :
    m.paid other floor = m.curve (max other floor) := by
  unfold Marginal.paid Marginal.curve Marginal.tailMass
  rw [← total_mul]
  apply congrArg (total m.draws)
  funext r
  simp only [payment, beats]
  split <;> simp

@[expose] def event (cut peak : Nat) : Nat := if peak ≤ cut then 1 else 0

@[expose] def Marginal.mass (m : Marginal) (other : Nat) (f : Nat → Nat) :=
  total m.draws fun r => f (max other r)

@[expose] def Marginal.truncated (m : Marginal) (other floor cut : Nat) :=
  total m.draws fun r => if abortCut r other cut then payment m.table r other floor else 0

private theorem complement (m : Marginal) (other cut : Nat) (ho : other ≤ cut) :
    m.mass other (event cut) + m.tailMass cut = m.draws.length := by
  unfold Marginal.mass Marginal.tailMass
  rw [← total_add]
  have eq : (fun r => event cut (max other r) + beats cut r) = fun _ => 1 := by
    funext r
    unfold event beats
    split <;> split <;> omega
  rw [eq]
  exact total_one _

/-- Discrete integration by parts. Above the cut, every winner would
have paid the same threshold. This is the boundary term. -/
private theorem boundary (m : Marginal) (other floor cut : Nat) (ho : other ≤ cut)
    (hf : floor ≤ cut) :
    m.truncated other floor cut + threshold m.table (max other floor) * m.tailMass cut =
      m.curve (max other floor) := by
  rw [← paid_eq, Marginal.paid, Marginal.truncated, Marginal.tailMass, ← total_mul, ← total_add]
  apply congrArg (total m.draws)
  funext r
  by_cases low : r ≤ cut
  · simp [abortCut, Nat.max_le.mpr ⟨ho, low⟩, beats, Nat.not_lt.mpr low]
  · have h : max other floor < r := by omega
    simp [abortCut, show ¬ max other r ≤ cut by omega, beats, Nat.lt_of_not_le low, payment, h]

private theorem tail_le (m : Marginal) (bar : Nat) : m.tailMass bar ≤ m.draws.length := by
  have h := total_mono m.draws (beats bar) (fun _ => 1)
    (by intro r; unfold beats; split <;> decide)
  rw [total_one] at h
  exact h

/-- Posting the cut price cannot beat the reserve. The removed tail
pays at least its proportional share of the floor's expected revenue. -/
private theorem boundary_bound (m : Marginal) (N bar cut count : Nat)
    (reg : m.Registered N) (le : bar ≤ cut) (hc : count + m.tailMass cut = N) :
    N * m.curve cut ≤ m.curve 0 * count +
      N * (threshold m.table bar * m.tailMass cut) := by
  have h : m.curve bar ≤ N * threshold m.table bar := by
    rw [Nat.mul_comm N, Marginal.curve]
    exact Nat.mul_le_mul_left _ (reg.1 ▸ tail_le m bar)
  calc
    _ ≤ N * m.curve bar := Nat.mul_le_mul_left _ (reg.2.2.2 _ _ le)
    _ = m.curve bar * count + m.curve bar * m.tailMass cut := by
      rw [← Nat.mul_add, hc, Nat.mul_comm]
    _ ≤ m.curve 0 * count + (N * threshold m.table bar) * m.tailMass cut :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (reg.2.2.2 _ _ (Nat.zero_le bar))) (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [Nat.mul_assoc]

private theorem row_leakage (m : Marginal) (N other floor cut : Nat)
    (reg : m.Registered N) (hf : floor ≤ cut) :
    N * m.truncated other floor cut ≤ N * m.vs other floor cut +
      m.curve 0 * m.mass other (event cut) := by
  by_cases ho : other ≤ cut
  · have le := Nat.max_le.mpr ⟨ho,hf⟩
    have h := boundary_bound m N _ cut _ reg le ((complement m other cut ho).trans reg.1)
    have b := congrArg (N * ·) (boundary m other floor cut ho hf)
    have t := virtualInterval_telescope m N (max other floor) (cut - max other floor) reg
    rw [Nat.add_sub_of_le le] at t
    rw [Nat.mul_add, ← t, Nat.mul_add] at b
    rw [virtualSurplus_eq_sum m N other floor cut reg]
    omega
  · have e : m.truncated other floor cut = 0 := by
      unfold Marginal.truncated
      have no : ∀ r, abortCut r other cut = false := by
        intro r
        simp [abortCut, show ¬ max other r ≤ cut by omega]
      simp only [no, Bool.false_eq_true, ↓reduceIte, total_zero]
    rw [e, Nat.mul_zero]
    exact Nat.zero_le _

/-- Monopoly revenue, maximized over actual support prices, in units of 1/N.
Between consecutive prices demand is constant, so the right endpoint is best. -/
@[expose] def Marginal.posted (m : Marginal) (p : Nat) :=
  p * total m.samples (fun s => if p ≤ s.1 then 1 else 0)

@[expose] def Marginal.rev (m : Marginal) :=
  (m.table.map fun s => m.posted s.1).foldr max 0

private theorem le_foldMax (xs : List Nat) (x : Nat) (h : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

private theorem reserve_le (m : Marginal) (N : Nat) (reg : m.Registered N) :
    m.curve 0 ≤ m.rev := by
  unfold Marginal.curve Marginal.tailMass Marginal.draws
  by_cases pos : ∃ s ∈ m.samples, 0 < s.2
  · obtain ⟨s,hs,gt⟩ := pos
    obtain ⟨_,r,mem,_⟩ := threshold_least m.table 0 s.1 s.2 reg.2.1 (reg.2.2.1 _ hs) gt
    have upper : m.posted (threshold m.table 0) ≤ m.rev :=
      le_foldMax _ _ (List.mem_map.mpr ⟨(_,r), mem, rfl⟩)
    apply Nat.le_trans _ upper
    apply Nat.mul_le_mul_left
    unfold total
    rw [List.map_map]
    have aux : ∀ xs : Schedule, (∀ s ∈ xs, s ∈ m.table) →
        total xs (beats 0 ∘ Prod.snd) ≤ total xs
          (fun t => if threshold m.table 0 ≤ t.1 then 1 else 0) := by
      intro xs
      induction xs with
      | nil => intro; exact Nat.le_refl _
      | cons a xs ih =>
        intro sub
        apply Nat.add_le_add _ (ih (fun b h => sub b (List.mem_cons_of_mem a h)))
        by_cases high : 0 < a.2
        · have le := (threshold_least m.table 0 a.1 a.2 reg.2.1 (sub a List.mem_cons_self) high).1
          simp [Function.comp, beats, high, le]
        · simp [Function.comp, beats, high]
    exact aux m.samples reg.2.2.1
  · have none : (m.samples.map Prod.snd).map (beats 0) = m.samples.map (fun _ => 0) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      simp [Function.comp, beats, show ¬ 0 < s.2 from fun gt => pos ⟨s,hs,gt⟩]
    unfold total
    rw [none, show (m.samples.map (fun _ => 0)).sum = 0 from total_zero _, Nat.mul_zero]
    exact Nat.zero_le _

/-- The rank of the highest surviving shill in a deterministic strategy. -/
@[expose] def topFloor (floor : Nat) (cuts : List Nat) : Nat := cuts.headD floor

@[expose] def Marginal.gross (m : Marginal) (other floor : Nat) (cuts : List Nat) :=
  total m.draws fun r => (deviation m.table r other floor cuts).1

@[expose] def burns (cuts : List Nat) (peak : Nat) :=
  total cuts fun c => event c peak

private theorem mass_cons (m : Marginal) (other cut : Nat) (cuts : List Nat) :
    m.mass other (burns (cut :: cuts)) = m.mass other (event cut) + m.mass other (burns cuts) :=
  total_add m.draws (fun r => event cut (max other r)) (fun r => burns cuts (max other r))

/-- The shill is charged precisely on E_cut. On its complement the old
execution would have stopped at the first round and charged the old threshold. -/
private theorem splice (m : Marginal) (other floor cut : Nat) (cuts : List Nat)
    (le : topFloor floor cuts ≤ cut) :
    m.gross other floor (cut::cuts) + m.paid other (topFloor floor cuts) =
    (m.paid other cut + m.truncated other (topFloor floor cuts) cut) +
      m.gross other floor cuts := by
  unfold Marginal.gross Marginal.paid Marginal.truncated
  rw [← total_add, ← total_add, ← total_add]
  apply congrArg (total m.draws)
  funext r
  cases h : abortCut r other cut with
  | true =>
    have lose : payment m.table r other cut = 0 := by
      simp only [abortCut, decide_eq_true_eq] at h
      exact ite_eq_right (by omega : ¬ max other cut < r)
    rw [deviation, ite_eq_left h, ite_eq_left (rfl : true = true), lose, Nat.zero_add]
    exact Nat.add_comm _ _
  | false =>
    have miss : abortCut r other (topFloor floor cuts) = false := by
      simp only [abortCut, decide_eq_false_iff_not] at h ⊢
      omega
    have stop : (deviation m.table r other floor cuts).1 =
        payment m.table r other (topFloor floor cuts) := by
      cases cuts with
      | nil => rfl
      | cons c cs =>
        change abortCut r other c = false at miss
        rw [deviation, ite_eq_right (by simp [miss])]
        rfl
    rw [deviation, ite_eq_right (by simp [h]), ite_eq_right (by decide : ¬ false = true), Nat.add_zero, stop]

private theorem interval_eq (m : Marginal) (N other floor cut : Nat) (reg : m.Registered N)
    (le : floor ≤ cut) :
    m.paid other cut + m.vs other floor cut = m.paid other floor := by
  rw [paid_eq, paid_eq, virtualSurplus_eq_sum m N other floor cut reg]
  by_cases h : other ≤ cut
  · have t := virtualInterval_telescope m N (max other floor) (cut - max other floor) reg
    rw [Nat.add_sub_of_le (Nat.max_le.mpr ⟨h,le⟩)] at t
    rw [Nat.max_eq_right h, Nat.add_comm, t]
  · have e : cut - max other floor = 0 := by omega
    rw [e, show m.virtualInterval (max other floor) 0 = 0 by rfl, Nat.add_zero, Nat.max_eq_left (by omega : cut ≤ other),
      Nat.max_eq_left (by omega : floor ≤ other)]

private theorem row_strategy (m : Marginal) (N other floor : Nat) (cuts : List Nat)
    (reg : m.Registered N) (desc : (cuts ++ [floor]).Pairwise (· ≥ ·)) :
    N * m.gross other floor cuts ≤ N * m.paid other 0 + m.curve 0 * m.mass other (burns cuts) := by
  induction cuts with
  | nil =>
    have le : m.paid other floor ≤ m.paid other 0 := by
      rw [paid_eq, paid_eq]
      exact reg.2.2.2 _ _ (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left N le) (Nat.le_add_right _ _)
  | cons c cs ih =>
    obtain ⟨hi,tail⟩ := List.pairwise_cons.mp desc
    have le : topFloor floor cs ≤ c := hi _ (by cases cs <;> exact List.mem_cons_self)
    have part := row_leakage m N other _ c reg le
    have old := ih tail
    have step := congrArg (N * ·) (splice m other floor c cs le)
    have eq := congrArg (N * ·) (interval_eq m N other _ c reg le)
    simp only [Nat.mul_add] at step eq
    rw [mass_cons, Nat.mul_add]
    omega

/-- Enumerate the product prior. Each draw is equally likely. The running
maximum p represents the real bidders already visited. -/
@[expose] def joint : List Marginal → Nat → (Nat → Nat) → Nat
  | [], p, f => f p
  | m :: ms, p, f => total m.draws fun r => joint ms (max p r) f

/-- For each real bidder sum their conditional statistic at the maximum
of *all* the other real ranks. This is a sum over bidders, not a maximum. -/
@[expose] def aggregate : List Marginal → Nat → (Marginal → Nat → Nat) → Nat
  | [], _, _ => 0
  | m :: ms, p, stat =>
    joint ms p (stat m) + total m.draws fun r => aggregate ms (max p r) stat

@[expose] def monopolySum (ms : List Marginal) := total ms Marginal.rev

private theorem joint_add (ms : List Marginal) (p : Nat) (f g : Nat → Nat) :
    joint ms p (fun x => f x + g x) = joint ms p f + joint ms p g := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => simp only [joint, ih, total_add]

private theorem joint_mul (ms : List Marginal) (p k : Nat) (f : Nat → Nat) :
    joint ms p (fun x => k * f x) = k * joint ms p f := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => simp only [joint, ih, total_mul]

private theorem joint_mono (ms : List Marginal) (p : Nat) (f g : Nat → Nat)
    (le : ∀ x, f x ≤ g x) : joint ms p f ≤ joint ms p g := by
  induction ms generalizing p with
  | nil => exact le _
  | cons m ms ih => exact total_mono _ _ _ (fun _ => ih _)

/-- Fubini on finite products. Every bidder sees exactly the same event
mass, despite its own distinct rank cutoff in price space. -/
private theorem joint_mass (ms : List Marginal) (m : Marginal) (p : Nat) (f : Nat → Nat) :
    joint ms p (fun o => m.mass o f) = joint (m::ms) p f := by
  unfold Marginal.mass
  rw [joint]
  generalize m.draws = rs
  induction rs with
  | nil =>
    change joint ms p (fun _ => 0) = 0
    induction ms generalizing p with
    | nil => rfl
    | cons m ms ih => simp only [joint, ih, total_zero]
  | cons r rs ih =>
    have step : ∀ ms : List Marginal, ∀ p, joint ms p (fun o => f (max o r)) =
        joint ms (max p r) f := by
      intro ys
      induction ys with
      | nil => intro; rfl
      | cons y ys hyp =>
        intro p
        rw [joint, joint]
        apply congrArg (total y.draws)
        funext k
        rw [hyp, Nat.max_right_comm]
    change joint ms p (fun o => f (max o r) + total rs (fun x => f (max o x))) =
      joint ms (max p r) f + total rs (fun x => joint ms (max p x) f)
    rw [joint_add, step, ih]

private theorem aggregate_bound (N : Nat) (ms : List Marginal) (p : Nat)
    (left right : Marginal → Nat → Nat) (loss : Nat → Nat)
    (reg : ∀ m ∈ ms, m.Registered N)
    (point : ∀ m, m.Registered N → ∀ o,
      N * left m o ≤ N * right m o + m.curve 0 * m.mass o loss) :
    N * aggregate ms p left ≤ N * aggregate ms p right + monopolySum ms * joint ms p loss := by
  induction ms generalizing p with
  | nil => simp [aggregate, monopolySum, total]
  | cons m ms ih =>
    have h := reg m List.mem_cons_self
    have row := joint_mono ms p _ _ (fun o => Nat.le_trans (point m h o)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (reserve_le m N h)) _))
    simp only [joint_add, joint_mul, joint_mass] at row
    have tail := total_mono m.draws _ _ fun r =>
      ih (max p r) (fun y hy => reg y (List.mem_cons_of_mem _ hy))
    simp only [total_add, total_mul] at tail
    have cost : monopolySum (m :: ms) = m.rev + monopolySum ms := rfl
    rw [aggregate, aggregate, cost, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [joint] at row ⊢
    omega

/-- Lemma 6.2. Divide by N times the number of profiles. Each summand
in the slack becomes Rev(F_i) times the probability of the *same* abort
event. No independence or revenue inequality is provided as an oracle. -/
theorem information_leakage_lemma_6_2 (ms : List Marginal) (N floor cut : Nat)
    (reg : ∀ m ∈ ms, m.Registered N) (le : floor ≤ cut) :
    N * aggregate ms 0 (fun m o => m.truncated o floor cut) ≤
      N * aggregate ms 0 (fun m o => m.vs o floor cut) +
        monopolySum ms * joint ms 0 (event cut) :=
  aggregate_bound N ms 0 _ _ _ reg (fun m h o => row_leakage m N o floor cut h le)

/-- The finite, deterministic refined strategies of §7.1. Gross payments
are taken from the executable SRA projection. The bond is charged once per
aborted shill, independently of the number of real bidders. -/
theorem shill_and_abort_unprofitable (ms : List Marginal) (N floor κ : Nat) (cuts : List Nat)
    (positive : 0 < N) (reg : ∀ m ∈ ms, m.Registered N)
    (desc : (cuts ++ [floor]).Pairwise (· ≥ ·)) (bond : monopolySum ms ≤ N * κ) :
    aggregate ms 0 (fun m o => m.gross o floor cuts) ≤
      aggregate ms 0 (fun m o => m.paid o 0) + κ * joint ms 0 (burns cuts) := by
  have h := aggregate_bound N ms 0 (fun m o => m.gross o floor cuts)
    (fun m o => m.paid o 0) (burns cuts) reg (fun m hm o => row_strategy m N o floor cuts hm desc)
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ bond) _)

theorem deviation_burns (table : Schedule) (rank other floor : Nat) (cuts : List Nat)
    (desc : (cuts ++ [floor]).Pairwise (· ≥ ·)) :
    (deviation table rank other floor cuts).2 = burns cuts (max other rank) := by
  induction cuts with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hi,tail⟩ := List.pairwise_cons.mp desc
    change _ = event c (max other rank) + burns cs (max other rank)
    rw [deviation]
    by_cases e : max other rank ≤ c
    · simp [abortCut, e, event, ih tail, Nat.add_comm]
    · have zero : burns cs (max other rank) = 0 := by
        have z : cs.map (fun d => event d (max other rank)) = cs.map (fun _ => 0) := by
          apply List.map_congr_left
          intro d hd
          have le := hi d (List.mem_append_left _ hd)
          exact ite_eq_right (by omega : ¬ max other rank ≤ d)
        unfold burns total
        rw [z]
        exact total_zero _
      simp [abortCut, e, event, zero]

/-- Use the actual debit of the authenticated abort receipt. A fresh escrow
is needed at each restart. The registry caps must cover the computed
monopoly revenues at the common probability denominator. -/
theorem slashDarkCowAbort_sufficient_rate
    (H : Aurora.Prelude.Hash256 → Aurora.Prelude.Hash256 → Aurora.Prelude.Hash256)
    (b : DarkCowBatch) (orders : List DarkCowOrder) (e : DarkCowAbort) (κ : Nat)
    (next : DarkCowBatch) (ms : List Marginal) (N floor : Nat) (cuts : List Nat)
    (ok : slashDarkCowAbort H b orders e = some (κ,next))
    (positive : 0 < N) (reg : ∀ m ∈ ms, m.Registered N)
    (desc : (cuts ++ [floor]).Pairwise (· ≥ ·))
    (caps : monopolySum ms ≤ N * (orders.map (fun o => o.revenueCap.toNat)).sum) :
    aggregate ms 0 (fun m o => m.gross o floor cuts) ≤
      aggregate ms 0 (fun m o => m.paid o 0) + κ * joint ms 0 (burns cuts) ∧
      slashDarkCowAbort H next orders e = none := by
  obtain ⟨budget,fee,_,_,once⟩ := darkCow_abort_penalty H b orders e κ next ok
  exact ⟨shill_and_abort_unprofitable ms N floor κ cuts positive reg desc
    (Nat.le_trans caps (Nat.mul_le_mul_left _ (Nat.le_trans budget fee))), once⟩

/-- An equal-revenue finite prior. Hiding the rank-two shill raises the
gross payment on one of the two draws, exactly consuming its unit bond. -/
@[expose] def twoPrice : Marginal := ⟨[(1,1),(2,3)],[(1,1),(2,3)]⟩

theorem twoPrice_registered :
    twoPrice.Registered 2 ∧ twoPrice.rev = 2 ∧
    twoPrice.truncated 0 0 2 = 1 ∧ twoPrice.vs 0 0 2 = 0 ∧
    twoPrice.gross 0 0 [2] = 3 ∧ twoPrice.paid 0 0 = 2 ∧
    joint [twoPrice] 0 (burns [2]) = 1 := by
  refine ⟨⟨rfl, by decide, fun _ h => h, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro a b le
  have form : ∀ j, twoPrice.curve j = if j < 3 then 2 else 0 := by
    intro j
    by_cases hi : 3 ≤ j
    · simp [Marginal.curve, Marginal.tailMass, threshold, total, Marginal.draws, twoPrice,
        beats, hi, Nat.not_lt.mpr hi, show 1 ≤ j by omega]
    · have small : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases small with rfl | rfl | rfl <;> decide
  rw [form, form]
  split <;> split <;> omega

/-! ### Checked finite priors and ticket-level settlement -/

/-- Only ranks present in the table can change either the threshold or
the winning mass. Check those breakpoints even for very sparse rank IDs.
Reject a reserve that leaves monopoly revenue on the table. -/
@[expose] def Marginal.check (m : Marginal) (N : Nat) : Bool :=
  m.draws.length == N &&
  decide (m.table.Pairwise fun x y => x.1 < y.1 ∧ x.2 ≤ y.2) &&
  m.samples.all (fun s => m.table.contains s) &&
  m.table.all (fun s => decide (m.curve s.2 ≤ m.curve (s.2 - 1))) &&
  m.curve 0 == m.rev && m.table.all (fun s => m.samples.contains s)

private theorem gap_threshold (t : Schedule) (i : Nat)
    (missing : ∀ s ∈ t, s.2 ≠ i+1) : threshold t (i+1) = threshold t i := by
  induction t with
  | nil => rfl
  | cons a xs ih =>
    have ne := missing a List.mem_cons_self
    have eq : a.2 ≤ i + 1 ↔ a.2 ≤ i := by omega
    simp only [threshold, List.dropWhile_cons, decide_eq_true_eq, eq]
    split
    · exact ih (fun s h => missing s (List.mem_cons_of_mem _ h))
    · rfl

theorem check_registered (m : Marginal) (N : Nat) (ok : m.check N = true) :
    m.Registered N ∧ m.curve 0 = m.rev := by
  simp only [Marginal.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨len,sorted⟩,valid⟩,step⟩,reserve⟩,_⟩ := ok
  refine ⟨⟨len,sorted,valid,?_⟩,reserve⟩
  have mono : ∀ i, m.curve (i+1) ≤ m.curve i := by
    intro i
    by_cases h : ∃ s ∈ m.table, s.2 = i+1
    · obtain ⟨s,hs,e⟩ := h
      have bound := step s hs
      rw [e] at bound
      exact bound
    · have miss : ∀ s ∈ m.table, s.2 ≠ i+1 := fun s hs e => h ⟨s,hs,e⟩
      have eq : m.draws.map (beats (i+1)) = m.draws.map (beats i) := by
        apply List.map_congr_left
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        have ne := miss s (valid _ hs)
        simp only [beats, show i+1 < s.2 ↔ i < s.2 by omega]
      unfold Marginal.curve Marginal.tailMass total
      rw [gap_threshold _ i miss, eq]
      exact Nat.le_refl _
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (mono _) ih

/-- The pricing registry attaches a prior to each original ticket. Additional
tickets need the same funded collateral but can choose arbitrary schedules.
The decomposition into originals and additions is for analysis only.
Neither the WDG nor its output uses a bidder's real/shill classification. -/
abbrev PriorBook := List (Ticket × Schedule)

@[expose] def priors (book : PriorBook) : List Marginal :=
  book.map fun (t,samples) => ⟨t.table,samples⟩

@[expose] def checkPriorBook (N κ : Nat) (book : PriorBook) : Bool :=
  decide (0 < N) && (priors book).all (fun m => m.check N) &&
    decide (monopolySum (priors book) ≤ N * κ)

/-- Settle against the ledger's individual deposits. No ID may count twice.
The result is the list of *unburned* tickets for refund. -/
@[expose] def debit (κ : Nat) (book : List Ticket) (r : Receipt) : Option (List Ticket) :=
  if decide r.burned.Nodup && r.burned.all
      (fun i => book.any fun t => t.who == i && t.collateral == κ)
  then some (book.filter fun t => !(r.burned.contains t.who)) else none

theorem debit_spec (κ : Nat) (book rest : List Ticket) (r : Receipt)
    (ok : debit κ book r = some rest) :
    r.burned.Nodup ∧ ∀ i ∈ r.burned,
      (∃ t ∈ book, t.who = i ∧ t.collateral = κ) ∧ ∀ u ∈ rest, u.who ≠ i := by
  unfold debit at ok
  split at ok
  · rename_i test
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      beq_iff_eq] at test
    refine ⟨test.1, fun i hi => ⟨test.2 i hi, ?_⟩⟩
    intro u hu e
    have no := (List.mem_filter.mp hu).2
    simp [e,hi] at no
  · cases ok

@[expose] def fundedSRA (N κ : Nat) (commit : Commit) (book : PriorBook)
    (extra : List Ticket) (inputs : Openings) (pay : Nat → Bool) : Option (Receipt × List Ticket) :=
  let tickets := book.map Prod.fst ++ extra
  if checkPriorBook N κ book then
    match sequentialRevelation κ commit tickets inputs (refined pay) with
    | none => none
    | some y => match debit κ tickets y with
      | none => none
      | some z => some (y,z)
  else none

private theorem screen_append (commit : Commit) (inputs : Openings) (a b : List Ticket) :
    (screen commit inputs (a ++ b)).live =
      (screen commit inputs a).live ++ (screen commit inputs b).live := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, screen, screen]
    cases checkOpening commit inputs x <;> simp [ih]

/-- One strategy, with arbitrary draws from the same prior book. Relates
the actual funded receipt to the two integrands of the strategy bound.
The final inequality compares product expectations, not single outcomes. -/
theorem fundedSRA_credible (N κ : Nat) (commit : Commit) (book : PriorBook)
    (extra : List Ticket) (inputs : Openings) (pay : Nat → Bool)
    (x : Bid) (others fixed cuts : List Bid) (r : Receipt) (rest : List Ticket)
    (reals : (screen commit inputs (book.map Prod.fst)).live.Perm (others ++ [x]))
    (shills : (screen commit inputs extra).live.Perm (cuts ++ fixed))
    (order : descending (best fixed) cuts = true)
    (hide : ∀ s ∈ cuts, pay s.who = false)
    (openAll : ∀ w ∈ fixed ++ others ++ [x], pay w.who = true)
    (ok : fundedSRA N κ commit book extra inputs pay = some (r,rest)) :
    let tickets := book.map Prod.fst ++ extra
    let floor := best fixed
    let bars := cuts.map Bid.rank
    let ms := priors book
    r.paidBy x.who = (deviation x.table x.rank (best others) floor bars).1 ∧
    r.forfeited κ = κ * ((screen commit inputs tickets).excluded.length +
      burns bars (max (best others) x.rank)) ∧
    r.burned.Nodup ∧ (∀ i ∈ r.burned, (∃ t ∈ tickets, t.who = i ∧ t.collateral = κ) ∧
      ∀ u ∈ rest, u.who ≠ i) ∧
    aggregate ms 0 (fun m o => m.gross o floor bars) ≤
      aggregate ms 0 (fun m o => m.paid o 0) + κ * joint ms 0 (burns bars) := by
  intro tickets floor bars ms
  have live : (screen commit inputs tickets).live.Perm (cuts ++ fixed ++ others ++ [x]) := by
    rw [show tickets = book.map Prod.fst ++ extra from rfl, screen_append,
      List.append_assoc (cuts ++ fixed) others [x]]
    exact List.perm_append_comm.trans (shills.append reals)
  unfold fundedSRA at ok
  by_cases hc : checkPriorBook N κ book = true
  · simp only [hc, ↓reduceIte] at ok
    change (match sequentialRevelation κ commit tickets inputs (refined pay) with
      | none => none
      | some y => match debit κ tickets y with
        | none => none
        | some z => some (y,z)) = some (r,rest) at ok
    split at ok
    · cases ok
    · rename_i y hrun
      split at ok
      · cases ok
      · rename_i z hdeb
        cases ok
        obtain ⟨transfer,amount⟩ := sequentialRevelation_deviation κ commit tickets inputs pay r
          x others fixed cuts live order hide openAll hrun
        have desc := descending_order floor cuts order
        rw [deviation_burns _ _ _ _ _ desc] at amount
        obtain ⟨unique,funded⟩ := debit_spec _ _ _ _ hdeb
        simp only [checkPriorBook, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        exact ⟨transfer,amount,unique,funded,shill_and_abort_unprofitable ms N floor κ bars
          hc.1.1 (fun m hm => (check_registered _ _ (hc.1.2 m hm)).1) desc hc.2⟩
  · simp [hc] at ok

theorem prior_gate_examples :
    twoPrice.check 2 = true ∧
    (Marginal.mk [(1,1),(4,3)] [(1,1),(4,3)]).check 2 = false ∧
    (Marginal.mk [(1,1),(4,1)] [(1,1),(4,1)]).check 2 = false ∧
    (Marginal.mk [(1,1),(2,3),(4,5)] [(1,1),(1,1),(2,3),(4,5)]).check 4 = true := by
  decide

/-- Four draws, two separately funded probes. The low draw consumes
both deposits, leaving only the real bidder eligible for a refund. -/
theorem two_probe_settlement (commit : Commit) (salt : Aurora.Prelude.Hash256) :
    let real : Ticket := ⟨0,[(1,1),(2,3),(4,5)],1,commit 0 1 salt⟩
    let probes : List Ticket := [⟨1,[(3,4)],1,commit 1 3 salt⟩, ⟨2,[(1,2)],1,commit 2 1 salt⟩]
    let book : PriorBook := [(real,[(1,1),(1,1),(2,3),(4,5)])]
    let inputs : Openings := fun i => some ⟨if i == 1 then 3 else 1, salt⟩
    let strategy := fundedSRA 4 1 commit book probes inputs (· == 0)
    let m : Marginal := ⟨real.table,[(1,1),(1,1),(2,3),(4,5)]⟩
    strategy = some (⟨some 0,1,1,[1,2]⟩,[real]) ∧
      m.gross 0 0 [4,2] = 8 ∧ m.paid 0 0 = 4 ∧ joint [m] 0 (burns [4,2]) = 5 := by
  intro real probes book inputs strategy m
  refine ⟨?_,rfl,rfl,rfl⟩
  let a : Bid := ⟨0,real.table,1,1⟩
  let b : Bid := ⟨1,[(3,4)],3,4⟩
  let c : Bid := ⟨2,[(1,2)],1,2⟩
  let p := refined (· == 0)
  have run3 : run p [a] = ⟨some 0,1,1,[]⟩ := by
    rw [run]
    rfl
  have run2 : run p [a,c] = ⟨some 0,1,1,[2]⟩ := by
    rw [run]
    change { run p [a] with burned := 2 :: (run p [a]).burned } = _
    rw [run3]
  have run1 : run p [a,b,c] = ⟨some 0,1,1,[1,2]⟩ := by
    rw [run]
    change { run p [a,c] with burned := 1 :: (run p [a,c]).burned } = _
    rw [run2]
  have live : screen commit inputs (book.map Prod.fst ++ probes) = ⟨[a,b,c],[]⟩ := by
    simp [screen, checkOpening, inputs, book, real, probes, guard, a, b, c]
  have registered : registrationOK 1 (book.map Prod.fst ++ probes) = true := rfl
  have valid : checkPriorBook 4 1 book = true := rfl
  have eq : sequentialRevelation 1 commit (book.map Prod.fst ++ probes) inputs p =
      some ⟨some 0,1,1,[1,2]⟩ := by
    simp only [sequentialRevelation, registered, ↓reduceIte, live, run1]
    rfl
  change fundedSRA 4 1 commit book probes inputs (· == 0) = _
  simp only [fundedSRA, valid, ↓reduceIte, show refined (· == 0) = p from rfl, eq]
  rfl

end Aurora.Protocol.CustodyAndSettlement.SRA
end
