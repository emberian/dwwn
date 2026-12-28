module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Compose
public import Aurora.Prob.OwlAgility.Emulation
public import Aurora.Protocol.Custody.AttributedFault
public import Aurora.Protocol.Custody.CommitWithVote
public import Aurora.Protocol.Custody.DarkCowClearing
public import Aurora.Protocol.Markets.SignedRightsAndHullClearing

/-!
# Chain-sealed FIFO clearing

Finality authenticates an ordered batch of funded ciphertexts. Inclusion has
no decryption prerequisite. Only the oldest pending height can change reserves.
The immediate specification prices the same orders at the same prefix state.

The cryptographic contracts are separate. Joint subthreshold simulation
concerns the distribution of the public view. Reconstruction correctness and
funding concern the particular accepted ciphertexts. Digest binding is local
to competing batches at one height.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed

open Aurora.Prelude (Hash256)

/-! ## Funded limit orders against two reserves -/

/-- An opened receipt covers the worst permissible debit in the input asset,
cash for a buy and base units for a sale. -/
structure FundedOrder where
  order : DarkCowOrder
  escrow : Nat
  funded : (if order.isBuy then order.limitPrice * order.quantity else order.quantity) ≤ escrow
  deriving DecidableEq

structure Pool where
  base : Nat
  cash : Nat
  deriving DecidableEq

/-- Integer quote in cash per base unit. An empty reserve disables trading. -/
@[expose] def Pool.price (p : Pool) := max 1 (p.cash / p.base)

structure Outcome where
  source : FundedOrder
  price : Nat
  fill : Nat
  debit : Nat
  refund : Nat
  deriving DecidableEq

/-- Proceeds in the output asset, separate from the refund in the input asset. -/
@[expose] def Outcome.proceeds (r : Outcome) : Nat :=
  if r.source.order.isBuy then r.fill else r.price * r.fill

@[expose] def Outcome.inflow (r : Outcome) : Pool :=
  if r.source.order.isBuy then ⟨0, r.debit⟩ else ⟨r.debit, 0⟩

@[expose] def Outcome.outflow (r : Outcome) : Pool :=
  if r.source.order.isBuy then ⟨r.proceeds, 0⟩ else ⟨0, r.proceeds⟩

def Outcome.SettledAt (r : Outcome) (p : Nat) : Prop :=
  r.price = p ∧ r.debit + r.refund = r.source.escrow ∧
    ((r.fill = 0 ∧ r.debit = 0 ∧ r.refund = r.source.escrow) ∨
      (r.fill = r.source.order.quantity ∧
        if r.source.order.isBuy then p ≤ r.source.order.limitPrice ∧ r.debit = p * r.fill
        else r.source.order.limitPrice ≤ p ∧ r.debit = r.fill))

/-- Allocate inventory in committed order at the single pre-batch quote.
An unfillable order returns its entire escrow immediately. The strict
reserve tests preserve the last unit of each asset. -/
@[expose] def settleOne (p : Nat) (pool : Pool) (x : FundedOrder) : Pool × Outcome :=
  let q := x.order.quantity
  let cost := p * q
  let reject : Pool × Outcome := (pool, ⟨x, p, 0, 0, x.escrow⟩)
  if x.order.isBuy then
    if p ≤ x.order.limitPrice ∧ q < pool.base ∧ 0 < pool.cash then
      (⟨pool.base - q, pool.cash + cost⟩, ⟨x, p, q, cost, x.escrow - cost⟩)
    else reject
  else
    if x.order.limitPrice ≤ p ∧ cost < pool.cash ∧ 0 < pool.base then
      (⟨pool.base + q, pool.cash - cost⟩, ⟨x, p, q, q, x.escrow - q⟩)
    else reject

@[expose] def settleAt (p : Nat) : Pool → List FundedOrder → Pool × List Outcome
  | pool, [] => (pool, [])
  | pool, x :: xs =>
    let here := settleOne p pool x
    let rest := settleAt p here.1 xs
    (rest.1, here.2 :: rest.2)

@[expose] def settleBatch (pool : Pool) (orders : List FundedOrder) : Pool × List Outcome :=
  settleAt pool.price pool orders

private theorem settleOne_spec (p : Nat) (pool : Pool) (x : FundedOrder) :
    let next := (settleOne p pool x).1
    let r := (settleOne p pool x).2
    r.source = x ∧ r.SettledAt p ∧
      next.base + r.outflow.base = pool.base + r.inflow.base ∧
      next.cash + r.outflow.cash = pool.cash + r.inflow.cash := by
  have cover := x.funded
  by_cases buy : x.order.isBuy = true
  · simp only [settleOne, buy, ↓reduceIte] at cover ⊢
    split
    · rename_i ok
      have bound := Nat.le_trans (Nat.mul_le_mul_right _ ok.1) cover
      refine ⟨rfl, ⟨rfl, Nat.add_sub_of_le bound, .inr ⟨rfl, ?_⟩⟩, ?_, ?_⟩
      · simp only [buy, ↓reduceIte]
        exact ⟨ok.1, trivial⟩
      · simp only [Outcome.outflow, Outcome.proceeds, Outcome.inflow, buy, ↓reduceIte]
        exact Nat.sub_add_cancel (Nat.le_of_lt ok.2.1)
      · simp only [Outcome.outflow, Outcome.inflow, buy, ↓reduceIte, Nat.add_zero]
    · simp [Outcome.SettledAt, Outcome.inflow, Outcome.outflow, Outcome.proceeds, buy]
  · simp only [settleOne, buy, Bool.false_eq_true, ↓reduceIte] at cover ⊢
    split
    · rename_i ok
      refine ⟨rfl, ⟨rfl, Nat.add_sub_of_le cover, .inr ⟨rfl, ?_⟩⟩, ?_, ?_⟩
      · simp only [buy, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ok.1, trivial⟩
      · simp only [Outcome.outflow, Outcome.inflow, buy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [Outcome.outflow, Outcome.proceeds, Outcome.inflow, buy, Bool.false_eq_true, ↓reduceIte]
        exact Nat.sub_add_cancel (Nat.le_of_lt ok.2.1)
    · simp [Outcome.SettledAt, Outcome.inflow, Outcome.outflow, Outcome.proceeds, buy]

/-- The two reserve equations include the pool's transfers to sellers. -/
def Conserved (pool final : Pool) (rs : List Outcome) : Prop :=
  final.base + (rs.map fun r => r.outflow.base).sum =
    pool.base + (rs.map fun r => r.inflow.base).sum ∧
  final.cash + (rs.map fun r => r.outflow.cash).sum =
    pool.cash + (rs.map fun r => r.inflow.cash).sum

private theorem flow_add {x y z u v w t : Nat}
    (h : y + u = x + v) (g : z + w = y + t) : z + (u + w) = x + (v + t) := by
  rw [Nat.add_comm u w, ← Nat.add_assoc, g, Nat.add_assoc, Nat.add_comm t u,
    ← Nat.add_assoc, h, Nat.add_assoc]

private theorem settleAt_spec (p : Nat) (pool : Pool) (orders : List FundedOrder) :
    (settleAt p pool orders).2.map Outcome.source = orders ∧
    (∀ r ∈ (settleAt p pool orders).2, r.SettledAt p) ∧
    Conserved pool (settleAt p pool orders).1 (settleAt p pool orders).2 := by
  induction orders generalizing pool with
  | nil => exact ⟨rfl, by simp [settleAt], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨src, paid, base, cash⟩ := settleOne_spec p pool x
    obtain ⟨tail, valid, base', cash'⟩ := ih (settleOne p pool x).1
    simp only [settleAt, List.map_cons, src, tail, List.mem_cons, Conserved, List.sum_cons]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · intro r hr
      rcases hr with rfl | hm
      · exact paid
      · exact valid r hm
    · exact flow_add base base'
    · exact flow_add cash cash'

/-- The source list is preserved in order, including multiplicities. Every
receipt has exactly one debit and refund accounting for all locked funds. -/
theorem settleBatch_no_loss (pool : Pool) (orders : List FundedOrder) :
    (settleBatch pool orders).2.map Outcome.source = orders ∧
    ∀ r ∈ (settleBatch pool orders).2, r.SettledAt pool.price := by
  obtain ⟨allOrders, valid, _⟩ := settleAt_spec pool.price pool orders
  exact ⟨allOrders, valid⟩

theorem settleBatch_conserved (pool : Pool) (orders : List FundedOrder) :
    Conserved pool (settleBatch pool orders).1 (settleBatch pool orders).2 :=
  (settleAt_spec pool.price pool orders).2.2

/-! ## Finality certificates and attributed equivocation -/

/-- A seat can contribute at most once to a vote or share count. Safety for
two competing certificates additionally requires `n + f + 1 ≤ 2 * q`. -/
structure Committee where
  n : Nat
  f : Nat
  t : Nat
  q : Nat
  threshold : t = f + 1
  quorum : 2 * f + 1 ≤ q
  available : q ≤ n - f

theorem Committee.roster (C : Committee) : 3*C.f+1 ≤ C.n := by
  have h := Nat.le_trans C.quorum C.available
  have pos := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h)
  have le := Nat.add_le_of_le_sub (Nat.le_of_lt pos) h
  rw [Nat.add_right_comm, ← Nat.succ_mul] at le
  exact le

/-- The textbook quorum is simultaneously available and safe at the
minimal committee size. Larger committees must increase the vote quorum
to retain the same intersection guarantee. -/
theorem Committee.intersection_at_minimal_quorum (C : Committee) (q : C.q = 2*C.f+1) :
    3*C.f+1 ≤ C.n ∧ (C.n + C.f + 1 ≤ 2*C.q ↔ C.n = 3*C.f+1) := by
  refine ⟨C.roster, ?_⟩
  have eq : 2*C.q = 3*C.f+1+C.f+1 := by
    rw [q, Nat.two_mul, Nat.succ_mul 2 C.f, Nat.two_mul]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [eq]
  exact ⟨fun h => Nat.le_antisymm
    (Nat.le_of_add_le_add_right (Nat.le_of_add_le_add_right h)) C.roster,
    fun h => by rw [h]; exact Nat.le_refl _⟩

@[expose] def seats (C : Committee) (p : Fin C.n → Bool) : List (Fin C.n) :=
  (List.finRange C.n).filter p

theorem seats_nodup (C : Committee) (p : Fin C.n → Bool) : (seats C p).Nodup :=
  (List.nodup_finRange C.n).filter p

theorem seats_mono (C : Committee) (p q : Fin C.n → Bool) (h : ∀ i, p i = true → q i = true) :
    (seats C p).length ≤ (seats C q).length := by
  simp only [seats, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun i _ => h i

private theorem seats_partition (C : Committee) (p : Fin C.n → Bool) :
    (seats C p).length + (seats C fun i => !p i).length = C.n := by
  simpa only [seats, List.length_append, List.length_finRange] using
    (List.filter_append_perm p (List.finRange C.n)).length_eq

private theorem seats_overlap (C : Committee) (p q : Fin C.n → Bool) :
    (seats C p).length + (seats C q).length ≤
      C.n + (seats C fun i => p i && q i).length := by
  have bound : (List.finRange C.n).countP p ≤
      ((List.finRange C.n).filter q).countP p + (seats C fun i => !q i).length :=
    Nat.le_trans (Nat.le_of_eq (List.countP_eq_countP_filter_add _ p q))
      (Nat.add_le_add_left List.countP_le_length _)
  rw [List.countP_filter] at bound
  simp only [List.countP_eq_length_filter] at bound
  have partition := seats_partition C q
  have le := Nat.add_le_add_right bound (seats C q).length
  rw [Nat.add_assoc, Nat.add_comm (seats C fun i => !q i).length, partition, Nat.add_comm _ C.n] at le
  exact le

/-- Even if the slow and withholding sets are disjoint, there are enough
responsive honest seats for decryption. Only the first bound counts all
responsive seats, including potentially Byzantine members. -/
theorem responsive_threshold (C : Committee) (slow corrupt : Fin C.n → Bool)
    (hs : (seats C slow).length ≤ C.f) (hc : (seats C corrupt).length ≤ C.f) :
    C.n - C.f ≤ (seats C fun i => !slow i).length ∧
    C.t ≤ (seats C fun i => !slow i && !corrupt i).length := by
  have s := seats_partition C slow
  have c := seats_partition C corrupt
  have h := seats_overlap C (fun i => !slow i) (fun i => !corrupt i)
  have count : C.n - C.f ≤ (seats C fun i => !slow i).length :=
    Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.le_of_eq s.symm) (Nat.add_le_add_right hs _))
  have many := Nat.le_trans (Nat.le_trans C.quorum C.available) count
  refine ⟨count, ?_⟩
  have upper := Nat.le_trans h (Nat.add_le_add_right (Nat.le_of_eq c.symm) _)
  rw [Nat.add_right_comm (seats C corrupt).length] at upper
  have lower := Nat.le_trans (Nat.add_le_add_right many _) upper
  have low := Nat.le_of_add_le_add_right lower
  rw [C.threshold]
  apply Nat.le_of_add_le_add_left (a := C.f)
  rw [← Nat.add_assoc, ← Nat.two_mul]
  exact Nat.le_trans low (Nat.add_le_add_right hc _)


/-- The verifier is pinned by the chain. Each signed header binds the exact
seat, height and ciphertext commitment in the finality domain. -/
abbrev VoteVerifier (C : Committee) := Fin C.n → Aurora.OS.BeltHeader → List UInt8 → Bool
abbrev Ballot (C : Committee) := Fin C.n → Option (List UInt8)

@[expose] def voteHeader {n : Nat} (i : Fin n) (k : Nat) (d : Hash256) : Aurora.OS.BeltHeader :=
  ⟨i.val, k, d, []⟩

@[expose] def authenticated (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (d : Hash256) (votes : Ballot C) (i : Fin C.n) : Bool :=
  (votes i).isSome && verify i (voteHeader i k d) ((votes i).getD [])

@[expose] def Finalized (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (d : Hash256) (votes : Ballot C) : Prop :=
  C.q ≤ (seats C (authenticated C verify k d votes)).length

/-- The two signatures are checkable independently of the complete ballots. -/
structure SelfProvingEquivocationWitness (C : Committee) where
  seat : Fin C.n
  first : List UInt8
  second : List UInt8

@[expose] def SelfProvingEquivocationWitness.check {C : Committee}
    (w : SelfProvingEquivocationWitness C) (verify : VoteVerifier C)
    (k : Nat) (a b : Hash256) : Bool :=
  Aurora.OS.detectEquivocation (verify w.seat)
    (voteHeader w.seat k a) (voteHeader w.seat k b) w.first w.second

@[expose] def EquivocationEvidence (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (a b : Hash256) : Prop :=
  ∃ ws : List (SelfProvingEquivocationWitness C), C.f + 1 ≤ ws.length ∧
    (ws.map SelfProvingEquivocationWitness.seat).Nodup ∧
    ∀ w ∈ ws, w.check verify k a b = true

@[expose] def collectEvidence (C : Committee) (verify : VoteVerifier C) (k : Nat)
    (a b : Hash256) (xs ys : Ballot C) : List (SelfProvingEquivocationWitness C) :=
  (seats C fun i => authenticated C verify k a xs i && authenticated C verify k b ys i).map
    fun i => ⟨i, (xs i).getD [], (ys i).getD []⟩

theorem collected_finality (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (a b : Hash256) (xs ys : Ballot C) (hi : C.n + C.f + 1 ≤ 2 * C.q)
    (ha : Finalized C verify k a xs) (hb : Finalized C verify k b ys) (ne : a ≠ b) :
    let ws := collectEvidence C verify k a b xs ys
    C.f + 1 ≤ ws.length ∧ (ws.map SelfProvingEquivocationWitness.seat).Nodup ∧
    ∀ w ∈ ws, w.check verify k a b = true := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [collectEvidence, List.length_map]
    have h := seats_overlap C (authenticated C verify k a xs) (authenticated C verify k b ys)
    rw [Nat.two_mul] at hi
    have bound := Nat.le_trans hi (Nat.le_trans (Nat.add_le_add ha hb) h)
    rw [Nat.add_assoc] at bound
    exact Nat.le_of_add_le_add_left bound
  · simp only [collectEvidence, List.map_map, Function.comp_def, List.map_id_fun', id_eq]
    exact seats_nodup C _
  · intro w hw
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hw
    have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2
    have va := (Bool.and_eq_true_iff.mp both.1).2
    have vb := (Bool.and_eq_true_iff.mp both.2).2
    have diff : (a == b) = false := Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
    change Aurora.OS.detectEquivocation (verify i) (voteHeader i k a) (voteHeader i k b)
      ((xs i).getD []) ((ys i).getD []) = true
    rw [Aurora.OS.detectEquivocation, va, vb]
    have same (n : Nat) : (n == n) = true := Nat.beq_refl n
    simp only [voteHeader, same, diff, Bool.false_and]
    rfl

theorem conflicting_finality (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (a b : Hash256) (xs ys : Ballot C) (hi : C.n + C.f + 1 ≤ 2 * C.q)
    (ha : Finalized C verify k a xs) (hb : Finalized C verify k b ys) (ne : a ≠ b) :
    EquivocationEvidence C verify k a b :=
  ⟨_, collected_finality C verify k a b xs ys hi ha hb ne⟩

/-- Under signature authenticity and honest single voting, a checked
equivocation can be attributed only to a corrupt seat. -/
theorem finalized_unique (C : Committee) (verify : VoteVerifier C)
    (k : Nat) (a b : Hash256) (xs ys : Ballot C) (hi : C.n + C.f + 1 ≤ 2 * C.q)
    (ha : Finalized C verify k a xs) (hb : Finalized C verify k b ys)
    (corrupt : Fin C.n → Bool) (bound : (seats C corrupt).length ≤ C.f)
    (honest : ∀ w : SelfProvingEquivocationWitness C, w.check verify k a b = true →
      corrupt w.seat = true) : a = b := by
  by_cases eq : a = b
  · exact eq
  obtain ⟨many, _, checked⟩ := collected_finality C verify k a b xs ys hi ha hb eq
  rw [collectEvidence, List.length_map] at many
  have le := Nat.le_trans many (seats_mono C
    (fun i => authenticated C verify k a xs i && authenticated C verify k b ys i) corrupt (by
    intro i both
    exact honest ⟨i, (xs i).getD [], (ys i).getD []⟩
      (checked _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,both⟩,rfl⟩))))
  exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans le bound))

/-- Certificates signed by seats 0–2 and 1–3 respectively expose seats 1 and 2.
Signature bytes here model a finite allowlist of signed messages. -/
theorem conflicting_certificates_witness :
    let C : Committee := ⟨4, 1, 2, 3, rfl, by decide, by decide⟩
    let a : Hash256 := ⟨0,0,0,7⟩
    let b : Hash256 := ⟨0,0,0,8⟩
    let verify : VoteVerifier C := fun i h s =>
      decide (h.lairId = i.val) && decide (h.seq = 5) && h.deltaVec.isEmpty &&
      decide (h.stateDigest.w0 = 0 ∧ h.stateDigest.w1 = 0 ∧ h.stateDigest.w2 = 0) &&
      ((i.val < 3 && decide (h.stateDigest.w3 = a.w3) && decide (s = [1])) ||
       (0 < i.val && decide (h.stateDigest.w3 = b.w3) && decide (s = [2])))
    let xs : Ballot C := fun i => if i.val < 3 then some [1] else none
    let ys : Ballot C := fun i => if 0 < i.val then some [2] else none
    Finalized C verify 5 a xs ∧ Finalized C verify 5 b ys ∧
      (collectEvidence C verify 5 a b xs ys).map (fun w => w.seat.val) = [1,2] ∧
      EquivocationEvidence C verify 5 a b := by
  intro C a b verify xs ys
  have ha : Finalized C verify 5 a xs := by change 3 ≤ 3; decide
  have hb : Finalized C verify 5 b ys := by change 3 ≤ 3; decide
  exact ⟨ha, hb, rfl, conflicting_finality C verify 5 a b xs ys
    (by change 6 ≤ 6; decide) ha hb
    (fun eq => (by decide : (7 : UInt64) ≠ 8) (congrArg Hash256.w3 eq))⟩

/-! ## The pre-finality view -/

section Privacy

open Aurora.Prob.FinProb Aurora.Prob.OwlAgility

/-- Votes count authenticated seats on this height and commitment. Before a
certificate, only compromised seats can contribute decryption shares. -/
@[expose] def shareVisible (C : Committee) (corrupt votes : Fin C.n → Bool) (i : Fin C.n) : Bool :=
  corrupt i || decide (C.q ≤ (seats C votes).length)

abbrev SealDraw (C : Committee) (Cipher Receipt Share : Type) :=
  Cipher × Receipt × (Fin C.n → Share)

abbrev SealView (C : Committee) (Cipher Receipt Share : Type) :=
  Cipher × Receipt × List (Fin C.n × Share)

variable {Payload Cipher Receipt Share α : Type}

/-- A single draw fixes the ciphertext, public admission transcript and all
shares together. In particular, repeated queries see the same randomness. -/
@[expose] def projectSeal (C : Committee) (exposed : Fin C.n → Bool)
    (d : SealDraw C Cipher Receipt Share) : SealView C Cipher Receipt Share :=
  (d.1, d.2.1, (seats C exposed).map fun i => (i, d.2.2 i))

@[expose] def lookupSeat {n : Nat} {S : Type} (i : Fin n) : List (Fin n × S) → Option S
  | [] => none
  | (j,v) :: xs => if i = j then some v else lookupSeat i xs

theorem projectSeal_lookup (C : Committee) (exposed : Fin C.n → Bool)
    (d : SealDraw C Cipher Receipt Share) (i : Fin C.n) :
    lookupSeat i (projectSeal C exposed d).2.2 = if exposed i then some (d.2.2 i) else none := by
  have aux (xs : List (Fin C.n)) :
      let found := lookupSeat i (xs.map fun j => (j, d.2.2 j))
      (i ∈ xs → found = some (d.2.2 i)) ∧ (i ∉ xs → found = none) := by
    induction xs with
    | nil => exact ⟨fun h => (nomatch h), fun _ => rfl⟩
    | cons j xs ih =>
      by_cases e : i = j
      · subst j
        exact ⟨fun _ => ite_eq_left rfl, fun h => False.elim (h List.mem_cons_self)⟩
      · simp only [List.map_cons, lookupSeat, e, ↓reduceIte, List.mem_cons, false_or]
        exact ih
  by_cases h : exposed i = true
  · rw [ite_eq_left h]
    exact (aux (seats C exposed)).1 (List.mem_filter.mpr ⟨List.mem_finRange i, h⟩)
  · rw [ite_eq_right h]
    exact (aux (seats C exposed)).2 (fun hi => h (List.mem_filter.mp hi).2)

/-- The primitive privacy obligation concerns one static projection. The
simulator receives only the exposed set and fixed public context. The
payload type ranges over funded messages with that context. Receipt includes
all public metadata, including any binding digest and proof of funding. -/
def SealPrivacy (C : Committee)
    (draw : Payload → SampleDist (SealDraw C Cipher Receipt Share))
    (sim : (Fin C.n → Bool) → SampleDist (SealView C Cipher Receipt Share)) : Prop :=
  ∀ m p, (seats C p).length < C.t →
    ∀ test : SealView C Cipher Receipt Share → Bool,
      let d := (draw m).map (projectSeal C p)
      countIn true (d.map test).vals * (sim p).card =
        countIn true ((sim p).map test).vals * d.card

/-- Exact probability of every binary observation suffices for zero total
variation after any deterministic observation, including a query transcript.
The simulator and honest draws may have different sample space sizes. -/
theorem SealPrivacy.observe (C : Committee) [DecidableEq α]
    (draw : Payload → SampleDist (SealDraw C Cipher Receipt Share))
    (sim : (Fin C.n → Bool) → SampleDist (SealView C Cipher Receipt Share))
    (secret : SealPrivacy C draw sim) (m n : Payload) (p : Fin C.n → Bool)
    (small : (seats C p).length < C.t) (obs : SealView C Cipher Receipt Share → α) :
    (SampleDist.tv (((draw m).map (projectSeal C p)).map obs)
      (((draw n).map (projectSeal C p)).map obs)).num = 0 := by
  apply counts_tv_zero
  intro x
  let test := fun v => decide (obs v = x)
  have count (d : SampleDist (SealView C Cipher Receipt Share)) :
      countIn x (d.map obs).vals = countIn true (d.map test).vals := by
    simp only [SampleDist.vals, SampleDist.map, countIn_map_eq_listSumNat, test, decide_eq_true_eq]
  have both (a : Payload) :
      countIn x (((draw a).map (projectSeal C p)).map obs).vals * (sim p).card =
        countIn true ((sim p).map test).vals * (draw a).card := by
    rw [count]
    exact secret a p small test
  apply Nat.eq_of_mul_eq_mul_right (sim p).cardPos
  rw [Nat.mul_right_comm, both m, Nat.mul_right_comm _ _ (sim p).card, both n]
  exact Nat.mul_right_comm _ _ _

abbrev ShareTrace (C : Committee) (Share : Type) := List (Fin C.n × Option Share)

/-- All randomness is fixed by the original draw. Walk the adaptive
query tree once, logging each answer before following its continuation. -/
@[expose] def shareOracle (C : Committee) (v : SealView C Cipher Receipt Share) :
    OracleComp (Fin C.n) (fun _ => Option Share) α → ShareTrace C Share × α
  | .pure a => ([], a)
  | .query i next =>
    let answer := lookupSeat i v.2.2
    let rest := shareOracle C v (next answer)
    ((i, answer) :: rest.1, rest.2)

structure JointView (C : Committee) (Cipher Receipt Share α : Type) where
  votes : List (Fin C.n)
  visible : SealView C Cipher Receipt Share
  transcript : ShareTrace C Share
  output : α
  deriving DecidableEq

/-- The observer chooses queries adaptively after reading the public seal.
Return the whole exposed view, all queries and responses, and its output. -/
@[expose] def observeSeal (C : Committee) (votes : Fin C.n → Bool)
    (adv : List (Fin C.n) → Cipher → Receipt → OracleComp (Fin C.n) (fun _ => Option Share) α)
    (v : SealView C Cipher Receipt Share) : JointView C Cipher Receipt Share α :=
  let publicVotes := seats C votes
  let out := shareOracle C v (adv publicVotes v.1 v.2.1)
  ⟨publicVotes, v, out.1, out.2⟩

@[expose] def jointRun (C : Committee)
    (draw : Payload → SampleDist (SealDraw C Cipher Receipt Share))
    (corrupt votes : Fin C.n → Bool) (m : Payload)
    (adv : List (Fin C.n) → Cipher → Receipt → OracleComp (Fin C.n) (fun _ => Option Share) α) :
    SampleDist (JointView C Cipher Receipt Share α) :=
  ((draw m).map (projectSeal C (shareVisible C corrupt votes))).map (observeSeal C votes adv)

theorem preFinality_f_plus_one_zero_leakage (C : Committee)
    [DecidableEq Cipher] [DecidableEq Receipt] [DecidableEq Share] [DecidableEq α]
    (draw : Payload → SampleDist (SealDraw C Cipher Receipt Share))
    (sim : (Fin C.n → Bool) → SampleDist (SealView C Cipher Receipt Share))
    (privateSeal : SealPrivacy C draw sim)
    (corrupt votes : Fin C.n → Bool) (faults : (seats C corrupt).length ≤ C.f)
    (pre : (seats C votes).length < C.q) (m₀ m₁ : Payload)
    (adv : List (Fin C.n) → Cipher → Receipt → OracleComp (Fin C.n) (fun _ => Option Share) α) :
    seats C (shareVisible C corrupt votes) = seats C corrupt ∧
    (seats C (shareVisible C corrupt votes)).length < C.t ∧
    QProb.eq (SampleDist.tv (jointRun C draw corrupt votes m₀ adv)
      (jointRun C draw corrupt votes m₁ adv)) QProb.zero := by
  have early : shareVisible C corrupt votes = corrupt := by
    funext i
    simp [shareVisible, Nat.not_le_of_lt pre]
  have small : (seats C (shareVisible C corrupt votes)).length < C.t := by
    rw [early, C.threshold]
    exact Nat.lt_succ_of_le faults
  refine ⟨congrArg (seats C) early, small, tv_zero_exact ?_⟩
  exact SealPrivacy.observe C draw sim privateSeal m₀ m₁ _ small (observeSeal C votes adv)

/-! ### A two-of-four instance with a private limit and a public deposit -/

namespace TwoPriceSeal

open Aurora.Prelude.BoundedXor (natXorFuel)

@[expose] def committee : Committee := ⟨4, 1, 2, 3, rfl, by decide, by decide⟩

@[expose] def order (m : Bool) : FundedOrder :=
  ⟨⟨if m then 2 else 1, 1, true, 0, 2⟩, 2, by cases m <;> decide⟩

/-- The high coin bit is the ciphertext. The two low bits mask each seat's
index when the decryption bit is one, and mask zero otherwise. -/
@[expose] def draw (m : Bool) : SampleDist (SealDraw committee Bool Nat Nat) :=
  ⟨8, by decide, fun r =>
    let c := decide (4 ≤ r.val)
    (c, (order m).escrow, fun i => natXorFuel 2 (r.val % 4) (if xor c m then i.val else 0))⟩

/-- Two distinct shares agree precisely when the decryption bit is zero. -/
theorem two_distinct_open :
    ∀ (m : Bool) (r : Fin 8) (i j : Fin 4), i ≠ j →
      let d := (draw m).sample r
      order (xor d.1 (d.2.2 i != d.2.2 j)) = order m := by
  intro m r i j hij
  apply congrArg order
  have diff : ∀ (a b : Fin 4) (u : Fin 4), a ≠ b →
      (natXorFuel 2 u.val a.val != natXorFuel 2 u.val b.val) = true := by decide
  let pad : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
  have bit (c : Bool) :
      xor c ((natXorFuel 2 pad.val (if xor c m then i.val else 0)) !=
        (natXorFuel 2 pad.val (if xor c m then j.val else 0))) = m := by
    cases c <;> cases m <;> simp [diff i j pad hij]
  exact bit (decide (4 ≤ r.val))

private def swapMask (i : Fin 4) (r : Fin 8) : Fin 8 :=
  ⟨natXorFuel 3 r.val i.val % 8, Nat.mod_lt _ (by decide)⟩

private def observation (m : Bool) (xs : List (Fin 4)) :
    SampleDist (SealView committee Bool Nat Nat) :=
  (draw m).map fun d => (d.1, d.2.1, xs.map fun i => (i, d.2.2 i))

/-- Simulation draws the low limit and reindexes the mask for the exposed
seat. The same permutation works in either direction. -/
theorem privateSeal : SealPrivacy committee draw
    (fun p => (draw false).map (projectSeal committee p)) := by
  intro m p bound test
  change (seats committee p).length < 2 at bound
  change countIn true ((observation m (seats committee p)).map test).vals * 8 =
    countIn true ((observation false (seats committee p)).map test).vals * 8
  cases hs : seats committee p with
  | nil =>
    rfl
  | cons i xs =>
    cases xs with
    | cons j ys =>
      simp [hs] at bound
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 ys.length) bound)
    | nil =>
      cases m with
      | false => rfl
      | true =>
        have inv : ∀ i : Fin 4, ∀ r : Fin 8, swapMask i (swapMask i r) = r := by decide
        have same : ∀ i : Fin 4, ∀ r : Fin 8,
            let a := (draw false).sample (swapMask i r)
            let b := (draw true).sample r
            (a.1, a.2.1, [(i, a.2.2 i)]) = (b.1, b.2.1, [(i, b.2.2 i)]) := by decide
        exact congrArg (· * 8) (sampleDist_countIn_eq_of_bijection
          ((observation true [i]).map test) ((observation false [i]).map test)
          (swapMask i) (swapMask i) (inv i) (inv i) (fun r => congrArg test (same i r)) true)

/-- Arbitrary adaptive observers, one exposed seat and two committed votes. -/
theorem one_corrupt [DecidableEq α]
    (adv : List (Fin 4) → Bool → Nat → OracleComp (Fin 4) (fun _ => Option Nat) α) :
    let run := jointRun committee draw (fun i => i.val == 0) (fun i => decide (i.val < 2))
    QProb.eq (SampleDist.tv (run false adv) (run true adv)) QProb.zero :=
  (preFinality_f_plus_one_zero_leakage committee draw _ privateSeal
    (fun i => i.val == 0) (fun i => decide (i.val < 2)) (by decide) (by decide)
    false true adv).2.2

end TwoPriceSeal

end Privacy

/-! ## Immediate clearing and the delayed cursor -/

/-- Heights start at zero. The next block has height `finalized`.
Every pending batch belongs to a strictly earlier block. -/
structure Pipeline where
  finalized : Nat
  clearCursor : Nat
  pool : Pool
  deriving DecidableEq

@[expose] def Pipeline.start (genesis : Pool) : Pipeline := ⟨0, 0, genesis⟩

@[expose] def Pipeline.finalize (s : Pipeline) : Pipeline :=
  {s with finalized := s.finalized + 1}

@[expose] def Pipeline.pendingAt (s : Pipeline) (i : Nat) : Bool :=
  decide (s.clearCursor ≤ i ∧ i < s.finalized)

/-- The atomic settlement effect and its ordered receipt vector. The caller
checks eligibility and supplies the verified opening at the cursor. -/
@[expose] def Pipeline.execute (s : Pipeline) (orders : List FundedOrder) :
    Pipeline × List Outcome :=
  let result := settleBatch s.pool orders
  (⟨s.finalized, s.clearCursor + 1, result.1⟩, result.2)

@[expose] def Pipeline.clear (s : Pipeline) (orders : List FundedOrder) : Pipeline :=
  (s.execute orders).1

/-- Immediate logical pool state just before batch `k`. The book indexes
the unique openings of the committed batches, including empty batches. -/
@[expose] def logical (genesis : Pool) (book : Nat → List FundedOrder) : Nat → Pool
  | 0 => genesis
  | k + 1 => (settleBatch (logical genesis book k) (book k)).1

/-- Projection of a history to the transitions affecting the pool or the
two heights. A delay, including a disclosure alone, has no such effect. -/
inductive Reachable (genesis : Pool) (book : Nat → List FundedOrder) : Pipeline → Prop where
  | start : Reachable genesis book (Pipeline.start genesis)
  | finalize {s : Pipeline} (prev : Reachable genesis book s) :
      Reachable genesis book s.finalize
  | clear {s : Pipeline} (prev : Reachable genesis book s)
      (ready : s.clearCursor < s.finalized) :
      Reachable genesis book (s.clear (book s.clearCursor))

theorem Reachable.bound {genesis : Pool} {book : Nat → List FundedOrder} {s : Pipeline}
    (hs : Reachable genesis book s) : s.clearCursor ≤ s.finalized := by
  induction hs with
  | start => exact Nat.le_refl _
  | finalize _ ih => exact Nat.le.step ih
  | clear _ ready _ => exact ready

theorem Reachable.pool_eq {genesis : Pool} {book : Nat → List FundedOrder} {s : Pipeline}
    (hs : Reachable genesis book s) : s.pool = logical genesis book s.clearCursor := by
  induction hs with
  | start => rfl
  | finalize _ ih => exact ih
  | @clear s _ _ ih =>
    change (settleBatch s.pool (book s.clearCursor)).1 =
      (settleBatch (logical genesis book s.clearCursor) (book s.clearCursor)).1
    rw [ih]

theorem logical_prefix (genesis : Pool) (a b : Nat → List FundedOrder) (k : Nat)
    (same : ∀ i, i < k → a i = b i) : logical genesis a k = logical genesis b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logical, logical, ih (fun i h => same i (Nat.lt_succ_of_lt h)), same k (Nat.lt_succ_self k)]

/-- The two preparatory runs can finalize different numbers of batches
and make every scheduling decision independently. The equality covers the
new reserves and every price, fill, debit and refund in committed order. -/
theorem fifo_pricing (genesis : Pool) (a b : Nat → List FundedOrder) (s t : Pipeline)
    (k : Nat) (hs : Reachable genesis a s) (ht : Reachable genesis b t)
    (cs : s.clearCursor = k) (ct : t.clearCursor = k)
    (same : ∀ i, i ≤ k → a i = b i) :
    settleBatch s.pool (a k) = settleBatch t.pool (b k) := by
  rw [hs.pool_eq, ht.pool_eq, cs, ct,
    logical_prefix genesis a b k (fun i h => same i (Nat.le_of_lt h)), same k (Nat.le_refl k)]

/-! ## Ordering the openings available in a single later block -/

/-- Apply the requested permutation of a pending interval. Inside this
fold the cursor counts settlements. Its interpretation as the oldest
pending height is restored at the end of a complete permutation. -/
@[expose] def replayFrom (allowOutOfOrderClear : Bool) (book : Nat → List FundedOrder) :
    Pipeline → List Nat → Option (Pipeline × List (Nat × List Outcome))
  | s, [] => some (s, [])
  | s, k :: ks =>
    if k < s.finalized ∧ (allowOutOfOrderClear = true ∨ k = s.clearCursor) then
      let step := s.execute (book k)
      match replayFrom allowOutOfOrderClear book step.1 ks with
      | none => none
      | some (t, rs) => some (t, (k, step.2) :: rs)
    else none

/-- Both rules require the same set of distinct finalized batches,
with no skips, omissions, repeats or future heights. -/
@[expose] def Pipeline.replayWindow (s : Pipeline) (allowOutOfOrderClear : Bool)
    (book : Nat → List FundedOrder) (ks : List Nat) :
    Option (Pipeline × List (Nat × List Outcome)) :=
  if decide ks.Nodup && ks.all (fun k => s.pendingAt k && decide (k < s.clearCursor + ks.length))
  then replayFrom allowOutOfOrderClear book s ks
  else none

/-- Each actual FIFO receipt in a window equals immediate settlement on
the logical prefix, even when many batches are cleared in one block. -/
theorem replayWindow_fifo (genesis : Pool) (book : Nat → List FundedOrder)
    (s t : Pipeline) (ks : List Nat) (rs : List (Nat × List Outcome))
    (hs : Reachable genesis book s) (done : s.replayWindow false book ks = some (t, rs)) :
    Reachable genesis book t ∧
    rs = ks.map (fun k => (k, (settleBatch (logical genesis book k) (book k)).2)) := by
  unfold Pipeline.replayWindow at done
  split at done
  · rename_i window
    clear window
    induction ks generalizing s t rs with
    | nil =>
      rw [replayFrom] at done
      cases done
      exact ⟨hs, rfl⟩
    | cons k ks ih =>
      rw [replayFrom] at done
      split at done
      · rename_i ok
        have hk := ok.2.resolve_left Bool.false_ne_true
        subst k
        dsimp only at done
        split at done
        · cases done
        · rename_i next receipts rest
          cases done
          obtain ⟨reached, eq⟩ := ih _ _ _ (hs.clear ok.1) rest
          refine ⟨reached, ?_⟩
          rw [List.map_cons, eq]
          change (_, (settleBatch s.pool (book s.clearCursor)).2) :: _ = _
          rw [hs.pool_eq]
      · cases done
  · cases done

/-- Ideal post-finality disclosure in a schedule with all eligible
openings immediately available. -/
@[expose] def Pipeline.disclosed (s : Pipeline) (book : Nat → List FundedOrder) (k : Nat) :
    Option (List FundedOrder) :=
  if s.pendingAt k then some (book k) else none

/-- Submit a second buy only on seeing a buy in the previous opening. -/
@[expose] def reactToBuy (order : FundedOrder) : Option (List FundedOrder) → List FundedOrder
  | some (x :: _) => if x.order.isBuy then [order] else []
  | _ => []

/-- Batch zero opens during slot one. The responding order enters batch
one. At height two both batches have opened. Reversing their execution
moves the quote from 10 to 12 before the first buyer can trade, replacing
a one-unit fill with a full refund. Both runs process each batch once. -/
theorem outOfOrder_pipeline_allows_preExecution_insertion :
    let genesis : Pool := ⟨10, 100⟩
    let first : FundedOrder := ⟨⟨10, 1, true, 1, 10⟩, 10, by decide⟩
    let later : FundedOrder := ⟨⟨12, 1, true, 2, 12⟩, 12, by decide⟩
    let prior : Nat → List FundedOrder := fun i => if i == 0 then [first] else []
    let slot0 := Pipeline.start genesis
    let slot1 := slot0.finalize
    let bid := reactToBuy later (slot1.disclosed prior 0)
    let book := fun i => if i == 1 then bid else prior i
    let slot2 := slot1.finalize
    reactToBuy later (slot0.disclosed prior 0) = [] ∧
    slot1.disclosed prior 0 = some [first] ∧ bid = [later] ∧
    slot1.disclosed book 1 = none ∧ slot2.disclosed book 1 = some [later] ∧
    Reachable genesis book slot2 ∧
    slot2.replayWindow true book [1, 1] = none ∧
    slot2.replayWindow false book [1, 0] = none ∧
    slot2.replayWindow true book [1, 0] =
      some (⟨2, 2, ⟨9, 110⟩⟩, [(1, [⟨later, 10, 1, 10, 2⟩]), (0, [⟨first, 12, 0, 0, 10⟩])]) ∧
    slot2.replayWindow false book [0, 1] =
      some (⟨2, 2, ⟨8, 122⟩⟩, [(0, [⟨first, 10, 1, 10, 0⟩]), (1, [⟨later, 12, 1, 12, 0⟩])]) := by
  intro genesis first later prior slot0 slot1 bid book slot2
  have atZero : book 0 = [first] := rfl
  have atOne : book 1 = [later] := rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, .finalize (.finalize .start), ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Pipeline.replayWindow, Pipeline.pendingAt, slot2, slot1, slot0,
      Pipeline.finalize, Pipeline.start]
  all_goals
    simp only [replayFrom, Pipeline.execute, atZero, atOne, genesis, first, later,
      settleBatch, settleAt, settleOne, Pool.price]
  all_goals rfl

/-! ## Inclusion and observation as a skew implementation

Arrows record one list of outcomes for each settled batch, including empty
ones. Inclusions emit nothing. Concrete paths can interleave arbitrary
inclusions, but each clearing consumes a delivery for its own cursor.
-/

section FifoSkew

open Aurora.Meta.SkewTower

structure Immediate (genesis : Pool) (book : Nat → List FundedOrder) where
  cursor : Nat
  pool : Pool
  canonical : pool = logical genesis book cursor

@[expose] def logicalReceipts (genesis : Pool) (book : Nat → List FundedOrder) :
    Nat → List (List Outcome)
  | 0 => []
  | n+1 => logicalReceipts genesis book n ++ [(settleBatch (logical genesis book n) (book n)).2]

inductive FifoPath (book : Nat → List FundedOrder) (delivered : Nat → Prop) (x : Pipeline) :
    Pipeline → List (List Outcome) → Prop where
  | stay : FifoPath book delivered x x []
  | finalize {s rows} (prev : FifoPath book delivered x s rows) :
      FifoPath book delivered x s.finalize rows
  | clear {s rows} (prev : FifoPath book delivered x s rows)
      (ready : s.clearCursor < s.finalized) (certificate : delivered s.clearCursor) :
      FifoPath book delivered x (s.clear (book s.clearCursor))
        (rows ++ [(s.execute (book s.clearCursor)).2])

theorem FifoPath.trans {book : Nat → List FundedOrder} {delivered : Nat → Prop}
    {x y z : Pipeline} {a b : List (List Outcome)}
    (p : FifoPath book delivered x y a) (q : FifoPath book delivered y z b) :
    FifoPath book delivered x z (a ++ b) := by
  induction q with
  | stay => rw [List.append_nil]; exact p
  | finalize _ ih => exact .finalize ih
  | clear _ ready cert ih =>
    rw [← List.append_assoc]
    exact .clear ih ready cert

/-- The entire observed receipt stream extends the immediate prefix, even
when the concrete path starts with other batches pending. -/
theorem FifoPath.account {genesis : Pool} {book : Nat → List FundedOrder}
    {delivered : Nat → Prop} {x y : Pipeline} {rows : List (List Outcome)}
    (p : FifoPath book delivered x y rows) (hx : Reachable genesis book x) :
    Reachable genesis book y ∧ x.clearCursor ≤ y.clearCursor ∧
      logicalReceipts genesis book x.clearCursor ++ rows =
        logicalReceipts genesis book y.clearCursor := by
  induction p with
  | stay => exact ⟨hx, Nat.le_refl _, List.append_nil _⟩
  | finalize _ ih => exact ⟨.finalize ih.1, ih.2⟩
  | @clear s rows _ ready _ ih =>
    obtain ⟨hs, le, eq⟩ := ih
    refine ⟨.clear hs ready, Nat.le.step le, ?_⟩
    change logicalReceipts genesis book x.clearCursor ++
      (rows ++ [(settleBatch s.pool (book s.clearCursor)).2]) =
        logicalReceipts genesis book (s.clearCursor+1)
    rw [← List.append_assoc, eq, hs.pool_eq, logicalReceipts]

variable (genesis : Pool) (book : Nat → List FundedOrder)

@[expose] def immediateCat : CompCat where
  State := Immediate genesis book
  Hom x y := {rows : List (List Outcome) // x.cursor ≤ y.cursor ∧
    logicalReceipts genesis book x.cursor ++ rows = logicalReceipts genesis book y.cursor}
  id _ := ⟨[], Nat.le_refl _, List.append_nil _⟩
  comp f g := ⟨f.val ++ g.val, Nat.le_trans f.property.1 g.property.1,
    by rw [← List.append_assoc, f.property.2, g.property.2]⟩
  id_comp _ := rfl
  comp_id f := Subtype.ext (List.append_nil f.val)
  assoc f g h := Subtype.ext (List.append_assoc f.val g.val h.val)

variable (delivered : Nat → Prop)

@[expose] def pipelineCat : CompCat where
  State := {s : Pipeline // Reachable genesis book s}
  Hom x y := {rows : List (List Outcome) // FifoPath book delivered x.val y.val rows}
  id _ := ⟨[], .stay⟩
  comp f g := ⟨f.val ++ g.val, f.property.trans g.property⟩
  id_comp _ := rfl
  comp_id f := Subtype.ext (List.append_nil f.val)
  assoc f g h := Subtype.ext (List.append_assoc f.val g.val h.val)

@[expose] def drained (n : Nat) : {s : Pipeline // Reachable genesis book s} :=
  ⟨⟨n,n,logical genesis book n⟩, by
    induction n with
    | zero => exact .start
    | succ n ih => exact .clear (.finalize ih) (Nat.lt_succ_self n)⟩

/-- A realization point includes the next batch without changing the pool.
An observation point reports the ledger after the whole pending prefix is
settled. The bridge erases the inclusion schedule and preserves all receipts. -/
@[expose] def fifoSkew :
    SkewImpl (immediateCat genesis book) (pipelineCat genesis book delivered) where
  bridge := {
    B := pipelineCat genesis book delivered
    concreteLeg := CompFunctor.id _
    abstractLeg := {
      mapState s := ⟨s.val.clearCursor, s.val.pool, s.property.pool_eq⟩
      mapHom {s _t} f := ⟨f.val, (f.property.account s.property).2⟩
      map_id _ := rfl
      map_comp _ _ := rfl
    }
  }
  RealizationPoint := {s : Pipeline // Reachable genesis book s}
  realizeAt s := ⟨s.val.finalize, .finalize s.property⟩
  ObservationPoint := Nat
  observeAt := drained genesis book

/-- Recovery may clear existing batches, but introduces no new batch. -/
@[expose] def clearOnly : Test (pipelineCat genesis book delivered) :=
  fun {x y} _ => PLift (x.val.finalized = y.val.finalized)

/-- Execute from the current reserves. The already settled prefix need not
be replayed to construct the continuation. -/
@[expose] def pendingReceipts (orders : Nat → List FundedOrder) :
    Pipeline → Nat → List (List Outcome)
  | _, 0 => []
  | s, n+1 =>
    let here := s.execute (orders s.clearCursor)
    here.2 :: pendingReceipts orders here.1 n

theorem drain_pending (available : ∀ k, delivered k) (s : Pipeline)
    (hs : Reachable genesis book s) (n : Nat) (count : s.clearCursor + n = s.finalized) :
    FifoPath book delivered s (drained genesis book s.finalized).val
      (pendingReceipts book s n) := by
  induction n generalizing s with
  | zero =>
    have endpoint : (drained genesis book s.finalized).val = s := by
      cases s with
      | mk f c p =>
        change c + 0 = f at count
        have hp : p = logical genesis book c := hs.pool_eq
        subst f
        subst p
        rfl
    rw [endpoint]
    exact .stay
  | succ n ih =>
    have ready : s.clearCursor < s.finalized := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have first : FifoPath book delivered s (s.clear (book s.clearCursor))
        [(s.execute (book s.clearCursor)).2] :=
      .clear .stay ready (available _)
    exact first.trans (ih _ (.clear hs ready) (by
      change s.clearCursor + 1 + n = s.finalized
      rw [Nat.add_assoc, Nat.add_comm 1 n, count]))

@[expose] def fifoObservable (available : ∀ k, delivered k) :
    (fifoSkew genesis book delivered).Observability (clearOnly genesis book delivered) :=
  fun _ {z} f =>
    let n := z.val.finalized
    let o := drained genesis book n
    let slack : (pipelineCat genesis book delivered).Hom z o :=
      ⟨pendingReceipts book z.val (n - z.val.clearCursor),
        drain_pending genesis book delivered available z.val z.property _
          (Nat.add_sub_of_le z.property.bound)⟩
    { target := n
      bridgeRun := (pipelineCat genesis book delivered).comp f slack
      slack := slack
      slackOk := ⟨rfl⟩
      accountsEq := rfl }

theorem include_until (o k : Nat) (le : o ≤ k) :
    FifoPath book delivered (drained genesis book o).val
      ⟨k,o,logical genesis book o⟩ [] := by
  induction le with
  | refl => exact .stay
  | step _ ih => exact .finalize ih

theorem immediate_unique {a b : (immediateCat genesis book).State}
    (f g : (immediateCat genesis book).Hom a b) : f = g :=
  Subtype.ext (List.append_cancel_left (f.property.2.trans g.property.2.symm))

/-- From a fully observed prefix, include the requested extension, clear it,
and admit the next batch. The last admission changes no abstract receipt. -/
@[expose] def fifoRealizable (available : ∀ k, delivered k) :
    (fifoSkew genesis book delivered).Realizability (noSlack (immediateCat genesis book)) :=
  fun o {z} request =>
    let k := z.cursor
    let mid : Pipeline := ⟨k,o,logical genesis book o⟩
    let waiting : FifoPath book delivered (drained genesis book o).val mid [] :=
      include_until genesis book delivered o k request.property.1
    have reached : Reachable genesis book mid := (waiting.account (drained genesis book o).property).1
    let run := waiting.trans (drain_pending genesis book delivered available mid reached
      (Nat.sub k o) (Nat.add_sub_of_le request.property.1))
    let target := drained genesis book k
    have same : z = (fifoSkew genesis book delivered).rAbstractState target := by
      change z = Immediate.mk z.cursor (logical genesis book z.cursor) rfl
      cases z with
      | mk i p hp => subst p; rfl
    { target := target
      bridgeRun := ⟨_, .finalize run⟩
      slack := eqToHom (immediateCat genesis book) same
      slackOk := ⟨same, immediate_unique genesis book _ _⟩
      accountsEq := immediate_unique genesis book _ _ }

/-- The equality holds for any initial segment of the concrete schedule.
It includes every outcome in the recovery extension, in execution order. -/
theorem fifoObservation_receipts (available : ∀ k, delivered k)
    (r : (fifoSkew genesis book delivered).RealizationPoint)
    {z : (pipelineCat genesis book delivered).State}
    (f : (pipelineCat genesis book delivered).Hom
      ((fifoSkew genesis book delivered).rConcreteState r) z) :
    let t := fifoObservable genesis book delivered available r f
    logicalReceipts genesis book r.val.clearCursor ++ (f.val ++ t.slack.val) =
      logicalReceipts genesis book z.val.finalized := by
  intro t
  exact ((fifoSkew genesis book delivered).bridge.abstractHom t.bridgeRun).property.2

/-- A consumed height has its own delivery, even along a path that admits
other batches before settling this one. -/
theorem FifoPath.delivered_between {orders : Nat → List FundedOrder} {supply : Nat → Prop}
    {x y : Pipeline} {rows : List (List Outcome)} (p : FifoPath orders supply x y rows)
    (k : Nat) (lo : x.clearCursor ≤ k) (hi : k < y.clearCursor) : supply k := by
  induction p with
  | stay => exact False.elim (Nat.not_lt_of_ge lo hi)
  | finalize _ ih => exact ih hi
  | @clear s _ _ _ cert ih =>
    change k < s.clearCursor + 1 at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · exact eq.symm ▸ cert
    · exact ih lt

/-- The delivery hypothesis is exact. Applying an observer to the identity
run after admission of batch k already requires delivery for k. -/
theorem fifoObservability_iff :
    Nonempty ((fifoSkew genesis book delivered).Observability (clearOnly genesis book delivered)) ↔
      ∀ k, delivered k := by
  constructor
  · rintro ⟨observe⟩ k
    let r := drained genesis book k
    let t := observe r ((pipelineCat genesis book delivered).id
      ((fifoSkew genesis book delivered).rConcreteState r))
    have eq : k + 1 = t.target := t.slackOk.down
    have lt : k < t.target := eq ▸ Nat.lt_succ_self k
    exact t.slack.property.delivered_between k (Nat.le_refl k) lt
  · exact fun available => ⟨fifoObservable genesis book delivered available⟩

/-- Two admissions before either settlement. Observing the run and realizing
its immediate meaning reproduces both sets of receipts and leaves the third
batch in flight. -/
theorem fifoSkew_two_batch_roundtrip (available : ∀ k, delivered k) :
    let I := fifoSkew genesis book delivered
    let r := drained genesis book 0
    let z : (pipelineCat genesis book delivered).State :=
      ⟨(Pipeline.start genesis).finalize.finalize, .finalize (.finalize .start)⟩
    let step : (pipelineCat genesis book delivered).Hom (I.rConcreteState r) z :=
      ⟨[], .finalize .stay⟩
    let t := fifoObservable genesis book delivered available r step
    let meaning := I.bridge.abstractHom t.bridgeRun
    let u := fifoRealizable genesis book delivered available (0 : Nat) meaning
    t.target = (2 : Nat) ∧ meaning.val = logicalReceipts genesis book 2 ∧
      u.bridgeRun.val = meaning.val ∧
      (I.rConcreteState u.target).val = ⟨3, 2, logical genesis book 2⟩ := by
  intro I r z step t meaning u
  exact ⟨rfl, rfl, rfl, rfl⟩

end FifoSkew

/-! ## Admission, certification and opening -/

open CommitWithVote (Bytes Envelope)

/-- A one-use destination authenticated with the funded order. The account
is a Pool5 owner commitment. The collection tag must be reserved separately
from the funding lock, which inclusion already consumes. -/
structure CollectionAddress where
  owner : Hash256
  tag : Hash256
  deriving DecidableEq

/-- The spend verifier authenticates the envelope and collection address
together. The funding nullifier is consumed even when settlement refunds. -/
structure Admission where
  envelope : Envelope
  spend : ZkSpendReceipt
  collectTo : CollectionAddress
  proof : Bytes
  deriving DecidableEq

abbrev Batch := List Admission
abbrev Packets (C : Committee) := Fin C.n → Option Bytes

/-- All verifiers are pinned by the ledger. The ordered digest includes the
receipts. Share authentication covers the seat, height, digest and opening. -/
structure Market (C : Committee) where
  digest : Batch → Hash256
  verify : VoteVerifier C
  verifySpend : Nat → Admission → Bool
  verifyShare : Fin C.n → Nat → Hash256 → Bytes → Bool
  combine : Nat → Batch → List (Fin C.n × Bytes) → Admission → Option FundedOrder

/-- A stream of candidate blocks, indexed by their inclusion height. Only
heights strictly below the finalized frontier are available for clearing. -/
structure Chain (C : Committee) where
  batch : Nat → Batch
  votes : Nat → Ballot C

variable {C : Committee}

@[expose] def Chain.locks (a : Chain C) (k : Nat) : List Hash256 :=
  (a.batch k).map fun x => x.spend.nullifierHash

/-- A ledger may cache the spent set. Its specification is the union of
earlier locks. An empty block needs neither spend proofs nor openings. -/
@[expose] def admissible (p : Market C) (a : Chain C) (k : Nat) : Bool :=
  decide (a.locks k).Nodup &&
  (a.batch k).all (fun x => decide (x.envelope.label.epoch = k) && p.verifySpend k x) &&
  (List.range k).all (fun j => (a.locks k).all (fun id => decide (id ∉ a.locks j)))

@[expose] def voters (p : Market C) (a : Chain C) (k : Nat) : Fin C.n → Bool :=
  authenticated C p.verify k (p.digest (a.batch k)) (a.votes k)

@[expose] def certified (p : Market C) (a : Chain C) (k : Nat) : Bool :=
  admissible p a k && decide (C.q ≤ (seats C (voters p a k)).length)

theorem certified_spec (p : Market C) (a : Chain C) (k : Nat) (ok : certified p a k = true) :
    Finalized C p.verify k (p.digest (a.batch k)) (a.votes k) ∧
    (a.locks k).Nodup ∧ (∀ x ∈ a.batch k, x.envelope.label.epoch = k ∧ p.verifySpend k x = true) ∧
    ∀ j, j < k → ∀ id ∈ a.locks k, id ∉ a.locks j := by
  simp only [certified, admissible, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at ok
  exact ⟨ok.2, ok.1.1.1, ok.1.1.2, ok.1.2⟩

/-- One block of progress is independent of the opening schedule. -/
@[expose] def includeNext (p : Market C) (a : Chain C) (s : Pipeline) : Option Pipeline :=
  if certified p a s.finalized then some s.finalize else none

theorem inclusion_without_shares (p : Market C) (a : Chain C) (s : Pipeline)
    (ok : certified p a s.finalized = true) :
    includeNext p a s = some ⟨s.finalized+1, s.clearCursor, s.pool⟩ := by
  rw [includeNext, ok]
  rfl

/-- Secret state is local to a seat. The model specifies availability of
epoch keys, independently of the representation of physical erasure. -/
structure Issuer (C : Committee) where
  key : Fin C.n → Nat → Bytes
  signShare : Fin C.n → Nat → Hash256 → Bytes → Bytes

@[expose] def retained (s : Pipeline) (keys : Nat → Bytes) (k : Nat) : Option Bytes :=
  if s.clearCursor ≤ k then some (keys k) else none

theorem key_lifetime (s : Pipeline) (keys : Nat → Bytes) (orders : List FundedOrder) (k : Nat) :
    retained s.finalize keys k = retained s keys k ∧
    retained (s.clear orders) keys s.clearCursor = none ∧
    (s.clearCursor < k → retained (s.clear orders) keys k = some (keys k)) ∧
    (k < s.clearCursor → retained (s.clear orders) keys k = none) := by
  refine ⟨rfl, ite_eq_right (Nat.not_succ_le_self _), fun h => ite_eq_left h, ?_⟩
  intro h
  exact ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_of_lt h))

/-- A seat signs only in a later slot, after checking the actual certificate.
The same quorum predicate gates the pre-finality game and honest issuance. -/
@[expose] def releaseShare (p : Market C) (a : Chain C) (u : Issuer C) (s : Pipeline)
    (k : Nat) (i : Fin C.n) : Option Bytes :=
  if decide (k < s.finalized) && admissible p a k &&
      shareVisible C (fun _ => false) (voters p a k) i then
    (retained s (u.key i) k).map (u.signShare i k (p.digest (a.batch k)))
  else none

theorem releaseShare_iff (p : Market C) (a : Chain C) (u : Issuer C) (s : Pipeline)
    (k : Nat) (i : Fin C.n) (σ : Bytes) :
    releaseShare p a u s k i = some σ ↔
      s.pendingAt k = true ∧ certified p a k = true ∧
      u.signShare i k (p.digest (a.batch k)) (u.key i k) = σ := by
  simp only [releaseShare, shareVisible, Bool.false_or, retained, Pipeline.pendingAt,
    certified, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hk : s.clearCursor ≤ k
  · simp only [hk, ↓reduceIte, true_and, Option.map_some]
    split
    · next h => simp only [h.1.1, h.1.2, h.2, true_and, Option.some.injEq]
    · next h =>
      exact iff_of_false (by intro eq; cases eq)
        (fun ok => h ⟨⟨ok.1, ok.2.1.1⟩, ok.2.1.2⟩)
  · simp [hk]

@[expose] def validPacket (p : Market C) (k : Nat) (b : Batch) (xs : Packets C)
    (i : Fin C.n) : Bool :=
  (xs i).isSome && p.verifyShare i k (p.digest b) ((xs i).getD [])

/-- Invalid packets do not displace valid ones. A repeated seat can
contribute only one share. -/
@[expose] def checked (p : Market C) (k : Nat) (b : Batch) (xs : Packets C) :=
  (seats C (validPacket p k b xs)).map fun i => (i, (xs i).getD [])

theorem checked_spec (p : Market C) (k : Nat) (b : Batch) (xs : Packets C) :
    ((checked p k b xs).map Prod.fst).Nodup ∧
    ∀ v ∈ checked p k b xs, p.verifyShare v.1 k (p.digest b) v.2 = true := by
  constructor
  · simp only [checked, List.map_map, Function.comp_def, List.map_id_fun', id_eq]
    exact seats_nodup C _
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2).2

/-- Reconstruction consumes only the public transcript and authenticated
packets. There is no trusted decoder in the executable transition. -/
@[expose] def openBatch (p : Market C) (a : Chain C) (k : Nat) (xs : Packets C) :
    Option (List FundedOrder) :=
  let vs := checked p k (a.batch k) xs
  if certified p a k && decide (C.t ≤ vs.length) then
    (a.batch k).mapM (p.combine k (a.batch k) vs)
  else none

@[expose] def clearHead (p : Market C) (a : Chain C) (s : Pipeline) (xs : Packets C) :
    Option (Pipeline × List Outcome) :=
  if s.clearCursor < s.finalized then
    (openBatch p a s.clearCursor xs).map s.execute
  else none

/-! ## Authenticated pre-finality transcripts -/

section Wire

open Aurora.Prob.FinProb Aurora.Prob.OwlAgility

/-- Signatures may depend on the public batch. The transcript retains even
invalid signatures. Only authenticated, distinct seats count towards quorum. -/
abbrev Signatures (C : Committee) := List (Fin C.n × Bytes)

@[expose] def signedSeats (p : Market C) (k : Nat) (b : Batch) (sigs : Signatures C) :=
  authenticated C p.verify k (p.digest b) (fun i => lookupSeat i sigs)

variable {α : Type}

@[expose] def wireRun (p : Market C) (k : Nat) (corrupt : Fin C.n → Bool)
    (d : SampleDist (SealDraw C Batch (Signatures C) Bytes))
    (adv : List (Fin C.n) → Batch → Signatures C →
      OracleComp (Fin C.n) (fun _ => Option Bytes) α) :
    SampleDist (JointView C Batch (Signatures C) Bytes α) :=
  (d.map fun x => projectSeal C (shareVisible C corrupt (signedSeats p k x.1 x.2.1)) x).map
    (fun v => observeSeal C (signedSeats p k v.1 v.2.1) adv v)

/-- The actual seat mask may change with every draw. The premise bounds
the authenticated vote count on the support of both pre-finality views.
The static simulator includes the ordered ciphertexts, their funding
receipts and all received vote bytes. The predicate `context` restricts the
challenge to a common public context, for example the same batch size. -/
theorem authenticated_zero_leakage (p : Market C) (k : Nat) (corrupt : Fin C.n → Bool)
    (faults : (seats C corrupt).length ≤ C.f)
    (context : List FundedOrder → Prop)
    (draw : {ms : List FundedOrder // context ms} → SampleDist (SealDraw C Batch (Signatures C) Bytes))
    (sim : (Fin C.n → Bool) → SampleDist (SealView C Batch (Signatures C) Bytes))
    (privateSeal : SealPrivacy C draw sim)
    (early : ∀ m (i : Fin (draw m).card), let x := (draw m).sample i
      (seats C (signedSeats p k x.1 x.2.1)).length < C.q)
    (m₀ m₁ : {ms : List FundedOrder // context ms}) [DecidableEq α]
    (adv : List (Fin C.n) → Batch → Signatures C →
      OracleComp (Fin C.n) (fun _ => Option Bytes) α) :
    QProb.eq (SampleDist.tv (wireRun p k corrupt (draw m₀) adv)
      (wireRun p k corrupt (draw m₁) adv)) QProb.zero := by
  have mask (m : {ms : List FundedOrder // context ms}) :
      ((draw m).map fun x => projectSeal C (shareVisible C corrupt (signedSeats p k x.1 x.2.1)) x) =
      (draw m).map (projectSeal C corrupt) := by
    unfold SampleDist.map
    congr 1
    funext i
    have eq : shareVisible C corrupt
        (signedSeats p k ((draw m).sample i).1 ((draw m).sample i).2.1) = corrupt := by
      funext j
      simp [shareVisible, Nat.not_le_of_lt (early m i)]
    exact congrArg (fun mask => projectSeal C mask ((draw m).sample i)) eq
  have small : (seats C corrupt).length < C.t := by
    rw [C.threshold]
    exact Nat.lt_succ_of_le faults
  unfold wireRun
  rw [mask, mask]
  exact tv_zero_exact (SealPrivacy.observe C draw sim privateSeal m₀ m₁ _ small
    (fun v => observeSeal C (signedSeats p k v.1 v.2.1) adv v))

end Wire

/-- Specification of one fixed setup. The private interpretation never
enters the validator. Ledger reservations are keyed by nullifier and
specify the input asset (cash iff buying) and amount. -/
structure OpeningLaw (p : Market C) where
  decode : Nat → Admission → FundedOrder
  reserved : Hash256 → Option (Bool × Nat)
  funded : ∀ k x, p.verifySpend k x = true →
    reserved x.spend.nullifierHash = some ((decode k x).order.isBuy, (decode k x).escrow)
  reconstruct : ∀ k b (vs : List (Fin C.n × Bytes)),
    (vs.map Prod.fst).Nodup → C.t ≤ vs.length →
    (∀ v ∈ vs, p.verifyShare v.1 k (p.digest b) v.2 = true) →
    ∀ x ∈ b, p.verifySpend k x = true → p.combine k b vs x = some (decode k x)

variable {p : Market C}

@[expose] def OpeningLaw.book (law : OpeningLaw p) (a : Chain C) (k : Nat) :=
  (a.batch k).map (law.decode k)

def Enough (p : Market C) (a : Chain C) (k : Nat) (xs : Packets C) : Prop :=
  certified p a k = true ∧ C.t ≤ (checked p k (a.batch k) xs).length

/-- Exact opening for every admissible threshold subset. Each position is
opened once, without filtering invalid plaintexts at settlement time. -/
theorem openBatch_spec (law : OpeningLaw p) (a : Chain C) (k : Nat) (xs : Packets C)
    (ready : Enough p a k xs) :
    openBatch p a k xs = some (law.book a k) := by
  obtain ⟨cert, many⟩ := ready
  obtain ⟨distinct, valid⟩ := checked_spec p k (a.batch k) xs
  have one : ∀ x ∈ a.batch k, p.combine k (a.batch k) (checked p k (a.batch k) xs) x =
      some (law.decode k x) := fun x hx =>
    law.reconstruct k _ _ distinct many valid x hx ((certified_spec p a k cert).2.2.1 x hx).2
  simp only [openBatch, cert, many, decide_true, Bool.and_self, ↓reduceIte, OpeningLaw.book]
  generalize p.combine k (a.batch k) (checked p k (a.batch k) xs) = f at one ⊢
  generalize a.batch k = b at one ⊢
  induction b with
  | nil => rfl
  | cons x b ih =>
    rw [List.mapM_cons, one x List.mem_cons_self, ih (fun y hy => one y (List.mem_cons_of_mem _ hy))]
    rfl

theorem clearHead_spec (law : OpeningLaw p) (a : Chain C) (s : Pipeline) (xs : Packets C)
    (pending : s.clearCursor < s.finalized) (ready : Enough p a s.clearCursor xs) :
    clearHead p a s xs = some (s.execute (law.book a s.clearCursor)) := by
  rw [clearHead, ite_eq_left pending, openBatch_spec law a _ xs ready]
  rfl

theorem clearHead_accepted (law : OpeningLaw p) (a : Chain C) (s t : Pipeline)
    (xs : Packets C) (rs : List Outcome) (ok : clearHead p a s xs = some (t, rs)) :
    s.clearCursor < s.finalized ∧ Enough p a s.clearCursor xs ∧
    (t, rs) = s.execute (law.book a s.clearCursor) := by
  have conditions : s.clearCursor < s.finalized ∧ Enough p a s.clearCursor xs := by
    simp only [clearHead, openBatch, Bool.and_eq_true, decide_eq_true_eq] at ok
    split at ok
    · rename_i pending
      split at ok
      · exact ⟨pending, by assumption⟩
      · cases ok
    · cases ok
  rw [clearHead_spec law a s xs conditions.1 conditions.2] at ok
  exact ⟨conditions.1, conditions.2, (Option.some.inj ok).symm⟩

/-- An honest signer's output authenticates against the registered key.
No behavior is imposed on packets supplied by unavailable or faulty seats. -/
def Issuance (p : Market C) (u : Issuer C) : Prop :=
  ∀ i k d, p.verifyShare i k d (u.signShare i k d (u.key i k)) = true

@[expose] def responses (p : Market C) (a : Chain C) (u : Issuer C) (s : Pipeline)
    (k : Nat) (slow corrupt : Fin C.n → Bool) (other : Packets C) : Packets C :=
  fun i => if !slow i && !corrupt i then releaseShare p a u s k i else other i

theorem responsive_enough (a : Chain C) (u : Issuer C) (signs : Issuance p u)
    (s : Pipeline) (k : Nat) (pending : s.pendingAt k = true) (cert : certified p a k = true)
    (slow corrupt : Fin C.n → Bool) (hs : (seats C slow).length ≤ C.f)
    (hc : (seats C corrupt).length ≤ C.f) (other : Packets C) :
    Enough p a k (responses p a u s k slow corrupt other) := by
  refine ⟨cert, ?_⟩
  rw [checked, List.length_map]
  refine Nat.le_trans (responsive_threshold C slow corrupt hs hc).2 (seats_mono C _ _ ?_)
  intro i hi
  have issued := (releaseShare_iff p a u s k i _).mpr ⟨pending, cert, rfl⟩
  simp only [validPacket, responses, hi, ↓reduceIte, issued, Option.isSome_some,
    Option.getD_some, signs i k _, Bool.and_self]

/-! ## Finality and service at the head -/

/-- Binding is needed only for the two proposed ordered batches. -/
def Binds (p : Market C) (x y : Batch) : Prop := p.digest x = p.digest y → x = y

/-- A local comparison of the two commitments suffices. It does not
require a globally injective fixed-width hash on all lists. -/
theorem binds_of_comparison (p : Market C) (x y : Batch)
    (matchDigest : decide (p.digest x = p.digest y) = decide (x = y)) : Binds p x y := by
  intro eq
  exact of_decide_eq_true (matchDigest.symm.trans (decide_eq_true eq))

theorem immutable_inclusion (p : Market C) (a : Chain C) (k : Nat)
    (intersection : C.n + C.f + 1 ≤ 2 * C.q) (cert : certified p a k = true)
    (b : Batch) (ys : Ballot C) (binds : Binds p (a.batch k) b)
    (other : Finalized C p.verify k (p.digest b) ys)
    (corrupt : Fin C.n → Bool) (hc : (seats C corrupt).length ≤ C.f)
    (honest : ∀ w : SelfProvingEquivocationWitness C,
      w.check p.verify k (p.digest (a.batch k)) (p.digest b) = true → corrupt w.seat = true) :
    a.batch k = b :=
  binds (finalized_unique C p.verify k _ _ _ _ intersection (certified_spec p a k cert).1
    other corrupt hc honest)

/-- The head can be executed by any proposer collecting responsive shares.
The first conjunct attributes conflicting finality even without an honest
single-vote assumption. The ledger's reservations account for each position,
including full refunds. An arbitrary number of inclusions may already follow
the head. The next inclusion does not depend on successful collection. -/
theorem postFinality_immutable_inclusion_and_zero_order_loss
    (law : OpeningLaw p) (a : Chain C) (u : Issuer C) (signs : Issuance p u)
    (intersection : C.n + C.f + 1 ≤ 2 * C.q) (s : Pipeline)
    (pending : s.clearCursor < s.finalized) (cert : certified p a s.clearCursor = true)
    (slow corrupt : Fin C.n → Bool) (hs : (seats C slow).length ≤ C.f)
    (hc : (seats C corrupt).length ≤ C.f) (other : Packets C) :
    let k := s.clearCursor
    let xs := responses p a u s k slow corrupt other
    let orders := law.book a k
    let next := s.clear orders
    let rs := (settleBatch s.pool orders).2
    (∀ b ys, Binds p (a.batch k) b → Finalized C p.verify k (p.digest b) ys →
      a.batch k ≠ b → EquivocationEvidence C p.verify k (p.digest (a.batch k)) (p.digest b)) ∧
    C.n - C.f ≤ (seats C fun i => !slow i).length ∧
    C.t ≤ (checked p k (a.batch k) xs).length ∧
    clearHead p a s xs = some (next, rs) ∧ next.clearCursor = k+1 ∧
    rs.map Outcome.source = orders ∧ rs.length = (a.batch k).length ∧
    (∀ x ∈ a.batch k, law.reserved x.spend.nullifierHash =
      some ((law.decode k x).order.isBuy, (law.decode k x).escrow)) ∧
    (∀ r ∈ rs, r.SettledAt s.pool.price) ∧ Conserved s.pool next.pool rs ∧
    (∀ i, retained next (u.key i) k = none ∧
      ∀ j, k < j → retained next (u.key i) j = some (u.key i j)) ∧
    (certified p a s.finalized = true → includeNext p a s = some s.finalize) := by
  intro k xs orders next rs
  have ready := responsive_enough a u signs s k (by exact decide_eq_true (And.intro (Nat.le_refl k) pending))
    cert slow corrupt hs hc other
  have ok := certified_spec p a k cert
  have noLoss := settleBatch_no_loss s.pool orders
  refine ⟨?_, (responsive_threshold C slow corrupt hs hc).1, ready.2,
    clearHead_spec law a s xs pending ready, rfl, noLoss.1, ?_, ?_, noLoss.2,
    settleBatch_conserved s.pool orders, ?_, inclusion_without_shares p a s⟩
  · intro b ys binds otherCert ne
    exact conflicting_finality C p.verify k _ _ _ _ intersection ok.1 otherCert (fun e => ne (binds e))
  · have len := congrArg List.length noLoss.1
    simpa only [rs, orders, OpeningLaw.book, List.length_map] using len
  · exact fun x hx => law.funded k x (ok.2.2.1 x hx).2
  · intro i
    exact ⟨(key_lifetime s (u.key i) orders k).2.1,
      fun j => (key_lifetime s (u.key i) orders j).2.2.1⟩

/-- Runs expose only the validator's two public entry points. In particular
a proposer cannot pick an alternative plaintext book. -/
inductive ValidRun (p : Market C) (a : Chain C) (genesis : Pool) : Pipeline → Prop where
  | start : ValidRun p a genesis (Pipeline.start genesis)
  | includeBlock {s t} (prev : ValidRun p a genesis s) (ok : includeNext p a s = some t) :
      ValidRun p a genesis t
  | settle {s t xs rs} (prev : ValidRun p a genesis s)
      (ok : clearHead p a s xs = some (t,rs)) : ValidRun p a genesis t

/-- Delivery forgets time but retains the exact threshold check. -/
def Delivered (p : Market C) (a : Chain C) (k : Nat) : Prop :=
  ∃ xs, Enough p a k xs

theorem ValidRun.path {a : Chain C} {genesis : Pool} {s : Pipeline}
    (run : ValidRun p a genesis s) (law : OpeningLaw p) :
    ∃ rs, FifoPath (law.book a) (Delivered p a) (Pipeline.start genesis) s rs := by
  induction run with
  | start => exact ⟨[], .stay⟩
  | includeBlock _ ok ih =>
    obtain ⟨rs, path⟩ := ih
    unfold includeNext at ok
    split at ok
    · cases ok; exact ⟨rs, .finalize path⟩
    · cases ok
  | @settle s t xs rs _ ok ih =>
    obtain ⟨prev, path⟩ := ih
    obtain ⟨pending, enough, eq⟩ := clearHead_accepted law _ _ _ _ _ ok
    have same : t = s.clear (law.book a s.clearCursor) := congrArg Prod.fst eq
    rw [same]
    exact ⟨_, .clear path pending ⟨xs, enough⟩⟩

theorem ValidRun.reachable {a : Chain C} {genesis : Pool} {s : Pipeline}
    (run : ValidRun p a genesis s) (law : OpeningLaw p) :
    Reachable genesis (law.book a) s := by
  obtain ⟨_, path⟩ := run.path law
  exact (path.account .start).1

/-- Independent proposers, packet sets, vote bytes, inclusion frontiers and
post-disclosure suffixes. The only shared chain data are the funded encrypted
batches through the cursor. The complete ordered outcomes and final reserves
agree with immediate settlement on the logical prefix. -/
theorem fifoCausalCursor_pricing_invariant (law : OpeningLaw p) (genesis : Pool)
    (a b : Chain C) (s t s' t' : Pipeline) (k : Nat) (xs ys : Packets C)
    (rs rt : List Outcome) (hs : ValidRun p a genesis s) (ht : ValidRun p b genesis t)
    (cs : s.clearCursor = k) (ct : t.clearCursor = k)
    (same : ∀ i, i ≤ k → a.batch i = b.batch i)
    (left : clearHead p a s xs = some (s', rs)) (right : clearHead p b t ys = some (t', rt)) :
    (s'.pool, rs) = settleBatch (logical genesis (law.book a) k) (law.book a k) ∧
    (s'.pool, rs) = (t'.pool, rt) := by
  have leftEq : (s'.pool, rs) = settleBatch s.pool (law.book a s.clearCursor) :=
    congrArg (fun z : Pipeline × List Outcome => (z.1.pool, z.2))
      (clearHead_accepted law a s s' xs rs left).2.2
  have rightEq : (t'.pool, rt) = settleBatch t.pool (law.book b t.clearCursor) :=
    congrArg (fun z : Pipeline × List Outcome => (z.1.pool, z.2))
      (clearHead_accepted law b t t' ys rt right).2.2
  rw [leftEq, rightEq, cs, ct]
  refine ⟨by rw [(hs.reachable law).pool_eq, cs], ?_⟩
  apply fifo_pricing genesis _ _ _ _ k (hs.reachable law) (ht.reachable law) cs ct
  intro i hi
  rw [OpeningLaw.book, OpeningLaw.book, same i hi]

/-! ## From checked openings to the skew bridge -/

open Aurora.Meta.SkewTower

/-- Conversely, each concrete path of the bridge can be implemented with
checked inclusions and packets from the given certified chain. -/
theorem FifoPath.validate (law : OpeningLaw p) (a : Chain C)
    (cert : ∀ k, certified p a k = true) {genesis : Pool} {x y : Pipeline}
    {rs : List (List Outcome)} (path : FifoPath (law.book a) (Delivered p a) x y rs)
    (initial : ValidRun p a genesis x) : ValidRun p a genesis y := by
  induction path with
  | stay => exact initial
  | @finalize s _ _ ih =>
    exact .includeBlock ih (inclusion_without_shares p a s (cert _))
  | @clear s _ _ pending delivered ih =>
    obtain ⟨xs, ready⟩ := delivered
    exact .settle ih (clearHead_spec law a s xs pending ready)

/-- Every qualifying head has a checked packet set. All other seats may
withhold. This statement concerns availability, independently of scheduling. -/
theorem delivery_of_responsive (law : OpeningLaw p) (genesis : Pool) (a : Chain C) (u : Issuer C) (signs : Issuance p u)
    (cert : ∀ k, certified p a k = true)
    (slow corrupt : Nat → Fin C.n → Bool) (hs : ∀ k, (seats C (slow k)).length ≤ C.f)
    (hc : ∀ k, (seats C (corrupt k)).length ≤ C.f) :
    ∀ k, Delivered p a k := by
  intro k
  let s := (drained genesis (law.book a) k).val.finalize
  exact ⟨_, responsive_enough a u signs s k
    (decide_eq_true ⟨Nat.le_refl k, Nat.lt_succ_self k⟩) (cert k) (slow k) (corrupt k) (hs k) (hc k) (fun _ => none)⟩

/-- The concrete transitions require delivered packets. Observation finishes
the pending prefix without more admissions. Realization accepts every
immediate request with identity slack. -/
@[expose] def chainSealedSkew (law : OpeningLaw p) (genesis : Pool) (a : Chain C) :
    SkewImpl (immediateCat genesis (law.book a))
      (pipelineCat genesis (law.book a) (Delivered p a)) :=
  fifoSkew genesis (law.book a) (Delivered p a)

@[expose] def chainSealedTrips (law : OpeningLaw p) (genesis : Pool) (a : Chain C)
    (u : Issuer C) (signs : Issuance p u) (cert : ∀ k, certified p a k = true)
    (slow corrupt : Nat → Fin C.n → Bool) (hs : ∀ k, (seats C (slow k)).length ≤ C.f)
    (hc : ∀ k, (seats C (corrupt k)).length ≤ C.f) :
    (chainSealedSkew law genesis a).Observability
      (clearOnly genesis (law.book a) (Delivered p a)) ×
    (chainSealedSkew law genesis a).Realizability (noSlack (immediateCat genesis (law.book a))) :=
  let supply := delivery_of_responsive law genesis a u signs cert slow corrupt hs hc
  (fifoObservable genesis (law.book a) _ supply, fifoRealizable genesis (law.book a) _ supply)

/-! ## Nonblocking production and eventual service -/

/-- At each height the proposer tries the oldest batch, then includes the
next certified block. Failed collection changes neither reserves nor cursor.
The stream of certified blocks is an input to this schedule. -/
@[expose] def produce (p : Market C) (a : Chain C) (s : Pipeline) (xs : Packets C) :
    Pipeline × List Outcome :=
  let result := (clearHead p a s xs).getD (s, [])
  (result.1.finalize, result.2)

@[expose] def pipelineRun (p : Market C) (a : Chain C) (genesis : Pool)
    (supply : Pipeline → Packets C) : Nat → Pipeline
  | 0 => Pipeline.start genesis
  | h+1 =>
    let s := pipelineRun p a genesis supply h
    (produce p a s (supply s)).1

theorem produce_progress (law : OpeningLaw p) (a : Chain C) (s : Pipeline) (xs : Packets C)
    {genesis : Pool} (run : ValidRun p a genesis s) (cert : certified p a s.finalized = true) :
    let t := (produce p a s xs).1
    ValidRun p a genesis t ∧ t.finalized = s.finalized + 1 ∧
    (t.clearCursor = s.clearCursor ∨ t.clearCursor = s.clearCursor + 1) := by
  unfold produce
  cases ok : clearHead p a s xs with
  | none => exact ⟨.includeBlock run (inclusion_without_shares p a s cert), rfl, .inl rfl⟩
  | some pair =>
    obtain ⟨t, rs⟩ := pair
    have eq : t = s.clear (law.book a s.clearCursor) :=
      congrArg Prod.fst (clearHead_accepted law a s t xs rs ok).2.2
    subst t
    exact ⟨.includeBlock (.settle run ok) (inclusion_without_shares p a _ cert), rfl, .inr rfl⟩

theorem zero_block_stall (law : OpeningLaw p) (a : Chain C) (genesis : Pool)
    (cert : ∀ k, certified p a k = true) (supply : Pipeline → Packets C) (h : Nat) :
    let s := pipelineRun p a genesis supply h
    ValidRun p a genesis s ∧ s.finalized = h := by
  induction h with
  | zero => exact ⟨.start, rfl⟩
  | succ h ih =>
    have step := produce_progress law a _ (supply (pipelineRun p a genesis supply h)) ih.1 (cert _)
    exact ⟨step.1, step.2.1.trans (congrArg Nat.succ ih.2)⟩

/-- Delivery may take a different, unbounded finite time for every height.
Only a still-pending head needs to be served. -/
def EventualCollection (p : Market C) (a : Chain C) (supply : Pipeline → Packets C) : Prop :=
  ∀ k, ∃ h, ∀ s : Pipeline, s.clearCursor = k → k < s.finalized → h ≤ s.finalized →
    Enough p a k (supply s)

theorem eventualCollection_of_responsive (a : Chain C) (u : Issuer C) (signs : Issuance p u)
    (cert : ∀ k, certified p a k = true) (supply : Pipeline → Packets C)
    (arrives : ∀ k, ∃ h, ∀ s : Pipeline, s.clearCursor = k → k < s.finalized → h ≤ s.finalized →
      ∃ slow corrupt other, (seats C slow).length ≤ C.f ∧ (seats C corrupt).length ≤ C.f ∧
        supply s = responses p a u s k slow corrupt other) :
    EventualCollection p a supply := by
  intro k
  obtain ⟨h, arrive⟩ := arrives k
  refine ⟨h, fun s eq lt le => ?_⟩
  obtain ⟨slow, corrupt, other, hs, hc, sent⟩ := arrive s eq lt le
  rw [sent]
  exact responsive_enough a u signs s k (decide_eq_true ⟨Nat.le_of_eq eq, lt⟩)
    (cert k) slow corrupt hs hc other

/-- Starting at zero and moving by at most one, the cursor visits and
clears every height. The execution price is the logical prefix price. -/
theorem every_batch_served (law : OpeningLaw p) (a : Chain C) (genesis : Pool)
    (cert : ∀ k, certified p a k = true) (supply : Pipeline → Packets C)
    (arrives : EventualCollection p a supply) (k : Nat) :
    ∃ h, let s := pipelineRun p a genesis supply h
         k < h ∧ s.clearCursor = k ∧
         clearHead p a s (supply s) = some (s.execute (law.book a k)) ∧
         (pipelineRun p a genesis supply (h+1)).clearCursor = k+1 ∧
         (produce p a s (supply s)).2 =
           (settleBatch (logical genesis (law.book a) k) (law.book a k)).2 := by
  let run := pipelineRun p a genesis supply
  have valid (h : Nat) : ValidRun p a genesis (run h) ∧ (run h).finalized = h :=
    zero_block_stall law a genesis cert supply h
  have service (j h : Nat) (eq : (run h).clearCursor = j) :
      ∃ n, (run n).clearCursor = j ∧ Enough p a j (supply (run n)) ∧ j < n := by
    obtain ⟨d, ready⟩ := arrives j
    let n := max h (max d (j+1))
    have wait (m : Nat) (le : h ≤ m) :
        (run m).clearCursor = j ∨
        ∃ i, (run i).clearCursor = j ∧ Enough p a j (supply (run i)) ∧ j < i := by
      induction le with
      | refl => exact .inl eq
      | @step m _ ih =>
        rcases ih with atHead | done
        · cases ok : clearHead p a (run m) (supply (run m)) with
          | none =>
            left
            change (produce p a (run m) (supply (run m))).1.clearCursor = j
            rw [produce, ok]
            exact atHead
          | some pair =>
            obtain ⟨t, rs⟩ := pair
            obtain ⟨lt, enough, _⟩ := clearHead_accepted law _ _ _ _ _ ok
            rw [atHead, (valid m).2] at lt
            rw [atHead] at enough
            exact .inr ⟨m, atHead, enough, lt⟩
        · exact .inr done
    rcases wait n (Nat.le_max_left _ _) with atHead | done
    · have later : j < n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      exact ⟨n, atHead, ready (run n) atHead (by rw [(valid n).2]; exact later)
        (by rw [(valid n).2]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)), later⟩
    · exact done
  have visited (j : Nat) : ∃ h, (run h).clearCursor = j := by
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨h, eq⟩ := ih
      obtain ⟨n, cur, enough, lt⟩ := service j h eq
      rw [← cur] at enough
      have ok := clearHead_spec law a (run n) _ (by rw [cur, (valid n).2]; exact lt) enough
      refine ⟨n+1, ?_⟩
      change (produce p a (run n) (supply (run n))).1.clearCursor = j+1
      rw [produce, ok]
      exact congrArg Nat.succ cur
  obtain ⟨h, eq⟩ := visited k
  obtain ⟨n, cur, enough, lt⟩ := service k h eq
  rw [← cur] at enough
  have ok := clearHead_spec law a (run n) _ (by rw [cur, (valid n).2]; exact lt) enough
  rw [cur] at ok
  refine ⟨n, lt, cur, ok, ?_, ?_⟩
  · change (produce p a (run n) (supply (run n))).1.clearCursor = k+1
    rw [produce, ok]
    exact congrArg Nat.succ cur
  · change (produce p a (run n) (supply (run n))).2 = _
    rw [produce, ok]
    change (settleBatch (run n).pool (law.book a k)).2 = _
    rw [((valid n).1.reachable law).pool_eq, cur]

/-! ## Checked two-of-four settlement

An allowlist models a ledger with one funded spend followed by empty
blocks. This is a functional instance of the opening and scheduling laws.
The signature tags stand for authenticated inputs in this finite trace.
The privacy experiment above has its own explicitly specified public view.
-/

namespace TwoPriceSeal

/-- Fix one realization of the private setup, together with its signed
messages. The first byte of each packet is the authentication tag. -/
structure Ledger where
  limitBit : Bool
  coins : Fin 8
  receipt : ZkSpendReceipt
  collectTo : CollectionAddress
  digest : Batch → Hash256
  vote : Fin 4 → Nat → Hash256 → Bytes
  tag : Fin 4 → Nat → Hash256 → UInt8

namespace Ledger

variable (l : Ledger)

@[expose] def entry : Admission :=
  let c := ((draw l.limitBit).sample l.coins).1
  ⟨⟨⟨0,l.receipt.vkDigest,l.receipt.nullifierHash⟩, if c then [1] else [0]⟩, l.receipt, l.collectTo, [2]⟩

@[expose] def blocks : Nat → Batch
  | 0 => [l.entry]
  | _+1 => []

@[expose] def chain : Chain committee where
  batch := l.blocks
  votes k i := if decide (i.val = 2) then none else some (l.vote i k (l.digest (l.blocks k)))

@[expose] def issuer : Issuer committee where
  key i _ := List.replicate (((draw l.limitBit).sample l.coins).2.2 i) 0
  signShare i k d key := l.tag i k d :: key

@[expose] def market : Market committee where
  digest := l.digest
  verify i h sig := h == voteHeader i h.seq (l.digest (l.blocks h.seq)) &&
    decide (sig = l.vote i h.seq h.stateDigest)
  verifySpend k x := decide (k = 0 ∧ x = l.entry)
  verifyShare i k d pkt := decide (pkt = l.tag i k d :: l.issuer.key i k)
  combine _ _ vs x := match vs with
    | (_,a) :: (_,b) :: _ =>
        some (order (xor (decide (x.envelope.ciphertext = [1])) (a.tail.length != b.tail.length)))
    | _ => none

theorem issuance : Issuance l.market l.issuer := by
  intro i k d
  exact decide_eq_true rfl

@[expose] def opening : OpeningLaw l.market where
  decode _ _ := order l.limitBit
  reserved id := if id = l.receipt.nullifierHash then some (true, 2) else none
  funded := by
    intro k x ok
    have hx : k = 0 ∧ x = l.entry := of_decide_eq_true ok
    rw [hx.2]
    exact ite_eq_left rfl
  reconstruct := by
    intro k b vs unique many valid x _ ok
    have hx : k = 0 ∧ x = l.entry := of_decide_eq_true ok
    rw [hx.2]
    change 2 ≤ vs.length at many
    match vs with
    | [] | [_] => simp at many
    | (i,a) :: (j,c) :: tail =>
      have neq : i ≠ j := by
        have head := (List.nodup_cons.mp unique).1
        intro eq
        exact head (List.mem_cons.mpr (.inl eq))
      have ha : a = l.tag i k (l.digest b) :: l.issuer.key i k :=
        of_decide_eq_true (valid (i,a) List.mem_cons_self)
      have hc : c = l.tag j k (l.digest b) :: l.issuer.key j k :=
        of_decide_eq_true (valid (j,c) (List.mem_cons_of_mem _ List.mem_cons_self))
      have cipher : (decide (l.entry.envelope.ciphertext = [1])) =
          ((draw l.limitBit).sample l.coins).1 := by
        unfold entry
        dsimp only
        cases ((draw l.limitBit).sample l.coins).1 <;> rfl
      change some (order (xor (decide (l.entry.envelope.ciphertext = [1]))
        (a.tail.length != c.tail.length))) = _
      rw [ha, hc, cipher]
      simp only [issuer, List.tail_cons, List.length_replicate]
      exact congrArg some (two_distinct_open l.limitBit l.coins i j neq)

theorem certificates (k : Nat) : certified l.market l.chain k = true := by
  have ok : admissible l.market l.chain k = true := by
    cases k with
    | zero =>
      have spend : l.market.verifySpend 0 l.entry = true := decide_eq_true ⟨rfl,rfl⟩
      have epoch : l.entry.envelope.label.epoch = 0 := rfl
      simp [admissible, Chain.locks, chain, blocks, spend, epoch]
    | succ k => simp [admissible, Chain.locks, chain, blocks]
  have votes : voters l.market l.chain k = fun i => !(decide (i.val = 2)) := by
    funext i
    simp only [voters, authenticated, chain, market, voteHeader]
    cases decide (i.val = 2) <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Option.isSome_some, Option.isSome_none, Option.getD_some,
      Bool.false_and, Bool.true_and, beq_self_eq_true, decide_true]
  rw [certified, ok, votes]
  rfl

/-- Seat two is offline. Seat three signs for finality but withholds its
opening. The two remaining seats deliver after an arbitrary per-batch delay. -/
@[expose] def supply (delay : Nat → Nat) (s : Pipeline) : Packets committee :=
  if delay s.clearCursor ≤ s.finalized then
    responses l.market l.chain l.issuer s s.clearCursor (fun i => decide (i.val = 2))
      (fun i => decide (i.val = 3)) (fun _ => none)
  else fun _ => none

theorem collection (delay : Nat → Nat) : EventualCollection l.market l.chain (l.supply delay) := by
  apply eventualCollection_of_responsive l.chain l.issuer l.issuance l.certificates
  intro k
  refine ⟨delay k, fun s eq _ le => ?_⟩
  refine ⟨fun i => decide (i.val = 2), fun i => decide (i.val = 3), fun _ => none, ?_, ?_, ?_⟩
  · change 1 ≤ 1; exact Nat.le_refl _
  · change 1 ≤ 1; exact Nat.le_refl _
  · rw [supply, eq, ite_eq_left le]

theorem delayed_settlement (delay : Nat → Nat) :
    ∃ h, let s := pipelineRun l.market l.chain ⟨10,20⟩ (l.supply delay) h
         0 < h ∧ s.clearCursor = 0 ∧
         (produce l.market l.chain s (l.supply delay s)).2 =
           (settleBatch ⟨10,20⟩ [order l.limitBit]).2 := by
  obtain ⟨h, later, cursor, _, _, result⟩ := every_batch_served l.opening l.chain ⟨10,20⟩
    l.certificates _ (l.collection delay) 0
  exact ⟨h, later, cursor, result⟩

end Ledger

end TwoPriceSeal

/-! ## Welding finalized sealed FIFO batches into `settleSignedMarket`

A finalized sealed batch at `pipeline.clearCursor` is opened at threshold `t = f + 1`, priced
strictly in FIFO causal order against `pipeline.pool`, and atomically settled through
`Aurora.Protocol.Markets.settleSignedMarket` against the chain's post-lock `lockedAfter`.
If either the FIFO threshold opening or signed-market settlement / post-lock authentication
fails, `clearCursor`, `pool`, `SignedBook`, and `NullifierLedger` remain unchanged.
-/

section SignedMarketWeld

open Aurora.Protocol.Markets
open Aurora.Protocol.Markets.MarketRows
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)
open Aurora.Prelude (Hash256 defaultCompress256)

/-- Total locked input escrow across a list of opened funded orders. -/
@[expose] def batchEscrow (orders : List FundedOrder) : Nat :=
  (orders.map FundedOrder.escrow).sum

/-- Total input asset debited across a list of FIFO settlement outcomes. -/
@[expose] def batchDebit (rs : List Outcome) : Nat :=
  (rs.map Outcome.debit).sum

/-- Total input asset refunded across a list of FIFO settlement outcomes. -/
@[expose] def batchRefund (rs : List Outcome) : Nat :=
  (rs.map Outcome.refund).sum

theorem batchDebit_add_refund (p : Nat) (rs : List Outcome)
    (hSettled : ∀ r ∈ rs, r.SettledAt p) :
    batchDebit rs + batchRefund rs = batchEscrow (rs.map Outcome.source) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hSettled r List.mem_cons_self
    have hTail := ih (fun x hx => hSettled x (List.mem_cons_of_mem _ hx))
    simp only [batchDebit, batchRefund, batchEscrow, List.map_cons, List.sum_cons] at hTail ⊢
    have hEq := hr.2.1
    omega

/-- Joint custody-ordering and signed-market settlement state. -/
structure SealedFifoMarketState where
  pipeline : Pipeline
  book : SignedBook
  ledger : NullifierLedger

/-- Deterministic market valuation mapping the current `SignedBook`, pre-batch FIFO `Pool`,
and FIFO-settled `Outcome`s to the `MarketTerms`, `MarketProposal`, R1CS carry witness,
and companion `Pool5JoinSplitTx`. -/
structure FifoMarketValuation (m r n : Nat) where
  terms : SignedBook → Pool → List Outcome → MarketTerms m r n
  proposal : SignedBook → Pool → List Outcome → MarketProposal m r n
  witness : SignedBook → Pool → List Outcome → Array GF192Word
  tx : SignedBook → Pool → List Outcome → Pool5JoinSplitTx

/-- Atomically open and FIFO-price the finalized batch at `st.pipeline.clearCursor`, bind its
settled outcomes to the signed market valuation, and settle through `settleSignedMarket`
against the chain's `lockedAfter` post-lock. -/
@[expose] def settleSealedFifoMarketBatch {C : Committee} {m r n : Nat}
    (mkt : Market C) (chain : Chain C) (val : FifoMarketValuation m r n)
    (st : SealedFifoMarketState) (xs : Packets C)
    (lockedAfter : Nat) (auth : DebitAuthority) :
    Option (SealedFifoMarketState × List Outcome) :=
  match clearHead mkt chain st.pipeline xs with
  | none => none
  | some (nextPipe, rs) =>
    let p := val.terms st.book st.pipeline.pool rs
    let v := val.proposal st.book st.pipeline.pool rs
    let w := val.witness st.book st.pipeline.pool rs
    let tx := val.tx st.book st.pipeline.pool rs
    if decide (p.current = st.book) &&
       decide (batchDebit rs ≤ v.escrow) &&
       decide (batchEscrow (rs.map Outcome.source) ≤ p.totalLocked) then
      match settleSignedMarket p v w st.ledger lockedAfter auth tx with
      | none => none
      | some (nextBook, nextLedger) =>
        some (⟨nextPipe, nextBook, nextLedger⟩, rs)
    else none

/-- Atomic state-transition wrapper: advances `clearCursor`, `pool`, `book`, and `ledger`
together on acceptance, or leaves the entire state unchanged on refusal. -/
@[expose] def trySettleSealedFifoMarketBatch {C : Committee} {m r n : Nat}
    (mkt : Market C) (chain : Chain C) (val : FifoMarketValuation m r n)
    (st : SealedFifoMarketState) (xs : Packets C)
    (lockedAfter : Nat) (auth : DebitAuthority) :
    SealedFifoMarketState × List Outcome :=
  (settleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth).getD (st, [])

private theorem clearHead_cursor_succ {C : Committee} (mkt : Market C) (chain : Chain C)
    (s t : Pipeline) (xs : Packets C) (rs : List Outcome)
    (ok : clearHead mkt chain s xs = some (t, rs)) :
    t.clearCursor = s.clearCursor + 1 ∧ t.finalized = s.finalized := by
  unfold clearHead at ok
  split at ok
  · cases hOpen : openBatch mkt chain s.clearCursor xs with
    | none => rw [hOpen] at ok; cases ok
    | some orders =>
      rw [hOpen] at ok
      simp only [Option.map_some, Option.some.injEq] at ok
      have hPipe := congrArg Prod.fst ok
      subst hPipe
      exact ⟨rfl, rfl⟩
  · cases ok

/-- Atomic refusal and exact cursor-advance equivalence:
- If `settleSealedFifoMarketBatch` refuses, `trySettleSealedFifoMarketBatch` preserves
  `pipeline`, `book`, and `ledger` identically.
- `clearCursor` advances by one if and only if both the FIFO finalized-batch opening AND
  the signed-market / post-lock settlement succeed. -/
theorem trySettleSealedFifoMarketBatch_atomic {C : Committee} {m r n : Nat}
    (mkt : Market C) (chain : Chain C) (val : FifoMarketValuation m r n)
    (st : SealedFifoMarketState) (xs : Packets C)
    (lockedAfter : Nat) (auth : DebitAuthority) :
    (settleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth = none →
      trySettleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth = (st, [])) ∧
    ((trySettleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth).1.pipeline.clearCursor =
        st.pipeline.clearCursor + 1 ↔
      (settleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth).isSome) := by
  constructor
  · intro hNone
    unfold trySettleSealedFifoMarketBatch
    rw [hNone]
    rfl
  · cases hRes : settleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth with
    | none =>
      unfold trySettleSealedFifoMarketBatch
      rw [hRes]
      simp only [Option.getD_none, Option.isSome_none, Bool.false_eq_true, iff_false]
      omega
    | some pair =>
      obtain ⟨st', rs⟩ := pair
      unfold trySettleSealedFifoMarketBatch
      rw [hRes]
      simp only [Option.getD_some, Option.isSome_some, iff_true]
      unfold settleSealedFifoMarketBatch at hRes
      cases hClear : clearHead mkt chain st.pipeline xs with
      | none => rw [hClear] at hRes; cases hRes
      | some cPair =>
        obtain ⟨nextPipe, rs'⟩ := cPair
        rw [hClear] at hRes
        dsimp only at hRes
        split at hRes
        · cases hSettle : settleSignedMarket (val.terms st.book st.pipeline.pool rs')
              (val.proposal st.book st.pipeline.pool rs')
              (val.witness st.book st.pipeline.pool rs')
              st.ledger lockedAfter auth (val.tx st.book st.pipeline.pool rs') with
          | none => rw [hSettle] at hRes; cases hRes
          | some mPair =>
            rw [hSettle] at hRes
            cases hRes
            exact (clearHead_cursor_succ mkt chain st.pipeline nextPipe xs rs hClear).1
        · cases hRes

/-- Joint soundness of `settleSealedFifoMarketBatch`: every accepted finalized sealed batch
simultaneously guarantees:
1. Strict FIFO causal cursor advance, order conservation, and pricing invariance across
   independent chains/schedules (`fifoCausalCursor_pricing_invariant`);
2. Chain post-lock binding `st'.book.home.lockedCollateral = lockedAfter` and
   `lockedAfter + v.escrow ≤ p.totalLocked`, FIFO debit/escrow coverage, polytope clearing
   solvency, and B-spline hull no-arbitrage;
3. Net-zero signed `OwingPort` conservation (`signedBatch_conserves_net_zero_and_backing`)
   and exact `Pool5` JoinSplit / ordinary balance leg accounting (`applySignedBatch_public_legs`). -/
theorem settleSealedFifoMarketBatch_sound {C : Committee} {m r n : Nat}
    {mkt : Market C} (law : OpeningLaw mkt) (genesis : Pool)
    (chain : Chain C) (val : FifoMarketValuation m r n)
    (st st' : SealedFifoMarketState) (xs : Packets C)
    (lockedAfter : Nat) (auth : DebitAuthority) (rs : List Outcome)
    (hRun : ValidRun mkt chain genesis st.pipeline)
    (ok : settleSealedFifoMarketBatch mkt chain val st xs lockedAfter auth = some (st', rs)) :
    let k := st.pipeline.clearCursor
    let p := val.terms st.book st.pipeline.pool rs
    let v := val.proposal st.book st.pipeline.pool rs
    let tx := val.tx st.book st.pipeline.pool rs
    let d := marketDelta p v
    -- 1. Strict FIFO causal cursor advance & pricing invariance
    (k < st.pipeline.finalized ∧
      Enough mkt chain k xs ∧
      ValidRun mkt chain genesis st'.pipeline ∧
      st'.pipeline.clearCursor = k + 1 ∧
      st'.pipeline.finalized = st.pipeline.finalized ∧
      (st'.pipeline.pool, rs) = settleBatch (logical genesis (law.book chain) k) (law.book chain k) ∧
      rs.map Outcome.source = law.book chain k ∧
      Conserved st.pipeline.pool st'.pipeline.pool rs ∧
      (∀ (chain₂ : Chain C) (s₂ s₂' : Pipeline) (ys : Packets C) (rs₂ : List Outcome),
        ValidRun mkt chain₂ genesis s₂ → s₂.clearCursor = k →
        (∀ i, i ≤ k → chain.batch i = chain₂.batch i) →
        clearHead mkt chain₂ s₂ ys = some (s₂', rs₂) →
        (st'.pipeline.pool, rs) = (s₂'.pool, rs₂))) ∧
    -- 2. Chain post-lock binding, FIFO-escrow coverage, polytope & spline hull solvency
    (p.current = st.book ∧
      st'.book = v.after ∧
      st'.book.home.lockedCollateral = lockedAfter ∧
      lockedAfter + v.escrow ≤ p.totalLocked ∧
      batchDebit rs ≤ v.escrow ∧
      batchEscrow (law.book chain k) ≤ p.totalLocked ∧
      (∀ y, ValidPolyOutcome p.book y → polyPayout p.book v.clearing y ≤ (v.escrow : Int)) ∧
      (∀ position, (∀ x, x ≤ p.denominator → 0 ≤ splinePayoff (marketHull p v) position x) →
        0 ≤ splineCost (marketHull p v) position)) ∧
    -- 3. Net-zero signed OwingPort conservation & exact Pool5 JoinSplit / ordinary legs
    (st'.book.signedNet = 0 ∧
      st'.book.freeze.checkFrozen p.current.home.right = true ∧
      st'.book.home.owing * d.asset.unitCollateralCap.toNat ≤ st'.book.home.lockedCollateral ∧
      st'.book.home.owing = st'.book.bearerTotal ∧
      d.issuerDelta + ((st'.book.bearerTotal : Int) - st.book.bearerTotal) = 0 ∧
      st'.book.bearerTotal = st'.book.ordinaryTotal + st'.book.shieldedTotal ∧
      st.book.bearerTotal = st.book.ordinaryTotal + st.book.shieldedTotal ∧
      st'.book.shieldedTotal + listSumNat tx.inValues = st.book.shieldedTotal + listSumNat tx.outValues ∧
      st'.book.shieldedTotal + tx.publicWithdraw + tx.relayerFee =
        st.book.shieldedTotal + tx.publicDeposit ∧
      (st'.book.ordinaryTotal : Int) + tx.publicDeposit + d.issuerDelta =
        (st.book.ordinaryTotal : Int) + tx.publicWithdraw + tx.relayerFee ∧
      applyPool5JoinSplit st.ledger tx = some st'.ledger) := by
  intro k p v tx d
  unfold settleSealedFifoMarketBatch at ok
  cases hClear : clearHead mkt chain st.pipeline xs with
  | none => rw [hClear] at ok; cases ok
  | some cPair =>
    obtain ⟨nextPipe, rs'⟩ := cPair
    rw [hClear] at ok
    dsimp only at ok
    split at ok
    · rename_i hGate
      cases hSettle : settleSignedMarket (val.terms st.book st.pipeline.pool rs')
          (val.proposal st.book st.pipeline.pool rs')
          (val.witness st.book st.pipeline.pool rs')
          st.ledger lockedAfter auth (val.tx st.book st.pipeline.pool rs') with
      | none => rw [hSettle] at ok; cases ok
      | some mPair =>
        obtain ⟨nextBook, nextLedger⟩ := mPair
        rw [hSettle] at ok
        cases ok
        -- Now rs' = rs, st' = ⟨nextPipe, nextBook, nextLedger⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hGate
        obtain ⟨⟨hCurBook, hDebitEscrow⟩, hEscrowLock⟩ := hGate
        obtain ⟨hPend, hEnough, hExec⟩ :=
          clearHead_accepted law chain st.pipeline nextPipe xs rs hClear
        have hCursor := clearHead_cursor_succ mkt chain st.pipeline nextPipe xs rs hClear
        have hFifoSelf := fifoCausalCursor_pricing_invariant law genesis chain chain
          st.pipeline st.pipeline nextPipe nextPipe k xs xs rs rs
          hRun hRun rfl rfl (fun _ _ => rfl) hClear hClear
        have hPoolEq : (nextPipe.pool, rs) = settleBatch st.pipeline.pool (law.book chain k) :=
          congrArg (fun q : Pipeline × List Outcome => (q.1.pool, q.2)) hExec
        have hNoLoss := settleBatch_no_loss st.pipeline.pool (law.book chain k)
        have hCons := settleBatch_conserved st.pipeline.pool (law.book chain k)
        have hSrcEq : rs.map Outcome.source = law.book chain k := by
          have hRsEq : rs = (settleBatch st.pipeline.pool (law.book chain k)).2 :=
            congrArg Prod.snd hPoolEq
          rw [hRsEq]
          exact hNoLoss.1
        have hConsNow : Conserved st.pipeline.pool nextPipe.pool rs := by
          have hP : nextPipe.pool = (settleBatch st.pipeline.pool (law.book chain k)).1 :=
            congrArg Prod.fst hPoolEq
          have hR : rs = (settleBatch st.pipeline.pool (law.book chain k)).2 :=
            congrArg Prod.snd hPoolEq
          rw [hP, hR]
          exact hCons
        have hPeer :
            ∀ (chain₂ : Chain C) (s₂ s₂' : Pipeline) (ys : Packets C) (rs₂ : List Outcome),
              ValidRun mkt chain₂ genesis s₂ → s₂.clearCursor = k →
              (∀ i, i ≤ k → chain.batch i = chain₂.batch i) →
              clearHead mkt chain₂ s₂ ys = some (s₂', rs₂) →
              (nextPipe.pool, rs) = (s₂'.pool, rs₂) := fun chain₂ s₂ s₂' ys rs₂ hRun₂ hCur₂ hSame hClear₂ =>
          (fifoCausalCursor_pricing_invariant law genesis chain chain₂
            st.pipeline s₂ nextPipe s₂' k xs ys rs rs₂
            hRun hRun₂ rfl hCur₂ hSame hClear hClear₂).2
        -- Market settlement guarantees
        obtain ⟨hBookEq, hSignedNet, hFrozen, hLockEq, hLockTotal, hPoly, hPool5⟩ :=
          settleSignedMarket_backed p v (val.witness st.book st.pipeline.pool rs)
            st.ledger nextLedger lockedAfter auth tx nextBook hSettle
        have hSatAndApply :
            (compileSignedMarketStepCircuit p v).Satisfied (marketPublicInputs p v)
              (val.witness st.book st.pipeline.pool rs) ∧
            applySignedBatch p.current st.ledger lockedAfter auth d tx =
              some (nextBook, nextLedger) := by
          unfold settleSignedMarket at hSettle
          split at hSettle
          · rename_i hSat
            exact ⟨hSat, hSettle⟩
          · cases hSettle
        obtain ⟨hSat, hApply⟩ := hSatAndApply
        have hSpline := (signedMarketCircuit_solvent p v _ hSat).2.2.2
        obtain ⟨_, _, hBatchOk, _⟩ :=
          applySignedBatch_authorized p.current nextBook st.ledger nextLedger lockedAfter auth d tx hApply
        obtain ⟨_, _, _, hBacked, hOwingEq, _, _, _, _, hDeltaZero⟩ :=
          signedBatch_conserves_net_zero_and_backing d hBatchOk
        obtain ⟨hSplitNext, hSplitCur, hShieldIO, hShieldPort, hOrdPort⟩ :=
          applySignedBatch_public_legs p.current nextBook st.ledger nextLedger lockedAfter auth d tx hApply
        -- Normalize d.before = st.book and d.after = nextBook
        have hBefore : d.before = st.book := hCurBook
        have hAfter : d.after = nextBook := hBookEq.symm
        rw [hCurBook] at hSplitCur hShieldIO hShieldPort hOrdPort
        rw [hAfter] at hBacked hOwingEq hDeltaZero
        rw [hBefore] at hDeltaZero
        rw [hSrcEq] at hEscrowLock
        refine ⟨⟨hPend, hEnough, .settle hRun hClear, hCursor.1, hCursor.2,
          hFifoSelf.1, hSrcEq, hConsNow, hPeer⟩,
          ⟨hCurBook, hBookEq, hLockEq, hLockTotal, hDebitEscrow, hEscrowLock, hPoly, hSpline⟩,
          ⟨hSignedNet, hFrozen, hBacked, hOwingEq, hDeltaZero,
            hSplitNext, hSplitCur, hShieldIO, hShieldPort, hOrdPort, hPool5⟩⟩
    · cases ok

/-! ## Non-vacuity witness and executable audit for the sealed FIFO → signed market weld -/

namespace SealedFifoMarketExample

@[expose] def sampleLedger : TwoPriceSeal.Ledger where
  limitBit := true
  coins := ⟨0, by decide⟩
  receipt := ⟨⟨10, 0, 0, 0⟩, ⟨11, 0, 0, 0⟩, ⟨12, 0, 0, 0⟩⟩
  collectTo := ⟨pool5Owner defaultCompress256 ⟨13, 0, 0, 0⟩, ⟨14, 0, 0, 0⟩⟩
  digest := fun b => ⟨UInt64.ofNat b.length, 0, 0, 0⟩
  vote := fun i k _ => [UInt8.ofNat i.val, UInt8.ofNat k]
  tag := fun i _ _ => UInt8.ofNat i.val

@[expose] def genesisPool : Pool := ⟨10, 20⟩

@[expose] def emptyNullifierLedger (root : Hash256) : NullifierLedger :=
  ⟨root, fun _ => false, 0, fun _ => none, 0⟩

/-- Ordinary-account market proposal and companion JoinSplit used by the kernel non-vacuity
proof (avoids Keccak evaluation in kernel reduction while exercising the exact R1CS circuit,
B-spline hull, polytope clearing, chain post-lock binding, and `Pool5` ledger transition). -/
@[expose] def ordinaryAfterBook : SignedBook :=
  let a := exampleTerms.current.home.right
  ⟨exampleProposal.after.home,
    [⟨.account ⟨4, 0, 0, 0⟩ a 3, 0⟩, ⟨.account ⟨4, 0, 0, 1⟩ a 7, 0⟩]⟩

@[expose] def ordinaryValuation : FifoMarketValuation 2 2 2 where
  terms := fun book _ _ => { exampleTerms with current := book }
  proposal := fun _ _ rs =>
    { exampleProposal with after := ordinaryAfterBook, escrow := batchDebit rs + 2 }
  witness := fun book _ rs =>
    marketPrivateWires { exampleTerms with current := book }
      { exampleProposal with after := ordinaryAfterBook, escrow := batchDebit rs + 2 }
  tx := fun book _ _ =>
    ⟨book.home.right.poolAsset, [], [], 0, 0, 0, jsRouteTag, jsBindTag, []⟩

@[expose] def issuerOnlyAuth : DebitAuthority :=
  fun who _ _ => who == exampleTerms.current.home.right.issuerAccount

/-- Kernel-verified end-to-end non-vacuity witness:
1. Sealed commit / finality (`includeNext`) produces a `ValidRun` pipeline at `finalized = 1, clearCursor = 0`;
2. `t = f + 1 = 2` responsive honest committee shares (`TwoPriceSeal.Ledger.supply`) open the
   sealed batch while seat 2 is offline and seat 3 withholds;
3. Wrong chain post-lock (`lockedAfter = 31`) and missing issuer authority are atomically refused
   with `clearCursor`, `book`, and `ledger` unchanged;
4. At the chain's true post-lock (`lockedAfter = 30`), `settleSealedFifoMarketBatch` succeeds,
   advancing `clearCursor` to `1`, settling the FIFO order against `⟨10, 20⟩ → ⟨9, 22⟩`, and
   jointly discharging every hypothesis of `settleSealedFifoMarketBatch_sound`. -/
theorem sealedFifoMarket_end_to_end_witness :
    let l := sampleLedger
    let s0 := Pipeline.start genesisPool
    let s1 : Pipeline := ⟨1, 0, genesisPool⟩
    let st1 : SealedFifoMarketState := ⟨s1, exampleTerms.current, emptyNullifierLedger pool5Empty⟩
    let xs := l.supply (fun _ => 0) s1
    let rsExpected : List Outcome := [⟨TwoPriceSeal.order true, 2, 1, 2, 0⟩]
    includeNext l.market l.chain s0 = some s1 ∧
    ValidRun l.market l.chain genesisPool s1 ∧
    settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 31 issuerOnlyAuth = none ∧
    trySettleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 31 issuerOnlyAuth = (st1, []) ∧
    settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 30 (fun _ _ _ => false) = none ∧
    ∃ st2,
      settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 30 issuerOnlyAuth =
        some (st2, rsExpected) ∧
      ValidRun l.market l.chain genesisPool st2.pipeline ∧
      st2.pipeline = ⟨1, 1, ⟨9, 22⟩⟩ ∧
      st2.book = ordinaryAfterBook ∧
      st2.book.signedNet = 0 ∧
      st2.book.home.lockedCollateral = 30 ∧
      30 + (ordinaryValuation.proposal st1.book st1.pipeline.pool rsExpected).escrow ≤
        (ordinaryValuation.terms st1.book st1.pipeline.pool rsExpected).totalLocked := by
  intro l s0 s1 st1 xs rsExpected
  have hInc : includeNext l.market l.chain s0 = some s1 :=
    inclusion_without_shares l.market l.chain s0 (l.certificates 0)
  have hRun1 : ValidRun l.market l.chain genesisPool s1 := .includeBlock .start hInc
  have hEnough : Enough l.market l.chain 0 xs := by
    have hSupp : xs = responses l.market l.chain l.issuer s1 0
        (fun i => decide (i.val = 2)) (fun i => decide (i.val = 3)) (fun _ => none) := by
      simp [xs, TwoPriceSeal.Ledger.supply, s1]
    rw [hSupp]
    exact responsive_enough l.chain l.issuer l.issuance s1 0 (by decide) (l.certificates 0)
      (fun i => decide (i.val = 2)) (fun i => decide (i.val = 3))
      (by change 1 ≤ 1; exact Nat.le_refl _) (by change 1 ≤ 1; exact Nat.le_refl _) (fun _ => none)
  have hExecEq : s1.execute (l.opening.book l.chain 0) = (⟨1, 1, ⟨9, 22⟩⟩, rsExpected) := by
    simp only [s1, genesisPool, rsExpected, l, sampleLedger, OpeningLaw.book,
      TwoPriceSeal.Ledger.opening, TwoPriceSeal.Ledger.chain, TwoPriceSeal.Ledger.blocks,
      TwoPriceSeal.order, Pipeline.execute, settleBatch, settleAt, settleOne, Pool.price,
      List.map_cons, List.map_nil]
    rfl
  have hClear : clearHead l.market l.chain s1 xs = some (⟨1, 1, ⟨9, 22⟩⟩, rsExpected) :=
    (clearHead_spec l.opening l.chain s1 xs (by decide) hEnough).trans (congrArg some hExecEq)
  let p := ordinaryValuation.terms st1.book st1.pipeline.pool rsExpected
  let v := ordinaryValuation.proposal st1.book st1.pipeline.pool rsExpected
  let w := ordinaryValuation.witness st1.book st1.pipeline.pool rsExpected
  let tx := ordinaryValuation.tx st1.book st1.pipeline.pool rsExpected
  have hBatchOk : checkSignedBatch (marketDelta p v) = true := by
    have h40_ne_41 : (⟨4, 0, 0, 0⟩ : Hash256) ≠ ⟨4, 0, 0, 1⟩ :=
      fun h => (by decide : (0 : UInt64) ≠ 1) (congrArg Hash256.w3 h)
    have h40_ne_10 : (⟨4, 0, 0, 0⟩ : Hash256) ≠ ⟨1, 0, 0, 0⟩ :=
      fun h => (by decide : (4 : UInt64) ≠ 1) (congrArg Hash256.w0 h)
    have h41_ne_10 : (⟨4, 0, 0, 1⟩ : Hash256) ≠ ⟨1, 0, 0, 0⟩ :=
      fun h => (by decide : (4 : UInt64) ≠ 1) (congrArg Hash256.w0 h)
    have hNodup :
        ([Sum.inl (⟨4, 0, 0, 0⟩ : Hash256), Sum.inl ⟨4, 0, 0, 1⟩] : List (Sum Hash256 UInt32)).Nodup := by
      simp [h40_ne_41]
    have hBne1 : ((⟨4, 0, 0, 0⟩ : Hash256) != ⟨1, 0, 0, 0⟩) = true := bne_iff_ne.mpr h40_ne_10
    have hBne2 : ((⟨4, 0, 0, 1⟩ : Hash256) != ⟨1, 0, 0, 0⟩) = true := bne_iff_ne.mpr h41_ne_10
    simp only [p, v, st1, ordinaryValuation, ordinaryAfterBook, marketDelta, exampleTerms,
      exampleProposal, signedBatchExample, checkSignedBatch, checkSignedStructure,
      SignedBook.bound, SignedBook.bearerTotal, OwingPort.signed, BearerCell.balance,
      BearerSource.amount, List.all_cons, List.all_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, BearerCell.check, BearerSource.isRight, BearerCell.key,
      BearerCell.owner, beq_self_eq_true, decide_true, hBne1, hBne2,
      decide_eq_true hNodup, Bool.not_false, Bool.and_true, Bool.true_and]
    decide
  have hMarketOk : checkSignedMarketBatch p v = true := by
    simp only [checkSignedMarketBatch, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hBatchOk, ?_⟩, ?_⟩, ?_⟩
    · exact quadraticHull_accepted
    · exact polytopeExample_accepted
    · change 30 + (2 + 2) ≤ 34; decide
  have hSat : (compileSignedMarketStepCircuit p v).evalClear gf192RingModel
      (marketPublicInputs p v) w = true :=
    (signedMarketCircuit_iff_validStep p v).mpr hMarketOk
  have hTxOk : pool5TransactionOk defaultCompress256 st1.ledger tx = true := by
    simp only [pool5TransactionOk, tx, ordinaryValuation, st1, emptyNullifierLedger,
      Pool5JoinSplitTx.inValues, Pool5JoinSplitTx.outValues, Pool5JoinSplitTx.nullifiers,
      listSumNat, List.map_nil, List.all_nil, List.length_nil, Nat.add_zero]
    decide
  have hPool5Ok : applyPool5JoinSplit st1.ledger tx = some st1.ledger := by
    unfold applyPool5JoinSplit applyPool5JoinSplitWith
    rw [hTxOk]
    rfl
  have hNoteOk : checkNoteTransition (marketDelta p v) tx = true := by
    simp only [checkNoteTransition, tx, ordinaryValuation, marketDelta, p, v, st1,
      ordinaryAfterBook, exampleTerms, exampleProposal, signedBatchExample, spentNotes,
      advanceNotes, SignedBook.liveNotes, List.filterMap, List.map_nil, List.all_nil,
      List.filter_nil, List.zipWith_nil_left, List.append_nil, beq_self_eq_true,
      Bool.and_true, Bool.true_and, decide_true]
    decide
  have hAuthOk : checkDebitAuthority issuerOnlyAuth (marketDelta p v) tx = true := by
    simp only [checkDebitAuthority, issuerOnlyAuth, marketDelta, p, v, st1, ordinaryValuation,
      exampleTerms, signedBatchExample, List.all_nil, beq_self_eq_true, Bool.or_true, Bool.and_true]
  have hApplyOk : applySignedBatch p.current st1.ledger 30 issuerOnlyAuth (marketDelta p v) tx =
      some (ordinaryAfterBook, st1.ledger) := by
    unfold applySignedBatch
    have hHead : (decide ((marketDelta p v).before = p.current) &&
        (30 == (marketDelta p v).after.home.lockedCollateral)) = true := by
      simp only [marketDelta, p, v, st1, ordinaryValuation, ordinaryAfterBook, exampleTerms,
        exampleProposal, signedBatchExample, decide_true, Bool.true_and]
      decide
    rw [hHead, hBatchOk, hAuthOk, hNoteOk]
    simp only [Bool.and_true, ↓reduceIte, hPool5Ok, Option.map_some]
    rfl
  have hSettleOk : settleSignedMarket p v w st1.ledger 30 issuerOnlyAuth tx =
      some (ordinaryAfterBook, st1.ledger) := by
    unfold settleSignedMarket
    rw [hSat]
    exact hApplyOk
  have hGateOk :
      (decide (p.current = st1.book) && decide (batchDebit rsExpected ≤ v.escrow) &&
        decide (batchEscrow (rsExpected.map Outcome.source) ≤ p.totalLocked)) = true := by
    simp only [p, v, st1, ordinaryValuation, rsExpected, batchDebit, batchEscrow, exampleTerms,
      TwoPriceSeal.order, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      decide_true, Bool.true_and]
    decide
  have hAccept :
      settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 30 issuerOnlyAuth =
        some (⟨⟨1, 1, ⟨9, 22⟩⟩, ordinaryAfterBook, st1.ledger⟩, rsExpected) := by
    unfold settleSealedFifoMarketBatch
    rw [hClear]
    dsimp only
    change (if decide (p.current = st1.book) && decide (batchDebit rsExpected ≤ v.escrow) &&
        decide (batchEscrow (rsExpected.map Outcome.source) ≤ p.totalLocked) then
      match settleSignedMarket p v w st1.ledger 30 issuerOnlyAuth tx with
      | none => none
      | some (nextBook, nextLedger) =>
        some ((⟨⟨1, 1, ⟨9, 22⟩⟩, nextBook, nextLedger⟩ : SealedFifoMarketState), rsExpected)
      else none) = _
    simp only [hGateOk, ↓reduceIte, hSettleOk]
  have hWrongLock :
      settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 31 issuerOnlyAuth = none := by
    unfold settleSealedFifoMarketBatch
    rw [hClear]
    dsimp only
    change (if decide (p.current = st1.book) && decide (batchDebit rsExpected ≤ v.escrow) &&
        decide (batchEscrow (rsExpected.map Outcome.source) ≤ p.totalLocked) then
      match settleSignedMarket p v w st1.ledger 31 issuerOnlyAuth tx with
      | none => none
      | some (nextBook, nextLedger) =>
        some ((⟨⟨1, 1, ⟨9, 22⟩⟩, nextBook, nextLedger⟩ : SealedFifoMarketState), rsExpected)
      else none) = none
    simp only [hGateOk, ↓reduceIte]
    have hBadLock : applySignedBatch p.current st1.ledger 31 issuerOnlyAuth (marketDelta p v) tx = none := by
      unfold applySignedBatch
      have hNe : (31 == (marketDelta p v).after.home.lockedCollateral) = false := by
        simp only [marketDelta, v, ordinaryValuation, ordinaryAfterBook, exampleProposal,
          signedBatchExample]
        decide
      simp [hNe]
    simp [settleSignedMarket, hSat, hBadLock]
  have hNoAuth :
      settleSealedFifoMarketBatch l.market l.chain ordinaryValuation st1 xs 30
        (fun _ _ _ => false) = none := by
    unfold settleSealedFifoMarketBatch
    rw [hClear]
    dsimp only
    change (if decide (p.current = st1.book) && decide (batchDebit rsExpected ≤ v.escrow) &&
        decide (batchEscrow (rsExpected.map Outcome.source) ≤ p.totalLocked) then
      match settleSignedMarket p v w st1.ledger 30 (fun _ _ _ => false) tx with
      | none => none
      | some (nextBook, nextLedger) =>
        some ((⟨⟨1, 1, ⟨9, 22⟩⟩, nextBook, nextLedger⟩ : SealedFifoMarketState), rsExpected)
      else none) = none
    simp only [hGateOk, ↓reduceIte]
    have hBadAuth : applySignedBatch p.current st1.ledger 30 (fun _ _ _ => false)
        (marketDelta p v) tx = none := by
      unfold applySignedBatch
      have hNoGrant : checkDebitAuthority (fun _ _ _ => false) (marketDelta p v) tx = false := by
        simp only [checkDebitAuthority, marketDelta, p, v, st1, ordinaryValuation, ordinaryAfterBook,
          exampleTerms, exampleProposal, signedBatchExample, Bool.or_false, Bool.and_eq_false_iff]
        left
        exact decide_eq_false (fun h => (by decide : 0 ≠ 10) (congrArg OwingPort.owing h))
      simp [hNoGrant]
    simp [settleSignedMarket, hSat, hBadAuth]
  have hSound := settleSealedFifoMarketBatch_sound l.opening genesisPool l.chain
    ordinaryValuation st1 ⟨⟨1, 1, ⟨9, 22⟩⟩, ordinaryAfterBook, st1.ledger⟩ xs 30
    issuerOnlyAuth rsExpected hRun1 hAccept
  refine ⟨hInc, hRun1, hWrongLock, ?_, hNoAuth,
    ⟨⟨1, 1, ⟨9, 22⟩⟩, ordinaryAfterBook, st1.ledger⟩, hAccept,
    hSound.1.2.2.1, rfl, rfl, hSound.2.2.1, hSound.2.1.2.2.1, hSound.2.1.2.2.2.1⟩
  exact (trySettleSealedFifoMarketBatch_atomic l.market l.chain ordinaryValuation st1 xs 31
    issuerOnlyAuth).1 hWrongLock

/-- Executable end-to-end audit exercising the full sealed-commit → `t = f + 1` threshold open →
`settleSealedFifoMarketBatch` pipeline with a real shielded `Pool5` note installation, GF(2^192)
R1CS circuit evaluation, wrong-lock / insufficient-share / unauthorized-debit atomic refusal,
and post-settlement frozen `unwindPool5` redemption. -/
@[expose] def sealedFifoMarketAuditCheck : Bool := Id.run do
  let l := sampleLedger
  let s0 := Pipeline.start genesisPool
  let some s1 := includeNext l.market l.chain s0 | return false
  let a := exampleTerms.current.home.right
  let key : Hash256 := ⟨5, 0, 0, 0⟩
  let note : Pool5Note := ⟨a.poolAsset, 2, pool5Owner defaultCompress256 key, ⟨6, 0, 0, 0⟩⟩
  let cm := pool5Commit defaultCompress256 note
  let path := List.replicate pool5Depth (Pool5QuadStep.mk pool5Empty pool5Empty pool5Empty)
  let pool0 : NullifierLedger := emptyNullifierLedger (pool5QuadRoot 0 pool5Empty path)
  let tx : Pool5JoinSplitTx :=
    ⟨a.poolAsset, [], [(note, cm)], 2, 0, 0, jsRouteTag, jsBindTag, [(0, path)]⟩
  let owners := exampleProposal.after.claims.take 2
  let leaf : BearerCell := ⟨.shielded 0 note, 0⟩
  let shieldedAfter : SignedBook := ⟨exampleProposal.after.home, owners ++ [leaf]⟩
  let val : FifoMarketValuation 2 2 2 :=
    { terms := fun book _ _ => { exampleTerms with current := book }
      proposal := fun _ _ rs =>
        { exampleProposal with after := shieldedAfter, escrow := batchDebit rs + 2 }
      witness := fun book _ rs =>
        marketPrivateWires { exampleTerms with current := book }
          { exampleProposal with after := shieldedAfter, escrow := batchDebit rs + 2 }
      tx := fun _ _ _ => tx }
  let st1 : SealedFifoMarketState := ⟨s1, exampleTerms.current, pool0⟩
  let xs := l.supply (fun _ => 0) s1
  let xsOneShare : Packets TwoPriceSeal.committee := fun i =>
    if i.val == 0 then xs i else none
  -- 1. Subthreshold shares (< t = 2) atomically refused
  let (stSub, rsSub) := trySettleSealedFifoMarketBatch l.market l.chain val st1 xsOneShare 30 issuerOnlyAuth
  if !(stSub.pipeline == st1.pipeline && stSub.book == st1.book && rsSub.isEmpty) then return false
  -- 2. Wrong chain post-lock (31 ≠ 30) atomically refused
  let (stBadLock, rsBadLock) := trySettleSealedFifoMarketBatch l.market l.chain val st1 xs 31 issuerOnlyAuth
  if !(stBadLock.pipeline == st1.pipeline && stBadLock.book == st1.book && rsBadLock.isEmpty) then return false
  -- 3. Missing issuer debit authority atomically refused
  if (settleSealedFifoMarketBatch l.market l.chain val st1 xs 30 (fun _ _ _ => false)).isSome then return false
  -- 4. Honest t = 2 threshold opening + chain post-lock 30 settles atomically
  let some (st2, rs) := settleSealedFifoMarketBatch l.market l.chain val st1 xs 30 issuerOnlyAuth | return false
  -- 5. Post-settlement freeze & shielded Pool5 note redemption
  let frozen := st2.book.freeze
  let spend : Pool5Spend := ⟨note, key, 0, path, pool5Nullifier defaultCompress256 cm key 0⟩
  let some paid := unwindPool5 a frozen.home leaf st2.ledger spend 0 2 | return false
  return st2.pipeline == ⟨1, 1, ⟨9, 22⟩⟩ &&
    rs == [⟨TwoPriceSeal.order true, 2, 1, 2, 0⟩] &&
    st2.book.signedNet == 0 &&
    st2.book.home.lockedCollateral == 30 &&
    st2.book.ordinaryTotal == 8 &&
    st2.book.shieldedTotal == 2 &&
    paid.paid == 6 && paid.home.lockedCollateral == 24 && paid.home.owing == 8 &&
    (unwindPool5 a paid.home paid.bearer st2.ledger spend 0 2).isNone

end SealedFifoMarketExample

end SignedMarketWeld

end Aurora.Protocol.CustodyAndSettlement.ChainSealed
end
