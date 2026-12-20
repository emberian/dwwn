module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.CoveredDiscovery
public import Aurora.Protocol.DreggFi.SeniorShares
import all Aurora.Prelude.Basic

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Protocol.DreggFiSpine.Discovery

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends Aurora.Proof.PresSquares

/-!
# A common price stencil for covered discovery

Each sample is an absolute signed quantity over the clearing interval.
The public knot prices are quote shares per good share. An exact zero
at a knot wins over later zeros. On a strict crossing, interpolate on
the adjacent pair. Outside the stencil the market returns no price.
This discovers a price. Actual transfers need the separate settlement
certificate, including integral amounts and distinct live locks.
-/

variable {d m κ r : Nat}

/-- Forward scan. No price vector allocation and no work after the first
nonpositive sample. -/
@[expose] def scanFrom (z : Fin d → Int) : (n start : Nat) → start + n ≤ d → Option (Fin d)
  | 0, _, _ => none
  | n+1, start, h =>
    let i : Fin d := ⟨start,Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) h⟩
    if z i ≤ 0 then some i
    else scanFrom z n (start+1) (by rw [Nat.succ_add]; exact h)

@[expose] def firstNonpositive (z : Fin d → Int) (n : Nat) (h : n ≤ d) :=
  scanFrom z n 0 (by rw [Nat.zero_add]; exact h)

private theorem scanFrom_spec (z : Fin d → Int) (n start : Nat) (h : start + n ≤ d) :
    match scanFrom z n start h with
    | none => ∀ i : Fin d, start ≤ i.val → i.val < start + n → 0 < z i
    | some i => start ≤ i.val ∧ i.val < start + n ∧ z i ≤ 0 ∧
        ∀ j : Fin d, start ≤ j.val → j.val < i.val → 0 < z j := by
  induction n generalizing start with
  | zero => exact fun _ le lt => False.elim (Nat.not_lt_of_ge le lt)
  | succ n ih =>
    have inRange : start < start + (n+1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    let i : Fin d := ⟨start,Nat.lt_of_lt_of_le inRange h⟩
    have stop : start+1+n = start+(n+1) := Nat.succ_add start n
    have step : start+1+n ≤ d := by rw [stop]; exact h
    rw [scanFrom]
    rcases Int.lt_or_le 0 (z i) with pos | le
    · rw [ite_eq_right (Int.not_le_of_gt pos)]
      have tail := ih (start+1) step
      have advance (j : Fin d) (ge : start ≤ j.val) :
          0 < z j ∨ start+1 ≤ j.val := by
        rcases Nat.eq_or_lt_of_le ge with eq | lt
        · exact .inl ((show i = j from Fin.ext eq) ▸ pos)
        · exact .inr lt
      cases found : scanFrom z n (start+1) step with
      | none =>
        rw [found] at tail
        intro j ge lt
        exact (advance j ge).elim id fun gt => tail j gt (stop.symm ▸ lt)
      | some k =>
        rw [found] at tail
        exact ⟨Nat.le_of_succ_le tail.1, Nat.lt_of_lt_of_eq tail.2.1 stop, tail.2.2.1,
          fun j ge lt => (advance j ge).elim id fun gt => tail.2.2.2 j gt lt⟩
    · rw [ite_eq_left le]
      exact ⟨Nat.le_refl _,inRange,le,fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩

theorem firstNonpositive_spec (z : Fin d → Int) (n : Nat) (h : n ≤ d) :
    match firstNonpositive z n h with
    | none => ∀ i : Fin d, i.val < n → 0 < z i
    | some i => i.val < n ∧ z i ≤ 0 ∧ ∀ j : Fin d, j.val < i.val → 0 < z j := by
  unfold firstNonpositive
  have full := scanFrom_spec z n 0 (by rw [Nat.zero_add]; exact h)
  cases found : scanFrom z n 0 (by rw [Nat.zero_add]; exact h) with
  | none =>
    rw [found] at full
    dsimp only at full
    rw [Nat.zero_add] at full
    exact fun i => full i (Nat.zero_le _)
  | some i =>
    rw [found] at full
    dsimp only at full
    rw [Nat.zero_add] at full
    exact ⟨full.2.1,full.2.2.1,fun j => full.2.2.2 j (Nat.zero_le _)⟩

structure Price (d : Nat) where
  right : Fin d
  num : Nat
  den : Nat
  deriving DecidableEq

@[expose] def interpolate (grid : Fin d → Nat) (z : Fin d → Int) (i : Fin d) : Price d :=
  let u := (z (prev i)).toNat
  let v := (-z i).toNat
  ⟨i,u * grid i + v * grid (prev i),u + v⟩

@[expose] def price (grid : Fin d → Nat) (z : Fin d → Int) : Option (Price d) :=
  match firstNonpositive z d (Nat.le_refl _) with
  | none => none
  | some i =>
    if z i = 0 then some ⟨i,grid i,1⟩
    else if i.val = 0 then none else some (interpolate grid z i)

/-- Exact, signed clearing condition on the first nonpositive knot or
its preceding open interval. The bracket equations use the same two
weights for price and net demand. -/
def Exact (grid : Fin d → Nat) (z : Fin d → Int) (c : Price d) : Prop :=
  let i := c.right
  let j := prev i
  0 < c.num ∧ 0 < c.den ∧ z i ≤ 0 ∧ (∀ t : Fin d, t.val < i.val → 0 < z t) ∧
  ((z i = 0 ∧ c.num = grid i * c.den) ∨
    (j.val < i.val ∧ grid j * c.den < c.num ∧ c.num < grid i * c.den ∧
      ∃ u v : Nat, 0 < u ∧ 0 < v ∧ c.den = u + v ∧
        c.num = u * grid i + v * grid j ∧ (v : Int) * z j + (u : Int) * z i = 0))

private theorem bracket {x y u v : Nat} (lt : x < y) (up : 0 < u) (vp : 0 < v) :
    x * (u + v) < u * y + v * x ∧ u * y + v * x < y * (u + v) := by
  rw [Nat.mul_comm x, Nat.add_mul, Nat.mul_comm y, Nat.add_mul]
  exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt up) _,
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt vp) _⟩

theorem price_exact {grid : Fin d → Nat} {z : Fin d → Int} {c : Price d}
    (positive : ∀ i, 0 < grid i)
    (rising : ∀ i : Fin d, i.val ≠ 0 → grid (prev i) < grid i)
    (ok : price grid z = some c) : Exact grid z c := by
  have spec := firstNonpositive_spec z d (Nat.le_refl _)
  unfold price at ok
  cases f : firstNonpositive z d (Nat.le_refl _) with
  | none => rw [f] at ok; cases ok
  | some i =>
    rw [f] at ok spec
    dsimp only at ok spec
    split at ok
    · next eq =>
      cases ok
      exact ⟨positive i, Nat.zero_lt_one, spec.2.1, spec.2.2, .inl ⟨eq,(Nat.mul_one _).symm⟩⟩
    · next nz =>
      split at ok
      · cases ok
      · next ni =>
        cases ok
        have prior : (prev i).val < i.val :=
          Nat.sub_lt (Nat.pos_of_ne_zero ni) Nat.zero_lt_one
        have left := spec.2.2 (prev i) prior
        have right := Int.neg_pos_of_neg (Int.lt_iff_le_and_ne.mpr ⟨spec.2.1,nz⟩)
        let u := (z (prev i)).toNat
        let v := (-z i).toNat
        have hu : (u : Int) = z (prev i) := Int.toNat_of_nonneg (Int.le_of_lt left)
        have hv : (v : Int) = -z i := Int.toNat_of_nonneg (Int.le_of_lt right)
        have up : 0 < u := Int.natCast_pos.mp (hu.symm ▸ left)
        have vp : 0 < v := Int.natCast_pos.mp (hv.symm ▸ right)
        obtain ⟨lo,hi⟩ := bracket (rising i ni) up vp
        refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) lo, Nat.lt_of_lt_of_le up (Nat.le_add_right _ _),
          spec.2.1,spec.2.2,.inr ⟨prior,lo,hi,u,v,up,vp,rfl,rfl,?_⟩⟩
        change (v : Int) * z (prev i) + (u : Int) * z i = 0
        rw [hv,hu,Int.neg_mul, Int.mul_comm (z i), Int.add_left_neg]

theorem price_exists {grid : Fin d → Nat} {z : Fin d → Int} (i j : Fin d)
    (low : 0 ≤ z i) (high : z j ≤ 0)
    (down : ∀ a b : Fin d, a.val ≤ b.val → z b ≤ z a) :
    ∃ c, price grid z = some c := by
  have spec := firstNonpositive_spec z d (Nat.le_refl _)
  unfold price
  cases f : firstNonpositive z d (Nat.le_refl _) with
  | none =>
    rw [f] at spec
    exact False.elim (Int.not_lt_of_ge high (spec j j.isLt))
  | some t =>
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · next nz =>
      split
      · next eq =>
        rw [f] at spec
        have l := Int.le_trans low (down t i (eq.symm ▸ Nat.zero_le i.val))
        exact False.elim (nz (Int.le_antisymm spec.2.1 l))
      · exact ⟨_,rfl⟩

/-! ## Private backing on the shared ledger

The ledger supplies the authenticated current wallet and live debited
locks. The two optional locks allow demand to change sign. A single-side
order needs only its outgoing asset. The ledger reserves each lock for
one statement until dispatch or refund. Never sum a lock across knots,
because exactly one price will settle. The local checker additionally
reserves the high-end price times the low-end buy quantity on every
interval. Checking the two endpoint bills alone would miss interior peaks.
-/

structure Stencil (m d : Nat) where
  good : Fin m
  quote : Fin m
  now : Nat
  grid : Fin d → Nat

@[expose] def Stencil.valid (g : Stencil m d) : Bool :=
  decide (g.good ≠ g.quote ∧ (∀ i, 0 < g.grid i) ∧
    ∀ i : Fin d, i.val ≠ 0 → g.grid (prev i) < g.grid i)

structure Backing (m : Nat) where
  wallet : Account m
  goods : Option (Escrow m)
  money : Option (Escrow m)

@[expose] def available (H : Compress) (now : Nat) (owner : Account m)
    (asset : Fin m) (lock : Option (Escrow m)) : ShareAmount :=
  match lock with
  | none => 0
  | some e =>
    if e.matchesOwner H owner && settleOpen now e.expirySlot && decide (e.asset = asset)
    then e.principal else 0

theorem available_live {H : Compress} {now : Nat} {owner : Account m}
    {asset : Fin m} {lock : Option (Escrow m)} {q : ShareAmount}
    (pos : 0 < q) (ok : q ≤ available H now owner asset lock) :
    ∃ e, lock = some e ∧ e.asset = asset ∧ e.matchesOwner H owner = true ∧
      now < e.expirySlot ∧ q ≤ e.principal := by
  cases lock with
  | none => exact False.elim (Nat.not_lt_of_ge ok pos)
  | some e =>
    simp only [available] at ok
    split at ok
    · next h =>
      simp only [Bool.and_eq_true, settleOpen, decide_eq_true_eq] at h
      exact ⟨e,rfl,h.2,h.1.1,h.1.2,ok⟩
    · exact False.elim (Nat.not_lt_of_ge ok pos)

@[expose] def Backing.base (b : Backing m) (H : Compress) (g : Stencil m d) :=
  available H g.now b.wallet g.good b.goods

@[expose] def Backing.cash (b : Backing m) (H : Compress) (g : Stencil m d) :=
  available H g.now b.wallet g.quote b.money

@[expose] def withinBudget (grid : Fin d → Nat) (base cash : ShareAmount)
    (w : Order r d) : Bool :=
  (List.finRange d).all fun i =>
    decide ((-w.curve i).toNat ≤ base ∧ (w.curve i).toNat * grid i ≤ cash ∧
      (w.curve (prev i)).toNat * grid i ≤ cash)

@[expose] def checkFunds (H : Compress) (g : Stencil m d) (b : Backing m)
    (w : Order r d) : Bool :=
  accountOk H b.wallet && withinBudget g.grid (b.base H g) (b.cash H g) w

theorem sample_funded {H : Compress} {g : Stencil m d} {b : Backing m} {w : Order r d}
    (ok : checkFunds H g b w = true) (i : Fin d) :
    (-w.curve i).toNat ≤ b.base H g ∧
    (w.curve i).toNat * g.grid i ≤ b.cash H g ∧
    (w.curve (prev i)).toNat * g.grid i ≤ b.cash H g :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_finRange i))

theorem sample_live_locks {H : Compress} {g : Stencil m d} {b : Backing m} {w : Order r d}
    (ok : checkFunds H g b w = true) (i : Fin d) :
    (0 < (-w.curve i).toNat → ∃ e, b.goods = some e ∧ e.asset = g.good ∧
      e.matchesOwner H b.wallet = true ∧ g.now < e.expirySlot ∧
      (-w.curve i).toNat ≤ e.principal) ∧
    (0 < (w.curve i).toNat * g.grid i → ∃ e, b.money = some e ∧ e.asset = g.quote ∧
      e.matchesOwner H b.wallet = true ∧ g.now < e.expirySlot ∧
      (w.curve i).toNat * g.grid i ≤ e.principal) := by
  obtain ⟨base,cash,_⟩ := sample_funded ok i
  exact ⟨fun pos => available_live pos base, fun pos => available_live pos cash⟩

/-- Any exact atomic buy at an intermediate price under the left limit
is covered. Sell quantities are largest at the right endpoint. -/
theorem interval_funded {H : Compress} {g : Stencil m d} {b : Backing m} {w : Order r d}
    {i : Fin d} {num den units cost : Nat} (ok : checkFunds H g b w = true)
    (pos : 0 < den) (ceiling : num ≤ g.grid i * den) (bill : cost * den = units * num)
    (qty : units ≤ (w.curve (prev i)).toNat) :
    cost ≤ b.cash H g ∧ (-w.curve i).toNat ≤ b.base H g := by
  obtain ⟨sold,_,paid⟩ := sample_funded ok i
  refine ⟨Nat.le_of_mul_le_mul_right ?_ pos, sold⟩
  rw [bill]
  apply Nat.le_trans (Nat.mul_le_mul qty ceiling)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right den paid

/-- One private local opening per accepted wire. The ledger identifies
the reserved funds by the digest of the vault and both optional debits. -/
@[expose] def backingRoot (H : Compress) (b : Backing m) : Hash256 :=
  let lock := fun (x : Option (Escrow m)) =>
    match x with
    | none => (⟨0,0,0,0⟩ : Hash256)
    | some e => H ⟨1,e.vaultId,0,0⟩ (H e.owner (H (natDigest H e.asset.val)
        (H (natDigest H e.principal) (natDigest H e.expirySlot))))
  H (commitBonsaiVault H b.wallet.vault) (H (lock b.goods) (lock b.money))

/-- The two-limb digest only commits natural numbers below 2^128.
The asset index is bounded by the checked wallet dimension. -/
@[expose] def wireLock (x : Option (Escrow m)) : Bool :=
  match x with
  | none => true
  | some e => decide (e.principal < 2^128 ∧ e.expirySlot < 2^128)

@[expose] def checkFunded (H : Compress) (g : Stencil m d) (p : Params)
    (key : Fin r → Cipher κ d) (x : Hash256 × Cipher κ d) (b : Backing m)
    (w : Order r d) : Bool :=
  decide (wireAccount b.wallet = true ∧ wireLock b.goods = true ∧ wireLock b.money = true) &&
    (x.1 == backingRoot H b) && checkFunds H g b w && checkSubmission p key x.2 w

theorem backing_widths {H : Compress} {g : Stencil m d} {b : Backing m} {w : Order r d}
    {p : Params} {key : Fin r → Cipher κ d} {x : Hash256 × Cipher κ d}
    (ok : checkFunded H g p key x b w = true) :
    wireAccount b.wallet = true ∧ ∀ e, b.goods = some e ∨ b.money = some e →
      e.asset.val < 2^128 ∧ e.principal < 2^128 ∧ e.expirySlot < 2^128 := by
  simp only [checkFunded, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨dims,base,cash⟩ := ok.1.1.1
  refine ⟨dims,fun e he => ⟨Nat.lt_trans e.asset.isLt (of_decide_eq_true dims).1,?_⟩⟩
  rcases he with a | a
  · rw [a] at base
    exact of_decide_eq_true base
  · rw [a] at cash
    exact of_decide_eq_true cash

@[expose] def funded (H : Compress) (g : Stencil m d) (p : Params)
    (key : Fin r → Cipher κ d) : PresObj where
  Stmt := Hash256 × Cipher κ d
  Wit _ := Backing m × Order r d
  Meaning x := ∃ b w, checkFunded H g p key x b w = true

/-- Roll the public frame checks together. The adapter fixes the slot,
root roster, listed market, maker and quote before opening the book. -/
@[expose] def checkEpoch (H : Compress) (g : Stencil m d) (p : Params)
    (c : Standing m κ d) (maker : Account m) (xs : List (Hash256 × Cipher κ d)) : Bool :=
  g.valid && checkBudget p κ d && c.quote.inventory.matchesOwner H maker &&
    settleOpen g.now c.quote.inventory.expirySlot &&
    decide (c.quote.payment = g.quote ∧ c.quote.inventory.asset = g.good ∧
      c.quote.price = g.grid c.knot ∧ 0 < c.quote.inventory.principal ∧
      xs.length + 1 ≤ p.capacity ∧ (xs.map Prod.fst).Nodup ∧ wireAccount maker = true ∧
      wireLock (some c.quote.inventory) = true ∧ c.quote.price < 2^128)

/-- The opening computation touches only the ciphertexts of admitted orders. -/
@[expose] def discoverPrice (g : Stencil m d) (p : Params) (s : ModuleVec κ d)
    (c : Standing m κ d) (xs : List (Hash256 × Cipher κ d)) :=
  price g.grid (decode p s (evaluate p c (xs.map Prod.snd)))

private theorem collect_backed (H : Compress) (g : Stencil m d) (p : Params)
    (key : Fin r → Cipher κ d) (xs : List (Hash256 × Cipher κ d))
    (ok : ∀ x ∈ xs, (funded H g p key).Meaning x) :
    ∃ ws : List (Order r d),
      xs.map Prod.snd = ws.map (encrypt p key) ∧ ws.all (admissible p) = true ∧
      (∀ w ∈ ws, ∃ b, (backingRoot H b,encrypt p key w) ∈ xs ∧ checkFunds H g b w = true) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    have present : ∃ b w, checkFunded H g p key x b w = true := ok x List.mem_cons_self
    obtain ⟨b,w,h⟩ := present
    simp only [checkFunded, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨valid,enc⟩ := checkSubmission_sound h.2
    obtain ⟨ws,wire,tail,held⟩ := ih (fun y h => ok y (List.mem_cons_of_mem x h))
    refine ⟨w::ws,by rw [List.map_cons,List.map_cons,enc,wire],
      by rw [List.all_cons,valid,tail]; rfl,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with same | rest
    · subst v
      exact ⟨b,by rw [← h.1.1.2,← enc]; exact List.mem_cons_self,h.1.2⟩
    · obtain ⟨b,mem,cover⟩ := held _ rest
      exact ⟨b,List.mem_cons_of_mem _ mem,cover⟩

theorem funded_discovery_correct (H : Compress) (g : Stencil m d) (p : Params)
    (s : ModuleVec κ d) (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d)
    (c : Standing m κ d) (maker : Account m) (coins : List (Fin r))
    (xs : List (Hash256 × Cipher κ d))
    (frame : checkEpoch H g p c maker xs = true) (err : checkErrors p e = true)
    (fixed : checkSubmission p (publicKey p s a e) c.fixed (c.order coins) = true)
    (accepted : ∀ x ∈ xs, (funded H g p (publicKey p s a e)).Meaning x) :
    let key := publicKey p s a e
    let clearing := discoverPrice g p s c xs
    ∃ ws : List (Order r d), xs.map Prod.snd = ws.map (encrypt p key) ∧
      ws.all (admissible p) = true ∧
      (∀ w ∈ ws, ∃ b, (backingRoot H b,encrypt p key w) ∈ xs ∧ checkFunds H g b w = true ∧
        ∀ t, (-w.curve t).toNat ≤ b.base H g ∧ (w.curve t).toNat * g.grid t ≤ b.cash H g) ∧
      let z := demand (c.order coins :: ws)
      decode p s (evaluate p c (xs.map Prod.snd)) = z ∧
      (∀ hit, clearing = some hit → Exact g.grid z hit) ∧
      (∀ i j, 0 ≤ z i → z j ≤ 0 → ∃ hit, clearing = some hit) ∧
      c.quote.inventory.matchesOwner H maker = true ∧ c.quote.inventory.asset = g.good ∧
      c.quote.price = g.grid c.knot ∧ c.quote.payment = g.quote ∧
      g.now < c.quote.inventory.expirySlot ∧ 0 < c.quote.inventory.principal ∧
      (xs.map Prod.fst).Nodup := by
  simp only [checkEpoch, Bool.and_eq_true, settleOpen, decide_eq_true_eq] at frame
  obtain ⟨⟨⟨⟨valid,budget⟩,owner⟩,live⟩,pair,asset,atKnot,pos,cap,nd,_⟩ := frame
  obtain ⟨_,gt,rise⟩ := of_decide_eq_true valid
  obtain ⟨ws,wire,tail,holds⟩ := collect_backed H g p (publicKey p s a e) xs accepted
  obtain ⟨ok,cover⟩ := checkSubmission_sound fixed
  have full : (c.order coins :: ws).all (admissible p) = true := by
    rw [List.all_cons, ok, tail]
    rfl
  have len := congrArg List.length wire
  simp only [List.length_map] at len
  rw [len] at cap
  have agg : decode p s (evaluate p c (xs.map Prod.snd)) = demand (c.order coins :: ws) := by
    rw [evaluate, wire, cover, ← List.map_cons]
    exact additive_sum_correct p s a e _ budget err cap full
  refine ⟨ws,wire,tail,?_,agg,?_,?_,owner,asset,atKnot,pair,live,pos,nd⟩
  · intro w hw
    obtain ⟨b,mem,funds⟩ := holds w hw
    exact ⟨b,mem,funds,fun t => ⟨(sample_funded funds t).1,(sample_funded funds t).2.1⟩⟩
  · intro hit eq
    rw [discoverPrice,agg] at eq
    exact price_exact gt rise eq
  · intro i j lo hi
    rw [discoverPrice,agg]
    exact price_exists i j lo hi (demand_monotone p _ full)

/-- Two debited share locks. The seller posts four at five and the buyer
demands three at two and one at five. The aggregate (+3,-3) clears at
21/6. Fourteen quote shares would cover both endpoint bills but fail
the conservative budget of fifteen. -/
theorem funded_discovery_correct_witness :
    let H : Compress := fun x _ => x
    let p : Params := ⟨512,13,3,4,2,1⟩
    let s : ModuleVec 2 2 := fun j t => if j.val = t.val then 1 else -1
    let a : Fin 3 → ModuleVec 2 2 := fun j k t =>
      (401 + j.val * 23 + k.val * 9 + t.val * 7 : Nat)
    let e : Fin 3 → NegacyclicElem 2 := fun _ t => if t.val = 0 then 1 else -1
    let key := publicKey p s a e
    let g : Stencil 2 2 := ⟨0,1,2,fun t => if t.val = 0 then 2 else 5⟩
    let offer : Order 3 2 := ⟨fun t => if t.val = 0 then 0 else -4,[0,2]⟩
    let bid : Order 3 2 := ⟨fun t => if t.val = 0 then 3 else 1,[0,1]⟩
    let wallet := fun (id : UInt64) (a b : Nat) =>
      let v : BonsaiVault := ⟨id,⟨⟨0,0,0,0⟩,⟨id,0,0,0⟩,⟨4,0,0,0⟩⟩,
        default,default,0,0,0,default⟩
      refresh H (⟨v,fun i => if i.val = 0 then a else b,fun _ => 0,fun _ => 0,
        0,0,0⟩ : Account 2)
    let auth : UInt64 → List Hash256 := fun id => [⟨0,0,0,0⟩,⟨id,0,0,0⟩]
    (match fundEscrow H 1 4 (wallet 1 4 0) (auth 1) 0 4,
           fundEscrow H 1 4 (wallet 2 0 15) (auth 2) 1 15 with
    | some (lp,lot), some (buyer,pay) =>
      let c : Standing 2 2 2 := ⟨⟨lot,1,5,2⟩,1,encrypt p key offer⟩
      let b : Backing 2 := ⟨buyer,none,some pay⟩
      let x := (backingRoot H b,encrypt p key bid)
      decide (checkEpoch H g p c lp [x] = true ∧ checkErrors p e = true ∧
        checkSubmission p key c.fixed (c.order offer.coins) = true ∧
        checkFunded H g p key x b bid = true ∧
        discoverPrice g p s c [x] = some ⟨1,21,6⟩ ∧
        checkEpoch H g p c lp [x,x] = false ∧
        checkFunds H {g with now := 4} b bid = false ∧
        checkFunds H g {b with money := some {pay with principal := 14}} bid = false ∧
        checkFunds H g {b with money := some lot} bid = false ∧
        checkFunds H g ⟨lp,some lot,none⟩ offer = true)
    | _, _ => false) = true := by decide

theorem price_boundary_witness :
    let g : Stencil 2 3 := ⟨0,1,2,fun i => i.val + 1⟩
    g.valid = true ∧ Stencil.valid {g with grid := fun _ : Fin 3 => 3} = false ∧
    price g.grid (fun t => if t.val = 0 then 3 else 0) = some ⟨1,2,1⟩ ∧
    price g.grid (fun _ => 0) = some ⟨0,1,1⟩ ∧
    price g.grid (fun _ => 1) = none ∧ price g.grid (fun _ => -1) = none := by decide

/-- A principal or expiry with the same low 128 bits cannot be admitted. -/
theorem wireLock_witness :
    let e : Escrow 2 := ⟨1,default,1,15,4⟩
    wireLock (some e) = true ∧
    wireLock (some {e with principal := 2^128+15}) = false ∧
    wireLock (some {e with expirySlot := 2^128+4}) = false := by decide

end Aurora.Protocol.DreggFiSpine.Discovery
end
