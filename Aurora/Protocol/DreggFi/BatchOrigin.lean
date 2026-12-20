module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude

/-! ## Voluntary association sets

The same deposit commitment used by the funded ledger must open in the
selected association root (Privacy Pools, Fig. 3). Depth is public and
fixed with the root. Otherwise a prover could use an internal node as a
deposit. A downloaded tree suffices to construct paths locally. Only the
prover and the soundness statement need the tree, never the verifier. -/

inductive AssociationTree : Nat → Type where
  | leaf (deposit : Hash256) : AssociationTree 0
  | node {d : Nat} (left right : AssociationTree d) : AssociationTree (d + 1)

namespace AssociationTree

variable {d : Nat}

@[expose] def root (H : Compress) : {h : Nat} → AssociationTree h → Hash256
  | _, .leaf x => x
  | _, .node l r => H (root H l) (root H r)

@[expose] def contains : {h : Nat} → AssociationTree h → Hash256 → Bool
  | _, .leaf x, y => decide (x = y)
  | _, .node l r, y => l.contains y || r.contains y

/-- Top-down route. A true bit means a sibling on the right. -/
@[expose] def route : {h : Nat} → AssociationTree h → Hash256 → List Bool
  | _, .leaf _, _ => []
  | _, .node l r, y =>
    if l.contains y then true :: l.route y else false :: r.route y

/-- Read a position in the reference tree, accumulating the path from
leaf to root in wire order. A short route is padded with left turns. -/
@[expose] def readAt (H : Compress) : {h : Nat} → AssociationTree h →
    List Bool → List MerkleStep256 → Hash256 × List MerkleStep256
  | _, .leaf x, _, acc => (x, acc)
  | _, .node l r, bits, acc =>
    if bits.headD true then l.readAt H bits.tail (⟨r.root H, true⟩ :: acc)
    else r.readAt H bits.tail (⟨l.root H, false⟩ :: acc)

@[expose] def witness (H : Compress) (t : AssociationTree d) (x : Hash256) : List MerkleStep256 :=
  (t.readAt H (t.route x) []).2

private theorem readAt_facts (H : Compress) (t : AssociationTree d) (bits : List Bool)
    (acc : List MerkleStep256) (full : bits.length = d) :
    let p := t.readAt H bits acc
    t.contains p.1 = true ∧
    p.2.map MerkleStep256.isRight = bits.reverse ++ acc.map MerkleStep256.isRight ∧
    computeMerkleRoot256 H p.1 p.2 = computeMerkleRoot256 H (t.root H) acc := by
  induction t generalizing bits acc with
  | leaf x =>
    have e := List.eq_nil_of_length_eq_zero full
    subst bits
    exact ⟨decide_eq_true rfl, rfl, rfl⟩
  | node l r ihl ihr =>
    cases bits with
    | nil => cases full
    | cons b bs =>
      have len := Nat.succ.inj full
      cases b
      · obtain ⟨mem, dirs, proof⟩ := ihr bs (⟨l.root H, false⟩ :: acc) len
        refine ⟨Bool.or_eq_true_iff.mpr (.inr mem), ?_, proof⟩
        rw [List.reverse_cons, List.append_assoc]
        exact dirs
      · obtain ⟨mem, dirs, proof⟩ := ihl bs (⟨r.root H, true⟩ :: acc) len
        refine ⟨Bool.or_eq_true_iff.mpr (.inl mem), ?_, proof⟩
        rw [List.reverse_cons, List.append_assoc]
        exact dirs

private theorem route_facts (H : Compress) (t : AssociationTree d) (x : Hash256)
    (acc : List MerkleStep256) (ok : t.contains x = true) :
    (t.route x).length = d ∧ (t.readAt H (t.route x) acc).1 = x := by
  induction t generalizing acc with
  | leaf y => exact ⟨rfl, of_decide_eq_true ok⟩
  | node l r ihl ihr =>
    rw [route]
    cases h : l.contains x with
    | false =>
      rw [contains, h, Bool.false_or] at ok
      obtain ⟨len, found⟩ := ihr (⟨l.root H, false⟩ :: acc) ok
      exact ⟨congrArg Nat.succ len, found⟩
    | true =>
      obtain ⟨len, found⟩ := ihl (⟨r.root H, true⟩ :: acc) h
      exact ⟨congrArg Nat.succ len, found⟩

theorem witness_verifies (H : Compress) (t : AssociationTree d) (x : Hash256)
    (ok : t.contains x = true) :
    (t.witness H x).length = d ∧
    verifyMerklePath256 H x (t.root H) (t.witness H x) = true := by
  obtain ⟨len, found⟩ := route_facts H t x [] ok
  obtain ⟨_, dirs, proof⟩ := readAt_facts H t _ [] len
  have eq := congrArg List.length dirs
  simp only [List.length_map, List.length_append, List.length_reverse, List.length_nil,
    Nat.add_zero, len] at eq
  rw [found] at proof
  exact ⟨eq, beq_iff_eq.mpr proof⟩

/-- Both calls in this collision are in the actual comparison. One lies
on the claimant's path and the other on the reference opening for the
very same position. -/
def PathCollision (H : Compress) (t : AssociationTree d) (x : Hash256)
    (p : List MerkleStep256) : Prop :=
  let ref := t.readAt H (p.map MerkleStep256.isRight).reverse []
  let calls := merkleInputs MerkleStep256.isRight MerkleStep256.sibling H
  CollisionBetween H (calls x p) (calls ref.1 ref.2)

theorem path_sound (H : Compress) (t : AssociationTree d) (x : Hash256)
    (p : List MerkleStep256) (len : p.length = d)
    (ok : verifyMerklePath256 H x (t.root H) p = true) :
    t.contains x = true ∨ t.PathCollision H x p := by
  let bits := (p.map MerkleStep256.isRight).reverse
  have full : bits.length = d := by simp only [bits, List.length_reverse, List.length_map, len]
  obtain ⟨mem, dirs, proof⟩ := readAt_facts H t bits [] full
  simp only [bits, List.reverse_reverse, List.map_nil, List.append_nil] at dirs
  rcases verifyMerklePath_binding_on_paths MerkleStep256.isRight MerkleStep256.sibling
    (· == ·) (fun _ _ => beq_iff_eq) H x _ (t.root H) p _ dirs.symm ok
    (beq_iff_eq.mpr proof) with same | collision
  · exact .inl (same.symm ▸ mem)
  · exact .inr collision

end AssociationTree

/-! ## Conservative origins of a graph-free clearing

For one instrument, a positive payout inherits the union over all
filled suppliers. A refund inherits only its own input. Retaining the
actual deposit IDs enables future exclusions (auction-locks, Props. 4–5).
Duplicates are harmless for membership and never multiply spending power. -/

variable {n p d : Nat}

@[expose] def batchSources (book : Fin n → FlowOrder) (fills : Fin n → Nat)
    (funds : Fin n → List Hash256) (i : Fin n) (goods : Bool) (amount : Nat) : List Hash256 :=
  if 0 < amount then
    if (book i).order.isBuy = goods then
      (List.finRange n).flatMap fun j =>
        if (book j).order.isBuy = !goods ∧ 0 < fills j then funds j else []
    else funds i
  else []

def originSupplier (book : Fin n → FlowOrder) (fills : Fin n → Nat)
    (i : Fin n) (goods : Bool) (j : Fin n) : Prop :=
  if (book i).order.isBuy = goods then
    (book j).order.isBuy = !goods ∧ 0 < fills j
  else j = i

theorem batchSources_exact (book : Fin n → FlowOrder) (fills : Fin n → Nat)
    (funds : Fin n → List Hash256) (i : Fin n) (goods : Bool) (amount : Nat) (x : Hash256) :
    x ∈ batchSources book fills funds i goods amount ↔
    0 < amount ∧ ∃ j, originSupplier book fills i goods j ∧ x ∈ funds j := by
  unfold batchSources originSupplier
  split
  · next pos =>
    rw [and_iff_right pos]
    split
    · next side =>
      constructor
      · intro hx
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hx
        split at hj
        · next hj' => exact ⟨j, hj', hj⟩
        · cases hj
      · rintro ⟨j, hj, hx⟩
        exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by rw [ite_eq_left hj]; exact hx⟩
    · exact ⟨fun hx => ⟨i, rfl, hx⟩, fun ⟨_, h, hx⟩ => h ▸ hx⟩
  · next zero => exact ⟨fun h => (by cases h), fun h => (zero h.1).elim⟩

/-- A receipt can fund a later batch as a whole. Its identity is independent
of the payload, so reusing the same input with a different payload also
fails the global distinctness check. The ledger supplies and consumes these
frozen inputs atomically. At deposit it sets the cone to the singleton
deposit commitment, on subsequent clears it keeps precisely the output of
`issueOrigin`. Neither inputs nor partitions are selected by a proof. -/
structure OriginKey where
  epoch : UInt64
  partition : Nat
  orderId : UInt64
  goods : Bool
  deriving DecidableEq

structure OriginCredit where
  key : OriginKey
  vaultId : UInt64
  asset : Hash256
  amount : Nat
  cone : List Hash256
  deriving DecidableEq

@[expose] def OriginCredit.balance (l : OriginCredit) (a : Hash256) : Nat :=
  if l.asset = a then l.amount else 0

structure OriginMarket where
  epoch : UInt64
  slots : Nat
  grid : Nat
  asset : Bool → Hash256

structure OriginPartition (n : Nat) where
  orders : Fin n → FlowOrder
  locked : Fin n → OriginCredit

structure OriginClearing (n : Nat) where
  cert : TwoTickCert
  fills : Fin n → Nat

/-- Each partition, including a dedicated cover book, must balance
independently. The common tick constrains prices, never funding. -/
@[expose] def checkOriginBatch (m : OriginMarket) (b : Fin p → OriginPartition n)
    (c : Fin p → OriginClearing n) : Bool :=
  decide (m.asset true ≠ m.asset false ∧
    ((List.finRange p).flatMap fun k =>
      (List.finRange n).map fun i => ((b k).locked i).key).Nodup ∧
    ∀ k, checkTwoTickClearing m.slots m.grid (b k).orders (c k).cert (c k).fills = true ∧
      0 < (c k).cert.priceTick ∧
      (∀ s, (c k).cert.priceTick = (c s).cert.priceTick) ∧
      ∀ i, let l := (b k).locked i
           let o := (b k).orders i
           l.key.epoch < m.epoch ∧ l.asset = m.asset (!o.order.isBuy) ∧
           l.balance (m.asset true) = (reserveFlow o).1 ∧
           l.balance (m.asset false) = (reserveFlow o).2 ∧ (0 < l.amount → l.cone ≠ []))

/-- Output address, denomination, volume and full causal cone derive from
the funded ledger and clearing. Coalesce repeated ancestors on each step. -/
@[expose] def issueOrigin (m : OriginMarket) (k : Fin p) (b : OriginPartition n)
    (c : OriginClearing n) (i : Fin n) (goods : Bool) : OriginCredit :=
  let o := b.orders i
  let receipt := issueFlow c.cert o (c.fills i)
  let qty := if goods then receipt.1 else receipt.2
  let ids := batchSources b.orders c.fills (fun j => (b.locked j).cone) i goods qty
  ⟨⟨m.epoch, k.val, o.order.orderId, goods⟩, (b.locked i).vaultId, m.asset goods, qty, ids.eraseDups⟩

theorem issueOrigin_exact (m : OriginMarket) (k : Fin p) (b : OriginPartition n)
    (c : OriginClearing n) (i : Fin n) (goods : Bool) (x : Hash256) :
    let out := issueOrigin m k b c i goods
    x ∈ out.cone ↔ 0 < out.amount ∧
      ∃ j, originSupplier b.orders c.fills i goods j ∧ x ∈ (b.locked j).cone := by
  dsimp only [issueOrigin]
  rw [List.mem_eraseDups, batchSources_exact]

/-- No value is borrowed across partitions, even implicitly via rounding.
The sums on the right are balances of the actual consumed instruments. -/
theorem batchOrigin_funded {m : OriginMarket} {b : Fin p → OriginPartition n}
    {c : Fin p → OriginClearing n} (ok : checkOriginBatch m b c = true)
    (k : Fin p) (goods : Bool) :
    ((List.finRange n).map fun i => ((issueOrigin m k (b k) (c k) i goods).amount : Int)).sum =
    ((List.finRange n).map fun i => (((b k).locked i).balance (m.asset goods) : Int)).sum := by
  unfold checkOriginBatch at ok
  have h := (of_decide_eq_true ok).2.2 k
  obtain ⟨g, q⟩ := twoTick_funded h.1
  cases goods
  · simp only [fun i => (h.2.2.2 i).2.2.2.1]
    exact q
  · simp only [fun i => (h.2.2.2 i).2.2.1]
    exact g

abbrev OriginPaths := Hash256 → List MerkleStep256

/-- Private witness relation for a selected output component. Paths are
keyed by the *ledger-derived* deposit IDs. No viewing key is an input. -/
@[expose] def checkOriginProof (H : Compress) (root : Hash256) (depth : Nat)
    (m : OriginMarket) (b : Fin p → OriginPartition n) (c : Fin p → OriginClearing n)
    (k : Fin p) (i : Fin n) (goods : Bool) (out : OriginCredit) (paths : OriginPaths) : Bool :=
  checkOriginBatch m b c && decide (
    out = issueOrigin m k (b k) (c k) i goods ∧ 0 < out.amount ∧ out.cone ≠ [] ∧
    ∀ x ∈ out.cone, (paths x).length = depth ∧ verifyMerklePath256 H x root (paths x) = true)

private theorem checkCone_sound (H : Compress) (tree : AssociationTree d)
    (xs : List Hash256) (paths : OriginPaths)
    (ok : ∀ x ∈ xs, (paths x).length = d ∧
      verifyMerklePath256 H x (tree.root H) (paths x) = true) :
    (∀ x ∈ xs, tree.contains x = true) ∨ ∃ x ∈ xs, tree.PathCollision H x (paths x) := by
  induction xs with
  | nil => exact .inl fun _ h => by cases h
  | cons x xs ih =>
    obtain ⟨len, opens⟩ := ok x List.mem_cons_self
    rcases tree.path_sound H x (paths x) len opens with mem | bad
    · rcases ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) with tail | ⟨y, hy, bad⟩
      · left
        intro y hy
        rcases List.mem_cons.mp hy with rfl | rest
        · exact mem
        · exact tail y rest
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, bad⟩
    · exact .inr ⟨x, List.mem_cons_self, bad⟩

/-- Each unit of a positive component inherits all possible sources.
An ineligible filled supplier in the same pool therefore refutes the
clean alternative for every positive recipient of that instrument. -/
theorem originProof_sound_against_association_root {H : Compress} (tree : AssociationTree d)
    {m : OriginMarket} {b : Fin p → OriginPartition n} {c : Fin p → OriginClearing n}
    {k : Fin p} {i : Fin n} {goods : Bool} {out : OriginCredit} {paths : OriginPaths}
    (ok : checkOriginProof H (tree.root H) d m b c k i goods out paths = true) :
    checkOriginBatch m b c = true ∧ out = issueOrigin m k (b k) (c k) i goods ∧
    0 < out.amount ∧ out.cone ≠ [] ∧
    ((∀ j, originSupplier (b k).orders (c k).fills i goods j →
      ∀ x ∈ ((b k).locked j).cone, tree.contains x = true) ∨
      ∃ x ∈ out.cone, tree.PathCollision H x (paths x)) := by
  simp only [checkOriginProof, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨batch, rfl, pos, ne, opens⟩ := ok
  refine ⟨batch, rfl, pos, ne, ?_⟩
  rcases checkCone_sound H tree _ paths opens with clean | bad
  · exact .inl fun j src x hx =>
      clean x ((issueOrigin_exact _ _ _ _ _ _ x).mpr ⟨pos, j, src, hx⟩)
  · exact .inr bad

/-- Peers may disappear or change every order, lock, origin, certificate
and fill outside the selected precommitted sub-book. Independent clearing
forces the same output on both sides. A clean cover is one such sub-book.
The witness is computed from the voluntary set, with no peer openings. -/
theorem batchOrigin_peer_taint_isolated (H : Compress) (tree : AssociationTree d)
    {m : OriginMarket} {b b' : Fin p → OriginPartition n}
    {c c' : Fin p → OriginClearing n} (k : Fin p) (i : Fin n) (goods : Bool)
    (batch : checkOriginBatch m b c = true) (other : checkOriginBatch m b' c' = true)
    (fixed : b k = b' k) (paid : 0 < (issueOrigin m k (b k) (c k) i goods).amount)
    (cover : ∃ j, originSupplier (b k).orders (c k).fills i goods j ∧
      ∃ x, x ∈ ((b k).locked j).cone)
    (clean : ∀ j, originSupplier (b k).orders (c k).fills i goods j →
      ∀ x ∈ ((b k).locked j).cone, tree.contains x = true) :
    let out := issueOrigin m k (b k) (c k) i goods
    checkOriginProof H (tree.root H) d m b c k i goods out (tree.witness H) = true ∧
    checkOriginProof H (tree.root H) d m b' c' k i goods out (tree.witness H) = true := by
  have unique : c k = c' k := by
    unfold checkOriginBatch at batch other
    have a := ((of_decide_eq_true batch).2.2 k).1
    have a' := ((of_decide_eq_true other).2.2 k).1
    rw [fixed] at a
    obtain ⟨h, h'⟩ := twoTick_unique_fills a a'
    exact (show ∀ x y : OriginClearing n, x.cert = y.cert → x.fills = y.fills → x = y from
      fun ⟨_, _⟩ ⟨_, _⟩ ht hf => by cases ht; cases hf; rfl) _ _ h h'
  intro out
  have valid : checkOriginProof H (tree.root H) d m b c k i goods out (tree.witness H) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨batch, decide_eq_true ⟨rfl, paid, ?_, ?_⟩⟩
    · obtain ⟨j, src, x, hx⟩ := cover
      have mem : x ∈ out.cone := (issueOrigin_exact _ _ _ _ _ _ x).mpr ⟨paid, j, src, hx⟩
      intro empty
      rw [empty] at mem
      cases mem
    · intro x hx
      obtain ⟨_, j, src, mem⟩ := (issueOrigin_exact _ _ _ _ _ _ x).mp hx
      exact tree.witness_verifies H x (clean j src x mem)
  refine ⟨valid, ?_⟩
  rw [checkOriginProof, other, ← fixed, ← unique]
  rw [checkOriginProof, batch] at valid
  exact valid

/-! ## Funding and reuse

Freeze the ordered locks before admitting a certificate. The host provides
the authenticated unspent ledger and atomically installs the returned
ledger and one-shot escrow. The comparison includes the vault, asset,
amount and full retained cone, even for orders with identical contents. -/

abbrev OriginLedger := OriginKey → Option OriginCredit

structure OriginEscrow (p n : Nat) where
  market : OriginMarket
  book : Fin p → OriginPartition n

@[expose] def freezeOriginBatch (m : OriginMarket) (b : Fin p → OriginPartition n)
    (live : OriginLedger) : Option (OriginEscrow p n × OriginLedger) :=
  let keys := (List.finRange p).flatMap fun k =>
    (List.finRange n).map fun i => ((b k).locked i).key
  if keys.Nodup ∧ ∀ k i, live ((b k).locked i).key = some ((b k).locked i) then
    some (⟨m, b⟩, fun key => if key ∈ keys then none else live key)
  else none

theorem originProof_spends_and_delivers {H : Compress} {root : Hash256}
    {m : OriginMarket} {b : Fin p → OriginPartition n} {c : Fin p → OriginClearing n}
    {live rest : OriginLedger} {e : OriginEscrow p n}
    {k : Fin p} {i : Fin n} {goods : Bool} {out : OriginCredit} {paths : OriginPaths}
    (freeze : freezeOriginBatch m b live = some (e, rest))
    (ok : checkOriginProof H root d e.market e.book c k i goods out paths = true) :
    (∀ s j, let l := (b s).locked j
            live l.key = some l ∧ rest l.key = none) ∧
    out.key.epoch = m.epoch ∧ out.key.partition = k.val ∧
    out.key.orderId = ((b k).orders i).order.orderId ∧ out.key.goods = goods ∧
    out.vaultId = ((b k).locked i).vaultId ∧ out.asset = m.asset goods ∧
    let r := issueFlow (c k).cert ((b k).orders i) ((c k).fills i)
    out.amount = if goods then r.1 else r.2 := by
  unfold freezeOriginBatch at freeze
  dsimp only at freeze
  split at freeze
  · next h =>
    cases freeze
    have eq := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).1
    subst out
    refine ⟨fun s j => ⟨h.2 s j, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ite_eq_left (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  · cases freeze

/-- Semantic history, independent of the association set. Only the
deduplicated list on a credit must survive at runtime. Each intermediate
credit comes from a checked clearing with its own arity and instruments. -/
inductive OriginHistory : OriginCredit → Type where
  | deposit (x : Hash256) (key : OriginKey) (vaultId : UInt64) (asset : Hash256) (amount : Nat) :
      OriginHistory ⟨key, vaultId, asset, amount, [x]⟩
  | clear {q r : Nat} (m : OriginMarket) (b : Fin q → OriginPartition r)
      (c : Fin q → OriginClearing r) (k : Fin q) (i : Fin r) (goods : Bool)
      (ok : checkOriginBatch m b c = true) (prev : ∀ j, OriginHistory ((b k).locked j)) :
      OriginHistory (issueOrigin m k (b k) (c k) i goods)

def OriginHistory.reaches (x : Hash256) : {out : OriginCredit} → OriginHistory out → Prop
  | _, .deposit y _ _ _ _ => x = y
  | _, .clear m b c k i goods _ prev =>
    0 < (issueOrigin m k (b k) (c k) i goods).amount ∧
    ∃ j, originSupplier (b k).orders (c k).fills i goods j ∧ (prev j).reaches x

/-- Exact retention for arbitrary future exclusion questions, including
a singleton banned deposit, after any number of trades and refunds. -/
theorem OriginHistory.reaches_iff {out : OriginCredit} (history : OriginHistory out)
    (x : Hash256) : history.reaches x ↔ x ∈ out.cone := by
  induction history with
  | deposit => simp only [reaches, List.mem_singleton]
  | clear m b c k i goods _ prev ih =>
    refine Iff.trans ?_ (issueOrigin_exact m k (b k) (c k) i goods x).symm
    simp only [reaches, ih]

theorem originProof_all_ancestors {H : Compress} (tree : AssociationTree d)
    {m : OriginMarket} {b : Fin p → OriginPartition n} {c : Fin p → OriginClearing n}
    {k : Fin p} {i : Fin n} {goods : Bool} {out : OriginCredit} {paths : OriginPaths}
    (history : OriginHistory out)
    (ok : checkOriginProof H (tree.root H) d m b c k i goods out paths = true) :
    (∃ x, history.reaches x) ∧
    ((∀ x, history.reaches x → tree.contains x = true) ∨
      ∃ x, history.reaches x ∧ tree.PathCollision H x (paths x)) := by
  obtain ⟨_, eq, pos, ne, covered | bad⟩ := originProof_sound_against_association_root tree ok
  · constructor
    · cases h : out.cone with
      | nil => exact (ne h).elim
      | cons x _ => exact ⟨x, (history.reaches_iff x).mpr (h ▸ List.mem_cons_self)⟩
    · left
      intro x hx
      have mem := (history.reaches_iff x).mp hx
      rw [eq] at mem
      obtain ⟨_, j, src, funding⟩ := (issueOrigin_exact _ _ _ _ _ _ _).mp mem
      exact covered j src x funding
  · obtain ⟨x, mem, collision⟩ := bad
    have path := (history.reaches_iff x).mpr mem
    exact ⟨⟨x, path⟩, .inr ⟨x, path, collision⟩⟩

/-! ## Whole-vault disclosure

A clean fill does not sanitize unrelated funds. To certify the entire
post-clear vault, the ledger supplies its authenticated residual credits
after freezing. Include every positive component issued to that vault
across all its orders and partitions, including change. -/

@[expose] def originVaultBalances (m : OriginMarket) (b : Fin p → OriginPartition n)
    (c : Fin p → OriginClearing n) (residual : List OriginCredit) (vault : UInt64) :
    List OriginCredit :=
  let issued := (List.finRange p).flatMap fun k =>
    (List.finRange n).flatMap fun i =>
      if ((b k).locked i).vaultId = vault then
        [issueOrigin m k (b k) (c k) i true, issueOrigin m k (b k) (c k) i false]
      else []
  (residual ++ issued).filter fun l => decide (l.vaultId = vault ∧ 0 < l.amount)

@[expose] def checkOriginVault (H : Compress) (root : Hash256) (depth : Nat)
    (m : OriginMarket) (b : Fin p → OriginPartition n) (c : Fin p → OriginClearing n)
    (residual : List OriginCredit) (vault : UInt64) (paths : OriginPaths) : Bool :=
  let wallet := originVaultBalances m b c residual vault
  checkOriginBatch m b c && decide (wallet ≠ [] ∧ (∀ l ∈ wallet, l.cone ≠ []) ∧
    ∀ x ∈ wallet.flatMap OriginCredit.cone, (paths x).length = depth ∧
      verifyMerklePath256 H x root (paths x) = true)

theorem originVault_all_units_sound {H : Compress} (tree : AssociationTree d)
    {m : OriginMarket} {b : Fin p → OriginPartition n} {c : Fin p → OriginClearing n}
    {residual : List OriginCredit} {vault : UInt64} {paths : OriginPaths}
    (ok : checkOriginVault H (tree.root H) d m b c residual vault paths = true) :
    let wallet := originVaultBalances m b c residual vault
    wallet ≠ [] ∧ (∀ l ∈ wallet, l.vaultId = vault ∧ 0 < l.amount ∧ l.cone ≠ []) ∧
    ((∀ l ∈ wallet, ∀ x ∈ l.cone, tree.contains x = true) ∨
      ∃ l ∈ wallet, ∃ x ∈ l.cone, tree.PathCollision H x (paths x)) := by
  intro wallet
  simp only [checkOriginVault, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, ne, funded, opens⟩ := ok
  refine ⟨ne, ?_, ?_⟩
  · intro l hl
    have h := of_decide_eq_true (List.mem_filter.mp hl).2
    exact ⟨h.1, h.2, funded l hl⟩
  · rcases checkCone_sound H tree _ paths opens with all | ⟨x, hx, bad⟩
    · exact .inl fun l hl x h => all x (List.mem_flatMap.mpr ⟨l, hl, h⟩)
    · obtain ⟨l, hl, mem⟩ := List.mem_flatMap.mp hx
      exact .inr ⟨l, hl, x, mem, bad⟩

/-! ## Two disjoint three-wallet books at tick two -/

namespace OriginExample

@[expose] def sampleMarket : OriginMarket :=
  ⟨1, 1, 6, fun goods => if goods then ⟨9,0,0,0⟩ else ⟨8,0,0,0⟩⟩

@[expose] def sampleBook (external : UInt64) (k : Fin 2) : OriginPartition 3 :=
  ⟨twoTickTieBook, fun i =>
    let o := twoTickTieBook i
    let key : OriginKey := ⟨0,k.val,UInt64.ofNat i.val,!o.order.isBuy⟩
    let a := sampleMarket.asset (!o.order.isBuy)
    let id : Hash256 := ⟨if k.val = 0 then 1 else external, UInt64.ofNat i.val,0,0⟩
    ⟨key, UInt64.ofNat (k.val * 3 + i.val), a,
      (reserveFlow o).1 + (reserveFlow o).2, [id]⟩⟩

@[expose] def sampleClear (_ : Fin 2) : OriginClearing 3 :=
  ⟨⟨2,5,1,6⟩, fun i => if i.val = 1 then 0 else 1⟩

@[expose] def sampleTree : AssociationTree 1 :=
  .node (.leaf ⟨1,0,0,0⟩) (.leaf ⟨2,0,0,0⟩)

private theorem sample_valid (peer : UInt64) :
    checkOriginBatch sampleMarket (sampleBook peer) sampleClear = true := by
  have diff : sampleMarket.asset true ≠ sampleMarket.asset false :=
    fun eq => (show (9 : UInt64) ≠ 8 by decide) (congrArg Hash256.w0 eq)
  rw [checkOriginBatch, decide_eq_true_eq]
  refine ⟨diff, ?_, fun k =>
    ⟨twoTick_tie_accepted, Nat.zero_lt_succ _, fun _ => rfl, fun i =>
      ⟨by exact (show (0 : UInt64) < 1 by decide), rfl, ?_, ?_, fun _ => List.cons_ne_nil _ _⟩⟩⟩
  · dsimp only [sampleBook]
    decide
  all_goals
    dsimp only [sampleBook, OriginCredit.balance, reserveFlow]
    cases h : (twoTickTieBook i).order.isBuy <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, diff,
        Ne.symm diff, Nat.zero_add, Nat.add_zero]

/-- One filled supplier disappears from the association set, remaining
active at the same price in the adjacent book. The protected credit to
vault 2 still opens. Supply and provenance refer to the same lock. -/
theorem batchOrigin_mixed_witness (H : Compress) :
    let tree := sampleTree
    let out := issueOrigin sampleMarket (0 : Fin 2) (sampleBook 3 0) (sampleClear 0) 2 true
    let peer := issueOrigin sampleMarket (1 : Fin 2) (sampleBook 3 1) (sampleClear 1) 2 true
    out.vaultId = 2 ∧ out.amount = 1 ∧ out.cone = [⟨1,0,0,0⟩] ∧
    peer.vaultId = 5 ∧ peer.amount = 1 ∧ peer.cone = [⟨3,0,0,0⟩] ∧ tree.contains ⟨3,0,0,0⟩ = false ∧
    originSupplier twoTickTieBook (sampleClear 0).fills 2 true 0 ∧
    checkOriginProof H (tree.root H) 1 sampleMarket (sampleBook 3) sampleClear
      0 2 true out (tree.witness H) = true ∧
    ((List.finRange 3).map fun i =>
      ((issueOrigin sampleMarket (0 : Fin 2) (sampleBook 3 0) (sampleClear 0) i true).amount : Int)).sum =
    ((List.finRange 3).map fun i =>
      (((sampleBook 3 0).locked i).balance (sampleMarket.asset true) : Int)).sum := by
  intro tree out peer
  have before := sample_valid 2
  have after := sample_valid 3
  have supplier : originSupplier twoTickTieBook (sampleClear 0).fills 2 true 0 :=
    ⟨rfl, Nat.zero_lt_succ _⟩
  have only : ∀ j, originSupplier twoTickTieBook (sampleClear 0).fills 2 true j → j = 0 := by
    unfold originSupplier
    decide
  have valid := (batchOrigin_peer_taint_isolated H tree 0 2 true before after rfl
    (by decide) ⟨0, supplier, _, List.mem_cons_self⟩ (by
      intro j src x hx
      have e := only j src
      subst j
      have eq : x = ⟨1,0,0,0⟩ := List.mem_singleton.mp hx
      rw [eq]
      exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true rfl)))).2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, supplier, valid, batchOrigin_funded after 0 true⟩
  have miss (x : UInt64) (h : x ≠ 3) :
      (⟨x,0,0,0⟩ : Hash256) ≠ ⟨3,0,0,0⟩ := fun eq => h (congrArg Hash256.w0 eq)
  dsimp only [tree, sampleTree, AssociationTree.contains]
  rw [decide_eq_false (miss 1 (by decide)), decide_eq_false (miss 2 (by decide))]
  rfl

@[expose] def sampleLedger (key : OriginKey) : Option OriginCredit :=
  let k := Fin.ofNat 2 key.partition
  let i := Fin.ofNat 3 key.orderId.toNat
  let l := (sampleBook 3 k).locked i
  if key = l.key then some l else none

private theorem sample_reads (k : Fin 2) (i : Fin 3) :
    sampleLedger ((sampleBook 3 k).locked i).key = some ((sampleBook 3 k).locked i) := by
  have address : ∀ (s : Fin 2) (j : Fin 3), let key := ((sampleBook 3 s).locked j).key
      Fin.ofNat 2 key.partition = s ∧ Fin.ofNat 3 key.orderId.toNat = j := by decide
  unfold sampleLedger
  dsimp only
  rw [(address k i).1, (address k i).2]
  exact ite_eq_left rfl

/-- End-to-end instance starting from six distinct live deposits.
After freezing both books, the clean supplier is spent. Its deposit
remains reachable through the issued credit's semantic history. -/
theorem originProof_history_witness (H : Compress) :
    let b := sampleBook 3
    let out := issueOrigin sampleMarket (0 : Fin 2) (b 0) (sampleClear 0) 2 true
    ∃ rest history, freezeOriginBatch sampleMarket b sampleLedger =
        some (⟨sampleMarket,b⟩, rest) ∧
      rest ((b 0).locked 0).key = none ∧
      checkOriginProof H (sampleTree.root H) 1 sampleMarket b sampleClear 0 2 true out
        (sampleTree.witness H) = true ∧
      (∃ x, @OriginHistory.reaches x out history) ∧
      ((∀ x, history.reaches x → sampleTree.contains x = true) ∨
       ∃ x, history.reaches x ∧ sampleTree.PathCollision H x (sampleTree.witness H x)) := by
  intro b out
  have accepted := (batchOrigin_mixed_witness H).2.2.2.2.2.2.2.2.1
  have ok := sample_valid 3
  have freeze : ∃ rest, freezeOriginBatch sampleMarket b sampleLedger =
      some (⟨sampleMarket,b⟩, rest) := by
    unfold checkOriginBatch at ok
    unfold freezeOriginBatch
    dsimp only
    rw [ite_eq_left ⟨(of_decide_eq_true ok).2.1, sample_reads⟩]
    exact ⟨_, rfl⟩
  obtain ⟨rest, frozen⟩ := freeze
  have consumed := (originProof_spends_and_delivers frozen accepted).1 0 0
  let prev (j : Fin 3) : OriginHistory ((b 0).locked j) :=
    let l := (b 0).locked j
    .deposit ⟨1,UInt64.ofNat j.val,0,0⟩ l.key l.vaultId l.asset l.amount
  let history : OriginHistory out := .clear sampleMarket b sampleClear 0 2 true ok prev
  exact ⟨rest, history, frozen, consumed.2, accepted,
    originProof_all_ancestors sampleTree history accepted⟩

/-- Buyer 2 also receives three quote units of change. The association
for the whole wallet must admit both the seller and the buyer deposit. -/
theorem originVault_change_witness (H : Compress) :
    let tree := AssociationTree.node (.leaf ⟨1,0,0,0⟩) (.leaf ⟨1,2,0,0⟩)
    let wallet := originVaultBalances sampleMarket (sampleBook 3) sampleClear [] 2
    wallet.map OriginCredit.amount = [1,3] ∧
    wallet.flatMap OriginCredit.cone = [⟨1,0,0,0⟩,⟨1,2,0,0⟩] ∧
    checkOriginVault H (tree.root H) 1 sampleMarket (sampleBook 3) sampleClear [] 2
      (tree.witness H) = true := by
  intro tree wallet
  refine ⟨rfl, rfl, Bool.and_eq_true_iff.mpr ⟨sample_valid 3,
    decide_eq_true ⟨List.cons_ne_nil _ _, ?_, ?_⟩⟩⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | tail
    · exact List.cons_ne_nil _ _
    · rcases List.mem_cons.mp tail with rfl | empty
      · exact List.cons_ne_nil _ _
      · cases empty
  · intro x hx
    apply tree.witness_verifies H x
    change x ∈ [(⟨1,0,0,0⟩ : Hash256),⟨1,2,0,0⟩] at hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true rfl))
    · have eq := List.mem_singleton.mp tail
      rw [eq]
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl))

end OriginExample

end Aurora.Protocol.DreggFiSpine

end
