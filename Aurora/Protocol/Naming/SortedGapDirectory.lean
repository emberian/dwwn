module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.ObliviousDirectoryAndProfiles
public import Aurora.Exec.KeccakDuplexMerkle.Merkle384

/-!
# Sorted gaps for the 50-byte namespace

The ordered record list induces all successor links. The ledger authenticates both
the real leaf count and the root. A client checks a single opening. The binding
argument compares each supplied path with its own canonical path, so two clients
can receive proofs at different indices.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

@[expose] public section

namespace Aurora.Protocol.Naming

open Aurora.Prelude Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakDuplexMerkle

abbrev NameLocator := ObliviousNaming
abbrev DirectoryKey := BitVec 400

def committeeSeats (threshold : Nat) : NameLocator → Nat
  | .scopedSecret .. | .scopedPublic .. => 0
  | .globalHandle .. | .webAttested .. => threshold

/-- First 50 bytes of SHAKE256 on the domain-separated name digest and a scope tag. -/
def scopedKey400 (h : Hash256) : DirectoryKey :=
  BitVec.ofNat 400 (((MlKem.prf (hash256ToBytes h).toList 0x4e).toList.take 50).foldr
    (fun byte acc => byte.toNat + 256 * acc) 0)

def locate400 (toprf : Hash256 → Option DirectoryKey) (n : NameLocator) : Option DirectoryKey :=
  match n with
  | .scopedSecret .. | .scopedPublic .. => some (scopedKey400 (nameKey n))
  | .globalHandle .. | .webAttested .. => toprf (nameKey n)

theorem locate400_routes (toprf : Hash256 → Option DirectoryKey) (n : NameLocator)
    (t : Nat) (positive : 0 < t) :
    locate400 toprf n =
      if committeeSeats t n = 0 then some (scopedKey400 (nameKey n)) else toprf (nameKey n) := by
  cases n <;> simp only [locate400, committeeSeats, Nat.ne_of_gt positive, ↓reduceIte]

def scheduleNameLease (a : Authority) (n : NameLocator) (untilTick : Nat) : Option Authority :=
  match n with
  | .globalHandle label => a.lease label untilTick
  | _ => some a

/-- Zero encodes a perpetual record. A global registration requires a future tick. -/
def leaseEnd400 (n : NameLocator) (untilTick : UInt64) : UInt64 :=
  match n with
  | .globalHandle _ => untilTick
  | _ => 0

structure Record400 where
  key : DirectoryKey
  recordSeq : UInt64
  leaseEnd : UInt64
  ek : Ek
  deriving DecidableEq

def Record400.live (r : Record400) (now : Nat) : Bool :=
  decide (r.leaseEnd = 0 ∨ now < r.leaseEnd.toNat)

def prepareRegistration400 (toprf : Hash256 → Option DirectoryKey) (n : NameLocator)
    (a : Authority) (receipt : Hash256) (untilTick : UInt64) (ek : Ek) :
    Option (Authority × Record400) := do
  let next ← scheduleNameLease a n untilTick.toNat
  guard (next.admit receipt n && MlKem.validKey ek.toList)
  let k ← locate400 toprf n
  return (next, ⟨k, 1, leaseEnd400 n untilTick, ek⟩)

theorem persistent_modes (a : Authority) (n : NameLocator) (endTick : UInt64)
    (nonGlobal : ∀ label, n ≠ .globalHandle label) :
    scheduleNameLease a n endTick.toNat = some a ∧ leaseEnd400 n endTick = 0 := by
  cases n with
  | globalHandle label => exact (nonGlobal label rfl).elim
  | _ => exact ⟨rfl, rfl⟩

/-- The keys with all bits zero or all bits one are reserved. -/
def upper400 : DirectoryKey := BitVec.ofNat 400 (2^400 - 1)

def sentinel400 : Record400 := ⟨0, 0, 0, Vector.replicate 1568 0⟩

structure Gap400 where
  record : Record400
  successor : DirectoryKey
  deriving DecidableEq

def gaps400 (prev : Record400) : List Record400 → List Gap400
  | [] => [⟨prev, upper400⟩]
  | r :: rest => ⟨prev, r.key⟩ :: gaps400 r rest

def OrderedFrom400 (lo : Nat) : List Record400 → Prop
  | [] => lo < upper400.toNat
  | r :: rest => lo < r.key.toNat ∧ OrderedFrom400 r.key.toNat rest

def PartitionsDomain400 (rows : List Record400) : Prop := OrderedFrom400 0 rows

theorem genesis400 : PartitionsDomain400 [] := by
  change 0 < upper400.toNat
  decide

def Gap400.covers (g : Gap400) (k : DirectoryKey) : Prop :=
  g.record.key.toNat ≤ k.toNat ∧ k.toNat < g.successor.toNat

def Gap400.answer (g : Gap400) (k : DirectoryKey) : Option Record400 :=
  if g.record.key = k then some g.record else none

def gapAt400 (k : DirectoryKey) (prev : Record400) : List Record400 → Gap400
  | [] => ⟨prev, upper400⟩
  | r :: rest => if k.toNat < r.key.toNat then ⟨prev, r.key⟩ else gapAt400 k r rest

private theorem gap_lower400 (prev : Record400) (rows : List Record400)
    (ordered : OrderedFrom400 prev.key.toNat rows) (g : Gap400) (mem : g ∈ gaps400 prev rows) :
    prev.key.toNat ≤ g.record.key.toNat := by
  induction rows generalizing prev with
  | nil =>
    have eq : g = ⟨prev, upper400⟩ := List.mem_singleton.mp mem
    subst g
    exact Nat.le_refl _
  | cons r rest ih =>
    obtain ⟨lt, tail⟩ := ordered
    rcases List.mem_cons.mp mem with eq | later
    · subst g
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_lt lt) (ih r tail later)

private theorem gap_unique400 (prev : Record400) (rows : List Record400)
    (ordered : OrderedFrom400 prev.key.toNat rows) (k : DirectoryKey)
    (g : Gap400) (mem : g ∈ gaps400 prev rows) (hit : g.covers k) :
    g = gapAt400 k prev rows := by
  induction rows generalizing prev with
  | nil => exact List.mem_singleton.mp mem
  | cons r rest ih =>
    obtain ⟨_, tail⟩ := ordered
    rw [gapAt400]
    rcases List.mem_cons.mp mem with eq | later
    · subst g
      exact (ite_eq_left hit.2).symm
    · have lower := Nat.le_trans (gap_lower400 r rest tail g later) hit.1
      rw [ite_eq_right (Nat.not_lt_of_ge lower)]
      exact ih r tail later

private theorem gap_exists400 (prev : Record400) (rows : List Record400) (k : DirectoryKey)
    (low : prev.key.toNat ≤ k.toNat) (high : k.toNat < upper400.toNat) :
    gapAt400 k prev rows ∈ gaps400 prev rows ∧ (gapAt400 k prev rows).covers k := by
  induction rows generalizing prev with
  | nil => exact ⟨List.mem_cons_self, low, high⟩
  | cons r rest ih =>
    rw [gapAt400, gaps400]
    split
    · rename_i before
      exact ⟨List.mem_cons_self, low, before⟩
    · rename_i later
      obtain ⟨mem, cover⟩ := ih r (Nat.le_of_not_lt later)
      exact ⟨List.mem_cons_of_mem _ mem, cover⟩

/-- The left endpoint is a hit and the open interior supplies a proof of absence. -/
theorem PartitionsDomain400.unique {rows : List Record400} (sorted : PartitionsDomain400 rows)
    (k : DirectoryKey) (inside : 0 < k.toNat ∧ k.toNat < upper400.toNat) :
    ∃ g ∈ gaps400 sentinel400 rows, g.covers k ∧
      ∀ g' ∈ gaps400 sentinel400 rows, g'.covers k → g' = g := by
  obtain ⟨mem, cover⟩ := gap_exists400 sentinel400 rows k (Nat.le_of_lt inside.1) inside.2
  exact ⟨_, mem, cover, gap_unique400 sentinel400 rows sorted k⟩

/-! ## Registration, signed replacement and expiry -/

/-- Insert a new left endpoint or replace its record without changing the key set. -/
def put400 (r : Record400) : List Record400 → List Record400
  | [] => [r]
  | x :: xs =>
    if r.key.toNat < x.key.toNat then r :: x :: xs
    else if r.key = x.key then r :: xs
    else x :: put400 r xs

private theorem put_ordered400 (r : Record400) (rows : List Record400) (lo : Nat)
    (ordered : OrderedFrom400 lo rows) (low : lo < r.key.toNat) (high : r.key.toNat < upper400.toNat) :
    OrderedFrom400 lo (put400 r rows) := by
  induction rows generalizing lo with
  | nil => exact ⟨low, high⟩
  | cons x xs ih =>
    obtain ⟨lt, tail⟩ := ordered
    rw [put400]
    split
    · rename_i before
      exact ⟨low, before, tail⟩
    · rename_i later
      split
      · rename_i same
        exact ⟨low, by rw [same]; exact tail⟩
      · rename_i ne
        have ne' : r.key.toNat ≠ x.key.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
        exact ⟨lt, ih x.key.toNat tail (by omega)⟩

theorem put400_mem (r : Record400) (rows : List Record400) : r ∈ put400 r rows := by
  induction rows with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [put400]
    split
    · exact List.mem_cons_self
    · split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ih

theorem put400_preserves_other {x : Record400} {rows : List Record400} (mem : x ∈ rows)
    (r : Record400) (other : r.key ≠ x.key) : x ∈ put400 r rows := by
  induction rows with
  | nil => contradiction
  | cons y ys ih =>
    rw [put400]
    split
    · exact List.mem_cons_of_mem _ mem
    · split
      · rename_i eq
        rcases List.mem_cons.mp mem with h | h
        · exact (other (eq.trans (congrArg Record400.key h.symm))).elim
        · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp mem with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons_of_mem _ (ih h)

/-- The authorization verifier receives both full records, including the new sequence
and encapsulation key. The comparison in natural numbers rejects counter wrap. -/
def refresh400 (authorize : Record400 → Record400 → ByteArray → Bool)
    (rows : List Record400) (next : Record400) (proof : ByteArray) : Option (List Record400) :=
  match rows.find? (fun r => r.key == next.key) with
  | none => none
  | some old =>
    if authorize old next proof = true ∧ next.recordSeq.toNat = old.recordSeq.toNat + 1 ∧
        next.leaseEnd = old.leaseEnd ∧ 0 < next.key.toNat ∧ next.key.toNat < upper400.toNat ∧
        MlKem.validKey next.ek.toList = true then some (put400 next rows)
    else none

theorem refresh400_monotone (authorize : Record400 → Record400 → ByteArray → Bool)
    (rows rows' : List Record400) (next : Record400) (proof : ByteArray)
    (sorted : PartitionsDomain400 rows) (ok : refresh400 authorize rows next proof = some rows') :
    PartitionsDomain400 rows' ∧ next ∈ rows' ∧
    ∃ old ∈ rows, old.key = next.key ∧ authorize old next proof = true ∧
      next.recordSeq.toNat = old.recordSeq.toNat + 1 ∧ next.leaseEnd = old.leaseEnd := by
  unfold refresh400 at ok
  split at ok
  · contradiction
  · rename_i old found
    split at ok
    · rename_i conditions
      cases ok
      obtain ⟨auth, seq, lease, lo, hi, _⟩ := conditions
      have sameKey := List.find?_some found
      exact ⟨put_ordered400 next rows 0 sorted lo hi, put400_mem _ _,
        old, List.mem_of_find?_eq_some found, eq_of_beq sameKey, auth, seq, lease⟩
    · contradiction

private theorem lower_bound400 (rows : List Record400) (a b : Nat) (le : a ≤ b)
    (ordered : OrderedFrom400 b rows) : OrderedFrom400 a rows := by
  cases rows with
  | nil => exact Nat.lt_of_le_of_lt le ordered
  | cons r rs => exact ⟨Nat.lt_of_le_of_lt le ordered.1, ordered.2⟩

/-- Expiring a global lease merges the two adjacent gaps. -/
def expire400 (now : Nat) (rows : List Record400) := rows.filter (·.live now)

private theorem expire_ordered400 (now lo : Nat) (rows : List Record400)
    (ordered : OrderedFrom400 lo rows) : OrderedFrom400 lo (expire400 now rows) := by
  induction rows generalizing lo with
  | nil => exact ordered
  | cons x xs ih =>
    obtain ⟨lt, tail⟩ := ordered
    have rest := ih x.key.toNat tail
    simp only [expire400, List.filter_cons]
    split
    · exact ⟨lt, rest⟩
    · exact lower_bound400 _ _ _ (Nat.le_of_lt lt) rest

theorem expire400_preserves (now : Nat) (rows : List Record400)
    (sorted : PartitionsDomain400 rows) :
    PartitionsDomain400 (expire400 now rows) ∧
    ∀ r ∈ rows, r.leaseEnd = 0 → r ∈ expire400 now rows := by
  refine ⟨expire_ordered400 now 0 rows sorted, ?_⟩
  intro r mem h
  exact List.mem_filter.mpr ⟨mem, decide_eq_true (.inl h)⟩

/-! ## Light client verification -/

def Gap400.frame (g : Gap400) : ByteArray :=
  (0x47 :: (leBytes 50 g.record.key.toNat ++ leBytes 50 g.successor.toNat ++
    leBytes 8 g.record.recordSeq.toNat ++ leBytes 8 g.record.leaseEnd.toNat ++
    g.record.ek.toList)).toByteArray

theorem Gap400.frame_injective {a b : Gap400} (h : a.frame = b.frame) : a = b := by
  simp only [Gap400.frame, List.toByteArray_inj, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨key, h⟩ := leBytes_cancel h a.record.key.isLt b.record.key.isLt
  obtain ⟨succ, h⟩ := leBytes_cancel h a.successor.isLt b.successor.isLt
  obtain ⟨seq, h⟩ := leBytes_cancel h a.record.recordSeq.toNat_lt b.record.recordSeq.toNat_lt
  obtain ⟨exp, h⟩ := leBytes_cancel h a.record.leaseEnd.toNat_lt b.record.leaseEnd.toNat_lt
  obtain ⟨⟨_, _, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _, _⟩, _⟩ := b
  rw [Gap400.mk.injEq, Record400.mk.injEq]
  exact ⟨⟨BitVec.eq_of_toNat_eq key, UInt64.toNat_inj.mp seq, UInt64.toNat_inj.mp exp,
    Vector.toList_inj.mp h⟩, BitVec.eq_of_toNat_eq succ⟩

def Gap400.digest (g : Gap400) := framed384Bytes g.frame

structure DirectoryHeader400 where
  count : Nat
  root : Digest384

structure Opening400 where
  gap : Gap400
  index : Nat
  path : List MerkleStep384

/-- The level array is padded only after the real gaps. The count excludes padding. -/
def padded400 (gs : List Gap400) : Array Digest384 :=
  (gs.map Gap400.digest).toArray ++
    Array.replicate (2 ^ (gs.length.log2 + 1) - gs.length) default

def header400 (gs : List Gap400) : DirectoryHeader400 :=
  ⟨gs.length, (buildMerkleTree384 (padded400 gs)).root⟩

def publish400 (rows : List Record400) : DirectoryHeader400 :=
  header400 (gaps400 sentinel400 rows)

def opening400 (gs : List Gap400) (i : Nat) (hi : i < gs.length) : Opening400 :=
  ⟨gs[i], i, extractMerklePath384 (buildMerkleTree384 (padded400 gs)) i⟩

def directions400 : Nat → Nat → List Bool
  | 0, _ => []
  | h+1, i => decide (i % 2 = 0) :: directions400 h (i / 2)

def verify400 (h : DirectoryHeader400) (k : DirectoryKey) (o : Opening400) : Bool :=
  decide (o.index < h.count ∧ 0 < k.toNat ∧ k.toNat < upper400.toNat ∧
    o.gap.record.key.toNat ≤ k.toNat ∧ k.toNat < o.gap.successor.toNat ∧
    o.path.map MerkleStep384.isRight = directions400 (h.count.log2 + 1) o.index) &&
  verifyMerklePath384 defaultCompress384 o.gap.digest h.root o.path

private theorem padded400_size (gs : List Gap400) :
    (padded400 gs).size = 2 ^ (gs.length.log2 + 1) := by
  have h : gs.length < 2 ^ (gs.length.log2 + 1) := Nat.lt_log2_self
  simp only [padded400, Array.size_append, List.size_toArray, List.length_map, Array.size_replicate]
  exact Nat.add_sub_of_le (Nat.le_of_lt h)

private theorem dirs400 (h : Nat) (level : Nat → Digest384) (i : Nat) :
    (path384 h level i).map MerkleStep384.isRight = directions400 h i := by
  induction h generalizing level i with
  | zero => rfl
  | succ h ih =>
    rw [path384, List.map_cons, directions400, ih]
    by_cases even : i % 2 = 0
    · rw [ite_eq_left even, decide_eq_true even]
    · rw [ite_eq_right even, decide_eq_false even]

private theorem opening400_correct (gs : List Gap400) (i : Nat) (hi : i < gs.length) :
    let o := opening400 gs i hi
    o.path.map MerkleStep384.isRight = directions400 (gs.length.log2 + 1) i ∧
    verifyMerklePath384 defaultCompress384 gs[i].digest (header400 gs).root o.path = true := by
  intro o
  constructor
  · simp only [o, opening400, extractMerklePath384, buildMerkleTree384, dirs400, padded400_size,
      Nat.log2_two_pow]
  · have hp : i < (padded400 gs).size := by
      rw [padded400_size]
      exact Nat.lt_trans hi Nat.lt_log2_self
    have hmap : i < (gs.map Gap400.digest).toArray.size := by
      simpa only [List.size_toArray, List.length_map] using hi
    have atIndex : (padded400 gs)[i] = gs[i].digest := by
      exact (Array.getElem_append_left
        (ys := Array.replicate (2 ^ (gs.length.log2 + 1) - gs.length) default)
        (h := hp) hmap).trans ((List.getElem_toArray hmap).trans (List.getElem_map Gap400.digest))
    have ok := extractMerklePath384_verifies (padded400 gs) (gs.length.log2 + 1)
      i (padded400_size gs) hp
    rw [atIndex] at ok
    exact ok

theorem verified_gap_exists (rows : List Record400) (k : DirectoryKey)
    (inside : 0 < k.toNat ∧ k.toNat < upper400.toNat) :
    ∃ o, verify400 (publish400 rows) k o = true := by
  let gs := gaps400 sentinel400 rows
  obtain ⟨mem, cover⟩ := gap_exists400 sentinel400 rows k (Nat.le_of_lt inside.1) inside.2
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  change i < gs.length at hi
  have covers : gs[i].covers k := by
    rw [show gs[i] = gapAt400 k sentinel400 rows from eq]
    exact cover
  obtain ⟨dirs, ok⟩ := opening400_correct gs i hi
  exact ⟨opening400 gs i hi, Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨hi, inside.1, inside.2, covers.1, covers.2, dirs⟩, ok⟩⟩

/-- The two preimages must come from the submitted proof and the canonical
opening at the submitted index. -/
def DirectoryCollision400 (gs : List Gap400) (o : Opening400) : Prop :=
  ∃ h : o.index < gs.length,
    let q := opening400 gs o.index h
    (o.gap.frame ≠ q.gap.frame ∧ o.gap.digest = q.gap.digest) ∨
    CollisionBetween defaultCompress384
      (merkleInputs MerkleStep384.isRight MerkleStep384.sibling defaultCompress384
        o.gap.digest o.path)
      (merkleInputs MerkleStep384.isRight MerkleStep384.sibling defaultCompress384
        q.gap.digest q.path)

theorem verify400_sound (rows : List Record400) (sorted : PartitionsDomain400 rows)
    (k : DirectoryKey) (o : Opening400) (ok : verify400 (publish400 rows) k o = true) :
    o.gap = gapAt400 k sentinel400 rows ∨
      DirectoryCollision400 (gaps400 sentinel400 rows) o := by
  let gs := gaps400 sentinel400 rows
  obtain ⟨bounds, proof⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi, _, _, lo, up, dirs⟩ := of_decide_eq_true bounds
  change o.index < gs.length at hi
  obtain ⟨correctDirs, correctPath⟩ := opening400_correct gs o.index hi
  have binding := verifyMerklePath_binding_on_paths MerkleStep384.isRight MerkleStep384.sibling
    digest384Eq digest384Eq_eq_true_iff defaultCompress384 o.gap.digest gs[o.index].digest
    (header400 gs).root o.path (opening400 gs o.index hi).path
    (dirs.trans correctDirs.symm) proof correctPath
  rcases binding with equal | collision
  · by_cases same : o.gap.frame = gs[o.index].frame
    · have mem : o.gap ∈ gs := by
        rw [Gap400.frame_injective same]
        exact List.getElem_mem _
      exact .inl (gap_unique400 sentinel400 rows sorted k o.gap mem ⟨lo, up⟩)
    · exact .inr ⟨hi, .inl ⟨same, equal⟩⟩
  · exact .inr ⟨hi, .inr collision⟩

/-- Against one honestly published sorted directory, two verified openings for a key show the
same gap unless one of them exhibits a collision. Two clients shown different headers are outside
this statement: agreement on the header is the settled layer's job. -/
theorem verify400_answer_unique (rows : List Record400) (sorted : PartitionsDomain400 rows)
    (k : DirectoryKey) (a b : Opening400)
    (ha : verify400 (publish400 rows) k a = true) (hb : verify400 (publish400 rows) k b = true) :
    a.gap = b.gap ∨ DirectoryCollision400 (gaps400 sentinel400 rows) a ∨
      DirectoryCollision400 (gaps400 sentinel400 rows) b := by
  rcases verify400_sound rows sorted k a ha with x | x
  · rcases verify400_sound rows sorted k b hb with y | y
    · exact .inl (x.trans y.symm)
    · exact .inr (.inr y)
  · exact .inr (.inl x)

/-- The client retains the local petname book and the clear query key.
Only an authenticated absence yields the inner empty option. -/
def resolve400 (book : PetnameBook) (a : Authority) (receipt : Hash256)
    (toprf : Hash256 → Option DirectoryKey) (n : NameLocator) (header : DirectoryHeader400)
    (query : DirectoryKey → Option Opening400) : Option (Option Record400) := do
  guard (book.allows n && a.admit receipt n)
  let k ← locate400 toprf n
  let o ← query k
  guard (verify400 header k o)
  match o.gap.answer k with
  | none => some none
  | some r =>
    if r.live a.wheel.nowTick && MlKem.validKey r.ek.toList &&
        (book.owner (nameKey n)).all (fun pin => pin == sha3_256Bytes ⟨r.ek.toArray⟩)
    then some (some r)
    else none

private theorem guard_bind_eq {p : Prop} [Decidable p] {α : Type} (f : Unit → Option α) :
    (guard p : Option Unit).bind f = if p then f () else none := by
  by_cases h : p
  · rw [ite_eq_left h]
    simp only [guard, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    simp only [guard, ite_eq_right h]
    rfl

/-- A client's resolution against an honestly published sorted directory. The opening it used is
the directory's gap at the located key unless it exhibits a collision, the answer is that gap's
answer (so an empty answer is an authenticated absence), and a returned record is live. -/
theorem resolve400_sound (book : PetnameBook) (a : Authority) (receipt : Hash256)
    (toprf : Hash256 → Option DirectoryKey) (n : NameLocator) (rows : List Record400)
    (sorted : PartitionsDomain400 rows) (query : DirectoryKey → Option Opening400)
    (ans : Option Record400)
    (run : resolve400 book a receipt toprf n (publish400 rows) query = some ans) :
    ∃ k o, locate400 toprf n = some k ∧ query k = some o ∧
      (o.gap = gapAt400 k sentinel400 rows ∨ DirectoryCollision400 (gaps400 sentinel400 rows) o) ∧
      o.gap.answer k = ans ∧ ∀ r, ans = some r → r.live a.wheel.nowTick = true := by
  cases hg : (book.allows n && a.admit receipt n) with
  | false => simp [resolve400, guard_bind_eq, hg] at run
  | true =>
  cases hk : locate400 toprf n with
  | none => simp [resolve400, guard_bind_eq, hg, hk] at run
  | some k =>
  cases ho : query k with
  | none => simp [resolve400, guard_bind_eq, hg, hk, ho] at run
  | some o =>
  cases hv : verify400 (publish400 rows) k o with
  | false => simp [resolve400, guard_bind_eq, hg, hk, ho, hv] at run
  | true =>
  refine ⟨k, o, rfl, ho, verify400_sound rows sorted k o hv, ?_⟩
  cases ha : o.gap.answer k with
  | none =>
    simp [resolve400, guard_bind_eq, hg, hk, ho, hv, ha] at run
    subst run
    exact ⟨rfl, fun _ h => nomatch h⟩
  | some r =>
    cases hl : r.live a.wheel.nowTick with
    | false => simp_all [resolve400, guard_bind_eq]
    | true =>
      simp [resolve400, guard_bind_eq, hg, hk, ho, hv, ha, hl] at run
      obtain ⟨_, rfl⟩ := run
      exact ⟨rfl, fun r' h => by cases h; exact hl⟩

/-! ## Forced registration

The ordered input queue and its enqueue times come from the settled layer.
An authorization proof binds the complete registration, including lease policy
and the encapsulation key. A batch always processes every mature item.
-/

structure ForcedRegistration400 where
  enqueued : Nat
  record : Record400
  proof : ByteArray

inductive Refusal400 where
  | invalidProof | sentinel | wrongSequence | expired | occupied
  deriving DecidableEq

abbrev RegistrationCheck400 := ForcedRegistration400 → Bool

def refusal400 (check : RegistrationCheck400) (now : Nat) (rows : List Record400)
    (item : ForcedRegistration400) : Option Refusal400 :=
  if check item = false then some .invalidProof
  else if ¬(0 < item.record.key.toNat ∧ item.record.key.toNat < upper400.toNat) then some .sentinel
  else if item.record.recordSeq ≠ 1 then some .wrongSequence
  else if item.record.live now = false then some .expired
  else if rows.any (fun x => item.record.key == x.key) then some .occupied
  else none

private theorem registration400_valid (check : RegistrationCheck400) (now : Nat)
    (rows : List Record400) (item : ForcedRegistration400)
    (ok : refusal400 check now rows item = none) :
    (0 < item.record.key.toNat ∧ item.record.key.toNat < upper400.toNat) ∧
    item.record.recordSeq = 1 ∧ ∀ x ∈ rows, item.record.key ≠ x.key := by
  unfold refusal400 at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i interior
  split at ok
  · contradiction
  rename_i seq
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i fresh
  refine ⟨Decidable.not_not.mp interior, Decidable.not_not.mp seq, ?_⟩
  intro x mem eq
  exact fresh (List.any_eq_true.mpr ⟨x, mem, beq_iff_eq.mpr eq⟩)

abbrev Receipt400 := ForcedRegistration400 × Refusal400

def registerBatch400 (check : RegistrationCheck400) (now : Nat) (rows : List Record400) :
    List ForcedRegistration400 → List Record400 × List Receipt400
  | [] => (rows, [])
  | item :: rest =>
    match refusal400 check now rows item with
    | none => registerBatch400 check now (put400 item.record rows) rest
    | some reason =>
      let result := registerBatch400 check now rows rest
      (result.1, (item, reason) :: result.2)

theorem registerBatch400_sound (check : RegistrationCheck400) (now : Nat)
    (rows : List Record400) (items : List ForcedRegistration400)
    (sorted : PartitionsDomain400 rows) :
    let result := registerBatch400 check now rows items
    PartitionsDomain400 result.1 ∧ (∀ x ∈ rows, x ∈ result.1) ∧
    ∀ item ∈ items, (item.record ∈ result.1 ∧ item.record.recordSeq = 1) ∨
      ∃ reason, (item, reason) ∈ result.2 := by
  induction items generalizing rows with
  | nil => exact ⟨sorted, fun _ mem => mem, fun _ mem => nomatch mem⟩
  | cons item rest ih =>
    rw [registerBatch400]
    cases h : refusal400 check now rows item with
    | none =>
      obtain ⟨⟨lo, hi⟩, seq, fresh⟩ := registration400_valid check now rows item h
      obtain ⟨partition, kept, settles⟩ := ih (put400 item.record rows)
        (put_ordered400 item.record rows 0 sorted lo hi)
      refine ⟨partition, fun x mem => kept x (put400_preserves_other mem _ (fresh x mem)), ?_⟩
      intro req mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst req
        exact .inl ⟨kept _ (put400_mem _ _), seq⟩
      · exact settles req tail
    | some reason =>
      obtain ⟨partition, kept, settles⟩ := ih rows sorted
      refine ⟨partition, kept, ?_⟩
      intro req mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst req
        exact .inr ⟨reason, List.mem_cons_self⟩
      · rcases settles req tail with landed | ⟨why, refused⟩
        · exact .inl landed
        · exact .inr ⟨why, List.mem_cons_of_mem _ refused⟩

structure SealedDirectory400 where
  rows : List Record400
  pending : List ForcedRegistration400
  refusals : List Receipt400

/-- Filtering the entire queue also handles unsorted enqueue timestamps. -/
def sealDirectory400 (check : RegistrationCheck400) (forceWindow now : Nat)
    (rows : List Record400) (queue : List ForcedRegistration400) : SealedDirectory400 :=
  let due := queue.filter (fun item => decide (item.enqueued + forceWindow ≤ now))
  let result := registerBatch400 check now (expire400 now rows) due
  ⟨result.1, queue.filter (fun item => decide (now < item.enqueued + forceWindow)), result.2⟩

theorem forceWindow_drain (check : RegistrationCheck400) (forceWindow now : Nat)
    (rows : List Record400) (queue : List ForcedRegistration400) (sorted : PartitionsDomain400 rows) :
    let sealed := sealDirectory400 check forceWindow now rows queue
    PartitionsDomain400 sealed.rows ∧
    (∀ item ∈ sealed.pending, now < item.enqueued + forceWindow) ∧
    ∀ item ∈ queue, item.enqueued + forceWindow ≤ now →
      ((item.record ∈ sealed.rows ∧ item.record.recordSeq = 1) ∨
       ∃ reason, (item, reason) ∈ sealed.refusals) := by
  let due := queue.filter (fun item => decide (item.enqueued + forceWindow ≤ now))
  obtain ⟨partition, _, settled⟩ := registerBatch400_sound check now (expire400 now rows)
    due (expire400_preserves now rows sorted).1
  exact ⟨partition, fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2,
    fun item mem age => settled item (List.mem_filter.mpr ⟨mem, decide_eq_true age⟩)⟩

/-- The request at age four lands beside two existing endpoints. The query
just below the first endpoint is covered by the sentinel. -/
theorem high_key_and_forced_registration400 :
    let rec17 : Record400 := ⟨17, 1, 0, Vector.replicate 1568 0⟩
    let high := {rec17 with key := BitVec.ofNat 400 (2^399 + 13)}
    let rows := put400 high (put400 rec17 [])
    let rotated := put400 {rec17 with recordSeq := 2} rows
    let item : ForcedRegistration400 := ⟨7, {rec17 with key := 18}, ByteArray.empty⟩
    let later := {item with enqueued := 8}
    let sealed := sealDirectory400 (fun _ => true) 4 11 rotated [later, item]
    OrderedFrom400 0 sealed.rows ∧
      (gapAt400 16 sentinel400 rows).answer 16 = none ∧
      (gapAt400 17 sentinel400 sealed.rows).record.recordSeq = 2 ∧
      (gapAt400 18 sentinel400 sealed.rows).successor = high.key ∧
      sealed.pending = [later] ∧ sealed.refusals = [] := by
  intro rec17 high rows rotated item later sealed
  have sorted : OrderedFrom400 0 rotated := by
    refine ⟨by decide +revert, by decide +revert, ?_⟩
    change high.key.toNat < upper400.toNat
    decide +revert
  exact ⟨(forceWindow_drain (fun _ => true) 4 11 rotated [later, item] sorted).1,
    rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Protocol.Naming
end
