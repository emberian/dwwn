module

public import Aurora.Exec.WhirOracle384
public import Aurora.Exec.KeccakDuplexMerkle.Merkle256AndSteiner
public import Aurora.Proof.MerkleLog

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (Payload)
open Aurora.Exec.Scaled384 (rowHashSalted)
open Aurora.Proof.QromDuplex

attribute [local instance] decideDigest384

/-- A salted leaf observation `(salt, row)` made before the first public draw. -/
abbrev SaltedRow := Digest384 × Payload

@[inline, expose] def saltedRowHash (sr : SaltedRow) : Digest384 :=
  rowHashSalted sr.1 sr.2

/-- The two classes of oracle inputs observed before the first public draw.
A log of compression calls alone only recovers leaf digests. The separate
salted leaf log is required to recover field symbols. Neither log is proof data. -/
structure PreChallenge384 where
  compressions : HashLog384
  rows : List SaltedRow
  deriving Inhabited

namespace PreChallenge384

/-- Take both observations at the same chronological cutoff. -/
abbrev Query := Sum (Digest384 × Digest384) SaltedRow

@[expose] def before (queries : List Query) (cut : Nat) : PreChallenge384 :=
  let pre := queries.take cut
  ⟨pre.filterMap Sum.getLeft?,pre.filterMap Sum.getRight?⟩

theorem before_append (pre later : List Query) :
    before (pre ++ later) pre.length = before pre pre.length := by
  simp only [before, List.take_left, List.take_length]

/-- Replayable oracle observations for a commitment produced by the flat heap. -/
@[expose] def ofOracle (o : Scaled384.Oracle) : PreChallenge384 :=
  ⟨o.tree.calls,(List.range (2^o.tree.height)).map fun i => (o.salt i, o.row i)⟩

end PreChallenge384

private theorem getD_of_lt {α : Type} (xs : Array α) (i : Nat) (d : α) (h : i < xs.size) :
    xs.getD i d = xs[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

namespace PrefixIndex

/-! Index the two classes of inputs by the low word of their digest. Full
digest equality resolves each bucket. Buckets preserve the original log
order, including for repeated addresses and noninjective hash functions.
All hashes are evaluated once during construction. -/

abbrev Buckets (α : Type) := Array (List (Digest384 × α))

variable {α : Type}

@[expose] def slot (capacity : Nat) (key : Digest384) := key.w0.toNat % capacity

@[expose] def index (hash : α → Digest384) (cap : Nat) (xs : List α) : Buckets α :=
  xs.foldr (fun x acc =>
    let k := hash x
    acc.modify (slot cap k) ((k,x) :: ·)) (Array.replicate cap [])

@[expose] def lookup (b : Buckets α) (key : Digest384) : Option α :=
  ((b.getD (slot b.size key) []).find? (fun e => decide (e.1 = key))).map Prod.snd

theorem index_size (hash : α → Digest384) (cap : Nat) (xs : List α) :
    (index hash cap xs).size = cap := by
  unfold index
  induction xs with
  | nil => exact Array.size_replicate
  | cons x xs ih => rw [List.foldr_cons, Array.size_modify, ih]

theorem lookup_index (hash : α → Digest384) (cap : Nat) (pos : 0 < cap)
    (xs : List α) (key : Digest384) :
    lookup (index hash cap xs) key = xs.find? (fun x => decide (hash x = key)) := by
  have lt : slot cap key < cap := Nat.mod_lt _ pos
  unfold lookup
  induction xs with
  | nil =>
    rw [index_size, getD_of_lt _ _ _ (by rw [index_size]; exact lt)]
    simp only [index, List.foldr_nil, Array.getElem_replicate, List.find?_nil, Option.map_none]
  | cons x xs ih =>
    rw [index_size, getD_of_lt _ _ _ (by rw [index_size]; exact lt)] at ih ⊢
    have split : index hash cap (x::xs) = (index hash cap xs).modify (slot cap (hash x)) ((hash x,x) :: ·) := rfl
    simp only [split]
    rw [Array.getElem_modify, List.find?_cons]
    cases eq : decide (hash x = key) with
    | true =>
      have e := of_decide_eq_true eq
      rw [ite_eq_left (congrArg (slot cap) e),List.find?_cons]
      dsimp only
      rw [eq]
      rfl
    | false =>
      split
      · rw [List.find?_cons]
        dsimp only
        rw [eq]
        exact ih
      · exact ih

abbrev Node := Digest384 × Digest384

/-- Read all requested levels from the same frozen prefix. Direction bits
are in leaf-to-root order, as on a Merkle path. -/
@[expose] def walk (b : Buckets Node) (root : Digest384) : List Bool → Option Digest384
  | [] => some root
  | bit :: rest => do
    let p ← walk b root rest
    let pair ← lookup b p
    return if bit then pair.1 else pair.2

@[expose] def parents (log : HashLog384) :=
  index (fun p : Node => keccakCompress384 p.1 p.2) (log.length+1) log

theorem walk_eq (log : HashLog384) (root : Digest384) (bits : List Bool) :
    walk (parents log) root bits =
      extractPreChallengeLeaf384 keccakCompress384 log root bits := by
  unfold extractPreChallengeLeaf384
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [walk, ih, extractPrefixOpening]
    cases ex : extractPrefixOpening MerkleStep384.mk keccakCompress384 log root bits with
    | none => rfl
    | some pair =>
      obtain ⟨p,path⟩ := pair
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, parents,
        lookup_index _ _ (Nat.zero_lt_succ _)]
      cases log.find? (fun e => decide (keccakCompress384 e.1 e.2 = p)) with
      | none => rfl
      | some input => cases b <;> rfl

end PrefixIndex

namespace PreChallenge384

/-- Recover the salted leaf `(salt, row)` at output address `i`. -/
@[expose] def saltedRowAt (log : PreChallenge384) (root : Digest384) (h i : Nat) :
    Option SaltedRow :=
  let leaf := extractPreChallengeLeaf384 keccakCompress384 log.compressions root
    (heapDirections h (2^h+i))
  leaf.bind fun d => log.rows.find? (fun sr => decide (saltedRowHash sr = d))

/-- Project the row payload from the recovered salted leaf. -/
@[expose] def rowAt (log : PreChallenge384) (root : Digest384) (h i : Nat) : Option Payload :=
  (saltedRowAt log root h i).map Prod.snd

open PrefixIndex

/-- A missing leaf or intermediate preimage remains an erasure. -/
@[expose] def snapshot (log : PreChallenge384) (root : Digest384) (h : Nat) :
    Array (Option Payload) :=
  let b := parents log.compressions
  let a := index saltedRowHash (log.rows.length+1) log.rows
  ((List.range (2^h)).map fun i =>
    ((walk b root (heapDirections h (2^h+i))).bind (lookup a)).map Prod.snd).toArray

theorem snapshot_size (log : PreChallenge384) (root : Digest384) (h : Nat) :
    (snapshot log root h).size = 2^h := by
  simp only [snapshot, List.size_toArray, List.length_map, List.length_range]

theorem snapshot_get (log : PreChallenge384) (root : Digest384) (h i : Nat)
    (hi : i < 2^h) :
    (snapshot log root h).getD i none = rowAt log root h i := by
  rw [getD_of_lt _ _ _ (by rw [snapshot_size]; exact hi)]
  simp only [snapshot, List.getElem_toArray, List.getElem_map, List.getElem_range,
    walk_eq, rowAt, saltedRowAt]
  exact congrArg (fun g => ((extractPreChallengeLeaf384 keccakCompress384 log.compressions root
    (heapDirections h (2^h+i))).bind g).map Prod.snd)
    (funext (lookup_index saltedRowHash _ (Nat.zero_lt_succ log.rows.length) log.rows))

/-- A recovered row names both a salted leaf hash input and an actual
prefix-only Merkle reconstruction of that hash at this exact address. -/
theorem rowAt_sound (log : PreChallenge384) (root : Digest384) (h i : Nat)
    (r : Payload) (ok : rowAt log root h i = some r) :
    ∃ salt, (salt, r) ∈ log.rows ∧
    extractPreChallengeLeaf384 keccakCompress384 log.compressions root
      (heapDirections h (2^h+i)) = some (rowHashSalted salt r) := by
  obtain ⟨⟨salt, r'⟩, hsr, eqr⟩ := Option.map_eq_some_iff.mp ok
  dsimp only at eqr
  subst r'
  obtain ⟨d,hd,hr⟩ := Option.bind_eq_some_iff.mp hsr
  have found := List.find?_some hr
  have eq : saltedRowHash (salt, r) = d := of_decide_eq_true found
  exact ⟨salt, List.mem_of_find?_eq_some hr, hd.trans (congrArg some eq.symm)⟩

end PreChallenge384
end Aurora.Exec.Circuit384

end
