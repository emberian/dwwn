module

public import Aurora.Exec.FlatHeap384

/-!
# Bottom-up 384-bit Steiner multiproofs

A queue entry is a one-based heap position and a digest. Adjacent siblings
share a compression. A singleton consumes the next proof word. The reverse
queue of parents becomes the next layer. No path reconstruction is needed.

The verifier runs with recording disabled. Its recording instance supplies
the exact inputs for the binding theorem, without allocating a log in normal
use. Both modes run the same queue transitions.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle

structure SteinerMultiproof384 where
  height : Nat
  indices : Array Nat
  auxHashes : Array Digest384
  deriving Inhabited, Repr, DecidableEq

namespace Steiner384

abbrev Entry := Nat × Digest384
abbrev Call := Digest384 × Digest384
abbrev Hash := Digest384 → Digest384 → Digest384

/-- Check the canonical query order in linear time, including the upper bound. -/
@[expose] def ordered (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, i :: is => lo ≤ i && i < n && ordered n (i+1) is

@[inline, expose] def paired (p : Nat) (xs : List Entry) : Bool :=
  p % 2 == 0 && (xs.headD (0, default)).1 == p+1

@[inline, expose] def sibling (p : Nat) : Nat :=
  if p % 2 = 0 then p+1 else p-1

@[inline, expose] def inputs (p : Nat) (x y : Digest384) : Call :=
  if p % 2 = 0 then (x,y) else (y,x)

@[inline, expose] def parent (H : Hash) (p : Nat) (c : Call) : Entry :=
  (p/2, H c.1 c.2)

/-- A packer needs only positions. Keep the next layer in reverse order and
reverse the output once at the root. -/
@[expose] def emit (t : FlatMerkleTree384) :
    Nat → List Nat → List Nat → List Digest384 → List Digest384
  | 0, _, _, out => out.reverse
  | h+1, [], next, out => emit t h next.reverse [] out
  | h+1, p::ps, next, out =>
    if p % 2 == 0 && ps.headD 0 == p+1 then
      emit t (h+1) ps.tail (p/2::next) out
    else
      emit t (h+1) ps (p/2::next) (t.node (sibling p)::out)
termination_by h q _ _ => (h, q.length)
decreasing_by all_goals simp_wf <;> omega

@[inline, expose] def record (log : Bool) (c : Call) (cs : List Call) : List Call :=
  if log then c :: cs else cs

@[expose] def run (H : Hash) (root : Digest384) (log : Bool) :
    Nat → List Entry → List Entry → List Digest384 → List Call → Bool × List Call
  | 0, q, _, aux, cs =>
    (aux.isEmpty && q.all (fun e => e.1 == 1 && digest384Eq e.2 root), cs)
  | h+1, [], next, aux, cs => run H root log h next.reverse [] aux cs
  | h+1, (p,x)::xs, next, aux, cs =>
    if paired p xs then
      let c := (x, (xs.headD (0, default)).2)
      run H root log (h+1) xs.tail (parent H p c :: next) aux (record log c cs)
    else
      match aux with
      | [] => (false, cs)
      | y::ys =>
        let c := inputs p x y
        run H root log (h+1) xs (parent H p c :: next) ys (record log c cs)
termination_by h q _ _ _ => (h, q.length)
decreasing_by all_goals simp_wf <;> omega

@[expose] def queue (mp : SteinerMultiproof384) (leaves : Array Digest384) : List Entry :=
  let base := 2^mp.height
  mp.indices.toList.zipWith (fun i d => (base+i,d)) leaves.toList

end Steiner384

open Steiner384

/-- Pack strictly increasing zero-based indices. -/
@[expose] def packSteiner384 (t : FlatMerkleTree384) (indices : Array Nat) :
    SteinerMultiproof384 :=
  let base := 2^t.height
  let aux := emit t t.height (indices.toList.map (base + ·)) [] []
  ⟨t.height, indices, aux.toArray⟩

/-- The caller must pin the height and query indices to the public statement.
Reject empty, repeated, out-of-order or out-of-bounds queries, mismatched
leaf counts and both short and trailing auxiliary data. -/
@[expose] def verifySteiner384SinglePass (H : Hash) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : Bool :=
  mp.height ≤ 64 && 0 < mp.indices.size && leaves.size == mp.indices.size &&
    ordered (2^mp.height) 0 mp.indices.toList &&
    (run H root false mp.height (queue mp leaves) [] mp.auxHashes.toList []).1

/-- The verifier's compression inputs in reverse chronological order. -/
@[expose] def steiner384Calls (H : Hash) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : List Call :=
  (run H root true mp.height (queue mp leaves) [] mp.auxHashes.toList []).2

namespace Steiner384

/-! The compiled frontiers are in forward order. At a level boundary the
old input buffer is cleared and becomes the next output buffer. Only the
recording instance keeps a list, the reverse chronological call log. -/

@[expose] def emitCursor (t : FlatMerkleTree384) :
    Nat → Array Nat → Nat → Array Nat → Array Digest384 → Array Digest384
  | 0, _, _, _, out => out
  | h+1, q, i, next, out =>
    if hi : i < q.size then
      let p := q[i]
      let next := next.push (p/2)
      if p % 2 == 0 && q.getD (i+1) 0 == p+1 then
        emitCursor t (h+1) q (i+2) next out
      else
        emitCursor t (h+1) q (i+1) next (out.push (t.node (sibling p)))
    else
      emitCursor t h next 0 (q.shrink 0) out
termination_by h q i _ _ => (h, q.size-i)
decreasing_by all_goals simp_wf <;> omega

@[expose] def runCursor (H : Hash) (root : Digest384) (log : Bool) (aux : Array Digest384) :
    Nat → Array Entry → Nat → Array Entry → Nat → List Call → Bool × List Call
  | 0, q, _, _, cur, cs =>
    (aux.size ≤ cur && q.all (fun e => e.1 == 1 && digest384Eq e.2 root), cs)
  | h+1, q, i, next, cur, cs =>
    if hi : i < q.size then
      let e := q[i]
      let other := q.getD (i+1) (0,default)
      if e.1 % 2 == 0 && other.1 == e.1+1 then
        let c := (e.2,other.2)
        runCursor H root log aux (h+1) q (i+2) (next.push (parent H e.1 c)) cur (record log c cs)
      else if hc : cur < aux.size then
        let c := inputs e.1 e.2 aux[cur]
        runCursor H root log aux (h+1) q (i+1) (next.push (parent H e.1 c)) (cur+1) (record log c cs)
      else (false,cs)
    else
      runCursor H root log aux h next 0 (q.shrink 0) cur cs
termination_by h q i _ _ _ => (h, q.size-i)
decreasing_by all_goals simp_wf <;> omega

/-- Check the query order and upper bound while zipping positions with leaves. -/
@[expose] def enqueue (base : Nat) (indices : Array Nat) (leaves : Array Digest384)
    (i lo : Nat) (q : Array Entry) : Option (Array Entry) :=
  if hi : i < indices.size then
    let p := indices[i]
    if lo ≤ p && p < base then
      enqueue base indices leaves (i+1) (p+1) (q.push (base+p,leaves.getD i default))
    else none
  else some q
termination_by indices.size-i

private theorem cursor_cons {α : Type} (q : Array α) (i : Nat) (hi : i < q.size) :
    q.toList.drop i = q[i] :: q.toList.drop (i+1) :=
  List.drop_eq_getElem_cons (l := q.toList) hi

private theorem cursor_end {α : Type} (q : Array α) (i : Nat) (hi : ¬i < q.size) :
    q.toList.drop i = [] :=
  List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)

private theorem cursor_head {α : Type} (q : Array α) (i : Nat) (d : α) :
    (q.toList.drop i).headD d = q.getD i d := by
  by_cases hi : i < q.size
  · rw [cursor_cons q i hi, Array.getD, dite_eq_left hi, List.headD_cons]
    rfl
  · rw [cursor_end q i hi, Array.getD, dite_eq_right hi]
    rfl

private theorem reverse_push {α : Type} (q : Array α) (x : α) :
    (q.push x).toList.reverse = x :: q.toList.reverse := by
  rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem emitCursor_spec (t : FlatMerkleTree384) (h : Nat) (q : Array Nat) (i : Nat)
    (next : Array Nat) (out : Array Digest384) :
    (emitCursor t h q i next out).toList =
      emit t h (q.toList.drop i) next.toList.reverse out.toList.reverse := by
  cases h with
  | zero => rw [emitCursor, emit, List.reverse_reverse]
  | succ h =>
    rw [emitCursor]
    by_cases hi : i < q.size
    · rw [dite_eq_left hi, cursor_cons q i hi, emit, cursor_head]
      dsimp only
      split
      · rw [emitCursor_spec t (h+1) q (i+2), reverse_push, List.tail_drop]
      · rw [emitCursor_spec t (h+1) q (i+1), reverse_push, reverse_push]
    · rw [dite_eq_right hi, cursor_end q i hi, emit, emitCursor_spec t h next 0,
        List.drop_zero, Array.toList_shrink, List.take_zero, List.reverse_nil, List.reverse_reverse]
termination_by (h, q.size-i)
decreasing_by all_goals simp_wf <;> omega

/-- At level zero the queue has just rolled over. The auxiliary and log
relations also describe a verifier that exits on the first missing sibling. -/
private theorem runCursor_spec (H : Hash) (root : Digest384) (log : Bool) (aux : Array Digest384)
    (h : Nat) (q : Array Entry) (i : Nat) (next : Array Entry) (cur : Nat) (cs : List Call)
    (start : h = 0 → i = 0) :
    runCursor H root log aux h q i next cur cs =
      run H root log h (q.toList.drop i) next.toList.reverse (aux.toList.drop cur) cs := by
  cases h with
  | zero =>
    have empty : (aux.toList.drop cur).isEmpty = decide (aux.size ≤ cur) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, Array.length_toList,
        decide_eq_true_eq]
    rw [start rfl, runCursor, run, List.drop_zero, empty, Array.all_toList]
  | succ h =>
    rw [runCursor]
    by_cases hi : i < q.size
    · rw [dite_eq_left hi, cursor_cons q i hi]
      generalize q[i] = e
      obtain ⟨p,x⟩ := e
      rw [run.eq_def]
      simp only [paired, cursor_head]
      split
      · rw [runCursor_spec H root log aux (h+1) q (i+2) _ _ _ (by simp), reverse_push,
          List.tail_drop]
      · by_cases hc : cur < aux.size
        · rw [dite_eq_left hc, cursor_cons aux cur hc,
            runCursor_spec H root log aux (h+1) q (i+1) _ _ _ (by simp), reverse_push]
        · rw [dite_eq_right hc, cursor_end aux cur hc]
    · rw [dite_eq_right hi, cursor_end q i hi, run,
        runCursor_spec H root log aux h next 0 _ _ _ (fun _ => rfl), List.drop_zero,
        Array.toList_shrink, List.take_zero, List.reverse_nil, List.reverse_reverse]
termination_by (h, q.size-i)
decreasing_by all_goals simp_wf <;> omega

private theorem enqueue_spec (base : Nat) (indices : Array Nat) (leaves : Array Digest384)
    (i lo : Nat) (q : Array Entry) (size : leaves.size = indices.size) :
    enqueue base indices leaves i lo q =
      if ordered base lo (indices.toList.drop i) then
        some (q.toList ++ (indices.toList.drop i).zipWith (fun p d => (base+p,d))
          (leaves.toList.drop i)).toArray
      else none := by
  rw [enqueue]
  by_cases hi : i < indices.size
  · have hl : i < leaves.size := by omega
    rw [dite_eq_left hi, cursor_cons indices i hi, cursor_cons leaves i hl, ordered,
        List.zipWith_cons_cons]
    dsimp only
    cases (decide (lo ≤ indices[i]) && decide (indices[i] < base)) with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | true =>
      rw [Bool.true_and, ite_eq_left rfl, Array.getD, dite_eq_left hl,
        enqueue_spec base indices leaves (i+1) _ _ size, Array.toList_push,
        List.append_assoc, List.singleton_append]
      rfl
  · rw [dite_eq_right hi, cursor_end indices i hi, ordered, ite_eq_left rfl,
      List.zipWith_nil_left, List.append_nil, Array.toArray_toList]
termination_by indices.size-i
decreasing_by omega

@[inline, expose] def checkQueue (H : Hash) (root : Digest384) (log : Bool)
    (mp : SteinerMultiproof384) (q : Array Entry) : Bool × List Call :=
  runCursor H root log mp.auxHashes mp.height q 0 (Array.emptyWithCapacity q.size) 0 []

private theorem checkQueue_eq (H : Hash) (root : Digest384) (log : Bool)
    (mp : SteinerMultiproof384) (q : Array Entry) :
    checkQueue H root log mp q = run H root log mp.height q.toList [] mp.auxHashes.toList [] := by
  rw [checkQueue, runCursor_spec _ _ _ _ _ _ _ _ _ _ (fun _ => rfl), List.drop_zero, List.drop_zero]
  rfl

end Steiner384

@[expose] def packSteiner384Owned (t : FlatMerkleTree384) (indices : Array Nat) :
    SteinerMultiproof384 :=
  -- The proof retains the indices, so build a fresh queue without modifying them.
  let base := 2^t.height
  let q := Array.ofFn fun i : Fin indices.size => base + indices[i.val]
  ⟨t.height, indices, emitCursor t t.height q 0 (Array.emptyWithCapacity q.size) #[]⟩

@[csimp] theorem packSteiner384_eq_owned : packSteiner384 = packSteiner384Owned := by
  funext t indices
  have init : (Array.ofFn fun i : Fin indices.size => 2^t.height + indices[i.val]) =
      indices.map (2^t.height + ·) := by
    apply Array.ext (by rw [Array.size_ofFn, Array.size_map])
    intro i _ _
    simp only [Array.getElem_ofFn, Array.getElem_map]
  simp only [packSteiner384, packSteiner384Owned, init]
  apply congrArg (SteinerMultiproof384.mk t.height indices)
  apply Array.toList_inj.mp
  rw [List.toList_toArray, emitCursor_spec, List.drop_zero, Array.toList_map]
  rfl

@[expose] def verifySteiner384SinglePassOwned (H : Hash) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : Bool :=
  mp.height ≤ 64 && 0 < mp.indices.size && leaves.size == mp.indices.size &&
    match enqueue (2^mp.height) mp.indices leaves 0 0 (Array.emptyWithCapacity mp.indices.size) with
    | none => false
    | some q => (checkQueue H root false mp q).1

@[csimp] theorem verifySteiner384SinglePass_eq_owned :
    verifySteiner384SinglePass = verifySteiner384SinglePassOwned := by
  funext H root leaves mp
  unfold verifySteiner384SinglePass verifySteiner384SinglePassOwned
  by_cases size : leaves.size = mp.indices.size
  · rw [enqueue_spec _ _ _ _ _ _ size]
    simp only [List.drop_zero, Array.emptyWithCapacity_eq, Array.toList_empty, List.nil_append]
    cases ordered (2^mp.height) 0 mp.indices.toList <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.and_true,
        checkQueue_eq, queue]
  · simp only [beq_eq_false_iff_ne.mpr size, Bool.and_false, Bool.false_and]

@[expose] def steiner384CallsOwned (H : Hash) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : List Call :=
  let base := 2^mp.height
  let q := Array.ofFn fun i : Fin (min mp.indices.size leaves.size) =>
    (base + mp.indices[i.val]'((Nat.lt_min.mp i.isLt).1), leaves[i.val]'((Nat.lt_min.mp i.isLt).2))
  (checkQueue H root true mp q).2

@[csimp] theorem steiner384Calls_eq_owned : steiner384Calls = steiner384CallsOwned := by
  funext H root leaves mp
  have init : (Array.ofFn fun i : Fin (min mp.indices.size leaves.size) =>
      (2^mp.height + mp.indices[i.val]'((Nat.lt_min.mp i.isLt).1),
       leaves[i.val]'((Nat.lt_min.mp i.isLt).2))) =
      mp.indices.zipWith (fun p d => (2^mp.height+p,d)) leaves := by
    apply Array.ext (by rw [Array.size_ofFn, Array.size_zipWith])
    intro i _ _
    simp only [Array.getElem_ofFn, Array.getElem_zipWith]
  simp only [steiner384Calls, steiner384CallsOwned, init, checkQueue_eq, Array.toList_zipWith, queue]

end Aurora.Exec

end
