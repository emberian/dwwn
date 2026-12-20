module

public import Aurora.Exec.FlatHeap384
public import Aurora.Exec.ByteCursor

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

/-- Bind the proof to the transcript before evaluating its frontier. -/
@[expose] def checkSteiner384 (height : Nat) (indices : Array Nat) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : Bool :=
  mp.height == height && mp.indices == indices &&
    verifySteiner384SinglePass keccakCompress384 root leaves mp

/-- The verifier's compression inputs in reverse chronological order. -/
@[expose] def steiner384Calls (H : Hash) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) : List Call :=
  (run H root true mp.height (queue mp leaves) [] mp.auxHashes.toList []).2

namespace Steiner384

variable {H : Hash} {t : FlatMerkleTree384}

/-- All queue entries belong to the current level and carry the cached digest. -/
private def Good (t : FlatMerkleTree384) (h : Nat) (q : List Entry) : Prop :=
  ∀ e ∈ q, 2^h ≤ e.1 ∧ e.1 < 2^h * 2 ∧ e.2 = t.node e.1

private theorem good_cons (t : FlatMerkleTree384) (h p : Nat) (x : Digest384) (xs : List Entry) :
    Good t h ((p,x)::xs) ↔
      (2^h ≤ p ∧ p < 2^h * 2 ∧ x = t.node p) ∧ Good t h xs := by
  simp only [Good, List.forall_mem_cons]

private theorem pair_spec {p : Nat} {xs : List Entry} (hp : paired p xs = true) :
    p % 2 = 0 ∧ ∃ y ys, xs = (p+1,y)::ys := by
  simp only [paired, Bool.and_eq_true, beq_iff_eq] at hp
  refine ⟨hp.1, ?_⟩
  rcases xs with _ | ⟨⟨q,y⟩,ys⟩
  · have : 0 = p+1 := hp.2
    omega
  · have : q = p+1 := hp.2
    exact ⟨y,ys,by rw [this]⟩

private theorem correct_parent (valid : t.Valid H) {h p : Nat}
    (lt : h < t.height) (lo : 2^(h+1) ≤ p) (hi : p < 2^(h+1) * 2)
    {next : List Entry} (hn : Good t h next) :
    Good t h (parent H p (inputs p (t.node p) (t.node (sibling p))) :: next) := by
  rw [Nat.pow_succ] at lo hi
  have pos := Nat.two_pow_pos h
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ t.height from lt)
  rw [Nat.pow_succ] at le
  refine (good_cons _ _ _ _ _).mpr ⟨⟨by omega, by omega, ?_⟩, hn⟩
  rw [valid (p/2) (by omega) (by omega)]
  unfold inputs sibling
  split
  · rw [show 2*(p/2) = p by omega]
  · rw [show 2*(p/2) + 1 = p by omega, show 2*(p/2) = p-1 by omega]

/-- At a nonempty frontier the transition consumes either the head alone
or the head and its sibling. At the boundary the height decreases. -/
private theorem frontierInduction {P : Nat → List Entry → Prop}
    (root : ∀ q, P 0 q)
    (roll : ∀ h, (∀ q, P h q) → P (h+1) [])
    (take : ∀ h e xs, P (h+1) xs → P (h+1) xs.tail → P (h+1) (e::xs))
    (h : Nat) (q : List Entry) : P h q := by
  induction h generalizing q with
  | zero => exact root q
  | succ h ih =>
    have pair : P (h+1) q ∧ P (h+1) q.tail := by
      induction q with
      | nil => exact ⟨roll h ih,roll h ih⟩
      | cons e xs prev => exact ⟨take h e xs prev.1 prev.2,prev.1⟩
    exact pair.1

/-- Every active node consumes at most one auxiliary digest at its level.
Nodes already placed on the next frontier get one fewer level. -/
private theorem consumed (H : Hash) (root : Digest384) (log : Bool)
    (h : Nat) (q next : List Entry) (aux : List Digest384) (cs : List Call)
    (ok : (run H root log h q next aux cs).1 = true) :
    aux.length ≤ h * q.length + (h-1) * next.length := by
  induction h, q using frontierInduction generalizing next aux cs with
  | root q =>
    rw [run.eq_def] at ok
    rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1]
    exact Nat.zero_le _
  | roll h ih =>
    rw [run.eq_def] at ok
    have b := ih _ _ _ _ ok
    simpa only [List.length_reverse, List.length_nil, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add, Nat.add_sub_cancel] using b
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    rw [run.eq_def] at ok
    dsimp only at ok
    simp only [Nat.add_sub_cancel, List.length_cons, Nat.mul_succ,
      Nat.add_right_comm _ (h+1) (h * next.length)]
    split at ok
    · have b := two _ _ _ ok
      simp only [Nat.add_sub_cancel,List.length_cons,Nat.mul_succ,
        ← Nat.add_assoc] at b
      refine Nat.le_trans b (Nat.add_le_add ?_ (Nat.le_succ h))
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [List.length_tail]; exact Nat.sub_le _ _)) _
    · cases aux with
      | nil => cases ok
      | cons y ys =>
        have b := one _ _ _ ok
        simp only [Nat.add_sub_cancel, List.length_cons,Nat.mul_succ, ← Nat.add_assoc] at b
        exact Nat.succ_le_succ b

/-- The same path budget applies to all accepted serializations, including
proofs for which no honest tree or preimage table is available. -/
theorem accepted_aux_bound (height : Nat) (indices : Array Nat) (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384)
    (h : checkSteiner384 height indices root leaves mp = true) :
    mp.auxHashes.size ≤ height * indices.size := by
  simp only [checkSteiner384, verifySteiner384SinglePass, Bool.and_eq_true, beq_iff_eq] at h
  have b := consumed keccakCompress384 root false mp.height _ _ _ _ h.2.2
  rw [← h.1.1, ← h.1.2]
  rw [queue, List.length_zipWith, Array.length_toList, Array.length_toList, Array.length_toList,
    List.length_nil, Nat.mul_zero, Nat.add_zero] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))

/-- The pending proof is the suffix after the already emitted words. -/
private theorem complete (valid : t.Valid H) (h : Nat) (q next : List Entry)
    (out : List Digest384) (le : h ≤ t.height) (hq : Good t h q)
    (hn : Good t (h-1) next) :
    ∃ aux, emit t h (q.map Prod.fst) (next.map Prod.fst) out = out.reverse ++ aux ∧
      (run H t.root false h q next aux []).1 = true := by
  induction h, q using frontierInduction generalizing next out with
  | root q =>
    refine ⟨[], by rw [emit, List.append_nil], ?_⟩
    rw [run]
    simp only [Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr ?_⟩
    intro e he
    obtain ⟨hl,hu,hx⟩ := hq e he
    have e1 : e.1 = 1 := by simp only [Nat.pow_zero] at hl hu; omega
    simp only [Bool.and_eq_true, beq_iff_eq, digest384Eq_eq_true_iff, e1, hx, true_and]
    rfl
  | roll h ih =>
    simp only [List.map_nil, emit, run, ← List.map_reverse]
    exact ih next.reverse [] out (by omega)
      (fun e m => hn e (List.mem_reverse.mp m)) (by simp only [Good, List.not_mem_nil,
        false_implies, implies_true])
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    obtain ⟨⟨lo,hi,rfl⟩,tail⟩ := (good_cons ..).mp hq
    have step := correct_parent valid (h := h) (p := p) le lo hi hn
    have head : (xs.map Prod.fst).headD 0 = (xs.headD (0, default)).1 := by
      cases xs <;> rfl
    simp only [List.map_cons, emit, head, ← paired.eq_def]
    by_cases pair : paired p xs = true
    · simp only [pair, ↓reduceIte]
      obtain ⟨even,y,ys,rfl⟩ := pair_spec pair
      obtain ⟨⟨_,_,rfl⟩,rest⟩ := (good_cons ..).mp tail
      simp only [inputs, sibling, even, ↓reduceIte] at step
      obtain ⟨aux,em,ok⟩ := two _ out le rest step
      refine ⟨aux, em, ?_⟩
      cases aux <;> rw [run, ite_eq_left pair] <;> exact ok
    · simp only [pair]
      obtain ⟨aux,em,ok⟩ := one _ (t.node (sibling p)::out) le tail step
      refine ⟨t.node (sibling p)::aux, ?_, by rw [run, ite_eq_right pair]; exact ok⟩
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at em
      exact em

private theorem ordered_lt {n lo : Nat} {xs : List Nat} (ok : ordered n lo xs = true) :
    ∀ i ∈ xs, i < n := by
  induction xs generalizing lo with
  | nil => simp
  | cons i is ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1.2, ih ok.2⟩

end Steiner384

/-- Any nonempty, strictly increasing in-range query set on a valid heap
opens with the cached leaf values, including a singleton height-zero tree. -/
theorem verifySteiner384SinglePass_complete (H : Hash) (t : FlatMerkleTree384)
    (valid : t.Valid H) (indices : Array Nat) (cap : t.height ≤ 64)
    (ne : 0 < indices.size) (ord : ordered (2^t.height) 0 indices.toList = true) :
    verifySteiner384SinglePass H t.root (indices.map (fun i => t.node (2^t.height+i)))
      (packSteiner384 t indices) = true := by
  let q := indices.toList.map fun i => (2^t.height+i, t.node (2^t.height+i))
  have hq : Good t t.height q := by
    intro e he
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp he
    have hi := ordered_lt ord i mem
    exact ⟨Nat.le_add_right _ _, by dsimp only; omega, rfl⟩
  obtain ⟨aux,em,ok⟩ := complete valid t.height q [] [] (Nat.le_refl _) hq
    (by simp only [Good, List.not_mem_nil, false_implies, implies_true])
  simp only [q, List.map_map, Function.comp_def, List.map_nil, List.reverse_nil, List.nil_append] at em
  simp only [verifySteiner384SinglePass, packSteiner384, cap, ne, Array.size_map, beq_self_eq_true,
    ord, decide_true, Bool.true_and, queue, Array.toList_map, List.zipWith_map_right,
    List.zipWith_self, em, List.toList_toArray]
  exact ok

/-- A proof packed from the cached tree verifies against the reference root and
the caller's original leaves, with the public height and indices pinned. -/
theorem checkSteiner384_packSteiner384 (leaves : Array Digest384) (h : Nat)
    (sz : leaves.size = 2^h) (cap : h ≤ 64) (qs : Array Nat)
    (ne : 0 < qs.size) (ord : ordered leaves.size 0 qs.toList = true) :
    checkSteiner384 h qs (buildMerkleTree384 leaves).root
      (qs.map (fun i => leaves.getD i default)) (packSteiner384 (buildFlatMerkle384 leaves) qs) =
      true := by
  have ht := buildFlatMerkle384_height leaves h sz
  have he : qs.map (fun i => (buildFlatMerkle384 leaves).node
      (2^(buildFlatMerkle384 leaves).height + i)) = qs.map (fun i => leaves.getD i default) := by
    apply Array.map_congr_left
    intro i hi
    have lt := Steiner384.ordered_lt ord i (Array.mem_def.mp hi)
    rw [ht, buildFlatMerkle384_leaf leaves h i sz lt]
    simp [Array.getD, lt]
  have hv := verifySteiner384SinglePass_complete keccakCompress384 _
    (buildFlatMerkle384_valid leaves h sz) qs (by rwa [ht]) ne (by rwa [ht, ← sz])
  rw [he, buildFlatMerkle384_root leaves h sz] at hv
  have hp : (packSteiner384 (buildFlatMerkle384 leaves) qs).height = h := ht
  have hq : (packSteiner384 (buildFlatMerkle384 leaves) qs).indices = qs := rfl
  simp only [checkSteiner384, hp, hq, hv, beq_self_eq_true, Bool.and_self]

namespace Steiner384

variable {H : Hash} {t : FlatMerkleTree384}

/-- If a computed parent agrees with the heap, then the two inputs agree
in order, or this very compression is a collision with the cached call. -/
private theorem invert (valid : t.Valid H) {h p : Nat} (le : h < t.height)
    {c : Call} {calls : List Call} (mem : c ∈ calls)
    (lo : 2^h ≤ p/2) (hi : p/2 < 2^h*2)
    (eq : H c.1 c.2 = t.node (p/2)) :
    CollisionBetween H t.calls calls ∨
      (c.1 = t.node (2*(p/2)) ∧ c.2 = t.node (2*(p/2)+1)) := by
  have pos := Nat.two_pow_pos h
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ t.height from le)
  rw [Nat.pow_succ] at bound
  have hp : 0 < p/2 := by omega
  have lt : p/2 < 2^t.height := by omega
  by_cases same : c.1 = t.node (2*(p/2)) ∧ c.2 = t.node (2*(p/2)+1)
  · exact .inr same
  left
  refine ⟨t.node (2*(p/2)),t.node (2*(p/2)+1),c.1,c.2, ?_, mem, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨p/2, List.mem_reverse.mpr (List.mem_range'_1.mpr (by omega)), rfl⟩
  · by_cases l : t.node (2*(p/2)) = c.1
    · exact .inr fun r => same ⟨l.symm,r.symm⟩
    · exact .inl l
  · exact (valid _ hp lt).symm.trans eq.symm

private def Checked (H : Hash) (t : FlatMerkleTree384) (h : Nat)
    (q next : List Entry) (cs calls : List Call) : Prop :=
  (∀ c ∈ cs, c ∈ calls) ∧
    (CollisionBetween H t.calls calls ∨ (Good t h q ∧ (h ≠ 0 → Good t (h-1) next)))

private theorem unmerge (valid : t.Valid H) {h p : Nat} (le : h < t.height)
    {c : Call} {xs next : List Entry} {cs calls : List Call}
    (rec : Checked H t (h+1) xs (parent H p c::next) (c::cs) calls) :
    (∀ e ∈ cs, e ∈ calls) ∧ (CollisionBetween H t.calls calls ∨
      (Good t (h+1) xs ∧ Good t h next ∧ 2^h ≤ p/2 ∧ p/2 < 2^h*2 ∧
       c.1 = t.node (2*(p/2)) ∧ c.2 = t.node (2*(p/2)+1))) := by
  refine ⟨fun e m => rec.1 e (.tail _ m), ?_⟩
  rcases rec.2 with col | ⟨hq,hn⟩
  · exact .inl col
  obtain ⟨⟨lo,hi,eq⟩,tail⟩ := (good_cons ..).mp (hn (by omega))
  rcases invert valid le (rec.1 c List.mem_cons_self) lo hi eq with col | agree
  · exact .inl col
  exact .inr ⟨hq,tail,lo,hi,agree⟩

/-- Work backwards from the checked root. For each parent, propagate the
cached values to its one or two children, or keep the witnessed collision. -/
private theorem sound (valid : t.Valid H) (h : Nat) (q next : List Entry)
    (aux : List Digest384) (cs : List Call) (le : h ≤ t.height)
    (ok : (run H t.root false h q next aux []).1 = true) :
    Checked H t h q next cs (run H t.root true h q next aux cs).2 := by
  induction h, q using frontierInduction generalizing next aux cs with
  | root q =>
    rw [run] at ok ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, digest384Eq_eq_true_iff] at ok
    refine ⟨fun _ m => m, .inr ⟨?_, fun bad => False.elim (bad rfl)⟩⟩
    intro e m
    obtain ⟨pos,eq⟩ := ok.2 e m
    rw [pos,eq]
    exact ⟨by decide, by decide, rfl⟩
  | roll h ih =>
    rw [run] at ok ⊢
    obtain ⟨sub,col | ⟨hq,_⟩⟩ := ih next.reverse [] aux cs (by omega) ok
    · exact ⟨sub,.inl col⟩
    · exact ⟨sub,.inr ⟨by simp [Good], fun _ e m => hq e (List.mem_reverse.mpr m)⟩⟩
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    by_cases pair : paired p xs = true
    · obtain ⟨even,y,ys,rfl⟩ := pair_spec pair
      have pr : (run H t.root false (h+1) ys (parent H p (x,y)::next) aux []).1 = true := by
        cases aux <;> rw [run, ite_eq_left pair] at ok <;> exact ok
      have er : run H t.root true (h+1) ((p,x)::(p+1,y)::ys) next aux cs =
          run H t.root true (h+1) ys (parent H p (x,y)::next) aux ((x,y)::cs) := by
        cases aux <;> rw [run, ite_eq_left pair] <;> rfl
      rw [er]
      obtain ⟨sub,col | ⟨hq,hn,lo,hi,l,r⟩⟩ :=
        unmerge valid le (two _ aux ((x,y)::cs) le pr)
      · exact ⟨sub,.inl col⟩
      · rw [show 2*(p/2) = p by omega] at l r
        refine ⟨sub,.inr ⟨?_,fun _ => hn⟩⟩
        rw [good_cons,good_cons,Nat.pow_succ]
        exact ⟨⟨by omega,by omega,l⟩,⟨by omega,by omega,r⟩,hq⟩
    · cases aux with
      | nil => rw [run, ite_eq_right pair] at ok; cases ok
      | cons y ys =>
        rw [run, ite_eq_right pair] at ok ⊢
        obtain ⟨sub,col | ⟨hq,hn,lo,hi,l,r⟩⟩ :=
          unmerge valid le (one (parent H p (inputs p x y)::next)
            ys (inputs p x y::cs) le ok)
        · exact ⟨sub,.inl col⟩
        · refine ⟨sub,.inr ⟨?_,fun _ => hn⟩⟩
          apply (good_cons ..).mpr
          refine ⟨⟨by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega,?_⟩,hq⟩
          by_cases even : p%2 = 0
          · rw [inputs, ite_eq_left even, show 2*(p/2) = p by omega] at l
            exact l
          · rw [inputs, ite_eq_right even, show 2*(p/2)+1 = p by omega] at r
            exact r

end Steiner384

/-- An opened index is bound to its actual cached leaf. A discrepancy
witnesses unequal ordered pairs among the tree and verifier calls. -/
theorem verifySteiner384SinglePass_binding_pointed (H : Hash) (t : FlatMerkleTree384)
    (valid : t.Valid H) (leaves : Array Digest384) (mp : SteinerMultiproof384)
    (height : mp.height = t.height)
    (ok : verifySteiner384SinglePass H t.root leaves mp = true)
    (j : Nat) (hj : j < mp.indices.size) :
    leaves.getD j default = t.node (2^mp.height + mp.indices[j]) ∨
      CollisionBetween H t.calls (steiner384Calls H t.root leaves mp) := by
  simp only [verifySteiner384SinglePass, Bool.and_eq_true, beq_iff_eq] at ok
  have hj' : j < leaves.size := by rw [ok.1.1.2]; exact hj
  obtain ⟨_,col | ⟨hq,_⟩⟩ :=
    sound valid mp.height (queue mp leaves) [] mp.auxHashes.toList [] (Nat.le_of_eq height) ok.2
  · exact .inr col
  have m : j < (queue mp leaves).length := by
    simp only [queue, List.length_zipWith, Array.length_toList, Nat.lt_min, hj, hj', and_self]
  have eq := (hq _ (List.getElem_mem m)).2.2
  simp only [queue, List.getElem_zipWith, Array.getElem_toList] at eq
  left
  rw [show leaves.getD j default = leaves[j] by simp [Array.getD, hj']]
  exact eq

/-- Concrete binding to the source array, with the query schedule fixed by
the caller. Both the height and the supplied leaf count are checked on input. -/
theorem checkSteiner384_binding_pointed (treeLeaves leaves : Array Digest384)
    (height : Nat) (indices : Array Nat) (mp : SteinerMultiproof384)
    (sz : treeLeaves.size = 2^height)
    (ok : checkSteiner384 height indices (buildFlatMerkle384 treeLeaves).root leaves mp = true)
    (j : Nat) (hj : j < indices.size)
    (bad : leaves.getD j default ≠ treeLeaves.getD indices[j] default) :
    let t := buildFlatMerkle384 treeLeaves
    CollisionBetween keccakCompress384 t.calls (steiner384Calls keccakCompress384 t.root leaves mp) := by
  simp only [checkSteiner384, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl,rfl⟩,accepted⟩ := ok
  have valid := buildFlatMerkle384_valid treeLeaves _ sz
  have ht := buildFlatMerkle384_height treeLeaves _ sz
  rcases verifySteiner384SinglePass_binding_pointed _ _ valid leaves mp ht.symm accepted j hj
      with eq | collision
  · simp only [verifySteiner384SinglePass, Bool.and_eq_true] at accepted
    have hi : mp.indices[j] < treeLeaves.size := by
      rw [sz]
      exact ordered_lt accepted.1.2 _ (Array.getElem_mem_toList hj)
    rw [buildFlatMerkle384_leaf _ _ _ sz hi] at eq
    apply False.elim
    apply bad
    rw [eq]
    simp [Array.getD, hi]
  · exact collision

/-- The six little-endian words per auxiliary hash clear the digest-width
test in the 128-bit, log-query-budget 64 profile. -/
theorem steiner384_digest_floor :
    Aurora.Proof.FoldCore.qromDigestFloor 128 64 ≤ 48 * 8 := by decide

private theorem Steiner384.emit_bound (t : FlatMerkleTree384) (h : Nat)
    (q next : List Nat) (out : List Digest384) :
    (emit t h q next out).length ≤ out.length + h*q.length + (h-1)*next.length := by
  cases h with
  | zero => simp only [emit, List.length_reverse, Nat.zero_mul, Nat.zero_sub,
      Nat.add_zero, Nat.le_refl]
  | succ h =>
    cases q with
    | nil =>
      rw [emit]
      have ih := emit_bound t h next.reverse [] out
      simpa only [List.length_reverse, List.length_nil, Nat.mul_zero, Nat.add_zero,
        Nat.add_sub_cancel] using ih
    | cons p ps =>
      rw [emit]
      have step : ∀ tail : List Nat, tail.length ≤ ps.length → ∀ acc : List Digest384,
          acc.length ≤ out.length + 1 →
          (emit t (h+1) tail (p/2::next) acc).length ≤
            out.length + (h+1)*(p::ps).length + (h+1-1)*next.length := by
        intro tail ht acc ha
        apply Nat.le_trans (emit_bound t (h+1) tail (p/2::next) acc)
        have le := Nat.mul_le_mul_left (h+1) ht
        simp only [List.length_cons, Nat.mul_succ, Nat.add_sub_cancel]
        omega
      split
      · exact step _ (by simp) _ (by omega)
      · exact step _ (Nat.le_refl _) _ (Nat.le_refl _)
termination_by (h,q.length)
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

/-- No honest proof needs more digests than the individual paths. -/
theorem packSteiner384_aux_bound (t : FlatMerkleTree384) (indices : Array Nat) :
    (packSteiner384 t indices).auxHashes.size ≤ t.height * indices.size := by
  have b := emit_bound t t.height (indices.toList.map (2^t.height + ·)) [] []
  simpa only [packSteiner384, List.size_toArray, List.length_map, Array.length_toList,
    List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add] using b

/-- The enclosing protocol supplies the height, indices and section count.
Read only the auxiliary digests and return the cursor after this section. -/
@[expose] def consumeSteiner384 (height : Nat) (indices : Array Nat) (root : Digest384)
    (leaves : Array Digest384) (count : Nat) (cursor : ByteCursor) : Option ByteCursor :=
  if height ≤ 64 ∧ count ≤ height * indices.size then do
    let (aux, rest) ← readDigest384ArrayLE cursor count
    if verifySteiner384SinglePass keccakCompress384 root leaves ⟨height,indices,aux⟩
    then some rest else none
  else none

theorem consumeSteiner384_complete (t : FlatMerkleTree384) (valid : t.Valid keccakCompress384)
    (indices : Array Nat) (cap : t.height ≤ 64) (ne : 0 < indices.size)
    (ord : ordered (2^t.height) 0 indices.toList = true) (w : ByteWriter) (tail : ByteArray) :
    let aux := (packSteiner384 t indices).auxHashes
    let raw := (writeDigest384ArrayLE w aux).raw ++ tail
    consumeSteiner384 t.height indices t.root (indices.map (fun i => t.node (2^t.height+i)))
      aux.size ⟨raw,w.raw.size⟩ = some ⟨raw,w.raw.size + 48 * aux.size⟩ := by
  intro aux raw
  have round := readDigest384ArrayLE_writeDigest384ArrayLE w aux tail
  have ok := verifySteiner384SinglePass_complete keccakCompress384 t valid indices cap ne ord
  unfold consumeSteiner384
  rw [ite_eq_left (And.intro cap (packSteiner384_aux_bound t indices)), round]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact ite_eq_left ok

/-- Successful consumption authenticates exactly the digests from this
section and leaves the reader at the first byte of the following section. -/
theorem consumeSteiner384_sound (height : Nat) (indices : Array Nat) (root : Digest384)
    (leaves : Array Digest384) (count : Nat) (cursor rest : ByteCursor)
    (ok : consumeSteiner384 height indices root leaves count cursor = some rest) :
    ∃ aux : Array Digest384, readDigest384ArrayLE cursor count = some (aux,rest) ∧
      aux.size = count ∧ rest = ⟨cursor.raw, cursor.byteOff + 48*count⟩ ∧
      checkSteiner384 height indices root leaves ⟨height,indices,aux⟩ = true := by
  unfold consumeSteiner384 at ok
  split at ok
  · cases r : readDigest384ArrayLE cursor count with
    | none => rw [r] at ok; cases ok
    | some result =>
      obtain ⟨aux,last⟩ := result
      rw [r] at ok
      simp only [Option.bind_eq_bind, Option.bind_some] at ok
      split at ok
      · rename_i yes
        cases ok
        have sz := readDigest384ArrayLE_some_size _ _ _ _ r
        exact ⟨aux,rfl,sz.1,sz.2, by simp only [checkSteiner384, beq_self_eq_true, yes, Bool.and_self]⟩
      · cases ok
  · cases ok

theorem consumeSteiner384_binding_pointed (treeLeaves leaves : Array Digest384)
    (height : Nat) (indices : Array Nat) (count : Nat) (cursor rest : ByteCursor)
    (sz : treeLeaves.size = 2^height)
    (ok : consumeSteiner384 height indices (buildFlatMerkle384 treeLeaves).root
      leaves count cursor = some rest)
    (j : Nat) (hj : j < indices.size)
    (bad : leaves.getD j default ≠ treeLeaves.getD indices[j] default) :
    let t := buildFlatMerkle384 treeLeaves
    ∃ aux, readDigest384ArrayLE cursor count = some (aux,rest) ∧
      CollisionBetween keccakCompress384 t.calls
        (steiner384Calls keccakCompress384 t.root leaves ⟨height,indices,aux⟩) := by
  obtain ⟨aux,r,_,_,checked⟩ := consumeSteiner384_sound _ _ _ _ _ _ _ ok
  exact ⟨aux,r,checkSteiner384_binding_pointed _ _ _ _ _ sz checked _ hj bad⟩

/-- With constant compression a differing left child verifies. The binding
alternative must actually point at the distinct calls, even at height one. -/
private theorem sibling_pair_witness :
    let a : Digest384 := ⟨1,2,3,4,5,6⟩
    let t : FlatMerkleTree384 := ⟨1,#[default,default,default,a]⟩
    Good t 1 [(2,default), (3,a)] ∧
      Checked constZeroCompress384 t 1 [(2,a), (3,a)] [] [] [(a,a)] ∧
      CollisionBetween constZeroCompress384 t.calls [(a,a)] := by
  intro a t
  have valid : t.Valid constZeroCompress384 := by
    intro p hp lt
    change p < 2 at lt
    rw [show p = 1 by omega]
    rfl
  have ok : (run constZeroCompress384 t.root false 1 [(2,a),(3,a)] [] [] []).1 = true := by
    rw [run, ite_eq_left (by rfl)]
    simp only [List.tail_cons, run, List.reverse_singleton, List.isEmpty_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    rfl
  have checked := sound valid 1 [(2,a),(3,a)] [] [] [] (Nat.le_refl _) ok
  rw [run, ite_eq_left (by rfl)] at checked
  simp only [List.tail_cons, List.headD_cons, run, record, ↓reduceIte] at checked
  refine ⟨?_, checked, ?_⟩
  · rw [good_cons, good_cons]
    exact ⟨⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩, by simp [Good]⟩
  rcases checked.2 with col | ⟨hq,_⟩
  · exact col
  have eq := (hq _ List.mem_cons_self).2.2
  exact False.elim ((by decide : (1 : UInt64) ≠ 0) (congrArg Digest384.w0 eq))

end Aurora.Exec

end
