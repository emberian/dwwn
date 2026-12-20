module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FlatMerkle384

/-! Ordered Steiner schedules shared by the sBPF and Cancun emitters. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.SteinerSchedule
open Aurora.Prelude Aurora.Exec Aurora.Exec.KeccakDuplexMerkle

/-- Run the Steiner queue on a digest algebra. Each singleton consumes
one auxiliary position, even when the supplied proof would be too short.
The caller checks the resulting exact length. The same traversal computes
bytecode directly when each element is a digest-producing instruction list. -/
@[expose] def frontier {α : Type} (H : α → α → α) (aux : Nat → α) :
    Nat → List (Nat × α) → List (Nat × α) → Nat → List (Nat × α) × Nat
  | 0, q, _, i => (q, i)
  | h+1, [], next, i => frontier H aux h next.reverse [] i
  | h+1, (p,x)::xs, next, i =>
    let head := xs.headD (0,x)
    if p % 2 == 0 && head.1 == p+1 then
      frontier H aux (h+1) xs.tail ((p/2, H x head.2)::next) i
    else
      let v := if p % 2 = 0 then H x (aux i) else H (aux i) x
      frontier H aux (h+1) xs ((p/2, v)::next) (i+1)
termination_by h q _ _ => (h, q.length)
decreasing_by all_goals simp_wf <;> omega

@[expose] def six (x : Digest384) : List UInt64 := [x.w0,x.w1,x.w2,x.w3,x.w4,x.w5]

/-- Public test tree with a sibling pair and an unpaired right child. -/
@[expose] def demoTree384 := buildFlatMerkle384
  #[⟨1,2,3,4,5,6⟩, ⟨7,8,9,10,11,12⟩, ⟨13,14,15,16,17,18⟩, ⟨19,20,21,22,23,0xffffffffffffffff⟩]


open Steiner384

private theorem frontierInduction {α : Type} {P : Nat → List (Nat × α) → Prop}
    (root : ∀ q, P 0 q)
    (roll : ∀ h, (∀ q, P h q) → P (h+1) [])
    (take : ∀ h e xs, P (h+1) xs → P (h+1) xs.tail → P (h+1) (e::xs))
    (h : Nat) (q : List (Nat × α)) : P h q := by
  induction h generalizing q with
  | zero => exact root q
  | succ h ih =>
    have pair : P (h+1) q ∧ P (h+1) q.tail := by
      induction q with
      | nil => exact ⟨roll h ih,roll h ih⟩
      | cons e xs prev => exact ⟨take h e xs prev.1 prev.2,prev.1⟩
    exact pair.1

theorem frontier_cursor {α : Type} (H : α → α → α) (aux : Nat → α)
    (h : Nat) (q next : List (Nat × α)) (i : Nat) :
    i ≤ (frontier H aux h q next i).2 := by
  induction h, q using frontierInduction generalizing next i with
  | root q => rw [frontier]; exact Nat.le_refl i
  | roll h ih => rw [frontier]; apply ih
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    rw [frontier]
    dsimp only
    split
    · apply two
    · exact Nat.le_trans (Nat.le_succ i) (one _ _)

/-- Digest interpretation of the shared traversal agrees with the single-pass
verifier, including missing and trailing auxiliary hashes. -/
theorem frontier_digest (H : Hash) (root : Digest384) (h : Nat) (q next : List Entry)
    (aux : List Digest384) (i : Nat) (hi : i ≤ aux.length) :
    let (rows, endPos) := frontier H (fun j => aux[j]?.getD default) h q next i
    (run H root false h q next (aux.drop i) []).1 =
      (endPos == aux.length && rows.all (fun e => e.1 == 1 && digest384Eq e.2 root)) := by
  dsimp only
  induction h, q using frontierInduction generalizing next i with
  | root q =>
    rw [run, frontier]
    have e : (aux.drop i).isEmpty = (i == aux.length) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, beq_iff_eq]
      omega
    rw [e]
  | roll h ih => rw [run, frontier]; exact ih _ _ _ hi
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    have head : (xs.headD (0,x)).1 = (xs.headD (0,default)).1 := by cases xs <;> rfl
    rw [run.eq_def, frontier.eq_def]
    dsimp only
    rw [head, ← paired.eq_def]
    by_cases hp : paired p xs = true
    · rw [ite_eq_left hp, ite_eq_left hp]
      have eq : xs.headD (0,x) = xs.headD (0,default) := by
        cases xs with
        | nil =>
          have h0 : 0 = p + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).2
          omega
        | cons => rfl
      rw [eq]
      exact two _ i hi
    · rw [ite_eq_right hp, ite_eq_right hp]
      by_cases he : i = aux.length
      · subst i
        rw [List.drop_length]
        have lt := frontier_cursor H (fun j => aux[j]?.getD default) (h+1) xs
          ((p/2, if p % 2 = 0 then H x (aux[aux.length]?.getD default)
            else H (aux[aux.length]?.getD default) x)::next) (aux.length+1)
        rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt lt), Bool.false_and]
      · have hlt : i < aux.length := by omega
        rw [List.drop_eq_getElem_cons hlt, List.getElem?_eq_getElem hlt]
        simp only [Option.getD_some, inputs, parent, record, Bool.false_eq_true, ↓reduceIte]
        split <;> exact one _ _ hlt

/-- Changing the digest algebra commutes with compilation when the
auxiliary stream and the pair operation both commute. Index the left stream
at i and the right stream at offset+i to share the calldata index space. -/
theorem frontier_map {α β : Type} (f : α → β) (H : α → α → α) (G : β → β → β)
    (aux : Nat → α) (other : Nat → β) (offset : Nat)
    (hash : ∀ l r, f (H l r) = G (f l) (f r))
    (read : ∀ j, f (aux j) = other (offset+j))
    (h : Nat) (q next : List (Nat × α)) (i : Nat) :
    let row := Prod.map (id : Nat → Nat) f
    let res := frontier H aux h q next i
    frontier G other h (q.map row) (next.map row) (offset+i) =
      (res.1.map row, offset+res.2) := by
  dsimp only
  induction h, q using frontierInduction generalizing next i with
  | root q => rw [frontier, frontier]
  | roll h ih =>
    rw [List.map_nil, frontier, frontier, ← List.map_reverse]
    exact ih next.reverse [] i
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    let row := Prod.map (id : Nat → Nat) f
    have hd : (xs.map row).headD (0,f x) = row (xs.headD (0,x)) := by cases xs <;> rfl
    rw [List.map_cons, frontier.eq_def, frontier.eq_def]
    dsimp only [Prod.map, id_eq]
    dsimp only [row, Prod.map, id_eq] at hd
    rw [hd]
    split
    · have hh := two ((p/2,H x (xs.headD (0,x)).2)::next) i
      simp only [List.map_cons, Prod.map, id_eq, hash, List.map_tail] at hh
      exact hh
    · have hh := one ((p/2,if p%2=0 then H x (aux i) else H (aux i) x)::next) (i+1)
      simp only [List.map_cons, Prod.map, id_eq, apply_ite f, hash, read] at hh
      exact hh

/-- Only the shape is known at compilation. The `read` action addresses
each leaf or auxiliary digest by index in the combined input stream. -/
@[expose] def compile {α : Type} (join : α → α → α) (read : Nat → α)
    (height : Nat) (indices : Array Nat) : List (Nat × α) × Nat :=
  let q := indices.toList.zipIdx.map fun (i,j) => (2^height + i, read j)
  frontier join read height q [] indices.size

/-- A digest computed by a sequence of input reads and ordered pair
compressions. Short inputs use default padding here. Their exact length is
checked independently, just as with EVM CALLDATALOAD. -/
inductive Generates {α : Type} (join : α → α → α) (read : Nat → α)
    (values : List Digest384) : α → Digest384 → Prop where
  | input (i : Nat) : Generates join read values (read i) (values[i]?.getD default)
  | combine {l r : α} {x y : Digest384} :
      Generates join read values l x → Generates join read values r y →
      Generates join read values (join l r) (defaultCompress384 x y)

private abbrev Checked {α : Type} (join : α → α → α) (read : Nat → α)
    (values : List Digest384) :=
  {e : α × Digest384 // Generates join read values e.1 e.2}

variable {α : Type} (join : α → α → α) (read : Nat → α) (vs : List Digest384)

private def checkedRead (i : Nat) : Checked join read vs :=
  ⟨(read i, vs[i]?.getD default), .input i⟩

private def checkedJoin (l r : Checked join read vs) : Checked join read vs :=
  ⟨(join l.val.1 r.val.1, defaultCompress384 l.val.2 r.val.2), .combine l.property r.property⟩

private theorem agree_leaves (leaves : Array Digest384) (mp : SteinerMultiproof384)
    (hsize : leaves.size = mp.indices.size) :
    (mp.indices.toList.zipIdx.map fun (i,j) =>
      (2^mp.height+i, (leaves.toList ++ mp.auxHashes.toList)[j]?.getD default)) =
      queue mp leaves := by
  apply List.ext_getElem
  · simp [queue, hsize]
  intro i ha hb
  have hi : i < leaves.toList.length := by
    simpa only [List.length_map, List.length_zipIdx, Array.length_toList, hsize] using ha
  simp only [queue, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_zipWith]

/-- The code generator and digest verifier visit the same leaves in the same
order and request exactly the same auxiliary frontier. In particular an
extra or missing auxiliary digest rejects independently of the root check. -/
theorem compile_sound (root : Digest384) (leaves : Array Digest384)
    (mp : SteinerMultiproof384) (code : α) (count : Nat)
    (h : compile join read mp.height mp.indices = ([(1,code)],count))
    (hne : 0 < mp.indices.size) (ho : ordered (2^mp.height) 0 mp.indices.toList = true)
    (hh : mp.height ≤ 64) (hsize : leaves.size = mp.indices.size) :
    ∃ digest, Generates join read (leaves.toList ++ mp.auxHashes.toList) code digest ∧
      (verifySteiner384SinglePass defaultCompress384 root leaves mp = true ↔
        count = leaves.size + mp.auxHashes.size ∧ digest = root) := by
  let values := leaves.toList ++ mp.auxHashes.toList
  let H := checkedJoin join read values
  let input := checkedRead join read values
  let q := mp.indices.toList.zipIdx.map fun (i,j) => (2^mp.height+i, input j)
  let ext := fun j => input (mp.indices.size+j)
  let bytes := fun x : Checked join read values => x.val.1
  let val := fun x : Checked join read values => x.val.2
  have front := frontier_map bytes H join ext read mp.indices.size
    (fun _ _ => rfl) (fun _ => rfl) mp.height q [] 0
  have inputs (i : Nat) : val (ext i) = mp.auxHashes.toList[0+i]?.getD default := by
    change (leaves.toList ++ mp.auxHashes.toList)[mp.indices.size+i]?.getD default = _
    rw [List.getElem?_append_right (by rw [Array.length_toList, hsize]; omega),
      Array.length_toList, hsize, Nat.add_sub_cancel_left, Nat.zero_add]
  have back := frontier_map val H defaultCompress384 ext
    (fun j => mp.auxHashes.toList[j]?.getD default) 0 (fun _ _ => rfl)
    inputs mp.height q [] 0
  have qx : q.map (Prod.map id bytes) =
      mp.indices.toList.zipIdx.map fun (i,j) => (2^mp.height+i, read j) := by
    rw [show q = _ from rfl, List.map_map]
    rfl
  have qy : q.map (Prod.map id val) = queue mp leaves := by
    rw [← agree_leaves leaves mp hsize]
    simp only [q, List.map_map]
    rfl
  dsimp only at front back
  rw [qx] at front
  rw [qy, List.map_nil, Nat.zero_add] at back
  rw [compile, ← Nat.add_zero mp.indices.size] at h
  rw [List.map_nil] at front
  rw [front] at h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  generalize frontier H ext mp.height q [] 0 = res at a b back
  obtain ⟨rs,n⟩ := res
  cases rs with
  | nil => contradiction
  | cons e rest =>
    obtain ⟨p,⟨⟨program,digest⟩,hg⟩⟩ := e
    simp only [List.map_cons, Prod.map, id_eq, bytes, List.cons.injEq, Prod.mk.injEq,
      List.map_eq_nil_iff] at a
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := a
    refine ⟨digest, hg, ?_⟩
    have refines := frontier_digest defaultCompress384 root mp.height (queue mp leaves)
      [] mp.auxHashes.toList 0 (Nat.zero_le _)
    dsimp only at refines
    rw [back] at refines
    simp only [verifySteiner384SinglePass, hh, hne, hsize, beq_self_eq_true, ho, decide_true,
      Bool.true_and]
    simp only [List.drop_zero, List.map_cons, List.map_nil, Prod.map, id_eq, val,
      List.all_cons, List.all_nil, beq_self_eq_true, Bool.true_and, Bool.and_true,
      Nat.zero_add, Array.length_toList] at refines
    rw [refines, Bool.and_eq_true, beq_iff_eq, digest384Eq_eq_true_iff]
    exact and_congr (by omega) Iff.rfl

private def total {α : Type} (size : α → Nat) (q : List (Nat × α)) : Nat :=
  (q.map (fun e => size e.2)).sum

private theorem frontier_cost (size : α → Nat) (n : Nat)
    (readCost : ∀ i, size (read i) = n) (joinCost : ∀ x y, size (join x y) = size x + size y)
    (h : Nat) (q next : List (Nat × α)) (i : Nat) (fresh : h = 0 → next = []) :
    let r := frontier join read h q next i
    total size r.1 + n*i = total size q + total size next + n*r.2 := by
  dsimp only
  induction h, q using frontierInduction generalizing next i with
  | root q => rw [fresh rfl, frontier]; simp [total]
  | roll h ih =>
    rw [frontier]
    simpa only [total, List.map_nil, List.sum_nil, List.map_reverse, List.sum_reverse,
      Nat.zero_add, Nat.add_zero] using ih next.reverse [] i (fun _ => rfl)
  | take h e xs one two =>
    obtain ⟨p,x⟩ := e
    rw [frontier]
    dsimp only
    split
    · rename_i pair
      cases xs with
      | nil =>
        have h0 : 0 = p+1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pair).2
        omega
      | cons e es =>
        have ih := two ((p/2, join x e.2)::next) i (by simp)
        simp only [total, List.map_cons, List.sum_cons, List.tail_cons, List.headD_cons,
          joinCost] at ih ⊢
        omega
    · have ih := one ((p/2, if p%2=0 then join x (read i) else join (read i) x)::next) (i+1) (by simp)
      simp only [total, List.map_cons, List.sum_cons, Nat.mul_succ] at ih ⊢
      split at ih <;> rename_i hp <;> simp only [hp, ↓reduceIte, joinCost, readCost] at ih ⊢ <;> omega

/-- The sum of generated costs at the root is exactly the per-leaf cost
times the number of input digests. A target with fixed hash overhead k
uses size = byteLength + k to make combining two fragments additive. -/
theorem compile_cost (size : α → Nat) (n : Nat)
    (readCost : ∀ i, size (read i) = n) (joinCost : ∀ x y, size (join x y) = size x + size y)
    (height : Nat) (indices : Array Nat) (code : α) (count : Nat)
    (hc : compile join read height indices = ([(1,code)], count)) : size code = n*count := by
  let q := indices.toList.zipIdx.map fun (i,j) => (2^height+i,read j)
  have hq : total size q = n * indices.size := by
    suffices ∀ xs : List (Nat × Nat),
        total size (xs.map fun (i,j) => (2^height+i,read j)) = n * xs.length from by
      simpa only [List.length_zipIdx, Array.length_toList] using this indices.toList.zipIdx
    intro xs
    induction xs with
    | nil => simp [total]
    | cons e xs ih =>
      simp only [List.map_cons, total, List.sum_cons, List.length_cons, readCost, Nat.mul_succ] at ih ⊢
      omega
  have h := frontier_cost join read size n readCost joinCost height q [] indices.size (fun _ => rfl)
  unfold compile at hc
  rw [show frontier join read height q [] indices.size = _ from hc, hq] at h
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  omega

end Aurora.Target.ChainPackage.SteinerSchedule
end
