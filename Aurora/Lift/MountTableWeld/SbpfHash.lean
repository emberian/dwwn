module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable
public import Aurora.Mounts.SvmMount.Core

set_option autoImplicit false

@[expose] public section

namespace Aurora.Lift.MountTableWeld.Sbpf

open Aurora.Mounts.SvmMount

/-! ## SolBytes on the common mapped address space

The compact machine has sparse word-addressed regions. The mount uses bounded
byte arrays, input subregions and v3 rodata at region zero. Relate **reads**
at the same guest pointers, including the descriptor words. The two machines
then walk the slices independently. Neither fees nor digest values are premises.
-/

abbrev Slices := List (Nat × Nat)

def descriptor (r : SvmRegions) (ptr i : Nat) : Nat × Nat :=
  ((svmReadDw r (ptr + 16*i)).toNat, (svmReadDw r (ptr + 16*i + 8)).toNat)

def descriptors (r : SvmRegions) (ptr count : UInt64) : Slices :=
  (List.range count.toNat).map (descriptor r ptr.toNat)

def sliceBytes (r : SvmRegions) (p : Nat × Nat) : List UInt8 :=
  (List.range p.2).map fun i => svmReadByte r (p.1 + i)

def fees (ps : Slices) := (ps.map fun p => max 10 (p.2 / 2)).sum

/-- A per-descriptor memory relation. Empty slices are charged but never
dereferenced. The stack, heap and writable inputs can alias the output. -/
def SliceView (r : SvmRegions) (cfg : SvmMemCfg) (m : SvmMemory)
    (raw : ByteArray) : Nat → Slices → Prop
  | _, [] => True
  | i, (a,n) :: ps =>
    (loadLE64 raw i 8).toNat = a ∧
    (loadLE64 raw (i+8) 8).toNat = n ∧
    (n ≠ 0 → svmReadable a n = true ∧ n ≤ 2^63 - 1 ∧
      ∃ loc, m.translate cfg (UInt64.ofNat a) n false = some loc ∧
        ((m.bytes loc.region).extract loc.off (loc.off + n)).data.toList = sliceBytes r (a,n)) ∧
    SliceView r cfg m raw (i+16) ps

/-- Both bounds checks hold on this address space. Translation uses the
mount's actual post-growth memory, just as in `planHash`. -/
structure Buffers (r : SvmRegions) (cfg : SvmMemCfg) (m : SvmMemory)
    (ptr count dest : UInt64) (out : SvmLoc) : Prop where
  limit : count.toNat ≤ 20000
  writable : svmWritable dest.toNat 32 = true
  output : (m.growForWrite cfg dest 32).translate cfg dest 32 true = some out
  vector : count ≠ 0 →
    let m' := m.growForWrite cfg dest 32
    ptr.toNat % 8 = 0 ∧ svmReadable ptr.toNat (count.toNat * 16) = true ∧
    ∃ loc, m'.translate cfg ptr (count.toNat * 16) false = some loc ∧
      m'.hostAddr loc % 8 = 0 ∧
      SliceView r cfg m' (m'.bytes loc.region) loc.off (descriptors r ptr count)

private theorem SliceView.readable {r cfg m raw i ps} (h : SliceView r cfg m raw i ps) :
    ∀ p ∈ ps, p.2 = 0 ∨ svmReadable p.1 p.2 = true := by
  induction ps generalizing i with
  | nil => intro p hp; cases hp
  | cons head ps ih =>
    obtain ⟨a,n⟩ := head
    obtain ⟨_,_,mapped,tail⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · by_cases hz : n = 0
      · exact .inl hz
      · exact .inr (mapped hz).1
    · exact ih tail p hmem

private theorem compactWalk (r : SvmRegions) (ptr : Nat) (is : List Nat)
    (h : ∀ p ∈ is.map (descriptor r ptr), p.2 = 0 ∨ svmReadable p.1 p.2 = true) :
    (is.mapM fun i => do
      let a := (svmReadDw r (ptr + 16*i)).toNat
      let n := (svmReadDw r (ptr + 16*i + 8)).toNat
      guard (n == 0 || svmReadable a n)
      return (a,n) : Option Slices) = some (is.map (descriptor r ptr)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ok : ((descriptor r ptr i).2 == 0 || svmReadable (descriptor r ptr i).1
        (descriptor r ptr i).2) = true := by
      rw [Bool.or_eq_true, beq_iff_eq]
      exact h _ (List.mem_cons_self ..)
    unfold descriptor at ok
    rw [List.mapM_cons, ih (fun p hmem => h p (List.mem_cons_of_mem _ hmem))]
    simp only [ok]
    rfl

/-- The accumulated message on entry to a scan is extended by the next
piece in descriptor order, even though the scan prepends to its work list. -/
private theorem message_snoc (m : SvmMemory) (parts : List (SvmLoc × Nat))
    (loc : SvmLoc) (n : Nat) :
    (hashMessage m ((loc,n) :: parts).reverse).data.toList =
      (hashMessage m parts.reverse).data.toList ++
      ((m.bytes loc.region).extract loc.off (loc.off + n)).data.toList := by
  simp only [hashMessage, List.reverse_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil, ByteArray.toList_data_append]

private theorem SliceView.scan {r cfg m raw i ps} (h : SliceView r cfg m raw i ps)
    (out : SvmLoc) (cu start : Nat) (reads : List (UInt64 × Nat)) (parts : List (SvmLoc × Nat))
    (paid : start + fees ps + 1 ≤ cu) :
    ∃ rs qs, scanHashSlices cfg m out raw (some cu) ps.length i start reads parts =
        .ready (start + fees ps) rs m out qs ∧
      (hashMessage m qs).data.toList =
        (hashMessage m parts.reverse).data.toList ++ ps.flatMap (sliceBytes r) := by
  induction ps generalizing i start reads parts with
  | nil => exact ⟨_, _, rfl, (List.append_nil _).symm⟩
  | cons head ps ih =>
    obtain ⟨a,n⟩ := head
    obtain ⟨addr,len,mapped,tail⟩ := h
    specialize ih tail
    have cost : start + fees ((a,n) :: ps) = start + max 10 (n/2) + fees ps := by
      simp only [fees, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [cost] at paid ⊢
    rw [List.length_cons, scanHashSlices, len, List.flatMap_cons]
    by_cases hz : n = 0
    · rw [hz] at paid ⊢
      have hcu : start + 10 + 1 ≤ cu := by omega
      rw [ite_eq_left rfl, canPayHash, decide_eq_true hcu, ite_eq_left rfl]
      exact ih (start+10) reads parts paid
    · obtain ⟨_, le, loc, translated, bytes⟩ := mapped hz
      have heq : loadLE64 raw i 8 = UInt64.ofNat a := by
        rw [← addr, UInt64.ofNat_toNat]
      have hcu : start + max 10 (n/2) + 1 ≤ cu := by omega
      rw [ite_eq_right hz, ite_eq_right (Nat.not_lt.mpr le), heq, translated]
      simp only [canPayHash, decide_eq_true hcu, ↓reduceIte]
      obtain ⟨rs,qs,hscan,hmsg⟩ := ih _ ((UInt64.ofNat a,n) :: reads) ((loc,n) :: parts) paid
      rw [message_snoc, bytes, List.append_assoc] at hmsg
      exact ⟨rs,qs,hscan,hmsg⟩

theorem Buffers.plan {r cfg m ptr count dest out} (h : Buffers r cfg m ptr count dest out)
    (cu : Nat) (paid : 85 + fees (descriptors r ptr count) + 1 ≤ cu) :
    let m' := m.growForWrite cfg dest 32
    let ps := descriptors r ptr count
    ∃ rs qs, planHash cfg m ptr count dest (some cu) =
        .ready (85 + fees ps) rs m' out qs ∧
      (hashMessage m' qs).data.toList = ps.flatMap (sliceBytes r) := by
  have hcu : 85 + 1 ≤ cu := by omega
  simp only [planHash, Nat.not_lt.mpr h.limit, ↓reduceIte, canPayHash,
    decide_eq_true hcu, h.output]
  by_cases hz : count = 0
  · subst count; exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨a,_,loc,ht,b,view⟩ := h.vector hz
    obtain ⟨rs,qs,hscan,hmsg⟩ := view.scan out cu 85 [(ptr, count.toNat*16)] [] paid
    have hl : (descriptors r ptr count).length = count.toNat := by
      rw [descriptors, List.length_map, List.length_range]
    rw [hl] at hscan
    rw [ite_eq_right hz, ht]
    simp only [a, b, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    exact ⟨rs,qs,hscan,hmsg⟩

/-- The first unaffordable slice stops the mount's walk, while the
compact table tests the sum. Both report a meter fault on common buffers. -/
private theorem SliceView.exhausted {r cfg m raw i ps} (h : SliceView r cfg m raw i ps)
    (out : SvmLoc) (cu start : Nat) (reads : List (UInt64 × Nat)) (parts : List (SvmLoc × Nat))
    (paid : start + 1 ≤ cu) (short : ¬start + fees ps + 1 ≤ cu) :
    ∃ fee rs, scanHashSlices cfg m out raw (some cu) ps.length i start reads parts =
        .invalid fee rs ∧ ¬fee + 1 ≤ cu := by
  induction ps generalizing i start reads parts with
  | nil => exact False.elim (short paid)
  | cons head ps ih =>
    obtain ⟨a,n⟩ := head
    obtain ⟨addr,len,mapped,tail⟩ := h
    specialize ih tail
    have cost : start + fees ((a,n) :: ps) = start + max 10 (n/2) + fees ps := by
      simp only [fees, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [cost] at short
    rw [List.length_cons, scanHashSlices, len]
    by_cases hz : n = 0
    · rw [hz] at short ⊢
      rw [ite_eq_left rfl, canPayHash]
      by_cases hcu : start + 10 + 1 ≤ cu
      · rw [decide_eq_true hcu, ite_eq_left rfl]
        exact ih _ reads parts hcu short
      · rw [decide_eq_false hcu]
        exact ⟨_,_,rfl,hcu⟩
    · obtain ⟨_, le, loc, translated, _⟩ := mapped hz
      have heq : loadLE64 raw i 8 = UInt64.ofNat a := by rw [← addr, UInt64.ofNat_toNat]
      rw [ite_eq_right hz, ite_eq_right (Nat.not_lt.mpr le), heq, translated]
      by_cases hcu : start + max 10 (n/2) + 1 ≤ cu
      · simp only [canPayHash, decide_eq_true hcu, ↓reduceIte]
        exact ih _ ((UInt64.ofNat a,n) :: reads) ((loc,n) :: parts) hcu short
      · simp only [canPayHash, decide_eq_false hcu, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_,_,rfl,hcu⟩

theorem Buffers.exhausted {r cfg m ptr count dest out} (h : Buffers r cfg m ptr count dest out)
    (cu : Nat) (short : ¬85 + fees (descriptors r ptr count) + 1 ≤ cu) :
    ∃ fee rs, planHash cfg m ptr count dest (some cu) = .invalid fee rs ∧ ¬fee + 1 ≤ cu := by
  simp only [planHash, Nat.not_lt.mpr h.limit, ↓reduceIte, canPayHash, h.output]
  by_cases base : 85 + 1 ≤ cu
  · rw [decide_eq_true base, ite_eq_left rfl]
    have hn : count ≠ 0 := by
      intro he
      subst count
      exact short base
    obtain ⟨a,_,loc,ht,b,view⟩ := h.vector hn
    have hex := view.exhausted out cu 85 [(ptr,count.toNat*16)] [] base short
    have hl : (descriptors r ptr count).length = count.toNat := by
      rw [descriptors, List.length_map, List.length_range]
    rw [hl] at hex
    rw [ite_eq_right hn, ht]
    simp only [a,b,ne_eq,not_true_eq_false,or_self,↓reduceIte]
    exact hex
  · rw [decide_eq_false base]
    exact ⟨_,_,rfl,base⟩

def syscall : SvmHash → SvmSyscall
  | .keccak256 => .solKeccak256
  | .blake3 => .solBlake3

def key : SvmHash → UInt32
  | .keccak256 => syscallKeyKeccak256
  | .blake3 => syscallKeyBlake3

def digest (alg : SvmHash) (msg : List UInt8) : ByteArray := alg.digest ⟨msg.toArray⟩

theorem blake3_length (msg : List UInt8) : (digest .blake3 msg).size = 32 := by
  change (Aurora.Exec.Blake3.hash msg.toArray.toList).length = 32
  exact Aurora.Exec.Blake3.hash_length _

theorem Buffers.compact {r cfg m ptr count dest out} (h : Buffers r cfg m ptr count dest out) (alg : SvmHash) :
    let ps := descriptors r ptr count
    svmHashCall (syscall alg) r ptr.toNat count.toNat dest.toNat =
      some (svmWriteBytes r dest.toNat (digest alg (ps.flatMap (sliceBytes r))).data.toList,
        85 + fees ps) := by
  have g : (decide (count.toNat ≤ 20000) && svmWritable dest.toNat 32) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.limit, h.writable⟩
  have gv : (count.toNat == 0 || (ptr.toNat % 8 == 0 &&
      svmReadable ptr.toNat (count.toNat * 16))) = true := by
    by_cases hz : count = 0
    · subst count; rfl
    · obtain ⟨a,b,_⟩ := h.vector hz
      rw [a, b, beq_self_eq_true, Bool.true_and, Bool.or_true]
  have hr : ∀ p ∈ descriptors r ptr count, p.2 = 0 ∨ svmReadable p.1 p.2 = true := by
    by_cases hz : count = 0
    · subst count; intro p hp; cases hp
    · obtain ⟨_,_,_,_,_,view⟩ := h.vector hz
      exact view.readable
  unfold svmHashCall
  rw [g, gv, compactWalk r ptr.toNat (List.range count.toNat) hr]
  cases alg with
  | keccak256 =>
    simp only [syscall, digest, SvmHash.digest]
    generalize Aurora.Exec.KeccakDuplexMerkle.hash256ToBytes = f
    rfl
  | blake3 =>
    simp only [digest, SvmHash.digest, blake3Hash, List.toList_toArray]
    rfl

end Aurora.Lift.MountTableWeld.Sbpf

end
