module

public import Aurora.Exec.CircuitLog
import all Aurora.Exec.CircuitLog
public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.WhirInverse384
public import Aurora.Exec.WhirRepair384
public import Aurora.Exec.WhirStages384

/-!
# Extracting the committed wire table from pre-challenge queries

For each of the sixteen interleaved columns, interpolate the Boolean values
from an aligned coset block. A common failed block is cheap to skip. If
all four candidates disagree too often, try correcting the three scalar
lanes of each column. Only the complete re-encoded rows decide agreement.
Every missing leaf or missing path counts as one disagreement.

The extractor sees the log ending at the commitment, before τ, and the
announced root. It never receives a proof, any of the answers after τ,
or the private salt. Salt is absent from the circuit relation.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab Payload width remain)
open Aurora.Exec.Scaled384 (inverseCosetBuffer repairCoset commit)

namespace Decode

abbrev Observations := Array (Option Payload)

@[expose] def height (m : Nat) : Nat := remain m + 2

/-- Reading a single column from a snapshot. A placeholder at an absent
address is used only to generate candidates. It cannot satisfy the final
check against a missing row. -/
@[expose] def symbol (rows : Observations) (col i : Nat) : W :=
  match rows.getD i none with
  | some [r] => r[col]?.getD gf192Zero
  | _ => gf192Zero

@[expose] def interpolate (n : Nat) (rows : Observations) (block : Option Nat)
    (j : Nat) : Scaled.Prepared W :=
  let ys := symbol rows j
  match block with
  | some b => inverseCosetBuffer n 2 b ys
  | none =>
    let values := Array.ofFn fun i : Fin rows.size => ys i.val
    let corrected := repairCoset n 2 values
    inverseCosetBuffer n 2 0 (fun i => corrected.getD i gf192Zero)

/-- Re-interleave columns at the original Boolean indices. -/
@[expose] def candidate (m : Nat) (rows : Observations) (block : Option Nat) : Array W :=
  let stride := 2^width m
  let cols := Array.ofFn fun j : Fin stride =>
    Scaled384.Inverse.buffer (2^remain m) (interpolate (remain m) rows block j.val).read
  Array.ofFn fun i : Fin (2^m) =>
    let j := i.val % stride
    let k := i.val / stride
    (cols.getD j #[]).getD k gf192Zero

theorem candidate_size (m : Nat) (rows : Observations) (block : Option Nat) :
    (candidate m rows block).size = 2^m := Array.size_ofFn

@[inline, expose] def tab (t : Array W) : Tab := fun i => t[i]?.getD gf192Zero

@[expose] def badRows (m : Nat) (read : Nat → Option Payload) (t : Array W) : List Nat :=
  let o := commit m 2 [tab t]
  (List.range (2^height m)).filter fun i => decide (read i ≠ some (o.row i))

/-- At rate 1/4 the RS minimum distance is at least N - k + 1. Test
2e < N - k + 1 without truncated subtraction, counting rows jointly. -/
@[expose] def close (m : Nat) (rows : Observations) (t : Array W) : Bool :=
  decide (2 * (badRows m (fun i => rows.getD i none) t).length + 2^remain m ≤ 2^height m)

@[expose] def choose (m : Nat) (rows : Observations) : List (Option Nat) → Option (Array W)
  | [] => none
  | b :: bs =>
    let t := candidate m rows b
    if close m rows t then some t else choose m rows bs

theorem choose_sound (m : Nat) (rows : Observations) (bs : List (Option Nat)) (t : Array W)
    (ok : choose m rows bs = some t) : t.size = 2^m ∧ close m rows t = true := by
  induction bs with
  | nil => cases ok
  | cons b bs ih =>
    rw [choose] at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact ⟨candidate_size _ _ _, by assumption⟩
    · exact ih ok

/-- Count the bad addresses against the specification of a prefix
lookup rather than the intermediate index. -/
@[expose] def erased (m : Nat) (root : Digest384) (log : PreChallenge384) (t : Array W) :=
  badRows m (log.rowAt root (height m)) t

theorem snapshot_badRows (m : Nat) (root : Digest384) (log : PreChallenge384) (t : Array W) :
    badRows m (fun i => (log.snapshot root (height m)).getD i none) t =
      erased m root log t := by
  unfold erased badRows
  apply List.filter_congr
  intro i hi
  dsimp only
  exact congrArg (fun y => decide (y ≠ some ((commit m 2 [tab t]).row i)))
    (PreChallenge384.snapshot_get log root _ _ (List.mem_range.mp hi))

/-- At each shifted evaluation position, the column read from a logged
commitment is exactly the univariate lift of that Boolean subtable. -/
private theorem column_symbol (m : Nat) (rows : Observations) (f : Tab) (j i : Nat)
    (hj : j < 2^width m) (hi : i < 2^height m)
    (observed : rows.getD i none = some ((commit m 2 [f]).row i)) :
    symbol rows j i = Scaled.mle (Scaled384.cosetPoint (remain m) 2 i)
      (fun a => f (2^width m * a + j)) := by
  rw [symbol, observed]
  simp only [commit, Scaled384.oracle, List.map_cons, List.map_nil,
    Scaled.slices, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Scaled.encode_eq (remain m) (2+1) (fun a => f (2^width m*a+j)) _
    (Scaled384.coset_index _ _ _ hi).2

theorem candidate_of_block (m block : Nat) (hb : block < 4) (rows : Observations) (f : Tab)
    (observed : ∀ i < 2^remain m, rows.getD (i+2^remain m*block) none =
      some ((commit m 2 [f]).row (i+2^remain m*block))) :
    candidate m rows (some block) = Array.ofFn (fun i : Fin (2^m) => f i.val) := by
  unfold candidate
  dsimp only
  apply Array.ext
  · rw [Array.size_ofFn, Array.size_ofFn]
  intro i hi _
  have jlt : i % 2^width m < 2^width m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ilt : i / 2^width m < 2^remain m := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Array.size_ofFn] at hi
    rw [remain, Nat.pow_sub_mul_pow _ (show width m ≤ m from Nat.min_le_right _ _)]
    exact hi
  rw [Array.getElem_ofFn, Array.getElem_ofFn, getD_of_lt _ (i % 2^width m) _ (by rw [Array.size_ofFn]; exact jlt),
    Array.getElem_ofFn, Scaled384.Inverse.read_buffer _ _ _ _ ilt]
  let g : Tab := fun a => f (2^width m * a + i % 2^width m)
  have col : ∀ a < 2^remain m,
      symbol rows (i % 2^width m) (a + 2^remain m * block) =
        Scaled.mle (Scaled384.cosetPoint (remain m) 2 (a + 2^remain m * block)) g := by
    intro a ha
    have bound : a + 2^remain m * block < 2^height m := by
      rw [height,Nat.pow_add,Nat.add_comm]
      have step := Nat.add_lt_add_left ha (2^remain m * block)
      rw [← Nat.mul_succ] at step
      exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ hb)
    exact column_symbol m rows f _ _ jlt bound (observed a ha)
  exact (Scaled384.inverseCoset_of_agreement (remain m) 2 block _ g col _ ilt).trans
    (congrArg f (Nat.div_add_mod _ _))

theorem candidate_exact (m : Nat) (rows : Observations) (f : Tab)
    (observed : ∀ i < 2^remain m, rows.getD i none = some ((commit m 2 [f]).row i)) :
    candidate m rows (some 0) = Array.ofFn (fun i : Fin (2^m) => f i.val) := by
  exact candidate_of_block m 0 (by decide) rows f (fun i hi => by
    rw [Nat.mul_zero,Nat.add_zero]; exact observed i hi)

/-- The first oracle only inspects admitted table offsets. This allows
materializing a function as an array without hypothesizing its values
outside the Boolean cube. -/
private theorem oracle_ext (m : Nat) (f g : Tab) (h : ∀ i < 2^m, f i = g i)
    (i : Nat) (hi : i < 2^height m) : (commit m 2 [f]).row i = (commit m 2 [g]).row i := by
  simp only [commit, Scaled384.oracle, List.map_cons, List.map_nil, Scaled.slices,
    List.map_map, List.cons.injEq, and_true]
  apply List.map_congr_left
  intro j hj
  have lt := (Scaled384.coset_index _ _ _ hi).2
  change Scaled.encode _ _ (fun a => f (2^width m*a+j)) (Scaled384.cosetIndex (remain m) 2 i) =
    Scaled.encode _ _ (fun a => g (2^width m*a+j)) (Scaled384.cosetIndex (remain m) 2 i)
  rw [Scaled.encode_eq _ _ _ _ lt, Scaled.encode_eq _ _ _ _ lt]
  apply Scaled.mle_congr
  intro a ha
  rw [Scaled.codePoint_length] at ha
  have iv : 2^width m * a + j < 2^width m * (a+1) := by
    rw [Nat.mul_succ]; exact Nat.add_lt_add_left (List.mem_range.mp hj) _
  have cap := Nat.mul_le_mul_left (2^width m) ha
  rw [Nat.mul_comm _ (2^remain m), remain, Nat.pow_sub_mul_pow _ (show width m ≤ m from Nat.min_le_right _ _)] at cap
  exact h _ (Nat.lt_of_lt_of_le iv cap)

theorem close_exact (m : Nat) (rows : Observations) (f : Tab)
    (observed : ∀ i < 2^height m, rows.getD i none = some ((commit m 2 [f]).row i)) :
    close m rows (Array.ofFn fun i : Fin (2^m) => f i.val) = true := by
  let t := Array.ofFn fun i : Fin (2^m) => f i.val
  have atIndex : ∀ i < 2^m, f i = tab t i := by
    intro i hi
    rw [tab, show t = _ from rfl, Array.getElem?_ofFn, dite_eq_left hi]
    rfl
  have zero : badRows m (fun i => rows.getD i none) t = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi bad
    have lt := List.mem_range.mp hi
    exact of_decide_eq_true bad ((observed i lt).trans (congrArg some (oracle_ext m f _ atIndex i lt)))
  change close m rows t = true
  rw [close,zero,List.length_nil,Nat.mul_zero,Nat.zero_add]
  exact decide_eq_true (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

private theorem choose_accepts (m : Nat) (rows : Observations) (bs : List (Option Nat)) (b : Nat)
    (mem : some b ∈ bs) (ok : close m rows (candidate m rows (some b)) = true) :
    ∃ t, choose m rows bs = some t := by
  induction bs with
  | nil => cases mem
  | cons x xs ih =>
    rw [choose]
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i bad
      rcases List.mem_cons.mp mem with rfl | tail
      · exact False.elim (bad ok)
      · exact ih tail

private theorem materialize_tab (m : Nat) (t : Array W) (sz : t.size = 2^m) :
    (Array.ofFn fun i : Fin (2^m) => tab t i.val) = t := by
  apply Array.ext
  · rw [Array.size_ofFn,sz]
  intro i _ hit
  rw [Array.getElem_ofFn,tab, Array.getElem?_eq_getElem hit]
  rfl

end Decode

/-- Extract the table on the admitted depth range only. The five attempts
are lazy, so an honest oracle needs only the first interpolation. -/
@[expose] def extractTable384 (m : Nat) (root : Digest384) (log : PreChallenge384) :
    Option (Array W) :=
  if 8 ≤ m ∧ m ≤ 14 then
    Decode.choose m (log.snapshot root (Decode.height m)) [some 0,some 1,some 2,some 3,none]
  else none

/-- Exact recovery when the frozen log opens every row of the committed
oracle, including all unused padding. No private oracle is passed to the
extractor. -/
theorem extractTable384_exact (m : Nat) (f : Tab) (root : Digest384) (log : PreChallenge384)
    (size : 8 ≤ m ∧ m ≤ 14)
    (obs : ∀ i < 2^Decode.height m,
      log.rowAt root (Decode.height m) i = some ((commit m 2 [f]).row i)) :
    extractTable384 m root log = some (Array.ofFn fun i : Fin (2^m) => f i.val) := by
  let rows := log.snapshot root (Decode.height m)
  have observed (i : Nat) (hi : i < 2^Decode.height m) :
      rows.getD i none = some ((commit m 2 [f]).row i) :=
    (log.snapshot_get root _ i hi).trans (obs _ hi)
  have lt : 2^remain m ≤ 2^Decode.height m :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  rw [extractTable384, ite_eq_left size, Decode.choose]
  dsimp only
  rw [Decode.candidate_exact m rows f (fun i hi => observed i (Nat.lt_of_lt_of_le hi lt)),
    ite_eq_left (Decode.close_exact m rows f observed)]

theorem extractTable384_agreement (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W) (ok : extractTable384 m root log = some t) :
    t.size = 2^m ∧ 2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m := by
  unfold extractTable384 at ok
  split at ok
  · obtain ⟨sz,h⟩ := Decode.choose_sound _ _ _ _ ok
    rw [Decode.close, Decode.snapshot_badRows] at h
    exact ⟨sz,of_decide_eq_true h⟩
  · contradiction

/-- Correctable errors may be scattered through three strata. If any
one of the four aligned blocks is clean, extraction must return a table
within the full-row radius, without relying on the fallback locator. -/
theorem extractTable384_aligned (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W) (size : 8 ≤ m ∧ m ≤ 14) (sz : t.size = 2^m) (b : Nat) (hb : b < 4)
    (near : 2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m)
    (clean : ∀ i < 2^remain m, i + 2^remain m * b ∉ Decode.erased m root log t) :
    ∃ u, extractTable384 m root log = some u ∧ u.size = 2^m ∧
      2 * (Decode.erased m root log u).length + 2^remain m ≤ 2^Decode.height m := by
  let rows := log.snapshot root (Decode.height m)
  have block : Decode.candidate m rows (some b) = t := by
    refine (Decode.candidate_of_block m b hb rows (Decode.tab t) ?_).trans (Decode.materialize_tab m t sz)
    intro i hi
    have pos : i + 2^remain m * b < 2^Decode.height m := by
      rw [Decode.height,Nat.pow_add,Nat.add_comm]
      have step := Nat.add_lt_add_left hi (2^remain m * b)
      rw [← Nat.mul_succ] at step
      exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ hb)
    rw [show rows = _ from rfl, log.snapshot_get _ _ _ pos]
    apply Decidable.byContradiction
    intro bad
    exact clean i hi (List.mem_filter.mpr ⟨List.mem_range.mpr pos, decide_eq_true bad⟩)
  have check : Decode.close m rows (Decode.candidate m rows (some b)) = true := by
    rw [block, Decode.close, show rows = _ from rfl, Decode.snapshot_badRows]
    exact decide_eq_true near
  have member : some b ∈ [some 0, some 1, some 2, some 3, none] := by
    have listed : ∀ i : Fin 4, some i.val ∈ [some 0, some 1, some 2, some 3, none] := by decide
    exact listed ⟨b,hb⟩
  obtain ⟨u,hu⟩ := Decode.choose_accepts _ _ _ _ member check
  have returned : extractTable384 m root log = some u := by
    rw [extractTable384,ite_eq_left size]; exact hu
  exact ⟨u,returned,extractTable384_agreement _ _ _ _ returned⟩

theorem extractTable384_size (m : Nat) (root : Digest384) (log : PreChallenge384) (t : Array W)
    (ok : extractTable384 m root log = some t) : t.size = 2^m :=
  (extractTable384_agreement m root log t ok).1

/-- A nonsuspect address has a concrete row and an authenticated preimage
at exactly this address in the pre-challenge compression log. -/
theorem extractTable384_logged (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W) (ok : extractTable384 m root log = some t)
    (i : Nat) (inRange : i < 2^Decode.height m) (good : i ∉ Decode.erased m root log t) :
    let row := (commit m 2 [Decode.tab t]).row i
    2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m ∧
    row ∈ log.rows ∧
    Aurora.Proof.QromDuplex.extractPreChallengeLeaf384 keccakCompress384 log.compressions root
      (heapDirections (Decode.height m) (2^Decode.height m + i)) = some (Scaled384.rowHash row) := by
  intro row
  refine ⟨(extractTable384_agreement _ _ _ _ ok).2, ?_⟩
  apply PreChallenge384.rowAt_sound
  apply Decidable.byContradiction
  intro mismatch
  exact good (List.mem_filter.mpr ⟨List.mem_range.mpr inRange, decide_eq_true mismatch⟩)

/-- The physical salt selected the pad column. The relation checks only
the leading wire vector, so use a fixed salt in the returned witness. -/
@[expose] def witnessOfTable (s : CircuitDynamicStatement) (t : Array W) : CircuitDynamicWitness :=
  ⟨t.extract 0 s.numWires, ⟨0,0,0,0,0,0⟩⟩

@[expose] def extractCircuitWitness384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) : Option CircuitDynamicWitness :=
  (extractTable384 s.depth root log).map (witnessOfTable s)

theorem witnessOfTable_size (s : CircuitDynamicStatement) (t : Array W) (sz : t.size = 2^s.depth) :
    (witnessOfTable s t).privWires.size = s.numWires := by
  have h : s.numWires ≤ t.size := by
    rw [sz]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  rw [witnessOfTable, Array.size_extract, Nat.sub_zero, Nat.min_eq_left h]

private theorem slice_wire {α : Type} (t : Array α) (len i : Nat) (hi : i < len) :
    (t.extract 0 len)[i]? = t[i]? := by
  have go (n j : Nat) (a : Array α) (size : a.size = j) (bound : j+n ≤ t.size)
      (agree : ∀ k < j, a[k]? = t[k]?) (lt : i < j+n) :
      (Array.extract.loop t n j a)[i]? = t[i]? := by
    induction n generalizing j a with
    | zero =>
      rw [Array.extract.loop]
      split <;> exact agree i lt
    | succ n ih =>
      have hj : j < t.size := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) bound
      rw [Array.extract.loop,dite_eq_left hj]
      apply ih (j+1) (a.push (t.getInternal j hj))
      · rw [Array.size_push, size]
      · rw [Nat.succ_add]; exact bound
      · intro k hk
        have hk' : k < (a.push (t.getInternal j hj)).size := by rw [Array.size_push, size]; exact hk
        rw [Array.getElem?_eq_getElem hk']
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with old | last
        · have inA : k < a.size := size.symm ▸ old
          rw [Array.getElem_push_lt inA, ← Array.getElem?_eq_getElem inA]
          exact agree k old
        · subst k
          rw [Array.getElem?_eq_getElem hj]
          cases size
          rw [Array.getElem_push_eq]
          rfl
      · rw [Nat.succ_add]; exact lt
  rcases Nat.lt_or_ge i t.size with inT | out
  · exact go (min len t.size) 0 (Array.emptyWithCapacity _) rfl
      (by rw [Nat.zero_add]; exact Nat.min_le_right _ _) (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (by rw [Nat.zero_add]; exact Nat.lt_min.mpr ⟨hi,inT⟩)
  · rw [Array.getElem?_eq_none out, Array.getElem?_eq_none]
    rw [Array.size_extract, Nat.sub_zero]
    exact Nat.le_trans (Nat.min_le_right _ _) out

theorem witnessOfTable_get (s : CircuitDynamicStatement) (t : Array W) (i : Nat)
    (hi : i < s.numWires) : (witnessOfTable s t).privWires[i]? = t[i]? :=
  slice_wire t s.numWires i hi

theorem witnessOfTable_wire (s : CircuitDynamicStatement) (t : Array W) (i : Nat)
    (hi : i < s.numWires) :
    (witnessOfTable s t).privWires[i]?.getD gf192Zero = t[i]?.getD gf192Zero := by
  rw [witnessOfTable_get _ _ _ hi]

theorem extractCircuitWitness384_spec (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (w : CircuitDynamicWitness)
    (ok : extractCircuitWitness384 s root log = some w) :
    ∃ t, extractTable384 s.depth root log = some t ∧
      2 * (Decode.erased s.depth root log t).length + 2^remain s.depth ≤ 2^Decode.height s.depth ∧
      w.privWires.size = s.numWires ∧
      ∀ i < s.numWires, w.privWires[i]? = t[i]? := by
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp ok
  have h := extractTable384_agreement s.depth root log t ht
  exact ⟨t,ht,h.2,witnessOfTable_size _ _ h.1,witnessOfTable_get _ _⟩

namespace PreChallenge384

open Aurora.Proof.QromDuplex
attribute [local instance] decideDigest384

/-- Equality is only required on inputs observed while constructing this
specific tree. A failed replay points to a pair of conflicting calls. -/
private theorem walk_or_collision (t : FlatMerkleTree384) (valid : t.Valid keccakCompress384)
    (h p : Nat) (fit : h ≤ t.height) (lo : 2^h ≤ p) (hi : p < 2^(h+1)) :
    PrefixIndex.walk (PrefixIndex.parents t.calls) t.root (heapDirections h p) = some (t.node p) ∨
      CollisionBetween keccakCompress384 t.calls t.calls := by
  induction h generalizing p with
  | zero =>
    have hp : p = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    rw [hp]
    exact .inl rfl
  | succ h ih =>
    let j := p/2
    have low : 2^h ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (by rw [Nat.pow_succ] at lo; exact lo)
    have high : j < 2^(h+1) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [Nat.pow_succ] at hi; exact hi)
    have L : 1 ≤ j := Nat.le_trans Nat.one_le_two_pow low
    have U : j < 2^t.height := Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) fit)
    have member : (t.node (2*j), t.node (2*j+1)) ∈ t.calls := by
      apply List.mem_map.mpr
      refine ⟨j, List.mem_reverse.mpr (List.mem_range'_1.mpr ⟨L, ?_⟩), rfl⟩
      rw [Nat.add_sub_of_le Nat.one_le_two_pow]
      exact U
    rcases ih j (Nat.le_of_succ_le fit) low high with success | coll
    · rw [heapDirections, PrefixIndex.walk, success]
      simp only [Option.bind_eq_bind, Option.bind_some, PrefixIndex.parents,
        PrefixIndex.lookup_index _ _ (Nat.zero_lt_succ _)]
      cases q : t.calls.find? (fun e => decide (keccakCompress384 e.1 e.2 = t.node j)) with
      | none =>
        exact False.elim (List.find?_eq_none.mp q _ member (decide_eq_true (valid j L U).symm))
      | some pair =>
        obtain ⟨a,b⟩ := pair
        have found := List.find?_some q
        have eq : keccakCompress384 a b = t.node j := of_decide_eq_true found
        cases matchPair : decide (a = t.node (2*j) ∧ b = t.node (2*j+1)) with
        | false =>
          refine .inr ⟨a,b,_,_,List.mem_of_find?_eq_some q,member,?_,eq.trans (valid j L U)⟩
          cases same : decide (a = t.node (2*j)) with
          | false => exact .inl (of_decide_eq_false same)
          | true => exact .inr fun e => of_decide_eq_false matchPair ⟨of_decide_eq_true same,e⟩
        | true =>
          obtain ⟨ea,eb⟩ := of_decide_eq_true matchPair
          left
          have hp : 2*j + p%2 = p := Nat.div_add_mod _ _
          rcases Nat.mod_two_eq_zero_or_one p with even | odd
          · rw [even,Nat.add_zero] at hp
            rw [even,ea,hp]
            rfl
          · rw [odd] at hp
            rw [odd,eb,hp]
            rfl
    · exact .inr coll

/-- The two conflicting leaf inputs, if any, must both occur in the frozen
finite transcript. A global collision in the hash domain is insufficient. -/
@[expose] def Alias (log : PreChallenge384) : Prop :=
  CollisionBetween keccakCompress384 log.compressions log.compressions ∨
    ∃ x ∈ log.rows, ∃ y ∈ log.rows, x ≠ y ∧ Scaled384.rowHash x = Scaled384.rowHash y

private theorem observed_or_alias (h : Nat) (rows : Nat → Payload)
    (i : Nat) (hi : i < 2^h) :
    let t := buildFlatMerkle384 (Scaled384.rowLeaves h rows)
    let log := ofOracle ⟨rows,t⟩
    log.rowAt t.root h i = some (rows i) ∨ log.Alias := by
  intro t log
  let leaves := Scaled384.rowLeaves h rows
  have sz : leaves.size = 2^h := Scaled384.rowLeaves_size _ _
  have height : t.height = h := buildFlatMerkle384_height _ _ sz
  have mem : rows i ∈ log.rows :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr (by rw [height]; exact hi),rfl⟩
  have limit : 2^h+i < 2^(h+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.add_lt_add_left hi _
  rcases walk_or_collision t (buildFlatMerkle384_valid _ _ sz) h (2^h+i)
      (Nat.le_of_eq height.symm) (Nat.le_add_right _ _) limit with replayed | coll
  · have lt : i < leaves.size := by rw [sz]; exact hi
    have leaf : t.node (2^h+i) = Scaled384.rowHash (rows i) :=
      (buildFlatMerkle384_leaf leaves h i sz lt).trans
        ((getD_of_lt leaves i default lt).symm.trans (Scaled384.rowLeaves_get h rows i hi))
    rw [leaf,PrefixIndex.walk_eq] at replayed
    unfold rowAt
    change extractPreChallengeLeaf384 keccakCompress384 t.calls t.root
      (heapDirections h (2^h+i)) >>= _ = _ ∨ _
    rw [replayed,Option.bind_eq_bind,Option.bind_some]
    cases hit : log.rows.find? (fun r => decide (Scaled384.rowHash r = Scaled384.rowHash (rows i))) with
    | none => exact False.elim (List.find?_eq_none.mp hit _ mem (decide_eq_true rfl))
    | some x =>
      cases equal : decide (x = rows i) with
      | true => exact .inl (congrArg some (of_decide_eq_true equal))
      | false =>
        have found := List.find?_some hit
        exact .inr (.inr ⟨x,List.mem_of_find?_eq_some hit,_,mem,
          of_decide_eq_false equal, of_decide_eq_true found⟩)
  · exact .inr (.inl coll)

end PreChallenge384

/-- On the construction transcript of any supported commitment, the
extractor either returns the exact full table or the prefix itself contains
two distinct inputs with the same output. -/
theorem extractTable384_ofOracle (m : Nat) (f : Tab) (size : 8 ≤ m ∧ m ≤ 14) :
    let o := commit m 2 [f]
    let log := PreChallenge384.ofOracle o
    extractTable384 m o.tree.root log = some (Array.ofFn fun i : Fin (2^m) => f i.val) ∨
      log.Alias := by
  intro o log
  let good := fun i => decide (log.rowAt o.tree.root (Decode.height m) i = some (o.row i))
  cases h : (List.range (2^Decode.height m)).all good with
  | false =>
    obtain ⟨i,hi,bad⟩ := List.all_eq_false.mp h
    right
    exact (PreChallenge384.observed_or_alias (Decode.height m) o.row i (List.mem_range.mp hi)).resolve_left
      (fun e => bad (decide_eq_true e))
  | true =>
    exact .inl (extractTable384_exact m f _ _ size
      (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))))

/-- On valid input the actual committed wire vector is recovered from its
oracle log. If recovery disagrees then the log supplies distinct inputs with
equal digest. The salt in the returned wrapper is immaterial to validity. -/
theorem extractCircuitWitness384_honest (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) :
    let log := PreChallenge384.ofOracle (commit s.depth 2 [(witnessBank s w).read])
    (∃ v, extractCircuitWitness384 s (commitCircuit384 s w) log = some v ∧
      v.privWires = w.privWires ∧ ValidCircuitWitness s v = true) ∨ log.Alias := by
  intro log
  have hp := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1
  have size : w.privWires.size = s.numWires := of_decide_eq_true hp.2
  have fit : 8 ≤ s.depth ∧ s.depth ≤ 14 :=
    ⟨Nat.le_max_left _ _, (s.bounds hp.1).2.2⟩
  rcases extractTable384_ofOracle s.depth (witnessBank s w).read fit with ok | alias
  · let t := Array.ofFn fun i : Fin (2^s.depth) => (witnessBank s w).read i.val
    let v := witnessOfTable s t
    have vs : v.privWires.size = s.numWires := witnessOfTable_size s t Array.size_ofFn
    have eq : v.privWires = w.privWires := by
      apply Array.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i s.numWires with inside | outside
      · have hi : i < 2^s.depth := Nat.lt_of_lt_of_le inside (Nat.le_trans
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity)
        have h := Array.getElem?_eq_getElem (xs := w.privWires) (i := i) (by rw [size]; exact inside)
        rw [show v = _ from rfl, witnessOfTable_get s t i inside]
        simp only [t, Array.getElem?_ofFn, dite_eq_left hi, witnessBank,
          Scaled.materialize_eq, ite_eq_left inside, h, Option.getD_some]
      · rw [Array.getElem?_eq_none (vs.symm ▸ outside), Array.getElem?_eq_none (size.symm ▸ outside)]
    left
    refine ⟨v,?_,eq,?_⟩
    · change (extractTable384 s.depth (commit s.depth 2 [(witnessBank s w).read]).tree.root log).map
        (witnessOfTable s) = _
      rw [ok]; rfl
    · rw [ValidCircuitWitness,eq]
      exact valid
  · exact .inr alias

end Aurora.Exec.Circuit384
end

