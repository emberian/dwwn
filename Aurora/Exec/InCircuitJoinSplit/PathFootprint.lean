module

public import Aurora.Exec.InCircuitJoinSplit.Footprint
public import Aurora.Exec.InCircuitJoinSplit.Path

/-! Wire scope and serialized statement size for quaternary Merkle paths. -/

set_option autoImplicit false

public section

namespace Aurora.Exec.InCircuitJoinSplit.Footprint

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open QuadPath

variable {w off : Nat}

private theorem advance_ok {idx : Lane} (hi : LaneOk w idx) : LaneOk w (advance idx) := by
  intro j
  rw [advance]
  split
  · exact hi _
  · exact (zero w).weaken (by decide)

private theorem pack_ok {a b : Lane} (ha : LaneOk w a) (hb : LaneOk w b) :
    LaneOk w (packLane a b) := by
  intro j
  rw [packLane]
  split
  · exact ha _
  · exact hb _

private theorem limb_ok (h : off + 1024 ≤ w) (j : Nat) :
    LaneOk w (limbBits (children off) j) := by
  unfold limbBits children pick
  generalize j / 4 = n
  match n with
  | 0 => exact readHash_ok (off := off) (by omega) _
  | 1 => exact readHash_ok (off := off+256) (by omega) _
  | 2 => exact readHash_ok (off := off+512) (by omega) _
  | n+3 => exact readHash_ok (off := off+768) (by omega) _

private theorem quad_ok (h : off + 1024 ≤ w) :
    StateOk w (quadBits (children off)) := by
  intro i
  rw [quadBits]
  split
  · apply pack_ok
    · split
      · exact constLane_ok _ _
      · exact limb_ok h _
    · split
      · exact constLane_ok _ _
      · exact limb_ok h _
  · exact constLane_ok _ _

private theorem require_bound {a b : HashBits} {f : Aff} (ha : HashOk w a)
    (hb : HashOk w b) (hf : Small w 3 f) : Bound w 256 (35*256) (requireIf f a b) := by
  apply Bound.of_rows (m := 35)
  · simp only [requireIf, List.length_flatten, List.map_ofFn, Function.comp_def,
      List.length_ofFn]
    rfl
  · intro g hg
    rw [requireIf, List.mem_flatten] at hg
    obtain ⟨rs,hrs,hg⟩ := hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrs
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact fit ((ha i j).add (hb i j)) hf (zero w)

private theorem slot_bound {idx : Lane} {leaf : HashBits} {t : Aff}
    (hi : LaneOk w idx) (hl : HashOk w leaf) (ht : Small w 1 t) (h : off + 1024 ≤ w) :
    Bound w 1024 35840 (checkSlot idx t (children off) leaf) := by
  have fa := ((one w).add (hi 0)).add ((hi 1).add ht)
  have fb := ((hi 0).add ht).weaken (m := 3) (by decide)
  have fc := ((hi 1).add ht).weaken (m := 3) (by decide)
  have fd := ht.weaken (m := 3) (by decide)
  have ba := require_bound (readHash_ok (w := w) (off := off) (by omega)) hl fa
  have bb := require_bound (readHash_ok (w := w) (off := off+256) (by omega)) hl fb
  have bc := require_bound (readHash_ok (w := w) (off := off+512) (by omega)) hl fc
  have bd := require_bound (readHash_ok (w := w) (off := off+768) (by omega)) hl fd
  simp only [checkSlot, List.append_assoc]
  exact ba.append (bb.append (bc.append bd))

private theorem child_bound {idx : Lane} {leaf : HashBits}
    (hi : LaneOk w idx) (hl : HashOk w leaf) (h : off + 1025 ≤ w) :
    Bound w 2049 59419 (childRows off idx leaf) := by
  have ht := wire (w := w) (i := off+1024) (by omega)
  have bs := slot_bound (off := off) hi hl ht (by omega)
  have bt := Bound.single (fit (hi 0) (hi 1) ht)
  have ba := bool_bound (w := w) (off := off) (n := 256) (by omega)
  have bb := bool_bound (w := w) (off := off+256) (n := 256) (by omega)
  have bc := bool_bound (w := w) (off := off+512) (n := 256) (by omega)
  have bd := bool_bound (w := w) (off := off+768) (n := 256) (by omega)
  simp only [childRows, List.append_assoc]
  exact ba.append (bb.append (bc.append (bd.append (bt.append bs))))

private theorem end_bound {idx : Lane} (hi : LaneOk w idx) : Bound w 64 2048 (endRows idx) := by
  have b : Bound w 64 (19*64) (endRows idx) := by
    apply Bound.of_rows (m := 19)
    · rw [endRows, List.length_ofFn]
    · intro g hg
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact fit (hi j) (one w) (zero w)
  exact b.weaken (by decide)

theorem path_bound (d : Nat) {idx : Lane} {leaf : HashBits}
    (hi : LaneOk w idx) (hl : HashOk w leaf) (h : off+pathSize d ≤ w) :
    Bound w (40449*d+64) (6200000*d+2048) (pathRows d off idx leaf) ∧
      HashOk w (pathOut d off leaf) := by
  induction d generalizing off idx leaf with
  | zero => exact ⟨end_bound hi,hl⟩
  | succ d ih =>
    rw [pathSize, Nat.mul_succ, Nat.add_comm _ 39425, ← Nat.add_assoc] at h
    have cap : off+39425 ≤ w := Nat.le_trans (Nat.le_add_right _ _) h
    have subcap : off+1025+38400 ≤ w := by rw [Nat.add_assoc]; exact cap
    have room : off+1025 ≤ w := Nat.le_trans (Nat.le_add_right _ _) subcap
    have inner := child_bound (off := off) hi hl room
    have outer := keccak_bound (off := off+1025)
      (quad_ok (w := w) (off := off) (Nat.le_of_succ_le room)) subcap
    have out := digest_ok (w := w) (off := off+1025) subcap
    obtain ⟨rest,last⟩ := ih (off := off+39425) (advance_ok hi) out h
    rw [pathRows, pathOut, stepRows, Nat.mul_succ 40449 d, Nat.add_comm (40449*d) 40449, Nat.add_assoc 40449 (40449*d) 64,
      Nat.mul_succ 6200000 d, Nat.add_comm (6200000*d) 6200000, Nat.add_assoc 6200000 (6200000*d) 2048]
    exact ⟨((inner.append outer).append rest).weaken
      (Nat.add_le_add_right (by decide) _),last⟩

/-- The first input at depth one. The index follows the key and salt, the
leaf is the commitment digest, and the path starts after the nullifier.
The four child blocks precede the product wire used by all four selectors.
Only the bank prefix through this path is needed for these bounds. -/
private theorem depth_one_slot_witness :
    let idx := indexLane (w2NumWires + 256 + 256)
    let c := w2NumWires + 256 + 256 + 32 + 38400
    let leaf := digestOut (c + 38400 + 38400)
    let off := c + 115200 + 115200
    let w := off + pathSize 1
    let t := affWire (off + 1024)
    let f := (indicators (idx 0) (idx 1) t).a
    ((HashOk w (children off).a ∧ HashOk w leaf ∧ Small w 3 f) ∧
      (LaneOk w idx ∧ Small w 1 t ∧ off + 1024 ≤ w)) ∧
    Bound w 256 (35 * 256) (requireIf f (children off).a leaf) ∧
    Bound w 1024 35840 (checkSlot idx t (children off) leaf) ∧
    Bound w 40513 6202048 (pathRows 1 off idx leaf) := by
  intro idx c leaf off w t f
  have hi : LaneOk w idx := by
    intro j
    dsimp only [idx, indexLane]
    split
    · rename_i hj
      have room : w2NumWires + 256 + 256 + 32 ≤ w := by decide
      exact wire (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) room)
    · exact (zero w).weaken (by decide)
  have hl : HashOk w leaf := digest_ok (off := c + 38400 + 38400) (by decide)
  have ha : HashOk w (children off).a := readHash_ok (off := off) (by decide)
  have ht : Small w 1 t := wire (i := off + 1024) (by decide)
  have hf : Small w 3 f := ((one w).add (hi 0)).add ((hi 1).add ht)
  have room : off + 1024 ≤ w := by decide
  exact ⟨⟨⟨ha, hl, hf⟩, hi, ht, room⟩, require_bound ha hl hf,
    slot_bound (off := off) hi hl ht room, (path_bound (off := off) 1 hi hl (Nat.le_refl _)).1⟩

end Aurora.Exec.InCircuitJoinSplit.Footprint
end
