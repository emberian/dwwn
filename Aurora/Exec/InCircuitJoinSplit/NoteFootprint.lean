module

public import Aurora.Exec.InCircuitJoinSplit.PathFootprint
public import Aurora.Exec.InCircuitJoinSplit.Notes

/-! The size of an opening depends on the public depth alone. Each bound
includes slots for both the private amount bits and the public digest pins. -/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.Footprint
open Aurora.Prelude Aurora.Exec.PrivateWorkloads

variable {w off slot : Nat} {amount idx : Lane} {leaf key owner salt : HashBits}

theorem amount_ok (h : off+64 ≤ w) : LaneOk w (amountLane off) := by
  intro i
  rw [amountLane]
  exact wire (by omega)

private theorem index_ok (h : off+32 ≤ w) : LaneOk w (indexLane off) := by
  intro i
  rw [indexLane]
  split
  · exact wire (by omega)
  · exact (zero w).weaken (by decide)

private theorem tagged_ok (tag domain : UInt64) (ha : LaneOk w amount) :
    HashOk w (tagged tag amount domain) := by
  intro i
  rw [tagged]
  split <;> first | exact ha | exact constLane_ok _ _

private theorem commit_bound (asset : Hash256) (ha : LaneOk w amount)
    (ho : HashOk w owner) (hs : HashOk w salt) (hw : off+115200 ≤ w) :
    Bound w 115200 17395200 (commitRows off asset amount owner salt) :=
  tree_bound (off := off) (tagged_ok _ _ ha) (constHash_ok w asset) ho hs hw

private theorem out_ok (h : off+115200 ≤ w) : HashOk w (treeOut off) :=
  digest_ok (off := off+38400+38400) (by rw [Nat.add_assoc,Nat.add_assoc]; exact h)

private theorem room {start a b : Nat} (h : start + (a+b) ≤ w) :
    start+a ≤ w ∧ start+a+b ≤ w := by
  rw [← Nat.add_assoc] at h
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) h,h⟩

theorem output_bound (asset : Hash256) (ha : LaneOk w amount)
    (hw : off+outputSize ≤ w) (hs : slot+4 ≤ 27) :
    Bound w 115716 17408076 (outputRows off slot asset amount) := by
  rw [outputSize] at hw
  obtain ⟨ho,tail⟩ := room hw
  obtain ⟨hr,hc⟩ := room tail
  have a := bool_bound (off := off) (n := 256) ho
  have b := bool_bound (off := off+256) (n := 256) hr
  have c := commit_bound (off := off+256+256) asset ha
    (readHash_ok (off := off) ho) (readHash_ok (off := off+256) hr) hc
  have p := pin_bound (off := slot) (out_ok (off := off+256+256) hc) hs
  exact a.append (b.append (c.append p))

private theorem membership_bound (d : Nat) (hl : HashOk w leaf) (hk : HashOk w key)
    (hi : LaneOk w idx) (hw : off+115200+pathSize d ≤ w) (hs : slot+4 ≤ 27) :
    Bound w (115200+(4+(40449*d+64+4))) (17395200+(1100+(6200000*d+2048+1100)))
      (membershipRows d off slot leaf key idx) := by
  have sub : off+115200 ≤ w := Nat.le_trans (Nat.le_add_right _ _) hw
  have nf : Bound w 115200 17395200 (nfRows off leaf key idx) :=
    tree_bound (off := off) (constHash_ok w _) hl (tagged_ok _ _ hi) hk sub
  have pn := pin_bound (off := slot) (out_ok (off := off) sub) hs
  obtain ⟨path,last⟩ := path_bound (off := off+115200) d hi hl hw
  exact nf.append (pn.append (path.append (pin_bound (off := 0) last (by decide))))

theorem input_bound (d : Nat) (asset : Hash256) (ha : LaneOk w amount)
    (hw : off+inputSize d ≤ w) (hs : slot+4 ≤ 27) :
    Bound w (269416+40449*d) (40605560+6200000*d) (inputRows d off slot asset amount) := by
  rw [inputSize] at hw
  let o := off+256+256+32
  let c := o+38400
  obtain ⟨hk,t1⟩ := room hw
  obtain ⟨hsalt,t2⟩ := room t1
  obtain ⟨hidx,t3⟩ := room t2
  obtain ⟨ho,t4⟩ := room t3
  obtain ⟨hc,t5⟩ := room t4
  rw [← Nat.add_assoc] at t5
  have a := bool_bound (off := off) (n := 256) hk
  have b := bool_bound (off := off+256) (n := 256) hsalt
  have i := bool_bound (off := off+256+256) (n := 32) hidx
  have keyOk := readHash_ok (off := off) hk
  have idxOk := index_ok (off := off+256+256) hidx
  have ownerRows := compress_bound (off := o) (constHash_ok w ownerTag) keyOk ho
  have cm := commit_bound (off := c) asset ha (digest_ok (off := o) ho)
    (readHash_ok (off := off+256) hsalt) hc
  have rest := membership_bound (off := c+115200) (slot := slot) d
    (out_ok (off := c) hc) keyOk idxOk t5 hs
  have all := a.append (b.append (i.append (ownerRows.append (cm.append rest))))
  refine ⟨all.fits, all.len.trans ?_, Nat.le_trans all.words ?_⟩
  · rw [Nat.add_assoc (40449*d) 64 4, Nat.add_comm (40449*d) (64+4)]
    simp only [← Nat.add_assoc]
  · rw [Nat.add_assoc (6200000*d) 2048 1100, Nat.add_comm (6200000*d) (2048+1100)]
    simp only [← Nat.add_assoc]
    exact Nat.le_refl _

end Aurora.Exec.InCircuitJoinSplit.Footprint
end
