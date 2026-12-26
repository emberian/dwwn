module

public import Aurora.Exec.InCircuitJoinSplit.Compression
public import Aurora.Exec.InCircuitJoinSplit.Pins
public import Aurora.Exec.CircuitStatementCodec

/-! Bounds for the 27-word JoinSplit header. Track the number of sparse
terms while constructing a column, then charge each completed gate its
serialized size. All subcircuits share a single private bank of size w. -/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.Footprint

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit

@[expose] def fitsAff (w : Nat) (a : Aff) : Bool :=
  (a.inputs.all fun t => decide (t.1 < 27)) && (a.wires.all fun t => decide (t.1 < w))

@[expose] def fitsRow (w : Nat) (g : GateRow W) : Bool :=
  fitsAff w g.left && fitsAff w g.right && fitsAff w g.out

@[expose] def rowsFit (w : Nat) (rs : Rows) : Bool := rs.all (fitsRow w)

structure Small (w k : Nat) (a : Aff) : Prop where
  fits : fitsAff w a = true
  terms : a.inputs.length + a.wires.length ≤ k

@[expose] def LaneOk (w : Nat) (a : Lane) : Prop := ∀ j, Small w 1 (a j)
@[expose] def HashOk (w : Nat) (a : HashBits) : Prop := ∀ i, LaneOk w (a i)
@[expose] def StateOk (w : Nat) (a : KBits) : Prop := ∀ i, LaneOk w (a i)

structure Fits (w m : Nat) (g : GateRow W) : Prop where
  fits : fitsRow w g = true
  words : affineWordCount g.left + affineWordCount g.right + affineWordCount g.out ≤ m

structure Bound (w n m : Nat) (rs : Rows) : Prop where
  fits : rowsFit w rs = true
  len : rs.length = n
  words : rowsWordCount rs ≤ m

variable {w i off n n' m m' k l : Nat} {a b c : Aff} {rs ss : Rows} {g : GateRow W}

theorem Small.add (ha : Small w k a) (hb : Small w l b) : Small w (k+l) (affAdd a b) := by
  constructor
  · have fa := ha.fits
    have fb := hb.fits
    simp only [fitsAff,affAdd,List.all_append,Bool.and_eq_true] at fa fb ⊢
    exact ⟨⟨fa.1,fb.1⟩,fa.2,fb.2⟩
  · have := ha.terms
    have := hb.terms
    simp only [affAdd,List.length_append]
    omega

theorem Small.weaken (ha : Small w k a) (h : k ≤ m) : Small w m a :=
  ⟨ha.fits,Nat.le_trans ha.terms h⟩

theorem zero (w : Nat) : Small w 0 affZero := ⟨rfl,Nat.le_refl _⟩
theorem one (w : Nat) : Small w 0 affOne := ⟨rfl,Nat.le_refl _⟩
theorem const (w : Nat) (x : W) : Small w 0 (affConst x) := ⟨rfl,Nat.le_refl _⟩
theorem wire (h : i < w) : Small w 1 (affWire i) := by
  exact ⟨by simp [fitsAff,affWire,h], Nat.le_refl _⟩

theorem constLane_ok (w : Nat) (u : UInt64) : LaneOk w (constLane u) :=
  fun _ => (const w _).weaken (by decide)

theorem constHash_ok (w : Nat) (x : Hash256) : HashOk w (constHash x) :=
  fun _ => constLane_ok w _

theorem readHash_ok (h : off+256 ≤ w) : HashOk w (readHash off) := by
  intro i j
  rw [readHash]
  exact wire (by omega)

theorem digest_ok (h : off+38400 ≤ w) : HashOk w (digestOut off) := by
  intro i j
  simp only [digestOut,kOut]
  exact wire (by omega)

theorem fit (ha : Small w k a) (hb : Small w l b) (hc : Small w n c) :
    Fits w (15+4*(k+l+n)) ⟨a,b,c⟩ := by
  constructor
  · simp only [fitsRow,ha.fits,hb.fits,hc.fits,Bool.and_self]
  · have := ha.terms
    have := hb.terms
    have := hc.terms
    simp only [affineWordCount]
    omega

theorem Bound.of_rows (len : rs.length = n) (h : ∀ g ∈ rs, Fits w m g) :
    Bound w n (m*n) rs := by
  refine ⟨List.all_eq_true.mpr fun g hg => (h g hg).fits,len,?_⟩
  subst n
  induction rs with
  | nil => exact Nat.le_refl _
  | cons g rs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (h g (.head _)).words (ih fun x hx => h x (.tail g hx))

theorem Bound.single (h : Fits w m g) : Bound w 1 m [g] :=
  ⟨by simpa only [rowsFit,List.all_cons,List.all_nil,Bool.and_true] using h.fits, rfl,
    Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) h.words⟩

theorem Bound.append (ha : Bound w n m rs) (hb : Bound w n' m' ss) :
    Bound w (n+n') (m+m') (rs ++ ss) := by
  refine ⟨?_,by rw [List.length_append,ha.len,hb.len],?_⟩
  · rw [rowsFit, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨ha.fits,hb.fits⟩
  · rw [← rowsWords_length,List.flatMap_append,List.length_append,rowsWords_length,rowsWords_length]
    exact Nat.add_le_add ha.words hb.words

theorem Bound.weaken (h : Bound w n m rs) (hm : m ≤ m') : Bound w n m' rs :=
  ⟨h.fits,h.len,Nat.le_trans h.words hm⟩

theorem bool_bound (h : off+n ≤ w) : Bound w n (23*n) (boolRangeRows off n) := by
  apply Bound.of_rows (m := 23) (by simp [boolRangeRows])
  simp only [boolRangeRows,List.forall_mem_map,List.mem_range]
  intro j hj
  have bit := wire (show off+j < w by omega)
  exact fit bit (bit.add (one w)) (zero w)

open Keccak Aurora.Target.ChainPackage.KeccakSchedule

private theorem column_ok {a : KBits} (ha : StateOk w a) (i : Fin 5) (j : Fin 64) :
    Small w 5 (column a i j) := by
  unfold column
  exact ((((ha _ j).add (ha _ j)).add (ha _ j)).add (ha _ j)).add (ha _ j)

private theorem theta_ok {a : KBits} (ha : StateOk w a) (i : Fin 25) (j : Fin 64) :
    Small w 11 (rhoPi (theta a) i j) := by
  unfold rhoPi theta
  exact (ha _ _).add ((column_ok ha _ _).add (column_ok ha _ _))

private theorem round_bound {a : KBits} (ha : StateOk w a) (h : off+1600 ≤ w) (rc : UInt64) :
    Bound w 1600 (151*1600) (roundRows off a rc) := by
  apply Bound.of_rows (m := 151) (by rw [roundRows,List.length_ofFn])
  intro g hg
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hg
  simp only [chiRow,readShared,share,Array.getElem?_ofFn,dite_eq_left (Fin.isLt _),
    Option.getD_some]
  exact fit ((one w).add (theta_ok ha _ _)) (theta_ok ha _ _)
    ((wire (show off+t.val < w by omega)).add ((const w _).add (theta_ok ha _ _)))

private theorem rounds_bound (cs : List UInt64) {a : KBits}
    (ha : StateOk w a) (h : off+1600*cs.length ≤ w) :
    Bound w (1600*cs.length) (241600*cs.length) (constraints cs off a) := by
  induction cs generalizing a off with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons rc cs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 1600,← Nat.add_assoc] at h
    have room : off+1600 ≤ w := Nat.le_trans (Nat.le_add_right _ _) h
    have first := round_bound (off := off) ha room rc
    have hw : StateOk w (fromWires off) := by
      intro i j
      rw [fromWires]
      exact wire (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) room)
    have rest := ih (off := off+1600) hw h
    rw [constraints,List.length_cons,Nat.mul_succ,Nat.mul_succ,
      Nat.add_comm _ 1600, Nat.add_comm _ 241600]
    exact first.append rest

theorem keccak_bound {a : KBits} (ha : StateOk w a) (h : off+38400 ≤ w) :
    Bound w 38400 5798400 (compileKeccakF1600Gadget off a) :=
  rounds_bound (off := off) roundConstants ha h

private theorem Small.scale (ha : Small w k a) (x : W) : Small w k (affScale x a) := by
  constructor
  · have := ha.fits
    simp only [fitsAff,affScale,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map] at this ⊢
    exact this
  · simpa only [affScale,List.length_map] using ha.terms

private theorem packed {a : Lane} (ha : LaneOk w a) (k : Nat) (hk : k ≤ 64) :
    Small w k (packLaneAff k (atBit a)) := by
  induction k with
  | zero => exact zero _
  | succ k ih =>
    have hb : Small w 1 (atBit a k) := by
      rw [atBit, dite_eq_left (show k < 64 by omega)]
      exact ha _
    rw [packLaneAff,show k+1 = 1+k by omega]
    exact (hb.scale _).add (ih (by omega))

theorem pin_bound {a : HashBits} (ha : HashOk w a) (h : off+4 ≤ 27) :
    Bound w 4 1100 (pinHash a off) := by
  apply Bound.of_rows (m := 275) (by simp [pinHash])
  simp only [pinHash,List.forall_mem_map,List.mem_finRange,true_implies]
  intro i
  have hi : off+i.val < 27 := by omega
  have term : Small w 1 (affInput (off+i.val)) := ⟨by simp [fitsAff,affInput,hi], Nat.le_refl _⟩
  exact fit ((packed (ha i) 64 (by decide)).add term) (one w) (zero w)

theorem distinct_bound (w : Nat) (x y : Hash256) : Bound w 1 23 (distinctRows x y) := by
  have inp (i : Nat) (hi : i < 27) : Small w 1 (affInput i) :=
    ⟨by simp [fitsAff,affInput,hi],Nat.le_refl _⟩
  let j := (differenceSlot x y).val
  exact Bound.single (fit ((inp (4+j) (by omega)).add (inp (8+j) (by omega))) (const w _) (one w))

private theorem expand {w' : Nat} (h : w ≤ w') (ha : fitsAff w a = true) :
    fitsAff w' a = true := by
  simp only [fitsAff,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ha ⊢
  exact ⟨ha.1,fun t ht => Nat.lt_of_lt_of_le (ha.2 t ht) h⟩

/-- The balance circuit is fixed and small. Its wire addresses are stable
when followed by the variable number of authentication gates. -/
theorem balance_bound (h : 768 ≤ w) : Bound w 777 1048576 w2JoinSplitCircuit.rows := by
  have fit0 : rowsFit 768 w2JoinSplitCircuit.rows = true := by decide +kernel
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  simp only [rowsFit,List.all_eq_true,fitsRow,Bool.and_eq_true] at fit0 ⊢
  intro g hg
  obtain ⟨⟨l,r⟩,o⟩ := fit0 g hg
  exact ⟨⟨expand h l, expand h r⟩, expand h o⟩

theorem compress_bound {a b : HashBits} (ha : HashOk w a) (hb : HashOk w b)
    (h : off+38400 ≤ w) : Bound w 38400 5798400 (compressRows off a b) := by
  apply keccak_bound (off := off) _ h
  intro i
  rw [compressionBits]
  split <;> first | exact ha _ | exact hb _ | exact constLane_ok _ _

theorem tree_bound {a b c d : HashBits}
    (ha : HashOk w a) (hb : HashOk w b) (hc : HashOk w c) (hd : HashOk w d)
    (h : off+115200 ≤ w) : Bound w 115200 17395200 (treeRows off a b c d) := by
  have h3 : off+38400+38400+38400 ≤ w := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h
  have h2 : off+38400+38400 ≤ w := Nat.le_trans (Nat.le_add_right _ _) h3
  have h1 : off+38400 ≤ w := Nat.le_trans (Nat.le_add_right _ _) h2
  have r := compress_bound (off := off) ha hb h1
  have s := compress_bound (off := off+38400) hc hd h2
  have t := compress_bound (off := off+38400+38400)
    (digest_ok (off := off) h1) (digest_ok (off := off+38400) h2) h3
  exact r.append (s.append t)

end Aurora.Exec.InCircuitJoinSplit.Footprint
end
