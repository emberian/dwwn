module

public import Aurora.Exec.PrivateWorkloads
public import Aurora.Target.KeccakSchedule

/-! Little-endian Boolean lane representations for composing rank-one constraints.
A segment describes exactly the values read at a given offset, independently of
the prefix and suffix of the witness. The statement separately checks its size. -/
set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit

abbrev Aff := SparseAffine W
abbrev Lane := Fin 64 → Aff
abbrev HashBits := Fin 4 → Lane
abbrev KBits := Fin 25 → Lane
abbrev Rows := List (GateRow W)

@[expose] def Holds (p w : Array W) (rs : Rows) : Prop := ∀ g ∈ rs, rowHolds g p w

theorem holds_append (p w : Array W) (a b : Rows) :
    Holds p w (a ++ b) ↔ Holds p w a ∧ Holds p w b := by
  simp only [Holds, List.forall_mem_append]

@[expose] def Segment (w : Array W) (off : Nat) (v : Array W) : Prop :=
  ∀ j < v.size, w[off+j]?.getD gf192Zero = v[j]?.getD gf192Zero

theorem Segment.refl (w : Array W) : Segment w 0 w := by
  intro j _
  rw [Nat.zero_add]

theorem segment_append (w : Array W) (off : Nat) (a b : Array W) :
    Segment w off (a ++ b) ↔ Segment w off a ∧ Segment w (off+a.size) b := by
  unfold Segment
  rw [Array.size_append]
  constructor
  · intro h
    constructor
    · intro j hj
      rw [h j (by omega), Array.getElem?_append_left hj]
    · intro j hj
      rw [Nat.add_assoc, h _ (by omega), Array.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
  · rintro ⟨ha,hb⟩ j hj
    by_cases lt : j < a.size
    · rw [Array.getElem?_append_left lt, ha j lt]
    · rw [Array.getElem?_append_right (by omega), ← hb _ (by omega)]
      rw [show off + a.size + (j - a.size) = off + j by omega]

/-- A local trace is preserved when the compiler concatenates the
surrounding blocks of private wires. -/
theorem Segment.embedded (pre v post : Array W) :
    Segment (pre ++ (v ++ post)) pre.size v := by
  have h := Segment.refl (pre ++ (v ++ post))
  rw [segment_append, Nat.zero_add, segment_append] at h
  exact h.2.1

@[expose] def LaneRep (p w : Array W) (a : Lane) (u : UInt64) : Prop :=
  ∀ i : Fin 64, evalAff (a i) p w = ofBit (u.toBitVec.getLsbD i.val)

@[expose] def constLane (x : UInt64) : Lane :=
  fun i => affConst (ofBit (x.toBitVec.getLsbD i.val))

theorem constLane_rep (p w : Array W) (x : UInt64) : LaneRep p w (constLane x) x :=
  fun _ => rfl

@[expose] def hLane (x : Hash256) (i : Fin 4) : UInt64 :=
  match i.val with
  | 0 => x.w0
  | 1 => x.w1
  | 2 => x.w2
  | _ => x.w3

@[expose] def HashRep (p w : Array W) (a : HashBits) (x : Hash256) : Prop :=
  ∀ i, LaneRep p w (a i) (hLane x i)

@[expose] def kLane (s : KState) (i : Fin 25) : UInt64 :=
  (Aurora.Target.ChainPackage.KeccakSchedule.lanes s)[i.val]?.getD 0

@[expose] def KRep (p w : Array W) (a : KBits) (s : KState) : Prop :=
  ∀ i, LaneRep p w (a i) (kLane s i)

@[expose] def kOut (off : Nat) : KBits :=
  fun i j => affWire (off + 36800 + (64*i.val + j.val))

@[expose] def digestOut (off : Nat) : HashBits :=
  fun i => kOut off ⟨i.val, by omega⟩

theorem hashRep_iff (p w : Array W) (a : HashBits) (x : Hash256) :
    HashRep p w a x ↔ LaneRep p w (a 0) x.w0 ∧ LaneRep p w (a 1) x.w1 ∧
      LaneRep p w (a 2) x.w2 ∧ LaneRep p w (a 3) x.w3 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩, ?_⟩
  rintro ⟨ha,hb,hc,hd⟩ i
  match i with
  | ⟨0,_⟩ => exact ha
  | ⟨1,_⟩ => exact hb
  | ⟨2,_⟩ => exact hc
  | ⟨3,_⟩ => exact hd

theorem digestOut_rep (p w : Array W) (off : Nat) (s : KState) (h : KRep p w (kOut off) s) :
    HashRep p w (digestOut off) ⟨s.a00,s.a01,s.a02,s.a03⟩ :=
  (hashRep_iff ..).mpr ⟨h 0,h 1,h 2,h 3⟩

theorem bit_inj {a b : Bool} (h : ofBit a = ofBit b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases (congrArg GF192Word.w0 h)

theorem LaneRep.unique {p w : Array W} {a : Lane} {x y : UInt64}
    (hx : LaneRep p w a x) (hy : LaneRep p w a y) : x = y := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact bit_inj ((hx ⟨i,hi⟩).symm.trans (hy ⟨i,hi⟩))

theorem HashRep.unique {p w : Array W} {a : HashBits} {x y : Hash256}
    (hx : HashRep p w a x) (hy : HashRep p w a y) : x = y := by
  have h0 : x.w0 = y.w0 := (hx 0).unique (hy 0)
  have h1 : x.w1 = y.w1 := (hx 1).unique (hy 1)
  have h2 : x.w2 = y.w2 := (hx 2).unique (hy 2)
  have h3 : x.w3 = y.w3 := (hx 3).unique (hy 3)
  cases x; cases y
  simp_all only

@[expose] def readHash (off : Nat) : HashBits :=
  fun i j => affWire (off + (64*i.val + j.val))

@[expose] def hashWires (x : Hash256) : Array W :=
  Array.ofFn fun i : Fin 256 =>
    ofBit ((hLane x ⟨i.val/64, by omega⟩).toBitVec.getLsbD (i.val%64))

theorem hashWires_size (x : Hash256) : (hashWires x).size = 256 := Array.size_ofFn

theorem readHash_rep (p w : Array W) (off : Nat) (x : Hash256) :
    Segment w off (hashWires x) ↔ HashRep p w (readHash off) x := by
  simp only [Segment, hashWires_size, HashRep, LaneRep, readHash, evalAff_wire]
  constructor
  · intro h i j
    rw [h _ (by omega), hashWires, Array.getElem?_eq_getElem (by simp; omega),
      Array.getElem_ofFn, Option.getD_some]
    have hdiv : (64 * i.val + j.val) / 64 = i.val := by omega
    have hmod : (64 * i.val + j.val) % 64 = j.val := by omega
    simp only [hdiv,hmod]
  · intro h i hi
    rw [hashWires, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    have hi' := h ⟨i/64, by omega⟩ ⟨i%64, by omega⟩
    simp only [Nat.div_add_mod] at hi'
    exact hi'

theorem exists_lane (p w : Array W) (a : Lane) (h : ∀ j, IsGf192Bit (evalAff (a j) p w)) :
    ∃ x, LaneRep p w a x := by
  let f := fun j => decide (evalAff (a j) p w = gf192One)
  refine ⟨⟨(BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)⟩, ?_⟩
  intro j
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_ofFn, Option.getD_some]
  change evalAff (a j) p w = ofBit (decide (evalAff (a j) p w = gf192One))
  have ne : gf192Zero ≠ gf192One := fun e => (by cases congrArg GF192Word.w0 e)
  rcases h j with e | e <;> simp [e, ne, ofBit]

theorem readHash_sound (p w : Array W) (off : Nat) :
    Holds p w (boolRangeRows off 256) ↔ ∃ x, HashRep p w (readHash off) x := by
  rw [Holds, boolRangeRows_iff]
  constructor
  · intro h
    have each (i : Fin 4) : ∃ x, LaneRep p w (readHash off i) x := by
      apply exists_lane
      intro j
      rw [readHash, evalAff_wire]
      exact h _ (by omega)
    obtain ⟨a,ha⟩ := each 0
    obtain ⟨b,hb⟩ := each 1
    obtain ⟨c,hc⟩ := each 2
    obtain ⟨d,hd⟩ := each 3
    exact ⟨⟨a,b,c,d⟩,(hashRep_iff ..).mpr ⟨ha,hb,hc,hd⟩⟩
  · rintro ⟨x,h⟩ j hj
    have e := h ⟨j/64,by omega⟩ ⟨j%64,by omega⟩
    simp only [readHash,evalAff_wire,Nat.div_add_mod] at e
    rw [e]
    exact isGf192Bit_ofBit _

end Aurora.Exec.InCircuitJoinSplit
end
