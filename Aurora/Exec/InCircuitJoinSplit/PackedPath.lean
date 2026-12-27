module

public import Aurora.Exec.InCircuitJoinSplit.PackedCall
import all Aurora.Exec.InCircuitJoinSplit.Path
import all Aurora.Exec.InCircuitJoinSplit.PathFootprint

/-!
# Packed quaternary authentication paths

The child bank stores the four digests in their actual slot order.
A single conjunction of index bits supplies all four slot indicators.
The seven-byte domain prefix shifts digest bytes across word boundaries.
Two projections of the same coefficient planes supply the shifted pieces.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakGkr384 (pack pack_size)
open QuadPath (Quad arrange parent quadState indicators advance both endRows)

/-- The three blocks use the same child index. The projected words contain
the upper seven bytes and the low byte moved to its destination. -/
@[expose] def Shifted (w : Array W) (c n : Nat) : Prop :=
  ∀ m < n, ∃ x : UInt64, w[c+m]?.getD gf192Zero = laneWord x ∧
    w[c+512+m]?.getD gf192Zero = laneWord (x >>> 8) ∧
    w[c+1024+m]?.getD gf192Zero = laneWord (x <<< 56)

@[expose] def quadData (q : Quad Hash256) : Array UInt64 :=
  Array.ofFn fun j : Fin 16 => QuadPath.limb q j.val

@[expose] def childrenData : UInt32 → Hash256 → List Pool5QuadStep → Array UInt64
  | _, _, [] => #[]
  | i, x, s :: ss => quadData (arrange i x s) ++ childrenData (i/4) (parent i x s) ss

@[expose] def flags : UInt32 → List Pool5QuadStep → Array W
  | _, [] => #[]
  | i, _ :: ss => #[both i] ++ flags (i/4) ss

@[expose] def quadAff (c : Nat) : StateAff := fun j =>
  if j.val < 17 then affAdd
    (if j.val = 0 then affConst (laneWord 0x4b354e51475244) else affWire (c+512+(j.val-1)))
    (if j.val = 16 then affConst (laneWord 0x8100000000000000) else affWire (c+1024+j.val))
  else affZero

@[expose] def selectRows (flag : Aff) (a b : DigestAff) : Rows :=
  List.ofFn fun i => GateRow.mk (affAdd (a i) (b i)) flag affZero

@[expose] def slotRows (c : Nat) (idx : Lane) (t : Aff) (leaf : DigestAff) : Rows :=
  let f := indicators (idx 0) (idx 1) t
  selectRows f.a (digest c) leaf ++ selectRows f.b (digest (c+4)) leaf ++
    selectRows f.c (digest (c+8)) leaf ++ selectRows f.d (digest (c+12)) leaf

@[expose] def levelRows (b r c t : Nat) (idx : Lane) (leaf : DigestAff) : Rows :=
  [prodRow (idx 0) (idx 1) t] ++ (slotRows c idx (affWire t) leaf ++ callRows b r (quadAff c))

@[expose] def pathRows : Nat → Nat → Nat → Nat → Nat → Lane → DigestAff → Hash256 → Rows
  | 0, _, _, _, _, idx, leaf, root => endRows idx ++ pin leaf root
  | d+1, b, r, c, t, idx, leaf, root =>
    levelRows b r c t idx leaf ++
      pathRows d (b+17) (r+5) (c+16) (t+1) (advance idx) (digest r) root

theorem quadData_size (q : Quad Hash256) : (quadData q).size = 16 := Array.size_ofFn

theorem childrenData_size (i : UInt32) (x : Hash256) (ss : List Pool5QuadStep) :
    (childrenData i x ss).size = 16*ss.length := by
  induction ss generalizing i x with
  | nil => rfl
  | cons s ss ih =>
    rw [childrenData, Array.size_append, quadData_size, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem flags_size (i : UInt32) (ss : List Pool5QuadStep) : (flags i ss).size = ss.length := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    rw [flags, Array.size_append, ih, List.length_cons, show (#[both i]).size = 1 by rfl, Nat.add_comm]

private theorem pack_add (a b : UInt64) :
    gf192AddExec (laneWord (a >>> 8)) (laneWord (b <<< 56)) = laneWord (pool5PackLane a b) := by
  have add (u v : UInt64) : gf192AddExec (laneWord u) (laneWord v) = laneWord (u ^^^ v) := by
    simp [gf192AddExec, laneWord]
  rw [add]
  apply congrArg laneWord
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_bits a b j hj, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
    show (a >>> 8).toBitVec = a.toBitVec >>> (8 : Nat) by rfl,
    show (b <<< 56).toBitVec = b.toBitVec <<< (56 : Nat) by rfl,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_comm 8 j,
    decide_eq_true hj, Bool.true_and]
  split
  · rename_i h
    rw [decide_eq_true h, Bool.not_true, Bool.false_and, Bool.xor_false]
  · rename_i h
    rw [decide_eq_false h, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_xor]

variable {p w : Array W} {c b r t d : Nat} {idx : Lane} {leaf : DigestAff}
  {i : UInt32} {x : Hash256} {q : Quad Hash256}

private theorem quad_get :
    Segment w c ((quadData q).map laneWord) ↔
      ∀ j < 16, w[c+j]?.getD gf192Zero = laneWord (QuadPath.limb q j) := by
  rw [Segment, Array.size_map, quadData_size]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [quadData, Array.map_ofFn, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
    Function.comp_apply]

/-- The sixteen physical child words encode the four digests in slot order. -/
theorem quad_rep (p : Array W) :
    Segment w c ((quadData q).map laneWord) ↔
      DRep p w (digest c) q.a ∧ DRep p w (digest (c+4)) q.b ∧
      DRep p w (digest (c+8)) q.c ∧ DRep p w (digest (c+12)) q.d := by
  simp only [quad_get, DRep, digest, evalAff_wire]
  constructor
  · intro h
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_⟩
    · rw [h j.val (by omega), QuadPath.limb, QuadPath.pick,
        show j.val/4 = 0 by omega]
      apply congrArg laneWord
      apply congrArg (hLane q.a)
      apply Fin.ext
      change j.val%4 = j.val
      omega
    · rw [Nat.add_assoc, h (4+j.val) (by omega), QuadPath.limb, QuadPath.pick,
        show (4+j.val)/4 = 1 by omega]
      apply congrArg laneWord
      apply congrArg (hLane q.b)
      apply Fin.ext
      change (4+j.val)%4 = j.val
      omega
    · rw [Nat.add_assoc, h (8+j.val) (by omega), QuadPath.limb, QuadPath.pick,
        show (8+j.val)/4 = 2 by omega]
      apply congrArg laneWord
      apply congrArg (hLane q.c)
      apply Fin.ext
      change (8+j.val)%4 = j.val
      omega
    · rw [Nat.add_assoc, h (12+j.val) (by omega), QuadPath.limb, QuadPath.pick,
        show (12+j.val)/4 = 3 by omega]
      apply congrArg laneWord
      apply congrArg (hLane q.d)
      apply Fin.ext
      change (12+j.val)%4 = j.val
      omega
  · rintro ⟨a,u,v,z⟩ j hj
    let k : Fin 4 := ⟨j%4,by omega⟩
    rw [QuadPath.limb, QuadPath.pick]
    have slots : j/4 = 0 ∨ j/4 = 1 ∨ j/4 = 2 ∨ j/4 = 3 := by omega
    rcases slots with e | e | e | e
    · rw [e, show c+j = c+j%4 by omega]
      exact a k
    · rw [e, show c+j = c+4+j%4 by omega]
      exact u k
    · rw [e, show c+j = c+8+j%4 by omega]
      exact v k
    · rw [e, show c+j = c+12+j%4 by omega]
      exact z k

private theorem state_rep (p : Array W) (shift : Shifted w c 16)
    (hs : Segment w c ((quadData q).map laneWord)) :
    SRep p w (quadAff c) (quadState q) := by
  have parts (j : Nat) (hj : j < 16) :
      w[c+512+j]?.getD gf192Zero = laneWord (QuadPath.limb q j >>> 8) ∧
      w[c+1024+j]?.getD gf192Zero = laneWord (QuadPath.limb q j <<< 56) := by
    obtain ⟨y,hy,hd⟩ := shift j hj
    have e : y = QuadPath.limb q j := congrArg GF192Word.w0 (hy.symm.trans (quad_get.mp hs j hj))
    exact e ▸ hd
  intro j
  rw [quadAff, QuadPath.lane_eq]
  split
  · rw [evalAff_add, ← pack_add]
    refine congr (congrArg gf192AddExec ?_) ?_
    · split
      · rfl
      · rw [evalAff_wire]
        exact (parts (j.val-1) (by omega)).1
    · split
      · rfl
      · rw [evalAff_wire]
        exact (parts j.val (by omega)).2
  · rfl

private theorem select_iff {flag : Aff} {a b : DigestAff} {x y : Hash256} {f : Bool}
    (hf : evalAff flag p w = ofBit f) (hx : DRep p w a x) (hy : DRep p w b y) :
    Holds p w (selectRows flag a b) ↔ (f = true → x = y) := by
  simp only [Holds, selectRows, QuadPath.all_ofFn]
  cases f
  · refine ⟨fun _ h => (nomatch h), ?_⟩
    intro _ j
    unfold rowHolds
    rw [hf]
    exact gf192RingModel.mul_zero _
  · have gate (j : Fin 4) :
        rowHolds ⟨affAdd (a j) (b j),flag,affZero⟩ p w ↔
          evalAff (a j) p w = evalAff (b j) p w := by
      rw [← eqRow_iff]
      simp only [rowHolds, eqRow, hf]
      rfl
    unfold DRep at hx hy
    simp only [gate, true_implies, hx, hy]
    constructor
    · intro e
      have eq (j : Fin 4) : hLane x j = hLane y j := congrArg GF192Word.w0 (e j)
      cases x
      cases y
      rw [Hash256.mk.injEq]
      exact ⟨eq 0,eq 1,eq 2,eq 3⟩
    · rintro rfl _
      rfl

private theorem selected_iff {flag : Aff} (hi : LaneRep p w idx i.toUInt64)
    (ht : evalAff flag p w = both i) (hc : Segment w c ((quadData q).map laneWord))
    (hx : DRep p w leaf x) :
    Holds p w (slotRows c idx flag leaf) ↔ ∃ s, q = arrange i x s := by
  obtain ⟨f0,f1,f2,f3⟩ := QuadPath.indicators_eval (hi 0) (hi 1) ht
  obtain ⟨ha,hb,hc,hd⟩ := (quad_rep p).mp hc
  simp only [slotRows, holds_append, select_iff f0 ha hx, select_iff f1 hb hx,
    select_iff f2 hc hx, select_iff f3 hd hx]
  unfold arrange
  rw [index_slot]
  cases q with
  | mk a b c d =>
    change (_ ∧ (_ = true → d = x)) ↔ _
    simp only [show (0 : Fin 64).val = 0 by rfl, show (1 : Fin 64).val = 1 by rfl]
    cases i.toUInt64.toBitVec.getLsbD 0 <;> cases i.toUInt64.toBitVec.getLsbD 1 <;>
      simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, false_implies, true_implies, true_and, and_true,
        ite_false, ite_true, Nat.reduceAdd, Quad.mk.injEq]
    · exact ⟨fun e => ⟨⟨b,c,d⟩,e,rfl,rfl,rfl⟩, fun ⟨_,e,_,_,_⟩ => e⟩
    · exact ⟨fun e => ⟨⟨a,b,d⟩,rfl,rfl,e,rfl⟩, fun ⟨_,_,_,e,_⟩ => e⟩
    · exact ⟨fun e => ⟨⟨a,c,d⟩,rfl,e,rfl,rfl⟩, fun ⟨_,_,e,_,_⟩ => e⟩
    · exact ⟨fun e => ⟨⟨a,b,c⟩,rfl,rfl,rfl,e⟩, fun ⟨_,_,_,_,e⟩ => e⟩

private theorem level_iff (perm : Perms w b 1) (low : Low w r 5) (shift : Shifted w c 16)
    (hi : LaneRep p w idx i.toUInt64) (hx : DRep p w leaf x) :
    Holds p w (levelRows b r c t idx leaf) ↔
      ∃ s, let y := quadState (arrange i x s)
           Segment w b (pack y (keccakF1600 y)) ∧ Segment w r (resultData y) ∧
             Segment w c ((quadData (arrange i x s)).map laneWord) ∧ Segment w t #[both i] := by
  have prod : Holds p w [prodRow (idx 0) (idx 1) t] ↔ w[t]?.getD gf192Zero = both i := by
    simp only [Holds, List.forall_mem_singleton, prodRow_iff, hi 0, hi 1, QuadPath.multiply_bits]
    rfl
  simp only [levelRows, holds_append, prod, QuadPath.single]
  constructor
  · rintro ⟨ht,slot,call⟩
    have words : Low w c 16 := fun j hj => by
      obtain ⟨a,ha,_⟩ := shift j hj
      exact ⟨a,ha⟩
    obtain ⟨u,hu⟩ := words.read p c (by omega) (by omega)
    obtain ⟨v,hv⟩ := words.read p (c+4) (by omega) (by omega)
    obtain ⟨y,hy⟩ := words.read p (c+8) (by omega) (by omega)
    obtain ⟨z,hz⟩ := words.read p (c+12) (by omega) (by omega)
    have hq : Segment w c ((quadData ⟨u,v,y,z⟩).map laneWord) :=
      (quad_rep p).mpr ⟨hu,hv,hy,hz⟩
    obtain ⟨s,eq⟩ := (selected_iff hi ((evalAff_wire _ p w).trans ht) hq hx).mp slot
    rw [eq] at hq
    obtain ⟨sb,sr⟩ := (call_iff perm low (state_rep p shift hq)).mp call
    exact ⟨s,sb,sr,hq,ht⟩
  · rintro ⟨s,sb,sr,hq,ht⟩
    exact ⟨ht,(selected_iff hi ((evalAff_wire _ p w).trans ht) hq hx).mpr ⟨s,rfl⟩,
      (call_iff perm low (state_rep p shift hq)).mpr ⟨sb,sr⟩⟩

theorem Shifted.sub {w : Array W} {c n : Nat} (h : Shifted w c n) (s k : Nat)
    (lo : c ≤ s) (hi : s+k ≤ c+n) : Shifted w s k := by
  intro j hj
  have a := h (s+j-c) (by omega)
  rw [show c + (s+j-c) = s+j by omega, show c+512+(s+j-c) = s+512+j by omega,
    show c+1024+(s+j-c) = s+1024+j by omega] at a
  exact a

/-- Each step authenticates an ordered quad, advances by two index bits,
and supplies the next leaf from the same verified call. At depth zero the
leaf itself must match the header, and every remaining index bit is zero. -/
theorem path_iff (root : Hash256) (perm : Perms w b d) (low : Low w r (5*d))
    (shift : Shifted w c (16*d)) (hi : LaneRep p w idx i.toUInt64) (hx : DRep p w leaf x) :
    Holds p w (pathRows d b r c t idx leaf root) ↔
      ∃ ss : List Pool5QuadStep, ss.length = d ∧ i.toNat < 4^d ∧ pool5QuadRoot i x ss = root ∧
        Segment w b (packedPorts (pathPorts i x ss)) ∧ Segment w r (results (pathPorts i x ss)) ∧
        Segment w c ((childrenData i x ss).map laneWord) ∧ Segment w t (flags i ss) := by
  induction d generalizing b r c t idx leaf i x with
  | zero =>
    rw [pathRows, holds_append, QuadPath.end_iff p w idx i hi, pin_iff hx, Nat.pow_zero]
    constructor
    · rintro ⟨lt,eq⟩
      refine ⟨[],rfl,lt,eq,?_,?_,?_,?_⟩
      · exact fun j hj => False.elim (Nat.not_lt_zero j hj)
      · exact fun j hj => False.elim (Nat.not_lt_zero j hj)
      · rw [Segment, Array.size_map, childrenData_size, List.length_nil, Nat.mul_zero]
        exact fun j hj => False.elim (Nat.not_lt_zero j hj)
      · exact fun j hj => False.elim (Nat.not_lt_zero j hj)
    · rintro ⟨ss,len,lt,eq,_⟩
      rw [List.length_eq_zero_iff.mp len] at eq
      exact ⟨lt,eq⟩
  | succ d ih =>
    have top : Perms w b 1 := perm.sub 0 1 (by omega)
    have head := level_iff (t := t) top (low.sub r 5 (by omega) (by omega))
      (shift.sub c 16 (by omega) (by omega)) hi hx
    have next (s : Pool5QuadStep)
        (hs : Segment w r (resultData (quadState (arrange i x s)))) :=
      ih (b := b+17) (r := r+5) (c := c+16) (t := t+1) (x := parent i x s)
        (i := i/4) (leaf := digest r) (idx := advance idx)
        (perm.sub 1 d (by omega)) (low.sub _ _ (by omega) (by omega))
        (shift.sub _ _ (by omega) (by omega)) (QuadPath.advance_rep p w idx i hi)
        (results_rep p w r _ hs)
    rw [pathRows, holds_append, head, ← index_lt_succ]
    constructor
    · rintro ⟨⟨s,sb,sr,sc,st⟩,rest⟩
      obtain ⟨ss,len,lt,eq,hb,hr,hc,ht⟩ := (next s sr).mp rest
      refine ⟨s::ss,congrArg Nat.succ len,lt,?_,?_,?_,?_,?_⟩
      · rw [QuadPath.root_cons, eq]
      · rw [pathPorts, packedPorts_cons, segment_append, pack_size]
        exact ⟨sb,hb⟩
      · rw [pathPorts, results_cons, segment_append, resultData_size]
        exact ⟨sr,hr⟩
      · rw [childrenData, Array.map_append, segment_append, Array.size_map, quadData_size]
        exact ⟨sc,hc⟩
      · rw [flags, segment_append]
        exact ⟨st,ht⟩
    · rintro ⟨_ | ⟨s,ss⟩,len,lt,eq,hb,hr,hc,ht⟩
      · cases len
      rw [QuadPath.root_cons] at eq
      rw [pathPorts, packedPorts_cons, segment_append, pack_size] at hb
      rw [pathPorts, results_cons, segment_append, resultData_size] at hr
      rw [childrenData, Array.map_append, segment_append, Array.size_map, quadData_size] at hc
      rw [flags, segment_append] at ht
      exact ⟨⟨s,hb.1,hr.1,hc.1,ht.1⟩,(next s hr.1).mpr
        ⟨ss,Nat.succ.inj len,lt,eq,hb.2,hr.2,hc.2,ht.2⟩⟩

open Footprint

private theorem quad_ok {n : Nat} (hc : c+1024+16 ≤ n) : SOk n (quadAff c) := by
  intro j
  rw [quadAff]
  split
  · have l : Small n 1 (if j.val = 0 then affConst (laneWord 0x4b354e51475244)
        else affWire (c+512+(j.val-1))) := by
      split
      · exact (const n _).weaken (by decide)
      · exact wire (by omega)
    have h : Small n 1 (if j.val = 16 then affConst (laneWord 0x8100000000000000)
        else affWire (c+1024+j.val)) := by
      split
      · exact (const n _).weaken (by decide)
      · exact wire (by omega)
    exact (l.add h).weaken (by decide)
  · exact (zero n).weaken (by decide)

private theorem select_bound {n : Nat} {a b : DigestAff} {flag : Aff}
    (hf : Small n 3 flag) (ha : DOk n a) (hb : DOk n b) :
    Bound n 4 (539*4) (selectRows flag a b) := by
  apply Bound.of_rows (m := 539) List.length_ofFn
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  exact fit ((ha j).add (hb j)) hf (zero n)

private theorem level_bound {n : Nat} (hb : b+17 ≤ n) (hr : r+5 ≤ n)
    (hc : c+1024+16 ≤ n) (ht : t < n) (hi : LaneOk n idx) (hx : DOk n leaf) :
    Bound n 27 20000 (levelRows b r c t idx leaf) := by
  have f := wire ht
  have prod := Bound.single (fit (hi 0) (hi 1) f)
  have a := select_bound (((one n).add (hi 0)).add ((hi 1).add f))
    (AuthenticatedPacked.digest_ok (r := c) (by omega)) hx
  have z := select_bound (((hi 0).add f).weaken (by decide))
    (AuthenticatedPacked.digest_ok (r := c+4) (by omega)) hx
  have u := select_bound (((hi 1).add f).weaken (by decide))
    (AuthenticatedPacked.digest_ok (r := c+8) (by omega)) hx
  have v := select_bound (f.weaken (by decide))
    (AuthenticatedPacked.digest_ok (r := c+12) (by omega)) hx
  have rows := call_bound hb hr (quad_ok hc)
  exact (prod.append ((((a.append z).append u).append v).append rows)).weaken (by decide)

theorem path_bound {n : Nat} (root : Hash256) (hb : b+17*d ≤ n) (hr : r+5*d ≤ n)
    (hc : c+1024+16*d ≤ n) (ht : t+d ≤ n) (hi : LaneOk n idx) (hx : DOk n leaf) :
    Bound n (27*d+68) (20000*d+4000) (pathRows d b r c t idx leaf root) := by
  induction d generalizing b r c t idx leaf with
  | zero =>
    exact ((Footprint.end_bound hi).append (AuthenticatedPacked.pin_bound hx root)).weaken
      (by decide)
  | succ d ih =>
    have first := level_bound (b := b) (r := r) (c := c) (t := t)
      (by omega) (by omega) (by omega) (by omega) hi hx
    have rest := ih (b := b+17) (r := r+5) (c := c+16) (t := t+1)
      (by omega) (by omega) (by omega) (by omega)
      (Footprint.advance_ok hi) (AuthenticatedPacked.digest_ok (r := r) (by omega))
    rw [pathRows, show 27*(d+1)+68 = 27+(27*d+68) by omega,
      show 20000*(d+1)+4000 = 20000+(20000*d+4000) by omega]
    exact first.append rest

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
