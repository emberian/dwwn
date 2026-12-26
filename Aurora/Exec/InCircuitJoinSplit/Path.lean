module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.InCircuitJoinSplit.Keccak
public import Aurora.Protocol.Pool5

set_option autoImplicit false

public section

namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude
open Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads

private theorem pack_bits (a b : UInt64) (j : Nat) (hj : j < 64) :
    (pool5PackLane a b).toBitVec.getLsbD j =
      if j < 56 then a.toBitVec.getLsbD (j + 8) else b.toBitVec.getLsbD (j - 56) := by
  rw [pool5PackLane, UInt64.toBitVec_or, BitVec.getLsbD_or,
      show (a >>> 8).toBitVec = a.toBitVec >>> (8 : Nat) by rfl,
      show (b <<< 56).toBitVec = b.toBitVec <<< (56 : Nat) by rfl,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_comm 8 j,
      decide_eq_true hj, Bool.true_and]
  split
  · rename_i h
    rw [decide_eq_true h, Bool.not_true, Bool.false_and, Bool.or_false]
  · rename_i h
    rw [decide_eq_false h, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_or]

private theorem index_bits (i : UInt32) (j : Nat) :
    (i / 4).toUInt64.toBitVec.getLsbD j = i.toUInt64.toBitVec.getLsbD (j + 2) := by
  change (i / 4).toUInt64.toNat.testBit j = i.toUInt64.toNat.testBit _
  rw [UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_div,
      show (4 : UInt32).toNat = 2 ^ 2 from rfl, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.add_comm]

private theorem index_lt_succ (i : UInt32) (d : Nat) :
    (i / 4).toNat < 4 ^ d ↔ i.toNat < 4 ^ (d+1) := by
  rw [UInt32.toNat_div, Nat.pow_succ, Nat.div_lt_iff_lt_mul (by decide)]
  rfl

private theorem index_slot (i : UInt32) :
    i.toNat % 4 =
      (if i.toUInt64.toBitVec.getLsbD 0 then 1 else 0) +
      (if i.toUInt64.toBitVec.getLsbD 1 then 2 else 0) := by
  change i.toNat % 4 = (if i.toUInt64.toNat.testBit 0 then 1 else 0) +
      (if i.toUInt64.toNat.testBit 1 then 2 else 0)
  simp only [UInt32.toNat_toUInt64, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero,
    Nat.pow_one, Nat.div_one, decide_eq_true_eq]
  split <;> split <;> omega

namespace QuadPath

structure Quad (T : Type) where
  a : T
  b : T
  c : T
  d : T

@[expose] def arrange (i : UInt32) (x : Hash256) (s : Pool5QuadStep) : Quad Hash256 :=
  match i.toNat % 4 with
  | 0 => ⟨x,s.a,s.b,s.c⟩
  | 1 => ⟨s.a,x,s.b,s.c⟩
  | 2 => ⟨s.a,s.b,x,s.c⟩
  | _ => ⟨s.a,s.b,s.c,x⟩

@[expose] def quadState (q : Quad Hash256) : KState :=
  let ⟨a,b,c,d⟩ := q
  { zeroKState with
    a00 := pool5PackLane 0x4b354e5147524400 a.w0
    a01 := pool5PackLane a.w0 a.w1, a02 := pool5PackLane a.w1 a.w2
    a03 := pool5PackLane a.w2 a.w3, a04 := pool5PackLane a.w3 b.w0
    a05 := pool5PackLane b.w0 b.w1, a06 := pool5PackLane b.w1 b.w2
    a07 := pool5PackLane b.w2 b.w3, a08 := pool5PackLane b.w3 c.w0
    a09 := pool5PackLane c.w0 c.w1, a10 := pool5PackLane c.w1 c.w2
    a11 := pool5PackLane c.w2 c.w3, a12 := pool5PackLane c.w3 d.w0
    a13 := pool5PackLane d.w0 d.w1, a14 := pool5PackLane d.w1 d.w2
    a15 := pool5PackLane d.w2 d.w3, a16 := pool5PackLane d.w3 0x81 }

@[expose] def parent (i : UInt32) (x : Hash256) (s : Pool5QuadStep) : Hash256 :=
  let q := arrange i x s
  pool5QuadHash q.a q.b q.c q.d

theorem root_cons (i : UInt32) (x : Hash256) (s : Pool5QuadStep) (ss : List Pool5QuadStep) :
    pool5QuadRoot i x (s :: ss) = pool5QuadRoot (i / 4) (parent i x s) ss := by
  rw [pool5QuadRoot]
  unfold parent arrange
  generalize i.toNat % 4 = n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => rfl

@[expose] def QuadRep (p w : Array W) (c : Quad HashBits) (q : Quad Hash256) : Prop :=
  HashRep p w c.a q.a ∧ HashRep p w c.b q.b ∧ HashRep p w c.c q.c ∧ HashRep p w c.d q.d

@[expose] def packLane (a b : Lane) : Lane := fun j =>
  if h : j.val < 56 then a ⟨j.val + 8, by omega⟩ else b ⟨j.val - 56, by omega⟩

theorem pack_rep {p w : Array W} {a b : Lane} {x y : UInt64}
    (ha : LaneRep p w a x) (hb : LaneRep p w b y) :
    LaneRep p w (packLane a b) (pool5PackLane x y) := by
  intro j
  rw [packLane, pack_bits _ _ _ j.isLt]
  split
  · exact ha _
  · exact hb _

@[expose] def pick {T : Type} (q : Quad T) (j : Nat) : T :=
  match j / 4 with
  | 0 => q.a
  | 1 => q.b
  | 2 => q.c
  | _ => q.d

@[expose] def limb (q : Quad Hash256) (j : Nat) :=
  hLane (pick q j) ⟨j % 4, by omega⟩

@[expose] def limbBits (c : Quad HashBits) (j : Nat) :=
  pick c j ⟨j % 4, by omega⟩

theorem limb_rep {p w : Array W} {c : Quad HashBits} {q : Quad Hash256}
    (h : QuadRep p w c q) (j : Nat) :
    LaneRep p w (limbBits c j) (limb q j) := by
  unfold limbBits limb pick
  generalize j / 4 = n
  match n with
  | 0 => exact h.1 _
  | 1 => exact h.2.1 _
  | 2 => exact h.2.2.1 _
  | n+3 => exact h.2.2.2 _

private theorem lane_eq (q : Quad Hash256) (i : Fin 25) :
    kLane (quadState q) i =
      if i.val < 17 then pool5PackLane
        (if i.val = 0 then 0x4b354e5147524400 else limb q (i.val-1))
        (if i.val = 16 then 0x81 else limb q i.val)
      else 0 := by
  let f := fun j => if j < 17 then pool5PackLane
        (if j = 0 then 0x4b354e5147524400 else limb q (j-1))
        (if j = 16 then 0x81 else limb q j)
      else 0
  have h : (List.range 25).map f =
      Aurora.Target.ChainPackage.KeccakSchedule.lanes (quadState q) := rfl
  rw [kLane, ← h, List.getElem?_map, List.getElem?_range i.isLt]
  rfl

/-- Seven bytes of domain separation, four children and a single final 0x81 byte. -/
@[expose] def quadBits (c : Quad HashBits) : KBits := fun i =>
  if i.val < 17 then packLane
    (if i.val = 0 then constLane 0x4b354e5147524400 else limbBits c (i.val-1))
    (if i.val = 16 then constLane 0x81 else limbBits c i.val)
  else constLane 0

theorem quad_rep {p w : Array W} {c : Quad HashBits} {q : Quad Hash256}
    (h : QuadRep p w c q) : KRep p w (quadBits c) (quadState q) := by
  intro i
  rw [quadBits, lane_eq]
  split
  · apply pack_rep
    · split
      · exact constLane_rep _ _ _
      · exact limb_rep h _
    · split
      · exact constLane_rep _ _ _
      · exact limb_rep h _
  · exact constLane_rep _ _ _

/-- In one product, materialize the high/low bit conjunction. The four slot
indicators are affine in that conjunction and the two index bits. -/
@[expose] def indicators (lo hi t : Aff) : Quad Aff :=
  ⟨affAdd (affAdd affOne lo) (affAdd hi t), affAdd lo t, affAdd hi t, t⟩

@[expose] def requireIf (flag : Aff) (a b : HashBits) : Rows :=
  (List.ofFn fun i : Fin 4 =>
    List.ofFn fun j : Fin 64 =>
      GateRow.mk (affAdd (a i j) (b i j)) flag affZero).flatten

private theorem all_ofFn {n : Nat} {T : Type} (f : Fin n → T) (P : T → Prop) :
    (∀ a ∈ List.ofFn f, P a) ↔ ∀ i, P (f i) := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i

private theorem require_iff {p w : Array W} {flag : Aff} {a b : HashBits}
    {x y : Hash256} {f : Bool} (hf : evalAff flag p w = ofBit f)
    (hx : HashRep p w a x) (hy : HashRep p w b y) :
    Holds p w (requireIf flag a b) ↔ (f = true → x = y) := by
  have equiv : Holds p w (requireIf flag a b) ↔
      ∀ i j, rowHolds ⟨affAdd (a i j) (b i j),flag,affZero⟩ p w := by
    simp only [Holds, requireIf, List.forall_mem_flatten, all_ofFn]
  rw [equiv]
  cases f
  · refine ⟨fun _ h => (nomatch h), ?_⟩
    intro _ i j
    unfold rowHolds
    rw [hf]
    exact gf192RingModel.mul_zero _
  · have flag_one (i : Fin 4) (j : Fin 64) :
        rowHolds ⟨affAdd (a i j) (b i j),flag,affZero⟩ p w ↔
          evalAff (a i j) p w = evalAff (b i j) p w := by
      rw [← eqRow_iff]
      simp only [rowHolds, eqRow, hf]
      rfl
    simp only [flag_one, true_implies]
    constructor
    · intro e
      exact hx.unique (fun i j => (e i j).trans (hy i j))
    · rintro rfl i j
      exact (hx i j).trans (hy i j).symm

@[expose] def checkSlot (idx : Lane) (t : Aff) (c : Quad HashBits) (leaf : HashBits) : Rows :=
  let f := indicators (idx 0) (idx 1) t
  requireIf f.a c.a leaf ++ requireIf f.b c.b leaf ++
    requireIf f.c c.c leaf ++ requireIf f.d c.d leaf

@[expose] def both (i : UInt32) : W :=
  ofBit (i.toUInt64.toBitVec.getLsbD 0 && i.toUInt64.toBitVec.getLsbD 1)

private theorem multiply_bits (a b : Bool) :
    gf192MulExec (ofBit a) (ofBit b) = ofBit (a && b) := by
  cases a
  · exact gf192RingModel.zero_mul _
  · exact gf192RingModel.one_mul _

private theorem indicators_eval {p w : Array W} {lo hi t : Aff} {l h : Bool}
    (hl : evalAff lo p w = ofBit l) (hh : evalAff hi p w = ofBit h)
    (ht : evalAff t p w = ofBit (l && h)) :
    let q := indicators lo hi t
    evalAff q.a p w = ofBit (!l && !h) ∧ evalAff q.b p w = ofBit (l && !h) ∧
    evalAff q.c p w = ofBit (!l && h) ∧ evalAff q.d p w = ofBit (l && h) := by
  simp only [indicators, evalAff_add, evalAff_one, hl, hh, ht]
  cases l <;> cases h <;> exact ⟨rfl,rfl,rfl,True.intro⟩

private theorem slot_iff {p w : Array W} {idx : Lane} {i : UInt32} {t : Aff}
    {c : Quad HashBits} {q : Quad Hash256} {leaf : HashBits} {x : Hash256}
    (hi : LaneRep p w idx i.toUInt64) (ht : evalAff t p w = both i)
    (hc : QuadRep p w c q) (hx : HashRep p w leaf x) :
    Holds p w (checkSlot idx t c leaf) ↔ ∃ s, q = arrange i x s := by
  obtain ⟨f0,f1,f2,f3⟩ := indicators_eval (hi 0) (hi 1) ht
  simp only [checkSlot, holds_append, require_iff f0 hc.1 hx,
    require_iff f1 hc.2.1 hx, require_iff f2 hc.2.2.1 hx, require_iff f3 hc.2.2.2 hx]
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

@[expose] def children (off : Nat) : Quad HashBits :=
  ⟨readHash off, readHash (off+256), readHash (off+512), readHash (off+768)⟩

@[expose] def childWires (q : Quad Hash256) (i : UInt32) : Array W :=
  hashWires q.a ++ hashWires q.b ++ hashWires q.c ++ hashWires q.d ++ #[both i]

theorem childWires_size (q : Quad Hash256) (i : UInt32) : (childWires q i).size = 1025 := by
  simp only [childWires, Array.size_append, hashWires_size]
  rfl

private theorem single (w : Array W) (off : Nat) (t : W) :
    Segment w off #[t] ↔ w[off]?.getD gf192Zero = t := by
  refine ⟨fun h => h 0 (by change 0 < 1; decide), ?_⟩
  intro h j hj
  change j < 1 at hj
  have : j = 0 := by omega
  subst j
  exact h

theorem child_segment (p w : Array W) (off : Nat) (q : Quad Hash256) (i : UInt32) :
    Segment w off (childWires q i) ↔
      QuadRep p w (children off) q ∧ w[off+1024]?.getD gf192Zero = both i := by
  simp only [childWires, segment_append, Array.size_append, hashWires_size, single,
    QuadRep, children, readHash_rep p, and_assoc]

/-- The four child digests read back correctly at any position in a
larger witness, for any choice of the selected slot and siblings. -/
theorem childWires_rep (p pre post : Array W) (i : UInt32) (x : Hash256) (s : Pool5QuadStep) :
    QuadRep p (pre ++ (childWires (arrange i x s) i ++ post))
      (children pre.size) (arrange i x s) :=
  ((child_segment p _ _ _ i).mp (Segment.embedded pre _ post)).1

@[expose] def childRows (off : Nat) (idx : Lane) (leaf : HashBits) : Rows :=
  boolRangeRows off 256 ++ boolRangeRows (off+256) 256 ++ boolRangeRows (off+512) 256 ++
    boolRangeRows (off+768) 256 ++ [prodRow (idx 0) (idx 1) (off+1024)] ++
    checkSlot idx (affWire (off+1024)) (children off) leaf

theorem child_iff (p w : Array W) (off : Nat) (idx : Lane) (leaf : HashBits)
    (i : UInt32) (x : Hash256) (hi : LaneRep p w idx i.toUInt64) (hx : HashRep p w leaf x) :
    Holds p w (childRows off idx leaf) ↔
      ∃ s, Segment w off (childWires (arrange i x s) i) := by
  have prod : Holds p w [prodRow (idx 0) (idx 1) (off+1024)] ↔
      w[off+1024]?.getD gf192Zero = both i := by
    simp only [Holds, List.forall_mem_singleton, prodRow_iff, hi 0, hi 1, multiply_bits]
    rfl
  simp only [childRows, holds_append, readHash_sound, prod, child_segment p, and_assoc]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,ht,hslot⟩
    have hq : QuadRep p w (children off) ⟨a,b,c,d⟩ := ⟨ha,hb,hc,hd⟩
    obtain ⟨s,hs⟩ := (slot_iff hi ((evalAff_wire _ p w).trans ht) hq hx).mp hslot
    exact ⟨s,hs ▸ hq,ht⟩
  · rintro ⟨s,hq,ht⟩
    exact ⟨⟨_,hq.1⟩,⟨_,hq.2.1⟩,⟨_,hq.2.2.1⟩,⟨_,hq.2.2.2⟩,ht,
      (slot_iff hi ((evalAff_wire _ p w).trans ht) hq hx).mpr ⟨s,rfl⟩⟩

/-- Read two more low bits each level. Lanes above bit 31 start and remain zero. -/
@[expose] def advance (idx : Lane) : Lane := fun j =>
  if h : j.val + 2 < 64 then idx ⟨j.val+2,h⟩ else affZero

theorem advance_rep (p w : Array W) (idx : Lane) (i : UInt32) (hi : LaneRep p w idx i.toUInt64) :
    LaneRep p w (advance idx) (i/4).toUInt64 := by
  intro j
  rw [advance, index_bits]
  split
  · exact hi _
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    rfl

@[expose] def endRows (idx : Lane) : Rows := List.ofFn fun j => zeroRow (idx j)

theorem end_iff (p w : Array W) (idx : Lane) (i : UInt32) (hi : LaneRep p w idx i.toUInt64) :
    Holds p w (endRows idx) ↔ i.toNat < 1 := by
  simp only [Holds, endRows, all_ofFn, zeroRow_iff]
  constructor
  · intro h
    have h0 : LaneRep p w idx 0 := by
      intro j
      rw [h]
      change gf192Zero = ofBit ((0#64).getLsbD _)
      rw [BitVec.getLsbD_zero]
      rfl
    rw [← UInt32.toNat_toUInt64, hi.unique h0]
    decide
  · intro e j
    have hz : i.toUInt64 = 0 := UInt64.toNat_inj.mp (by
      rw [UInt32.toNat_toUInt64]
      change i.toNat = 0
      omega)
    rw [hi j,hz]
    change ofBit ((0#64).getLsbD _) = gf192Zero
    rw [BitVec.getLsbD_zero]
    rfl

@[expose] def stepRows (off : Nat) (idx : Lane) (leaf : HashBits) : Rows :=
  childRows off idx leaf ++ compileKeccakF1600Gadget (off+1025) (quadBits (children off))

@[expose] def stepWires (i : UInt32) (x : Hash256) (s : Pool5QuadStep) : Array W :=
  let q := arrange i x s
  childWires q i ++ keccakWires (quadState q)

theorem stepWires_size (i : UInt32) (x : Hash256) (s : Pool5QuadStep) :
    (stepWires i x s).size = 39425 := by
  rw [stepWires, Array.size_append, childWires_size, keccakWires_size]

theorem step_iff (p w : Array W) (off : Nat) (idx : Lane) (leaf : HashBits)
    (i : UInt32) (x : Hash256) (hi : LaneRep p w idx i.toUInt64) (hx : HashRep p w leaf x) :
    Holds p w (stepRows off idx leaf) ↔ ∃ s, Segment w off (stepWires i x s) := by
  simp only [stepRows, holds_append, child_iff p w off idx leaf i x hi hx,
    stepWires, segment_append, childWires_size]
  constructor
  · rintro ⟨⟨s,hs⟩,hk⟩
    have hq := ((child_segment p w off _ _).mp hs).1
    exact ⟨s,hs,((keccakF1600Gadget_sound_and_complete _ _ _ _ _ (quad_rep hq)).mp hk).1⟩
  · rintro ⟨s,hs,hk⟩
    have hq := ((child_segment p w off _ _).mp hs).1
    exact ⟨⟨s,hs⟩,(keccakF1600Gadget_sound_and_complete _ _ _ _ _ (quad_rep hq)).mpr
      ⟨hk,keccakWires_rep p w _ _ hk⟩⟩

theorem step_rep (p w : Array W) (off : Nat) (i : UInt32) (x : Hash256) (s : Pool5QuadStep)
    (hs : Segment w off (stepWires i x s)) :
    HashRep p w (digestOut (off+1025)) (parent i x s) := by
  simp only [stepWires, segment_append, childWires_size] at hs
  exact digestOut_rep p w _ _ (keccakWires_rep p w _ _ hs.2)

end QuadPath

open QuadPath

/-- Each level witnesses three sibling digests, a copy of the selected child, the one product for the
four slot indicators, and all 24 intermediate states of the permutation. -/
@[expose] def pathSize (d : Nat) : Nat := 39425 * d

@[expose] def pathRows : Nat → Nat → Lane → HashBits → Rows
  | 0, _, idx, _ => endRows idx
  | d+1, off, idx, leaf =>
    stepRows off idx leaf ++ pathRows d (off+39425) (advance idx) (digestOut (off+1025))

@[expose] def pathOut : Nat → Nat → HashBits → HashBits
  | 0, _, leaf => leaf
  | d+1, off, _ => pathOut d (off+39425) (digestOut (off+1025))

@[expose] def pathWires : UInt32 → Hash256 → List Pool5QuadStep → Array W
  | _, _, [] => #[]
  | i, x, s :: ss => stepWires i x s ++ pathWires (i/4) (parent i x s) ss

private theorem requireIf_length (flag : Aff) (a b : HashBits) :
    (requireIf flag a b).length = 256 := by
  simp only [requireIf, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_ofFn]
  rfl

theorem pathRows_length (d off : Nat) (idx : Lane) (leaf : HashBits) :
    (pathRows d off idx leaf).length = 40449 * d + 64 := by
  induction d generalizing off idx leaf with
  | zero =>
    rw [pathRows, endRows, List.length_ofFn]
  | succ d ih =>
    simp only [pathRows, List.length_append, ih, stepRows, keccakRows_length,
      childRows, boolRangeRows, List.length_map, List.length_range,
      List.length_cons, List.length_nil, checkSlot, requireIf_length]
    omega

theorem pathWires_size (idx : UInt32) (x : Hash256) (path : List Pool5QuadStep) :
    (pathWires idx x path).size = pathSize path.length := by
  induction path generalizing idx x with
  | nil => rfl
  | cons s ss ih =>
    rw [pathWires, Array.size_append, stepWires_size, ih, List.length_cons,
      pathSize, pathSize, Nat.mul_succ, Nat.add_comm]

theorem path_rep (p w : Array W) (off : Nat) (leaf : HashBits) (i : UInt32) (x : Hash256)
    (path : List Pool5QuadStep) (hx : HashRep p w leaf x)
    (seg : Segment w off (pathWires i x path)) :
    HashRep p w (pathOut path.length off leaf) (pool5QuadRoot i x path) := by
  induction path generalizing off leaf i x with
  | nil => exact hx
  | cons s ss ih =>
    rw [List.length_cons, pathOut, root_cons]
    rw [pathWires, segment_append, stepWires_size] at seg
    exact ih _ _ _ _ (step_rep p w off i x s seg.1) seg.2

/-- The index bound is checked by the terminal rows, including for an empty
path. This prevents two indices with the same low digits from opening one slot. -/
theorem path_iff (p w : Array W) (d off : Nat) (idx : Lane) (leaf : HashBits)
    (i : UInt32) (x : Hash256) (hi : LaneRep p w idx i.toUInt64) (hx : HashRep p w leaf x) :
    Holds p w (pathRows d off idx leaf) ↔
      ∃ path : List Pool5QuadStep, path.length = d ∧ i.toNat < 4^d ∧
        Segment w off (pathWires i x path) := by
  induction d generalizing off idx leaf i x with
  | zero =>
    rw [pathRows, end_iff p w idx i hi, Nat.pow_zero]
    refine ⟨fun h => ⟨[],rfl,h,?_⟩, fun ⟨_,_,h,_⟩ => h⟩
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | succ d ih =>
    rw [pathRows, holds_append, step_iff p w off idx leaf i x hi hx, ← index_lt_succ]
    have next (s : Pool5QuadStep) (hs : Segment w off (stepWires i x s)) :=
      ih (off+39425) _ _ _ _ (advance_rep p w idx i hi) (step_rep p w off i x s hs)
    constructor
    · rintro ⟨⟨s,hs⟩,rest⟩
      obtain ⟨ss,len,bound,wires⟩ := (next s hs).mp rest
      refine ⟨s::ss,congrArg Nat.succ len,bound,?_⟩
      rw [pathWires, segment_append, stepWires_size]
      exact ⟨hs,wires⟩
    · rintro ⟨_ | ⟨s,ss⟩,len,bound,wires⟩
      · cases len
      rw [pathWires, segment_append, stepWires_size] at wires
      exact ⟨⟨s,wires.1⟩,(next s wires.1).mpr ⟨ss,Nat.succ.inj len,bound,wires.2⟩⟩

end Aurora.Exec.InCircuitJoinSplit
end
