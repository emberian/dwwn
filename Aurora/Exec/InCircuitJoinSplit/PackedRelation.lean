module

public import Aurora.Exec.InCircuitJoinSplit.PackedLayout

/-! A spend's fourth response supplies the same digest to its nullifier
tree and first quaternary compression. The terminal constraints check
the unused index bits, including all bits for an empty path. -/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakGkr384
open Packed (batch calls width exponent width_bounds batch_size)

@[expose] def Spend (w : Array W) (d b r k j c t : Nat) (root asset nf : Hash256)
    (v : UInt64) : Prop :=
  ∃ s : InputOpening, s.Valid d root asset nf v ∧
    Segment w k (digestData s.spendKey ++ digestData s.salt) ∧
    Segment w j (indexWires s.leafIdx) ∧
    Segment w b (packedPorts (inputPorts s asset v)) ∧
    Segment w r (results (inputPorts s asset v)) ∧
    Segment w c ((children s asset v).map laneWord) ∧
    Segment w t (flags s.leafIdx s.path)

@[expose] def Output (w : Array W) (b r k : Nat) (asset cm : Hash256) (v : UInt64) : Prop :=
  ∃ s : OutputOpening, s.Valid asset cm v ∧
    Segment w k (digestData s.owner ++ digestData s.salt) ∧
    Segment w b (packedPorts (outputPorts s asset v)) ∧
    Segment w r (results (outputPorts s asset v))

theorem spend_iff {p w : Array W} {d b r k j c t : Nat} {amount : Lane} {v : UInt64}
    (root asset nf : Hash256) (perm : Perms w b (7+d)) (low : Low w r (5*(7+d)))
    (key : Low w k 8) (shift : Shifted w c (16*d)) (hv : LaneRep p w amount v) :
    Holds p w (inputPathRows d b r k j c t root asset nf amount) ↔
      Spend w d b r k j c t root asset nf v := by
  have f := front_iff (j := j) asset nf (perm.sub 0 7 (by omega))
    (low.sub r 35 (by omega) (by omega)) key hv
  have path (s : InputOpening) (hi : Segment w j (indexWires s.leafIdx))
      (hr : Segment w r (results (frontPorts s asset v))) :=
    path_iff (t := t) (i := s.leafIdx) root (perm.sub 7 d (by omega))
      (low.sub (r+35) (5*d) (by omega) (by omega)) shift ((index_rep p w j _).mp hi)
      (front_rep p w r s asset v hr)
  simp only [Spend,inputPathRows,holds_append,inputPorts_eq,packedPorts_append,results_append,
    segment_append,packedPorts_size,results_size,frontPorts_length,digestData_size]
  constructor
  · rintro ⟨front,levels⟩
    obtain ⟨sk,salt,i,n,hk,hi,hb,hr⟩ := f.mp front
    obtain ⟨ss,len,lt,rt,bp,rp,cs,ts⟩ := (path ⟨sk,salt,i,[]⟩ hi hr).mp levels
    exact ⟨⟨sk,salt,i,ss⟩,⟨len,lt,rt,n⟩,(segment_append ..).mp hk,hi,⟨hb,bp⟩,⟨hr,rp⟩,cs,ts⟩
  · rintro ⟨s,⟨len,lt,rt,n⟩,hk,hi,⟨hb,bp⟩,⟨hr,rp⟩,cs,ts⟩
    exact ⟨f.mpr ⟨s.spendKey,s.salt,s.leafIdx,n,(segment_append ..).mpr hk,hi,hb,hr⟩,
      (path s hi hr).mpr ⟨s.path,len,lt,rt,bp,rp,cs,ts⟩⟩

private theorem permWindow {w : Array W} {n : Nat} (h : Perms w 768 n) (b k : Nat)
    (i : Nat) (eq : b = 768+17*i) (fit : i+k ≤ n) : Perms w b k := by
  rw [eq]
  exact h.sub i k fit

private theorem openings {d : Nat} {h : Header} {w : Array W} {a b e f : UInt64}
    (hd : d ≤ pool5Depth) (good : GoodBatch (bankRecords (exponent d) 768 w))
    (low : LaneBank (laneOff d) 9 false w) (high : LaneBank (laneOff d+512) 9 true w)
    (pad : Holds h.inputs w (padRows (exponent d) (laneOff d+32+5*width d)))
    (ha : AmountRep w 0 a) (hb : AmountRep w 64 b) (he : AmountRep w 128 e)
    (hf : AmountRep w 192 f) :
    let k := laneOff d
    let n := 7+d
    let x := 768+17*n
    let y := k+32+5*n
    let c := k+512
    let j := indexOff d
    let t := flagOff d
    (Holds h.inputs w (inputPathRows d 768 (k+32) k j c t h.root h.asset h.nf0 (amountLane 0)) ↔
      Spend w d 768 (k+32) k j c t h.root h.asset h.nf0 a) ∧
    (Holds h.inputs w (inputPathRows d x y (k+8) (j+32) (c+16*d) (t+d) h.root h.asset h.nf1
        (amountLane 64)) ↔ Spend w d x y (k+8) (j+32) (c+16*d) (t+d) h.root h.asset h.nf1 b) ∧
    (Holds h.inputs w (outputRows (x+17*n) (y+5*n) (k+16) h.asset h.cm0 (amountLane 128)) ↔
      Output w (x+17*n) (y+5*n) (k+16) h.asset h.cm0 e) ∧
    (Holds h.inputs w (outputRows (x+17*n+51) (y+5*n+15) (k+24) h.asset h.cm1 (amountLane 192)) ↔
      Output w (x+17*n+51) (y+5*n+15) (k+24) h.asset h.cm1 f) := by
  intro k n x y c j t
  obtain ⟨fit,cap⟩ := width_bounds d hd
  change 20+2*d ≤ width d at fit
  change d ≤ 16 at hd
  have L : Low w k 512 := fun m hm => by obtain ⟨z,hz,_⟩ := low m hm; exact ⟨z,hz⟩
  have H : Shifted w c 512 := fun m hm => by
    obtain ⟨z,hz,hs⟩ := high m hm
    exact ⟨z,hz,hs rfl⟩
  have ps : Perms w 768 (width d) :=
    pad_sound pad (L.sub (k+32+5*width d) (2*width d) (by omega) (by omega)) good
  exact ⟨spend_iff _ _ _ (permWindow ps 768 n 0 rfl (by omega))
      (L.sub (k+32) (5*n) (by omega) (by omega)) (L.sub k 8 (by omega) (by omega))
      (H.sub c (16*d) (by omega) (by omega)) (amount_rep _ ha),
    spend_iff _ _ _ (ps.sub n n (by omega))
      (L.sub y (5*n) (by omega) (by omega)) (L.sub (k+8) 8 (by omega) (by omega))
      (H.sub (c+16*d) (16*d) (by omega) (by omega)) (amount_rep _ hb),
    output_iff _ _ (permWindow ps (x+17*n) 3 (2*n) (by omega) (by omega))
      (L.sub (y+5*n) 15 (by omega) (by omega)) (L.sub (k+16) 8 (by omega) (by omega))
      (amount_rep _ he),
    output_iff _ _ (permWindow ps (x+17*n+51) 3 (2*n+3) (by omega) (by omega))
      (L.sub (y+5*n+15) 15 (by omega) (by omega)) (L.sub (k+24) 8 (by omega) (by omega))
      (amount_rep _ hf)⟩

theorem rows_sound {d : Nat} {h : Header} {w : Array W} (hd : d ≤ pool5Depth)
    (good : GoodBatch (bankRecords (exponent d) 768 w))
    (low : LaneBank (laneOff d) 9 false w) (high : LaneBank (laneOff d+512) 9 true w)
    (ok : Holds h.inputs w (rows d h)) : ∃ o, Relation d h o := by
  simp only [rows,holds_append,distinct_iff _ h.nf0_pub h.nf1_pub] at ok
  obtain ⟨bal,ne,pad,s0,s1,t0,t1⟩ := ok
  obtain ⟨a,b,e,f,lt,eq,ha,hb,he,hf⟩ := w2Amounts_sound _ _ _ _ w h.deposit_pub
    h.withdraw_pub h.fee_pub ((ProvableCircuit.evalClear_iff_rows ..).mpr bal)
  obtain ⟨i,j,k,l⟩ := openings (h := h) hd good low high pad ha hb he hf
  obtain ⟨x,hx,_⟩ := i.mp s0
  obtain ⟨y,hy,_⟩ := j.mp s1
  obtain ⟨z,hz,_⟩ := k.mp t0
  obtain ⟨u,hu,_⟩ := l.mp t1
  exact ⟨⟨a,b,e,f,x,y,z,u⟩,ne,lt,eq,hx,hy,hz,hu⟩

private theorem secrets_size (o : Opening) : (secrets o).size = 32 := by
  simp only [secrets,Array.size_append,digestData_size]

private theorem ordinary_size {xs : List KState} (o : Opening) (cap : xs.length ≤ 64) :
    (ordinary xs o).size = 512 := by
  simp only [ordinary,Array.size_append,secrets_size,results_size,padData_size,Array.size_replicate]
  omega

private theorem ordinary_bank {w : Array W} {k : Nat} {xs : List KState} {o : Opening}
    (cap : xs.length ≤ 64) (seg : Segment w k (ordinary xs o)) : LaneBank k 9 false w := by
  have word (x : Hash256) : ∀ a ∈ digestData x, ∃ y, a = laneWord y := by
    intro a ha
    simp only [digestData,Array.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    exact ⟨_,rfl⟩
  have all : ∀ a ∈ ordinary xs o, ∃ y, a = laneWord y := by
    intro a ha
    simp only [ordinary,secrets,Array.mem_append,or_assoc] at ha
    rcases ha with ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact word _ a ha
    · exact results_low _ a ha
    · exact padData_low _ a ha
    · exact ⟨0,(Array.mem_replicate.mp ha).2⟩
  intro i hi
  have lt : i < (ordinary xs o).size := by rw [ordinary_size o cap]; exact hi
  obtain ⟨x,hx⟩ := all _ (Array.getElem_mem lt)
  rw [seg i lt,Array.getElem?_eq_getElem lt,Option.getD_some]
  exact ⟨x,hx,fun h => nomatch h⟩

private theorem shifted_size {a : Array UInt64} (cap : a.size ≤ 512) :
    (shifted a).size = 1536 := by
  simp only [shifted,Array.size_append,Array.size_map,Array.size_replicate]
  omega

private theorem shifted_bank {w : Array W} {k : Nat} {a : Array UInt64}
    (cap : a.size ≤ 512) (seg : Segment w k (shifted a)) :
    LaneBank k 9 true w ∧ Segment w k (a.map laneWord) := by
  let x := a ++ Array.replicate (512-a.size) 0
  have len : x.size = 512 := by simp only [x,Array.size_append,Array.size_replicate]; omega
  change Segment w k (x.map laneWord ++ (x.map (fun (v : UInt64) => laneWord (v >>> 8)) ++
    x.map (fun (v : UInt64) => laneWord (v <<< 56)))) at seg
  simp only [segment_append,Array.size_map,len] at seg
  obtain ⟨lo,mid,hi⟩ := seg
  constructor
  · intro i h
    have lt : i < x.size := by rw [len]; exact h
    have get (f : UInt64 → W) (s : Nat) (hs : Segment w s (x.map f)) :
        w[s+i]?.getD gf192Zero = f x[i] := by
      have lt' : i < (x.map f).size := by rw [Array.size_map]; exact lt
      rw [hs _ lt',Array.getElem?_eq_getElem lt',Option.getD_some,Array.getElem_map]
    rw [show k+512+512 = k+1024 by omega] at hi
    refine ⟨x[i],?_,fun _ => ⟨?_,?_⟩⟩
    · exact get laneWord k lo
    · exact get (fun v => laneWord (v >>> 8)) (k+512) mid
    · exact get (fun v => laneWord (v <<< 56)) (k+1024) hi
  · rw [show x = a ++ Array.replicate (512-a.size) 0 from rfl,Array.map_append,
      segment_append] at lo
    exact lo.1

/-- The boundary records and the five-word returns have identical call order.
Both readers split the bank at the same four port boundaries, with only the
final segment reserved for padding. -/
theorem batch_segments (d : Nat) (h : Header) (o : Opening) (w : Array W) (b stride : Nat)
    (f : List KState → Array W)
    (append : ∀ xs ys, f (xs ++ ys) = f xs ++ f ys)
    (size : ∀ xs, (f xs).size = stride*xs.length) :
    let x := b + stride*(7+o.in0.path.length)
    let y := x + stride*(7+o.in1.path.length)
    Segment w b (f (Packed.batch d h o)) ↔
      Segment w b (f (inputPorts o.in0 h.asset o.vIn0)) ∧
      Segment w x (f (inputPorts o.in1 h.asset o.vIn1)) ∧
      Segment w y (f (outputPorts o.out0 h.asset o.vOut0)) ∧
      Segment w (y+stride*3) (f (outputPorts o.out1 h.asset o.vOut1)) ∧
      Segment w (y+stride*3+stride*3) (f (List.replicate (width d - calls d) zeroKState)) := by
  simp only [Packed.batch,append,segment_append,size,inputPorts_length,outputPorts_length]

theorem witness {d : Nat} {h : Header} {o : Opening} (hd : d ≤ pool5Depth)
    (valid : Relation d h o) :
    let w := wires d h o
    w.size = numWires d ∧ Holds h.inputs w (rows d h) ∧
      GoodBatch (bankRecords (exponent d) 768 w) ∧
      LaneBank (laneOff d) 9 false w ∧ LaneBank (laneOff d+512) 9 true w := by
  intro w
  have len := batch_size valid
  have cap := Nat.le_trans (Nat.le_of_eq len) (width_bounds d hd).2
  obtain ⟨ne,lt,eq,v0,v1,u0,u1⟩ := valid
  have cc : (children o.in0 h.asset o.vIn0 ++ children o.in1 h.asset o.vIn1).size ≤ 512 := by
    simp only [children,Array.size_append,childrenData_size,v0.1,v1.1]
    change d ≤ 16 at hd
    omega
  have sz : w.size = numWires d := by
    simp only [w,wires,Array.size_append,packedPorts_size,w2BuildPrivWires_size,w2NumWires,
      indexWires_size,flags_size,v0.1,v1.1,ordinary_size o cap,shifted_size cc,len,numWires,
      laneOff,flagOff,indexOff]
    omega
  have seg : Segment w 0 (wires d h o) := Segment.refl _
  simp only [wires,segment_append,Nat.zero_add,w2BuildPrivWires_size,w2NumWires,packedPorts_size,
    len,indexWires_size,flags_size,v0.1,v1.1,ordinary_size o cap] at seg
  obtain ⟨start,bank,i0,i1,t0,t1,ord,sh⟩ := seg
  have base : 768+17*width d+32+32+d+d = laneOff d := by unfold laneOff flagOff indexOff; omega
  rw [base] at ord sh
  have low := ordinary_bank cap ord
  obtain ⟨high,arr⟩ := shifted_bank cc sh
  have good := Packed.segment_good (n := exponent d) len bank
  refine ⟨sz,?_,good,low,high⟩
  obtain ⟨bal,ha,hb,he,hf⟩ := w2Amounts_complete _ _ _ _ _ _ _ _ w h.deposit_pub
    h.withdraw_pub h.fee_pub lt eq (fun i hi => by
      simpa only [Nat.zero_add] using start i (by rw [w2BuildPrivWires_size]; exact hi))
  simp only [ordinary,segment_append,secrets_size,results_size,len] at ord
  obtain ⟨⟨keys,res,aux⟩,_⟩ := ord
  have pad := pad_complete (pub := h.inputs) (p := exponent d) len bank aux
  obtain ⟨s0,s1,z0,z1⟩ := openings (h := h) hd good low high pad ha hb he hf
  simp only [secrets,segment_append,Array.size_append,digestData_size] at keys
  obtain ⟨k0,k1,k2,k3⟩ := keys
  rw [Array.map_append,segment_append,Array.size_map] at arr
  have clen : (children o.in0 h.asset o.vIn0).size = 16*d := by
    rw [children,childrenData_size,v0.1]
  rw [clen] at arr
  have bank := (batch_segments d h o w _ 17 packedPorts packedPorts_append packedPorts_size).mp bank
  have res := (batch_segments d h o w _ 5 results results_append results_size).mp res
  simp only [v0.1,v1.1] at bank res
  obtain ⟨b0,b1,b2,b3,_⟩ := bank
  obtain ⟨r0,r1,r2,r3,_⟩ := res
  simp only [rows,holds_append,distinct_iff _ h.nf0_pub h.nf1_pub]
  exact ⟨(ProvableCircuit.evalClear_iff_rows ..).mp bal,ne,pad,
    s0.mpr ⟨o.in0,v0,(segment_append ..).mpr k0,i0,b0,r0,arr.1,t0⟩,
    s1.mpr ⟨o.in1,v1,(segment_append ..).mpr k1,i1,b1,r1,arr.2,t1⟩,
    z0.mpr ⟨o.out0,u0,(segment_append ..).mpr k2,b2,r2⟩,
    z1.mpr ⟨o.out1,u1,(segment_append ..).mpr k3,b3,r3⟩⟩

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
