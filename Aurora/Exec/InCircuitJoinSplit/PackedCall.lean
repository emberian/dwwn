module

public import Aurora.Exec.InCircuitJoinSplit.AmountPorts
public import Aurora.Exec.KeccakGkr384.Wire
import all Aurora.Exec.KeccakGkr384.Boundary
import all Aurora.Exec.InCircuitJoinSplit.Footprint

/-!
# Affine connections to packed Keccak calls

A call connects 25 input lanes and five squeezed lanes with ten equations.
The fourth digest lane shares its cell with the fifth squeeze lane, so the
witness carries that extra lane even for a four-lane digest.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Exec.KeccakGkr384
open Aurora.Target.ChainPackage.KeccakSchedule (lanes)

abbrev DigestAff := Fin 4 → Aff
abbrev StateAff := Fin 25 → Aff

@[expose] def DRep (p w : Array W) (a : DigestAff) (x : Hash256) : Prop :=
  ∀ i, evalAff (a i) p w = laneWord (hLane x i)

@[expose] def SRep (p w : Array W) (a : StateAff) (x : KState) : Prop :=
  ∀ i, evalAff (a i) p w = laneWord (kLane x i)

@[expose] def digest (r : Nat) : DigestAff := fun i => affWire (r+i.val)

@[expose] def digestData (x : Hash256) : Array W :=
  Array.ofFn fun i : Fin 4 => laneWord (hLane x i)

@[expose] def Low (w : Array W) (r n : Nat) : Prop :=
  ∀ m < n, ∃ x : UInt64, w[r+m]?.getD gf192Zero = laneWord x

/-- A slice of the batch for which the permutation equations and the
unused limb of each boundary record have both been checked. -/
@[expose] def Perms (w : Array W) (b n : Nat) : Prop :=
  ∀ i < n,
    let a := Array.ofFn fun k : Fin 17 => w[b+17*i+k.val]?.getD gf192Zero
    (unpack a).2 = keccakF1600 (unpack a).1 ∧ packedLane a 50 = 0

@[expose] def resultData (x : KState) : Array W :=
  let y := keccakF1600 x
  Array.ofFn fun i : Fin 5 => laneWord ((lanes y)[i.val]?.getD 0)

@[expose] def results (xs : List KState) : Array W :=
  (xs.flatMap fun x => (resultData x).toList).toArray

@[expose] def callLane (r : Nat) (a : StateAff) (i : Nat) : Aff :=
  if h : i < 25 then a ⟨i,h⟩ else affWire (r+(i-25))

@[expose] def triple (x y z : Aff) : Aff :=
  affAdd x (affAdd (affScale ⟨0,1,0⟩ y) (affScale ⟨0,0,1⟩ z))

@[expose] def callRows (b r : Nat) (a : StateAff) : Rows :=
  let f := callLane r a
  List.ofFn fun j : Fin 10 =>
    eqRow (affWire (b+j.val)) (triple (f (3*j.val)) (f (3*j.val+1)) (f (3*j.val+2)))

@[expose] def pin (a : DigestAff) (y : Hash256) : Rows :=
  List.ofFn fun i => eqRow (a i) (affConst (laneWord (hLane y i)))

@[expose] def DOk (n : Nat) (a : DigestAff) : Prop := ∀ i, Footprint.Small n 64 (a i)

@[expose] def SOk (n : Nat) (a : StateAff) : Prop := ∀ i, Footprint.Small n 64 (a i)

theorem digestData_size (x : Hash256) : (digestData x).size = 4 := Array.size_ofFn

theorem digest_rep (p w : Array W) (r : Nat) (x : Hash256) :
    Segment w r (digestData x) ↔ DRep p w (digest r) x := by
  rw [Segment, digestData_size]
  constructor
  · intro h i
    rw [digest,evalAff_wire,h _ i.isLt,digestData,Array.getElem?_ofFn,dite_eq_left i.isLt]
    rfl
  · intro h i hi
    rw [digestData,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some]
    exact (evalAff_wire _ p w).symm.trans (h ⟨i,hi⟩)

theorem Low.sub {w : Array W} {r n : Nat} (h : Low w r n) (s k : Nat)
    (lo : r ≤ s) (hi : s+k ≤ r+n) : Low w s k := by
  intro m hm
  rw [show s+m = r+(s+m-r) by omega]
  exact h (s+m-r) (by omega)

theorem Low.read {w : Array W} {r n : Nat} (h : Low w r n) (p : Array W) (s : Nat)
    (lo : r ≤ s) (hi : s+4 ≤ r+n) : ∃ x, DRep p w (digest s) x := by
  have hs := h.sub s 4 lo hi
  obtain ⟨a,ha⟩ := hs 0 (by decide)
  obtain ⟨b,hb⟩ := hs 1 (by decide)
  obtain ⟨c,hc⟩ := hs 2 (by decide)
  obtain ⟨d,hd⟩ := hs 3 (by decide)
  refine ⟨⟨a,b,c,d⟩, ?_⟩
  intro i
  rw [digest,evalAff_wire]
  match i with
  | ⟨0,_⟩ => exact ha
  | ⟨1,_⟩ => exact hb
  | ⟨2,_⟩ => exact hc
  | ⟨3,_⟩ => exact hd

theorem Perms.sub {w : Array W} {b n : Nat} (h : Perms w b n) (i k : Nat)
    (fit : i+k ≤ n) : Perms w (b+17*i) k := by
  intro j hj
  have e := h (i+j) (by omega)
  rw [show b+17*(i+j) = b+17*i+17*j by omega] at e
  exact e

theorem resultData_size (x : KState) : (resultData x).size = 5 := Array.size_ofFn

theorem results_cons (x : KState) (xs : List KState) :
    results (x::xs) = resultData x ++ results xs := by
  apply Array.toList_inj.mp
  simp only [results,List.flatMap_cons,List.toList_toArray,Array.toList_append]

theorem results_append (xs ys : List KState) :
    results (xs ++ ys) = results xs ++ results ys := by
  apply Array.toList_inj.mp
  simp only [results,List.flatMap_append,List.toList_toArray,Array.toList_append]

theorem results_size (xs : List KState) : (results xs).size = 5*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [results_cons,Array.size_append,resultData_size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem results_rep (p w : Array W) (r : Nat) (x : KState) (seg : Segment w r (resultData x)) :
    DRep p w (digest r) ⟨(keccakF1600 x).a00,(keccakF1600 x).a01,
      (keccakF1600 x).a02,(keccakF1600 x).a03⟩ := by
  intro i
  rw [digest,evalAff_wire,seg i.val (by rw [resultData_size]; omega)]
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl

theorem results_low (xs : List KState) : ∀ v ∈ results xs, ∃ x, v = laneWord x := by
  intro v hv
  rw [results,List.mem_toArray,List.mem_flatMap] at hv
  obtain ⟨x,_,h⟩ := hv
  rw [Array.mem_toList_iff,resultData,Array.mem_ofFn] at h
  obtain ⟨i,rfl⟩ := h
  exact ⟨_,rfl⟩

theorem pin_iff {p w : Array W} {a : DigestAff} {x y : Hash256} (h : DRep p w a x) :
    Holds p w (pin a y) ↔ x = y := by
  constructor
  · intro rows
    have e (i : Fin 4) : hLane x i = hLane y i := by
      have t := (eqRow_iff _ _ _ _).mp (rows _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
      rw [h i,evalAff_const] at t
      exact congrArg GF192Word.w0 t
    cases x
    cases y
    rw [Hash256.mk.injEq]
    exact ⟨e 0,e 1,e 2,e 3⟩
  · rintro rfl g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    rw [eqRow_iff,evalAff_const]
    exact h i

open Footprint

theorem digest_ok {n r : Nat} (hi : r+4 ≤ n) : DOk n (digest r) := by
  intro i
  rw [digest]
  exact (wire (by omega)).weaken (by decide)

theorem pin_bound {n : Nat} {a : DigestAff} (ha : DOk n a) (y : Hash256) :
    Footprint.Bound n 4 1100 (pin a y) := by
  apply Bound.of_rows (m := 275) (by rw [pin,List.length_ofFn])
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact fit ((ha i).add ((const n _).weaken (m := 1) (by decide))) (one n) (zero n)

theorem call_bound {n b r : Nat} {a : StateAff} (hb : b+17 ≤ n) (hr : r+5 ≤ n)
    (ha : SOk n a) : Footprint.Bound n 10 8000 (callRows b r a) := by
  have atLane (i : Nat) (hi : i < 30) : Small n 64 (callLane r a i) := by
    rw [callLane]
    split
    · exact ha _
    · exact (wire (by omega)).weaken (by decide)
  apply Bound.of_rows (m := 800) (by rw [callRows,List.length_ofFn])
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  have x := atLane (3*j.val) (by omega)
  have y := atLane (3*j.val+1) (by omega)
  have z := atLane (3*j.val+2) (by omega)
  have lhs := wire (show b+j.val < n by omega)
  have ok := fit (lhs.add (x.add ((y.scale ⟨0,1,0⟩).add (z.scale ⟨0,0,1⟩)))) (one n) (zero n)
  exact ⟨ok.fits,Nat.le_trans ok.words (by decide)⟩

private theorem perm_segment {w : Array W} {b : Nat} (h : Perms w b 1) :
    ∃ u, Segment w b (pack u (keccakF1600 u)) := by
  let v := Array.ofFn fun k : Fin 17 => w[b+k.val]?.getD gf192Zero
  have ok : (unpack v).2 = keccakF1600 (unpack v).1 ∧ packedLane v 50 = 0 :=
    h 0 (by decide)
  have canon : canonical v = true := by
    rw [canonical,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    exact ⟨Array.size_ofFn,ok.2⟩
  refine ⟨(unpack v).1,?_⟩
  rw [← ok.1,pack_unpack canon]
  intro i hi
  rw [show v.size = 17 from Array.size_ofFn] at hi
  unfold v
  rw [Array.getElem?_ofFn,dite_eq_left hi]
  rfl

private theorem triple_eval {p w : Array W} {a b c : Aff} {x y z : UInt64}
    (ha : evalAff a p w = laneWord x) (hb : evalAff b p w = laneWord y)
    (hc : evalAff c p w = laneWord z) : evalAff (triple a b c) p w = ⟨x,y,z⟩ := by
  have comm (v u : W) : gf192MulExec v u = gf192MulExec u v := gf192RingModel.mul_comm v u
  rw [triple,evalAff_add,evalAff_add,evalAff_scale,evalAff_scale,ha,hb,hc,
    comm ⟨0,1,0⟩,comm ⟨0,0,1⟩]
  exact inBasis_lanes x y z

private theorem call_cells {p w : Array W} {b r : Nat} {a : StateAff} {u y : KState}
    (seg : Segment w b (pack u y)) :
    Holds p w (callRows b r a) ↔
      ∀ j < 10, evalAff (triple (callLane r a (3*j)) (callLane r a (3*j+1))
        (callLane r a (3*j+2))) p w = ⟨port u y (3*j),port u y (3*j+1),port u y (3*j+2)⟩ := by
  have hit (j : Nat) (hj : j < 10) :
      evalAff (affWire (b+j)) p w = ⟨port u y (3*j),port u y (3*j+1),port u y (3*j+2)⟩ := by
    have bound : j < (pack u y).size := by rw [pack_size]; omega
    rw [evalAff_wire,seg _ bound,Array.getElem?_eq_getElem bound,Option.getD_some,pack_get]
  constructor
  · intro rows j hj
    exact ((eqRow_iff _ _ _ _).mp
      (rows _ (List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩))).symm.trans (hit j hj)
  · intro h g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact (eqRow_iff _ _ _ _).mpr ((hit j.val j.isLt).trans (h _ j.isLt).symm)

private theorem call_lanes {p w : Array W} {b r : Nat} {a : StateAff} {x u y : KState}
    (seg : Segment w b (pack u y)) (low : Low w r 5) (rep : SRep p w a x) :
    Holds p w (callRows b r a) ↔
      ∀ i < 30, evalAff (callLane r a i) p w = laneWord (port u y i) := by
  rw [call_cells seg]
  have single (i : Nat) (hi : i < 30) : ∃ t, evalAff (callLane r a i) p w = laneWord t := by
    rw [callLane]
    split
    · exact ⟨_,rep _⟩
    · rw [evalAff_wire]
      exact low _ (by omega)
  constructor
  · intro rows i hi
    let j := i/3
    have hj : j < 10 := by unfold j; omega
    obtain ⟨v,hv⟩ := single (3*j) (by omega)
    obtain ⟨s,hs⟩ := single (3*j+1) (by omega)
    obtain ⟨t,ht⟩ := single (3*j+2) (by omega)
    have eq := (triple_eval hv hs ht).symm.trans (rows j hj)
    obtain ⟨e,f,g⟩ := GF192Word.mk.inj eq
    have which : i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+2 := by unfold j; omega
    rcases which with h | h | h
    · rw [h,hv,e]
    · rw [h,hs,f]
    · rw [h,ht,g]
  · intro h j hj
    exact triple_eval (h (3*j) (by omega)) (h (3*j+1) (by omega)) (h (3*j+2) (by omega))

/-- The first eight cells hold 24 input lanes. Cell eight holds the
remaining input and two outputs, and cell nine holds three more outputs.
The subfield premise rules out a high limb changing the adjacent lane. -/
theorem call_iff {p w : Array W} {b r : Nat} {a : StateAff} {x : KState}
    (perm : Perms w b 1) (low : Low w r 5) (rep : SRep p w a x) :
    Holds p w (callRows b r a) ↔
      Segment w b (pack x (keccakF1600 x)) ∧ Segment w r (resultData x) := by
  constructor
  · intro rows
    obtain ⟨u,seg⟩ := perm_segment perm
    have h := (call_lanes seg low rep).mp rows
    have eq : x = u := by
      have he : ∀ i < 25, (lanes x)[i]?.getD 0 = (lanes u)[i]?.getD 0 := by
        intro i hi
        have e := h i (by omega)
        rw [callLane,dite_eq_left hi,rep,port,ite_eq_left hi] at e
        exact congrArg GF192Word.w0 e
      exact (read_eq (fun i => (lanes x)[i]?.getD 0) x (fun _ _ => rfl)).symm.trans
        (read_eq _ u he)
    subst u
    refine ⟨seg,?_⟩
    intro j hj
    rw [resultData_size] at hj
    have e := h (25+j) (by omega)
    rw [callLane,dite_eq_right (show ¬ 25+j < 25 by omega),evalAff_wire,port,
      ite_eq_right (show ¬ 25+j < 25 by omega),
      Nat.add_sub_cancel_left] at e
    rw [resultData,Array.getElem?_ofFn,dite_eq_left hj]
    exact e
  · rintro ⟨seg,outs⟩
    apply (call_lanes seg low rep).mpr
    intro i hi
    by_cases small : i < 25
    · rw [callLane,dite_eq_left small,rep,port,ite_eq_left small]
      rfl
    · rw [callLane,dite_eq_right small,evalAff_wire,port,ite_eq_right small,
        outs (i-25) (by rw [resultData_size]; omega),resultData,Array.getElem?_ofFn,
        dite_eq_left (by omega)]
      rfl

/-- All three hypotheses hold together for a complete packed record with
a five-lane copy of its squeeze, for any input state and public bank. -/
theorem call_witness (p : Array W) (x : KState) :
    let w := pack x (keccakF1600 x) ++ resultData x
    let a := fun i => affConst (laneWord (kLane x i))
    Perms w 0 1 ∧ Low w 17 5 ∧ SRep p w a x ∧ Holds p w (callRows 0 17 a) := by
  intro w a
  have seg : Segment w 0 (pack x (keccakF1600 x) ++ resultData x) := Segment.refl w
  rw [segment_append,Nat.zero_add,pack_size] at seg
  have perm : Perms w 0 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have eq : (Array.ofFn fun k : Fin 17 => w[0+17*0+k.val]?.getD gf192Zero) =
        pack x (keccakF1600 x) := by
      apply Array.ext
      · rw [Array.size_ofFn,pack_size]
      · intro j hj hj'
        rw [Array.getElem_ofFn]
        have hit := seg.1 j hj'
        rw [Array.getElem?_eq_getElem hj',Option.getD_some] at hit
        exact hit
    have can := canonical_pack x (keccakF1600 x)
    rw [canonical,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at can
    simp only [eq,unpack_pack]
    exact ⟨True.intro,can.2⟩
  have low : Low w 17 5 := by
    intro j hj
    rw [seg.2 j (by rw [resultData_size]; exact hj),resultData,Array.getElem?_ofFn,
      dite_eq_left hj,Option.getD_some]
    exact ⟨_,rfl⟩
  have rep : SRep p w a x := fun _ => rfl
  exact ⟨perm,low,rep,(call_iff perm low rep).mpr seg⟩

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
