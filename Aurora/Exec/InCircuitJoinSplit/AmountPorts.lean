module

public import Aurora.Exec.InCircuitJoinSplit.Ports
public import Aurora.Exec.InCircuitJoinSplit.NoteFootprint
import all Aurora.Exec.InCircuitJoinSplit.Pins
import all Aurora.Exec.InCircuitJoinSplit.Footprint

/-!
# Shared amounts for the balance rows and commitment ports

The first three input lanes of the first note compression contain the
binding tag, amount and zero. This cell therefore has the affine encoding
tag + Z * amount. The amount bits come directly from the balance bank.
A spend places its owner derivation before the first note compression.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakGkr384 (inBasis inBasis_lanes pack)
open Footprint

@[expose] def amountPortRow (off idx : Nat) : GateRow W :=
  eqRow (affWire (768 + 17*idx)) (affAdd (affConst (laneWord jsBindTag))
    (affScale ⟨0,1,0⟩ (packLaneAff 64 (atBit (amountLane off)))))

@[expose] def amountPortRows (d : Nat) : Rows :=
  [amountPortRow 0 1, amountPortRow 64 ((7+d)+1),
   amountPortRow 128 ((7+d)+(7+d)), amountPortRow 192 ((7+d)+(7+d)+3)]

private theorem amountPort_fit {n : Nat} (off idx : Nat)
    (hw : off+64 ≤ n) (hp : 768+17*idx < n) :
    Bound n 1 275 [amountPortRow off idx] := by
  have amount := Footprint.packed (amount_ok (off := off) hw) 64 (by decide)
  exact Bound.single (fit ((wire hp).add ((const n _).add (amount.scale _))) (one n) (zero n))

theorem amountPort_bound {n : Nat} (d : Nat) (h : 768+17*(20+2*d) ≤ n) :
    Footprint.Bound n 4 1100 (amountPortRows d) := by
  have a := amountPort_fit (n := n) 0 1 (by omega) (by omega)
  have b := amountPort_fit (n := n) 64 ((7+d)+1) (by omega) (by omega)
  have c := amountPort_fit (n := n) 128 ((7+d)+(7+d)) (by omega) (by omega)
  have e := amountPort_fit (n := n) 192 ((7+d)+(7+d)+3) (by omega) (by omega)
  exact a.append (b.append (c.append e))

private theorem tagged_amount (v : UInt64) :
    gf192AddExec (laneWord jsBindTag) (gf192MulExec ⟨0,1,0⟩ (laneWord v)) =
      ⟨jsBindTag,v,0⟩ := by
  have h := inBasis_lanes jsBindTag v 0
  have hz : gf192MulExec (laneWord 0) ⟨0,0,1⟩ = gf192Zero := gf192RingModel.zero_mul _
  have add (z : W) : gf192AddExec z gf192Zero = z := gf192RingModel.add_zero _
  have comm (x y : W) : gf192MulExec x y = gf192MulExec y x := gf192RingModel.mul_comm x y
  rw [inBasis, hz, add, comm] at h
  exact h

private theorem amountPort_row_iff (p w : Array W) {off : Nat} {v : UInt64}
    (hv : AmountRep w off v) (idx : Nat) :
    rowHolds (amountPortRow off idx) p w ↔
      w[768+17*idx]?.getD gf192Zero = ⟨jsBindTag,v,0⟩ := by
  rw [amountPortRow, eqRow_iff, evalAff_wire, evalAff_add, evalAff_const, evalAff_scale,
    pack_rep (amount_rep p hv), tagged_amount]

theorem amountPort_iff (d : Nat) (p w : Array W) {a b c e : UInt64}
    (ha : AmountRep w 0 a) (hb : AmountRep w 64 b)
    (hc : AmountRep w 128 c) (he : AmountRep w 192 e) :
    Holds p w (amountPortRows d) ↔
      w[768+17*1]?.getD gf192Zero = ⟨jsBindTag,a,0⟩ ∧
      w[768+17*((7+d)+1)]?.getD gf192Zero = ⟨jsBindTag,b,0⟩ ∧
      w[768+17*((7+d)+(7+d))]?.getD gf192Zero = ⟨jsBindTag,c,0⟩ ∧
      w[768+17*((7+d)+(7+d)+3)]?.getD gf192Zero = ⟨jsBindTag,e,0⟩ := by
  simp only [Holds, amountPortRows, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true,
    amountPort_row_iff p w ha, amountPort_row_iff p w hb,
    amountPort_row_iff p w hc, amountPort_row_iff p w he]

theorem packedPorts_append (xs ys : List KState) :
    packedPorts (xs ++ ys) = packedPorts xs ++ packedPorts ys := by
  apply Array.toList_inj.mp
  simp only [packedPorts, List.flatMap_append, List.toList_toArray, Array.toList_append]

private theorem first_cell (s t : KState) :
    (pack s t)[0]?.getD gf192Zero = ⟨s.a00,s.a01,s.a02⟩ := by
  rw [pack, Array.getElem?_ofFn, dite_eq_left (by decide)]
  rfl

private theorem input_amount {w : Array W} {off : Nat} (x : InputOpening)
    (asset : Hash256) (v : UInt64) (seg : Segment w off (packedPorts (inputPorts x asset v))) :
    w[off+17]?.getD gf192Zero = ⟨jsBindTag,v,0⟩ := by
  have h : 1 < (inputPorts x asset v).length := by rw [inputPorts_length]; omega
  rw [seg 17 (by rw [packedPorts_size]; omega),
    show 17 = 17*1+0 by rfl, packedPorts_get _ _ _ h (by decide), first_cell]
  rfl

private theorem output_amount {w : Array W} {off : Nat} (x : OutputOpening)
    (asset : Hash256) (v : UInt64) (seg : Segment w off (packedPorts (outputPorts x asset v))) :
    w[off]?.getD gf192Zero = ⟨jsBindTag,v,0⟩ := by
  have h : 0 < (outputPorts x asset v).length := by rw [outputPorts_length]; decide
  have r := seg (17*0+0) (by rw [packedPorts_size]; omega)
  rw [packedPorts_get _ _ _ h (by decide), first_cell] at r
  exact r

theorem amountPort_complete (d : Nat) (p w : Array W) {a b c e : UInt64}
    (ha : AmountRep w 0 a) (hb : AmountRep w 64 b)
    (hc : AmountRep w 128 c) (he : AmountRep w 192 e)
    (x y : InputOpening) (z t : OutputOpening) (asset : Hash256)
    (hx : x.path.length = d) (hy : y.path.length = d) (xs : List KState)
    (seg : Segment w 768 (packedPorts (inputPorts x asset a ++ (inputPorts y asset b ++
      (outputPorts z asset c ++ (outputPorts t asset e ++ xs)))))) :
    Holds p w (amountPortRows d) := by
  simp only [packedPorts_append, segment_append, packedPorts_size, inputPorts_length,
    outputPorts_length, hx, hy] at seg
  obtain ⟨sx,sy,sz,st,_⟩ := seg
  rw [amountPort_iff d p w ha hb hc he]
  rw [show 768+17*((7+d)+1) = 768+17*(7+d)+17 by omega,
    show 768+17*((7+d)+(7+d)) = 768+17*(7+d)+17*(7+d) by omega,
    show 768+17*((7+d)+(7+d)+3) = 768+17*(7+d)+17*(7+d)+17*3 by omega]
  exact ⟨input_amount x asset a sx, input_amount y asset b sy,
    output_amount z asset c sz, output_amount t asset e st⟩

end Aurora.Exec.InCircuitJoinSplit
end
