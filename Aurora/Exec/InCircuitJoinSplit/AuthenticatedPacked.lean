module

public import Aurora.Exec.InCircuitJoinSplit.PackedBounds
public import Aurora.Exec.InCircuitJoinSplit.PackedRelation

/-!
# Authenticated Pool5 proof bytes

The verifier takes the public depth, header, proof bytes and opening
budget. All private openings are recovered from the same committed bank
outside the explicit circuit, permutation and lane failure events.
The GKR messages and plane evaluations are unmasked.
-/
set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakGkr384
open Packed (exponent width)

@[expose] def prove (d : Nat) (h : Header) (o : Opening) (salt : Digest384)
    (q : Nat := shippedLogQueries) : Option ByteArray :=
  proveLaneBytes (exponent d) (statement d h q) (laneOff d) ⟨wires d h o,salt⟩

@[expose] def verify (d : Nat) (h : Header) (raw : ByteArray)
    (q : Nat := shippedLogQueries) : Bool :=
  decide (d ≤ pool5Depth) && (decide (q ≤ shippedLogQueries) &&
    verifyLaneBytes (exponent d) (statement d h q) (laneOff d) raw)

theorem complete (d : Nat) (h : Header) (o : Opening) (salt : Digest384) (q : Nat)
    (hd : d ≤ pool5Depth) (hq : q ≤ shippedLogQueries) (valid : Relation d h o) :
    ∃ raw, prove d h o salt q = some raw ∧ verify d h raw q = true := by
  obtain ⟨sz,ok,good,lo,hi⟩ := witness hd valid
  have fits : 768+17*2^(exponent d) ≤ (statement d h q).numWires := by
    change indexOff d ≤ numWires d
    unfold numWires laneOff flagOff
    omega
  obtain ⟨raw,pr,ver⟩ := proveLaneBytes_complete (exponent d) (statement d h q) (laneOff d)
    ⟨wires d h o,salt⟩ sz ((ProvableCircuit.evalClear_iff_rows ..).mpr ok)
    (layout d h q hd hq) fits good lo hi
  exact ⟨raw,pr,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hq,ver⟩⟩⟩

/-- Outside the transcript-specific shared, lane, algebraic and recursive
charges, acceptance yields the full relation for this exact public header. -/
theorem extract_relation (d : Nat) (h : Header) (raw : ByteArray) (q : Nat)
    (log : PreChallenge384) (decoder : Scaled384.Decoder) (ok : verify d h raw q = true) :
    LaneCharge (exponent d) (statement d h q) (laneOff d) raw log decoder ∨
      ∃ o : Opening, Relation d h o := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases verifyLaneBytes_sound _ _ _ _ log decoder ok.2.2 with bad | ⟨w,clear,good,lo,hi⟩
  · exact .inl bad
  · rw [ProvableCircuit.evalClear_iff_rows] at clear
    exact .inr (rows_sound (d := d) (w := w.privWires) (h := h) ok.1 good lo hi clear)

/-- Accepted bytes identify the depth, public header and query budget,
or give two distinct serialized statements with the same digest. -/
theorem binding {d e q r : Nat} {h k : Header} {raw : ByteArray}
    (a : verify d h raw q = true) (b : verify e k raw r = true) :
    (d = e ∧ h = k ∧ q = r) ∨
      ∃ root x y root' x' y',
        let s := laneStatement (statement d h q) (laneOff d) root x y
        let t := laneStatement (statement e k r) (laneOff e) root' x' y'
        s.words ≠ t.words ∧ s.digest = t.digest := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at a b
  obtain ⟨u,x,y,v,z,t,same⟩ := verifyLaneBytes_digest a.2.2 b.2.2
  by_cases eq : (laneStatement (statement d h q) (laneOff d) u x y).words =
      (laneStatement (statement e k r) (laneOff e) v z t).words
  · exact .inl (identify (CircuitDynamicStatement.words_injective
      (layout _ _ _ a.1 a.2.1 u x y).1 (layout _ _ _ b.1 b.2.1 v z t).1 eq))
  · exact .inr ⟨u,x,y,v,z,t,eq,same⟩

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
