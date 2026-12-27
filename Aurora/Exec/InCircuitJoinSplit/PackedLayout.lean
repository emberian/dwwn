module

public import Aurora.Exec.InCircuitJoinSplit.PackedBatch
public import Aurora.Exec.InCircuitJoinSplit.PackedNotes
public import Aurora.Exec.InCircuitJoinSplit.PackedPath
public import Aurora.Exec.InCircuitJoinSplit.PackedPadding
public import Aurora.Exec.KeccakGkr384.Subfield64

/-!
# Pool5 layout for a shared permutation and lane commitment

Balance occupies the first 768 wires. Padded boundary records precede two
32-bit indices and one conjunction per path level and spend. The ordinary
512-word bank stores four pairs of private digests, five return lanes and
two padding witnesses per permutation. The next three banks hold arranged
children and the two shifted components of each child word.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakGkr384
open Packed (batch calls width exponent width_bounds)
open Footprint (Bound amount_ok balance_bound distinct_bound)

@[expose] def indexOff (d : Nat) := 768 + 17*width d
@[expose] def flagOff (d : Nat) := indexOff d + 64
@[expose] def laneOff (d : Nat) := flagOff d + 2*d
@[expose] def numWires (d : Nat) := laneOff d + 2048

@[expose] def inputPathRows (d b r k j c t : Nat) (root asset nf : Hash256) (amount : Lane) : Rows :=
  frontRows b r k j asset nf amount ++
    pathRows d (b+119) (r+35) c t (indexLane j) (digest (r+15)) root

@[expose] def rows (d : Nat) (h : Header) : Rows :=
  let k := laneOff d
  let j := indexOff d
  let t := flagOff d
  let c := k+512
  let r := k+32
  let b := 768
  let n := 7+d
  let x := b+17*n
  let y := r+5*n
  w2JoinSplitCircuit.rows ++ (distinctRows h.nf0 h.nf1 ++
    (padRows (exponent d) (r+5*width d) ++
    (inputPathRows d b r k j c t h.root h.asset h.nf0 (amountLane 0) ++
    (inputPathRows d x y (k+8) (j+32) (c+16*d) (t+d) h.root h.asset h.nf1 (amountLane 64) ++
    (outputRows (x+17*n) (y+5*n) (k+16) h.asset h.cm0 (amountLane 128) ++
     outputRows (x+17*n+51) (y+5*n+15) (k+24) h.asset h.cm1 (amountLane 192))))))

@[expose] def statement (d : Nat) (h : Header) (q : Nat := shippedLogQueries) :
    CircuitDynamicStatement :=
  { circuit := ⟨rows d h,27⟩, pubInputs := h.inputs, numWires := numWires d, logQueries := q }

@[expose] def leaf (s : InputOpening) (asset : Hash256) (v : UInt64) :=
  pool5Commit defaultCompress256 (s.note asset v)

@[expose] def children (s : InputOpening) (asset : Hash256) (v : UInt64) :=
  childrenData s.leafIdx (leaf s asset v) s.path

@[expose] def secrets (o : Opening) : Array W :=
  (digestData o.in0.spendKey ++ digestData o.in0.salt) ++
  ((digestData o.in1.spendKey ++ digestData o.in1.salt) ++
  ((digestData o.out0.owner ++ digestData o.out0.salt) ++
   (digestData o.out1.owner ++ digestData o.out1.salt)))

@[expose] def ordinary (xs : List KState) (o : Opening) : Array W :=
  let a := secrets o ++ (results xs ++ padData xs)
  a ++ Array.replicate (512-a.size) gf192Zero

@[expose] def shifted (a : Array UInt64) : Array W :=
  let x := a ++ Array.replicate (512-a.size) 0
  x.map laneWord ++ (x.map (fun (v : UInt64) => laneWord (v >>> 8)) ++ x.map (fun (v : UInt64) => laneWord (v <<< 56)))

@[expose] def wires (d : Nat) (h : Header) (o : Opening) : Array W :=
  let xs := batch d h o
  w2BuildPrivWires o.vIn0 o.vIn1 o.vOut0 o.vOut1 h.pubDeposit h.pubWithdraw h.relayerFee ++
    (packedPorts xs ++ (indexWires o.in0.leafIdx ++ (indexWires o.in1.leafIdx ++
    (flags o.in0.leafIdx o.in0.path ++ (flags o.in1.leafIdx o.in1.path ++
    (ordinary xs o ++ shifted (children o.in0 h.asset o.vIn0 ++ children o.in1 h.asset o.vIn1)))))))

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
