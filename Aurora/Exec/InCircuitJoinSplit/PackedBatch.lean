module

public import Aurora.Exec.InCircuitJoinSplit.Header
public import Aurora.Exec.InCircuitJoinSplit.AmountPorts
public import Aurora.Exec.KeccakGkr384.Wire
public import Aurora.Exec.InCircuitJoinSplit.NoteFootprint

/-! The shared Pool5 relation and the padded permutation batch. -/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement

structure Opening where
  vIn0 : UInt64
  vIn1 : UInt64
  vOut0 : UInt64
  vOut1 : UInt64
  in0 : InputOpening
  in1 : InputOpening
  out0 : OutputOpening
  out1 : OutputOpening

/-- All four amounts are shared with the openings. The single root and asset
come from the public header. Each nullifier includes the committed input,
the spending key and the same bounded index used in its path. -/
@[expose] def Relation (d : Nat) (h : Header) (o : Opening) : Prop :=
  h.nf0 ≠ h.nf1 ∧
  o.vIn0.toNat + o.vIn1.toNat + h.pubDeposit.toNat < 2^64 ∧
  o.vIn0.toNat + o.vIn1.toNat + h.pubDeposit.toNat =
    o.vOut0.toNat + o.vOut1.toNat + h.pubWithdraw.toNat + h.relayerFee.toNat ∧
  o.in0.Valid d h.root h.asset h.nf0 o.vIn0 ∧
  o.in1.Valid d h.root h.asset h.nf1 o.vIn1 ∧
  o.out0.Valid h.asset h.cm0 o.vOut0 ∧ o.out1.Valid h.asset h.cm1 o.vOut1

namespace Packed
open Aurora.Exec.KeccakGkr384
open Aurora.Proof.JaggedLayout (toNatBits_lt_two_pow)

@[expose] def calls (d : Nat) : Nat := 20+2*d
@[expose] def exponent (d : Nat) := circuitDepth (calls d)
@[expose] def width (d : Nat) := 2^(exponent d)

theorem width_bounds (d : Nat) (hd : d ≤ pool5Depth) :
    calls d ≤ width d ∧ width d ≤ 64 := by
  change d ≤ 16 at hd
  have fit : calls d ≤ 2^6 := by unfold calls; omega
  exact ⟨circuitDepth_fits _, Nat.pow_le_pow_right (by decide) (circuitDepth_minimal fit)⟩

@[expose] def batch (d : Nat) (h : Header) (o : Opening) : List KState :=
  inputPorts o.in0 h.asset o.vIn0 ++ (inputPorts o.in1 h.asset o.vIn1 ++
    (outputPorts o.out0 h.asset o.vOut0 ++ (outputPorts o.out1 h.asset o.vOut1 ++
      List.replicate (width d - calls d) zeroKState)))

theorem batch_size {d : Nat} {h : Header} {o : Opening} (valid : Relation d h o) :
    (batch d h o).length = width d := by
  have hfit : 20+2*d ≤ width d := circuitDepth_fits _
  simp only [batch, List.length_append, inputPorts_length, outputPorts_length,
    valid.2.2.2.1.1, valid.2.2.2.2.1.1, List.length_replicate, calls]
  omega

theorem segment_good {n : Nat} {priv : Array W} {xs : List KState}
    (len : xs.length = 2^n) (seg : Segment priv 768 (packedPorts xs)) :
    GoodBatch (bankRecords n 768 priv) := by
  intro j
  have hj : cubeIndex j < xs.length := len.symm ▸ toNatBits_lt_two_pow j
  have hit : bankRecords n 768 priv j = pack xs[cubeIndex j] (keccakF1600 xs[cubeIndex j]) := by
    apply Array.ext
    · rw [bankRecords_size,pack_size]
    · intro i hi hi'
      rw [bankRecords_size] at hi
      have get := bankRecords_get 768 priv j i hi
      rw [Nat.add_assoc,seg _ (by rw [packedPorts_size]; omega),packedPorts_get _ _ _ hj hi,
        Array.getElem?_eq_getElem hi', Option.getD_some] at get
      rw [Array.getElem?_eq_getElem (by rwa [bankRecords_size]),Option.getD_some] at get
      exact get
  simp only [readBatch, hit, unpack_pack, Bool.false_eq_true, ↓reduceIte]

end Packed
end Aurora.Exec.InCircuitJoinSplit
end
