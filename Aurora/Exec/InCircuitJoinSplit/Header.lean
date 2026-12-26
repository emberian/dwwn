module

public import Aurora.Exec.InCircuitJoinSplit.Pins
public import Aurora.Exec.InCircuitJoinSplit.Compression
public import Aurora.Exec.WorkloadStatements

/-! Public JoinSplit inputs preserve the balance circuit's existing slots.
The asset occupies four additional words, shared by every note. -/

set_option autoImplicit false
public section

namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads

@[ext] structure Header where
  root : Hash256
  asset : Hash256
  nf0 : Hash256
  nf1 : Hash256
  cm0 : Hash256
  cm1 : Hash256
  pubDeposit : UInt64
  pubWithdraw : UInt64
  relayerFee : UInt64
  deriving DecidableEq, Repr

namespace Header

@[expose] def inputs (h : Header) : Array W :=
  w2PubInputs h.root h.nf0 h.nf1 h.cm0 h.cm1 h.pubDeposit h.pubWithdraw h.relayerFee ++
    ((hashWords h.asset).map laneWord).toArray

theorem inputs_size (h : Header) : h.inputs.size = 27 := rfl

private theorem hash_at {p : Array W} {off : Nat} {x : Hash256}
    (h0 : p[off]?.getD gf192Zero = laneWord x.w0)
    (h1 : p[off+1]?.getD gf192Zero = laneWord x.w1)
    (h2 : p[off+2]?.getD gf192Zero = laneWord x.w2)
    (h3 : p[off+3]?.getD gf192Zero = laneWord x.w3) : PublicHash p off x := by
  intro i
  match i with
  | ⟨0,_⟩ => exact h0
  | ⟨1,_⟩ => exact h1
  | ⟨2,_⟩ => exact h2
  | ⟨3,_⟩ => exact h3

theorem root_pub (h : Header) : PublicHash h.inputs 0 h.root := hash_at rfl rfl rfl rfl
theorem nf0_pub (h : Header) : PublicHash h.inputs 4 h.nf0 := hash_at rfl rfl rfl rfl
theorem nf1_pub (h : Header) : PublicHash h.inputs 8 h.nf1 := hash_at rfl rfl rfl rfl
theorem cm0_pub (h : Header) : PublicHash h.inputs 12 h.cm0 := hash_at rfl rfl rfl rfl
theorem cm1_pub (h : Header) : PublicHash h.inputs 16 h.cm1 := hash_at rfl rfl rfl rfl
theorem asset_pub (h : Header) : PublicHash h.inputs 23 h.asset := hash_at rfl rfl rfl rfl

theorem deposit_pub (h : Header) : h.inputs[20]?.getD gf192Zero = laneWord h.pubDeposit := rfl
theorem withdraw_pub (h : Header) : h.inputs[21]?.getD gf192Zero = laneWord h.pubWithdraw := rfl
theorem fee_pub (h : Header) : h.inputs[22]?.getD gf192Zero = laneWord h.relayerFee := rfl

theorem inputs_injective {a b : Header} (h : a.inputs = b.inputs) : a = b := by
  have digest {off : Nat} {x y : Hash256} (hx : PublicHash a.inputs off x)
      (hy : PublicHash b.inputs off y) : x = y := by
    rw [h] at hx
    have lane (i : Fin 4) : hLane x i = hLane y i :=
      congrArg GF192Word.w0 ((hx i).symm.trans (hy i))
    cases x
    cases y
    rw [Hash256.mk.injEq]
    exact ⟨lane 0, lane 1, lane 2, lane 3⟩
  have amount {i : Nat} {x y : UInt64} (hx : a.inputs[i]?.getD gf192Zero = laneWord x)
      (hy : b.inputs[i]?.getD gf192Zero = laneWord y) : x = y := by
    rw [h] at hx
    exact congrArg GF192Word.w0 (hx.symm.trans hy)
  exact Header.ext (digest a.root_pub b.root_pub) (digest a.asset_pub b.asset_pub)
    (digest a.nf0_pub b.nf0_pub) (digest a.nf1_pub b.nf1_pub)
    (digest a.cm0_pub b.cm0_pub) (digest a.cm1_pub b.cm1_pub)
    (amount a.deposit_pub b.deposit_pub) (amount a.withdraw_pub b.withdraw_pub)
    (amount a.fee_pub b.fee_pub)

end Header

@[expose] def assetRows (h : Header) : Rows := pinHash (constHash h.asset) 23

theorem asset_iff (h : Header) (w : Array W) : Holds h.inputs w (assetRows h) :=
  (pinHash_iff h.inputs w _ 23 h.asset h.asset (constHash_rep _ _ _) h.asset_pub).mpr rfl

end Aurora.Exec.InCircuitJoinSplit
end
