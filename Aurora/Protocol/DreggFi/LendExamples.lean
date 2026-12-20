module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.ShareAndConeCredit

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Proof.LatticeBackends Aurora.Proof.PresSquares

/-- A transmitted coefficient fits the strict half-modulus bound and
re-centering at the receiver preserves its value. -/
private theorem centered_wire (z : Int) :
    2 * (centerMod qBdlop z).natAbs < qBdlop ∧
    centerMod qBdlop (centerMod qBdlop z) = centerMod qBdlop z := by
  have pos : 0 < (qBdlop : Int) := by decide
  have reduce : centerMod qBdlop z % (qBdlop : Int) = z % (qBdlop : Int) := by
    unfold centerMod
    rw [ite_eq_right (by decide : ¬ (qBdlop == 0) = true)]
    dsimp only
    split
    · rw [Int.sub_emod_right, Int.emod_emod]
    · exact Int.emod_emod ..
  refine ⟨?_,?_⟩
  · apply Int.ofNat_lt.mp
    unfold centerMod
    rw [ite_eq_right (by decide : ¬ (qBdlop == 0) = true)]
    dsimp only
    rw [← Int.ofNat_mul_ofNat]
    split
    · next gt =>
      rw [Int.ofNat_natAbs_of_nonpos (Int.sub_nonpos_of_le
        (Int.le_of_lt (Int.emod_lt_of_pos z pos))), Int.neg_sub, Int.mul_sub]
      have h := Int.sub_lt_sub_left gt (2 * (qBdlop : Int))
      rw [Int.two_mul, Int.add_sub_cancel] at h
      change 2 * (qBdlop : Int) - 2 * (z % (qBdlop : Int)) < _
      rw [Int.two_mul]
      exact h
    · next le =>
      rw [Int.ofNat_natAbs_of_nonneg (Int.emod_nonneg z (Int.ne_of_gt pos))]
      have h := (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 2)).mpr
        (show z % (qBdlop : Int) * 2 ≤ qBdlop by rw [Int.mul_comm]; exact Int.le_of_not_gt le)
      exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left h (by decide : (0 : Int) ≤ 2))
        (by decide : 2 * ((qBdlop : Int) / 2) < qBdlop)
  · rw [centerMod, ite_eq_right (by decide : ¬ (qBdlop == 0) = true), reduce]
    exact (ite_eq_right (by decide : ¬ (qBdlop == 0) = true)).symm

/-- Completeness for any admissible singleton, with no restriction on
the matrix or on the signs of the participant's deltas. -/
theorem singletonAggregate {κ m n d B : Nat} (A : ModuleSisMatrix κ (m+n) d)
    (v : Fin m → Int) (r : Fin n → NegacyclicElem d)
    (profile : bdlopParameters κ n d B 1 = true) (bounded : shortLeg B (v,r) = true) :
    checkBdlopAggregate A B [bdlopValueBalanceCommit A v r] v r = true := by
  refine Bool.and_eq_true_iff.mpr ⟨profile, ?_⟩
  rw [aggregateEquation, decide_eq_true_eq, List.length_singleton, Nat.one_mul, Nat.one_mul]
  obtain ⟨mask,values⟩ := of_decide_eq_true bounded
  refine ⟨mask,values,List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun t _ => ?_⟩
  have c := centered_wire (rawSis A (bdlopOpening v r) i t)
  rw [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
    decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  exact c

namespace RetailExample

/-- Small arithmetic fixture for the hash and custody adapters. The
commitment matrix remains arbitrary, including at production dimensions. -/
@[expose] def checksum : Compress := fun x y => ⟨x.w0 + y.w0,0,0,0⟩

@[expose] def keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩

@[expose] def signers : RecoverSigners :=
  fun _ proof => if proof = [1,2] then [keys.programPda,keys.ownerKey] else []

@[expose] def before : SharePoolHeader 2 :=
  fun a => if a.val = 0 then PoolAsset.empty.deposit false 10 else PoolAsset.empty

@[expose] def after : SharePoolHeader 2 :=
  fun a => if a.val = 0 then (before a).borrow 9 else before a

@[expose] def epoch : LendEpoch 2 1 :=
  ⟨before,after,⟨fun _ => ⟨fun _ => 1,fun _ => 2,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0⟩⟩,1,2,default⟩

@[expose] def old : LendVault 2 :=
  let v : BonsaiVault := ⟨3,keys,default,default,0,0,0,default⟩
  ⟨refresh checksum ⟨v,fun _ => 0,fun a => if a.val = 1 then 18 else 0,fun _ => 0,0,0,0⟩,
    fun _ => 0,fun _ => 0,fun _ => none⟩

@[expose] def draw : LocalLendTransition 2 2 256 :=
  ⟨old,[.trade 0 (.borrow 9)],⟨11,0,0,0⟩,fun _ _ => 1,[1,2]⟩

@[expose] def issued : LendVault 2 :=
  let v := {old.wallet.vault with salt := draw.newSalt}
  {old with wallet := refresh checksum {old.wallet with
    vault := v, lastSlot := 1, cash := addAt old.wallet.cash 0 9, debt := addAt old.wallet.debt 0 9}}

abbrev Matrix := ModuleSisMatrix 2 (lendWidth 2+2) 256

@[expose] def packet (A : Matrix) := localPacket checksum A draw issued

@[expose] def batch (A : Matrix) : LendBatch 2 2 256 := ⟨[packet A],draw.mask⟩

@[expose] def roots : VaultIndex := fun id => if id = 3 then some (old.digest checksum) else none

private theorem bounded : shortLeg 1 (vaultDelta old issued,draw.mask) = true := by
  apply decide_eq_true
  constructor
  · rw [vecInfNorm,finMaxNat_le_iff]
    intro j
    rw [Aurora.Proof.LatticeBackends.infNorm,finMaxNat_le_iff]
    exact fun _ => Nat.le_refl _
  · decide

private theorem complete : vaultDelta old issued = headerDelta epoch := by
  funext i
  exact (show ∀ j, vaultDelta old issued j = headerDelta epoch j by decide) i

theorem local90 (A : Matrix) :
    localResult checksum epoch draw = some issued ∧
    checkLocalLendTransition checksum signers A 1 epoch (packet A) draw = true ∧
    (after 0).idleCash = 1 ∧ (after 0).receivable = 9 ∧ (after 0).solvent := by
  have step : localResult checksum epoch draw = some issued := by
    have ok : draw.old.wallet.lastSlot < epoch.slot ∧ epoch.slot < epoch.expiry ∧
        draw.old.wallet.vault.salt ≠ draw.newSalt ∧ draw.instructions.isEmpty = false := by
      refine ⟨by decide,by decide,fun h => ?_,rfl⟩
      exact (by decide : draw.old.wallet.vault.salt.w0 ≠ draw.newSalt.w0) (congrArg Hash256.w0 h)
    unfold localResult guard
    rw [ite_eq_left ok]
    rfl
  refine ⟨step,?_,rfl,rfl,by decide⟩
  rw [checkLocalLendTransition,step]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨?_,bounded⟩,rfl⟩,?_⟩
  · rw [samePacket, Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨rfl,rfl,rfl⟩,List.all_eq_true.mpr fun _ _ =>
      List.all_eq_true.mpr fun _ _ => decide_eq_true rfl⟩
  · apply Bool.or_eq_true_iff.mpr
    left
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩
    change ownerAuthorized checksum old.wallet [keys.programPda,keys.ownerKey] = true
    rw [ownerAuthorized,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    have valid : keys.valid = true := by
      rw [ThreeKeyCustody.valid,decide_eq_true_eq]
      exact ⟨fun h => absurd (congrArg Hash256.w0 h) (by decide : (0 : UInt64) ≠ 1),
        fun h => absurd (congrArg Hash256.w0 h) (by decide : (0 : UInt64) ≠ 2),
        fun h => absurd (congrArg Hash256.w0 h) (by decide : (1 : UInt64) ≠ 2)⟩
    have member : keys.ownerKey ∈ [keys.programPda,keys.ownerKey] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨⟨accountOk_refresh _ _, ?_⟩, member⟩
    rw [ThreeKeyCustody.authorizes, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨valid, .inr ⟨List.mem_cons_self, .inl member⟩⟩



private theorem different : old.digest checksum ≠ issued.digest checksum := by
  intro h
  exact (by decide : (old.digest checksum).w0 ≠ (issued.digest checksum).w0) (congrArg Hash256.w0 h)

private theorem fresh (A : Matrix) : freshPackets roots [packet A] = true := by
  rw [freshPackets,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,
    List.all_nil,Bool.and_true,decide_eq_true_eq]
  exact ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,rfl,different⟩

/-- A trusted packet has been checked locally first. The public receiver
may only accept a byte-for-byte match for that one statement. -/
@[expose] def verifies (A : Matrix) (x : LendPacket 2 256) := samePacket x (packet A)

private theorem verified (A : Matrix) : verifies A (packet A) = true := by
  rw [verifies,samePacket,Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨rfl,rfl,rfl⟩,List.all_eq_true.mpr fun _ _ =>
    List.all_eq_true.mpr fun _ _ => decide_eq_true rfl⟩

theorem accepted (A : Matrix) :
    settleLendBatch A 1 roots epoch (verifies A) (batch A) =
      some (after,installPackets roots [packet A]) := by
  rw [settleLendBatch]
  apply ite_eq_left
  have bal := singletonAggregate A _ _ (by decide : bdlopParameters 2 2 256 1 1 = true) bounded
  rw [← complete]
  refine Bool.and_eq_true_iff.mpr ⟨?_,bal⟩
  unfold batch
  dsimp only
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨fresh A,by rw [List.all_cons,List.all_nil,Bool.and_true]; exact verified A⟩,
      rfl⟩,rfl⟩

/-- A ninety-percent draw includes two distinct authorized keys,
an actual nonzero mask and signed cash and debt legs. A second spend of
the same old image fails both within this batch and across batches. -/
theorem settled90 (A : Matrix) :
    (localLendPresentation checksum signers A 1 epoch).Meaning (packet A) ∧
    (after 0).idleCash = 1 ∧ (after 0).receivable = 9 ∧
    (∀ a, (after a).solvent) ∧
    installPackets roots [packet A] 3 = some (issued.digest checksum) ∧
    settleLendBatch A 1 (installPackets roots [packet A]) epoch (verifies A) (batch A) = none ∧
    settleLendBatch A 1 roots epoch (verifies A) ⟨[packet A,packet A],draw.mask⟩ = none := by
  have opened : (localLendPresentation checksum signers A 1 epoch).Meaning (packet A) :=
    ⟨draw,(local90 A).2.1⟩
  have sound := localLend_fold_solvent checksum signers A 1 epoch roots (verifies A)
    (batch A) (by decide) (fun _ _ ok => (samePacket_eq ok).symm ▸ opened) (accepted A)
  have receipt := sound.2.1 (packet A) List.mem_cons_self
  refine ⟨opened,rfl,rfl,by decide,receipt.2.1,?_,?_⟩
  · have spent : freshPackets (installPackets roots [packet A]) [packet A] = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      exact receipt.2.2 (installPackets_exact _ _ ok _ List.mem_cons_self).1
    rw [settleLendBatch]
    simp only [batch,spent,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  · have duplicate : freshPackets roots [packet A,packet A] = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      exact (List.nodup_cons.mp h).1 List.mem_cons_self
    rw [settleLendBatch]
    simp only [duplicate,Bool.false_and,Bool.false_eq_true,↓reduceIte]

/-- One fully specified instance of the general acceptance result. -/
theorem fullProfile_witness :
    let A : Matrix := ⟨fun i j t => ((i.val + 1) * (j.val + 2) + t.val : Nat)⟩
    checkLocalLendTransition checksum signers A 1 epoch (packet A) draw = true ∧
    settleLendBatch A 1 roots epoch (verifies A) (batch A) =
      some (after,installPackets roots [packet A]) ∧
    settleLendBatch A 1 (installPackets roots [packet A]) epoch (verifies A) (batch A) = none ∧
    (after 0).receivable = 9 ∧ (after 0).idleCash = 1 ∧ (after 0).solvent := by
  intro A
  exact ⟨(local90 A).2.1,accepted A,(settled90 A).2.2.2.2.2.1,rfl,rfl,by decide⟩

/-- One public receiver and its logical pullback. The statement used
for a closing stays exactly the one checked by the owner. -/
@[expose] def credit : ShareLedger 2 :=
  ⟨before,roots,epoch.domain,fun _ => epoch.slot,fun _ => 0,keys⟩

@[expose] def policy (A : Matrix) : SharePolicy 2 2 1 2 256 :=
  { matrix := A, maskBound := 1, now := epoch.slot, cone := epoch.cone
    check := fun auth e x => checkLocalLendTransition checksum auth A 1 e x draw
    checkSale := fun _ _ _ => false
    rateBook := fun _ => ⟨0,1,1,1,1,0,fun _ => ⟨⟨0,0,false,0,0⟩,0⟩,⟨1,0,0,1⟩,fun _ => 0⟩
    auth := signers }

theorem settledLedger90 (A : Matrix) :
    credit.settle (policy A) checksum (.retail after 2 (batch A)) =
      some {credit with header := after, roots := installPackets roots [packet A]} ∧
    (∀ x ∈ (batch A).packets, (policy A).check signers epoch x = true →
      (localLendPresentation checksum signers A 1 epoch).Meaning x) ∧
    (∀ x ∈ (batch A).packets,
      Pulls (localLendRealization checksum signers A 1 epoch)
        (localLendRealization checksum signers A 1 epoch) x x some) := by
  refine ⟨?_,fun _ _ h => ⟨draw,h⟩,fun _ _ w hw => ⟨w,rfl,hw⟩⟩
  have gate : settleLendBatch A 1 roots epoch ((policy A).check signers epoch) (batch A) =
      some (after,installPackets roots [packet A]) := by
    have h := accepted A
    rw [settleLendBatch] at h ⊢
    have localOk : (batch A).packets.all ((policy A).check signers epoch) = true := by
      rw [batch,List.all_cons,List.all_nil,Bool.and_true]
      exact (local90 A).2.1
    have earlier : (batch A).packets.all (verifies A) = true := by
      rw [batch,List.all_cons,List.all_nil,Bool.and_true]
      exact verified A
    rw [localOk.trans earlier.symm]
    exact h
  rw [ShareLedger.settle]
  dsimp only
  rw [ite_eq_left (by rfl)]
  exact Option.map_eq_some_iff.mpr ⟨_,gate,rfl⟩

/-- The draw fixture authorizes no sale, registers no second vault and
does not supply a standing bid. An empty book contributes no spread. -/
theorem draw_only (A : Matrix) :
    roots 4 = none ∧
    (∀ t, (policy A).checkSale signers epoch t = false) ∧
    (∀ i, ((policy A).rateBook i).spread = 0 ∧
      (((policy A).rateBook i).book 0).order.isBuy = false ∧
      (((policy A).rateBook i).book 0).cap 1 = 0) :=
  ⟨rfl,fun _ => rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- Indexed same-asset repayment. The authenticated recovery pair can net
80 units at par against 100 pledged units. The same endorsements cannot
append a release to the batch. No operator of the reserve signs. -/
theorem offset100 (A : Matrix) :
    let v : BonsaiVault := ⟨3,keys,default,default,0,0,0,default⟩
    let balance := fun q (i : Fin 2) => if i.val = 0 then q else 0
    let u : LendVault 2 := ⟨refresh checksum
      ⟨v,fun _ => 0,balance 100,balance 80,0,0,0⟩,fun _ => 0,fun _ => 0,fun _ => none⟩
    let p := {PoolAsset.empty with scaledDebt := 80}
    let frame : LendEpoch 2 1 := ⟨fun _ => p,fun i => if i.val = 0 then p.repay 80 else p,
      ⟨fun _ => ⟨fun _ => 7,fun _ => 10,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩⟩,1,2,default⟩
    let op : LocalLendTransition 2 2 256 := ⟨u,[.offset 0],draw.newSalt,draw.mask,[3]⟩
    let z : LendVault 2 := {u with wallet := refresh checksum {u.wallet with
      vault := {u.wallet.vault with salt := op.newSalt}, lastSlot := 1,
      collateral := subAt u.wallet.collateral 0 80, debt := subAt u.wallet.debt 0 80}}
    let pub := localPacket checksum A op z
    let endorse : RecoverSigners := fun _ _ => [keys.programPda,keys.peerOrRecoveryKey]
    localResult checksum frame op = some z ∧
    checkLocalLendTransition checksum endorse A 1 frame pub op = true ∧
    localAuthorized checksum endorse frame pub {op with instructions := [.offset 0,.release 0 20]} = false ∧
    z.wallet.collateral 0 = 20 ∧ z.wallet.debt 0 = 0 ∧
    (frame.after 0).idleCash = 80 ∧ vaultDelta u z = headerDelta frame := by
  intro v balance u p frame op z pub endorse
  have step : localResult checksum frame op = some z := by
    have ok : op.old.wallet.lastSlot < frame.slot ∧ frame.slot < frame.expiry ∧
        op.old.wallet.vault.salt ≠ op.newSalt ∧ op.instructions.isEmpty = false := by
      refine ⟨by decide, by decide, fun h => ?_, rfl⟩
      exact (by decide : op.old.wallet.vault.salt.w0 ≠ op.newSalt.w0) (congrArg Hash256.w0 h)
    let netted := {u with wallet := {u.wallet with
        collateral := subAt u.wallet.collateral 0 80,
        debt := subAt u.wallet.debt 0 80}}
    have paid : u.offset frame 0 = some netted := by
      unfold LendVault.offset
      dsimp only
      rw [ite_eq_left (by decide)]
      have cash : (frame.before 0).repayCash (u.offsetUnits (frame.before 0) 0) = 80 := by decide
      have units : u.offsetUnits (frame.before 0) 0 = 80 := by decide
      rw [cash,units]
    have performed : op.instructions.foldlM (fun v x => v.instruct frame x) op.old = some netted := by
      change (u.offset frame 0).bind (fun v => some v) = some netted
      rw [paid]
      rfl
    unfold localResult guard
    have w0 : (op.old.wire && frame.wire) = true := by decide
    have wz : z.wire = true := by decide
    rw [ite_eq_left ok, performed, ite_eq_left w0]
    change (do
      guard z.wire
      guard (z.healthy frame || true)
      return z) = some z
    rw [wz, Bool.or_true]
    rfl
  have different : keys.ownerKey ≠ keys.peerOrRecoveryKey := fun h =>
    absurd (congrArg Hash256.w0 h) (by decide : (1 : UInt64) ≠ 2)
  refine ⟨step, ?_, ?_, rfl, rfl, by decide, ?_⟩
  · rw [checkLocalLendTransition, step]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,by decide⟩,?_⟩
    · rw [samePacket, Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨rfl,rfl,rfl⟩, List.all_eq_true.mpr fun _ _ =>
        List.all_eq_true.mpr fun _ _ => decide_eq_true rfl⟩
    · apply decide_eq_true
      constructor
      · rw [vecInfNorm,finMaxNat_le_iff]
        intro j
        rw [Aurora.Proof.LatticeBackends.infNorm,finMaxNat_le_iff]
        exact fun _ => Nat.le_refl _
      · decide
    · apply Bool.or_eq_true_iff.mpr
      right
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨accountOk_refresh _ _,?_⟩,decide_eq_true rfl⟩
      rw [ThreeKeyCustody.authorizes, Bool.and_eq_true, ThreeKeyCustody.valid,
        decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨fun h => absurd (congrArg Hash256.w0 h) (by decide : (0 : UInt64) ≠ 1),
        fun h => absurd (congrArg Hash256.w0 h) (by decide : (0 : UInt64) ≠ 2), different⟩,
        .inr ⟨List.mem_cons_self,.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
  · unfold localAuthorized
    dsimp only
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases Bool.or_eq_true_iff.mp yes with ok | bad
    · have eq : [keys.programPda, keys.peerOrRecoveryKey] = [keys.programPda, keys.ownerKey] :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      exact different (List.cons.inj (List.cons.inj eq).2).1.symm
    · exact Bool.false_ne_true bad
  · funext i
    exact (show ∀ j, vaultDelta u z j = headerDelta frame j by decide) i

end RetailExample

namespace RetailExample

/-- A quoted reset can exceed the wire even though the old book fits.
At full utilization a borrower can put funds back at the last usable index.
The same exception refuses a withdrawal and a malformed quote. -/
theorem full_utilization_cure :
    let a : Matrix := ⟨fun i j _ => if i.val = j.val then 1 else 2⟩
    let p := (before 0).borrow 10
    let s := {credit with header := fun _ => p, through := fun _ => 0}
    let bad := {(policy a) with rateBook := fun i => {((policy a).rateBook i) with cushionSq := 0}}
    p.solvent ∧ p.wire = true ∧ p.idleCash = 0 ∧ p.receivable = 10 ∧
    s.ready (policy a) = false ∧ s.resetRate (policy a) 0 = none ∧
    s.canClear (policy a) (fun _ => p.repay 1) = true ∧
    s.canClear (policy a) (fun _ => {p with seniorShares := 0}) = false ∧
    s.canClear bad (fun _ => p.repay 1) = false := by
  intro a p s bad
  have quote : ((policy a).rateBook 0).accept p = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by decide +revert, ?_⟩
    apply checkTwoTickClearing.iff_scan.mpr
    exact ⟨by decide +revert,rfl,by decide +revert⟩
  let f := (policy a).rateBook 0
  have overflow : (p.accrue (f.borrowBump p) (f.seniorBump p) (f.juniorBump p)).wire = false := by
    clear quote
    decide +revert
  have rejected : s.resetRate (policy a) 0 = none := by
    rw [ShareLedger.resetRate]
    dsimp only
    rw [rate_settles quote]
    unfold f at overflow
    simp only [bind, Option.bind, guard, overflow, Bool.false_eq_true, ↓reduceIte]
    rfl
  have service : s.serviceable (policy a) = true := by
    apply List.all_eq_true.mpr
    intro i _
    have settled : ((policy a).rateBook i).settle (s.header i) =
        some (p.accrue (f.borrowBump p) (f.seniorBump p) (f.juniorBump p)) :=
      rate_settles quote
    rw [ite_eq_right (by exact Nat.zero_ne_one)]
    dsimp only
    rw [settled]
    dsimp only
    rw [overflow]
    rfl
  have figures : p.solvent ∧ p.wire = true ∧ p.idleCash = 0 ∧ p.receivable = 10 :=
    (show let z := (before 0).borrow 10
          z.solvent ∧ z.wire = true ∧ z.idleCash = 0 ∧ z.receivable = 10 by decide)
  refine ⟨figures.1,figures.2.1,figures.2.2.1,figures.2.2.2,rfl,rejected,?_,?_,?_⟩
  · rw [ShareLedger.canClear, service]; rfl
  · rw [ShareLedger.canClear, service]; rfl
  · rfl

end RetailExample

namespace LiquidationExample

/-- The public wire accepts the final lot and rejects an out-of-range
grid before truncating a single signed field. -/
theorem final_lot_wire :
    saleWire (sale .hard 1) = true ∧
    saleWire {sale .hard 1 with grid := 2^128} = false ∧
    saleWire {sale .hard 1 with fills := fun _ => 2^128} = false := by decide

/-- End-to-end final sale through the same public receiver as retail
settlement. Only one unit of bid funding permits the one-unit fill. -/
theorem final_lot_settles :
    let H := RetailExample.checksum
    let x := sale .hard 1
    let u : LendVault 2 := ⟨wallet H 5,fun _ => 0,fun _ => 0,fun _ => none⟩
    let v := {u with wallet := x.returned H 1 u.wallet (pool 1) false}
    let after : SharePoolHeader 2 := fun a => if a = 1 then (pool 1).foreclose 5 1 else pool a
    let t : SaleTicket 2 := ⟨0,u.digest H,v.digest H,0,1,1,1,saleBookRoot H x⟩
    let s : ShareLedger 2 := ⟨pool, fun id => if id = 0 then some t.previous else none,
      default,fun _ => 1,fun a => if a = 1 then 1 else 0,keys⟩
    let auth : RecoverSigners := fun _ _ => [keys.programPda,keys.peerOrRecoveryKey]
    let policy : SharePolicy 2 2 1 2 256 :=
      {RetailExample.policy ⟨fun _ _ _ => 1⟩ with
        cone := cone, auth, check := fun _ _ _ => false
        checkSale := fun recover e ticket => checkSaleOpening H recover e ticket ⟨u,x,[]⟩}
    let run := fun book : ShareLedger 2 => book.settle policy H (.auction after 2 t [])
    (∃ z, run s = some z ∧ z.backstop 1 = 0 ∧ z.backstop 0 = 1 ∧
      z.roots 0 = some (v.digest H) ∧ (z.header 1).juniorDue = 0 ∧
      (z.header 1).seniorDue = 3 ∧ ∀ i, (z.header i).solvent) ∧
    run {s with backstop := fun _ => 0} = none := by
  intro H x u v after t s auth policy run
  let e := s.epoch policy after 2
  have gap : clearConeSale H e.cone e.before e.slot u.wallet (u.fundedLong e.before) x =
      some (v.wallet,(pool 1).foreclose 5 1) := by
    have empty : u.fundedLong e.before = fun _ => 0 := by
      funext a
      change divFloor (0 * ray) ray + 0 = 0
      rw [Nat.zero_mul]
      rfl
    rw [empty]
    exact (band_and_gap_witness H).2.2.1
  have proof : checkSaleOpening H auth e t ⟨u,x,[]⟩ = true := by
    unfold checkSaleOpening
    dsimp only
    rw [gap]
    apply decide_eq_true
    refine ⟨rfl,?_,rfl,.inr (.inr (fun _ => rfl)),fun _ => rfl⟩
    clear gap
    decide +revert
  have accepted : (s.auction policy H after 2 t []).isSome = true := by
    apply (s.auction_accepted policy H after 2 t []).mpr
    have diff : t.previous ≠ t.successor := by
      clear gap proof
      have ne : t.previous.w0 ≠ t.successor.w0 := by decide +revert
      exact fun h => ne (congrArg Hash256.w0 h)
    refine ⟨rfl,rfl,Nat.lt_succ_self _,rfl,diff,?_,Nat.le_refl _,?_,proof⟩
    · exact (by decide : (0 : Fin 2) ≠ 1)
    · exact (clearConeSale_market gap).1
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp accepted
  have funds := s.auction_funded policy H after 2 t [] hz
  have book : z.header = after := by
    unfold ShareLedger.auction at hz
    dsimp only at hz
    split at hz
    · cases hz; rfl
    · cases hz
  have paid := funds.1
  change z.backstop 1 + 1 = 0 + 1 at paid
  constructor
  · refine ⟨z,hz,Nat.add_right_cancel paid,funds.2.1,funds.2.2.1,?_⟩
    rw [book]
    exact ⟨(band_and_gap_witness H).2.2.2.1,(band_and_gap_witness H).2.2.2.2.1,
      saleOpening_solvent (fun _ => (band_and_gap_witness H).1) proof⟩
  · let empty := {s with backstop := fun _ => 0}
    change empty.auction policy H after 2 t [] = none
    cases h : empty.auction policy H after 2 t [] with
    | none => rfl
    | some z =>
      have balance := (empty.auction_funded policy H after 2 t [] h).1
      exact False.elim (Nat.noConfusion (show z.backstop 1 + 1 = 0 from balance))

end LiquidationExample

end Aurora.Protocol.DreggFiSpine

end
