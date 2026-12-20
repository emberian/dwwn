module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Protocol.Pool5
public import Aurora.Exec.KeccakBytes
public import Aurora.Proof.LatticeBackends.GadgetsAndPrivacy

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends
open Aurora.Exec.KeccakDuplexMerkle (hash256ToBytes)

@[expose] def p61First  : Nat := p61NttMod
@[expose] def p61Second : Nat := 2299650559726059521
@[expose] def qBdlop    : Nat := p61First * p61Second

/-- Non-custodial 2-of-3 `[programPda, ownerKey, peerOrRecoveryKey]` vault authority (`passwap` P12/P13). -/
structure ThreeKeyCustody where
  programPda        : Hash256
  ownerKey          : Hash256
  peerOrRecoveryKey : Hash256
  deriving DecidableEq, Repr

/-- Persistent `32 B`-committed user / LP / prime-brokerage vault (`0` global receipt-nullifier DB). -/
structure BonsaiVault where
  vaultId           : UInt64
  custody           : ThreeKeyCustody
  mandateDigest     : Hash256
  portfolioDigest   : Hash256
  mmrCursor         : UInt64
  spentWindowBitmap : UInt64
  tachyonEpoch      : UInt64
  salt              : Hash256
  deriving DecidableEq, Repr

/-- Capability-native prime-brokerage / Prop-AMM / AI-agent trading mandate (`allowWithdraw = false`). -/
structure MandateSpec where
  allowedAssetsRoot : Hash256
  maxNotionalPerSlot : Nat
  maxDrawdownBps    : Nat
  oracleBandBps     : Nat
  expirySlot        : Nat
  allowWithdraw     : Bool
  deriving DecidableEq, Repr

/-- Two-tick uniform-price clearing & priority certificate `(priceTick, refTick, volume)`
supporting `Flow` rate orders, batch swaps, zero-bonus liquidations, and uniform-price launches. -/
structure TwoTickCert where
  priceTick : Nat
  refTick   : Nat
  volume    : Nat
  gridSize  : Nat
  deriving DecidableEq, Repr

/-! ## One private vault opening and one 32-byte public image

Use `defaultCompress256` for Keccak. As in Pool5, H is explicit so checker
correctness does not depend on a global injectivity assumption. -/

@[expose] def commitBonsaiVault (H : Hash256 → Hash256 → Hash256) (v : BonsaiVault) : Hash256 :=
  let c := v.custody
  let keys := H (H ⟨0x424f4e534149, 1, 0, 0⟩ c.programPda) (H c.ownerKey c.peerOrRecoveryKey)
  let state := H ⟨v.vaultId, v.mmrCursor, v.spentWindowBitmap, v.tachyonEpoch⟩ v.salt
  H (H keys state) (H v.mandateDigest v.portfolioDigest)

theorem commitBonsaiVault_bytes (H : Hash256 → Hash256 → Hash256) (v : BonsaiVault) :
    (hash256ToBytes (commitBonsaiVault H v)).size = 32 := by
  unfold hash256ToBytes
  dsimp only
  simp only [ByteArray.size_push]
  decide

@[expose] def ThreeKeyCustody.valid (c : ThreeKeyCustody) : Bool :=
  decide (c.programPda ≠ c.ownerKey ∧ c.programPda ≠ c.peerOrRecoveryKey ∧
    c.ownerKey ≠ c.peerOrRecoveryKey)

/-- The adapter supplies authenticated signers for this exact transition.
Counting keys by membership prevents duplicate signatures from inflating the quorum. -/
@[expose] def ThreeKeyCustody.authorizes (c : ThreeKeyCustody) (signers : List Hash256) : Bool :=
  c.valid && decide ((c.ownerKey ∈ signers ∧ c.peerOrRecoveryKey ∈ signers) ∨
    (c.programPda ∈ signers ∧ (c.ownerKey ∈ signers ∨ c.peerOrRecoveryKey ∈ signers)))

theorem p12_no_vault_moves_on_program_alone (v : BonsaiVault) (signers : List Hash256)
    (onlyPda : ∀ k ∈ signers, k = v.custody.programPda) :
    v.custody.authorizes signers = false := by
  have denied : v.custody.authorizes signers = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [ThreeKeyCustody.authorizes, ThreeKeyCustody.valid, Bool.and_eq_true,
      decide_eq_true_eq] at yes
    obtain ⟨⟨hp, hq, _⟩, (⟨ho, _⟩ | ⟨_, ho | hr⟩)⟩ := yes
    · exact hp (onlyPda _ ho).symm
    · exact hp (onlyPda _ ho).symm
    · exact hq (onlyPda _ hr).symm
  exact denied

/-- Quorum arithmetic alone does not authorize an account recovery. -/
theorem parties_quorum (v : BonsaiVault)
    (valid : v.custody.valid = true) :
    let s := [v.custody.ownerKey, v.custody.peerOrRecoveryKey]
    v.custody.programPda ∉ s ∧ v.custody.authorizes s = true := by
  intro s
  have auth : v.custody.authorizes s = true := by
    rw [ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    exact .inl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨?_, auth⟩
  rw [ThreeKeyCustody.valid, decide_eq_true_eq] at valid
  simp only [s, List.mem_cons, List.not_mem_nil, or_false]
  exact fun h => h.elim valid.1 valid.2.1

/-! ## Common private opening
Only cash is spendable by venues. Pledged collateral is kept separate until
release or liquidation. All three vectors and the maker's meter are committed
under the same salt-bearing vault. Asset indices refer to a fixed registry. -/

abbrev Compress := Hash256 → Hash256 → Hash256

/-- The same two-word input wiring is used for value execution and for
tracing a compressor's hardware observations. -/
@[expose] def digest128 {α : Type} (compress : Hash256 → Hash256 → α) (lo hi : UInt64) : α :=
  compress ⟨0x4e4154313238,0,0,0⟩ ⟨lo,hi,0,0⟩

/-- Signed inputs are limited to 128 bits by the wire checker. The natural
carrier is used for exact arithmetic outside the two-limb hash circuit. -/
@[expose] def natDigest (H : Compress) (n : Nat) : Hash256 :=
  digest128 H (UInt64.ofNat n) (UInt64.ofNat (n >>> 64))

theorem digest128_doit (trace : Hash256 → Hash256 → StepObs)
    (safe : ∀ l r, (trace l r).isDoitSafe = true ∧ (trace l r).transcriptCount = 1)
    (lo hi : UInt64) :
    (digest128 trace lo hi).isDoitSafe = true ∧ (digest128 trace lo hi).transcriptCount = 1 :=
  safe _ _

/-- Project the actual payload passed to compression and decode its two limbs.
No injectivity assumption about the hash is involved. -/
theorem digest128_roundTrip (n : Nat) (ok : n < 2^128) :
    let payload := natDigest (fun _ block => block) n
    payload.w0.toNat + 2^64 * payload.w1.toNat = n := by
  change (UInt64.ofNat n).toNat + 2^64 * (UInt64.ofNat (n >>> 64)).toNat = n
  rw [Nat.shiftRight_eq_div_pow]
  have high : n / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ok
  rw [UInt64.toNat_ofNat_of_lt' high]
  exact Nat.mod_add_div n (2^64)

theorem natDigest_binding (H : Compress) (n k : Nat) (hn : n < 2^128) (hk : k < 2^128)
    (same : natDigest H n = natDigest H k) : n = k ∨ Hash256Collision H := by
  let payload := natDigest (fun _ r => r)
  if eq : payload n = payload k then
    let read := fun p : Hash256 => p.w0.toNat + 2^64 * p.w1.toNat
    exact .inl ((digest128_roundTrip n hn).symm.trans
      ((congrArg read eq).trans (digest128_roundTrip k hk)))
  else
    exact .inr ⟨⟨0x4e4154313238,0,0,0⟩,payload n,⟨0x4e4154313238,0,0,0⟩,payload k,.inr eq,same⟩

structure Account (m : Nat) where
  vault : BonsaiVault
  cash : Fin m → Nat
  collateral : Fin m → Nat
  debt : Fin m → Nat
  lastSlot : Nat
  usedNotional : Nat
  highWater : Nat

section Accounts
variable {m : Nat}

@[expose] def wireAccount (s : Account m) : Bool :=
  decide (m < 2^128 ∧ s.lastSlot < 2^128 ∧ s.usedNotional < 2^128 ∧ s.highWater < 2^128 ∧
    ∀ a, s.cash a < 2^128 ∧ s.collateral a < 2^128 ∧ s.debt a < 2^128)

@[expose] def portfolioRoot (H : Compress) (s : Account m) : Hash256 :=
  let meter := H (H (natDigest H m) (natDigest H s.lastSlot))
    (H (natDigest H s.usedNotional) (natDigest H s.highWater))
  (List.finRange m).foldl (fun acc a =>
    H acc (H (natDigest H (s.cash a))
      (H (natDigest H (s.collateral a)) (natDigest H (s.debt a)))))
    (H ⟨0x504f525446,0,0,0⟩ meter)

@[expose] def refresh (H : Compress) (s : Account m) : Account m :=
  let p := portfolioRoot H s
  let salt := H (H ⟨0x524553414c54, s.vault.vaultId, 0, 0⟩ s.vault.salt)
    (H s.vault.portfolioDigest p)
  {s with vault := {s.vault with portfolioDigest := p, salt := salt}}

@[expose] def accountOk (H : Compress) (s : Account m) : Bool :=
  s.vault.portfolioDigest == portfolioRoot H s

theorem accountOk_refresh (H : Compress) (s : Account m) : accountOk H (refresh H s) = true :=
  beq_iff_eq.mpr rfl

@[expose] def ownerAuthorized (H : Compress) (s : Account m) (signers : List Hash256) : Bool :=
  accountOk H s && s.vault.custody.authorizes signers && decide (s.vault.custody.ownerKey ∈ signers)

@[expose] def settleOpen (now expiry : Nat) := decide (now < expiry)
@[expose] def refundOpen (now expiry : Nat) := decide (expiry ≤ now)

theorem exclusive_cutoff (now expiry : Nat) : settleOpen now expiry = !refundOpen now expiry := by
  rcases Nat.lt_or_ge now expiry with h | h
  · rw [settleOpen, refundOpen, decide_eq_true h, decide_eq_false (Nat.not_le_of_gt h)]
    rfl
  · rw [settleOpen, refundOpen, decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl

@[expose] def Account.hasDebt (s : Account m) : Bool :=
  (List.finRange m).any fun a => decide (0 < s.debt a)

/-- Only the fixed owner can receive an off-program sweep. The ledger pins
the recovery slot. Expiry never cancels an unpaid claim. -/
@[expose] def recoverAccount (H : Compress) (now recoveryAfterSlot : Nat)
    (s : Account m) (signers : List Hash256) : Option (Account m × (Fin m → Nat)) :=
  if accountOk H s = true ∧ s.hasDebt = false ∧ recoveryAfterSlot ≤ now ∧
      s.vault.custody.valid = true ∧ s.vault.custody.ownerKey ∈ signers ∧
      s.vault.custody.peerOrRecoveryKey ∈ signers then
    some (refresh H {s with cash := fun _ => 0, collateral := fun _ => 0},
      fun a => s.cash a + s.collateral a)
  else none

theorem p13_parties_recover_without_program (H : Compress) (s : Account m)
    (now recoveryAfterSlot : Nat) (valid : s.vault.custody.valid = true)
    (bound : accountOk H s = true) (free : s.hasDebt = false) (due : recoveryAfterSlot ≤ now) :
    let keys := [s.vault.custody.ownerKey, s.vault.custody.peerOrRecoveryKey]
    s.vault.custody.programPda ∉ keys ∧
    recoverAccount H now recoveryAfterSlot s keys =
      some (refresh H {s with cash := fun _ => 0, collateral := fun _ => 0},
        fun a => s.cash a + s.collateral a) := by
  refine ⟨(parties_quorum s.vault valid).1, ?_⟩
  unfold recoverAccount
  exact ite_eq_left ⟨bound,free,due,valid,List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem recovery_blocked (H : Compress) (s : Account m) (now slot : Nat)
    (keys : List Hash256) (blocked : s.hasDebt = true ∨ now < slot) :
    recoverAccount H now slot s keys = none := by
  unfold recoverAccount
  apply ite_eq_right
  intro h
  exact blocked.elim (fun debt => Bool.noConfusion (debt.symm.trans h.2.1))
    (Nat.not_lt_of_ge h.2.2.1)

end Accounts

/-! ## Exact signed multi-asset balance

The first m columns carry one constant coefficient per asset, the rest carry
short blinding polynomials. Commitments exist only while checking the batch.
The binding reduction is conditional on a supplied accepted opening. It makes
no random-oracle queries and assumes neither injectivity nor an honest matrix. -/

abbrev BdlopLeg (m n d : Nat) := (Fin m → Int) × (Fin n → NegacyclicElem d)

section Balance
variable {κ m n d : Nat}

@[expose] def bdlopOpening (v : Fin m → Int) (r : Fin n → NegacyclicElem d) :
    Fin (m+n) → NegacyclicElem d :=
  fun j t => Fin.addCases (motive := fun _ => Int)
    (fun a => if t.val = 0 then v a else 0) (fun k => r k t) j

theorem bdlop_open_left (v : Fin m → Int) (r : Fin n → NegacyclicElem d) (a : Fin m) (t : Fin d) :
    bdlopOpening v r (Fin.castAdd n a) t = if t.val = 0 then v a else 0 := by
  unfold bdlopOpening
  rw [Fin.addCases_left]

theorem bdlop_open_right (v : Fin m → Int) (r : Fin n → NegacyclicElem d) (j : Fin n) (t : Fin d) :
    bdlopOpening v r (Fin.natAdd m j) t = r j t := by
  unfold bdlopOpening
  rw [Fin.addCases_right]

@[expose] def bdlopValueBalanceCommit (A : ModuleSisMatrix κ (m+n) d)
    (v : Fin m → Int) (r : Fin n → NegacyclicElem d) :=
  commitSis qBdlop A (bdlopOpening v r)

@[expose] def netFlow (legs : List (BdlopLeg m n d)) (a : Fin m) : Int :=
  (legs.map fun leg => leg.1 a).sum

@[expose] def sumBlind : List (BdlopLeg m n d) → Fin n → NegacyclicElem d
  | [] => fun _ _ => 0
  | l :: ls => vecAdd l.2 (sumBlind ls)

@[expose] def sumLegCommit (A : ModuleSisMatrix κ (m+n) d)
    (legs : List (BdlopLeg m n d)) (i : Fin κ) (t : Fin d) : Int :=
  (legs.map fun l => bdlopValueBalanceCommit A l.1 l.2 i t).sum

/-- Each public packet contains a centered vector. The opening is checked
in the per-packet proof, never sent to the aggregate receiver. -/
abbrev CommittedBdlopLeg (κ d : Nat) := Fin κ → NegacyclicElem d
abbrev EphemeralCommit := CommittedBdlopLeg

@[expose] def flowCap : Nat := 2^48
@[expose] def maskCap : Nat := 2^48
@[expose] def batchCap : Nat := 2^11

/-- Arithmetic admission budget. The deployment
pins the matrix and evaluates the independent shortness assumption. -/
@[expose] def bdlopParameters (rank masks degree B k : Nat) : Bool :=
  decide (2 ≤ rank ∧ 2 ≤ masks ∧ 256 ≤ degree ∧ 0 < B ∧ B ≤ maskCap ∧
    0 < k ∧ k ≤ batchCap)

theorem bdlop_crt_room :
    2 * batchCap * max flowCap maskCap < min p61First p61Second ∧
    2 * batchCap * max flowCap maskCap < 2^61 := by decide

@[expose] def shortLeg (B : Nat) (l : BdlopLeg m n d) : Bool :=
  decide (vecInfNorm l.2 ≤ B ∧ ∀ a, (l.1 a).natAbs ≤ flowCap)

@[expose] def commitLeg (A : ModuleSisMatrix κ (m+n) d) (l : BdlopLeg m n d) :
    CommittedBdlopLeg κ d := bdlopValueBalanceCommit A l.1 l.2

/-- The scalar bounds are public. No leg amounts or per-leg masks cross
this boundary. Centering is checked separately on every transmitted limb. -/
@[expose] def aggregateEquation (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (cs : List (CommittedBdlopLeg κ d)) (delta : Fin m → Int)
    (mask : Fin n → NegacyclicElem d) : Bool :=
  decide (vecInfNorm mask ≤ cs.length * B ∧
    (∀ a, (delta a).natAbs ≤ cs.length * flowCap) ∧
    (List.finRange κ).all (fun i => (List.finRange d).all (fun t =>
      cs.all (fun c => decide (2 * (c i t).natAbs < qBdlop)) &&
      decide (centerMod qBdlop ((cs.map fun c => c i t).sum) =
        bdlopValueBalanceCommit A delta mask i t))) = true)

/-- A deployment must also verify each local opening proof against the same
matrix and commitment, as in `settleLendBatch`. -/
@[expose] def checkBdlopAggregate (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (cs : List (CommittedBdlopLeg κ d)) (delta : Fin m → Int)
    (mask : Fin n → NegacyclicElem d) : Bool :=
  bdlopParameters κ n d B cs.length && aggregateEquation A B cs delta mask

/-- Arithmetic-only witness relation for dimension-independent circuit tests. -/
@[expose] def checkBdlopOpening (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (legs : List (BdlopLeg m n d)) : Bool :=
  legs.all (shortLeg B) &&
    aggregateEquation A B (legs.map (commitLeg A)) (fun _ : Fin m => 0) (sumBlind legs)

/-- Private relation. The public verifier only needs `checkBdlopAggregate`. -/
@[expose] def checkBdlopBatch (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (legs : List (BdlopLeg m n d)) : Bool :=
  legs.all (shortLeg B) &&
    checkBdlopAggregate A B (legs.map (commitLeg A)) (fun _ : Fin m => 0) (sumBlind legs)

theorem checkBdlopBatch.short (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (legs : List (BdlopLeg m n d)) (ok : checkBdlopBatch A B legs = true) :
    ∀ l ∈ legs, shortLeg B l = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1

theorem qBdlop_room : 2^121 < qBdlop ∧ 2 * (batchCap * flowCap) < qBdlop := by decide

private theorem raw_add {w : Nat} (A : ModuleSisMatrix κ w d)
    (u v : Fin w → NegacyclicElem d) (i : Fin κ) (t : Fin d) :
    rawSis A (vecAdd u v) i t = rawSis A u i t + rawSis A v i t := by
  have h : vecSub (vecAdd u v) v = u := funext fun j => funext fun k => Int.add_sub_cancel _ _
  exact Int.sub_eq_iff_eq_add.mp ((rawSis_vecSub A _ v i t).symm.trans
    (congrArg (fun z => rawSis A z i t) h))

private theorem opening_cons (l : BdlopLeg m n d) (ls : List (BdlopLeg m n d)) :
    bdlopOpening (netFlow (l::ls)) (sumBlind (l::ls)) =
      vecAdd (bdlopOpening l.1 l.2) (bdlopOpening (netFlow ls) (sumBlind ls)) := by
  funext j t
  induction j using Fin.addCases with
  | left a =>
    simp only [vecAdd, negacyclicAdd, bdlop_open_left, netFlow,
      List.map_cons, List.sum_cons]
    split <;> rfl
  | right j =>
    simp only [vecAdd, negacyclicAdd, bdlop_open_right, sumBlind]

theorem bdlop_linear_batch (A : ModuleSisMatrix κ (m+n) d)
    (legs : List (BdlopLeg m n d)) (i : Fin κ) (t : Fin d) :
    (qBdlop : Int) ∣ rawSis A (bdlopOpening (netFlow legs) (sumBlind legs)) i t -
      sumLegCommit A legs i t := by
  induction legs with
  | nil =>
    let z := bdlopOpening (netFlow ([] : List (BdlopLeg m n d))) (sumBlind ([] : List (BdlopLeg m n d)))
    have zz : vecSub z z = z := by
      funext j k
      change z j k - z j k = z j k
      rw [Int.sub_self]
      induction j using Fin.addCases with
      | left a => simp [z, bdlop_open_left, netFlow]
      | right a => simp only [z, bdlop_open_right]; rfl
    have hz := rawSis_vecSub A z z i t
    rw [zz, Int.sub_self] at hz
    change (qBdlop : Int) ∣ rawSis A z i t - 0
    rw [hz, Int.sub_self]
    exact Int.dvd_zero _
  | cons l ls ih =>
    have hh := centerMod_dvd_diff qBdlop (rawSis A (bdlopOpening l.1 l.2) i t)
    rw [opening_cons, raw_add]
    unfold sumLegCommit bdlopValueBalanceCommit commitSis at *
    simp only [List.map_cons, List.sum_cons]
    have add := Int.dvd_add hh ih
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm
      (-(centerMod _ _)), ← Int.add_assoc, ← Int.neg_add] at add
    exact add

theorem bdlop_batch_bound (legs : List (BdlopLeg m n d))
    (h : ∀ l ∈ legs, ∀ a, (l.1 a).natAbs ≤ flowCap) (a : Fin m) :
    (netFlow legs a).natAbs ≤ legs.length * flowCap := by
  induction legs with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le (l.1 a) (netFlow ls a))
      (Nat.add_le_add (h l List.mem_cons_self a)
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The randomness cancels exactly, even if the aggregate of the short masks
is itself large. There is no challenge multiplier or loss from rewinding. -/
theorem bdlop_batch_conservation_or_msis_collision
    (A : ModuleSisMatrix κ (m+n) d) (B : Nat) (legs : List (BdlopLeg m n d))
    (ok : checkBdlopBatch A B legs = true) :
    (∀ a, netFlow legs a = 0) ∨
    (let diff := vecSub (bdlopOpening (netFlow legs) (sumBlind legs))
      (bdlopOpening (fun _ : Fin m => 0) (sumBlind legs))
     IsModuleSisKernelSol qBdlop A (legs.length * flowCap) diff ∧
     2 * vecInfNorm diff < qBdlop) := by
  obtain ⟨short, agg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨params, eq⟩ := Bool.and_eq_true_iff.mp agg
  rw [List.length_map] at params
  obtain ⟨rank, _, degree, _, _, _, count⟩ := of_decide_eq_true params
  have dim : 0 < d := Nat.lt_of_lt_of_le (by decide) degree
  have checked := (of_decide_eq_true eq).2.2
  if zero : ∀ a, netFlow legs a = 0 then exact Or.inl zero
  else
    right
    let diff := vecSub (bdlopOpening (netFlow legs) (sumBlind legs))
      (bdlopOpening (fun _ : Fin m => 0) (sumBlind legs))
    have bound := bdlop_batch_bound legs (fun l hl =>
      (of_decide_eq_true (List.all_eq_true.mp short l hl)).2)
    have norm : vecInfNorm diff ≤ legs.length * flowCap := by
      rw [vecInfNorm, finMaxNat_le_iff]
      intro j
      rw [Aurora.Proof.LatticeBackends.infNorm, finMaxNat_le_iff]
      intro t
      induction j using Fin.addCases with
      | left a =>
        simp only [diff, vecSub, negacyclicSub, bdlop_open_left,
          ite_self, Int.sub_zero]
        split
        · exact bound a
        · exact Nat.zero_le _
      | right a =>
        simp only [diff, vecSub, negacyclicSub, bdlop_open_right, Int.sub_self]
        exact Nat.zero_le _
    have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans norm
      (Nat.mul_le_mul_right _ count))) qBdlop_room.2
    refine ⟨⟨rank, norm, ?_, ?_⟩, small⟩
    · have ex : ∃ a, netFlow legs a ≠ 0 := by
        if e : ∃ a, netFlow legs a ≠ 0 then exact e
        else
          exact (zero fun a => Decidable.byContradiction fun ne => e ⟨a,ne⟩).elim
      obtain ⟨a, ne⟩ := ex
      refine ⟨a.castAdd n, ⟨0, dim⟩, ?_⟩
      simp only [vecSub, negacyclicSub, bdlop_open_left, ↓reduceIte, Int.sub_zero]
      intro dvd
      have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr dvd)
      have hi := Nat.le_trans (bound a) (Nat.mul_le_mul_right (flowCap) count)
      exact Nat.not_le_of_gt qBdlop_room.2
        (Nat.le_trans lo (Nat.le_trans hi (Nat.le_mul_of_pos_left _ (by decide))))
    · intro i t
      rw [rawSis_vecSub]
      have row := List.all_eq_true.mp checked i (List.mem_finRange i)
      have cell := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp row t (List.mem_finRange t))).2
      have he := of_decide_eq_true cell
      rw [List.map_map] at he
      have h := Int.dvd_add (bdlop_linear_batch A legs i t)
        (dvd_sub_of_centerMod_eq (x := sumLegCommit A legs i t)
          (y := rawSis A (bdlopOpening (fun _ : Fin m => 0) (sumBlind legs)) i t) he)
      rw [← Int.add_sub_assoc, Int.sub_add_cancel] at h
      exact h

end Balance

/-- A nonzero pair with unequal masks and two assets. Exact commitment balance
accepts the transfer and rejects retaining only one of its legs. -/
theorem bdlop_transfer_witness :
    let A : ModuleSisMatrix 2 (2 + 1) 1 :=
      ⟨fun i j _ => if j.val = 2 then 2 else if i.val = j.val then 1 else 0⟩
    let l : BdlopLeg 2 1 1 := (fun a => if a.val = 0 then 5 else -3, fun _ _ => 1)
    let r : BdlopLeg 2 1 1 := (fun a => -l.1 a, fun _ _ => 2)
    checkBdlopOpening A 2 [l,r] = true ∧ checkBdlopOpening A 2 [l] = false ∧
    checkBdlopOpening A 1 [l,r] = false ∧ checkBdlopBatch A 2 [l,r] = false := by decide

end Aurora.Protocol.DreggFiSpine

end
