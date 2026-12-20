module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.DarkCowClearing
public import Aurora.Protocol.Custody.CutTheHash
public import Aurora.Protocol.Custody.DarkCowRing
public import Aurora.Protocol.Custody.AttributedFault

public section
namespace Aurora.Protocol.CustodyAndDreggFi

open Aurora.Core
open Aurora.Proof.MBP
open Aurora.Prelude (Hash256 MerkleStep256 verifyMerklePath256)

/-! ## 3. `DreggFi` (`Pool5JoinSplit`, Reclaim Nullifiers, `ERC-4626`, Dark CoW, `180 B` SURBs, & 1-Tx Slashing) -/

/-- `ERC-4626` virtual share offset `V = 10^6` defending against first-depositor inflation attacks. -/
@[expose] def erc4626VirtualOffset : Nat := 1000000

/-- `ERC-4626` `previewDeposit` with virtual shares `V = 10^6` and `+1` virtual asset guard. -/
@[expose] def erc4626PreviewDeposit (assets totalSupply totalAssets : Nat) : Nat :=
  (assets * (totalSupply + erc4626VirtualOffset)) / (totalAssets + 1)

/-- `ERC-4626` `previewRedeem` with matching virtual shares `V = 10^6` and `+1` virtual asset guard. -/
@[expose] def erc4626PreviewRedeem (shares totalSupply totalAssets : Nat) : Nat :=
  (shares * (totalAssets + 1)) / (totalSupply + erc4626VirtualOffset)

/-- The victim's floor costs strictly less than one share. One virtual
share already absorbs this rounding error, including zero-mint deposits. -/
private theorem redeem_bound (s a v V : Nat) (hv : 1 ≤ V) :
    s * (a + v + 1) / (s + v * (s + V) / (a + 1) + V) ≤ a := by
  let q := v * (s + V) / (a + 1)
  have h1 : s * v ≤ v * (s + V) := by
    rw [Nat.mul_comm s v]
    exact Nat.mul_le_mul_left v (by omega)
  have h2 : v * (s + V) < (a + 1) * (q + 1) :=
    Nat.lt_mul_div_succ _ (Nat.succ_pos a)
  have h3 := Nat.mul_le_mul_left (a + 1) (show q + 1 ≤ q + V by omega)
  apply Nat.le_of_lt_succ
  change s * (a + v + 1) / (s + q + V) < a + 1
  apply (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le hv (Nat.le_add_left V (s+q)) : 0 < s + q + V)).mpr
  rw [show a + v + 1 = a + 1 + v by omega, Nat.mul_add, Nat.mul_comm s (a + 1),
    Nat.add_assoc s q, Nat.mul_add (a+1) s]
  omega

theorem erc4626_virtual_offset_prevents_donation_rounding_theft
    (a₀ donation victimDeposit : Nat) (ha : 0 < a₀) :
    let s₀ := erc4626PreviewDeposit a₀ 0 0
    let sV := erc4626PreviewDeposit victimDeposit s₀ (a₀ + donation)
    let attackerRedeemed := erc4626PreviewRedeem s₀ (s₀ + sV) (a₀ + donation + victimDeposit)
    0 < s₀ ∧ attackerRedeemed ≤ a₀ + donation := by
  intro s₀ sV attackerRedeemed
  refine ⟨?_, redeem_bound s₀ (a₀ + donation) victimDeposit erc4626VirtualOffset (by decide)⟩
  simp only [s₀, erc4626PreviewDeposit, Nat.zero_add, Nat.div_one]
  exact Nat.mul_pos ha (by decide)

/-- EIP-1153 `TSTORE` transient reentrancy mutex state. -/
structure TransientLockState where
  tstoreLocked : Bool
  vaultBalance : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Execute `body` inside an EIP-1153 `TSTORE` reentrancy guard (`none` if already locked). -/
@[expose] def withTstoreMutex (st : TransientLockState)
    (body : TransientLockState → TransientLockState) : Option TransientLockState :=
  if st.tstoreLocked then
    none
  else
    let st' := body { st with tstoreLocked := true }
    some { st' with tstoreLocked := false }

/-- **`TSTORE` Reentrancy Lock (`tstore_mutex_blocks_reentrant_call`):**
Any reentrant invocation while `tstoreLocked = true` is unconditionally rejected (`none`). -/
theorem tstore_mutex_blocks_reentrant_call (st : TransientLockState)
    (body : TransientLockState → TransientLockState)
    (hLocked : st.tstoreLocked = true) :
    withTstoreMutex st body = none := by
  simp only [withTstoreMutex, hLocked, ↓reduceIte]

@[expose] def surbPacketBytes : Nat := 180
abbrev SurbPayload := BitVec 896

/-- Fixed-width wire fields. A fresh replay tag is required per hop key. -/
structure SurbHopHeader where
  hopIndex : UInt32
  surbKeyEpoch : UInt64
  routingTag : Hash256
  replayTag : UInt64
  ciphertext : SurbPayload
  polyvalMac : BitVec 128
  deriving DecidableEq, Repr

structure RelayState where
  epochSecret : Hash256
  epoch : UInt64
  seen : UInt64 → Bool

@[expose] def hashBytes (h : Hash256) : List UInt8 :=
  leBytes 8 h.w0.toNat ++ leBytes 8 h.w1.toNat ++ leBytes 8 h.w2.toNat ++ leBytes 8 h.w3.toNat

@[expose] def encodeSurbHop (h : SurbHopHeader) : List UInt8 :=
  leBytes 4 h.hopIndex.toNat ++ leBytes 8 h.surbKeyEpoch.toNat ++
    hashBytes h.routingTag ++ leBytes 8 h.replayTag.toNat ++
    leBytes 112 h.ciphertext.toNat ++ leBytes 16 h.polyvalMac.toNat

set_option exponentiation.threshold 1024 in
/-- Equal packets agree on every field, including all four routing words and the
complete 896-bit ciphertext. The proof splits at the actual wire boundaries. -/
theorem encodeSurbHop_injective {a b : SurbHopHeader}
    (h : encodeSurbHop a = encodeSurbHop b) : a = b := by
  simp only [encodeSurbHop, hashBytes, List.append_assoc] at h
  obtain ⟨i, h⟩ := leBytes_cancel h a.hopIndex.toNat_lt b.hopIndex.toNat_lt
  obtain ⟨e, h⟩ := leBytes_cancel h a.surbKeyEpoch.toNat_lt b.surbKeyEpoch.toNat_lt
  obtain ⟨p, h⟩ := leBytes_cancel h a.routingTag.w0.toNat_lt b.routingTag.w0.toNat_lt
  obtain ⟨q, h⟩ := leBytes_cancel h a.routingTag.w1.toNat_lt b.routingTag.w1.toNat_lt
  obtain ⟨r, h⟩ := leBytes_cancel h a.routingTag.w2.toNat_lt b.routingTag.w2.toNat_lt
  obtain ⟨s, h⟩ := leBytes_cancel h a.routingTag.w3.toNat_lt b.routingTag.w3.toNat_lt
  obtain ⟨t, h⟩ := leBytes_cancel h a.replayTag.toNat_lt b.replayTag.toNat_lt
  obtain ⟨c, h⟩ := leBytes_cancel h a.ciphertext.isLt b.ciphertext.isLt
  have m := (leBytes_read 16 _ a.polyvalMac.isLt).symm.trans
    ((congrArg (List.foldr (fun byte acc => UInt8.toNat byte + 256 * acc) 0) h).trans
      (leBytes_read 16 _ b.polyvalMac.isLt))
  have tag : a.routingTag = b.routingTag := by
    revert p q r s
    cases a.routingTag; cases b.routingTag
    simp only [UInt64.toNat_inj, Aurora.Prelude.Hash256.mk.injEq]
    exact fun w x y z => ⟨w, x, y, z⟩
  cases a; cases b
  rw [SurbHopHeader.mk.injEq]
  exact ⟨UInt32.toNat_inj.mp i, UInt64.toNat_inj.mp e, tag, UInt64.toNat_inj.mp t,
      BitVec.eq_of_toNat_eq c, BitVec.eq_of_toNat_eq m⟩

theorem encodeSurbHop_length (h : SurbHopHeader) : (encodeSurbHop h).length = surbPacketBytes := by
  simp only [encodeSurbHop, hashBytes, List.length_append, leBytes_length]
  rfl

theorem witnessKem_seed64_length (sh : WitnessKemShare) :
    (hashBytes sh.seed64.1 ++ hashBytes sh.seed64.2).length = 64 := by
  simp [hashBytes, leBytes]

@[expose] def surbHopDomain (hopIndex : UInt32) (epoch : UInt64) : Hash256 :=
  ⟨hopIndex.toUInt64, epoch, 0x5355524231383042, 0⟩

@[expose] def deriveSurbHopKey (H : Hash256 → Hash256 → Hash256)
    (secret : Hash256) (hopIndex : UInt32) (epoch : UInt64) : Hash256 :=
  H secret (surbHopDomain hopIndex epoch)

theorem surb_hop_keys_pairwise_disjoint (H : Hash256 → Hash256 → Hash256)
    (secret : Hash256) (i j : UInt32) (u v : UInt64) (hne : (i,u) ≠ (j,v))
    (he : deriveSurbHopKey H secret i u = deriveSurbHopKey H secret j v) :
    CollisionPairOn H (secret,surbHopDomain i u) (secret,surbHopDomain j v) := by
  refine ⟨fun h => hne ?_, he⟩
  have hd := congrArg Prod.snd h
  have hi := congrArg (fun t => Hash256.w0 t |>.toUInt32) hd
  exact Prod.ext (by simpa [surbHopDomain] using hi) (congrArg Hash256.w1 hd)

@[expose] def surbStream (H : Hash256 → Hash256 → Hash256) (k : Hash256) (nonce : UInt64) :
    SurbPayload :=
  let stream : Nat := (List.range 4).foldl (fun acc i =>
    let h := H k ⟨nonce, UInt64.ofNat i, 0, 0x53545245414D⟩
    let bits := h.w0.toNat + 2^64 * (h.w1.toNat + 2^64 * (h.w2.toNat + 2^64 * h.w3.toNat))
    acc + (bits <<< (256*i))) 0
  BitVec.ofNat 896 stream

@[expose] def encryptSurbPayload (H : Hash256 → Hash256 → Hash256)
    (k : Hash256) (nonce : UInt64) (p : SurbPayload) : SurbPayload := surbStream H k nonce ^^^ p

@[expose] def decryptSurbPayload (H : Hash256 → Hash256 → Hash256)
    (k : Hash256) (nonce : UInt64) (ct : SurbPayload) : SurbPayload := surbStream H k nonce ^^^ ct

theorem decryptSurbPayload_encryptSurbPayload_id (H : Hash256 → Hash256 → Hash256)
    (k : Hash256) (nonce : UInt64) (p : SurbPayload) :
    decryptSurbPayload H k nonce (encryptSurbPayload H k nonce p) = p :=
  by rw [decryptSurbPayload, encryptSurbPayload, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- RFC 8452 §3. Horner evaluation from the low bit divides by X
after each step, incorporating the X⁻¹²⁸ factor in dot. -/
@[expose] def polyvalDot (a b : BitVec 128) : BitVec 128 :=
  (List.range 128).foldl (fun acc i =>
    let z := if b.getLsbD i then acc ^^^ a else acc
    (z >>> 1) ^^^ (if z.getLsbD 0 then 0xe1000000000000000000000000000000 else 0)) 0

@[expose] def polyval (key : BitVec 128) (xs : List (BitVec 128)) : BitVec 128 :=
  xs.foldl (fun s x => polyvalDot (s ^^^ x) key) 0

@[expose] def polyvalRfc8452Test : Bool :=
  polyval 0x7b754bba26f8311d7642925847936225
    [0x62a2012dbb621740b6df838c66954f4f, 0x62f3c9d3205fe4bb06d02127dd4da2d1] ==
    0x7eb7e5f56c86b7e5fa1961847bb4a3f7

@[expose] def wordPair128 (lo hi : UInt64) := BitVec.ofNat 128 (lo.toNat + 2^64 * hi.toNat)

/-- Encrypt-then-MAC. Mask the polynomial with a separate, nonce-specific
pad. The fixed layout has four metadata blocks followed by seven payload blocks. -/
@[expose] def surbMac (H : Hash256 → Hash256 → Hash256) (k : Hash256)
    (h : SurbHopHeader) : BitVec 128 :=
  let keys := H k ⟨h.replayTag, 0, 0, 0x504F4C5956414C⟩
  let r := h.routingTag
  let blocks := [wordPair128 h.hopIndex.toUInt64 h.surbKeyEpoch, wordPair128 h.replayTag 0,
    wordPair128 r.w0 r.w1, wordPair128 r.w2 r.w3] ++
    (List.range 7).map (fun i => BitVec.ofNat 128 (h.ciphertext.toNat >>> (128*i)))
  polyval (wordPair128 keys.w0 keys.w1) blocks ^^^ wordPair128 keys.w2 keys.w3

/-- Reject the reserved zero tag and authenticate before accessing the replay
filter or decrypting. Only the epoch-wide spent-tag set changes. -/
@[expose] def peelSurbHop (H : Hash256 → Hash256 → Hash256)
    (relay : RelayState) (h : SurbHopHeader) : Option (SurbPayload × RelayState) :=
  let key := deriveSurbHopKey H relay.epochSecret h.hopIndex h.surbKeyEpoch
  if h.polyvalMac == 0 || h.polyvalMac != surbMac H key h then none
  else if h.surbKeyEpoch != relay.epoch || relay.seen h.replayTag then none
  else some (decryptSurbPayload H key h.replayTag h.ciphertext,
    { relay with seen := fun n => (n == h.replayTag) || relay.seen n })

/-- Reserve zero on the wire. Senders must move to a fresh nonce on failure. -/
@[expose] def sealSurbHop (H : Hash256 → Hash256 → Hash256) (key : Hash256)
    (idx : UInt32) (epoch : UInt64) (route : Hash256) (nonce : UInt64) (p : SurbPayload) :
    Option SurbHopHeader :=
  let h : SurbHopHeader := ⟨idx,epoch,route,nonce,encryptSurbPayload H key nonce p,0⟩
  let tag := surbMac H key h
  if tag == 0 then none else some { h with polyvalMac := tag }

theorem peelSurbHop_sealed (H : Hash256 → Hash256 → Hash256) (r : RelayState)
    (i : UInt32) (route : Hash256) (nonce : UInt64) (p : SurbPayload) (h : SurbHopHeader)
    (fresh : r.seen nonce = false)
    (sealedOk : sealSurbHop H (deriveSurbHopKey H r.epochSecret i r.epoch) i r.epoch route nonce p =
      some h) :
    peelSurbHop H r h = some (p,{r with seen := fun n => n == nonce || r.seen n}) := by
  let key := deriveSurbHopKey H r.epochSecret i r.epoch
  let base : SurbHopHeader := ⟨i,r.epoch,route,nonce,encryptSurbPayload H key nonce p,0⟩
  let tag := surbMac H key base
  change (if tag == 0 then none else some { base with polyvalMac := tag }) = some h at sealedOk
  split at sealedOk
  · cases sealedOk
  · rename_i hn
    cases sealedOk
    change (if tag == 0 || tag != tag then none
      else if r.epoch != r.epoch || r.seen nonce then none
      else some (decryptSurbPayload H key nonce (encryptSurbPayload H key nonce p),
        { r with seen := fun n => n == nonce || r.seen n })) = _
    simp only [bne_self_eq_false, Bool.or_false, hn, ↓reduceIte, fresh, Bool.false_eq_true,
      decryptSurbPayload_encryptSurbPayload_id]

theorem peelSurbHop_zero_mac_rejected (H : Hash256 → Hash256 → Hash256)
    (r : RelayState) (h : SurbHopHeader) :
    peelSurbHop H r { h with polyvalMac := 0 } = none := by simp [peelSurbHop]

theorem peelSurbHop_replay_rejected (H : Hash256 → Hash256 → Hash256)
    (r r' : RelayState) (h : SurbHopHeader) (p : SurbPayload)
    (ok : peelSurbHop H r h = some (p,r')) :
    h.polyvalMac = surbMac H (deriveSurbHopKey H r.epochSecret h.hopIndex h.surbKeyEpoch) h ∧
    peelSurbHop H r' h = none := by
  simp only [peelSurbHop] at ok
  split at ok
  · cases ok
  · rename_i hm
    split at ok
    · cases ok
    · cases ok
      simp at hm
      exact ⟨hm.2, by simp [peelSurbHop]⟩

/-- Reconstructing the same wire packet cannot bypass the updated replay filter. -/
theorem peelSurbHop_wire_replay_rejected (H : Hash256 → Hash256 → Hash256)
    (r r' : RelayState) (sent received : SurbHopHeader) (p : SurbPayload)
    (ok : peelSurbHop H r sent = some (p,r'))
    (same : encodeSurbHop received = encodeSurbHop sent) :
    peelSurbHop H r' received = none := by
  rw [encodeSurbHop_injective same]
  exact (peelSurbHop_replay_rejected H r r' sent p ok).2

/-! ## Closed protocol regressions

The projection and constant compressors below are local fixtures for testing
the verifier's control flow and the precise inputs returned by the collision
lemmas. No cryptographic assumption is made about these fixtures. -/

theorem pointed_calls_witness :
    let z : Hash256 := ⟨0,0,0,0⟩
    let H := fun (_ _ : Hash256) => z
    let pair := tweakCollisionPair H z (jortsTweakWord 0 1 0) (jortsTweakWord 0 2 0) z z
    CollisionPairOn H pair.1 pair.2 ∧
    CollisionPairOn H (z,surbHopDomain 0 7) (z,surbHopDomain 1 7) := by
  intro z H pair
  exact ⟨jortsKeccak_tweak_domain_disjoint H z z z 0 1 0 0 2 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
    surb_hop_keys_pairwise_disjoint H z 0 1 7 7 (by decide) rfl⟩

theorem claim_and_seed_witness :
    let H := fun (_ y : Hash256) => y
    let z : Hash256 := ⟨0,0,0,0⟩
    let x : Hash256 := ⟨1,0,0,0⟩
    let n : PendingNote := ⟨0,x,z,x⟩
    let l : NullifierLedger := ⟨z,fun _ => false,604799,fun _ => some n,1⟩
    slashBadKemShare H z ⟨1,(z,x),x,true⟩ = false ∧
    spendNoteWithPath H l z (.recipientClaim z) = none ∧
    spendNoteWithPath H l z (.senderReclaim z) = none := by
  intro H z x n l
  exact ⟨slashBadKemShare_never_slashes_honest H z ⟨1,(z,x),x,true⟩ rfl rfl,
    noteClaim_missing_key_or_early_rejected H l z z z n rfl
      (fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1)) (by decide)⟩

set_option maxRecDepth 4096 in
theorem surb_fresh_replay_witness :
    let z : Hash256 := ⟨0,0,0,0⟩
    let H := fun (_ _ : Hash256) => (⟨0,0,1,0⟩ : Hash256)
    let r : RelayState := ⟨z,7,fun _ => false⟩
    let key := deriveSurbHopKey H z 0 7
    let h : SurbHopHeader := ⟨0,7,z,9,encryptSurbPayload H key 9 123,1⟩
    let r' := {r with seen := fun n => n == 9 || r.seen n}
    peelSurbHop H r h = some (123,r') ∧ peelSurbHop H r' h = none := by
  intro z H r key h r'
  have valid : sealSurbHop H key 0 7 z 9 123 = some h := by
    have htag : surbMac H key ⟨0,7,z,9,encryptSurbPayload H key 9 123,0⟩ = 1 := by decide +kernel
    simp only [sealSurbHop, htag]
    rfl
  have opened := peelSurbHop_sealed H r 0 z 9 123 h rfl valid
  exact ⟨opened,peelSurbHop_wire_replay_rejected H r r' h h 123 opened rfl⟩

end Aurora.Protocol.CustodyAndDreggFi
end
