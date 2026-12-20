module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCustodyPolicy
public import Aurora.Target.AgaveBonsaiProof

/-! The Token-2022 multisig, its saved counterpart in Bonsai state, and
the account roles actually emitted by the transfer adapter. Admission
means control reaches the verifier dispatch. The proof does not assume
that any account passed a key check or that a token transfer succeeds. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Custody
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open VaultAbi AgaveCursor Bonsai
open Aurora.Protocol.DreggFiSpine

variable {b s : ByteArray} {a : Nat → Nat} {state ix : Nat} {x y : UInt64}
  {r : Regs} {tail : Code} {out : UInt64 × ByteArray}

/-- The CPI signer set is recovered from the actual ordered metadata rows. -/
@[expose] def signedKeys (b : ByteArray) (a : Nat → Nat) : List Hash256 :=
  TokenCpi.transferRoles.filterMap fun (i, flags) =>
    if flags &&& 256 == 256 then some (read32 b (a i+8)) else none

theorem signedKeys_eq (b : ByteArray) (a : Nat → Nat) :
    signedKeys b a = [read32 b (a 2+8), read32 b (a 1+8)] := rfl

/-- Passwap P12 and P13, specialized to the keys in the transaction.
The multisig threshold, supplied program account, SPL header, token owners
and party membership are consequences of the policy and the stored keys.
Recovery additionally checks the opening, outstanding debt and the deadline. -/
theorem custody_policy (policy : TokenPolicy b a) (pins : Pinned b a) :
    let v := opening b (a 0+88)
    let c := v.custody
    let parties := [c.ownerKey, c.peerOrRecoveryKey]
    read32 b (a 7+8) = tokenId ∧ read32 b (a 6+40) = tokenId ∧
    loadLE64 b (a 6+80) 8 = 355 ∧ loadLE64 b (a 6+88) 1 = 2 ∧
    loadLE64 b (a 6+89) 1 = 3 ∧ loadLE64 b (a 6+90) 1 = 1 ∧
    read32 b (a 6+91) = c.programPda ∧ read32 b (a 6+123) = c.ownerKey ∧
    read32 b (a 6+155) = c.peerOrRecoveryKey ∧
    read32 b (a 3+120) = read32 b (a 0+88+368) ∧
    read32 b (a 5+120) = c.peerOrRecoveryKey ∧
    c.valid = true ∧ signedKeys b a = [c.programPda, c.ownerKey] ∧
    c.authorizes (signedKeys b a) = true ∧
    (∀ xs, (∀ k ∈ xs, k = c.programPda) → c.authorizes xs = false) ∧
    c.programPda ∉ parties ∧ c.authorizes parties = true ∧
    ∀ (m : Nat) (H : Aurora.Protocol.DreggFiSpine.Compress) (acct : Account m) (now slot : Nat),
      acct.vault = v → accountOk H acct = true → acct.hasDebt = false → slot ≤ now →
      recoverAccount H now slot acct parties =
        some (refresh H {acct with cash := fun _ => 0, collateral := fun _ => 0},
          fun i => acct.cash i + acct.collateral i) := by
  intro v c parties
  obtain ⟨_,id,_,_,_,_,_,_,len,program,m,n,initialized,p_o,p_r,o_r,pda,owner,source,
    _,receiver,_⟩ := policy
  obtain ⟨o,p,_,_,_,ms,peer⟩ := pins
  have s₀ : read32 b (a 6+91) = c.programPda := pda.trans p.symm
  have s₁ : read32 b (a 6+123) = c.ownerKey := owner.trans o.symm
  have s₂ : read32 b (a 6+155) = c.peerOrRecoveryKey := peer.symm
  have valid : c.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq, ← s₀, ← s₁, ← s₂]
    exact ⟨p_o,p_r,o_r⟩
  have keys : signedKeys b a = [c.programPda,c.ownerKey] := by
    rw [signedKeys_eq, ← p, ← o]
    rfl
  have allow : c.authorizes (signedKeys b a) = true := by
    rw [keys, ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    exact .inr ⟨List.mem_cons_self, .inl (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  refine ⟨id.symm, program.trans id.symm, len, m, n, initialized, s₀, s₁, s₂,
    source.symm.trans ms.symm, receiver.symm.trans s₂, valid, keys, allow, ?_,
    (parties_quorum v valid).1, (parties_quorum v valid).2, ?_⟩
  · exact p12_no_vault_moves_on_program_alone v
  · intro size H acct now slot openingEq bound free due
    have good : acct.vault.custody.valid = true := by rw [openingEq]; exact valid
    have pair : parties = [acct.vault.custody.ownerKey,acct.vault.custody.peerOrRecoveryKey] := by
      rw [openingEq]
    rw [pair]
    exact (p13_parties_recover_without_program H acct now slot good bound free due).2

private theorem signature (w : Window b s a) (hr : At state ix x y r)
    (k : ∀ u, At state ix (addr (a 1)) y u → loadLE64 b (a 1+1) 1 = 1 →
       Returns tail u b s out)
    (fail : loadLE64 b (a 1+1) 1 ≠ 1 → out = (agaveStatusMissingSignature, b)) :
    Returns (requireSignature 1 ++ tail) r b s out := by
  apply returns_mov32
  apply returns_mov32
  apply returns_alu _ .w64 .lsh 0 (.reg 2) _ rfl rfl
  refine w.record 1 (by decide) .r4 ?_ ?_
  · exact hr.frame
  have reach : Access b (fun v => v 4 = addr (a 1)) .r4 (a 1) 1 1 :=
    ⟨fun _ h => h, by decide, by have := w.room 1 (by decide); omega, w.bound⟩
  refine read .b 1 _ rfl reach rfl (by decide) ?_
  apply returns_jeq_one
  change Returns (if loadLE64 b (a 1+1) 1 == 1 then setError ++ tail
    else .exit :: (setError ++ tail)) _ _ _ _
  split <;> rename_i h
  · apply returns_alu _ .w64 .mov 0 (.imm 4) _ rfl rfl
    apply returns_alu _ .w64 .mov 2 (.imm 32) _ rfl rfl
    apply returns_alu _ .w64 .lsh 0 (.reg 2) _ rfl rfl
    exact k _ ⟨rfl,rfl,hr.right,hr.input,hr.packet,hr.data,hr.frame⟩ (beq_iff_eq.mp h)
  · rw [fail (fun e => h (beq_iff_eq.mpr e))]
    exact returns_exit

/-- On a nonzero opcode, do not re-enter the initial key installation.
The branch is checked against the actual size of the complete init body. -/
private theorem skipInit (h : At state ix x y r)
    (space : b.size < 2^32) (payload : ix + 16 ≤ b.size)
    (op : loadLE64 b (ix+8) 8 ≠ 0)
    (k : ∀ u, At state ix x y u → Returns tail u b s out) :
    Returns (dispatch .initialize firstWrite ++ tail) r b s out := by
  have acc : Access b (At state ix x y) .r7 ix 8 8 := ⟨fun _ u => u.packet, by decide,
    payload, space⟩
  have offN : (off firstWrite.length).toNat = firstWrite.length := by
    have := dispatch_fits.1
    rw [off, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have signed : (sx16 (off firstWrite.length)).toNat = firstWrite.length := by
    have := dispatch_fits.1
    rw [sx16_nonnegative _ (by omega), offN]
  rw [dispatch, List.append_assoc]
  refine readWord .r1 acc h ?_
  refine branchSkip _ .ne (.imm 0) firstWrite _ rfl signed ?_ ?_
  · exact fun _ => k _ (at_guarded.stable r h 1 (.inl rfl) _)
  · exact fun h => (h (bne_iff_ne.mpr op)).elim

@[expose] def Admitted (b : ByteArray) (a : Nat → Nat) : Prop :=
  loadLE64 b (a 1+1) 1 = 1 ∧ TokenPolicy b a ∧ loadLE64 b (a 0+88) 8 = 1 ∧ Pinned b a

/-- Every successful path to the verifier must have satisfied the raw
transaction signature check before it checked custody. -/
@[expose] def checkKeys : Code :=
  requireSignature 1 ++ tokenPolicy ++ dispatch .initialize firstWrite ++ verifyAccountState

theorem returns_checkKeys (w : Window b s a) (hr : At (a 0+88) ix x y r)
    (room : ix + 16 ≤ b.size) (op : loadLE64 b (ix+8) 8 ≠ 0)
    (k : ∀ u, At (a 0+88) ix (addr (a 6)) (addr (a 3)) u → Admitted b a →
       Returns tail u b s out)
    (sigFail : loadLE64 b (a 1+1) 1 ≠ 1 → out = (agaveStatusMissingSignature, b))
    (bad : loadLE64 b (a 1+1) 1 = 1 → ¬Admitted b a →
      out = (agaveStatusInvalidAccountData,b)) :
    Returns (checkKeys ++ tail) r b s out := by
  rw [checkKeys, List.append_assoc, List.append_assoc, List.append_assoc]
  refine signature w hr ?_ sigFail
  intro v hv sig
  refine tokenPolicy_guards w v hv _ _ ?_ (fun h => bad sig fun ok => h ok.2.1)
  intro u hu policy
  refine skipInit hu w.bound room op ?_
  intro z hz
  refine recorded_keys_guards w z hz _ _ ?_ (fun h => bad sig fun ok => h ok.2.2)
  exact fun l hl pins => k l hl ⟨sig, policy, pins⟩

/-- A valid SPL layout paired with the wrong stored keys, an absent owner
signature, or a duplicate multisig signer cannot reach any continuation. -/
theorem rejects_custody (w : Window b s a) (hr : At (a 0+88) ix x y r)
    (room : ix + 16 ≤ b.size) (op : loadLE64 b (ix+8) 8 ≠ 0)
    (refused : ¬Admitted b a) :
    Returns (checkKeys ++ tail) r b s
      (if loadLE64 b (a 1+1) 1 = 1 then agaveStatusInvalidAccountData
        else agaveStatusMissingSignature, b) :=
  returns_checkKeys w hr room op (fun _ _ ok => (refused ok).elim)
    (fun h => by rw [ite_eq_right h]) (fun h _ => by rw [ite_eq_left h])

/-- Success and failure are both executable on the complete observation
of the linked guard. The test suffix returns zero only after fallthrough. -/
theorem run_checkKeys_iff (w : Window b s a) (hr : At (a 0+88) ix x y r)
    (room : ix + 16 ≤ b.size) (op : loadLE64 b (ix+8) 8 ≠ 0)
    (t : Array UInt64) (pc cu : Nat) (fit : pc + (checkKeys ++ success).length ≤ 2^64)
    (budget : (checkKeys ++ success).length ≤ cu)
    (loaded : EncodedAt t pc (checkKeys ++ success)) :
    runVault cu (vaultState t pc cu r b s) = some (0,b) ↔ Admitted b a := by
  constructor
  · intro run
    apply Classical.byContradiction
    intro denied
    have h := rejects_custody (tail := success) w hr room op denied t pc cu fit budget loaded
    rw [run,Option.some.injEq,Prod.mk.injEq] at h
    have he := h.1
    split at he
    · exact (by decide : (0 : UInt64) ≠ agaveStatusInvalidAccountData) he
    · exact (by decide : (0 : UInt64) ≠ agaveStatusMissingSignature) he
  · intro ok
    refine returns_checkKeys (tail := success) w hr room op ?_ ?_ ?_ t pc cu fit budget loaded
    · intro u _ _
      apply returns_mov32
      exact returns_exit
    · exact fun h => (h ok.1).elim
    · exact fun _ h => (h ok).elim

end Aurora.Target.ChainPackage.Custody
end
