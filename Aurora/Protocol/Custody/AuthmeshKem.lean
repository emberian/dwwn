module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.AuthmeshGrant
public import Aurora.Protocol.Custody.MlKem

/-!
# Directory-backed Authmesh share authentication

A verifier holds the registered directory for this principal, a fresh mask per lookup,
and private encapsulation randomness per challenge and seat. Only ciphertexts go out.
Each directory row pins a verified seat's public key and its attributed seed commitment.
This checks key confirmation for the four onboarding policies. It does not implement
threshold decryption, Cuckoo encryption or the enrollment proof of shortness.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes hash256ToBytes)

open Aurora.Prelude (MerkleStep256 verifyMerklePath256)

structure AuthmeshDirectory where
  size : Nat
  db : Fin size → BitVec 256
  pad : Fin size → Fin size → Bool
  coins : Fin size → Hash256
  treeRoot : Hash256

structure AuthmeshShare where
  witness : WitnessKemShare
  ek : List UInt8
  ciphertext : List UInt8
  response : Hash256
  path : List MerkleStep256 := []

namespace AuthmeshDirectory

def lookup (d : AuthmeshDirectory) (i : Fin d.size) : BitVec 256 :=
  let q := epochPirGenQueries i (d.pad i)
  epochPirClientDecode (epochPirServerAnswer d.db q.1) (epochPirServerAnswer d.db q.2)

theorem lookup_eq (d : AuthmeshDirectory) (i : Fin d.size) : d.lookup i = d.db i :=
  epochPir_decode_target d.db i (d.pad i)

end AuthmeshDirectory

namespace AuthmeshProfile

/-- Include profile parameters without truncating natural numbers. -/
def label : AuthmeshProfile → String
  | .stealthKem => "stealth"
  | .multiRecipientKem n => s!"multi/{n}"
  | .thresholdWitnessKem t n => s!"threshold/{t}/{n}"
  | .cuckooRbe depth => s!"cuckoo/{depth}"

def gate (p : AuthmeshProfile) (f : AuthmeshFrame) (c : AuthmeshCall) : Hash256 :=
  defaultCompress256 (keccak256Bytes p.label.toUTF8) (authmeshMessage f c 1)

/-- The directory is the enrolled set for this actor, indexed by seat.
Multi-recipient approval requires the entire group. -/
def quorum (size count : Nat) : AuthmeshProfile → Prop
  | .stealthKem => size = 1 ∧ count = 1
  | .multiRecipientKem n => 0 < n ∧ size = n ∧ count = n
  | .thresholdWitnessKem t n => 0 < t ∧ size = n ∧ t ≤ count ∧ count ≤ n
  | .cuckooRbe depth => 0 < depth ∧ size ≤ 2 ^ depth ∧ count = 1

instance (size count : Nat) (p : AuthmeshProfile) : Decidable (p.quorum size count) := by
  cases p <;> unfold quorum <;> infer_instance

end AuthmeshProfile

namespace AuthmeshShare

def pin (s : AuthmeshShare) : Hash256 :=
  defaultCompress256 (keccak256Bytes s.ek.toByteArray)
    (defaultCompress256 s.witness.seed64.1 s.witness.seed64.2)

def row (s : AuthmeshShare) : BitVec 256 :=
  let h := s.pin
  h.w3.toBitVec ++ h.w2.toBitVec ++ h.w1.toBitVec ++ h.w0.toBitVec

def registered (d : AuthmeshDirectory) (p : AuthmeshProfile) (i : Fin d.size)
    (s : AuthmeshShare) : Bool :=
  match p with
  | .cuckooRbe depth =>
    s.path.length == depth && indexedPathOk i.val s.path &&
      verifyMerklePath256 defaultCompress256 s.pin d.treeRoot s.path
  | _ => s.path.isEmpty && d.lookup i == s.row

def confirm (key : List UInt8) (gate digest : Hash256) : Hash256 :=
  keccak256Bytes (key.toByteArray ++ hash256ToBytes gate ++ hash256ToBytes digest)

/-- An application sends the second component to the registered participant.
The verifier keeps the first component secret. -/
def encapsulate (d : AuthmeshDirectory) (i : Fin d.size) (s : AuthmeshShare) :=
  MlKem.encaps1024 s.ek (hash256ToBytes (d.coins i)).toList

def check (d : AuthmeshDirectory) (p : AuthmeshProfile) (gate : Hash256)
    (s : AuthmeshShare) : Bool :=
  if h : s.witness.partyId.toNat < d.size then
    let i : Fin d.size := ⟨s.witness.partyId.toNat, h⟩
    !slashBadKemShare defaultCompress256 gate s.witness &&
    s.registered d p i &&
    match s.encapsulate d i with
    | none => false
    | some (key, ct) => ct == s.ciphertext &&
        s.response == confirm key gate s.witness.shareDigest
  else false

def Enrolled (d : AuthmeshDirectory) (p : AuthmeshProfile) (i : Fin d.size)
    (s : AuthmeshShare) : Prop :=
  match p with
  | .cuckooRbe depth =>
    s.path.length = depth ∧ indexedPathOk i.val s.path = true ∧
      verifyMerklePath256 defaultCompress256 s.pin d.treeRoot s.path = true
  | _ => s.path = [] ∧ d.db i = s.row

private theorem registered_sound (d : AuthmeshDirectory) (p : AuthmeshProfile)
    (i : Fin d.size) (s : AuthmeshShare) (h : s.registered d p i = true) :
    s.Enrolled d p i := by
  cases p <;> simpa only [registered, Enrolled, AuthmeshDirectory.lookup_eq,
    Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] using h

def Valid (d : AuthmeshDirectory) (p : AuthmeshProfile) (gate : Hash256)
    (s : AuthmeshShare) : Prop :=
  s.witness.wfProofOk = true ∧
  s.witness.shareDigest = deriveExpectedKemShare defaultCompress256 gate
    s.witness.partyId s.witness.seed64 ∧
  ∃ (i : Fin d.size) (key : List UInt8), i.val = s.witness.partyId.toNat ∧
    s.Enrolled d p i ∧ MlKem.Canonical s.ek ∧ s.ek.length = 1568 ∧
    key.length = 32 ∧ s.ciphertext.length = 1568 ∧
    s.encapsulate d i = some (key,s.ciphertext) ∧
    s.response = confirm key gate s.witness.shareDigest

theorem check_sound (d : AuthmeshDirectory) (p : AuthmeshProfile) (gate : Hash256)
    (s : AuthmeshShare) (h : s.check d p gate = true) : s.Valid d p gate := by
  unfold check at h
  split at h
  · rename_i hi
    let i : Fin d.size := ⟨s.witness.partyId.toNat, hi⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨honest, reg⟩, ok⟩ := h
    simp only [slashBadKemShare, Bool.or_eq_false_iff, Bool.not_eq_false',
      bne_eq_false_iff_eq] at honest
    cases he : s.encapsulate d i with
    | none => rw [he] at ok; cases ok
    | some pair =>
      obtain ⟨key,ct⟩ := pair
      rw [he] at ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨rfl, response⟩ := ok
      obtain ⟨len, _, klen, clen, canon⟩ := MlKem.encaps1024_sound he
      exact ⟨honest.1, honest.2, i, key, rfl, registered_sound _ _ _ _ reg,
        canon, len, klen, clen, he, response⟩
  · cases h

/-- The verifier also accepts every valid share. In particular a guard
that rejected all seats would violate this equivalence. -/
theorem check_iff (d : AuthmeshDirectory) (p : AuthmeshProfile) (gate : Hash256)
    (s : AuthmeshShare) : s.check d p gate = true ↔ s.Valid d p gate := by
  refine ⟨check_sound _ _ _ _, ?_⟩
  rintro ⟨wf, digest, i, key, seat, enrolled, _, _, _, _, enc, response⟩
  have reg : s.registered d p i = true := by
    cases p <;> simpa only [registered, Enrolled, AuthmeshDirectory.lookup_eq,
      Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] using enrolled
  have hi : s.witness.partyId.toNat < d.size := seat ▸ i.isLt
  have index : (⟨s.witness.partyId.toNat, hi⟩ : Fin d.size) = i := Fin.ext seat.symm
  unfold check
  rw [dite_eq_left hi]
  dsimp only
  rw [index, reg, enc, slashBadKemShare_never_slashes_honest _ _ _ wf digest]
  simp only [response, beq_self_eq_true, Bool.not_false, Bool.true_and]

end AuthmeshShare

def verifyAuthmeshShares (d : AuthmeshDirectory) (p : AuthmeshProfile)
    (gate : Hash256) (ss : List AuthmeshShare) : Bool :=
  decide (p.quorum d.size ss.length) &&
  decide (ss.map (fun s => s.witness.partyId)).Nodup &&
  ss.all (AuthmeshShare.check d p gate)

structure AuthmeshQuorum (d : AuthmeshDirectory) (p : AuthmeshProfile) (gate : Hash256)
    (ss : List AuthmeshShare) : Prop where
  count : p.quorum d.size ss.length
  distinct : (ss.map (fun s => s.witness.partyId)).Nodup
  valid : ∀ s ∈ ss, s.Valid d p gate

theorem verifyAuthmeshShares_sound (d : AuthmeshDirectory) (p : AuthmeshProfile)
    (gate : Hash256) (ss : List AuthmeshShare) (h : verifyAuthmeshShares d p gate ss = true) :
    AuthmeshQuorum d p gate ss := by
  simp only [verifyAuthmeshShares, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun s hs => AuthmeshShare.check_sound _ _ _ _ (h.2 s hs)⟩

theorem verifyAuthmeshShares_iff (d : AuthmeshDirectory) (p : AuthmeshProfile)
    (gate : Hash256) (ss : List AuthmeshShare) :
    verifyAuthmeshShares d p gate ss = true ↔ AuthmeshQuorum d p gate ss := by
  refine ⟨verifyAuthmeshShares_sound _ _ _ _, fun h => ?_⟩
  simp only [verifyAuthmeshShares, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨h.count, h.distinct⟩, fun s hs => (AuthmeshShare.check_iff _ _ _ _).mpr (h.valid s hs)⟩

end Aurora.Protocol.CustodyAndSettlement
end
