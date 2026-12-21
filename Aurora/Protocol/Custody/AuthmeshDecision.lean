module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.AuthmeshKem
public import Aurora.Protocol.Custody.Passkey

/-!
# Authentication of capability invocations

The relying party supplies the frame and the registered key of its actor.
The wire supplies the narrowed grant, nonce and evidence. The choice of
evidence cannot switch the registered method. All methods authenticate
the same invocation under separate domains.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes hash256ToBytes)

inductive AuthmeshKey where
  | kem (profile : AuthmeshProfile) (directory : AuthmeshDirectory)
  | passkey (statement : Passkey.Statement)
  | jorts (profile : JortsProfile) (seed root : ByteArray)

inductive AuthmeshEvidence where
  | shares (ss : List AuthmeshShare)
  | assertion (a : Passkey.Assertion)
  | signature (sig : ByteArray)

def authmeshChallenge (f : AuthmeshFrame) (c : AuthmeshCall) : List UInt8 :=
  (hash256ToBytes (authmeshMessage f c 2)).toList

/-- The Jorts counter is the one-based leaf number, independent of the
signature's grinding counter. Include the 245-byte transaction envelope. -/
def authmeshCheck (f : AuthmeshFrame) (c : AuthmeshCall) :
    AuthmeshKey → AuthmeshEvidence → Bool
  | .kem p d, .shares ss => verifyAuthmeshShares d p (p.gate f c) ss
  | .passkey st, .assertion a =>
    st.challenge == authmeshChallenge f c &&
    decide (st.storedSignCount.toNat < Passkey.signCount a.authData) &&
    Passkey.verifies st a
  | .jorts p seed root, .signature sig =>
    decide (245 + sig.size < 1232) &&
    decide (c.nonce.toNat = (jortsWireLeaf p sig).toNat + 1) &&
    verifyJortsKeccakWire p seed root (authmeshMessage f c 3) sig
  | _, _ => false

def verifyAuthmeshDecision (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) : Bool :=
  authmeshAllows f c && authmeshCheck f c k e

def AuthmeshVerified (f : AuthmeshFrame) (c : AuthmeshCall) :
    AuthmeshKey → AuthmeshEvidence → Prop
  | .kem p d, .shares ss => AuthmeshQuorum d p (p.gate f c) ss
  | .passkey st, .assertion a =>
    st.challenge = authmeshChallenge f c ∧
    st.storedSignCount.toNat < Passkey.signCount a.authData ∧
    Passkey.Verified st a
  | .jorts p seed root, .signature sig =>
    (p = ev80_1tx ∨ p = cat1_1tx) ∧ sig.size = p.wireBytes ∧
    245 + sig.size < 1232 ∧ c.nonce.toNat = (jortsWireLeaf p sig).toNat + 1 ∧
    verifyJortsKeccakWire p seed root (authmeshMessage f c 3) sig = true
  | _, _ => False

theorem verifyAuthmeshDecision_sound (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) (ok : verifyAuthmeshDecision f c k e = true) :
    AuthmeshAuthorized f c ∧ AuthmeshVerified f c k e := by
  obtain ⟨allow, check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨authmeshAllows_sound _ _ allow, ?_⟩
  cases k <;> cases e <;> simp only [authmeshCheck, AuthmeshVerified, Bool.and_eq_true,
    Bool.false_eq_true, beq_iff_eq, decide_eq_true_eq] at check ⊢
  case kem.shares => exact verifyAuthmeshShares_sound _ _ _ _ check
  case passkey.assertion =>
    exact ⟨check.1.1, check.1.2, Passkey.verifies_sound _ _ check.2⟩
  case jorts.signature p seed root sig =>
    have size := (jorts_wire_accepted _ _ _ _ _ check.2).1
    refine ⟨?_, size, check.1.1, check.1.2, check.2⟩
    have mtu := check.1.1
    rw [size] at mtu
    cases p <;> first | exact .inl rfl | exact .inr rfl | exact absurd mtu (by decide)
  all_goals contradiction

/-- Completeness uses the independent object/operation inclusion predicates,
the registered seat witnesses and the assertion relation. -/
theorem verifyAuthmeshDecision_iff (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) :
    verifyAuthmeshDecision f c k e = true ↔ AuthmeshAuthorized f c ∧ AuthmeshVerified f c k e := by
  refine ⟨verifyAuthmeshDecision_sound _ _ _ _, ?_⟩
  rintro ⟨permit, verified⟩
  refine Bool.and_eq_true_iff.mpr ⟨(authmeshAllows_iff _ _).mpr permit, ?_⟩
  cases k <;> cases e <;> simp only [authmeshCheck, AuthmeshVerified, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, and_assoc] at verified ⊢
  case kem.shares => exact (verifyAuthmeshShares_iff _ _ _ _).mpr verified
  case passkey.assertion =>
    exact ⟨verified.1, verified.2.1, (Passkey.verifies_iff _ _).mpr verified.2.2⟩
  case jorts.signature => exact verified.2.2
  all_goals contradiction

/-- The operation would also pass under the registered parent itself.
This includes holder, coverage, meter containment and liveness checks. -/
theorem authmesh_parent_admits (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) (ok : verifyAuthmeshDecision f c k e = true) :
    authmeshAllows f {c with child := f.parent} = true := by
  have a := (verifyAuthmeshDecision_sound _ _ _ _ ok).1
  exact (authmeshAllows_iff _ _).mpr
    ⟨a.principal,a.principal,rfl,fun _ h => h,a.parentTarget,a.parentTarget,fun _ h => h,
     a.inRange,a.parentPermits,a.parentPermits,a.bounded,UInt64.le_refl _,Nat.le_refl _,
     UInt64.le_trans a.live a.expiry,UInt64.le_refl _,a.advance⟩

/-- Commit the replay marker with the authorization. A new invocation needs
a fresh challenge and, for a passkey, the updated authenticator counter. -/
def consumeAuthmesh (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) : Option (AuthmeshFrame × AuthmeshKey) :=
  if verifyAuthmeshDecision f c k e then
    let next := match k, e with
      | .passkey st, .assertion a =>
        AuthmeshKey.passkey { st with storedSignCount := UInt32.ofNat (Passkey.signCount a.authData) }
      | _, _ => k
    some ({ f with last := c.nonce }, next)
  else none

theorem authmesh_replay_rejected (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) (old : c.nonce ≤ f.last) :
    verifyAuthmeshDecision f c k e = false := by
  cases h : verifyAuthmeshDecision f c k e with
  | false => rfl
  | true =>
    exact absurd (verifyAuthmeshDecision_sound _ _ _ _ h).1.advance
      (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp old) ∘ UInt64.lt_iff_toNat_lt.mp)

theorem consumeAuthmesh_sound (f g : AuthmeshFrame) (c : AuthmeshCall)
    (k next : AuthmeshKey) (e : AuthmeshEvidence)
    (h : consumeAuthmesh f c k e = some (g,next)) :
    AuthmeshAuthorized f c ∧ AuthmeshVerified f c k e ∧
    g.last = c.nonce ∧ f.last < g.last ∧
    ∀ other, verifyAuthmeshDecision g c next other = false := by
  unfold consumeAuthmesh at h
  split at h
  · rename_i ok
    obtain ⟨auth, verified⟩ := verifyAuthmeshDecision_sound _ _ _ _ ok
    cases h
    exact ⟨auth, verified, rfl, auth.advance, fun _ =>
      authmesh_replay_rejected _ _ _ _ (UInt64.le_refl _)⟩
  · cases h

theorem authmesh_scope_escalation_rejected (f : AuthmeshFrame) (c : AuthmeshCall)
    (k : AuthmeshKey) (e : AuthmeshEvidence) (t : AuthmeshObject)
    (child : c.child.scope.covers t = true) (outside : f.parent.scope.covers t = false) :
    verifyAuthmeshDecision f c k e = false := by
  cases h : verifyAuthmeshDecision f c k e with
  | false => rfl
  | true =>
    have ha := (verifyAuthmeshDecision_sound _ _ _ _ h).1.scope t child
    rw [outside] at ha
    cases ha

theorem authmesh_origin_replay_rejected (f g : AuthmeshFrame) (c b : AuthmeshCall)
    (st other : Passkey.Statement) (a : Passkey.Assertion)
    (ok : verifyAuthmeshDecision f c (.passkey st) (.assertion a) = true)
    (different : st.originCps.flatMap Passkey.Json.utf16 ≠
      other.originCps.flatMap Passkey.Json.utf16) :
    verifyAuthmeshDecision g b (.passkey other) (.assertion a) = false := by
  have hv : Passkey.Verified st a := (verifyAuthmeshDecision_sound _ _ _ _ ok).2.2.2
  have no := Passkey.origin_replay_rejected st other a ((Passkey.verifies_iff _ _).mpr hv) different
  simp only [verifyAuthmeshDecision, authmeshCheck, no, Bool.and_false]

theorem authmesh_cross_origin_rejected (f : AuthmeshFrame) (c : AuthmeshCall)
    (st : Passkey.Statement) (a : Passkey.Assertion) (ms : List (List Nat × Passkey.Json.Value))
    (parse : Passkey.Json.parse a.clientDataJSON = some (.obj ms))
    (cross : Passkey.Json.uniqueBool ms (Passkey.Json.key "crossOrigin") true = true) :
    verifyAuthmeshDecision f c (.passkey st) (.assertion a) = false := by
  simp only [verifyAuthmeshDecision, authmeshCheck,
    Passkey.cross_origin_rejected st a ms parse cross, Bool.and_false]

theorem authmesh_bad_share_rejected (f : AuthmeshFrame) (c : AuthmeshCall)
    (p : AuthmeshProfile) (d : AuthmeshDirectory) (ss : List AuthmeshShare)
    (s : AuthmeshShare) (member : s ∈ ss)
    (bad : s.witness.wfProofOk = false ∨
      s.witness.shareDigest ≠ deriveExpectedKemShare defaultCompress256 (p.gate f c)
        s.witness.partyId s.witness.seed64) :
    verifyAuthmeshDecision f c (.kem p d) (.shares ss) = false := by
  cases h : verifyAuthmeshDecision f c (.kem p d) (.shares ss) with
  | false => rfl
  | true =>
    have q : AuthmeshQuorum d p (p.gate f c) ss := (verifyAuthmeshDecision_sound _ _ _ _ h).2
    obtain ⟨wf, digest, _⟩ := q.valid s member
    exact absurd (slashBadKemShare_catches_fault _ _ _ bad)
      (by rw [slashBadKemShare_never_slashes_honest _ _ _ wf digest]; decide)

/-- Count the narrowed grant and nonce even if the entire 245-byte base
transaction is already occupied. The holder key comes from registration. -/
def authmeshTxBytes (c : AuthmeshCall) (sig : ByteArray) : Nat :=
  245 + c.child.encode.length + (leBytes 8 c.nonce.toNat).length + sig.size

theorem authmesh_jorts_tx_bound (f : AuthmeshFrame) (c : AuthmeshCall)
    (p : JortsProfile) (seed root sig : ByteArray)
    (ok : verifyAuthmeshDecision f c (.jorts p seed root) (.signature sig) = true) :
    authmeshTxBytes c sig ≤ 1228 ∧ authmeshTxBytes c sig < 1232 := by
  have hv := (verifyAuthmeshDecision_sound _ _ _ _ ok).2
  rw [AuthmeshVerified] at hv
  obtain ⟨profile, size, _⟩ := hv
  have grant : c.child.encode.length ≤ 107 := by
    unfold AuthmeshGrant.encode
    cases c.child.scope <;>
      simp only [AuthmeshScope.encode, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_cons, List.length_nil, leBytes_length] <;> decide
  have limit : p.wireBytes ≤ 868 := by rcases profile with rfl | rfl <;> decide
  unfold authmeshTxBytes
  rw [size, leBytes_length]
  omega

theorem consumeAuthmesh_passkey (f : AuthmeshFrame) (c : AuthmeshCall)
    (st : Passkey.Statement) (a : Passkey.Assertion)
    (ok : verifyAuthmeshDecision f c (.passkey st) (.assertion a) = true) :
    ∃ next : Passkey.Statement,
      consumeAuthmesh f c (.passkey st) (.assertion a) =
        some ({f with last := c.nonce}, .passkey next) ∧
      next.storedSignCount.toNat = Passkey.signCount a.authData ∧
      st.storedSignCount.toNat < next.storedSignCount.toNat ∧
      ∀ g b, verifyAuthmeshDecision g b (.passkey next) (.assertion a) = false := by
  have advance := (verifyAuthmeshDecision_sound _ _ _ _ ok).2.2.1
  unfold consumeAuthmesh
  rw [ok]
  refine ⟨{st with storedSignCount := UInt32.ofNat (Passkey.signCount a.authData)},
    rfl, Passkey.signCount_toUInt32 _, ?_, ?_⟩
  · rw [Passkey.signCount_toUInt32]
    exact advance
  · intro g b
    simp only [verifyAuthmeshDecision, authmeshCheck, Passkey.signCount_toUInt32,
      Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and]

/-- Select the credential and replay marker together by actor. The caller
commits the returned frame and key to this same record before releasing
the operation. An absent enrollment always fails closed. -/
def invokeAuthmesh (lookup : UInt64 → Option (UInt64 × AuthmeshKey))
    (f : AuthmeshFrame) (c : AuthmeshCall) (e : AuthmeshEvidence) :
    Option (AuthmeshFrame × AuthmeshKey) := do
  let (last,k) ← lookup f.actor
  consumeAuthmesh { f with last } c k e

theorem invokeAuthmesh_sound (lookup : UInt64 → Option (UInt64 × AuthmeshKey))
    (f g : AuthmeshFrame) (c : AuthmeshCall) (e : AuthmeshEvidence) (next : AuthmeshKey)
    (h : invokeAuthmesh lookup f c e = some (g,next)) :
    ∃ last k, lookup c.child.holder = some (last,k) ∧ c.child.holder = f.actor ∧
      AuthmeshAuthorized {f with last} c ∧ AuthmeshVerified {f with last} c k e ∧
      g.last = c.nonce ∧ last < g.last ∧
      ∀ other, verifyAuthmeshDecision g c next other = false := by
  cases hl : lookup f.actor with
  | none => simp only [invokeAuthmesh, hl] at h; cases h
  | some pair =>
    obtain ⟨last,k⟩ := pair
    unfold invokeAuthmesh at h
    rw [hl] at h
    obtain ⟨auth, proof, state⟩ :=
      consumeAuthmesh_sound {f with last} g c k next e h
    have actor : c.child.holder = f.actor := auth.holder
    exact ⟨last,k,actor.symm ▸ hl,actor,auth,proof,state⟩

end Aurora.Protocol.CustodyAndSettlement
end
