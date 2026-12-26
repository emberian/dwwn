module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.PuncturableTickets
public import Aurora.Protocol.Custody.CommitWithVote
public import Aurora.Protocol.Custody.AuthmeshKem
public import Aurora.Protocol.Custody.Passkey
public import Aurora.Prob.FinProb.Couplings

/-!
# Credential policy commitments and anonymous recovery

The wallet holds a 384-bit commitment. The guardian schedule, opening indices,
release evidence and threshold occur only in the private proof relation.
A proof verifier must authenticate the statement including the proposed new
credential. Statistical privacy below concerns the ideal random function view.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Digest384)
open Aurora.Exec.KeccakDuplexMerkle (keccak384Bytes)
open Aurora.Prob.FinProb

/-! ## Canonical credential policy -/

abbrev VcTag := BitVec 256

/-- Document and claim forms include their canonical cell descriptors and
numeric constraints. The coordinate and disclosure names are byte strings.
The ordered revocation entries are part of the signed policy. -/
structure StandardVcPolicy where
  profileRoot : BitVec 400
  mdl : Bool
  issuerX : BitVec 256
  issuerY : BitVec 256
  header : List UInt8
  document : List UInt8
  digests : List (List UInt8)
  keyX : List UInt8
  keyY : List UInt8
  claims : List (List UInt8)
  salt : List UInt8
  validUntil : List UInt8
  validFrom : Option (List UInt8)
  revoked : List VcTag
  scope : VcTag

namespace PolicyWire

/-- Each data byte is prefixed by one. Zero terminates a field.
No machine-sized counter limits the length of a name or list. -/
def field : List UInt8 → List UInt8
  | [] => [0]
  | b :: bs => 1 :: b :: field bs

theorem field_cancel {xs ys us vs : List UInt8}
    (h : field xs ++ us = field ys ++ vs) : xs = ys ∧ us = vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons => exact False.elim ((by decide : (0 : UInt8) ≠ 1) (List.cons.inj h).1)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ((by decide : (1 : UInt8) ≠ 0) (List.cons.inj h).1)
    | cons y ys =>
      obtain ⟨e,rem⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl,rfl⟩ := ih rem
      exact ⟨by rw [e],rfl⟩

def fields (xs : List (List UInt8)) : List UInt8 := xs.flatMap field

theorem fields_eq (xs ys : List (List UInt8)) : fields xs = fields ys ↔ xs = ys := by
  refine ⟨fun h => ?_, congrArg fields⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> cases h
    | cons y ys =>
      have e : field x ++ fields xs = field y ++ fields ys := h
      obtain ⟨rfl,rest⟩ := field_cancel e
      rw [ih _ rest]

def tag (v : VcTag) := leBytes 32 v.toNat
def name (x : BitVec 400) := leBytes 50 x.toNat
def schedule (x : BitVec 448) := leBytes 56 x.toNat

theorem read_eq {x y n : Nat} (h : leBytes n x = leBytes n y)
    (hx : x < 256^n) (hy : y < 256^n) : x = y :=
  (leBytes_cancel (congrArg (fun l => l ++ ([] : List UInt8)) h) hx hy).1

theorem tag_eq (x y : VcTag) : tag x = tag y ↔ x = y :=
  ⟨fun h => BitVec.eq_of_toNat_eq (read_eq (n := 32) h x.isLt y.isLt), congrArg tag⟩

theorem name_eq (x y : BitVec 400) : name x = name y ↔ x = y :=
  ⟨fun h => BitVec.eq_of_toNat_eq (read_eq (n := 50) h x.isLt y.isLt), congrArg name⟩

theorem schedule_eq (x y : BitVec 448) : schedule x = schedule y ↔ x = y :=
  ⟨fun h => BitVec.eq_of_toNat_eq (read_eq (n := 56) h x.isLt y.isLt), congrArg schedule⟩

theorem tags_eq (xs ys : List VcTag) : xs.map tag = ys.map tag ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [tag_eq, ih]

def optional : Option (List UInt8) → List UInt8
  | none => []
  | some bs => 1 :: bs

theorem optional_eq (x y : Option (List UInt8)) : optional x = optional y ↔ x = y := by
  cases x <;> cases y <;> simp [optional]

def format (mdl : Bool) : List UInt8 := if mdl then [1] else [0]

theorem format_eq (a b : Bool) : format a = format b ↔ a = b := by
  cases a <;> cases b <;> decide

end PolicyWire

open PolicyWire in
def encodeStandardVcPolicy (p : StandardVcPolicy) : List UInt8 :=
  fields ["Aurora/standard-vc/v1".toUTF8.toList, name p.profileRoot, format p.mdl,
    tag p.issuerX, tag p.issuerY, p.header, p.document, fields p.digests,
    p.keyX, p.keyY, fields p.claims, p.salt, p.validUntil, optional p.validFrom,
    fields (p.revoked.map tag), tag p.scope]

open PolicyWire in
theorem encodeStandardVcPolicy_injective {a b : StandardVcPolicy}
    (h : encodeStandardVcPolicy a = encodeStandardVcPolicy b) : a = b := by
  cases a
  cases b
  simp only [encodeStandardVcPolicy, fields_eq, List.cons.injEq, name_eq,
    format_eq, tag_eq, optional_eq, tags_eq, and_true, true_and] at h
  rw [StandardVcPolicy.mk.injEq]
  exact h

def StandardVcPolicy.digest (p : StandardVcPolicy) : Digest384 :=
  keccak384Bytes (encodeStandardVcPolicy p).toByteArray

theorem policy_digest_binding (p q : StandardVcPolicy) (same : p.digest = q.digest) :
    p = q ∨ (encodeStandardVcPolicy p ≠ encodeStandardVcPolicy q ∧
      keccak384Bytes (encodeStandardVcPolicy p).toByteArray =
        keccak384Bytes (encodeStandardVcPolicy q).toByteArray) := by
  by_cases e : encodeStandardVcPolicy p = encodeStandardVcPolicy q
  · exact .inl (encodeStandardVcPolicy_injective e)
  · exact .inr ⟨e,same⟩

/-- Filter an authenticated presentation. Tag comparison is impossible in the
unlinkable mode, which therefore requires an empty revocation list. -/
def StandardVcPolicy.admitTag (p : StandardVcPolicy) (pinned : Digest384)
    (authenticatedTag : VcTag) : Option VcTag :=
  if p.digest ≠ pinned then none
  else if p.scope = 0 then
    if p.revoked.isEmpty then some 0 else none
  else if authenticatedTag ∈ p.revoked then none else some authenticatedTag

theorem zero_scope_no_link (p : StandardVcPolicy) (a b : VcTag)
    (zero : p.scope = 0) :
    p.admitTag p.digest a = p.admitTag p.digest b ∧
    p.admitTag p.digest a = if p.revoked.isEmpty then some 0 else none := by
  simp [StandardVcPolicy.admitTag, zero]

/-! ## Anonymous recovery relation -/

/-- A commitment to a release schedule occupies 56 bytes. -/
abbrev GuardianCommit := BitVec 448

structure GuardianPolicy where
  salt : BitVec 384
  threshold : UInt32
  seats : List GuardianCommit

structure GuardianScope where
  charterId : BitVec 400
  lane : UInt64
  deriving DecidableEq

/-- The number of fixed-width schedule fields determines N. Seat order
is binding. The charter also commits to the full credential policy. -/
def guardianPolicyInput (charterId : BitVec 400) (p : StandardVcPolicy)
    (g : GuardianPolicy) : List UInt8 :=
  0 :: PolicyWire.fields ["Aurora/guardian-policy/v1".toUTF8.toList,
    PolicyWire.name charterId, encodeStandardVcPolicy p, leBytes 48 g.salt.toNat,
    leBytes 4 g.threshold.toNat, PolicyWire.fields (g.seats.map PolicyWire.schedule)]

def guardianPolicyRoot (charterId : BitVec 400) (p : StandardVcPolicy)
    (g : GuardianPolicy) : Digest384 :=
  keccak384Bytes (guardianPolicyInput charterId p g).toByteArray

def guardianNullifierInput (s : GuardianScope) (g : GuardianCommit) : List UInt8 :=
  1 :: PolicyWire.fields ["Aurora/guardian-nullifier/v1".toUTF8.toList,
    PolicyWire.name s.charterId, leBytes 8 s.lane.toNat, PolicyWire.schedule g]

def guardianNullifier (s : GuardianScope) (g : GuardianCommit) : Digest384 :=
  keccak384Bytes (guardianNullifierInput s g).toByteArray

theorem guardianNullifierInput_injective {s t : GuardianScope} {g h : GuardianCommit}
    (e : guardianNullifierInput s g = guardianNullifierInput t h) : s = t ∧ g = h := by
  simp only [guardianNullifierInput, List.cons.injEq, PolicyWire.fields_eq,
    PolicyWire.name_eq, PolicyWire.schedule_eq, true_and, and_true] at e
  obtain ⟨idEq,laneEq,commitEq⟩ := e
  have leq := UInt64.toNat_inj.mp (PolicyWire.read_eq laneEq s.lane.toNat_lt t.lane.toNat_lt)
  cases s
  cases t
  exact ⟨by rw [GuardianScope.mk.injEq]; exact ⟨idEq,leq⟩,commitEq⟩

structure AnonCharter where
  charterId : BitVec 400
  guardianPolicyRoot : Digest384
  timelock : Nat
  vetoCap : Nat

/-- The veto window `[openedAt, openedAt + timelock)` is nonempty and every device may use
at least one veto. A charter failing either bound gives its devices no veto at all. -/
def AnonCharter.Admitted (c : AnonCharter) : Prop := 0 < c.timelock ∧ 0 < c.vetoCap

instance (c : AnonCharter) : Decidable c.Admitted :=
  inferInstanceAs (Decidable (0 < c.timelock ∧ 0 < c.vetoCap))

theorem AnonCharter.not_admitted_iff (c : AnonCharter) :
    ¬ c.Admitted ↔ c.timelock = 0 ∨ c.vetoCap = 0 := by
  unfold AnonCharter.Admitted
  omega

abbrev DeviceCommitment := Vector UInt8 32

structure RecoveryRequest where
  scope : GuardianScope
  replacement : DeviceCommitment
  nullifiers : List Digest384

structure GuardianOpening where
  seatIdx : Nat
  guardianCommit : GuardianCommit
  release : List UInt8

structure RecoveryWitness where
  credential : StandardVcPolicy
  policy : GuardianPolicy
  openings : List GuardianOpening

abbrev CheckRelease := GuardianCommit → GuardianScope → DeviceCommitment → List UInt8 → Bool

def GuardianOpening.valid (check : CheckRelease) (r : RecoveryRequest)
    (p : GuardianPolicy) (o : GuardianOpening) : Bool :=
  decide (p.seats[o.seatIdx]? = some o.guardianCommit) &&
    check o.guardianCommit r.scope r.replacement o.release

def RecoveryWitness.thresholdProfile (w : RecoveryWitness) : AuthmeshProfile :=
  .thresholdWitnessKem w.policy.threshold.toNat w.policy.seats.length

/-- All openings refer to one common policy preimage. The public proof has a
single ordered nullifier vector. A seat index never enters its nullifier. -/
def checkGuardianWitness (check : CheckRelease) (c : AnonCharter)
    (r : RecoveryRequest) (w : RecoveryWitness) : Bool :=
  decide (r.scope.charterId = c.charterId) &&
  decide (guardianPolicyRoot c.charterId w.credential w.policy = c.guardianPolicyRoot) &&
  decide (w.thresholdProfile.quorum w.policy.seats.length w.openings.length) &&
  decide ((w.openings.map GuardianOpening.seatIdx).Nodup) &&
  decide (r.nullifiers =
    (w.openings.map GuardianOpening.guardianCommit).map (guardianNullifier r.scope)) &&
  decide r.nullifiers.Nodup &&
  w.openings.all (GuardianOpening.valid check r w.policy)

structure GuardianQuorum (check : CheckRelease) (c : AnonCharter)
    (r : RecoveryRequest) (w : RecoveryWitness) : Prop where
  charter : r.scope.charterId = c.charterId
  committed : guardianPolicyRoot c.charterId w.credential w.policy = c.guardianPolicyRoot
  positive : 0 < w.policy.threshold.toNat
  enough : w.policy.threshold.toNat ≤ w.openings.length
  bounded : w.openings.length ≤ w.policy.seats.length
  seats : (w.openings.map GuardianOpening.seatIdx).Nodup
  guardians : (w.openings.map GuardianOpening.guardianCommit).Nodup
  tags : r.nullifiers =
    (w.openings.map GuardianOpening.guardianCommit).map (guardianNullifier r.scope)
  fresh : r.nullifiers.Nodup
  released : ∀ o ∈ w.openings, w.policy.seats[o.seatIdx]? = some o.guardianCommit ∧
    check o.guardianCommit r.scope r.replacement o.release = true

private theorem distinct_preimages {α β : Type} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨notIn,tail⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => notIn (List.mem_map.mpr ⟨x,hx,rfl⟩),ih tail⟩

/-- Distinct commitments follow from the checked nullifiers even when
different positions of the original policy carry the same schedule. -/
theorem checkGuardianWitness_iff (check : CheckRelease) (c : AnonCharter)
    (r : RecoveryRequest) (w : RecoveryWitness) :
    checkGuardianWitness check c r w = true ↔ GuardianQuorum check c r w := by
  simp only [checkGuardianWitness, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    List.all_eq_true, GuardianOpening.valid, RecoveryWitness.thresholdProfile,
    AuthmeshProfile.quorum, true_and]
  constructor
  · rintro ⟨charter,root,pos,lo,hi,seats,tags,fresh,released⟩
    have distinct := fresh
    rw [tags] at distinct
    exact ⟨charter,root,pos,lo,hi,seats,distinct_preimages distinct,tags,fresh,released⟩
  · intro h
    exact ⟨h.charter,h.committed,h.positive,h.enough,h.bounded,h.seats,h.tags,h.fresh,h.released⟩

/-- Only this interface crosses the verifier boundary. Soundness concerns
the actual charter, lane, replacement key and public nullifier list. -/
structure GuardianProofSystem where
  check : CheckRelease
  verify : AnonCharter → RecoveryRequest → ByteArray → Bool
  sound : ∀ c r pf, verify c r pf = true → ∃ w, checkGuardianWitness check c r w = true

/-! ## Recovery state transitions -/

structure PendingRecovery where
  request : RecoveryRequest
  openedAt : Nat

structure RecoveryWallet where
  charter : AnonCharter
  nextLane : Nat
  devices : List DeviceCommitment
  relyingParty : Passkey.Statement
  counter : DeviceCommitment → UInt32
  vetoes : DeviceCommitment → Nat
  pending : Option PendingRecovery

namespace RecoveryWallet

/-- The clock and enrolled credentials come from wallet state and consensus.
The next lane is a natural number. Exhausting the wire counter fails closed.
A charter that leaves the devices no veto opens no recovery. -/
def start (s : RecoveryWallet) (v : GuardianProofSystem) (now : Nat)
    (r : RecoveryRequest) (pf : ByteArray) : Option RecoveryWallet :=
  if s.charter.Admitted ∧ s.pending.isNone ∧ r.scope.lane.toNat = s.nextLane ∧
      v.verify s.charter r pf = true then
    some {s with pending := some ⟨r,now⟩, nextLane := s.nextLane + 1}
  else none

theorem start_sound {s u : RecoveryWallet} {v : GuardianProofSystem} {now : Nat}
    {r : RecoveryRequest} {pf : ByteArray} (ok : s.start v now r pf = some u) :
    (∃ w, GuardianQuorum v.check s.charter r w) ∧
    r.scope.lane.toNat = s.nextLane ∧ u.pending = some ⟨r,now⟩ ∧
    u.nextLane = s.nextLane + 1 ∧ u.charter = s.charter ∧ s.charter.Admitted := by
  unfold start at ok
  split at ok
  · rename_i h
    obtain ⟨w,hw⟩ := v.sound _ _ _ h.2.2.2
    cases ok
    exact ⟨⟨w,(checkGuardianWitness_iff _ _ _ _).mp hw⟩,h.2.2.1,rfl,rfl,rfl,h.1⟩
  · contradiction

/-- Every recovery this wallet opens runs under an admitted charter. -/
theorem start_admitted {s u : RecoveryWallet} {v : GuardianProofSystem} {now : Nat}
    {r : RecoveryRequest} {pf : ByteArray} (ok : s.start v now r pf = some u) :
    u.charter.Admitted := by
  obtain ⟨_,_,_,_,same,admitted⟩ := start_sound ok
  rw [same]
  exact admitted

theorem start_refuses_unadmitted (s : RecoveryWallet) (v : GuardianProofSystem) (now : Nat)
    (r : RecoveryRequest) (pf : ByteArray)
    (dead : s.charter.timelock = 0 ∨ s.charter.vetoCap = 0) : s.start v now r pf = none := by
  unfold start
  exact if_neg fun h => (s.charter.not_admitted_iff.mpr dead) h.1

def vetoStatement (s : RecoveryWallet) (r : RecoveryRequest)
    (d : DeviceCommitment) : Passkey.Statement :=
  {s.relyingParty with
    challenge := PolicyWire.fields ["Aurora/guardian-veto/v1".toUTF8.toList,
      PolicyWire.name r.scope.charterId, leBytes 8 r.scope.lane.toNat, r.replacement.toList]
    keyCommitment := d
    storedSignCount := s.counter d
    requireUV := true}

def veto (s : RecoveryWallet) (now : Nat) (d : DeviceCommitment)
    (a : Passkey.Assertion) : Option RecoveryWallet :=
  match s.pending with
  | none => none
  | some p =>
    if d ∈ s.devices ∧ p.openedAt ≤ now ∧ now < p.openedAt + s.charter.timelock ∧
       s.vetoes d < s.charter.vetoCap ∧ (s.counter d).toNat < Passkey.signCount a.authData ∧
       Passkey.verifies (s.vetoStatement p.request d) a = true then
      some {s with
        pending := none
        counter := fun k => if k = d then UInt32.ofNat (Passkey.signCount a.authData) else s.counter k
        vetoes := fun k => if k = d then s.vetoes d + 1 else s.vetoes k}
    else none

def finish (s : RecoveryWallet) (now : Nat) : Option RecoveryWallet :=
  match s.pending with
  | none => none
  | some p =>
    if p.openedAt + s.charter.timelock ≤ now then
      some {s with
        pending := none
        devices := [p.request.replacement]
        counter := fun _ => 0
        vetoes := fun _ => 0}
    else none

theorem veto_sound {s u : RecoveryWallet} {now : Nat} {d : DeviceCommitment}
    {a : Passkey.Assertion} (ok : s.veto now d a = some u) :
    ∃ p, s.pending = some p ∧ d ∈ s.devices ∧
      Passkey.Verified (s.vetoStatement p.request d) a ∧
      p.openedAt ≤ now ∧ now < p.openedAt + s.charter.timelock ∧
      u.vetoes d = s.vetoes d + 1 ∧ u.vetoes d ≤ s.charter.vetoCap ∧
      (u.counter d).toNat > (s.counter d).toNat ∧
      u.devices = s.devices ∧ u.nextLane = s.nextLane ∧ ∀ later, u.finish later = none := by
  unfold veto at ok
  cases hp : s.pending with
  | none => rw [hp] at ok; cases ok
  | some p =>
    simp only [hp] at ok
    split at ok
    · rename_i h
      obtain ⟨mem,lo,hi,cap,cnt,sig⟩ := h
      cases ok
      refine ⟨p,rfl,mem,Passkey.verifies_sound _ _ sig,lo,hi,?_,?_,?_,rfl,rfl,fun _ => rfl⟩
      · simp
      · change (if d = d then s.vetoes d + 1 else s.vetoes d) ≤ s.charter.vetoCap
        rw [ite_eq_left rfl]
        exact cap
      · change (s.counter d).toNat <
          (if d = d then UInt32.ofNat (Passkey.signCount a.authData) else s.counter d).toNat
        rw [ite_eq_left rfl, Passkey.signCount_toUInt32]
        exact cnt
    · contradiction

theorem finish_exact (s : RecoveryWallet) (p : PendingRecovery)
    (ready : s.pending = some p) (now : Nat) :
    s.finish now = if p.openedAt + s.charter.timelock ≤ now then
      some {s with
        pending := none
        devices := [p.request.replacement]
        counter := fun _ => 0
        vetoes := fun _ => 0}
      else none := by
  rw [finish, ready]

/-- **A charter outside admission has no veto.** With an empty window or a zero allowance the
veto transition fails in every wallet state, for every device, time and assertion. -/
theorem veto_none_of_unadmitted (s : RecoveryWallet)
    (dead : s.charter.timelock = 0 ∨ s.charter.vetoCap = 0)
    (now : Nat) (d : DeviceCommitment) (a : Passkey.Assertion) : s.veto now d a = none := by
  unfold veto
  cases s.pending with
  | none => rfl
  | some p =>
    apply if_neg
    rintro ⟨_,_,hi,cap,_⟩
    omega

/-- Inside the window an enrolled device with allowance left and a fresh, verifying assertion
cancels the request, and the request cannot be finished at that time. -/
theorem veto_in_window (s : RecoveryWallet) (p : PendingRecovery) (now : Nat)
    (d : DeviceCommitment) (a : Passkey.Assertion)
    (pending : s.pending = some p) (enrolled : d ∈ s.devices)
    (lo : p.openedAt ≤ now) (hi : now < p.openedAt + s.charter.timelock)
    (room : s.vetoes d < s.charter.vetoCap)
    (fresh : (s.counter d).toNat < Passkey.signCount a.authData)
    (signed : Passkey.verifies (s.vetoStatement p.request d) a = true) :
    (∃ u, s.veto now d a = some u ∧ u.pending = none ∧ u.vetoes d = s.vetoes d + 1 ∧
      ∀ later, u.finish later = none) ∧
    (s.finish now).isNone = true := by
  constructor
  · unfold veto
    simp only [pending]
    rw [if_pos ⟨enrolled,lo,hi,room,fresh,signed⟩]
    exact ⟨_,rfl,rfl,if_pos rfl,fun _ => rfl⟩
  · rw [finish_exact s p pending, if_neg (by omega)]
    rfl

/-- **An admitted charter has a veto at the opening instant.** The window of an admitted
charter contains `openedAt`, so the veto succeeds there, clears the pending request, and
strictly precedes any finish. -/
theorem veto_at_open (s : RecoveryWallet) (p : PendingRecovery)
    (d : DeviceCommitment) (a : Passkey.Assertion) (admitted : s.charter.Admitted)
    (pending : s.pending = some p) (enrolled : d ∈ s.devices)
    (room : s.vetoes d < s.charter.vetoCap)
    (fresh : (s.counter d).toNat < Passkey.signCount a.authData)
    (signed : Passkey.verifies (s.vetoStatement p.request d) a = true) :
    (s.veto p.openedAt d a).isSome = true ∧
    (∃ u, s.veto p.openedAt d a = some u ∧ u.pending = none ∧ u.vetoes d = s.vetoes d + 1 ∧
      ∀ later, u.finish later = none) ∧
    (s.finish p.openedAt).isNone = true := by
  obtain ⟨⟨u,ok,rest⟩,early⟩ := veto_in_window s p p.openedAt d a pending enrolled
    (Nat.le_refl _) (Nat.lt_add_of_pos_right admitted.1) room fresh signed
  exact ⟨by rw [ok]; rfl,⟨u,ok,rest⟩,early⟩

/-- A device that has not yet vetoed under an admitted charter has allowance left. -/
theorem veto_at_open_unused (s : RecoveryWallet) (p : PendingRecovery)
    (d : DeviceCommitment) (a : Passkey.Assertion) (admitted : s.charter.Admitted)
    (pending : s.pending = some p) (enrolled : d ∈ s.devices) (unused : s.vetoes d = 0)
    (fresh : (s.counter d).toNat < Passkey.signCount a.authData)
    (signed : Passkey.verifies (s.vetoStatement p.request d) a = true) :
    (s.veto p.openedAt d a).isSome = true ∧
    (∃ u, s.veto p.openedAt d a = some u ∧ u.pending = none ∧ u.vetoes d = 1 ∧
      ∀ later, u.finish later = none) ∧
    (s.finish p.openedAt).isNone = true := by
  have h := veto_at_open s p d a admitted pending enrolled (unused ▸ admitted.2) fresh signed
  rw [unused] at h
  exact h

/-- The request a wallet has just opened carries the veto: at the opening time itself an
enrolled device with allowance left cancels it before any finish. -/
theorem started_veto_at_open {s u : RecoveryWallet} {v : GuardianProofSystem} {now : Nat}
    {r : RecoveryRequest} {pf : ByteArray} (ok : s.start v now r pf = some u)
    (d : DeviceCommitment) (a : Passkey.Assertion) (enrolled : d ∈ s.devices)
    (room : s.vetoes d < s.charter.vetoCap)
    (fresh : (s.counter d).toNat < Passkey.signCount a.authData)
    (signed : Passkey.verifies (s.vetoStatement r d) a = true) :
    (u.veto now d a).isSome = true ∧ (u.finish now).isNone = true := by
  have admitted := start_admitted ok
  unfold start at ok
  split at ok
  · cases ok
    have h := veto_at_open {s with pending := some ⟨r,now⟩, nextLane := s.nextLane + 1}
      ⟨r,now⟩ d a admitted rfl enrolled room fresh signed
    exact ⟨h.1,h.2.2⟩
  · contradiction

end RecoveryWallet

/-! ## Joint public observations in the ideal random function model

Represent each distinct policy or nullifier input once. An observer may copy
a persistent root to every attempt at that wallet, add common public metadata
and read any or all output bits. Each fresh 384-bit oracle cell has its own
uniform pad. Repetitions must reuse the cell and its pad. This model excludes
openings, proofs and oracle queries by the observer at hidden inputs. -/

def guardianCellBits (input : List UInt8) : List Bool :=
  let x := keccak384Bytes input.toByteArray
  let bits := x.w5.toBitVec ++ x.w4.toBitVec ++ x.w3.toBitVec ++
    x.w2.toBitVec ++ x.w1.toBitVec ++ x.w0.toBitVec
  (List.range 384).map bits.getLsbD

private theorem guardianCells_length (xs : List (List UInt8)) :
    (xs.flatMap guardianCellBits).length = xs.length * 384 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have len : (guardianCellBits x).length = 384 := by
      simp only [guardianCellBits, List.length_map, List.length_range]
    rw [List.flatMap_cons, List.length_append, len, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm 384]

def guardianIdealView {α : Type} (view : List Bool → α)
    (rows : List (List UInt8)) (_fresh : rows.Nodup) : SampleDist α :=
  (otpBuffer (rows.flatMap guardianCellBits)).map view

theorem guardian_joint_view_tv_zero {α : Type} [DecidableEq α] (view : List Bool → α)
    {xs ys : List (List UInt8)} (hx : xs.Nodup) (hy : ys.Nodup)
    (sameSize : xs.length = ys.length) :
    (SampleDist.tv (guardianIdealView view xs hx) (guardianIdealView view ys hy)).num = 0 := by
  apply otpBuffer_map_tv_zero
  rw [guardianCells_length, guardianCells_length, sameSize]

/-- One charter emits its root once, even if both attempts address it.
Two different charters publish both roots, in the same order as the requests. -/
def guardianTrace (s t : GuardianScope) (p q : StandardVcPolicy) (a b : GuardianPolicy)
    (g h : GuardianCommit) : List (List UInt8) :=
  let tail := [guardianNullifierInput s g, guardianNullifierInput t h]
  guardianPolicyInput s.charterId p a ::
    (if s.charterId = t.charterId then tail else guardianPolicyInput t.charterId q b :: tail)

theorem guardianTrace_fresh (s t : GuardianScope) (distinct : s ≠ t)
    (p q : StandardVcPolicy) (a b : GuardianPolicy) (g h : GuardianCommit) :
    (guardianTrace s t p q a b g h).Nodup := by
  have ne : guardianNullifierInput s g ≠ guardianNullifierInput t h :=
    fun e => distinct (guardianNullifierInput_injective e).1
  have separate (i : BitVec 400) (v : StandardVcPolicy) (c : GuardianPolicy)
      (u : GuardianScope) (k : GuardianCommit) :
      guardianPolicyInput i v c ≠ guardianNullifierInput u k :=
    fun e => (by decide : (0 : UInt8) ≠ 1) (List.cons.inj e).1
  by_cases same : s.charterId = t.charterId
  · simp [guardianTrace, same, ne, separate]
  · have diff : guardianPolicyInput s.charterId p a ≠ guardianPolicyInput t.charterId q b := by
      intro e
      simp only [guardianPolicyInput, List.cons.injEq, PolicyWire.fields_eq,
        PolicyWire.name_eq, true_and] at e
      exact same e.1
    simp [guardianTrace, same, ne, separate, diff]

/-- With fixed public scopes, observing all roots and both tags has zero
statistical distance between a shared guardian and unrelated guardians. -/
theorem guardian_social_graph_privacy {α : Type} [DecidableEq α] (view : List Bool → α)
    (s t : GuardianScope) (distinct : s ≠ t) (p q : StandardVcPolicy)
    (a b a' b' : GuardianPolicy) (g g' h' : GuardianCommit) :
    (SampleDist.tv
      (guardianIdealView view _ (guardianTrace_fresh s t distinct p q a b g g))
      (guardianIdealView view _ (guardianTrace_fresh s t distinct p q a' b' g' h'))).num = 0 := by
  apply guardian_joint_view_tv_zero
  by_cases same : s.charterId = t.charterId <;> simp [guardianTrace, same]


/-! ## Recovery approvals and release from a commit certificate -/

namespace RecoveryWallet

open Aurora.Prelude (Hash256)
open Aurora.Exec.KeccakDuplexMerkle (sha3_256Bytes)

/-- The approval log binds the charter, request lane and proposed replacement.
The selected path also has to encode the next lane. -/
def approvalDigest (r : RecoveryRequest) : Hash256 :=
  sha3_256Bytes (PolicyWire.fields ["Aurora/recovery-approval/v1".toUTF8.toList,
    PolicyWire.name r.scope.charterId, leBytes 8 r.scope.lane.toNat,
    r.replacement.toList]).toByteArray

/-- Depth is fixed when the wallet is provisioned. A leading zero cannot
be stripped to turn a leaf request into an ancestor request. -/
structure WalletTicketKey (n : Nat) where
  depth : Nat
  positive : 0 < depth
  tree : GgmTicketTree n

def approveRequest {n : Nat} (H : TicketHash n) (key : WalletTicketKey n)
    (latch : BeltLatchState) (r : RecoveryRequest) (idx : List Bool) :
    Option (TicketApproval n × Fin n) :=
  if idx.length = key.depth ∧ ticketIndex idx = r.scope.lane.toNat then
    approveTicket H key.tree latch (approvalDigest r) idx
  else none

theorem approved_lane_erased {n : Nat} (H : TicketHash n) (key : WalletTicketKey n)
    (latch : BeltLatchState) (r : RecoveryRequest) (idx : List Bool)
    (saved : TicketApproval n) (leaf : Fin n)
    (ok : approveRequest H key latch r idx = some (saved,leaf)) :
    idx.length = key.depth ∧ evalAtCoPath H saved.coPath idx = none ∧
    ∀ mode, (saved.latch.crash mode).wal.anchorGen = r.scope.lane.toNat + 1 := by
  unfold approveRequest at ok
  split at ok
  · rename_i lane
    obtain ⟨_,_,_,crash,hole,_⟩ := approveTicket_sound H key.tree latch _ idx saved leaf ok
    exact ⟨lane.1,hole,fun mode => (crash mode).trans (congrArg Nat.succ lane.2)⟩
  · contradiction

open CommitWithVote

/-- The encrypted payload is the proof. The public verifier authenticates
the exact recovery request against the wallet's current charter. -/
def startCommitted {f : Nat} (s : RecoveryWallet) (v : GuardianProofSystem)
    (now : Nat) (req : RecoveryRequest) (p : Public f) (keys : EpochKeys)
    (log : List Envelope) (c : Context) (votes : List (Vote f)) : Option RecoveryWallet :=
  (reconstruct p keys log c votes (votes.take (f+1))).bind fun proof =>
    s.start v now req proof.toByteArray

theorem committed_start_exact {f : Nat} (s : RecoveryWallet) (v : GuardianProofSystem)
    (now : Nat) (req : RecoveryRequest) (p : Public f) (issuers : Issuers f)
    (law : Correct p issuers) (keys : EpochKeys) (log : List Envelope)
    (c : Context) (votes : List (Vote f)) (label : Label) (proof : List UInt8)
    (coins : Hash256) (enc : c.entry = submit p label proof coins)
    (qc : certificate p keys log c votes = true) :
    s.startCommitted v now req p keys log c votes = s.start v now req proof.toByteArray := by
  rw [startCommitted, commit_no_extra_round p issuers law keys log c votes label proof coins enc qc]
  rfl

theorem committed_start_quorum {f : Nat} (s u : RecoveryWallet) (v : GuardianProofSystem)
    (now : Nat) (req : RecoveryRequest) (p : Public f) (keys : EpochKeys)
    (log : List Envelope) (c : Context) (votes : List (Vote f))
    (ok : s.startCommitted v now req p keys log c votes = some u) :
    certificate p keys log c votes = true ∧ (∃ w, GuardianQuorum v.check s.charter req w) ∧
    req.scope.lane.toNat = s.nextLane ∧ u.pending = some ⟨req,now⟩ ∧
    u.nextLane = s.nextLane + 1 ∧ u.charter = s.charter ∧ s.charter.Admitted := by
  unfold startCommitted at ok
  obtain ⟨bytes,opened,started⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨?_,start_sound started⟩
  unfold reconstruct at opened
  split at opened
  · rename_i h
    exact (Bool.and_eq_true_iff.mp h).1
  · contradiction

end RecoveryWallet

end Aurora.Protocol.CustodyAndSettlement
end
