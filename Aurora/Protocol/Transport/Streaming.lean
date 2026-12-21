module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Protocol.Custody.BeltLatchWal
public import Aurora.Proof.JaggedRound

public section
namespace Aurora.Protocol.Transport

open Aurora.Protocol.CustodyAndSettlement
open Aurora.Prelude (Hash256)

abbrev Compress := Hash256 → Hash256 → Hash256

/-! The pre-update traffic secret is the master of the existing scoped seal.
The prior record key and the updated traffic secret use distinct domain labels.
The header pad is uniform, fresh and independent. Its coupling is exact.
One-wayness of traffic-secret evolution is a separate KDF assumption. -/

namespace RequestSplit

@[expose] def keyUpdate (H : Compress) (oauth : Hash256) :=
  derivePqtlsnScopeKey H oauth .sseBody

/-- Seat observation after the split at the final private header line. -/
@[expose] def seatView {n m : Nat} (H : Compress) (oauth : Hash256)
    (header pad : Fin n → UInt8) (body : Fin m → UInt8) : PqtlsnOpening m :=
  let tr := pqtlsnSeal H oauth header pad body
  ⟨pqtlsnCommit H .authHeader tr.headerCt, tr.bodyCt, keyUpdate H oauth⟩

theorem keyUpdate_redacts {n m : Nat} (H : Compress) (oauth : Hash256)
    (a b pad : Fin n → UInt8) (body : Fin m → UInt8) :
    let v := seatView H oauth a pad body
    let shifted := pqtlsnPadCoupling a b pad
    pqtlsnPadCoupling b a shifted = pad ∧
    v = seatView H oauth b shifted body ∧
    pqtlsnCrypt H v.bodyKey v.bodyCt = body ∧
    (derivePqtlsnScopeKey H oauth .authHeader = v.bodyKey →
      CollisionPairOn H (oauth, pqtlsnDomain .authHeader) (oauth, pqtlsnDomain .sseBody)) := by
  intro v shifted
  obtain ⟨inv, _, dec, sep⟩ :=
    pqtlsn_auth_header_remains_hidden_after_body_open H oauth (v.commitment H) a b pad body
  refine ⟨inv, ?_, dec, sep⟩
  have hc : (fun i => shifted i ^^^ b i) = (fun i => pad i ^^^ a i) := by
    funext i
    rw [UInt8.xor_comm (shifted i), UInt8.xor_comm (pad i)]
    simp only [shifted, pqtlsnPadCoupling, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
  simp only [v, seatView, pqtlsnSeal, hc]


/-- Simulator given only the updated key and a uniform tape. It has no
access to either the bearer header or the pre-update key. -/
@[expose] def simulate {n m : Nat} (H : Compress) (updated : Hash256)
    (wire : Fin n → UInt8) (body : Fin m → UInt8) : PqtlsnOpening m :=
  ⟨pqtlsnCommit H .authHeader wire, pqtlsnCrypt H updated body, updated⟩

@[expose] def padFor {n : Nat} (H : Compress) (oauth : Hash256)
    (a wire : Fin n → UInt8) : Fin n → UInt8 :=
  fun i => pqtlsnCrypt H (derivePqtlsnScopeKey H oauth .authHeader) wire i ^^^ a i

/-- Perfect simulation of the seat view by a bijection on the private pad.
Composing any prior-key estimator with this simulator leaves exactly the KDF
experiment. This does not assert that an arbitrary compression is one-way. -/
theorem keyUpdate_simulation {n m : Nat} (H : Compress) (oauth : Hash256)
    (a pad wire : Fin n → UInt8) (body : Fin m → UInt8) :
    padFor H oauth a (pqtlsnSeal H oauth a pad body).headerCt = pad ∧
    seatView H oauth a (padFor H oauth a wire) body =
      simulate H (keyUpdate H oauth) wire body := by
  have undo (x : Fin n → UInt8) : (fun i => x i ^^^ a i ^^^ a i) = x := by
    funext i
    rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
  constructor
  · unfold padFor
    simp only [pqtlsnSeal, pqtlsnCrypt_involutive, undo]
  · simp only [seatView, pqtlsnSeal, padFor, undo, pqtlsnCrypt_involutive, simulate, keyUpdate]

end RequestSplit

namespace Streaming

/-- The trusted handshake fixes the session id, the request ciphertext digest
and the commitment to the server traffic secret before accepting any records. -/
structure Handshake where
  sessionId : Hash256
  reqCt : Hash256
  serverCommit : Hash256

@[expose] def commitServer (H : Compress) (key : Hash256) :=
  H ⟨0x53415453,0,0,0⟩ key

structure Stream where
  hello : Handshake
  rolling : Hash256
  count : Nat

@[expose] def start (H : Compress) (h : Handshake) : Stream :=
  ⟨h, H (H h.sessionId h.reqCt) h.serverCommit, 0⟩

/-- Record boundaries and order survive the fold. A notary stores one rolling
digest and a sequence counter, with no MPC callback in the record loop. -/
@[expose] def ingest (H : Compress) (s : Stream) (ct : ByteArray) : Stream :=
  let leaf := ct.data.foldl (fun acc x => H acc ⟨x.toUInt64,0,0,0x42595445⟩)
    ⟨UInt64.ofNat ct.size,0,0,0x52454344⟩
  { s with rolling := H s.rolling leaf, count := s.count + 1 }

@[expose] def digest (H : Compress) (s : Stream) :=
  H (start H s.hello).rolling (H s.rolling ⟨UInt64.ofNat s.count,0,0,0x434C4F53⟩)

theorem ingest_split (H : Compress) (s : Stream) (a b : List ByteArray) :
    (a ++ b).foldl (ingest H) s = b.foldl (ingest H) (a.foldl (ingest H) s) :=
  List.foldl_append

/-- A seat is an enrolled ML-DSA verification key index. The signature
primitive and enrollment table are backend parameters. -/
structure Notaries where
  cfg : ThresholdConfig
  verify : Nat → Hash256 → ByteArray → Bool

abbrev Votes := List (Nat × ByteArray)

@[expose] def quorum (p : Notaries) (d : Hash256) (vs : Votes) : Bool :=
  p.cfg.valid && decide (p.cfg.threshold ≤ vs.length ∧ (vs.map Prod.fst).Nodup) &&
    vs.all (fun v => decide (v.1 < p.cfg.totalParties) && p.verify v.1 d v.2)

theorem quorum_exact (p : Notaries) (d : Hash256) (vs : Votes) :
    quorum p d vs = true ↔
      ((1 ≤ p.cfg.threshold ∧ p.cfg.threshold ≤ p.cfg.totalParties) ∧
        p.cfg.threshold ≤ vs.length ∧ (vs.map Prod.fst).Nodup) ∧
      ∀ v ∈ vs, v.1 < p.cfg.totalParties ∧ p.verify v.1 d v.2 = true := by
  simp only [quorum, ThresholdConfig.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem repeated_seat_rejected (p : Notaries) (d : Hash256) (i : Nat)
    (a b : ByteArray) (vs : Votes) : quorum p d ((i,a) :: (i,b) :: vs) = false := by
  simp [quorum]

/-- Only authenticated connection close can trigger freeze. The transport
provides that event. Signatures attest to this session and the closed digest. -/
inductive Session (H : Compress) (p : Notaries) where
  | receiving (stream : Stream)
  | frozen (stream : Stream) (votes : Votes) (signed : quorum p (digest H stream) votes = true)
  | spent

variable {H : Compress} {p : Notaries}

@[expose] def record (s : Session H p) (ct : ByteArray) : Option (Session H p) :=
  match s with
  | .receiving stream => some (.receiving (ingest H stream ct))
  | _ => none

@[expose] def freeze (s : Session H p) (vs : Votes) : Option (Session H p) :=
  match s with
  | .receiving stream =>
    if ok : quorum p (digest H stream) vs = true then some (.frozen stream vs ok) else none
  | _ => none

/-- Release callback belongs to the cohort. Only the frozen branch calls it.
The successor session burns the permit. The host must persist this transition
atomically and prevent rollback. -/
@[expose] def openPermit (s : Session H p) (release : Hash256 → Hash256) :
    Option (Hash256 × Session H p) :=
  match s with
  | .frozen stream _ _ =>
    let k := release stream.hello.sessionId
    if commitServer H k = stream.hello.serverCommit then some (k, .spent) else none
  | _ => none

theorem openPermit_before_freeze_rejected (stream : Stream) (release : Hash256 → Hash256) :
    openPermit (H := H) (p := p) (.receiving stream) release = none := rfl

theorem openPermit_linear (s : Session H p) (release : Hash256 → Hash256)
    (k : Hash256) (next : Session H p) (ok : openPermit s release = some (k, next)) :
    (∃ stream vs signed, s = .frozen stream vs signed ∧
      commitServer H k = stream.hello.serverCommit) ∧
    (∀ again, openPermit next again = none) ∧ (∀ ct, record s ct = none) := by
  cases s with
  | receiving | spent => cases ok
  | frozen stream vs signed =>
    simp only [openPermit] at ok
    split at ok
    · rename_i key
      cases ok
      exact ⟨⟨stream, vs, signed, rfl, key⟩, fun _ => rfl, fun _ => rfl⟩
    · cases ok

/-- Client-side replay. Authenticate the exact sequence under the handshake
key and its original sequence numbers. The AEAD backend rejects invalid tags.
No notary, signer, or MPC oracle is passed to this loop. -/
@[expose] def localSse (H : Compress)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray)
    (stream : Stream) (key : Hash256) (cts : List ByteArray) : Option (List ByteArray) :=
  if commitServer H key = stream.hello.serverCommit ∧
      digest H (cts.foldl (ingest H) (start H stream.hello)) = digest H stream ∧
      cts.length = stream.count ∧ stream.count < 2^64 then
    cts.zipIdx.mapM (fun row => aead key row.2 row.1)
  else none

theorem changed_stream_rejected (H : Compress)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray)
    (stream : Stream) (key : Hash256) (cts : List ByteArray)
    (changed : digest H (cts.foldl (ingest H) (start H stream.hello)) ≠ digest H stream) :
    localSse H aead stream key cts = none := by simp [localSse, changed]


/-- Complete one closure ceremony. A failed local AEAD check still burns
the permit because the cohort has already released its secret. -/
@[expose] def finish (s : Session H p) (vs : Votes) (release : Hash256 → Hash256)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray) (cts : List ByteArray) :
    Option (Option (List ByteArray) × Session H p) := do
  let closed ← freeze s vs
  let (k, next) ← openPermit closed release
  match closed with
  | .frozen stream _ _ => pure (localSse H aead stream k cts, next)
  | _ => none

theorem finish_signed (stream : Stream) (vs : Votes) (release : Hash256 → Hash256)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray) (cts : List ByteArray)
    (signed : quorum p (digest H stream) vs = true)
    (bound : commitServer H (release stream.hello.sessionId) = stream.hello.serverCommit) :
    finish (H := H) (p := p) (.receiving stream) vs release aead cts =
      some (localSse H aead stream (release stream.hello.sessionId) cts, .spent) := by
  simp [finish, freeze, signed, openPermit, bound]

theorem finish_unsigned (stream : Stream) (vs : Votes) (release : Hash256 → Hash256)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray) (cts : List ByteArray)
    (short : vs.length < p.cfg.threshold) :
    finish (H := H) (p := p) (.receiving stream) vs release aead cts = none := by
  have no : quorum p (digest H stream) vs ≠ true :=
    fun h => Nat.not_le_of_lt short ((quorum_exact _ _ _).mp h).1.2.1
  simp [finish, freeze, no]

end Streaming

/-- Solo probation starts at zero bond. Only settled PayWord credits are
eligible. Promotion moves the entire balance into the bond, once. -/
structure ProbationShadowSlot where
  credits : Nat
  operatorBond : Nat
  deriving DecidableEq, Repr

namespace ProbationShadowSlot

@[expose] def solo : ProbationShadowSlot := ⟨0, 0⟩

@[expose] def earn (s : ProbationShadowSlot) (credit : Nat) : ProbationShadowSlot :=
  { s with credits := s.credits + credit }

@[expose] def promote (s : ProbationShadowSlot) (minimum : Nat) : ProbationShadowSlot :=
  if s.operatorBond = 0 ∧ 0 < minimum ∧ minimum ≤ s.credits then ⟨0, s.credits⟩ else s

theorem promote_conserves (s : ProbationShadowSlot) (minimum : Nat) :
    (s.promote minimum).credits + (s.promote minimum).operatorBond =
      s.credits + s.operatorBond := by
  unfold promote
  split
  · rename_i h
    simp only [h.1, Nat.zero_add, Nat.add_zero]
  · rfl

theorem promote_earned (amount minimum : Nat) (pos : 0 < minimum) (enough : minimum ≤ amount) :
    (solo.earn amount).promote minimum = ⟨0, amount⟩ := by
  simp [solo, earn, promote, pos, enough]


end ProbationShadowSlot

/-- The critical path receives an opaque handle to an immutable batch.
It has no capability for reading the worker roster. One queue cons and one
primary call per job suffice even if a batch contains millions of identities. -/
structure Dispatch (Job Result : Type) where
  primary : Job → Nat × Result
  shadowQueue : List (Job × Hash256)

@[expose] def dispatch {Job Result : Type} (d : Dispatch Job Result)
    (job : Job) (batch : Hash256) : (Nat × Result) × Dispatch Job Result :=
  (d.primary job, { d with shadowQueue := (job, batch) :: d.shadowQueue })

/-- Off-path consumer. Only this worker can dereference a batch. It may
finish late or never run without feeding back into the primary scheduler. -/
@[expose] def fanOut {Job Result : Type} (d : Dispatch Job Result)
    (lookup : Hash256 → List (Nat × ProbationShadowSlot)) :
    List (Job × Nat) × Dispatch Job Result :=
  match d.shadowQueue with
  | [] => ([], d)
  | (job, batch) :: pending =>
    let solo := (lookup batch).filter (fun row => row.2.operatorBond == 0)
    (solo.map (fun row => (job, row.1)), { d with shadowQueue := pending })

@[expose] def serve {Job Result : Type} (d : Dispatch Job Result) :
    List (Job × Hash256) → List (Nat × Result) × Dispatch Job Result
  | [] => ([], d)
  | (job, batch) :: jobs =>
    let step := dispatch d job batch
    let later := serve step.2 jobs
    (step.1 :: later.1, later.2)

/-- Cost model counts actual primary completions and batch publications.
The number of queue cells produced depends only on the job count. -/
theorem shadowSlot_sybil_zero_critical_stall {Job Result : Type} (d : Dispatch Job Result)
    (jobs : List (Job × Hash256)) :
    (serve d jobs).1 = jobs.map (fun j => d.primary j.1) ∧
    (serve d jobs).2.shadowQueue.length = d.shadowQueue.length + jobs.length := by
  induction jobs generalizing d with
  | nil => exact ⟨rfl, rfl⟩
  | cons j jobs ih =>
    rcases j with ⟨job, batch⟩
    obtain ⟨outputs, cells⟩ := ih (dispatch d job batch).2
    simp only [dispatch] at outputs cells
    constructor
    · simp only [serve, List.map_cons, outputs, dispatch]
    · simp only [serve, cells, dispatch, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-! ## SmallWood+ credential relation

Feneuil, Provin and Rivain, 2026/2880, §3.1 and Fig. 7. One SVCS per
disclosed slot reduces an attribute to a product of its Boolean selector
and the committed witness. Keeping separate claims prevents cancellation.
Only the attribute, its salted authentication path and the masked messages
are public. The table and masks are private circuit inputs. This is the
checked relation for a commitment backend, not a ZK compiler or a Fiat-Shamir
instantiation. The public coins must come from the verifier. -/

namespace SmallWood

open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.JaggedRound
open Aurora.Proof.PresSquares
open Aurora.Prelude (MerkleStep256 verifyMerklePath256 CollisionBetween merkleInputs
  verifyMerklePath_binding_on_paths)

variable {R : Type} {m : Nat} (C : CommRingModel R)

abbrev Slot (m : Nat) := Fin m → Bool

/-- The verifier supplies the coins in order. The witness supplies the
committed trace masks paired with the public masked messages. -/
structure Round (R : Type) where
  masked : R × R
  mask : R × R
  challenge : R

@[expose] def unmask (r : Round R) : (R × R) × R :=
  ((C.ringSub r.masked.1 r.mask.1, C.ringSub r.masked.2 r.mask.2), r.challenge)

@[expose] def hide (pad : R × R) (r : (R × R) × R) : Round R :=
  ⟨(C.add r.1.1 pad.1, C.add r.1.2 pad.2), pad, r.2⟩

theorem unmask_hide (pad : R × R) (r : (R × R) × R) :
    unmask C (hide C pad r) = r := by
  simp only [unmask, hide, Aurora.Prelude.CommRingModel.ringSub, C.add_assoc, C.add_right_neg,
    C.add_zero]

@[expose] def selector (slot : Slot m) : Table R m := eqBasis C (C.ofBoolVec slot)

theorem selector_projects (w : Table R m) (slot : Slot m) :
    productSum C (selector C slot) w = w slot := by
  have h := mle_agrees_on_bool C w slot
  rw [mle_eq_cubeSum1] at h
  exact h

variable [DecidableEq R]

/-- Evaluate the residual product check on committed inputs. -/
@[expose] def svcs (w : Table R m) (slot : Slot m) (value : R)
    (coins : List R) (rs : List (Round R)) : Bool :=
  let p := rs.map (unmask C)
  decide (p.map Prod.snd = coins) &&
    checkProduct C value (mle C w) p (mle C (selector C slot) (point C p))

theorem honest_projection (w : Table R m) (slot : Slot m) (coins : List R)
    (len : coins.length = m) :
    let p := play (honest C (selector C slot) w) coins
    checkProduct C (w slot) (mle C w) p (mle C (selector C slot) (point C p)) = true := by
  have h := jaggedPcs_sumcheck_complete C (selector C slot) w (mle C w) (fun _ => rfl) coins len
  rw [selector_projects] at h
  exact h


@[expose] def hideTrace (pads : Nat → R × R) : Transcript R → List (Round R)
  | [] => []
  | r :: rs => hide C (pads 0) r :: hideTrace (fun i => pads (i + 1)) rs

omit [DecidableEq R] in
theorem recover_trace (pads : Nat → R × R) (p : Transcript R) :
    (hideTrace C pads p).map (unmask C) = p := by
  induction p generalizing pads with
  | nil => rfl
  | cons r rs ih => rw [hideTrace, List.map_cons, unmask_hide, ih]

theorem svcs_complete (w : Table R m) (slot : Slot m) (pads : Nat → R × R)
    (coins : List R) (len : coins.length = m) :
    svcs C w slot (w slot) coins (hideTrace C pads (play (honest C (selector C slot) w) coins)) =
      true := by
  have h : (play (honest C (selector C slot) w) coins).map Prod.snd = coins := by
    rw [play, playFrom_coins]
    rfl
  simp only [svcs, recover_trace, h, decide_true, Bool.true_and]
  exact honest_projection C w slot coins len

/-- Adaptive public-coin bound on false disclosed values in the residual
sumcheck, before adding the commitment scheme's own error. -/
theorem false_projection_bound (dom : Cancel C) (w : Table R m) (slot : Slot m)
    (value : R) (wrong : w slot ≠ value) (send : Transcript R → R × R)
    (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins m).filter (fun cs =>
      checkProduct C value (mle C w) (play send cs)
        (mle C (selector C slot) (point C (play send cs))))).length *
      coins.length ≤ 2 * m * (coinDraws coins m).length :=
  jaggedPcs_sumcheck_sound C dom (selector C slot) w (mle C w) (fun _ => rfl) value
    (fun e => wrong ((selector_projects C w slot).symm.trans e)) send coins nd

structure Opening (R : Type) (m : Nat) where
  slot : Slot m
  value : R
  salt : Hash256
  path : List MerkleStep256

structure Disclosure (R : Type) (m : Nat) extends Opening R m where
  rounds : List (Round R)

variable (H : Compress) (encode : R → Hash256) (root : Hash256)

@[expose] def authenticated (a : Opening R m) : Bool :=
  decide (a.path.map MerkleStep256.isRight = List.ofFn a.slot) &&
  verifyMerklePath256 H (H (encode a.value) a.salt) root a.path

@[expose] def check (w : Table R m) (coins : List R) (ds : List (Disclosure R m)) : Bool :=
  ds.all fun d => authenticated H encode root d.toOpening && svcs C w d.slot d.value coins d.rounds

@[expose] def calls (a : Opening R m) :=
  (encode a.value, a.salt) ::
  merkleInputs MerkleStep256.isRight MerkleStep256.sibling H (H (encode a.value) a.salt) a.path

omit [DecidableEq R] in
/-- Binding is local to the two actual compression traces. No global
injectivity assumption on a fixed-width hash is used. -/
theorem binding (injective : ∀ a b, encode a = encode b → a = b) (a b : Opening R m)
    (same : a.slot = b.slot) (ha : authenticated H encode root a = true)
    (hb : authenticated H encode root b = true) :
    a.value = b.value ∨ CollisionBetween H (calls H encode a) (calls H encode b) := by
  simp only [authenticated, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  have dirs := ha.1.trans ((congrArg List.ofFn same).trans hb.1.symm)
  rcases verifyMerklePath_binding_on_paths MerkleStep256.isRight MerkleStep256.sibling (· == ·)
      (fun _ _ : Hash256 => beq_iff_eq) H _ _ root _ _ dirs ha.2 hb.2 with eq | bad
  · by_cases h : encode a.value = encode b.value
    · exact .inl (injective _ _ h)
    · exact .inr ⟨_, _, _, _, List.mem_cons_self, List.mem_cons_self, .inl h, eq⟩
  · exact .inr (bad.mono (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ h => List.mem_cons_of_mem _ h))

/-- Every disclosed pair belongs to the authenticated issuer table. -/
theorem disclosedAttrs_subset_committedAttrs (injective : ∀ a b, encode a = encode b → a = b)
    (issuer : Slot m → Opening R m) (placed : ∀ i, (issuer i).slot = i)
    (committed : ∀ i, authenticated H encode root (issuer i) = true)
    (coins : List R) (ds : List (Disclosure R m))
    (accepted : check C H encode root (fun i => (issuer i).value) coins ds = true)
    (bindingOn : ∀ d ∈ ds, ¬ CollisionBetween H (calls H encode d.toOpening)
      (calls H encode (issuer d.slot))) :
    ∀ d ∈ ds, d.value = (issuer d.slot).value ∧
      svcs C (fun i => (issuer i).value) d.slot d.value coins d.rounds = true := by
  intro d hd
  simp only [check, List.all_eq_true, Bool.and_eq_true] at accepted
  have pair := accepted d hd
  exact ⟨(binding H encode root injective _ _ (placed d.slot).symm pair.1
    (committed _)).resolve_right (bindingOn d hd), pair.2⟩

theorem wrong_slot_rejected (w : Table R m) (coins : List R) (d : Disclosure R m)
    (ds : List (Disclosure R m)) (wrong : d.path.map MerkleStep256.isRight ≠ List.ofFn d.slot) :
    check C H encode root w coins (d :: ds) = false := by
  simp [check, authenticated, wrong]

end SmallWood

end Aurora.Protocol.Transport
