module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.BeltLatchWal
public import Aurora.Prob.FinProb.Distributions

/-!
# Forced inclusion and context-dependent commit votes

Boneh, Bünz, Nayak, Rotem and Shoup (2025/279), Figure 1 and §7.1.
The encryption label is fixed at submission. The decryption context includes the
entire proposed block. A certificate supplies both the outer identity key shares
and the encrypted inner shares. Reconstruction needs no subsequent message.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.CommitWithVote

open Aurora.Prelude (Hash256)
open Aurora.Prob.FinProb

abbrev Bytes := List UInt8

/-- Public identifiers refer to registered epoch encryption keys. -/
structure EpochKeys where
  genesis : Hash256
  later : Nat → Option Hash256

def EpochKeys.lookup (keys : EpochKeys) : Nat → Option Hash256
  | 0 => some keys.genesis
  | n+1 => keys.later n

structure Label where
  epoch : Nat
  keyId : Hash256
  request : Hash256
  deriving DecidableEq

structure Envelope where
  label : Label
  ciphertext : Bytes
  deriving DecidableEq

/-- The layer-one receipt identifies the submission independently of the
sequencer's eventual position in a block. A receipt can be used only once. -/
def force (keys : EpochKeys) (log : List Envelope) (e : Envelope) : Option (List Envelope) :=
  if keys.lookup e.label.epoch = some e.label.keyId ∧
      e.label.request ∉ log.map (fun x => x.label.request) then some (log ++ [e])
  else none

theorem force_genesis (keys : EpochKeys) (id : Hash256) (ct : Bytes) :
    let e : Envelope := ⟨⟨0,keys.genesis,id⟩,ct⟩
    force keys [] e = some [e] := by
  simp [force, EpochKeys.lookup]

theorem force_distinct (keys : EpochKeys) (x y : Envelope)
    (kx : keys.lookup x.label.epoch = some x.label.keyId)
    (ky : keys.lookup y.label.epoch = some y.label.keyId)
    (fresh : y.label.request ≠ x.label.request) :
    (force keys [] x).bind (fun log => force keys log y) = some [x,y] ∧
    force keys [x,y] x = none := by
  simp [force, kx, ky, fresh.symm]

structure Block where
  parent : Hash256
  height : Nat
  payload : List Envelope
  deriving DecidableEq

structure Context where
  block : Block
  entry : Envelope
  deriving DecidableEq

abbrev Seat (f : Nat) := Fin (3*f+1)
abbrev Shares (f : Nat) := List (Seat f × Bytes)

variable {f : Nat}

/-- The signed attachment contains no plaintext decryption share. -/
structure Vote (f : Nat) where
  voter : Seat f
  context : Context
  sealedShare : Bytes
  identityShare : Bytes
  signature : Bytes
  deriving DecidableEq

/-- Public algorithms. The vote verifier authenticates the voter, context
and both parts of the attachment, including its well-formedness proof. -/
structure Public (f : Nat) where
  encrypt : Label → Bytes → Hash256 → Bytes
  sealShare : Context → Bytes → Hash256 → Bytes
  verify : Vote f → Bool
  openShare : Context → Shares f → Bytes → Option Bytes
  combine : Envelope → Shares f → Option Bytes

/-- Collection of the local algorithms, used only for issuance and games. -/
structure Issuers (f : Nat) where
  partialShare : Envelope → Seat f → Bytes
  identity : Context → Seat f → Bytes
  /-- The signer also proves the relation using the private sealing randomness. -/
  sign : Seat f → Context → Bytes → Bytes → Hash256 → Bytes

def submit (p : Public f) (a : Label) (m : Bytes) (r : Hash256) : Envelope :=
  ⟨a,p.encrypt a m r⟩

def attach (p : Public f) (s : Issuers f) (c : Context) (i : Seat f)
    (inner : Bytes) (ρ : Hash256) : Vote f :=
  let ciphertext := p.sealShare c inner ρ
  let key := s.identity c i
  ⟨i,c,ciphertext,key,s.sign i c ciphertext key ρ⟩

def castVote (p : Public f) (s : Issuers f) (c : Context) (i : Seat f) (ρ : Hash256) :
    Vote f :=
  attach p s c i (s.partialShare c.entry i) ρ

def indexedShares (seats : List (Seat f)) (share : Seat f → Bytes) : Shares f :=
  seats.map fun i => (i,share i)

/-- Functional contracts for the two threshold primitives and validation.
Binding is needed on the accepted transcript, independently of the security
assumptions about the distributions of the sealed shares. -/
structure Correct (p : Public f) (s : Issuers f) : Prop where
  complete : ∀ c i ρ, p.verify (castVote p s c i ρ) = true
  binding : ∀ v : Vote f, p.verify v = true →
    v.identityShare = s.identity v.context v.voter ∧
      ∃ ρ, v.sealedShare = p.sealShare v.context (s.partialShare v.context.entry v.voter) ρ
  outer : ∀ (c : Context) (seats : List (Seat f)) (x : Bytes) (ρ : Hash256),
    seats.Nodup → 2*f+1 ≤ seats.length →
    p.openShare c (indexedShares seats (s.identity c)) (p.sealShare c x ρ) = some x
  inner : ∀ (a : Label) (m : Bytes) (r : Hash256) (seats : List (Seat f)),
    seats.Nodup → seats.length = f+1 →
    let e := submit p a m r
    p.combine e (indexedShares seats (s.partialShare e)) = some m

/-- The verifier receives the pending log from layer one. The complete log
must be the initial segment of the block in receipt order. -/
def certificate (p : Public f) (keys : EpochKeys) (log : List Envelope)
    (c : Context) (vs : List (Vote f)) : Bool :=
  decide (c.block.payload.take log.length = log ∧ c.entry ∈ c.block.payload ∧
    keys.lookup c.entry.label.epoch = some c.entry.label.keyId ∧
    2*f+1 ≤ vs.length ∧ (vs.map Vote.voter).Nodup) &&
    vs.all (fun v => decide (v.context = c) && p.verify v)

theorem certificate_exact (p : Public f) (keys : EpochKeys) (log : List Envelope)
    (c : Context) (vs : List (Vote f)) :
    certificate p keys log c vs = true ↔
    (c.block.payload.take log.length = log ∧ c.entry ∈ c.block.payload ∧
      keys.lookup c.entry.label.epoch = some c.entry.label.keyId ∧
      2*f+1 ≤ vs.length ∧ (vs.map Vote.voter).Nodup) ∧
    ∀ v ∈ vs, v.context = c ∧ p.verify v = true := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem forced_inclusion (p : Public f) (keys : EpochKeys) (log next : List Envelope)
    (e : Envelope) (c : Context) (vs : List (Vote f))
    (queued : force keys log e = some next)
    (ok : certificate p keys next c vs = true) : e ∈ c.block.payload := by
  have included := ((certificate_exact _ _ _ _ _).mp ok).1.1
  apply List.mem_of_mem_take (i := next.length)
  rw [included]
  unfold force at queued
  split at queued
  · cases queued
    exact List.mem_append_right _ List.mem_cons_self
  · contradiction

def selection (vs selected : List (Vote f)) : Bool :=
  decide (selected.length = f+1 ∧ (selected.map Vote.voter).Nodup) &&
    selected.all (fun v => decide (v ∈ vs))

def outerKeys (vs : List (Vote f)) : Shares f :=
  vs.map fun v => (v.voter, v.identityShare)

def recoverOne (p : Public f) (c : Context) (ks : Shares f) (v : Vote f) :
    Option (Seat f × Bytes) :=
  (p.openShare c ks v.sealedShare).map fun x => (v.voter, x)

/-- All inputs after the label and ciphertext come from the certificate. -/
def reconstruct (p : Public f) (keys : EpochKeys) (log : List Envelope)
    (c : Context) (vs selected : List (Vote f)) : Option Bytes :=
  if certificate p keys log c vs && selection vs selected then
    (selected.mapM (recoverOne p c (outerKeys vs))).bind (p.combine c.entry)
  else none

theorem reconstruct_any (p : Public f) (s : Issuers f) (law : Correct p s)
    (keys : EpochKeys) (log : List Envelope) (c : Context) (vs selected : List (Vote f))
    (a : Label) (m : Bytes) (r : Hash256) (enc : c.entry = submit p a m r)
    (qc : certificate p keys log c vs = true) (pick : selection vs selected = true) :
    reconstruct p keys log c vs selected = some m := by
  obtain ⟨⟨_,_,_,enough,unique⟩, valid⟩ := (certificate_exact _ _ _ _ _).mp qc
  have sel := pick
  simp only [selection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at sel
  obtain ⟨⟨size,distinct⟩,member⟩ := sel
  have keysEq : outerKeys vs = indexedShares (vs.map Vote.voter) (s.identity c) := by
    rw [outerKeys, indexedShares, List.map_map]
    apply List.map_eq_map_iff.mpr
    intro v hv
    obtain ⟨same,ok⟩ := valid v hv
    have key := (law.binding v ok).1
    rw [same] at key
    exact congrArg (fun k => (v.voter,k)) key
  have one (v : Vote f) (hv : v ∈ vs) :
      recoverOne p c (outerKeys vs) v = some (v.voter, s.partialShare c.entry v.voter) := by
    obtain ⟨same,ok⟩ := valid v hv
    obtain ⟨ρ,sealedEq⟩ := (law.binding v ok).2
    rw [same] at sealedEq
    rw [recoverOne, keysEq, sealedEq, law.outer c _ _ ρ unique (by simpa only [List.length_map] using enough)]
    rfl
  have all (xs : List (Vote f)) (sub : ∀ v ∈ xs, v ∈ vs) :
      xs.mapM (recoverOne p c (outerKeys vs)) =
        some (indexedShares (xs.map Vote.voter) (s.partialShare c.entry)) := by
    induction xs with
    | nil => rfl
    | cons v rest ih =>
      rw [List.mapM_cons, one v (sub v List.mem_cons_self),
        ih (fun w hw => sub w (List.mem_cons_of_mem _ hw))]
      rfl
  rw [reconstruct, qc, pick, Bool.true_and, ite_eq_left rfl, all selected member]
  change p.combine c.entry (indexedShares (selected.map Vote.voter) (s.partialShare c.entry)) = _
  rw [enc]
  exact law.inner a m r _ distinct (by simpa only [List.length_map] using size)

/-- A canonical subset exists for every accepted certificate. -/
theorem commit_no_extra_round (p : Public f) (s : Issuers f) (law : Correct p s)
    (keys : EpochKeys) (log : List Envelope) (c : Context) (vs : List (Vote f))
    (a : Label) (m : Bytes) (r : Hash256) (enc : c.entry = submit p a m r)
    (qc : certificate p keys log c vs = true) :
    reconstruct p keys log c vs (vs.take (f+1)) = some m := by
  obtain ⟨_,_,_,enough,unique⟩ := ((certificate_exact _ _ _ _ _).mp qc).1
  apply reconstruct_any p s law keys log c vs _ a m r enc qc
  simp only [selection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.map_take,
    List.length_take]
  exact ⟨⟨Nat.min_eq_left (by omega),unique.sublist (List.take_sublist _ _)⟩,
    fun _ h => List.mem_of_mem_take h⟩

/-- Issuance completeness for any distinct committee, including all
attachments created before a certificate was observed. -/
theorem certificate_of_votes (p : Public f) (s : Issuers f) (law : Correct p s)
    (keys : EpochKeys) (log : List Envelope) (c : Context)
    (seats : List (Seat f)) (coins : Seat f → Hash256)
    (forced : c.block.payload.take log.length = log) (included : c.entry ∈ c.block.payload)
    (current : keys.lookup c.entry.label.epoch = some c.entry.label.keyId)
    (enough : 2*f+1 ≤ seats.length) (unique : seats.Nodup) :
    certificate p keys log c (seats.map fun i => castVote p s c i (coins i)) = true := by
  apply (certificate_exact _ _ _ _ _).mpr
  refine ⟨⟨forced,included,current,by rwa [List.length_map],?_⟩,?_⟩
  · rw [List.map_map]
    change (seats.map id).Nodup
    rwa [List.map_id]
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨rfl,law.complete _ _ _⟩

/-! ## Passive observation

One stake unit is one registered seat. Count the union of corrupted seats
and visible voters separately in each block. A local collector can lag this
union. The commit inclusion condition in §7.1.1 concerns eventual inclusion.
-/

abbrev Schedule (f : Nat) := List (Seat f × Block)

def controlled (bad : Seat f → Bool) := (List.finRange (3*f+1)).filter bad

def honestStake (bad : Seat f → Bool) :=
  ((List.finRange (3*f+1)).filter (fun i => !bad i)).length

def seen (events : Schedule f) (b : Block) (i : Seat f) : Bool :=
  decide ((i,b) ∈ events)

def effective (bad : Seat f → Bool) (events : Schedule f) (b : Block) :=
  (List.finRange (3*f+1)).filter fun i => bad i || seen events b i

def honestVotes (bad : Seat f → Bool) (events : Schedule f) (b : Block) :=
  (List.finRange (3*f+1)).filter fun i => !bad i && seen events b i

private theorem split_count {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter fun x => p x || q x).length =
      (xs.filter p).length + (xs.filter fun x => !p x && q x).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.filter_cons, hp, hq, Bool.not_true, Bool.not_false,
        Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem stake_bound (bad : Seat f → Bool) (high : 2*f < honestStake bad) :
    (controlled bad).length < f+1 := by
  have eq := split_count (List.finRange (3*f+1)) bad (fun _ => true)
  have all : (List.finRange (3*f+1)).filter (fun _ => true) = List.finRange (3*f+1) :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [Bool.or_true, Bool.and_true, all, List.length_finRange] at eq
  change 3*f+1 = (controlled bad).length + honestStake bad at eq
  omega

/-- An effective quorum in a block is exactly enough honest votes once the controlled seats are
counted: the honest-vote count the §7.1.1 inclusion condition asks for. -/
theorem effective_quorum_iff (bad : Seat f → Bool) (events : Schedule f) (b : Block) :
    2*f+1 ≤ (effective bad events b).length ↔
      3*f+1 - f - (controlled bad).length ≤ (honestVotes bad events b).length := by
  unfold effective controlled honestVotes
  rw [split_count]
  omega

/-- Ideal disclosure for one ciphertext in a block. A compromised key
always yields the corresponding inner share, even when the seat abstains. -/
def disclosed (bad : Seat f → Bool) (events : Schedule f) (b : Block) :=
  let eligible := effective bad events b
  if 2*f+1 ≤ eligible.length then eligible else controlled bad

theorem before_quorum (bad : Seat f → Bool) (events : Schedule f) (b : Block)
    (high : 2*f < honestStake bad)
    (early : (effective bad events b).length < 2*f+1) :
    disclosed bad events b = controlled bad ∧ (disclosed bad events b).length < f+1 := by
  have h : disclosed bad events b = controlled bad := ite_eq_right (Nat.not_le_of_gt early)
  exact ⟨h, by rw [h]; exact stake_bound bad high⟩

/-- A four-seat trace with one exposed key. A second honest vote makes the
effective quorum even if a collector has yet to receive the corrupt vote. -/
theorem four_seats (b : Block) :
    let bad := fun i : Seat 1 => decide (i.val = 0)
    honestStake bad = 3 ∧ (disclosed bad [(1,b)] b).length = 1 ∧
    (effective bad [(1,b),(2,b)] b).length = 3 := by
  have one (i : Seat 1) : seen [(1,b)] b i = decide (i = 1) := by
    simp only [seen, List.mem_singleton, Prod.mk.injEq, and_true]
  have two (i : Seat 1) : seen [(1,b),(2,b)] b i = decide (i = 1 ∨ i = 2) := by
    simp only [seen, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true]
  simp only [disclosed, effective, one, two]
  decide

/-- The passive view contains the ciphertext, every attachment and the
local capabilities of each compromised issuer. -/
structure View (f : Nat) where
  algorithms : Public f
  challenge : Envelope
  votes : List (Vote f)
  localState : Seat f → Option ((Envelope → Bytes) × (Context → Bytes) ×
    (Context → Bytes → Bytes → Hash256 → Bytes))

/-- The proof simulator has its own simulated public parameters. Only
its verifier is public. Its private proof generation algorithm is never
given to the observer, including on compromise of a signing seat. -/
structure ProofSimulation (f : Nat) where
  verify : Vote f → Bool
  proveAndSign : Seat f → Context → Bytes → Bytes → Hash256 → Bytes

structure Tape (f : Nat) where
  algorithms : Public f
  issuers : Issuers f
  simulation : ProofSimulation f
  encryption : Hash256
  wrapping : Seat f → Block → Hash256

/-- The hybrid replaces only honest inner shares by public fixed-width
dummy strings. A repeated vote for a block retransmits the same attachment. -/
def observe (bad : Seat f → Bool) (schedule : Envelope → Schedule f)
    (a : Label) (dummy m : Bytes) (replace : Bool) (t : Tape f) : View f :=
  let e := submit t.algorithms a m t.encryption
  let s := t.issuers
  let p := if replace then {t.algorithms with verify := t.simulation.verify} else t.algorithms
  let votes := (schedule e).map fun (i,b) =>
    if replace && !bad i then
      attach p {s with sign := t.simulation.proveAndSign} ⟨b,e⟩ i dummy (t.wrapping i b)
    else castVote p s ⟨b,e⟩ i (t.wrapping i b)
  let localState := fun i => if bad i then some
    (fun x => s.partialShare x i, fun c => s.identity c i, s.sign i) else none
  ⟨p,e,votes,localState⟩

def experiment (coins : SampleDist (Tape f)) (bad : Seat f → Bool)
    (schedule : Envelope → Schedule f) (a : Label) (dummy : Bytes)
    (observer : View f → Bool) (m : Bytes) (replace : Bool) : SampleDist Bool :=
  coins.map fun t => observer (observe bad schedule a dummy m replace t)

/-- Conditional single-challenge bound for the complete passive view.
The two outer hybrids charge both identity encryption and simulation of
the well-formedness proofs on same-width dummy shares. The middle hybrid
uses only the compromised inner keys. The computational bounds are for
the specified observer and the supplied joint setup distribution.

The three hops are hypotheses about this experiment itself, not reductions
to games of the primitives; what is proved is that they compose (the
triangle inequality) and that the stake premise gives the middle hop its
fewer-than-`f+1` compromised inner keys. -/
theorem passive_confidentiality (coins : SampleDist (Tape f)) (bad : Seat f → Bool)
    (schedule : Envelope → Schedule f) (a : Label) (dummy : Bytes)
    (observer : View f → Bool) (x y : Bytes) (εSealSim εPke : QProb)
    (same : x.length = y.length) (high : 2*f < honestStake bad)
    (early : ∀ e b, (effective bad (schedule e) b).length < 2*f+1)
    (sealSecurity : ∀ m bit,
      (∀ e b, (effective bad (schedule e) b).length < 2*f+1) →
      QProb.le (SampleDist.tv (experiment coins bad schedule a dummy observer m bit)
        (experiment coins bad schedule a dummy observer m (!bit))) εSealSim)
    (baseSecurity : ∀ (u v : Bytes), u.length = v.length → (controlled bad).length < f+1 →
      QProb.le (SampleDist.tv (experiment coins bad schedule a dummy observer u true)
        (experiment coins bad schedule a dummy observer v true)) εPke) :
    (∀ e b, (disclosed bad (schedule e) b).length < f+1) ∧
    QProb.le (SampleDist.tv (experiment coins bad schedule a dummy observer x false)
      (experiment coins bad schedule a dummy observer y false))
      (QProb.add εSealSim (QProb.add εPke εSealSim)) := by
  let run := experiment coins bad schedule a dummy observer
  refine ⟨fun e b => (before_quorum bad _ _ high (early e b)).2, ?_⟩
  exact QProb.le_trans (sampleDistTv_triangle (run x false) (run x true) (run y false))
    (QProb.add_le_add (sealSecurity x false early)
      (QProb.le_trans (sampleDistTv_triangle (run x true) (run y true) (run y false))
        (QProb.add_le_add (baseSecurity x y same (stake_bound bad high))
          (sealSecurity y true early))))

end Aurora.Protocol.CustodyAndSettlement.CommitWithVote
end
