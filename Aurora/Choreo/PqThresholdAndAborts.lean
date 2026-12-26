module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.Core
public import Aurora.Choreo.PqThresholdAndAborts.Branching
public import Aurora.Choreo.PqThresholdAndAborts.Rejection
public import Aurora.Choreo.PqThresholdAndAborts.SpecialSoundness
public import Aurora.Protocol.Custody.AuthmeshKem

/-!
# Threshold responses with bounded rejection

The public equation uses full commitments over the negacyclic module. Each
quorum supplies additive public contributions for its signing key. The hash
is specialized to the public context and message. The fixed-shift sampling
law concerns the response channel alone. Neither that law nor the exact
linear equation models rounding, hints or a second secret component.

A selection identifies its sender. Blame is relative to the authenticated
record from that sender. A rejection has no response field and is never
evidence of misbehavior. Progress within an attempt is distinct from
eventual signing across attempts.

Shares can be checked at the verifier radius or at that radius divided by
the roster size. The roster fixes one rule before any commitment. Under the
divided radius the aggregate of passing shares fits the verifier radius, so
a round asks for a retry only when a seat sent nothing.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Choreo

open Aurora.Proof.LatticeBackends
open Aurora.Proof.MBP

variable {t N κ n d q γ β : Nat}

private theorem mul_add_coeff (a x y : NegacyclicElem d) (k : Fin d) :
    negacyclicMul a (negacyclicAdd x y) k = negacyclicMul a x k + negacyclicMul a y k := by
  have eq : negacyclicSub (negacyclicAdd x y) y = x := funext fun _ => Int.add_sub_cancel _ _
  have sub := negacyclicMul_sub_right a (negacyclicAdd x y) y k
  rw [eq] at sub
  exact Int.sub_eq_iff_eq_add.mp sub.symm

private theorem raw_add_coeff (A : ModuleSisMatrix κ n d)
    (x y : Fin n → NegacyclicElem d) (i : Fin κ) (k : Fin d) :
    rawSis A (vecAdd x y) i k = rawSis A x i k + rawSis A y i k := by
  have eq : vecSub (vecAdd x y) y = x := funext fun _ => funext fun _ => Int.add_sub_cancel _ _
  have sub := rawSis_vecSub A (vecAdd x y) y i k
  rw [eq] at sub
  exact Int.sub_eq_iff_eq_add.mp sub.symm

/-- A share is sent in its entirety or erased in its entirety. -/
def pqShare (γ β : Nat) (c : NegacyclicElem d) (s y : Fin n → NegacyclicElem d) :
    Option (Fin n → NegacyclicElem d) :=
  let z := vecAdd y (vecRingScale c s)
  if vecInfNorm z ≤ γ - β then some z else none

/-- Every component must pass the same box test as the scalar oracle. -/
theorem pqShare_iff (c : NegacyclicElem d) (s y z : Fin n → NegacyclicElem d) :
    pqShare γ β c s y = some z ↔
    ∀ i, pqResponse γ β (negacyclicMul c (s i)) (y i) = some (z i) := by
  simp only [pqShare, pqResponse, vecInfNorm, finMaxNat_le_iff, vecAdd, vecRingScale]
  constructor
  · split
    · rename_i pass
      intro h i
      rw [ite_eq_left (pass i)]
      exact congrArg some (congrFun (Option.some.inj h) i)
    · intro h; cases h
  · intro h
    have pass (i : Fin n) : infNorm (negacyclicAdd (y i) (negacyclicMul c (s i))) ≤ γ - β := by
      have hi := h i
      split at hi
      · assumption
      · cases hi
    rw [ite_eq_left pass]
    apply congrArg some
    funext i
    have hi := h i
    rw [ite_eq_left (pass i)] at hi
    exact Option.some.inj hi

/-- The seat draws its mask at radius `ρ + β` and releases a response only inside the box of
radius `ρ`. The mask radius exceeds the seat's own shift bound by exactly the share radius. -/
def pqShareGriefFree (ρ β : Nat) (c : NegacyclicElem d) (s y : Fin n → NegacyclicElem d) :
    Option (Fin n → NegacyclicElem d) :=
  pqShare (ρ + β) β c s y

theorem pqShareGriefFree_iff (ρ β : Nat) (c : NegacyclicElem d)
    (s y z : Fin n → NegacyclicElem d) :
    pqShareGriefFree ρ β c s y = some z ↔
      vecAdd y (vecRingScale c s) = z ∧ vecInfNorm z ≤ ρ := by
  unfold pqShareGriefFree pqShare
  dsimp only
  rw [Nat.add_sub_cancel]
  constructor
  · intro h
    split at h
    · rename_i pass
      cases h
      exact ⟨rfl, pass⟩
    · cases h
  · rintro ⟨rfl, pass⟩
    exact if_pos pass

/-- Each coordinate is the scalar sampler with mask radius `ρ + β`. -/
theorem pqShareGriefFree_coordinates (ρ β : Nat) (c : NegacyclicElem d)
    (s y z : Fin n → NegacyclicElem d) :
    pqShareGriefFree ρ β c s y = some z ↔
      ∀ i, pqResponse (ρ + β) β (negacyclicMul c (s i)) (y i) = some (z i) :=
  pqShare_iff c s y z

/-- The fixed-shift law at the smaller box. An accepted coordinate is uniform on the box of
radius `ρ` for every shift bounded by `β`. The smaller box is paid for in refusals: of the
`(2(ρ+β)+1)^d` masks, all but `(2ρ+1)^d` are refused. -/
theorem pqShareGriefFree_coordinate_law {ρ β : Nat} (c s : NegacyclicElem d)
    (hs : infNorm (negacyclicMul c s) ≤ β) :
    (Aurora.Prob.FinProb.SampleDist.tv
      (pqAccepted (ρ + β) β (negacyclicMul c s) (Nat.le_add_left β ρ) hs)
      (pqUniformBox d ρ)).num = 0 ∧
    ((pqAttempt (ρ + β) β (negacyclicMul c s)).probOf Option.isNone).num =
      (2*(ρ+β)+1)^d - (2*ρ+1)^d := by
  have h := rejectionSample_uniform_on_accept_box c s (Nat.le_add_left β ρ) hs
  rw [Nat.add_sub_cancel] at h
  exact h

/-- The enrolled contributions can already incorporate the coefficients
for the active set. The key checked at the end is their sum. -/
structure PqSetup (t N κ n d : Nat) where
  Q : Quorum t N
  q : Nat
  γ : Nat
  β : Nat
  positive : 0 < q
  margin : β ≤ γ
  A : ModuleSisMatrix κ n d
  key : Fin N → Fin κ → NegacyclicElem d
  hash : (Fin κ → NegacyclicElem d) → NegacyclicElem d

/-- The verifier radius divided evenly over the roster. -/
def PqSetup.shareRadius (p : PqSetup t N κ n d) : Nat := (p.γ - p.β) / p.Q.seats.length

theorem PqSetup.roster_shareRadius_le (p : PqSetup t N κ n d) :
    p.Q.seats.length * p.shareRadius ≤ p.γ - p.β :=
  Nat.mul_div_le _ _

structure PqRound (t N κ n d : Nat) extends PqSetup t N κ n d where
  commit : Fin N → Fin κ → NegacyclicElem d
  reply : Fin N → Option (Fin n → NegacyclicElem d)

namespace PqRound

variable (r : PqRound t N κ n d)

def sum (f : Fin N → Fin n → NegacyclicElem d) : List (Fin N) → Fin n → NegacyclicElem d
  | [] => fun _ => negacyclicZero d
  | j :: js => vecAdd (f j) (sum f js)

def publicKey := sum r.key r.Q.seats
def commitment := sum r.commit r.Q.seats
def challenge := r.hash r.commitment
def responds (j : Fin N) := (r.reply j).isSome

/-- This candidate is released only after all seats have supplied a share. -/
def response := sum (fun j => (r.reply j).getD (fun _ => negacyclicZero d)) r.Q.seats

def valid (j : Fin N) (z : Fin n → NegacyclicElem d) : Prop :=
  PqValid r.q (r.γ - r.β) r.A (r.key j) (r.commit j) r.challenge z

def bad (j : Fin N) : Bool :=
  match r.reply j with
  | none => false
  | some z => !decide (PqValid r.q (r.γ - r.β) r.A (r.key j) (r.commit j) r.challenge z)

def ready : Bool :=
  r.Q.seats.all r.responds && decide (vecInfNorm r.response ≤ r.γ - r.β)

def result := r.Q.verdict r.bad r.ready
def tape := r.Q.guards r.responds r.bad r.ready
def events := r.Q.choreo.trace r.tape

/-- Evidence consists of the transmitted response and a failed public check. -/
def Evidence (j : Fin N) : Prop :=
  ∃ z, r.reply j = some z ∧ ¬ r.valid j z

theorem bad_iff (j : Fin N) : r.bad j = true ↔ r.Evidence j := by
  cases h : r.reply j <;> simp [bad, Evidence, h, valid]

/-- An honest seat holds a preimage of its enrolled key, commits to its
mask before the challenge and applies the rejection rule to its response. -/
def Honest (j : Fin N) : Prop :=
  ∃ s y, r.key j = commitSis r.q r.A s ∧ r.commit j = commitSis r.q r.A y ∧
    r.reply j = pqShare r.γ r.β r.challenge s y

/-- The response of a seat that knows its key and mask satisfies the public equation. -/
private theorem share_congruence (s y : Fin n → NegacyclicElem d) (i : Fin κ) (k : Fin d) :
    (r.q : Int) ∣ rawSis r.A (vecAdd y (vecRingScale r.challenge s)) i k -
      (commitSis r.q r.A y i k + negacyclicMul r.challenge (commitSis r.q r.A s i) k) := by
  rw [raw_add_coeff, rawSis_vecRingScale]
  have h₁ := centerMod_dvd_diff r.q (rawSis r.A y i k)
  have h₂ := negacyclicMul_congr_mod (q := (r.q : Int)) r.challenge (rawSis r.A s i)
    (commitSis r.q r.A s i) (fun l => centerMod_dvd_diff r.q _) k
  have swap (a b u v : Int) : a + b - (u + v) = (a - u) + (b - v) := by omega
  rw [swap]
  exact Int.dvd_add h₁ h₂

theorem honest_no_evidence {j : Fin N} (honest : r.Honest j) : ¬ r.Evidence j := by
  obtain ⟨s,y,key,mask,reply⟩ := honest
  rintro ⟨z,hz,badShare⟩
  rw [reply, pqShare] at hz
  dsimp only at hz
  split at hz
  · rename_i bound
    cases hz
    apply badShare
    refine ⟨bound, fun i k => ?_⟩
    rw [key, mask]
    exact r.share_congruence s y i k
  · cases hz

private theorem sum_eqn (A : ModuleSisMatrix κ n d) (c : NegacyclicElem d)
    (u w : Fin N → Fin κ → NegacyclicElem d) (z : Fin N → Fin n → NegacyclicElem d)
    (js : List (Fin N))
    (ok : ∀ j ∈ js, ∀ i k, (q : Int) ∣ rawSis A (z j) i k -
      (w j i k + negacyclicMul c (u j i) k)) (i : Fin κ) (k : Fin d) :
    (q : Int) ∣ rawSis A (sum z js) i k -
      (sum w js i k + negacyclicMul c (sum u js i) k) := by
  induction js with
  | nil =>
    let v : Fin n → NegacyclicElem d := fun _ => negacyclicZero d
    have zero : v = vecSub v v := funext fun _ => funext fun _ => (Int.sub_self 0).symm
    have zz : negacyclicZero d = negacyclicSub c c := funext fun _ => (Int.sub_self _).symm
    change (q : Int) ∣ rawSis A v i k - (0 + negacyclicMul c (negacyclicZero d) k)
    rw [zero, rawSis_vecSub, zz, negacyclicMul_sub_right, Int.sub_self, Int.sub_self]
    exact Int.dvd_zero _
  | cons j js ih =>
    have h := Int.dvd_add (ok j (.head _) i k) (ih (fun l hl => ok l (.tail _ hl)))
    rw [sum, sum, sum, raw_add_coeff, vecAdd, vecAdd, mul_add_coeff, negacyclicAdd]
    have swap (a b x y u v : Int) :
        a + b - (x + y + (u + v)) = (a - (x + u)) + (b - (y + v)) := by omega
    rw [swap]
    exact h

theorem fault_iff (j : Fin N) :
    r.result = .fault j ↔ r.Evidence j ∧
      ∃ pre post, r.Q.seats = pre ++ j :: post ∧ ∀ i ∈ pre, ¬ r.Evidence i := by
  rw [result, Quorum.verdict_fault_iff]
  simp only [← r.bad_iff, Bool.not_eq_true]

theorem fault_sound (j : Fin N) (h : r.result = .fault j) :
    j ∈ r.Q.seats ∧ r.Evidence j ∧ ¬ r.Honest j := by
  obtain ⟨ev,pre,post,eq,_⟩ := (r.fault_iff j).mp h
  exact ⟨by simp [eq], ev, fun honest => r.honest_no_evidence honest ev⟩

theorem signed_iff : r.result = .signed ↔
    (∀ j ∈ r.Q.seats, ¬ r.Evidence j) ∧
    (∀ j ∈ r.Q.seats, r.responds j = true) ∧ vecInfNorm r.response ≤ r.γ - r.β := by
  have h : r.result = .signed ↔ r.Q.firstBad r.bad = none ∧ r.ready = true := by
    unfold result Quorum.verdict
    cases r.Q.firstBad r.bad <;> cases r.ready <;> simp
  rw [h, Quorum.firstBad_none_iff]
  simp only [← r.bad_iff, Bool.not_eq_true, ready, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]

theorem retry_iff : r.result = .retry ↔ (∀ j ∈ r.Q.seats, ¬ r.Evidence j) ∧
    ((∃ j ∈ r.Q.seats, r.reply j = none) ∨ r.γ - r.β < vecInfNorm r.response) := by
  have h : r.result = .retry ↔ r.Q.firstBad r.bad = none ∧ r.ready = false := by
    unfold result Quorum.verdict
    cases r.Q.firstBad r.bad <;> cases r.ready <;> simp
  rw [h, Quorum.firstBad_none_iff]
  simp only [← r.bad_iff, Bool.not_eq_true, ready, Bool.and_eq_false_iff, List.all_eq_false,
    responds, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, decide_eq_false_iff_not,
    Nat.not_le]

/-- With no evidence on the roster, every share that was sent passes its own check. -/
private theorem sent_valid (clean : ∀ j ∈ r.Q.seats, ¬ r.Evidence j)
    (sent : ∀ j ∈ r.Q.seats, r.responds j = true) (j : Fin N) (hj : j ∈ r.Q.seats) :
    r.valid j ((r.reply j).getD (fun _ => negacyclicZero d)) := by
  have present := sent j hj
  unfold responds at present
  cases h : r.reply j with
  | none => simp [h] at present
  | some z =>
    have good : ¬ r.bad j = true := fun hb => clean j hj ((r.bad_iff j).mp hb)
    have hv : r.valid j z := by simpa [bad, h, valid] using good
    simp only [Option.getD_some]
    exact hv

/-- The aggregate congruence follows by addition of the individual checks.
The aggregate bound requires a separate test even when every share passes. -/
theorem signed_valid (signed : r.result = .signed) :
    PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response := by
  obtain ⟨clean, sent, small⟩ := r.signed_iff.mp signed
  exact ⟨small, sum_eqn r.A r.challenge r.key r.commit
    (fun j => (r.reply j).getD (fun _ => negacyclicZero d)) r.Q.seats
    fun j hj => (r.sent_valid clean sent j hj).2⟩

private theorem sum_norm_le (z : Fin N → Fin n → NegacyclicElem d) (B : Nat) (js : List (Fin N))
    (small : ∀ j ∈ js, vecInfNorm (z j) ≤ B) : vecInfNorm (sum z js) ≤ js.length * B := by
  induction js with
  | nil =>
    exact (finMaxNat_le_iff _).mpr fun _ => (finMaxNat_le_iff _).mpr fun _ => Nat.zero_le _
  | cons j js ih =>
    have head := small j (.head _)
    have tail := ih fun l hl => small l (.tail _ hl)
    rw [sum, List.length_cons, Nat.succ_mul]
    refine (finMaxNat_le_iff _).mpr fun i => (finMaxNat_le_iff _).mpr fun k => ?_
    have a : (z j i k).natAbs ≤ B :=
      (finMaxNat_le_iff _).mp ((finMaxNat_le_iff _).mp head i) k
    have b : (sum z js i k).natAbs ≤ js.length * B :=
      (finMaxNat_le_iff _).mp ((finMaxNat_le_iff _).mp tail i) k
    exact Nat.le_trans (Int.natAbs_add_le (z j i k) (sum z js i k)) (by omega)

/-- Shares that pass their checks keep the aggregate within the roster size times the share
radius. -/
theorem response_le_roster (clean : ∀ j ∈ r.Q.seats, ¬ r.Evidence j)
    (sent : ∀ j ∈ r.Q.seats, r.responds j = true) :
    vecInfNorm r.response ≤ r.Q.seats.length * (r.γ - r.β) :=
  sum_norm_le _ _ _ fun j hj => (r.sent_valid clean sent j hj).1

/-- **The retry that names no seat and has no empty rejection is aggregate overflow, and it
needs two seats.** When every seat sends a share and the round still asks for a retry, every
share passed its check, the aggregate lies strictly above the share radius and at most the
roster size times it, and the aggregate satisfies the verification equation at that larger
radius. A one-seat roster never retries this way. The overflow leaves no evidence, so a seat
that provokes it with a valid share is not named: only a verifier radius of `|Q| (γ - β)`, or
a share radius of `(γ - β) / |Q|`, removes this branch. -/
theorem retry_overflow_window (again : r.result = .retry)
    (sent : ∀ j ∈ r.Q.seats, r.responds j = true) :
    (∀ j ∈ r.Q.seats, r.valid j ((r.reply j).getD (fun _ => negacyclicZero d))) ∧
    r.γ - r.β < vecInfNorm r.response ∧
    vecInfNorm r.response ≤ r.Q.seats.length * (r.γ - r.β) ∧
    2 ≤ r.Q.seats.length ∧
    PqValid r.q (r.Q.seats.length * (r.γ - r.β)) r.A r.publicKey r.commitment r.challenge
      r.response := by
  obtain ⟨clean, cause⟩ := r.retry_iff.mp again
  have over : r.γ - r.β < vecInfNorm r.response := by
    rcases cause with ⟨j, hj, silent⟩ | over
    · have present := sent j hj
      rw [responds, silent] at present
      cases present
    · exact over
  have bound := r.response_le_roster clean sent
  refine ⟨r.sent_valid clean sent, over, bound, ?_, bound,
    sum_eqn r.A r.challenge r.key r.commit
      (fun j => (r.reply j).getD (fun _ => negacyclicZero d)) r.Q.seats
      fun j hj => (r.sent_valid clean sent j hj).2⟩
  apply Nat.lt_of_not_le
  intro one
  have cap := Nat.mul_le_mul_right (r.γ - r.β) one
  rw [Nat.one_mul] at cap
  omega

/-- The aggregate is made available only on the signing branch. -/
def signature : Option ((Fin κ → NegacyclicElem d) × NegacyclicElem d ×
    (Fin n → NegacyclicElem d)) :=
  if r.result = .signed then some (r.commitment, r.challenge, r.response) else none

theorem signature_valid {w : Fin κ → NegacyclicElem d} {c : NegacyclicElem d}
    {z : Fin n → NegacyclicElem d} (h : r.signature = some (w,c,z)) :
    c = r.hash w ∧ PqValid r.q (r.γ - r.β) r.A r.publicKey w c z := by
  unfold signature at h
  split at h
  · rename_i signed
    cases h
    exact ⟨rfl, r.signed_valid signed⟩
  · cases h

/-- With retry excluded, exactly the signature or an accountable seat remains. -/
theorem terminal (finished : r.result ≠ .retry) :
    (r.signature = some (r.commitment,r.challenge,r.response) ∧
      PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response) ∨
    ∃ j ∈ r.Q.seats, r.result = .fault j ∧ r.Evidence j ∧ ¬ r.Honest j := by
  cases h : r.result with
  | signed => exact .inl ⟨by rw [signature, ite_eq_left h], r.signed_valid h⟩
  | retry => exact (finished h).elim
  | fault j =>
    obtain ⟨mem,ev,ne⟩ := r.fault_sound j h
    exact .inr ⟨j,mem,rfl,ev,ne⟩

/-! ### Shares checked at the divided radius

Each share is tested against `shareRadius`. The final signature is still tested against the
verifier radius `γ - β`, and `ready` is the same guard as before. A seat that follows the
verifier-radius rule can send a share outside the smaller box and is then named: the roster
has to agree on this rule before the round. -/

def griefFreeBad (j : Fin N) : Bool :=
  match r.reply j with
  | none => false
  | some z => !decide (PqValid r.q r.shareRadius r.A (r.key j) (r.commit j) r.challenge z)

def griefFreeResult := r.Q.verdict r.griefFreeBad r.ready
def griefFreeTape := r.Q.guards r.responds r.griefFreeBad r.ready
def griefFreeEvents := r.Q.choreo.trace r.griefFreeTape

/-- The transmitted response fails the public check at the divided radius. -/
def GriefFreeEvidence (j : Fin N) : Prop :=
  ∃ z, r.reply j = some z ∧
    ¬ PqValid r.q r.shareRadius r.A (r.key j) (r.commit j) r.challenge z

theorem griefFreeBad_iff (j : Fin N) : r.griefFreeBad j = true ↔ r.GriefFreeEvidence j := by
  cases h : r.reply j <;> simp [griefFreeBad, GriefFreeEvidence, h]

/-- Every seat named at the verifier radius is also named at the divided radius. -/
theorem evidence_griefFree {j : Fin N} (ev : r.Evidence j) : r.GriefFreeEvidence j := by
  obtain ⟨z,hz,no⟩ := ev
  exact ⟨z,hz,fun ok => no ⟨Nat.le_trans ok.1 (Nat.div_le_self _ _), ok.2⟩⟩

/-- The seat knows its key and mask and releases a response only inside the divided box. -/
def GriefFreeHonest (j : Fin N) : Prop :=
  ∃ s y, r.key j = commitSis r.q r.A s ∧ r.commit j = commitSis r.q r.A y ∧
    r.reply j = pqShareGriefFree r.shareRadius r.β r.challenge s y

theorem griefFreeHonest_no_evidence {j : Fin N} (honest : r.GriefFreeHonest j) :
    ¬ r.GriefFreeEvidence j := by
  obtain ⟨s,y,key,mask,reply⟩ := honest
  rintro ⟨z,hz,badShare⟩
  rw [reply] at hz
  obtain ⟨rfl, small⟩ := (pqShareGriefFree_iff _ _ _ _ _ _).mp hz
  apply badShare
  refine ⟨small, fun i k => ?_⟩
  rw [key, mask]
  exact r.share_congruence s y i k

private theorem verdict_signed_iff (Q : Quorum t N) (bad : Fin N → Bool) (ready : Bool) :
    Q.verdict bad ready = .signed ↔ Q.firstBad bad = none ∧ ready = true := by
  unfold Quorum.verdict
  cases Q.firstBad bad <;> cases ready <;> simp

private theorem verdict_retry_iff (Q : Quorum t N) (bad : Fin N → Bool) (ready : Bool) :
    Q.verdict bad ready = .retry ↔ Q.firstBad bad = none ∧ ready = false := by
  unfold Quorum.verdict
  cases Q.firstBad bad <;> cases ready <;> simp

private theorem griefFree_clean_iff :
    r.Q.firstBad r.griefFreeBad = none ↔ ∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j := by
  rw [Quorum.firstBad_none_iff]
  simp only [← r.griefFreeBad_iff, Bool.not_eq_true]

private theorem griefFree_sent_valid (clean : ∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j)
    (sent : ∀ j ∈ r.Q.seats, r.responds j = true) (j : Fin N) (hj : j ∈ r.Q.seats) :
    PqValid r.q r.shareRadius r.A (r.key j) (r.commit j) r.challenge
      ((r.reply j).getD (fun _ => negacyclicZero d)) := by
  have present := sent j hj
  unfold responds at present
  cases h : r.reply j with
  | none => simp [h] at present
  | some z =>
    have good : ¬ r.griefFreeBad j = true :=
      fun hb => clean j hj ((r.griefFreeBad_iff j).mp hb)
    have hv : PqValid r.q r.shareRadius r.A (r.key j) (r.commit j) r.challenge z := by
      simpa [griefFreeBad, h] using good
    simp only [Option.getD_some]
    exact hv

/-- **A full round of responses with no named seat signs.** When every seat sends a share
and none fails the divided-radius check, the aggregate is within the roster size times the
share radius, which is within the verifier radius. The round is ready, the verdict is
`signed`, and the aggregate verifies at the unmodified radius `γ - β`. -/
theorem griefFree_all_sent_signs (sent : ∀ j ∈ r.Q.seats, r.responds j = true)
    (clean : ∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j) :
    vecInfNorm r.response ≤ r.Q.seats.length * r.shareRadius ∧
    r.Q.seats.length * r.shareRadius ≤ r.γ - r.β ∧
    r.ready = true ∧ r.griefFreeResult = .signed ∧
    PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response := by
  have bound : vecInfNorm r.response ≤ r.Q.seats.length * r.shareRadius :=
    sum_norm_le _ _ _ fun j hj => (r.griefFree_sent_valid clean sent j hj).1
  have fit := r.roster_shareRadius_le
  have small := Nat.le_trans bound fit
  have isReady : r.ready = true := by
    simp only [ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨sent, small⟩
  exact ⟨bound, fit, isReady,
    (verdict_signed_iff _ _ _).mpr ⟨r.griefFree_clean_iff.mpr clean, isReady⟩,
    small, sum_eqn r.A r.challenge r.key r.commit
      (fun j => (r.reply j).getD (fun _ => negacyclicZero d)) r.Q.seats
      fun j hj => (r.griefFree_sent_valid clean sent j hj).2⟩

/-- The aggregate norm test has disappeared from the signing condition. -/
theorem griefFreeSigned_iff : r.griefFreeResult = .signed ↔
    (∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j) ∧ ∀ j ∈ r.Q.seats, r.responds j = true := by
  constructor
  · intro h
    obtain ⟨clear, isReady⟩ := (verdict_signed_iff _ _ _).mp h
    simp only [ready, Bool.and_eq_true, List.all_eq_true] at isReady
    exact ⟨r.griefFree_clean_iff.mp clear, isReady.1⟩
  · rintro ⟨clean, sent⟩
    exact (r.griefFree_all_sent_signs sent clean).2.2.2.1

/-- **Every retry has a silent seat.** The overflow branch of `retry_iff` is gone. -/
theorem griefFreeRetry_iff : r.griefFreeResult = .retry ↔
    (∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j) ∧ ∃ j ∈ r.Q.seats, r.reply j = none := by
  constructor
  · intro h
    obtain ⟨clear, notReady⟩ := (verdict_retry_iff _ _ _).mp h
    have clean := r.griefFree_clean_iff.mp clear
    refine ⟨clean, ?_⟩
    cases all : r.Q.seats.all r.responds with
    | false =>
      obtain ⟨j, hj, silent⟩ := List.all_eq_false.mp all
      exact ⟨j, hj, by simpa [responds] using silent⟩
    | true =>
      have isReady := (r.griefFree_all_sent_signs (List.all_eq_true.mp all) clean).2.2.1
      rw [notReady] at isReady
      cases isReady
  · rintro ⟨clean, j, hj, silent⟩
    refine (verdict_retry_iff _ _ _).mpr ⟨r.griefFree_clean_iff.mpr clean, ?_⟩
    simp only [ready, Bool.and_eq_false_iff, List.all_eq_false]
    exact .inl ⟨j, hj, by simp [responds, silent]⟩

theorem griefFreeRetry_silent (again : r.griefFreeResult = .retry) :
    ∃ j ∈ r.Q.seats, r.reply j = none :=
  (r.griefFreeRetry_iff.mp again).2

theorem griefFreeFault_iff (j : Fin N) :
    r.griefFreeResult = .fault j ↔ r.GriefFreeEvidence j ∧
      ∃ pre post, r.Q.seats = pre ++ j :: post ∧ ∀ i ∈ pre, ¬ r.GriefFreeEvidence i := by
  rw [griefFreeResult, Quorum.verdict_fault_iff]
  simp only [← r.griefFreeBad_iff, Bool.not_eq_true]

theorem griefFreeFault_sound (j : Fin N) (h : r.griefFreeResult = .fault j) :
    j ∈ r.Q.seats ∧ r.GriefFreeEvidence j ∧ ¬ r.GriefFreeHonest j := by
  obtain ⟨ev,pre,post,eq,_⟩ := (r.griefFreeFault_iff j).mp h
  exact ⟨by simp [eq], ev, fun honest => r.griefFreeHonest_no_evidence honest ev⟩

/-- **Whatever does not sign is attributed.** Either a seat on the roster sent nothing, or
the verdict names a seat whose transmitted share fails the public check. -/
theorem griefFree_unsigned_attributed (unsigned : r.griefFreeResult ≠ .signed) :
    (∃ j ∈ r.Q.seats, r.reply j = none) ∨
    ∃ j ∈ r.Q.seats, r.griefFreeResult = .fault j ∧ r.GriefFreeEvidence j ∧
      ¬ r.GriefFreeHonest j := by
  cases h : r.griefFreeResult with
  | signed => exact (unsigned h).elim
  | retry => exact .inl (r.griefFreeRetry_silent h)
  | fault j =>
    obtain ⟨mem,ev,ne⟩ := r.griefFreeFault_sound j h
    exact .inr ⟨j,mem,rfl,ev,ne⟩

theorem griefFreeSigned_valid (signed : r.griefFreeResult = .signed) :
    PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response := by
  obtain ⟨clean, sent⟩ := r.griefFreeSigned_iff.mp signed
  exact (r.griefFree_all_sent_signs sent clean).2.2.2.2

/-- A round that signs at the divided radius also signs at the verifier radius. -/
theorem griefFreeSigned_standard (signed : r.griefFreeResult = .signed) : r.result = .signed := by
  obtain ⟨clean, sent⟩ := r.griefFreeSigned_iff.mp signed
  exact r.signed_iff.mpr ⟨fun j hj ev => clean j hj (r.evidence_griefFree ev), sent,
    (r.griefFreeSigned_valid signed).1⟩

def griefFreeSignature : Option ((Fin κ → NegacyclicElem d) × NegacyclicElem d ×
    (Fin n → NegacyclicElem d)) :=
  if r.griefFreeResult = .signed then some (r.commitment, r.challenge, r.response) else none

theorem griefFreeSignature_valid {w : Fin κ → NegacyclicElem d} {c : NegacyclicElem d}
    {z : Fin n → NegacyclicElem d} (h : r.griefFreeSignature = some (w,c,z)) :
    c = r.hash w ∧ PqValid r.q (r.γ - r.β) r.A r.publicKey w c z := by
  unfold griefFreeSignature at h
  split at h
  · rename_i signed
    cases h
    exact ⟨rfl, r.griefFreeSigned_valid signed⟩
  · cases h

theorem griefFreeTerminal (finished : r.griefFreeResult ≠ .retry) :
    (r.griefFreeSignature = some (r.commitment,r.challenge,r.response) ∧
      PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response) ∨
    ∃ j ∈ r.Q.seats, r.griefFreeResult = .fault j ∧ r.GriefFreeEvidence j ∧
      ¬ r.GriefFreeHonest j := by
  cases h : r.griefFreeResult with
  | signed =>
    exact .inl ⟨by rw [griefFreeSignature, ite_eq_left h], r.griefFreeSigned_valid h⟩
  | retry => exact (finished h).elim
  | fault j =>
    obtain ⟨mem,ev,ne⟩ := r.griefFreeFault_sound j h
    exact .inr ⟨j,mem,rfl,ev,ne⟩

/-- What the public verifier replays and returns under the share rule the roster agreed on. -/
def judged (griefFree : Bool) :=
  match griefFree with
  | false => (r.events, r.result, r.signature)
  | true => (r.griefFreeEvents, r.griefFreeResult, r.griefFreeSignature)

end PqRound

/-- The same projected network works for every response vector on this
roster. The actual guard values come from the public share checks. -/
theorem thresholdMlDsaChoreo_epp_sound_and_blame_exact (r : PqRound t N κ n d) :
    ∃ net, eppBranching r.Q.choreo = some net ∧ DeadlockFree net ∧
      (∀ i, i ∈ net.support.keys ↔ i ≤ N) ∧
      (∀ i, i ≤ N → replayBranch i r.events (net.endpoint i) = true) ∧
      r.Q.network = some net ∧
      (∀ j ∈ r.Q.seats, BranchEvent.select (j.val + 1) 0
        (Quorum.responseLabel (r.responds j)) ∈ r.events) ∧
      (∀ i : Fin N, BranchEvent.select 0 (i.val + 1) r.result.label ∈ r.events) ∧
      (r.result = .signed →
        PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response) ∧
      (r.result = .retry ↔ (∀ j ∈ r.Q.seats, ¬ r.Evidence j) ∧
        ((∃ j ∈ r.Q.seats, r.reply j = none) ∨ r.γ - r.β < vecInfNorm r.response)) ∧
      (∀ j, r.result = .fault j ↔ r.Evidence j ∧
        ∃ pre post, r.Q.seats = pre ++ j :: post ∧ ∀ i ∈ pre, ¬ r.Evidence i) ∧
      (∀ j, r.result = .fault j → j ∈ r.Q.seats ∧ r.Evidence j ∧ ¬ r.Honest j) := by
  obtain ⟨net,proj,support,replay⟩ := r.Q.epp
  exact ⟨net,proj,eppBranching_deadlockFree proj,support,fun i hi => replay i hi r.tape,
    r.Q.network_eq.trans proj,fun _ hj => r.Q.responded r.responds r.bad r.ready hj,
    r.Q.announced r.responds r.bad r.ready, r.signed_valid, r.retry_iff, r.fault_iff, r.fault_sound⟩

/-- The same projected network replays the guard tape of the divided-radius checks. The
verdict it announces to every seat is a signature valid at the verifier radius, a retry with
a silent seat, or a named seat with public evidence. -/
theorem thresholdMlDsaChoreo_griefFree_blame_exact (r : PqRound t N κ n d) :
    ∃ net, eppBranching r.Q.choreo = some net ∧ DeadlockFree net ∧
      (∀ i, i ≤ N → replayBranch i r.griefFreeEvents (net.endpoint i) = true) ∧
      r.Q.network = some net ∧
      (∀ i : Fin N, BranchEvent.select 0 (i.val + 1) r.griefFreeResult.label ∈
        r.griefFreeEvents) ∧
      (r.griefFreeResult = .signed →
        PqValid r.q (r.γ - r.β) r.A r.publicKey r.commitment r.challenge r.response) ∧
      (r.griefFreeResult = .retry ↔ (∀ j ∈ r.Q.seats, ¬ r.GriefFreeEvidence j) ∧
        ∃ j ∈ r.Q.seats, r.reply j = none) ∧
      (∀ j, r.griefFreeResult = .fault j ↔ r.GriefFreeEvidence j ∧
        ∃ pre post, r.Q.seats = pre ++ j :: post ∧ ∀ i ∈ pre, ¬ r.GriefFreeEvidence i) ∧
      (∀ j, r.griefFreeResult = .fault j →
        j ∈ r.Q.seats ∧ r.GriefFreeEvidence j ∧ ¬ r.GriefFreeHonest j) := by
  obtain ⟨net,proj,_,replay⟩ := r.Q.epp
  exact ⟨net,proj,eppBranching_deadlockFree proj,fun i hi => replay i hi r.griefFreeTape,
    r.Q.network_eq.trans proj, r.Q.announced r.responds r.griefFreeBad r.ready,
    r.griefFreeSigned_valid, r.griefFreeRetry_iff, r.griefFreeFault_iff, r.griefFreeFault_sound⟩

/-! ## Typed transcript behind the control selections -/

/-- Commitments precede the challenge. The continuation sees the public
challenge and can send a response or an empty rejection for each seat. -/
structure PqStrategy (N κ n d : Nat) where
  commit : Fin N → Fin κ → NegacyclicElem d
  respond : NegacyclicElem d → Fin N → Option (Fin n → NegacyclicElem d)

namespace PqSetup

variable (p : PqSetup t N κ n d)

def signer (s y : Fin N → Fin n → NegacyclicElem d) : PqStrategy N κ n d where
  commit j := if j ∈ p.Q.seats then commitSis p.q p.A (y j) else fun _ => negacyclicZero d
  respond c j := if j ∈ p.Q.seats then pqShare p.γ p.β c (s j) (y j) else none

def play (s : PqStrategy N κ n d) : PqRound t N κ n d :=
  ⟨p, s.commit, s.respond (p.hash (PqRound.sum s.commit p.Q.seats))⟩

theorem play_honest (s y : Fin N → Fin n → NegacyclicElem d) (j : Fin N) (hj : j ∈ p.Q.seats)
    (enrolled : p.key j = commitSis p.q p.A (s j)) :
    (p.play (p.signer s y)).Honest j := by
  refine ⟨s j, y j, enrolled, ?_, ?_⟩
  · simp only [play, signer, ite_eq_left hj]
  · simp only [play, signer, PqRound.challenge, PqRound.commitment, ite_eq_left hj]

/-- The signer for a roster that checks shares at the divided radius. -/
def signerGriefFree (s y : Fin N → Fin n → NegacyclicElem d) : PqStrategy N κ n d where
  commit j := if j ∈ p.Q.seats then commitSis p.q p.A (y j) else fun _ => negacyclicZero d
  respond c j :=
    if j ∈ p.Q.seats then pqShareGriefFree p.shareRadius p.β c (s j) (y j) else none

theorem play_griefFreeHonest (s y : Fin N → Fin n → NegacyclicElem d) (j : Fin N)
    (hj : j ∈ p.Q.seats) (enrolled : p.key j = commitSis p.q p.A (s j)) :
    (p.play (p.signerGriefFree s y)).GriefFreeHonest j := by
  refine ⟨s j, y j, enrolled, ?_, ?_⟩
  · simp only [play, signerGriefFree, ite_eq_left hj]
  · simp only [play, signerGriefFree, PqRound.challenge, PqRound.commitment, ite_eq_left hj]

abbrev spec (N κ n d : Nat) : ProtocolSpec :=
  Mode.message .plain (Fin N → Fin κ → NegacyclicElem d) fun _ =>
    Mode.challenge .plain (NegacyclicElem d)
      (Mode.message .plain (Fin N → Option (Fin n → NegacyclicElem d)) fun _ => .pure ())

def coins : Choreo.ChallengeSupply .plain (spec N κ n d) :=
  fun commits => ⟨p.hash (PqRound.sum commits p.Q.seats), fun _ => ()⟩

/-- Public verification reconstructs the guard tape from both messages.
The challenge must agree with the aggregate computed from the first message. -/
def protocol (R : Type) (net : FinNet BranchLocalProc) (griefFree : Bool := false) :
    PlainChoreo R (PqStrategy N κ n d) Unit
      (ThresholdVerdict N × Option ((Fin κ → NegacyclicElem d) × NegacyclicElem d ×
        (Fin n → NegacyclicElem d))) (spec N κ n d) :=
  .send _ (P' := fun _ => NegacyclicElem d → Fin N → Option (Fin n → NegacyclicElem d))
      (fun s _ => ⟨s.commit,s.respond⟩) fun w =>
    .challenge _ fun c =>
      .send _ (P' := fun _ => Unit) (fun answer _ => ⟨answer c,()⟩) fun z =>
        let r : PqRound t N κ n d := ⟨p,w,z⟩
        let ok := net.support.keys.all fun i =>
          replayBranch i (r.judged griefFree).1 (net.endpoint i)
        .finish (.id .empty) (.checkThen "aggregate challenge" (decide (c = r.challenge))
          (.checkThen "endpoint replay" ok (.pure (r.judged griefFree).2)))

/-- The projected prover and public verifier return the same decision and signature as the
guard computation, for any strategy and for either share rule. -/
theorem run_judged {R : Type} [DecidableEq R] (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : PqStrategy N κ n d) {net : FinNet BranchLocalProc}
    (proj : eppBranching p.Q.choreo = some net) (griefFree : Bool) :
    let a := p.protocol R net griefFree
    let r := p.play s
    (Choreo.runEndpoints C S (a.toProver C S s ()) a.toPublic () p.coins).verdict =
      some ((r.judged griefFree).2,()) := by
  intro a r
  have ok : (net.support.keys.all fun i =>
      replayBranch i (r.judged griefFree).1 (net.endpoint i)) = true := by
    obtain ⟨supp,all⟩ := eppBranching_complete proj
    apply List.all_eq_true.mpr
    rw [supp]
    intro i hi
    obtain ⟨proc,hp,replay⟩ := all i hi
    rw [FinNet.endpoint, hp]
    cases griefFree
    · exact replay r.tape
    · exact replay r.griefFreeTape
  rw [Choreo.epp_runEndpoints_eq_jointRun]
  change (if true && [VerifierCheck.mk "aggregate challenge" (decide (r.challenge = r.challenge)),
      VerifierCheck.mk "endpoint replay"
        (net.support.keys.all fun i =>
          replayBranch i (r.judged griefFree).1 (net.endpoint i))].all VerifierCheck.holds
    then some ((r.judged griefFree).2,()) else none) = _
  simp [ok]

theorem run_verified {R : Type} [DecidableEq R] (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : PqStrategy N κ n d) {net : FinNet BranchLocalProc}
    (proj : eppBranching p.Q.choreo = some net) :
    let a := p.protocol R net
    let r := p.play s
    (Choreo.runEndpoints C S (a.toProver C S s ()) a.toPublic () p.coins).verdict =
      some ((r.result,r.signature),()) :=
  p.run_judged C S s proj false

/-- Under the divided radius the endpoints return the attributed verdict and release the
aggregate only when it verifies at the verifier radius. -/
theorem run_verified_griefFree {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (s : PqStrategy N κ n d) {net : FinNet BranchLocalProc}
    (proj : eppBranching p.Q.choreo = some net) :
    let a := p.protocol R net true
    let r := p.play s
    (Choreo.runEndpoints C S (a.toProver C S s ()) a.toPublic () p.coins).verdict =
      some ((r.griefFreeResult,r.griefFreeSignature),()) :=
  p.run_judged C S s proj true

/-- A verifier accepts no substituted challenge, even with a valid response
for a different challenge at the same commitment. -/
theorem wrong_challenge {R : Type} [DecidableEq R] (C : CommRingModel R) (S : AlgebraicStreams R)
    (net : FinNet BranchLocalProc) (w : Fin N → Fin κ → NegacyclicElem d)
    (c : NegacyclicElem d) (z : Fin N → Option (Fin n → NegacyclicElem d))
    (wrong : c ≠ p.hash (PqRound.sum w p.Q.seats)) (griefFree : Bool := false) :
    (p.protocol R net griefFree).toPublic.verify C S () ⟨w, c, z, ()⟩ = none := by
  simp only [protocol, Choreo.toPublic, Public.verify, Public.eval, VerifierComp.eval,
    PqRound.challenge, PqRound.commitment, List.all_cons]
  split
  · rename_i pass
    simp only [Bool.and_eq_true] at pass
    have he := of_decide_eq_true pass.1
    exact (wrong he).elim
  · rfl

/-- Take the first attempt whose verdict is terminal. The caller supplies fresh signer
strategies in order. Exhaustion leaves the request pending. -/
def attemptsBy (verdict : PqRound t N κ n d → ThresholdVerdict N) :
    List (PqStrategy N κ n d) → Option (PqRound t N κ n d)
  | [] => none
  | s :: ss =>
    let r := p.play s
    if verdict r = .retry then attemptsBy verdict ss else some r

theorem attemptsBy_pending (verdict : PqRound t N κ n d → ThresholdVerdict N)
    (ss : List (PqStrategy N κ n d)) :
    p.attemptsBy verdict ss = none ↔ ∀ s ∈ ss, verdict (p.play s) = .retry := by
  induction ss with
  | nil => simp [attemptsBy]
  | cons s ss ih =>
    by_cases h : verdict (p.play s) = .retry <;> simp [attemptsBy, h, ih]

theorem attemptsBy_first (verdict : PqRound t N κ n d → ThresholdVerdict N)
    (ss : List (PqStrategy N κ n d)) (r : PqRound t N κ n d)
    (h : p.attemptsBy verdict ss = some r) :
    ∃ pre s post, ss = pre ++ s :: post ∧ r = p.play s ∧ verdict r ≠ .retry ∧
      ∀ u ∈ pre, verdict (p.play u) = .retry := by
  induction ss with
  | nil => cases h
  | cons s ss ih =>
    rw [attemptsBy] at h
    dsimp only at h
    split at h
    · rename_i again
      obtain ⟨pre,v,post,eq,hr,last,skipped⟩ := ih h
      refine ⟨s :: pre,v,post,by rw [eq, List.cons_append],hr,last,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact again
      · exact skipped u mem
    · rename_i last
      cases h
      exact ⟨[],s,ss,rfl,rfl,last,fun _ h => nomatch h⟩

def attempts := p.attemptsBy PqRound.result

/-- Attempts on a roster that checks shares at the divided radius. -/
def griefFreeAttempts := p.attemptsBy PqRound.griefFreeResult

theorem attempts_pending (ss : List (PqStrategy N κ n d)) :
    p.attempts ss = none ↔ ∀ s ∈ ss, (p.play s).result = .retry :=
  p.attemptsBy_pending _ ss

/-- All skipped attempts were free of evidence. The selected attempt
satisfies the signature or blame alternative, with no fairness premise. -/
theorem attempts_terminal (ss : List (PqStrategy N κ n d)) (r : PqRound t N κ n d)
    (h : p.attempts ss = some r) :
    (∃ pre s post, ss = pre ++ s :: post ∧ r = p.play s ∧
      ∀ u ∈ pre, (p.play u).result = .retry ∧ ∀ j ∈ p.Q.seats, ¬ (p.play u).Evidence j) ∧
    ((r.signature = some (r.commitment,r.challenge,r.response) ∧
      PqValid p.q (p.γ - p.β) p.A r.publicKey r.commitment r.challenge r.response) ∨
     ∃ j ∈ p.Q.seats, r.result = .fault j ∧ r.Evidence j ∧ ¬ r.Honest j) := by
  obtain ⟨pre,s,post,eq,rfl,last,skipped⟩ := p.attemptsBy_first _ ss r h
  exact ⟨⟨pre,s,post,eq,rfl,fun u hu =>
    ⟨skipped u hu, ((p.play u).retry_iff.mp (skipped u hu)).1⟩⟩, (p.play s).terminal last⟩

/-- **Every skipped attempt had a silent seat.** The selected attempt carries a signature
valid at the verifier radius or names a seat with public evidence. -/
theorem griefFreeAttempts_terminal (ss : List (PqStrategy N κ n d)) (r : PqRound t N κ n d)
    (h : p.griefFreeAttempts ss = some r) :
    (∃ pre s post, ss = pre ++ s :: post ∧ r = p.play s ∧
      ∀ u ∈ pre, (p.play u).griefFreeResult = .retry ∧
        (∀ j ∈ p.Q.seats, ¬ (p.play u).GriefFreeEvidence j) ∧
        ∃ j ∈ p.Q.seats, (p.play u).reply j = none) ∧
    ((r.griefFreeSignature = some (r.commitment,r.challenge,r.response) ∧
      PqValid p.q (p.γ - p.β) p.A r.publicKey r.commitment r.challenge r.response) ∨
     ∃ j ∈ p.Q.seats, r.griefFreeResult = .fault j ∧ r.GriefFreeEvidence j ∧
       ¬ r.GriefFreeHonest j) := by
  obtain ⟨pre,s,post,eq,rfl,last,skipped⟩ := p.attemptsBy_first _ ss r h
  exact ⟨⟨pre,s,post,eq,rfl,fun u hu =>
    ⟨skipped u hu, (p.play u).griefFreeRetry_iff.mp (skipped u hu)⟩⟩,
    (p.play s).griefFreeTerminal last⟩

/-- A request stays pending only through attempts in which no seat is named and some seat
sent nothing. -/
theorem griefFreeAttempts_pending (ss : List (PqStrategy N κ n d)) :
    p.griefFreeAttempts ss = none ↔
      ∀ s ∈ ss, (∀ j ∈ p.Q.seats, ¬ (p.play s).GriefFreeEvidence j) ∧
        ∃ j ∈ p.Q.seats, (p.play s).reply j = none := by
  rw [griefFreeAttempts, attemptsBy_pending]
  exact ⟨fun all s hs => (p.play s).griefFreeRetry_iff.mp (all s hs),
    fun all s hs => (p.play s).griefFreeRetry_iff.mpr (all s hs)⟩

end PqSetup

/-! ## Authenticated seat directory -/

open Aurora.Protocol.CustodyAndSettlement
open Aurora.Prelude (Hash256)

/-- Use the verified party identifiers in their original order. Directory
authentication fixes the roster. Signing messages still require authenticated
channels between those roles. -/
def Quorum.ofAuthmesh {D : AuthmeshDirectory} {gate : Hash256} {ss : List AuthmeshShare}
    (verified : verifyAuthmeshShares D (.thresholdWitnessKem t N) gate ss = true) : Quorum t N :=
  let h := verifyAuthmeshShares_sound _ _ _ _ verified
  let count : 0 < t ∧ D.size = N ∧ t ≤ ss.length ∧ ss.length ≤ N := h.count
  let seats := ss.attach.map fun s => (⟨s.val.witness.partyId.toNat, by
    obtain ⟨i,_,hi,_⟩ := (h.valid s.val s.property).2.2
    rw [← hi, ← count.2.1]
    exact i.isLt⟩ : Fin N)
  { seats := seats
    nodup := by
      have same : (seats.map fun i => UInt64.ofNat i.val) = ss.map (fun s => s.witness.partyId) := by
        simp only [seats, List.map_map, Function.comp_def, UInt64.ofNat_toNat]
        exact List.attach_map_val (l := ss) (f := fun s => s.witness.partyId)
      have nd : (seats.map fun i => UInt64.ofNat i.val).Nodup := same.symm ▸ h.distinct
      exact List.Pairwise.of_map (fun i => UInt64.ofNat i.val)
        (fun _ _ ne eq => ne (congrArg (fun i : Fin N => UInt64.ofNat i.val) eq)) nd
    positive := count.1
    enough := by simpa only [seats, List.length_map, List.length_attach] using count.2.2.1
    capacity := by simpa only [seats, List.length_map, List.length_attach] using count.2.2.2 }

/-- A fault in a round on the verified roster refers to a specific enrolled
share at the same gate. No assumption of quorum intersection is needed. -/
theorem authmesh_fault_registered {D : AuthmeshDirectory} {gate : Hash256} {ss : List AuthmeshShare}
    (verified : verifyAuthmeshShares D (.thresholdWitnessKem t N) gate ss = true)
    (r : PqRound t N κ n d) (roster : r.Q = Quorum.ofAuthmesh verified)
    (j : Fin N) (fault : r.result = .fault j) :
    (∃ s ∈ ss, s.witness.partyId.toNat = j.val ∧
      s.Valid D (.thresholdWitnessKem t N) gate) ∧ r.Evidence j ∧ ¬ r.Honest j := by
  obtain ⟨hj,ev,ne⟩ := r.fault_sound j fault
  rw [roster, Quorum.ofAuthmesh] at hj
  obtain ⟨s,_,eq⟩ := List.mem_map.mp hj
  exact ⟨⟨s.val,s.property,congrArg Fin.val eq,
    (verifyAuthmeshShares_sound _ _ _ _ verified).valid _ s.property⟩,ev,ne⟩

end Aurora.Choreo

end
