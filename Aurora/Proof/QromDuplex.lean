module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.OwlAgility
public import Aurora.Proof.WordDuplex
public import Aurora.Proof.MerkleLog
public import Aurora.Proof.FsCounting
public import Aurora.Proof.AcceptanceKnowledge

set_option backward.match.sparseCases false

/-!
# `Aurora.Proof.QromDuplex` — Word-Duplex Fiat–Shamir Bridges (Classical Counting) & Typed External Verified Mount Contracts

Mechanizes the three concrete bridges connecting `PresSquares.RbrGhost` to word-aligned duplex
Fiat–Shamir extraction, together with typed external verified mount contracts. The
finite-tape interpreter, framed word transitions and realized bounds use
constructive lane equality and the bounded XOR model. The executable bridge
links each transcript to the same permutation schedule.

The namespace name is historical. Every bound in this module and in `FsCounting` counts
independent uniform reply tapes for a classical adversary. Nothing here is a statement in
the quantum random-oracle model. Section 5 computes the digest widths the `[CDHZ25]`
post-quantum budget would require. It does not prove that budget for any protocol.
`Aurora.Exec.CircuitRom` instantiates Bridge 2 at the circuit rounds of the dynamic verifier.

1. **Bridge 1 — 64-Bit Word-Duplex Schedule Injectivity & Domain Separation (`WordDuplexState`,
   `duplex_distinct_absorbed_words_distinct_state_or_collision`, `duplexSchedule_prefix_injective`)**:
   - Models the 25-word (`17` rate words + `8` capacity words = `512`-bit capacity / `384`-bit
     `6`-word digest) permutation duplex (`DuplexOp := .absorb UInt64 | .align | .squeeze`),
     recording every permutation call state in `permCalls perm init ops`;
   - Proves that any two equal-schedule transcripts absorbing distinct `List UInt64` payloads
     either yield distinct 25-word states or exhibit an explicit interior capacity collision pair
     `(s₁ ≠ s₂, (perm s₁).cap = (perm s₂).cap)` in the permutation query log.

2. **Bridge 2 — State-Restoration to Oracle-Squeezed Fiat–Shamir (`oracleSqueezed_fs_revival_count_le`,
   `fs_accept_requires_revival_step`, `oracleSqueezed_fs_bad_bound`)**:
   - Connects `PresSquares.Recv` + `PresSquares.RbrGhost` to an adaptive `T`-query oracle-transcript
     adversary along round schedule `sched : List (Fin r.N)` with **zero rewinding**;
   - Enforces prefix provenance on realized histories via `SeenChoice`. Cached
     requests keep the original answer and its pre-challenge observation.
   - Proves per-step revival count `≤ g.badCard pref.length` and exact cumulative bad-event bound
     $\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$ across the full product
     space of oracle replies.

3. **Bridge 3 — Causal Query-Log Merkle Multi-Opening Extraction (`extractPreChallengeLeaf`,
   `causalLog_merkle_extract_or_collision`)**:
   - Models a time-ordered hash query log `HashLog` over `Aurora.Core.Syntax.Hash256` with
     pre-challenge cutoff `commitIdx`;
   - Defines the straight-line backwards extractor `extractPreChallengeLeaf` and
     proves every post-challenge verifying opening either extracts the
     exact pre-committed leaf, witnesses an explicit `LogCollision`, or exposes an unpreimaged node
     in `log.take commitIdx`, accompanied by a closed depth-2 extraction witness.

   - `causalLog_merkle384_extract_or_collision` reconstructs the entire path from a
     pre-challenge input log, then invokes Prelude binding. The measured replay theorem
     `bcs_duplex_merkle384_end_to_end_sound` and its error bound use the 512-bit capacity
     and six-word digest, with explicit trace and event estimates.
   - `bcs_duplex_merkle384_seen_bound` derives ordered coverage from a realized
     branch. Its estimates are conditional on the charged events. No quantum
     transfer or bound for concrete hash functions follows from tape counting.

4. **Typed External Verified Mount Interfaces (`ExternalMountSpec`)**:
   - `CompPolyNttContract` (zero-Mathlib forward/inverse NTT orthogonality + concrete $\mathbb{F}_3$
     size-2 witness);
   - `ArkLibProximityContract` (`[CWYZ26]` `AffineCombiner`, `[DKT26]` linear-`n` `JohnsonLinear`,
     and `[DKTZ26]` binary-additive beyond-Johnson prohibition);
   - `NativeObjectFfiContract` & `VerifyCrateStatus` admitting `s2n-bignum` (HOL-Light) and
     `formosa-libjade` (Jasmin Spectre-`sct` AVX2) while statically rejecting
     `.preVerificationUnverified` crates (`libcrux-sha3`, `libcrux-aes`, `libcrux-p384`) from TCB.
-/

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

section Causal384

attribute [local instance] decideDigest384

open Aurora.Proof.FoldCore
open Aurora.Proof.Soundcalc (ExactRat)

/-! ### 3.4 Duplex and Merkle composition

The prover supplies one opening per round. The measured trace pairs each
opening with the oracle message recorded before that round's reply. The
verifier reads only the opening. The ideal receiver instead reads the
addressed leaf of the pre-challenge oracle. -/

structure BcsCommit384 where
  root : Digest384
  pre : HashLog384
  deriving DecidableEq

/-- At a fixed instance, the public frames up to and including the
current commitment determine the address. Private prefix-log metadata
is excluded, so revisiting a root cannot resample its challenge by
changing the prefix log. -/
@[expose] def bcsQueryKey : QueryKey BcsCommit384 (List Digest384) :=
  fun p m => p.map (fun x => x.1.root) ++ [m.root]

structure BcsRound384 where
  logged : BcsCommit384
  root : Digest384
  leaf : Digest384
  path : List MerkleStep384
  coin : Nat

/-- The initial state includes the statement and protocol domain. -/
structure BcsVerifier384 (P Q : PresObj) where
  perm : PermState25 → PermState25
  H : Digest384 → Digest384 → Digest384
  initial : P.Stmt → WordDuplexState
  card : Nat → Nat
  decode : Digest384 → Nat
  address : Nat → List Bool
  verify : Recv Nat (Option Digest384) P.Stmt Q.Stmt

@[expose] def bcsFrame (d : Digest384) : List DuplexOp :=
  [.absorb d.w0, .absorb d.w1, .absorb d.w2, .absorb d.w3,
   .absorb d.w4, .absorb d.w5, .squeeze]

@[expose] def bcsOps (root : BcsRound384 → Digest384) (rs : List BcsRound384) :=
  rs.flatMap (fun r => bcsFrame (root r))

@[expose] def loggedRoot (r : BcsRound384) := r.logged.root

@[expose] def bcsTranscript (rs : List BcsRound384) : TranscriptPrefix BcsCommit384 :=
  rs.map (fun r => (r.logged, r.coin))

@[expose] def bcsAnswers (rs : List BcsRound384) : TranscriptPrefix (Option Digest384) :=
  rs.map (fun r => (some r.leaf, r.coin))

variable {P Q : PresObj}

@[expose] def BcsVerifier384.receiver (V : BcsVerifier384 P Q) :
    Recv Nat BcsCommit384 P.Stmt Q.Stmt where
  N := V.verify.N
  run a tr := V.verify.run a (tr.map fun (m, c) =>
    (extractPreChallengeLeaf384 V.H m.pre m.root (V.address c), c))

/-- The challenge is derived only after absorbing the complete 384-bit root.
The path position is fixed by that same challenge. The evaluator is
explicit so a backend can supply its own implementation. All soundness
claims below specialize it to the actual `runDuplex V.perm`. -/
@[expose] def BcsVerifier384.checkRounds (V : BcsVerifier384 P Q)
    (advance : WordDuplexState → List DuplexOp → WordDuplexState) :
    WordDuplexState → Nat → List BcsRound384 → Bool
  | _, _, [] => true
  | s, i, r :: rs =>
    let s' := advance s (bcsFrame r.root)
    decide (r.coin = V.decode (squeezePreludeDigest384 s'.permState) % V.card i) &&
    decide (r.path.map Aurora.Prelude.MerkleStep384.isRight = V.address r.coin) &&
    decide (computeMerkleRoot384 V.H r.leaf r.path = r.root) &&
    V.checkRounds advance s' (i + 1) rs

theorem BcsVerifier384.checkRounds_cons (V : BcsVerifier384 P Q)
    (s : WordDuplexState) (i : Nat) (r : BcsRound384) (rs : List BcsRound384) :
    V.checkRounds (runDuplex V.perm) s i (r :: rs) = true ↔
      let s' := runDuplex V.perm s (bcsFrame r.root)
      ((r.coin = V.decode (squeezePreludeDigest384 s'.permState) % V.card i ∧
        r.path.map Aurora.Prelude.MerkleStep384.isRight = V.address r.coin) ∧
        verifyMerklePath384 V.H r.leaf r.root r.path = true) ∧
        V.checkRounds (runDuplex V.perm) s' (i + 1) rs = true := by
  simp only [checkRounds, Bool.and_eq_true, decide_eq_true_eq, verifyMerklePath384,
    Aurora.Prelude.verifyMerklePath, digest384Eq_eq_true_iff]

@[expose] def BcsVerifier384.run (V : BcsVerifier384 P Q)
    (advance : WordDuplexState → List DuplexOp → WordDuplexState)
    (a : P.Stmt) (rs : List BcsRound384) : Option Q.Stmt :=
  if decide (rs.length = V.verify.N) && V.checkRounds advance (V.initial a) 0 rs then
    V.verify.run a (bcsAnswers rs)
  else none

section PublicFlow

open Aurora.Prob.FinProb Aurora.Prob.OwlAgility

/-- The observable joint trace includes the absorbed words, challenges,
opened leaves and acceptance bit. Only the checked buffer feeds the public
round encoder. The verifier, statement and encoder are fixed across runs. -/
@[expose] def BcsVerifier384.publicTrace (V : BcsVerifier384 P Q) (a : P.Stmt)
    (encode : List Bool → List BcsRound384) (wire : List Bool) :=
  let rs := encode wire
  (bcsOps BcsRound384.root rs, bcsAnswers rs, (V.run (runDuplex V.perm) a rs).isSome)

/-- Noninterference for the whole trace, including the verifier decision,
even when the public encoding chooses the number of rounds adaptively. -/
theorem BcsVerifier384.owl_publicTrace_tv_zero (V : BcsVerifier384 P Q) (a : P.Stmt)
    (encode : List Bool → List BcsRound384) (c : List Nat) (party : Nat)
    (len : OwlLength) (enc : Bool) (s t : Nat → List Bool)
    (agree : ∀ p ∈ c, s p = t p) (ok : checkOwlFlow c party len enc = true) :
    QProb.eq (SampleDist.tv
      ((owlBufferView party len enc s).map (V.publicTrace a encode))
      ((owlBufferView party len enc t).map (V.publicTrace a encode))) QProb.zero :=
  checkOwlFlow_map_tv_zero (V.publicTrace a encode) c party len enc s t agree ok

end PublicFlow

private theorem bcsSchedule (f g : BcsRound384 → Digest384) (rs : List BcsRound384) :
    scheduleOf (bcsOps f rs) = scheduleOf (bcsOps g rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [scheduleOf, bcsOps, List.flatMap_cons, List.map_append]
    rw [show (bcsFrame (f r)).map opKind = (bcsFrame (g r)).map opKind from rfl]
    exact congrArg (_ ++ ·) ih

private theorem bcsRoots (f g : BcsRound384 → Digest384) (rs : List BcsRound384)
    (eq : absorbedWords (bcsOps f rs) = absorbedWords (bcsOps g rs)) :
    ∀ r ∈ rs, f r = g r := by
  induction rs with
  | nil => intro r h; cases h
  | cons r rs ih =>
    change absorbedWords (bcsFrame (f r) ++ bcsOps f rs) =
      absorbedWords (bcsFrame (g r) ++ bcsOps g rs) at eq
    simp only [bcsFrame, List.cons_append, List.nil_append, absorbedWords, List.cons.injEq] at eq
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, tail⟩ := eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (digest384Eq_eq_true_iff _ _).mp (by
        simp only [digest384Eq, e₀, e₁, e₂, e₃, e₄, e₅, decide_true, Bool.and_self])
    · exact ih tail x hm

private theorem bcsVerified (V : BcsVerifier384 P Q) (rs : List BcsRound384)
    (s : WordDuplexState) (i : Nat) (ok : V.checkRounds (runDuplex V.perm) s i rs = true) :
    ∀ r ∈ rs, r.path.map Aurora.Prelude.MerkleStep384.isRight = V.address r.coin ∧
      verifyMerklePath384 V.H r.leaf r.root r.path = true := by
  induction rs generalizing s i with
  | nil => intro r h; cases h
  | cons r rs ih =>
    rw [BcsVerifier384.checkRounds_cons] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨ok.1.1.2, ok.1.2⟩
    · exact ih _ _ ok.2 x hm

/-- An accepted run is charged only for different absorbed words reaching
the same state, or an opened leaf differing from the causal extraction. -/
@[expose] def bcsAlias (rs : List BcsRound384) : Bool :=
  decide (absorbedWords (bcsOps BcsRound384.root rs) ≠ absorbedWords (bcsOps loggedRoot rs))

@[expose] def bcsMiss (V : BcsVerifier384 P Q) (rs : List BcsRound384) : Bool :=
  rs.any fun r => decide (extractPreChallengeLeaf384 V.H r.logged.pre r.logged.root
    (V.address r.coin) ≠ some r.leaf)

private theorem bcsAnswers_of_no_miss (V : BcsVerifier384 P Q) (a : P.Stmt)
    (rs : List BcsRound384) (miss : bcsMiss V rs = false) :
    V.receiver.run a (bcsTranscript rs) = V.verify.run a (bcsAnswers rs) := by
  unfold BcsVerifier384.receiver bcsTranscript bcsAnswers
  dsimp only
  rw [List.map_map]
  apply congrArg (V.verify.run a)
  apply List.map_congr_left
  intro r hr
  refine Prod.ext ?_ rfl
  apply Decidable.byContradiction
  intro bad
  have hit : bcsMiss V rs = true :=
    List.any_eq_true.mpr ⟨r, hr, decide_eq_true bad⟩
  exact Bool.false_ne_true (miss.symm.trans hit)

/-- False acceptance in a measured replay produces a logged singleton
flip, a pair of colliding permutation calls, or a failed causal opening.
The two trace hypotheses identify the actual oracle calls and the final
full duplex state. Equality of squeezed outputs alone would not suffice. -/
theorem bcs_duplex_merkle384_end_to_end_sound
    (V : BcsVerifier384 P Q) (g : RbrGhost P Q V.receiver) (a : P.Stmt)
    (hFalse : ¬ P.Meaning a) (live : TranscriptPrefix BcsCommit384 → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p)
    (plan : FsPlan BcsCommit384 V.verify.N) (sched : List (Fin V.verify.N))
    (cs : List Nat) (rs : List BcsRound384) (b : Q.Stmt)
    (hQuery : ∀ k (hk : k < (bcsTranscript rs).length),
      ((bcsTranscript rs).take k, (bcsTranscript rs)[k]) ∈ fsQueries V.card plan sched [[]] cs)
    (hState : (runDuplex V.perm (V.initial a) (bcsOps BcsRound384.root rs)).permState =
      (runDuplex V.perm (V.initial a) (bcsOps loggedRoot rs)).permState)
    (hRun : V.run (runDuplex V.perm) a rs = some b) (hOut : Q.Meaning b) :
    (∃ q ∈ fsQueries V.card plan sched [[]] cs,
      ValidStateRestorationEntry g a ⟨q.1, q.2.1, [q.2.2]⟩ ∧ queryRevives live q = true) ∨
    (absorbedWords (bcsOps BcsRound384.root rs) ≠ absorbedWords (bcsOps loggedRoot rs) ∧
      CapCollision V.perm (permCalls V.perm (V.initial a) (bcsOps BcsRound384.root rs))
        (permCalls V.perm (V.initial a) (bcsOps loggedRoot rs))) ∨
    (∃ r ∈ rs, extractPreChallengeLeaf384 V.H r.logged.pre r.logged.root (V.address r.coin) ≠
        some r.leaf ∧
      (Aurora.Prelude.CollisionBetween V.H r.logged.pre (merklePathInputs384 V.H r.leaf r.path) ∨
        extractPrefixOpening Aurora.Prelude.MerkleStep384.mk
          V.H r.logged.pre r.logged.root (V.address r.coin) = none)) := by
  by_cases words : absorbedWords (bcsOps BcsRound384.root rs) =
      absorbedWords (bcsOps loggedRoot rs)
  case neg =>
    rcases duplex_distinct_absorbed_words_distinct_state_or_collision V.perm (V.initial a)
      _ _ (bcsSchedule _ _ rs) words with diff | collision
    · exact absurd hState diff
    · exact Or.inr (Or.inl ⟨words, collision⟩)
  have roots := bcsRoots _ _ rs words
  unfold BcsVerifier384.run at hRun
  split at hRun
  case isFalse => cases hRun
  rename_i checks
  rw [Bool.and_eq_true, decide_eq_true_eq] at checks
  have paths := bcsVerified V rs _ _ checks.2
  cases miss : bcsMiss V rs
  case true =>
    right; right
    obtain ⟨r, hin, bad⟩ := List.any_eq_true.mp miss
    have ne := of_decide_eq_true bad
    have hv := (paths r hin).2
    have er : r.root = r.logged.root := roots r hin
    rw [er] at hv
    have he := causalLog_merkle384_extract_or_collision V.H r.logged.pre
      r.logged.pre.length _ _ _ hv
    rw [List.take_length, (paths r hin).1] at he
    exact ⟨r, hin, ne, he.resolve_left ne⟩
  left
  have run := (bcsAnswers_of_no_miss V a rs miss).trans hRun
  have len : (bcsTranscript rs).length = V.receiver.N :=
    (List.length_map ..).trans checks.1
  obtain ⟨k, hk, dead, alive⟩ :=
    rbr_state_restoration_first_flip g a hFalse live hl _ b len run hOut
  rw [List.take_succ_eq_append_getElem hk] at alive
  refine ⟨_, hQuery k hk, ⟨?_, dead, ⟨by simp, trivial⟩, ?_⟩, ?_⟩
  · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), ← len]
    exact hk
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact fun h => h alive
  · rw [queryRevives, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨fun h => dead ((hl _).mp h), (hl _).mpr alive⟩

/-- Exact finite measured-log envelope. The input experiment supplies a
trace for each reply tuple. Only successful runs need a replay certificate.
Quantum transfer and the estimates on capacity and Merkle events remain
external obligations (CDHZ §6.3 and Thms. 8.3–8.4). -/
theorem bcs_duplex_merkle384_error_bound
    (V : BcsVerifier384 P Q) (g : RbrGhost P Q V.receiver) (a : P.Stmt)
    (hFalse : ¬ P.Meaning a) (live : TranscriptPrefix BcsCommit384 → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p) (hp : ∀ i, 0 < V.card i)
    (plan : FsPlan BcsCommit384 V.verify.N) (sched : List (Fin V.verify.N))
    (trace : List Nat → List BcsRound384) (accepted : List Nat → Bool)
    (hAccepted : ∀ cs, accepted cs = true →
      ∃ b, V.run (runDuplex V.perm) a (trace cs) = some b ∧ Q.Meaning b)
    (hQuery : ∀ cs, accepted cs = true → ∀ k (hk : k < (bcsTranscript (trace cs)).length),
      ((bcsTranscript (trace cs)).take k, (bcsTranscript (trace cs))[k]) ∈
        fsQueries V.card plan sched [[]] cs)
    (hState : ∀ cs, accepted cs = true →
      (runDuplex V.perm (V.initial a) (bcsOps BcsRound384.root (trace cs))).permState =
      (runDuplex V.perm (V.initial a) (bcsOps loggedRoot (trace cs))).permState)
    (εcap εmerkle : ExactRat)
    (hc : (replyMass V.card hp sched (fun cs => accepted cs && bcsAlias (trace cs))).le εcap)
    (hm : (replyMass V.card hp sched (fun cs => accepted cs && bcsMiss V (trace cs))).le εmerkle) :
    (replyMass V.card hp sched accepted).le
      (bcsTotalErrorBound (fsError g.badCard V.card hp sched) εcap εmerkle) := by
  refine fsPlan_union_bound g a V.card hp plan sched live hl accepted _ _ ?_ εcap εmerkle hc hm
  intro cs ok
  obtain ⟨b, run, out⟩ := hAccepted cs ok
  rcases bcs_duplex_merkle384_end_to_end_sound V g a hFalse live hl plan sched cs
      (trace cs) b (hQuery cs ok) (hState cs ok) run out with
    ⟨q, hq, _, hit⟩ | ⟨aliasing, _⟩ | ⟨r, hr, miss, _⟩
  · exact Or.inl (List.any_eq_true.mpr ⟨q, hq, hit⟩)
  · exact Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ok, decide_eq_true aliasing⟩))
  · exact Or.inr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨ok, List.any_eq_true.mpr ⟨r, hr, decide_eq_true miss⟩⟩))

/-- A realized branch supplies ordered coverage of every challenge.
The result holds for every duplex evaluator, including `runDuplex V.perm`.
Charge a root mismatch first, then a causal extraction miss on the remaining
runs. The measured-log collision theorem above identifies a root mismatch
as a capacity collision under its additional full-state hypothesis. -/
theorem bcs_duplex_merkle384_seen_bound
    (V : BcsVerifier384 P Q) (g : RbrGhost P Q V.receiver) (a : P.Stmt)
    (advance : WordDuplexState → List DuplexOp → WordDuplexState)
    (hFalse : ¬ P.Meaning a) (live : TranscriptPrefix BcsCommit384 → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p) (hp : ∀ i, 0 < V.card i)
    (strategy : SeenPlan BcsCommit384 V.verify.N) (sched : List (Fin V.verify.N))
    (trace : List Nat → List BcsRound384) (accepted : List Nat → Bool)
    (hAccepted : ∀ cs, accepted cs = true →
      ∃ b, V.run advance a (trace cs) = some b ∧ Q.Meaning b)
    (hSeen : ∀ cs, accepted cs = true → ∃ hist,
      runSeen? bcsQueryKey V.card strategy sched [[]] cs = some hist ∧
        bcsTranscript (trace cs) ∈ hist)
    (εcap εmerkle : ExactRat)
    (hc : (replyMass V.card hp sched (fun cs => accepted cs && bcsAlias (trace cs))).le εcap)
    (hm : (replyMass V.card hp sched (fun cs =>
      accepted cs && !bcsAlias (trace cs) && bcsMiss V (trace cs))).le εmerkle) :
    (replyMass V.card hp sched accepted).le
      (bcsTotalErrorBound (fsError g.badCard V.card hp sched) εcap εmerkle) := by
  let fallback : BcsCommit384 := ⟨default, []⟩
  refine fsPlan_union_bound g a V.card hp (strategy.toPlan bcsQueryKey fallback) sched live hl
    accepted _ _ ?_ εcap εmerkle hc hm
  intro cs ok
  cases bcsAlias (trace cs)
  case true => exact Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩))
  cases miss : bcsMiss V (trace cs)
  case true =>
    right; right
    rw [ok]
    rfl
  obtain ⟨b, run, out⟩ := hAccepted cs ok
  obtain ⟨hist, replay, ht⟩ := hSeen cs ok
  have ordered := seen_queries_in_order bcsQueryKey V.card strategy fallback sched cs hist
    replay (bcsTranscript (trace cs)) ht
  unfold BcsVerifier384.run at run
  split at run
  case isFalse => cases run
  rename_i checks
  have len : (bcsTranscript (trace cs)).length = V.receiver.N :=
    (List.length_map ..).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1)
  exact Or.inl (fs_accept_requires_revival_step g a hFalse live hl _ b _ ordered len
    ((bcsAnswers_of_no_miss V a _ miss).trans run) out)

set_option exponentiation.threshold 512 in
/-- Arithmetic specialization of the existing salted-Merkle estimate at
Q = 2^64. It describes only the Merkle term of the budget. -/
theorem bcs384_merkle_budget_q64 :
    (Aurora.Proof.Soundcalc.cdhz25MerkleErr 384 64).le
      (ExactRat.one.divPow2 179) := by decide

/-- Two realized rounds over four possible reply pairs. The second
query selects the first answer from the history. The identity permutation
and word selection here make the regression small enough to reduce in
the kernel. The independent depth-two test uses Prelude compression. -/
theorem bcs_two_round_replay_witness :
    let left : Digest384 := ⟨1,2,3,4,5,6⟩
    let right : Digest384 := ⟨7,8,9,10,11,12⟩
    let H := fun (x y : Digest384) => (⟨x.w0,x.w1,x.w2,y.w3,y.w4,y.w5⟩ : Digest384)
    let root := H left right
    let msg : BcsCommit384 := ⟨root, [(left, right)]⟩
    let rs : List BcsRound384 := [⟨msg,root,right,[⟨left,false⟩],1⟩,
      ⟨msg,root,left,[⟨right,true⟩],0⟩]
    let V : BcsVerifier384 bitZeroPres trivialTargetPres :=
      { perm := id, H := H, initial := fun _ => initDuplexState, card := fun _ => 2
        decode := fun d => d.w0.toNat, address := fun c => [c == 0]
        verify := ⟨2, fun _ tr => match tr with
          | [(some a, 1), (some b, 0)] =>
            if digest384Eq a right && digest384Eq b left then some () else none
          | _ => none⟩ }
    let plan : FsPlan BcsCommit384 2 := fun i hist =>
      let p := hist.headD []
      (if h : p.length = i.val then ⟨p, h⟩
       else ⟨List.replicate i.val (msg, 0), List.length_replicate⟩, msg)
    let live := fun p : TranscriptPrefix BcsCommit384 => p.map Prod.snd == [1,0]
    V.run (runDuplex V.perm) true rs = some () ∧ V.receiver.run true (bcsTranscript rs) = some () ∧
    V.run (runDuplex V.perm) true rs.reverse = none ∧ bcsAlias rs = false ∧ bcsMiss V rs = false ∧
    fsQueries V.card plan [0,1] [[]] [1,0] = [([],msg,1), ([(msg,1)],msg,0)] ∧
    planRevivalCount V.card live plan [0,1] [[]] = 1 ∧
    schedSpaceCard V.card ([0,1] : List (Fin 2)) = 4 := by
  intro left right H root msg rs V plan live
  have eqUnit (x y : Option Unit) (h : (x == y) = true) : x = y := beq_iff_eq.mp h
  refine ⟨eqUnit _ _ ?_, eqUnit _ _ ?_, eqUnit _ _ ?_, ?_, ?_, rfl, ?_, ?_⟩ <;> decide +kernel

/-- The third request revisits round zero with a longer log and a
different tape cell. The returned branch still contains the original
commit-time log and answer. Asking for round one first fails. -/
theorem bcs_cached_replay_witness :
    let root : Digest384 := ⟨1,2,3,4,5,6⟩
    let msg : BcsCommit384 := ⟨root, []⟩
    let later : BcsCommit384 := ⟨root, [(root, root)]⟩
    let plan : FsPlan BcsCommit384 2 := fun i hist =>
      let p := hist.headD []
      (if h : p.length = i.val then ⟨p, h⟩
       else ⟨List.replicate i.val (msg, 0), List.length_replicate⟩,
       if 2 < hist.length then later else msg)
    let replay := runSeen? bcsQueryKey (fun _ => 2) (checkSeen plan)
    replay [0,1,0] [[]] [1,0,0] = some [[(msg,1)], [(msg,1),(msg,0)], [(msg,1)], []] ∧
    replay [1] [[]] [0] = none := by
  exact ⟨rfl, rfl⟩

end Causal384

/-! ## 4. Typed External Verified Mount Interfaces (`ExternalMountSpec`) -/

/-- `CompPoly` zero-Mathlib `NTTFast.Packed` forward/inverse orthogonality contract. -/
structure CompPolyNttContract (R : Type) (n : Nat) where
  ring            : CommRingModel R
  ntt             : (Fin n → R) → (Fin n → R)
  intt            : (Fin n → R) → (Fin n → R)
  nttPacked       : (Fin n → R) → (Fin n → R)
  ntt_intt_left   : ∀ v : Fin n → R, intt (ntt v) = v
  ntt_intt_right  : ∀ v : Fin n → R, ntt (intt v) = v
  nttPacked_exact : ∀ v : Fin n → R, nttPacked v = ntt v

/-- Concrete $\mathbb{F}_3$ (`Fin 3`) ring model for a non-trivial radix-2 NTT witness (`ω = 2`). -/
@[expose] def f3RingModel : CommRingModel (Fin 3) where
  zero          := ⟨0, by decide⟩
  one           := ⟨1, by decide⟩
  add a b       := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b       := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a         := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Non-trivial size-2 NTT over $\mathbb{F}_3$ with primitive 2nd root `ω = 2` (`2^{-1} = 2`):
`ntt (a, b) = (a + b, a + 2b)` and `intt (x, y) = (2(x + y), 2(x + 2y))`. -/
@[expose] def f3Ntt2 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun v i =>
  let a := v ⟨0, by decide⟩
  let b := v ⟨1, by decide⟩
  if i.val = 0 then f3RingModel.add a b
  else f3RingModel.add a (f3RingModel.mul ⟨2, by decide⟩ b)

@[expose] def f3Intt2 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun v i =>
  let x := v ⟨0, by decide⟩
  let y := v ⟨1, by decide⟩
  if i.val = 0 then f3RingModel.mul ⟨2, by decide⟩ (f3RingModel.add x y)
  else f3RingModel.mul ⟨2, by decide⟩ (f3RingModel.add x (f3RingModel.mul ⟨2, by decide⟩ y))

/-- Closed inhabited `CompPolyNttContract` witness over $\mathbb{F}_3$ (`n = 2`, `0` Mathlib). -/
@[expose] def f3Ntt2Contract : CompPolyNttContract (Fin 3) 2 where
  ring            := f3RingModel
  ntt             := f3Ntt2
  intt            := f3Intt2
  nttPacked       := f3Ntt2
  ntt_intt_left   := fun v => by
    funext i
    unfold f3Intt2 f3Ntt2 f3RingModel
    dsimp only
    generalize hv0 : v ⟨0, by decide⟩ = x0
    generalize hv1 : v ⟨1, by decide⟩ = x1
    rcases x0 with ⟨a, ha⟩
    rcases x1 with ⟨b, hb⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [show v ⟨0, by decide⟩ = ⟨a, ha⟩ from hv0]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    | 1 =>
      rw [show v ⟨1, by decide⟩ = ⟨b, hb⟩ from hv1]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  ntt_intt_right  := fun v => by
    funext i
    unfold f3Ntt2 f3Intt2 f3RingModel
    dsimp only
    generalize hv0 : v ⟨0, by decide⟩ = x0
    generalize hv1 : v ⟨1, by decide⟩ = x1
    rcases x0 with ⟨a, ha⟩
    rcases x1 with ⟨b, hb⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [show v ⟨0, by decide⟩ = ⟨a, ha⟩ from hv0]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    | 1 =>
      rw [show v ⟨1, by decide⟩ = ⟨b, hb⟩ from hv1]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  nttPacked_exact := fun _ => rfl

/-- Proximity-gap regime classification for `ArkLib` mounts. -/
inductive ProximityRegime where
  | affineCombinerCWYZ26
  | johnsonLinearDKT26
  | binaryAdditiveBeyondJohnsonProhibitedDKTZ26
  deriving DecidableEq, Repr, Inhabited

/-- Typed `ArkLib` proximity-gap contract encoding `[CWYZ26]` `AffineCombiner`, `[DKT26]` linear-`n`
`JohnsonLinear` bounds, and the `[DKTZ26]` binary-additive beyond-Johnson prohibition. -/
structure ArkLibProximityContract where
  regime          : ProximityRegime
  isBinaryField   : Bool
  fieldSize       : Nat
  blockLen        : Nat
  msgLen          : Nat
  proxNum         : Nat
  proxDen         : Nat
  proxDenPos      : 0 < proxDen
  errorNum        : Nat
  errorDen        : Nat
  errorDenPos     : 0 < errorDen
  deriving DecidableEq, Repr

/-- `[DKTZ26]` Johnson-bound check: `(1 - δ)^2 ≥ ρ = msgLen / blockLen`, i.e.,
`(proxDen - proxNum)^2 * blockLen ≥ proxDen^2 * msgLen` and `proxNum ≤ proxDen`. -/
@[expose] def withinJohnsonBound (c : ArkLibProximityContract) : Bool :=
  decide (c.proxNum ≤ c.proxDen) &&
  decide ((c.proxDen - c.proxNum) * (c.proxDen - c.proxNum) * c.blockLen ≥
          c.proxDen * c.proxDen * c.msgLen)

/-- Static TCB admission gate for `ArkLibProximityContract`: rejects any contract invoking
`.binaryAdditiveBeyondJohnsonProhibitedDKTZ26` or claiming a binary-additive proximity radius
beyond the Johnson bound. -/
@[expose] def admitProximityContract (c : ArkLibProximityContract) : Bool :=
  match c.regime with
  | .binaryAdditiveBeyondJohnsonProhibitedDKTZ26 => false
  | .affineCombinerCWYZ26 =>
    (!c.isBinaryField || withinJohnsonBound c) && decide (0 < c.blockLen ∧ c.msgLen ≤ c.blockLen)
  | .johnsonLinearDKT26 =>
    withinJohnsonBound c && decide (0 < c.blockLen ∧ c.msgLen ≤ c.blockLen)

/-- **`[DKTZ26]` Beyond-Johnson Prohibition (`arkLib_binaryAdditive_beyondJohnson_rejected`):**
Any contract in `.binaryAdditiveBeyondJohnsonProhibitedDKTZ26`, or any binary-field contract whose
proximity radius violates `withinJohnsonBound`, is statically rejected by `admitProximityContract`. -/
theorem arkLib_binaryAdditive_beyondJohnson_rejected (c : ArkLibProximityContract)
    (hBad : c.regime = .binaryAdditiveBeyondJohnsonProhibitedDKTZ26 ∨
            (c.isBinaryField = true ∧ withinJohnsonBound c = false)) :
    admitProximityContract c = false := by
  rcases hBad with hReg | ⟨hBin, hOut⟩
  · simp [admitProximityContract, hReg]
  · unfold admitProximityContract
    cases c.regime <;> simp [hBin, hOut]

/-- Concrete admitted `[DKT26]` linear-`n` Johnson-bound contract (`ρ = 1/4`, `δ = 1/2`,
`(1 - 1/2)^2 = 1/4 ≥ ρ`). -/
@[expose] def dkt26RateQuarterContract : ArkLibProximityContract where
  regime        := .johnsonLinearDKT26
  isBinaryField := true
  fieldSize     := 18446744073709551616
  blockLen      := 1024
  msgLen        := 256
  proxNum       := 1
  proxDen       := 2
  proxDenPos    := by decide
  errorNum      := 1024
  errorDen      := 18446744073709551616
  errorDenPos   := by decide

/-- Verification provenance status of a native cryptographic crate/object mount. -/
inductive VerifyCrateStatus where
  | verifiedHax
  | verifiedHacl
  | verifiedHolLight
  | verifiedJasminSct
  | preVerificationUnverified
  deriving DecidableEq, Repr, Inhabited

/-- Static TCB admissibility predicate: `.preVerificationUnverified` is unconditionally rejected. -/
@[expose] def isTcbAdmissible : VerifyCrateStatus → Bool
  | .verifiedHax               => true
  | .verifiedHacl              => true
  | .verifiedHolLight          => true
  | .verifiedJasminSct         => true
  | .preVerificationUnverified => false

section

-- Std's list printer dispatches through a bit-mask matcher. These symbols
-- are atoms, so quoting and joining them directly preserves their syntax.
local instance : Repr (List String) where
  reprPrec xs _ := Std.Format.text ("[" ++ String.intercalate ", " (xs.map String.quote) ++ "]")

/-- Typed native object-code FFI mount contract (HOL-Light `.o` / Jasmin Spectre-`sct` AVX2). -/
structure NativeObjectFfiContract where
  crateName         : String
  targetArch        : String
  objectSymbols     : List String
  status            : VerifyCrateStatus
  specDigest        : Hash256
  spectreSctChecked : Bool
  deriving DecidableEq, Repr, Inhabited

end

/-- Static TCB admission check for native object FFI mounts: requires verified provenance,
mandatory Spectre-`sct` verification (`c.spectreSctChecked = true`), and at least one exported
object symbol (`0 < c.objectSymbols.length`). -/
@[expose] def admitNativeObjectFfi (c : NativeObjectFfiContract) : Bool :=
  isTcbAdmissible c.status && c.spectreSctChecked && decide (0 < c.objectSymbols.length)

/-- `s2n-bignum` HOL-Light verified `.o` native mount contract. -/
@[expose] def s2nBignumContract : NativeObjectFfiContract where
  crateName         := "s2n-bignum"
  targetArch        := "x86_64-linux-elf"
  objectSymbols     := ["bignum_montmul_p256", "bignum_add_p384", "curve25519_x25519_byte"]
  status            := .verifiedHolLight
  specDigest        := ⟨0x524e4249474e554d, 0x0000000000000001, 0, 0⟩
  spectreSctChecked := true

/-- `formosa-libjade` Jasmin Spectre-`sct` verified AVX2 ML-KEM / ML-DSA / Keccak4x mount contract. -/
@[expose] def formosaLibjadeAvx2Contract : NativeObjectFfiContract where
  crateName         := "formosa-libjade"
  targetArch        := "x86_64-avx2"
  objectSymbols     := ["jade_kem_mlkem_mlkem768_amd64_avx2",
                        "jade_sign_mldsa_mldsa65_amd64_avx2",
                        "jade_xof_shake256_amd64_avx2_4x"]
  status            := .verifiedJasminSct
  specDigest        := ⟨0x4c49424a41444532, 0x0000000000000002, 0, 0⟩
  spectreSctChecked := true

/-- Pre-verification crates statically barred from TCB admission. -/
@[expose] def libcruxSha3Contract : NativeObjectFfiContract where
  crateName         := "libcrux-sha3"
  targetArch        := "x86_64-avx2"
  objectSymbols     := ["libcrux_sha3_shake256_x4"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

@[expose] def libcruxAesContract : NativeObjectFfiContract where
  crateName         := "libcrux-aes"
  targetArch        := "x86_64-aesni"
  objectSymbols     := ["libcrux_aes_gcm_encrypt"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

@[expose] def libcruxP384Contract : NativeObjectFfiContract where
  crateName         := "libcrux-p384"
  targetArch        := "x86_64"
  objectSymbols     := ["libcrux_p384_ecdh"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

/-- Negative contract: HOL-Light functionally verified assembly whose Spectre-`sct` check is
`false` (`spectreSctChecked := false`), witnessing that TCB admission enforces speculative
constant-time checking in addition to functional verification. -/
@[expose] def unmitigatedAsmContract : NativeObjectFfiContract where
  crateName         := "unmitigated-asm"
  targetArch        := "x86_64-linux-elf"
  objectSymbols     := ["unmitigated_montmul_p256"]
  status            := .verifiedHolLight
  specDigest        := ⟨0x554e4d4954494741, 0x0000000000000003, 0, 0⟩
  spectreSctChecked := false

/-- **TCB Pre-Verification Rejection (`preVerification_rejected_from_tcb`):**
No `.preVerificationUnverified` crate may be admitted into the trusted computing base. -/
theorem preVerification_rejected_from_tcb (c : NativeObjectFfiContract)
    (hUnver : c.status = .preVerificationUnverified) :
    admitNativeObjectFfi c = false := by
  simp [admitNativeObjectFfi, isTcbAdmissible, hUnver]

/-- **TCB Spectre-`sct` General Rejection (`spectreSctFalse_rejected_from_tcb`):**
No native object FFI contract with `spectreSctChecked = false` may be admitted into the TCB. -/
theorem spectreSctFalse_rejected_from_tcb (c : NativeObjectFfiContract)
    (hUnchecked : c.spectreSctChecked = false) :
    admitNativeObjectFfi c = false := by
  simp [admitNativeObjectFfi, hUnchecked]

/-- **Concrete Unchecked Spectre-`sct` Rejection Witness (`uncheckedSpectreSct_rejected_from_tcb`):**
Even when `status = .verifiedHolLight` and `objectSymbols` is non-empty, omitting Spectre-`sct`
verification (`spectreSctChecked = false`) causes `admitNativeObjectFfi` to reject the contract. -/
theorem uncheckedSpectreSct_rejected_from_tcb :
    admitNativeObjectFfi unmitigatedAsmContract = false := by
  decide

/-- Unified external verified mount specification bundling `CompPoly`, `ArkLib`, and native FFI mounts. -/
structure ExternalMountSpec (R : Type) (n : Nat) where
  nttMount       : CompPolyNttContract R n
  proximityMount : ArkLibProximityContract
  nativeMounts   : List NativeObjectFfiContract
  proximityOk    : admitProximityContract proximityMount = true
  nativeMountsOk : nativeMounts.all admitNativeObjectFfi = true

/-- Closed inhabited witness of `ExternalMountSpec` admitting `f3Ntt2Contract`, `dkt26RateQuarterContract`,
`s2nBignumContract`, and `formosaLibjadeAvx2Contract`, while rejecting `libcrux-sha3`, `libcrux-aes`,
and `libcrux-p384`. -/
@[expose] def stdExternalMountSpec : ExternalMountSpec (Fin 3) 2 where
  nttMount       := f3Ntt2Contract
  proximityMount := dkt26RateQuarterContract
  nativeMounts   := [s2nBignumContract, formosaLibjadeAvx2Contract]
  proximityOk    := by decide
  nativeMountsOk := by decide

theorem externalMountSpec_tcb_policy_witness :
    admitProximityContract dkt26RateQuarterContract = true ∧
    admitNativeObjectFfi s2nBignumContract = true ∧
    admitNativeObjectFfi formosaLibjadeAvx2Contract = true ∧
    admitNativeObjectFfi libcruxSha3Contract = false ∧
    admitNativeObjectFfi libcruxAesContract = false ∧
    admitNativeObjectFfi libcruxP384Contract = false := by
  decide

/-! ## 5. Grover Grinding Half-Credit & `[CDHZ25]` Salted-Merkle Digest-Width Gate -/

/-- Post-quantum QROM security parameter tuple for proof-of-work grinding and salted-Merkle
word-duplex commitments. -/
structure QromSecurityParams where
  baseQromBits   : Nat
  powBits        : Nat
  digestBits     : Nat
  log2Q          : Nat
  targetQromBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Grover square-root QROM credit from `powBits` proof-of-work grinding (`powBits / 2` bits,
strictly less than classical `powBits` for any `powBits > 0`). -/
@[expose] def qromGrindingCredit (powBits : Nat) : Nat :=
  powBits / 2

/-- Effective QROM security bits adding Grover half-credit to `baseQromBits`. -/
@[expose] def qromEffectiveBits (p : QromSecurityParams) : Nat :=
  p.baseQromBits + qromGrindingCredit p.powBits

/-- `[CDHZ25]` minimum salted-Merkle digest width required for `targetQromBits` post-quantum
state-restoration security under `Q = 2 ^ log2Q` quantum random-oracle queries:
`targetQromBits + 3 * log2Q + 13`. -/
@[expose] def cdhz25RequiredDigestBits (targetQromBits log2Q : Nat) : Nat :=
  targetQromBits + 3 * log2Q + 13

/-- Maximum `[CDHZ25]` QROM state-restoration security bits achievable by a `digestBits`-wide
salted-Merkle hash under `Q = 2 ^ log2Q` quantum queries. -/
@[expose] def cdhz25AchievedQromBits (digestBits log2Q : Nat) : Nat :=
  digestBits - (3 * log2Q + 13)

/-- Static admission gate enforcing the `[CDHZ25]` salted-Merkle digest-width bound. -/
@[expose] def admitCdhz25DigestWidth (p : QromSecurityParams) : Bool :=
  decide (cdhz25RequiredDigestBits p.targetQromBits p.log2Q ≤ p.digestBits)

/-- **Grover Grinding Half-Credit (`qrom_grover_grinding_half_credit`):**
Under `Q` quantum random-oracle queries, proof-of-work grinding of `p.powBits` bits contributes
at most `p.powBits / 2` bits of security (`2 * credit ≤ powBits`, strictly less than full
`powBits` whenever `0 < p.powBits`). -/
theorem qrom_grover_grinding_half_credit (p : QromSecurityParams) :
    2 * qromGrindingCredit p.powBits ≤ p.powBits ∧
    qromEffectiveBits p = p.baseQromBits + p.powBits / 2 ∧
    (0 < p.powBits → qromGrindingCredit p.powBits < p.powBits) := by
  unfold qromGrindingCredit qromEffectiveBits
  have bound := Nat.mul_div_le p.powBits 2
  refine ⟨bound, rfl, fun hPos => Nat.lt_of_not_ge (fun h => ?_)⟩
  have twice := Nat.le_trans (Nat.mul_le_mul_left 2 h) bound
  rw [Nat.two_mul] at twice
  exact Nat.not_lt_of_ge twice (Nat.lt_add_of_pos_right hPos)

/-- **`[CDHZ25]` Salted-Merkle Digest-Width Gate Equivalence (`cdhz25_digest_width_gate_iff`):**
A parameter set passes `admitCdhz25DigestWidth` iff `p.digestBits ≥ p.targetQromBits + 3 * p.log2Q + 13`,
which is equivalent to `cdhz25AchievedQromBits p.digestBits p.log2Q ≥ p.targetQromBits`. -/
theorem cdhz25_digest_width_gate_iff (p : QromSecurityParams) :
    (admitCdhz25DigestWidth p = true ↔ p.digestBits ≥ p.targetQromBits + 3 * p.log2Q + 13) ∧
    (admitCdhz25DigestWidth p = true ↔
      p.targetQromBits ≤ cdhz25AchievedQromBits p.digestBits p.log2Q ∧
      3 * p.log2Q + 13 ≤ p.digestBits) := by
  constructor
  · unfold admitCdhz25DigestWidth cdhz25RequiredDigestBits
    rw [decide_eq_true_eq]
  · unfold admitCdhz25DigestWidth cdhz25RequiredDigestBits cdhz25AchievedQromBits
    rw [decide_eq_true_eq]
    rw [Nat.add_assoc]
    constructor
    · intro h
      have fit := Nat.le_trans (Nat.le_add_left (3 * p.log2Q + 13) p.targetQromBits) h
      exact ⟨(Nat.le_sub_iff_add_le fit).mpr h,fit⟩
    · rintro ⟨h,fit⟩
      exact (Nat.le_sub_iff_add_le fit).mp h

/-- Bit width of `DuplexDigest384` (`6 × UInt64 = 384` bits). -/
@[expose] def duplexDigest384Bits : Nat := 6 * 64

/-- Concrete `Q = 2^64` parameter sets comparing `256`-bit vs `384`-bit (`6 × UInt64`) digests
at `targetQromBits = 128` with `20`-bit PoW grinding (`10`-bit Grover credit). -/
@[expose] def qromParams256AtQ64 : QromSecurityParams where
  baseQromBits   := 118
  powBits        := 20
  digestBits     := 256
  log2Q          := 64
  targetQromBits := 128

@[expose] def qromParams384AtQ64 : QromSecurityParams where
  baseQromBits   := 118
  powBits        := 20
  digestBits     := duplexDigest384Bits
  log2Q          := 64
  targetQromBits := 128

/-- **`[CDHZ25]` Concrete `Q = 2^64` Digest Separation (`cdhz25_256bit_caps_51_and_384bit_clears_128`):**
At `Q = 2^64` (`log2Q = 64`), `256`-bit digests cap QROM security at `51 ≤ 51` bits (failing the
128-bit gate), whereas `384`-bit (`6 × UInt64`) word-duplex digests achieve `179 ≥ 128` bits and
clear the gate (with `20`-bit PoW grinding contributing exactly `10` Grover half-credit bits). -/
theorem cdhz25_256bit_caps_51_and_384bit_clears_128 :
    cdhz25AchievedQromBits qromParams256AtQ64.digestBits qromParams256AtQ64.log2Q ≤ 51 ∧
    admitCdhz25DigestWidth qromParams256AtQ64 = false ∧
    128 ≤ cdhz25AchievedQromBits qromParams384AtQ64.digestBits qromParams384AtQ64.log2Q ∧
    admitCdhz25DigestWidth qromParams384AtQ64 = true ∧
    qromGrindingCredit qromParams384AtQ64.powBits = 10 ∧
    qromEffectiveBits qromParams384AtQ64 = 128 := by
  decide

end Aurora.Proof.QromDuplex

end
