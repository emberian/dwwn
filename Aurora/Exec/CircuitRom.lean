module

public import Aurora.Exec.CircuitKnowledge
import all Aurora.Exec.CircuitKnowledge
import all Aurora.Exec.CircuitRbr
public import Aurora.Exec.CircuitAlphabet
public import Aurora.Exec.CircuitStatementCodec
public import Aurora.Proof.FsCounting
import all Aurora.Proof.FsCounting

/-!
# The circuit rounds in the classical random-oracle model

The deployed verifier derives five kinds of challenge from the labelled
transcript chain: the separation tape after the commitment, one coordinate
after each cubic message, the line challenge after the masked opening and
its two coefficients, the batching scalar `β` after the two line responses,
and the nonzero companion-mask combiner `γ` after `maskEval`. Each is a
function of the statement and the messages sent so far.

This module replaces that function by a lazily sampled random function of
the same address, and lets a classical adversary query it adaptively: at
each step it picks a transcript prefix it has already obtained, appends a
message, and receives the reply for that address. A repeated address returns
the first reply and keeps the first commitment-time log. After its last
query the adversary names the WHIR stages for each branch.

`circuit_rounds_rom_knowledge` bounds the fraction of reply tapes on which
some obtained branch is accepted while extraction from that branch's own
commitment-time log fails. The bound is the sum, over the queries made, of
the per-round counts `badCard` divided by the alphabet size, plus the mass
of tapes on which a branch passes the WHIR check although the `[1, γ]` linear
claim is false on the extracted table pair.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384.Rom

open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Proof.JaggedRound (Cancel nodup_iff)
open Aurora.Proof.QromDuplex

/-! ## Reply codes -/

/-- A reply below `(2^192)^d` read as `d` field elements, low digit first. -/
@[expose] def tapeOf : Nat → Nat → List W
  | 0, _ => []
  | d+1, c => challengeWord (c % 2^192) :: tapeOf d (c / 2^192)

@[expose] def tapeCode : List W → Nat
  | [] => 0
  | x :: xs => challengeNat x + 2^192 * tapeCode xs

private theorem pow_step (n : Nat) : (2^192)^(n+1) = (2^192)^n * 2^192 := Nat.pow_succ _ _

theorem tapeOf_length (d c : Nat) : (tapeOf d c).length = d := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih => rw [tapeOf, List.length_cons, ih]

theorem tapeOf_inj (d a b : Nat) (ha : a < (2^192)^d) (hb : b < (2^192)^d)
    (e : tapeOf d a = tapeOf d b) : a = b := by
  induction d generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at ha hb
    exact (Nat.lt_one_iff.mp ha).trans (Nat.lt_one_iff.mp hb).symm
  | succ d ih =>
    rw [tapeOf, tapeOf, List.cons.injEq] at e
    have pos : 0 < 2^192 := Nat.pow_pos (by decide)
    have low := congrArg challengeNat e.1
    rw [challengeNat_challengeWord _ (Nat.mod_lt _ pos),
      challengeNat_challengeWord _ (Nat.mod_lt _ pos)] at low
    rw [pow_step] at ha hb
    have high := ih _ _ ((Nat.div_lt_iff_lt_mul pos).mpr ha)
      ((Nat.div_lt_iff_lt_mul pos).mpr hb) e.2
    calc a = a % 2^192 + 2^192 * (a / 2^192) := (Nat.mod_add_div a _).symm
      _ = b % 2^192 + 2^192 * (b / 2^192) := by rw [low, high]
      _ = b := Nat.mod_add_div b _

theorem tapeOf_mem (d c : Nat) : tapeOf d c ∈ coinDraws fieldCoins d := by
  induction d generalizing c with
  | zero => exact .head _
  | succ d ih =>
    rw [tapeOf, coinDraws, List.ofFn, Fin.foldr_succ, List.foldr_cons]
    exact List.mem_flatMap.mpr ⟨_, mem_fieldCoins _, List.mem_map.mpr ⟨_, ih _, rfl⟩⟩

theorem tapeCode_lt (xs : List W) : tapeCode xs < (2^192)^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    rw [tapeCode, List.length_cons, pow_step, Nat.mul_comm ((2^192)^xs.length)]
    have step : challengeNat x + 2^192 * tapeCode xs < 2^192 * (tapeCode xs + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
      exact Nat.add_lt_add_left (challengeNat_lt x) _
    exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ ih)

theorem tapeOf_tapeCode (xs : List W) : tapeOf xs.length (tapeCode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 0 < 2^192 := Nat.pow_pos (by decide)
    rw [List.length_cons, tapeCode, tapeOf, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (challengeNat_lt x), challengeWord_challengeNat,
      Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (challengeNat_lt x), Nat.zero_add, ih]

/-- Map a reply code `c < 2^192 - 2^128` to a field element with nonzero `w2`,
matching `Scaled384.outside`. -/
@[expose] def outsideWord (c : Nat) : W :=
  let x := challengeWord c
  ⟨x.w0, x.w1, x.w2 + 1⟩

@[expose] def outsideCode (x : W) : Nat :=
  challengeNat ⟨x.w0, x.w1, x.w2 - 1⟩

theorem outsideCode_lt (x : W) (hne : x.w2 ≠ 0) : outsideCode x < 2^192 - 2^128 := by
  have hw2 : 0 < x.w2.toNat := Nat.pos_of_ne_zero (fun h => hne (UInt64.toNat.inj h))
  have sub_lt : (x.w2 - 1).toNat < 2^64 - 1 := by
    have h1 : (x.w2 - 1).toNat = x.w2.toNat - 1 := UInt64.toNat_sub_of_le x.w2 1 hw2
    have h2 : x.w2.toNat < 2^64 := x.w2.toNat_lt
    omega
  unfold outsideCode challengeNat
  dsimp only
  have h0 : x.w0.toNat < 2^64 := x.w0.toNat_lt
  have h1 : x.w1.toNat < 2^64 := x.w1.toNat_lt
  have step1 : x.w0.toNat + 2^64 * (x.w1.toNat + 2^64 * (x.w2 - 1).toNat) <
      2^64 * (x.w1.toNat + 1 + 2^64 * (x.w2 - 1).toNat) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have step2 : x.w1.toNat + 1 + 2^64 * (x.w2 - 1).toNat ≤
      2^64 * ((x.w2 - 1).toNat + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have step3 : 2^64 * (2^64 * ((x.w2 - 1).toNat + 1)) ≤ 2^192 - 2^128 := by
    have h3 : (x.w2 - 1).toNat + 1 ≤ 2^64 - 1 := sub_lt
    have h4 := Nat.mul_le_mul_left (2^128) h3
    have h5 : 2^64 * (2^64 * ((x.w2 - 1).toNat + 1)) = 2^128 * ((x.w2 - 1).toNat + 1) := by
      rw [← Nat.mul_assoc]
    rw [h5]
    exact Nat.le_trans h4 (by decide)
  exact Nat.lt_of_lt_of_le step1 (Nat.le_trans (Nat.mul_le_mul_left _ step2) step3)

theorem outsideWord_outsideCode (x : W) (hne : x.w2 ≠ 0) :
    outsideWord (outsideCode x) = x := by
  have hlt : outsideCode x < 2^192 :=
    Nat.lt_of_lt_of_le (outsideCode_lt x hne) (Nat.sub_le _ _)
  unfold outsideWord outsideCode
  rw [challengeWord_challengeNat ⟨x.w0, x.w1, x.w2 - 1⟩]
  dsimp only
  have hadd : x.w2 - 1 + 1 = x.w2 := UInt64.sub_add_cancel x.w2 1
  rw [hadd]

theorem outsideCode_outsideWord (c : Nat) (hc : c < 2^192 - 2^128) :
    outsideCode (outsideWord c) = c := by
  have hlt192 : c < 2^192 := Nat.lt_of_lt_of_le hc (Nat.sub_le _ _)
  have hw2_lt : c / 2^64 / 2^64 < 2^64 - 1 := by
    have h1 : c / (2^64 * 2^64) < (2^192 - 2^128) / 2^128 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^128)).mpr
      simpa using hc
    rw [Nat.div_div_eq_div_mul]
    exact h1
  unfold outsideCode outsideWord
  dsimp only
  rw [UInt64.add_sub_cancel (challengeWord c).w2 1]
  exact challengeNat_challengeWord c hlt192

private theorem nodup_subset_length {α : Type} [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have hx := sub x (.head _)
    have step := ih (ys.erase x) rest (fun y hy =>
      (List.mem_erase_of_ne (fun e => fresh (by subst e; exact hy))).mpr (sub y (.tail _ hy)))
    rw [List.length_erase_of_mem hx] at step
    have pos : 0 < ys.length := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

private theorem nodup_map_on {α β : Type} (f : α → β) (xs : List α) (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  refine List.Pairwise.map f (R := fun a b => f a ≠ f b) (fun _ _ p => p)
    (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd))
  intro a b ha hb ne e
  exact ne (inj a ha b hb e)

private theorem words_nodup (L : List Nat) (nd : L.Nodup) (small : ∀ c ∈ L, c < 2^192) :
    (L.map challengeWord).Nodup :=
  nodup_map_on _ _ nd (fun a ha b hb e => by
    have h := congrArg challengeNat e
    rwa [challengeNat_challengeWord _ (small a ha), challengeNat_challengeWord _ (small b hb)] at h)

private theorem outsideWords_nodup (L : List Nat) (nd : L.Nodup)
    (small : ∀ c ∈ L, c < 2^192 - 2^128) :
    (L.map outsideWord).Nodup :=
  nodup_map_on _ _ nd (fun a ha b hb e => by
    have h := congrArg outsideCode e
    rwa [outsideCode_outsideWord _ (small a ha), outsideCode_outsideWord _ (small b hb)] at h)

private theorem all_filter {α : Type} (p : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true) :
    (l.filter p).length = l.length := by
  rw [List.filter_eq_self.mpr h]

private theorem none_live {L : List Nat} {P : Nat → Prop} (lit : ∀ c ∈ L, P c)
    (no : ∀ c, ¬ P c) (n : Nat) : L.length ≤ n := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons c cs => exact absurd (lit c (.head _)) (no c)

/-! ## Moves, addresses and phases -/

/-- A prover message. The commitment carries the log of compression calls
made before it was sent. That log is the extractor's only input, and it is
not part of the address the reply depends on. -/
inductive Move where
  | commit (root : Digest384) (log : PreChallenge384)
  | cubic (m : Words W)
  | masked (o : Opening W) (k0 k1 : W)
  | answer (ra rb : W)
  | mask (sigma : W)

/-- What the verifier sees of a move. -/
inductive Public where
  | commit (root : Digest384)
  | cubic (m : Words W)
  | masked (o : Opening W) (k0 k1 : W)
  | answer (ra rb : W)
  | mask (sigma : W)
  deriving DecidableEq

@[expose] def Move.pub : Move → Public
  | .commit root _ => .commit root
  | .cubic m => .cubic m
  | .masked o k0 k1 => .masked o k0 k1
  | .answer ra rb => .answer ra rb
  | .mask sigma => .mask sigma

abbrev Address := List (Public × Nat) × Public

@[expose] def address : QueryKey Move Address :=
  fun p m => (p.map fun x => (x.1.pub, x.2), m.pub)

inductive Phase where
  | start
  | cubic (root : Digest384) (log : PreChallenge384) (ts : List W) (tr : RoundLog W)
  | sealed (root : Digest384) (log : PreChallenge384) (ts : List W) (tr : RoundLog W)
      (o : Opening W) (k0 k1 e : W)
  | batched (root : Digest384) (log : PreChallenge384) (ts : List W) (tr : RoundLog W)
      (o : Opening W) (k0 k1 e ra rb β : W)
  | done (root : Digest384) (log : PreChallenge384) (ts : List W) (tr : RoundLog W)
      (o : Opening W) (k0 k1 e ra rb β sigma γ : W)
  | dead

/-- Read one move and its reply. A move of the wrong kind for the round,
or a reply outside the round's alphabet, ends the branch. -/
@[expose] def advance (d : Nat) : Phase → Move × Nat → Phase
  | .start, (.commit root log, c) =>
    if c < (2^192)^d then .cubic root log (tapeOf d c) [] else .dead
  | .cubic root log ts tr, (.cubic m, c) =>
    if tr.length < d ∧ c < 2^192 then .cubic root log ts (tr ++ [(m, challengeWord c)]) else .dead
  | .cubic root log ts tr, (.masked o k0 k1, c) =>
    if tr.length = d ∧ c < 2^192 then .sealed root log ts tr o k0 k1 (challengeWord c) else .dead
  | .sealed root log ts tr o k0 k1 e, (.answer ra rb, c) =>
    if c < 2^192 then .batched root log ts tr o k0 k1 e ra rb (challengeWord c) else .dead
  | .batched root log ts tr o k0 k1 e ra rb β, (.mask sigma, c) =>
    if c < 2^192 - 2^128 then .done root log ts tr o k0 k1 e ra rb β sigma (outsideWord c) else .dead
  | _, _ => .dead

@[expose] def phaseOf (d : Nat) (p : List (Move × Nat)) : Phase := p.foldl (advance d) .start

theorem advance_start (d : Nat) (root : Digest384) (log : PreChallenge384) (c : Nat) :
    advance d .start (.commit root log, c) =
      if c < (2^192)^d then .cubic root log (tapeOf d c) [] else .dead := rfl

theorem advance_cubic (d : Nat) (root : Digest384) (log : PreChallenge384) (ts : List W)
    (tr : RoundLog W) (m : Words W) (c : Nat) :
    advance d (.cubic root log ts tr) (.cubic m, c) =
      if tr.length < d ∧ c < 2^192 then .cubic root log ts (tr ++ [(m, challengeWord c)])
      else .dead := rfl

theorem advance_masked (d : Nat) (root : Digest384) (log : PreChallenge384) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 : W) (c : Nat) :
    advance d (.cubic root log ts tr) (.masked o k0 k1, c) =
      if tr.length = d ∧ c < 2^192 then .sealed root log ts tr o k0 k1 (challengeWord c)
      else .dead := rfl

theorem advance_answer (d : Nat) (root : Digest384) (log : PreChallenge384) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb : W) (c : Nat) :
    advance d (.sealed root log ts tr o k0 k1 e) (.answer ra rb, c) =
      if c < 2^192 then .batched root log ts tr o k0 k1 e ra rb (challengeWord c) else .dead := rfl

theorem advance_mask (d : Nat) (root : Digest384) (log : PreChallenge384) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β sigma : W) (c : Nat) :
    advance d (.batched root log ts tr o k0 k1 e ra rb β) (.mask sigma, c) =
      if c < 2^192 - 2^128 then .done root log ts tr o k0 k1 e ra rb β sigma (outsideWord c)
      else .dead := rfl

theorem advance_dead (d : Nat) (mc : Move × Nat) : advance d .dead mc = .dead := by
  obtain ⟨m,c⟩ := mc
  cases m <;> rfl

@[expose] def rounds (d : Nat) : Phase → Nat
  | .start => 0
  | .cubic _ _ _ tr => tr.length + 1
  | .sealed .. => d + 2
  | .batched .. => d + 3
  | .done .. => d + 4
  | .dead => 0

theorem advance_rounds (d : Nat) (ph : Phase) (mc : Move × Nat)
    (alive : advance d ph mc ≠ .dead) : rounds d (advance d ph mc) = rounds d ph + 1 := by
  obtain ⟨m,c⟩ := mc
  cases ph with
  | start =>
    cases m with
    | commit root log =>
      rw [advance_start] at alive ⊢
      by_cases h : c < (2^192)^d
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h] at alive; exact absurd rfl alive
    | cubic _ | masked _ _ _ | answer _ _ | mask _ => exact absurd rfl alive
  | cubic root log ts tr =>
    cases m with
    | commit _ _ | answer _ _ | mask _ => exact absurd rfl alive
    | cubic w =>
      rw [advance_cubic] at alive ⊢
      by_cases h : tr.length < d ∧ c < 2^192
      · rw [ite_eq_left h]
        show (tr ++ [(w, challengeWord c)]).length + 1 = tr.length + 1 + 1
        rw [List.length_append]
        rfl
      · rw [ite_eq_right h] at alive; exact absurd rfl alive
    | masked o k0 k1 =>
      rw [advance_masked] at alive ⊢
      by_cases h : tr.length = d ∧ c < 2^192
      · rw [ite_eq_left h]
        show d + 2 = tr.length + 1 + 1
        rw [h.1]
      · rw [ite_eq_right h] at alive; exact absurd rfl alive
  | sealed root log ts tr o k0 k1 e =>
    cases m with
    | commit _ _ | cubic _ | masked _ _ _ | mask _ => exact absurd rfl alive
    | answer ra rb =>
      rw [advance_answer] at alive ⊢
      by_cases h : c < 2^192
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h] at alive; exact absurd rfl alive
  | batched root log ts tr o k0 k1 e ra rb β =>
    cases m with
    | commit _ _ | cubic _ | masked _ _ _ | answer _ _ => exact absurd rfl alive
    | mask sigma =>
      rw [advance_mask] at alive ⊢
      by_cases h : c < 2^192 - 2^128
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h] at alive; exact absurd rfl alive
  | done _ _ _ _ _ _ _ _ _ _ _ _ _ => cases m <;> exact absurd rfl alive
  | dead => exact absurd (advance_dead d (m,c)) alive

private theorem fold_dead (d : Nat) (p : List (Move × Nat)) :
    p.foldl (advance d) .dead = .dead := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, advance_dead, ih]

private theorem fold_rounds (d : Nat) (p : List (Move × Nat)) (ph : Phase)
    (alive : p.foldl (advance d) ph ≠ .dead) :
    rounds d (p.foldl (advance d) ph) = rounds d ph + p.length := by
  induction p generalizing ph with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons] at alive ⊢
    have step : advance d ph x ≠ .dead := fun e => alive (by rw [e, fold_dead])
    rw [ih _ alive, advance_rounds d ph x step, List.length_cons]
    omega

/-- A branch that has not ended has consumed exactly as many moves as its
phase records. In particular a finished branch has `d + 4` of them. -/
theorem phase_length (d : Nat) (p : List (Move × Nat)) (alive : phaseOf d p ≠ .dead) :
    rounds d (phaseOf d p) = p.length :=
  (fold_rounds d p .start alive).trans (Nat.zero_add _)

theorem phase_snoc (d : Nat) (p : List (Move × Nat)) (mc : Move × Nat) :
    phaseOf d (p ++ [mc]) = advance d (phaseOf d p) mc := by
  rw [phaseOf, List.foldl_append]
  rfl

/-! ## The state function -/

@[expose] def wires (s : CircuitDynamicStatement) (t : Array W) : Array W :=
  (witnessOfTable s t).privWires

@[expose] def invalid (s : CircuitDynamicStatement) (t : Array W) : Bool :=
  !s.circuit.evalClear gf192RingModel s.pubInputs (wires s t)

/-- The verifier's running claim equals the masked sum of the decoded wires. -/
@[expose] def cubicLive (s : CircuitDynamicStatement) (t : Array W) (ts : List W)
    (tr : RoundLog W) : Bool :=
  decide (replay gf192RingModel gf192Zero tr =
    maskedSum gf192RingModel
      (columns gf192RingModel s.circuit s.pubInputs (wires s t) (tauPoint gf192RingModel ts))
      (pads s.numWires s.circuit.depth (Decode.tab t)) tr)

@[expose] def lineOf (s : CircuitDynamicStatement) (tr : RoundLog W) : Words Lin :=
  linearColumns s.depth s.numWires s.circuit s.pubInputs
    (atPoint gf192RingModel (m := s.circuit.depth) tr)

@[expose] def maskOf (s : CircuitDynamicStatement) (tr : RoundLog W) : Lin :=
  linearPadClaim s.depth s.numWires (tr.map Prod.snd)

@[expose] def weightOf (s : CircuitDynamicStatement) (ts : List W) (tr : RoundLog W) : W :=
  eqAt gf192RingModel (tauPoint gf192RingModel (m := s.circuit.depth) ts)
    (atPoint gf192RingModel (m := s.circuit.depth) tr)

@[expose] def canon (s : CircuitDynamicStatement) (t : Array W) (tr : RoundLog W) (e : W) : W × W :=
  (gf192AddExec (Decode.tab t (s.base+3)) (gf192MulExec e ((lineOf s tr).1.eval (Decode.tab t))),
   gf192AddExec (Decode.tab t (s.base+4)) (gf192MulExec e ((lineOf s tr).2.1.eval (Decode.tab t))))

@[expose] def wrongSeal (s : CircuitDynamicStatement) (t : Array W) (ts : List W)
    (tr : RoundLog W) (o : Opening W) : Bool :=
  decide (o ≠ expectedSeal s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
    (maskOf s tr) (weightOf s ts tr) (Decode.tab t))

@[expose] def sealLive (s : CircuitDynamicStatement) (t : Array W) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 e : W) : Bool :=
  wrongSeal s t ts tr o &&
    allSix s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
      (maskOf s tr) (weightOf s ts tr) e o (answered k0 k1 (canon s t tr) e) (Decode.tab t)

@[expose] def batchClaim (s : CircuitDynamicStatement) (ts : List W) (tr : RoundLog W)
    (o : Opening W) (k0 k1 e ra rb β : W) : Lin :=
  batch s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
    (maskOf s tr) (weightOf s ts tr) e β o ⟨k0,k1,ra,rb⟩

@[expose] def batchLive (s : CircuitDynamicStatement) (t : Array W) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β : W) : Bool :=
  wrongSeal s t ts tr o &&
    decide ((batchClaim s ts tr o k0 k1 e ra rb β).eval (Decode.tab t) = gf192Zero)

@[expose] def gammaLive (s : CircuitDynamicStatement) (t : Array W × Array W) (ts : List W)
    (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β sigma γ : W) : Bool :=
  wrongSeal s t.1 ts tr o &&
    combinedClaimHolds (batchClaim s ts tr o k0 k1 e ra rb β) sigma γ t

@[expose] def withTables (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (k : Array W × Array W → Bool) : Bool :=
  match extractTables384 s.depth root log with
  | none => false
  | some t => k t

theorem withTables_true {s : CircuitDynamicStatement} {root : Digest384} {log : PreChallenge384}
    {k : Array W × Array W → Bool} (h : withTables s root log k = true) :
    ∃ t, extractTables384 s.depth root log = some t ∧ k t = true := by
  unfold withTables at h
  cases e : extractTables384 s.depth root log with
  | none => rw [e] at h; cases h
  | some t => rw [e] at h; exact ⟨t, rfl, h⟩

theorem withTables_of {s : CircuitDynamicStatement} {root : Digest384} {log : PreChallenge384}
    {t : Array W × Array W} (e : extractTables384 s.depth root log = some t)
    (k : Array W × Array W → Bool) :
    withTables s root log k = k t := by
  unfold withTables
  rw [e]

/-- A prefix is live when its commitment-time log decodes to a table pair whose
wires violate the circuit, and the transcript so far is still consistent with
that table pair. -/
@[expose] def liveOf (s : CircuitDynamicStatement) : Phase → Bool
  | .cubic root log ts tr => withTables s root log fun t => invalid s t.1 && cubicLive s t.1 ts tr
  | .sealed root log ts tr o k0 k1 e => withTables s root log fun t =>
      invalid s t.1 && (cubicLive s t.1 ts tr || sealLive s t.1 ts tr o k0 k1 e)
  | .batched root log ts tr o k0 k1 e ra rb β => withTables s root log fun t =>
      invalid s t.1 && (cubicLive s t.1 ts tr || batchLive s t.1 ts tr o k0 k1 e ra rb β)
  | .done root log ts tr o k0 k1 e ra rb β sigma γ => withTables s root log fun t =>
      invalid s t.1 && (cubicLive s t.1 ts tr || batchLive s t.1 ts tr o k0 k1 e ra rb β ||
        gammaLive s t ts tr o k0 k1 e ra rb β sigma γ)
  | _ => false

theorem liveOf_cubic (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) :
    liveOf s (.cubic root log ts tr) =
      withTables s root log (fun t => invalid s t.1 && cubicLive s t.1 ts tr) := rfl

theorem liveOf_sealed (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e : W) :
    liveOf s (.sealed root log ts tr o k0 k1 e) =
      withTables s root log (fun t =>
        invalid s t.1 && (cubicLive s t.1 ts tr || sealLive s t.1 ts tr o k0 k1 e)) := rfl

theorem liveOf_batched (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β : W) :
    liveOf s (.batched root log ts tr o k0 k1 e ra rb β) =
      withTables s root log (fun t =>
        invalid s t.1 && (cubicLive s t.1 ts tr || batchLive s t.1 ts tr o k0 k1 e ra rb β)) := rfl

theorem liveOf_done (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β sigma γ : W) :
    liveOf s (.done root log ts tr o k0 k1 e ra rb β sigma γ) =
      withTables s root log (fun t =>
        invalid s t.1 && (cubicLive s t.1 ts tr || batchLive s t.1 ts tr o k0 k1 e ra rb β ||
          gammaLive s t ts tr o k0 k1 e ra rb β sigma γ)) := rfl

/-! ## One bound per round -/

@[expose] def card (d : Nat) (i : Nat) : Nat :=
  if i = 0 then (2^192)^d else if i = d + 3 then 2^192 - 2^128 else 2^192

theorem card_pos (d i : Nat) : 0 < card d i := by
  unfold card
  split
  · exact Nat.pow_pos (Nat.pow_pos (by decide))
  · split
    · decide
    · exact Nat.pow_pos (by decide)

/-- Replies that can turn a dead prefix live: `d` of every `2^192` separation
tapes, three per cubic round, two line challenges, five batching scalars,
and one companion-mask combiner `γ`. -/
@[expose] def badCard (d : Nat) (i : Nat) : Nat :=
  if i = 0 then d * (2^192)^(d-1)
  else if i ≤ d then 3
  else if i = d + 1 then 2
  else if i = d + 2 then 5
  else 1

private theorem tau_arith (d a : Nat) (h : a * 2^192 ≤ d * (2^192)^d) :
    a ≤ d * (2^192)^(d-1) := by
  have pos : 0 < 2^192 := Nat.pow_pos (by decide)
  cases d with
  | zero =>
    rw [Nat.zero_mul] at h
    cases Nat.eq_zero_or_pos a with
    | inl z => rw [z]; exact Nat.zero_le _
    | inr p => exact absurd (Nat.lt_of_lt_of_le (Nat.mul_pos p pos) h) (Nat.lt_irrefl 0)
  | succ n =>
    rw [Nat.add_sub_cancel]
    rw [pow_step, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h pos

attribute [local irreducible] fieldRange

theorem flip_start (s : CircuitDynamicStatement) (m : Move) (L : List Nat) (nd : L.Nodup)
    (lit : ∀ c ∈ L, liveOf s (advance s.circuit.depth .start (m,c)) = true) :
    L.length ≤ s.circuit.depth * (2^192)^(s.circuit.depth - 1) := by
  cases m with
  | cubic _ | masked _ _ _ | answer _ _ | mask _ =>
    exact none_live lit (fun _ h => Bool.false_ne_true h) _
  | commit root log =>
    have each : ∀ c ∈ L, c < (2^192)^s.circuit.depth ∧
        liveOf s (.cubic root log (tapeOf s.circuit.depth c) []) = true := by
      intro c hc
      have h := lit c hc
      rw [advance_start] at h
      by_cases r : c < (2^192)^s.circuit.depth
      · rw [ite_eq_left r] at h; exact ⟨r, h⟩
      · rw [ite_eq_right r] at h; exact absurd h Bool.false_ne_true
    cases L with
    | nil => exact Nat.zero_le _
    | cons c0 rest =>
      have h0 := (each c0 (.head _)).2
      rw [liveOf_cubic] at h0
      obtain ⟨t, decoded, k0⟩ := withTables_true h0
      have facts : ∀ c ∈ c0 :: rest, c < (2^192)^s.circuit.depth ∧
          cubicLive s t.1 (tapeOf s.circuit.depth c) [] = true := by
        intro c hc
        obtain ⟨r, live⟩ := each c hc
        rw [liveOf_cubic, withTables_of decoded] at live
        exact ⟨r, (Bool.and_eq_true_iff.mp live).2⟩
      have inv : (!s.circuit.evalClear gf192RingModel s.pubInputs (wires s t.1)) = true :=
        (Bool.and_eq_true_iff.mp k0).1
      have nz := CircuitRbr.nonzero gf192RingModel s.circuit s.pubInputs (wires s t.1)
        ((Bool.not_eq_true' _).mp inv)
      have bound := tau_separation_bound gf192RingModel gf192_cancel
        (defect gf192RingModel ∘ triples gf192RingModel s.circuit s.pubInputs (wires s t.1))
        nz fieldCoins fieldCoins_nodup
      have tnd : ((c0 :: rest).map (tapeOf s.circuit.depth)).Nodup :=
        nodup_map_on _ _ nd (fun a ha b hb e =>
          tapeOf_inj s.circuit.depth a b (facts a ha).1 (facts b hb).1 e)
      have sub : ∀ x ∈ (c0 :: rest).map (tapeOf s.circuit.depth),
          x ∈ (coinDraws fieldCoins s.circuit.depth).filter (fun cs =>
            decide (Aurora.Proof.MBP.mle gf192RingModel
              (defect gf192RingModel ∘ triples gf192RingModel s.circuit s.pubInputs (wires s t.1))
              (tauPoint gf192RingModel cs) = gf192RingModel.zero)) := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        refine List.mem_filter.mpr ⟨tapeOf_mem _ c, decide_eq_true ?_⟩
        have live : replay gf192RingModel gf192Zero [] =
            maskedSum gf192RingModel
              (columns gf192RingModel s.circuit s.pubInputs (wires s t.1)
                (tauPoint gf192RingModel (tapeOf s.circuit.depth c)))
              (pads s.numWires s.circuit.depth (Decode.tab t.1)) [] :=
          of_decide_eq_true (facts c hc).2
        rw [maskedSum, residual] at live
        change gf192RingModel.zero = gf192RingModel.add
          (total gf192RingModel (columns gf192RingModel s.circuit s.pubInputs (wires s t.1)
            (tauPoint gf192RingModel (tapeOf s.circuit.depth c)))) gf192RingModel.zero at live
        rw [gf192RingModel.add_zero] at live
        rw [← total_eq_mle]
        exact live.symm
      have count := nodup_subset_length _ _ tnd sub
      rw [List.length_map] at count
      rw [coinDraws_card, fieldCoins_length] at bound
      exact tau_arith _ _ (Nat.le_trans (Nat.mul_le_mul_right _ count) bound)

theorem flip_cubic (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (m : Move) (L : List Nat) (nd : L.Nodup)
    (dead : liveOf s (.cubic root log ts tr) = false)
    (lit : ∀ c ∈ L, liveOf s (advance s.circuit.depth (.cubic root log ts tr) (m,c)) = true) :
    L.length ≤ if tr.length < s.circuit.depth then 3 else if tr.length = s.circuit.depth then 2 else 0 := by
  cases m with
  | commit _ _ | answer _ _ | mask _ =>
    exact none_live lit (fun _ h => Bool.false_ne_true h) _
  | cubic w =>
    have each : ∀ c ∈ L, (tr.length < s.circuit.depth ∧ c < 2^192) ∧
        liveOf s (.cubic root log ts (tr ++ [(w, challengeWord c)])) = true := by
      intro c hc
      have h := lit c hc
      rw [advance_cubic] at h
      by_cases r : tr.length < s.circuit.depth ∧ c < 2^192
      · rw [ite_eq_left r] at h; exact ⟨r, h⟩
      · rw [ite_eq_right r] at h; exact absurd h Bool.false_ne_true
    cases L with
    | nil => exact Nat.zero_le _
    | cons c0 rest =>
      have lt := (each c0 (.head _)).1.1
      rw [ite_eq_left lt]
      have h0 := (each c0 (.head _)).2
      rw [liveOf_cubic] at h0
      obtain ⟨t, decoded, k0⟩ := withTables_true h0
      have inv : invalid s t.1 = true := (Bool.and_eq_true_iff.mp k0).1
      rw [liveOf_cubic, withTables_of decoded, inv, Bool.true_and] at dead
      have wrong : replay gf192RingModel gf192Zero tr ≠
          maskedSum gf192RingModel
            (columns gf192RingModel s.circuit s.pubInputs (wires s t.1) (tauPoint gf192RingModel ts))
            (pads s.numWires s.circuit.depth (Decode.tab t.1)) tr :=
        fun same => Bool.false_ne_true (dead.symm.trans (decide_eq_true same))
      have good : ∀ x ∈ (c0 :: rest).map challengeWord,
          replay gf192RingModel gf192Zero (tr ++ [(w,x)]) =
            maskedSum gf192RingModel
              (columns gf192RingModel s.circuit s.pubInputs (wires s t.1) (tauPoint gf192RingModel ts))
              (pads s.numWires s.circuit.depth (Decode.tab t.1)) (tr ++ [(w,x)]) := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have h := (each c hc).2
        rw [liveOf_cubic, withTables_of decoded] at h
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      have b := badRound_le gf192RingModel gf192_cancel _ _ gf192Zero tr lt w wrong _
        (words_nodup _ nd (fun c hc => (each c hc).1.2)) good
      rw [List.length_map] at b
      exact b
  | masked o k0 k1 =>
    have each : ∀ c ∈ L, (tr.length = s.circuit.depth ∧ c < 2^192) ∧
        liveOf s (.sealed root log ts tr o k0 k1 (challengeWord c)) = true := by
      intro c hc
      have h := lit c hc
      rw [advance_masked] at h
      by_cases r : tr.length = s.circuit.depth ∧ c < 2^192
      · rw [ite_eq_left r] at h; exact ⟨r, h⟩
      · rw [ite_eq_right r] at h; exact absurd h Bool.false_ne_true
    cases L with
    | nil => exact Nat.zero_le _
    | cons c0 rest =>
      have full := (each c0 (.head _)).1.1
      rw [ite_eq_right (by rw [full]; exact Nat.lt_irrefl _), ite_eq_left full]
      have h0 := (each c0 (.head _)).2
      rw [liveOf_sealed] at h0
      obtain ⟨t, decoded, live0⟩ := withTables_true h0
      have inv : invalid s t.1 = true := (Bool.and_eq_true_iff.mp live0).1
      rw [liveOf_cubic, withTables_of decoded, inv, Bool.true_and] at dead
      have all : ∀ x ∈ (c0 :: rest).map challengeWord, sealLive s t.1 ts tr o k0 k1 x = true := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have h := (each c hc).2
        rw [liveOf_sealed, withTables_of decoded, inv, Bool.true_and, dead, Bool.false_or] at h
        exact h
      have b := response_false_le gf192_cancel s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1
        (lineOf s tr).2.2 (maskOf s tr) (weightOf s ts tr) o k0 k1 (canon s t.1 tr) (Decode.tab t.1)
        s.capacity _ (words_nodup _ nd (fun c hc => (each c hc).1.2))
      have size := Nat.le_trans (Nat.le_of_eq (all_filter _ _ all).symm) b
      rw [List.length_map] at size
      exact size

/-- Passing all six equations on the decoded table fixes both line responses. -/
theorem allSix_response (m base : Nat) (a b c mask : Lin) (w e : W) (o : Opening W)
    (z : Response) (f : Tab) (fit : base + 7 ≤ 2^m)
    (pass : allSix m base a b c mask w e o z f = true) :
    z.ra = gf192AddExec (f (base+3)) (gf192MulExec e (a.eval f)) ∧
    z.rb = gf192AddExec (f (base+4)) (gf192MulExec e (b.eval f)) := by
  have hr (i : Nat) (h : i < 7) := Lin.eval_cell m (base+i) f
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h base) fit)
  have rows := of_decide_eq_true pass
  simp only [residualValues, residuals, List.map_cons, List.map_nil,
    List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true,
    Lin.eval_add, Lin.eval_scale, Lin.eval_const, hr 0 (by decide), hr 1 (by decide),
    hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide), hr 6 (by decide)] at rows
  obtain ⟨_,_,_,hu,hv,_⟩ := rows
  exact ⟨(gf192RingModel.neg_unique hu).symm, (gf192RingModel.neg_unique hv).symm⟩

theorem flip_sealed (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e : W) (m : Move) (L : List Nat)
    (nd : L.Nodup) (dead : liveOf s (.sealed root log ts tr o k0 k1 e) = false)
    (lit : ∀ c ∈ L,
      liveOf s (advance s.circuit.depth (.sealed root log ts tr o k0 k1 e) (m,c)) = true) :
    L.length ≤ 5 := by
  cases m with
  | commit _ _ | cubic _ | masked _ _ _ | mask _ =>
    exact none_live lit (fun _ h => Bool.false_ne_true h) _
  | answer ra rb =>
    have each : ∀ c ∈ L, c < 2^192 ∧
        liveOf s (.batched root log ts tr o k0 k1 e ra rb (challengeWord c)) = true := by
      intro c hc
      have h := lit c hc
      rw [advance_answer] at h
      by_cases r : c < 2^192
      · rw [ite_eq_left r] at h; exact ⟨r, h⟩
      · rw [ite_eq_right r] at h; exact absurd h Bool.false_ne_true
    cases L with
    | nil => exact Nat.zero_le _
    | cons c0 rest =>
      have h0 := (each c0 (.head _)).2
      rw [liveOf_batched] at h0
      obtain ⟨t, decoded, live0⟩ := withTables_true h0
      have inv : invalid s t.1 = true := (Bool.and_eq_true_iff.mp live0).1
      rw [liveOf_sealed, withTables_of decoded, inv, Bool.true_and] at dead
      obtain ⟨noCubic, noSeal⟩ := Bool.or_eq_false_iff.mp dead
      have hits : ∀ x ∈ (c0 :: rest).map challengeWord,
          batchLive s t.1 ts tr o k0 k1 e ra rb x = true := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have h := (each c hc).2
        rw [liveOf_batched, withTables_of decoded, inv, Bool.true_and, noCubic, Bool.false_or] at h
        exact h
      have wrong : wrongSeal s t.1 ts tr o = true :=
        (Bool.and_eq_true_iff.mp (hits _ (List.mem_map_of_mem (.head _)))).1
      have notSix : allSix s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
          (maskOf s tr) (weightOf s ts tr) e o ⟨k0,k1,ra,rb⟩ (Decode.tab t.1) = false := by
        cases six : allSix s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
            (maskOf s tr) (weightOf s ts tr) e o ⟨k0,k1,ra,rb⟩ (Decode.tab t.1) with
        | false => rfl
        | true =>
          obtain ⟨ea, eb⟩ := allSix_response _ _ _ _ _ _ _ _ _ _ _ s.capacity six
          have same : answered k0 k1 (canon s t.1 tr) e = ⟨k0,k1,ra,rb⟩ := by
            show Response.mk k0 k1 (canon s t.1 tr e).1 (canon s t.1 tr e).2 = Response.mk k0 k1 ra rb
            rw [show (canon s t.1 tr e).1 = ra from ea.symm, show (canon s t.1 tr e).2 = rb from eb.symm]
          have live : sealLive s t.1 ts tr o k0 k1 e = true := by
            show (wrongSeal s t.1 ts tr o &&
              allSix s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
                (maskOf s tr) (weightOf s ts tr) e o (answered k0 k1 (canon s t.1 tr) e)
                (Decode.tab t.1)) = true
            rw [same, wrong, six]
            rfl
          exact absurd (noSeal.symm.trans live) Bool.false_ne_true
      have all : ∀ x ∈ (c0 :: rest).map challengeWord,
          (!(allSix s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1 (lineOf s tr).2.2
              (maskOf s tr) (weightOf s ts tr) e o ⟨k0,k1,ra,rb⟩ (Decode.tab t.1)) &&
            decide ((batchClaim s ts tr o k0 k1 e ra rb x).eval (Decode.tab t.1) =
                gf192Zero)) = true := by
        intro x hx
        rw [notSix]
        exact (Bool.and_eq_true_iff.mp (hits x hx)).2
      have b := batch_false_le gf192_cancel s.depth s.base (lineOf s tr).1 (lineOf s tr).2.1
        (lineOf s tr).2.2 (maskOf s tr) (weightOf s ts tr) e o ⟨k0,k1,ra,rb⟩ (Decode.tab t.1)
        _ (words_nodup _ nd (fun c hc => (each c hc).1))
      have size := Nat.le_trans (Nat.le_of_eq (all_filter _ _ all).symm) b
      rw [List.length_map] at size
      exact size

theorem flip_batched (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β : W)
    (m : Move) (L : List Nat) (nd : L.Nodup)
    (dead : liveOf s (.batched root log ts tr o k0 k1 e ra rb β) = false)
    (lit : ∀ c ∈ L,
      liveOf s (advance s.circuit.depth (.batched root log ts tr o k0 k1 e ra rb β) (m,c)) = true) :
    L.length ≤ 1 := by
  cases m with
  | commit _ _ | cubic _ | masked _ _ _ | answer _ _ =>
    exact none_live lit (fun _ h => Bool.false_ne_true h) _
  | mask sigma =>
    have each : ∀ c ∈ L, c < 2^192 - 2^128 ∧
        liveOf s (.done root log ts tr o k0 k1 e ra rb β sigma (outsideWord c)) = true := by
      intro c hc
      have h := lit c hc
      rw [advance_mask] at h
      by_cases r : c < 2^192 - 2^128
      · rw [ite_eq_left r] at h; exact ⟨r, h⟩
      · rw [ite_eq_right r] at h; exact absurd h Bool.false_ne_true
    cases L with
    | nil => exact Nat.zero_le _
    | cons c0 rest =>
      have h0 := (each c0 (.head _)).2
      rw [liveOf_done] at h0
      obtain ⟨t, decoded, live0⟩ := withTables_true h0
      have inv : invalid s t.1 = true := (Bool.and_eq_true_iff.mp live0).1
      rw [liveOf_batched, withTables_of decoded, inv, Bool.true_and] at dead
      obtain ⟨noCubic, noBatch⟩ := Bool.or_eq_false_iff.mp dead
      have hits : ∀ γ ∈ (c0 :: rest).map outsideWord,
          gammaLive s t ts tr o k0 k1 e ra rb β sigma γ = true := by
        intro γ hγ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
        have h := (each c hc).2
        rw [liveOf_done, withTables_of decoded, inv, Bool.true_and, noCubic, noBatch,
          Bool.false_or, Bool.false_or] at h
        exact h
      have wrong : wrongSeal s t.1 ts tr o = true :=
        (Bool.and_eq_true_iff.mp (hits _ (List.mem_map_of_mem (.head _)))).1
      have hEvalNe : decide ((batchClaim s ts tr o k0 k1 e ra rb β).eval (Decode.tab t.1) ≠
          gf192Zero) = true := by
        apply decide_eq_true
        intro hZero
        have hb : batchLive s t.1 ts tr o k0 k1 e ra rb β = true :=
          Bool.and_eq_true_iff.mpr ⟨wrong, decide_eq_true hZero⟩
        exact Bool.false_ne_true (noBatch.symm.trans hb)
      have all : ∀ γ ∈ (c0 :: rest).map outsideWord,
          (decide ((batchClaim s ts tr o k0 k1 e ra rb β).eval (Decode.tab t.1) ≠ gf192Zero) &&
            combinedClaimHolds (batchClaim s ts tr o k0 k1 e ra rb β) sigma γ t) = true := by
        intro γ hγ
        rw [hEvalNe]
        exact (Bool.and_eq_true_iff.mp (hits γ hγ)).2
      have b := gamma_false_le gf192_cancel (batchClaim s ts tr o k0 k1 e ra rb β) sigma t
        _ (outsideWords_nodup _ nd (fun c hc => (each c hc).1))
      have size := Nat.le_trans (Nat.le_of_eq (all_filter _ _ all).symm) b
      rw [List.length_map] at size
      exact size

/-- From a dead prefix, at most `badCard` replies to any one message give a
live prefix. This is the round-by-round statement for all `d + 4` rounds. -/
theorem flip_any (s : CircuitDynamicStatement) (pref : List (Move × Nat)) (m : Move)
    (lt : pref.length < s.circuit.depth + 4)
    (dead : liveOf s (phaseOf s.circuit.depth pref) = false) (L : List Nat) (nd : L.Nodup)
    (lit : ∀ c ∈ L, liveOf s (phaseOf s.circuit.depth (pref ++ [(m,c)])) = true) :
    L.length ≤ badCard s.circuit.depth pref.length := by
  have lit' : ∀ c ∈ L,
      liveOf s (advance s.circuit.depth (phaseOf s.circuit.depth pref) (m,c)) = true :=
    fun c hc => phase_snoc s.circuit.depth pref (m,c) ▸ lit c hc
  cases ph : phaseOf s.circuit.depth pref with
  | dead =>
    rw [ph] at lit'
    exact none_live lit' (fun c h => by rw [advance_dead] at h; exact Bool.false_ne_true h) _
  | start =>
    have len := phase_length s.circuit.depth pref (by rw [ph]; exact fun h => nomatch h)
    rw [ph] at len lit'
    rw [← len]
    exact flip_start s m L nd lit'
  | cubic root log ts tr =>
    have len := phase_length s.circuit.depth pref (by rw [ph]; exact fun h => nomatch h)
    rw [ph] at len lit' dead
    have b := flip_cubic s root log ts tr m L nd dead lit'
    rw [← len]
    refine Nat.le_trans b ?_
    show _ ≤ badCard s.circuit.depth (tr.length + 1)
    unfold badCard
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    by_cases h : tr.length < s.circuit.depth
    · rw [ite_eq_left h, ite_eq_left (show tr.length + 1 ≤ s.circuit.depth from h)]
      exact Nat.le_refl _
    · rw [ite_eq_right h, ite_eq_right (show ¬ tr.length + 1 ≤ s.circuit.depth from h)]
      by_cases heq : tr.length = s.circuit.depth
      · rw [ite_eq_left heq, heq, ite_eq_left rfl]
        exact Nat.le_refl _
      · rw [ite_eq_right heq]
        exact Nat.zero_le _
  | sealed root log ts tr o k0 k1 e =>
    have len := phase_length s.circuit.depth pref (by rw [ph]; exact fun h => nomatch h)
    rw [ph] at len lit' dead
    have b := flip_sealed s root log ts tr o k0 k1 e m L nd dead lit'
    rw [← len]
    refine Nat.le_trans b ?_
    show _ ≤ badCard s.circuit.depth (s.circuit.depth + 2)
    unfold badCard
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    exact Nat.le_refl _
  | batched root log ts tr o k0 k1 e ra rb β =>
    have len := phase_length s.circuit.depth pref (by rw [ph]; exact fun h => nomatch h)
    rw [ph] at len lit' dead
    have b := flip_batched s root log ts tr o k0 k1 e ra rb β m L nd dead lit'
    rw [← len]
    refine Nat.le_trans b ?_
    show _ ≤ badCard s.circuit.depth (s.circuit.depth + 3)
    unfold badCard
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.le_refl _
  | done _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have len := phase_length s.circuit.depth pref (by rw [ph]; exact fun h => nomatch h)
    rw [ph] at len
    exact absurd lt (by rw [← len]; exact Nat.lt_irrefl _)

/-! ## Acceptance and extraction on a finished branch -/

/-- The interactive strategy that replays one finished branch. -/
@[expose] def branchStrategy (o : Opening W) (k0 k1 ra rb sigma : W)
    (stages : List Scaled384.Stage) : CircuitStrategy384 where
  send _ _ := (gf192Zero, gf192Zero, gf192Zero)
  opening _ _ := o
  k _ _ := (k0, k1)
  answer _ _ _ := (ra, rb)
  maskEval _ _ _ _ := sigma
  stages _ _ _ _ _ := stages

/-- Evaluate an event of the interactive experiment on a finished branch
and the stages named for it. Unfinished branches never count. -/
@[expose] def onBranch
    (event : Digest384 → PreChallenge384 → CircuitStrategy384 → CircuitEvent384)
    (stages : List Scaled384.Stage) : Phase → Bool
  | .done root log ts tr o k0 k1 e ra rb β sigma γ =>
    event root log (branchStrategy o k0 k1 ra rb sigma stages) ts tr e β γ
  | _ => false

/-- The verifier accepts the branch. -/
@[expose] def accepts (s : CircuitDynamicStatement) :=
  onBranch (fun root _ a => interactivePass384 s root a)

/-- The verifier accepts, and the witness extracted from the log sent with
the branch's commitment is missing or invalid. -/
@[expose] def failsExtraction (s : CircuitDynamicStatement) :=
  onBranch (fun root log a => knowledgeFailure384 s root log a)

/-- The WHIR stages pass although the checked `[1, γ]` linear claim is false on
the table pair extracted from that log, or no table pair could be extracted. -/
@[expose] def pcsLoss (s : CircuitDynamicStatement) :=
  onBranch (fun root log a => pcsFailure384 s root log a)

theorem onBranch_length (s : CircuitDynamicStatement)
    (event : Digest384 → PreChallenge384 → CircuitStrategy384 → CircuitEvent384)
    (stages : List Scaled384.Stage) (tr : List (Move × Nat))
    (hit : onBranch event stages (phaseOf s.circuit.depth tr) = true) :
    tr.length = s.circuit.depth + 4 := by
  have alive : phaseOf s.circuit.depth tr ≠ .dead :=
    fun e => by rw [e] at hit; exact Bool.false_ne_true hit
  have len := phase_length s.circuit.depth tr alive
  cases ph : phaseOf s.circuit.depth tr with
  | done _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [ph] at len; exact len.symm
  | start | cubic _ _ _ _ | sealed _ _ _ _ _ _ _ _ | batched _ _ _ _ _ _ _ _ _ _ _ =>
    rw [ph] at hit; exact absurd hit Bool.false_ne_true
  | dead => exact absurd ph alive

theorem failsExtraction_accepts (s : CircuitDynamicStatement) (stages : List Scaled384.Stage)
    (ph : Phase) (h : failsExtraction s stages ph = true) : accepts s stages ph = true := by
  cases ph with
  | done _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (Bool.and_eq_true_iff.mp h).1
  | start | cubic _ _ _ _ | sealed _ _ _ _ _ _ _ _ | batched _ _ _ _ _ _ _ _ _ _ _ | dead =>
    exact absurd h Bool.false_ne_true

/-- A finished branch on which extraction fails without a WHIR loss is live. -/
theorem clean_live (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (ts : List W) (tr : RoundLog W) (o : Opening W) (k0 k1 e ra rb β sigma γ : W)
    (stages : List Scaled384.Stage)
    (fail : knowledgeFailure384 s root log (branchStrategy o k0 k1 ra rb sigma stages)
      ts tr e β γ = true)
    (good : pcsFailure384 s root log (branchStrategy o k0 k1 ra rb sigma stages)
      ts tr e β γ = false) :
    liveOf s (.done root log ts tr o k0 k1 e ra rb β sigma γ) = true := by
  cases decoded : extractTables384 s.depth root log with
  | none =>
    exact absurd ((missing_cover s root log _ decoded ts tr e β γ fail).symm.trans good)
      (fun h => Bool.false_ne_true h.symm)
  | some t =>
    obtain ⟨pass,invalidNow⟩ := Bool.and_eq_true_iff.mp fail
    obtain ⟨statement,verified⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨adm,len⟩ := Bool.and_eq_true_iff.mp statement
    obtain ⟨head,terminal⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨_,whir⟩ := Bool.and_eq_true_iff.mp head
    have hs := witnessOfTable_size s t.1 (extractTables384_size _ _ _ _ decoded).1
    simp only [extractCircuitWitness384, extractTable384, decoded, Option.map_some, Option.getD_some,
      ValidCircuitWitness, adm, hs, decide_true, Bool.true_and] at invalidNow
    change whirPass384 s root (branchStrategy o k0 k1 ra rb sigma stages) ts tr e β γ = true at whir
    simp only [pcsFailure384, whir, Bool.true_and, decoded, Option.map_some, Option.getD_some,
      Bool.not_eq_false'] at good
    have size : tr.length = s.circuit.depth := of_decide_eq_true len
    have sealed : replay gf192RingModel gf192Zero tr =
        readSeal gf192RingModel (eqAt gf192RingModel (tauPoint gf192RingModel ts)
          (atPoint gf192RingModel tr)) o := of_decide_eq_true terminal
    rw [liveOf_done, withTables_of decoded]
    refine Bool.and_eq_true_iff.mpr ⟨invalidNow, ?_⟩
    by_cases same : o = Decoded.opening s t.1 ts tr
    · refine Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true ?_))))
      rw [same] at sealed
      exact sealed.trans (opening_exact gf192RingModel s.circuit s.pubInputs (wires s t.1)
        (tauPoint gf192RingModel ts) (pads s.numWires s.circuit.depth (Decode.tab t.1)) tr size)
    · refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, good⟩))
      rw [Decoded.opening_eq s t.1 (extractTables384_size _ _ _ _ decoded).1 ts tr size] at same
      exact same

/-! ## The round-by-round ghost and the finite experiment -/

@[expose] def source : PresObj := ⟨Unit, fun _ => False, fun _ => Unit⟩

@[expose] def target (s : CircuitDynamicStatement) : PresObj where
  Stmt := Phase
  Meaning ph := ∃ stages, failsExtraction s stages ph = true ∧ pcsLoss s stages ph = false
  Wit _ := Unit

@[expose] def receiver (s : CircuitDynamicStatement) :
    Recv Nat Move source.Stmt (target s).Stmt :=
  ⟨s.circuit.depth + 4, fun _ tr => some (phaseOf s.circuit.depth tr)⟩

@[expose] def ghost (s : CircuitDynamicStatement) : RbrGhost source (target s) (receiver s) where
  Live _ p := liveOf s (phaseOf s.circuit.depth p) = true
  badCard := badCard s.circuit.depth
  doomed_init _ _ h := Bool.false_ne_true h
  accept_live _ tr b _ run out := by
    have e : phaseOf s.circuit.depth tr = b := Option.some.inj run
    subst e
    obtain ⟨stages, fail, good⟩ := out
    cases ph : phaseOf s.circuit.depth tr with
    | done root log ts rs o k0 k1 e ra rb β sigma γ =>
      rw [ph] at fail good
      exact clean_live s root log ts rs o k0 k1 e ra rb β sigma γ stages fail good
    | start | cubic _ _ _ _ | sealed _ _ _ _ _ _ _ _ | batched _ _ _ _ _ _ _ _ _ _ _ | dead =>
      rw [ph] at fail; exact absurd fail Bool.false_ne_true
  flip_bound _ pref m lt dead L nd lit :=
    flip_any s pref m lt ((Bool.not_eq_true _).mp dead) L ((nodup_iff _).mp nd)
      (fun c hc => Decidable.of_not_not (lit c hc))
  pullWit _ _ _ _ _ := ()

abbrev Finish := List (TranscriptPrefix Move) → TranscriptPrefix Move → List Scaled384.Stage

@[expose] def romEvent (s : CircuitDynamicStatement) (plan : SeenPlan Move (receiver s).N)
    (finish : Finish) (sched : List (Fin (receiver s).N))
    (event : List Scaled384.Stage → Phase → Bool) (cs : List Nat) : Bool :=
  match runSeen? address (card s.circuit.depth) plan sched [[]] cs with
  | none => false
  | some hist => hist.any fun tr => event (finish hist tr) (phaseOf s.circuit.depth tr)

private theorem replyCount_zero {n : Nat} (card : Nat → Nat) (sched : List (Fin n)) :
    replyCount card sched (fun _ => 0) = 0 := by
  induction sched with
  | nil => rfl
  | cons i rest ih =>
    rw [replyCount]
    simp only [ih]
    rw [sumNat_map_const_local, Nat.mul_zero]

/-- **Knowledge soundness of the circuit rounds against a classical
random-oracle adversary, with the WHIR stage as a black box.** -/
theorem circuit_rounds_rom_knowledge (s : CircuitDynamicStatement)
    (plan : SeenPlan Move (receiver s).N) (finish : Finish)
    (sched : List (Fin (receiver s).N)) :
    (replyMass (card s.circuit.depth) (card_pos _) sched
      (romEvent s plan finish sched (failsExtraction s))).le
      ((fsError (badCard s.circuit.depth) (card s.circuit.depth) (card_pos _) sched).add
        (replyMass (card s.circuit.depth) (card_pos _) sched
          (romEvent s plan finish sched (pcsLoss s)))) := by
  let fallback : Move := .cubic (gf192Zero, gf192Zero, gf192Zero)
  let live := fun p : TranscriptPrefix Move => liveOf s (phaseOf s.circuit.depth p)
  have h := fsPlan_union_bound (ghost s) () (card s.circuit.depth) (card_pos _)
    (plan.toPlan address fallback) sched live (fun _ => Iff.rfl)
    (romEvent s plan finish sched (failsExtraction s))
    (romEvent s plan finish sched (pcsLoss s)) (fun _ => false) ?_ _ _
    (ExactRat.le_refl _) (ExactRat.le_refl _)
  · exact remove_empty _ _ _ h (replyCount_zero _ _)
  · intro cs ok
    unfold romEvent at ok
    cases run : runSeen? address (card s.circuit.depth) plan sched [[]] cs with
    | none => rw [run] at ok; cases ok
    | some hist =>
      rw [run] at ok
      obtain ⟨tr, mem, bad⟩ := List.any_eq_true.mp ok
      cases loss : pcsLoss s (finish hist tr) (phaseOf s.circuit.depth tr) with
      | true =>
        refine .inr (.inl ?_)
        unfold romEvent
        rw [run]
        exact List.any_eq_true.mpr ⟨tr, mem, loss⟩
      | false =>
        refine .inl ?_
        have ordered := seen_queries_in_order address (card s.circuit.depth) plan fallback
          sched cs hist run tr mem
        exact fs_accept_requires_revival_step (ghost s) () (fun h => h) live (fun _ => Iff.rfl)
          tr (phaseOf s.circuit.depth tr) _ ordered (onBranch_length s _ _ tr bad) rfl
          ⟨finish hist tr, bad, loss⟩

/-! ## The size of the first term -/

private theorem cumulative_linear {n : Nat} (bad card : Nat → Nat) (k K : Nat)
    (each : ∀ i, bad i * K ≤ k * card i) (sched : List (Fin n)) :
    (fsCumulativeBound bad card sched).1 * K ≤
      k * sched.length * (fsCumulativeBound bad card sched).2 := by
  induction sched with
  | nil =>
    show 0 * K ≤ k * 0 * 1
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | cons i rest ih =>
    show (bad i.val * (fsCumulativeBound bad card rest).2 +
        card i.val * (fsCumulativeBound bad card rest).1) * K ≤
      k * (rest.length + 1) * (card i.val * (fsCumulativeBound bad card rest).2)
    have first := Nat.mul_le_mul_right (fsCumulativeBound bad card rest).2 (each i.val)
    have second := Nat.mul_le_mul_left (card i.val) ih
    have sum := Nat.add_le_add first second
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm, Nat.add_comm] at sum ⊢
    exact sum

theorem fsError_le (d k : Nat) (each : ∀ i, badCard d i * 2^192 ≤ k * card d i)
    {n : Nat} (sched : List (Fin n)) :
    (fsError (badCard d) (card d) (card_pos d) sched).le
      (ExactRat.mkPos (k * sched.length) (2^192) (Nat.pow_pos (by decide))) := by
  have h := cumulative_linear (badCard d) (card d) k (2^192) each sched
  rw [fsDen] at h
  exact h

private theorem badCard_scaled (d k : Nat) (hd : d ≤ k) (h5 : 5 ≤ k) (i : Nat) :
    badCard d i * 2^192 ≤ k * card d i := by
  unfold badCard card
  by_cases z : i = 0
  · rw [ite_eq_left z, ite_eq_left z]
    cases d with
    | zero => simp only [Nat.zero_mul]; exact Nat.zero_le _
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.mul_assoc, ← pow_step]
      exact Nat.mul_le_mul_right _ hd
  · rw [ite_eq_right z, ite_eq_right z]
    by_cases hlast : i = d + 3
    · rw [ite_eq_left hlast, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.one_mul]
      have h2 : 2 * 2^192 ≤ 5 * (2^192 - 2^128) := by decide
      exact Nat.le_trans (by decide : 2^192 ≤ 2 * 2^192)
        (Nat.le_trans h2 (Nat.mul_le_mul_right _ h5))
    · rw [ite_eq_right hlast]
      apply Nat.mul_le_mul_right
      split
      · exact Nat.le_trans (by decide) h5
      · split
        · exact Nat.le_trans (by decide) h5
        · split
          · exact h5
          · exact Nat.le_trans (by decide) h5

/-- Each query costs at most `max d 5 / 2^192` (since `1 / (2^192 - 2^128) < 2 / 2^192 < 5 / 2^192`). -/
theorem fsError_per_query (d : Nat) {n : Nat} (sched : List (Fin n)) :
    (fsError (badCard d) (card d) (card_pos d) sched).le
      (ExactRat.mkPos (max d 5 * sched.length) (2^192) (Nat.pow_pos (by decide))) :=
  fsError_le d (max d 5) (badCard_scaled d _ (Nat.le_max_left _ _) (Nat.le_max_right _ _)) sched

/-- The same term against the interactive algebra budget `(d + 3d + 8) / 2^192`. -/
theorem fsError_algebra (s : CircuitDynamicStatement) (sched : List (Fin (receiver s).N)) :
    (fsError (badCard s.circuit.depth) (card s.circuit.depth) (card_pos _) sched).le
      ((algebraError384 s fieldCoins fieldCoins_pos).mul (ExactRat.ofNat sched.length)) := by
  have h := fsError_le s.circuit.depth (s.circuit.depth + 3*s.circuit.depth + 8)
    (badCard_scaled _ _ (by omega) (by omega)) sched
  simp only [ExactRat.le, ExactRat.mkPos, ExactRat.mul, ExactRat.ofNat, algebraError384,
    fieldCoins_length, Nat.mul_one] at h ⊢
  exact h

set_option exponentiation.threshold 512 in
theorem rom_budget_q64 :
    (ExactRat.mkPos (max 12 5 * 2^64) (2^192) (Nat.pow_pos (by decide))).le
      (ExactRat.mkPos 3 (2^126) (Nat.pow_pos (by decide))) := by
  decide

theorem circuit_rounds_rom_knowledge_per_query (s : CircuitDynamicStatement)
    (plan : SeenPlan Move (receiver s).N) (finish : Finish)
    (sched : List (Fin (receiver s).N)) :
    (replyMass (card s.circuit.depth) (card_pos _) sched
      (romEvent s plan finish sched (failsExtraction s))).le
      ((ExactRat.mkPos (max s.circuit.depth 5 * sched.length) (2^192)
          (Nat.pow_pos (by decide))).add
        (replyMass (card s.circuit.depth) (card_pos _) sched
          (romEvent s plan finish sched (pcsLoss s)))) :=
  ExactRat.le_trans (circuit_rounds_rom_knowledge s plan finish sched)
    (Aurora.Prelude.ratBound_add_le_add (fsError_per_query _ sched) (ExactRat.le_refl _))

/-! ## The deployed transcript is one branch of this experiment -/

@[expose] def proofBranch (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) : List (Move × Nat) :=
  (.commit p.root log, tapeCode (separationTape s p.root)) ::
    (((proofLog s p).map fun z => (Move.cubic z.1, challengeNat z.2)) ++
    [(.masked p.opening p.response.k0 p.response.k1, challengeNat (lineCoin s p)),
     (.answer p.response.ra p.response.rb, challengeNat (batchCoin s p)),
     (.mask p.maskEval, outsideCode (maskCoin s p))])

private theorem fold_cubic (d : Nat) (root : Digest384) (log : PreChallenge384) (ts : List W)
    (pre tail : RoundLog W) (fit : pre.length + tail.length ≤ d) :
    (tail.map fun z => (Move.cubic z.1, challengeNat z.2)).foldl (advance d)
      (.cubic root log ts pre) = .cubic root log ts (pre ++ tail) := by
  induction tail generalizing pre with
  | nil => rw [List.map_nil, List.foldl_nil, List.append_nil]
  | cons z tail ih =>
    obtain ⟨m,x⟩ := z
    rw [List.length_cons] at fit
    rw [List.map_cons, List.foldl_cons, advance_cubic,
      ite_eq_left ⟨by omega, challengeNat_lt x⟩, challengeWord_challengeNat,
      ih (pre ++ [(m,x)]) (by rw [List.length_append, List.length_singleton]; omega),
      List.append_assoc, List.singleton_append]

theorem proofBranch_phase (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) (len : p.messages.length = s.circuit.depth) :
    phaseOf s.circuit.depth (proofBranch s p log) =
      .done p.root log (separationTape s p.root) (proofLog s p) p.opening
        p.response.k0 p.response.k1 (lineCoin s p) p.response.ra p.response.rb
        (batchCoin s p) p.maskEval (maskCoin s p) := by
  have tape : (separationTape s p.root).length = s.circuit.depth := by
    rw [separationTape, List.length_map, List.length_range]
  have rounds : (proofLog s p).length = s.circuit.depth := by
    rw [proofLog, ← List.length_map (f := Prod.fst), replay_messages, len]
  have code : tapeCode (separationTape s p.root) < (2^192)^s.circuit.depth := by
    have h := tapeCode_lt (separationTape s p.root)
    rwa [tape] at h
  have back : tapeOf s.circuit.depth (tapeCode (separationTape s p.root)) =
      separationTape s p.root := by
    have h := tapeOf_tapeCode (separationTape s p.root)
    rwa [tape] at h
  have hne : (maskCoin s p).w2 ≠ 0 := Scaled384.outside_w2_ne_zero _
  rw [phaseOf, proofBranch, List.foldl_cons, advance_start, ite_eq_left code, back,
    List.foldl_append, fold_cubic _ _ _ _ [] _
      (by rw [List.length_nil, Nat.zero_add, rounds]; exact Nat.le_refl _),
    List.nil_append, List.foldl_cons, advance_masked, ite_eq_left ⟨rounds, challengeNat_lt _⟩,
    challengeWord_challengeNat, List.foldl_cons, advance_answer, ite_eq_left (challengeNat_lt _),
    challengeWord_challengeNat, List.foldl_cons, advance_mask,
    ite_eq_left (outsideCode_lt _ hne), outsideWord_outsideCode _ hne, List.foldl_nil]

theorem proofBranch_accepts (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) (len : p.messages.length = s.circuit.depth) :
    accepts s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) =
      verifyCircuitDynamic384 s p := by
  rw [proofBranch_phase s p log len, verifyCircuitDynamic384_eq_interactive]
  rfl

private theorem proofBranch_length (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) :
    (proofBranch s p log).length = p.messages.length + 4 := by
  have hLogLen : (proofLog s p).length = p.messages.length := by
    rw [proofLog, ← List.length_map (f := Prod.fst), replay_messages]
  simp only [proofBranch, List.length_cons, List.length_append, List.length_map,
    List.length_nil, hLogLen]

/-- Unconditional equivalence between `accepts` on `proofBranch` and `verifyCircuitDynamic384`
without any pre-assumed `p.messages.length = s.circuit.depth` hypothesis. -/
theorem proofBranch_accepts_unconditional (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) :
    accepts s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) =
      verifyCircuitDynamic384 s p := by
  by_cases hLen : p.messages.length = s.circuit.depth
  · exact proofBranch_accepts s p log hLen
  · have hR : verifyCircuitDynamic384 s p = false := by
      unfold verifyCircuitDynamic384
      rw [decide_eq_false hLen, Bool.and_false, Bool.false_and]
    rw [hR]
    cases hL : accepts s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) with
    | false => rfl
    | true =>
      have hBrLen := onBranch_length s (fun root _ a => interactivePass384 s root a)
        p.stages (proofBranch s p log) hL
      rw [proofBranch_length] at hBrLen
      exact False.elim (hLen (by omega))

/-- Unconditional equivalence between `failsExtraction` on `proofBranch` and acceptance by
`verifyCircuitDynamic384` without a valid extracted witness. -/
theorem proofBranch_failsExtraction_eq (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) :
    failsExtraction s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) =
      (verifyCircuitDynamic384 s p &&
        !(Option.getD ((extractCircuitWitness384 s p.root log).map (ValidCircuitWitness s)) false)) := by
  by_cases hLen : p.messages.length = s.circuit.depth
  · rw [proofBranch_phase s p log hLen, verifyCircuitDynamic384_eq_interactive]
    rfl
  · have hR : verifyCircuitDynamic384 s p = false := by
      unfold verifyCircuitDynamic384
      rw [decide_eq_false hLen, Bool.and_false, Bool.false_and]
    rw [hR, Bool.false_and]
    cases hL : failsExtraction s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) with
    | false => rfl
    | true =>
      have hBrLen := onBranch_length s (fun root log' a => knowledgeFailure384 s root log' a)
        p.stages (proofBranch s p log) hL
      rw [proofBranch_length] at hBrLen
      exact False.elim (hLen (by omega))

theorem proofBranch_public (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log log' : PreChallenge384) :
    (proofBranch s p log).map (fun x => (x.1.pub, x.2)) =
      (proofBranch s p log').map (fun x => (x.1.pub, x.2)) := rfl

theorem honest_branch_accepts (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) (log : PreChallenge384) :
    ∃ p, proveCircuitDynamic384 s w = some p ∧
      accepts s p.stages (phaseOf s.circuit.depth (proofBranch s p log)) = true := by
  obtain ⟨p, made, _, ok⟩ := proveCircuitDynamic384_complete s w valid
  exact ⟨p, made, (proofBranch_accepts s p log (verifyCircuitDynamic384_opening s p ok).2.1).trans ok⟩

/-! ## Addresses and sponge inputs -/

@[expose] def frame (seed : Digest384) (label : UInt64) (ws : List UInt64) : List UInt64 :=
  [0x324653525541, label, UInt64.ofNat ws.length] ++ CircuitFS.words seed ++ ws

theorem frame_injective (seed seed' : Digest384) (label label' : UInt64) (ws ws' : List UInt64)
    (e : frame seed label ws = frame seed' label' ws') :
    seed = seed' ∧ label = label' ∧ ws = ws' := by
  have e' : (0x324653525541 : UInt64) :: label :: UInt64.ofNat ws.length :: seed.w0 :: seed.w1 ::
      seed.w2 :: seed.w3 :: seed.w4 :: seed.w5 :: ws =
      0x324653525541 :: label' :: UInt64.ofNat ws'.length :: seed'.w0 :: seed'.w1 ::
      seed'.w2 :: seed'.w3 :: seed'.w4 :: seed'.w5 :: ws' := e
  injection e' with _ e'
  injection e' with hl e'
  injection e' with _ e'
  injection e' with h0 e'
  injection e' with h1 e'
  injection e' with h2 e'
  injection e' with h3 e'
  injection e' with h4 e'
  injection e' with h5 hw
  refine ⟨?_, hl, hw⟩
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := seed
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := seed'
  rw [Digest384.mk.injEq]
  exact ⟨h0,h1,h2,h3,h4,h5⟩

@[expose] def Public.payload : Public → UInt64 × List UInt64
  | .commit root => (0x524F4F54, CircuitFS.words root)
  | .cubic m => (0x43554249, tripleWords m)
  | .masked o k0 k1 => (0x5345414C,
      tripleWords o.hats ++ Scaled.limbs o.correction ++ Scaled.limbs k0 ++ Scaled.limbs k1)
  | .answer ra rb => (0x42415443, Scaled.limbs ra ++ Scaled.limbs rb)
  | .mask sigma => (0x4d534b, Scaled.limbs sigma)

theorem chain_frames (s : CircuitDynamicStatement) (root seed : Digest384) (m : Words W)
    (o : Opening W) (z : Response) (sigma : W) :
    beginProof s root =
      CircuitFS.step s.digest (Public.commit root).payload.1 (Public.commit root).payload.2 ∧
    nextRound seed m =
      CircuitFS.step seed (Public.cubic m).payload.1 (Public.cubic m).payload.2 ∧
    maskSeed seed o z.k0 z.k1 =
      CircuitFS.step seed (Public.masked o z.k0 z.k1).payload.1
        (Public.masked o z.k0 z.k1).payload.2 ∧
    batchSeed seed o z =
      CircuitFS.step (maskSeed seed o z.k0 z.k1) (Public.answer z.ra z.rb).payload.1
        (Public.answer z.ra z.rb).payload.2 ∧
    maskBatchSeed seed o z sigma =
      CircuitFS.step (batchSeed seed o z) (Public.mask sigma).payload.1
        (Public.mask sigma).payload.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

open Aurora.Exec.KeccakDuplexMerkle in
theorem step_absorbs_frame (seed : Digest384) (label : UInt64) (ws : List UInt64) :
    CircuitFS.step seed label ws =
      (let out := (execDuplexSqueezeBlock
        (execDuplexAbsorbList execDuplexInit (frame seed label ws))).st
       (⟨out.a00,out.a01,out.a02,out.a03,out.a04,out.a05⟩ : Digest384)) := rfl

private theorem words_inj (a b : Digest384) (e : CircuitFS.words a = CircuitFS.words b) :
    a = b := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := b
  have e' : [a0,a1,a2,a3,a4,a5] = [b0,b1,b2,b3,b4,b5] := e
  injection e' with h0 e'
  injection e' with h1 e'
  injection e' with h2 e'
  injection e' with h3 e'
  injection e' with h4 e'
  injection e' with h5 _
  rw [h0,h1,h2,h3,h4,h5]

private theorem limbs_append_inj (x y : W) (xs ys : List UInt64)
    (e : Scaled.limbs x ++ xs = Scaled.limbs y ++ ys) : x = y ∧ xs = ys := by
  obtain ⟨x0,x1,x2⟩ := x
  obtain ⟨y0,y1,y2⟩ := y
  have e' : x0 :: x1 :: x2 :: xs = y0 :: y1 :: y2 :: ys := e
  injection e' with h0 e'
  injection e' with h1 e'
  injection e' with h2 e'
  exact ⟨by rw [h0,h1,h2], e'⟩

private theorem limbs_inj (x y : W) (e : Scaled.limbs x = Scaled.limbs y) : x = y :=
  (limbs_append_inj x y [] [] (by rw [List.append_nil, List.append_nil]; exact e)).1

theorem payload_injective (a b : Public) (e : a.payload = b.payload) : a = b := by
  cases a <;> cases b <;> first
    | exact absurd (congrArg Prod.fst e) (by simp only [Public.payload]; decide)
    | skip
  · rename_i r r'
    rw [words_inj r r' (congrArg Prod.snd e)]
  · rename_i m m'
    obtain ⟨a,b,c⟩ := m
    obtain ⟨a',b',c'⟩ := m'
    have h : Scaled.limbs a ++ (Scaled.limbs b ++ Scaled.limbs c) =
        Scaled.limbs a' ++ (Scaled.limbs b' ++ Scaled.limbs c') := by
      have h0 := congrArg Prod.snd e
      simpa only [Public.payload, tripleWords, List.append_assoc] using h0
    obtain ⟨ea, h⟩ := limbs_append_inj _ _ _ _ h
    obtain ⟨eb, h⟩ := limbs_append_inj _ _ _ _ h
    rw [ea, eb, limbs_inj _ _ h]
  · rename_i o k0 k1 o' k0' k1'
    obtain ⟨⟨a,b,c⟩,corr⟩ := o
    obtain ⟨⟨a',b',c'⟩,corr'⟩ := o'
    have h : Scaled.limbs a ++ (Scaled.limbs b ++ (Scaled.limbs c ++ (Scaled.limbs corr ++
          (Scaled.limbs k0 ++ Scaled.limbs k1)))) =
        Scaled.limbs a' ++ (Scaled.limbs b' ++ (Scaled.limbs c' ++ (Scaled.limbs corr' ++
          (Scaled.limbs k0' ++ Scaled.limbs k1')))) := by
      have h0 := congrArg Prod.snd e
      simpa only [Public.payload, tripleWords, List.append_assoc] using h0
    obtain ⟨ea, h⟩ := limbs_append_inj _ _ _ _ h
    obtain ⟨eb, h⟩ := limbs_append_inj _ _ _ _ h
    obtain ⟨ec, h⟩ := limbs_append_inj _ _ _ _ h
    obtain ⟨ed, h⟩ := limbs_append_inj _ _ _ _ h
    obtain ⟨e0, h⟩ := limbs_append_inj _ _ _ _ h
    rw [ea, eb, ec, ed, e0, limbs_inj _ _ h]
  · rename_i ra rb ra' rb'
    have h : Scaled.limbs ra ++ Scaled.limbs rb = Scaled.limbs ra' ++ Scaled.limbs rb' :=
      congrArg Prod.snd e
    obtain ⟨e0, h⟩ := limbs_append_inj _ _ _ _ h
    rw [e0, limbs_inj _ _ h]
  · rename_i sig sig'
    rw [limbs_inj _ _ (congrArg Prod.snd e)]

theorem address_frame_injective (seed seed' : Digest384) (m m' : Public)
    (e : frame seed m.payload.1 m.payload.2 = frame seed' m'.payload.1 m'.payload.2) :
    seed = seed' ∧ m = m' := by
  obtain ⟨hs, hl, hw⟩ := frame_injective _ _ _ _ _ _ e
  exact ⟨hs, payload_injective m m' (Prod.ext hl hw)⟩

/-! ## Every frame of the receiver

`Public` lists the five prover moves of the round game. The receiver absorbs
seven more payloads: the statement words, the index of each separation
coordinate, and in every WHIR stage a fold pair, the next root, the
out-of-domain answer, each query ordinal and the opened answers. All twelve
go through `CircuitFS.step`, whose frame is the label, the payload length,
the six words of the chaining digest and the payload.

Eleven payloads have a length fixed by their label or by the stage geometry.
The statement words do not, and their unique readability is
`CircuitDynamicStatement.words_injective`. -/

inductive Absorb where
  | statement (s : CircuitDynamicStatement)
  | commit (root : Digest384)
  | separation (i : Nat)
  | cubic (m : Words W)
  | masked (o : Opening W) (k0 k1 : W)
  | answer (ra rb : W)
  | mask (sigma : W)
  | fold (p : W × W)
  | draw (root : Digest384)
  | deep (ood : W)
  | query (i : Nat)
  | answers (ys : List W)

namespace Absorb

@[expose] def ofPublic : Public → Absorb
  | .commit root => .commit root
  | .cubic m => .cubic m
  | .masked o k0 k1 => .masked o k0 k1
  | .answer ra rb => .answer ra rb
  | .mask sigma => .mask sigma

@[expose] def payload : Absorb → UInt64 × List UInt64
  | .statement s => (0x53544D54, s.words)
  | .commit root => (Public.commit root).payload
  | .separation i => (0x544155, [UInt64.ofNat i])
  | .cubic m => (Public.cubic m).payload
  | .masked o k0 k1 => (Public.masked o k0 k1).payload
  | .answer ra rb => (Public.answer ra rb).payload
  | .mask sigma => (Public.mask sigma).payload
  | .fold p => (0x53554348, Scaled.limbs p.1 ++ Scaled.limbs p.2)
  | .draw root => (0x4f4f44, CircuitFS.words root)
  | .deep ood => (0x594f4f44, Scaled.limbs ood)
  | .query i => (0x515259, [UInt64.ofNat i])
  | .answers ys => (0x424154, ys.flatMap Scaled.limbs)

theorem payload_ofPublic (m : Public) : (ofPublic m).payload = m.payload := by
  cases m <;> rfl

/-- What the receiver checks before it absorbs: the statement is admitted,
and an index is one of at most 21 separation coordinates or 256 query
ordinals, so it fits its word. -/
@[expose] def Canonical : Absorb → Prop
  | .statement s => s.admitted = true
  | .separation i => i < UInt64.size
  | .query i => i < UInt64.size
  | _ => True

end Absorb

/-- The receiver's own definitions absorb exactly these payloads. With
`chain_frames` for the five prover moves, no `CircuitFS.step` of the
receiver is left out. -/
theorem absorb_sites (s : CircuitDynamicStatement) (seed root : Digest384) (d i : Nat)
    (p : W × W) (ood : W) (n rate q : Nat) (cs rs : List W) (a : Scaled384.Stage)
    (ws : Scaled.Weights) (v : W) :
    s.digest = CircuitFS.step ⟨0,0,0,0,0,0⟩
      (Absorb.statement s).payload.1 (Absorb.statement s).payload.2 ∧
    separation d seed = tauPoint gf192RingModel ((List.range d).map fun i =>
      CircuitFS.sample (CircuitFS.step seed
        (Absorb.separation i).payload.1 (Absorb.separation i).payload.2)) ∧
    Scaled384.scNext seed p =
      CircuitFS.step seed (Absorb.fold p).payload.1 (Absorb.fold p).payload.2 ∧
    Scaled384.draw seed root =
      CircuitFS.step seed (Absorb.draw root).payload.1 (Absorb.draw root).payload.2 ∧
    Scaled384.querySeed seed root ood =
      CircuitFS.step (Scaled384.draw seed root)
        (Absorb.deep ood).payload.1 (Absorb.deep ood).payload.2 ∧
    Scaled384.queryWord seed i =
      (CircuitFS.step seed (Absorb.query i).payload.1 (Absorb.query i).payload.2).w0.toNat ∧
    (Scaled384.continueWith n rate q seed cs rs a ws v).1 =
      CircuitFS.step (Scaled384.querySeed seed a.root a.ood)
        (Absorb.answers ((Scaled384.shifted n rate q seed cs rs a).map Prod.snd)).payload.1
        (Absorb.answers ((Scaled384.shifted n rate q seed cs rs a).map Prod.snd)).payload.2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [Scaled384.continueWith, Scaled384.fresh, List.tail_cons, Absorb.payload,
    List.flatMap_map]

private theorem flatMap_limbs_inj :
    ∀ (ys zs : List W), ys.flatMap Scaled.limbs = zs.flatMap Scaled.limbs → ys = zs
  | [], [], _ => rfl
  | [], z :: zs, e => by
    have e' : ([] : List UInt64) = z.w0 :: z.w1 :: z.w2 :: zs.flatMap Scaled.limbs := e
    cases e'
  | y :: ys, [], e => by
    have e' : y.w0 :: y.w1 :: y.w2 :: ys.flatMap Scaled.limbs = ([] : List UInt64) := e
    cases e'
  | y :: ys, z :: zs, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨h, t⟩ := limbs_append_inj y z _ _ e
    rw [h, flatMap_limbs_inj ys zs t]

private theorem index_inj {i j : Nat} (hi : i < UInt64.size) (hj : j < UInt64.size)
    (e : [UInt64.ofNat i] = [UInt64.ofNat j]) : i = j := by
  have h := congrArg UInt64.toNat (List.cons.inj e).1
  rwa [UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' hj] at h

/-- Label and payload name the absorbed message: two frames of the receiver
with the same label and payload carry the same statement, move, index or
answers. Different kinds have different labels. -/
theorem Absorb.payload_injective (a b : Absorb) (ca : a.Canonical) (cb : b.Canonical)
    (e : a.payload = b.payload) : a = b := by
  cases a <;> cases b <;> first
    | exact absurd (congrArg Prod.fst e) (by simp only [Absorb.payload, Public.payload]; decide)
    | skip
  · rename_i s t
    rw [CircuitDynamicStatement.words_injective ca cb (congrArg Prod.snd e)]
  · rename_i r r'
    rw [Public.commit.inj (Rom.payload_injective _ _ e)]
  · rename_i i j
    rw [index_inj ca cb (congrArg Prod.snd e)]
  · rename_i m m'
    rw [Public.cubic.inj (Rom.payload_injective _ _ e)]
  · rename_i o k0 k1 o' k0' k1'
    obtain ⟨ho, h0, h1⟩ := Public.masked.inj (Rom.payload_injective _ _ e)
    rw [ho, h0, h1]
  · rename_i ra rb ra' rb'
    obtain ⟨ha, hb⟩ := Public.answer.inj (Rom.payload_injective _ _ e)
    rw [ha, hb]
  · rename_i sig sig'
    rw [Public.mask.inj (Rom.payload_injective _ _ e)]
  · rename_i p p'
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := p'
    obtain ⟨h1, h2⟩ := limbs_append_inj _ _ _ _ (congrArg Prod.snd e)
    have e1 : p1 = q1 := h1
    have e2 : p2 = q2 := limbs_inj _ _ h2
    rw [e1, e2]
  · rename_i r r'
    rw [words_inj r r' (congrArg Prod.snd e)]
  · rename_i x y
    rw [limbs_inj x y (congrArg Prod.snd e)]
  · rename_i i j
    rw [index_inj ca cb (congrArg Prod.snd e)]
  · rename_i ys zs
    rw [flatMap_limbs_inj ys zs (congrArg Prod.snd e)]

/-- Domain separation of the whole receiver transcript: two of its frames
are the same sponge input only for the same chaining digest and the same
absorbed message. A proof component, an index or a statement cannot be
replayed as another kind of message, at another position of the chain, or
with its words split differently. -/
theorem absorb_frame_injective (seed seed' : Digest384) (a b : Absorb)
    (ca : a.Canonical) (cb : b.Canonical)
    (e : frame seed a.payload.1 a.payload.2 = frame seed' b.payload.1 b.payload.2) :
    seed = seed' ∧ a = b := by
  obtain ⟨hs, hl, hw⟩ := frame_injective _ _ _ _ _ _ e
  exact ⟨hs, Absorb.payload_injective a b ca cb (Prod.ext hl hw)⟩

/-- The frames a receiver absorbs for an admitted statement are canonical:
the statement itself, each of its at most 21 separation indices and each of
its at most 256 query ordinals per stage. -/
theorem Absorb.canonical_receiver (s : CircuitDynamicStatement) (ok : s.admitted = true) :
    (Absorb.statement s).Canonical ∧
    (∀ i, i < s.circuit.depth → (Absorb.separation i).Canonical) ∧
    (∀ i, i < s.queries → (Absorb.query i).Canonical) := by
  obtain ⟨d,_,_⟩ := s.bounds ok
  have q := s.queries_le ok
  have sz : UInt64.size = 18446744073709551616 := rfl
  exact ⟨ok, fun i hi => by change i < UInt64.size; omega,
    fun i hi => by change i < UInt64.size; omega⟩

theorem Absorb.canonical_ofPublic (m : Public) : (Absorb.ofPublic m).Canonical := by
  cases m <;> trivial

/-- The statement frame names one admitted statement, whatever digest it is
chained to: a second admitted statement with the same digest is a collision
of the sponge on two different frames. -/
theorem statement_frame_injective (s t : CircuitDynamicStatement)
    (hs : s.admitted = true) (ht : t.admitted = true) (seed seed' : Digest384)
    (e : frame seed (Absorb.statement s).payload.1 (Absorb.statement s).payload.2 =
      frame seed' (Absorb.statement t).payload.1 (Absorb.statement t).payload.2) : s = t :=
  Absorb.statement.inj (absorb_frame_injective seed seed' _ _
    (Absorb.canonical_receiver s hs).1 (Absorb.canonical_receiver t ht).1 e).2

/-- A prover move is never the statement frame, a separation index or a WHIR
frame, at any position of the chain. -/
theorem move_frame_injective (seed seed' : Digest384) (m : Public) (b : Absorb)
    (cb : b.Canonical)
    (e : frame seed m.payload.1 m.payload.2 = frame seed' b.payload.1 b.payload.2) :
    seed = seed' ∧ b = Absorb.ofPublic m := by
  rw [← Absorb.payload_ofPublic m] at e
  obtain ⟨hs, hb⟩ := absorb_frame_injective seed seed' _ b (Absorb.canonical_ofPublic m) cb e
  exact ⟨hs, hb.symm⟩

/-- Cross-oracle preimage domain separation: no Fiat–Shamir receiver frame (`0x324653525541`)
ever aliases any salted (`0x57485233`) or unsalted (`0x57485232`) WHIR Merkle leaf word list. -/
theorem frame_ne_salted_leaf_preimage (seed : Digest384) (label : UInt64) (ws : List UInt64)
    (salt : Digest384) (row : Aurora.Exec.Scaled.Payload) :
    frame seed label ws ≠
      (0x57485233 :: (Scaled384.limbsDigest salt ++ (row.flatMap fun vs => vs.flatMap Scaled.limbs))) ∧
    frame seed label ws ≠
      (0x57485232 :: (row.flatMap fun vs => vs.flatMap Scaled.limbs)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hHead : (0x324653525541 : UInt64) = 0x57485233 := (List.cons.inj h).1
    exact absurd hHead (by decide)
  · have hHead : (0x324653525541 : UInt64) = 0x57485232 := (List.cons.inj h).1
    exact absurd hHead (by decide)

end Aurora.Exec.Circuit384.Rom

end
