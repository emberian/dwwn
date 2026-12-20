module

public import Aurora.Exec.CircuitKnowledge
public import Aurora.Exec.WhirSampling384

/-!
# First-stage proximity accounting

For a fixed prefix log, the missing-or-false linear claim is determined
before any WHIR response is read. For this claim take the candidate selected
from the new commitment and its out-of-domain answer. WHIR §2.1.3 distinguishes
a close candidate retaining a false constraint from a distant candidate
agreeing on the sampled coordinates. Here those alternatives are measured on
the actual circuit experiment. The comparison with fresh independent draws
is charged explicitly, since deterministic duplex queries have no sampling
law by definition.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab Payload Rounds remain mle)
open Aurora.Exec.Scaled384
open Aurora.Proof.ProvableCircuit (RoundLog countPairs)
open Aurora.Proof.PresSquares (ListNodup coinDraws coinDraws_card play)
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Prob.FinProb (QProb)

/-- The candidate selector only sees the seed, the sent sumcheck messages,
the new commitment and the OOD evaluation. It has no opened rows as inputs. -/
abbrev StageDecoder384 := Digest384 → Rounds → Digest384 → W → Tab

namespace Proximity

/-- Hold agreement fixed when replacing the sampled quartet. The two side
events record inconsistent or absent log entries and failing constraints
on the selected candidate respectively. -/
structure Observation where
  agreement : Nat → Bool
  selected : Quartet
  unmatched : Bool
  retained : Bool

@[expose] def observe (n : Nat) (rows : Nat → Option Payload) (candidate : StageDecoder384)
    (seed : Digest384) (u : Stage) : Observation :=
  let fs := u.messages.foldl scNext seed
  let rs := (u.messages.scanl scNext seed).tail.map CircuitFS.sample
  let qs := indices n 2 4 fs u.root u.ood
  let g := nextTable n u.ood (candidate seed u.messages u.root u.ood)
  ⟨foldAgreement n 2 [gf192One] rs rows g,
    pickedFour (queryBlock n 2) (queryWord (querySeed fs u.root u.ood)),
    (qs.zip u.opening.rows).any (fun ir => decide (rows ir.1 ≠ some ir.2)),
    (shifted n 2 4 fs [gf192One] rs u).any (fun z => decide (z.2 ≠ mle z.1 g))⟩

@[expose] def small (n : Nat) (o : Observation) :=
  decide (((List.range (2^(n+2))).filter o.agreement).length * 8 ≤ 5 * 2^(n+2))

/-- The residual identifies the alternatives that still need a prefix binding,
fold agreement, or recursive continuation bound. -/
@[expose] def residual (n : Nat) : Option Observation → Bool
  | none => false
  | some o => o.unmatched || o.retained || !(small n o)

@[expose] def hits (n : Nat) : Option Observation → Bool
  | none => false
  | some o => small n o && fourHits o.agreement o.selected

/-- Count the exceptional *independent* replacement quartets without
enumerating a fourth-power space. The logarithmic expansion is two. -/
@[expose] def independent (n : Nat) : Option Observation → Nat
  | none => 0
  | some o =>
    if small n o then
      (fourQueryMass (queryBlock n 2) (pos_block n 2 (by decide)) o.agreement).num
    else 0

theorem independent_count (n : Nat) (o : Observation) :
    independent n (some o) =
      if small n o then
        ((fourTapes (queryBlock n 2)).filter (fourHits o.agreement)).length
      else 0 := by
  rw [independent, fourQueryMass_eq_tapes]
  rfl

/-- Replacing the entire opening, including its supplied indices and
siblings, does not change the sampled tape, the hit test, or the number
of resampled hits. Discrepancies can still depend on that opening. -/
theorem before_opening (n : Nat) (rows : Nat → Option Payload)
    (candidate : StageDecoder384) (seed : Digest384) (u : Stage)
    (reply : Scaled384.Opening) :
    let x := observe n rows candidate seed u
    let y := observe n rows candidate seed {u with opening := reply}
    x.selected = y.selected ∧ x.agreement = y.agreement ∧
      hits n (some x) = hits n (some y) ∧ independent n (some x) = independent n (some y) :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem independent_bound (n : Nat) (o : Option Observation) :
    independent n o * 4096 ≤ 625 * (queryBlock n 2)^4 := by
  cases o with
  | none => rw [independent, Nat.zero_mul]; exact Nat.zero_le _
  | some o =>
    rw [independent]
    split
    · rename_i low
      exact four_query_udr n 2 (by decide) o.agreement (of_decide_eq_true low)
    · rw [Nat.zero_mul]; exact Nat.zero_le _

/-- Use the *same* table, prefix, seed and messages as pcsFailure384.
Do not select observations by testing the response to the four queries. -/
@[expose] def first (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (ts : List W) (tr : RoundLog W) (e β : W) : Option Observation :=
  let satisfied := Option.getD ((extractTable384 s.depth root log).map
    (fun t => decide ((claimAt s a ts tr e β).eval (Decode.tab t) = gf192Zero))) false
  if !satisfied then
    (a.stages ts tr e β).head?.map
      (observe (remain s.depth) (log.rowAt root (Decode.height s.depth)) candidate
        (stageSeed s root a ts tr e))
  else none

private theorem observed_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (ts : List W) (tr : RoundLog W) (e β : W)
    (bad : pcsFailure384 s root log a ts tr e β = true) :
    let n := remain s.depth
    let o := first s root log a candidate ts tr e β
    hits n o = true ∨ residual n o = true := by
  obtain ⟨pass,wrong⟩ := Bool.and_eq_true_iff.mp bad
  intro n o
  unfold whirPass384 at pass
  cases stages : a.stages ts tr e β with
  | nil =>
    rw [stages] at pass
    generalize s.depth = d at pass
    cases d <;> cases pass
  | cons u rest =>
    let rows := log.rowAt root (Decode.height s.depth)
    let seed := stageSeed s root a ts tr e
    let r := observe n rows candidate seed u
    have see : o = some r := by
      dsimp only [o,first]
      rw [ite_eq_left wrong,stages]
      rfl
    rw [see, hits, residual]
    cases low : small n r with
    | false => exact Or.inr (Bool.or_eq_true_iff.mpr (Or.inr rfl))
    | true =>
      rw [stages] at pass
      obtain ⟨_,_,_,cover⟩ := verifySteps_query_cover s.depth s.depth 2 seed
        (claimAt s a ts tr e β).terms (claimAt s a ts tr e β).offset
        [gf192One] root u rest rows (candidate seed u.messages u.root u.ood) (by decide) pass
      rcases cover with ⟨i,row,atRow,ne⟩ | ⟨_,z,mem,ne⟩ | sampled
      · right
        exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
          (Or.inl (List.any_eq_true.mpr ⟨(i,row),atRow,decide_eq_true ne⟩))))
      · right
        exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
          (Or.inr (List.any_eq_true.mpr ⟨z,mem,decide_eq_true ne⟩))))
      · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨rfl,(List.mem_filter.mp sampled).2⟩)

/-- Positive variation for one specified event. If the deterministic
selector makes a hit less likely we need no extra allowance. -/
@[expose] def excess (x y : ExactRat) : ExactRat :=
  ⟨x.num*y.den - y.num*x.den, x.den*y.den, Nat.mul_pos x.denPos y.denPos⟩

theorem excess_charge (x y : ExactRat) : x.le (y.add (excess x y)) := by
  simp only [ExactRat.le,ExactRat.add,excess]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc y.num, ← Nat.add_mul,
      Nat.mul_comm x.den y.den, Nat.mul_assoc _ y.den x.den]
  apply Nat.mul_le_mul_right
  rcases Nat.le_total (x.num*y.den) (y.num*x.den) with low | high
  · exact Nat.le_trans low (Nat.le_add_right _ _)
  · rw [Nat.add_comm,Nat.sub_add_cancel high]; exact Nat.le_refl _

private theorem pair_mono {X Y : Type} (xs : List X) (ys : List Y)
    (f g : X → Y → Bool) (imp : ∀ x y, f x y = true → g x y = true) :
    countPairs xs ys f ≤ countPairs xs ys g := by
  unfold countPairs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    refine Nat.add_le_add ?_ ih
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun y _ => imp x y)

private theorem pair_cover {X Y : Type} (xs : List X) (ys : List Y)
    (px : 0 < xs.length) (py : 0 < ys.length) (bad seen lost : X → Y → Bool)
    (cover : ∀ x y, bad x y = true → seen x y = true ∨ lost x y = true) :
    (stageMass xs ys px py bad).le
      ((stageMass xs ys px py seen).add (stageMass xs ys px py lost)) := by
  have split := CircuitRbr.pair_split xs ys bad lost
  have subset : countPairs xs ys bad ≤ countPairs xs ys seen + countPairs xs ys lost := by
    refine Nat.le_trans split (Nat.add_le_add_right (pair_mono _ _ _ _ ?_) _)
    intro x y h
    obtain ⟨hb,hl⟩ := Bool.and_eq_true_iff.mp h
    exact (cover x y hb).resolve_right (fun he => by rw [he] at hl; contradiction)
  simp only [stageMass,ExactRat.le,ExactRat.add]
  rw [← Nat.add_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ subset)

private theorem sum_bound {X : Type} (xs : List X) (f : X → Nat) (k b : Nat)
    (bounded : ∀ x, f x * k ≤ b) : (xs.map f).sum * k ≤ b * xs.length := by
  induction xs with
  | nil => rw [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,Nat.mul_zero]; exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_succ,Nat.add_comm (b * _)]
    exact Nat.add_le_add (bounded x) ih

/-- Count all independent replacement draws, keeping each circuit tape
and the first-stage messages, root and OOD answer fixed. The common
denominator adds exactly one factor of block^4 for each tape. -/
@[expose] def resampled {X Y : Type} (n : Nat) (xs : List X) (ys : List Y)
    (px : 0 < xs.length) (py : 0 < ys.length) (obs : X → Y → Option Observation) : ExactRat :=
  let block := queryBlock n 2
  ⟨(xs.map fun x => (ys.map fun y => independent n (obs x y)).sum).sum,
    block^4 * (ys.length * xs.length),
    Nat.mul_pos (Nat.pow_pos (pos_block n 2 (by decide))) (Nat.mul_pos py px)⟩

theorem resampled_bound {X Y : Type} (n : Nat) (xs : List X) (ys : List Y)
    (px : 0 < xs.length) (py : 0 < ys.length) (obs : X → Y → Option Observation) :
    (resampled n xs ys px py obs).le (fourQueryError (ExactRat.mkPos 5 8)) := by
  unfold ExactRat.le resampled
  dsimp only
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact sum_bound xs _ 4096 _ fun x =>
    sum_bound ys _ 4096 _ fun y => independent_bound n (obs x y)

abbrev Experiment := List W → RoundLog W → W → W → Option Observation

@[expose] def referenceMass (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (obs : Experiment) : ExactRat :=
  resampled (remain s.depth) (draws₂ (coinDraws coins s.circuit.depth)) (draws₂ coins)
    (by rw [draws₂_card,coinDraws_card]; exact Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos))
    (by rw [draws₂_card]; exact Nat.mul_pos pos pos)
    (fun tapes pair => obs tapes.1 (play (a.send tapes.1) tapes.2) pair.1 pair.2)

@[expose] def observedMass (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (obs : Experiment) : ExactRat :=
  interactiveMass s a coins pos (fun ts tr e β => hits (remain s.depth) (obs ts tr e β))

@[expose] def residualMass (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (obs : Experiment) : ExactRat :=
  interactiveMass s a coins pos (fun ts tr e β => residual (remain s.depth) (obs ts tr e β))

theorem observed_charge (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (obs : Experiment) :
    let observed := observedMass s a coins pos obs
    let ideal := referenceMass s a coins pos obs
    observed.le ((fourQueryError (ExactRat.mkPos 5 8)).add (excess observed ideal)) := by
  intro observed ideal
  exact ExactRat.le_trans (excess_charge observed ideal)
    (QProb.add_le_add (resampled_bound _ _ _ _ _ _) (ExactRat.le_refl _))

/-- Four equally sized quarters, with five of eight positions agreeing in
each. Always picking the first coordinate hits all four with certainty.
The excess over independent sampling is exactly 3471/4096. A shifted
constraint mismatch, an unknown prefix row and high agreement are each
charged independently of the realised hit. -/
theorem query_bias_witness :
    let agree := fun i : Nat => decide (i % 8 < 5)
    let o : Observation := ⟨agree, pickedFour 8 (fun _ => 0), false, false⟩
    let fresh := resampled 3 [()] [()] (by decide) (by decide) (fun _ _ => some o)
    let actual := stageMass [()] [()] (by decide) (by decide) (fun _ _ => hits 3 (some o))
    actual.eq ExactRat.one ∧ fresh.eq (ExactRat.mkPos 625 4096) ∧
      (excess actual fresh).eq (ExactRat.mkPos 3471 4096) ∧
      (excess fresh actual).num = 0 ∧ residual 3 (some o) = false ∧
      residual 3 (some {o with retained := true}) = true ∧
      residual 3 (some {o with unmatched := true}) = true ∧
      residual 3 (some {o with agreement := fun _ => true}) = true := by
  decide

end Proximity

open Proximity

/-- One four-query loss plus the measured excess over independent
replacement, and the measured union of unmatched prefix rows, shifted
discrepancies and high agreement. The last two charges need their own
bounds before this can yield a numerical security estimate. -/
@[expose] def proximityError384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (pos : 0 < coins.length)
    (candidate : StageDecoder384) : ExactRat :=
  let obs := first s root log a candidate
  let bias := Proximity.excess (observedMass s a coins pos obs) (referenceMass s a coins pos obs)
  ((fourQueryError (ExactRat.mkPos 5 8)).add bias).add (residualMass s a coins pos obs)

/-- Replace the worst-case agreement cap by the actual conditional
expectation from independent resampling of all four quarters. This includes
no query charge at prefixes where the recovered linear claim is correct. -/
@[expose] def measuredProximity384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (pos : 0 < coins.length)
    (candidate : StageDecoder384) : ExactRat :=
  let obs := first s root log a candidate
  let ideal := referenceMass s a coins pos obs
  let bias := Proximity.excess (observedMass s a coins pos obs) ideal
  (ideal.add bias).add (residualMass s a coins pos obs)

theorem measured_le_proximity384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (pos : 0 < coins.length)
    (candidate : StageDecoder384) :
    (measuredProximity384 s root log a coins pos candidate).le
      (proximityError384 s root log a coins pos candidate) := by
  let obs := first s root log a candidate
  have estimate : (referenceMass s a coins pos obs).le
      (fourQueryError (ExactRat.mkPos 5 8)) := resampled_bound _ _ _ _ _ _
  exact QProb.add_le_add (QProb.add_le_add estimate (ExactRat.le_refl _)) (ExactRat.le_refl _)

private theorem observed_split (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (pos : 0 < coins.length)
    (candidate : StageDecoder384) :
    let obs := first s root log a candidate
    (interactiveMass s a coins pos (pcsFailure384 s root log a)).le
      ((observedMass s a coins pos obs).add (residualMass s a coins pos obs)) := by
  intro obs
  unfold observedMass residualMass interactiveMass
  apply pair_cover
  intro tapes pair
  exact observed_cover s root log a candidate _ _ _ _

theorem circuit_proximity384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (pos : 0 < coins.length)
    (candidate : StageDecoder384) :
    (interactiveMass s a coins pos (pcsFailure384 s root log a)).le
      (proximityError384 s root log a coins pos candidate) :=
  ExactRat.le_trans (observed_split s root log a coins pos candidate)
    (QProb.add_le_add (observed_charge s a coins pos _) (ExactRat.le_refl _))

theorem interactive_measured384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (nd : ListNodup coins)
    (pos : 0 < coins.length) (candidate : StageDecoder384) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add (measuredProximity384 s root log a coins pos candidate)) := by
  let obs := first s root log a candidate
  have charge := excess_charge (observedMass s a coins pos obs) (referenceMass s a coins pos obs)
  exact ExactRat.le_trans (interactive_knowledge384 s root log a coins nd pos)
    (QProb.add_le_add (ExactRat.le_refl _)
      (ExactRat.le_trans (observed_split s root log a coins pos candidate)
        (QProb.add_le_add charge (ExactRat.le_refl _))))

theorem interactive_proximity384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W) (nd : ListNodup coins)
    (pos : 0 < coins.length) (candidate : StageDecoder384) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add (proximityError384 s root log a coins pos candidate)) :=
  ExactRat.le_trans (interactive_measured384 s root log a coins nd pos candidate)
    (QProb.add_le_add (ExactRat.le_refl _) (measured_le_proximity384 s root log a coins pos candidate))

end Aurora.Exec.Circuit384
end
