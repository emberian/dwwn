module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares.Receiver
public import Aurora.Prob.FinProb

set_option autoImplicit false

public section

namespace Aurora.Proof.PresSquares

open Aurora.Proof.MBP (finRange)
open Aurora.Proof.BridgeCut (sumBadCard)
open Aurora.Prob.FinProb (SampleDist)

theorem coinDraws_card {C : Type} (coins : List C) (n : Nat) :
    (coinDraws coins n).length = coins.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have recStep : coinDraws coins (n + 1) =
        coins.flatMap fun c => (coinDraws coins n).map (c :: ·) := by
      unfold coinDraws
      rw [List.ofFn, Fin.foldr_succ, List.foldr_cons]
      rfl
    rw [recStep, Nat.pow_succ, List.length_flatMap]
    simp only [List.length_map, List.map_const',
      List.sum_replicate_nat, ih]
    exact Nat.mul_comm _ _

/-- The uniform independent tape followed by the actual adaptive sender.
The sender can use every previous message and challenge. -/
@[expose] def samplePlay {C M : Type} (send : List (M × C) → M)
    (coins : List C) (pos : 0 < coins.length) (n : Nat) : SampleDist (List (M × C)) :=
  ⟨(coinDraws coins n).length, by rw [coinDraws_card]; exact Nat.pow_pos pos,
    fun i => play send ((coinDraws coins n).get i)⟩

theorem samplePlay_count {C M : Type} (send : List (M × C) → M)
    (coins : List C) (pos : 0 < coins.length) (n : Nat) (accept : List (M × C) → Bool) :
    ((samplePlay send coins pos n).probOf accept).num =
      ((coinDraws coins n).filter (fun cs => accept (play send cs))).length := by
  have get : ∀ xs : List (List C), (finRange xs.length).map xs.get = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.length_cons, finRange, List.map_cons, List.map_map]
      exact congrArg (a :: ·) ih
  have h := congrArg (fun xs => (List.filter (fun cs => accept (play send cs)) xs).length)
    (get (coinDraws coins n))
  rw [List.filter_map, List.length_map] at h
  exact h

theorem adaptive_recv_probability {C M : Type} [DecidableEq C] {P Q : PresObj}
    {r : Recv C M P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (a : P.Stmt) (ha : ¬ P.Meaning a) (send : List (M × C) → M)
    (coins : List C) (nd : ListNodup coins) (pos : 0 < coins.length)
    (accept : List (M × C) → Bool)
    (ok : ∀ tr, accept tr = true ↔ ∃ b, r.run a tr = some b ∧ Q.Meaning b) :
    ((samplePlay send coins pos r.N).probOf accept).le
      ⟨sumBadCard g.badCard r.N, coins.length, pos⟩ := by
  unfold Aurora.Prob.FinProb.QProb.le Aurora.Proof.Soundcalc.ExactRat.le
  rw [samplePlay_count]
  exact adaptive_recv_bound g a ha send coins nd pos accept ok

end Aurora.Proof.PresSquares

end
