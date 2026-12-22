module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.AurmCertEmit.Core
public import Aurora.MicroKernel.AurmGoal

/-!
# The readback goal and the digest goal

`verifyAurmGoal lhs rhs bytes` pins two terms for a bundle with no
definitions and kernel-only trust. It is the term form of the general goal
check at the empty list of definitions, with one more test: it refuses a
bundle whose declared arena budget equals the ceiling. Whatever it accepts,
the digest form accepts for the digests of the same two terms and of the
empty environment.
-/

public section

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro
open Aurora.Prelude (Digest384)

private theorem defsAt_nil {get : Nat → Option ABT} {env : Array AurmEnvEntry} :
    DefsAt get env [] ↔ env = #[] := by
  unfold DefsAt
  constructor
  · intro h
    have empty : env.toList = [] := by simpa only [List.map_nil, List.map_eq_nil_iff] using h
    exact Array.toList_inj.mp empty
  · rintro rfl
    rfl

private theorem le_kernelOnly (m : ExecModel) : m.le .kernelOnly = true ↔ m = .kernelOnly := by
  cases m <;> decide

/-- The readback goal is the term goal at no definitions and kernel-only
trust, restricted to bundles whose declared budget is below the ceiling. -/
theorem verifyAurmGoal_iff_terms {lhs rhs : ABT} {bytes : ByteArray} :
    verifyAurmGoal lhs rhs bytes = true ↔
      verifyAurmGoalTerms [] lhs rhs .kernelOnly bytes = true ∧
      ∃ b, decodeAurm bytes = some b ∧ b.maxArenaBytes < AURM_MAX_ARENA_BYTES := by
  unfold verifyAurmGoal verifyAurmGoalTerms
  cases hd : decodeAurm bytes with
  | none => simp
  | some b =>
    dsimp only
    cases ha : toCamArena? b.camNodes with
    | none => simp
    | some a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, AurmBundle.claimShape, defsAt_nil,
        le_kernelOnly, Option.some.injEq, exists_eq_left', Bool.not_true, Bool.false_or]
      constructor
      · rintro ⟨⟨v, env, trust, quota, root⟩, l, r⟩
        refine ⟨⟨⟨⟨v, ?_, root⟩, trust⟩, l, r, env⟩, quota⟩
        rw [env]
        rfl
      · rintro ⟨⟨⟨⟨v, _, root⟩, trust⟩, l, r, env⟩, quota⟩
        exact ⟨⟨v, env, trust, quota, root⟩, l, r⟩

/-- Whatever the readback goal accepts, the digest goal accepts for the
digests of the two terms, the digest of the empty environment and
kernel-only trust. -/
theorem verifyAurmGoal_digest {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyAurmGoal lhs rhs bytes = true) :
    ∃ l r e, abtDigest lhs = some l ∧ abtDigest rhs = some r ∧ defsDigest [] = some e ∧
      verifyAurmGoalDigest none ⟨l, r, e, .kernelOnly⟩ bytes = true :=
  verifyAurmGoalTerms_digest (verifyAurmGoal_iff_terms.mp ok).1

/-- What the digest goal gives a caller who holds two terms and pins their
digests with the empty environment: the conversion between them with no
definitions and no unfolding, or else the bundle's own statement differs
from the caller's and a Keccak-384 collision between strings hashed for the
two is exhibited. -/
theorem verifyAurmGoalDigest_closed {pin : Option Digest384} {goal : AurmGoal} {bytes : ByteArray}
    (ok : verifyAurmGoalDigest pin goal bytes = true) {lhs rhs : ABT}
    (hl : abtDigest lhs = some goal.lhs) (hr : abtDigest rhs = some goal.rhs)
    (he : defsDigest [] = some goal.env) :
    ConvRel Judge.GlobalEnv.empty (fun _ => false) lhs rhs ∨
    ∃ (b : AurmBundle) (a : Aurora.Proof.PresSquares.CamArena) (lhs' rhs' : ABT)
        (defs : List GoalDef),
      decodeAurmWithFlags (if pin.isSome then 1 else 0) bytes = some b ∧
      ReadsAs b a lhs' rhs' defs ∧
      (TermClash lhs' lhs ∨ TermClash rhs' rhs ∨ DefsClash defs []) :=
  verifyAurmGoalDigest_for ok hl hr he

end Aurora.Rewrite.AurmCertEmit

end
