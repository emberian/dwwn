module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AurmC99Refine

/-!
# Work charged to a conversion tape

Dispatch includes the refusing instruction. The bounds cover paid beta and
sweep visits, top-level sweep probes, congruence child pairs, and polynomial
scratch slots. They do not count table construction, union-find hops, sorting
comparisons, or time spent decoding and checking a derivation.
-/

public section

namespace Aurora.MicroKernel.AuroracMicro

theorem kidCharge_le (b : AurmBundle) (l : Nat) : kidCharge b.camNodes l ≤ b.edgeCount := by
  by_cases h : l < b.camNodes.size
  · suffices ∀ j < b.camNodes.size, kidCharge b.camNodes j ≤ b.edgeCount from this l h
    unfold AurmBundle.edgeCount
    refine Array.foldl_induction (as := b.camNodes)
      (fun n (acc : Nat) => ∀ j < n, kidCharge b.camNodes j ≤ acc)
      (by intro j hj; omega) ?_
    intro i acc ih j hj
    by_cases eq : j = i.val
    · subst j
      simp only [kidCharge, Array.getElem?_eq_getElem i.isLt]
      exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih j (by omega)) (Nat.le_add_right _ _)
  · simp [kidCharge, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem checked_arity (verified : Array (Nat × Nat)) :
    ∀ (xs ys : List (Nat × Nat)) (is : List Nat),
      checkKidsAt verified xs ys is = true → is.length = xs.length
  | [], [], [], _ => rfl
  | (_, x) :: xs, (_, y) :: ys, i :: is, yes => by
    simp only [checkKidsAt, Bool.and_eq_true] at yes
    exact congrArg Nat.succ (checked_arity verified xs ys is yes.2)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by simp [checkKidsAt] at h

/-- On acceptance, the arity charge counts exactly the cited earlier pairs.
A failed lookup may stop before all these comparisons are made. -/
theorem congKids_charge (b : AurmBundle) (verified : Array (Nat × Nat)) (l r : Nat)
    (is : List Nat) (ok : checkCongKids b.camNodes verified l r is = true) :
    is.length = kidCharge b.camNodes l ∧ is.length ≤ b.edgeCount := by
  have eq : is.length = kidCharge b.camNodes l := by
    unfold checkCongKids at ok
    split at ok
    · rename_i op ks w h nd left right
      simp only [kidCharge, left]
      simp only [Bool.and_eq_true] at ok
      exact checked_arity _ _ _ _ ok.2
    · cases ok
  exact ⟨eq, Nat.le_trans (Nat.le_of_eq eq) (kidCharge_le b l)⟩

theorem convStep_cost (b : AurmBundle) (T : ReplayTables) (verified : Array (Nat × Nat))
    (step : AurmConvStep) :
    let c := (b.convStep T verified step).2
    c.calls ≤ T.work ∧ c.probes ≤ b.camNodes.size * b.camNodes.size + 2 ∧
    c.kids ≤ b.edgeCount ∧ c.terms ≤ 1024 ∧ c.steps = 1 := by
  cases step with
  | betaCut l r =>
    exact ⟨betaRun_calls _ _ _ _ _ _ _ _ _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | sweepCong l r =>
    exact ⟨sweepRun_calls _ _ _ _ _, sweepRun_probes _ _ _ _ _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | congKids l r idxs =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, kidCharge_le b l, Nat.zero_le _, rfl⟩
  | normPolyEq l r =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ringRun_bound _ _ _, rfl⟩
  | _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩

theorem runConv_cost (b : AurmBundle) (T : ReplayTables) :
    ∀ (remaining : Nat) (out : Array (Nat × Nat)) (c : ReplayCost),
      let z := (b.runConv T remaining out c).2
      z.calls ≤ c.calls + remaining * T.work ∧
      z.probes ≤ c.probes + remaining * (b.camNodes.size * b.camNodes.size + 2) ∧
      z.kids ≤ c.kids + remaining * b.edgeCount ∧
      z.terms ≤ c.terms + remaining * 1024 ∧ z.steps ≤ c.steps + remaining
  | 0, out, c => by simp [AurmBundle.runConv]
  | remaining + 1, out, c => by
    simp only [AurmBundle.runConv, Nat.succ_mul]
    cases b.convSteps[b.convSteps.size - (remaining + 1)]? with
    | none => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                      Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | some step =>
      simp only
      have hc := convStep_cost b T out step
      revert hc
      cases b.convStep T out step with
      | mk verdict d =>
        intro hc
        dsimp only at hc
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc
        cases verdict with
        | none =>
          simp only [ReplayCost.add]
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        | some pair =>
          have ih := runConv_cost b T remaining (out.push pair) (c.add d)
          simp only [ReplayCost.add] at ih ⊢
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem replay_cost (b : AurmBundle) :
    let z := b.replayRun.2
    z.calls ≤ b.convSteps.size * (4 * (b.edgeCount + b.camNodes.size) + 16) ∧
    z.probes ≤ b.convSteps.size * (b.camNodes.size * b.camNodes.size + 2) ∧
    z.kids ≤ b.convSteps.size * b.edgeCount ∧
    z.terms ≤ b.convSteps.size * 1024 ∧ z.steps ≤ b.convSteps.size := by
  have h := runConv_cost b b.tables b.convSteps.size #[] .zero
  simp only [ReplayCost.zero, Nat.zero_add] at h
  exact h

/-- Structural allowances are sufficient conditions for avoiding truncation.
On DAGs that revisit handles under different binders or across sweep queries,
well-formedness by itself does not imply that the wire allowance suffices. -/
theorem replay_unspent (b : AurmBundle) {ts : Array Aurora.Core.ABT.ABT}
    (rb : Readback b.camNodes ts) (verified : Array (Nat × Nat)) (l r : Nat) :
    let T := b.tables
    (BetaMemo.sufficient b.camNodes l ≤ T.work →
      (betaRun b.camNodes T.bound T.least T.values T.hidden T.trusted T.work l r).2.spent = false) ∧
    (l < b.camNodes.size → SweepBudget.sufficient b.camNodes l r ≤ T.work →
      (sweepRun b.camNodes verified T.work l r).2.spent = false) :=
  ⟨fun h => (BetaMemo.betaRun_entry_bound rb _ _ _ _ _ _ _ _ h).1,
   fun hl h => (sweepRun_unspent rb verified hl h).1⟩

structure FullReplayBound (bs : ByteArray) (b : AurmBundle) : Prop where
  input : bs.size ≤ 16384
  calls : b.replayRun.2.calls ≤ 12599296
  probes : b.replayRun.2.probes ≤ 1073743872
  kids : b.replayRun.2.kids ≤ 2097152
  terms : b.replayRun.2.terms ≤ 1048576
  steps : b.replayRun.2.steps ≤ 1024
  pool : ∀ l r, PoolSafe b.camNodes l r

/-- Every decoded tape fits these absolute limits, including rejected replays. -/
theorem replay_cost_decoded {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (ok : decodeAurmWithFlags flags bs = some b) : FullReplayBound bs b := by
  have fit := C99.decode_fits ok
  obtain ⟨hc, hp, hk, ht, hs⟩ := replay_cost b
  have h₁ : b.convSteps.size ≤ 1024 := fit.conv
  have h₂ : b.camNodes.size ≤ 1024 := fit.cam
  have h₃ : b.edgeCount ≤ 2048 := fit.edges
  have step : 4 * (b.edgeCount + b.camNodes.size) + 16 ≤ 12304 := by omega
  exact ⟨fit.input, Nat.le_trans hc (Nat.mul_le_mul h₁ step),
    Nat.le_trans hp (Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul h₂ h₂) 2)),
    Nat.le_trans hk (Nat.mul_le_mul h₁ h₃), Nat.le_trans ht (Nat.mul_le_mul_right 1024 h₁),
    Nat.le_trans hs h₁, ringRun_safe _⟩

@[expose] def ReplayCost.fits (c : ReplayCost) : Bool :=
  decide (c.calls ≤ 12599296 ∧ c.probes ≤ 1073743872 ∧ c.kids ≤ 2097152 ∧
    c.terms ≤ 1048576 ∧ c.steps ≤ 1024)

theorem decoded_work_fits {bs : ByteArray} {b : AurmBundle} (ok : decodeAurm bs = some b) :
    b.replayRun.2.fits = true := by
  have h := replay_cost_decoded (flags := 0) ok
  exact decide_eq_true ⟨h.calls, h.probes, h.kids, h.terms, h.steps⟩

@[expose] def replayWorkCheck : Bool :=
  let test := fun (bs : ByteArray) (accept : Bool) (check : ReplayCost → Bool) =>
    match decodeAurm bs with
    | none => false
    | some b =>
      let (res, c) := b.replayRun
      res.isSome == accept && check c && c.steps == b.convSteps.size && c.fits
  test testBundle1_validDiamondSweep true (fun c => c.calls > 0 && c.probes > 0) &&
    test testBundle2_validNormEvalAndDeriv true (fun c => decide (c.calls > 0)) &&
    test validTags true (fun c => c.kids == 5) &&
    test validPoly true (fun c => c.terms > 0 && c.terms ≤ 1024) &&
    test badPoly false (fun c => c.terms > 0 && c.terms ≤ 1024)

end Aurora.MicroKernel.AuroracMicro

end
