module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AurmC99Refine

/-!
# The work of a whole conversion replay

The replay threads two counters. `calls` is incremented exactly where the
allowance of a cut contraction or a sweep is decremented. `probes` is
incremented once per top-level congruence query of a sweep. The bounds below
hold for every bundle and every verdict, accepted or refused.

The other instructions walk nothing and add nothing to either counter: they
look up earlier pairs, a constant number of nodes, one list of children, the
environment, or cached table entries. The ring step makes one marking pass and
one forward pass over the node array, and its polynomials are confined to the
pool of 1,024 terms of degree at most sixteen before they are built.
-/

public section

namespace Aurora.MicroKernel.AuroracMicro

/-- One instruction spends at most the allowance in paid calls, and at most
`n * n + 2` unpaid top-level queries, where `n` counts the nodes. -/
theorem convStep_cost (b : AurmBundle) (T : ReplayTables) (verified : Array (Nat × Nat))
    (step : AurmConvStep) :
    (b.convStep T verified step).2.calls ≤ T.work ∧
      (b.convStep T verified step).2.probes ≤ b.camNodes.size * b.camNodes.size + 2 := by
  cases step with
  | betaCut l r => exact ⟨betaRun_calls _ _ _ _ _ _ _ _ _, Nat.zero_le _⟩
  | sweepCong l r => exact ⟨sweepRun_calls _ _ _ _ _, sweepRun_probes _ _ _ _ _⟩
  | _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem runConv_cost (b : AurmBundle) (T : ReplayTables) :
    ∀ (remaining : Nat) (out : Array (Nat × Nat)) (c : ReplayCost),
      (b.runConv T remaining out c).2.calls ≤ c.calls + remaining * T.work ∧
        (b.runConv T remaining out c).2.probes ≤
          c.probes + remaining * (b.camNodes.size * b.camNodes.size + 2)
  | 0, out, c => by simp [AurmBundle.runConv]
  | remaining + 1, out, c => by
    simp only [AurmBundle.runConv]
    have e₁ : (remaining + 1) * T.work = remaining * T.work + T.work := Nat.succ_mul _ _
    have e₂ : (remaining + 1) * (b.camNodes.size * b.camNodes.size + 2) =
        remaining * (b.camNodes.size * b.camNodes.size + 2) +
          (b.camNodes.size * b.camNodes.size + 2) := Nat.succ_mul _ _
    cases b.convSteps[b.convSteps.size - (remaining + 1)]? with
    | none => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | some step =>
      simp only
      have hc := convStep_cost b T out step
      revert hc
      cases b.convStep T out step with
      | mk verdict d =>
        intro hc
        have h₁ : d.calls ≤ T.work := hc.1
        have h₂ : d.probes ≤ b.camNodes.size * b.camNodes.size + 2 := hc.2
        clear hc
        cases verdict with
        | none =>
          simp only [ReplayCost.add]
          constructor <;> omega
        | some pair =>
          have ih := runConv_cost b T remaining (out.push pair) (c.add d)
          simp only [ReplayCost.add] at ih ⊢
          constructor <;> omega

/-- For every bundle and every verdict, the whole conversion replay makes at
most `steps * (4 * (edges + nodes) + 16)` paid traversal calls and at most
`steps * (nodes * nodes + 2)` top-level congruence queries. -/
theorem replay_cost (b : AurmBundle) :
    b.replayRun.2.calls ≤ b.convSteps.size * (4 * (b.edgeCount + b.camNodes.size) + 16) ∧
      b.replayRun.2.probes ≤ b.convSteps.size * (b.camNodes.size * b.camNodes.size + 2) := by
  have h := runConv_cost b b.tables b.convSteps.size #[] ⟨0, 0⟩
  simp only [Nat.zero_add] at h
  exact h

/-- A bundle decoded from at most 16,384 bytes has at most 1,024 nodes, 2,048
edges and 1,024 instructions, so its replay makes at most 12,599,296 paid
calls and 1,073,743,872 top-level queries. -/
theorem replay_cost_decoded {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (ok : decodeAurmWithFlags flags bs = some b) :
    b.replayRun.2.calls ≤ 12599296 ∧ b.replayRun.2.probes ≤ 1073743872 := by
  have fit := C99.decode_fits ok
  obtain ⟨hc, hp⟩ := replay_cost b
  have h₁ : b.convSteps.size ≤ 1024 := fit.conv
  have h₂ : b.camNodes.size ≤ 1024 := fit.cam
  have h₃ : b.edgeCount ≤ 2048 := fit.edges
  constructor
  · have step : 4 * (b.edgeCount + b.camNodes.size) + 16 ≤ 12304 := by omega
    exact Nat.le_trans hc (Nat.le_trans (Nat.mul_le_mul h₁ step) (by decide))
  · exact Nat.le_trans hp (Nat.le_trans
      (Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul h₂ h₂) 2)) (by decide))

end Aurora.MicroKernel.AuroracMicro

end
