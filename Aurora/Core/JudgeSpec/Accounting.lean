module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.JudgeSpec.ArenaJudge

/-! # Two costs for a shared derivation

The horizon of a conclusion uses only the largest of the horizons at the
indices it cites. Replay debits every instruction, including unused rows,
once at its registered weight. The length of the horizon array counts
instructions even when a rule has weight zero.
-/

public section

namespace Aurora.Core.Judge

structure ReplayCosts where
  horizons : Array Nat
  tapeWork : Nat
  bounded : ∀ (i h : Nat), horizons[i]? = some h → h ≤ tapeWork

namespace ReplayCosts

@[expose] def start : ReplayCosts :=
  ⟨#[], 0, by intro i h e; simp at e⟩

/-- Missing references (including forward edges) have no horizon. -/
@[expose] def parents (s : ReplayCosts) : List Nat → Option {n : Nat // n ≤ s.tapeWork}
  | [] => some ⟨0, Nat.zero_le _⟩
  | i :: rest =>
    match e : s.horizons[i]?, s.parents rest with
    | some h, some t => some ⟨max h t.val, Nat.max_le.mpr ⟨s.bounded _ _ e, t.property⟩⟩
    | _, _ => none

@[expose] def record (s : ReplayCosts) (weight : Nat) (p : {n : Nat // n ≤ s.tapeWork}) :
    ReplayCosts where
  horizons := s.horizons.push (p.val + weight)
  tapeWork := s.tapeWork + weight
  bounded := by
    intro i h e
    by_cases lt : i < s.horizons.size
    · rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at e
      exact Nat.le_trans (s.bounded i h e) (Nat.le_add_right _ _)
    by_cases eq : i = s.horizons.size
    · subst i
      rw [Array.getElem?_push_size] at e
      cases e
      exact Nat.add_le_add_right p.property _
    rw [Array.getElem?_eq_none (by simp only [Array.size_push]; omega)] at e
    cases e

@[expose] def scan (rules : List RuleSchema) : List DerivTapeEntry → ReplayCosts → Option ReplayCosts
  | [], s => some s
  | e :: es, s =>
    match nthStep? rules e.ruleIdx, s.parents e.premIndices with
    | some r, some p => scan rules es (s.record r.lobStepCost p)
    | _, _ => none

/-- One entry per row, independently of the number of paths to that row. -/
theorem scan_size (rules : List RuleSchema) (es : List DerivTapeEntry)
    (s t : ReplayCosts) (ok : scan rules es s = some t) :
    t.horizons.size = s.horizons.size + es.length := by
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    unfold scan at ok
    split at ok
    · have step := ih _ ok
      simp only [record, Array.size_push] at step
      rw [List.length_cons]
      omega
    · cases ok

@[expose] def maxPlusHorizon (s : ReplayCosts) : Option Nat :=
  s.horizons[s.horizons.size - 1]?

end ReplayCosts

theorem maxPlusHorizon_le_tapeWork (s : ReplayCosts) {h : Nat}
    (root : s.maxPlusHorizon = some h) : h ≤ s.tapeWork :=
  s.bounded _ _ root

/-- Both caps are checked against the same tape that is then replayed.
The semantic checker receives the actual sum as its available work. -/
@[expose] def replayWithAccounting? (rules : List RuleSchema) (c : ArenaDerivCert)
    (horizonCap : Nat) : Option (GroundTerm × ReplayCosts) := do
  let costs ← ReplayCosts.scan rules c.tape.toList .start
  let depth ← costs.maxPlusHorizon
  guard (depth ≤ horizonCap ∧ costs.tapeWork ≤ c.lobBudget)
  let g ← ({c with lobBudget := costs.tapeWork} : ArenaDerivCert).conclusionWith? rules
  return (g, costs)

theorem replayWithAccounting_sound (Sem : GroundTerm → Prop) (rules : List RuleSchema)
    (c : ArenaDerivCert) (sound : SoundRules Sem rules c.trust)
    {cap : Nat} {g : GroundTerm} {s : ReplayCosts}
    (ok : replayWithAccounting? rules c cap = some (g, s)) :
    Sem g ∧ s.horizons.size = c.tape.size ∧ s.tapeWork ≤ c.lobBudget ∧
      ∃ h, s.maxPlusHorizon = some h ∧ h ≤ cap ∧ h ≤ s.tapeWork := by
  simp only [replayWithAccounting?, bind, Option.bind_eq_some_iff, guard, pure,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨costs, scan, depth, root, _, bound, claim, replay, rfl, rfl⟩ := ok
  split at bound
  · rename_i caps
    exact ⟨ArenaDerivCert.conclusionWith?_sound {c with lobBudget := costs.tapeWork} sound replay,
      by simpa [ReplayCosts.start] using ReplayCosts.scan_size _ _ _ _ scan,
      caps.2, depth, root, caps.1, maxPlusHorizon_le_tapeWork _ root⟩
  · cases bound

/-- The two cost-one branches share a single zero-cost input. Their
zero-cost join can run under tree budget one, but tape budget one fails. -/
theorem sharedDiamond_horizon_strict :
    let a := GroundTerm.sym 7 []
    let p := SchemaTerm.sym 7 []
    let rules : List RuleSchema :=
      [⟨0, .kernelOnly, 0, [], p⟩, ⟨1, .kernelOnly, 1, [p], p⟩,
       ⟨2, .kernelOnly, 0, [p,p], p⟩]
    let dag : List DerivStep :=
      [⟨0, [], []⟩, ⟨1, [], [0]⟩, ⟨1, [], [0]⟩, ⟨2, [], [1,2]⟩]
    let tape : Array DerivTapeEntry :=
      #[⟨0, [], [], 0⟩, ⟨1, [], [0], 0⟩, ⟨1, [], [0], 0⟩, ⟨2, [], [1,2], 0⟩]
    let G : GroundArena := ⟨#[⟨7, #[]⟩]⟩
    checkDerivDag rules .kernelOnly dag 3 1 3 = some a ∧
    checkArenaDerivTape G rules .kernelOnly 1 tape = none ∧
    checkArenaDerivTape G rules .kernelOnly 2 tape = some 0 ∧
    (replayWithAccounting? rules ⟨G, tape, .kernelOnly, 2⟩ 1).map
      (fun x => (x.2.maxPlusHorizon, x.2.tapeWork, x.2.horizons.size)) =
        some (some 1, 2, 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Core.Judge
end
