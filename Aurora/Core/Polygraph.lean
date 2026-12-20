module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTTArenaInterp
public import Aurora.Core.Polygraph.GuiraudExplicit
public import Aurora.Core.Polygraph.HigherCells

/-!
# Typed pasting, polygraph rewriting and optimization

* Finster–Mimram §§II–IV. Dependent globular telescopes, the four pasting
  rules, both boundary derivations, and substitution for coherence terms.
  Declarative judgments characterize all four executable typing checks.
* Guiraud §§5–6. Named wires, ordered ports, forward currents, backward
  demands, and contextual heat in a natural-number interpretation.
  Strict local replacements give a well-founded order on scheduled diagrams.
* Proof-relevant 3-cells and directed 4-cells. Witness transport, migration,
  compositional error bounds, signed costs and grade-zero erasure.
-/
public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-- The certificate payload example at the actual word interface. This
covers every tree of the ornamented description, independently of which
proof-relevant witness transports its erased field contains. -/
theorem rewrite3_orn0_flat_words
    (x : MuGIDesc (⟨[rewrite3GhostBranch]⟩ : GIDesc Unit) ()) :
    let base : GIDesc Unit := ⟨[basePayloadBranch]⟩
    let ghost : GIDesc Unit := ⟨[rewrite3GhostBranch]⟩
    let t : DescOrn₀ id ghost.branches base.branches := .cons rewrite3Orn0 .nil
    let layout : base.Layout := fun a => by
      obtain ⟨n,h⟩ := a
      cases n with
      | zero => exact ⟨fun _ _ => ⟨1, FieldWordCodec.word⟩, ⟨⟩⟩
      | succ n => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h))
    MuGIDesc.encodeFlatWords layout (MuGIDesc.forgetOrn₀ t x) =
      MuGIDesc.encodeFlatWords (t.pullLayout layout) x := by
  intro base ghost t layout
  exact MuGIDesc.encodeFlatWords_forgetOrn₀_eq t layout x

end Aurora.Core.Polygraph
end
