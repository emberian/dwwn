module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Witness
public import Aurora.Lithium.ZkBook.Regions

/-! # A small book that uses every kind of step

The environment defines a constant `k` as 5. The goal is the conversion of
`3 * 5` to `((2 + 3) ^^^ 6) * k`, together with the unsatisfiability of the
four clauses over two variables, joined by one rule. The proof hides the node
`5 ^^^ 6`, a folded addition and XOR, a transitivity, a symmetry and two
congruences, the refutation, and the use of the three rule instances.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.Judge.ObjectRules
open Aurora.Proof.PresSquares
open Aurora.Exec.Circuit384
open Aurora.MicroKernel.AuroracMicro

namespace Sample

private def lit (n : UInt64) : ArenaNode24 := .opNode (.kernel (.Prim64 (.lit n))) [] 1 false
private def bin (op : BinPrim64) (a b : Nat) : ArenaNode24 :=
  .opNode (.kernel (.Prim64 (.bin op))) [(0, a), (0, b)] 1 false

/-- `2, 3, 2 + 3, 6, (2 + 3) ^^^ 6, k, lhs, 5, rhs`. -/
def nodes : List ArenaNode24 :=
  [lit 2, lit 3, bin .add 0 1, lit 6, bin .bitXor 2 3,
   .opNode (.kernel (.Const ⟨7, false, .L⟩)) [] 1 false, bin .mul 4 5, lit 5, bin .mul 1 7]

/-- All four clauses over two variables. -/
def formula : CnfFormula :=
  [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩, ⟨1, true⟩],
   [⟨0, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨1, false⟩]]

/-- The goal without its rules. The certificate is not published. -/
private def bare (conclusion : GroundTerm) : RootedGoal where
  arena := internAll nodes
  env := #[⟨7, 7, false, true⟩]
  lhs := 8
  rhs := 6
  convRoot := 16
  payload := .lrat ⟨11, formula⟩ ⟨11, []⟩
  conclusion := conclusion
  trust := .kernelOnly
  rules := []
  fuel := 45
  lobCap := 3

/-- The one rule joins the conversion fact and the cut fact. -/
def goal (conclusion : GroundTerm) : RootedGoal :=
  let g := bare conclusion
  { g with rules := [⟨2, .kernelOnly, 0, patterns [g.convFact, g.cutFact], pattern conclusion⟩] }

def book (conclusion : GroundTerm) (logQueries : Nat := shippedLogQueries) : BookStatement :=
  let g := goal conclusion
  let (xs, conv) := appendGround #[] g.convFact
  let (ys, cut) := appendGround xs g.cutFact
  let (zs, target) := appendGround ys conclusion
  { goal := g, vars := 2, rupSteps := 2, rupHints := 3, hidden := 1, hbits := 4,
    prims := [.add, .bitXor], convSteps := 4, ground := ⟨zs⟩,
    insts := [⟨0, [], [], conv⟩, ⟨1, [], [], cut⟩, ⟨2, [], [conv, cut], target⟩],
    stepCost := 1, target := target, derivSteps := 3, logQueries := logQueries }

/-- Entries 0 to 9 are the nodes, 10 is the unfolding of `k`, 11 and 12 the
two foldings, 13 to 16 the steps. -/
def witness : BookWitness where
  refutation := [⟨[⟨1, true⟩], [0, 1]⟩, ⟨[], [4, 2, 3]⟩]
  hidden := [bin .bitXor 7 3]
  foldings := [(2, 7), (9, 1)]
  conversion := [.cong 4 9 [11, 3], .trans 13 12, .cong 6 8 [14, 10], .symm 15]
  derivation := [(0, []), (1, []), (2, [0, 1])]

end Sample

end Aurora.Lithium.ZkCircuit
end
