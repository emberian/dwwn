module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Scalar width of static commitments

A transcript event can commit an entire product. Its payload occupies the
sum of its component widths, even when those components share one tag.
Count slots in the declared sorts. This is independent of the wire codec,
which can encode a single field element in multiple machine words.
-/

public section

namespace Aurora.Core.Syntax

/-- Width of a single value in the static circuit. A sum reserves space for
its larger payload. This metric excludes the sum discriminator, so
it measures payload slots only. An upward shift has a regime index and carries one
virtual algebraic wire in that regime. -/
@[expose] def Ty.scalarWidth {Sig : AlgSig} : Ty Sig → Nat
  | .unit => 0
  | .bool | .word _ | .addr | .cap | .alg _ | .upNeg _ => 1
  | .prod a b | .coCut a b => a.scalarWidth + b.scalarWidth
  | .sum a b => Nat.max a.scalarWidth b.scalarWidth
  | .downPos a | .sharedNeed a => a.scalarWidth

/-- Static payload width. Charge both branches and all unrolled iterations,
as in `costStaticCircuitEnv`. A parallel update writes one scalar per
register and an additional address exactly when the PC is replaced. -/
@[expose] def Term.committedScalarElems {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Nat
  | .ret .. | .parkCut .. => 0
  | .shiftCommit (a := t) _ _ _ _ _ _ k => t.scalarWidth + k.committedScalarElems
  | .parCommit _ _ ws pc _ k =>
      (regWriteIds ws).length + (if pc.isSome then 1 else 0) + k.committedScalarElems
  | .letPhi _ rhs k => rhs.committedScalarElems + k.committedScalarElems
  | .gammaMux _ _ l r | .caseSum _ _ _ _ _ _ l r => l.committedScalarElems + r.committedScalarElems
  | .thetaLoop fuel _ _ step k => fuel * step.committedScalarElems + k.committedScalarElems
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .squeezeChallenge _ _ _ k
  | .readReg _ _ _ k | .readPc _ _ k | .memLoad _ _ _ _ _ _ k
  | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k => k.committedScalarElems

/-- A single exact commitment of any three field elements has one
commitment event and three scalar slots. Reading the committed value
recovers the entire tuple, including at hidden secrecy. -/
theorem tuple_packing_cannot_game_committedScalarElems {Sig : AlgSig}
    {Φ s} {r : Sig.Regime} (p : Nat) (holder : CommitHolder) (tag : UInt64)
    (rhs : Expr Sig Φ [] (.prod (.alg r) (.prod (.alg r) (.alg r))) s)
    (φ : PhiEnv Φ) (st : MachineState) :
    let t : Term Sig Φ [] p p (.prod (.alg r) (.prod (.alg r) (.alg r))) s :=
      .shiftCommit holder tag .linExact (by decide) .nil rhs
        (.ret (Nat.le_refl p) (.readCommitted (.deltaVar
          (.here (by decide) (SecrecyLabel.le_refl s) .nil))))
    t.committedScalarElems = 3 ∧ (costStaticCircuit t).committedCells = 1 ∧
      ∃ post, (evalSem φ .nil st t).1 = .ok (evalExpr φ .nil rhs) post :=
  ⟨rfl, rfl, _, rfl⟩

end Aurora.Core.Syntax

end
