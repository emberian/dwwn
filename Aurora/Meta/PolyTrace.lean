module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.PolyD

/-!
# Ordered polynomial commitment effects

The mathematical interpreter knows the degree, whether an affine route is
available, and the scalar payloads in placement order. It never constructs a
wire, residual expression or term. Custody, phase offset and blinding tapes
are supplied only when interpreting this effect against a machine.
-/
public section
namespace Aurora.Meta.HigherOrderNbe
open Aurora.Core Aurora.Core.Syntax

structure HubEmission where
  tag : UInt64
  payload : List UInt64
  deriving BEq

structure HubTranscriptEffect extends HubEmission where
  holder : CommitHolder
  phase : Nat
  sec : SecrecyLabel
  deriving BEq

set_option backward.match.sparseCases false in
/-- Observe the structured events in the emitted commitment spine before
word encoding or blinding can erase distinctions. Only a pure return ends
a spine successfully. Evaluate each payload in its actual wire environment. -/
@[expose] def residualHubTrace {Sig : AlgSig} {Φ : IntCtx Sig} (φ : PhiEnv Φ)
    (offset : Nat) {Δ : LinCtx Sig} {p q : Nat} {t : Ty Sig} {s : SecrecyLabel}
    (δ : DeltaEnv Δ) : Term Sig Φ Δ p q t s → Option (List HubTranscriptEffect)
  | .ret .. => some []
  | .shiftCommit (a := a) (secA := l) holder tag g _ sp rhs body =>
    let (left, right) := splitDeltaEnv sp δ
    let x := evalExpr φ left rhs
    let cell : CommittedCell a.denote := { val := x, phase := p + offset }
    let event := HubTranscriptEffect.mk ⟨tag, a.encodeWords x⟩ holder (p + offset) l
    (residualHubTrace φ offset
      (.cons (mkEntryVal (ty := .downPos a) (sec := l) g cell) right) body).map (event :: ·)
  | _ => none

namespace HubTranscriptEffect
@[expose] def clear (e : HubTranscriptEffect) : Bool :=
  e.sec == .pub && e.holder == .localProver

@[expose] def words (e : HubTranscriptEffect) (st : MachineState) : List UInt64 :=
  if e.clear then e.tag :: UInt64.ofNat e.phase :: e.payload
  else st.blindCommit e.tag e.phase e.holder e.payload (st.padTape st.blindNonce)

@[expose] def absorb (e : HubTranscriptEffect) (st : MachineState) : MachineState :=
  if e.clear then { st with transcript := st.transcript ++ e.words st }
  else { st with transcript := st.transcript ++ e.words st, blindNonce := st.blindNonce + 1 }

@[expose] def post (st : MachineState) : List HubTranscriptEffect → MachineState
  | [] => st
  | e :: es => post (e.absorb st) es

@[expose] def obs (st : MachineState) : List HubTranscriptEffect → StepObs
  | [] => .empty
  | e :: es => StepObs.append { StepObs.empty with transcriptCount := (e.words st).length }
      (obs (e.absorb st) es)

@[expose] def nonceDelta : List HubTranscriptEffect → Nat
  | [] => 0
  | e :: es => (if e.clear then 0 else 1) + nonceDelta es

theorem nonce_exact (st : MachineState) (es : List HubTranscriptEffect) :
    (post st es).blindNonce = st.blindNonce + nonceDelta es := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    rw [post, ih, nonceDelta, ← Nat.add_assoc]
    unfold absorb
    split <;> rfl
end HubTranscriptEffect

structure PolyPlan where
  degree : Nat
  affine : Bool
  events : List HubEmission

structure PolyDen (a : Type) where
  value : a
  plan : PolyPlan

namespace PolyPlan
@[expose] def effects (d : PolyPlan) (p : Nat) (holder : CommitHolder) (s : SecrecyLabel) :
    List HubTranscriptEffect :=
  d.events.map fun e => ⟨e, holder, p, s⟩

@[expose] def pure (degree : Nat) : PolyPlan := ⟨degree, true, []⟩
@[expose] def hub : PolyPlan := ⟨1, false, []⟩

@[expose] def pair (d e : PolyPlan) : PolyPlan :=
  ⟨Nat.max d.degree e.degree, false, d.events ++ e.events⟩

@[expose] def letHub (tag : UInt64) (payload : List UInt64) (d e : PolyPlan) : PolyPlan :=
  ⟨e.degree, false, d.events ++ ⟨tag, payload⟩ :: e.events⟩

@[expose] def prepare (op : AlgBinOp) (tag : UInt64) (payload : List UInt64)
    (d : PolyPlan) : PolyPlan :=
  if op == .mul && decide (1 < d.degree) then ⟨1, false, d.events ++ [⟨tag, payload⟩]⟩
  else {d with affine := false}

@[expose] def scalar (d : PolyPlan) : Bool := d.affine && d.degree == 0

@[expose] def combine (op : AlgBinOp) (d e : PolyPlan) : PolyPlan :=
  ⟨match op with
   | .add | .sub => Nat.max d.degree e.degree
   | .mul => d.degree + e.degree, false, d.events ++ e.events⟩

@[expose] def bin (op : AlgBinOp) (tl tr : UInt64) (x y : List UInt64) (d e : PolyPlan) :
    PolyPlan :=
  if op == .mul && d.scalar then e
  else if op == .mul && e.scalar then d
  else if op != .mul && d.affine && e.affine then pure (Nat.max d.degree e.degree)
  else combine op (d.prepare op tl x) (e.prepare op tr y)

end PolyPlan
end Aurora.Meta.HigherOrderNbe
