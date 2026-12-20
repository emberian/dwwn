module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Basic

/-! # Scalar rows of differentiable hyperedges

Each target gets one polynomial over actual source wires. This groups
the monomials of Dsig's `Hypergraph.Ir.Op.terms` by target so evaluation
and differentiation do not scan the entire table for each output.
A target with an empty row is a zero, including the null contraction.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax

/-- A coefficient lives in the regime of its edge. The quadratic
generators all have unit coefficients. -/
inductive Monomial (Sig : AlgSig) where
  | route (r : Sig.Regime) (s : Nat)
  | lit (r : Sig.Regime) (c : Sig.Carrier r)
  | lin (r : Sig.Regime) (c : Sig.Carrier r) (s : Nat)
  | bil (r : Sig.Regime) (a b : Nat)

variable {Sig : AlgSig}

/-- Sign of the unnormalised Walsh matrix at row `i`, column `j`. -/
@[expose] def walshNegative : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, i, j => (i%2 == 1 && j%2 == 1) != walshNegative k (i/2) (j/2)

@[expose] def emitRows (ts : List Nat) (ok : Bool) (f : Nat → List (Monomial Sig)) :
    Option (List (Nat × List (Monomial Sig))) :=
  if ok then some (ts.zipIdx.map fun p => (p.1, f p.2)) else none

/-- Check source, payload and target dimensions before indexing.
A blind commitment's algebraic output is the sum of its message and pad.
The machine retains the metadata and transcript actions. Operations with
no scalar polynomial semantics fail here. -/
@[expose] def rows (e : HEdge Sig) : Option (List (Nat × List (Monomial Sig))) :=
  let src := e.srcs.toArray
  let s := fun i => src.getD i 0
  let shape := fun m n => src.size == m && e.tgts.length == n
  let emit := emitRows (Sig := Sig) e.tgts
  match e.op with
  | .const r c => emit (shape 0 1) fun _ => [.lit r c]
  | .copy r n => emit (shape 1 n) fun _ => [.lin r (Sig.ring r).one (s 0)]
  | .add r => emit (shape 2 1) fun _ => [.route r (s 0), .route r (s 1)]
  | .blindCommit r .. =>
    emit (shape 2 1) fun _ => [.lin r (Sig.ring r).one (s 0), .lin r (Sig.ring r).one (s 1)]
  | .neg r => emit (shape 1 1) fun _ => [.lin r ((Sig.ring r).neg (Sig.ring r).one) (s 0)]
  | .scale r c => emit (shape 1 1) fun _ => [.lin r c (s 0)]
  | .mul r => emit (shape 2 1) fun _ => [.bil r (s 0) (s 1)]
  | .matVec r m n w =>
    emit (shape n m && w.size == m*n) fun i =>
      (List.range n).map fun j => .lin r (w.getD (i*n+j) (Sig.ring r).zero) (s j)
  | .varMatVec r m n tr =>
    let k := if tr then m else n
    emit (shape (m*n+k) (if tr then n else m)) fun i =>
      (List.range k).map fun j =>
        .bil r (s (if tr then j*n+i else i*n+j)) (s (m*n+j))
  | .outer r m n =>
    emit (shape (m+n) (m*n)) fun i => [.bil r (s (i/n)) (s (m+i%n))]
  | .rankOneUpdate r d alpha =>
    emit (shape (d*d+2*d) (d*d)) fun i =>
      [.lin r alpha (s i), .bil r (s (d*d+i/d)) (s (d*d+d+i%d))]
  | .hadamard r k =>
    let n := src.size
    emit (e.tgts.length == n && k == n.log2 && n == 2^k) fun i =>
      let C := Sig.ring r
      (List.range n).map fun j => .lin r (if walshNegative k i j then C.neg C.one else C.one) (s j)
  | .mbpPerm r n gather =>
    emit (shape n gather.size && gather.all (· < n)) fun i =>
      [.lin r (Sig.ring r).one (s (gather.getD i 0))]
  | .lookup .. | .bvPrim .. | .bridgeEmbed .. | .squeezeChal .. | .memEffect .. | .gammaSec .. =>
    none

@[simp] theorem rows_add (r : Sig.Regime) (a b t : Nat) :
    rows (Sig := Sig) ⟨.add r, [a,b], [t]⟩ =
      some [(t,[.route r a,.route r b])] := by rfl

@[simp] theorem rows_scale (r : Sig.Regime) (c : Sig.Carrier r) (a t : Nat) :
    rows (Sig := Sig) ⟨.scale r c, [a], [t]⟩ = some [(t,[.lin r c a])] := by rfl

@[simp] theorem rows_mul (r : Sig.Regime) (a b t : Nat) :
    rows (Sig := Sig) ⟨.mul r, [a,b], [t]⟩ = some [(t,[.bil r a b])] := by rfl

private theorem emitRows_linear {ts : List Nat} {ok : Bool} {f : Nat → List (Monomial Sig)}
    {p : Nat × List (Monomial Sig)} (hp : p ∈ (emitRows ts ok f).getD [])
    {r : Sig.Regime} {a b : Nat} (h : ∀ i, Monomial.bil r a b ∉ f i) :
    Monomial.bil r a b ∉ p.2 := by
  unfold emitRows at hp
  split at hp
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact h q.2
  · contradiction

/-- Every scalar contribution of a zero-residual generator is affine. -/
theorem rows_linear (e : HEdge Sig) (h : e.op.isZeroResidual = true)
    (p : Nat × List (Monomial Sig)) (hp : p ∈ (rows e).getD [])
    (r : Sig.Regime) (a b : Nat) : Monomial.bil r a b ∉ p.2 := by
  rcases e with ⟨op,src,tgt⟩
  cases op <;> simp only [HOp.isZeroResidual, Bool.false_eq_true] at h
  all_goals try contradiction
  all_goals simp only [rows] at hp
  all_goals try contradiction
  all_goals apply emitRows_linear hp
  all_goals
    intro i hin
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hin
    first
    | contradiction
    | obtain ⟨_, _, hn⟩ := hin; contradiction
    | rcases hin with h₁ | h₂ <;> contradiction

end Aurora.Core.OpenHypergraph
end
