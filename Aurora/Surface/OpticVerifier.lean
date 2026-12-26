module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsrInterface
public import Aurora.Surface.OpticFanout
public import Aurora.Exec.CatgradOpticPullback
public import Aurora.Proof.ProvableCircuit
public import Aurora.Core.ExactBindings
public import Aurora.Core.Levitation.Embedding
public import Aurora.Surface.TermElab
public import Aurora.Target.CirctTimelineEmit
import all Init.Control.State
import all Init.Data.Array.Basic
import all Aurora.Exec.OpenHypergraphCsrInterface
import all Aurora.Exec.OpenHypergraphCsr
import all Aurora.Surface.OpticFanout
import all Aurora.Exec.CatgradPortRows
import all Aurora.Exec.CatgradGraph
import all Aurora.Exec.CatgradGate
import all Aurora.Exec.CatgradAssignment
import all Aurora.Exec.CatgradWavefrontSsa
import all Aurora.Exec.CatgradOpticPullback
import all Aurora.Proof.ProvableCircuit
import all Aurora.Proof.ProvableCircuit.Compiler
import all Aurora.Core.Syntax
import all Aurora.Core.Levitation.Embedding

/-! # From typed scalar terms to the shared CSR optic

Input order is Φ, live Δ slots, then one fresh pad per private commitment.
Output zero is the result, followed by commitment ports in execution order.
These ports are distinct from the private tape appended by reverse AD.
The projection models scalar values and cuts, not transcript serialization.
-/

public section
set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Surface.OpticVerifier

open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Exec.OpenHypergraph
open Aurora.Core.Levitation (phiVarToIdx deltaVarToIdx)

variable {S : AlgSig} {R : Type}

/-- Independent secret additive mask for one commit. The left summand
uses only the message and the right summand consumes the exact slot. -/
@[expose] def maskExpr (r : S.Regime) :
    Expr S [(.alg r,.hid)] [⟨.alg r,.linExact,.hid⟩] (.alg r) .hid :=
  .algBin .add (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) (by decide) .nil)
    (.phiVar (.here rfl) (.cons (by rfl) .nil))
    (.deltaVar (.here (by decide) rfl .nil))

@[expose] def maskWord (S : AlgSig) :
    Expr S [(.word 64,.hid)] [⟨.word 64,.linExact,.hid⟩] (.word 64) .hid :=
  .bvBin .add (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) (by decide) .nil)
    (.phiVar (.here rfl) (.cons (by rfl) .nil))
    (.deltaVar (.here (by decide) rfl .nil))

/-- Independent secret XOR mask for one 64-bit word commit, matching `evalSem`'s
`defaultBlindCommit` / `maskWords` XOR semantics instead of modular addition. -/
@[expose] def maskWordXor (S : AlgSig) :
    Expr S [(.word 64,.hid)] [⟨.word 64,.linExact,.hid⟩] (.word 64) .hid :=
  .bvBin .bitXor (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) (by decide) .nil)
    (.phiVar (.here rfl) (.cons (by rfl) .nil))
    (.deltaVar (.here (by decide) rfl .nil))

theorem maskWordXor_value (x pad : BitVec 64) :
    evalExpr (.cons (ty := .word 64) (sec := .hid) x .nil)
      (.cons (e := ⟨.word 64,.linExact,.hid⟩) pad .nil) (maskWordXor S) =
      x ^^^ pad :=
  Aurora.Prelude.BoundedXor.bvXor_eq_native x pad

theorem maskExpr_value (r : S.Regime) (x pad : S.Carrier r) :
    evalExpr (.cons (ty := .alg r) (sec := .hid) x .nil)
      (.cons (e := ⟨.alg r,.linExact,.hid⟩) pad .nil) (maskExpr (S := S) r) =
      (S.ring r).add x pad := rfl

/-- At *any* exact hidden slot, even in different subexpressions with
different result types, the two demands must sum to exactly one. -/
theorem optic_hid_commit_consumes_linExact_delta_pad
    {Φ L D₁ D₂ i a b t s u} (split : SplitCtx (Sig := S) D₁ D₂ L)
    (slot : L[i]? = some ⟨t,.linExact,.hid⟩)
    (x : Expr S Φ D₁ a s) (y : Expr S Φ D₂ b u) :
    x.deltaReads i + y.deltaReads i = 1 := by
  have h := split.reads (x.deltaReads_sound i) (y.deltaReads_sound i) _ slot
  generalize x.deltaReads i + y.deltaReads i = n at *
  match n with
  | 0 => cases h
  | 1 => rfl
  | _+2 => cases h

namespace Lowering

abbrev Build (R : Type) := StateT (DiffGraph R) Option

@[expose] def emit (op : DiffHgOp R) (args : Array Nat) : Build R Nat := do
  let g ← get
  let w := g.w.size
  set { g with
    w := g.w.push (), x := g.x.push op
    hs := ⟨g.hs.lengths.push args.size, ⟨g.hs.values.table ++ args, w+1⟩⟩
    ht := ⟨g.ht.lengths.push 1, ⟨g.ht.values.table.push w, w+1⟩⟩ }
  return w

@[expose] def binary (C : CommRingModel R) (op : AlgBinOp) (x y : Nat) : Build R Nat := do
  match op with
  | .add => emit .add #[x,y]
  | .mul => emit .mul #[x,y]
  | .sub => emit .add #[x, ← emit (.scale (C.neg C.one)) #[y]]

@[expose] def coefficient (a t : Ty S) (c : t.denote) : Build a.denote a.denote :=
  if h : t = a then pure (h ▸ c) else failure

@[expose] def expr {Φ : List (Ty S × SecrecyLabel)} (a : Ty S) (C : CommRingModel a.denote) (φ δ : List Nat) :
    {D : List (BindEntry S)} →
    {t : Ty S} → {s : SecrecyLabel} → Expr S Φ D t s → Build a.denote Nat
  | _, _, _, .litAlg r x _ => do emit (.const (← coefficient a (.alg r) x)) #[]
  | _, _, _, .litWord (w := w) x _ => do emit (.const (← coefficient a (.word w) x)) #[]
  | _, _, _, .phiVar v _ => liftM φ[phiVarToIdx v]?
  | _, _, _, .deltaVar v => liftM δ[deltaVarToIdx v]?
  | _, _, _, .weakenSec _ e | _, _, _, .readCommitted e => expr a C φ δ e
  | _, _, _, .algScale (r := r) c e => do
    emit (.scale (← coefficient a (.alg r) c)) #[← expr a C φ δ e]
  | _, _, _, .algNeg e => do emit (.scale (C.neg C.one)) #[← expr a C φ δ e]
  | _, _, _, .algBin op _ x y => do binary C op (← expr a C φ δ x) (← expr a C φ δ y)
  | _, _, _, .bvBin op _ x y => do
    let k ← match op with
      | .add => pure AlgBinOp.add
      | .sub => pure AlgBinOp.sub
      | .mul => pure AlgBinOp.mul
      | _ => failure
    binary C k (← expr a C φ δ x) (← expr a C φ δ y)
  | _, _, _, _ => failure
termination_by structural _ _ _ e => e

@[expose] def masked (a : Ty S) (C : CommRingModel a.denote) (msg : Nat) :
    Build a.denote Nat := do
  let g ← get
  let pad := g.w.size
  set { g with w := g.w.push (), s := ⟨g.s.table.push pad, pad+1⟩ }
  match a with
  | .alg r => expr a C [msg] [pad] (maskExpr (S := S) r)
  | .word 64 => expr a C [msg] [pad] (maskWord S)
  | _ => failure

@[expose] def term (a : Ty S) (C : CommRingModel a.denote) (φ δ : List Nat) :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} → {p q : Nat} →
    {t : Ty S} → {s : SecrecyLabel} → Term S Φ D p q t s → Build a.denote Nat
  | _, _, _, _, _, _, .ret _ e => expr a C φ δ e
  | _, _, _, _, _, _, .letNeed _ _ _ rhs k => do
    let w ← expr a C φ δ rhs
    term a C φ (w :: δ) k
  | _, _, _, _, _, _, .letPhi _ rhs k => do
    let w ← term a C φ δ rhs
    term a C (w :: φ) δ k
  | _, _, _, _, _, _, .shiftCommit (secA := sec) holder _ _ _ _ rhs k => do
    let w ← expr a C φ δ rhs
    let port ← if sec == .pub && holder == .localProver then pure w else masked a C w
    modify fun g => { g with t := ⟨g.t.table.push port, g.w.size⟩ }
    term a C φ (w :: δ) k
  | _, _, _, _, _, _, _ => failure
termination_by structural _ _ _ _ _ _ e => e

/-- Value-independent Kahn schedule check over `Unit`, guaranteeing total forward evaluation
on every input vector of length `g.s.table.size`. -/
@[expose] def hgScheduleReady (g : DiffGraph R) : Bool :=
  ((graphOrder g).bind fun order =>
    solveHg () (fun (e : HgEdge R) _ => List.replicate (hgOutputs e.1) ())
      g.w.size g.s.table.toList (List.replicate g.s.table.size ())
      ((hgEdges g).map fun e => (e, e.2)) order).isSome

/-- Allocate wire IDs for `D`, retaining de Bruijn positions of `.zero`-graded slots without
consuming an input wire. -/
@[expose] def allocDeltaPorts (a : Ty S) : List (BindEntry S) → Nat → Option (List Nat × Nat)
  | [], n => some ([], n)
  | d :: ds, n => do
    if d.grade != .zero then
      guard (d.ty == a && d.grade != .bot)
      let (rest, n') ← allocDeltaPorts a ds (n + 1)
      return (n :: rest, n')
    else
      let (rest, n') ← allocDeltaPorts a ds n
      return (n :: rest, n')

/-- Erased Δ slots retain their de Bruijn positions but occupy no input port.
A typed variable cannot select one. -/
@[expose] def lower (a : Ty S) (Φ : List (Ty S × SecrecyLabel)) (D : List (BindEntry S))
    (compile : List Nat → List Nat → Build a.denote Nat) : Option (DiffGraph a.denote) := do
  guard (Φ.all fun e => e.1 == a)
  let (δIds, n) ← allocDeltaPorts a D Φ.length
  let (w, g) ← (compile (List.range Φ.length) δIds).run (packHg n (List.range n) [] [])
  let m := g.w.size
  let h ← explicitCopies { g with
    s := ⟨g.s.table, m⟩, t := ⟨#[w] ++ g.t.table, m⟩
    hs := ⟨g.hs.lengths, ⟨g.hs.values.table, m⟩⟩
    ht := ⟨g.ht.lengths, ⟨g.ht.values.table, m⟩⟩ }
  guard (hgScheduleReady h)
  return h

end Lowering
open Lowering

variable {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)} {s : SecrecyLabel} {p q : Nat}

@[expose] def lowerExpr (r : S.Regime) (e : Expr S Φ D (.alg r) s) : Option (DiffGraph (S.Carrier r)) :=
  lower (.alg r) Φ D fun φ δ => expr (.alg r) (S.ring r) φ δ e

@[expose] def lowerTerm (r : S.Regime) (t : Term S Φ D p q (.alg r) s) : Option (DiffGraph (S.Carrier r)) :=
  lower (.alg r) Φ D fun φ δ => term (.alg r) (S.ring r) φ δ t

@[expose] def lowerWord (t : Term S Φ D p q (.word 64) s) : Option (DiffGraph (BitVec 64)) :=
  lower (.word 64) Φ D fun φ δ => term (.word 64) Aurora.Target.Circt.bv64RingModel φ δ t

@[expose] def lowerSurfTerm (r : StdRegime) (φ : Core.PhiScope) (t : Core.SurfTerm) :
    Option (DiffGraph (stdAlgSig.Carrier r)) := do
  let e ← (Core.elabSurfTerm φ t).toOption
  guard (e.ty.toCore == .alg r)
  lower (S := stdAlgSig) (.alg r) (Core.phiCtxOf φ) [] fun xs ys =>
    term (S := stdAlgSig) (.alg r) (stdAlgSig.ring r) xs ys e.term

/-- Surface names refer directly to the shared checked Kahn evaluator and compiler. -/
abbrev evalCsrDag (C : CommRingModel R) := evalHg C
abbrev jvpCsrDag (C : CommRingModel R) := jvpHg C
abbrev toCompiledOptic (C : CommRingModel R) := compileOptic C

/-- In particular an affine term needs neither extra wires nor a tape. -/
theorem toCompiledOptic_linear_zero_residuals (C : CommRingModel R) (g : DiffGraph R)
    (opt : CompiledOptic Unit R) (linear : ∀ op ∈ g.x.toList, op ≠ .mul)
    (compiled : toCompiledOptic C g = some opt) :
    opt.residualCount = 0 :=
  optic_linear_zero_residuals C g opt linear compiled

theorem toCompiledOptic_linear_forward (C : CommRingModel R) (g : DiffGraph R)
    (opt : CompiledOptic Unit R) (linear : ∀ op ∈ g.x.toList, op ≠ .mul)
    (compiled : toCompiledOptic C g = some opt) : opt.fwd = g := by
  rw [(compileOptic_spec C g opt compiled).1]
  simp only [opticLegs, forwardGraph, residualSources_linear g linear, List.isEmpty_nil, ↓reduceIte]

/-- The reverse boundary consumes the actual suffix emitted by the forward leg.
Both legs run as ordinary CSR graphs over the same commutative ring. -/
theorem toCompiledOptic_vjp_duality (C : CommRingModel R) (g : DiffGraph R)
    (opt : CompiledOptic Unit R) (x dx q fwd dy grad : Array R)
    (compiled : toCompiledOptic C g = some opt)
    (forward : evalCsrDag C opt.fwd x = some fwd)
    (tangent : jvpCsrDag C g x dx = some dy)
    (hq : q.size = dy.size) (hdx : dx.size = x.size)
    (backward : evalCsrDag C opt.rev
      (fwd.extract (fwd.size - opt.residualCount) fwd.size ++ q) = some grad) :
    grad.size = dx.size ∧ hgDot C q.toList dy.toList = hgDot C grad.toList dx.toList := by
  obtain ⟨size, pair⟩ := optic_vjp_duality C g opt x dx q fwd dy grad
    compiled forward tangent hq hdx backward
  exact ⟨size, by rw [hgDot_eq_foldl C q dy hq, hgDot_eq_foldl C grad dx size, pair]⟩

/-- Elaborate and compile in one pass through the surface type checker. -/
@[expose] def compileSurfOptic (r : StdRegime) (φ : Core.PhiScope) (t : Core.SurfTerm) :
    Option (CompiledOptic Unit (stdAlgSig.Carrier r)) :=
  (lowerSurfTerm r φ t).bind (toCompiledOptic (stdAlgSig.ring r))

/-! ## Transfer across a hidden cut

The ordinary forward evaluator is private to the prover. To transfer its
residual suffix, require one further exact hidden input per saved source.
The receiver holds the matching pads. Distinct slots enforce single use
within this transfer. The caller supplies fresh randomness on each run.
-/

@[expose] def padContext (a : Ty S) : Nat → List (BindEntry S)
  | 0 => []
  | n+1 => ⟨a,.linExact,.hid⟩ :: padContext a n

@[expose] def padValues (a : Ty S) : (n : Nat) → DeltaEnv (padContext a n) → List a.denote
  | 0, .nil => []
  | n+1, .cons pad ps => pad :: padValues a n ps

theorem padValues_length (a : Ty S) (n : Nat) (pads : DeltaEnv (padContext a n)) :
    (padValues a n pads).length = n := by
  induction n with
  | zero => cases pads; rfl
  | succ n ih =>
    cases pads with
    | cons pad ps => exact congrArg Nat.succ (ih ps)

/-- A supplied exact slot cannot feed a second masking operation, at any
depth in the residual vector. -/
theorem padContext_no_reuse (a : Ty S) {n i : Nat} (hi : i < n)
    {L D₁ D₂ b t u} (split : SplitCtx D₁ D₂ (padContext a n))
    (x : Expr S L D₁ b t) (y : Expr S L D₂ a u) (used : x.deltaReads i = 1) :
    y.deltaReads i = 0 := by
  have slot (m j : Nat) (h : j < m) :
      (padContext a m)[j]? = some ⟨a,.linExact,.hid⟩ := by
    induction m generalizing j with
    | zero => cases h
    | succ m ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ h)
  have once := optic_hid_commit_consumes_linExact_delta_pad split (slot n i hi) x y
  rw [used] at once
  exact Nat.add_left_cancel (show 1 + y.deltaReads i = 1 + 0 from once)

theorem mask_open (C : CommRingModel R) (xs ps : List R) (h : xs.length = ps.length) :
    List.zipWith C.ringSub (List.zipWith C.add xs ps) ps = xs := by
  induction xs generalizing ps with
  | nil => cases ps <;> rfl
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [List.zipWith_cons_cons, CommRingModel.ringSub, C.add_assoc,
        C.add_right_neg, C.add_zero, ih ps (Nat.succ.inj h)]

/-- Different pad environments cannot collapse to the same vector. -/
theorem padValues_injective (a : Ty S) (n : Nat) (p q : DeltaEnv (padContext a n))
    (h : padValues a n p = padValues a n q) : p = q := by
  induction n with
  | zero => cases p; cases q; rfl
  | succ n ih =>
    cases p with
    | cons x xs =>
      cases q with
      | cons y ys =>
        obtain ⟨head, tail⟩ := List.cons.inj h
        exact congr (congrArg (DeltaEnv.cons (e := ⟨a,.linExact,.hid⟩)) head) (ih xs ys tail)

/-- Opening the transmitted tape gives the original array in CSR order. -/
theorem open_exact_tape (a : Ty S) (C : CommRingModel a.denote) (n : Nat)
    (pads : DeltaEnv (padContext a n)) (tape : Array a.denote) (size : tape.size = n) :
    let ps := padValues a n pads
    (List.zipWith C.ringSub (List.zipWith C.add tape.toList ps).toArray.toList ps).toArray = tape := by
  dsimp only
  rw [List.toList_toArray, mask_open C _ _ (by rw [Array.length_toList, padValues_length, size]),
    Array.toArray_toList]

/-- Return the ordinary result ports and only the *masked* tape. -/
@[expose] def maskedForward (a : Ty S) (C : CommRingModel a.denote)
    (opt : CompiledOptic Unit a.denote) (x : Array a.denote)
    (n : Nat) (pads : DeltaEnv (padContext a n)) :
    Option (Array a.denote × Array a.denote) :=
  (evalCsrDag C opt.fwd x).bind fun ys =>
    let cut := ys.size - opt.residualCount
    let tape := ys.extract cut ys.size
    if n = opt.residualCount ∧ tape.size = n then
      some (ys.extract 0 cut, (List.zipWith C.add tape.toList (padValues a n pads)).toArray)
    else none

@[expose] def maskedReverse (a : Ty S) (C : CommRingModel a.denote)
    (opt : CompiledOptic Unit a.denote) (sealed q : Array a.denote)
    (n : Nat) (pads : DeltaEnv (padContext a n)) : Option (Array a.denote) :=
  if n = opt.residualCount ∧ sealed.size = n then
    evalCsrDag C opt.rev ((List.zipWith C.ringSub sealed.toList (padValues a n pads)).toArray ++ q)
  else none

theorem masked_vjp_duality (a : Ty S) (C : CommRingModel a.denote) (g : DiffGraph a.denote)
    (opt : CompiledOptic Unit a.denote) (x dx q y sealed dy grad : Array a.denote)
    (n : Nat) (pads : DeltaEnv (padContext a n))
    (compiled : toCompiledOptic C g = some opt)
    (forward : maskedForward a C opt x n pads = some (y,sealed))
    (tangent : jvpCsrDag C g x dx = some dy)
    (hq : q.size = dy.size) (hdx : dx.size = x.size)
    (backward : maskedReverse a C opt sealed q n pads = some grad) :
    grad.size = dx.size ∧ hgDot C q.toList dy.toList = hgDot C grad.toList dx.toList := by
  obtain ⟨ys, hy, out⟩ := Option.bind_eq_some_iff.mp forward
  dsimp only at out
  split at out
  · rename_i ok
    cases out
    unfold maskedReverse at backward
    split at backward
    · rw [open_exact_tape a C n pads _ ok.2] at backward
      exact toCompiledOptic_vjp_duality C g opt x dx q ys dy grad compiled hy tangent hq hdx backward
    · contradiction
  · contradiction

/-- Any successful surface compilation yields a monogamous graph and
a pairing law for arbitrary executions of its two legs. -/
theorem compileSurfOptic_sound (r : StdRegime) (φ : Core.PhiScope) (t : Core.SurfTerm)
    (opt : CompiledOptic Unit (stdAlgSig.Carrier r))
    (ok : compileSurfOptic r φ t = some opt) :
    ∃ g, lowerSurfTerm r φ t = some g ∧ monogamousHypergraphOk g = true ∧
    let C := stdAlgSig.ring r
    ∀ x dx q fwd dy grad,
      evalCsrDag C opt.fwd x = some fwd → jvpCsrDag C g x dx = some dy →
      Array.size q = dy.size → dx.size = x.size →
      evalCsrDag C opt.rev (fwd.extract (fwd.size - opt.residualCount) fwd.size ++ q) = some grad →
      grad.size = dx.size ∧ hgDot C q.toList dy.toList = hgDot C grad.toList dx.toList := by
  obtain ⟨g, lowerOk, compiled⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨g, lowerOk, ?_, fun x dx q fwd dy grad =>
    toCompiledOptic_vjp_duality _ g opt x dx q fwd dy grad compiled⟩
  have order := compiled
  unfold toCompiledOptic compileOptic at order
  split at order
  · rename_i ho
    have hg := (Bool.and_eq_true_iff.mp ho).1
    unfold graphOrder at hg
    split at hg
    · rename_i hw
      exact (Bool.and_eq_true_iff.mp hw).1
    · contradiction
  · contradiction

/-- The concrete split used for the mask spends its entire pad demand
on the right. A second reader in the left summand is impossible. -/
theorem maskExpr_exact (r : S.Regime) :
    (maskExpr (S := S) r).deltaReads 0 = 1 := by
  let msg : Expr S [(.alg r,.hid)] [⟨.alg r,.zero,.hid⟩] (.alg r) .hid :=
    .phiVar (.here rfl) (.cons rfl .nil)
  let pad : Expr S [(.alg r,.hid)] [⟨.alg r,.linExact,.hid⟩] (.alg r) .hid :=
    .deltaVar (.here (by decide) rfl .nil)
  exact optic_hid_commit_consumes_linExact_delta_pad
    (L := [⟨.alg r,.linExact,.hid⟩]) (i := 0)
    (.cons (by decide) (by decide) .nil) rfl msg pad

/-! ## Forward Semantic Agreement: `evalExpr` / `evalSem` ↔ `evalCsrDag` -/

/-- Project a runtime value (unwrapping any `.downPos` commitment wrappers) into scalar sort `a`. -/
@[expose] def projScalar (a : Ty S) : (t : Ty S) → t.denote → Option a.denote
  | .downPos b, cell =>
    if h : Ty.downPos b = a then some (h ▸ cell) else projScalar a b cell.val
  | .unit, v => if h : Ty.unit = a then some (h ▸ v) else none
  | .bool, v => if h : Ty.bool = a then some (h ▸ v) else none
  | .word w, v => if h : Ty.word w = a then some (h ▸ v) else none
  | .addr, v => if h : Ty.addr = a then some (h ▸ v) else none
  | .cap, v => if h : Ty.cap = a then some (h ▸ v) else none
  | .alg r, v => if h : Ty.alg r = a then some (h ▸ v) else none
  | .prod t1 t2, v => if h : Ty.prod t1 t2 = a then some (h ▸ v) else none
  | .sum t1 t2, v => if h : Ty.sum t1 t2 = a then some (h ▸ v) else none
  | .upNeg r, v => if h : Ty.upNeg r = a then some (h ▸ v) else none
  | .sharedNeed b, v => if h : Ty.sharedNeed b = a then some (h ▸ v) else none
  | .coCut t1 t2, v => if h : Ty.coCut t1 t2 = a then some (h ▸ v) else none

theorem projScalar_self (a : Ty S) (val : a.denote) :
    projScalar a a val = some val := by
  cases a <;> simp only [projScalar, ↓reduceDIte]

theorem projScalar_downPos {a b : Ty S} (hNe : Ty.downPos b ≠ a)
    (cell : CommittedCell b.denote) :
    projScalar a (.downPos b) cell = projScalar a b cell.val := by
  simp only [projScalar, dite_eq_right hNe]

theorem entryDenote_nonzero_eq {entry : BindEntry S}
    (h : ¬ ((entry.grade == .zero) = true)) :
    EntryDenote entry = entry.ty.denote := by
  unfold EntryDenote
  rw [Bool.eq_false_iff.mpr h]
  rfl

/-- Extract the underlying typed value of a non-`.zero`-graded `DeltaEnv` slot. -/
@[expose] def extractEntryVal {entry : BindEntry S}
    (h : ¬ ((entry.grade == .zero) = true)) (x : EntryDenote entry) : entry.ty.denote :=
  cast (entryDenote_nonzero_eq h) x

private theorem extractEntryVal_mkEntryVal {ty : Ty S} {g : FIPGrade} {sec : SecrecyLabel}
    (h : ¬ ((g == .zero) = true)) (v : ty.denote) :
    extractEntryVal (entry := ⟨ty, g, sec⟩) h (mkEntryVal (ty := ty) (sec := sec) g v) = v := by
  unfold extractEntryVal mkEntryVal
  rw [dite_eq_right h]
  exact cast_cast _ _ v

private theorem extractEntryVal_split_left {ty : Ty S} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (h1 : ¬ ((g₁ == .zero) = true)) (h : ¬ ((g == .zero) = true))
    (v : EntryDenote (Sig := S) ⟨ty, g, sec⟩) :
    extractEntryVal (entry := ⟨ty, g₁, sec⟩) h1 (splitEntryVal hNb hSub v).1 =
      extractEntryVal (entry := ⟨ty, g, sec⟩) h v := by
  unfold extractEntryVal splitEntryVal
  dsimp only
  rw [dite_eq_right h1]
  exact cast_cast _ _ v

private theorem extractEntryVal_split_right {ty : Ty S} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (h2 : ¬ ((g₂ == .zero) = true)) (h : ¬ ((g == .zero) = true))
    (v : EntryDenote (Sig := S) ⟨ty, g, sec⟩) :
    extractEntryVal (entry := ⟨ty, g₂, sec⟩) h2 (splitEntryVal hNb hSub v).2 =
      extractEntryVal (entry := ⟨ty, g, sec⟩) h v := by
  unfold extractEntryVal splitEntryVal
  dsimp only
  rw [dite_eq_right h2]
  exact cast_cast _ _ v

private theorem extractEntryVal_lookupDelta_here
    {ty : Ty S} {g : FIPGrade} {sec sOut : SecrecyLabel} {rest : List (BindEntry S)}
    (hLin : FIPGrade.SubFIP .lin g) (hSec : sec.le sOut = true) (u : UnusedCtx rest)
    (h : ¬ ((g == .zero) = true))
    (x : EntryDenote (Sig := S) ⟨ty, g, sec⟩) (env : DeltaEnv rest) :
    lookupDelta (.cons x env) (.here hLin hSec u) =
      extractEntryVal (entry := ⟨ty, g, sec⟩) h x :=
  rfl

/-- Extract `Φ` values in declaration order for `evalCsrDag`. -/
@[expose] def encodePhiInputs (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → List a.denote
  | _, .nil => []
  | _, .cons (ty := ty) x rest => (projScalar a ty x).getD default :: encodePhiInputs a default rest

/-- Extract live (`grade != .zero`) `Δ` values in declaration order for `evalCsrDag`. -/
@[expose] def encodeDeltaInputs (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → DeltaEnv D → List a.denote
  | [], .nil => []
  | entry :: _, .cons x rest =>
    if h : (entry.grade == .zero) = true then
      encodeDeltaInputs a default rest
    else
      (projScalar a entry.ty (extractEntryVal h x)).getD default ::
        encodeDeltaInputs a default rest

/-- Encode `(Φ, live Δ, pads)` into the flat input `Array a.denote` consumed by `evalCsrDag`. -/
@[expose] def encodeOpticInputs (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (pads : List a.denote) : Array a.denote :=
  (encodePhiInputs a default φ ++ encodeDeltaInputs a default δ ++ pads).toArray

/-- Exact number of fresh additive masking pads consumed by commitments in `t`. -/
@[expose] def termPadCount :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {p q : Nat} → {t : Ty S} → {s : SecrecyLabel} → Term S Φ D p q t s → Nat
  | _, _, _, _, _, _, .ret _ _ => 0
  | _, _, _, _, _, _, .letNeed _ _ _ _ k => termPadCount k
  | _, _, _, _, _, _, .letPhi _ rhs k => termPadCount rhs + termPadCount k
  | _, _, _, _, _, _, .shiftCommit (secA := sec) holder _ _ _ _ _ k =>
    (if sec == .pub && holder == .localProver then 0 else 1) + termPadCount k
  | _, _, _, _, _, _, _ => 0
termination_by structural _ _ _ _ _ _ t => t

/-- Exact commitment output values emitted in execution order after output port `0`:
unmasked `msg` for public `localProver` commitments, and `C.add msg pad` for hidden/non-local commitments. -/
@[expose] def evalCommitPorts (a : Ty S) (C : CommRingModel a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {p q : Nat} → {t : Ty S} → {s : SecrecyLabel} →
    PhiEnv Φ → DeltaEnv D → MachineState → List a.denote → Term S Φ D p q t s → List a.denote
  | _, _, _, _, _, _, _, _, _, _, .ret _ _ => []
  | _, _, _, _, _, _, φ, δ, st, pads, .letNeed (a := aT) (secA := secA) g _ sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    evalCommitPorts a C φ (.cons (mkEntryVal (ty := aT) (sec := secA) g v) δ₂) st pads k
  | _, _, _, _, _, _, φ, δ, st, pads, .letPhi (a := aT) sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let n₁ := termPadCount rhs
    let c₁ := evalCommitPorts a C φ δ₁ st (pads.take n₁) rhs
    match (evalSem φ δ₁ st rhs).1 with
    | .ok v stMid =>
      c₁ ++ evalCommitPorts a C (PhiEnv.cons (ty := aT) (sec := .pub) v φ) δ₂ stMid (pads.drop n₁) k
    | .trapped _ _ => c₁
  | _, _, _, _, _, _, φ, δ, st, pads,
      .shiftCommit (a := aT) (secA := secA) (pIn := pIn) holder tagWord g _ sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    let msg := (projScalar a aT v).getD C.zero
    let cell : CommittedCell aT.denote := { val := v, phase := pIn + st.phaseOffset }
    let absorbed :=
      if secA == .pub && holder == .localProver then
        tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: aT.encodeWords v
      else
        st.blindCommit tagWord (pIn + st.phaseOffset) holder (aT.encodeWords v) (st.padTape st.blindNonce)
    let st' :=
      if secA == .pub && holder == .localProver then
        { st with transcript := st.transcript ++ absorbed }
      else
        { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
    if secA == .pub && holder == .localProver then
      msg :: evalCommitPorts a C φ (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) g cell) δ₂) st' pads k
    else
      let padVal := pads.headD C.zero
      C.add msg padVal ::
        evalCommitPorts a C φ (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) g cell) δ₂) st' pads.tail k
  | _, _, _, _, _, _, _, _, _, _, _ => []
termination_by structural _ _ _ _ _ _ _ _ _ _ t => t

/-- Binary ring operation over any `CommRingModel R`. -/
@[expose] def evalRingBin (C : CommRingModel R) (op : AlgBinOp) (vx vy : R) : R :=
  match op with
  | .add => C.add vx vy
  | .mul => C.mul vx vy
  | .sub => C.add vx (C.neg vy)

private theorem bv64_sub_eq_ring (x y : BitVec 64) :
    evalBvBin .sub x y =
      Aurora.Target.Circt.bv64RingModel.add x (Aurora.Target.Circt.bv64RingModel.neg y) := by
  change x - y = x + (-y)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  omega

private inductive SupportedTarget (S : AlgSig) : (a : Ty S) → CommRingModel a.denote → Prop where
  | alg (r : S.Regime) : SupportedTarget S (.alg r) (S.ring r)
  | word64 : SupportedTarget S (.word 64) Aurora.Target.Circt.bv64RingModel

private theorem supportedTarget_not_downPos {a : Ty S} {C : CommRingModel a.denote}
    (hT : SupportedTarget S a C) (b : Ty S) : Ty.downPos b ≠ a := by
  cases hT <;> intro h <;> cases h

private theorem supportedTarget_alg_scale {a : Ty S} {C : CommRingModel a.denote}
    (hT : SupportedTarget S a C) {r : S.Regime} (hEq : Ty.alg r = a)
    (c x : S.Carrier r) {vx : a.denote}
    (hx : projScalar a (.alg r) x = some vx) :
    projScalar a (.alg r) ((S.ring r).mul c x) = some (C.mul (hEq ▸ c) vx) := by
  cases hT with
  | word64 => cases hEq
  | alg r₀ =>
    obtain rfl : r = r₀ := Ty.alg.inj hEq
    have hProj1 : projScalar (Ty.alg r) (Ty.alg r) x = some x := projScalar_self (Ty.alg r) x
    rw [hProj1] at hx
    obtain rfl : x = vx := Option.some.inj hx
    exact projScalar_self (Ty.alg r) ((S.ring r).mul c x)

private theorem supportedTarget_alg_neg {a : Ty S} {C : CommRingModel a.denote}
    (hT : SupportedTarget S a C) {r : S.Regime} (x : S.Carrier r) {vx : a.denote}
    (hx : projScalar a (.alg r) x = some vx) :
    projScalar a (.alg r) ((S.ring r).neg x) = some (C.neg vx) := by
  cases hT with
  | word64 =>
    simp only [projScalar, reduceCtorEq, ↓reduceDIte] at hx
  | alg r₀ =>
    by_cases hEq : r = r₀
    · subst hEq
      have hProj1 : projScalar (Ty.alg r) (Ty.alg r) x = some x := projScalar_self (Ty.alg r) x
      rw [hProj1] at hx
      obtain rfl : x = vx := Option.some.inj hx
      exact projScalar_self (Ty.alg r) ((S.ring r).neg x)
    · have hNe : Ty.alg r ≠ Ty.alg r₀ := fun h => hEq (Ty.alg.inj h)
      simp only [projScalar, dite_eq_right hNe] at hx
      cases hx

private theorem supportedTarget_alg_bin {a : Ty S} {C : CommRingModel a.denote}
    (hT : SupportedTarget S a C) {r : S.Regime} (op : AlgBinOp) (x y : S.Carrier r)
    {vx vy : a.denote}
    (hx : projScalar a (.alg r) x = some vx) (hy : projScalar a (.alg r) y = some vy) :
    projScalar a (.alg r) (evalAlgBin r op x y) = some (evalRingBin C op vx vy) := by
  cases hT with
  | word64 =>
    simp only [projScalar, reduceCtorEq, ↓reduceDIte] at hx
  | alg r₀ =>
    by_cases hEq : r = r₀
    · subst hEq
      rw [projScalar_self (Ty.alg r) x] at hx
      rw [projScalar_self (Ty.alg r) y] at hy
      obtain rfl : x = vx := Option.some.inj hx
      obtain rfl : y = vy := Option.some.inj hy
      rw [projScalar_self (Ty.alg r) (evalAlgBin r op x y)]
      cases op <;> rfl
    · have hNe : Ty.alg r ≠ Ty.alg r₀ := fun h => hEq (Ty.alg.inj h)
      simp only [projScalar, dite_eq_right hNe] at hx
      cases hx

private theorem supportedTarget_bv_bin {a : Ty S} {C : CommRingModel a.denote}
    (hT : SupportedTarget S a C) {bw : Nat} (op : BvBinOp) (k : AlgBinOp)
    (hk : (op = .add ∧ k = .add) ∨ (op = .sub ∧ k = .sub) ∨ (op = .mul ∧ k = .mul))
    (x y : BitVec bw) {vx vy : a.denote}
    (hx : projScalar a (.word bw) x = some vx) (hy : projScalar a (.word bw) y = some vy) :
    projScalar a (.word bw) (evalBvBin op x y) = some (evalRingBin C k vx vy) := by
  cases hT with
  | alg _ =>
    simp only [projScalar, reduceCtorEq, ↓reduceDIte] at hx
  | word64 =>
    by_cases hEq : bw = 64
    · subst hEq
      rw [projScalar_self (Ty.word 64) x] at hx
      rw [projScalar_self (Ty.word 64) y] at hy
      obtain rfl : x = vx := Option.some.inj hx
      obtain rfl : y = vy := Option.some.inj hy
      rw [projScalar_self (Ty.word 64) (evalBvBin op x y)]
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact congrArg some (bv64_sub_eq_ring x y)
      · rfl
    · have hNe : Ty.word (Sig := S) bw ≠ Ty.word 64 := fun h => hEq (Ty.word.inj h)
      simp only [projScalar, dite_eq_right hNe] at hx
      cases hx

private structure BuildInv (C : CommRingModel R) (g : DiffGraph R) (vals : Array R) : Prop where
  wSize    : g.w.size = vals.size
  lenS     : g.hs.lengths.size = g.x.size
  lenT     : g.ht.lengths.size = g.x.size
  sumS     : g.hs.lengths.toList.sum = g.hs.values.table.size
  sumT     : g.ht.lengths.toList.sum = g.ht.values.table.size
  sBounds  : ∀ i ∈ g.s.table.toList, i < vals.size
  tBounds  : ∀ i ∈ g.t.table.toList, i < vals.size
  hsBounds : ∀ i ∈ g.hs.values.table.toList, i < vals.size
  htBounds : ∀ i ∈ g.ht.values.table.toList, i < vals.size
  edgesOk  : ∀ e ∈ hgEdges g,
               e.2.2.map (fun w => vals.getD w C.zero) =
                 gate C e.1 (e.2.1.map (fun w => vals.getD w C.zero))

private def PhiMatches (a : Ty S) (C : CommRingModel a.denote) (vals : Array a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → List Nat → Prop
  | _, .nil, [] => True
  | _, .cons (ty := ty) x rest, w :: ws =>
    w < vals.size ∧ projScalar a ty x = some (vals.getD w C.zero) ∧
      PhiMatches a C vals rest ws
  | _, _, _ => False

private def DeltaMatches (a : Ty S) (C : CommRingModel a.denote) (vals : Array a.denote) :
    {D : List (BindEntry S)} → DeltaEnv D → List Nat → Prop
  | [], .nil, [] => True
  | entry :: _, .cons x rest, w :: ws =>
    (if h : (entry.grade == .zero) = true then
       True
     else
       w < vals.size ∧
       projScalar a entry.ty (extractEntryVal h x) = some (vals.getD w C.zero)) ∧
    DeltaMatches a C vals rest ws
  | _, _, _ => False

private theorem optic_inv_witness :
    SupportedTarget stdAlgSig (.word 64) Aurora.Target.Circt.bv64RingModel ∧
    BuildInv (R := BitVec 64) Aurora.Target.Circt.bv64RingModel (packHg 0 [] [] []) #[] ∧
    PhiMatches (S := stdAlgSig) (.word 64) Aurora.Target.Circt.bv64RingModel #[] .nil [] ∧
    DeltaMatches (S := stdAlgSig) (.word 64) Aurora.Target.Circt.bv64RingModel #[] .nil [] :=
  ⟨.word64,
   { wSize := rfl
     lenS := rfl
     lenT := rfl
     sumS := rfl
     sumT := rfl
     sBounds := fun _ h => by simp [packHg] at h
     tBounds := fun _ h => by simp [packHg] at h
     hsBounds := fun _ h => by simp [packHg, packRows] at h
     htBounds := fun _ h => by simp [packHg, packRows] at h
     edgesOk := fun _ h => by rw [hgEdges_pack] at h; nomatch h },
   trivial,
   trivial⟩

private theorem build_bind_some {α β : Type} {m : Lowering.Build R α}
    {f : α → Lowering.Build R β} {g g' : DiffGraph R} {b : β}
    (h : (m >>= f).run g = some (b, g')) :
    ∃ (x : α) (g₁ : DiffGraph R), m.run g = some (x, g₁) ∧ (f x).run g₁ = some (b, g') := by
  simp only [StateT.run, bind, StateT.bind] at h
  obtain ⟨⟨x, g₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x, g₁, h1, h2⟩

private theorem build_pure_some {α : Type} {x y : α} {g g' : DiffGraph R}
    (h : (pure x : Lowering.Build R α).run g = some (y, g')) : x = y ∧ g = g' := by
  simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h

private theorem build_lift_some {α : Type} {o : Option α} {y : α} {g g' : DiffGraph R}
    (h : (liftM o : Lowering.Build R α).run g = some (y, g')) : o = some y ∧ g = g' := by
  simp only [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h
  obtain ⟨x, hx, hEq⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hEq
  exact ⟨hEq.1 ▸ hx, hEq.2⟩

private theorem build_fail_none {α : Type} {g g' : DiffGraph R} {y : α}
    (h : (failure : Lowering.Build R α).run g = some (y, g')) : False :=
  nomatch h

private theorem build_get_some {g x g' : DiffGraph R}
    (h : (get : Lowering.Build R (DiffGraph R)).run g = some (x, g')) : g = x ∧ g = g' := by
  simp only [StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure,
    Option.some.injEq, Prod.mk.injEq] at h
  exact h

private theorem build_set_some {s g g' : DiffGraph R} {u : Unit}
    (h : (set s : Lowering.Build R Unit).run g = some (u, g')) : g' = s := by
  simp only [StateT.run, set, StateT.set, pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem build_modify_some {f : DiffGraph R → DiffGraph R} {g g' : DiffGraph R} {u : Unit}
    (h : (modify f : Lowering.Build R Unit).run g = some (u, g')) : g' = f g := by
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem ring_mul_neg_one (C : CommRingModel R) (v : R) :
    C.mul (C.neg C.one) v = C.neg v := by
  have hSum : C.add v (C.mul (C.neg C.one) v) = C.zero := by
    calc C.add v (C.mul (C.neg C.one) v)
        = C.add (C.mul C.one v) (C.mul (C.neg C.one) v) := by rw [C.one_mul]
      _ = C.mul (C.add C.one (C.neg C.one)) v := (C.right_distrib C.one (C.neg C.one) v).symm
      _ = C.mul C.zero v := by rw [C.add_right_neg]
      _ = C.zero := C.zero_mul v
  calc C.mul (C.neg C.one) v
      = C.add C.zero (C.mul (C.neg C.one) v) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg v) v) (C.mul (C.neg C.one) v) := by rw [C.add_left_neg]
    _ = C.add (C.neg v) (C.add v (C.mul (C.neg C.one) v)) := C.add_assoc _ _ _
    _ = C.add (C.neg v) C.zero := by rw [hSum]
    _ = C.neg v := C.add_zero _

private theorem vals_push_getD_lt (vals : Array R) (y z : R) {i : Nat} (hi : i < vals.size) :
    (vals.push y).getD i z = vals.getD i z := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)]

private theorem vals_push_getD_self (vals : Array R) (y z : R) :
    (vals.push y).getD vals.size z = y := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]
  rfl

private theorem splitPorts_append_single :
    (ks vs extra : List Nat) → ks.sum = vs.length →
    splitPorts (ks ++ [extra.length]) (vs ++ extra) = splitPorts ks vs ++ [extra]
  | [], [], extra, _ => by
    simp only [List.nil_append, splitPorts, List.take_length]
  | [], _ :: _, _, h => by cases h
  | k :: ks, vs, extra, h => by
    dsimp only [List.sum_cons] at h
    have hLe : k ≤ vs.length := by omega
    have hDrop : ks.sum = (vs.drop k).length := by rw [List.length_drop]; omega
    dsimp only [List.cons_append, splitPorts]
    rw [List.take_append_of_le_length hLe, List.drop_append_of_le_length hLe,
      splitPorts_append_single ks (vs.drop k) extra hDrop]

private theorem zip3_append_single {α : Type} :
    (xs : List α) → (as bs : List (List Nat)) → (x : α) → (a b : List Nat) →
    xs.length = as.length → as.length = bs.length →
    (xs ++ [x]).zip ((as ++ [a]).zip (bs ++ [b])) = xs.zip (as.zip bs) ++ [(x, a, b)]
  | [], [], [], _, _, _, _, _ => rfl
  | _ :: xs, _ :: as, _ :: bs, x, a, b, h1, h2 => by
    dsimp only [List.cons_append, List.zip_cons_cons]
    rw [zip3_append_single xs as bs x a b (Nat.succ.inj h1) (Nat.succ.inj h2)]
  | [], _ :: _, _, _, _, _, h1, _ => by cases h1
  | _ :: _, [], _, _, _, _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, _, _, h2 => by cases h2

private theorem phiMatches_mono {a : Ty S} {C : CommRingModel a.denote}
    {vals vals' : Array a.denote} (hLe : vals.size ≤ vals'.size)
    (hAg : ∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) :
    {Φ : List (Ty S × SecrecyLabel)} → {φ : PhiEnv Φ} → {φIds : List Nat} →
    PhiMatches a C vals φ φIds → PhiMatches a C vals' φ φIds
  | _, .nil, [], _ => trivial
  | _, .nil, _ :: _, h => h
  | _, .cons _ _, [], h => h
  | _, .cons _ _, _ :: _, hM => by
    rcases hM with ⟨hw, hEq, hRest⟩
    exact ⟨Nat.lt_of_lt_of_le hw hLe, hEq.trans (congrArg some (hAg _ hw).symm),
      phiMatches_mono hLe hAg hRest⟩

private theorem deltaMatches_mono {a : Ty S} {C : CommRingModel a.denote}
    {vals vals' : Array a.denote} (hLe : vals.size ≤ vals'.size)
    (hAg : ∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) :
    {D : List (BindEntry S)} → {δ : DeltaEnv D} → {δIds : List Nat} →
    DeltaMatches a C vals δ δIds → DeltaMatches a C vals' δ δIds
  | [], .nil, [], _ => trivial
  | [], .nil, _ :: _, h => h
  | _ :: _, .cons _ _, [], h => h
  | _ :: _, .cons _ _, _ :: _, hM => by
    rcases hM with ⟨hHead, hRest⟩
    refine ⟨?_, deltaMatches_mono hLe hAg hRest⟩
    split at hHead
    · next hz => rw [dite_eq_left hz]; trivial
    · next hnz =>
      rw [dite_eq_right hnz]
      exact ⟨Nat.lt_of_lt_of_le hHead.1 hLe,
        hHead.2.trans (congrArg some (hAg _ hHead.1).symm)⟩

private theorem deltaMatches_split {a : Ty S} {C : CommRingModel a.denote} {vals : Array a.denote} :
    {D₁ D₂ D : List (BindEntry S)} → (sp : SplitCtx D₁ D₂ D) →
    {δ : DeltaEnv D} → {δIds : List Nat} →
    DeltaMatches a C vals δ δIds →
    DeltaMatches a C vals (splitDeltaEnv sp δ).1 δIds ∧
    DeltaMatches a C vals (splitDeltaEnv sp δ).2 δIds
  | _, _, _, .nil, .nil, [], _ => ⟨trivial, trivial⟩
  | _, _, _, .nil, .nil, _ :: _, h => False.elim h
  | _, _, _, .cons _ _ _, .cons _ _, [], h => False.elim h
  | _, _, _, @SplitCtx.cons _ ty g₁ g₂ g sec _ _ _ hNb hSub rest, .cons x env, w :: ws, hM => by
    rcases hM with ⟨hHead, hTail⟩
    obtain ⟨ihL, ihR⟩ := deltaMatches_split rest hTail
    refine ⟨⟨?_, ihL⟩, ⟨?_, ihR⟩⟩
    · split
      · trivial
      · next h1nz =>
        have h1f : (g₁ == .zero) = false := Bool.eq_false_iff.mpr h1nz
        have hgf : (g == .zero) = false := split_left_nonzero h1f hNb hSub
        have hgnz : ¬ ((g == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
        rw [dite_eq_right hgnz] at hHead
        refine ⟨hHead.1, ?_⟩
        unfold extractEntryVal at hHead ⊢
        rw [cast_cast]
        exact hHead.2
    · split
      · trivial
      · next h2nz =>
        have h2f : (g₂ == .zero) = false := Bool.eq_false_iff.mpr h2nz
        have hgf : (g == .zero) = false := split_right_nonzero h2f hNb hSub
        have hgnz : ¬ ((g == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
        rw [dite_eq_right hgnz] at hHead
        refine ⟨hHead.1, ?_⟩
        unfold extractEntryVal at hHead ⊢
        rw [cast_cast]
        exact hHead.2

private theorem phiMatches_lookup {a : Ty S} {C : CommRingModel a.denote} {vals : Array a.denote} :
    {Φ : List (Ty S × SecrecyLabel)} → {ty : Ty S} → {sec : SecrecyLabel} →
    (φ : PhiEnv Φ) → (φIds : List Nat) → (v : PhiVar Φ ty sec) → {w : Nat} →
    PhiMatches a C vals φ φIds → φIds[phiVarToIdx v]? = some w →
    w < vals.size ∧ projScalar a ty (lookupPhi φ v) = some (vals.getD w C.zero)
  | _ :: _, _, _, .cons _ _, [], _, _, hM, _ => False.elim hM
  | _ :: _, _, _, .cons _ _, w₀ :: _, .here _, _, hM, hIdx => by
    rcases hM with ⟨hw, hEq, _⟩
    obtain rfl : w₀ = _ := Option.some.inj hIdx
    exact ⟨hw, hEq⟩
  | _ :: _, _, _, .cons _ rest, _ :: ws, .there v, _, hM, hIdx => by
    rcases hM with ⟨_, _, hRest⟩
    exact phiMatches_lookup rest ws v hRest hIdx

private theorem deltaMatches_lookup {a : Ty S} {C : CommRingModel a.denote} {vals : Array a.denote} :
    {D : List (BindEntry S)} → {ty : Ty S} → {sec : SecrecyLabel} →
    (δ : DeltaEnv D) → (δIds : List Nat) → (v : DeltaVar D ty sec) → {w : Nat} →
    DeltaMatches a C vals δ δIds → δIds[deltaVarToIdx v]? = some w →
    w < vals.size ∧ projScalar a ty (lookupDelta δ v) = some (vals.getD w C.zero)
  | _ :: _, _, _, .cons _ _, [], _, _, hM, _ => False.elim hM
  | ⟨_, g, _⟩ :: _, _, _, .cons x env, w₀ :: _, .here hLin hSec u, _, hM, hIdx => by
    rcases hM with ⟨hHead, _⟩
    obtain rfl : w₀ = _ := Option.some.inj hIdx
    have hgf : (g == .zero) = false := grade_ne_zero_of_sub_lin hLin
    have hgnz : ¬ ((g == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
    rw [dite_eq_right hgnz] at hHead
    rw [extractEntryVal_lookupDelta_here hLin hSec u hgnz x env]
    exact hHead
  | _ :: _, _, _, .cons _ rest, _ :: ws, .there _ v, _, hM, hIdx => by
    rcases hM with ⟨_, hRest⟩
    exact deltaMatches_lookup rest ws v hRest hIdx

private theorem emit_spec {C : CommRingModel R} {g g' : DiffGraph R} {vals : Array R}
    {op : DiffHgOp R} {args : Array Nat} {w : Nat} {outVal : R}
    (hInv : BuildInv C g vals)
    (hArgs : ∀ x ∈ args.toList, x < vals.size)
    (hGate : gate C op (args.toList.map (fun i => vals.getD i C.zero)) = [outVal])
    (hRun : (Lowering.emit op args).run g = some (w, g')) :
    let vals' := vals.push outVal
    w = vals.size ∧ w < vals'.size ∧ vals'.getD w C.zero = outVal ∧
    g'.s.table = g.s.table ∧ g'.t.table = g.t.table ∧
    vals.size ≤ vals'.size ∧
    (∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) ∧
    BuildInv C g' vals' := by
  simp only [Lowering.emit, StateT.run, get, getThe, MonadStateOf.get, set,
    StateT.get, StateT.set, pure, StateT.pure, bind, StateT.bind,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hRun
  rcases hRun with ⟨rfl, rfl⟩
  let vals' := vals.push outVal
  have hwEq : g.w.size = vals.size := hInv.wSize
  have hSize' : vals'.size = vals.size + 1 := Array.size_push outVal
  have hOld : ∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero :=
    fun i hi => vals_push_getD_lt vals outVal C.zero hi
  have hPortLenS : (portRows g.hs).length = g.x.toList.length := by
    rw [portRows, splitPorts_length, Array.length_toList, Array.length_toList, hInv.lenS]
  have hPortLenT : (portRows g.hs).length = (portRows g.ht).length := by
    rw [portRows, portRows, splitPorts_length, splitPorts_length,
      Array.length_toList, Array.length_toList, hInv.lenS, hInv.lenT]
  have hRowsS :
      portRows ⟨g.hs.lengths.push args.size, ⟨g.hs.values.table ++ args, g.w.size + 1⟩⟩ =
        portRows g.hs ++ [args.toList] := by
    unfold portRows
    rw [Array.toList_push, Array.toList_append, ← Array.length_toList (xs := args)]
    exact splitPorts_append_single _ _ _ (by simpa only [Array.length_toList] using hInv.sumS)
  have hRowsT :
      portRows ⟨g.ht.lengths.push 1, ⟨g.ht.values.table.push g.w.size, g.w.size + 1⟩⟩ =
        portRows g.ht ++ [[g.w.size]] := by
    unfold portRows
    rw [Array.toList_push, Array.toList_push]
    exact splitPorts_append_single _ _ [g.w.size] (by simpa only [Array.length_toList] using hInv.sumT)
  refine ⟨hwEq, by rw [hwEq, hSize']; exact Nat.lt_succ_self _,
    by rw [hwEq]; exact vals_push_getD_self vals outVal C.zero,
    rfl, rfl, by rw [hSize']; exact Nat.le_succ _, hOld, ?_⟩
  refine ⟨by rw [Array.size_push, hwEq, hSize'],
    by rw [Array.size_push, Array.size_push, hInv.lenS],
    by rw [Array.size_push, Array.size_push, hInv.lenT],
    by rw [Array.toList_push, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
         Array.size_append, hInv.sumS],
    by rw [Array.toList_push, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
         Array.size_push, hInv.sumT],
    fun i hi => Nat.lt_trans (hInv.sBounds i hi) (by rw [hSize']; exact Nat.lt_succ_self _),
    fun i hi => Nat.lt_trans (hInv.tBounds i hi) (by rw [hSize']; exact Nat.lt_succ_self _),
    ?_, ?_, ?_⟩
  · intro i hi
    rw [Array.toList_append] at hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact Nat.lt_trans (hInv.hsBounds i h1) (by rw [hSize']; exact Nat.lt_succ_self _)
    · exact Nat.lt_trans (hArgs i h2) (by rw [hSize']; exact Nat.lt_succ_self _)
  · intro i hi
    rw [Array.toList_push] at hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact Nat.lt_trans (hInv.htBounds i h1) (by rw [hSize']; exact Nat.lt_succ_self _)
    · obtain rfl := List.mem_singleton.mp h2
      rw [hwEq, hSize']
      exact Nat.lt_succ_self _
  · intro e he
    unfold hgEdges at he
    dsimp only at he
    rw [Array.toList_push, hRowsS, hRowsT,
      zip3_append_single _ _ _ op args.toList [g.w.size] hPortLenS.symm hPortLenT] at he
    rcases List.mem_append.mp he with heOld | heNew
    · have hSrcLt : ∀ s ∈ e.2.1, s < vals.size := by
        intro s hs
        have hIn : s ∈ (hgEdges g).flatMap (fun r => r.2.1) := List.mem_flatMap.mpr ⟨e, heOld, hs⟩
        have hValidSub : (portRows g.hs).flatten = g.hs.values.table.toList :=
          splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumS)
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.1) = g.hs.values.table.toList := by
          rw [hgEdges, zip3_flatMap_fst _ _ _ hPortLenS.symm hPortLenT, hValidSub]
        rw [hEqFlat] at hIn
        exact hInv.hsBounds s hIn
      have hTgtLt : ∀ t ∈ e.2.2, t < vals.size := by
        intro t ht
        have hIn : t ∈ (hgEdges g).flatMap (fun r => r.2.2) := List.mem_flatMap.mpr ⟨e, heOld, ht⟩
        have hValidSub : (portRows g.ht).flatten = g.ht.values.table.toList :=
          splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumT)
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.2) = g.ht.values.table.toList := by
          rw [hgEdges, zip3_flatMap_snd _ _ _ hPortLenS.symm hPortLenT, hValidSub]
        rw [hEqFlat] at hIn
        exact hInv.htBounds t hIn
      rw [List.map_congr_left (fun t ht => hOld t (hTgtLt t ht)),
          List.map_congr_left (fun s hs => hOld s (hSrcLt s hs))]
      exact hInv.edgesOk e heOld
    · obtain rfl := List.mem_singleton.mp heNew
      change [(vals.push outVal).getD g.w.size C.zero] =
        gate C op (args.toList.map (fun w => (vals.push outVal).getD w C.zero))
      rw [hwEq, vals_push_getD_self vals outVal C.zero,
        List.map_congr_left (fun s hs => hOld s (hArgs s hs)), hGate]

private theorem binary_spec {C : CommRingModel R} {g g' : DiffGraph R} {vals : Array R}
    {op : AlgBinOp} {x y w : Nat}
    (hInv : BuildInv C g vals) (hx : x < vals.size) (hy : y < vals.size)
    (hRun : (Lowering.binary C op x y).run g = some (w, g')) :
    ∃ vals' : Array R,
      w < vals'.size ∧
      vals'.getD w C.zero = evalRingBin C op (vals.getD x C.zero) (vals.getD y C.zero) ∧
      g'.s.table = g.s.table ∧ g'.t.table = g.t.table ∧
      vals.size ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) ∧
      BuildInv C g' vals' := by
  cases op with
  | add =>
    have hA : ∀ z ∈ (#[x, y] : Array Nat).toList, z < vals.size := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h1
      · exact hx
      · obtain rfl := List.mem_singleton.mp h1; exact hy
    obtain ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      emit_spec hInv hA (outVal := C.add (vals.getD x C.zero) (vals.getD y C.zero)) rfl hRun
    exact ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩
  | mul =>
    have hA : ∀ z ∈ (#[x, y] : Array Nat).toList, z < vals.size := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h1
      · exact hx
      · obtain rfl := List.mem_singleton.mp h1; exact hy
    obtain ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      emit_spec hInv hA (outVal := C.mul (vals.getD x C.zero) (vals.getD y C.zero)) rfl hRun
    exact ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩
  | sub =>
    dsimp only [Lowering.binary] at hRun
    obtain ⟨z, g₁, hSc, hAdd⟩ := build_bind_some hRun
    have hAy : ∀ u ∈ (#[y] : Array Nat).toList, u < vals.size := by
      intro u hu; obtain rfl := List.mem_singleton.mp hu; exact hy
    have hGateSc : gate C (.scale (C.neg C.one))
        ((#[y] : Array Nat).toList.map (fun i => vals.getD i C.zero)) =
        [C.neg (vals.getD y C.zero)] := by
      simp only [List.map_cons, List.map_nil, gate, List.headD_cons]
      rw [ring_mul_neg_one]
    obtain ⟨_, hzLt, hzVal, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      emit_spec hInv hAy hGateSc hSc
    have hx₁ : x < (vals.push (C.neg (vals.getD y C.zero))).size :=
      Nat.lt_of_lt_of_le hx hLe₁
    have hAxz : ∀ u ∈ (#[x, z] : Array Nat).toList,
        u < (vals.push (C.neg (vals.getD y C.zero))).size := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h1
      · exact hx₁
      · obtain rfl := List.mem_singleton.mp h1; exact hzLt
    have hGateAdd : gate C .add
        ((#[x, z] : Array Nat).toList.map
          (fun i => (vals.push (C.neg (vals.getD y C.zero))).getD i C.zero)) =
        [C.add (vals.getD x C.zero) (C.neg (vals.getD y C.zero))] := by
      simp only [List.map_cons, List.map_nil, gate, List.headD_cons, List.tail_cons]
      rw [hOld₁ x hx, hzVal]
    obtain ⟨_, hwLt, hwVal, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      emit_spec hInv₁ hAxz hGateAdd hAdd
    exact ⟨_, hwLt, hwVal, hs₂.trans hs₁, ht₂.trans ht₁, Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩

private theorem expr_spec {a : Ty S} {C : CommRingModel a.denote}
    (hTarget : SupportedTarget S a C) {Φ : List (Ty S × SecrecyLabel)}
    (φ : PhiEnv Φ) (φIds : List Nat) {D : List (BindEntry S)} {t : Ty S} {s : SecrecyLabel}
    (e : Expr S Φ D t s) (δ : DeltaEnv D) (δIds : List Nat)
    {g g' : DiffGraph a.denote} {vals : Array a.denote} {w : Nat}
    (hInv : BuildInv C g vals)
    (hPhi : PhiMatches a C vals φ φIds)
    (hDelta : DeltaMatches a C vals δ δIds)
    (hRun : (Lowering.expr a C φIds δIds e).run g = some (w, g')) :
    ∃ vals' : Array a.denote,
      w < vals'.size ∧
      projScalar a t (evalExpr φ δ e) = some (vals'.getD w C.zero) ∧
      g'.s.table = g.s.table ∧ g'.t.table = g.t.table ∧
      vals.size ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) ∧
      BuildInv C g' vals' := by
  induction e generalizing g g' vals w δIds with
  | litAlg r x _ =>
    dsimp only [Lowering.expr, Lowering.coefficient] at hRun
    obtain ⟨c, g₁, hCoeff, hEmit⟩ := build_bind_some hRun
    split at hCoeff
    · next hEq =>
      rcases build_pure_some hCoeff with ⟨hcEq, hgEq⟩
      subst hcEq; subst hgEq
      obtain ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩ :=
        emit_spec hInv (fun _ h => by cases h) (outVal := hEq ▸ x) rfl hEmit
      refine ⟨_, hwLt, ?_, hsEq, htEq, hLe, hOld, hInv'⟩
      dsimp only [evalExpr]
      subst hEq
      rw [hwVal]
      exact projScalar_self (Ty.alg r) x
    · exact False.elim (build_fail_none hCoeff)
  | litWord x _ =>
    dsimp only [Lowering.expr, Lowering.coefficient] at hRun
    obtain ⟨c, g₁, hCoeff, hEmit⟩ := build_bind_some hRun
    split at hCoeff
    · next hEq =>
      rcases build_pure_some hCoeff with ⟨hcEq, hgEq⟩
      subst hcEq; subst hgEq
      obtain ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩ :=
        emit_spec hInv (fun _ h => by cases h) (outVal := hEq ▸ x) rfl hEmit
      have hSelf : projScalar a a (hEq ▸ x) = some (hEq ▸ x) := projScalar_self a (hEq ▸ x)
      refine ⟨_, hwLt, ?_, hsEq, htEq, hLe, hOld, hInv'⟩
      dsimp only [evalExpr]
      cases hEq
      exact hSelf.trans (congrArg some hwVal.symm)
    · exact False.elim (build_fail_none hCoeff)
  | phiVar v _ =>
    dsimp only [Lowering.expr] at hRun
    obtain ⟨hLk, rfl⟩ := build_lift_some hRun
    obtain ⟨hwLt, hProj⟩ := phiMatches_lookup φ φIds v hPhi hLk
    exact ⟨vals, hwLt, hProj, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, hInv⟩
  | deltaVar v =>
    dsimp only [Lowering.expr] at hRun
    obtain ⟨hLk, rfl⟩ := build_lift_some hRun
    obtain ⟨hwLt, hProj⟩ := deltaMatches_lookup δ δIds v hDelta hLk
    exact ⟨vals, hwLt, hProj, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, hInv⟩
  | weakenSec _ _ ih =>
    exact ih δ δIds hInv hPhi hDelta hRun
  | readCommitted inner ih =>
    rename_i tInner _
    obtain ⟨vals', hwLt, hProjInner, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      ih δ δIds hInv hPhi hDelta hRun
    rw [projScalar_downPos (supportedTarget_not_downPos hTarget tInner) (evalExpr φ δ inner)] at hProjInner
    exact ⟨vals', hwLt, hProjInner, hsEq, htEq, hLe, hOld, hInv'⟩
  | algScale coeff inner ih =>
    dsimp only [Lowering.expr, Lowering.coefficient] at hRun
    obtain ⟨cVal, g₁, hCoeff, hRest⟩ := build_bind_some hRun
    split at hCoeff
    · next hEq =>
      rcases build_pure_some hCoeff with ⟨hcEq, hgEq⟩
      subst hcEq; subst hgEq
      obtain ⟨wi, g₂, hInner, hEmit⟩ := build_bind_some hRest
      obtain ⟨vals₁, hwiLt, hProjI, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
        ih δ δIds hInv hPhi hDelta hInner
      have hA : ∀ z ∈ (#[wi] : Array Nat).toList, z < vals₁.size := by
        intro z hz; obtain rfl := List.mem_singleton.mp hz; exact hwiLt
      obtain ⟨_, hwLt, hwVal, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
        emit_spec hInv₁ hA (outVal := C.mul (hEq ▸ coeff) (vals₁.getD wi C.zero)) rfl hEmit
      refine ⟨_, hwLt, ?_, hs₂.trans hs₁, ht₂.trans ht₁, Nat.le_trans hLe₁ hLe₂,
        fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
      dsimp only [evalExpr]
      rw [hwVal]
      exact supportedTarget_alg_scale hTarget hEq coeff (evalExpr φ δ inner) hProjI
    · exact False.elim (build_fail_none hCoeff)
  | algNeg inner ih =>
    dsimp only [Lowering.expr] at hRun
    obtain ⟨wi, g₁, hInner, hEmit⟩ := build_bind_some hRun
    obtain ⟨vals₁, hwiLt, hProjI, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      ih δ δIds hInv hPhi hDelta hInner
    have hA : ∀ z ∈ (#[wi] : Array Nat).toList, z < vals₁.size := by
      intro z hz; obtain rfl := List.mem_singleton.mp hz; exact hwiLt
    have hGate : gate C (.scale (C.neg C.one))
        ((#[wi] : Array Nat).toList.map (fun i => vals₁.getD i C.zero)) =
        [C.neg (vals₁.getD wi C.zero)] := by
      simp only [List.map_cons, List.map_nil, gate, List.headD_cons]
      rw [ring_mul_neg_one]
    obtain ⟨_, hwLt, hwVal, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      emit_spec hInv₁ hA hGate hEmit
    refine ⟨_, hwLt, ?_, hs₂.trans hs₁, ht₂.trans ht₁, Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
    dsimp only [evalExpr]
    rw [hwVal]
    exact supportedTarget_alg_neg hTarget (evalExpr φ δ inner) hProjI
  | algBin op sp x y ihx ihy =>
    dsimp only [Lowering.expr] at hRun
    obtain ⟨wx, g₁, hX, hRest⟩ := build_bind_some hRun
    obtain ⟨wy, g₂, hY, hBin⟩ := build_bind_some hRest
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    obtain ⟨vals₁, hwxLt, hProjX, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      ihx (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hX
    obtain ⟨vals₂, hwyLt, hProjY, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ihy (splitDeltaEnv sp δ).2 δIds hInv₁
        (phiMatches_mono hLe₁ hOld₁ hPhi) (deltaMatches_mono hLe₁ hOld₁ hDR) hY
    obtain ⟨vals₃, hwLt, hwVal, hs₃, ht₃, hLe₃, hOld₃, hInv₃⟩ :=
      binary_spec hInv₂ (Nat.lt_of_lt_of_le hwxLt hLe₂) hwyLt hBin
    have hProjX₂ : projScalar a _ (evalExpr φ (splitDeltaEnv sp δ).1 x) = some (vals₂.getD wx C.zero) :=
      hProjX.trans (congrArg some (hOld₂ wx hwxLt).symm)
    refine ⟨vals₃, hwLt, ?_, hs₃.trans (hs₂.trans hs₁), ht₃.trans (ht₂.trans ht₁),
      Nat.le_trans hLe₁ (Nat.le_trans hLe₂ hLe₃),
      fun i hi => (hOld₃ i (Nat.lt_of_lt_of_le hi (Nat.le_trans hLe₁ hLe₂))).trans
        ((hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)), hInv₃⟩
    dsimp only [evalExpr]
    rw [hwVal]
    exact supportedTarget_alg_bin hTarget op _ _ hProjX₂ hProjY
  | bvBin op sp x y ihx ihy =>
    dsimp only [Lowering.expr] at hRun
    have hKCase :
        ∃ k : AlgBinOp,
          ((op = .add ∧ k = .add) ∨ (op = .sub ∧ k = .sub) ∨ (op = .mul ∧ k = .mul)) ∧
          (do
            let wx ← Lowering.expr a C φIds δIds x
            let wy ← Lowering.expr a C φIds δIds y
            Lowering.binary C k wx wy).run g = some (w, g') := by
      cases op with
      | add =>
        obtain ⟨k, g₀, hP, hR⟩ := build_bind_some hRun
        rcases build_pure_some hP with ⟨rfl, rfl⟩
        exact ⟨.add, .inl ⟨rfl, rfl⟩, hR⟩
      | sub =>
        obtain ⟨k, g₀, hP, hR⟩ := build_bind_some hRun
        rcases build_pure_some hP with ⟨rfl, rfl⟩
        exact ⟨.sub, .inr (.inl ⟨rfl, rfl⟩), hR⟩
      | mul =>
        obtain ⟨k, g₀, hP, hR⟩ := build_bind_some hRun
        rcases build_pure_some hP with ⟨rfl, rfl⟩
        exact ⟨.mul, .inr (.inr ⟨rfl, rfl⟩), hR⟩
      | bitXor | bitAnd =>
        obtain ⟨_, _, hF, _⟩ := build_bind_some hRun
        exact False.elim (build_fail_none hF)
    rcases hKCase with ⟨k, hOpEq, hRest₀⟩
    obtain ⟨wx, g₁, hX, hRest⟩ := build_bind_some hRest₀
    obtain ⟨wy, g₂, hY, hBin⟩ := build_bind_some hRest
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    obtain ⟨vals₁, hwxLt, hProjX, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      ihx (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hX
    obtain ⟨vals₂, hwyLt, hProjY, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ihy (splitDeltaEnv sp δ).2 δIds hInv₁
        (phiMatches_mono hLe₁ hOld₁ hPhi) (deltaMatches_mono hLe₁ hOld₁ hDR) hY
    obtain ⟨vals₃, hwLt, hwVal, hs₃, ht₃, hLe₃, hOld₃, hInv₃⟩ :=
      binary_spec hInv₂ (Nat.lt_of_lt_of_le hwxLt hLe₂) hwyLt hBin
    have hProjX₂ : projScalar a _ (evalExpr φ (splitDeltaEnv sp δ).1 x) = some (vals₂.getD wx C.zero) :=
      hProjX.trans (congrArg some (hOld₂ wx hwxLt).symm)
    refine ⟨vals₃, hwLt, ?_, hs₃.trans (hs₂.trans hs₁), ht₃.trans (ht₂.trans ht₁),
      Nat.le_trans hLe₁ (Nat.le_trans hLe₂ hLe₃),
      fun i hi => (hOld₃ i (Nat.lt_of_lt_of_le hi (Nat.le_trans hLe₁ hLe₂))).trans
        ((hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)), hInv₃⟩
    dsimp only [evalExpr]
    rw [hwVal]
    exact supportedTarget_bv_bin hTarget op k hOpEq _ _ hProjX₂ hProjY
  | litUnit _ | litBool _ _ | litAddr _ _ | litCap _ _ | bvUlt _ _ _
  | wordToAddr _ | addrOffset _ _ | pair _ _ _ | inl _ | inr _
  | virtLift _ _ | virtPullbackLin _ _ | virtAdd _ _ _ | virtMul _ _ _ | forceVirt _ =>
    exact False.elim (build_fail_none hRun)

private theorem masked_spec {a : Ty S} {C : CommRingModel a.denote}
    (hTarget : SupportedTarget S a C) {g g' : DiffGraph a.denote} {vals : Array a.denote}
    {msg port : Nat} (padVal : a.denote)
    (hInv : BuildInv C g vals) (hMsg : msg < vals.size)
    (hRun : (Lowering.masked a C msg).run g = some (port, g')) :
    ∃ vals' : Array a.denote,
      port < vals'.size ∧
      vals'.getD port C.zero = C.add (vals.getD msg C.zero) padVal ∧
      g'.t.table = g.t.table ∧
      g'.s.table.toList = g.s.table.toList ++ [vals.size] ∧
      vals'.getD vals.size C.zero = padVal ∧
      vals.size + 1 ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) ∧
      BuildInv C g' vals' := by
  let g₁ : DiffGraph a.denote :=
    { g with w := g.w.push (), s := ⟨g.s.table.push g.w.size, g.w.size + 1⟩ }
  let vals₁ := vals.push padVal
  have hwEq : g.w.size = vals.size := hInv.wSize
  have hSize₁ : vals₁.size = vals.size + 1 := Array.size_push padVal
  have hOld₁ : ∀ i < vals.size, vals₁.getD i C.zero = vals.getD i C.zero :=
    fun i hi => vals_push_getD_lt vals padVal C.zero hi
  have hPadAt : vals₁.getD vals.size C.zero = padVal := vals_push_getD_self vals padVal C.zero
  have hInv₁ : BuildInv C g₁ vals₁ := by
    refine ⟨by dsimp only [g₁]; rw [Array.size_push, hwEq, hSize₁],
      hInv.lenS, hInv.lenT, hInv.sumS, hInv.sumT, ?_,
      fun i hi => Nat.lt_trans (hInv.tBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _),
      fun i hi => Nat.lt_trans (hInv.hsBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _),
      fun i hi => Nat.lt_trans (hInv.htBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _), ?_⟩
    · intro i hi
      dsimp only [g₁] at hi
      rw [Array.toList_push] at hi
      rcases List.mem_append.mp hi with h1 | h2
      · exact Nat.lt_trans (hInv.sBounds i h1) (by rw [hSize₁]; exact Nat.lt_succ_self _)
      · obtain rfl := List.mem_singleton.mp h2
        rw [hwEq, hSize₁]
        exact Nat.lt_succ_self _
    · intro e he
      have hPortLenS : (portRows g.hs).length = g.x.toList.length := by
        rw [portRows, splitPorts_length, Array.length_toList, Array.length_toList, hInv.lenS]
      have hPortLenT : (portRows g.hs).length = (portRows g.ht).length := by
        rw [portRows, portRows, splitPorts_length, splitPorts_length,
          Array.length_toList, Array.length_toList, hInv.lenS, hInv.lenT]
      have hSrcLt : ∀ s ∈ e.2.1, s < vals.size := by
        intro s hs
        have hIn : s ∈ (hgEdges g).flatMap (fun r => r.2.1) := List.mem_flatMap.mpr ⟨e, he, hs⟩
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.1) = g.hs.values.table.toList := by
          rw [hgEdges, zip3_flatMap_fst _ _ _ hPortLenS.symm hPortLenT, portRows,
            splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumS)]
        rw [hEqFlat] at hIn
        exact hInv.hsBounds s hIn
      have hTgtLt : ∀ t ∈ e.2.2, t < vals.size := by
        intro t ht
        have hIn : t ∈ (hgEdges g).flatMap (fun r => r.2.2) := List.mem_flatMap.mpr ⟨e, he, ht⟩
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.2) = g.ht.values.table.toList := by
          rw [hgEdges, zip3_flatMap_snd _ _ _ hPortLenS.symm hPortLenT, portRows,
            splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumT)]
        rw [hEqFlat] at hIn
        exact hInv.htBounds t hIn
      rw [List.map_congr_left (fun t ht => hOld₁ t (hTgtLt t ht)),
          List.map_congr_left (fun s hs => hOld₁ s (hSrcLt s hs))]
      exact hInv.edgesOk e he
  have hBinRun : (Lowering.binary C .add msg g.w.size).run g₁ = some (port, g') := by
    cases hTarget with
    | alg r =>
      dsimp only [Lowering.masked, maskExpr, Lowering.expr, phiVarToIdx, deltaVarToIdx] at hRun
      obtain ⟨gGot, gA, hG, hRestA⟩ := build_bind_some hRun
      rcases build_get_some hG with ⟨rfl, rfl⟩
      obtain ⟨_, gB, hS, hRestB⟩ := build_bind_some hRestA
      have hgB : gB = g₁ := build_set_some hS
      subst hgB
      obtain ⟨x0, gC, hL0, hRestC⟩ := build_bind_some hRestB
      obtain ⟨hx0, hgC⟩ := build_lift_some hL0
      have hx0Eq : x0 = msg := (Option.some.inj hx0).symm
      subst hx0Eq; subst hgC
      obtain ⟨x1, gD, hL1, hRestD⟩ := build_bind_some hRestC
      obtain ⟨hx1, hgD⟩ := build_lift_some hL1
      have hx1Eq : x1 = g.w.size := (Option.some.inj hx1).symm
      subst hx1Eq; subst hgD
      exact hRestD
    | word64 =>
      dsimp only [Lowering.masked, maskWord, Lowering.expr, phiVarToIdx, deltaVarToIdx] at hRun
      obtain ⟨gGot, gA, hG, hRestA⟩ := build_bind_some hRun
      rcases build_get_some hG with ⟨rfl, rfl⟩
      obtain ⟨_, gB, hS, hRestB⟩ := build_bind_some hRestA
      have hgB : gB = g₁ := build_set_some hS
      subst hgB
      obtain ⟨kOp, gK, hP, hRestK⟩ := build_bind_some hRestB
      rcases build_pure_some hP with ⟨rfl, hgK⟩
      subst hgK
      obtain ⟨x0, gC, hL0, hRestC⟩ := build_bind_some hRestK
      obtain ⟨hx0, hgC⟩ := build_lift_some hL0
      have hx0Eq : x0 = msg := (Option.some.inj hx0).symm
      subst hx0Eq; subst hgC
      obtain ⟨x1, gD, hL1, hRestD⟩ := build_bind_some hRestC
      obtain ⟨hx1, hgD⟩ := build_lift_some hL1
      have hx1Eq : x1 = g.w.size := (Option.some.inj hx1).symm
      subst hx1Eq; subst hgD
      exact hRestD
  have hMsg₁ : msg < vals₁.size := by rw [hSize₁]; exact Nat.lt_trans hMsg (Nat.lt_succ_self _)
  have hPad₁ : g.w.size < vals₁.size := by rw [hwEq, hSize₁]; exact Nat.lt_succ_self _
  obtain ⟨vals₂, hpLt, hpVal, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
    binary_spec hInv₁ hMsg₁ hPad₁ hBinRun
  refine ⟨vals₂, hpLt, ?_, ht₂, ?_, ?_, by rwa [← hSize₁], ?_, hInv₂⟩
  · dsimp only [evalRingBin] at hpVal
    rw [hpVal, hOld₁ msg hMsg, hwEq, hPadAt]
  · rw [hs₂]; dsimp only [g₁]; rw [Array.toList_push, hwEq]
  · rw [hOld₂ vals.size (by rw [hSize₁]; exact Nat.lt_succ_self _), hPadAt]
  · intro i hi
    exact (hOld₂ i (by rw [hSize₁]; exact Nat.lt_trans hi (Nat.lt_succ_self _))).trans (hOld₁ i hi)

private theorem term_spec {a : Ty S} {C : CommRingModel a.denote}
    (hTarget : SupportedTarget S a C) {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {t : Ty S} {s : SecrecyLabel}
    (tm : Term S Φ D p q t s)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List a.denote) (φIds δIds : List Nat)
    {g g' : DiffGraph a.denote} {vals : Array a.denote} {w : Nat}
    (hPads : pads.length = termPadCount tm)
    (hInv : BuildInv C g vals)
    (hPhi : PhiMatches a C vals φ φIds)
    (hDelta : DeltaMatches a C vals δ δIds)
    (hRun : (Lowering.term a C φIds δIds tm).run g = some (w, g')) :
    ∃ (v : t.denote) (st' : MachineState) (vals' : Array a.denote),
      (evalSem φ δ st tm).1 = .ok v st' ∧
      w < vals'.size ∧
      projScalar a t v = some (vals'.getD w C.zero) ∧
      (g'.s.table.toList).map (fun i => vals'.getD i C.zero) =
        (g.s.table.toList).map (fun i => vals.getD i C.zero) ++ pads ∧
      (g'.t.table.toList).map (fun i => vals'.getD i C.zero) =
        (g.t.table.toList).map (fun i => vals.getD i C.zero) ++
          evalCommitPorts a C φ δ st pads tm ∧
      vals.size ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i C.zero = vals.getD i C.zero) ∧
      BuildInv C g' vals' := by
  induction tm generalizing st pads φIds δIds g g' vals w
  case ret _ e =>
    obtain rfl : pads = [] := List.eq_nil_of_length_eq_zero hPads
    obtain ⟨vals', hwLt, hProj, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      expr_spec hTarget φ φIds e δ δIds hInv hPhi hDelta hRun
    refine ⟨evalExpr φ δ e, st, vals', rfl, hwLt, hProj, ?_, ?_, hLe, hOld, hInv'⟩
    · rw [hsEq, List.append_nil]
      exact List.map_congr_left (fun i hi => hOld i (hInv.sBounds i hi))
    · dsimp only [evalCommitPorts]
      rw [htEq, List.append_nil]
      exact List.map_congr_left (fun i hi => hOld i (hInv.tBounds i hi))
  case letNeed gGrade hg sp rhs k ih =>
    rename_i _ _ aT _ secA _
    dsimp only [Lowering.term] at hRun
    obtain ⟨w₁, g₁, hRhs, hK⟩ := build_bind_some hRun
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    obtain ⟨vals₁, hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      expr_spec hTarget φ φIds rhs (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hRhs
    let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 rhs
    have hgf : (gGrade == .zero) = false := by
      cases hEq : (gGrade == .zero) with
      | false => rfl
      | true => exact False.elim (hg.1.1 (eq_of_beq hEq))
    have hgnz : ¬ ((gGrade == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
    have hDeltaK :
        DeltaMatches a C vals₁
          (.cons (mkEntryVal (ty := aT) (sec := secA) gGrade v₁) (splitDeltaEnv sp δ).2)
          (w₁ :: δIds) := by
      refine ⟨?_, deltaMatches_mono hLe₁ hOld₁ hDR⟩
      rw [dite_eq_right hgnz]
      refine ⟨hw₁Lt, ?_⟩
      rw [extractEntryVal_mkEntryVal hgnz v₁]
      exact hProj₁
    obtain ⟨v₂, st', vals₂, hEvalK, hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ih φ _ st pads φIds (w₁ :: δIds) hPads hInv₁
        (phiMatches_mono hLe₁ hOld₁ hPhi) hDeltaK hK
    refine ⟨v₂, st', vals₂, hEvalK, hw₂Lt, hProj₂, ?_, ?_,
      Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
    · rw [hs₂, hs₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.sBounds i hi))]
    · dsimp only [evalCommitPorts]
      rw [ht₂, ht₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.tBounds i hi))]
  case letPhi sp rhs k ihr ihk =>
    rename_i aT _ _
    dsimp only [Lowering.term] at hRun
    obtain ⟨w₁, g₁, hRhs, hK⟩ := build_bind_some hRun
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    let n₁ := termPadCount rhs
    let n₂ := termPadCount k
    have hPadSum : pads.length = n₁ + n₂ := hPads
    have hTakeLen : (pads.take n₁).length = n₁ := by
      rw [List.length_take]; omega
    have hDropLen : (pads.drop n₁).length = n₂ := by
      rw [List.length_drop]; omega
    obtain ⟨v₁, stMid, vals₁, hEval₁, hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      ihr φ (splitDeltaEnv sp δ).1 st (pads.take n₁) φIds δIds hTakeLen
        hInv hPhi hDL hRhs
    have hPhiK : PhiMatches a C vals₁ (PhiEnv.cons (ty := aT) (sec := .pub) v₁ φ) (w₁ :: φIds) :=
      ⟨hw₁Lt, hProj₁, phiMatches_mono hLe₁ hOld₁ hPhi⟩
    obtain ⟨v₂, st', vals₂, hEval₂, hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ihk (PhiEnv.cons (ty := aT) (sec := .pub) v₁ φ) (splitDeltaEnv sp δ).2
        stMid (pads.drop n₁) (w₁ :: φIds) δIds hDropLen hInv₁ hPhiK
        (deltaMatches_mono hLe₁ hOld₁ hDR) hK
    have hEvalAll : (evalSem φ δ st (.letPhi sp rhs k)).1 = .ok v₂ st' := by
      dsimp only [evalSem]
      cases hOut₁ : evalSem φ (splitDeltaEnv sp δ).1 st rhs with
      | mk out1 obs1 =>
        rw [hOut₁] at hEval₁
        dsimp only at hEval₁
        subst hEval₁
        exact hEval₂
    refine ⟨v₂, st', vals₂, hEvalAll, hw₂Lt, hProj₂, ?_, ?_,
      Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
    · rw [hs₂, hs₁, List.append_assoc, List.take_append_drop]
    · dsimp only [evalCommitPorts]
      rw [hEval₁, ht₂, ht₁, List.append_assoc]
  case shiftCommit holder tagWord gGrade hg sp rhs k ih =>
    rename_i pIn _ aT _ secA _
    dsimp only [Lowering.term] at hRun
    obtain ⟨w₁, g₁, hRhs, hAfterRhs⟩ := build_bind_some hRun
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    obtain ⟨vals₁, hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      expr_spec hTarget φ φIds rhs (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hRhs
    let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 rhs
    have hMsgEq : (projScalar a aT v₁).getD C.zero = vals₁.getD w₁ C.zero := by
      change (projScalar a aT (evalExpr φ (splitDeltaEnv sp δ).1 rhs)).getD C.zero = _
      rw [hProj₁]; rfl
    let cell : (Ty.downPos aT).denote := { val := v₁, phase := pIn + st.phaseOffset }
    have hgf : (gGrade == .zero) = false := by
      cases hEq : (gGrade == .zero) with
      | false => rfl
      | true => exact False.elim (hg.1 (eq_of_beq hEq))
    have hgnz : ¬ ((gGrade == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
    have hNeDown : Ty.downPos aT ≠ a := supportedTarget_not_downPos hTarget aT
    by_cases hPubLocal : (secA == .pub && holder == .localProver) = true
    · rw [ite_eq_left hPubLocal] at hAfterRhs
      obtain ⟨port, gP, hPureP, hModK⟩ := build_bind_some hAfterRhs
      rcases build_pure_some hPureP with ⟨rfl, rfl⟩
      obtain ⟨_, g₂, hMod, hKRun⟩ := build_bind_some hModK
      have hg₂ := build_modify_some hMod
      subst hg₂
      dsimp only [termPadCount] at hPads
      rw [ite_eq_left hPubLocal, Nat.zero_add] at hPads
      let st' : MachineState :=
        { st with transcript := st.transcript ++
            (tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: aT.encodeWords v₁) }
      have hInv₂ : BuildInv C { g₁ with t := ⟨g₁.t.table.push w₁, g₁.w.size⟩ } vals₁ := by
        refine ⟨hInv₁.wSize, hInv₁.lenS, hInv₁.lenT, hInv₁.sumS, hInv₁.sumT,
          hInv₁.sBounds, ?_, hInv₁.hsBounds, hInv₁.htBounds, hInv₁.edgesOk⟩
        intro i hi
        dsimp only at hi
        rw [Array.toList_push] at hi
        rcases List.mem_append.mp hi with h1 | h2
        · exact hInv₁.tBounds i h1
        · obtain rfl := List.mem_singleton.mp h2; exact hw₁Lt
      have hDeltaK :
          DeltaMatches a C vals₁
            (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) gGrade cell) (splitDeltaEnv sp δ).2)
            (w₁ :: δIds) := by
        refine ⟨?_, deltaMatches_mono hLe₁ hOld₁ hDR⟩
        rw [dite_eq_right hgnz]
        refine ⟨hw₁Lt, ?_⟩
        rw [extractEntryVal_mkEntryVal hgnz cell, projScalar_downPos hNeDown cell]
        exact hProj₁
      obtain ⟨v₂, st'', vals₂, hEvalK, hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₃⟩ :=
        ih φ _ st' pads φIds (w₁ :: δIds) hPads hInv₂
          (phiMatches_mono hLe₁ hOld₁ hPhi) hDeltaK hKRun
      have hEvalAll : (evalSem φ δ st (.shiftCommit holder tagWord gGrade hg sp rhs k)).1 = .ok v₂ st'' := by
        dsimp only [evalSem]
        simp only [hPubLocal, ↓reduceIte]
        exact hEvalK
      refine ⟨v₂, st'', vals₂, hEvalAll, hw₂Lt, hProj₂, ?_, ?_,
        Nat.le_trans hLe₁ hLe₂,
        fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₃⟩
      · rw [hs₂]; dsimp only; rw [hs₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.sBounds i hi))]
      · dsimp only [evalCommitPorts]
        simp only [hPubLocal, ↓reduceIte]
        rw [ht₂]
        dsimp only
        rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append, hMsgEq, ht₁,
          List.map_congr_left (fun i hi => hOld₁ i (hInv.tBounds i hi))]
    · rw [ite_eq_right hPubLocal] at hAfterRhs
      dsimp only [termPadCount] at hPads
      rw [ite_eq_right hPubLocal] at hPads
      cases pads with
      | nil => dsimp only [List.length_nil] at hPads; omega
      | cons padVal restPads =>
        have hRestPads : restPads.length = termPadCount k := by
          dsimp only [List.length_cons] at hPads; omega
        obtain ⟨port, g₂, hMask, hModK⟩ := build_bind_some hAfterRhs
        obtain ⟨_, g₃, hMod, hKRun⟩ := build_bind_some hModK
        have hg₃ := build_modify_some hMod
        subst hg₃
        obtain ⟨vals₂, hpLt, hpVal, ht₂Eq, hs₂Eq, hPadAt, hLe₂, hOld₂, hInv₂⟩ :=
          masked_spec hTarget padVal hInv₁ hw₁Lt hMask
        have hLe₂' : vals₁.size ≤ vals₂.size := Nat.le_trans (Nat.le_succ _) hLe₂
        let st' : MachineState :=
          { st with
            transcript := st.transcript ++
              st.blindCommit tagWord (pIn + st.phaseOffset) holder (aT.encodeWords v₁)
                (st.padTape st.blindNonce)
            blindNonce := st.blindNonce + 1 }
        have hInv₃ : BuildInv C { g₂ with t := ⟨g₂.t.table.push port, g₂.w.size⟩ } vals₂ := by
          refine ⟨hInv₂.wSize, hInv₂.lenS, hInv₂.lenT, hInv₂.sumS, hInv₂.sumT,
            hInv₂.sBounds, ?_, hInv₂.hsBounds, hInv₂.htBounds, hInv₂.edgesOk⟩
          intro i hi
          dsimp only at hi
          rw [Array.toList_push] at hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact hInv₂.tBounds i h1
          · obtain rfl := List.mem_singleton.mp h2; exact hpLt
        have hDeltaK :
            DeltaMatches a C vals₂
              (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) gGrade cell) (splitDeltaEnv sp δ).2)
              (w₁ :: δIds) := by
          refine ⟨?_, deltaMatches_mono (Nat.le_trans hLe₁ hLe₂')
            (fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)) hDR⟩
          rw [dite_eq_right hgnz]
          refine ⟨Nat.lt_of_lt_of_le hw₁Lt hLe₂', ?_⟩
          rw [extractEntryVal_mkEntryVal hgnz cell, projScalar_downPos hNeDown cell, hOld₂ w₁ hw₁Lt]
          exact hProj₁
        obtain ⟨v₂, st'', vals₃, hEvalK, hw₃Lt, hProj₃, hs₃, ht₃, hLe₃, hOld₃, hInv₄⟩ :=
          ih φ _ st' restPads φIds (w₁ :: δIds) hRestPads hInv₃
            (phiMatches_mono (Nat.le_trans hLe₁ hLe₂')
              (fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)) hPhi)
            hDeltaK hKRun
        have hNotPub : (secA == .pub && holder == .localProver) = false :=
          Bool.eq_false_iff.mpr hPubLocal
        have hEvalAll : (evalSem φ δ st (.shiftCommit holder tagWord gGrade hg sp rhs k)).1 = .ok v₂ st'' := by
          dsimp only [evalSem]
          simp only [hNotPub, Bool.false_eq_true, ↓reduceIte]
          exact hEvalK
        refine ⟨v₂, st'', vals₃, hEvalAll, hw₃Lt, hProj₃, ?_, ?_,
          Nat.le_trans hLe₁ (Nat.le_trans hLe₂' hLe₃),
          fun i hi => (hOld₃ i (Nat.lt_of_lt_of_le hi (Nat.le_trans hLe₁ hLe₂'))).trans
            ((hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)), hInv₄⟩
        · rw [hs₃]
          dsimp only
          rw [hs₂Eq, List.map_append, List.map_cons, List.map_nil, hPadAt,
            List.append_assoc, List.singleton_append, hs₁,
            List.map_congr_left (fun i hi =>
              (hOld₂ i (Nat.lt_of_lt_of_le (hInv.sBounds i hi) hLe₁)).trans
                (hOld₁ i (hInv.sBounds i hi)))]
        · dsimp only [evalCommitPorts]
          simp only [hNotPub, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          rw [ht₃]
          dsimp only
          rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, hpVal, hMsgEq, ht₂Eq, ht₁,
            List.map_congr_left (fun i hi =>
              (hOld₂ i (Nat.lt_of_lt_of_le (hInv.tBounds i hi) hLe₁)).trans
                (hOld₁ i (hInv.tBounds i hi)))]
  all_goals exact False.elim (build_fail_none hRun)

private theorem encodePhiInputs_length (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) →
    (encodePhiInputs a default φ).length = Φ.length
  | _, .nil => rfl
  | _, .cons _ rest => congrArg Nat.succ (encodePhiInputs_length a default rest)

private theorem list_getD_append_mid (z : R) (pre : List R) (x : R) (post : List R) :
    (pre ++ x :: post).toArray.getD pre.length z = x := by
  have hLt : pre.length < (pre ++ x :: post).toArray.size := by
    rw [List.size_toArray, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hLt, Option.getD_some,
    List.getElem_toArray, List.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem_cons_zero]

private theorem phiMatches_init (a : Ty S) (C : CommRingModel a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) → (pre post : List a.denote) →
    Φ.all (fun e => e.1 == a) = true →
    PhiMatches a C (pre ++ encodePhiInputs a C.zero φ ++ post).toArray φ
      (List.range' pre.length Φ.length)
  | [], .nil, _, _, _ => trivial
  | (ty, _) :: rest, .cons x φRest, pre, post, hAll => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hAll
    obtain ⟨rfl, hRestAll⟩ := hAll
    unfold encodePhiInputs
    rw [List.length_cons, List.range'_succ, projScalar_self, Option.getD_some]
    have hAssoc :
        (pre ++ (x :: encodePhiInputs ty C.zero φRest) ++ post) =
        (pre ++ x :: (encodePhiInputs ty C.zero φRest ++ post)) := by
      simp only [List.append_assoc, List.cons_append]
    rw [hAssoc]
    have hLt : pre.length < (pre ++ x :: (encodePhiInputs ty C.zero φRest ++ post)).toArray.size := by
      rw [List.size_toArray, List.length_append, List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have hAt : (pre ++ x :: (encodePhiInputs ty C.zero φRest ++ post)).toArray.getD pre.length C.zero = x :=
      list_getD_append_mid C.zero pre x (encodePhiInputs ty C.zero φRest ++ post)
    refine ⟨hLt, by rw [projScalar_self, hAt], ?_⟩
    have ih := phiMatches_init ty C φRest (pre ++ [x]) post hRestAll
    rw [List.length_append, List.length_singleton] at ih
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ih

private theorem deltaMatches_init (a : Ty S) (C : CommRingModel a.denote) :
    {D : List (BindEntry S)} → (δ : DeltaEnv D) → (pre : List a.denote) →
    (δIds : List Nat) → (n : Nat) →
    Lowering.allocDeltaPorts a D pre.length = some (δIds, n) →
    n = pre.length + (encodeDeltaInputs a C.zero δ).length ∧
    DeltaMatches a C (pre ++ encodeDeltaInputs a C.zero δ).toArray δ δIds
  | [], .nil, pre, δIds, n, hAlloc => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hAlloc)
    exact ⟨(Nat.add_zero _).symm, trivial⟩
  | entry :: ds, .cons x rest, pre, δIds, n, hAlloc => by
    dsimp only [Lowering.allocDeltaPorts] at hAlloc
    by_cases hz : (entry.grade == .zero) = true
    · have hBne : (entry.grade != .zero) = false := by rw [bne, hz]; rfl
      rw [hBne] at hAlloc
      simp only [Bool.false_eq_true, ↓reduceIte] at hAlloc
      obtain ⟨⟨restIds, n'⟩, hRec, hEq⟩ := Option.bind_eq_some_iff.mp hAlloc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      rw [encodeDeltaInputs, dite_eq_left hz]
      obtain ⟨hnEq, hRestM⟩ := deltaMatches_init a C rest pre restIds n' hRec
      refine ⟨hnEq, ?_, hRestM⟩
      rw [dite_eq_left hz]
      trivial
    · have hzf : (entry.grade == .zero) = false := Bool.eq_false_iff.mpr hz
      have hBne : (entry.grade != .zero) = true := by rw [bne, hzf]; rfl
      rw [hBne] at hAlloc
      simp only [↓reduceIte] at hAlloc
      obtain ⟨_, hGuard, hAlloc⟩ := Option.bind_eq_some_iff.mp hAlloc
      have hTyEq : entry.ty = a := by
        unfold guard at hGuard
        split at hGuard
        · next hOk => exact eq_of_beq (Bool.and_eq_true_iff.mp hOk).1
        · contradiction
      obtain ⟨⟨restIds, n'⟩, hRec, hEq⟩ := Option.bind_eq_some_iff.mp hAlloc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      rw [encodeDeltaInputs, dite_eq_right hz]
      let vx : a.denote := (projScalar a entry.ty (extractEntryVal hz x)).getD C.zero
      have hRecPre : Lowering.allocDeltaPorts a ds (pre ++ [vx]).length = some (restIds, n') := by
        simpa only [List.length_append, List.length_singleton] using hRec
      obtain ⟨hnEq, hRestM⟩ := deltaMatches_init a C rest (pre ++ [vx]) restIds n' hRecPre
      rw [List.length_append, List.length_singleton] at hnEq
      refine ⟨by dsimp only [List.length_cons]; omega, ?_⟩
      rw [List.append_assoc, List.singleton_append] at hRestM
      refine ⟨?_, hRestM⟩
      rw [dite_eq_right hz]
      have hLt : pre.length < (pre ++ vx :: encodeDeltaInputs a C.zero rest).toArray.size := by
        rw [List.size_toArray, List.length_append, List.length_cons]
        exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
      have hAt : (pre ++ vx :: encodeDeltaInputs a C.zero rest).toArray.getD pre.length C.zero = vx :=
        list_getD_append_mid C.zero pre vx (encodeDeltaInputs a C.zero rest)
      refine ⟨hLt, ?_⟩
      rw [hAt]
      let v : entry.ty.denote := extractEntryVal hz x
      change projScalar a entry.ty v = some ((projScalar a entry.ty v).getD C.zero)
      subst hTyEq
      rw [projScalar_self, Option.getD_some]

private theorem map_range_getD (z : R) (xs : List R) :
    (List.range xs.length).map (fun i => xs.toArray.getD i z) = xs := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range])
  intro i _ hi₂
  rw [List.getElem_map, List.getElem_range]
  have hLt : i < xs.toArray.size := by rw [List.size_toArray]; exact hi₂
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hLt, Option.getD_some,
    List.getElem_toArray]

private theorem hgScheduleReady_total (C : CommRingModel R) (g : DiffGraph R) (x : Array R)
    (ok : Lowering.hgScheduleReady g = true) (size : x.size = g.s.table.size) :
    ∃ y, evalCsrDag C g x = some y := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨order, ho, h⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨v, hv⟩ := solveHg_shape h C.zero (fun e : HgEdge R => gate C e.1)
    x.toList ((hgEdges g).map fun e => (e, e.2))
    (by rw [Array.length_toList, List.length_replicate, size])
    (by simp only [List.map_map, Function.comp_def, gate_length, List.length_replicate])
    (fun _ _ => by rw [gate_length, gate_length])
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, Option.bind_eq_some_iff.mpr ⟨order, ho, hv⟩, rfl⟩⟩

private theorem monogamous_output_is_written (h : DiffGraph R)
    (hMono : monogamousHypergraphOk h = true) {p : Nat} (hp : p ∈ h.t.table.toList) :
    p ∈ h.s.table.toList ++ ((hgEdges h).map fun e => (e, e.2)).flatMap (fun e => e.2.2) := by
  letI : LawfulBEq Nat := {
    rfl := fun {x} => decide_eq_true (rfl : x = x)
    eq_of_beq := fun h => of_decide_eq_true h
  }
  have hv : hgValid h = true := (Bool.and_eq_true_iff.mp hMono).1
  have hInReaders : p ∈ (wireReaders h).toList := by
    unfold wireReaders
    rw [Array.toList_append]
    exact List.mem_append_right _ hp
  have hPosR : 0 < (wireReaders h).toList.count p := List.count_pos_iff.mpr hInReaders
  have hPosW : 0 < (wireWriters h).toList.count p :=
    Nat.lt_of_lt_of_le hPosR (monogamous_incidence h hMono p).1
  have hInWriters : p ∈ (wireWriters h).toList := List.count_pos_iff.mp hPosW
  unfold wireWriters at hInWriters
  rw [Array.toList_append, ← hgEdges_tgts_flatten h hv] at hInWriters
  rcases List.mem_append.mp hInWriters with hS | hT
  · exact List.mem_append_left _ hS
  · obtain ⟨e, he, hpT⟩ := List.mem_flatMap.mp hT
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(e, e.2), List.mem_map_of_mem he, hpT⟩)

private theorem lower_finalize_agrees (a : Ty S) (C : CommRingModel a.denote)
    (Φ : List (Ty S × SecrecyLabel)) (D : List (BindEntry S))
    (compile : List Nat → List Nat → Lowering.Build a.denote Nat)
    (h : DiffGraph a.denote) (hLower : Lowering.lower a Φ D compile = some h)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (pads : List a.denote) (resVal : a.denote)
    (commitPorts : List a.denote)
    (hCompile : ∀ (δIds : List Nat) (n : Nat),
      Φ.all (fun e => e.1 == a) = true →
      Lowering.allocDeltaPorts a D Φ.length = some (δIds, n) →
      ∀ (w : Nat) (g : DiffGraph a.denote),
        (compile (List.range Φ.length) δIds).run (packHg n (List.range n) [] []) = some (w, g) →
        let initList := encodePhiInputs a C.zero φ ++ encodeDeltaInputs a C.zero δ
        n = initList.length →
        BuildInv C (packHg n (List.range n) [] []) initList.toArray →
        PhiMatches a C initList.toArray φ (List.range Φ.length) →
        DeltaMatches a C initList.toArray δ δIds →
        ∃ vals' : Array a.denote,
          w < vals'.size ∧
          vals'.getD w C.zero = resVal ∧
          (g.s.table.toList).map (fun i => vals'.getD i C.zero) = initList ++ pads ∧
          (g.t.table.toList).map (fun i => vals'.getD i C.zero) = commitPorts ∧
          BuildInv C g vals') :
    ∃ ys : Array a.denote,
      evalCsrDag C h (encodeOpticInputs a C.zero φ δ pads) = some ys ∧
      ys.toList = resVal :: commitPorts ∧
      ys[0]? = some resVal := by
  unfold Lowering.lower at hLower
  obtain ⟨_, hGuardPhi, hLower⟩ := Option.bind_eq_some_iff.mp hLower
  have hPhiAll : Φ.all (fun e => e.1 == a) = true := by
    unfold guard at hGuardPhi; split at hGuardPhi <;> first | assumption | contradiction
  obtain ⟨⟨δIds, n⟩, hAlloc, hLower⟩ := Option.bind_eq_some_iff.mp hLower
  obtain ⟨⟨w, g⟩, hRun, hLower⟩ := Option.bind_eq_some_iff.mp hLower
  obtain ⟨h', hCopies, hLower⟩ := Option.bind_eq_some_iff.mp hLower
  obtain ⟨_, hGuardReady, hRet⟩ := Option.bind_eq_some_iff.mp hLower
  cases Option.some.inj hRet
  have hReady : Lowering.hgScheduleReady h = true := by
    unfold guard at hGuardReady; split at hGuardReady <;> first | assumption | contradiction
  let phiList := encodePhiInputs a C.zero φ
  let deltaList := encodeDeltaInputs a C.zero δ
  let initList := phiList ++ deltaList
  have hPhiLen : phiList.length = Φ.length := encodePhiInputs_length a C.zero φ
  obtain ⟨hnEq, hDeltaM⟩ :=
    deltaMatches_init a C δ phiList δIds n (hPhiLen.symm ▸ hAlloc)
  have hInitLen : n = initList.length := by rw [List.length_append]; exact hnEq
  have hPhiM : PhiMatches a C initList.toArray φ (List.range Φ.length) := by
    rw [List.range_eq_range']
    have h0 := phiMatches_init a C φ [] deltaList hPhiAll
    simpa only [List.nil_append, List.length_nil] using h0
  have hInitInv : BuildInv C (packHg n (List.range n) [] []) initList.toArray := by
    refine ⟨by simp [packHg, hInitLen], rfl, rfl, rfl, rfl, ?_,
      fun _ hm => by simp [packHg] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by rw [hgEdges_pack] at hm; nomatch hm⟩
    intro i hi
    simp only [packHg, List.toList_toArray, List.mem_range] at hi
    rw [List.size_toArray, ← hInitLen]
    exact hi
  obtain ⟨vals', _, hwVal, hsMap, htMap, hInvG⟩ :=
    hCompile δIds n hPhiAll hAlloc w g hRun hInitLen hInitInv hPhiM hDeltaM
  let gPre : DiffGraph a.denote :=
    { g with
      s := ⟨g.s.table, g.w.size⟩, t := ⟨#[w] ++ g.t.table, g.w.size⟩
      hs := ⟨g.hs.lengths, ⟨g.hs.values.table, g.w.size⟩⟩
      ht := ⟨g.ht.lengths, ⟨g.ht.values.table, g.w.size⟩⟩ }
  obtain ⟨u, hSameS, hAgreeS, hMapT, hEdgesH⟩ :=
    explicitCopies_lift_solution C gPre h (fun i => vals'.getD i C.zero) hCopies hInvG.edgesOk
  have hInputsMap : h.s.table.toList.map u = (encodeOpticInputs a C.zero φ δ pads).toList := by
    rw [hSameS]
    dsimp only [gPre]
    rw [List.map_congr_left (fun i hi => hAgreeS i hi), hsMap]
    simp only [encodeOpticInputs, List.toList_toArray, List.append_assoc]
  have hInputsSize : (encodeOpticInputs a C.zero φ δ pads).size = h.s.table.size := by
    rw [← Array.length_toList, ← hInputsMap, List.length_map, Array.length_toList]
  obtain ⟨ys, hEval⟩ := hgScheduleReady_total C h _ hReady hInputsSize
  refine ⟨ys, hEval, ?_, ?_⟩
  · obtain ⟨vH, hvH, rfl⟩ := Option.map_eq_some_iff.mp hEval
    obtain ⟨order, _, hSolve⟩ := Option.bind_eq_some_iff.mp hvH
    have hMono : monogamousHypergraphOk h = true := explicitCopies_monogamous hCopies
    rw [List.toList_toArray]
    have hEqOut : h.t.table.toList.map vH = h.t.table.toList.map u := by
      apply List.map_congr_left
      intro p hp
      exact solveHg_unique C.zero (fun e : HgEdge a.denote => gate C e.1) h.w.size
        h.s.table.toList (encodeOpticInputs a C.zero φ δ pads).toList
        ((hgEdges h).map fun e => (e, e.2)) order vH u hSolve hInputsMap
        (fun e he => by obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact hEdgesH e₀ he₀)
        p (monogamous_output_is_written h hMono hp)
    rw [hEqOut, hMapT]
    dsimp only [gPre]
    rw [Array.toList_append, Array.toList, List.singleton_append, List.map_cons, hwVal, htMap]
  · obtain ⟨vH, hvH, rfl⟩ := Option.map_eq_some_iff.mp hEval
    obtain ⟨order, _, hSolve⟩ := Option.bind_eq_some_iff.mp hvH
    have hMono : monogamousHypergraphOk h = true := explicitCopies_monogamous hCopies
    have hEqOut : h.t.table.toList.map vH = resVal :: commitPorts := by
      have h1 : h.t.table.toList.map vH = h.t.table.toList.map u :=
        List.map_congr_left (fun p hp =>
          solveHg_unique C.zero (fun e : HgEdge a.denote => gate C e.1) h.w.size
            h.s.table.toList (encodeOpticInputs a C.zero φ δ pads).toList
            ((hgEdges h).map fun e => (e, e.2)) order vH u hSolve hInputsMap
            (fun e he => by obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact hEdgesH e₀ he₀)
            p (monogamous_output_is_written h hMono hp))
      rw [h1, hMapT]
      dsimp only [gPre]
      rw [Array.toList_append, Array.toList, List.singleton_append, List.map_cons, hwVal, htMap]
    rw [← Array.getElem?_toList, List.toList_toArray, hEqOut]
    rfl

private theorem lowerExpr_target_agrees (a : Ty S) (C : CommRingModel a.denote)
    (hTarget : SupportedTarget S a C)
    (e : Expr S Φ D a s) (g : DiffGraph a.denote)
    (hLower : Lowering.lower a Φ D (fun φIds δIds => Lowering.expr a C φIds δIds e) = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    evalCsrDag C g (encodeOpticInputs a C.zero φ δ []) = some #[evalExpr φ δ e] := by
  obtain ⟨ys, hEval, hList, _⟩ :=
    lower_finalize_agrees a C Φ D
      (fun φIds δIds => Lowering.expr a C φIds δIds e) g hLower
      φ δ [] (evalExpr φ δ e) []
      (fun δIds n _ _ w g₁ hRun hInitLen hInitInv hPhiM hDeltaM => by
        obtain ⟨vals', hwLt, hProj, hsEq, htEq, _, hOld, hInv'⟩ :=
          expr_spec hTarget φ (List.range Φ.length) e δ δIds hInitInv hPhiM hDeltaM hRun
        rw [projScalar_self a (evalExpr φ δ e)] at hProj
        refine ⟨vals', hwLt, (Option.some.inj hProj).symm, ?_, ?_, hInv'⟩
        · rw [hsEq, List.append_nil]
          simp only [packHg, List.toList_toArray]
          rw [List.map_congr_left (fun i hi =>
                hOld i (by rw [List.size_toArray, ← hInitLen]; exact List.mem_range.mp hi)),
              hInitLen]
          exact map_range_getD C.zero _
        · rw [htEq]; simp [packHg])
  exact hEval.trans (congrArg some (Array.toList_inj.mp hList))

private theorem lowerTerm_target_agrees (a : Ty S) (C : CommRingModel a.denote)
    (hTarget : SupportedTarget S a C)
    (t : Term S Φ D p q a s) (g : DiffGraph a.denote)
    (hLower : Lowering.lower a Φ D (fun φIds δIds => Lowering.term a C φIds δIds t) = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List a.denote) (hPads : pads.length = termPadCount t) :
    ∃ (v : a.denote) (st' : MachineState) (ys : Array a.denote),
      (evalSem φ δ st t).1 = .ok v st' ∧
      evalCsrDag C g (encodeOpticInputs a C.zero φ δ pads) = some ys ∧
      ys.toList = v :: evalCommitPorts a C φ δ st pads t ∧
      ys[0]? = some v := by
  have hUnf := hLower
  unfold Lowering.lower at hUnf
  obtain ⟨_, hGuardPhi, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  have hPhiAll : Φ.all (fun e => e.1 == a) = true := by
    unfold guard at hGuardPhi; split at hGuardPhi <;> first | assumption | contradiction
  obtain ⟨⟨δIds₀, n₀⟩, hAlloc₀, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  obtain ⟨⟨w₀, g₀⟩, hRun₀, _⟩ := Option.bind_eq_some_iff.mp hUnf
  let phiList := encodePhiInputs a C.zero φ
  let deltaList := encodeDeltaInputs a C.zero δ
  let initList := phiList ++ deltaList
  have hPhiLen : phiList.length = Φ.length := encodePhiInputs_length a C.zero φ
  obtain ⟨hnEq, hDeltaM₀⟩ :=
    deltaMatches_init a C δ phiList δIds₀ n₀ (hPhiLen.symm ▸ hAlloc₀)
  have hInitLen₀ : n₀ = initList.length := by rw [List.length_append]; exact hnEq
  have hPhiM₀ : PhiMatches a C initList.toArray φ (List.range Φ.length) := by
    rw [List.range_eq_range']
    have h0 := phiMatches_init a C φ [] deltaList hPhiAll
    simpa only [List.nil_append, List.length_nil] using h0
  have hInitInv₀ : BuildInv C (packHg n₀ (List.range n₀) [] []) initList.toArray := by
    refine ⟨by simp [packHg, hInitLen₀], rfl, rfl, rfl, rfl, ?_,
      fun _ hm => by simp [packHg] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by rw [hgEdges_pack] at hm; nomatch hm⟩
    intro i hi
    simp only [packHg, List.toList_toArray, List.mem_range] at hi
    rw [List.size_toArray, ← hInitLen₀]
    exact hi
  obtain ⟨v, st', vals₀, hEvalSem, hw₀Lt, hProj₀, hs₀, ht₀, _, _, hInv₀⟩ :=
    term_spec hTarget t φ δ st pads (List.range Φ.length) δIds₀ hPads
      hInitInv₀ hPhiM₀ hDeltaM₀ hRun₀
  rw [projScalar_self a v] at hProj₀
  obtain ⟨ys, hCsr, hList, hPort0⟩ :=
    lower_finalize_agrees a C Φ D
      (fun φIds δIds => Lowering.term a C φIds δIds t) g hLower
      φ δ pads v (evalCommitPorts a C φ δ st pads t)
      (fun δIds n _ hAlloc w g₁ hRun _ _ _ _ => by
        rw [hAlloc₀] at hAlloc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hAlloc)
        rw [hRun₀] at hRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRun)
        refine ⟨vals₀, hw₀Lt, (Option.some.inj hProj₀).symm, ?_, ?_, hInv₀⟩
        · rw [hs₀]
          simp only [packHg, List.toList_toArray, hInitLen₀]
          rw [map_range_getD C.zero initList]
        · rw [ht₀]
          simp [packHg])
  exact ⟨v, st', ys, hEvalSem, hCsr, hList, hPort0⟩

/-- **Forward Value Agreement for `lowerExpr` (`lowerExpr_evalExpr_agrees`):**
Whenever `lowerExpr r e = some g`, evaluating `evalCsrDag (S.ring r) g` on the encoded `(Φ, live Δ)`
input array succeeds and returns `#[evalExpr φ δ e]`. -/
theorem lowerExpr_evalExpr_agrees (r : S.Regime)
    (e : Expr S Φ D (.alg r) s) (g : DiffGraph (S.Carrier r))
    (hLower : lowerExpr r e = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    evalCsrDag (S.ring r) g (encodeOpticInputs (.alg r) (S.ring r).zero φ δ []) =
      some #[evalExpr φ δ e] :=
  lowerExpr_target_agrees (.alg r) (S.ring r) (.alg r) e g hLower φ δ

/-- **Forward Value & Commitment Agreement for `lowerTerm` (`lowerTerm_evalSem_agrees`):**
Whenever `lowerTerm r t = some g`, for every `φ : PhiEnv Φ`, `δ : DeltaEnv D`, `st : MachineState`,
and `pads` of length `termPadCount t`, `(evalSem φ δ st t).1` returns `.ok v st'` and
`evalCsrDag (S.ring r) g` returns `some ys` whose port `0` is `v` and whose remaining ports equal
`evalCommitPorts (.alg r) (S.ring r) φ δ st pads t`. -/
theorem lowerTerm_evalSem_agrees (r : S.Regime)
    (t : Term S Φ D p q (.alg r) s) (g : DiffGraph (S.Carrier r))
    (hLower : lowerTerm r t = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List (S.Carrier r)) (hPads : pads.length = termPadCount t) :
    ∃ (v : S.Carrier r) (st' : MachineState) (ys : Array (S.Carrier r)),
      (evalSem φ δ st t).1 = .ok v st' ∧
      evalCsrDag (S.ring r) g (encodeOpticInputs (.alg r) (S.ring r).zero φ δ pads) = some ys ∧
      ys.toList = v :: evalCommitPorts (.alg r) (S.ring r) φ δ st pads t ∧
      ys[0]? = some v :=
  lowerTerm_target_agrees (.alg r) (S.ring r) (.alg r) t g hLower φ δ st pads hPads

/-- **Forward Value & Commitment Agreement for `lowerWord` (`lowerWord_evalSem_agrees`):**
Whenever `lowerWord t = some g`, for every `φ : PhiEnv Φ`, `δ : DeltaEnv D`, `st : MachineState`,
and `pads` of length `termPadCount t`, `(evalSem φ δ st t).1` returns `.ok v st'` and
`evalCsrDag bv64RingModel g` returns `some ys` whose port `0` is `v` and whose remaining ports equal
`evalCommitPorts (.word 64) bv64RingModel φ δ st pads t`. -/
theorem lowerWord_evalSem_agrees
    (t : Term S Φ D p q (.word 64) s) (g : DiffGraph (BitVec 64))
    (hLower : lowerWord t = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List (BitVec 64)) (hPads : pads.length = termPadCount t) :
    ∃ (v : BitVec 64) (st' : MachineState) (ys : Array (BitVec 64)),
      (evalSem φ δ st t).1 = .ok v st' ∧
      evalCsrDag Aurora.Target.Circt.bv64RingModel g
        (encodeOpticInputs (.word 64) 0#64 φ δ pads) = some ys ∧
      ys.toList = v :: evalCommitPorts (.word 64) Aurora.Target.Circt.bv64RingModel φ δ st pads t ∧
      ys[0]? = some v :=
  lowerTerm_target_agrees (.word 64) Aurora.Target.Circt.bv64RingModel .word64 t g hLower φ δ st pads hPads

/-- **Surface Optic `evalSem` Agreement (`lowerSurfTerm_evalSem_agrees`):**
When `lowerSurfTerm r φScope t = some g`, elaborating `t` succeeds at sort `.alg r` and
`evalCsrDag (stdAlgSig.ring r) g` returns `some ys` whose port `0` equals the `evalSem` value. -/
theorem lowerSurfTerm_evalSem_agrees (r : StdRegime) (φScope : Core.PhiScope) (t : Core.SurfTerm)
    (g : DiffGraph (stdAlgSig.Carrier r))
    (hSurf : lowerSurfTerm r φScope t = some g)
    (φ : PhiEnv (Core.phiCtxOf φScope)) (st : MachineState) :
    ∃ (e : Core.ElaboratedTerm (Core.phiCtxOf φScope)) (hTy : e.ty.toCore = .alg r),
      Core.elabSurfTerm φScope t = .ok e ∧
      ∀ (pads : List (stdAlgSig.Carrier r)),
        pads.length = termPadCount e.term →
        ∃ (v : e.ty.toCore.denote) (st' : MachineState) (ys : Array (stdAlgSig.Carrier r)),
          (evalSem φ .nil st e.term).1 = .ok v st' ∧
          evalCsrDag (stdAlgSig.ring r) g
            (encodeOpticInputs (S := stdAlgSig) (.alg r) (stdAlgSig.ring r).zero φ .nil pads) =
            some ys ∧
          ys[0]? = some (hTy ▸ v) := by
  unfold lowerSurfTerm at hSurf
  obtain ⟨e, hElabOpt, hSurf⟩ := Option.bind_eq_some_iff.mp hSurf
  have hElab : Core.elabSurfTerm φScope t = .ok e := by
    cases hE : Core.elabSurfTerm φScope t with
    | error _ => rw [hE] at hElabOpt; cases hElabOpt
    | ok e₀ => rw [hE] at hElabOpt; exact congrArg Except.ok (Option.some.inj hElabOpt)
  obtain ⟨_, hGuard, hLow⟩ := Option.bind_eq_some_iff.mp hSurf
  have hTy : e.ty.toCore = .alg r := by
    unfold guard at hGuard; split at hGuard
    · next hB => exact eq_of_beq hB
    · contradiction
  refine ⟨e, hTy, hElab, fun pads hPads => ?_⟩
  cases e with
  | mk eTy eSec pIn pOut hPh eTerm =>
    dsimp only at hTy hLow hPads ⊢
    cases eTy with
    | alg r₀ =>
      have hr : r₀ = r := Ty.alg.inj hTy
      subst hr
      obtain ⟨v, st', ys, hSem, hCsr, _, hPort0⟩ :=
        lowerTerm_evalSem_agrees (S := stdAlgSig) r₀ eTerm g hLow φ .nil st pads hPads
      exact ⟨v, st', ys, hSem, hCsr, hPort0⟩
    | unit | bool | word64 | addr | cap | prod _ _ | sum _ _ | downPos _ | upNeg _ | coCut _ _ =>
      cases hTy

/-- Closed concrete `GF2_64` term witness exercising `letNeed` sharing + blinded `shiftCommit`
masking, establishing non-vacuity of `lowerTerm_evalSem_agrees`. -/
@[expose] def opticMaskedSquareTerm :
    Term stdAlgSig [(.alg .gf2_64, .pub)] [] 0 0 (.alg .gf2_64) .hid :=
  .letNeed (secA := .pub) .omega ⟨⟨by decide, by decide⟩, by decide⟩ .nil
    (.phiVar (.here rfl) .nil)
    (.shiftCommit (secA := .pub) .blindedTwoParty 7 .lin ⟨by decide, by decide⟩
      (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) .nil)
      (.algBin .mul
        (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) .nil)
        (.deltaVar (.here (by decide) rfl .nil))
        (.deltaVar (.here (by decide) rfl .nil)))
      (.ret (Nat.le_refl 0)
        (.algBin .add
          (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide)
            (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
          (.readCommitted (.deltaVar (.here (by decide) (by decide) (.cons (by decide) .nil))))
          (.deltaVar (.there (by decide) (.here (by decide) (by decide) .nil))))))

theorem opticMaskedSquare_lower_witness :
    (lowerTerm (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm).isSome = true ∧
    termPadCount opticMaskedSquareTerm = 1 :=
  ⟨by decide +kernel, rfl⟩

/-! ## End-to-End Secrecy-Partitioned `OpticVerifier` → `ProvableCircuit` Bridge
(`compileSurfaceTermToCircuit`) -/

/-- Total number of `shiftCommit` ports emitted by a lowered term. -/
@[expose] def termCommitCount :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {p q : Nat} → {t : Ty S} → {s : SecrecyLabel} → Term S Φ D p q t s → Nat
  | _, _, _, _, _, _, .ret _ _ => 0
  | _, _, _, _, _, _, .letNeed _ _ _ _ k => termCommitCount k
  | _, _, _, _, _, _, .letPhi _ rhs k => termCommitCount rhs + termCommitCount k
  | _, _, _, _, _, _, .shiftCommit _ _ _ _ _ _ k => 1 + termCommitCount k
  | _, _, _, _, _, _, _ => 0
termination_by structural _ _ _ _ _ _ t => t

/-- Secrecy mask (`true` = `.pub`, `false` = `.hid`) for `Φ` ports in declaration order. -/
@[expose] def phiPortIsPub (Φ : List (Ty S × SecrecyLabel)) : List Bool :=
  Φ.map fun e => e.2 == .pub

/-- Secrecy mask (`true` = `.pub`, `false` = `.hid`) for live (`grade != .zero`) `Δ` ports. -/
@[expose] def deltaPortIsPub : List (BindEntry S) → List Bool
  | [] => []
  | d :: ds =>
    if d.grade == .zero then deltaPortIsPub ds
    else (d.sec == .pub) :: deltaPortIsPub ds

/-- Full input-port secrecy mask for a lowered `DiffGraph`:
- `.pub`-labeled `Φ` and live `.pub`-labeled `Δ` ports are `true` (`pubInputs`);
- `.hid`-labeled `Φ` and live `.hid`-labeled `Δ` ports are `false` (`privWires`);
- **every** `shiftCommit` OTP blinding `pad` port is `false` (`privWires` — **zero** pad words
  ever enter `pubInputs`!). -/
@[expose] def opticInputPortIsPub (Φ : List (Ty S × SecrecyLabel))
    (D : List (BindEntry S)) (padCount : Nat) : List Bool :=
  phiPortIsPub Φ ++ deltaPortIsPub D ++ List.replicate padCount false

/-- Output-port public pinning mask:
- Return port `0` (`y[0]`) is pinned in public rows **iff** `retSec == .pub` (left unpinned when
  `retSec = .hid` so hidden return values never leak in `c.rows`!);
- All `commitCount` committed transcript ports (`evalCommitPorts` / `evalCommitPortsXor`, which are
  already OTP-masked `val + pad` for blinded commitments) are pinned (`true`). -/
@[expose] def opticOutputPinMask (retSec : SecrecyLabel) (commitCount : Nat) : List Bool :=
  (retSec == .pub) :: List.replicate commitCount true

/-- Expected public output vector for a term of return secrecy `retSec`:
`retVal :: commits` when `retSec = .pub`, and `commits` alone when `retSec = .hid`. -/
@[expose] def expectedPublicOutputs {R : Type} (retSec : SecrecyLabel)
    (retVal : R) (commits : List R) : List R :=
  if retSec == .pub then retVal :: commits else commits

/-- Extract **only** `.pub`-labeled `Φ` values in declaration order (`0` `.hid` values!). -/
@[expose] def encodePubPhiInputs (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → List a.denote
  | [], .nil => []
  | (ty, .pub) :: _, .cons x rest =>
    (projScalar a ty x).getD default :: encodePubPhiInputs a default rest
  | (_, .hid) :: _, .cons _ rest =>
    encodePubPhiInputs a default rest

/-- Extract **only** `.hid`-labeled `Φ` values in declaration order (allocated in `privWires`). -/
@[expose] def encodeHidPhiInputs (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → List a.denote
  | [], .nil => []
  | (_, .pub) :: _, .cons _ rest =>
    encodeHidPhiInputs a default rest
  | (ty, .hid) :: _, .cons x rest =>
    (projScalar a ty x).getD default :: encodeHidPhiInputs a default rest

/-- Extract **only** live `.pub`-labeled `Δ` values in declaration order (`0` `.hid` values!). -/
@[expose] def encodePubDeltaInputs (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → DeltaEnv D → List a.denote
  | [], .nil => []
  | entry :: _, .cons x rest =>
    if h : (entry.grade == .zero) = true then
      encodePubDeltaInputs a default rest
    else if entry.sec == .pub then
      (projScalar a entry.ty (extractEntryVal h x)).getD default ::
        encodePubDeltaInputs a default rest
    else
      encodePubDeltaInputs a default rest

/-- Extract **only** live `.hid`-labeled `Δ` values in declaration order (allocated in `privWires`). -/
@[expose] def encodeHidDeltaInputs (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → DeltaEnv D → List a.denote
  | [], .nil => []
  | entry :: _, .cons x rest =>
    if h : (entry.grade == .zero) = true then
      encodeHidDeltaInputs a default rest
    else if entry.sec == .pub then
      encodeHidDeltaInputs a default rest
    else
      (projScalar a entry.ty (extractEntryVal h x)).getD default ::
        encodeHidDeltaInputs a default rest

/-- Public circuit input vector `pubInputs` (`encodePubOpticInputs`):
contains **exclusively** `.pub` `Φ` ports and live `.pub` `Δ` ports — taking **no** `pads`
argument and exposing **zero** `.hid` inputs and **zero** OTP pad words! -/
@[expose] def encodePubOpticInputs (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) : Array a.denote :=
  (encodePubPhiInputs a default φ ++ encodePubDeltaInputs a default δ).toArray

/-- Private input prefix placed at `privWires[0 .. numPrivIn - 1]` prior to `.mul` gate wires:
contains all `.hid` `Φ` ports, all live `.hid` `Δ` ports, and all `shiftCommit` OTP `pads`. -/
@[expose] def encodePrivOpticInputs (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (pads : List a.denote) : List a.denote :=
  encodeHidPhiInputs a default φ ++ encodeHidDeltaInputs a default δ ++ pads

private theorem encodePubPhiInputs_eq_select (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) →
    encodePubPhiInputs a default φ =
      Aurora.Proof.ProvableCircuit.Csr.selectByMask true (phiPortIsPub Φ)
        (encodePhiInputs a default φ)
  | [], .nil => rfl
  | (_, .pub) :: _, .cons _ rest =>
    congrArg (_ :: ·) (encodePubPhiInputs_eq_select a default rest)
  | (_, .hid) :: _, .cons _ rest =>
    encodePubPhiInputs_eq_select a default rest

private theorem encodeHidPhiInputs_eq_select (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) →
    encodeHidPhiInputs a default φ =
      Aurora.Proof.ProvableCircuit.Csr.selectByMask false (phiPortIsPub Φ)
        (encodePhiInputs a default φ)
  | [], .nil => rfl
  | (_, .pub) :: _, .cons _ rest =>
    encodeHidPhiInputs_eq_select a default rest
  | (_, .hid) :: _, .cons _ rest =>
    congrArg (_ :: ·) (encodeHidPhiInputs_eq_select a default rest)

private theorem encodePubDeltaInputs_eq_select (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → (δ : DeltaEnv D) →
    encodePubDeltaInputs a default δ =
      Aurora.Proof.ProvableCircuit.Csr.selectByMask true (deltaPortIsPub D)
        (encodeDeltaInputs a default δ)
  | [], .nil => rfl
  | entry :: _, .cons _ rest => by
    rw [encodePubDeltaInputs, encodeDeltaInputs, deltaPortIsPub]
    by_cases hz : (entry.grade == .zero) = true
    · rw [dite_eq_left hz, dite_eq_left hz, ite_eq_left hz]
      exact encodePubDeltaInputs_eq_select a default rest
    · rw [dite_eq_right hz, dite_eq_right hz, ite_eq_right hz]
      cases entry.sec with
      | pub => exact congrArg (_ :: ·) (encodePubDeltaInputs_eq_select a default rest)
      | hid => exact encodePubDeltaInputs_eq_select a default rest

private theorem encodeHidDeltaInputs_eq_select (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → (δ : DeltaEnv D) →
    encodeHidDeltaInputs a default δ =
      Aurora.Proof.ProvableCircuit.Csr.selectByMask false (deltaPortIsPub D)
        (encodeDeltaInputs a default δ)
  | [], .nil => rfl
  | entry :: _, .cons _ rest => by
    rw [encodeHidDeltaInputs, encodeDeltaInputs, deltaPortIsPub]
    by_cases hz : (entry.grade == .zero) = true
    · rw [dite_eq_left hz, dite_eq_left hz, ite_eq_left hz]
      exact encodeHidDeltaInputs_eq_select a default rest
    · rw [dite_eq_right hz, dite_eq_right hz, ite_eq_right hz]
      cases entry.sec with
      | pub => exact encodeHidDeltaInputs_eq_select a default rest
      | hid => exact congrArg (_ :: ·) (encodeHidDeltaInputs_eq_select a default rest)

private theorem selectByMask_append {α : Type} (keep : Bool) :
    (m₁ m₂ : List Bool) → (xs₁ xs₂ : List α) →
    m₁.length = xs₁.length →
    Aurora.Proof.ProvableCircuit.Csr.selectByMask keep (m₁ ++ m₂) (xs₁ ++ xs₂) =
      Aurora.Proof.ProvableCircuit.Csr.selectByMask keep m₁ xs₁ ++
        Aurora.Proof.ProvableCircuit.Csr.selectByMask keep m₂ xs₂
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by cases h
  | b :: bs, m₂, x :: xs, xs₂, h => by
    dsimp only [List.cons_append, Aurora.Proof.ProvableCircuit.Csr.selectByMask]
    cases b == keep with
    | true =>
      simp only [↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) (selectByMask_append keep bs m₂ xs xs₂ (Nat.succ.inj h))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact selectByMask_append keep bs m₂ xs xs₂ (Nat.succ.inj h)

private theorem selectByMask_replicate_same {α : Type} (b : Bool) :
    (xs : List α) →
    Aurora.Proof.ProvableCircuit.Csr.selectByMask b (List.replicate xs.length b) xs = xs
  | [] => rfl
  | x :: xs => by
    dsimp only [List.length_cons, List.replicate_succ,
      Aurora.Proof.ProvableCircuit.Csr.selectByMask]
    rw [beq_self_eq_true]
    exact congrArg (x :: ·) (selectByMask_replicate_same b xs)

private theorem selectByMask_replicate_diff {α : Type} :
    (xs : List α) →
    Aurora.Proof.ProvableCircuit.Csr.selectByMask true (List.replicate xs.length false) xs = []
  | [] => rfl
  | _ :: xs => selectByMask_replicate_diff xs

private theorem deltaPortIsPub_length_eq_encode (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → (δ : DeltaEnv D) →
    (deltaPortIsPub D).length = (encodeDeltaInputs a default δ).length
  | [], .nil => rfl
  | entry :: rest, .cons _ δRest => by
    rw [deltaPortIsPub, encodeDeltaInputs]
    by_cases hz : (entry.grade == .zero) = true
    · rw [dite_eq_left hz, ite_eq_left hz]
      exact deltaPortIsPub_length_eq_encode a default δRest
    · rw [dite_eq_right hz, ite_eq_right hz]
      exact congrArg Nat.succ (deltaPortIsPub_length_eq_encode a default δRest)

private theorem encodePubPhiInputs_length (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) →
    (encodePubPhiInputs a default φ).length = (phiPortIsPub Φ).count true := by
  intro Φ φ
  rw [encodePubPhiInputs_eq_select]
  apply Aurora.Proof.ProvableCircuit.Csr.selectByMask_length
  rw [phiPortIsPub, List.length_map, encodePhiInputs_length]

private theorem encodePubDeltaInputs_length (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → (δ : DeltaEnv D) →
    (encodePubDeltaInputs a default δ).length = (deltaPortIsPub D).count true := by
  intro D δ
  rw [encodePubDeltaInputs_eq_select]
  exact Aurora.Proof.ProvableCircuit.Csr.selectByMask_length true _ _
    (deltaPortIsPub_length_eq_encode a default δ)

private theorem encodePubOpticInputs_size (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    (encodePubOpticInputs a default φ δ).size =
      (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true := by
  rw [encodePubOpticInputs, List.size_toArray, List.length_append,
      encodePubPhiInputs_length, encodePubDeltaInputs_length]

private theorem selectByMask_encodeOpticInputs (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (pads : List a.denote) :
    let mask := opticInputPortIsPub Φ D pads.length
    let full := (encodeOpticInputs a default φ δ pads).toList
    Aurora.Proof.ProvableCircuit.Csr.selectByMask true mask full =
      (encodePubOpticInputs a default φ δ).toList ∧
    Aurora.Proof.ProvableCircuit.Csr.selectByMask false mask full =
      encodePrivOpticInputs a default φ δ pads := by
  intro mask full
  have hPhiLen : (phiPortIsPub Φ).length = (encodePhiInputs a default φ).length := by
    rw [phiPortIsPub, List.length_map, encodePhiInputs_length]
  have hDelLen : (deltaPortIsPub D).length = (encodeDeltaInputs a default δ).length :=
    deltaPortIsPub_length_eq_encode a default δ
  have hInitLen :
      (phiPortIsPub Φ ++ deltaPortIsPub D).length =
        (encodePhiInputs a default φ ++ encodeDeltaInputs a default δ).length := by
    rw [List.length_append, List.length_append, hPhiLen, hDelLen]
  dsimp only [mask, full, opticInputPortIsPub, encodeOpticInputs,
    encodePubOpticInputs, encodePrivOpticInputs]
  refine ⟨?_, ?_⟩
  · rw [selectByMask_append true _ _ _ _ hInitLen,
        selectByMask_append true _ _ _ _ hPhiLen,
        selectByMask_replicate_diff pads, List.append_nil,
        ← encodePubPhiInputs_eq_select, ← encodePubDeltaInputs_eq_select]
  · rw [selectByMask_append false _ _ _ _ hInitLen,
        selectByMask_append false _ _ _ _ hPhiLen,
        selectByMask_replicate_same false pads,
        ← encodeHidPhiInputs_eq_select, ← encodeHidDeltaInputs_eq_select]

private theorem encodePubPhiInputs_congr_pubEq (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} → (φ₁ φ₂ : PhiEnv Φ) →
    PhiPubEq φ₁ φ₂ →
    encodePubPhiInputs a default φ₁ = encodePubPhiInputs a default φ₂
  | [], .nil, .nil, _ => rfl
  | (_, .pub) :: _, .cons _ r₁, .cons _ r₂, hp => by
    obtain ⟨hEq, hRest⟩ := hp
    subst hEq
    exact congrArg (_ :: ·) (encodePubPhiInputs_congr_pubEq a default r₁ r₂ hRest)
  | (_, .hid) :: _, .cons _ r₁, .cons _ r₂, hRest =>
    encodePubPhiInputs_congr_pubEq a default r₁ r₂ hRest

private theorem encodePubDeltaInputs_congr_pubEq (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} → (δ₁ δ₂ : DeltaEnv D) →
    DeltaPubEq δ₁ δ₂ →
    encodePubDeltaInputs a default δ₁ = encodePubDeltaInputs a default δ₂
  | [], .nil, .nil, _ => rfl
  | ⟨ty, g, .pub⟩ :: _, .cons _ r₁, .cons _ r₂, hd => by
    obtain ⟨hEq, hRest⟩ := hd
    subst hEq
    rw [encodePubDeltaInputs, encodePubDeltaInputs,
        encodePubDeltaInputs_congr_pubEq a default r₁ r₂ hRest]
  | ⟨ty, g, .hid⟩ :: _, .cons _ r₁, .cons _ r₂, hRest => by
    have hF : (SecrecyLabel.hid == .pub) = false := rfl
    simp only [encodePubDeltaInputs, hF, Bool.false_eq_true, ↓reduceIte,
      encodePubDeltaInputs_congr_pubEq a default r₁ r₂ hRest]

private theorem encodePubOpticInputs_congr_pubEq (a : Ty S) (default : a.denote)
    {φ₁ φ₂ : PhiEnv Φ} {δ₁ δ₂ : DeltaEnv D}
    (hp : PhiPubEq φ₁ φ₂) (hd : DeltaPubEq δ₁ δ₂) :
    encodePubOpticInputs a default φ₁ δ₁ = encodePubOpticInputs a default φ₂ δ₂ := by
  unfold encodePubOpticInputs
  rw [encodePubPhiInputs_congr_pubEq a default φ₁ φ₂ hp,
      encodePubDeltaInputs_congr_pubEq a default δ₁ δ₂ hd]

/-- Replace `.hid` entries of `φ` with values extracted from `privWires`, keeping `.pub` entries intact. -/
@[expose] def patchHidPhi (a : Ty S) :
    {Φ : List (Ty S × SecrecyLabel)} →
    (hAll : Φ.all (fun e => e.1 == a) = true) →
    PhiEnv Φ → List a.denote → PhiEnv Φ
  | [], _, .nil, _ => .nil
  | (_, .pub) :: _, hAll, .cons x φRest, vals =>
    .cons x (patchHidPhi a (Bool.and_eq_true_iff.mp hAll).2 φRest vals)
  | (ty, .hid) :: _, hAll, .cons x φRest, vals =>
    have hTy : ty = a := eq_of_beq (Bool.and_eq_true_iff.mp hAll).1
    match vals with
    | [] => .cons x (patchHidPhi a (Bool.and_eq_true_iff.mp hAll).2 φRest [])
    | v :: vs => .cons (hTy ▸ v) (patchHidPhi a (Bool.and_eq_true_iff.mp hAll).2 φRest vs)

private theorem patchHidPhi_spec (a : Ty S) (default : a.denote) :
    {Φ : List (Ty S × SecrecyLabel)} →
    (hAll : Φ.all (fun e => e.1 == a) = true) →
    (φ : PhiEnv Φ) → (vals : List a.denote) →
    (hLen : vals.length = (phiPortIsPub Φ).count false) →
    let φ' := patchHidPhi a hAll φ vals
    PhiPubEq φ φ' ∧
    encodeHidPhiInputs a default φ' = vals
  | [], _, .nil, [], _ => ⟨trivial, rfl⟩
  | [], _, .nil, _ :: _, hLen => by cases hLen
  | (_, .pub) :: rest, hAll, .cons _ φRest, vals, hLen => by
    change vals.length = List.count false (true :: phiPortIsPub rest) at hLen
    rw [List.count_cons_of_ne (by decide)] at hLen
    obtain ⟨hPub, hHid⟩ := patchHidPhi_spec a default (Bool.and_eq_true_iff.mp hAll).2 φRest vals hLen
    exact ⟨⟨rfl, hPub⟩, hHid⟩
  | (_, .hid) :: rest, _, .cons _ _, [], hLen => by
    change 0 = List.count false (false :: phiPortIsPub rest) at hLen
    rw [List.count_cons_self] at hLen
    cases hLen
  | (ty, .hid) :: rest, hAll, .cons _ φRest, v :: vs, hLen => by
    change vs.length + 1 = List.count false (false :: phiPortIsPub rest) at hLen
    rw [List.count_cons_self] at hLen
    have hTy : ty = a := eq_of_beq (Bool.and_eq_true_iff.mp hAll).1
    obtain ⟨hPub, hHid⟩ :=
      patchHidPhi_spec a default (Bool.and_eq_true_iff.mp hAll).2 φRest vs (Nat.succ.inj hLen)
    refine ⟨hPub, ?_⟩
    subst ty
    change (projScalar a a v).getD default ::
      encodeHidPhiInputs a default (patchHidPhi a (Bool.and_eq_true_iff.mp hAll).2 φRest vs) = v :: vs
    rw [projScalar_self, Option.getD_some, hHid]

@[expose] def LiveDeltaAllSort (a : Ty S) : List (BindEntry S) → Prop
  | [] => True
  | d :: ds => (¬ ((d.grade == .zero) = true) → d.ty = a) ∧ LiveDeltaAllSort a ds

private theorem liveDeltaAllSort_of_alloc (a : Ty S) :
    (D : List (BindEntry S)) → (n : Nat) → {res : List Nat × Nat} →
    Lowering.allocDeltaPorts a D n = some res →
    LiveDeltaAllSort a D
  | [], _, _, _ => trivial
  | d :: ds, n, _, hAlloc => by
    dsimp only [Lowering.allocDeltaPorts] at hAlloc
    by_cases hz : (d.grade == .zero) = true
    · have hBne : (d.grade != .zero) = false := by rw [bne, hz]; rfl
      rw [hBne] at hAlloc
      simp only [Bool.false_eq_true, ↓reduceIte] at hAlloc
      obtain ⟨_, hRec, _⟩ := Option.bind_eq_some_iff.mp hAlloc
      exact ⟨fun hNot => False.elim (hNot hz), liveDeltaAllSort_of_alloc a ds n hRec⟩
    · have hzf : (d.grade == .zero) = false := Bool.eq_false_iff.mpr hz
      have hBne : (d.grade != .zero) = true := by rw [bne, hzf]; rfl
      rw [hBne] at hAlloc
      simp only [↓reduceIte] at hAlloc
      obtain ⟨_, hGuard, hRest⟩ := Option.bind_eq_some_iff.mp hAlloc
      have hTy : d.ty = a := by
        unfold guard at hGuard
        split at hGuard
        · next hOk => exact eq_of_beq (Bool.and_eq_true_iff.mp hOk).1
        · contradiction
      obtain ⟨_, hRec, _⟩ := Option.bind_eq_some_iff.mp hRest
      exact ⟨fun _ => hTy, liveDeltaAllSort_of_alloc a ds (n + 1) hRec⟩

/-- Replace live `.hid` entries of `δ` with values extracted from `privWires`, keeping `.pub` and
`.zero` entries intact. -/
@[expose] def patchHidDelta (a : Ty S) :
    {D : List (BindEntry S)} →
    LiveDeltaAllSort a D →
    DeltaEnv D → List a.denote → DeltaEnv D
  | [], _, .nil, _ => .nil
  | ⟨_, _, .pub⟩ :: _, hSort, .cons x δRest, vals =>
    .cons x (patchHidDelta a hSort.2 δRest vals)
  | ⟨ty, g, .hid⟩ :: _, hSort, .cons x δRest, vals =>
    if hz : (g == .zero) = true then
      .cons x (patchHidDelta a hSort.2 δRest vals)
    else
      have hTy : ty = a := hSort.1 hz
      match vals with
      | [] => .cons x (patchHidDelta a hSort.2 δRest [])
      | v :: vs =>
        .cons (mkEntryVal (ty := ty) (sec := .hid) g (hTy ▸ v))
          (patchHidDelta a hSort.2 δRest vs)

private theorem patchHidDelta_spec (a : Ty S) (default : a.denote) :
    {D : List (BindEntry S)} →
    (hSort : LiveDeltaAllSort a D) →
    (δ : DeltaEnv D) → (vals : List a.denote) →
    (hLen : vals.length = (deltaPortIsPub D).count false) →
    let δ' := patchHidDelta a hSort δ vals
    DeltaPubEq δ δ' ∧
    encodeHidDeltaInputs a default δ' = vals
  | [], _, .nil, [], _ => ⟨trivial, rfl⟩
  | [], _, .nil, _ :: _, hLen => by cases hLen
  | ⟨_, g, .pub⟩ :: rest, hSort, .cons _ δRest, vals, hLen => by
    have hRest : vals.length = (deltaPortIsPub rest).count false := by
      rw [deltaPortIsPub] at hLen
      split at hLen
      · exact hLen
      · change vals.length = List.count false (true :: deltaPortIsPub rest) at hLen
        rwa [List.count_cons_of_ne (by decide)] at hLen
    obtain ⟨hPub, hHid⟩ := patchHidDelta_spec a default hSort.2 δRest vals hRest
    refine ⟨⟨rfl, hPub⟩, ?_⟩
    rw [patchHidDelta, encodeHidDeltaInputs]
    split <;> exact hHid
  | ⟨ty, g, .hid⟩ :: rest, hSort, .cons _ δRest, vals, hLen => by
    rw [deltaPortIsPub] at hLen
    dsimp only
    by_cases hz : (g == .zero) = true
    · rw [ite_eq_left hz] at hLen
      obtain ⟨hPub, hHid⟩ := patchHidDelta_spec a default hSort.2 δRest vals hLen
      rw [patchHidDelta, dite_eq_left hz]
      refine ⟨hPub, ?_⟩
      rw [encodeHidDeltaInputs, dite_eq_left hz]
      exact hHid
    · rw [ite_eq_right hz] at hLen
      change vals.length = List.count false (false :: deltaPortIsPub rest) at hLen
      rw [List.count_cons_self] at hLen
      cases vals with
      | nil => cases hLen
      | cons v vs =>
        have hTy : ty = a := hSort.1 hz
        subst ty
        obtain ⟨hPub, hHid⟩ :=
          patchHidDelta_spec a default hSort.2 δRest vs (Nat.succ.inj hLen)
        rw [patchHidDelta, dite_eq_right hz]
        refine ⟨hPub, ?_⟩
        change encodeHidDeltaInputs a default
          (.cons (mkEntryVal (ty := a) (sec := .hid) g v) (patchHidDelta a hSort.2 δRest vs)) = v :: vs
        rw [encodeHidDeltaInputs, dite_eq_right hz]
        have hF : (SecrecyLabel.hid == .pub) = false := rfl
        rw [hF, ite_eq_right Bool.false_ne_true, extractEntryVal_mkEntryVal hz v,
            projScalar_self, Option.getD_some, hHid]

private theorem lower_context_sorts (a : Ty S)
    {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {compile : List Nat → List Nat → Lowering.Build a.denote Nat}
    {g : DiffGraph a.denote}
    (hLower : Lowering.lower a Φ D compile = some g) :
    Φ.all (fun e => e.1 == a) = true ∧ LiveDeltaAllSort a D := by
  unfold Lowering.lower at hLower
  obtain ⟨_, hGuard, hRest⟩ := Option.bind_eq_some_iff.mp hLower
  have hPhi : Φ.all (fun e => e.1 == a) = true := by
    unfold guard at hGuard; split at hGuard <;> first | assumption | contradiction
  obtain ⟨_, hAlloc, _⟩ := Option.bind_eq_some_iff.mp hRest
  exact ⟨hPhi, liveDeltaAllSort_of_alloc a D Φ.length hAlloc⟩

private theorem selectByMask_opticOutputPinMask {R : Type} (retSec : SecrecyLabel)
    (retVal : R) (commits : List R) :
    Aurora.Proof.ProvableCircuit.Csr.selectByMask true
      (opticOutputPinMask retSec commits.length) (retVal :: commits) =
      expectedPublicOutputs retSec retVal commits := by
  unfold opticOutputPinMask expectedPublicOutputs
  dsimp only [Aurora.Proof.ProvableCircuit.Csr.selectByMask]
  cases retSec == .pub with
  | true =>
    simp only [beq_self_eq_true, ↓reduceIte]
    exact congrArg (retVal :: ·) (selectByMask_replicate_same true commits)
  | false =>
    have hF : (false == true) = false := rfl
    rw [hF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact selectByMask_replicate_same true commits

private theorem count_replicate_false_true :
    (n : Nat) → (List.replicate n false).count true = 0
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.count_cons_of_ne (by decide)]
    exact count_replicate_false_true n

private theorem count_replicate_same (b : Bool) :
    (n : Nat) → (List.replicate n b).count b = n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.count_cons_self]
    exact congrArg Nat.succ (count_replicate_same b n)

private theorem opticInputPortIsPub_counts
    (Φ : List (Ty S × SecrecyLabel)) (D : List (BindEntry S)) (padCount : Nat) :
    (opticInputPortIsPub Φ D padCount).count true =
      (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true ∧
    (opticInputPortIsPub Φ D padCount).count false =
      (phiPortIsPub Φ).count false + (deltaPortIsPub D).count false + padCount := by
  unfold opticInputPortIsPub
  rw [List.count_append, List.count_append, List.count_append, List.count_append,
      count_replicate_false_true padCount, count_replicate_same false padCount, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem encodeOpticInputs_length_eq_mask (a : Ty S) (default : a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (pads : List a.denote) :
    (opticInputPortIsPub Φ D pads.length).length =
      (encodeOpticInputs a default φ δ pads).toList.length := by
  unfold opticInputPortIsPub encodeOpticInputs
  rw [List.toList_toArray, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_replicate,
      phiPortIsPub, List.length_map, encodePhiInputs_length,
      deltaPortIsPub_length_eq_encode a default δ]

private theorem evalHg_output_length {R : Type} (C : CommRingModel R)
    (g : DiffGraph R) (x ys : Array R)
    (hEval : evalHg C g x = some ys) :
    ys.toList.length = g.t.table.size := by
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hEval
  simp only [List.length_map, Array.length_toList]

private theorem compilePartitionedTerm_sound
    (a : Ty S) [DecidableEq a.denote] (C : CommRingModel a.denote)
    (t : Term S Φ D p q a s) (yPub : Array a.denote)
    (g : DiffGraph a.denote)
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit a.denote)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (hSorts : Φ.all (fun e => e.1 == a) = true ∧ LiveDeltaAllSort a D)
    (hCsr : Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts C g
      (opticInputPortIsPub Φ D (termPadCount t))
      (opticOutputPinMask s (termCommitCount t)) yPub = some c)
    (hAgree : ∀ (φ' : PhiEnv Φ) (δ' : DeltaEnv D) (pads' : List a.denote),
      pads'.length = termPadCount t →
      ∃ (v : a.denote) (st' : MachineState) (ys : Array a.denote),
        (evalSem φ' δ' st t).1 = .ok v st' ∧
        evalCsrDag C g (encodeOpticInputs a C.zero φ' δ' pads') = some ys ∧
        ys.toList = v :: evalCommitPorts a C φ' δ' st pads' t) :
    let xPub := encodePubOpticInputs a C.zero φ δ
    xPub.size = c.numInputs ∧
    ((∃ w, c.evalClear C xPub w = true) ↔
      ∃ (φ' : PhiEnv Φ) (δ' : DeltaEnv D) (pads' : List a.denote)
        (v : a.denote) (st' : MachineState),
        PhiPubEq φ φ' ∧
        DeltaPubEq δ δ' ∧
        pads'.length = termPadCount t ∧
        (evalSem φ' δ' st t).1 = .ok v st' ∧
        yPub.toList = expectedPublicOutputs s v (evalCommitPorts a C φ' δ' st pads' t)) := by
  intro xPub
  let mask := opticInputPortIsPub Φ D (termPadCount t)
  let outMask := opticOutputPinMask s (termCommitCount t)
  obtain ⟨hNumIn, _, hOutLen, _⟩ :=
    Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts_spec
      C g mask outMask yPub c hCsr
  obtain ⟨hCntTrue, hCntFalse⟩ := opticInputPortIsPub_counts Φ D (termPadCount t)
  have hxPubSize : xPub.size = c.numInputs :=
    (encodePubOpticInputs_size a C.zero φ δ).trans (hNumIn.trans hCntTrue).symm
  refine ⟨hxPubSize, ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨ys, hEvalHg, hSelY⟩ :=
      Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts_sound
        C g mask outMask xPub yPub w c hCsr hxPubSize hw
    let xPriv := Aurora.Proof.ProvableCircuit.Csr.extractWireSlice C w 0 (mask.count false)
    have hxPrivLen : xPriv.length =
        (phiPortIsPub Φ).count false + (deltaPortIsPub D).count false + termPadCount t := by
      rw [Aurora.Proof.ProvableCircuit.Csr.extractWireSlice_length, hCntFalse]
    let k₁ := (phiPortIsPub Φ).count false
    let k₂ := (deltaPortIsPub D).count false
    let vPhi := xPriv.take k₁
    let vDel := (xPriv.drop k₁).take k₂
    let pads' := (xPriv.drop k₁).drop k₂
    have hvPhiLen : vPhi.length = k₁ := by
      dsimp only [vPhi]; rw [List.length_take]; omega
    have hvDelLen : vDel.length = k₂ := by
      dsimp only [vDel]; rw [List.length_take, List.length_drop]; omega
    have hPadsLen : pads'.length = termPadCount t := by
      dsimp only [pads']; rw [List.length_drop, List.length_drop]; omega
    have hPrivSplit : vPhi ++ vDel ++ pads' = xPriv := by
      dsimp only [vPhi, vDel, pads']
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    let φ' := patchHidPhi a hSorts.1 φ vPhi
    let δ' := patchHidDelta a hSorts.2 δ vDel
    obtain ⟨hPubPhi, hHidPhi⟩ := patchHidPhi_spec a C.zero hSorts.1 φ vPhi hvPhiLen
    obtain ⟨hPubDel, hHidDel⟩ := patchHidDelta_spec a C.zero hSorts.2 δ vDel hvDelLen
    have hPubEq : encodePubOpticInputs a C.zero φ' δ' = xPub :=
      (encodePubOpticInputs_congr_pubEq a C.zero hPubPhi hPubDel).symm
    obtain ⟨hSelTrue, hSelFalse⟩ := selectByMask_encodeOpticInputs a C.zero φ' δ' pads'
    have hMaskEq : opticInputPortIsPub Φ D pads'.length = mask := by rw [hPadsLen]
    rw [hMaskEq, hPubEq] at hSelTrue
    rw [hMaskEq] at hSelFalse
    have hPrivEq : encodePrivOpticInputs a C.zero φ' δ' pads' = xPriv := by
      dsimp only [encodePrivOpticInputs]
      rw [hHidPhi, hHidDel, hPrivSplit]
    rw [hPrivEq] at hSelFalse
    have hInterEq :
        (Aurora.Proof.ProvableCircuit.Csr.interleaveByMask mask xPub.toList xPriv).toArray =
          encodeOpticInputs a C.zero φ' δ' pads' := by
      apply Array.toList_inj.mp
      rw [List.toList_toArray, ← hSelTrue, ← hSelFalse, ← hMaskEq]
      exact Aurora.Proof.ProvableCircuit.Csr.interleave_selectByMask
        (opticInputPortIsPub Φ D pads'.length)
        (encodeOpticInputs a C.zero φ' δ' pads').toList
        (encodeOpticInputs_length_eq_mask a C.zero φ' δ' pads')
    obtain ⟨v, st', ys', hSem, hEvalCsr, hYsList⟩ := hAgree φ' δ' pads' hPadsLen
    change evalHg C g (encodeOpticInputs a C.zero φ' δ' pads') = some ys' at hEvalCsr
    rw [hInterEq] at hEvalHg
    have hYsEq : ys = ys' := Option.some.inj (hEvalHg.symm.trans hEvalCsr)
    subst hYsEq
    have hComLen : (evalCommitPorts a C φ' δ' st pads' t).length = termCommitCount t := by
      have h1 := evalHg_output_length C g _ ys hEvalHg
      rw [hYsList, List.length_cons] at h1
      have h2 : outMask.length = termCommitCount t + 1 := by
        simp [outMask, opticOutputPinMask]
      omega
    have hYPub : yPub.toList =
        expectedPublicOutputs s v (evalCommitPorts a C φ' δ' st pads' t) := by
      rw [← hSelY, hYsList]
      dsimp only [outMask]
      rw [← hComLen]
      exact selectByMask_opticOutputPinMask s v (evalCommitPorts a C φ' δ' st pads' t)
    exact ⟨φ', δ', pads', v, st', hPubPhi, hPubDel, hPadsLen, hSem, hYPub⟩
  · rintro ⟨φ', δ', pads', v, st', hPubPhi, hPubDel, hPadsLen, hSem', hYPub⟩
    obtain ⟨v₀, st₀, ys, hSem₀, hEvalCsr, hYsList⟩ := hAgree φ' δ' pads' hPadsLen
    have hOkEq := hSem₀.symm.trans hSem'
    injection hOkEq with hvEq _
    subst hvEq
    change evalHg C g (encodeOpticInputs a C.zero φ' δ' pads') = some ys at hEvalCsr
    have hComLen : (evalCommitPorts a C φ' δ' st pads' t).length = termCommitCount t := by
      have h1 := evalHg_output_length C g _ ys hEvalCsr
      rw [hYsList, List.length_cons] at h1
      have h2 : outMask.length = termCommitCount t + 1 := by
        simp [outMask, opticOutputPinMask]
      omega
    have hPin :
        Aurora.Proof.ProvableCircuit.Csr.selectByMask true outMask ys.toList = yPub.toList := by
      rw [hYsList, hYPub]
      dsimp only [outMask]
      rw [← hComLen]
      exact selectByMask_opticOutputPinMask s v₀ (evalCommitPorts a C φ' δ' st pads' t)
    obtain ⟨_, w, _, hw⟩ :=
      Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts_complete
        C g mask outMask (encodeOpticInputs a C.zero φ' δ' pads') ys yPub c hCsr hEvalCsr hPin
    obtain ⟨hSelTrue, _⟩ := selectByMask_encodeOpticInputs a C.zero φ' δ' pads'
    have hMaskEq : opticInputPortIsPub Φ D pads'.length = mask := by rw [hPadsLen]
    rw [hMaskEq] at hSelTrue
    have hArrEq :
        (Aurora.Proof.ProvableCircuit.Csr.selectByMask true mask
          (encodeOpticInputs a C.zero φ' δ' pads').toList).toArray = xPub := by
      rw [hSelTrue, Array.toArray_toList]
      exact (encodePubOpticInputs_congr_pubEq a C.zero hPubPhi hPubDel).symm
    rw [hArrEq] at hw
    exact ⟨w, hw⟩

/-- Lower a typed scalar `Term` through `lowerTerm` directly into a secrecy-partitioned rank-1
`ProvableCircuit` over `(S.ring r)` via `compileCsrHypergraphWithPrivatePorts`:
- Only `.pub`-labeled `Φ` and live `.pub`-labeled `Δ` ports enter `c.numInputs` (`pubInputs`);
- Every `.hid`-labeled `Φ`/`Δ` port and every `shiftCommit` OTP `pad` port enters `privWires`;
- Public output pinning pins all committed transcript ports (`evalCommitPorts`) and pins return
  port `y[0]` **if and only if** `s = .pub` (leaving `y[0]` unpinned when `s = .hid`)! -/
@[expose] def compileSurfaceTermToCircuit (r : S.Regime)
    (t : Term S Φ D p q (.alg r) s) (yPub : Array (S.Carrier r)) :
    Option (Aurora.Proof.ProvableCircuit.ProvableCircuit (S.Carrier r)) :=
  (lowerTerm r t).bind fun g =>
    Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts (S.ring r) g
      (opticInputPortIsPub Φ D (termPadCount t))
      (opticOutputPinMask s (termCommitCount t))
      yPub

/-- Lower an elaborated surface `Core.SurfTerm` directly into a secrecy-partitioned rank-1
`ProvableCircuit` over `(stdAlgSig.ring r)`. -/
@[expose] def compileSurfTermToCircuit (r : StdRegime) (φScope : Core.PhiScope)
    (t : Core.SurfTerm) (yPub : Array (stdAlgSig.Carrier r)) :
    Option (Aurora.Proof.ProvableCircuit.ProvableCircuit (stdAlgSig.Carrier r)) := do
  let e ← (Core.elabSurfTerm φScope t).toOption
  if hTy : e.ty.toCore = .alg r then
    compileSurfaceTermToCircuit (S := stdAlgSig) r (hTy ▸ e.term) yPub
  else
    none

/-- **Secrecy-Partition Theorem for `compileSurfaceTermToCircuit`
(`compileSurfaceTermToCircuit_secrecy_partition`):**
Whenever `compileSurfaceTermToCircuit r t yPub = some c`:
1. `c.numInputs` (`pubInputs.size`) equals the exact count of `.pub` `Φ` ports plus live `.pub` `Δ`
   ports — independent of `termPadCount t` (**zero** OTP pad words and **zero** `.hid` inputs in
   `pubInputs`!);
2. `yPub.size` equals `(if s == .pub then 1 else 0) + termCommitCount t` (return port `y[0]` is
   publicly pinned iff `s = .pub`, and omitted when `s = .hid`). -/
theorem compileSurfaceTermToCircuit_secrecy_partition (r : S.Regime)
    (t : Term S Φ D p q (.alg r) s) (yPub : Array (S.Carrier r))
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit (S.Carrier r))
    (hComp : compileSurfaceTermToCircuit r t yPub = some c)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    c.numInputs = (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true ∧
    (encodePubOpticInputs (.alg r) (S.ring r).zero φ δ).size = c.numInputs ∧
    yPub.size = (if s == .pub then 1 else 0) + termCommitCount t := by
  obtain ⟨g, _, hCsr⟩ := Option.bind_eq_some_iff.mp hComp
  obtain ⟨hNumIn, _, _, hPinLen⟩ :=
    Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts_spec
      (S.ring r) g _ _ yPub c hCsr
  have hCntTrue := (opticInputPortIsPub_counts Φ D (termPadCount t)).1
  have hNumEq : c.numInputs = (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true :=
    hNumIn.trans hCntTrue
  have hPubSize := (encodePubOpticInputs_size (.alg r) (S.ring r).zero φ δ).trans hNumEq.symm
  have hOutEq : yPub.size = (if s == .pub then 1 else 0) + termCommitCount t := by
    rw [← hPinLen]
    unfold opticOutputPinMask
    cases s == .pub with
    | true =>
      rw [List.count_cons_self, count_replicate_same true (termCommitCount t)]
      simp only [↓reduceIte]; omega
    | false =>
      rw [List.count_cons_of_ne (by decide), count_replicate_same true (termCommitCount t)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact ⟨hNumEq, hPubSize, hOutEq⟩

/-- **End-to-End Secrecy-Partitioned Surface Term → `ProvableCircuit` Soundness & Completeness
(`compileSurfaceTermToCircuit_sound`):**
For any public environment `(φ, δ)` (`xPub := encodePubOpticInputs (.alg r) (S.ring r).zero φ δ`,
containing **zero** `.hid` inputs and **zero** OTP pads!), there exists a satisfying private
witness `w` for `c.evalClear (S.ring r) xPub w` **if and only if** there exist `(φ', δ', pads')`
agreeing with `(φ, δ)` on all `.pub` ports (`PhiPubEq φ φ'`, `DeltaPubEq δ δ'`) with
`pads'.length = termPadCount t` such that `evalSem φ' δ' st t` returns `.ok v st'` and `yPub`
equals `expectedPublicOutputs s v (evalCommitPorts (.alg r) (S.ring r) φ' δ' st pads' t)`! -/
theorem compileSurfaceTermToCircuit_sound (r : S.Regime)
    (t : Term S Φ D p q (.alg r) s) (yPub : Array (S.Carrier r))
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit (S.Carrier r))
    (hComp : compileSurfaceTermToCircuit r t yPub = some c)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) :
    letI := S.decEqCarrier r
    let xPub := encodePubOpticInputs (.alg r) (S.ring r).zero φ δ
    xPub.size = c.numInputs ∧
    ((∃ w, c.evalClear (S.ring r) xPub w = true) ↔
      ∃ (φ' : PhiEnv Φ) (δ' : DeltaEnv D) (pads' : List (S.Carrier r))
        (v : S.Carrier r) (st' : MachineState),
        PhiPubEq φ φ' ∧
        DeltaPubEq δ δ' ∧
        pads'.length = termPadCount t ∧
        (evalSem φ' δ' st t).1 = .ok v st' ∧
        yPub.toList =
          expectedPublicOutputs s v (evalCommitPorts (.alg r) (S.ring r) φ' δ' st pads' t)) := by
  letI : DecidableEq (Ty.alg (Sig := S) r).denote := S.decEqCarrier r
  obtain ⟨g, hLow, hCsr⟩ := Option.bind_eq_some_iff.mp hComp
  exact compilePartitionedTerm_sound (.alg r) (S.ring r) t yPub g c φ δ st
    (lower_context_sorts (.alg r) hLow) hCsr
    (fun φ' δ' pads' hPads => by
      obtain ⟨v, st', ys, hSem, hCsr, hYs, _⟩ :=
        lowerTerm_evalSem_agrees r t g hLow φ' δ' st pads' hPads
      exact ⟨v, st', ys, hSem, hCsr, hYs⟩)

/-- **Surface `Core.SurfTerm` → `ProvableCircuit` Soundness & Completeness (`compileSurfTermToCircuit_sound`):** -/
theorem compileSurfTermToCircuit_sound (r : StdRegime) (φScope : Core.PhiScope)
    (t : Core.SurfTerm) (yPub : Array (stdAlgSig.Carrier r))
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit (stdAlgSig.Carrier r))
    (hComp : compileSurfTermToCircuit r φScope t yPub = some c)
    (φ : PhiEnv (Core.phiCtxOf φScope)) (st : MachineState) :
    letI := stdAlgSig.decEqCarrier r
    let xPub := encodePubOpticInputs (S := stdAlgSig) (.alg r) (stdAlgSig.ring r).zero φ .nil
    ∃ (e : Core.ElaboratedTerm (Core.phiCtxOf φScope)) (hTy : e.ty.toCore = .alg r),
      Core.elabSurfTerm φScope t = .ok e ∧
      xPub.size = c.numInputs ∧
      ((∃ w, c.evalClear (stdAlgSig.ring r) xPub w = true) ↔
        ∃ (φ' : PhiEnv (Core.phiCtxOf φScope)) (pads' : List (stdAlgSig.Carrier r))
          (v : e.ty.toCore.denote) (st' : MachineState),
          PhiPubEq φ φ' ∧
          pads'.length = termPadCount e.term ∧
          (evalSem φ' .nil st e.term).1 = .ok v st' ∧
          yPub.toList =
            expectedPublicOutputs e.sec (hTy ▸ v)
              (evalCommitPorts (S := stdAlgSig) (.alg r) (stdAlgSig.ring r)
                φ' .nil st pads' e.term)) := by
  letI := stdAlgSig.decEqCarrier r
  unfold compileSurfTermToCircuit at hComp
  obtain ⟨e, hElabOpt, hRest⟩ := Option.bind_eq_some_iff.mp hComp
  have hElab : Core.elabSurfTerm φScope t = .ok e := by
    cases hE : Core.elabSurfTerm φScope t with
    | error _ => rw [hE] at hElabOpt; cases hElabOpt
    | ok e₀ => rw [hE] at hElabOpt; exact congrArg Except.ok (Option.some.inj hElabOpt)
  split at hRest
  · rename_i hTy
    cases e with
    | mk eTy eSec pIn pOut hPh eTerm =>
      dsimp only at hTy hRest ⊢
      cases eTy with
      | alg r₀ =>
        have hr : r₀ = r := Ty.alg.inj hTy
        subst hr
        obtain ⟨hxSize, hIff⟩ :=
          compileSurfaceTermToCircuit_sound (S := stdAlgSig) r₀ eTerm yPub c hRest φ .nil st
        refine ⟨⟨.alg r₀, eSec, pIn, pOut, hPh, eTerm⟩, rfl, hElab, hxSize, ?_⟩
        constructor
        · intro hSat
          obtain ⟨φ', δ', pads', v, st', hPubPhi, _, hPads, hSem, hYPub⟩ := hIff.mp hSat
          cases δ'
          exact ⟨φ', pads', v, st', hPubPhi, hPads, hSem, hYPub⟩
        · rintro ⟨φ', pads', v, st', hPubPhi, hPads, hSem, hYPub⟩
          exact hIff.mpr ⟨φ', .nil, pads', v, st', hPubPhi, trivial, hPads, hSem, hYPub⟩
      | unit | bool | word64 | addr | cap | prod _ _ | sum _ _ | downPos _ | upNeg _ | coCut _ _ =>
        cases hTy
  · cases hRest

/-! ## Characteristic-2 `PadCoupling` Alignment (`GF2_64`, `GF2_192`, & `.word 64` XOR Masking) -/

private theorem u64_ofBitVec_xor (a b : BitVec 64) :
    UInt64.ofBitVec (a ^^^ b) = UInt64.ofBitVec a ^^^ UInt64.ofBitVec b := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_xor]

private theorem u64_ofBitVec_toBitVec (x : UInt64) :
    UInt64.ofBitVec x.toBitVec = x := by
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem word64_encodeWords_eq (v : (Ty.word (Sig := S) 64).denote) :
    (Ty.word (Sig := S) 64).encodeWords v = [UInt64.ofBitVec v] := by
  dsimp only [Ty.denote] at v
  change natToFixedWords ((64 + 63) / 64) v.toNat = [UInt64.ofBitVec v]
  have h1 : (64 + 63) / 64 = 1 := rfl
  rw [h1, natToFixedWords, natToFixedWords]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

/-- Extract a `GF2_64` additive pad from a `BlindPads` word stream (word 0). -/
@[expose] def padFromStream64 (stream : BlindPads) : GF2_64 :=
  ⟨(stream 0).toBitVec⟩

/-- Extract a `GF2_192` additive pad from a `BlindPads` word stream (words 0, 1, 2). -/
@[expose] def padFromStream192 (stream : BlindPads) : GF2_192 :=
  ⟨⟨(stream 0).toBitVec⟩, ⟨(stream 1).toBitVec⟩, ⟨(stream 2).toBitVec⟩⟩

/-- **Characteristic-2 `OpticVerifier` ↔ `PadCoupling` / `maskWords` Bit-for-Bit Alignment
(`opticMask_gf2_eq_padTape_maskWords`):**
On both `.alg .gf2_64` and `.alg .gf2_192`, whenever `st.padTape st.blindNonce = some stream`,
`OpticVerifier`'s ring addition `C.add msg pad` (with `pad` drawn from `stream`) agrees
bit-for-bit with `evalSem` / `PadCoupling`'s `maskWords` and `defaultBlindCommit` XOR masking. -/
theorem opticMask_gf2_eq_padTape_maskWords (st : MachineState) (stream : BlindPads)
    (hTape : st.padTape st.blindNonce = some stream)
    (tag : UInt64) (phase : Nat) (holder : CommitHolder)
    (msg64 : GF2_64) (msg192 : GF2_192) :
    (GF2_64.encodeWords ((stdAlgSig.ring .gf2_64).add msg64 (padFromStream64 stream)) =
        maskWords stream (GF2_64.encodeWords msg64) ∧
      defaultBlindCommit tag phase holder (GF2_64.encodeWords msg64) (st.padTape st.blindNonce) =
        tag :: UInt64.ofNat phase :: holder.tagWord :: 1 :: 1 ::
          GF2_64.encodeWords ((stdAlgSig.ring .gf2_64).add msg64 (padFromStream64 stream))) ∧
    (GF2_192.encodeWords ((stdAlgSig.ring .gf2_192).add msg192 (padFromStream192 stream)) =
        maskWords stream (GF2_192.encodeWords msg192) ∧
      defaultBlindCommit tag phase holder (GF2_192.encodeWords msg192) (st.padTape st.blindNonce) =
        tag :: UInt64.ofNat phase :: holder.tagWord :: 1 :: 3 ::
          GF2_192.encodeWords ((stdAlgSig.ring .gf2_192).add msg192 (padFromStream192 stream))) := by
  have h64 :
      GF2_64.encodeWords ((stdAlgSig.ring .gf2_64).add msg64 (padFromStream64 stream)) =
        maskWords stream (GF2_64.encodeWords msg64) := by
    simp only [stdAlgSig, GF2_64.ringModel, GF2_64.add, GF2_64.encodeWords, padFromStream64,
      maskWords, u64_ofBitVec_xor, u64_ofBitVec_toBitVec]
  have h192 :
      GF2_192.encodeWords ((stdAlgSig.ring .gf2_192).add msg192 (padFromStream192 stream)) =
        maskWords stream (GF2_192.encodeWords msg192) := by
    simp only [stdAlgSig, GF2_192.ringModel, GF2_192.add, GF2_64.add, GF2_192.encodeWords,
      padFromStream192, maskWords, u64_ofBitVec_xor, u64_ofBitVec_toBitVec]
  refine ⟨⟨h64, ?_⟩, ⟨h192, ?_⟩⟩
  · rw [hTape, defaultBlindCommit, ← h64]; rfl
  · rw [hTape, defaultBlindCommit, ← h192]; rfl

/-- Characteristic-2 `CommRingModel (BitVec 64)` whose addition is bitwise XOR (`· ^^^ ·`),
matching `.bvBin .bitXor` and `defaultBlindCommit` / `maskWords` on 64-bit words. -/
@[expose] def bv64XorRingModel : CommRingModel (BitVec 64) where
  zero := 0#64
  one  := 1#64
  add  := (· ^^^ ·)
  mul  := fun a b => (GF2_64.mul ⟨a⟩ ⟨b⟩).val
  neg  := fun a => a
  add_assoc := fun a b c => congrArg GF2_64.val (GF2_64.add_assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
  add_comm  := fun a b => congrArg GF2_64.val (GF2_64.add_comm ⟨a⟩ ⟨b⟩)
  zero_add  := fun a => congrArg GF2_64.val (GF2_64.zero_add ⟨a⟩)
  add_zero  := fun a => congrArg GF2_64.val (GF2_64.add_zero ⟨a⟩)
  add_left_neg := fun a => congrArg GF2_64.val (GF2_64.char2_add_self ⟨a⟩)
  mul_assoc := fun a b c => congrArg GF2_64.val (GF2_64.mul_assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
  mul_comm  := fun a b => congrArg GF2_64.val (GF2_64.mul_comm ⟨a⟩ ⟨b⟩)
  one_mul   := fun a => congrArg GF2_64.val (GF2_64.one_mul ⟨a⟩)
  mul_one   := fun a => congrArg GF2_64.val (GF2_64.mul_one ⟨a⟩)
  zero_mul  := fun a => congrArg GF2_64.val (GF2_64.zero_mul ⟨a⟩)
  mul_zero  := fun a => congrArg GF2_64.val (GF2_64.mul_zero ⟨a⟩)
  left_distrib  := fun a b c => congrArg GF2_64.val (GF2_64.left_distrib ⟨a⟩ ⟨b⟩ ⟨c⟩)
  right_distrib := fun a b c => congrArg GF2_64.val (GF2_64.right_distrib ⟨a⟩ ⟨b⟩ ⟨c⟩)

theorem maskWordXor_exact :
    (maskWordXor (S := S)).deltaReads 0 = 1 := by
  let msg : Expr S [(.word 64,.hid)] [⟨.word 64,.zero,.hid⟩] (.word 64) .hid :=
    .phiVar (.here rfl) (.cons rfl .nil)
  let pad : Expr S [(.word 64,.hid)] [⟨.word 64,.linExact,.hid⟩] (.word 64) .hid :=
    .deltaVar (.here (by decide) rfl .nil)
  exact optic_hid_commit_consumes_linExact_delta_pad
    (L := [⟨.word 64,.linExact,.hid⟩]) (i := 0)
    (.cons (by decide) (by decide) .nil) rfl msg pad

namespace Lowering

/-- Lower `.word 64` expressions with `.bvBin .bitXor` into characteristic-2 XOR CSR optics. -/
@[expose] def exprXor {Φ : List (Ty S × SecrecyLabel)} (φ δ : List Nat) :
    {D : List (BindEntry S)} → {t : Ty S} → {s : SecrecyLabel} →
    Expr S Φ D t s → Build (BitVec 64) Nat
  | _, _, _, .litWord (w := w) x _ => do emit (.const (← coefficient (S := S) (.word 64) (.word w) x)) #[]
  | _, _, _, .phiVar v _ => liftM φ[phiVarToIdx v]?
  | _, _, _, .deltaVar v => liftM δ[deltaVarToIdx v]?
  | _, _, _, .weakenSec _ e | _, _, _, .readCommitted e => exprXor φ δ e
  | _, _, _, .bvBin .bitXor _ x y => do
    binary bv64XorRingModel .add (← exprXor φ δ x) (← exprXor φ δ y)
  | _, _, _, _ => failure
termination_by structural _ _ _ e => e

/-- Allocate one fresh pad input and mask `msg` via `maskWordXor` (`.bvBin .bitXor`). -/
@[expose] def maskedXor (msg : Nat) : Build (BitVec 64) Nat := do
  let g ← get
  let pad := g.w.size
  set { g with w := g.w.push (), s := ⟨g.s.table.push pad, pad+1⟩ }
  exprXor (S := S) [msg] [pad] (maskWordXor S)

/-- Lower `.word 64` terms using `.bvBin .bitXor` and `maskWordXor` commitment masking. -/
@[expose] def termXor (φ δ : List Nat) :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} → {p q : Nat} →
    {t : Ty S} → {s : SecrecyLabel} → Term S Φ D p q t s → Build (BitVec 64) Nat
  | _, _, _, _, _, _, .ret _ e => exprXor φ δ e
  | _, _, _, _, _, _, .letNeed _ _ _ rhs k => do
    let w ← exprXor φ δ rhs
    termXor φ (w :: δ) k
  | _, _, _, _, _, _, .letPhi _ rhs k => do
    let w ← termXor φ δ rhs
    termXor (w :: φ) δ k
  | _, _, _, _, _, _, .shiftCommit (a := aT) (secA := sec) holder _ _ _ _ rhs k => do
    if aT == .word 64 then
      let w ← exprXor φ δ rhs
      let port ← if sec == .pub && holder == .localProver then pure w else maskedXor (S := S) w
      modify fun g => { g with t := ⟨g.t.table.push port, g.w.size⟩ }
      termXor φ (w :: δ) k
    else failure
  | _, _, _, _, _, _, _ => failure
termination_by structural _ _ _ _ _ _ e => e

end Lowering

/-- Lower a `.word 64` term with XOR arithmetic and `maskWordXor` commitment masking. -/
@[expose] def lowerWordXor (t : Term S Φ D p q (.word 64) s) : Option (DiffGraph (BitVec 64)) :=
  Lowering.lower (.word 64) Φ D fun φ δ => Lowering.termXor φ δ t

/-- Commitment output ports under XOR masking (`msg ^^^ pad`), matching `defaultBlindCommit`. -/
@[expose] def evalCommitPortsXor
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (pads : List (BitVec 64))
    (t : Term S Φ D p q (.word 64) s) : List (BitVec 64) :=
  evalCommitPorts (.word 64) bv64XorRingModel φ δ st pads t

/-- Extract the `n` 64-bit XOR mask words from `st.padTape` starting at `st.blindNonce`. -/
@[expose] def extractPadTapeWords (st : MachineState) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 =>
    let w := ((st.padTape st.blindNonce).map (fun s => (s 0).toBitVec)).getD 0#64
    w :: extractPadTapeWords { st with blindNonce := st.blindNonce + 1 } k

private theorem extractPadTapeWords_length (st : MachineState) (n : Nat) :
    (extractPadTapeWords st n).length = n := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

private theorem extractPadTapeWords_add (st : MachineState) (n₁ n₂ : Nat) :
    extractPadTapeWords st (n₁ + n₂) =
      extractPadTapeWords st n₁ ++
        extractPadTapeWords { st with blindNonce := st.blindNonce + n₁ } n₂ := by
  induction n₁ generalizing st with
  | zero => simp [extractPadTapeWords]
  | succ n₁ ih =>
    rw [Nat.succ_add, extractPadTapeWords, extractPadTapeWords]
    dsimp only
    rw [List.cons_append]
    congr 1
    have hEq := ih { st with blindNonce := st.blindNonce + 1 }
    dsimp only at hEq
    have hN : st.blindNonce + 1 + n₁ = st.blindNonce + (n₁ + 1) := by omega
    rw [hN] at hEq
    have hRec :
        ({ { st with blindNonce := st.blindNonce + 1 } with blindNonce := st.blindNonce + (n₁ + 1) } : MachineState) =
          { st with blindNonce := st.blindNonce + (n₁ + 1) } := rfl
    rw [hRec] at hEq
    exact hEq

private theorem extractPadTapeWords_congr :
    ∀ (m : Nat) (a b : MachineState),
      a.padTape = b.padTape → a.blindNonce = b.blindNonce →
      extractPadTapeWords a m = extractPadTapeWords b m
  | 0, _, _, _, _ => rfl
  | m + 1, a, b, hT, hN => by
    unfold extractPadTapeWords
    dsimp only
    congr 1
    · rw [hT, hN]
    · exact extractPadTapeWords_congr m
        { a with blindNonce := a.blindNonce + 1 }
        { b with blindNonce := b.blindNonce + 1 } hT (congrArg (· + 1) hN)

/-- Frame a list of 64-bit optic commitment ports (`evalCommitPortsXor`) with the exact tags,
phases, and holder headers emitted by `evalSem`'s `shiftCommit` / `defaultBlindCommit`. -/
@[expose] def commitTranscriptOfPorts (phaseOffset : Nat) :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {p q : Nat} → {t : Ty S} → {s : SecrecyLabel} →
    Term S Φ D p q t s → List (BitVec 64) → List UInt64
  | _, _, _, _, _, _, .ret _ _, _ => []
  | _, _, _, _, _, _, .letNeed _ _ _ _ k, ports => commitTranscriptOfPorts phaseOffset k ports
  | _, _, _, _, _, _, .letPhi _ rhs k, ports =>
    let m := termCommitCount rhs
    commitTranscriptOfPorts phaseOffset rhs (ports.take m) ++
      commitTranscriptOfPorts phaseOffset k (ports.drop m)
  | _, _, _, _, _, _, .shiftCommit (secA := secA) (pIn := pIn) holder tagWord _ _ _ _ k, ports =>
    let w := UInt64.ofBitVec (ports.headD 0#64)
    let frame :=
      if secA == .pub && holder == .localProver then
        [tagWord, UInt64.ofNat (pIn + phaseOffset), w]
      else
        [tagWord, UInt64.ofNat (pIn + phaseOffset), holder.tagWord, 1, 1, w]
    frame ++ commitTranscriptOfPorts phaseOffset k ports.tail
  | _, _, _, _, _, _, _, _ => []
termination_by structural _ _ _ _ _ _ t _ => t

private theorem bv64Xor_bitXor_proj {bw : Nat} (x y : BitVec bw) {vx vy : BitVec 64}
    (hx : projScalar (Ty.word (Sig := S) 64) (.word bw) x = some vx)
    (hy : projScalar (Ty.word (Sig := S) 64) (.word bw) y = some vy) :
    projScalar (Ty.word (Sig := S) 64) (.word bw) (evalBvBin .bitXor x y) = some (vx ^^^ vy) := by
  by_cases hEq : bw = 64
  · subst hEq
    rw [projScalar_self (Ty.word (Sig := S) 64) x] at hx
    rw [projScalar_self (Ty.word (Sig := S) 64) y] at hy
    obtain rfl : x = vx := Option.some.inj hx
    obtain rfl : y = vy := Option.some.inj hy
    rw [projScalar_self (Ty.word (Sig := S) 64) (evalBvBin .bitXor x y)]
    exact congrArg some (Aurora.Prelude.BoundedXor.bvXor_eq_native x y)
  · have hNe : Ty.word (Sig := S) bw ≠ Ty.word (Sig := S) 64 := fun h => hEq (Ty.word.inj h)
    simp only [projScalar, dite_eq_right hNe] at hx
    cases hx

private theorem exprXor_spec {Φ : List (Ty S × SecrecyLabel)}
    (φ : PhiEnv Φ) (φIds : List Nat) {D : List (BindEntry S)} {t : Ty S} {s : SecrecyLabel}
    (e : Expr S Φ D t s) (δ : DeltaEnv D) (δIds : List Nat)
    {g g' : DiffGraph (BitVec 64)} {vals : Array (BitVec 64)} {w : Nat}
    (hInv : BuildInv bv64XorRingModel g vals)
    (hPhi : PhiMatches (.word 64) bv64XorRingModel vals φ φIds)
    (hDelta : DeltaMatches (.word 64) bv64XorRingModel vals δ δIds)
    (hRun : (Lowering.exprXor φIds δIds e).run g = some (w, g')) :
    ∃ vals' : Array (BitVec 64),
      w < vals'.size ∧
      projScalar (.word 64) t (evalExpr φ δ e) = some (vals'.getD w 0#64) ∧
      g'.s.table = g.s.table ∧ g'.t.table = g.t.table ∧
      vals.size ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i 0#64 = vals.getD i 0#64) ∧
      BuildInv bv64XorRingModel g' vals' := by
  induction e generalizing g g' vals w δIds with
  | litWord x _ =>
    dsimp only [Lowering.exprXor, Lowering.coefficient] at hRun
    obtain ⟨c, g₁, hCoeff, hEmit⟩ := build_bind_some hRun
    split at hCoeff
    · next hEq =>
      obtain rfl := Ty.word.inj hEq
      rcases build_pure_some hCoeff with ⟨hcEq, hgEq⟩
      subst hcEq; subst hgEq
      obtain ⟨_, hwLt, hwVal, hsEq, htEq, hLe, hOld, hInv'⟩ :=
        emit_spec hInv (fun _ h => by cases h) (outVal := x) rfl hEmit
      have hSelf : projScalar (Ty.word (Sig := S) 64) (Ty.word (Sig := S) 64) x = some x :=
        projScalar_self (Ty.word (Sig := S) 64) x
      refine ⟨_, hwLt, ?_, hsEq, htEq, hLe, hOld, hInv'⟩
      dsimp only [evalExpr, bv64XorRingModel] at hwVal ⊢
      exact hSelf.trans (congrArg some hwVal.symm)
    · exact False.elim (build_fail_none hCoeff)
  | phiVar v _ =>
    dsimp only [Lowering.exprXor] at hRun
    obtain ⟨hLk, rfl⟩ := build_lift_some hRun
    obtain ⟨hwLt, hProj⟩ := phiMatches_lookup φ φIds v hPhi hLk
    exact ⟨vals, hwLt, hProj, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, hInv⟩
  | deltaVar v =>
    dsimp only [Lowering.exprXor] at hRun
    obtain ⟨hLk, rfl⟩ := build_lift_some hRun
    obtain ⟨hwLt, hProj⟩ := deltaMatches_lookup δ δIds v hDelta hLk
    exact ⟨vals, hwLt, hProj, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, hInv⟩
  | weakenSec _ _ ih =>
    exact ih δ δIds hInv hPhi hDelta hRun
  | readCommitted inner ih =>
    rename_i tInner _
    obtain ⟨vals', hwLt, hProjInner, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      ih δ δIds hInv hPhi hDelta hRun
    rw [projScalar_downPos (by intro h; cases h) (evalExpr φ δ inner)] at hProjInner
    exact ⟨vals', hwLt, hProjInner, hsEq, htEq, hLe, hOld, hInv'⟩
  | bvBin op sp x y ihx ihy =>
    cases op with
    | bitXor =>
      dsimp only [Lowering.exprXor] at hRun
      obtain ⟨wx, g₁, hX, hRest⟩ := build_bind_some hRun
      obtain ⟨wy, g₂, hY, hBin⟩ := build_bind_some hRest
      obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
      obtain ⟨vals₁, hwxLt, hProjX, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
        ihx (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hX
      obtain ⟨vals₂, hwyLt, hProjY, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
        ihy (splitDeltaEnv sp δ).2 δIds hInv₁
          (phiMatches_mono hLe₁ hOld₁ hPhi) (deltaMatches_mono hLe₁ hOld₁ hDR) hY
      obtain ⟨vals₃, hwLt, hwVal, hs₃, ht₃, hLe₃, hOld₃, hInv₃⟩ :=
        binary_spec hInv₂ (Nat.lt_of_lt_of_le hwxLt hLe₂) hwyLt hBin
      have hProjX₂ : projScalar (.word 64) _ (evalExpr φ (splitDeltaEnv sp δ).1 x) =
          some (vals₂.getD wx 0#64) :=
        hProjX.trans (congrArg some (hOld₂ wx hwxLt).symm)
      refine ⟨vals₃, hwLt, ?_, hs₃.trans (hs₂.trans hs₁), ht₃.trans (ht₂.trans ht₁),
        Nat.le_trans hLe₁ (Nat.le_trans hLe₂ hLe₃),
        fun i hi => (hOld₃ i (Nat.lt_of_lt_of_le hi (Nat.le_trans hLe₁ hLe₂))).trans
          ((hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)), hInv₃⟩
      dsimp only [evalExpr]
      dsimp only [bv64XorRingModel] at hwVal
      rw [hwVal]
      exact bv64Xor_bitXor_proj (evalExpr φ (splitDeltaEnv sp δ).1 x)
        (evalExpr φ (splitDeltaEnv sp δ).2 y) hProjX₂ hProjY
    | add | sub | mul | bitAnd => exact False.elim (build_fail_none hRun)
  | litUnit _ | litBool _ _ | litAddr _ _ | litCap _ _ | litAlg _ _ _
  | bvUlt _ _ _ | algScale _ _ | algNeg _ | algBin _ _ _ _
  | wordToAddr _ | addrOffset _ _ | pair _ _ _ | inl _ | inr _
  | virtLift _ _ | virtPullbackLin _ _ | virtAdd _ _ _ | virtMul _ _ _ | forceVirt _ =>
    exact False.elim (build_fail_none hRun)

private theorem maskedXor_spec {g g' : DiffGraph (BitVec 64)} {vals : Array (BitVec 64)}
    {msg port : Nat} (padVal : BitVec 64)
    (hInv : BuildInv bv64XorRingModel g vals) (hMsg : msg < vals.size)
    (hRun : (Lowering.maskedXor (S := S) msg).run g = some (port, g')) :
    ∃ vals' : Array (BitVec 64),
      port < vals'.size ∧
      vals'.getD port 0#64 = (vals.getD msg 0#64) ^^^ padVal ∧
      g'.t.table = g.t.table ∧
      g'.s.table.toList = g.s.table.toList ++ [vals.size] ∧
      vals'.getD vals.size 0#64 = padVal ∧
      vals.size + 1 ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i 0#64 = vals.getD i 0#64) ∧
      BuildInv bv64XorRingModel g' vals' := by
  let g₁ : DiffGraph (BitVec 64) :=
    { g with w := g.w.push (), s := ⟨g.s.table.push g.w.size, g.w.size + 1⟩ }
  let vals₁ := vals.push padVal
  have hwEq : g.w.size = vals.size := hInv.wSize
  have hSize₁ : vals₁.size = vals.size + 1 := Array.size_push padVal
  have hOld₁ : ∀ i < vals.size, vals₁.getD i 0#64 = vals.getD i 0#64 :=
    fun i hi => vals_push_getD_lt vals padVal 0#64 hi
  have hPadAt : vals₁.getD vals.size 0#64 = padVal := vals_push_getD_self vals padVal 0#64
  have hInv₁ : BuildInv bv64XorRingModel g₁ vals₁ := by
    refine ⟨by dsimp only [g₁]; rw [Array.size_push, hwEq, hSize₁],
      hInv.lenS, hInv.lenT, hInv.sumS, hInv.sumT, ?_,
      fun i hi => Nat.lt_trans (hInv.tBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _),
      fun i hi => Nat.lt_trans (hInv.hsBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _),
      fun i hi => Nat.lt_trans (hInv.htBounds i hi) (by rw [hSize₁]; exact Nat.lt_succ_self _), ?_⟩
    · intro i hi
      dsimp only [g₁] at hi
      rw [Array.toList_push] at hi
      rcases List.mem_append.mp hi with h1 | h2
      · exact Nat.lt_trans (hInv.sBounds i h1) (by rw [hSize₁]; exact Nat.lt_succ_self _)
      · obtain rfl := List.mem_singleton.mp h2
        rw [hwEq, hSize₁]
        exact Nat.lt_succ_self _
    · intro e he
      have hPortLenS : (portRows g.hs).length = g.x.toList.length := by
        rw [portRows, splitPorts_length, Array.length_toList, Array.length_toList, hInv.lenS]
      have hPortLenT : (portRows g.hs).length = (portRows g.ht).length := by
        rw [portRows, portRows, splitPorts_length, splitPorts_length,
          Array.length_toList, Array.length_toList, hInv.lenS, hInv.lenT]
      have hSrcLt : ∀ s ∈ e.2.1, s < vals.size := by
        intro s hs
        have hIn : s ∈ (hgEdges g).flatMap (fun r => r.2.1) := List.mem_flatMap.mpr ⟨e, he, hs⟩
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.1) = g.hs.values.table.toList := by
          rw [hgEdges, zip3_flatMap_fst _ _ _ hPortLenS.symm hPortLenT, portRows,
            splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumS)]
        rw [hEqFlat] at hIn
        exact hInv.hsBounds s hIn
      have hTgtLt : ∀ t ∈ e.2.2, t < vals.size := by
        intro t ht
        have hIn : t ∈ (hgEdges g).flatMap (fun r => r.2.2) := List.mem_flatMap.mpr ⟨e, he, ht⟩
        have hEqFlat : (hgEdges g).flatMap (fun r => r.2.2) = g.ht.values.table.toList := by
          rw [hgEdges, zip3_flatMap_snd _ _ _ hPortLenS.symm hPortLenT, portRows,
            splitPorts_flatten _ _ (by simpa only [Array.length_toList] using hInv.sumT)]
        rw [hEqFlat] at hIn
        exact hInv.htBounds t hIn
      dsimp only [bv64XorRingModel]
      rw [List.map_congr_left (fun t ht => hOld₁ t (hTgtLt t ht)),
          List.map_congr_left (fun s hs => hOld₁ s (hSrcLt s hs))]
      exact hInv.edgesOk e he
  have hBinRun : (Lowering.binary bv64XorRingModel .add msg g.w.size).run g₁ = some (port, g') := by
    dsimp only [Lowering.maskedXor, maskWordXor, Lowering.exprXor, phiVarToIdx, deltaVarToIdx] at hRun
    obtain ⟨gGot, gA, hG, hRestA⟩ := build_bind_some hRun
    rcases build_get_some hG with ⟨rfl, rfl⟩
    obtain ⟨_, gB, hS, hRestB⟩ := build_bind_some hRestA
    have hgB : gB = g₁ := build_set_some hS
    subst hgB
    obtain ⟨x0, gC, hL0, hRestC⟩ := build_bind_some hRestB
    obtain ⟨hx0, hgC⟩ := build_lift_some hL0
    have hx0Eq : x0 = msg := (Option.some.inj hx0).symm
    subst hx0Eq; subst hgC
    obtain ⟨x1, gD, hL1, hRestD⟩ := build_bind_some hRestC
    obtain ⟨hx1, hgD⟩ := build_lift_some hL1
    have hx1Eq : x1 = g.w.size := (Option.some.inj hx1).symm
    subst hx1Eq; subst hgD
    exact hRestD
  have hMsg₁ : msg < vals₁.size := by rw [hSize₁]; exact Nat.lt_trans hMsg (Nat.lt_succ_self _)
  have hPad₁ : g.w.size < vals₁.size := by rw [hwEq, hSize₁]; exact Nat.lt_succ_self _
  obtain ⟨vals₂, hpLt, hpVal, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
    binary_spec hInv₁ hMsg₁ hPad₁ hBinRun
  dsimp only [bv64XorRingModel] at hOld₂
  refine ⟨vals₂, hpLt, ?_, ht₂, ?_, ?_, by rwa [← hSize₁], ?_, hInv₂⟩
  · dsimp only [evalRingBin, bv64XorRingModel] at hpVal
    rw [hpVal, hOld₁ msg hMsg, hwEq, hPadAt]
  · rw [hs₂]; dsimp only [g₁]; rw [Array.toList_push, hwEq]
  · rw [hOld₂ vals.size (by rw [hSize₁]; exact Nat.lt_succ_self _), hPadAt]
  · intro i hi
    exact (hOld₂ i (by rw [hSize₁]; exact Nat.lt_trans hi (Nat.lt_succ_self _))).trans (hOld₁ i hi)

private def projWord64 : (t : Ty S) → t.denote → Option (BitVec 64)
  | .downPos b, cell => projWord64 b cell.val
  | .word bw, v => if h : bw = 64 then some (h ▸ (v : BitVec bw)) else none
  | .unit, _ | .bool, _ | .addr, _ | .cap, _ | .alg _, _ | .prod _ _, _ | .sum _ _, _
  | .upNeg _, _ | .sharedNeed _, _ | .coCut _ _, _ => none

private theorem projWord64_eq_projScalar :
    (t : Ty S) → (v : t.denote) →
    projWord64 t v = projScalar (Ty.word (Sig := S) 64) t v
  | .downPos b, cell => by
    dsimp only [projWord64, projScalar]
    have hNe : Ty.downPos b ≠ Ty.word (Sig := S) 64 := by intro h; cases h
    rw [dite_eq_right hNe]
    exact projWord64_eq_projScalar b cell.val
  | .word bw, v => by
    by_cases h : bw = 64
    · subst h
      change some v = projScalar (Ty.word (Sig := S) 64) (Ty.word (Sig := S) 64) v
      exact (projScalar_self (Ty.word (Sig := S) 64) v).symm
    · have hNe : Ty.word (Sig := S) bw ≠ Ty.word (Sig := S) 64 := fun e => h (Ty.word.inj e)
      unfold projWord64 projScalar
      rw [dite_eq_right h, dite_eq_right hNe]; rfl
  | .unit, _ | .bool, _ | .addr, _ | .cap, _ | .alg _, _ | .prod _ _, _ | .sum _ _, _
  | .upNeg _, _ | .sharedNeed _, _ | .coCut _ _, _ => by
    simp only [projWord64, projScalar, reduceCtorEq, ↓reduceDIte]; rfl

private def evalCommitPortsXorAny :
    {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {p q : Nat} → {t : Ty S} → {s : SecrecyLabel} →
    PhiEnv Φ → DeltaEnv D → MachineState → List (BitVec 64) → Term S Φ D p q t s → List (BitVec 64)
  | _, _, _, _, _, _, _, _, _, _, .ret _ _ => []
  | _, _, _, _, _, _, φ, δ, st, pads, .letNeed (a := aT) (secA := secA) g _ sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    evalCommitPortsXorAny φ (.cons (mkEntryVal (ty := aT) (sec := secA) g v) δ₂) st pads k
  | _, _, _, _, _, _, φ, δ, st, pads, .letPhi (a := aT) sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let n₁ := termPadCount rhs
    let c₁ := evalCommitPortsXorAny φ δ₁ st (pads.take n₁) rhs
    match (evalSem φ δ₁ st rhs).1 with
    | .ok v stMid =>
      c₁ ++ evalCommitPortsXorAny (PhiEnv.cons (ty := aT) (sec := .pub) v φ) δ₂ stMid (pads.drop n₁) k
    | .trapped _ _ => c₁
  | _, _, _, _, _, _, φ, δ, st, pads,
      .shiftCommit (a := aT) (secA := secA) (pIn := pIn) holder tagWord g _ sp rhs k =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    let msg : BitVec 64 := (projWord64 aT v).getD 0#64
    let cell : (Ty.downPos aT).denote := { val := v, phase := pIn + st.phaseOffset }
    let absorbed :=
      if secA == .pub && holder == .localProver then
        tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: aT.encodeWords v
      else
        st.blindCommit tagWord (pIn + st.phaseOffset) holder (aT.encodeWords v) (st.padTape st.blindNonce)
    let st' :=
      if secA == .pub && holder == .localProver then
        { st with transcript := st.transcript ++ absorbed }
      else
        { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
    if secA == .pub && holder == .localProver then
      msg :: evalCommitPortsXorAny φ (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) g cell) δ₂) st' pads k
    else
      let padVal := pads.headD 0#64
      (msg ^^^ padVal) ::
        evalCommitPortsXorAny φ (.cons (mkEntryVal (ty := .downPos aT) (sec := secA) g cell) δ₂) st' pads.tail k
  | _, _, _, _, _, _, _, _, _, _, _ => []
termination_by structural _ _ _ _ _ _ _ _ _ _ t => t

private theorem evalCommitPortsXorAny_eq {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {t : Ty S} {s : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List (BitVec 64)) (tm : Term S Φ D p q t s) :
    evalCommitPortsXorAny φ δ st pads tm =
      evalCommitPorts (Ty.word (Sig := S) 64) bv64XorRingModel φ δ st pads tm := by
  induction tm generalizing st pads
  case ret => rfl
  case letNeed ih =>
    dsimp only [evalCommitPortsXorAny, evalCommitPorts]
    exact ih _ _ _ _
  case letPhi sp rhs k ihr ihk =>
    dsimp only [evalCommitPortsXorAny, evalCommitPorts]
    cases (evalSem φ (splitDeltaEnv sp δ).1 st rhs).1 with
    | ok v stMid =>
      dsimp only [Ty.denote] at *
      rw [ihr, ihk]
      rfl
    | trapped _ _ =>
      exact ihr _ _ _ _
  case shiftCommit holder tagWord gGrade hg sp rhs k ih =>
    rename_i pIn _ aT _ secA _
    dsimp only [evalCommitPortsXorAny, evalCommitPorts, bv64XorRingModel]
    have hMsg :
        (projWord64 aT (evalExpr φ (splitDeltaEnv sp δ).1 rhs)).getD 0#64 =
        (projScalar (Ty.word (Sig := S) 64) aT (evalExpr φ (splitDeltaEnv sp δ).1 rhs)).getD
          (0#64 : (Ty.word (Sig := S) 64).denote) := by
      have hEq := projWord64_eq_projScalar aT (evalExpr φ (splitDeltaEnv sp δ).1 rhs)
      dsimp only [Ty.denote] at hEq ⊢
      rw [hEq]
    dsimp only [Ty.denote] at hMsg ⊢
    rw [hMsg]
    split
    · exact congrArg (_ :: ·) (ih _ _ _ _)
    · exact congrArg (_ :: ·) (ih _ _ _ _)
  all_goals rfl

private theorem termXor_spec {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {t : Ty S} {s : SecrecyLabel}
    (tm : Term S Φ D p q t s)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List (BitVec 64)) (φIds δIds : List Nat)
    {g g' : DiffGraph (BitVec 64)} {vals : Array (BitVec 64)} {w : Nat}
    (hPads : pads.length = termPadCount tm)
    (hInv : BuildInv bv64XorRingModel g vals)
    (hPhi : PhiMatches (.word 64) bv64XorRingModel vals φ φIds)
    (hDelta : DeltaMatches (.word 64) bv64XorRingModel vals δ δIds)
    (hRun : (Lowering.termXor φIds δIds tm).run g = some (w, g')) :
    ∃ (v : t.denote) (st' : MachineState) (vals' : Array (BitVec 64)),
      (evalSem φ δ st tm).1 = .ok v st' ∧
      st'.padTape = st.padTape ∧
      st'.blindCommit = st.blindCommit ∧
      st'.phaseOffset = st.phaseOffset ∧
      st'.blindNonce = st.blindNonce + termPadCount tm ∧
      (evalCommitPortsXorAny φ δ st pads tm).length = termCommitCount tm ∧
      (st.blindCommit = defaultBlindCommit →
        (∀ k < termPadCount tm, (st.padTape (st.blindNonce + k)).isSome = true) →
        pads = extractPadTapeWords st (termPadCount tm) →
        st'.transcript = st.transcript ++
          commitTranscriptOfPorts st.phaseOffset tm
            (evalCommitPortsXorAny φ δ st pads tm)) ∧
      w < vals'.size ∧
      projScalar (.word 64) t v = some (vals'.getD w 0#64) ∧
      (g'.s.table.toList).map (fun i => vals'.getD i 0#64) =
        (g.s.table.toList).map (fun i => vals.getD i 0#64) ++ pads ∧
      (g'.t.table.toList).map (fun i => vals'.getD i 0#64) =
        (g.t.table.toList).map (fun i => vals.getD i 0#64) ++
          evalCommitPortsXorAny φ δ st pads tm ∧
      vals.size ≤ vals'.size ∧
      (∀ i < vals.size, vals'.getD i 0#64 = vals.getD i 0#64) ∧
      BuildInv bv64XorRingModel g' vals' := by
  induction tm generalizing st pads φIds δIds g g' vals w
  case ret _ e =>
    obtain rfl : pads = [] := List.eq_nil_of_length_eq_zero hPads
    obtain ⟨vals', hwLt, hProj, hsEq, htEq, hLe, hOld, hInv'⟩ :=
      exprXor_spec φ φIds e δ δIds hInv hPhi hDelta hRun
    refine ⟨evalExpr φ δ e, st, vals', rfl, rfl, rfl, rfl, (Nat.add_zero _).symm, rfl,
      fun _ _ _ => (List.append_nil _).symm, hwLt, hProj, ?_, ?_, hLe, hOld, hInv'⟩
    · rw [hsEq, List.append_nil]
      exact List.map_congr_left (fun i hi => hOld i (hInv.sBounds i hi))
    · dsimp only [evalCommitPortsXorAny, evalCommitPorts]
      rw [htEq, List.append_nil]
      exact List.map_congr_left (fun i hi => hOld i (hInv.tBounds i hi))
  case letNeed gGrade hg sp rhs k ih =>
    rename_i _ _ aT _ secA _
    dsimp only [Lowering.termXor] at hRun
    obtain ⟨w₁, g₁, hRhs, hK⟩ := build_bind_some hRun
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    obtain ⟨vals₁, hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      exprXor_spec φ φIds rhs (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hRhs
    let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 rhs
    have hgf : (gGrade == .zero) = false := by
      cases hEq : (gGrade == .zero) with
      | false => rfl
      | true => exact False.elim (hg.1.1 (eq_of_beq hEq))
    have hgnz : ¬ ((gGrade == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
    have hDeltaK :
        DeltaMatches (.word 64) bv64XorRingModel vals₁
          (.cons (mkEntryVal (ty := aT) (sec := secA) gGrade v₁) (splitDeltaEnv sp δ).2)
          (w₁ :: δIds) := by
      refine ⟨?_, deltaMatches_mono hLe₁ hOld₁ hDR⟩
      rw [dite_eq_right hgnz]
      refine ⟨hw₁Lt, ?_⟩
      rw [extractEntryVal_mkEntryVal hgnz v₁]
      exact hProj₁
    obtain ⟨v₂, st', vals₂, hEvalK, hTape, hBlind, hOff, hNonce, hCLen, hTrans,
        hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ih φ _ st pads φIds (w₁ :: δIds) hPads hInv₁
        (phiMatches_mono hLe₁ hOld₁ hPhi) hDeltaK hK
    refine ⟨v₂, st', vals₂, hEvalK, hTape, hBlind, hOff, hNonce, hCLen, hTrans, hw₂Lt, hProj₂,
      ?_, ?_, Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
    · rw [hs₂, hs₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.sBounds i hi))]
    · dsimp only [evalCommitPortsXorAny, evalCommitPorts]
      rw [ht₂, ht₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.tBounds i hi))]
  case letPhi sp rhs k ihr ihk =>
    rename_i aT _ _
    dsimp only [Lowering.termXor] at hRun
    obtain ⟨w₁, g₁, hRhs, hK⟩ := build_bind_some hRun
    obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
    let n₁ := termPadCount rhs
    let n₂ := termPadCount k
    have hPadSum : pads.length = n₁ + n₂ := hPads
    have hTakeLen : (pads.take n₁).length = n₁ := by rw [List.length_take]; omega
    have hDropLen : (pads.drop n₁).length = n₂ := by rw [List.length_drop]; omega
    obtain ⟨v₁, stMid, vals₁, hEval₁, hTape₁, hBlind₁, hOff₁, hNonce₁, hCLen₁, hTrans₁,
        hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
      ihr φ (splitDeltaEnv sp δ).1 st (pads.take n₁) φIds δIds hTakeLen
        hInv hPhi hDL hRhs
    have hPhiK : PhiMatches (.word 64) bv64XorRingModel vals₁
        (PhiEnv.cons (ty := aT) (sec := .pub) v₁ φ) (w₁ :: φIds) :=
      ⟨hw₁Lt, hProj₁, phiMatches_mono hLe₁ hOld₁ hPhi⟩
    obtain ⟨v₂, st', vals₂, hEval₂, hTape₂, hBlind₂, hOff₂, hNonce₂, hCLen₂, hTrans₂,
        hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₂⟩ :=
      ihk (PhiEnv.cons (ty := aT) (sec := .pub) v₁ φ) (splitDeltaEnv sp δ).2
        stMid (pads.drop n₁) (w₁ :: φIds) δIds hDropLen hInv₁ hPhiK
        (deltaMatches_mono hLe₁ hOld₁ hDR) hK
    dsimp only [n₁, n₂] at hCLen₁ hCLen₂
    have hEvalAll : (evalSem φ δ st (.letPhi sp rhs k)).1 = .ok v₂ st' := by
      dsimp only [evalSem]
      cases hOut₁ : evalSem φ (splitDeltaEnv sp δ).1 st rhs with
      | mk out1 obs1 =>
        rw [hOut₁] at hEval₁
        dsimp only at hEval₁
        subst hEval₁
        exact hEval₂
    refine ⟨v₂, st', vals₂, hEvalAll, hTape₂.trans hTape₁, hBlind₂.trans hBlind₁,
      hOff₂.trans hOff₁, by dsimp only [termPadCount]; rw [hNonce₂, hNonce₁, Nat.add_assoc],
      by dsimp only [evalCommitPortsXorAny, evalCommitPorts, termCommitCount, Ty.denote] at hCLen₁ hCLen₂ ⊢; rw [hEval₁]; dsimp only [Ty.denote] at *; rw [List.length_append, hCLen₁, hCLen₂],
      ?_, hw₂Lt, hProj₂, ?_, ?_, Nat.le_trans hLe₁ hLe₂,
      fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₂⟩
    · intro hDef hAllTape hPadsEq
      dsimp only [termPadCount] at hAllTape hPadsEq
      have hSplitPads :
          pads = extractPadTapeWords st n₁ ++
            extractPadTapeWords { st with blindNonce := st.blindNonce + n₁ } n₂ := by
        rw [hPadsEq, extractPadTapeWords_add]
      have hTakeEq : pads.take n₁ = extractPadTapeWords st n₁ := by
        rw [hSplitPads, List.take_left' (extractPadTapeWords_length st n₁)]
      have hDropEq : pads.drop n₁ = extractPadTapeWords stMid n₂ := by
        have hMidTape :
            extractPadTapeWords { st with blindNonce := st.blindNonce + n₁ } n₂ =
              extractPadTapeWords stMid n₂ := by
          have aux : ∀ (m : Nat) (a b : MachineState),
              a.padTape = b.padTape → a.blindNonce = b.blindNonce →
              extractPadTapeWords a m = extractPadTapeWords b m := by
            intro m
            induction m with
            | zero => intros; rfl
            | succ m ihM =>
              intro a b hT hN
              unfold extractPadTapeWords
              dsimp only
              congr 1
              · rw [hT, hN]
              · exact ihM { a with blindNonce := a.blindNonce + 1 }
                  { b with blindNonce := b.blindNonce + 1 } hT (congrArg (· + 1) hN)
          exact aux n₂ _ _ hTape₁.symm hNonce₁.symm
        rw [hSplitPads, List.drop_left' (extractPadTapeWords_length st n₁), hMidTape]
      have hT1 := hTrans₁ hDef (fun j hj => hAllTape j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))) hTakeEq
      have hT2 := hTrans₂ (hBlind₁.trans hDef)
        (fun j hj => by
          rw [hTape₁, hNonce₁, Nat.add_assoc]
          exact hAllTape (n₁ + j) (Nat.add_lt_add_left hj n₁))
        hDropEq
      dsimp only [n₁, n₂] at hT1 hT2
      dsimp only [evalCommitPortsXorAny, evalCommitPorts, commitTranscriptOfPorts, Ty.denote] at hCLen₁ hT1 hT2 ⊢
      rw [hEval₁]
      dsimp only [Ty.denote] at *
      rw [hT2, hT1, hOff₁, List.append_assoc,
        List.take_left' hCLen₁, List.drop_left' hCLen₁]
    · rw [hs₂, hs₁, List.append_assoc, List.take_append_drop]
    · dsimp only [evalCommitPortsXorAny, evalCommitPorts, Ty.denote] at ht₁ ht₂ ⊢
      rw [hEval₁]
      dsimp only [n₁, Ty.denote] at ht₁ ht₂ ⊢
      rw [ht₂, ht₁, List.append_assoc]
  case shiftCommit holder tagWord gGrade hg sp rhs k ih =>
    rename_i pIn _ aT _ secA _
    dsimp only [Lowering.termXor] at hRun
    by_cases hAT : (aT == .word 64) = true
    · rw [ite_eq_left hAT] at hRun
      have haEq : aT = .word 64 := eq_of_beq hAT
      subst haEq
      obtain ⟨w₁, g₁, hRhs, hAfterRhs⟩ := build_bind_some hRun
      obtain ⟨hDL, hDR⟩ := deltaMatches_split sp hDelta
      obtain ⟨vals₁, hw₁Lt, hProj₁, hs₁, ht₁, hLe₁, hOld₁, hInv₁⟩ :=
        exprXor_spec φ φIds rhs (splitDeltaEnv sp δ).1 δIds hInv hPhi hDL hRhs
      let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 rhs
      let v₁bv : BitVec 64 := v₁
      have hMsgEq : (projWord64 (Ty.word (Sig := S) 64) v₁).getD 0#64 = vals₁.getD w₁ 0#64 := by
        rw [projWord64_eq_projScalar]
        change (projScalar (Ty.word (Sig := S) 64) (Ty.word (Sig := S) 64)
          (evalExpr φ (splitDeltaEnv sp δ).1 rhs)).getD 0#64 = _
        rw [hProj₁]; rfl
      have hV1Val : v₁bv = vals₁.getD w₁ 0#64 := hMsgEq
      let cell : (Ty.downPos (Ty.word (Sig := S) 64)).denote := { val := v₁, phase := pIn + st.phaseOffset }
      have hgf : (gGrade == .zero) = false := by
        cases hEq : (gGrade == .zero) with
        | false => rfl
        | true => exact False.elim (hg.1 (eq_of_beq hEq))
      have hgnz : ¬ ((gGrade == .zero) = true) := by rw [hgf]; exact Bool.false_ne_true
      by_cases hPubLocal : (secA == .pub && holder == .localProver) = true
      · rw [ite_eq_left hPubLocal] at hAfterRhs
        obtain ⟨port, gP, hPureP, hModK⟩ := build_bind_some hAfterRhs
        rcases build_pure_some hPureP with ⟨rfl, rfl⟩
        obtain ⟨_, g₂, hMod, hKRun⟩ := build_bind_some hModK
        have hg₂ := build_modify_some hMod
        subst hg₂
        dsimp only [termPadCount] at hPads
        rw [ite_eq_left hPubLocal, Nat.zero_add] at hPads
        let st' : MachineState :=
          { st with transcript := st.transcript ++
              (tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: (Ty.word (Sig := S) 64).encodeWords v₁) }
        have hInv₂ : BuildInv bv64XorRingModel { g₁ with t := ⟨g₁.t.table.push w₁, g₁.w.size⟩ } vals₁ := by
          refine ⟨hInv₁.wSize, hInv₁.lenS, hInv₁.lenT, hInv₁.sumS, hInv₁.sumT,
            hInv₁.sBounds, ?_, hInv₁.hsBounds, hInv₁.htBounds, hInv₁.edgesOk⟩
          intro i hi
          dsimp only at hi
          rw [Array.toList_push] at hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact hInv₁.tBounds i h1
          · obtain rfl := List.mem_singleton.mp h2; exact hw₁Lt
        have hDeltaK :
            DeltaMatches (.word 64) bv64XorRingModel vals₁
              (.cons (mkEntryVal (ty := .downPos (.word 64)) (sec := secA) gGrade cell) (splitDeltaEnv sp δ).2)
              (w₁ :: δIds) := by
          refine ⟨?_, deltaMatches_mono hLe₁ hOld₁ hDR⟩
          rw [dite_eq_right hgnz]
          refine ⟨hw₁Lt, ?_⟩
          rw [extractEntryVal_mkEntryVal hgnz cell, projScalar_downPos (by intro h; cases h) cell]
          exact hProj₁
        obtain ⟨v₂, st'', vals₂, hEvalK, hTape, hBlind, hOff, hNonce, hCLen, hTrans,
            hw₂Lt, hProj₂, hs₂, ht₂, hLe₂, hOld₂, hInv₃⟩ :=
          ih φ _ st' pads φIds (w₁ :: δIds) hPads hInv₂
            (phiMatches_mono hLe₁ hOld₁ hPhi) hDeltaK hKRun
        have hEvalAll : (evalSem φ δ st (.shiftCommit holder tagWord gGrade hg sp rhs k)).1 = .ok v₂ st'' := by
          dsimp only [evalSem]
          simp only [hPubLocal, ↓reduceIte]
          exact hEvalK
        refine ⟨v₂, st'', vals₂, hEvalAll, hTape, hBlind, hOff,
          by dsimp only [termPadCount]; rw [ite_eq_left hPubLocal, Nat.zero_add]; exact hNonce,
          by
            dsimp only [evalCommitPortsXorAny, termCommitCount]
            dsimp only [st', cell, v₁] at hCLen
            simp only [hPubLocal, ↓reduceIte, List.length_cons] at hCLen ⊢
            omega,
          ?_, hw₂Lt, hProj₂, ?_, ?_, Nat.le_trans hLe₁ hLe₂,
          fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi), hInv₃⟩
        · intro hDef hAllTape hPadsEq
          dsimp only [termPadCount] at hAllTape hPadsEq
          rw [ite_eq_left hPubLocal, Nat.zero_add] at hAllTape hPadsEq
          have hPadsSt' : pads = extractPadTapeWords st' (termPadCount k) :=
            hPadsEq.trans (extractPadTapeWords_congr (termPadCount k) st st' rfl rfl)
          have hT := hTrans hDef hAllTape hPadsSt'
          dsimp only [evalCommitPortsXorAny, commitTranscriptOfPorts]
          dsimp only [st', cell, v₁] at hT
          simp only [hPubLocal, ↓reduceIte, List.headD_cons, List.tail_cons] at hT ⊢
          rw [hT, List.append_assoc, word64_encodeWords_eq]
          rfl
        · rw [hs₂]; dsimp only; rw [hs₁, List.map_congr_left (fun i hi => hOld₁ i (hInv.sBounds i hi))]
        · dsimp only [evalCommitPortsXorAny]
          dsimp only [st', cell, v₁] at ht₂ hMsgEq
          simp only [hPubLocal, ↓reduceIte] at ht₂ ⊢
          rw [ht₂]
          rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, hMsgEq, ht₁,
            List.map_congr_left (fun i hi => hOld₁ i (hInv.tBounds i hi))]
      · rw [ite_eq_right hPubLocal] at hAfterRhs
        dsimp only [termPadCount] at hPads
        rw [ite_eq_right hPubLocal] at hPads
        cases pads with
        | nil => dsimp only [List.length_nil] at hPads; omega
        | cons padVal restPads =>
          have hRestPads : restPads.length = termPadCount k := by
            dsimp only [List.length_cons] at hPads; omega
          obtain ⟨port, g₂, hMask, hModK⟩ := build_bind_some hAfterRhs
          obtain ⟨_, g₃, hMod, hKRun⟩ := build_bind_some hModK
          have hg₃ := build_modify_some hMod
          subst hg₃
          obtain ⟨vals₂, hpLt, hpVal, ht₂Eq, hs₂Eq, hPadAt, hLe₂, hOld₂, hInv₂⟩ :=
            maskedXor_spec (S := S) padVal hInv₁ hw₁Lt hMask
          have hLe₂' : vals₁.size ≤ vals₂.size := Nat.le_trans (Nat.le_succ _) hLe₂
          let st' : MachineState :=
            { st with
              transcript := st.transcript ++
                st.blindCommit tagWord (pIn + st.phaseOffset) holder
                  ((Ty.word (Sig := S) 64).encodeWords v₁) (st.padTape st.blindNonce)
              blindNonce := st.blindNonce + 1 }
          have hInv₃ : BuildInv bv64XorRingModel { g₂ with t := ⟨g₂.t.table.push port, g₂.w.size⟩ } vals₂ := by
            refine ⟨hInv₂.wSize, hInv₂.lenS, hInv₂.lenT, hInv₂.sumS, hInv₂.sumT,
              hInv₂.sBounds, ?_, hInv₂.hsBounds, hInv₂.htBounds, hInv₂.edgesOk⟩
            intro i hi
            dsimp only at hi
            rw [Array.toList_push] at hi
            rcases List.mem_append.mp hi with h1 | h2
            · exact hInv₂.tBounds i h1
            · obtain rfl := List.mem_singleton.mp h2; exact hpLt
          have hDeltaK :
              DeltaMatches (.word 64) bv64XorRingModel vals₂
                (.cons (mkEntryVal (ty := .downPos (.word 64)) (sec := secA) gGrade cell) (splitDeltaEnv sp δ).2)
                (w₁ :: δIds) := by
            refine ⟨?_, deltaMatches_mono (Nat.le_trans hLe₁ hLe₂')
              (fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)) hDR⟩
            rw [dite_eq_right hgnz]
            refine ⟨Nat.lt_of_lt_of_le hw₁Lt hLe₂', ?_⟩
            dsimp only [bv64XorRingModel, Ty.denote] at hProj₁ ⊢
            rw [extractEntryVal_mkEntryVal hgnz cell, projScalar_downPos (by intro h; cases h) cell]
            dsimp only [Ty.denote]
            rw [hOld₂ w₁ hw₁Lt]
            exact hProj₁
          obtain ⟨v₂, st'', vals₃, hEvalK, hTape, hBlind, hOff, hNonce, hCLen, hTrans,
              hw₃Lt, hProj₃, hs₃, ht₃, hLe₃, hOld₃, hInv₄⟩ :=
            ih φ _ st' restPads φIds (w₁ :: δIds) hRestPads hInv₃
              (phiMatches_mono (Nat.le_trans hLe₁ hLe₂')
                (fun i hi => (hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)) hPhi)
              hDeltaK hKRun
          have hNotPub : (secA == .pub && holder == .localProver) = false :=
            Bool.eq_false_iff.mpr hPubLocal
          have hEvalAll : (evalSem φ δ st (.shiftCommit holder tagWord gGrade hg sp rhs k)).1 = .ok v₂ st'' := by
            dsimp only [evalSem]
            simp only [hNotPub, Bool.false_eq_true, ↓reduceIte]
            exact hEvalK
          refine ⟨v₂, st'', vals₃, hEvalAll, hTape, hBlind, hOff,
            by dsimp only [termPadCount]; rw [ite_eq_right hPubLocal]; rw [hNonce]; dsimp only [st']; omega,
            by
              dsimp only [evalCommitPortsXorAny, termCommitCount]
              dsimp only [st', cell, v₁] at hCLen
              simp only [hNotPub, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.tail_cons] at hCLen ⊢
              omega,
            ?_, hw₃Lt, hProj₃, ?_, ?_, Nat.le_trans hLe₁ (Nat.le_trans hLe₂' hLe₃),
            fun i hi => (hOld₃ i (Nat.lt_of_lt_of_le hi (Nat.le_trans hLe₁ hLe₂'))).trans
              ((hOld₂ i (Nat.lt_of_lt_of_le hi hLe₁)).trans (hOld₁ i hi)), hInv₄⟩
          · intro hDef hAllTape hPadsEq
            dsimp only [termPadCount] at hAllTape hPadsEq
            rw [ite_eq_right hPubLocal] at hAllTape hPadsEq
            have hSome0 : (st.padTape st.blindNonce).isSome = true := by
              simpa only [Nat.add_zero] using hAllTape 0 (by omega)
            obtain ⟨stream, hStream⟩ := Option.isSome_iff_exists.mp hSome0
            have hPadsUnf : extractPadTapeWords st (1 + termPadCount k) =
                (stream 0).toBitVec ::
                  extractPadTapeWords { st with blindNonce := st.blindNonce + 1 } (termPadCount k) := by
              rw [Nat.add_comm 1 (termPadCount k), extractPadTapeWords, hStream]
              rfl
            rw [hPadsUnf] at hPadsEq
            obtain ⟨rfl, hRestEq⟩ := List.cons.inj hPadsEq
            have hRestSt' : restPads = extractPadTapeWords st' (termPadCount k) :=
              hRestEq.trans (extractPadTapeWords_congr (termPadCount k) _ _ rfl rfl)
            have hT := hTrans hDef (fun j hj => by
              dsimp only [st']
              have hIdx : st.blindNonce + 1 + j = st.blindNonce + (j + 1) := by omega
              rw [hIdx]
              exact hAllTape (j + 1) (by omega)) hRestSt'
            dsimp only [evalCommitPortsXorAny, commitTranscriptOfPorts]
            dsimp only [st', cell, v₁] at hT
            simp only [hNotPub, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at hT ⊢
            rw [hT, List.append_assoc, hDef, hStream, word64_encodeWords_eq,
              defaultBlindCommit, maskWords, maskWords]
            have hXorWord : UInt64.ofBitVec v₁bv ^^^ stream 0 =
                UInt64.ofBitVec (v₁bv ^^^ (stream 0).toBitVec) := by
              have h1 := u64_ofBitVec_xor v₁bv (stream 0).toBitVec
              rw [u64_ofBitVec_toBitVec] at h1
              exact h1.symm
            dsimp only [v₁bv, v₁] at hXorWord
            rw [hXorWord]
            rfl
          · rw [hs₃]; dsimp only
            rw [hs₂Eq, List.map_append, List.map_cons, List.map_nil, hPadAt,
              List.append_assoc, List.singleton_append, hs₁,
              List.map_congr_left (fun i hi =>
                (hOld₂ i (Nat.lt_of_lt_of_le (hInv.sBounds i hi) hLe₁)).trans
                  (hOld₁ i (hInv.sBounds i hi)))]
          · dsimp only [evalCommitPortsXorAny]
            dsimp only [st', cell, v₁] at ht₃ hMsgEq
            simp only [hNotPub, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at ht₃ ⊢
            rw [ht₃]
            rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.singleton_append, hpVal, hMsgEq, ht₂Eq, ht₁,
              List.map_congr_left (fun i hi =>
                (hOld₂ i (Nat.lt_of_lt_of_le (hInv.tBounds i hi) hLe₁)).trans
                  (hOld₁ i (hInv.tBounds i hi)))]
    · rw [ite_eq_right hAT] at hRun
      exact False.elim (build_fail_none hRun)
  all_goals exact False.elim (build_fail_none hRun)

/-- **Forward Value & XOR-Commitment Agreement for `lowerWordXor` (`lowerWordXor_evalSem_agrees`):**
Whenever `lowerWordXor t = some g`, evaluating `evalCsrDag bv64XorRingModel g` returns `some ys`
whose port `0` is `v` and whose remaining ports equal `evalCommitPortsXor φ δ st pads t`. -/
theorem lowerWordXor_evalSem_agrees
    (t : Term S Φ D p q (.word 64) s) (g : DiffGraph (BitVec 64))
    (hLower : lowerWordXor t = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (pads : List (BitVec 64)) (hPads : pads.length = termPadCount t) :
    ∃ (v : BitVec 64) (st' : MachineState) (ys : Array (BitVec 64)),
      (evalSem φ δ st t).1 = .ok v st' ∧
      evalCsrDag bv64XorRingModel g (encodeOpticInputs (.word 64) 0#64 φ δ pads) = some ys ∧
      ys.toList = v :: evalCommitPortsXor φ δ st pads t ∧
      ys[0]? = some v := by
  have hUnf := hLower
  unfold lowerWordXor Lowering.lower at hUnf
  obtain ⟨_, hGuardPhi, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  have hPhiAll : Φ.all (fun e => e.1 == .word 64) = true := by
    unfold guard at hGuardPhi; split at hGuardPhi <;> first | assumption | contradiction
  obtain ⟨⟨δIds₀, n₀⟩, hAlloc₀, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  obtain ⟨⟨w₀, g₀⟩, hRun₀, _⟩ := Option.bind_eq_some_iff.mp hUnf
  let phiList : List (BitVec 64) := encodePhiInputs (.word 64) 0#64 φ
  let deltaList : List (BitVec 64) := encodeDeltaInputs (.word 64) 0#64 δ
  let initList : List (BitVec 64) := phiList ++ deltaList
  have hPhiLen : phiList.length = Φ.length := encodePhiInputs_length (.word 64) 0#64 φ
  obtain ⟨hnEq, hDeltaM₀⟩ :=
    deltaMatches_init (.word 64) bv64XorRingModel δ phiList δIds₀ n₀ (hPhiLen.symm ▸ hAlloc₀)
  have hInitLen₀ : n₀ = initList.length := by rw [List.length_append]; exact hnEq
  have hPhiM₀ : PhiMatches (.word 64) bv64XorRingModel initList.toArray φ (List.range Φ.length) := by
    rw [List.range_eq_range']
    have h0 := phiMatches_init (.word 64) bv64XorRingModel φ [] deltaList hPhiAll
    have h0' : PhiMatches (.word 64) bv64XorRingModel
        ([] ++ (phiList ++ deltaList)).toArray φ
        (List.range' ([] : List (BitVec 64)).length Φ.length) := h0
    simpa only [List.nil_append, List.length_nil] using h0'
  have hInitInv₀ : BuildInv bv64XorRingModel (packHg n₀ (List.range n₀) [] []) initList.toArray := by
    refine ⟨by simp [packHg, hInitLen₀, List.size_toArray], rfl, rfl, rfl, rfl, ?_,
      fun _ hm => by simp [packHg] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by rw [hgEdges_pack] at hm; nomatch hm⟩
    intro i hi
    simp only [packHg, List.toList_toArray, List.mem_range] at hi
    show i < initList.toArray.size
    rw [List.size_toArray]
    rwa [← hInitLen₀]
  obtain ⟨v, st', vals₀, hEvalSem, _, _, _, _, _, _, hw₀Lt, hProj₀, hs₀, ht₀, _, _, hInv₀⟩ :=
    termXor_spec t φ δ st pads (List.range Φ.length) δIds₀ hPads
      hInitInv₀ hPhiM₀ hDeltaM₀ hRun₀
  rw [projScalar_self (Ty.word (Sig := S) 64) v] at hProj₀
  obtain ⟨ys, hCsr, hList, hPort0⟩ :=
    lower_finalize_agrees (.word 64) bv64XorRingModel Φ D
      (fun φIds δIds => Lowering.termXor φIds δIds t) g hLower
      φ δ pads v (evalCommitPortsXor φ δ st pads t)
      (fun δIds n _ hAlloc w g₁ hRun _ _ _ _ => by
        rw [hAlloc₀] at hAlloc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hAlloc)
        rw [hRun₀] at hRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRun)
        refine ⟨vals₀, hw₀Lt, (Option.some.inj hProj₀).symm, ?_, ?_, hInv₀⟩
        · dsimp only [bv64XorRingModel, Ty.denote] at hs₀ initList phiList deltaList ⊢
          rw [hs₀]
          simp only [packHg, List.toList_toArray, hInitLen₀]
          rw [map_range_getD 0#64 initList]
          rfl
        · have hZero : bv64XorRingModel.zero = 0#64 := rfl
          simp only [hZero, evalCommitPortsXor, Ty.denote] at ht₀ ⊢
          rw [ht₀]
          simp only [packHg, Array.toList_empty, List.map_nil, List.nil_append]
          exact evalCommitPortsXorAny_eq φ δ st pads t)
  exact ⟨v, st', ys, hEvalSem, hCsr, hList, hPort0⟩

/-- **Exact Transcript Alignment for XOR-Masked 64-Bit Words
(`evalCommitPortsXor_transcript_eq_evalSem`):**
When `lowerWordXor t = some g`, `st.blindCommit = defaultBlindCommit`, and `st.padTape` is
provisioned for all `termPadCount t` commitments starting at `st.blindNonce`, drawing the optic
pads from `extractPadTapeWords st (termPadCount t)` yields an exact bit-for-bit match between
`st'.transcript` from `evalSem` and `commitTranscriptOfPorts` applied to `evalCommitPortsXor`
(which equals the optic's output ports `ys.tail`). -/
theorem evalCommitPortsXor_transcript_eq_evalSem
    (t : Term S Φ D p q (.word 64) s) (g : DiffGraph (BitVec 64))
    (hLower : lowerWordXor t = some g)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (hDef : st.blindCommit = defaultBlindCommit)
    (hTape : ∀ k < termPadCount t, (st.padTape (st.blindNonce + k)).isSome = true) :
    let pads := extractPadTapeWords st (termPadCount t)
    ∃ (v : BitVec 64) (st' : MachineState) (ys : Array (BitVec 64)),
      (evalSem φ δ st t).1 = .ok v st' ∧
      st'.blindNonce = st.blindNonce + termPadCount t ∧
      st'.transcript = st.transcript ++
        commitTranscriptOfPorts st.phaseOffset t (evalCommitPortsXor φ δ st pads t) ∧
      evalCsrDag bv64XorRingModel g (encodeOpticInputs (.word 64) 0#64 φ δ pads) = some ys ∧
      ys.toList = v :: evalCommitPortsXor φ δ st pads t := by
  intro pads
  have hPads : pads.length = termPadCount t := extractPadTapeWords_length st (termPadCount t)
  have hUnf := hLower
  unfold lowerWordXor Lowering.lower at hUnf
  obtain ⟨_, hGuardPhi, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  have hPhiAll : Φ.all (fun e => e.1 == .word 64) = true := by
    unfold guard at hGuardPhi; split at hGuardPhi <;> first | assumption | contradiction
  obtain ⟨⟨δIds₀, n₀⟩, hAlloc₀, hUnf⟩ := Option.bind_eq_some_iff.mp hUnf
  obtain ⟨⟨w₀, g₀⟩, hRun₀, _⟩ := Option.bind_eq_some_iff.mp hUnf
  let phiList : List (BitVec 64) := encodePhiInputs (.word 64) 0#64 φ
  let deltaList : List (BitVec 64) := encodeDeltaInputs (.word 64) 0#64 δ
  let initList : List (BitVec 64) := phiList ++ deltaList
  have hPhiLen : phiList.length = Φ.length := encodePhiInputs_length (.word 64) 0#64 φ
  obtain ⟨hnEq, hDeltaM₀⟩ :=
    deltaMatches_init (.word 64) bv64XorRingModel δ phiList δIds₀ n₀ (hPhiLen.symm ▸ hAlloc₀)
  have hInitLen₀ : n₀ = initList.length := by rw [List.length_append]; exact hnEq
  have hPhiM₀ : PhiMatches (.word 64) bv64XorRingModel initList.toArray φ (List.range Φ.length) := by
    rw [List.range_eq_range']
    have h0 := phiMatches_init (.word 64) bv64XorRingModel φ [] deltaList hPhiAll
    have h0' : PhiMatches (.word 64) bv64XorRingModel
        ([] ++ (phiList ++ deltaList)).toArray φ
        (List.range' ([] : List (BitVec 64)).length Φ.length) := h0
    simpa only [List.nil_append, List.length_nil] using h0'
  have hInitInv₀ : BuildInv bv64XorRingModel (packHg n₀ (List.range n₀) [] []) initList.toArray := by
    refine ⟨by simp [packHg, hInitLen₀, List.size_toArray], rfl, rfl, rfl, rfl, ?_,
      fun _ hm => by simp [packHg] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by simp [packHg, packRows] at hm,
      fun _ hm => by rw [hgEdges_pack] at hm; nomatch hm⟩
    intro i hi
    simp only [packHg, List.toList_toArray, List.mem_range] at hi
    show i < initList.toArray.size
    rw [List.size_toArray]
    rwa [← hInitLen₀]
  obtain ⟨v, st', _, hEvalSem, _, _, _, hNonce, _, hTrans, _, _, _, _, _, _, _⟩ :=
    termXor_spec t φ δ st pads (List.range Φ.length) δIds₀ hPads
      hInitInv₀ hPhiM₀ hDeltaM₀ hRun₀
  obtain ⟨v', st'', ys, hEvalSem', hCsr, hYsList, _⟩ :=
    lowerWordXor_evalSem_agrees t g hLower φ δ st pads hPads
  have hOkEq := hEvalSem.symm.trans hEvalSem'
  injection hOkEq with hvEq hStEq
  subst hvEq; subst hStEq
  have hTrEq := hTrans hDef hTape rfl
  rw [evalCommitPortsXorAny_eq φ δ st pads t] at hTrEq
  exact ⟨v, st', ys, hEvalSem, hNonce, hTrEq, hCsr, hYsList⟩

/-- Lower a `.word 64` XOR-masked term directly into a secrecy-partitioned rank-1
`ProvableCircuit (BitVec 64)` via `compileCsrHypergraphWithPrivatePorts`:
- Only `.pub` `Φ` and live `.pub` `Δ` ports enter `c.numInputs` (`pubInputs`);
- All `.hid` `Φ`/`Δ` ports and all XOR blinding `pads` enter `privWires`;
- Public output pinning pins all committed transcript ports (`evalCommitPortsXor`) and pins return
  port `y[0]` **if and only if** `s = .pub`! -/
@[expose] def compileWordXorTermToCircuit
    (t : Term S Φ D p q (.word 64) s) (yPub : Array (BitVec 64)) :
    Option (Aurora.Proof.ProvableCircuit.ProvableCircuit (BitVec 64)) :=
  (lowerWordXor t).bind fun g =>
    Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts bv64XorRingModel g
      (opticInputPortIsPub Φ D (termPadCount t))
      (opticOutputPinMask s (termCommitCount t))
      yPub

/-- **Secrecy-Partition Theorem for `compileWordXorTermToCircuit`:** -/
theorem compileWordXorTermToCircuit_secrecy_partition
    (t : Term S Φ D p q (.word 64) s) (yPub : Array (BitVec 64))
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit (BitVec 64))
    (hComp : compileWordXorTermToCircuit t yPub = some c)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    c.numInputs = (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true ∧
    (encodePubOpticInputs (.word 64) 0#64 φ δ).size = c.numInputs ∧
    yPub.size = (if s == .pub then 1 else 0) + termCommitCount t := by
  obtain ⟨g, _, hCsr⟩ := Option.bind_eq_some_iff.mp hComp
  obtain ⟨hNumIn, _, _, hPinLen⟩ :=
    Aurora.Proof.ProvableCircuit.compileCsrHypergraphWithPrivatePorts_spec
      bv64XorRingModel g _ _ yPub c hCsr
  have hCntTrue := (opticInputPortIsPub_counts Φ D (termPadCount t)).1
  have hNumEq : c.numInputs = (phiPortIsPub Φ).count true + (deltaPortIsPub D).count true :=
    hNumIn.trans hCntTrue
  have hPubSize := (encodePubOpticInputs_size (.word 64) 0#64 φ δ).trans hNumEq.symm
  have hOutEq : yPub.size = (if s == .pub then 1 else 0) + termCommitCount t := by
    rw [← hPinLen]
    unfold opticOutputPinMask
    cases s == .pub with
    | true =>
      rw [List.count_cons_self, count_replicate_same true (termCommitCount t)]
      simp only [↓reduceIte]; omega
    | false =>
      rw [List.count_cons_of_ne (by decide), count_replicate_same true (termCommitCount t)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact ⟨hNumEq, hPubSize, hOutEq⟩

/-- **End-to-End Secrecy-Partitioned `.word 64` XOR Term → `ProvableCircuit` Soundness & Completeness:** -/
theorem compileWordXorTermToCircuit_sound
    (t : Term S Φ D p q (.word 64) s) (yPub : Array (BitVec 64))
    (c : Aurora.Proof.ProvableCircuit.ProvableCircuit (BitVec 64))
    (hComp : compileWordXorTermToCircuit t yPub = some c)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) :
    let xPub := encodePubOpticInputs (.word 64) 0#64 φ δ
    xPub.size = c.numInputs ∧
    ((∃ w, c.evalClear bv64XorRingModel xPub w = true) ↔
      ∃ (φ' : PhiEnv Φ) (δ' : DeltaEnv D) (pads' : List (BitVec 64))
        (v : BitVec 64) (st' : MachineState),
        PhiPubEq φ φ' ∧
        DeltaPubEq δ δ' ∧
        pads'.length = termPadCount t ∧
        (evalSem φ' δ' st t).1 = .ok v st' ∧
        yPub.toList = expectedPublicOutputs s v (evalCommitPortsXor φ' δ' st pads' t)) := by
  letI : DecidableEq (Ty.word (Sig := S) 64).denote := inferInstanceAs (DecidableEq (BitVec 64))
  obtain ⟨g, hLow, hCsr⟩ := Option.bind_eq_some_iff.mp hComp
  exact compilePartitionedTerm_sound (.word 64) bv64XorRingModel t yPub g c φ δ st
    (lower_context_sorts (.word 64) hLow) hCsr
    (fun φ' δ' pads' hPads => by
      obtain ⟨v, st', ys, hSem, hCsr, hYs, _⟩ :=
        lowerWordXor_evalSem_agrees t g hLow φ' δ' st pads' hPads
      exact ⟨v, st', ys, hSem, hCsr, hYs⟩)

/-- Closed concrete `GF2_192` blinded term witness for `compileSurfaceTermToCircuit`. -/
@[expose] def opticMasked192Term :
    Term stdAlgSig [(.alg .gf2_192, .pub)] [] 0 0 (.alg .gf2_192) .hid :=
  .letNeed (secA := .pub) .omega ⟨⟨by decide, by decide⟩, by decide⟩ .nil
    (.phiVar (.here rfl) .nil)
    (.shiftCommit (secA := .pub) .blindedTwoParty 11 .lin ⟨by decide, by decide⟩
      (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) .nil)
      (.algBin .mul
        (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) .nil)
        (.deltaVar (.here (by decide) rfl .nil))
        (.deltaVar (.here (by decide) rfl .nil)))
      (.ret (Nat.le_refl 0)
        (.algBin .add
          (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide)
            (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
          (.readCommitted (.deltaVar (.here (by decide) (by decide) (.cons (by decide) .nil))))
          (.deltaVar (.there (by decide) (.here (by decide) (by decide) .nil))))))

/-- Closed concrete mixed `.pub` + `.hid` `GF2_64` term witness (`Φ = [(.alg .gf2_64, .pub), (.alg .gf2_64, .hid)]`,
return secrecy `.hid`): verifies `c.numInputs = 1` (only the `.pub` input!) while the `.hid` input
and the `shiftCommit` OTP `pad` both live strictly inside `privWires`, and `yPub` pins ONLY the
1 blinded commitment (`y[0]` unpinned!). -/
@[expose] def opticHidInputMaskedTerm :
    Term stdAlgSig [(.alg .gf2_64, .pub), (.alg .gf2_64, .hid)] [] 0 0 (.alg .gf2_64) .hid :=
  .shiftCommit (secA := .hid) .blindedTwoParty 19 .lin ⟨by decide, by decide⟩ .nil
    (.algBin .mul .nil
      (.weakenSec (by decide) (.phiVar (sec := .pub) (.here rfl) .nil))
      (.phiVar (sec := .hid) (.there (.here rfl)) .nil))
    (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) (by decide) .nil))))

/-- Closed concrete `.word 64` blinded XOR term witness for `lowerWordXor` and
`evalCommitPortsXor_transcript_eq_evalSem`. -/
@[expose] def opticMaskedWordXorTerm :
    Term stdAlgSig [(.word 64, .pub)] [] 0 0 (.word 64) .hid :=
  .shiftCommit (secA := .pub) .blindedTwoParty 13 .lin ⟨by decide, by decide⟩ .nil
    (.bvBin .bitXor .nil (.phiVar (.here rfl) .nil) (.litWord 0x55aa55aa#64 .nil))
    (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) (by decide) .nil))))

theorem opticMasked_circuit_and_xor_witness :
    (((compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm
      #[GF2_64.one]).map Aurora.Proof.ProvableCircuit.ProvableCircuit.numInputs) == some 1) = true ∧
    (compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticMaskedSquareTerm
      #[GF2_64.zero, GF2_64.one]).isNone = true ∧
    (((compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_64 opticHidInputMaskedTerm
      #[GF2_64.one]).map Aurora.Proof.ProvableCircuit.ProvableCircuit.numInputs) == some 1) = true ∧
    (((compileSurfaceTermToCircuit (S := stdAlgSig) .gf2_192 opticMasked192Term
      #[GF2_192.one]).map Aurora.Proof.ProvableCircuit.ProvableCircuit.numInputs) == some 1) = true ∧
    (((compileWordXorTermToCircuit (S := stdAlgSig) opticMaskedWordXorTerm
      #[1#64]).map Aurora.Proof.ProvableCircuit.ProvableCircuit.numInputs) == some 1) = true ∧
    (lowerWordXor (S := stdAlgSig) opticMaskedWordXorTerm).isSome = true ∧
    termPadCount opticMaskedWordXorTerm = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

end Aurora.Surface.OpticVerifier
end
