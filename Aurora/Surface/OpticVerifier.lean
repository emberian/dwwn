module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsrInterface
public import Aurora.Surface.OpticFanout
public import Aurora.Exec.CatgradOpticPullback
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
  ⟨by cbv, rfl⟩

end Aurora.Surface.OpticVerifier
end
