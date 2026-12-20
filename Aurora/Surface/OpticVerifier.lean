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

/-! # From typed scalar terms to the shared CSR optic

Input order is Φ, live Δ slots, then one fresh pad per private commitment.
Output zero is the result, followed by commitment ports in execution order.
These ports are distinct from the private tape appended by reverse AD.
The projection models scalar values and cuts, not transcript serialization.
-/

public section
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

/-- Erased Δ slots retain their de Bruijn positions but occupy no input port.
A typed variable cannot select one. -/
@[expose] def lower (a : Ty S) (Φ : List (Ty S × SecrecyLabel)) (D : List (BindEntry S))
    (compile : List Nat → List Nat → Build a.denote Nat) : Option (DiffGraph a.denote) := do
  guard (Φ.all fun e => e.1 == a)
  let mut δ := #[]
  let mut n := Φ.length
  for d in D do
    δ := δ.push n
    if d.grade != .zero then
      guard (d.ty == a && d.grade != .bot)
      n := n+1
  let (w,g) ← (compile (List.range Φ.length) δ.toList).run (packHg n (List.range n) [] [])
  let m := g.w.size
  explicitCopies { g with
    s := ⟨g.s.table,m⟩, t := ⟨#[w] ++ g.t.table,m⟩
    hs := ⟨g.hs.lengths, ⟨g.hs.values.table,m⟩⟩
    ht := ⟨g.ht.lengths, ⟨g.ht.values.table,m⟩⟩ }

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

end Aurora.Surface.OpticVerifier
end
