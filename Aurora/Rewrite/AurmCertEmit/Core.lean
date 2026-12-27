module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.AurmCertEmit.Algebra
public import Aurora.MicroKernel.AurmArenaView
public import Aurora.MicroKernel.AuroracMicro
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.JudgeSpec.ArenaIntern
import all Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ModesAndGrades

/-!
# Program-derived AURM v2 conversion certificates

The producer may suggest rewrites freely. The receiver pins the two external
terms, checks the decoded wire against the default registry, and requires the
single ground conclusion to name precisely the two replayed CAM handles.
All decisions refer to the empty global environment and forbid unfolding.
-/

set_option backward.match.sparseCases false
public section

namespace Aurora.Core.Judge

@[expose] def GlobalEnv.empty : GlobalEnv := fun _ => none

end Aurora.Core.Judge

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro

/-- Exact readback binds the caller's syntax independently of arena numbering.
Even valid files for different terms can have the same two local handle numbers. -/
@[expose] def verifyAurmGoal (lhs rhs : ABT) (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b =>
    verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) &&
    decide (b.envEntries = #[] ∧ b.maxTrust = .kernelOnly ∧
      b.maxArenaBytes < AURM_MAX_ARENA_BYTES ∧
      groundArenaDecode b.groundArena b.targetConclH =
        some (convEq b.targetConvLhsH b.targetConvRhsH)) &&
    match toCamArena? b.camNodes with
    | none => false
    | some a =>
      letI : DecidableEq ABT := readbackEq
      decide (arenaGet? a b.targetConvLhsH = some lhs ∧
              arenaGet? a b.targetConvRhsH = some rhs)

/-- Additionally pin the local conversion pair for clients that supply an arena. -/
@[expose] def verifyAurmAt (l r : Nat) (lhs rhs : ABT) (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b => decide (l = b.targetConvLhsH ∧ r = b.targetConvRhsH) &&
              verifyAurmGoal lhs rhs bytes

/-- A single checked conversion, its exact root derivation, and both substitution
tests. The unfolding policy is an empty characteristic function in this judge. -/
@[expose] def CertifiedRewrite (lhs rhs : ABT) (bytes : ByteArray) : Prop :=
  verifyAurmBundle bytes = true ∧
  ConvRel Judge.GlobalEnv.empty (fun _ => false) lhs rhs ∧
  (∀ x y, x ≠ lhs ∨ y ≠ rhs → verifyAurmGoal x y bytes = false) ∧
  ∃ b, decodeAurm bytes = some b ∧
    b.usedArenaBytes bytes.size < AURM_MAX_ARENA_BYTES ∧
    b.rules = trustedKernelRules b.targetConvLhsH b.targetConvRhsH ∧
    checkArenaDerivTape b.groundArena b.rules .kernelOnly b.lobBudget b.derivSteps =
      some b.targetConclH ∧
    groundArenaDecode b.groundArena b.targetConclH =
      some (convEq b.targetConvLhsH b.targetConvRhsH) ∧
    verifyAurmAt b.targetConvLhsH b.targetConvRhsH lhs rhs bytes = true ∧
    ∀ l r, l ≠ b.targetConvLhsH ∨ r ≠ b.targetConvRhsH →
      verifyAurmAt l r lhs rhs bytes = false

theorem verifyAurmGoal_sound {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyAurmGoal lhs rhs bytes = true) : CertifiedRewrite lhs rhs bytes := by
  have accept := ok
  unfold verifyAurmGoal at ok
  cases hd : decodeAurm bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨v, env, trust, quota, root⟩, readback⟩ := ok
    have raw : verifyAurmBundle bytes = true := by
      unfold verifyAurmBundle
      rw [hd]
      exact v
    obtain ⟨b', hd', used, _, _, pinned, ⟨a, ha, _, ⟨x,y,hx,hy,rel⟩, _⟩, tape, _⟩ :=
      verifyAurmBundle_sound (fun g => g = convEq b.targetConvLhsH b.targetConvRhsH) bytes raw
    cases Option.some.inj (hd.symm.trans hd')
    rw [ha] at readback
    obtain ⟨left, right⟩ := of_decide_eq_true readback
    cases Option.some.inj (left.symm.trans hx)
    cases Option.some.inj (right.symm.trans hy)
    have he : b.toGlobalEnv = Judge.GlobalEnv.empty := by
      funext i
      unfold AurmBundle.toGlobalEnv
      rw [ha]
      change b.envAt a i = none
      unfold AurmBundle.envAt
      rw [env]
      rfl
    have hu : b.toUnfoldSet = (fun _ => false) := by
      unfold AurmBundle.toUnfoldSet
      rw [env]
      rfl
    rw [he, hu] at rel
    rw [trust] at tape
    refine ⟨raw, rel, ?_, b, hd, Nat.lt_of_le_of_lt used quota, pinned, tape, root, ?_, ?_⟩
    · intro u w other
      apply Bool.eq_false_iff.mpr
      intro forged
      unfold verifyAurmGoal at forged
      rw [hd] at forged
      simp only [ha, left, right, Bool.and_eq_true, decide_eq_true_eq,
        Option.some.injEq] at forged
      exact other.elim (fun h => h forged.2.1.symm) (fun h => h forged.2.2.symm)
    · simp only [verifyAurmAt, hd, accept, Bool.and_true, decide_eq_true_eq, and_self]
    · intro l r other
      apply Bool.eq_false_iff.mpr
      intro forged
      simp only [verifyAurmAt, hd, Bool.and_eq_true, decide_eq_true_eq] at forged
      exact other.elim (fun h => h forged.1.1) (fun h => h forged.1.2)

/-- The sole theorem step instantiates the leaf licensed by the conversion
tape. The ground DAG contains exactly its reachable atoms and conclusion. -/
@[expose] def closeTape (arena : HomoiconicArena) (l r : Nat)
    (steps : Array AurmConvStep) : AurmBundle :=
  let atoms : Array GroundNode := if l == r then #[⟨l, #[]⟩] else #[⟨l, #[]⟩, ⟨r, #[]⟩]
  let h := atoms.size
  { maxTrust := .kernelOnly, maxArenaBytes := AURM_MAX_ARENA_BYTES - 1, lobBudget := 0,
    camNodes := arena.nodes, envEntries := #[], targetConvLhsH := l, targetConvRhsH := r,
    convSteps := steps, groundArena := ⟨atoms.push ⟨convEqTag, #[0, h - 1]⟩⟩,
    rules := trustedKernelRules l r, targetConclH := h, derivSteps := #[⟨0, [], [], h⟩] }

/-- Focus and capture avoidance are precisely those of the kernel. -/
@[expose] def betaTarget : ABT → Option ABT
  | .node (.Cut pol) (.cons _ p (.cons _ _ (.cons _ body .nil))) =>
    if betaCutAllowed pol p then some (substAt 0 p body) else none
  | _ => none

/-- The second insertion can reuse the first root or extend the same arena. -/
theorem checkedExtends {a b : HomoiconicArena} {t : ABT} {h : CamHandle}
    (ok : a.internABT? t = some (b, h)) : a.Extends b := by
  have grow : a.Extends (a.internABT t).1 := (HomoiconicArena.internABT_grows t a).1
  rw [((HomoiconicArena.internABT?_spec _ _ _).mp ok).2] at grow
  exact grow

@[expose] def directClosed (a : HomoiconicArena) (l r : Nat) : Bool :=
  let es := evalNodes a.nodes
  (evalHandle? es l a.nodes.size).isSome && (evalHandle? es r a.nodes.size).isSome

/-- The direct producer selects the same evaluation step for both interned
endpoints as it would by evaluating the caller's terms separately. -/
theorem directClosed_eq {lhs rhs : ABT} {a b : HomoiconicArena} {l r : CamHandle}
    (hl : HomoiconicArena.empty.internABT? lhs = some (a, l))
    (hr : a.internABT? rhs = some (b, r)) :
    directClosed b l.toNat r.toNat =
      ((evalPrim64 b.nodes.size lhs).isSome && (evalPrim64 b.nodes.size rhs).isSome) := by
  obtain ⟨va, left, _⟩ := HomoiconicArena.internABT_checked_roundtrip _
    HomoiconicArena.empty_valid _ _ _ hl
  obtain ⟨vb, right, _⟩ := HomoiconicArena.internABT_checked_roundtrip _ va _ _ _ hr
  have ex := checkedExtends hr
  have left' := HomoiconicArena.readAt_extends ex _ _ l.toNat lhs ex.size left
  obtain ⟨ts, lowered⟩ := lowerTerms_total (nodes := b.nodes) (by
    intro i n hn
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp hn
    exact eq ▸ vb.scopes i lt)
  have rb := lowerTerms_readback lowered
  have agrees (i : Nat) (t : ABT) (ok : b.readAt b.nodes.size i = some t) :
      evalHandle? (evalNodes b.nodes) i b.nodes.size = evalPrim64 b.nodes.size t := by
    apply evalHandle?_eq rb
    refine HomoiconicArena.readAt_table (fun j nd hn k => ?_) _ _ _ ok
    obtain ⟨u, hu, here, back⟩ := rb.node j nd hn
    exact ⟨u, hu, (here.reads (i := j) k back).2⟩
  simp only [directClosed, agrees l.toNat lhs left', agrees r.toNat rhs right]

/-- The polynomial pool bounds distinct monomials. It does not bound
visits by a tree evaluator on shared input. Before invoking reflection,
allow at most one arena's worth of expanded occurrences per handle. Count
in topological order, summing each occurrence of a repeated edge. The
general arena replay API remains available for larger shared diagrams. -/
@[expose] def wordReadbackFits (ns : Array ArenaNode24) (limit : Nat := MAX_CAM_NODES) : Bool :=
  let sizes : Option (Array Nat) := ns.foldlM (fun sizes n => do
    let count ← (camKids n).foldlM (fun acc e => do
      let k ← sizes[e.2]?
      guard (acc + k ≤ limit)
      return acc + k) 1
    guard (count ≤ limit)
    return sizes.push count) #[]
  sizes.isSome

theorem wordReadbackFits_repeated :
    let add := fun i => ArenaNode24.opNode (.kernel (.Prim64 (.bin .add))) [(0,i), (0,i)]
    let ns := #[ArenaNode24.bvar 5, add 0, add 1]
    wordReadbackFits ns 7 = true ∧ wordReadbackFits ns 6 = false ∧
      wordReadbackFits #[add 0] 7 = false := by decide +kernel

/-- One reverse pass suffices because CAM edges point strictly backwards.
A dead node (including the old root in an extended arena) costs nothing. -/
@[expose] def liveWordNodes (ns : Array ArenaNode24) (root : Nat) : List Nat :=
  let marks := (List.range ns.size).foldr (fun i used =>
    if used[i]? != some true then used else
      (camKids (ns[i]?.getD (.bvar 0))).foldl
        (fun bits e => bits.setIfInBounds e.2 true) used)
    ((Array.replicate ns.size false).setIfInBounds root true)
  (List.range ns.size).filter fun i => marks[i]? == some true

/-- Raw kernel conversion interprets all primitive arithmetic as wrapping
words. Scalar clients must use the regime-bound entry point below. -/
@[expose] def directBundle (lhs rhs : ABT) : Option AurmBundle := do
  let (a, l) ← HomoiconicArena.empty.internABT? lhs
  let (a, r) ← a.internABT? rhs
  guard (a.nodes.size ≤ MAX_CAM_NODES && wordReadbackFits a.nodes)
  let l := l.toNat
  let r := r.toNat
  guard (l != r)
  let step : AurmConvStep :=
    if betaTarget lhs == some rhs then .betaCut l r
    else if directClosed a l r then .normEval l r a.nodes.size
    else .normPolyEq l r
  return closeTape a l r #[step]

/-! ## Demand-driven DAG optimizer -/

/-- Split p = x * q + r in the commutative word ring. The least atom is
first wherever it occurs, since each monomial is already sorted. -/
@[expose] def splitFactor (x : ABT) (p : PrimPoly) : PrimPoly × PrimPoly :=
  p.foldr (fun term (q,r) => match term with
    | (c, a :: rest) =>
      if abtEq a.term x then ((c, rest) :: q, r) else (q, term :: r)
    | _ => (q, term :: r)) ([], [])

/-- Emit a multivariate Horner expression. Each recursive path either
removes one atom occurrence or drops the first term. -/
@[expose] def horner : Nat → PrimPoly → ABT
  | _, [] => mkPrimLit 0
  | 0, p => polyToABT p
  | fuel + 1, (c, []) :: rest =>
    if rest.isEmpty then mkPrimLit c else mkPrimBin .add (horner fuel rest) (mkPrimLit c)
  | fuel + 1, (c, a :: ms) :: rest =>
    let (q,r) := splitFactor a.term rest
    let coeff := horner fuel ((c, ms) :: q)
    let product := if coeff == mkPrimLit 1 then a.term else mkPrimBin .mul coeff a.term
    if r.isEmpty then product else mkPrimBin .add product (horner fuel r)

/-- The bounded handle calculation runs before the tree normalizer. Skip
expansion for opaque operators, expensive products or growing output. -/
@[expose] def selectArithmetic (poly : Bool) (arena : HomoiconicArena) (h : Nat)
    (t : ABT) (value : Option UInt64) : Option (ABT × Bool) := do
  let .node (.Prim64 (.bin _)) _ := t | none
  if let some w := value then return (mkPrimLit w, false)
  guard (poly && wordReadbackFits arena.nodes && checkHandlePoly arena.nodes h h)
  let p ← normPoly t
  let u := horner (p.length + 16) p
  let (next, dest) ← arena.internABT? u
  guard (dest.toNat != h && (liveWordNodes next.nodes dest.toNat).length ≤
    (liveWordNodes arena.nodes h).length)
  return (u, true)

/-- The term-facing specification, including the existing polynomial fallback. -/
@[expose] def arithmeticTarget (poly : Bool) (arena : HomoiconicArena) (h : Nat)
    (t : ABT) : Option (ABT × Bool) :=
  selectArithmetic poly arena h t (evalPrim64 arena.nodes.size t)

/-- The substitution table is keyed by original handle. Arithmetic entries are
keyed by the current arena's handles, including new terms from beta and Horner. -/
structure Builder where
  arena : HomoiconicArena
  tape : Array AurmConvStep
  terms : Array ABT
  mapped : Array (Option Nat)
  evals : Array (Nat × UInt64)
  evals_eq : evals = evalNodes arena.nodes

@[expose] def Builder.start (a : HomoiconicArena) (terms : Array ABT) : Builder :=
  ⟨a, #[], terms, Array.replicate a.nodes.size none, evalNodes a.nodes, rfl⟩

@[expose] def Builder.target (s : Builder) (poly : Bool) (i : Nat) (t : ABT) :
    Option (ABT × Bool) :=
  selectArithmetic poly s.arena i t (evalHandle? s.evals i s.arena.nodes.size)

theorem Builder.target_eq (s : Builder) (poly : Bool) {ts : Array ABT}
    (rb : Readback s.arena.nodes ts) {i : Nat} {t : ABT} (ht : ts[i]? = some t) :
    s.target poly i t = arithmeticTarget poly s.arena i t := by
  unfold Builder.target arithmeticTarget
  rw [s.evals_eq, evalHandle?_eq rb ht]

theorem evalSuffix (s : Builder) (b : HomoiconicArena) (ex : s.arena.Extends b) :
    b.nodes.foldl (fun es nd => es.push (evalNode es nd)) s.evals s.arena.nodes.size =
      evalNodes b.nodes := by
  have old : b.nodes.extract 0 s.arena.nodes.size = s.arena.nodes := by
    apply Array.ext
    · rw [Array.size_extract_of_le ex.size, Nat.sub_zero]
    · intro i _ hi
      have eq := ex.slots i hi
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi ex.size),
        Array.getElem?_eq_getElem hi] at eq
      simp only [Array.getElem_extract, Nat.zero_add]
      exact Option.some.inj eq
  have full : s.arena.nodes ++ b.nodes.extract s.arena.nodes.size b.nodes.size = b.nodes := by
    have join := Array.extract_append_extract (as := b.nodes) (i := 0)
      (j := s.arena.nodes.size) (k := b.nodes.size)
    rwa [old, Nat.zero_min, Nat.max_eq_right ex.size, Array.extract_size] at join
  rw [Array.foldl_eq_foldl_extract, s.evals_eq]
  unfold evalNodes
  rw [← Array.foldl_append, full]

/-- Fold only the suffix allocated by the interner. Reusing an existing node
does no evaluation. The proof records equality with a full fold for either case. -/
@[expose] def Builder.extend (s : Builder) (b : HomoiconicArena) (ex : s.arena.Extends b) : Builder :=
  { s with arena := b
           evals := b.nodes.foldl (fun es nd => es.push (evalNode es nd)) s.evals s.arena.nodes.size
           evals_eq := evalSuffix s b ex }

@[expose] def Builder.record (s : Builder) (i h : Nat) (t : ABT) : Builder :=
  { s with terms := s.terms.setIfInBounds i t, mapped := s.mapped.setIfInBounds i (some h) }

/-- A memo hit must read the exact term and handle published for this
source slot. Recording a result leaves every other slot, the arena and
the accumulated evidence unchanged. -/
theorem Builder.record_exact (s : Builder) (i h : Nat) (t : ABT)
    (ht : i < s.terms.size) (hm : i < s.mapped.size) :
    let next := s.record i h t
    next.terms[i]? = some t ∧ next.mapped[i]? = some (some h) ∧
    next.arena = s.arena ∧ next.tape = s.tape ∧
    ∀ j, i ≠ j → next.terms[j]? = s.terms[j]? ∧ next.mapped[j]? = s.mapped[j]? := by
  intro next
  refine ⟨Array.getElem?_setIfInBounds_self_of_lt ht,
    Array.getElem?_setIfInBounds_self_of_lt hm, rfl, rfl, ?_⟩
  intro j ne
  exact ⟨Array.getElem?_setIfInBounds_ne ne, Array.getElem?_setIfInBounds_ne ne⟩

/-- At an intervening redex, discharge all pending congruences in a
single sweep, and connect the actual reductions by transitivity. -/
@[expose] def Builder.link (s : Builder) (origin fromH : Nat) (u : ABT)
    (step : Nat → Nat → AurmConvStep) : Option (Builder × Nat) := do
  let ⟨(arena, toH), ok⟩ ← (s.arena.internABT? u).attach
  guard (arena.nodes.size ≤ MAX_CAM_NODES)
  let proof := if origin == fromH then s.tape else s.tape.push (.sweepCong origin fromH)
  let tape := proof.push (step fromH toH.toNat)
  let tape := if origin == fromH then tape else
    tape.push (.trans (proof.size - 1) proof.size)
  guard (tape.size ≤ MAX_CONV_STEPS)
  return ({ s.extend arena (checkedExtends ok) with tape }, toH.toNat)

/-- The local machine contracts newly exposed cuts before attempting
arithmetic again. Fuel is the wire step bound, including cyclic redexes. -/
@[expose] def finishNode (poly : Bool) (i : Nat) (root : Bool) :
    Nat → Builder → Nat → ABT → Option Builder
  | 0, _, _, _ => none
  | fuel + 1, s, h, t => do
    if let some u := (match t with
        | .node (.Cut _) _ => if wordReadbackFits s.arena.nodes then betaTarget t else none
        | _ => none) then
      let (s, next) ← s.link i h u AurmConvStep.betaCut
      return ← finishNode poly i false fuel s next u
    if let some (u, ring) := s.target poly h t then
      let step := if ring then AurmConvStep.normPolyEq
        else fun l r => AurmConvStep.normEval l r s.arena.nodes.size
      let (s, next) ← s.link i h u step
      return s.record i next u
    guard (!root || i != h)
    let tape := if root then s.tape.push (.sweepCong i h)
      else s.tape
    return ({ s with tape } : Builder).record i h t

/-- Rebuild one parent using the already-optimized children. Binder
counts and complete operator payloads survive this operation unchanged. -/
@[expose] def remapNode (mapped : Array (Option Nat)) : ArenaNode24 → Option ArenaNode24
  | .bvar i hid => some (.bvar i hid)
  | .opNode op kids w hid => do
    let edges ← kids.mapM fun (k,h) => do
      let some target ← mapped[h]? | none
      return (k, target)
    return .opNode op edges w hid

/-- Compile maximal arithmetic regions directly. Else traverse each
distinct source node once, preserving sharing and deferring congruence
until the next redex or the root. Fuel decreases on strict back edges. -/
@[expose] def visit (poly : Bool) : Nat → Bool → Nat → Builder → Option Builder
  | 0, _, _, _ => none
  | fuel + 1, root, i, s => do
    if (← s.mapped[i]?).isSome then return s
    let old ← s.terms[i]?
    if let some (u, ring) := s.target poly i old then
      let step := if ring then AurmConvStep.normPolyEq
        else fun l r => AurmConvStep.normEval l r s.arena.nodes.size
      let (s, next) ← s.link i i u step
      return s.record i next u
    let nd ← s.arena.nodes[i]?
    let s ← (camKids nd).foldlM (fun st edge => visit poly fuel false edge.2 st) s
    let rebuilt ← remapNode s.mapped nd
    let ⟨(arena, h), ok⟩ ← (s.arena.internNode24? rebuilt).attach
    guard (arena.nodes.size ≤ MAX_CAM_NODES)
    let t ← lowerNode s.terms nd
    have ex : s.arena.Extends arena := by
      have ext := HomoiconicArena.internNode24_extends s.arena rebuilt
      rw [((HomoiconicArena.internNode24?_spec _ _ _).mp ok).2] at ext
      exact ext
    finishNode poly i root MAX_CONV_STEPS (s.extend arena ex) h.toNat t

/-- A pair of caller-specified terms may need work on *both* sides.
Share the source arena and visit each redex once. The final sweep uses
the checked reductions, including those under unchanged parents. -/
@[expose] def joinBundle (lhs rhs : ABT) : Option AurmBundle := do
  let (a, l) ← HomoiconicArena.empty.internABT? lhs
  let (a, r) ← a.internABT? rhs
  guard (a.nodes.size ≤ MAX_CAM_NODES && wordReadbackFits a.nodes)
  let terms ← lowerTerms a.nodes
  let s ← visit true a.nodes.size false l.toNat (Builder.start a terms)
  let s ← visit true a.nodes.size false r.toNat s
  guard (s.tape.size < MAX_CONV_STEPS)
  return closeTape s.arena l.toNat r.toNat (s.tape.push (.sweepCong l.toNat r.toNat))

/-- Publish only after reading both endpoints back from the actual bytes. -/
@[expose] def checkedBytes (lhs rhs : ABT) (b : AurmBundle) : Option ByteArray :=
  let bytes := encodeAurm b
  letI : DecidableEq ABT := readbackEq
  if lhs ≠ rhs ∧ verifyAurmGoal lhs rhs bytes = true then some bytes else none

theorem checkedBytes_sound {lhs rhs : ABT} {bytes : ByteArray} {b : AurmBundle}
    (ok : checkedBytes lhs rhs b = some bytes) : CertifiedRewrite lhs rhs bytes := by
  unfold checkedBytes at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    exact verifyAurmGoal_sound checked.2
  · cases ok

/-- Try a single theory step first. For reductions inside a larger
context, let the two inputs meet via the optimizer's congruence sweep. -/
@[expose] def certifyRewriteToAurm (lhs rhs : ABT) : Option ByteArray :=
  (directBundle lhs rhs).bind (checkedBytes lhs rhs) <|>
  (joinBundle lhs rhs).bind (checkedBytes lhs rhs)

theorem certifyRewriteToAurm_sound {lhs rhs : ABT} {bytes : ByteArray}
    (ok : certifyRewriteToAurm lhs rhs = some bytes) : CertifiedRewrite lhs rhs bytes := by
  unfold certifyRewriteToAurm at ok
  cases h : (directBundle lhs rhs).bind (checkedBytes lhs rhs) with
  | some data =>
    rw [h] at ok
    cases ok
    obtain ⟨b, _, eq⟩ := Option.bind_eq_some_iff.mp h
    exact checkedBytes_sound eq
  | none =>
    rw [h] at ok
    change (joinBundle lhs rhs).bind (checkedBytes lhs rhs) = some bytes at ok
    obtain ⟨b, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    exact checkedBytes_sound eq

@[expose] def optimizeArenaBundle (poly : Bool) (a : HomoiconicArena) (l : CamHandle) :
    Option (ABT × AurmBundle) := do
  let i := l.toNat
  guard (a.nodes.size ≤ MAX_CAM_NODES)
  let terms ← lowerTerms a.nodes
  let final ← visit poly a.nodes.size true i (Builder.start a terms)
  let some r ← final.mapped[i]? | none
  return (← final.terms[i]?, closeTape final.arena i r final.tape)

/-! ## Arena entry point

The receiver compares the annotated source prefix and the two root
handles. Compiled replay uses isCamArenaNodesFast. The prefix theorem
supplies the readback only in the proof. Production builds a shared ABT
table and bounds expansion before beta substitution or tree normalization.
-/

@[expose] def readSource (ns : Array ArenaNode24) (i : Nat) : Option ABT :=
  (lowerTerms ns).bind fun ts => ts[i]?

private theorem source_of_cam {ns : Array ArenaNode24} {a : Aurora.Proof.PresSquares.CamArena}
    {h : Nat} {x : ABT} (ha : toCamArena? ns = some a) (atH : arenaGet? a h = some x) :
    readSource ns h = some x := by
  obtain ⟨ts, hl, _, _, _, get⟩ := toCamArena?_spec ha
  unfold readSource
  rw [hl, Option.bind_some, ← get]
  exact atH

/-- Verify against an external graph, including its root and the requested
output handle. No comparison of expanded source and target trees is needed. -/
@[expose] def verifyAurmArena (src : HomoiconicArena) (l : CamHandle) (r : Nat)
    (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b =>
    src.checkHomoiconicArenaValid && decide (l.toNat < src.nodes.size) &&
    decide (b.camNodes = src.nodes ++ b.camNodes.extract src.nodes.size b.camNodes.size ∧
      l.toNat = b.targetConvLhsH ∧ r = b.targetConvRhsH) &&
    verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) &&
    decide (b.envEntries = #[] ∧ b.maxTrust = .kernelOnly ∧
      b.maxArenaBytes < AURM_MAX_ARENA_BYTES ∧
      groundArenaDecode b.groundArena b.targetConclH =
        some (convEq b.targetConvLhsH b.targetConvRhsH))

theorem verifyAurmArena_sound {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray}
    (ok : verifyAurmArena src l r bytes = true) :
    src.Valid ∧ ∃ t u b, readSource src.nodes l.toNat = some t ∧ decodeAurm bytes = some b ∧
      l.toNat = b.targetConvLhsH ∧ r = b.targetConvRhsH ∧
      readSource b.camNodes r = some u ∧ CertifiedRewrite t u bytes := by
  unfold verifyAurmArena at ok
  cases hd : decodeAurm bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨valid, existsSrc⟩, fronts, hl, hr⟩, v⟩, strict⟩ := ok
    have raw : verifyAurmBundle bytes = true := by
      unfold verifyAurmBundle
      rw [hd]
      exact v
    obtain ⟨b', hd', _, _, _, _, ⟨a, ha, _, ⟨x,u,hx,hu,_⟩, _⟩, _⟩ :=
      verifyAurmBundle_sound eqGroundSem bytes raw
    cases Option.some.inj (hd.symm.trans hd')
    have baseRead := ha
    rw [fronts] at baseRead
    obtain ⟨a₀, ha₀, get⟩ := toCamArena?_prefix baseRead
    have ht := source_of_cam ha₀ ((get _ existsSrc).trans (hl.symm ▸ hx))
    refine ⟨(HomoiconicArena.checkHomoiconicArenaValid_iff src).mp valid,
      x, u, b, ht, rfl, hl, hr, ?_, verifyAurmGoal_sound ?_⟩
    · rw [hr]
      exact source_of_cam ha hu
    · unfold verifyAurmGoal
      rw [hd]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ha]
      exact ⟨⟨v, strict⟩, hx, hu⟩

/-- The returned handle is in the extended arena carried by the bytes. -/
@[expose] def optimizeAndCertifyArena (src : HomoiconicArena) (root : CamHandle) :
    Option (Nat × ByteArray) :=
  if src.checkHomoiconicArenaValid then
    (optimizeArenaBundle true src root).bind fun (_, b) =>
      let bytes := encodeAurm b
      if root.toNat ≠ b.targetConvRhsH ∧ verifyAurmArena src root b.targetConvRhsH bytes = true then
        some (b.targetConvRhsH, bytes)
      else none
  else none

theorem optimizeAndCertifyArena_sound {src : HomoiconicArena} {l : CamHandle} {r : Nat}
    {bytes : ByteArray} (ok : optimizeAndCertifyArena src l = some (r, bytes)) :
    src.Valid ∧ ∃ t u b, readSource src.nodes l.toNat = some t ∧ decodeAurm bytes = some b ∧
      l.toNat = b.targetConvLhsH ∧ r = b.targetConvRhsH ∧
      readSource b.camNodes r = some u ∧ CertifiedRewrite t u bytes := by
  unfold optimizeAndCertifyArena at ok
  split at ok
  · obtain ⟨⟨_,b⟩, _, h⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at h
    split at h
    · rename_i checked
      cases h
      exact verifyAurmArena_sound checked.2
    · cases h
  · cases ok

/-! ## Nontrivial algebraic certificates -/

/-- A producer result carries checked external syntax, independently replayable
bytes and proof that it actually rewrote the caller's program. -/
structure CertifiedAurmBundle where
  lhs : ABT
  rhs : ABT
  bytes : ByteArray
  changed : lhs ≠ rhs
  verified : CertifiedRewrite lhs rhs bytes

/-- A changed external goal also requires two distinct local handles in
the decoded file, even if a producer builds a noncanonical arena. -/
theorem certifiedRewrite_nontrivial (c : CertifiedAurmBundle) :
    c.lhs ≠ c.rhs ∧ verifyAurmBundle c.bytes = true ∧
    ConvRel Judge.GlobalEnv.empty (fun _ => false) c.lhs c.rhs ∧
    ∃ b, decodeAurm c.bytes = some b ∧ b.targetConvLhsH ≠ b.targetConvRhsH := by
  obtain ⟨b, hd, _, _, _, _, pin, _⟩ := c.verified.2.2.2
  refine ⟨c.changed, c.verified.1, c.verified.2.1, b, hd, ?_⟩
  intro same
  unfold verifyAurmAt at pin
  rw [hd] at pin
  have check := Bool.right_eq_true_of_and_eq_true pin
  unfold verifyAurmGoal at check
  rw [hd] at check
  have read := Bool.right_eq_true_of_and_eq_true check
  cases ha : toCamArena? b.camNodes with
  | none => rw [ha] at read; cases read
  | some a =>
    rw [ha] at read
    obtain ⟨hl, hr⟩ := of_decide_eq_true read
    rw [same] at hl
    exact c.changed (Option.some.inj (hl.symm.trans hr))

/-- Reflexive goals are outside the rewrite API even if admitted by conversion. -/
@[expose] def certifiedRewrite (goal : ABT × ABT) : Option CertifiedAurmBundle :=
  if ne : goal.1 ≠ goal.2 then
    match h : certifyRewriteToAurm goal.1 goal.2 with
    | none => none
    | some bs => some ⟨goal.1, goal.2, bs, ne, certifyRewriteToAurm_sound h⟩
  else none

theorem certifiedRewrite_endpoints {goal : ABT × ABT} {c : CertifiedAurmBundle}
    (ok : certifiedRewrite goal = some c) : c.lhs = goal.1 ∧ c.rhs = goal.2 := by
  unfold certifiedRewrite at ok
  split at ok
  · split at ok
    · cases ok
    · cases ok; exact ⟨rfl, rfl⟩
  · cases ok

/-! ## Scalar replay

A field proof carries the AURM CAM section of the ordered pair under
a constructor labelled by the regime. It has no word conversion tape.
The receiver checks this section against the two external terms, then
normalizes their coefficients in its own ring. A word proof instead
carries the ordinary v2 conversion with the same endpoint checks. -/

variable {R : Type}

@[expose] def ScalarCodec.claim (s : ScalarCodec R) (lhs rhs : ABT) : ABT :=
  .node (.Con s.tag.val 2) (.cons 0 lhs (.cons 0 rhs .nil))

@[expose] def ScalarCodec.fieldBytes (s : ScalarCodec R) (lhs rhs : ABT) :
    Option ByteArray := do
  let (a, _) ← HomoiconicArena.empty.internABT? (s.claim lhs rhs)
  encodeArena? a

@[expose] def scalarEvidence (s : ScalarCodec R) (lhs rhs : ABT) (bytes : ByteArray) : Bool :=
  if s.tag.val = 2 then
    (decodeAurm bytes).any (fun b => wordReadbackFits b.camNodes) && verifyAurmGoal lhs rhs bytes
  else
    match decodeArena? bytes with
    | none => false
    | some ns =>
      letI : DecidableEq ABT := readbackEq
      (decodeAurm bytes).isNone && wordReadbackFits ns && isCamArenaNodes ns &&
        decide (readSource ns (ns.size - 1) = some (s.claim lhs rhs))

/-- Both parses must succeed. Even a pair of equal unsupported terms fails.
A shared input must fit the occurrence budget before tree normalization. -/
@[expose] def verifyScalarRewrite (s : ScalarCodec R) (lhs rhs : ABT) (bytes : ByteArray) : Bool :=
  scalarEvidence s lhs rhs bytes &&
    s.samePolynomial MAX_CAM_NODES lhs rhs

theorem verifyScalarRewrite_value {s : ScalarCodec R} {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyScalarRewrite s lhs rhs bytes = true) (ρ : Nat → R) :
    ∃ v, s.readRing ρ lhs = some v ∧ s.readRing ρ rhs = some v :=
  s.samePolynomial_sound (Bool.and_eq_true_iff.mp ok).2 ρ

theorem verifyScalarRewrite_sound {s : ScalarCodec R} {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyScalarRewrite s lhs rhs bytes = true) (ρ : Nat → R) :
    s.readRing ρ lhs = s.readRing ρ rhs := by
  obtain ⟨_, left, right⟩ := verifyScalarRewrite_value ok ρ
  exact left.trans right.symm

/-- A non-word cancellation accepted on open inputs. The same CAM
section cannot serve as word evidence. -/
theorem verifyScalarRewrite_witness :
    let s := ScalarCodec.fp61
    let x := s.input 0
    let lhs := mkPrimBin .add x (mkPrimLit 0)
    let rhs := x
    ∃ bytes, verifyScalarRewrite s lhs rhs bytes = true ∧
      verifyScalarRewrite ScalarCodec.prim64 lhs rhs bytes = false := by
  intro s x lhs rhs
  let a := { HomoiconicArena.empty with nodes := #[.bvar 1 false, lit 0, bin .add 0 1,
    appNode (.kernel (.Con 1 2)) [2,0]] }
  refine ⟨encodeArena a, ?_, ?_⟩
  · rw [verifyScalarRewrite, scalarEvidence, ite_eq_right (by decide +kernel),
      encodeArena_roundtrip a (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · decide +kernel

theorem verifyScalarRewrite_word {s : ScalarCodec R} {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyScalarRewrite s lhs rhs bytes = true) (word : s.tag.val = 2) :
    HEq s.ring Aurora.Target.Receiver.u64RingModel ∧ CertifiedRewrite lhs rhs bytes := by
  have check := (Bool.and_eq_true_iff.mp ok).1
  rw [scalarEvidence, ite_eq_left word] at check
  exact ⟨(s.word word).1, verifyAurmGoal_sound (Bool.and_eq_true_iff.mp check).2⟩

/-- An accepted field file contains no v2 word tape. Its root names both
terms in order with the selected regime. -/
theorem verifyScalarRewrite_field {s : ScalarCodec R} {lhs rhs : ABT} {bytes : ByteArray}
    (ok : verifyScalarRewrite s lhs rhs bytes = true) (field : s.tag.val ≠ 2) :
    decodeAurm bytes = none ∧ ∃ ns, decodeArena? bytes = some ns ∧
      wordReadbackFits ns = true ∧ isCamArenaNodes ns = true ∧
      readSource ns (ns.size - 1) = some (s.claim lhs rhs) := by
  have check := (Bool.and_eq_true_iff.mp ok).1
  rw [scalarEvidence, ite_eq_right field] at check
  cases h : decodeArena? bytes with
  | none => rw [h] at check; cases check
  | some ns =>
    simp only [h, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at check
    exact ⟨check.1.1.1, ns, rfl, check.1.1.2, check.1.2, check.2⟩

/-- No byte string is evidence in both formats. A field section has no AURM
header, while word evidence must decode as one, for every pair of terms. -/
theorem verifyScalarRewrite_regime_disjoint {α : Type} {s : ScalarCodec R} {t : ScalarCodec α}
    {lhs rhs l r : ABT} {bytes : ByteArray}
    (ok : verifyScalarRewrite s lhs rhs bytes = true) (field : s.tag.val ≠ 2)
    (word : t.tag.val = 2) : verifyScalarRewrite t l r bytes = false := by
  have header := (verifyScalarRewrite_field ok field).1
  rw [verifyScalarRewrite, scalarEvidence, ite_eq_left word, header]
  all_goals rfl

/-- The indexed proof prevents a consumer from forgetting the selected
interpretation when moving a certificate between scalar passes. -/
structure ScalarRewrite (s : ScalarCodec R) where
  lhs : ABT
  rhs : ABT
  bytes : ByteArray
  changed : lhs ≠ rhs
  verified : verifyScalarRewrite s lhs rhs bytes = true

@[expose] def certifyScalarRewrite (s : ScalarCodec R) (lhs rhs : ABT) :
    Option (ScalarRewrite s) := do
  letI : DecidableEq ABT := readbackEq
  if ne : lhs ≠ rhs then do
    let candidate := if s.tag.val = 2 then certifyRewriteToAurm lhs rhs else s.fieldBytes lhs rhs
    let bytes ← candidate
    if ok : verifyScalarRewrite s lhs rhs bytes then return ⟨lhs, rhs, bytes, ne, ok⟩
    else none
  else none

theorem certifyScalarRewrite_endpoints {s : ScalarCodec R} {lhs rhs : ABT} {c : ScalarRewrite s}
    (ok : certifyScalarRewrite s lhs rhs = some c) : c.lhs = lhs ∧ c.rhs = rhs := by
  unfold certifyScalarRewrite at ok
  split at ok
  · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · cases ok
  · cases ok

namespace ScalarCodec
open Aurora.Exec.OpenHypergraph Aurora.Core.Syntax

variable (s : ScalarCodec R)

@[expose] def certifyFactor (a : R) (i j : Nat) : Option (ScalarRewrite s) :=
  certifyScalarRewrite s (s.factor a i j).1 (s.factor a i j).2

@[expose] def certifyPullback (rows cols : Nat) (w : Array R) : Option (ScalarRewrite s) :=
  if 0 < rows ∧ 0 < cols ∧ rows * cols = w.size ∧ w.size ≤ MAX_CAM_NODES then
    let pair := s.pairings rows cols w
    certifyScalarRewrite s pair.1 pair.2
  else none

theorem certifyFactor_sound (a : R) (i j : Nat) {c : ScalarRewrite s}
    (ok : s.certifyFactor a i j = some c) (ρ : Nat → R) :
    verifyScalarRewrite s c.lhs c.rhs c.bytes = true ∧
    s.readRing ρ c.lhs = some (s.ring.mul a (s.ring.add (ρ i) (ρ j))) ∧
    s.readRing ρ c.rhs = some (s.ring.mul a (s.ring.add (ρ i) (ρ j))) := by
  obtain ⟨hl, hr⟩ := certifyScalarRewrite_endpoints ok
  refine ⟨c.verified, ?_⟩
  rw [hl, hr]
  exact s.factor_sound a i j ρ

theorem certifyPullback_sound (rows cols : Nat) (w : Array R) {c : ScalarRewrite s}
    (ok : s.certifyPullback rows cols w = some c) (ρ : Nat → R) :
    let dx := ports ρ 0 cols
    let q := ports ρ cols rows
    let op := DiffHgOp.matVec rows cols w
    let fwd := hgDot s.ring q (gate s.ring op dx)
    let rev := hgDot s.ring (pullGate s.ring op [] q) dx
    verifyScalarRewrite s c.lhs c.rhs c.bytes = true ∧ rows * cols = w.size ∧
    s.readRing ρ c.lhs = some fwd ∧ s.readRing ρ c.rhs = some rev ∧ fwd = rev := by
  unfold certifyPullback at ok
  split at ok
  · rename_i shape
    obtain ⟨hl, hr⟩ := certifyScalarRewrite_endpoints ok
    intro dx q op fwd rev
    refine ⟨c.verified, shape.2.2.1, ?_⟩
    rw [hl, hr]
    exact s.pairings_sound rows cols w ρ
  · cases ok

/-- The two copies cancel in characteristic two. The unsigned payload 2
is the second basis vector. -/
theorem binary_double_refused (bytes : ByteArray) :
    let x := gf2_64.input 0
    verifyScalarRewrite gf2_64 (mkPrimBin .add x x) (mkPrimBin .mul (mkPrimLit 2) x) bytes =
      false := by
  intro x
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := verifyScalarRewrite_sound ok (fun _ => GF2_64.one)
  have hx := gf2_64.read_input (fun _ => GF2_64.one) 0
  have hl : gf2_64.readRing (fun _ => GF2_64.one) (mkPrimLit 2) = some (gf2_64.decode 2) := rfl
  rw [gf2_64.read_add hx hx, gf2_64.read_mul hl hx] at eq
  change some (GF2_64.add GF2_64.one GF2_64.one) =
    some (GF2_64.mul (gf2_64.decode 2) GF2_64.one) at eq
  rw [GF2_64.char2_add_self, GF2_64.mul_one] at eq
  have diff := congrArg GF2_64.val (Option.some.inj eq)
  exact absurd diff (by decide +kernel)

@[expose] def repeatedSum (x : ABT) : Nat → ABT
  | 0 => mkPrimLit 0
  | n+1 => mkPrimBin .add x (repeatedSum x n)

/-- Sixteen copies give 2^64 mod (2^61 - 2^54 + 1) at one. -/
theorem prime_wrap_refused (bytes : ByteArray) :
    let x := fp61.input 0
    let term := mkPrimBin .mul (mkPrimLit 1152921504606846976) x
    verifyScalarRewrite fp61 (repeatedSum term 16) (mkPrimLit 0) bytes = false := by
  intro x term
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := verifyScalarRewrite_sound ok (fun _ => Fp61.one)
  have lhs : fp61.readRing (fun _ => Fp61.one) (repeatedSum term 16) = some (Fp61.ofNat 144115188075855864) := by
    rfl
  rw [lhs] at eq
  exact absurd eq (by decide +kernel)

theorem prime_product_refused (bytes : ByteArray) :
    let x := fp61.input 0
    let term := mkPrimBin .mul (mkPrimLit 1152921504606846976) x
    verifyScalarRewrite fp61 (mkPrimBin .mul (mkPrimLit 16) term) (mkPrimLit 0) bytes = false := by
  intro x term
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := verifyScalarRewrite_sound ok (fun _ => Fp61.one)
  have lhs : fp61.readRing (fun _ => Fp61.one) (mkPrimBin .mul (mkPrimLit 16) term) =
      some (Fp61.ofNat 144115188075855864) := rfl
  rw [lhs] at eq
  exact absurd eq (by decide +kernel)

/-- Syntax outside the selected regime is refused for every byte string,
even where both sides are identical: a variable carrying the binary tag in
the prime regime, a subtraction, and a bitwise operator. -/
theorem foreign_syntax_refused (bytes : ByteArray) :
    verifyScalarRewrite fp61 (mkPrimBin .add (gf2_64.input 0) (mkPrimLit 0))
      (gf2_64.input 0) bytes = false ∧
    verifyScalarRewrite gf2_64 (mkPrimBin .sub (gf2_64.input 0) (gf2_64.input 0))
      (mkPrimLit 0) bytes = false ∧
    verifyScalarRewrite fp61 (mkPrimBin .bitXor (fp61.input 0) (fp61.input 0))
      (mkPrimBin .bitXor (fp61.input 0) (fp61.input 0)) bytes = false := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact Bool.and_eq_false_iff.mpr (.inr (by decide +kernel))

end ScalarCodec

/-- Build a factorization or a rectangular pullback in the selected ring. -/
@[expose] def sampleScalarRewrite (s : ScalarCodec R) (seed : UInt64) : Option (ScalarRewrite s) :=
  if seed.toNat % 6 < 3 then
    s.certifyFactor (s.decode seed) (seed.toNat % 31) (31 + seed.toNat % 29)
  else
    let w := Array.ofFn fun i : Fin 6 => s.decode
      (seed + 0x9e3779b97f4a7c15 * UInt64.ofNat (i.val + 1))
    if seed.toNat / 6 % 2 == 0 then s.certifyPullback 2 3 w else s.certifyPullback 3 2 w

/-- The C runner speaks only the v2 word format. Check the selected field
example locally and generate an independent word certificate for that runner.
Each interpretation uses its own variable tags. -/
@[expose] def sampleRewrite (seed : UInt64) : Option CertifiedAurmBundle := do
  let check := fun {α : Type} (s : ScalarCodec α) => do
    let c ← sampleScalarRewrite s seed
    guard (!verifyScalarRewrite s c.rhs c.lhs c.bytes)
  match seed.toNat % 3 with
  | 0 => check ScalarCodec.gf2_64
  | 1 => check ScalarCodec.fp61
  | _ => pure ()
  let c ← sampleScalarRewrite ScalarCodec.prim64 seed
  return ⟨c.lhs, c.rhs, c.bytes, c.changed, (verifyScalarRewrite_word c.verified rfl).2⟩

end Aurora.Rewrite.AurmCertEmit
end
