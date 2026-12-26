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

/-!
# Program-derived AURM v2 conversion certificates

The producer may suggest rewrites freely. The receiver pins the two external
terms, checks the decoded wire against the default registry, and requires the
single ground conclusion to name precisely the two replayed CAM handles.
All decisions refer to the empty global environment and forbid unfolding.
-/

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

/-- Translate a caller-proposed equality. A single reflection step can
certify alternative ring implementations without search or a supplied tape. -/
@[expose] def directBundle (lhs rhs : ABT) : Option AurmBundle := do
  let (a, l) ← HomoiconicArena.empty.internABT? lhs
  let (a, r) ← a.internABT? rhs
  guard (a.nodes.size ≤ MAX_CAM_NODES)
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
  guard (poly && checkHandlePoly arena.nodes h h)
  let p ← normPoly t
  let u := horner (p.length + 16) p
  guard (u != t && HomoiconicArena.nodeCount u ≤ HomoiconicArena.nodeCount t)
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
    if let some u := betaTarget t then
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
  guard (a.nodes.size ≤ MAX_CAM_NODES)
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

An input handle has no tree-occurrence budget. Check the annotated source
as an interning base, then check equality of its entire node array with
the corresponding prefix of the received arena. This compares each edge
once, even if the same node occurs exponentially many times in the tree.
The general Lean tape checker may still traverse shared terms repeatedly.
-/

@[expose] def readSource (ns : Array ArenaNode24) (i : Nat) : Option ABT :=
  (lowerTerms ns).bind fun ts => ts[i]?

private theorem keepLowered {i : Nat} {t : ABT} {xs ys : Array ABT}
    {rest : List ArenaNode24} (atX : xs[i]? = some t)
    (run : rest.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) xs = some ys) :
    ys[i]? = some t := by
  induction rest generalizing xs with
  | nil => cases run; exact atX
  | cons nd rest ih =>
    rw [List.foldlM_cons] at run
    cases h : lowerNode xs nd with
    | none => simp only [h, Bind.bind, Option.bind] at run; cases run
    | some u =>
      simp only [h, Bind.bind, Option.bind, Pure.pure] at run
      apply ih (xs := xs.push u) _ run
      rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp atX).choose]
      exact congrArg some (Array.getElem?_eq_some_iff.mp atX).choose_spec

private theorem readSource_extend {ns extra : Array ArenaNode24} {i : Nat} {t : ABT}
    (atN : readSource ns i = some t) {ts : Array ABT}
    (run : lowerTerms (ns ++ extra) = some ts) : ts[i]? = some t := by
  obtain ⟨xs, hx, atX⟩ := Option.bind_eq_some_iff.mp atN
  unfold lowerTerms at hx run
  rw [Array.foldlM_append, hx] at run
  simp only [Bind.bind, Option.bind, ← Array.foldlM_toList] at run
  exact keepLowered atX run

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
    src.checkHomoiconicArenaValid && (readSource src.nodes l.toNat).isSome &&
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
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp existsSrc
    have raw : verifyAurmBundle bytes = true := by
      unfold verifyAurmBundle
      rw [hd]
      exact v
    obtain ⟨b', hd', _, _, _, _, ⟨a, ha, _, ⟨x,u,hx,hu,_⟩, _⟩, _⟩ :=
      verifyAurmBundle_sound eqGroundSem bytes raw
    cases Option.some.inj (hd.symm.trans hd')
    have source := source_of_cam ha hx
    rw [← hl] at source
    obtain ⟨ts, lowered, atX⟩ := Option.bind_eq_some_iff.mp source
    rw [fronts] at lowered
    cases Option.some.inj ((readSource_extend ht lowered).symm.trans atX)
    refine ⟨(HomoiconicArena.checkHomoiconicArenaValid_iff src).mp valid,
      t, u, b, ht, rfl, hl, hr, ?_, verifyAurmGoal_sound ?_⟩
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

namespace ScalarCodec

open Aurora.Exec.OpenHypergraph

variable {R : Type} (s : ScalarCodec R)

@[expose] def certifyFactor (a : R) (i j : Nat) : Option CertifiedAurmBundle :=
  certifiedRewrite (s.factor a i j)

/-- Check the source matrix dimensions before allocating its transpose. The
wire has a finite node and monomial pool, so larger instances can refuse. -/
@[expose] def certifyPullback (rows cols : Nat) (w : Array R) : Option CertifiedAurmBundle :=
  if 0 < rows ∧ 0 < cols ∧ rows * cols = w.size ∧ w.size ≤ MAX_CAM_NODES then
    certifiedRewrite (s.pairings rows cols w)
  else none

theorem certifyFactor_sound (a : R) (i j : Nat) {c : CertifiedAurmBundle}
    (ok : s.certifyFactor a i j = some c) (ρ : Nat → R) :
    CertifiedRewrite c.lhs c.rhs c.bytes ∧
    s.readRing ρ c.lhs = some (s.ring.mul a (s.ring.add (ρ i) (ρ j))) ∧
    s.readRing ρ c.rhs = some (s.ring.mul a (s.ring.add (ρ i) (ρ j))) := by
  obtain ⟨hl, hr⟩ := certifiedRewrite_endpoints ok
  refine ⟨c.verified, ?_⟩
  rw [hl, hr]
  exact s.factor_sound a i j ρ

theorem certifyPullback_sound (rows cols : Nat) (w : Array R) {c : CertifiedAurmBundle}
    (ok : s.certifyPullback rows cols w = some c) (ρ : Nat → R) :
    let dx := ports ρ 0 cols
    let q := ports ρ cols rows
    let op := DiffHgOp.matVec rows cols w
    let fwd := hgDot s.ring q (gate s.ring op dx)
    let rev := hgDot s.ring (pullGate s.ring op [] q) dx
    CertifiedRewrite c.lhs c.rhs c.bytes ∧ rows * cols = w.size ∧
    s.readRing ρ c.lhs = some fwd ∧ s.readRing ρ c.rhs = some rev ∧ fwd = rev := by
  unfold certifyPullback at ok
  split at ok
  · rename_i shape
    obtain ⟨hl, hr⟩ := certifiedRewrite_endpoints ok
    intro dx q op fwd rev
    refine ⟨c.verified, shape.2.2.1, ?_⟩
    rw [hl, hr]
    exact s.pairings_sound rows cols w ρ
  · cases ok

end ScalarCodec

/-- Deterministic inputs for differential replay. Use unequal dimensions to
exercise the transposed row stride and both non-square orientations. -/
@[expose] def sampleRewrite (seed : UInt64) : Option CertifiedAurmBundle :=
  let run := fun {R : Type} (s : ScalarCodec R) =>
    if seed.toNat % 6 < 3 then
      s.certifyFactor (s.decode seed) (seed.toNat % 31) (31 + seed.toNat % 29)
    else
      let w := Array.ofFn fun i : Fin 6 => s.decode
        (seed + 0x9e3779b97f4a7c15 * UInt64.ofNat (i.val + 1))
      if seed.toNat / 6 % 2 == 0 then s.certifyPullback 2 3 w else s.certifyPullback 3 2 w
  match seed.toNat % 3 with
  | 0 => run ScalarCodec.gf2_64
  | 1 => run ScalarCodec.fp61
  | _ => run ScalarCodec.prim64

end Aurora.Rewrite.AurmCertEmit
end
