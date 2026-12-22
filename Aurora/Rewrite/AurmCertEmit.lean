module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.AurmCertEmit.Core
public import Aurora.Rewrite.PresheafLattices
public import Aurora.Surface.VerifierBase
public import Aurora.Core.IncrementalReplay
public import Aurora.MicroKernel.AuroracMicro
public import Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM.Kernel
public import Aurora.Rewrite.EqSat.Core

public section

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro

/-! ## Fact-directed extraction for word DAGs

The conversion checker also admits expansions. For optimization, independently
rebuild the two reachable diagrams in the caller's placement, with one unit
of demand at the selected output. A cached decision is valid only for those
exact ordered endpoints, invocation maps, facts and costs. -/

open Aurora.Rewrite.Presheaf Aurora.Core.Polygraph Aurora.Rewrite.EqSat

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

/-- Each child occurrence contributes a distinct return load, even when
both operands have the same handle. -/
@[expose] def wordBoxes (ns : Array ArenaNode24) (root : Nat) : List PolyOpBox :=
  (liveWordNodes ns root).map fun i =>
    { id := i, inPorts := (camKids (ns[i]?.getD (.bvar 0))).map Prod.snd,
      outPorts := [i], localHeat := 1 }

@[expose] def wordHeat (ns : Array ArenaNode24) (root : Nat) : Nat :=
  guiraudBiBoxesHeat (fun _ => 0) (fun w => if w = root then 1 else 0) (wordBoxes ns root)

@[expose] def wordRouting (pos : Nat → SitePos 2) (ns : Array ArenaNode24) (root : Nat) : Nat :=
  octRoutingCost pos ((wordBoxes ns root).flatMap fun b =>
    b.inPorts.map fun child => HyperPin.wire2 64 child b.id)

/-- The receiver's term bank for word guards: the saturation bank at the
empty environment. -/
abbrev WordBank := EGraph Judge.GlobalEnv.empty (fun _ => false)

/-- Every live node is a public variable or a unit-weight word operator
whose operands are unbound and of the operator's arity. -/
@[expose] def wordDag (ns : Array ArenaNode24) (root : Nat) : Bool :=
  (liveWordNodes ns root).all fun i =>
    match ns[i]? with
    | some (.bvar _ false) => true
    | some (.opNode (.kernel (.Prim64 p)) es 1 false) =>
      es.all (fun e => e.1 == 0) && es.length == (KernelOp.Prim64 p).valence.length
    | _ => false

/-- Concrete evaluation contributes an exact singleton when it succeeds.
An open endpoint supplies no closed-value evidence. -/
@[expose] def wordFacts (fuel : Nat) (t : ABT) : KnownBits 64 :=
  match evalPrim64 fuel t with
  | some w => .ofConst w.toBitVec
  | none => .top 64

@[expose] def mergedFacts (fuel : Nat) (t u : ABT) : KnownBits 64 :=
  (wordFacts fuel t).refineAnd (wordFacts fuel u)

theorem mergedFacts_sound (fuel : Nat) (t u : ABT) (v : BitVec 64) :
    MatchesKnownBits (mergedFacts fuel t u) v ↔
      MatchesKnownBits (wordFacts fuel t) v ∧ MatchesKnownBits (wordFacts fuel u) v :=
  matchesKnownBits_refineAnd _ _ _

/-- The folded value must actually realize every known bit. A singleton
on either side thus forces extraction of the unique compatible literal. -/
@[expose] def checkWordFacts (fuel : Nat) (t u : ABT) : Bool :=
  let bits := mergedFacts fuel t u
  !bits.hasConflict && (bits == KnownBits.top 64 || u == mkPrimLit (UInt64.ofBitVec bits.oneMask))

theorem checkWordFacts_sound {fuel : Nat} {t u : ABT}
    (h : checkWordFacts fuel t u = true) :
    let bits := mergedFacts fuel t u
    MatchesKnownBits (wordFacts fuel t) bits.oneMask ∧
      MatchesKnownBits (wordFacts fuel u) bits.oneMask := by
  simp only [checkWordFacts, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact (mergedFacts_sound _ _ _ _).mp (matchesKnownBits_oneMask _ h.1)

theorem checkWordFacts_unique {fuel : Nat} {t u : ABT} {w : UInt64}
    (h : checkWordFacts fuel t u = true)
    (run : evalPrim64 fuel t = some w ∨ evalPrim64 fuel u = some w) :
    (mergedFacts fuel t u).oneMask = w.toBitVec := by
  obtain ⟨left, right⟩ := checkWordFacts_sound h
  apply (matchesKnownBits_ofConst_iff _ _).mp
  rcases run with a | b
  · simpa only [wordFacts, a] using left
  · simpa only [wordFacts, b] using right

structure WordGuard where
  lhs : ABT
  rhs : ABT
  input : Nat
  output : Nat
  facts : KnownBits 64
  heatIn : Nat
  heatOut : Nat
  routeIn : Nat
  routeOut : Nat
  deriving DecidableEq

@[expose] def WordGuard.progress (g : WordGuard) : Bool :=
  decide (g.heatOut < g.heatIn ∧ g.heatOut + g.routeOut < g.heatIn + g.routeIn)

/-- Guard analysis uses the same prefix and root checked by arena replay.
Positions are supplied by the caller, never by the conversion producer.
Both endpoints are interned in the receiver's bank, source first; the guard
records their identifiers. -/
@[expose] def wordGuard? (eg : WordBank) (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) (ns : Array ArenaNode24) (r : Nat) :
    Option WordGuard :=
  if wordReadbackFits ns && wordReadbackFits src.nodes &&
      wordDag src.nodes l.toNat && wordDag ns r then do
    let t ← readSource src.nodes l.toNat
    let u ← readSource ns r
    let a := eg.addTerm t
    let b := a.1.addTerm u
    return ⟨t, u, a.2, b.2, mergedFacts ns.size t u, wordHeat src.nodes l.toNat, wordHeat ns r,
      wordRouting pos src.nodes l.toNat, wordRouting pos ns r⟩
  else none

/-- The recorded identifiers name exactly the guard's two terms in the bank
that results from interning them. -/
theorem wordGuard?_endpoints {eg : WordBank} {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {ns : Array ArenaNode24} {r : Nat} {g : WordGuard}
    (ok : wordGuard? eg pos src l ns r = some g) :
    let bank := ((eg.addTerm g.lhs).1.addTerm g.rhs).1
    g.input = (eg.addTerm g.lhs).2 ∧ g.output = ((eg.addTerm g.lhs).1.addTerm g.rhs).2 ∧
      bank.termOf g.input = g.lhs ∧ bank.termOf g.output = g.rhs := by
  unfold wordGuard? at ok
  split at ok
  case isFalse => cases ok
  cases ht : readSource src.nodes l.toNat with
  | none => simp only [ht, Bind.bind, Option.bind] at ok; cases ok
  | some t =>
    cases hu : readSource ns r with
    | none => simp only [ht, hu, Bind.bind, Option.bind] at ok; cases ok
    | some u =>
      simp only [ht, hu, Bind.bind, Option.bind, Pure.pure] at ok
      cases ok
      have first := EGraph.addTerm_spec eg t
      have second := EGraph.addTerm_spec (eg.addTerm t).1 u
      exact ⟨rfl, rfl, (second.1.term _ first.2.1).trans first.2.2, second.2.2⟩

@[expose] def verifyWordProgress (eg : WordBank) (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) (r : Nat) (bytes : ByteArray) (g : WordGuard) : Bool :=
  let admitted := match decodeAurm bytes with
    | none => false
    | some b => decide (wordGuard? eg pos src l b.camNodes r = some g) &&
        checkWordFacts b.camNodes.size g.lhs g.rhs
  admitted && (verifyAurmArena src l r bytes && g.progress)

theorem verifyWordProgress_sound {eg : WordBank} {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard}
    (ok : verifyWordProgress eg pos src l r bytes g = true) :
    src.Valid ∧ CertifiedRewrite g.lhs g.rhs bytes ∧
    ∃ b, decodeAurm bytes = some b ∧ wordGuard? eg pos src l b.camNodes r = some g ∧
      (((eg.addTerm g.lhs).1.addTerm g.rhs).1.termOf g.input = g.lhs ∧
        ((eg.addTerm g.lhs).1.addTerm g.rhs).1.termOf g.output = g.rhs) ∧
      checkWordFacts b.camNodes.size g.lhs g.rhs = true ∧
      MatchesKnownBits (wordFacts b.camNodes.size g.lhs) g.facts.oneMask ∧
      MatchesKnownBits (wordFacts b.camNodes.size g.rhs) g.facts.oneMask ∧
      wordHeat b.camNodes r < wordHeat src.nodes l.toNat ∧
      wordHeat b.camNodes r + wordRouting pos b.camNodes r <
        wordHeat src.nodes l.toNat + wordRouting pos src.nodes l.toNat := by
  unfold verifyWordProgress at ok
  obtain ⟨rest, checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨replay, progress⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨valid, t, u, b, ht, hd, _, _, hu, cert⟩ := verifyAurmArena_sound replay
  rw [hd] at rest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
  obtain ⟨fresh, facts⟩ := rest
  have original := fresh
  have ends := wordGuard?_endpoints fresh
  unfold wordGuard? at fresh
  split at fresh
  case isFalse => cases fresh
  simp only [ht, hu, Bind.bind, Option.bind, Pure.pure] at fresh
  cases fresh
  exact ⟨valid, cert, b, hd, original, ⟨ends.2.2.1, ends.2.2.2⟩,
    facts, (checkWordFacts_sound facts).1,
    (checkWordFacts_sound facts).2, of_decide_eq_true progress⟩

/-- Replaying the same file under a changed endpoint identifier, direction, cost
or fact cannot validate a second guard. The placement and graph are inputs
to the receiver and are held fixed here. -/
theorem verifyWordProgress_rejects_changed {eg : WordBank} {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g g' : WordGuard}
    (ok : verifyWordProgress eg pos src l r bytes g = true) (different : g' ≠ g) :
    verifyWordProgress eg pos src l r bytes g' = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  obtain ⟨_, _, b, hd, hg, _⟩ := verifyWordProgress_sound ok
  obtain ⟨_, _, b', hd', hg', _⟩ := verifyWordProgress_sound other
  cases Option.some.inj (hd.symm.trans hd')
  exact different (Option.some.inj (hg'.symm.trans hg))

set_option backward.match.sparseCases false in
/-- Independent sources of constant evidence. Ring cancellation works
under free slots, and evaluation also handles opaque word operations.
Bound the polynomial workspace before running the tree normalizer. -/
@[expose] def proposeWord (src : HomoiconicArena) (l : CamHandle) : Option AurmBundle := do
  guard (src.checkHomoiconicArenaValid && src.nodes.size ≤ MAX_CAM_NODES && wordReadbackFits src.nodes)
  let t ← readSource src.nodes l.toNat
  let i := l.toNat
  let ring : KnownBits 64 :=
    if checkHandlePoly src.nodes i i then
      match normPoly t with
      | some [] => .ofConst 0
      | some [(w, [])] => .ofConst w.toBitVec
      | _ => .top 64
    else .top 64
  let bits := (wordFacts src.nodes.size t).refineAnd ring
  guard (!bits.hasConflict)
  if bits == KnownBits.top 64 then
    return (← optimizeArenaBundle true src l).2
  let (a, h) ← src.internABT? (mkPrimLit (UInt64.ofBitVec bits.oneMask))
  guard (a.nodes.size ≤ MAX_CAM_NODES && h.toNat != i)
  let step := if (evalPrim64 a.nodes.size t).isSome then
    AurmConvStep.normEval i h.toNat a.nodes.size else .normPolyEq i h.toNat
  return closeTape a i h.toNat #[step]

@[expose] def extractWord (eg : WordBank) (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) : Option (Nat × ByteArray × WordGuard) :=
  (proposeWord src l).bind fun b =>
    let r := b.targetConvRhsH
    (wordGuard? eg pos src l b.camNodes r).bind fun g =>
      let bytes := encodeAurm b
      if verifyWordProgress eg pos src l r bytes g then some (r, bytes, g) else none

/-- A dead leaf between two live handles must not receive demand. Each
duplicated edge contributes independently. The three box charges are
1·(1+4), 3·(1+2) and 7·(1+1), and only the first survives at root 0. -/
theorem shared_word_heat :
    let add := fun i => ArenaNode24.opNode (.kernel (.Prim64 (.bin .add))) [(0,i), (0,i)]
    let ns := #[ArenaNode24.bvar 5, .bvar 9, add 0, add 2]
    liveWordNodes ns 3 = [0,2,3] ∧ wordHeat ns 3 = 28 ∧ wordHeat ns 0 = 2 ∧
      wordDag ns 3 = true := by
  decide +kernel

/-- Completeness relative to the proposal, including externally supplied
placement. An accepted proposal cannot be silently dropped. -/
theorem extractWord_iff {eg : WordBank} {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard} :
    extractWord eg pos src l = some (r, bytes, g) ↔
      ∃ b, proposeWord src l = some b ∧ b.targetConvRhsH = r ∧ encodeAurm b = bytes ∧
        wordGuard? eg pos src l b.camNodes r = some g ∧
        verifyWordProgress eg pos src l r bytes g = true := by
  constructor
  · intro ok
    unfold extractWord at ok
    obtain ⟨b, prop, hb⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨g', fresh, hg⟩ := Option.bind_eq_some_iff.mp hb
    dsimp only at hg
    split at hg
    · rename_i checked
      cases hg
      exact ⟨b, prop, rfl, rfl, fresh, checked⟩
    · cases hg
  · rintro ⟨b, prop, rfl, rfl, fresh, checked⟩
    simp only [extractWord, prop, Option.bind, fresh, checked, ↓reduceIte]

theorem extractWord_sound {eg : WordBank} {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard}
    (ok : extractWord eg pos src l = some (r, bytes, g)) :
    verifyWordProgress eg pos src l r bytes g = true ∧ CertifiedRewrite g.lhs g.rhs bytes ∧
      g.heatOut < g.heatIn := by
  obtain ⟨_, _, _, _, _, checked⟩ := extractWord_iff.mp ok
  refine ⟨checked, (verifyWordProgress_sound checked).2.1, ?_⟩
  unfold verifyWordProgress at checked
  have progress := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
  exact (of_decide_eq_true progress).1

/-! ## Address certificates for the staged IPC store -/

section Address

open Aurora.Core.IncrementalReplay.IPC Aurora.Core.Syntax
open Aurora.Surface.Core (projectWordTerm projectWordExpr WordStore)
open Aurora.Meta.ContextualDeLaM (optimizeOpenBoxTerm)

/-- Extract the actual word operand of the IPC store as a closed return. -/
@[expose] def addressProgram (ρ : World) : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .ret (Nat.le_refl _) (addressExpr ρ)

/-- Project the unoptimized source using the same word projection as the
surface compiler. This fragment is total, so there is no default operand. -/
@[expose] def addressVC (ρ : World) : ABT :=
  ((projectWordTerm [] [] ⟨0, []⟩ (addressProgram ρ)).get (by
    simp only [addressProgram, projectWordTerm, projectWordExpr, addressExpr,
      Bind.bind, Option.bind, Pure.pure]
    rfl)).1

@[expose] def addressResult (ρ : World) : ABT :=
  mkPrimLit (UInt64.ofBitVec (payloadAddr (ρ .base) (ρ .offset)))

/-- The two externally pinned endpoints are the projections before and
after the real contextual pass. Both computations read the same layout.
The equality of evaluators holds even for wrapping inputs. -/
theorem ipc_address_projection (ρ : World) (s : MachineState) :
    projectWordTerm [] [] ⟨0, []⟩ (addressProgram ρ) = some (addressVC ρ, ⟨0, []⟩) ∧
    projectWordTerm [] [] ⟨0, []⟩ (optimizeOpenBoxTerm ⟨addressProgram ρ⟩).unbox =
      some (addressResult ρ, ⟨0, []⟩) ∧
    evalSem .nil .nil s (addressProgram ρ) =
      (.ok (payloadAddr (ρ .base) (ρ .offset)) s, StepObs.empty) ∧
    evalPrim64 2 (addressVC ρ) =
      some (UInt64.ofBitVec (payloadAddr (ρ .base) (ρ .offset))) := by
  have readWord (v : BitVec 64) : UInt64.ofNat v.toNat = UInt64.ofBitVec v :=
    UInt64.eq_of_toBitVec_eq (BitVec.ofNat_toNat 64 v)
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp only [addressVC, addressProgram, projectWordTerm, projectWordExpr, addressExpr,
      Bind.bind, Option.bind, Pure.pure]
    rfl
  · change projectWordTerm [] [] ⟨0, []⟩
      (.ret (Nat.le_refl 0) (.litWord (payloadAddr (ρ .base) (ρ .offset)) .nil) : Block) = _
    simp only [projectWordTerm, projectWordExpr, Bind.bind, Option.bind, Pure.pure]
    change some (mkPrimLit (UInt64.ofNat (payloadAddr (ρ .base) (ρ .offset)).toNat),
        (⟨0, []⟩ : Aurora.Surface.Core.WordStore)) = _
    rw [readWord]
    rfl
  · simp only [addressVC, addressProgram, projectWordTerm, projectWordExpr, addressExpr,
      Bind.bind, Option.bind, Pure.pure]
    change some (UInt64.ofNat (BitVec.ofNat 64 (ρ .base)).toNat +
        UInt64.ofNat (BitVec.ofNat 64 (ρ .offset)).toNat) = _
    rw [readWord, readWord]
    rfl

/-- A certificate only discharges address conversion. The capability,
layout and generation obligations remain mandatory at the caller. -/
@[expose] def verifyIpcAddress {ρ : World} (cache : Cache ρ) (bytes : ByteArray) : Bool :=
  cache.verdict && verifyAurmGoal (addressVC ρ) (addressResult ρ) bytes

theorem verifyIpcAddress_sound {ρ : World} {cache : Cache ρ} {bytes : ByteArray}
    (ok : verifyIpcAddress cache bytes = true) :
    (∀ g, Meaning ρ g) ∧ CertifiedRewrite (addressVC ρ) (addressResult ρ) bytes := by
  simp only [verifyIpcAddress, Bool.and_eq_true] at ok
  obtain ⟨valid, cert⟩ := ok
  exact ⟨cache.sound valid, verifyAurmGoal_sound cert⟩

private theorem exactAddress {ρ : World} (cache : Cache ρ) (valid : cache.verdict = true) :
    (payloadAddr (ρ .base) (ρ .offset)).toNat = ρ .base + ρ .offset := by
  have bounds : ρ .offset + 8 ≤ ρ .capacity ∧ ρ .base + ρ .capacity ≤ 2^64 :=
    cache.sound valid .bounds
  have total : ρ .base + ρ .offset < 2^64 := by omega
  simp only [payloadAddr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show ρ .base < 2^64 by omega),
    Nat.mod_eq_of_lt (show ρ .offset < 2^64 by omega), Nat.mod_eq_of_lt total]

/-- A successful old certificate cannot pass at a different offset. In
particular, this test works across two arenas using identical handle numbers.
The bounds check rules out aliasing by a full word of wraparound. -/
theorem ipc_stale_address_rejected {ρ τ : World} (old : Cache ρ) (new : Cache τ)
    {bytes : ByteArray} (ok : verifyIpcAddress old bytes = true)
    (base : ρ .base = τ .base) (changed : ρ .offset ≠ τ .offset) :
    verifyIpcAddress new bytes = false := by
  apply Bool.eq_false_iff.mpr
  intro forged
  have verified := verifyIpcAddress_sound ok
  simp only [verifyIpcAddress, Bool.and_eq_true] at ok forged
  obtain ⟨valid, claim⟩ := forged
  have different : addressResult τ ≠ addressResult ρ := by
    intro eq
    have same := congrArg (evalPrim64 1) eq
    change some (UInt64.ofBitVec (payloadAddr (τ .base) (τ .offset))) =
      some (UInt64.ofBitVec (payloadAddr (ρ .base) (ρ .offset))) at same
    have values := congrArg UInt64.toNat (Option.some.inj same)
    change (payloadAddr (τ .base) (τ .offset)).toNat =
      (payloadAddr (ρ .base) (ρ .offset)).toNat at values
    rw [exactAddress new valid, exactAddress old ok.1, base] at values
    exact changed (Nat.add_left_cancel values.symm)
  have rejected := verified.2.2.2.1 (addressVC τ) _ (Or.inr different)
  exact Bool.noConfusion (claim.symm.trans rejected)

/-- A live client of the general optimizer. Require the independently
projected destination, so an identity fallback cannot pass as a fold. -/
@[expose] def certifyIpcAddress {ρ : World} (cache : Cache ρ) : Option ByteArray :=
  if cache.verdict then
    (optimizeAndCertifyAurm (addressVC ρ)).bind fun (u, bytes) =>
      if u = addressResult ρ then some bytes else none
  else none

theorem certifyIpcAddress_sound {ρ : World} {cache : Cache ρ} {bytes : ByteArray}
    (ok : certifyIpcAddress cache = some bytes) :
    verifyIpcAddress cache bytes = true ∧
    (∀ g, Meaning ρ g) ∧ CertifiedRewrite (addressVC ρ) (addressResult ρ) bytes := by
  unfold certifyIpcAddress at ok
  split at ok
  · rename_i valid
    obtain ⟨⟨u, data⟩, made, eq⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at eq
    split at eq
    · rename_i target
      cases eq
      subst u
      have cert := optimizeAndCertifyAurm_sound made
      refine ⟨?_, cache.sound valid, cert⟩
      obtain ⟨b, hd, _, _, _, _, pin, _⟩ := cert.2.2.2
      unfold verifyAurmAt at pin
      rw [hd] at pin
      simp only [Bool.and_eq_true] at pin
      simp only [verifyIpcAddress, valid, pin.2, Bool.and_self]
    · cases eq
  · cases ok

open Aurora.Core.IncrementalReplay
open Aurora.Core.Umem (GenLeaseSlot)

/-- Replaying after any edit regenerates the same certificate bytes as a
cold run. The optimizer only sees the new program and the cached verdict. -/
theorem ipc_edit_certificate_eq_cold {ρ : World} (c : Cache ρ) (τ : World) :
    certifyIpcAddress (edit c τ) = certifyIpcAddress (cold τ) := by
  unfold certifyIpcAddress
  rw [(edit c τ).eq_cold]

/-- The store client owns the current slot, available meter and protected
range. Recheck these caller inputs on every use, including after edits. -/
@[expose] def verifyIpcStore {ρ : World} (c : Cache ρ) (bytes : ByteArray)
    (lease : GenLeaseSlot) (st : MachineState) (f : ProtectedRange) : Bool :=
  let _ : Decidable (Apart ρ f) := by unfold Apart; infer_instance
  decide (st.meter ≠ 0 ∧ Apart ρ f ∧ lease = slot (ρ .status) (ρ .generation)) &&
    verifyIpcAddress c bytes

set_option backward.match.sparseCases false in
/-- Read the address from the generated capability-checked 8-byte store. -/
@[expose] def storeAddress : Block → Option (BitVec 64)
  | .specCapCheck 7 2 _ _ (.memStore 0 .b8 _ _ (.litAddr a _) _ _) => some a
  | _ => none

/-- The conversion root and the optimized store agree on the literal
address. The target WP carries the exact write event, state and frame.
Completion is the subsequent software-slot transition, outside memStore. -/
theorem verifyIpcStore_sound {ρ : World} {c : Cache ρ} {bytes : ByteArray}
    {lease : GenLeaseSlot} {st : MachineState} {f : ProtectedRange}
    (ok : verifyIpcStore c bytes lease st f = true) (word : BitVec 64) :
    CertifiedRewrite (addressVC ρ) (addressResult ρ) bytes ∧
    lease.complete (ρ .reply) = some ⟨false, .idle (ρ .generation + 1)⟩ ∧
    ∃ b : Block, compileTerm (staged ρ word).unbox = some b ∧
      storeAddress b = (evalPrim64 1 (addressResult ρ)).map UInt64.toBitVec ∧
      storeWP ρ word st f b := by
  simp only [verifyIpcStore, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨fuel, apart, rfl⟩, accept⟩ := ok
  obtain ⟨meaning, cert⟩ := verifyIpcAddress_sound accept
  simp only [verifyIpcAddress, Bool.and_eq_true] at accept
  obtain ⟨b, hb, wp⟩ := compiled_wp c accept.1 word st f fuel apart
  refine ⟨cert, meaning .protocol, b, hb, ?_, wp⟩
  unfold compileTerm at hb
  cases hb
  rfl

/-- A frame starting exactly at the old write's end overlaps the new
write. Even a fresh, valid address conversion cannot authorize this. -/
theorem ipc_edit_overlap_rejected (bytes : ByteArray) :
    let c := edit (cold (layoutExample 16)) (layoutExample 24)
    let f : ProtectedRange := ⟨0, 4120, 4128, 5⟩
    Apart (layoutExample 16) f ∧
    verifyIpcStore c bytes ⟨false, .inFlight 3⟩ demoState f = false := by
  intro c f
  exact ⟨.inr (.inl (by decide +kernel)), rfl⟩

end Address

end Aurora.Rewrite.AurmCertEmit
