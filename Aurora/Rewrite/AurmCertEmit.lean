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
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ModesAndGrades
public import Aurora.Rewrite.EqSat.Emit
public import Aurora.Rewrite.EqSat.WordFacts

set_option backward.match.sparseCases false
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

/-- A cut has two ordinary children and one binder. Its annotation
is not an arithmetic operand, but the annotation handle must exist.
Hidden leaves remain opaque. Kernel replay independently enforces the
substitution and hidden-data conditions. -/
@[expose] def wordDag (ns : Array ArenaNode24) (root : Nat) : Bool :=
  let flags := ns.foldl (fun (ok : Array Bool) n =>
    let word := fun h => ok[h]? == some true
    ok.push (match n with
    | .bvar .. => true
    | .opNode (.kernel (.Prim64 p)) es 1 false =>
      es.all (fun e => e.1 == 0 && word e.2) && es.length == p.arity
    | .opNode (.kernel (.Cut _)) [(0,p),(0,ty),(1,body)] 1 false =>
      word p && ty < ok.size && word body
    | _ => false)) #[]
  flags[root]? == some true

/-- Use closed evaluation when possible. For an open term intern its
subterms once and propagate class facts up the graph. Eight rounds bound
the work for a deep DAG. Every prefix of the iteration is sound. -/
@[expose] def wordFacts (fuel : Nat) (t : ABT) : KnownBits 64 :=
  match evalPrim64 fuel t with
  | some w => .ofConst w.toBitVec
  | none =>
    let g : EGraph Judge.GlobalEnv.empty (fun _ => false) := .empty
    let (bank, root) := g.addTerm t
    classFacts bank (min fuel 8) root

theorem wordFacts_sound (fuel : Nat) (t : ABT) (M : WordModel) (ρ : Nat → UInt64) :
    MatchesKnownBits (wordFacts fuel t) (M.den t ρ).toBitVec := by
  rw [wordFacts]
  split
  · next w h =>
    rw [evalPrim64_den M ρ fuel _ h]
    exact matchesKnownBits_ofConst _
  · let g : EGraph Judge.GlobalEnv.empty (fun _ => false) := .empty
    have sat := M.satisfies_of_undefined (E := Judge.GlobalEnv.empty) (fun _ => false) (fun _ => rfl)
    have h := classFacts_sound (g.addTerm t).1 M sat (min fuel 8) (g.addTerm t).2 ρ
    rw [(g.addTerm_spec t).2.2] at h
    exact h

@[expose] def mergedFacts (fuel : Nat) (t u : ABT) : KnownBits 64 :=
  (wordFacts fuel t).refineAnd (wordFacts fuel u)

theorem mergedFacts_sound (fuel : Nat) (t u : ABT) (v : BitVec 64) :
    MatchesKnownBits (mergedFacts fuel t u) v ↔
      MatchesKnownBits (wordFacts fuel t) v ∧ MatchesKnownBits (wordFacts fuel u) v :=
  matchesKnownBits_refineAnd _ _ _

/-- Reject contradictory facts. When all bits are known the extracted term
must be that literal. Partial facts are checked against the conversion. -/
@[expose] def checkWordFacts (fuel : Nat) (t u : ABT) : Bool :=
  let bits := mergedFacts fuel t u
  !bits.hasConflict &&
    (bits != KnownBits.ofConst bits.oneMask || u == mkPrimLit (UInt64.ofBitVec bits.oneMask))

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
  facts : KnownBits 64
  heatIn : Nat
  heatOut : Nat
  routeIn : Nat
  routeOut : Nat
  deriving DecidableEq

@[expose] def WordGuard.progress (g : WordGuard) : Bool :=
  decide (g.heatOut < g.heatIn ∧ g.heatOut + g.routeOut < g.heatIn + g.routeIn)

/-- Guard analysis uses the same prefix and root checked by arena replay.
Positions are supplied by the caller, never by the conversion producer. The
guard is a function of the two arenas and the placement alone. -/
@[expose] def wordGuard? (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) (ns : Array ArenaNode24) (r : Nat) :
    Option WordGuard :=
  if wordReadbackFits ns && wordReadbackFits src.nodes &&
      wordDag src.nodes l.toNat && wordDag ns r then do
    let t ← readSource src.nodes l.toNat
    let u ← readSource ns r
    return ⟨t, u, mergedFacts ns.size t u, wordHeat src.nodes l.toNat, wordHeat ns r,
      wordRouting pos src.nodes l.toNat, wordRouting pos ns r⟩
  else none

/-- The type annotation need not itself be arithmetic. A cut that returns
its bound variable has a live, cheaper target in the original arena. -/
theorem wordGuard_witness :
    let ns := #[lit 7, appNode (.kernel (.Data 3 0)) [], .bvar 0 false,
      appNode (.kernel (.Cut .pos)) [0,1,2]]
    let a := HomoiconicArena.ofNodes ns
    a.Valid ∧ ∃ g, wordGuard? (fun _ _ => 0) a (CamHandle.ofNat 3) ns 0 = some g ∧
      g.rhs = mkPrimLit 7 ∧ g.progress = true := by
  intro ns a
  have fits : isCamArenaNodes ns = true := by decide +kernel
  obtain ⟨table, ht⟩ := Option.isSome_iff_exists.mp ((isCamArenaNodes_eq_isSome ns).symm.trans fits)
  have kernel : (List.finRange ns.size).all (fun i =>
      HomoiconicArena.isKernelNode ns[i.val]) = true := by decide +kernel
  have ker (i : Nat) (h : i < ns.size) : HomoiconicArena.isKernelNode ns[i] = true :=
    List.all_eq_true.mp kernel ⟨i,h⟩ (List.mem_finRange _)
  obtain ⟨arena, eq, nodes, _⟩ := toCamArena?_kernel ht ker (by decide +kernel)
  change arena.arena = a at eq
  refine ⟨eq ▸ arena.valid, ?_⟩
  rw [eq] at nodes
  unfold wordGuard?
  rw [nodes]
  let pos : Nat → SitePos 2 := fun _ _ => 0
  let t := ABT.node (.Cut .pos) (.cons 0 (mkPrimLit 7)
    (.cons 0 (.node (.Data 3 0) .nil) (.cons 1 (.bvar 0) .nil)))
  refine ⟨⟨t, mkPrimLit 7, mergedFacts ns.size t (mkPrimLit 7),
    wordHeat ns 3, wordHeat ns 0, wordRouting pos ns 3, wordRouting pos ns 0⟩, ?_, rfl, ?_⟩
  · rfl
  · decide +kernel

@[expose] def verifyWordProgress (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) (r : Nat) (bytes : ByteArray) (g : WordGuard) : Bool :=
  let admitted := match decodeAurm bytes with
    | none => false
    | some b => decide (wordGuard? pos src l b.camNodes r = some g) &&
        checkWordFacts b.camNodes.size g.lhs g.rhs
  admitted && (verifyAurmArena src l r bytes && g.progress)

theorem verifyWordProgress_sound {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard}
    (ok : verifyWordProgress pos src l r bytes g = true) :
    src.Valid ∧ CertifiedRewrite g.lhs g.rhs bytes ∧
    ∃ b, decodeAurm bytes = some b ∧ wordGuard? pos src l b.camNodes r = some g ∧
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
  unfold wordGuard? at fresh
  split at fresh
  case isFalse => cases fresh
  simp only [ht, hu, Bind.bind, Option.bind, Pure.pure] at fresh
  cases fresh
  exact ⟨valid, cert, b, hd, original,
    facts, (checkWordFacts_sound facts).1,
    (checkWordFacts_sound facts).2, of_decide_eq_true progress⟩

/-- For a successful extraction the full abstract value applies to both
endpoints under every assignment, including partial facts on open terms. -/
theorem verifyWordProgress_den {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard}
    (ok : verifyWordProgress pos src l r bytes g = true)
    (M : WordModel) (ρ : Nat → UInt64) :
    M.den g.lhs ρ = M.den g.rhs ρ ∧ MatchesKnownBits g.facts (M.den g.lhs ρ).toBitVec := by
  obtain ⟨_,cert,b,_,fresh,_⟩ := verifyWordProgress_sound ok
  have sat := M.satisfies_of_undefined (E := Judge.GlobalEnv.empty) (fun _ => false) (fun _ => rfl)
  have same := ConvRelIn.den_eq M sat cert.2.1 ρ
  refine ⟨same, ?_⟩
  have eq : g.facts = mergedFacts b.camNodes.size g.lhs g.rhs := by
    unfold wordGuard? at fresh
    split at fresh
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp fresh
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      rfl
    · cases fresh
  rw [eq, mergedFacts_sound]
  exact ⟨wordFacts_sound _ _ M ρ, same.symm ▸ wordFacts_sound _ g.rhs M ρ⟩

/-- Replaying the same file under a changed direction, cost or fact cannot
validate a second guard. The placement and graph are inputs to the receiver
and are held fixed here. -/
theorem verifyWordProgress_rejects_changed {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g g' : WordGuard}
    (ok : verifyWordProgress pos src l r bytes g = true) (different : g' ≠ g) :
    verifyWordProgress pos src l r bytes g' = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  obtain ⟨_, _, b, hd, hg, _⟩ := verifyWordProgress_sound ok
  obtain ⟨_, _, b', hd', hg', _⟩ := verifyWordProgress_sound other
  cases Option.some.inj (hd.symm.trans hd')
  exact different (Option.some.inj (hg'.symm.trans hg))

/-- The producer side of word extraction: saturate the source term with the
kernel rule set, extract a cheapest term by node count, and write the merge
log's tape on an arena that extends the source arena, so the receiver's
arena replay sees its own prefix. Nothing is proposed for a term saturation
leaves unchanged. -/
@[expose] def proposeWord (src : HomoiconicArena) (l : CamHandle) : Option AurmBundle := do
  guard (src.checkHomoiconicArenaValid && src.nodes.size ≤ MAX_CAM_NODES && wordReadbackFits src.nodes)
  let t ← readSource src.nodes l.toNat
  let run ← saturateFor kernelRules saturationFuel (saturationBudget t) unitCost t
  guard (run.term != t)
  evidenceBundle run.bank run.input run.output src

@[expose] def extractWord (pos : Nat → SitePos 2)
    (src : HomoiconicArena) (l : CamHandle) : Option (Nat × ByteArray × WordGuard) :=
  (proposeWord src l).bind fun b =>
    let r := b.targetConvRhsH
    (wordGuard? pos src l b.camNodes r).bind fun g =>
      let bytes := encodeAurm b
      if verifyWordProgress pos src l r bytes g then some (r, bytes, g) else none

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
theorem extractWord_iff {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard} :
    extractWord pos src l = some (r, bytes, g) ↔
      ∃ b, proposeWord src l = some b ∧ b.targetConvRhsH = r ∧ encodeAurm b = bytes ∧
        wordGuard? pos src l b.camNodes r = some g ∧
        verifyWordProgress pos src l r bytes g = true := by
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

theorem extractWord_sound {pos : Nat → SitePos 2}
    {src : HomoiconicArena} {l : CamHandle} {r : Nat} {bytes : ByteArray} {g : WordGuard}
    (ok : extractWord pos src l = some (r, bytes, g)) :
    verifyWordProgress pos src l r bytes g = true ∧ CertifiedRewrite g.lhs g.rhs bytes ∧
      g.heatOut < g.heatIn := by
  obtain ⟨_, _, _, _, _, checked⟩ := extractWord_iff.mp ok
  refine ⟨checked, (verifyWordProgress_sound checked).2.1, ?_⟩
  unfold verifyWordProgress at checked
  have progress := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
  exact (of_decide_eq_true progress).1

/-- Literal addition has at most three different literal nodes. Intern
equal operands and reuse either operand when the sum is already present. -/
@[expose] def literalAddBundle (x y : UInt64) : AurmBundle :=
  let z := x + y
  if x = y then
    if x = z then sample #[lit x, bin .add 0 0] 1 0 #[.prim64Bin .add 1 0]
    else sample #[lit x, bin .add 0 0, lit z] 1 2 #[.prim64Bin .add 1 2]
  else if x = z then sample #[lit x, lit y, bin .add 0 1] 2 0 #[.prim64Bin .add 2 0]
  else if y = z then sample #[lit x, lit y, bin .add 0 1] 2 1 #[.prim64Bin .add 2 1]
  else sample #[lit x, lit y, bin .add 0 1, lit z] 2 3 #[.prim64Bin .add 2 3]

private theorem lit_fits (x : UInt64) : camFits (lit x) = true := by
  have lt : x.toNat < 18446744073709551616 := x.toBitVec.isLt
  simp only [camFits, camWidthFits, lit, appNode, AuroraOp.fields, AuroraOp.kernelFields,
    List.all_cons, List.all_nil, decide_eq_true lt]
  rfl

private theorem lit_bytes (x : UInt64) : camBytes (lit x) ≤ 16 := by
  change 4 + (1 + (1 + (wordBytes x.toNat.toUInt64 + 0))) + 1 + 0 ≤ 16
  unfold wordBytes
  split <;> decide

private theorem add_valid (ns : Array ArenaNode24) (l r : Nat)
    (fits : ns.toList.all camFits = true)
    (edges : ∀ i : Fin ns.size, camNodeChildrenLt i.val ns[i] = true)
    (small : (ns.toList.map camBytes).sum ≤ 80)
    (count : ns.size ≤ 4)
    (left : l < ns.size) (right : r < ns.size)
    (back : ns.foldl (fun n t => n + (camKids t).length) 0 = 2) :
    ValidAurmBundle (sample ns l r #[.prim64Bin .add l r]) := by
  have width : ns.toList.all camWidthFits = true :=
    List.all_eq_true.mpr fun n hn => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits n hn)).1
  have ll : l < 65536 := by omega
  have rr : r < 65536 := by omega
  have cnt : ns.size ≤ MAX_CAM_NODES := Nat.le_trans count (by decide)
  have le : l < 4294967296 := by omega
  have re : r < 4294967296 := by omega
  let b := sample ns l r #[.prim64Bin .add l r]
  have wire : b.wireFits = true := by
    simp only [b, sample, AurmBundle.wireFits, width, decide_eq_true cnt, decide_eq_true ll,
      decide_eq_true rr, stepFits, convGround, List.all_cons, List.all_nil,
      ruleTableFits, trustedKernelRules, schemaFits, schemasFit, decide_eq_true le, decide_eq_true re]
    rfl
  have size : b.encodedSize ≤ 512 := by
    change 38 + (ns.toList.map camBytes).sum + 8 * 0 + 6 + 28 + 58 + 6 ≤ 512
    omega
  have ground : ∀ i : Fin (convGround l r).nodes.size,
      groundNodeFits i.val (convGround l r).nodes[i] = true := by
    change ∀ i : Fin 4, _
    intro i
    match i with
    | ⟨0,_⟩ =>
      change (decide (l < 4294967296) && true && true) = true
      rw [decide_eq_true le]; rfl
    | ⟨1,_⟩ =>
      change (decide (r < 4294967296) && true && true) = true
      rw [decide_eq_true re]; rfl
    | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  have conv : convStepFits ns.size (.prim64Bin .add l r) = true := by
    simp only [convStepFits, stepFits, decide_eq_true ll, decide_eq_true rr,
      decide_eq_true left, decide_eq_true right, Bool.and_self]
  have rules : (trustedKernelRules l r).all ruleFits = true := by
    simp only [trustedKernelRules, List.all_cons, List.all_nil, ruleFits, MAX_SCHEMA_DEPTH,
      schemaFitsDepth, decide_eq_true le, decide_eq_true re]
    rfl
  have edgeCap : b.edgeCount ≤ 2048 := Nat.le_trans (Nat.le_of_eq back) (by decide)
  refine ⟨⟨wire, Nat.le_trans size (by decide), (by decide : 65536 ≤ AURM_MAX_ARENA_BYTES),
    Nat.zero_lt_succ _, cnt, fits, edges, Nat.zero_le _, rfl, rfl, rfl, Nat.zero_lt_succ _,
    (by decide : 1 ≤ MAX_CONV_STEPS), left, right, ?_,
    (by decide : 4 ≤ MAX_GNODES), ground, (by decide : 2 ≤ MAX_RULES), rules,
    Nat.zero_lt_succ _, (by decide : 1 ≤ MAX_DERIV_STEPS), (by decide : 2 < 4),
    rfl, edgeCap, (by decide : 9 ≤ 256)⟩, ?_⟩
  · change (convStepFits ns.size (.prim64Bin .add l r) && true) = true
    rw [conv]
    rfl
  · change b.encodedSize + ns.size * 48 + b.edgeCount * 10 + 0 * 8 + 1 * 4 + 4 * 24 +
      2 * 28 + 9 * 10 + 1 * 2 + 0 ≤ 65536
    omega

private theorem add_ground : ∀ l r : Fin 4,
    ruleTableEq (trustedKernelRules l r) (trustedKernelRules l r) = true ∧
    checkArenaDerivTape (convGround l r) (trustedKernelRules l r) .kernelOnly 0 sampleDerivTape =
      some 2 ∧ groundArenaDecode (convGround l r) 2 = some (convEq l r) := by
  decide +kernel

private theorem add_verified (x y : UInt64) (ns : Array ArenaNode24) (l r i j : Nat)
    (fits : ns.toList.all camFits = true)
    (edges : ∀ a : Fin ns.size, camNodeChildrenLt a.val ns[a] = true)
    (small : (ns.toList.map camBytes).sum ≤ 80)
    (count : ns.size ≤ 4)
    (left : l < ns.size) (right : r < ns.size)
    (back : ns.foldl (fun n t => n + (camKids t).length) 0 = 2)
    (nd : ns.toList.Nodup)
    (atL : ns[l]? = some (bin .add i j))
    (first : litOf? ns i = some x)
    (second : litOf? ns j = some y)
    (atR : litOf? ns r = some (x+y)) :
    verifyAurmGoal (mkPrimBin .add (mkPrimLit x) (mkPrimLit y)) (mkPrimLit (x+y))
      (encodeAurm (sample ns l r #[.prim64Bin .add l r])) = true := by
  let b := sample ns l r #[.prim64Bin .add l r]
  have valid : ValidAurmBundle b := add_valid ns l r fits edges small count left right back
  have distinct : nodesDistinct ns = true := by
    apply nodesDistinct_of
    intro u v n hu hv
    have h := (Array.getElem?_eq_some_iff.mp hu).choose
    exact (nd.getElem?_inj h).mp (by rw [Array.getElem?_toList, Array.getElem?_toList, hu, hv])
  have cam : isCamArenaNodes ns = true := by
    rw [isCamArenaNodes_csimp]
    simp only [isCamArenaNodesFast, fits, distinct, Bool.true_and, Bool.and_true,
      Nat.all_eq_finRange_all, List.all_eq_true]
    exact fun i _ => edges i
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((isCamArenaNodes_eq_isSome ns).symm.trans cam)
  obtain ⟨ts,rb,_,get⟩ := toCamArena?_readback ha
  have readLeft : ts[l]? = some (mkPrimBin .add (mkPrimLit x) (mkPrimLit y)) := by
    obtain ⟨t,ht,node,_⟩ := rb.node _ _ atL
    obtain ⟨K,hk,rfl⟩ := node.plain_inv (op := .Prim64 (.bin .add)) rfl
    cases hk with
    | cons hx rest =>
      cases rest with
      | cons hy tail =>
        cases tail
        cases Option.some.inj (hx.symm.trans (litOf?_spec rb first))
        cases Option.some.inj (hy.symm.trans (litOf?_spec rb second))
        exact ht
  have add : checkPrim64Bin ns .add l r = true := by
    unfold checkPrim64Bin
    rw [atL]
    change (match litOf? ns i, litOf? ns j, litOf? ns r with
            | some v, some w, some u => true && u.toNat == (v+w).toNat
            | _, _, _ => false) = true
    rw [first,second,atR]
    exact beq_iff_eq.mpr rfl
  have replay : checkAurmConvTape b = some (l,r) := by
    have step : b.convStep b.tables #[] (.prim64Bin .add l r) = (some (l,r), .single) := by
      change unpaid (checkPrim64Bin ns .add l r) l r = _
      rw [add]
      rfl
    rw [checkAurmConvTape, ite_eq_left (show isCamArenaNodes b.camNodes = true from cam),
      AurmBundle.replay, AurmBundle.replayRun]
    have one : b.convSteps.size = 1 := rfl
    have getStep : b.convSteps[0]? = some (.prim64Bin .add l r) := rfl
    simp only [one, AurmBundle.runConv, Nat.sub_self, getStep, step]
    rfl
  obtain ⟨table,deriv,ground⟩ :=
    add_ground ⟨l,Nat.lt_of_lt_of_le left count⟩ ⟨r,Nat.lt_of_lt_of_le right count⟩
  have decoded : verifyDecoded b b.encodedSize (trustedKernelRules l r) = true := by
    simp only [verifyDecoded, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨rfl,table⟩,valid.2⟩,valid.1.2.2.1⟩,edges⟩,replay⟩,deriv⟩
  have bytes : (encodeAurm b).size = b.encodedSize :=
    encodeAurmWithFlags_size _ _ valid.1.1
  change verifyAurmGoal _ _ (encodeAurm b) = true
  rw [verifyAurmGoal, decodeAurm_encodeAurm b valid, bytes]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨decoded, rfl, rfl, (by decide : 65536 < AURM_MAX_ARENA_BYTES), ground⟩, ?_⟩
  rw [show toCamArena? b.camNodes = some a from ha]
  exact decide_eq_true ⟨(get l).trans readLeft,(get r).trans (litOf?_spec rb atR)⟩

private theorem lit_inj (x y : UInt64) : lit x = lit y ↔ x = y := by
  constructor
  · intro h
    unfold lit appNode at h
    injection h with eq
    injection eq with eq
    injection eq with eq
    injection eq
  · exact congrArg lit

private theorem lit_ne_bin (x : UInt64) (i j : Nat) : lit x ≠ bin .add i j := by
  intro h
  cases h

private theorem bin_ne_lit (i j : Nat) (x : UInt64) : bin .add i j ≠ lit x :=
  Ne.symm (lit_ne_bin x i j)

/-- All equalities among the inputs and the wrapping sum are permitted.
Each distinct literal occupies one handle, independent of repeated uses. -/
theorem literalAddBundle_verified (x y : UInt64) :
    verifyAurmGoal (mkPrimBin .add (mkPrimLit x) (mkPrimLit y)) (mkPrimLit (x+y))
      (encodeAurm (literalAddBundle x y)) = true := by
  have bin0 : camFits (bin .add 0 0) = true := rfl
  have bin1 : camFits (bin .add 0 1) = true := rfl
  have bytes0 : camBytes (bin .add 0 0) = 14 := rfl
  have bytes1 : camBytes (bin .add 0 1) = 14 := rfl
  have bx := lit_bytes x
  have by' := lit_bytes y
  have bz := lit_bytes (x+y)
  unfold literalAddBundle
  dsimp only
  split
  · next xy =>
    subst y
    split
    · next h =>
      refine add_verified x x _ 1 0 0 0 ?_ ?_ ?_ (by decide : 2 ≤ 4)
        (by decide : 1 < 2) (Nat.zero_lt_succ _) rfl ?_ rfl rfl rfl ?_
      · simp only [List.all_cons, List.all_nil, lit_fits, bin0, Bool.and_self]
      · exact fun | ⟨0,_⟩ | ⟨1,_⟩ => rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes0]; omega
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          lit_ne_bin, or_self, not_false_eq_true, and_self]
      · rw [← h]; rfl
    · next h =>
      refine add_verified x x _ 1 2 0 0 ?_ ?_ ?_ (by decide : 3 ≤ 4)
        (by decide : 1 < 3) (by decide : 2 < 3) rfl ?_ rfl rfl rfl rfl
      · simp only [List.all_cons, List.all_nil, lit_fits, bin0, Bool.and_self]
      · exact fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes0]; omega
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          lit_ne_bin, bin_ne_lit, lit_inj, h, or_self, not_false_eq_true, and_self]
  · next xy =>
    split
    · next h =>
      refine add_verified x y _ 2 0 0 1 ?_ ?_ ?_ (by decide : 3 ≤ 4)
        (by decide : 2 < 3) (Nat.zero_lt_succ _) rfl ?_ rfl rfl rfl ?_
      · simp only [List.all_cons, List.all_nil, lit_fits, bin1, Bool.and_self]
      · exact fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes1]; omega
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          lit_ne_bin, lit_inj, xy, or_self, not_false_eq_true, and_self]
      · rw [← h]; rfl
    · next hx =>
      split
      · next h =>
        refine add_verified x y _ 2 1 0 1 ?_ ?_ ?_ (by decide : 3 ≤ 4)
          (by decide : 2 < 3) (by decide : 1 < 3) rfl ?_ rfl rfl rfl ?_
        · simp only [List.all_cons, List.all_nil, lit_fits, bin1, Bool.and_self]
        · exact fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes1]; omega
        · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
            lit_ne_bin, lit_inj, xy, or_self, not_false_eq_true, and_self]
        · rw [← h]; rfl
      · next hy =>
        refine add_verified x y _ 2 3 0 1 ?_ ?_ ?_ (by decide : 4 ≤ 4)
          (by decide : 2 < 4) (by decide : 3 < 4) rfl ?_ rfl rfl rfl rfl
        · simp only [List.all_cons, List.all_nil, lit_fits, bin1, Bool.and_self]
        · exact fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes1]; omega
        · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
            lit_ne_bin, bin_ne_lit, lit_inj, xy, hx, hy, or_self, not_false_eq_true, and_self]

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

/-- Intern the two projected word literals, their application, and the
result once. This is total even if the operands coincide or the result
reuses an operand. -/
@[expose] def addressBytes (ρ : World) : ByteArray :=
  encodeAurm (literalAddBundle (UInt64.ofBitVec (BitVec.ofNat 64 (ρ .base)))
    (UInt64.ofBitVec (BitVec.ofNat 64 (ρ .offset))))

theorem addressBytes_verified (ρ : World) :
    verifyAurmGoal (addressVC ρ) (addressResult ρ) (addressBytes ρ) = true := by
  have readWord (v : BitVec 64) : UInt64.ofNat v.toNat = UInt64.ofBitVec v :=
    UInt64.eq_of_toBitVec_eq (BitVec.ofNat_toNat 64 v)
  simp only [addressVC, addressProgram, projectWordTerm, projectWordExpr, addressExpr,
    Bind.bind, Option.bind, Pure.pure]
  change verifyAurmGoal (mkPrimBin .add (mkPrimLit (UInt64.ofNat (BitVec.ofNat 64 (ρ .base)).toNat))
    (mkPrimLit (UInt64.ofNat (BitVec.ofNat 64 (ρ .offset)).toNat))) _ _ = true
  rw [readWord, readWord]
  exact literalAddBundle_verified _ _

/-- Use the certified literal-addition rule on the IPC fragment. The
independently projected result remains the receiver's external goal. -/
@[expose] def certifyIpcAddress {ρ : World} (cache : Cache ρ) : Option ByteArray :=
  if cache.verdict then some (addressBytes ρ) else none

theorem certifyIpcAddress_sound {ρ : World} {cache : Cache ρ} {bytes : ByteArray}
    (ok : certifyIpcAddress cache = some bytes) :
    verifyIpcAddress cache bytes = true ∧
    (∀ g, Meaning ρ g) ∧ CertifiedRewrite (addressVC ρ) (addressResult ρ) bytes := by
  unfold certifyIpcAddress at ok
  split at ok
  · next valid =>
    cases ok
    have h : verifyIpcAddress cache (addressBytes ρ) = true :=
      Bool.and_eq_true_iff.mpr ⟨valid, addressBytes_verified ρ⟩
    exact ⟨h, verifyIpcAddress_sound h⟩
  · cases ok

theorem certifyIpcAddress_complete {ρ : World} (cache : Cache ρ) (valid : cache.verdict = true) :
    ∃ bytes, certifyIpcAddress cache = some bytes ∧ verifyIpcAddress cache bytes = true := by
  have made : certifyIpcAddress cache = some (addressBytes ρ) := by
    rw [certifyIpcAddress, ite_eq_left valid]
  exact ⟨_, made, (certifyIpcAddress_sound made).1⟩

theorem certifiedAurmBundle_witness :
    let ρ := layoutExample 24
    let cache := edit (cold (layoutExample 16) [layoutExample 24]) ρ (.tail _ (.head _))
    cache.verdict = true ∧
      ∃ c : CertifiedAurmBundle, c.lhs = addressVC ρ ∧ c.rhs = addressResult ρ ∧
        certifyIpcAddress cache = some c.bytes ∧ verifyIpcAddress cache c.bytes = true := by
  intro ρ cache
  obtain ⟨bytes, made, verified⟩ := certifyIpcAddress_complete cache framed_edit_witness.1
  have ne : addressVC ρ ≠ addressResult ρ := by
    intro h
    cases h
  exact ⟨framed_edit_witness.1, ⟨_, _, bytes, ne, (verifyIpcAddress_sound verified).2⟩, rfl, rfl, made, verified⟩

open Aurora.Core.IncrementalReplay
open Aurora.Core.Umem (GenLeaseSlot)

/-- Replaying after any covered edit regenerates the same certificate bytes as a
cold run. The producer only sees the new program and the cached verdict. -/
theorem ipc_edit_certificate_eq_cold {ρ : World} (c : Cache ρ) (τ : World)
    (covered : τ ∈ c.batch) :
    certifyIpcAddress (edit c τ covered) = certifyIpcAddress (cold τ) := by
  unfold certifyIpcAddress
  rw [(edit c τ covered).eq_cold]

/-- The store client owns the current slot, available meter and protected
range. Recheck these caller inputs on every use, including after edits. -/
@[expose] def verifyIpcStore {ρ : World} (c : Cache ρ) (bytes : ByteArray)
    (lease : GenLeaseSlot) (st : MachineState) (f : ProtectedRange) : Bool :=
  let _ : Decidable (Apart ρ f) := by unfold Apart; infer_instance
  matchesState ρ st &&
    decide (st.meter ≠ 0 ∧ Apart ρ f ∧ lease = slot (ρ .status) (ρ .generation)) &&
    verifyIpcAddress c bytes

/-- Read the address from the generated capability-checked 8-byte store. -/
@[expose] def storeAddress : StoreBlock → Option (BitVec 64)
  | .specCapCheck 7 2 _ _ (.memStore 0 .b8 _ _ (.litAddr a _) _ _) => some a
  | _ => none

/-- The conversion root and the optimized store agree on the literal
address. Every cached obligation holds for the live registers. The target
WP carries the frame and determines the exact state and trace.
Completion is the subsequent software-slot transition, outside memStore. -/
theorem verifyIpcStore_sound {ρ : World} {c : Cache ρ} {bytes : ByteArray}
    {lease : GenLeaseSlot} {st : MachineState} {f : ProtectedRange}
    (ok : verifyIpcStore c bytes lease st f = true) (word : BitVec 64) :
    WorldMatchesState ρ st ∧ (∀ g, Meaning (stateWorld st) g) ∧
    lease = Spatial.leaseAt st 0 false ∧
    CertifiedRewrite (addressVC ρ) (addressResult ρ) bytes ∧
    lease.complete (ρ .reply) = some ⟨false, .idle (ρ .generation + 1)⟩ ∧
    ∃ b : StoreBlock, compileTerm (staged st word).unbox = some b ∧
      storeAddress b = (evalPrim64 1 (addressResult ρ)).map UInt64.toBitVec ∧
      storeWP ρ word st f b ∧
      evalSem (storeInputs st) .nil st b = (.ok word (stored ρ word st), writeObs ρ) := by
  simp only [verifyIpcStore, Bool.and_eq_true, decide_eq_true_eq, matchesState_iff] at ok
  obtain ⟨⟨same, fuel, apart, rfl⟩, accept⟩ := ok
  have eq : stateWorld st = ρ := same
  obtain ⟨meaning, cert⟩ := verifyIpcAddress_sound accept
  simp only [verifyIpcAddress, Bool.and_eq_true] at accept
  obtain ⟨b, hb, wp⟩ := compiled_wp c accept.1 word st f same fuel apart
  refine ⟨same, by rw [eq]; exact meaning, (leaseAt_match same (meaning .protocol)).symm,
    cert, meaning .protocol, b, hb, ?_, wp, wp.execution (meaning .alignment)⟩
  unfold compileTerm at hb
  cases hb
  rw [← eq]
  rfl

/-- On the admitted state, use the lease decoded from the machine without
requiring the caller to reconstruct any protocol fields. -/
theorem verifyIpcStore_complete {ρ : World} (c : Cache ρ) (valid : c.verdict = true)
    (st : MachineState) (f : ProtectedRange) (same : WorldMatchesState ρ st)
    (fuel : st.meter ≠ 0) (apart : Apart ρ f) :
    ∃ bytes, certifyIpcAddress c = some bytes ∧
      verifyIpcStore c bytes (Spatial.leaseAt st 0 false) st f = true := by
  obtain ⟨bytes, made, verified⟩ := certifyIpcAddress_complete c valid
  refine ⟨bytes, made, ?_⟩
  simp only [verifyIpcStore, Bool.and_eq_true, decide_eq_true_eq, matchesState_iff]
  exact ⟨⟨same, fuel, apart, leaseAt_match same (c.sound valid .protocol)⟩, verified⟩

theorem ipc_store_witness :
    let c := edit (cold (layoutExample 16) [layoutExample 24]) (layoutExample 24) (.tail _ (.head _))
    let f : ProtectedRange := ⟨0, 4096, 4112, 5⟩
    ∃ bytes, certifyIpcAddress c = some bytes ∧
      verifyIpcStore c bytes ⟨false, .inFlight 3⟩ demoState f = true := by
  intro c f
  exact verifyIpcStore_complete c framed_edit_witness.1 demoState f demoState_matches
    (by decide) framed_edit_witness.2.1

theorem ipc_state_mismatch_rejected {ρ : World} (c : Cache ρ) (bytes : ByteArray)
    (lease : GenLeaseSlot) (st : MachineState) (f : ProtectedRange)
    (wrong : ¬ WorldMatchesState ρ st) : verifyIpcStore c bytes lease st f = false := by
  cases h : verifyIpcStore c bytes lease st f with
  | false => rfl
  | true => exact absurd (verifyIpcStore_sound h 0).1 wrong

/-- Change one register at a time under an authentic bundle. Also execute
the compiled store directly to test the live capability on the failure path. -/
@[expose] def ipcStateCheck : Bool :=
  let c := edit (cold (layoutExample 16) [layoutExample 24]) (layoutExample 24) (.tail _ (.head _))
  let lease : GenLeaseSlot := ⟨false, .inFlight 3⟩
  let safe : ProtectedRange := ⟨0, 4096, 4112, 5⟩
  let changed := fun k : IPC.Key =>
    { demoState with regs := fun i => if i == k.reg then demoState.regs i + 1 else demoState.regs i }
  match certifyIpcAddress c, compileTerm (staged demoState 42).unbox with
  | some bytes, some b =>
    verifyIpcStore c bytes lease demoState safe &&
    IPC.inputs.all (fun k => !(verifyIpcStore c bytes lease (changed k) safe)) &&
    (match evalSem (storeInputs demoState) .nil demoState b,
        evalSem (storeInputs (changed .bank)) .nil (changed .bank) b with
     | (.ok v after, obs), (.trapped .capFault _, denied) =>
       42#64 == v && after.mem 0 4120 == 42 && after.mem 0 4096 == 31 &&
       after.meter == 7 && obs.memAccesses.length == 1 && denied.memAccesses.isEmpty
     | _, _ => false)
  | _, _ => false

/-- A frame starting exactly at the old write's end overlaps the new
write. Even a fresh, valid address conversion cannot authorize this. -/
theorem ipc_edit_overlap_rejected (bytes : ByteArray) :
    let c := edit (cold (layoutExample 16) [layoutExample 24]) (layoutExample 24) (.tail _ (.head _))
    let f : ProtectedRange := ⟨0, 4120, 4128, 5⟩
    Apart (layoutExample 16) f ∧
    verifyIpcStore c bytes ⟨false, .inFlight 3⟩ demoState f = false := by
  intro c f
  exact ⟨.inr (.inl (by decide +kernel)), rfl⟩

end Address

end Aurora.Rewrite.AurmCertEmit
