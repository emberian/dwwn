module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.MicroKernel.AuroracMicro
public import Aurora.MicroKernel.AurmGoal
public import Aurora.Lithium.C4Telescope
public import Aurora.Rewrite.AurmCertEmit
public import Aurora.Surface.TermElab
public import Aurora.Rewrite.EqSat.Emit

public section
open Aurora.MicroKernel.AuroracMicro

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

/-- Ten factors (1+xᵢ) produce 1024 distinct monomials before counting
the input and intermediate polynomials sharing the same fixed pool. -/
def poolOverflow : Array AurmCamNode :=
  (List.range 10).foldl (fun (ns : Array AurmCamNode) i =>
    let x := ns.size
    let terms := (ns.push (.bvar i false)).push (bin .add 0 x)
    if i == 0 then terms else terms.push (bin .mul (x - 1) (x + 1))) #[lit 1]

def degreeBoundary : Array AurmCamNode :=
  #[.bvar 0 false, bin .mul 0 0, bin .mul 1 1, bin .mul 2 2, bin .mul 3 3, bin .mul 4 0]

/-- The forged table and conclusion agree with each other. Only the external
pin prevents the forged leaf from introducing a new proposition. -/
def forgedRuleBundle : AurmBundle :=
  { diamondBundle with
    rules := [⟨0, .kernelOnly, 0, [], .sym 909 []⟩, (trustedKernelRules 4 6)[1]]
    groundArena := ⟨#[⟨909, #[]⟩]⟩
    derivSteps := #[⟨0, [], [], 0⟩]
    targetConclH := 0 }

/-- More cross-implementation checks for wire framing, trust, sharing and
noncommuting operands. The first eight files remain the stable golden set. -/
def extraVectors : List (String × ByteArray × Bool) :=
  let trivial := fun ns => encodeAurm (sample ns 0 0 #[.refl 0])
  let x := ArenaNode24.bvar 0 false
  let y := ArenaNode24.bvar 1 false
  let poly := fun nodes l r => encodeAurm (sample nodes l r #[.normPolyEq l r])
  let cross := #[x, y, bin .mul 0 1, bin .mul 1 0, bin .sub 2 3, lit 0]
  let wrap := #[x, lit 0xffffffffffffffff, bin .mul 0 1, bin .add 0 2, lit 0]
  let full := (List.range 256).toArray.map fun i => ArenaNode24.bvar i false
  let load := #[lit 0, appNode (.memLoad 1 8) [0, 0], bin .mul 0 1]
  let secret := #[lit 7, .bvar 0 true, appNode (.kernel (.Cut .pos)) [0, 0, 1]]
  -- Both visibilities of indices 0 and 1 coexist. Lifting under the
  -- cocase arm shifts hidden 1 to hidden 2, preserving the wrapper.
  let under := #[x, .bvar 2 true, .bvar 1 true,
    appNode (.kernel (.Cocase [1])) [2], appNode (.kernel (.Cocase [1])) [1],
    .bvar 1 false, .bvar 0 true, appNode (.kernel (.Cut .pos)) [5, 0, 3]]
  [("bad_trans.aurm", testBundle4_badTransMismatch, false),
   ("bad_forward.aurm", testBundle5_badForwardCycle, false),
   ("bad_conclusion.aurm", testBundle6_badForgedConcl, false),
   ("exact_lob.aurm", encodeAurm (chargedBundle 2), true),
   ("bad_trust.aurm", encodeAurm { chargedBundle 2 with maxTrust := .kernelOnly }, false),
   ("bad_duplicate.aurm", trivial #[x, x], false),
   ("bad_scope.aurm", trivial #[x, .opNode (.kernel (.Cocase [2])) [(1, 0)] 1 false], false),
   ("bad_cycle.aurm", trivial #[x, bin .add 0 1], false),
   ("bad_kids.aurm", encodeAurm (sample diamondFlatCam 4 5
      #[.prim64Bin .add 2 3, .symm 0, .congKids 4 5 [0, 1]]), false),
   ("under_binder.aurm", encodeAurm (sample under 7 4 #[.refl 6, .betaCut 7 4]), true),
   ("bad_capture.aurm", encodeAurm (sample under 7 3 #[.refl 6, .betaCut 7 3]), false),
   ("cross_cancel.aurm", poly cross 4 5, true),
   ("wrap.aurm", poly wrap 3 4, true),
   ("bad_atom.aurm", poly #[x, y, bin .bitXor 0 1, bin .bitAnd 0 1] 2 3, false),
   ("bad_tail.aurm", validPoly.push 0, false),
   ("bad_truncated.aurm", validTags.extract 0 (validTags.size - 1), false),
   ("atom_255.aurm", poly full 255 255, true),
   ("bad_poly_cap.aurm", poly poolOverflow (poolOverflow.size - 1) (poolOverflow.size - 1), false),
   ("bad_degree_17.aurm", poly degreeBoundary 5 5, false),
   ("bad_forged_rule.aurm", encodeAurm forgedRuleBundle, false),
   ("bad_mem_zero.aurm", poly load 2 0, false),
   ("bad_hid_beta.aurm", encodeAurm (sample secret 2 0 #[.betaCut 2 0]), false)]

/-- Additional isolation cases for implicit aliases, visibility and focus.
Each case changes one side condition of the same binary path. -/
def policyCases : List (String × AurmBundle × Bool) :=
  let z := lit 0
  let x := ArenaNode24.bvar 0 false
  let hidden := ArenaNode24.bvar 0 true
  let e := appNode (.memLoad 0 8) [0, 0]
  let c := appNode (.kernel (.Const ⟨1, false, .L⟩)) []
  let key := fun (id : Nat) => appNode (.kernel (.Const ⟨id, false, .L⟩)) []
  let ring := fun nd => sample #[z, nd, bin .mul 1 0] 2 0 #[.normPolyEq 2 0]
  let beta := fun pol => sample #[lit 2, lit 3, bin .add 0 1, x, appNode (.kernel (.Cut pol)) [2, 0, 3]] 4 2 #[.betaCut 4 2]
  let alias := fun (body : AurmCamNode) (sealed : Bool) =>
    {sample #[z, body, c, bin .mul 2 0] 3 0 #[.normPolyEq 3 0] with
      envEntries := #[⟨1, 1, sealed, false⟩]}
  let chain := fun (cycle : Bool) =>
    {sample #[z, lit 4, c, key 2, bin .mul 2 0] 4 0 #[.normPolyEq 4 0] with
      envEntries := #[⟨2, if cycle then 2 else 1, false, false⟩, ⟨1, 3, false, false⟩]}
  let twice := #[z, x, e, bin .mul 1 0, bin .mul 2 0, appNode (.kernel (.Cut .neg)) [2, 0, 3]]
  let env := fun last => {diamondBundle with
    envEntries := #[⟨4294967295, 0, false, false⟩, ⟨1, 0, true, true⟩, ⟨last, 2, false, false⟩]}
  [("openGlobal", alias x false, false),
   ("hidCong", sample #[hidden] 0 0 #[.congKids 0 0 []], false),
   ("hidType", sample #[x, hidden, appNode (.kernel (.Cut .pos)) [0, 1, 0]] 2 0 #[.betaCut 2 0], false),
   ("hidSurvivor", sample #[hidden, .bvar 2 true, .bvar 1 true, x, appNode (.kernel (.Cut .pos)) [0, 3, 1]] 4 2 #[.betaCut 4 2], false),
   ("hidBind", sample #[x, hidden, appNode (.kernel (.Cut .pos)) [1, 0, 0]] 2 1 #[.betaCut 2 1], true),
   ("hidShift", sample #[x, hidden, appNode (.kernel (.Cut .pos)) [0, 0, 1]] 2 1 #[.betaCut 2 1], true),
   ("hidAsPub", sample #[x, hidden, appNode (.kernel (.Cut .pos)) [1, 0, 0]] 2 0 #[.betaCut 2 0], false),
   ("degree16", sample (degreeBoundary.extract 0 5) 4 4 #[.normPolyEq 4 4], true),
   ("pubConst", ring c, true), ("sealed", ring (appNode (.kernel (.Const ⟨1, true, .L⟩)) []), false),
   ("ghost", ring (appNode (.kernel (.Const ⟨1, false, .G⟩)) []), false),
   ("weight", ring (appNode (.kernel (.Prim64 (.lit 3))) [] 2), false),
   ("hidVar", ring hidden, false), ("univ", ring (appNode (.kernel (.Univ 0 false)) []), false),
   ("opaqueXor", sample #[z, e, bin .bitXor 1 0, bin .mul 2 0] 3 0 #[.normPolyEq 3 0], false),
   ("opaqueAnd", sample #[z, e, bin .bitAnd 1 0, bin .mul 2 0] 3 0 #[.normPolyEq 3 0], false),
   ("secretMux", ring (appNode (.gammaMux true) [0, 0, 0]), false),
   ("soonSlot", ring (appNode (.coSubCut 7 1 3 true) [0, 0, 0]), false),
   ("squeeze", ring (appNode (.squeezeChal .gf2 3) [0]), false),
   ("commit", ring (appNode (.shiftCommit 0 0 false) [0, 0]), false),
   ("betaPos", beta .pos, false), ("betaNeed", beta .need, false),
   ("betaNeg", beta .neg, true), ("betaConeed", beta .coneed, true),
   ("aliasEffect", alias e false, false), ("aliasSealed", alias (lit 9) true, false),
   ("aliasPub", alias (lit 9) false, true), ("envCycle", chain true, false),
   ("envChain", chain false, true), ("dupEnv", env 4294967295, false), ("distinctEnv", env 2147483647, true),
   ("mixed", sample twice 5 4 #[.normPolyEq 3 0, .betaCut 5 4], false),
   ("wrongBridge", {diamondBundle with groundArena := convGround 4 5}, false),
   ("forgedCost", {diamondBundle with rules := [⟨0, .kernelOnly, 0, [], .sym convEqTag [.sym 4 [], .sym 6 []]⟩,
       { (trustedKernelRules 4 6)[1] with lobStepCost := 0 }]}, false),
   ("hiddenDropped", sample #[x, hidden, lit 7, appNode (.kernel (.Cut .pos)) [1, 0, 2]] 3 2 #[.betaCut 3 2], false)]

def policyVectors : List (String × ByteArray × Bool) :=
  policyCases.map fun (name, b, expected) => (name ++ ".aurm", encodeAurm b, expected)

/-- Numeric atom ordering must distinguish handles with identical low bytes.
The positive polynomial actually uses the last two CAM slots. -/
def wideVectors : List (String × ByteArray × Bool) :=
  let xs := (List.range 1022).toArray.map fun i => ArenaNode24.bvar i false
  let nodes := (xs.push (bin .mul 1 256)).push (bin .mul 256 1)
  let poly := fun l r => encodeAurm { sample nodes l r #[.normPolyEq l r] with
    maxArenaBytes := AURM_MAX_ARENA_BYTES }
  let steps : Array AurmConvStep := (List.range 1023).foldl
    (fun tape i => tape.push (.symm i)) #[.refl 300]
  let chain := fun tape => encodeAurm (sample (xs.extract 0 320) 300 300 tape)
  [("wide_product.aurm", poly 1022 1023, true),
   ("distinct_atoms.aurm", poly 0 256, false),
   ("full_tape.aurm", chain steps, true),
   ("tape_overflow.aurm", chain (steps.push (.symm 1023)), false)]

def eqRuleBundle : AurmBundle :=
  { diamondBundle with
    groundArena := eqSampleGroundArena
    rules := eqRuleSet
    targetConclH := 5
    derivSteps := eqArenaCert.tape }

/-- Rule IDs do not affect derivation replay, so a changed ID isolates the
digest check. Invalid premises and conversion steps isolate both replays. -/
def pinnedVectors : List (String × ByteArray × Bool) :=
  let pack := encodeAurmWithRuleDigest
  let changed := { eqRuleBundle with
    rules := [{ eqAx15Rule with ruleId := 17 }, eqAx59Rule, eqTransRule] }
  [("eq_trans.aurm", pack eqRuleBundle, true),
   ("changed_id.aurm", pack changed, false),
   ("wrong_mode.aurm", encodeAurm eqRuleBundle, false),
   ("wrong_conversion.aurm", pack { eqRuleBundle with convSteps := #[.refl 4] }, false),
   ("wrong_premises.aurm", pack { eqRuleBundle with
      derivSteps := eqArenaCert.tape.set! 2 ⟨2, [(0, 0), (1, 1), (2, 2)], [1, 0], 5⟩ }, false),
   ("forged.aurm", pack forgedRuleBundle, false)]

def customRegistryCheck : Bool :=
  let bytes := encodeAurm eqRuleBundle
  let pinned := encodeAurmWithRuleDigest eqRuleBundle
  let wrongPin := computeRulesDigest384 forgedRuleBundle.rules
  !verifyAurmBundle bytes && !verifyAurmBundle pinned &&
    !verifyAurmBundleWithRuleDigest wrongPin pinned &&
    verifyAurmBundleWithRules eqGroundSem eqRuleSet .kernelOnly eqRuleSet_soundRules_witness bytes

open Aurora.Rewrite.AurmCertEmit

/-- Live cases require a changed term and the exact expected result when
one is supplied. A fallback reflexivity certificate cannot pass the test. -/
def liveCase (name : String) (lhs : ABT) (expected : Option ABT := none) :
    IO (String × ByteArray × Bool) := do
  let some (rhs, bytes) := optimizeAndCertifyAurm lhs
    | throw (IO.userError s!"Failed to certify {name}")
  if lhs == rhs || expected.any (fun x => x != rhs) then
    throw (IO.userError s!"Unexpected optimization for {name}")
  unless verifyAurmGoal lhs rhs bytes && !verifyAurmGoal rhs lhs bytes do
    throw (IO.userError s!"External goal binding failed for {name}")
  return (name, bytes, true)

/-- Check the actual arena optimizer against an independently written
target. The saturation engine can choose a different representative of
the same class or a different tape for the same equality. -/
def liveArenaCase (name : String) (lhs rhs : ABT) : IO (String × ByteArray × Bool) := do
  let (src, root) := HomoiconicArena.empty.internABT lhs
  let some (out, bytes) := optimizeAndCertifyArena src root
    | throw (IO.userError s!"Arena refused {name}")
  unless root.toNat != out && lhs != rhs && verifyAurmArena src root out bytes &&
      verifyAurmGoal lhs rhs bytes && !verifyAurmGoal rhs lhs bytes do
    throw (IO.userError s!"Arena goal mismatch for {name}")
  return (name, bytes, true)

def liveCut (producer body : ABT) : ABT :=
  .node (.Cut .pos) (.cons 0 producer (.cons 0 (.node (.Data 3 0) .nil) (.cons 1 body .nil)))

/-- Each level consumes the same child twice. -/
def liveDiamond (depth : Nat) (leaf : ABT) : ABT :=
  (List.range depth).foldl (fun t _ => .node (.Isect .ipair) (.cons 0 t (.cons 0 t .nil))) leaf

/-- Construct by handles so increasing depth only stores one node per
level. The deep case exercises source pinning beyond the ABT occurrence
bound. The smaller changing case must produce identical bytes by both APIs. -/
def sharedArena (depth : Nat) (leaf : ABT) : HomoiconicArena × CamHandle :=
  (List.range depth).foldl (fun (a, h) _ =>
    a.internNode24 (.opNode (.kernel (.Isect .ipair)) [(0, h.toNat), (0, h.toNat)]))
    (HomoiconicArena.empty.internABT leaf)

def sharedCases (expected : ByteArray) : IO (String × ByteArray × Bool) := do
  let (src, root) := sharedArena 5 (mkPrimBin .add (mkPrimLit 2) (mkPrimLit 3))
  let some (h, file) := optimizeAndCertifyArena src root
    | throw (IO.userError "Failed arena optimization")
  let (other, _) := sharedArena 5 (mkPrimBin .add (mkPrimLit 2) (mkPrimLit 4))
  unless file == expected && h != root.toNat && !verifyAurmArena other root h file &&
      !verifyAurmArena src root root.toNat file do
    throw (IO.userError "Shared conversion or arena binding mismatch")
  let (a, i) := sharedArena 30 (mkPrimBin .add (mkPrimLit 2) (mkPrimLit 5))
  let some (j, deep) := optimizeAndCertifyArena a i
    | throw (IO.userError "Failed deep shared arena")
  unless i.toNat != j && a.nodes.size == 33 do
    throw (IO.userError "Unexpected deep arena shape")
  return ("deep_shared.aurm", deep, true)

open Aurora.Surface.Core in
def feeGoal : IO ABT := do
  let fee : SurfTerm := .ret (.add64 (.mul64 (.var "units") (.litWord64 5))
                                       (.mul64 (.var "units") (.litWord64 3)))
  let .ok e := elabSurfTerm [("units", .word64, .pub)] fee
    | throw (IO.userError "Failed to elaborate fee program")
  let some (expr, _) := projectWordTerm [.bvar 0] [] { meter := 0 } e.term
    | throw (IO.userError "Failed to project fee program")
  return expr

open Aurora.Core.IncrementalReplay.IPC

/-- Exercise the compiled branch table without generating certificates.
Keep the depth argument dynamic so startup never evaluates the stress case. -/
@[noinline] def checkReplay (depth : Nat) (verbose : Bool) : IO Unit := do
  unless liveCheck do
    throw (IO.userError "IPC replay or invalidation check failed")
  if verbose then IO.eprintln "IPC replay and edit invalidation passed"
  unless Aurora.Core.IncrementalReplay.FlatReadPlan.diamondCheck depth do
    throw (IO.userError s!"Shared read DAG check failed at depth {depth}")
  if verbose then
    IO.println s!"Shared read DAG passed with {depth} levels, {3*depth+1} rows and {2*depth} reads per path"

/-- Both certificates are valid in isolation. Submitting either one under
the other layout must fail even when the local handle numbers coincide. -/
def ipcVectors : IO (List (String × ByteArray × Bool)) := do
  checkReplay 128 false
  let initial := cold (layoutExample 16) [layoutExample 24, layoutExample 64, layoutExample 25]
  let revised := edit initial (layoutExample 24) (.tail _ (.head _))
  let some before := certifyIpcAddress initial | throw (IO.userError "IPC offset 16 failed to fold")
  let some after := certifyIpcAddress revised | throw (IO.userError "IPC offset 24 failed to fold")
  let lease : Aurora.Core.Umem.GenLeaseSlot := ⟨false, .inFlight 3⟩
  let moved : Aurora.Core.IncrementalReplay.ProtectedRange := ⟨0, 4120, 4128, 5⟩
  let safe : Aurora.Core.IncrementalReplay.ProtectedRange := ⟨0, 4096, 4112, 5⟩
  unless verifyIpcStore initial before lease (demoStateAt 16) moved &&
      !verifyIpcStore initial before lease demoState moved &&
      verifyIpcStore revised after lease demoState safe &&
      !verifyIpcStore revised after lease demoState moved &&
      !verifyIpcStore revised after ⟨false, .idle 3⟩ demoState safe &&
      !verifyIpcStore revised after lease { demoState with meter := 0 } safe &&
      !verifyIpcAddress revised before && !verifyIpcAddress initial after &&
      (certifyIpcAddress (edit revised (layoutExample 64) (.tail _ (.tail _ (.head _))))).isNone &&
      (certifyIpcAddress (edit revised (layoutExample 25) (.tail _ (.tail _ (.tail _ (.head _)))))).isNone do
    throw (IO.userError "IPC layout, stale certificate or replay check failed")
  return [("ipc_offset16.aurm", before, true), ("ipc_offset24.aurm", after, true)]

def readAurmFile (path : String) : IO ByteArray :=
  -- Read one byte beyond the v2 limit to distinguish an oversized input.
  IO.FS.withFile path .read fun h => do
    let chunk ← h.read 16385
    if chunk.size > 16384 || !(← h.read 1).isEmpty then return ByteArray.empty
    return chunk

/-- The default placement puts consecutive arena handles on a three-column grid. -/
def wordSite (i : Nat) : Aurora.Rewrite.Presheaf.SitePos 2 :=
  fun axis => Int.ofNat (if axis.val == 0 then i % 3 else i / 3)

/-- Use the selected LHS of an existing bundle as the input program.
Rebuild the annotations in handle order and replay the file against that
arena. The previous RHS is never used as an optimization hint. -/
def optimizeWordFile (path out : String) : IO UInt32 := do
  let bytes ← readAurmFile path
  let some b := decodeAurm bytes | throw (IO.userError "Invalid AURM file")
  unless wordReadbackFits b.camNodes do
    throw (IO.userError "Invalid edge or expanded word tree exceeds the reflection budget")
  let some a := b.camNodes.foldlM (fun (a : HomoiconicArena) n =>
      (a.internNode24? n).map Prod.fst) HomoiconicArena.empty
    | throw (IO.userError "Invalid CAM node")
  let l := CamHandle.ofNat b.targetConvLhsH
  unless a.nodes == b.camNodes && verifyAurmArena a l b.targetConvRhsH bytes do
    throw (IO.userError "Input conversion failed arena replay")
  let some (_, file, g) := extractWord wordSite a l
    | IO.eprintln "No verified improvement for this word program"
      return 1
  IO.FS.writeBinFile out file
  IO.println s!"Heat {g.heatIn} → {g.heatOut}, routing {g.routeIn} → {g.routeOut}"
  return 0

/-- External pin for IPC consumers. Select the layout separately from the
file. The bare AURM verifier only checks the statement inside the file. -/
def checkIpcFile (offset path : String) : IO UInt32 := do
  let some n := offset.toNat? | return 2
  let bytes ← readAurmFile path
  if verifyIpcAddress (cold (layoutExample n)) bytes then
    IO.println "ACCEPT"
    return 0
  IO.println "REJECT"
  return 1

/-- Field evidence is a tagged CAM section, checked against the external
terms using the selected coefficient ring. Only the corresponding word
fixtures go in the v2 conversion manifest consumed by the C checker. -/
def emitFieldEvidence {R : Type} (s : ScalarCodec R) (seed : UInt64)
    (dir : System.FilePath) (name : String) : IO Unit := do
  let some c := sampleScalarRewrite s seed
    | throw (IO.userError s!"Could not certify {name}")
  unless verifyScalarRewrite s c.lhs c.rhs c.bytes &&
      !verifyScalarRewrite s c.rhs c.lhs c.bytes &&
      !verifyScalarRewrite ScalarCodec.prim64 c.lhs c.rhs c.bytes do
    throw (IO.userError s!"Scalar endpoint or regime mismatch for {name}")
  IO.FS.writeBinFile (dir / name) c.bytes

/-- Exercise factorization and both rectangular pullbacks. -/
def regimeVectors (dir : System.FilePath) : IO (List (String × ByteArray × Bool)) := do
  IO.FS.createDirAll dir
  let t := mkPrimLit 7
  let (a, h) := sharedArena 3 t
  let reflBytes := encodeAurm (closeTape a h.toNat h.toNat #[.refl h.toNat])
  unless verifyAurmArena a h h.toNat reflBytes && (optimizeAndCertifyArena a h).isNone &&
      (optimizeAndCertifyAurm t).isNone && (certifyRewriteToAurm t t).isNone &&
      (certifiedRewrite (t, t)).isNone do
    throw (IO.userError "Reflexive conversion and rewrite policies disagree")
  let mut rows := #[]
  for (regime, tag) in [("gf2_64", 0), ("fp61", 1), ("prim64", 2)] do
    for (kind, offset) in [("factor", 0), ("pullback_2x3", 3), ("pullback_3x2", 9)] do
      let seed := UInt64.ofNat (12000 + tag + offset)
      let field := s!"{regime}_{kind}.cam"
      match tag with
      | 0 => emitFieldEvidence ScalarCodec.gf2_64 seed dir field
      | 1 => emitFieldEvidence ScalarCodec.fp61 seed dir field
      | _ => pure ()
      let name := if tag = 2 then s!"prim64_{kind}.aurm" else s!"word_{regime}_{kind}.aurm"
      let some cert := sampleScalarRewrite ScalarCodec.prim64 seed
        | throw (IO.userError s!"Failed to certify {name}")
      unless cert.lhs != cert.rhs && verifyAurmGoal cert.lhs cert.rhs cert.bytes &&
          !verifyAurmGoal cert.rhs cert.lhs cert.bytes do
        throw (IO.userError s!"External goal binding failed for {name}")
      rows := rows.push (name, cert.bytes, true)
  return rows.toList

/-- Exercise the same extraction policy on open surface code and closed
arithmetic. The placement gives every CAM handle a distinct grid site. -/
def liveWordCase (name : String) (lhs rhs : ABT) : IO (String × ByteArray × Bool) := do
  let pos := wordSite
  let (a, l) := HomoiconicArena.empty.internABT lhs
  let some (r, bytes, g) := extractWord pos a l
    | throw (IO.userError s!"Word extraction refused {name}")
  let replay := verifyWordProgress pos a l r bytes
  -- The two endpoints are distinct identifiers of the receiver's bank.
  if l.toNat == r || verifyWordProgress pos a l l.toNat bytes g then
    throw (IO.userError s!"Accepted the output identifier as input for {name}")
  unless g.lhs == lhs && g.rhs == rhs && replay g &&
      !replay { g with lhs := g.rhs, rhs := g.lhs } &&
      !verifyWordProgress pos a l (r + 1) bytes g &&
      !replay { g with facts := ⟨0, 1⟩ } &&
      !replay { g with heatOut := 0 } &&
      !replay { g with routeIn := g.routeIn + 1 } do
    throw (IO.userError s!"Stale extraction or swapped guard for {name}")
  -- Build a valid reverse conversion with fresh local endpoints. Equality
  -- is symmetric, but the expansion cannot pass as optimization.
  let (rev, h) := HomoiconicArena.empty.internABT rhs
  let some b := directBundle rhs lhs | throw (IO.userError "Missing reverse conversion")
  let file := encodeAurm b
  let j := b.targetConvRhsH
  let some back := wordGuard? pos rev h b.camNodes j
    | throw (IO.userError "Missing reverse guard")
  unless verifyAurmArena rev h j file && back.heatIn < back.heatOut &&
      !verifyWordProgress pos rev h j file back do
    throw (IO.userError s!"Reverse heat check failed for {name}")
  return (name, bytes, true)

def liveVectors : IO (List (String × ByteArray × Bool)) := do
  let x := ABT.bvar 0
  let y := ABT.bvar 1
  let z := ABT.bvar 2
  let w := ABT.bvar 3
  let k := mkPrimLit
  let add := mkPrimBin .add
  let sub := mkPrimBin .sub
  let mul := mkPrimBin .mul
  let fee ← liveWordCase "fee.aurm" (← feeGoal) (mul (k 8) x)
  let cancel ← liveWordCase "slot_cancel.aurm" (sub x x) (k 0)
  let fold ← liveWordCase "fold.aurm" (add (k 13) (k 29)) (k 42)
  let quadratic := add (add (mul x x) (mul (k 8) x)) (k 15)
  let factored := add (mul (add x (k 8)) x) (k 15)
  let hornerCase ← liveArenaCase "horner.aurm" quadratic factored
  let cross := sub (sub (mul (add x y) (add z w)) (mul x z)) (mul y w)
  let karatsuba ← liveCase "karatsuba.aurm" cross (some (add (mul w x) (mul z y)))
  let cut ← liveCase "nested_beta.aurm"
    (liveCut (k 9) (liveCut (k 7) (add y x))) (some (k 16))
  let binder := fun t => ABT.node (.Cocase [1]) (.cons 1 t .nil)
  let capture ← liveCase "beta_under_binder.aurm" (liveCut x (binder y)) (some (binder y))
  let diamond ← liveArenaCase "diamond.aurm" (liveDiamond 5 (add (k 2) (k 3)))
    (liveDiamond 5 (k 5))
  -- The same reducible child occurs on opposite sides of the two
  -- bitwise operators. Neither endpoint alone is the normal form.
  let andW := mkPrimBin .bitAnd
  let idCut := liveCut x x
  let some joined := certifyRewriteToAurm (andW idCut x) (andW x idCut)
    | throw (IO.userError "Failed two-sided conversion")
  let some joinedTape := decodeAurm joined | throw (IO.userError "Broken join")
  let #[.betaCut _ _, .sweepCong _ _] := joinedTape.convSteps
    | throw (IO.userError "Expected one shared cut and a congruence sweep")
  unless (certifyRewriteToAurm (andW idCut x) (andW y idCut)).isNone do
    throw (IO.userError "Accepted an unrelated free variable")
  let deep ← sharedCases diamond.2.1
  let some b := decodeAurm diamond.2.1 | throw (IO.userError "Broken diamond")
  let #[.normEval _ _ _, .sweepCong _ _] := b.convSteps
    | throw (IO.userError "Expected a shared leaf and one congruence sweep")
  -- Both conversions are valid. Replacing the decision by reflexivity
  -- while keeping the old ground conclusion must fail.
  let l := b.targetConvLhsH
  let wrong := { b with targetConvRhsH := l, convSteps := #[.refl l], rules := trustedKernelRules l l }
  -- Preserve framing and the complete derivation. Only bit zero of the
  -- computed leaf (5) changes. The claimed result is now 4.
  let tamper := { b with camNodes := b.camNodes.map fun n => if n == lit 5 then lit 4 else n }
  return [fee, cancel, fold, hornerCase, karatsuba, cut, capture, diamond, deep, ("join.aurm", joined, true),
    ("wrong_goal.aurm", encodeAurm wrong, false), ("one_bit.aurm", encodeAurm tamper, false)]

/-! ## Equality saturation on generated programs -/

open Aurora.Rewrite.EqSat in
/-- Seeded word program with slack to find: zero and unit operands,
self-cancelling differences, shared factors, literal subexpressions and
let-bound values under a cut. Nothing here is written per case. -/
def seededProgram : Nat → UInt64 → ABT × UInt64
  | 0, s =>
    let s := s * 6364136223846793005 + 1442695040888963407
    let r := (s >>> 33) % 6
    (if r < 4 then .bvar r.toNat else mkPrimLit ((s >>> 40) % 5), s)
  | d + 1, s =>
    let s := s * 6364136223846793005 + 1442695040888963407
    let r := (s >>> 33) % 12
    let (a, s) := seededProgram d s
    let (b, s) := seededProgram d s
    (match r with
     | 0 | 1 | 2 => mkPrimBin .add a b
     | 3 | 4 | 5 => mkPrimBin .mul a b
     | 6 => mkPrimBin .sub a b
     | 7 => mkPrimBin .add a (mkPrimLit 0)
     | 8 => mkPrimBin .mul (mkPrimLit 1) a
     | 9 => mkPrimBin .sub (mkPrimBin .add a b) a
     | 10 => mkPrimBin .add (mkPrimBin .mul a b) (mkPrimBin .mul a (mkPrimLit 2))
     | _ => liveCut (mkPrimLit ((s >>> 40) % 7)) (mkPrimBin .add (.bvar 0) a), s)

open Aurora.Rewrite.EqSat in
/-- Saturate, extract, and keep only bytes built from the merge log. The
extracted term must be strictly smaller, and the bytes must bind exactly
this ordered pair. The normalizing certifier is not consulted. -/
def saturateCase (name : String) (t : ABT) (fuel budget : Nat) :
    IO (String × ByteArray × Bool) := do
  let some run := saturateFor (wordRules : List (Rule (defsEnv []) (defsUnfold []))) fuel budget (fun _ => 1) t
    | throw (IO.userError s!"Saturation returned no term for {name}")
  let u := run.term
  let g := run.bank
  let i := run.input
  let j := run.output
  let some b := evidenceBundle g i j
    | throw (IO.userError s!"No evidence tape for {name}")
  let some bytes := checkedBytes t u b
    | throw (IO.userError s!"Kernel refused the evidence tape for {name}")
  unless HomoiconicArena.nodeCount u < HomoiconicArena.nodeCount t &&
      verifyAurmGoal t u bytes && !verifyAurmGoal u t bytes do
    throw (IO.userError s!"No strict improvement or wrong goal binding for {name}")
  let fired := g.log.foldl (fun n e => if e.kind == .cong then n else n + 1) 0
  IO.eprintln s!"{name}: term {HomoiconicArena.nodeCount t} -> {HomoiconicArena.nodeCount u} nodes, bank {g.nodes.size}, merges {g.log.size} ({fired} rule instances), tape {b.convSteps.size} steps, arena {b.camNodes.size}, {bytes.size} bytes"
  return (name, bytes, true)

/-- The surface fee program, a product that must be expanded before it
cancels, seeded programs of five depths, and two refusals: one changed literal, and a goal that names the wrong class. -/
def saturateVectors : IO (List (String × ByteArray × Bool)) := do
  let fee ← saturateCase "sat_fee.aurm" (← feeGoal) 12 300
  -- Needs expansion before cancellation: (x+y)(z+w) - xz - yw.
  let x := ABT.bvar 0
  let y := ABT.bvar 1
  let z := ABT.bvar 2
  let w := ABT.bvar 3
  let cross := mkPrimBin .sub (mkPrimBin .sub (mkPrimBin .mul (mkPrimBin .add x y)
    (mkPrimBin .add z w)) (mkPrimBin .mul x z)) (mkPrimBin .mul y w)
  let crossCase ← saturateCase "sat_cross.aurm" cross 12 300
  let mut rows := [fee, crossCase]
  for (depth, seed, budget) in [(3, 1, 400), (3, 2, 400), (3, 4, 400), (4, 1, 600), (4, 2, 600),
      (4, 4, 600), (5, 1, 900), (5, 2, 900), (6, 1, 1500), (6, 2, 1500), (7, 1, 2500)] do
    let t := (seededProgram depth (UInt64.ofNat seed)).1
    rows := rows ++ [← saturateCase s!"sat_d{depth}_s{seed}.aurm" t 12 budget]
  let some b := decodeAurm fee.2.1 | throw (IO.userError "Broken saturation certificate")
  let tamper := { b with camNodes := b.camNodes.map fun n => if n == lit 8 then lit 9 else n }
  let l := b.targetConvLhsH
  let wrong := { b with targetConvRhsH := l, rules := trustedKernelRules l l }
  return rows ++ [("sat_one_literal.aurm", encodeAurm tamper, false),
    ("sat_wrong_goal.aurm", encodeAurm wrong, false)]

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

private def digestHex (d : Aurora.Prelude.Digest384) : String :=
  (digestBytes d).foldl (fun s b => (s.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 15))) ""

private def formatClaimColumns (g : AurmGoal) : String :=
  s!"{digestHex g.lhs}\t{digestHex g.rhs}\t{digestHex g.env}\t{(execModelToU8 g.maxTrust).toNat}"

def emitVectors (path : String) (vectors : List (String × ByteArray × Bool))
    (pin : Option Aurora.Prelude.Digest384 := none) : IO UInt32 := do
  unless customRegistryCheck do
    throw (IO.userError "Custom rule registry check failed")
  let dir : System.FilePath := path
  IO.FS.createDirAll dir
  let mut manifest := ""
  for (file, bytes, expected) in vectors do
    let verdict := match pin with
      | none => verifyAurmBundle bytes
      | some p => verifyAurmBundleWithRuleDigest p bytes
    if verdict != expected then
      throw (IO.userError s!"Unexpected verifier result for {file}")
    let claim := verifyAurmClaim pin bytes
    if !verdict && claim.isSome then
      throw (IO.userError s!"Claim verifier accepted rejected bundle {file}")
    if let some b := decodeAurmWithFlags (if pin.isSome then 1 else 0) bytes then
      if verdict && b.claimShape pin.isNone && claim.isNone then
        throw (IO.userError s!"Missing authoritative claim goal for {file}")
    if let some g := claim then
      unless verifyAurmGoalDigest pin g bytes do
        throw (IO.userError s!"Claim goal self-check failed for {file}")
    IO.FS.writeBinFile (dir / file) bytes
    let result := if verdict then "ACCEPT" else "REJECT"
    let cols := match claim with
      | some g => formatClaimColumns g
      | none => "-\t-\t-\t-"
    let line := s!"{file}\t{result}\t{cols}"
    IO.println line
    manifest := manifest ++ line ++ "\n"
  IO.FS.writeFile (dir / "manifest.tsv") manifest
  return 0

/-- Keep construction and input sharing outside the timed region. -/
@[noinline] private def timeCheck {α : Type} (label : String) (input : α)
    (test : α → Bool) : IO Unit := do
  let src ← IO.mkRef input
  let start ← IO.monoNanosNow
  unless test (← src.get) do throw (IO.userError s!"Failed {label}")
  IO.println s!"{label} {(← IO.monoNanosNow) - start} ns"

open Aurora.Lithium.ObligationCone in
/-- Exercise a shared arithmetic goal through both external-term checkers,
a full arena, repeated reflection steps, and an ordered inheritance chain. -/
private def checkSharing (depth : Nat) : IO Unit := do
  let (src, root) := (List.range depth).foldl (fun (a, h) _ =>
    a.internNode24 (bin .add h.toNat h.toNat))
    (HomoiconicArena.empty.internABT (mkPrimLit 1))
  let lhs := (List.range depth).foldl (fun t _ => mkPrimBin .add t t) (mkPrimLit 1)
  let rhs := mkPrimLit ((2 : UInt64) ^ depth)
  let (dst, out) := src.internABT rhs
  let bytes := encodeAurm (closeTape dst root.toNat out.toNat
    #[.normEval root.toNat out.toNat (depth + 1)])
  let (s0, _) := HomoiconicArena.empty.internABT (mkPrimLit 99)
  let (s1, outShifted) := s0.internABT rhs
  let (s2, leafShifted) := s1.internABT (mkPrimLit 1)
  let (shifted, rootShifted) := (List.range depth).foldl (fun (a, h) _ =>
    a.internNode24 (bin .add h.toNat h.toNat)) (s2, leafShifted)
  timeCheck s!"terms depth={depth}" bytes (verifyAurmGoalTerms [] lhs rhs .kernelOnly)
  timeCheck s!"handles depth={depth}" bytes
    (verifyAurmGoalHandles shifted [] rootShifted outShifted .kernelOnly)
  timeCheck s!"goal depth={depth}" bytes (verifyAurmGoal lhs rhs)
  unless rootShifted.toNat != root.toNat && camHandlesEq dst shifted root rootShifted &&
      !camHandlesEq dst shifted root outShifted &&
      !verifyAurmGoalHandles shifted [] outShifted rootShifted .kernelOnly bytes do
    throw (IO.userError "Cross-arena handle equality or goal check failed")
  timeCheck s!"emit depth={depth}" src fun a =>
    match optimizeArenaBundle true a root with
    | some (u, b) => u == rhs && encodeAurm b == bytes
    | none => false
  let ns := (List.range 1024).toArray.map fun i => ArenaNode24.bvar i false
  timeCheck "distinct 1024" ns nodesDistinct
  let defs := (List.range 32).toArray.map fun i =>
    appNode (.kernel (.Const ⟨i, false, .L⟩)) []
  let env : Array AurmEnvEntry := (List.range 32).toArray.map fun i => ⟨i, i+1, false, true⟩
  let tape := {sample (defs.push (lit 1)) 0 0 (Array.replicate 128 (.normPolyEq 0 0))
               with envEntries := env}
  timeCheck "grounding 32x128" tape AurmBundle.reflectionContextOk
  let fields := (List.range 300).map fun i => diamondNode i (if i == 0 then [] else [i-1])
  timeCheck "C4 chain 300" fields fun ds =>
    match c4Linearize ds with
    | .ok m => m.getD 299 [] == (List.range 300).reverse
    | .error _ => false
  -- The same readback handle must match both caller branches independently.
  let half := (List.range (depth - 1)).foldl (fun t _ => mkPrimBin .add t t) (mkPrimLit 1)
  let altered := mkPrimBin .add half (mkPrimLit 0)
  if verifyAurmGoalTerms [] altered rhs .kernelOnly bytes || verifyAurmGoal altered rhs bytes then
    throw (IO.userError "Accepted a mismatched second branch")
  let some ts := lowerTerms src.nodes | throw (IO.userError "Readback failed")
  let matchesDef := fun body => decide (DefsAt (fun i => ts[i]?)
    #[⟨1, root.toNat, false, true⟩] [⟨1, false, true, body⟩])
  unless matchesDef lhs && !matchesDef altered do throw (IO.userError "Wrong definition body")
  let es := evalNodes src.nodes
  unless (evalHandle? es root.toNat depth).isNone &&
      evalHandle? es root.toNat (depth + 1) == some ((2 : UInt64) ^ depth) do
    throw (IO.userError "Unexpected evaluation fuel boundary")
  let wide := ns.push (.bvar 2147483648 false)
  unless nodesDistinct wide && !nodesDistinct (wide.push (.bvar 0 false)) do
    throw (IO.userError "Truncated or duplicate node key")
  let cycle := {tape with envEntries := env.set! 31 ⟨31, 0, false, true⟩
                          convSteps := #[.normPolyEq 32 32]}
  if cycle.reflectionContextOk || !({cycle with convSteps := #[]} : AurmBundle).reflectionContextOk then
    throw (IO.userError "Wrong grounding check on cyclic environment")

def usage : IO UInt32 := do
  IO.eprintln "Usage: aurorac-emit-golden <out-dir> [--extra|--policy|--extended|--pinned]"
  IO.eprintln "       aurorac-emit-golden --check-sharing <depth 1..63>"
  IO.eprintln "       aurorac-emit-golden --check-replay"
  IO.eprintln "       aurorac-emit-golden --certify-live <out-dir>"
  IO.eprintln "       aurorac-emit-golden --optimize-word <input.aurm> <output.aurm>"
  IO.eprintln "       aurorac-emit-golden --verify-ipc <offset> <file>"
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-sharing", n] =>
    let some depth := n.toNat? | return ← usage
    unless 1 ≤ depth && depth ≤ 63 do return ← usage
    checkSharing depth
    return 0
  | ["--check-replay"] =>
    checkReplay 128 true
    return 0
  | ["--optimize-word", path, out] => optimizeWordFile path out
  | ["--verify-ipc", offset, file] => checkIpcFile offset file
  | ["--certify-live", d] =>
    if d.startsWith "--" then return ← usage
    emitVectors d ((← ipcVectors) ++ (← liveVectors) ++ (← regimeVectors d))
  | d :: rest =>
    if d.startsWith "--" then return ← usage
    match rest with
    | [] => emitVectors d goldenVectors
    | ["--extra"] => emitVectors d extraVectors
    | ["--policy"] => emitVectors d policyVectors
    | ["--extended"] => emitVectors d wideVectors
    | ["--saturate"] => emitVectors d (← saturateVectors)
    | ["--pinned"] =>
      emitVectors d pinnedVectors (some (computeRulesDigest384 eqRuleSet))
    | _ => usage
  | [] => usage
