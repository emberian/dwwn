import Lean

/-! # Audit the compiled Mathlib stratum and export auroradoc records

The audit selects by defining module, including private declarations and declarations
in executable namespaces. Only the documentation view filters compiler-generated names.
-/

open Lean Meta

namespace SoundnessCheck

private def isProjectRootName (n : Name) : Bool :=
  [`AuroraSoundness, `Aurora, `Aul4].contains n.getRoot

private def isAuxDeclSuffix (s : String) : Bool :=
  s == "rec" || s == "recOn" || s == "casesOn" || s == "noConfusion" ||
  s == "noConfusionType" || s == "below" || s == "ibelow" || s == "brecOn" ||
  s == "binductionOn" || s == "elim" || s == "toCtorIdx" || s == "ctorIdx" ||
  s == "sizeOf_spec" || s == "inj" || s == "injEq" || s == "mk" ||
  s == "eq_def" || s == "induct" || s == "fun_cases" ||
  s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
  (s.startsWith "eq_" && (s.drop 3).toString.length > 0 && (s.drop 3).toString.toList.all Char.isDigit)

private def isUserDeclName (env : Environment) (n : Name) : Bool :=
  if isPrivateName n || n.isInternal || n.isInternalDetail then false
  else if Lean.isAuxRecursor env n || env.isProjectionFn n then false
  else
    match n with
    | .str _ s => !isAuxDeclSuffix s
    | _ => false

private def declKind? (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  match ci with
  | .thmInfo _    => some "theorem"
  | .inductInfo _ => some (if Lean.isStructure env n then "structure" else "inductive")
  | .defnInfo di  => some (if di.hints matches .abbrev then "abbrev" else "def")
  | .opaqueInfo _ => some "def"
  | .axiomInfo _  => some "axiom"
  | _             => none

private def shortNameOf (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def stripOuterLets : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .mdata _ inner => stripOuterLets fuel inner
    | .letE _ _ val body _ => stripOuterLets fuel (body.instantiate1 val)
    | other => other

/-- Classify theorem strength directly from its kernel `Expr` type:
- `"closed_instance_seed"`: 0 outer `forallE` binders after stripping outer `let` bindings;
- `"conditional_reduction"`: at least one `Prop` hypothesis premise (or concrete refutation `H → False`);
- `"universal_theorem"`: universally quantified over domain inputs without `Prop` hypothesis premises. -/
private def classifyStrength (ci : ConstantInfo) : MetaM String := do
  match ci with
  | .thmInfo _ =>
    let coreTy := stripOuterLets 128 ci.type
    Meta.forallTelescope coreTy fun xs concl => do
      if xs.isEmpty then
        return "closed_instance_seed"
      let mut hasPropPremise := false
      for x in xs do
        let xTy ← Meta.inferType x
        if ← Meta.isProp xTy then
          hasPropPremise := true
      if hasPropPremise then
        return "conditional_reduction"
      if xs.size == 1 && concl.isConstOf ``False then
        return "conditional_reduction"
      return "universal_theorem"
  | _ => return "type_or_def"

private def collectDirectUsedConsts (env : Environment) (selfName : Name) (ci : ConstantInfo) :
    List String :=
  let tyDeps := ci.type.getUsedConstants
  let valDeps := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let ctorDeps : Array Name := match ci with
    | .inductInfo ind =>
      ind.ctors.foldl (fun acc c =>
        match env.find? c with
        | some cci => acc ++ cci.type.getUsedConstants
        | none => acc) #[]
    | _ => #[]
  let allDeps := tyDeps ++ valDeps ++ ctorDeps
  let kept := allDeps.foldl (init := ({} : Std.HashSet String)) fun acc dep =>
    let u := privateToUserName dep
    if u != selfName && isProjectRootName u && isUserDeclName env u then
      acc.insert u.toString
    else
      acc
  (kept.toList.toArray.qsort (· < ·)).toList

private def forbidden : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Inspect the final proposition, including nested conjunctions and let-bindings. -/
private def hasTrueConclusion (ty : Expr) : MetaM Bool := do
  let mut todo := #[ty]
  while let some e := todo.back? do
    todo := todo.pop
    let e ← withReducible <| whnf e
    if e.isConstOf ``True then return true
    if e.isAppOfArity ``And 2 then
      todo := (todo.push e.appArg!).push e.appFn!.appArg!
    else if e.isForall then
      todo := todo.push e.bindingBody!
  return false

/-- Look through local aliases and repeated projection wrappers. -/
private def projectedProof (value : Expr) : Bool := Id.run do
  let mut e := value
  repeat
    match e with
    | .lam _ _ body _ | .mdata _ body | .proj _ _ body => e := body
    | .letE _ _ v body _ => e := body.instantiate1 v
    | .bvar _ => return true
    | .app _ a =>
      let some head := e.getAppFn.constName? | return false
      unless [``And.left, ``And.right, ``Prod.fst, ``Prod.snd, ``Or.inl, ``Or.inr,
          ``Eq.symm, ``Subtype.property].contains head do return false
      e := a
    | _ => return false
  return false

private def audit (n : Name) (ci : ConstantInfo) : MetaM (Array String) := do
  if ci matches .axiomInfo _ then throwError "custom axiom {n}"
  let axs ← Lean.collectAxioms n
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{n} depends on forbidden axiom {ax}"
  if let .thmInfo thm := ci then
    if ← forallTelescope (stripOuterLets 128 thm.type) fun _ goal => hasTrueConclusion goal then
      throwError "{n} has a True conclusion"
    -- Lean stores proof-valued structure accessors as thmInfo. Only the
    -- generated accessor itself is exempt, never a theorem using it.
    if !(← getEnv).isProjectionFn n && projectedProof thm.value then
      throwError "{n} is a vacuous projection"
  return (axs.map (·.toString)).qsort (· < ·)

private def sourceFile (m : Name) : String :=
  m.toString.replace "." "/" ++ ".lean"

/-- Check the full dependency closure once. Include private helpers hidden by
the module system, even if a dependency is a definition with no axiom of its own. -/
private def checkDependencies (env : Environment) : IO Nat := do
  let mut todo : Array Name := #[]
  for h : idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]
    if m.getRoot == `AuroraSoundness then
      todo := todo ++ env.header.moduleData[idx]!.constNames
  let mut seen : NameSet := {}
  let mut bad : Array String := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then
      bad := bad.push s!"forbidden dependency {n}"
      continue
    match env.find? n with
    | none => bad := bad.push s!"missing dependency {n}"
    | some ci =>
      if ci matches .axiomInfo _ then
        unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
          bad := bad.push s!"forbidden axiom {n}"
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad.toList)
  return seen.size

private def extract (env : Environment) : MetaM (Json × Nat × Nat × Nat) := do
  let mut decls : Array (String × Json) := #[]
  let mut mods : Array Json := #[]
  let mut inspected := 0
  let mut errors : Array String := #[]
  for h : idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]
    unless m.getRoot == `AuroraSoundness do continue
    let data := env.header.moduleData[idx]!
    let file := "soundness/" ++ sourceFile m
    let contents ← IO.FS.readFile (sourceFile m)
    let lines := (contents.splitOn "\n").length - (if contents.endsWith "\n" then 1 else 0)
    let imports := data.imports.toList.filterMap fun imp =>
      if imp.module.getRoot == `Init then none else some imp.module.toString
    let start := decls.size
    let mut thms := 0
    for ci in data.constants do
      let n := ci.name
      let some info := env.find? n | throwError "missing imported declaration {n}"
      inspected := inspected + 1
      let audited ← try
        pure (some (← audit n info))
      catch ex =>
        errors := errors.push (← ex.toMessageData.toString)
        pure none
      let some axs := audited | continue
      unless isUserDeclName env n do continue
      let some kind := declKind? env n info | continue
      let ranges ← Lean.findDeclarationRanges? n
      let (lo, hi) := match ranges with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0,0)
      let doc := (← Lean.findDocString? env n).getD ""
      let ty ← Meta.ppExpr info.type
      let short := shortNameOf n
      let grade ← classifyStrength info
      let record := Json.mkObj [
        ("fullName", toJson n.toString), ("shortName", toJson short),
        ("module", toJson m.toString), ("file", toJson file),
        ("lineStart", toJson lo), ("lineEnd", toJson hi),
        ("kind", toJson kind), ("signature", toJson s!"{kind} {short} : {ty.pretty 100}"),
        ("doc", toJson doc), ("axioms", toJson axs),
        ("usedConsts", toJson (collectDirectUsedConsts env n info)),
        ("gateStamp", toJson "verify_soundness"), ("strengthGrade", toJson grade)]
      decls := decls.push (n.toString, record)
      if kind == "theorem" then thms := thms + 1
    let count := decls.size - start
    mods := mods.push <| Json.mkObj [
      ("module", toJson m.toString), ("file", toJson file), ("lines", toJson lines),
      ("reachableFromRoot", toJson true), ("imports", toJson imports),
      ("declCount", toJson count), ("thmCount", toJson thms),
      ("verifiedExecCount", toJson (0 : Nat)), ("verifiedSoundCount", toJson count)]
  unless errors.isEmpty do throwError ("\n".intercalate errors.toList)
  if decls.isEmpty then throwError "empty soundness environment"
  let obj := Json.mkObj [
    ("leanVersion", toJson Lean.versionString), ("roots", toJson ["AuroraSoundness"]),
    ("modules", toJson mods), ("declarations", Json.mkObj decls.toList)]
  return (obj, inspected, mods.size, decls.size)

end SoundnessCheck

/-- Run in the soundness package, with or without Lake's environment wrapper. -/
unsafe def main (args : List String) : IO Unit := do
  let out := System.FilePath.mk (args.headD "../build/auroradoc/soundness_env.json")
  Lean.initSearchPath (← Lean.findSysroot)
  let pkgs ← (System.FilePath.mk ".lake/packages").readDir
  let libs : List System.FilePath := pkgs.toList.map fun p => p.path / ".lake/build/lib/lean"
  Lean.searchPathRef.modify fun sp =>
    [System.FilePath.mk ".lake/build/lib/lean", System.FilePath.mk "../.lake/build/lib/lean"] ++ libs ++ sp
  let raw ← Lean.importModules #[{module := `AuroraSoundness, importAll := true}] {}
    (loadExts := false)
  for h : idx in [:raw.header.moduleNames.size] do
    let m := raw.header.moduleNames[idx]
    if [`AuroraSoundness, `Aurora, `Aul4].contains m.getRoot then
      unless (Lean.regularInitAttr.ext.getModuleEntries raw idx).isEmpty &&
          (Lean.builtinInitAttr.ext.getModuleEntries raw idx).isEmpty do
        throw <| IO.userError s!"unexpected library initializer in {m}"
  -- A source file the umbrella does not import is not in this environment
  -- and would pass unexamined. Refuse to report on a partial stratum.
  let mut unwired : Array String := #[]
  for entry in ← (System.FilePath.mk "AuroraSoundness").readDir do
    if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        unless stem == "SoundnessCheckMain" ||
            raw.header.moduleNames.contains (Name.mkStr `AuroraSoundness stem) do
          unwired := unwired.push s!"AuroraSoundness.{stem}"
  unless unwired.isEmpty do
    throw <| IO.userError
      s!"not imported by AuroraSoundness, hence not audited: {", ".intercalate unwired.toList}"
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{module := `AuroraSoundness, importAll := true}] {}
    (loadExts := true)
  let env := env.setExporting false
  -- Keep the executable recovery and its mathematical guarantee in the audited closure.
  for name in [`Aurora.Proof.ZodaStateDiffDa.reconstructStateDiff_exact,
      `Aurora.Proof.ZodaStateDiffDa.zoda_custody_synthesizes_valid_escape_path,
      `AuroraSoundness.ZodaEscapeDa.zoda_whir_unique_erasure_and_sampling_bound] do
    unless (env.find? name).any (fun info => info.isTheorem) do
      throw <| IO.userError s!"missing custody theorem {name}"
  -- Require the market theorems even if the source file disappears from the scan.
  for name in [`AuroraSoundness.Markets.farkas,
      `AuroraSoundness.Markets.finite_noDutchBook_iff_sparse,
      `AuroraSoundness.Markets.spline_noDutchBook_iff_sparse,
      `AuroraSoundness.Markets.checked_spline_noDutchBook,
      `AuroraSoundness.Markets.polyDet_eq_det,
      `AuroraSoundness.Markets.polytopeBasis_unique_over,
      `AuroraSoundness.Markets.executable_escrow_relaxation,
      `AuroraSoundness.Markets.escrow_affine_farkas_iff] do
    unless (env.find? name).any (fun ci => ci matches .thmInfo _) do
      throw <| IO.userError s!"missing market theorem {name}"
  -- Require the Hankel-width and layout theorems, which nothing else in the stratum consumes.
  for name in [`AuroraSoundness.mbp_cut_rank,
      `AuroraSoundness.carlyle_paz_sufficiency,
      `AuroraSoundness.jagged_width_ge_three,
      `AuroraSoundness.jaggedIntervalMbp_width_tight,
      `AuroraSoundness.twoPhase_finrank_le,
      `AuroraSoundness.twoPhase_exists,
      `AuroraSoundness.checkTwoPhaseComplement_sound,
      `AuroraSoundness.f2MatRank_eq_finrank_rowSpan,
      `AuroraSoundness.isSurjectiveLayout_iff_surjective_linear,
      `AuroraSoundness.certified_swizzle_maximal,
      `AuroraSoundness.executable_wavefront_card,
      `AuroraSoundness.sitePos_axis_perimeter_lt,
      `AuroraSoundness.sitePos_perimeter_le_L1,
      `AuroraSoundness.laplacianEnergy_eq_laplacian,
      `AuroraSoundness.hnet_routing_energy] do
    unless (env.find? name).any (fun ci => ci matches .thmInfo _) do
      throw <| IO.userError s!"missing layout theorem {name}"
  let ctx : Core.Context := {
    fileName := "<soundness-check>"
    fileMap := default
    options := ({} : Options).set `pp.maxSteps (100000 : Nat)
    maxHeartbeats := 0
  }
  -- The per-declaration audit runs first so that a violation is reported with
  -- every declaration that reaches it. The closure walk then repeats the check
  -- without `collectAxioms`, over every constant reachable from the stratum.
  let ((obj, checked, mods, decls), _, _) ← (SoundnessCheck.extract env).toIO ctx {env}
  let closure ← SoundnessCheck.checkDependencies env
  if let some parent := out.parent then IO.FS.createDirAll parent
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp (obj.compress ++ "\n")
  IO.FS.rename tmp out
  IO.println s!"soundness-check audited {checked} constants ({closure} in the dependency closure), exported {decls} declarations in {mods} modules to {out}"
  IO.println "soundness-check: PASS (axioms ⊆ {propext, Classical.choice, Quot.sound}; no sorryAx, ofReduceBool, ofReduceNat, trustCompiler)"
