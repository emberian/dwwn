/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import Lean
import Aurora.Core.CostModel
import Aurora.Proof.Soundcalc

/-!
# `Aurora.DocExtractMain` — Compiler-Coupled Lean `Environment` Extractor (`auroradoc-extract`)

Imports the compiled Lean 4.37.1 `Environment` for `Aurora`, `Aul4`, `Aurora.AuditMain`,
`Aurora.Core.CostModel`, `Aurora.Gate.NoScar`, and all built project modules on disk, then emits
`build/auroradoc/lean_env.json` conforming 1:1 to `tools/auroradoc/__init__.py`:
- exact module reachability from canonical roots (`Aurora`, `Aul4`, `Aurora.AuditMain`,
  `Aurora.Core.CostModel`, `Aurora.Gate.NoScar`), line counts, and imports;
- full pretty-printed `ConstantInfo.type` via `Meta.ppExpr` (0 truncation), line ranges, docstrings;
- exact transitive kernel axioms (`Lean.collectAxioms`), direct `Aurora.*`/`Aul4.*` `usedConsts`;
- kernel-derived `gateStamp` (`verify_executable` | `verify_soundness` | `failed_gate` | `none`)
  with `loadExts := true` (after a `loadExts := false` zero-initializer pre-check) so
  `noncomputable`, `extern`, `implemented_by`, `unsafe`, `partial`, and transitive forbidden trust
  hooks (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`) are all caught;
- kernel-`Expr` `strengthGrade` (`universal_theorem` | `conditional_reduction` | `closed_instance_seed` | `type_or_def`);
- `costCatalog` serialized directly from `Aurora.Core.CostModel`;
- `soundcalcCatalog` serialized directly from `Aurora.Proof.Soundcalc`.
-/

namespace Aurora.DocExtractMain

open Lean Meta
open Aurora.Core.CostModel

/-- Discovered `.lean` source file on disk. -/
structure DiscoveredModule where
  modName : Name
  relPath : String
  lines   : Nat
  srcImports : List String

/-- Extracted metadata for one public/user declaration. -/
structure DeclRecord where
  fullName      : String
  shortName     : String
  moduleName    : String
  file          : String
  lineStart     : Nat
  lineEnd       : Nat
  kind          : String
  signature     : String
  doc           : String
  axioms        : List String
  usedConsts    : List String
  gateStamp     : String
  strengthGrade : String

/-- Extracted metadata for one project module. -/
structure ModuleRecord where
  moduleName         : String
  file               : String
  lines              : Nat
  reachableFromRoot  : Bool
  imports            : List String
  declCount          : Nat
  thmCount           : Nat
  verifiedExecCount  : Nat
  verifiedSoundCount : Nat

private def isProjectRootName (n : Name) : Bool :=
  let r := n.getRoot
  r == `Aurora || r == `Aul4

private def isProjectLibraryModule (m : Name) : Bool :=
  isProjectRootName m && m != `Aurora.LintMain && m != `Aurora.DocExtractMain

private def countFileLines (content : String) : Nat :=
  if content.isEmpty then 0
  else
    let parts := content.splitOn "\n"
    if content.endsWith "\n" then parts.length - 1 else parts.length

private def parseSourceImports (content : String) : List String :=
  let lines := content.splitOn "\n"
  lines.filterMap fun raw =>
    let line := raw.trimAscii.toString
    let rest? :=
      if line.startsWith "public import " then some (line.drop 14).toString
      else if line.startsWith "public meta import " then some (line.drop 19).toString
      else if line.startsWith "meta import " then some (line.drop 12).toString
      else if line.startsWith "import " then some (line.drop 7).toString
      else none
    match rest? with
    | none => none
    | some tail =>
      let modStr := ((tail.trimAscii.toString).splitOn " ").headD ""
      if modStr.isEmpty || modStr == "Init" || modStr.startsWith "Init." then none
      else some modStr

private def pathToModuleName (relPath : String) : Name :=
  let stripped :=
    if relPath.endsWith ".lean" then (relPath.dropEnd 5).toString else relPath
  let segs := stripped.splitOn "/"
  segs.foldl (fun acc seg => if seg.isEmpty then acc else Name.str acc seg) Name.anonymous

private def moduleNameToOleanPath (modName : Name) : System.FilePath :=
  let comps := modName.components.map (·.toString)
  let rel := "/".intercalate comps ++ ".olean"
  System.FilePath.mk (".lake/build/lib/lean/" ++ rel)

private def walkLeanFilesFuel : Nat → System.FilePath → String → IO (List String)
  | 0, _, _ => pure []
  | fuel + 1, dir, relPrefix => do
    if !(← dir.pathExists) then return []
    let entries ← dir.readDir
    let mut acc : List String := []
    for entry in entries do
      let name := entry.fileName
      let fullPath := entry.path
      let relPath := if relPrefix.isEmpty then name else relPrefix ++ "/" ++ name
      if ← fullPath.isDir then
        let sub ← walkLeanFilesFuel fuel fullPath relPath
        acc := acc ++ sub
      else if name.endsWith ".lean" then
        acc := acc ++ [relPath]
    return acc

private def discoverProjectModules : IO (List DiscoveredModule) := do
  let mut relPaths : List String := []
  for top in ["Aurora.lean", "Aul4.lean"] do
    if ← (System.FilePath.mk top).pathExists then
      relPaths := relPaths ++ [top]
  for dir in ["Aurora", "Aul4"] do
    let sub ← walkLeanFilesFuel 16 (System.FilePath.mk dir) dir
    relPaths := relPaths ++ sub
  let sorted := (relPaths.toArray.qsort (· < ·)).toList
  let mut mods : List DiscoveredModule := []
  for rp in sorted do
    let content ← IO.FS.readFile (System.FilePath.mk rp)
    mods := mods ++ [{
      modName    := pathToModuleName rp
      relPath    := rp
      lines      := countFileLines content
      srcImports := parseSourceImports content
    }]
  return mods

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

private def allowedExecAxioms : List Name :=
  [``propext, ``Quot.sound]

private def allowedSoundAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def forbiddenTrustHooks : Array Name :=
  #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

private def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e => e

private partial def telescope (e : Expr) (acc : Array (BinderInfo × Expr) := #[]) :
    Array (BinderInfo × Expr) × Expr :=
  match stripMData e with
  | .forallE _ t b bi => telescope b (acc.push (bi, t))
  | core => (acc, core)

private def isPartialDef (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  info matches .opaqueInfo _ && env.contains (Compiler.mkUnsafeRecName name)

private def isCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str indName "ctorIdx") "_impl" =>
    env.getModuleIdxFor? indName == env.getModuleIdxFor? name &&
      match env.find? indName with
      | some (.inductInfo _) => true
      | _ => false
  | _ => false

private def isCtorIdxImplementedBy (env : Environment) (name impl : Name) : Bool :=
  match name with
  | .str _ "ctorIdx" =>
    impl == .str name "_impl" && isCtorIdxImpl env impl
  | _ => false

private def constantDependencies (info : ConstantInfo) : Array Name :=
  let body := match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants
    | none => #[]
  let extra := match info with
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => v.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]
  info.type.getUsedConstants ++ body ++ extra

private def buildDependencyGraph (env : Environment) (roots : Array Name) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let name := stack[stack.size - 1]
    stack := stack.pop
    unless graph.contains name do
      let deps := (env.find? name).map constantDependencies |>.getD #[]
      graph := graph.insert name deps
      stack := stack ++ deps.filter (!graph.contains ·)
  return graph

/-- Constants transitively reaching any disallowed axiom or forbidden compiler-trust hook. -/
private def buildTaintedSet (env : Environment) (graph : Std.HashMap Name (Array Name)) :
    NameSet := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  for (name, deps) in graph do
    for dep in deps do
      users := users.insert dep ((users.getD dep #[]).push name)
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for (name, _) in graph do
    let isBadAxiom := match env.find? name with
      | some (.axiomInfo _) => !allowedSoundAxioms.contains name
      | _ => false
    if isBadAxiom || forbiddenTrustHooks.contains name then
      unless seen.contains name do
        seen := seen.insert name
        queue := queue.push name
  while h : queue.size > 0 do
    let name := queue[queue.size - 1]
    queue := queue.pop
    for user in users.getD name #[] do
      unless seen.contains user do
        seen := seen.insert user
        queue := queue.push user
  return seen

private def computeGateStamp (env : Environment) (taintedSet : NameSet) (n : Name)
    (ci : ConstantInfo) (isPropType : Bool) (axs : Array Name) : String :=
  let hasForbiddenAxiom := axs.any fun ax => !allowedSoundAxioms.contains ax
  let hasForbiddenHook := taintedSet.contains n || axs.any fun ax => forbiddenTrustHooks.contains ax
  let isCustomAxiom := ci matches .axiomInfo _
  let hasUnsafe := !isCtorIdxImpl env n && ci.isUnsafe
  let hasPartial := isPartialDef env n ci || ci matches .defnInfo { safety := .partial, .. }
  let hasExtern := isExtern env n
  let hasUnpinnedImplBy := match Compiler.getImplementedBy? env n with
    | some impl => !isCtorIdxImplementedBy env n impl
    | none => false
  if isCustomAxiom || hasForbiddenAxiom || hasForbiddenHook ||
      hasUnsafe || hasPartial || hasExtern || hasUnpinnedImplBy then
    "failed_gate"
  else
    let isPropDecl := (ci matches .thmInfo _) || isPropType || (telescope ci.type).2.isProp
    if !isPropDecl && Lean.isNoncomputable env n then
      "failed_gate"
    else
      let execOnly := axs.all fun ax => allowedExecAxioms.contains ax
      if execOnly && (isPropDecl || !Lean.isNoncomputable env n) then
        "verify_executable"
      else
        "verify_soundness"

/-- Static pre-check with `loadExts := false` ensuring zero forbidden initializers in library modules
before enabling initializer execution for persistent environment extensions. -/
private def preCheckNoForbiddenInitializers (env : Environment) : Array String := Id.run do
  let fullEnv := env.setExporting false
  let mut errs : Array String := #[]
  for h : idx in [0:fullEnv.header.moduleNames.size] do
    let modName := fullEnv.header.moduleNames[idx]
    if isProjectLibraryModule modName then
      for entry in Lean.regularInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden regular initializer `{entry.1}` in library module `{modName}`"
      for entry in Lean.builtinInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden builtin initializer `{entry.1}` in library module `{modName}`"
  return errs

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

private def tryImportModules (mods : Array Name) (loadExts : Bool := false)
    (importAll : Bool := true) : IO (Except String Environment) := do
  try
    let imports := mods.map fun m => ({ module := m, importAll := importAll } : Import)
    let env ← Lean.importModules imports {} (loadExts := loadExts)
    return .ok env
  catch e =>
    return .error (toString e)

/-- Filter incomplete project dependency chains using compiled imports. A failed whole-project
build can leave old objects whose dependencies were removed by Lake. Probing each of them with
a separate import would repeatedly load the same (potentially large) incomplete environment. -/
private def completeProjectModules (discovered : List DiscoveredModule) : IO NameSet := do
  let mut deps : Array (Name × Array Name) := #[]
  for d in discovered do
    let path := moduleNameToOleanPath d.modName
    if ← path.pathExists then
      try
        let (data, _) ← Lean.readModuleData path
        let needed := data.imports.filterMap fun i =>
          if isProjectRootName i.module then some i.module else none
        deps := deps.push (d.modName, needed)
      catch err =>
        IO.eprintln s!"[auroradoc-extract] warning: cannot read {path}: {err}"
  let mut ready : NameSet := {}
  for _ in [:deps.size] do
    let mut progress := false
    for (m, needed) in deps do
      if !ready.contains m && needed.all ready.contains then
        ready := ready.insert m
        progress := true
    unless progress do break
  return ready

/-- Import for a yes/no check only. No objects from the temporary environment escape. -/
private unsafe def canImport (mods : Array Name) : IO Bool := do
  try
    let imports := mods.map fun m => ({ module := m, importAll := true } : Import)
    Lean.withImportModules imports {} (fun _ => pure true)
  catch _ =>
    return false

private def declRecordToJson (d : DeclRecord) : String :=
  jsonObj [ ("fullName", jsonQuote d.fullName)
          , ("shortName", jsonQuote d.shortName)
          , ("module", jsonQuote d.moduleName)
          , ("file", jsonQuote d.file)
          , ("lineStart", toString d.lineStart)
          , ("lineEnd", toString d.lineEnd)
          , ("kind", jsonQuote d.kind)
          , ("signature", jsonQuote d.signature)
          , ("doc", jsonQuote d.doc)
          , ("axioms", jsonArray (d.axioms.map jsonQuote))
          , ("usedConsts", jsonArray (d.usedConsts.map jsonQuote))
          , ("gateStamp", jsonQuote d.gateStamp)
          , ("strengthGrade", jsonQuote d.strengthGrade) ]

private def moduleRecordToJson (m : ModuleRecord) : String :=
  jsonObj [ ("module", jsonQuote m.moduleName)
          , ("file", jsonQuote m.file)
          , ("lines", toString m.lines)
          , ("reachableFromRoot", if m.reachableFromRoot then "true" else "false")
          , ("imports", jsonArray (m.imports.map jsonQuote))
          , ("declCount", toString m.declCount)
          , ("thmCount", toString m.thmCount)
          , ("verifiedExecCount", toString m.verifiedExecCount)
          , ("verifiedSoundCount", toString m.verifiedSoundCount) ]

/-- Extract `lean_env.json` from the compiled Lean `Environment` and write to `outPath`. -/
unsafe def runExtract (outPath : String) : IO Unit := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  Lean.searchPathRef.modify fun sp =>
    let localLib : System.FilePath := ".lake/build/lib/lean"
    if sp.contains localLib then sp else localLib :: sp

  let discovered ← discoverProjectModules
  let mut modToFile : Std.HashMap Name String := {}
  for d in discovered do
    modToFile := modToFile.insert d.modName d.relPath

  -- Canonical root modules whose transitive import cone defines `reachableFromRoot = true`:
  let canonicalRoots : Array Name :=
    #[`Aurora, `Aul4, `Aurora.AuditMain, `Aurora.Core.CostModel, `Aurora.Gate.NoScar]

  -- Collect all extra built project modules on disk:
  let mut extraBuilt : Array Name := #[]
  for d in discovered do
    let m := d.modName
    if !canonicalRoots.contains m && m != `Aurora.Proof.Soundcalc &&
        m != `Aurora.DocExtractMain && m != `Aurora.LintMain then
      if ← (moduleNameToOleanPath m).pathExists then
        extraBuilt := extraBuilt.push m

  -- 1. Phase-1 (`loadExts := false`, zero user code executed):
  --    Compute exact transitive reachability from canonical roots, discover the maximal
  --    cleanly-importable module set, and verify 0 forbidden library initializers BEFORE
  --    ever calling `enableInitializersExecution`.
  let mut reachableSet : NameSet := {}
  let mut loadedRoots : Array Name := #[]
  match ← tryImportModules canonicalRoots (loadExts := false) with
  | .ok rootEnv =>
    loadedRoots := canonicalRoots
    for m in rootEnv.header.moduleNames do
      reachableSet := reachableSet.insert m
  | .error _ =>
    for r in canonicalRoots do
      match ← tryImportModules #[r] (loadExts := false) with
      | .ok re =>
        loadedRoots := loadedRoots.push r
        for m in re.header.moduleNames do
          reachableSet := reachableSet.insert m
      | .error err =>
        IO.eprintln s!"[auroradoc-extract] warning: canonical root `{r}` not importable: {err}"

  let mut baseMods : Array Name := loadedRoots
  for reqMod in #[`Aurora.Core.CostModel, `Aurora.Proof.Soundcalc] do
    if !baseMods.contains reqMod then
      match ← tryImportModules (baseMods.push reqMod) (loadExts := false) with
      | .ok _ => baseMods := baseMods.push reqMod
      | .error err =>
        IO.eprintln s!"[auroradoc-extract] warning: base module `{reqMod}` not importable: {err}"

  if baseMods.isEmpty then
    throw <| IO.userError "auroradoc-extract: no base Lean modules are built/importable (run `lake build` first)"

  -- Select maximal importable subset of `baseMods ++ extraBuilt` using `loadExts := false`:
  let (goodMods, rawEnv) ← do
    match ← tryImportModules (baseMods ++ extraBuilt) (loadExts := false) with
    | .ok env => pure (baseMods ++ extraBuilt, env)
    | .error _ =>
      let ready ← completeProjectModules discovered
      let candidates := extraBuilt.filter ready.contains
      for m in extraBuilt do
        unless ready.contains m do
          IO.eprintln s!"[auroradoc-extract] warning: incomplete compiled imports for {m}"
      let mut acc := baseMods
      if ← canImport (baseMods ++ candidates) then
        acc := baseMods ++ candidates
      else
        for m in candidates do
          if ← canImport (acc.push m) then
            acc := acc.push m
          else
            IO.eprintln s!"[auroradoc-extract] warning: cannot import {m}"
      match ← tryImportModules acc (loadExts := false) with
      | .ok env => pure (acc, env)
      | .error err =>
        throw <| IO.userError s!"auroradoc-extract: failed to import base Lean modules ({baseMods.toList}): {err}"

  -- Static zero-initializer pre-check across all library modules in `rawEnv` (`loadExts := false`):
  let preCheckErrs := preCheckNoForbiddenInitializers rawEnv
  if !preCheckErrs.isEmpty then
    let joined := "\n  - ".intercalate preCheckErrs.toList
    throw <| IO.userError s!"auroradoc-extract: refused to load extensions due to forbidden library initializers:\n  - {joined}"

  -- 2. Phase-2: enable initializer execution ONCE and perform a single `loadExts := true` import
  --    so `noncomputableExt`, `extern`, `implemented_by`, etc. are accurately populated.
  Lean.enableInitializersExecution
  let fullEnv ← do
    match ← tryImportModules goodMods (loadExts := true) with
    | .ok env => pure env
    | .error err =>
      throw <| IO.userError s!"auroradoc-extract: failed to import with loadExts := true ({goodMods.toList}): {err}"

  -- Index loaded modules & their direct imports from EnvironmentHeader:
  let mut loadedModImports : Std.HashMap Name (List String) := {}
  for i in [:fullEnv.header.moduleNames.size] do
    let mName := fullEnv.header.moduleNames[i]!
    if isProjectRootName mName then
      let mData := fullEnv.header.moduleData[i]!
      let imps := mData.imports.toList.filterMap fun imp =>
        let r := imp.module.getRoot
        if r == `Init then none else some imp.module.toString
      loadedModImports := loadedModImports.insert mName imps

  -- 3. Walk env.constants in MetaM to extract every user-facing project declaration:
  let scanEnv := fullEnv.setExporting false
  let opts : Options := ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.set `pp.maxSteps (100000 : Nat)
    |>.set `maxHeartbeats (0 : Nat)
  let coreCtx : Core.Context := {
    fileName      := "<auroradoc-extract>"
    fileMap       := default
    options       := opts
    maxHeartbeats := 0
  }
  let coreSt : Core.State := { env := scanEnv }

  let candidates : Array (Name × ConstantInfo × Name) :=
    scanEnv.constants.fold (init := #[]) fun acc n ci =>
      if isUserDeclName fullEnv n then
        match fullEnv.getModuleIdxFor? n with
        | some modIdx =>
          let modName := fullEnv.header.moduleNames[modIdx.toNat]!
          if isProjectRootName modName && modToFile.contains modName && (declKind? fullEnv n ci).isSome then
            acc.push (n, ci, modName)
          else acc
        | none => acc
      else acc

  let sortedCandidates := candidates.qsort fun a b => a.1.toString < b.1.toString
  let depGraph := buildDependencyGraph scanEnv (sortedCandidates.map (·.1))
  let taintedSet := buildTaintedSet scanEnv depGraph

  let extractAction : MetaM (Array DeclRecord) := do
    let mut out : Array DeclRecord := #[]
    for (n, ci, modName) in sortedCandidates do
      let some kind := declKind? fullEnv n ci | continue
      let file := modToFile.getD modName (modName.toString ++ ".lean")
      let ranges? ← Lean.findDeclarationRanges? n
      -- Lean creates congruence lemmas on demand in each importing stratum.
      -- A generated name has no unique source module and cannot serve as a receipt.
      if ranges?.isNone && shortNameOf n == "congr_simp" then continue
      let (lineStart, lineEnd) := match ranges? with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none   => (0, 0)
      let doc := (← Lean.findDocString? fullEnv n).getD ""
      let tyFmt ← Meta.ppExpr ci.type
      let shortName := shortNameOf n
      let signature := s!"{kind} {shortName} : {tyFmt.pretty 100}"
      let axs ← try Lean.collectAxioms n catch _ => pure #[]
      let sortedAxs := (axs.map (·.toString)).qsort (· < ·) |>.toList
      let usedConsts := collectDirectUsedConsts scanEnv n ci
      let isPropType ← try Meta.isProp ci.type catch _ => pure false
      let gateStamp := computeGateStamp scanEnv taintedSet n ci isPropType axs
      let strengthGrade ← try classifyStrength ci catch _ => pure "type_or_def"
      out := out.push {
        fullName      := n.toString
        shortName     := shortName
        moduleName    := modName.toString
        file          := file
        lineStart     := lineStart
        lineEnd       := lineEnd
        kind          := kind
        signature     := signature
        doc           := doc
        axioms        := sortedAxs
        usedConsts    := usedConsts
        gateStamp     := gateStamp
        strengthGrade := strengthGrade
      }
    return out

  let (declRecords, _, _) ← extractAction.toIO coreCtx coreSt

  -- 4. Aggregate per-module counts:
  let mut declCounts : Std.HashMap String Nat := {}
  let mut thmCounts  : Std.HashMap String Nat := {}
  let mut execCounts : Std.HashMap String Nat := {}
  let mut sndCounts  : Std.HashMap String Nat := {}
  let mut totalThms : Nat := 0
  let mut totalExec : Nat := 0
  let mut totalSnd  : Nat := 0
  let mut totalFail : Nat := 0
  for d in declRecords do
    let m := d.moduleName
    declCounts := declCounts.insert m (declCounts.getD m 0 + 1)
    if d.kind == "theorem" then
      thmCounts := thmCounts.insert m (thmCounts.getD m 0 + 1)
      totalThms := totalThms + 1
    if d.gateStamp == "verify_executable" then
      execCounts := execCounts.insert m (execCounts.getD m 0 + 1)
      totalExec := totalExec + 1
    else if d.gateStamp == "verify_soundness" then
      sndCounts := sndCounts.insert m (sndCounts.getD m 0 + 1)
      totalSnd := totalSnd + 1
    else if d.gateStamp == "failed_gate" then
      totalFail := totalFail + 1

  let moduleRecords : List ModuleRecord := discovered.map fun d =>
    let mStr := d.modName.toString
    let imps := loadedModImports.getD d.modName d.srcImports
    { moduleName         := mStr
      file               := d.relPath
      lines              := d.lines
      reachableFromRoot  := reachableSet.contains d.modName
      imports            := imps
      declCount          := declCounts.getD mStr 0
      thmCount           := thmCounts.getD mStr 0
      verifiedExecCount  := execCounts.getD mStr 0
      verifiedSoundCount := sndCounts.getD mStr 0 }

  let declJsonFields : List (String × String) :=
    declRecords.toList.map fun d => (d.fullName, declRecordToJson d)

  let rootJson :=
    jsonObj [ ("leanVersion", jsonQuote Lean.versionString)
            , ("roots", jsonArray (canonicalRoots.toList.map (jsonQuote ∘ Name.toString)))
            , ("modules", jsonArray (moduleRecords.map moduleRecordToJson))
            , ("declarations", jsonObj declJsonFields)
            , ("costCatalog", Aurora.Core.CostModel.catalogToJsonString)
            , ("soundcalcCatalog", Aurora.Proof.Soundcalc.catalogToJsonString) ]

  let outFp := System.FilePath.mk outPath
  if let some parentDir := outFp.parent then
    IO.FS.createDirAll parentDir
  IO.FS.writeFile outFp (rootJson ++ "\n")

  IO.println s!"[auroradoc-extract] wrote {outPath}"
  IO.println s!"  leanVersion={Lean.versionString} modules={moduleRecords.length} decls={declRecords.size} thms={totalThms} exec={totalExec} sound={totalSnd} failed={totalFail}"

end Aurora.DocExtractMain

/-- CLI entry point for `auroradoc-extract`. -/
unsafe def main (args : List String) : IO Unit := do
  let outPath := args.headD "build/auroradoc/lean_env.json"
  Aurora.DocExtractMain.runExtract outPath
