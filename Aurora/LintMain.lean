/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Lean

/-!
# `Aurora.LintMain` — Whole-Environment Trust-Base, Constructivity, Anti-Goodhart, & Witness Linter

Standalone post-build auditor (`aurora-lint`) dynamically importing `Aurora` and `Aul4` with
`importAll := true` and inspecting `env.setExporting false` (so private declarations in
`.olean.private` are checked alongside public exports).

Enforces four mechanical gates across every declaration in `Aurora.*` and `Aul4.*` (excluding
`Aurora.LintMain`):
1. **Zero Trust Bypasses**: `0 sorryAx`, `0` custom `axiom`s, `0 Lean.ofReduceBool`/`ofReduceNat`/
   `trustCompiler`, `0 unsafe`, `0 partial` (unless allowlisted), `0` unpinned
   `extern`/`implemented_by`/`csimp`/`init`/`export`, and `0` `Lean.*` imports in library modules.
2. **Two-Stratum Constructivity**: `Prop` theorems have kernel axioms
   `⊆ {propext, Classical.choice, Quot.sound}`; non-`Prop` `Type`-valued user `def`s satisfy
   `!Lean.isNoncomputable env name`.
3. **Anti-Vacuity & Anti-Sticker Gate**: rejects theorems with `True` conclusion,
   `False`/`Empty`/`PEmpty` premise, `True.intro` body, direct lambda-binder projection
   `fun x .. => x`, and public theorems whose type references zero `Aurora.*`/`Aul4.*` constants.
4. **`dragons-net` Unwitnessed-Premise Gate**: every `Aurora.*`/`Aul4.*`-defined `Prop` predicate
   assumed as a top-level premise of any theorem must be established in the conclusion of at least
   one closed non-schematic witness declaration.

Run `aurora-lint --self-test` to execute the mandatory 5-case red-proof self-test suite.
-/

open Lean

namespace Aurora.Lint

def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

def forbiddenTrustHooks : Array Name :=
  #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

def partialAllowlist : NameSet := {}
def externAllowlist : NameSet := {}
def implementedByAllowlist : NameSet := {}
def csimpAllowlist : NameSet := {}

def isTargetRoot (r : Name) : Bool :=
  r == `Aurora || r == `Aul4

def isTargetModule (m : Name) : Bool :=
  (isTargetRoot m || isTargetRoot m.getRoot) && m != `Aurora.LintMain

def inOurs (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      isTargetModule env.header.moduleNames[idx.toNat]
    else false
  | none =>
    let user := privateToUserName name
    isTargetModule user

def dependencies (info : ConstantInfo) : Array Name :=
  let body := match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants
    | none => #[]
  let extra := match info with
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => v.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]
  info.type.getUsedConstants ++ body ++ extra

/-- Constants reachable from `roots`, each with its direct dependencies. -/
def reachable (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let name := stack[stack.size - 1]
    stack := stack.pop
    unless graph.contains name do
      let deps := (env.find? name).map dependencies |>.getD #[]
      graph := graph.insert name deps
      stack := stack ++ deps.filter (!graph.contains ·)
  return graph

/-- Constants reaching a disallowed axiom or forbidden compiler-trust hook. -/
def tainted (env : Environment) (graph : Std.HashMap Name (Array Name)) : NameSet := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  for (name, deps) in graph do
    for dep in deps do
      users := users.insert dep ((users.getD dep #[]).push name)
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for (name, _) in graph do
    let isBadAxiom := match env.find? name with
      | some (.axiomInfo _) => !allowedAxioms.contains name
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

def forbiddenAxiomsOf (env : Environment) (graph : Std.HashMap Name (Array Name))
    (bad : NameSet) (root : Name) : Array Name := Id.run do
  let mut found : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while h : stack.size > 0 do
    let name := stack[stack.size - 1]
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let isBadAxiom := match env.find? name with
        | some (.axiomInfo _) => !allowedAxioms.contains name
        | _ => false
      if isBadAxiom || forbiddenTrustHooks.contains name then
        found := found.insert name
      stack := stack ++ (graph.getD name #[]).filter bad.contains
  return found.toArray.qsort Name.lt

/-- Compiler-generated `X._unsafe_rec` helper for a safe recursive `defnInfo` `X` in the same module. -/
def isRecursionHelper (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match Compiler.isUnsafeRecName? name, info with
  | some base, .defnInfo v =>
    v.safety == .partial && env.getModuleIdxFor? base == env.getModuleIdxFor? name &&
      match env.find? base with
      | some (.defnInfo b) => b.safety == .safe
      | _ => false
  | _, _ => false

/-- A `partial def` is an opaque constant implemented by its recursion helper. -/
def isPartialDef (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  info matches .opaqueInfo _ && env.contains (Compiler.mkUnsafeRecName name)

/-- Lean 4.37+ auto-generates `T.ctorIdx` with `@[implemented_by T.ctorIdx._impl]` for every
inductive type `T`. Accept `T.ctorIdx._impl` (and its `implemented_by` hook on `T.ctorIdx`)
strictly when `T` is an `.inductInfo` declared in the exact same module. -/
def isCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str indName "ctorIdx") "_impl" =>
    env.getModuleIdxFor? indName == env.getModuleIdxFor? name &&
      match env.find? indName with
      | some (.inductInfo _) => true
      | _ => false
  | _ => false

def isCtorIdxImplementedBy (env : Environment) (name impl : Name) : Bool :=
  match name with
  | .str _ "ctorIdx" =>
    impl == .str name "_impl" && isCtorIdxImpl env impl
  | _ => false

/-- Check whether `name` is a Lean compiler/elaborator auto-generated helper declaration. -/
def isAutoGeneratedDecl (env : Environment) (name : Name) : Bool :=
  if Lean.isAuxRecursor env name || Lean.Meta.isMatcherCore env name ||
      (Compiler.isUnsafeRecName? name).isSome || isCtorIdxImpl env name then
    true
  else
    let user := privateToUserName name
    let rec hasAutoComponent : Name → Bool
      | .anonymous => false
      | .num p _ => hasAutoComponent p
      | .str p s =>
        if s == "_sunfold" || s.startsWith "_sunfold" ||
           s.startsWith "_sizeOf_" || s.startsWith "match_" ||
           s.startsWith "_match_" || s.startsWith "_cstage" ||
           s.startsWith "_closed_" || s.startsWith "_boxed" ||
           s.startsWith "_rarg" || s.startsWith "_redArg" ||
           s.startsWith "_proof_" || s == "_unary" then
          true
        else
          hasAutoComponent p
    if hasAutoComponent user then
      true
    else
      match user with
      | .str _ s =>
        s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" ||
        s == "below" || s == "ibelow" || s == "binductionOn" ||
        s == "ndrec" || s == "ndrecOn" || s == "drec" || s == "drecOn" ||
        s == "noConfusion" || s == "noConfusionType" ||
        s == "ctorIdx" || s == "ctorElim" || s == "ctorElimType" ||
        s == "inj" || s == "injEq" || s == "injArrow" ||
        s == "sizeOf_spec" || s == "ofNat" || s == "toCtorIdx" ||
        s.startsWith "eq_" || s.startsWith "_eq_" ||
        s.startsWith "instDecidableEq" || s.startsWith "instRepr" ||
        s.startsWith "instBEq" || s.startsWith "instInhabited"
      | _ => false

/-- Strip outer metadata wrappers. -/
private def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e => e

/-- Peel `∀` binders, returning them with binder info and domain, plus the conclusion. -/
partial def telescope (e : Expr) (acc : Array (BinderInfo × Expr) := #[]) :
    Array (BinderInfo × Expr) × Expr :=
  match stripMData e with
  | .forallE _ t b bi => telescope b (acc.push (bi, t))
  | core => (acc, core)

/-- Head constant of an application spine. -/
partial def headConst : Expr → Option Name
  | .const n _ => some n
  | .app f _ => headConst f
  | .mdata _ e => headConst e
  | _ => none

/-- Check whether a proof term reduces syntactically to returning one of its outer lambda binders
verbatim (`fun x ... => x`), catching vacuous `P → P` placeholder theorems. -/
def isDirectBinderProjection (e : Expr) : Bool :=
  let rec go (depth : Nat) : Expr → Bool
    | .mdata _ inner => go depth inner
    | .lam _ _ body _ => go (depth + 1) body
    | .bvar idx => depth > 0 && idx < depth
    | _ => false
  go 0 e

/-- Strip outer lambdas and `let` bindings (up to `fuel` steps). -/
def stripOuterBinders : Nat → Expr → Expr
  | 0, cur => stripMData cur
  | fuel + 1, cur =>
    match stripMData cur with
    | .lam _ _ body _ => stripOuterBinders fuel body
    | .letE _ _ val body _ => stripOuterBinders fuel (body.instantiate1 val)
    | core => core

/-- A constant whose own type ends in `Prop`: something that can be assumed as a hypothesis. -/
def isPredicate (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some info => ((telescope info.type).2).isProp
  | none => false

/-- Predicates established by a statement's conclusion, looking through `∃`, `∧`, and abbreviating `def`s. -/
partial def establishes (env : Environment) (wanted : NameSet) (e : Expr) : Nat → Array Name
  | 0 => #[]
  | fuel + 1 =>
    match headConst e with
    | some ``Exists =>
      match (stripMData e).getAppArgs[1]? with
      | some arg =>
        match stripMData arg with
        | .lam _ _ body _ => establishes env wanted body fuel
        | _ => #[]
      | none => #[]
    | some ``And =>
      let args := (stripMData e).getAppArgs
      (match args[0]? with | some a => establishes env wanted a fuel | none => #[]) ++
      (match args[1]? with | some b => establishes env wanted b fuel | none => #[])
    | some h =>
      if wanted.contains h then #[h]
      else
        match env.find? h with
        | some (.defnInfo v) =>
          let rec peel : Expr → Expr
            | .lam _ _ b _ => peel b
            | .mdata _ inner => peel inner
            | x => x
          establishes env wanted (peel v.value) fuel
        | _ => #[h]
    | none => #[]

/-- `dragons-net` unwitnessed-premise check (`Audit.lean:263–294`):
every `Aurora.*`/`Aul4.*`-defined `Prop` predicate assumed as a top-level premise of a theorem
must be established in the conclusion of at least one closed non-schematic witness declaration. -/
def unwitnessed (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) : Array (Name × Nat) := Id.run do
  let mut premises : Std.HashMap Name Nat := {}
  for (name, info) in decls do
    if info matches .thmInfo _ && !isAutoGeneratedDecl env name then
      let mut seen : NameSet := {}
      for (_, b) in (telescope info.type).1 do
        if let some h := headConst (telescope b).2 then
          if isOurs h && isPredicate env h && !seen.contains h then
            seen := seen.insert h
            premises := premises.insert h (premises.getD h 0 + 1)
  let wanted : NameSet := premises.fold (fun acc p _ => acc.insert p) {}
  let mut witnessed : NameSet := {}
  for (name, info) in decls do
    let (binders, concl) := telescope info.type
    let assumes := binders.any fun (bi, binder) =>
      !(bi == .instImplicit || (telescope binder).2.isSort)
    unless assumes do
      for h in establishes env wanted concl 8 do
        if name != h then witnessed := witnessed.insert h
  let mut missing : Array (Name × Nat) := #[]
  for (p, n) in premises do
    unless witnessed.contains p do
      missing := missing.push (p, n)
  return missing.qsort (fun a b => a.1.lt b.1)

structure AuditStats where
  modules       : Nat := 0
  totalDecls    : Nat := 0
  userTheorems  : Nat := 0
  userTypeDefs  : Nat := 0
  recHelpers    : Nat := 0
  errors        : Array String := #[]

/-- Run all four whole-environment gates on `env` (automatically switching to `env.setExporting false`). -/
def auditEnvironment (env : Environment) (checkModuleImports : Bool := true) : AuditStats := Id.run do
  let fullEnv := env.setExporting false
  let isOurs := inOurs fullEnv
  let decls : Array (Name × ConstantInfo) := fullEnv.constants.fold
    (fun acc name info => if isOurs name then acc.push (name, info) else acc) #[]
  let graph := reachable fullEnv (decls.map (·.1))
  let bad := tainted fullEnv graph
  let mut errors : Array String := #[]
  let mut modCount := 0

  if checkModuleImports then
    for h : idx in [0:fullEnv.header.moduleNames.size] do
      let modName := fullEnv.header.moduleNames[idx]
      if isTargetModule modName then
        modCount := modCount + 1
        let data := fullEnv.header.moduleData[idx]!
        for imp in data.imports do
          if imp.module == `Lean || imp.module.getRoot == `Lean then
            errors := errors.push s!"forbidden Lean import: library module {modName} imports {imp.module}"
        for entry in Compiler.CSimp.ext.ext.getModuleEntries fullEnv idx do
          let e := match entry with
            | .global e | .scoped _ e => e
          unless csimpAllowlist.contains e.thmName do
            errors := errors.push s!"unpinned csimp theorem: {e.thmName} (in {modName})"

  let mut userTheorems := 0
  let mut userTypeDefs := 0
  let mut recHelpers := 0

  for (name, info) in decls do
    let disp := privateToUserName name
    let isAuto := isAutoGeneratedDecl fullEnv name

    -- Gate 1: Zero Trust Bypasses (applies to every declaration, public or private)
    if info matches .axiomInfo _ then
      errors := errors.push s!"custom axiom declared: {disp}"

    if (Compiler.isUnsafeRecName? name).isSome then
      if isRecursionHelper fullEnv name info then
        recHelpers := recHelpers + 1
      else
        errors := errors.push s!"hand-written unsafe recursion helper: {disp}"
    else if isCtorIdxImpl fullEnv name then
      pure ()
    else
      if info.isUnsafe then
        errors := errors.push s!"unsafe declaration: {disp}"
      if isPartialDef fullEnv name info || info matches .defnInfo { safety := .partial, .. } then
        unless partialAllowlist.contains name || partialAllowlist.contains disp do
          errors := errors.push s!"partial definition: {disp}"

    if let some impl := Compiler.getImplementedBy? fullEnv name then
      unless isCtorIdxImplementedBy fullEnv name impl ||
          implementedByAllowlist.contains name || implementedByAllowlist.contains disp do
        errors := errors.push s!"unpinned implemented_by {impl}: {disp}"
    if isExtern fullEnv name then
      unless externAllowlist.contains name || externAllowlist.contains disp do
        errors := errors.push s!"unpinned extern declaration: {disp}"
    if hasInitAttr fullEnv name || isIOUnitInitFn fullEnv name then
      errors := errors.push s!"forbidden initializer: {disp}"
    if let some sym := getExportNameFor? fullEnv name then
      errors := errors.push s!"unpinned export {sym}: {disp}"

    if bad.contains name && !(info matches .axiomInfo _) then
      let axs := forbiddenAxiomsOf fullEnv graph bad name |>.toList.map toString
      errors := errors.push s!"forbidden axiom/trust hook on {disp}: {", ".intercalate axs}"

    -- Gate 2: Two-Stratum Constructivity (`!Lean.isNoncomputable` on non-Prop `Type`-valued user defs)
    if !isAuto then
      match info with
      | .defnInfo _ =>
        let (_, concl) := telescope info.type
        if !concl.isProp then
          userTypeDefs := userTypeDefs + 1
          if Lean.isNoncomputable fullEnv name then
            errors := errors.push s!"noncomputable Type definition: {disp}"
      | .opaqueInfo _ =>
        let (_, concl) := telescope info.type
        if !concl.isProp && !isPartialDef fullEnv name info then
          userTypeDefs := userTypeDefs + 1
          if Lean.isNoncomputable fullEnv name then
            errors := errors.push s!"noncomputable opaque Type definition: {disp}"
      | _ => pure ()

    -- Gate 3: Anti-Vacuity & Anti-Goodhart Sticker Gate (on user theorems)
    if info matches .thmInfo _ && !isAuto then
      userTheorems := userTheorems + 1
      let (binders, concl) := telescope info.type
      if (stripMData concl).getAppFn.isConstOf ``True then
        errors := errors.push s!"anti-vacuity: theorem {disp} has trivial True conclusion"
      for (_, ty) in binders do
        let hd := (stripMData ty).getAppFn
        if hd.isConstOf ``False || hd.isConstOf ``Empty || hd.isConstOf ``PEmpty then
          errors := errors.push s!"anti-vacuity: theorem {disp} has uninhabited premise"
      match info.value? (allowOpaque := true) with
      | none =>
        errors := errors.push s!"anti-vacuity: theorem {disp} missing proof body"
      | some val =>
        if isDirectBinderProjection val then
          errors := errors.push s!"anti-vacuity: theorem {disp} is a vacuous P → P binder projection"
        if (stripOuterBinders 256 val).getAppFn.isConstOf ``True.intro then
          errors := errors.push s!"anti-vacuity: theorem {disp} proves trivial True.intro"
      -- Anti-Goodhart Sticker Check: public theorems must reference >= 1 Aurora/Aul4 constant
      if !Lean.isPrivateName name then
        let used := info.type.getUsedConstants
        unless used.any isOurs do
          errors := errors.push
            s!"anti-sticker: public theorem {disp} references zero Aurora.*/Aul4.* constants"

  -- Gate 4: `dragons-net` Unwitnessed-Premise Gate
  for (premise, users) in unwitnessed fullEnv decls isOurs do
    errors := errors.push
      s!"premise without a witness: {privateToUserName premise}, assumed by {users} theorem(s)"

  return {
    modules := modCount
    totalDecls := decls.size
    userTheorems := userTheorems
    userTypeDefs := userTypeDefs
    recHelpers := recHelpers
    errors := errors.qsort (· < ·)
  }

/-- Elaborate a self-contained synthetic Lean snippet on top of a shared `Init` environment. -/
def elabSnippet (initEnv : Environment) (modName : Name) (code : String) : IO Environment := do
  let (env, msgs) ← Elab.process code initEnv {} (some s!"{modName}.lean")
  if msgs.hasErrors then
    let mut errStr := ""
    for m in msgs.toList do
      if m.severity == .error then
        errStr := errStr ++ "\n" ++ (← m.toString)
    throw <| IO.userError s!"self-test snippet `{modName}` failed to elaborate:{errStr}"
  return env

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Mandatory 5-case red-proof + 1-case green-control self-test (`aurora-lint --self-test`). -/
unsafe def runSelfTest : IO UInt32 := do
  enableInitializersExecution
  let initEnv ← importModules #[{ module := `Init }] {} (loadExts := true)
  IO.println "=== aurora-lint --self-test (5 Red-Proof Negative Cases + 1 Green Control) ==="
  let mut failures : Array String := #[]

  let checkRed (label : String) (modName : Name) (expectedNeedle : String) (code : String) :
      IO (Option String) := do
    let env ← elabSnippet initEnv modName code
    let stats := auditEnvironment env (checkModuleImports := false)
    if stats.errors.any (containsSubstr · expectedNeedle) then
      IO.println s!"  [PASS-RED] {label} -> caught: {stats.errors.find? (containsSubstr · expectedNeedle) |>.getD ""}"
      return none
    else
      let msg := s!"  [FAIL-RED] {label}: expected diagnostic containing `{expectedNeedle}`, got {stats.errors}"
      IO.eprintln msg
      return some msg

  -- (a) sorryAx
  if let some e ← checkRed "(a) sorryAx" `Aurora.SelfTestA "sorryAx"
    "namespace Aurora.SelfTestA\ndef Tag : Prop := 1 = 1\ntheorem wit : Tag := rfl\ntheorem badSorry : Tag := sorry\nend Aurora.SelfTestA\n"
  then failures := failures.push e

  -- (b) noncomputable Type def
  if let some e ← checkRed "(b) noncomputable Type def" `Aurora.SelfTestB "noncomputable"
    "namespace Aurora.SelfTestB\nnoncomputable def badNoncomp : Nat := Classical.choice ⟨0⟩\nend Aurora.SelfTestB\n"
  then failures := failures.push e

  -- (c) P → P binder projection
  if let some e ← checkRed "(c) P → P binder projection" `Aurora.SelfTestC "projection"
    "namespace Aurora.SelfTestC\ndef Tag (n : Nat) : Prop := n = n\ntheorem wit : Tag 0 := rfl\ntheorem badProj (h : Tag 0) : Tag 0 := h\nend Aurora.SelfTestC\n"
  then failures := failures.push e

  -- (d) Aurora-free arithmetic sticker theorem `256 - 205 < 128`
  if let some e ← checkRed "(d) Aurora-free arithmetic sticker (256 - 205 < 128)" `Aurora.SelfTestD "anti-sticker"
    "namespace Aurora.SelfTestD\ntheorem badSticker : 256 - 205 < 128 := by decide\nend Aurora.SelfTestD\n"
  then failures := failures.push e

  -- (e) unwitnessed Prop premise
  if let some e ← checkRed "(e) unwitnessed Prop premise" `Aurora.SelfTestE "premise without a witness"
    "namespace Aurora.SelfTestE\ndef UnwitnessedPred (n : Nat) : Prop := n = n + 1\ntheorem badUnwitnessed (n : Nat) (h : UnwitnessedPred n) : UnwitnessedPred n ∨ n = 0 := Or.inl h\nend Aurora.SelfTestE\n"
  then failures := failures.push e

  -- (f) green control: valid constructive def + witnessed predicate + genuine theorem
  let envF ← elabSnippet initEnv `Aurora.SelfTestF
    "namespace Aurora.SelfTestF\ndef OkPred (n : Nat) : Prop := n = 0\ndef addOne (n : Nat) : Nat := n + 1\ntheorem wit : OkPred 0 := rfl\ntheorem good (n : Nat) (h : OkPred n) : addOne n = 1 := by unfold OkPred at h; subst h; rfl\nend Aurora.SelfTestF\n"
  let statsF := auditEnvironment envF (checkModuleImports := false)
  if statsF.errors.isEmpty then
    IO.println s!"  [PASS-GREEN] (f) clean control ({statsF.userTheorems} theorems, {statsF.userTypeDefs} Type defs, 0 errors)"
  else
    let msg := s!"  [FAIL-GREEN] (f) clean control unexpectedly failed: {statsF.errors}"
    IO.eprintln msg
    failures := failures.push msg

  if failures.isEmpty then
    IO.println "=== ALL 5 RED-PROOF SELF-TESTS & GREEN CONTROL PASSED ==="
    return 0
  else
    IO.eprintln s!"aurora-lint --self-test FAILED ({failures.size} failure(s))"
    return 1

/-- Pre-check with `loadExts := false` that no audited library module imports `Lean` or installs
initializers before loading persistent environment extensions (`noncomputable`, `extern`, etc.). -/
def preCheckNoInitOrLeanImport (env : Environment) : Array String := Id.run do
  let fullEnv := env.setExporting false
  let mut errs : Array String := #[]
  for h : idx in [0:fullEnv.header.moduleNames.size] do
    let modName := fullEnv.header.moduleNames[idx]
    if isTargetModule modName then
      let data := fullEnv.header.moduleData[idx]!
      for imp in data.imports do
        if imp.module == `Lean || imp.module.getRoot == `Lean then
          errs := errs.push s!"forbidden Lean import: library module {modName} imports {imp.module}"
      for entry in Lean.regularInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden initializer {entry.1} in {modName}"
      for entry in Lean.builtinInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden builtin initializer {entry.1} in {modName}"
  return errs

unsafe def runWholeEnvAudit (extraModules : Array Name) : IO UInt32 := do
  let roots : Array Name := #[`Aurora, `Aul4] ++ extraModules
  let imports : Array Import := roots.map fun m => { module := m, importAll := true }
  -- Phase 1: static pre-check with `loadExts := false` (zero user code executed)
  let rawEnv ← importModules imports {} (loadExts := false)
  let preErrs := preCheckNoInitOrLeanImport rawEnv
  if !preErrs.isEmpty then
    for e in preErrs do IO.eprintln s!"aurora-lint ERROR: {e}"
    IO.eprintln s!"aurora-lint: FAIL ({preErrs.size} pre-check error(s))"
    return 1
  -- Phase 2: load persistent environment extensions (`noncomputable`, `extern`, `implemented_by`, `csimp`)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  let stats := auditEnvironment env (checkModuleImports := true)
  IO.println s!"aurora-lint: {stats.modules} modules, {stats.totalDecls} total declarations \
    ({stats.userTheorems} user theorems, {stats.userTypeDefs} user Type defs, {stats.recHelpers} recursion helpers); \
    allowed Prop axioms: {", ".intercalate (allowedAxioms.toList.map toString)}"
  for e in stats.errors do
    IO.eprintln s!"aurora-lint ERROR: {e}"
  if stats.errors.isEmpty then
    IO.println "aurora-lint: PASS (0 errors)"
    return 0
  else
    IO.eprintln s!"aurora-lint: FAIL ({stats.errors.size} error(s))"
    return 1

end Aurora.Lint

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let lakeLib : System.FilePath := ".lake" / "build" / "lib" / "lean"
  if ← lakeLib.pathExists then
    searchPathRef.modify (lakeLib :: ·)
  match args with
  | ["--self-test"] => Aurora.Lint.runSelfTest
  | _ =>
    let extra := args.toArray.map String.toName
    Aurora.Lint.runWholeEnvAudit extra
