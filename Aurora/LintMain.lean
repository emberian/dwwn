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

Run `aurora-lint --modules M ...` to check the full import closure of selected library roots.
The default whole-project check also rejects orphan source files outside its import closure.
Run `aurora-lint --self-test` to execute the mandatory 8-case red-proof + green-control self-test suite.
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

private def isEqNumSuffix (s : String) : Bool :=
  match s.toList with
  | 'e' :: 'q' :: '_' :: rest => !rest.isEmpty && rest.all Char.isDigit
  | _ => false

/-- Check whether `name` is a Lean compiler/elaborator auto-generated helper declaration.
Note: user theorems starting with `eq_` (e.g. `eq_of_abtEq`) and typeclass instances
(`instDecidableEq*`, `instRepr*`, `instBEq*`, `instInhabited*`) are NOT exempted, ensuring
Gate 2 and Gate 3 always audit them. -/
def isAutoGeneratedDecl (env : Environment) (name : Name) : Bool :=
  if Lean.isAuxRecursor env name || Lean.Meta.isMatcherCore env name ||
      (Compiler.isUnsafeRecName? name).isSome || isCtorIdxImpl env name ||
      env.isProjectionFn name then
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
        s == "eq_def" || s == "eq_unfold" || isEqNumSuffix s || s.startsWith "_eq_"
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
verbatim (`fun x ... => x`) or wrapping it in a trivial projection/constructor (`x.1`, `x.2`,
`And.left`, `And.right`, `Prod.fst`, `Prod.snd`, `Or.inl`, `Or.inr`, `Eq.symm`). -/
def isDirectBinderProjection (e : Expr) : Bool :=
  let rec isBoundVar (depth : Nat) : Expr → Bool
    | .mdata _ inner => isBoundVar depth inner
    | .bvar idx => depth > 0 && idx < depth
    | _ => false
  let rec isTrivialWrapper (depth : Nat) : Expr → Bool
    | .mdata _ inner => isTrivialWrapper depth inner
    | .bvar idx => depth > 0 && idx < depth
    | .proj _ _ inner => isBoundVar depth inner
    | app@(.app _ _) =>
      let fn := app.getAppFn
      let args := app.getAppArgs
      if fn.isConstOf ``And.left || fn.isConstOf ``And.right ||
         fn.isConstOf ``Prod.fst || fn.isConstOf ``Prod.snd ||
         fn.isConstOf ``Or.inl || fn.isConstOf ``Or.inr ||
         fn.isConstOf ``Eq.symm then
        match args.back? with
        | some lastArg => isBoundVar depth lastArg
        | none => false
      else
        false
    | _ => false
  let rec go (depth : Nat) : Expr → Bool
    | .mdata _ inner => go depth inner
    | .lam _ _ body _ => go (depth + 1) body
    | body => isTrivialWrapper depth body
  go 0 e

/-- Check whether a conclusion is `True` or an `And`-conjunction containing a `True` conjunct. -/
partial def hasTrueConjunct (e : Expr) : Bool :=
  let core := stripMData e
  let fn := core.getAppFn
  if fn.isConstOf ``True then
    true
  else if fn.isConstOf ``And then
    let args := core.getAppArgs
    (args[0]?.map hasTrueConjunct |>.getD false) ||
    (args[1]?.map hasTrueConjunct |>.getD false)
  else
    false

/-- Check whether a proof body is `True.intro` or buries `True.intro` inside an `And.intro` tree. -/
partial def hasAndIntroTrueIntro (e : Expr) : Bool :=
  let core := stripMData e
  let fn := core.getAppFn
  if fn.isConstOf ``True.intro then
    true
  else if fn.isConstOf ``And.intro then
    let args := core.getAppArgs
    (args[2]?.map hasAndIntroTrueIntro |>.getD false) ||
    (args[3]?.map hasAndIntroTrueIntro |>.getD false)
  else
    false

/-- Check whether a premise type is trivially uninhabited (`False`, `Empty`, `PEmpty`,
`false = true`, or `true = false`). -/
def isTriviallyFalsePremise (ty : Expr) : Bool :=
  let core := stripMData ty
  let hd := core.getAppFn
  if hd.isConstOf ``False || hd.isConstOf ``Empty || hd.isConstOf ``PEmpty then
    true
  else if hd.isConstOf ``Eq then
    let args := core.getAppArgs
    match args[1]?, args[2]? with
    | some lhs, some rhs =>
      let l := stripMData lhs
      let r := stripMData rhs
      (l.isConstOf ``Bool.false && r.isConstOf ``Bool.true) ||
      (l.isConstOf ``Bool.true && r.isConstOf ``Bool.false)
    | _, _ => false
  else
    false

/-- A constant whose own type ends in `Prop`: something that can be assumed as a hypothesis. -/
def isPredicate (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some info => ((telescope info.type).2).isProp
  | none => false

/-- Check whether a public theorem genuinely references at least one `Aurora.*`/`Aul4.*` constant:
either in `concl` directly, OR in a binder `i` whose de Bruijn index is actually referenced in a
later binder or `concl`, OR in a `Prop` hypothesis constraining an earlier variable `k < i` that
appears in `concl` (or in the negated hypothesis of a `P → False` theorem).
Blocks dummy unused `(_ : FIPGrade) : 256 - 205 < 128` anti-sticker bypasses. -/
def referencesOursMeaningfully (env : Environment) (isOurs : Name → Bool)
    (binders : Array (BinderInfo × Expr)) (concl : Expr) : Bool := Id.run do
  if concl.getUsedConstants.any isOurs then
    return true
  let n := binders.size
  let conclIsFalse := (stripMData concl).getAppFn.isConstOf ``False
  for h : i in [0:n] do
    let (_, bTy) := binders[i]
    if bTy.getUsedConstants.any isOurs then
      if concl.hasLooseBVar (n - 1 - i) then
        return true
      let mut usedLater := false
      for h2 : j in [i + 1 : n] do
        if (binders[j].2).hasLooseBVar (j - 1 - i) then
          usedLater := true
      if usedLater then
        return true
      let isPropHyp := (headConst (telescope bTy).2).map (isPredicate env) |>.getD false
      if isPropHyp then
        if conclIsFalse && i + 1 == n then
          return true
        for k in [0:i] do
          if bTy.hasLooseBVar (i - 1 - k) && concl.hasLooseBVar (n - 1 - k) then
            return true
  return false

/-- Strip outer lambdas and `let` bindings (up to `fuel` steps). -/
def stripOuterBinders : Nat → Expr → Expr
  | 0, cur => stripMData cur
  | fuel + 1, cur =>
    match stripMData cur with
    | .lam _ _ body _ => stripOuterBinders fuel body
    | .letE _ _ val body _ => stripOuterBinders fuel (body.instantiate1 val)
    | core => core

/-- Collect `Aurora.*`/`Aul4.*` `Prop` predicate heads assumed in a premise, recursing through `And`. -/
partial def collectPremisePreds (env : Environment) (isOurs : Name → Bool)
    (e : Expr) : Nat → Array Name
  | 0 => #[]
  | fuel + 1 =>
    let core := stripMData (telescope e).2
    match headConst core with
    | some ``And =>
      let args := core.getAppArgs
      (args[0]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[]) ++
      (args[1]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[])
    | some h =>
      if isOurs h && isPredicate env h then #[h] else #[]
    | none => #[]

/-- Predicates established by a statement's conclusion, looking through `∃`, `∧`, and abbreviating `def`s
(using `v.value.beta args` so argument instantiation never leaves dangling `.bvar`s). -/
partial def establishes (env : Environment) (wanted : NameSet) (e : Expr) : Nat → Array Name
  | 0 => #[]
  | fuel + 1 =>
    -- Closed examples often name concrete inputs with outer let expressions.
    let core := stripOuterBinders 32 e
    match headConst core with
    | some ``Exists =>
      match core.getAppArgs[1]? with
      | some arg =>
        match stripMData arg with
        | .lam _ _ body _ => establishes env wanted body fuel
        | _ => #[]
      | none => #[]
    | some ``And =>
      let args := core.getAppArgs
      (match args[0]? with | some a => establishes env wanted a fuel | none => #[]) ++
      (match args[1]? with | some b => establishes env wanted b fuel | none => #[])
    | some h =>
      if wanted.contains h then #[h]
      else
        match env.find? h with
        | some (.defnInfo v) =>
          let args := core.getAppArgs
          let unfolded := (stripMData v.value).beta args
          let rec peel : Expr → Expr
            | .lam _ _ b _ => peel b
            | .mdata _ inner => peel inner
            | x => x
          establishes env wanted (peel unfolded) fuel
        | _ => #[h]
    | none => #[]

/-- Detect `Fact`-named wrapper classes used to smuggle arbitrary `Prop` assumptions via `[...]`. -/
def isFactHead (e : Expr) : Bool :=
  match headConst e with
  | some (.str _ "Fact") => true
  | _ => false

/-- `dragons-net` unwitnessed-premise check (`Audit.lean:263–294`), hardened against `And`-wrapped
premises, un-beta-reduced `defnInfo`s, and `[Fact ...]` / `[Wrap (BadPred ...)]` `instImplicit`
witness smuggling. -/
def unwitnessed (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) : Array (Name × Nat) := Id.run do
  let mut premises : Std.HashMap Name Nat := {}
  for (name, info) in decls do
    if info matches .thmInfo _ && !isAutoGeneratedDecl env name then
      let mut seen : NameSet := {}
      for (_, b) in (telescope info.type).1 do
        for h in collectPremisePreds env isOurs b 8 do
          if !seen.contains h then
            seen := seen.insert h
            premises := premises.insert h (premises.getD h 0 + 1)
  let wanted : NameSet := premises.fold (fun acc p _ => acc.insert p) {}
  let mut witnessed : NameSet := {}
  for (name, info) in decls do
    let (binders, concl) := telescope info.type
    let assumes := binders.any fun (bi, binder) =>
      let bCore := (telescope binder).2
      if bCore.isSort then
        false
      else if bi == .instImplicit then
        isFactHead bCore || binder.getUsedConstants.any wanted.contains
      else
        true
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
      if hasTrueConjunct concl then
        errors := errors.push s!"anti-vacuity: theorem {disp} has trivial True conclusion"
      for (_, ty) in binders do
        if isTriviallyFalsePremise ty then
          errors := errors.push s!"anti-vacuity: theorem {disp} has uninhabited premise"
      match info.value? (allowOpaque := true) with
      | none =>
        errors := errors.push s!"anti-vacuity: theorem {disp} missing proof body"
      | some val =>
        if isDirectBinderProjection val then
          errors := errors.push s!"anti-vacuity: theorem {disp} is a vacuous binder projection/wrapper"
        let strippedVal := stripOuterBinders 256 val
        if strippedVal.getAppFn.isConstOf ``True.intro ||
            ((stripMData concl).getAppFn.isConstOf ``And && hasAndIntroTrueIntro strippedVal) then
          errors := errors.push s!"anti-vacuity: theorem {disp} proves trivial True.intro"
      -- Anti-Goodhart Sticker Check: public theorems must reference >= 1 Aurora/Aul4 constant
      -- meaningfully (in concl or in a binder actually referenced by a later binder or concl)
      if !Lean.isPrivateName name then
        unless referencesOursMeaningfully fullEnv isOurs binders concl do
          errors := errors.push
            s!"anti-sticker: public theorem {disp} has no meaningful Aurora.*/Aul4.* reference"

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

/-- Mandatory 8-case red-proof + 1-case green-control self-test (`aurora-lint --self-test`). -/
unsafe def runSelfTest : IO UInt32 := do
  enableInitializersExecution
  let initEnv ← importModules #[{ module := `Init }] {} (loadExts := true)
  IO.println "=== aurora-lint --self-test (8 Red-Proof Negative Cases + 1 Green Control) ==="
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

  -- (g) And.intro-buried True.intro
  if let some e ← checkRed "(g) And.intro-buried True.intro" `Aurora.SelfTestG "True"
    "namespace Aurora.SelfTestG\ndef Tag : Prop := 1 = 1\ntheorem wit : Tag := rfl\ntheorem badAndTrue : Tag ∧ True := And.intro wit True.intro\nend Aurora.SelfTestG\n"
  then failures := failures.push e

  -- (h) [instImplicit] wrapper witness smuggling
  if let some e ← checkRed "(h) [instImplicit] wrapper witness smuggling" `Aurora.SelfTestH "premise without a witness"
    "namespace Aurora.SelfTestH\ndef BadPred (n : Nat) : Prop := n = n + 1\nclass Hold (P : Prop) : Prop where\n  proof : P\ntheorem smuggledWit [h : Hold (BadPred 0)] : BadPred 0 := h.proof\ntheorem badUse (n : Nat) (h : BadPred n) : n = n + 1 := h\nend Aurora.SelfTestH\n"
  then failures := failures.push e

  -- (i) unused dummy Aurora.* binder
  if let some e ← checkRed "(i) unused dummy Aurora.* binder (_ : MyTag)" `Aurora.SelfTestI "anti-sticker"
    "namespace Aurora.SelfTestI\ninductive MyTag where | mk\ntheorem badDummyBinder (_ : MyTag) : 256 - 205 < 128 := by decide\nend Aurora.SelfTestI\n"
  then failures := failures.push e

  -- (f) green control: valid constructive def + witnessed predicate + genuine theorem
  let envF ← elabSnippet initEnv `Aurora.SelfTestF
    "namespace Aurora.SelfTestF\ndef OkPred (n : Nat) : Prop := n = 0\ndef addOne (n : Nat) : Nat := n + 1\ntheorem wit : let n : Nat := 0; OkPred n := rfl\ntheorem good (n : Nat) (h : OkPred n) : addOne n = 1 := by unfold OkPred at h; subst h; rfl\nend Aurora.SelfTestF\n"
  let statsF := auditEnvironment envF (checkModuleImports := false)
  if statsF.errors.isEmpty then
    IO.println s!"  [PASS-GREEN] (f) clean control ({statsF.userTheorems} theorems, {statsF.userTypeDefs} Type defs, 0 errors)"
  else
    let msg := s!"  [FAIL-GREEN] (f) clean control unexpectedly failed: {statsF.errors}"
    IO.eprintln msg
    failures := failures.push msg

  if failures.isEmpty then
    IO.println "=== ALL 8 RED-PROOF SELF-TESTS & GREEN CONTROL PASSED ==="
    return 0
  else
    IO.eprintln s!"aurora-lint --self-test FAILED ({failures.size} failure(s))"
    return 1

/-- CLI executables and `Lean`-importing tactic modules excluded from on-disk library orphan checks. -/
def excludedCliAndTacticModules : Array Name :=
  #[`Aurora.LintMain, `Aurora.DocExtractMain, `Aurora.AuditMain,
    `Aurora.CompileMain, `Aurora.ProveMain, `Aurora.AuroracEmitMain,
    `Aurora.Testing.ChameleanGen, `Aurora.Tactic.SymWp,
    `Aurora.Surface.Elab, `Aurora.Surface.Examples]

/-- Recursively collect `.lean` library module names under `dir` prefixed by `modPrefix`. -/
partial def collectLeanModulesInDir (dir : System.FilePath) (modPrefix : Name) :
    IO (Array Name) := do
  if !(← dir.pathExists) then
    return #[]
  let mut out : Array Name := #[]
  let entries ← dir.readDir
  for entry in entries do
    let p := entry.path
    if ← p.isDir then
      let sub ← collectLeanModulesInDir p (.str modPrefix entry.fileName)
      out := out ++ sub
    else if entry.fileName.endsWith ".lean" then
      let stem := String.ofList (entry.fileName.toList.dropLast.dropLast.dropLast.dropLast.dropLast)
      let modName := Name.str modPrefix stem
      unless excludedCliAndTacticModules.contains modName do
        out := out.push modName
  return out

/-- Verify every `.lean` library file under `Aurora/` and `Aul4/` on disk is loaded in `env`. -/
def checkOnDiskOrphans (env : Environment) : IO (Array String) := do
  let loaded : NameSet := env.header.moduleNames.foldl (fun s m => s.insert m) {}
  let auroraMods ← collectLeanModulesInDir "Aurora" `Aurora
  let aul4Mods ← collectLeanModulesInDir "Aul4" `Aul4
  let allDisk := (auroraMods ++ aul4Mods).qsort Name.lt
  let mut errs : Array String := #[]
  for m in allDisk do
    unless loaded.contains m do
      errs := errs.push s!"unimported orphan library module: {m} (on disk but not in audited environment)"
  return errs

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

private unsafe def auditRoots (roots : Array Name) (wholeProject : Bool) : IO UInt32 := do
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
  let orphanErrs ← if wholeProject then checkOnDiskOrphans (env.setExporting false) else pure #[]
  let allErrors := (stats.errors ++ orphanErrs).qsort (· < ·)
  IO.println s!"aurora-lint: {stats.modules} modules, {stats.totalDecls} total declarations \
    ({stats.userTheorems} user theorems, {stats.userTypeDefs} user Type defs, {stats.recHelpers} recursion helpers); \
    allowed Prop axioms: {", ".intercalate (allowedAxioms.toList.map toString)}"
  for e in allErrors do
    IO.eprintln s!"aurora-lint ERROR: {e}"
  if allErrors.isEmpty then
    IO.println "aurora-lint: PASS (0 errors)"
    return 0
  else
    IO.eprintln s!"aurora-lint: FAIL ({allErrors.size} error(s))"
    return 1

unsafe def runWholeEnvAudit (extraModules : Array Name) : IO UInt32 :=
  auditRoots (#[`Aurora, `Aul4, `Aurora.Core.CostModel, `Aurora.Gate.NoScar] ++ extraModules) true

unsafe def runModuleAudit (modules : Array Name) : IO UInt32 := do
  if modules.isEmpty || !modules.all isTargetModule then
    IO.eprintln "Expected one or more Aurora or Aul4 library modules"
    return 2
  IO.println s!"aurora-lint: module closure only ({modules})"
  auditRoots modules false

end Aurora.Lint

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let lakeLib : System.FilePath := ".lake" / "build" / "lib" / "lean"
  if ← lakeLib.pathExists then
    searchPathRef.modify (lakeLib :: ·)
  match args with
  | ["--self-test"] => Aurora.Lint.runSelfTest
  | "--modules" :: mods => Aurora.Lint.runModuleAudit (mods.toArray.map String.toName)
  | _ =>
    let extra := args.toArray.map String.toName
    Aurora.Lint.runWholeEnvAudit extra
