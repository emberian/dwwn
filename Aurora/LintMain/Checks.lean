module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Lean

/-! # Declaration, witness and dependency checks used by aurora-lint -/
public section
open Lean

namespace Aurora.Lint

def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

def forbiddenTrustHooks : Array Name :=
  #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

def partialAllowlist : NameSet := {}
def externAllowlist : NameSet := {}
def implementedByAllowlist : NameSet := {}
/-- Pin the defining module, proof and both ends of each compiler rewrite. -/
def csimpAllowlist : List (Name × Name × Name × Name) :=
  [(`Aurora.Core.Polygraph.GuiraudSweep, `Aurora.Core.Polygraph.guiraudBiBoxesHeat_csimp,
    `Aurora.Core.Polygraph.guiraudBiBoxesHeat, `Aurora.Core.Polygraph.guiraudBiBoxesHeatFast),
   (`Aurora.Core.Polygraph.GuiraudResource, `Aurora.Core.Polygraph.scheduledHeat_csimp,
    `Aurora.Core.Polygraph.scheduledHeat, `Aurora.Core.Polygraph.scheduledHeatFast),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.BoundedXor.bvXor_csimp,
    `Aurora.Prelude.BoundedXor.bvXor, `BitVec.xor),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedAnd_csimp,
    `Aurora.Prelude.boundedAnd, `BitVec.and),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedXor64_csimp,
    `Aurora.Prelude.boundedXor64, `UInt64.xor),
   (`Aurora.Proof.MBP, `Aurora.Proof.MBP.evalMleFast_csimp,
    `Aurora.Proof.MBP.evalMleFast, `Aurora.Proof.MBP.evalMleFastArray),
   (`Aurora.Exec.SumcheckAndPcs, `Aurora.Exec.whirColumn_csimp,
    `Aurora.Exec.whirColumn, `Aurora.Exec.whirColumnFast),
   (`Aurora.Exec.SumcheckAndPcs, `Aurora.Exec.whirHorner_csimp,
    `Aurora.Exec.whirHorner, `Aurora.Exec.whirHornerFast),
   (`Aurora.Target.AgaveRun, `Aurora.Target.ChainPackage.runVault_csimp,
    `Aurora.Target.ChainPackage.runVault, `Aurora.Target.ChainPackage.runVaultFast),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Gruen.mle_csimp,
    `Aurora.Exec.Scaled.mle, `Aurora.Exec.Scaled.Gruen.sparseMle),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Sumcheck.runSCFolded_csimp,
    `Aurora.Exec.Scaled.Sumcheck.runSCFolded, `Aurora.Exec.Scaled.Sumcheck.runPrepared),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.transform_eq,
    `Aurora.Exec.FieldsSoA.Additive.transform, `Aurora.Exec.FieldsSoA.Additive.Linear.execute),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.eval_eq,
    `Aurora.Exec.FieldsSoA.Additive.eval, `Aurora.Exec.FieldsSoA.Additive.Linear.evalOwned),
   (`Aurora.Exec.AdditiveTaylor, `Aurora.Exec.FieldsSoA.Additive.taylor_eq_taylorList,
    `Aurora.Exec.FieldsSoA.Additive.taylor, `Aurora.Exec.FieldsSoA.Additive.taylorList),
   (`Aurora.Exec.WhirEncode, `Aurora.Exec.Scaled.Lch.cosetPlan_eq,
    `Aurora.Exec.Scaled.Lch.cosetPlan, `Aurora.Exec.Scaled.Lch.upperPlan),
   (`Aurora.Exec.Clmul4, `Aurora.Exec.clmul64Fast_csimp,
    `Aurora.Exec.clmul64Fast, `Aurora.Exec.clmul64Word),
   (`Aurora.Mounts.VerifiedElfMount.Elf64Slicer, `Aurora.Mounts.VerifiedElfMount.baGet_csimp,
    `Aurora.Mounts.VerifiedElfMount.baGet?, `Aurora.Mounts.VerifiedElfMount.baIndex)]

def isTargetRoot (r : Name) : Bool :=
  r == `Aurora || r == `Aul4

def isTargetModule (m : Name) : Bool :=
  (isTargetRoot m || isTargetRoot m.getRoot) && m != `Aurora.LintMain && m != `Aurora.LintMain.Checks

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

private def reverseDependencies (graph : Std.HashMap Name (Array Name)) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  for (name, deps) in graph do
    for dep in deps do
      users := users.insert dep ((users.getD dep #[]).push name)
  return users

/-- Constants reaching a disallowed axiom or forbidden compiler-trust hook. -/
def tainted (env : Environment) (graph : Std.HashMap Name (Array Name)) : NameSet := Id.run do
  let users := reverseDependencies graph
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
  -- Lean realizes reserved congruence lemmas on demand, sometimes for
  -- imported constants such as Eq.mpr. Use the compiler's own name predicate
  -- and require the parent to exist, as in Lean.Meta.CongrTheorems.
  let generatedCongr := match name with
    | .str parent suffix => Lean.Meta.isCongrReservedNameSuffix suffix && env.contains parent
    | _ => false
  if generatedCongr || Lean.isAuxRecursor env name || Lean.Meta.isMatcherCore env name ||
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

/-- Peel `∀` binders, retaining the domain in the context of preceding binders. -/
def telescope (e : Expr) (acc : Array (BinderInfo × Expr) := #[]) :
    Array (BinderInfo × Expr) × Expr :=
  match e with
  | .mdata _ b => telescope b acc
  | .forallE _ t b bi => telescope b (acc.push (bi, t))
  | core => (acc, core)

def headConst (e : Expr) : Option Name := e.getAppFn'.constName?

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

/-- Check all conjuncts, with no depth cutoff. -/
def hasTrueConjunct : Expr → Bool
  | .mdata _ e => hasTrueConjunct e
  | .app (.app f a) b =>
    f.consumeMData.isConstOf ``And && (hasTrueConjunct a || hasTrueConjunct b)
  | e => e.isConstOf ``True

def hasAndIntroTrueIntro : Expr → Bool
  | .mdata _ e => hasAndIntroTrueIntro e
  | .app (.app f a) b =>
    f.getAppFn'.isConstOf ``And.intro && (hasAndIntroTrueIntro a || hasAndIntroTrueIntro b)
  | e => e.isConstOf ``True.intro

/-- Check whether a premise type is trivially uninhabited (`False`, `Empty`, `PEmpty`,
`false = true`, or `true = false`). -/
def isTriviallyFalsePremise (ty : Expr) : Bool :=
  let core := Expr.consumeMData ty
  let hd := core.getAppFn
  if hd.isConstOf ``False || hd.isConstOf ``Empty || hd.isConstOf ``PEmpty then
    true
  else if hd.isConstOf ``Eq then
    let args := core.getAppArgs
    match args[1]?, args[2]? with
    | some lhs, some rhs =>
      let l := Expr.consumeMData lhs
      let r := Expr.consumeMData rhs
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

/-- Does the proof use the final argument of its explicit lambda telescope?
A certificate in Type can itself be refuted, just like a proposition. -/
private def usesFinalArgument : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match Expr.consumeMData e with
    | .lam _ _ body _ => if n == 0 then body.hasLooseBVar 0 else usesFinalArgument n body
    | _ => false

/-- Check whether a public theorem genuinely references at least one `Aurora.*`/`Aul4.*` constant:
either in `concl` directly, OR in a binder `i` whose de Bruijn index is actually referenced in a
later binder or `concl`, OR in a `Prop` hypothesis constraining an earlier variable `k < i` that
appears in `concl` (or in the negated hypothesis of a `P → False` theorem).
Blocks dummy unused `(_ : FIPGrade) : 256 - 205 < 128` anti-sticker bypasses. -/
def referencesOursMeaningfully (env : Environment) (isOurs : Name → Bool)
    (binders : Array (BinderInfo × Expr)) (concl : Expr) (proof : Option Expr) : Bool := Id.run do
  if concl.getUsedConstants.any isOurs then
    return true
  let n := binders.size
  let conclIsFalse := (Expr.consumeMData concl).getAppFn.isConstOf ``False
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
      -- For a negative certificate theorem require the project type itself
      -- as the final domain and verify that the proof consumes that binder.
      if conclIsFalse && i + 1 == n && (headConst bTy).any isOurs &&
          proof.any (usesFinalArgument n) then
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
  | 0, cur => Expr.consumeMData cur
  | fuel + 1, cur =>
    match Expr.consumeMData cur with
    | .lam _ _ body _ => stripOuterBinders fuel body
    | .letE _ _ val body _ => stripOuterBinders fuel (body.instantiate1 val)
    | core => core

/-- Collect `Aurora.*`/`Aul4.*` `Prop` predicate heads assumed in a premise, recursing through `And`. -/
def collectPremisePreds (env : Environment) (isOurs : Name → Bool)
    (e : Expr) : Nat → Array Name
  | 0 => #[]
  | fuel + 1 =>
    let core := Expr.consumeMData (telescope e).2
    match headConst core with
    | some ``And =>
      let args := core.getAppArgs
      (args[0]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[]) ++
      (args[1]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[])
    | some h =>
      if isOurs h && isPredicate env h then #[h] else #[]
    | none => #[]

/-- Keep the arguments of each conjunct in a closed fixture. Give every
existential a distinct rigid identity, including sibling existentials at
the same depth. Only conjunction and existential introduction are positive
evidence. Unfold abbreviations within the traversal budget. -/
private def establishes (env : Environment) (wanted : NameSet) (e : Expr)
    (path : Nat) : Nat → Array Expr
  | 0 => #[]
  | fuel + 1 =>
    let core := e.consumeMData
    match core with
    | .letE _ _ val body _ => establishes env wanted (body.instantiate1 val) path fuel
    | _ =>
      match headConst core with
      | some ``Exists =>
        match core.getAppArgs[1]? with
        | some arg =>
          let witness := mkFVar ⟨.num .anonymous path⟩
          establishes env wanted (arg.beta #[witness]) (2 * path) fuel
        | none => #[]
      | some ``And =>
        let args := core.getAppArgs
        (match args[0]? with
          | some a => establishes env wanted a (2 * path) fuel
          | none => #[]) ++
        (match args[1]? with
          | some b => establishes env wanted b (2 * path + 1) fuel
          | none => #[])
      | some h =>
        if wanted.contains h then #[core] else
          match env.find? h with
          | some (.defnInfo v) =>
            establishes env wanted (v.value.consumeMData.beta core.getAppArgs) path fuel
          | _ => #[]
      | none => #[]

/-- The direct premise check handles conjunctions in a single binder too. -/
private def directPredicates (wanted : NameSet) : Expr → List Expr
  | .mdata _ e => directPredicates wanted e
  | e@(.app (.app f a) b) =>
    if f.consumeMData.isConstOf ``And then directPredicates wanted a ++ directPredicates wanted b
    else if (headConst e).any wanted.contains then [e] else []
  | e => if (headConst e).any wanted.contains then [e] else []

/-- First-order syntactic matching. In particular a witness at `P 0` cannot
discharge `P 7`, and the two occurrences of `x` in `P x → Q x` must agree. -/
private def matchPattern (pat actual : Expr) (subst : Std.HashMap Nat Expr) :
    Option (Std.HashMap Nat Expr) :=
  let arg := actual.consumeMData
  match pat with
  | .mdata _ p => matchPattern p arg subst
  | .bvar i =>
    match subst[i]? with
    | none => some (subst.insert i arg)
    | some old => if old == arg then some subst else none
  | .app f x =>
    match arg with
    | .app g y => (matchPattern f g subst).bind (matchPattern x y)
    | _ => none
  | _ => if pat == arg then some subst else none

private def matchesJoint (facts : Array Expr) (subst : Std.HashMap Nat Expr) :
    List Expr → Bool
  | [] => true
  | p :: ps => facts.any fun f =>
    (matchPattern p f subst).any fun next => matchesJoint facts next ps

/-- Detect `Fact`-named wrapper classes used to smuggle arbitrary `Prop` assumptions via `[...]`. -/
def isFactHead (e : Expr) : Bool :=
  match headConst e with
  | some (.str _ "Fact") => true
  | _ => false

/-- `dragons-net` unwitnessed-premise check (`Audit.lean:263–294`), hardened against `And`-wrapped
premises, un-beta-reduced `defnInfo`s, and `[Fact ...]` / `[Wrap (BadPred ...)]` `instImplicit`
witness smuggling. -/
def unwitnessed (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) (strictTelescopes : Bool) : Array String := Id.run do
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
  -- Index by any mentioned head to avoid scanning all fixtures for each goal.
  let mut joint : Std.HashMap Name (Array (Array Expr)) := {}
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
      let facts := establishes env wanted concl 1 12
      let mut indexed : NameSet := {}
      for fact in facts do
        let some h := headConst fact | continue
        if name != h then witnessed := witnessed.insert h
        if strictTelescopes && binders.isEmpty && facts.size ≥ 2 && !indexed.contains h then
          indexed := indexed.insert h
          joint := joint.insert h ((joint.getD h #[]).push facts)
  let mut errors := #[]
  for (p, n) in premises do
    unless witnessed.contains p do
      errors := errors.push
        s!"premise without a witness: {privateToUserName p}, assumed by {n} theorem(s)"
  if strictTelescopes then
    for (name, info) in decls do
      unless info matches .thmInfo _ && !isAutoGeneratedDecl env name do continue
      let domains := (telescope info.type).1
      let mut goals : Array Expr := #[]
      for h : i in [0:domains.size] do
        -- Lift every domain into the context of the full telescope.
        let domain := domains[i].2.liftLooseBVars 0 (domains.size - i)
        goals := goals ++ (directPredicates wanted domain).toArray
      if goals.size < 2 then continue
      let heads := goals.filterMap headConst
      let some first := heads[0]? | continue
      unless (joint.getD first #[]).any (fun fs => matchesJoint fs {} goals.toList) do
        errors := errors.push
          s!"premises without a joint witness: {privateToUserName name} requires {heads.map privateToUserName}"
  return errors

/-- Reverse breadth-first search retains the next hop on a shortest dependency
path to Classical.choice. Type and body edges include private definitions and
the source of an opaque proposition. No axiom is inferred from a name match. -/
private def choicePaths (graph : Std.HashMap Name (Array Name)) : Std.HashMap Name Name := Id.run do
  let users := reverseDependencies graph
  let mut paths : Std.HashMap Name Name := {}
  let mut queue := #[``Classical.choice]
  let mut i := 0
  while h : i < queue.size do
    let dep := queue[i]
    for user in users.getD dep #[] do
      unless paths.contains user do
        paths := paths.insert user dep
        queue := queue.push user
    i := i + 1
  return paths

private def renderPath (paths : Std.HashMap Name Name) (root : Name) : String := Id.run do
  let mut path := #[root]
  let mut cur := root
  while let some dep := paths[cur]? do
    path := path.push dep
    cur := dep
  return String.intercalate " → " (path.toList.map (toString ∘ privateToUserName))

/-- Strict roots are the exported declarations in each requested module, or
the declarations of a requested namespace across the loaded modules. Following
an edge across a module or visibility boundary never ends a dependency path. -/
def auditChoice (env : Environment) (graph : Std.HashMap Name (Array Name))
    (roots : Array Name) (ns : Option Name) : Nat × Array String := Id.run do
  let paths := choicePaths graph
  let mut checked := 0
  let mut errors := #[]
  for (n, _) in graph do
    if isPrivateName n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    let wanted := match ns with
      | some name => isTargetModule m && name.isPrefixOf n
      | none => roots.contains m
    unless wanted do continue
    checked := checked + 1
    if paths.contains n then
      errors := errors.push s!"Classical.choice in {m}: {renderPath paths n}"
  if checked == 0 then
    errors := errors.push "no exported declarations matched the no-choice selection"
  return (checked, errors)

/-- Pin each executable by full name. The module selects the scope where
its absence must also be reported, even if implementation shards move. -/
def executableRoots : Array (Name × Name) :=
  #[ (`Aurora.Core.Syntax, `Aurora.Core.Syntax.evalSem),
     (`Aurora.Meta.StageAffine, `Aurora.Meta.Stage.stageToCoreTerm),
     (`Aurora.Core.JudgeSpec.ConvTape, `Aurora.Core.Judge.checkConvTape),
     (`Aurora.MicroKernel.AuroracMicro, `Aurora.MicroKernel.AuroracMicro.verifyAurmBundle),
     (`Aurora.Core.HypergraphStackEval, `Aurora.Core.HypergraphStackEval.evalBoxedSubNet) ]

/-- Includes erased proofs and types. A deleted, renamed or hidden root
must fail the audit, even if no other declaration references it. -/
def auditExecutables (env : Environment) (roots : Array Name) : Array String := Id.run do
  let paths := choicePaths (reachable env roots)
  let mut errors := #[]
  for n in roots do
    unless env.find? n matches some (.defnInfo _) do
      errors := errors.push s!"missing executable definition: {n}"
    if paths.contains n then
      errors := errors.push s!"Classical.choice in executable: {renderPath paths n}"
  return errors

def auditManifest (env : Environment) (wholeProject : Bool) : Array String := Id.run do
  let selected := executableRoots.filterMap fun (m, n) =>
    if wholeProject || env.header.moduleNames.contains m || env.contains n then some n else none
  return auditExecutables env selected

end Aurora.Lint
