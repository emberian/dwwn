module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean

/-!
# `Aurora.Gate.NoScar` — Compile-Time Constructivity, Anti-Vacuity, and Scar-Free Dependency Gates

Enforces the foundational trust-base discipline across the Lean 4.37+ monorepo:

1. **`#verify_constructive <decl...>`**:
   Verifies at elaboration time that every named declaration:
   - has transitive kernel axiom cone strictly contained in `{propext, Quot.sound}` —
     rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.ofReduceNat`,
     `Lean.trustCompiler`, and any user-declared `axiom`;
   - contains zero forbidden constants anywhere in its local transitive constant cone
     (scanning private module helpers via `setExporting false`);
   - when auditing a theorem in its owning module, passes anti-vacuity checks rejecting
     trivial `True` conclusions, uninhabited `False`/`Empty`/`PEmpty` premises, and
     vacuous `P → P` identity projection proofs.

2. **`#assert_no_symbol <forbiddenConst> in <decl...>`** (and alias **`#assert_no_scar`**):
   Scans the full transitive type-and-value constant cone of each target declaration and
   fails compilation if `<forbiddenConst>` is reachable anywhere in the dependency DAG.
-/

public section

attribute [-instance] BitVec.instLawfulEqOrd
attribute [-instance] Lean.Grind.instIsPreorderNat

namespace Aurora.Gate

instance (priority := 1100) instConstructiveLawfulBEqUInt64 : LawfulBEq UInt64 where
  eq_of_beq {a b} h := UInt64.eq_of_toBitVec_eq (eq_of_beq h)
  rfl {a} := by
    change (a.toBitVec == a.toBitVec) = true
    exact BEq.rfl

instance (priority := 1100) instConstructiveLawfulBEqUInt8 : LawfulBEq UInt8 where
  eq_of_beq {a b} h := UInt8.eq_of_toBitVec_eq (eq_of_beq h)
  rfl {a} := by
    change (a.toBitVec == a.toBitVec) = true
    exact BEq.rfl

/-- Canonical kernel axioms permitted in the constructive fragment (`propext` and `Quot.sound`). -/
@[expose] def allowedConstructiveAxiomNames : List String :=
  ["propext", "Quot.sound"]

/-- Forbidden axioms and compiler-trust hooks unconditionally rejected by `#verify_constructive`. -/
@[expose] def rejectedTrustAxiomNames : List String :=
  ["sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"]

end Aurora.Gate

end

public meta section

namespace Aurora.Gate.NoScar

open Lean Meta Elab Command

/-- Allowed kernel axioms in the strictly constructive fragment. -/
def allowedConstructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

/-- Forbidden constants anywhere in a declaration's transitive DAG. -/
def forbiddenConstants : List Name :=
  [``sorryAx, ``Classical.choice, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Strip outer metadata wrappers from an expression. -/
private def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e => e

/-- Check whether a proof term reduces syntactically to returning one of its outer lambda binders
verbatim (`fun x ... => x`), catching vacuous `P → P` placeholder theorems. -/
private def isDirectBinderProjection (e : Expr) : Bool :=
  let rec go (depth : Nat) : Expr → Bool
    | .mdata _ inner => go depth inner
    | .lam _ _ body _ => go (depth + 1) body
    | .bvar idx => depth > 0 && idx < depth
    | _ => false
  go 0 e

/-- Strip outer lambdas and `let` bindings (up to `fuel` steps) to inspect the head proof constructor. -/
private def stripOuterBinders : Nat → Expr → Expr
  | 0, cur => stripMData cur
  | fuel + 1, cur =>
    match stripMData cur with
    | .lam _ _ body _ => stripOuterBinders fuel body
    | .letE _ _ val body _ => stripOuterBinders fuel (body.instantiate1 val)
    | core => core

/-- Transitively scan the local module and kernel axiom DAG of `todo` without `partial` loops,
reporting the exact dependency edge when an imported or local constant touches a forbidden axiom. -/
private def auditConstructiveDag (env : Environment) :
    Nat → List (Name × List Name) → NameSet → CoreM Unit
  | 0, (_ :: _), _ => throwError "constructive audit exhausted traversal fuel (32768 nodes)"
  | _, [], _ => pure ()
  | fuel + 1, (n, trail) :: rest, seen => do
    if seen.contains n then
      auditConstructiveDag env fuel rest seen
    else
      if forbiddenConstants.contains n then
        let chain := " → ".intercalate ((trail.reverse ++ [n]).map (toString ∘ privateToUserName))
        throwError "constructive audit failed: forbidden constant `{n}` via `{chain}`"
      let seen' := seen.insert n
      let fullEnv := env.setExporting false
      let some ci := fullEnv.find? n
        | throwError "constructive audit failed: missing constant `{n}`"
      if (fullEnv.getModuleIdxFor? n).isSome then
        let axs ← Lean.collectAxioms n
        for ax in axs do
          unless allowedConstructiveAxioms.contains ax do
            let chain := " → ".intercalate ((trail.reverse ++ [n]).map (toString ∘ privateToUserName))
            throwError "constructive audit failed: `{privateToUserName n}` pulls `{ax}` via `{chain}`"
        auditConstructiveDag env fuel rest seen'
      else
        if let .axiomInfo _ := ci then
          unless allowedConstructiveAxioms.contains n do
            throwError "constructive audit failed: non-constructive or custom axiom `{n}`"
        let tyDeps := ci.type.getUsedConstants.toList
        let valDeps := match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants.toList
          | none => []
        let ctorDeps := match ci with
          | .inductInfo ind => ind.ctors
          | _ => []
        let trail' := n :: trail
        let nextItems := (tyDeps ++ valDeps ++ ctorDeps).map (·, trail')
        auditConstructiveDag env fuel (nextItems ++ rest) seen'

/-- Anti-vacuity audit for theorems elaborated in the current module. -/
private def auditTheoremAntiVacuity (id : Ident) (n : Name) (ci : ConstantInfo) :
    CommandElabM Unit := do
  let disp := privateToUserName n
  let some val := ci.value? (allowOpaque := true)
    | throwErrorAt id "anti-vacuity audit failed: missing proof body for `{disp}`"
  if isDirectBinderProjection val then
    throwErrorAt id "anti-vacuity audit failed: `{disp}` is a vacuous `P → P` hypothesis projection"
  if (stripOuterBinders 256 val).getAppFn.isConstOf ``True.intro then
    throwErrorAt id "anti-vacuity audit failed: `{disp}` proves trivial `True.intro`"
  liftTermElabM <| forallTelescope ci.type fun xs concl => do
    let conclWhnf ← whnf concl
    if conclWhnf.isConstOf ``True then
      throwErrorAt id "anti-vacuity audit failed: `{disp}` has trivial `True` conclusion"
    for x in xs do
      let ty ← whnf (← inferType x)
      if [``False, ``Empty, ``PEmpty].any ty.getAppFn.isConstOf then
        throwErrorAt id "anti-vacuity audit failed: `{disp}` has uninhabited premise `{ty}`"

/-- Audit a single declaration for strict constructivity and anti-vacuity. -/
def verifyConstructiveOne (id : Ident) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let disp := privateToUserName n
  let env ← getEnv
  let fullEnv := env.setExporting false
  let some ci := fullEnv.find? n
    | throwErrorAt id "constructive audit failed: unknown declaration `{disp}`"
  liftCoreM <| auditConstructiveDag env 32768 [(n, [])] {}
  let axs ← liftCoreM <| Lean.collectAxioms n
  for ax in axs do
    if ax == ``sorryAx then
      throwErrorAt id "constructive audit failed: `{disp}` depends on `sorryAx`"
    if ax == ``Classical.choice then
      throwErrorAt id "constructive audit failed: `{disp}` depends on `Classical.choice`"
    unless allowedConstructiveAxioms.contains ax do
      throwErrorAt id "constructive audit failed: `{disp}` depends on forbidden axiom `{ax}`"
  if (fullEnv.getModuleIdxFor? n).isNone then
    if ci matches .thmInfo _ then
      auditTheoremAntiVacuity id n ci

/-- Verify that every listed declaration is strictly constructive (`axioms ⊆ {propext, Quot.sound}`)
    and non-vacuous. -/
syntax (name := verifyConstructiveCmd) "#verify_constructive " ident+ : command
elab_rules : command
  | `(command| #verify_constructive $[$ids:ident]*) => do
    for id in ids do
      verifyConstructiveOne id

/-- Bounded BFS scan checking whether `forbidden` appears anywhere in the transitive constant cone. -/
private def dependsOnSymbolAux (env : Environment) (forbidden : Name) :
    Nat → List Name → NameSet → Except MessageData Bool
  | 0, _ :: _, _ => .error m!"symbol-cone scan exhausted traversal fuel (32768 nodes)"
  | _, [], _ => .ok false
  | fuel + 1, n :: rest, seen =>
    if n == forbidden then
      .ok true
    else if seen.contains n then
      dependsOnSymbolAux env forbidden fuel rest seen
    else
      let seen' := seen.insert n
      let nexts : List Name :=
        match env.find? n with
        | none => []
        | some ci =>
          let tyDeps := ci.type.getUsedConstants.toList
          let valDeps := match ci.value? (allowOpaque := true) with
            | some v => v.getUsedConstants.toList
            | none => []
          let ctorDeps := match ci with
            | .inductInfo ind => ind.ctors
            | _ => []
          tyDeps ++ valDeps ++ ctorDeps
      if nexts.contains forbidden then
        .ok true
      else
        dependsOnSymbolAux env forbidden fuel (rest ++ nexts) seen'

private def runAssertNoSymbol (forbId : Ident) (tgtIds : Array Ident) : CommandElabM Unit := do
  let forbidden ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo forbId
  let dispForb := privateToUserName forbidden
  let env := (← getEnv).setExporting false
  for tgtId in tgtIds do
    let tgt ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo tgtId
    let dispTgt := privateToUserName tgt
    match dependsOnSymbolAux env forbidden 32768 [tgt] {} with
    | .error msg => throwErrorAt tgtId msg
    | .ok true =>
      throwErrorAt tgtId
        "symbol audit failed: `{dispTgt}` transitively references forbidden symbol `{dispForb}`"
    | .ok false => pure ()

/-- Certify at elaboration time that none of `targets` transitively reference `forbidden`. -/
syntax (name := assertNoSymbolCmd) "#assert_no_symbol " ident " in " ident+ : command
elab_rules : command
  | `(command| #assert_no_symbol $forbId:ident in $[$tgtIds:ident]*) =>
    runAssertNoSymbol forbId tgtIds

/-- Alias of `#assert_no_symbol` certifying zero repair scars on a retired declaration. -/
syntax (name := assertNoScarCmd) "#assert_no_scar " ident " in " ident+ : command
elab_rules : command
  | `(command| #assert_no_scar $forbId:ident in $[$tgtIds:ident]*) =>
    runAssertNoSymbol forbId tgtIds

end Aurora.Gate.NoScar

end

section GateSelfTests

private def retiredHelper (n : Nat) : Nat := n + 1
private def scarredConsumer (n : Nat) : Nat := retiredHelper n + 2
private def cleanConsumer (n : Nat) : Nat := n + 3
private theorem vacuousIdentity (P : Prop) (h : P) : P := h

#verify_constructive cleanConsumer
#assert_no_symbol retiredHelper in cleanConsumer
#assert_no_scar retiredHelper in cleanConsumer

/-- error: constructive audit failed: `Classical.em` pulls `Classical.choice` via `Classical.em` -/
#guard_msgs in
#verify_constructive Classical.em

/-- error: anti-vacuity audit failed: `vacuousIdentity` is a vacuous `P → P` hypothesis projection -/
#guard_msgs in
#verify_constructive vacuousIdentity

/-- error: symbol audit failed: `scarredConsumer` transitively references forbidden symbol `retiredHelper` -/
#guard_msgs in
#assert_no_symbol retiredHelper in scarredConsumer

end GateSelfTests
