module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.LintMain.Checks
import Lean.Idbg
import Lean.Util.SCC

/-!
# Checking paper citations against compiled declarations

The manifest supplies identity and expected kind. Only the imported environment
supplies the type, including the binder telescope, and the axiom dependencies.
The machine-readable type also records arguments omitted by ordinary Lean notation.
-/

public section
namespace Aurora.HolMeta.OleanPaperVerify
open Lean hiding Quote

structure Claim where
  moduleName : String
  kind : String
  fullName : String
  deriving Inhabited, BEq

structure Quote where
  claim : Claim
  signature : String
  axioms : List String
  /-- Compact JSON of the universe parameters and the kernel type, without syntax metadata. -/
  typeKey : String
  deriving Inhabited

private def heapCopyStr (s : String) : String :=
  String.ofList s.toList

private def kindOf : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "def"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"
  | .quotInfo _   => "quotient"

private def resolve (env : Environment) (claim : Claim) : IO ConstantInfo := do
  let name := claim.fullName.toName
  let some info := env.find? name
    | throw <| IO.userError s!"unknown constant {claim.fullName}"
  unless info.name.toString == claim.fullName do
    throw <| IO.userError s!"noncanonical constant name {claim.fullName}"
  let kind := kindOf info
  unless (info.isTheorem || info.isDefinition) && kind == claim.kind do
    throw <| IO.userError s!"kind mismatch for {name}: expected {claim.kind}, got {kind}"
  let some idx := env.getModuleIdxFor? name
    | throw <| IO.userError s!"missing defining module for {name}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual.toString == claim.moduleName do
    throw <| IO.userError s!"module mismatch for {name}: expected {claim.moduleName}, got {actual}"
  -- Lean can merge duplicate theorem names, keeping the first module index
  -- but taking the value from a later module. Check the cited artifact itself.
  let data := env.header.moduleData[idx.toNat]!
  unless data.constTrie?.bind (·.find? name) == some info do
    throw <| IO.userError s!"ambiguous declaration {name} in {actual}"
  return info

/-- One graph for all citations, including types, private proofs, opaque bodies,
constructors and recursor rules. Every vertex is reachable from a requested root,
so a single forbidden vertex invalidates the batch. Condense cycles first (e.g.
an inductive and its constructors), then propagate each component's mask once
in dependency order. A back edge cannot lose a bit at a second entry point. -/
private def buildAxiomMaskMap (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name Nat) := do
  let graph := Aurora.Lint.reachable env roots
  let components := Lean.SCC.scc roots.toList fun n => (graph.getD n #[]).toList
  let mut masks : Std.HashMap Name Nat := {}
  for component in components do
    let mut mask := 0
    for n in component do
      let some info := env.find? n
        | throw <| IO.userError s!"missing dependency {n}"
      if Aurora.Lint.forbiddenTrustHooks.contains n then
        throw <| IO.userError s!"forbidden dependency {n}"
      if info.isAxiom then
        let some i := Aurora.Lint.allowedAxioms.idxOf? n
          | throw <| IO.userError s!"forbidden dependency {n}"
        mask := mask ||| (1 <<< i)
      for dep in graph.getD n #[] do
        -- Internal edges contribute through the component's shared accumulator.
        mask := mask ||| masks.getD dep 0
    for n in component do
      masks := masks.insert n mask
  return masks

private def axiomNames (mask : Nat) : List String := Id.run do
  let mut names := #[]
  for h : i in [:Aurora.Lint.allowedAxioms.size] do
    if mask.testBit i then
      names := names.push (heapCopyStr Aurora.Lint.allowedAxioms[i].toString)
  return (names.qsort (· < ·)).toList

private def render (env : Environment) (claim : Claim) (info : ConstantInfo)
    (mask : Nat) : IO Quote := do
  if info.isUnsafe || info.isPartial then
    throw <| IO.userError s!"unsafe or partial definition {info.name}"
  let opts : Options := ({} : Options)
    |>.setBool `pp.fullNames true
    |>.setBool `pp.piBinderNames true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.letVarTypes true
    |>.setBool `pp.proofs true
    |>.setBool `pp.deepTerms true
    |>.set `pp.maxSteps (1000000 : Nat)
  let ctx : Core.Context := {
    fileName := "<aurora-paper-verify>", fileMap := default, options := opts
    maxRecDepth := 8192, maxHeartbeats := 0 }
  -- Call the printer directly so errors propagate instead of becoming placeholder text.
  let (fmt, _, _) ← (PrettyPrinter.ppExpr info.type).toIO ctx { env }
  let ty := fmt.pretty 88
  if ty.contains '⋯' then
    throw <| IO.userError s!"elided type for {info.name}"
  let signature := heapCopyStr s!"{kindOf info} {info.name} : {ty}"
  let typeKey := heapCopyStr (Json.mkObj [
    ("levelParams", .arr (info.levelParams.toArray.map Idbg.nameToJson)),
    ("type", Idbg.exprToJson info.type)]).compress
  return { claim, signature, axioms := axiomNames mask, typeKey }

@[noinline] private def checkClaims (env : Environment) (claims : Array Claim) :
    IO (Array Quote) := do
  let infos ← claims.mapM (resolve env)
  let masks ← buildAxiomMaskMap env (infos.map (·.name))
  let mut quotes := #[]
  for claim in claims, info in infos do
    let some mask := masks[info.name]?
      | throw <| IO.userError s!"incomplete dependency graph for {info.name}"
    quotes := quotes.push (← render env claim info mask)
  return quotes

/-- Load exactly the cited modules and their import closure, without executing
imported initializers. The only objects leaving the region are caller-owned
claims, heap-copied strings and containers allocated here. -/
unsafe def verify (claims : Array Claim) : IO (Array Quote) := do
  if claims.isEmpty then throw <| IO.userError "no citations"
  Lean.initSearchPath (← Lean.findSysroot) [".lake/build/lib/lean"]
  let mut seen : NameSet := {}
  let mut imports : Array Import := #[]
  for claim in claims do
    let m := claim.moduleName.toName
    if m.isAnonymous || m.toString != claim.moduleName ||
        claim.moduleName.contains '/' || claim.moduleName.contains '\\' then
      throw <| IO.userError s!"invalid module name {claim.moduleName}"
    unless seen.contains m do
      seen := seen.insert m
      imports := imports.push { module := m, importAll := true }
  Lean.withImportModules imports {} fun env => do
    try
      checkClaims (env.setExporting false) claims
    catch err =>
      throw <| IO.userError (heapCopyStr (toString err))

end Aurora.HolMeta.OleanPaperVerify
