module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Aurora.Surface.ProgramSyntax
public import Aurora.Lithium.ObligationCone
public meta import Aurora.Surface.TermElab
public meta import Aurora.Lithium.ObligationCone
public meta import Aurora.Lithium.C4Telescope

/-!
# `Aurora.Surface.Elab` — Live Lean 4 Custom Syntax & Elaborators (`aurora%`, `#aurora_module`, `#aurora_refine`)

Provides first-class Lean `v4.37.1` syntax categories and elaborators over the verified core
(`Aurora.Surface.Core` and `Aurora.Lithium.ObligationCone`):

`Aurora.Surface.ProgramSyntax` supplies `aurora%` and `aurora_cam%`.
This module also provides these commands.
**`#aurora_module`, `#aurora_refine`, `#aurora_patch_module`** (command elaborators):
   Parses stratified acyclic 3-layer `SpecDef` telescopes (`deps := [...]`, checked by `noDupSpecIdsB`
   & `wfSpecTeleB` with structural `computeSpecBodyDigest` digests) and `RefineOutline` telescopes
   with checked `impl` programs, `by auto_li` or typed open holes `by ?hole_name`. A patch
   transports validity through a spec override and retains blocked proofs with their dead supports.
-/

public section

namespace Aurora.Surface.Elab

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Umem
open Aurora.Lithium
open Aurora.Lithium.ObligationCone
open Aurora.Surface.Core

/-! ## 1. Custom Syntax Categories for `#aurora_module` & `#aurora_refine` -/

declare_syntax_cat aurora_pure (behavior := both)
syntax num : aurora_pure
syntax "var_at" "(" num ")" : aurora_pure
syntax "(" aurora_pure ")" : aurora_pure
syntax:70 aurora_pure:70 " * " aurora_pure:71 : aurora_pure
syntax:65 aurora_pure:65 " + " aurora_pure:66 : aurora_pure
syntax:65 aurora_pure:65 " - " aurora_pure:66 : aurora_pure

declare_syntax_cat aurora_li (behavior := both)
syntax "emp" : aurora_li
syntax "pure_eq " num num : aurora_li
syntax "pure_expr_eq" "(" aurora_pure "," aurora_pure ")" : aurora_li
syntax "owns_anchor " "[" num,* "]" num : aurora_li
syntax "owns_bank_anchor " num "[" num,* "]" num : aurora_li
syntax "holds_sensory " "[" num,* "]" num : aurora_li
syntax "owns_soon " "[" num,* "]" num num : aurora_li
syntax "owns_lease " "[" num,* "]" num num : aurora_li
syntax "owns_parked " "[" num,* "]" num num : aurora_li
syntax "owns_twist_page " "[" num,* "]" num : aurora_li
syntax "owns_reuse_credit " "[" num,* "]" num : aurora_li
syntax:65 aurora_li:65 " * " aurora_li:66 : aurora_li
syntax:60 aurora_li:60 " -* " aurora_li:61 : aurora_li
syntax "(" aurora_li ")" : aurora_li

declare_syntax_cat aurora_proof (behavior := both)
syntax "auto_li" : aurora_proof
syntax "auto_li " num : aurora_proof
syntax "?" ident : aurora_proof

declare_syntax_cat aurora_ref (behavior := both)
syntax ident : aurora_ref
syntax num : aurora_ref

declare_syntax_cat aurora_spec_opts (behavior := both)
syntax "[" &"id" " := " num "]" : aurora_spec_opts
syntax "[" &"deps" " := " "[" aurora_ref,* "]" "]" : aurora_spec_opts
syntax "[" &"id" " := " num "," &"deps" " := " "[" aurora_ref,* "]" "]" : aurora_spec_opts

declare_syntax_cat aurora_obligation (behavior := both)
syntax (&"impl" "{" aurora_term "}")?
  &" owns " aurora_li &" requires " aurora_li &" ensures " aurora_li
  &" refines " "[" aurora_ref,* "]" (&"impl" "{" aurora_term "}")?
  " by " aurora_proof : aurora_obligation

declare_syntax_cat aurora_mod_item (behavior := both)
syntax "spec " ident (aurora_spec_opts)? " := " aurora_li : aurora_mod_item
syntax "refine " ident ("[" &"id" " := " num "]")? aurora_obligation : aurora_mod_item

declare_syntax_cat aurora_override (behavior := both)
syntax &"override" " spec " ident (aurora_spec_opts)? " := " aurora_li : aurora_override

/-- A stratified graph of named specifications and its verified refinement telescope. -/
syntax (name := auroraModuleCmd) "#aurora_module " ident " {" sepBy(aurora_mod_item, ";") "}" : command

/-- A standalone refinement. Symbolic references are resolved against the selected module. -/
syntax (name := auroraRefineCmd) "#aurora_refine " ident ("[" &"id" " := " num "]")?
  (" in " term:max)? aurora_obligation : command

/-- Override specifications while retaining every proof outside the affected dependency cones. -/
syntax (name := auroraPatchCmd) "#aurora_patch_module " ident " as " ident
  " {" sepBy(aurora_override, ";") "}" : command

/-- Read the semantic Hoare theorem for a discharged row, including rows
transported through a patch. Neither a typed hole nor a blocked row suffices. -/
theorem validProgramRow {env : SpecEnv} {tele : ProofTelescope}
    (valid : ValidProofTelescope env tele) (o : RefineOutline) (mem : o ∈ tele)
    (body : SurfTerm) (impl : o.program = some body) (live : o.status.isDischarged = true) :
    ProgOutlineValid env o body := by
  cases hs : o.status with
  | discharged b f cone => exact (valid o mem b f cone hs).2.program impl
  | openHole | blocked => rw [hs] at live; cases live

meta section

open Lean Meta Elab Term Command

/-! ## 2. Layer 1–3 `#aurora_module` & `#aurora_refine` Parsers & Command Elaborators -/

private def parseNibPath (nums : Array (TSyntax `num)) : CoreM NibPath := do
  let mut acc : List Nib := []
  for nStx in nums do
    let v := nStx.getNat
    if h : v < 16 then
      acc := ⟨v, h⟩ :: acc
    else
      throwErrorAt nStx "nibble path component must be < 16, got {v}"
  pure acc.reverse

private def parsePure (input : TSyntax `aurora_pure) : CoreM PureExpr := do
  go (maxRecDepth.get (← getOptions)) input
where
  go : Nat → TSyntax `aurora_pure → CoreM PureExpr
    | 0, stx => throwErrorAt stx "Aurora assertion exceeds maxRecDepth"
    | fuel + 1, stx => do
        match stx with
        | `(aurora_pure| $n:num) => pure (.const (.ofNat n.getNat))
        | `(aurora_pure| var_at($n:num)) => pure (.var n.getNat)
        | `(aurora_pure| ($e)) => go fuel e
        | `(aurora_pure| $a + $b) => pure (.add (← go fuel a) (← go fuel b))
        | `(aurora_pure| $a - $b) => pure (.sub (← go fuel a) (← go fuel b))
        | `(aurora_pure| $a * $b) => pure (.mul (← go fuel a) (← go fuel b))
        | _ => throwErrorAt stx "invalid symbolic integer expression"

private def natLit (n : Nat) := Syntax.mkNumLit (toString n)

private def quotePure : PureExpr → CommandElabM (TSyntax `term)
  | .const (.ofNat n) => `(Aurora.Lithium.PureExpr.const (Int.ofNat $(natLit n)))
  | .const (.negSucc n) => `(Aurora.Lithium.PureExpr.const (Int.negSucc $(natLit n)))
  | .var n => `(Aurora.Lithium.PureExpr.var $(natLit n))
  | .add a b => do `(Aurora.Lithium.PureExpr.add $(← quotePure a) $(← quotePure b))
  | .sub a b => do `(Aurora.Lithium.PureExpr.sub $(← quotePure a) $(← quotePure b))
  | .mul a b => do `(Aurora.Lithium.PureExpr.mul $(← quotePure a) $(← quotePure b))

private def parseLiAssert (input : TSyntax `aurora_li) : CoreM LiAssertion := do
  go (maxRecDepth.get (← getOptions)) input
where
  go : Nat → TSyntax `aurora_li → CoreM LiAssertion
    | 0, stx => throwErrorAt stx "Aurora assertion exceeds maxRecDepth"
    | fuel + 1, stx => do
        match stx with
        | `(aurora_li| emp) => pure .emp
        | `(aurora_li| pure_eq $a:num $b:num) =>
          pure (.pureEq (← parseU64Lit a "pure_eq") (← parseU64Lit b "pure_eq"))
        | `(aurora_li| owns_anchor [$ns:num,*] $r:num) =>
          pure (.ownsAnchor (← parseNibPath ns.getElems) (← parseU64Lit r "owns_anchor"))
        | `(aurora_li| holds_sensory [$ns:num,*] $r:num) =>
          pure (.holdsSensory (← parseNibPath ns.getElems) (← parseU64Lit r "holds_sensory"))
        | `(aurora_li| owns_soon [$ns:num,*] $s:num $g:num) =>
          pure (.ownsSoonSlot (← parseNibPath ns.getElems) (← parseNatU64Bound s "owns_soon slot")
            (← parseNatU64Bound g "owns_soon generation"))
        | `(aurora_li| pure_expr_eq($a, $b)) =>
          pure (.pureRel (.eqExpr (← parsePure a) (← parsePure b)))
        | `(aurora_li| owns_bank_anchor $b:num [$ns:num,*] $r:num) =>
          pure (.ownsBankAnchor (← parseNatU64Bound b "anchor bank")
            (← parseNibPath ns.getElems) (← parseU64Lit r "anchor root"))
        | `(aurora_li| owns_lease [$ns:num,*] $id:num $gen:num) =>
          pure (.ownsLease (← parseNibPath ns.getElems) (← parseNatU64Bound id "lease index")
            (← parseNatU64Bound gen "lease generation"))
        | `(aurora_li| owns_parked [$ns:num,*] $id:num $gen:num) =>
          pure (.ownsParked (← parseNibPath ns.getElems) (← parseNatU64Bound id "parked slot")
            (← parseNatU64Bound gen "parked generation"))
        | `(aurora_li| owns_twist_page [$ns:num,*] $w:num) =>
          pure (.ownsTwistPage (← parseNibPath ns.getElems) (← parseNatU64Bound w "log words"))
        | `(aurora_li| owns_reuse_credit [$ns:num,*] $w:num) =>
          pure (.ownsReuseCredit (← parseNibPath ns.getElems) (← parseNatU64Bound w "word arity"))
        | `(aurora_li| $p * $q) =>
          pure (.sep (← go fuel p) (← go fuel q))
        | `(aurora_li| $p -* $q) =>
          pure (.wand (← go fuel p) (← go fuel q))
        | `(aurora_li| ($p)) => go fuel p
        | _ => throwErrorAt stx "invalid Aurora separation-logic assertion"

private inductive ParsedProofScript where
  | autoLi (budget : Nat)
  | hole   (holeName : String)

private def parseProofScript (stx : TSyntax `aurora_proof) : CoreM ParsedProofScript := do
  match stx with
  | `(aurora_proof| auto_li) => pure (.autoLi 32)
  | `(aurora_proof| auto_li $b:num) => pure (.autoLi b.getNat)
  | `(aurora_proof| ?$h:ident) => pure (.hole h.getId.toString)
  | _ => throwErrorAt stx "invalid Aurora proof script (expected `auto_li` or `?hole_name`)"

private def quoteNibPath (p : NibPath) : CommandElabM (TSyntax `term) := do
  let elems ← p.toArray.mapM fun nib => do
    let n := Syntax.mkNumLit (toString nib.val)
    `((⟨$n, by decide⟩ : Aurora.Core.Umem.Nib))
  `([$elems,*])

private def quoteU64Cmd (w : UInt64) : CommandElabM (TSyntax `term) :=
  let n := Syntax.mkNumLit (toString w.toNat)
  `((UInt64.ofNat $n))

private def quoteLiAssert : LiAssertion → CommandElabM (TSyntax `term)
  | .emp => `(Aurora.Lithium.LiAssertion.emp)
  | .pureEq a b => do
    `(Aurora.Lithium.LiAssertion.pureEq $(← quoteU64Cmd a) $(← quoteU64Cmd b))
  | .ownsAnchor p r => do
    `(Aurora.Lithium.LiAssertion.ownsAnchor $(← quoteNibPath p) $(← quoteU64Cmd r))
  | .holdsSensory p r => do
    `(Aurora.Lithium.LiAssertion.holdsSensory $(← quoteNibPath p) $(← quoteU64Cmd r))
  | .ownsSoonSlot p s g => do
    let sl := Syntax.mkNumLit (toString s)
    let gl := Syntax.mkNumLit (toString g)
    `(Aurora.Lithium.LiAssertion.ownsSoonSlot $(← quoteNibPath p) $sl $gl)
  | .pureRel (.eqExpr a b) => do
    `(Aurora.Lithium.LiAssertion.pureRel (.eqExpr $(← quotePure a) $(← quotePure b)))
  | .pureRel _ => throwError "use Lean syntax for a certificate payload"
  | .ownsBankAnchor b p r => do
    `(Aurora.Lithium.LiAssertion.ownsBankAnchor $(natLit b) $(← quoteNibPath p) $(← quoteU64Cmd r))
  | .ownsLease p i g => do
    `(Aurora.Lithium.LiAssertion.ownsLease $(← quoteNibPath p) $(natLit i) $(natLit g))
  | .ownsParked p i g => do
    `(Aurora.Lithium.LiAssertion.ownsParked $(← quoteNibPath p) $(natLit i) $(natLit g))
  | .ownsTwistPage p w => do
    `(Aurora.Lithium.LiAssertion.ownsTwistPage $(← quoteNibPath p) $(natLit w))
  | .ownsReuseCredit p w => do
    `(Aurora.Lithium.LiAssertion.ownsReuseCredit $(← quoteNibPath p) $(natLit w))
  | .sep p q => do
    `(Aurora.Lithium.LiAssertion.sep $(← quoteLiAssert p) $(← quoteLiAssert q))
  | .wand p q => do
    `(Aurora.Lithium.LiAssertion.wand $(← quoteLiAssert p) $(← quoteLiAssert q))

private def quoteNatList (ns : List Nat) : CommandElabM (TSyntax `term) := do
  let elems := ns.toArray.map fun n => Syntax.mkNumLit (toString n)
  `([$elems,*])

private def quoteSpecDef (sd : SpecDef) : CommandElabM (TSyntax `term) := do
  let idL := Syntax.mkNumLit (toString sd.id)
  let nameL := Syntax.mkStrLit sd.name
  let cQ ← quoteLiAssert sd.contract
  let depsQ ← quoteNatList sd.parentDeps
  `({ id := $idL
      name := $nameL
      contract := $cQ
      bodyDigest := Aurora.Lithium.ObligationCone.computeSpecBodyDigest $idL $cQ $depsQ
      parentDeps := $depsQ :
      Aurora.Lithium.ObligationCone.SpecDef })

-- Reify exactly the checked source, including any fresh names generated by
-- desugaring. Derivation keeps new surface constructors visible to the WP.
deriving instance Lean.ToExpr for FIPGrade
deriving instance Lean.ToExpr for SecrecyLabel
deriving instance Lean.ToExpr for CommitHolder
deriving instance Lean.ToExpr for StdRegime
deriving instance Lean.ToExpr for BvBinOp
deriving instance Lean.ToExpr for AlgBinOp
deriving instance Lean.ToExpr for SurfTy
deriving instance Lean.ToExpr for SurfExpr
deriving instance Lean.ToExpr for SurfTerm

private def quoteProgram (outName : Name) : Option SurfTerm → CommandElabM (TSyntax `term)
  | none => `(none)
  | some body => do
    let declName := (← getCurrNamespace) ++ outName ++ `implementation
    liftCoreM <| Lean.withExporting <| addAndCompile <| .defnDecl {
      name := declName, levelParams := [], type := mkConst ``SurfTerm,
      value := Lean.toExpr body, hints := .abbrev, safety := .safe }
    `(some $(mkCIdent declName))

-- Names and contracts survive imports. The live cache contains functions
-- (radix slots), so it is local to the compiling file. Cross-file patches use
-- the exported theorem directly, without evaluating the original VC again.
private structure RefinementModule where
  specs : Array SpecDef := #[]
  decls : Array Name := #[]
  localCache : Option ProofTelescope := none
  deriving Inhabited

private def rememberModule (s : NameMap RefinementModule) (e : Name × RefinementModule) :=
  s.insert e.1 e.2

private initialize moduleCache :
    SimplePersistentEnvExtension (Name × RefinementModule) (NameMap RefinementModule) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := mkStateFromImportedEntries rememberModule {}
    addEntryFn := rememberModule
    toArrayFn := fun entries => entries.toArray.map fun (n, m) => (n, { m with localCache := none }) }

-- Standalone rows can later join their module's telescope. Keep those IDs
-- distinct even when the module is imported or patched in another file.
private def advanceId (s : NameMap Nat) (e : Name × Nat) : NameMap Nat :=
  s.insert e.1 (max ((s.find? e.1).getD 1) e.2)

private initialize idSupply : SimplePersistentEnvExtension (Name × Nat) (NameMap Nat) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := mkStateFromImportedEntries advanceId {}
    addEntryFn := advanceId }

private def nextRowId (key : Name) : CommandElabM Nat := do
  return ((idSupply.getState (← getEnv)).find? key).getD 1

private def storeModule (envId : Ident) (info : RefinementModule) (nextId : Nat) : CommandElabM Unit := do
  let key ← resolveGlobalConstNoOverload envId
  modifyEnv fun env => idSupply.addEntry (moduleCache.addEntry env (key, info)) (key, nextId)

private def lookupModule? (envId : Ident) : CommandElabM (Option RefinementModule) := do
  let key ← resolveGlobalConstNoOverload envId
  return (moduleCache.getState (← getEnv)).find? key

private def resolveRefs (specs : Array SpecDef) (refs : Array (TSyntax `aurora_ref)) :
    CommandElabM (List Nat) := do
  let ids ← refs.mapM fun ref => do
    match ref with
    | `(aurora_ref| $n:num) => pure n.getNat
    | `(aurora_ref| $id:ident) =>
      let some d := specs.find? (·.name == id.getId.toString)
        | throwErrorAt id "unknown Aurora specification '{id}'"
      pure d.id
    | _ => throwErrorAt ref "expected a specification name or numeric ID"
  return ids.toList

private def parseSpec (specs : Array SpecDef) (id : Ident) (defaultId : Nat)
    (defaultDeps : List Nat) (opts : Option (TSyntax `aurora_spec_opts))
    (body : TSyntax `aurora_li) : CommandElabM SpecDef := do
  let (sid, deps) ← match opts with
    | none => pure (defaultId, defaultDeps)
    | some os =>
      match os with
      | `(aurora_spec_opts| [id := $n:num]) => pure (n.getNat, defaultDeps)
      | `(aurora_spec_opts| [deps := [$ds:aurora_ref,*]]) =>
        pure (defaultId, ← resolveRefs specs ds.getElems)
      | `(aurora_spec_opts| [id := $n:num, deps := [$ds:aurora_ref,*]]) =>
        pure (n.getNat, ← resolveRefs specs ds.getElems)
      | other => throwErrorAt other "invalid Aurora specification options"
  let contract ← liftCoreM <| parseLiAssert body
  return {
    id := sid, name := id.getId.toString, contract, parentDeps := deps,
    bodyDigest := computeSpecBodyDigest sid contract deps }

private def validateGraph (stx : Syntax) (specs : Array SpecDef) : CommandElabM Unit := do
  unless noDupSpecIdsB specs.toList do
    throwErrorAt stx "duplicate Aurora specification ID"
  unless wfSpecTeleB [] specs.toList do
    throwErrorAt stx "each specification dependency must precede its dependent specification"
  match c4Linearize specs.toList with
  | .error conflict => throwErrorAt stx "inconsistent inheritance order {repr conflict}"
  | .ok _ => pure ()

private structure ParsedRefineItem where
  stx : Syntax
  ident : Name
  outline : RefineOutline
  script : ParsedProofScript

private def parseObligation (specs : Array SpecDef) (name : Ident) (nodeId : Nat)
    (stx : TSyntax `aurora_obligation) : CommandElabM ParsedRefineItem := do
  let `(aurora_obligation| $[impl { $first:aurora_term }]?
         owns $ownsStx requires $reqStx ensures $ensStx refines [$refs:aurora_ref,*]
         $[impl { $last:aurora_term }]? by $proofStx) := stx | throwUnsupportedSyntax
  if first.isSome && last.isSome then throwErrorAt stx "duplicate implementation"
  let program ← (first.orElse fun _ => last).mapM fun body => do
    let t ← liftCoreM <| parseSurfTerm body
    match elabSurfTerm [] t with
    | .error msg => throwErrorAt body "Aurora implementation rejected: {msg}"
    | .ok _ => pure t
  let owns ← liftCoreM <| parseLiAssert ownsStx
  let requires ← liftCoreM <| parseLiAssert reqStx
  let ensures ← liftCoreM <| parseLiAssert ensStx
  let targetSpecIds ← resolveRefs specs refs.getElems
  let script ← liftCoreM <| parseProofScript proofStx
  let hole := match script with
    | .autoLi _ => "auto_li"
    | .hole hn => hn
  let outline : RefineOutline := {
    nodeId, name := name.getId.toString, owns, requires, ensures, program,
    targetSpecIds, specCount := specs.size, status := .openHole hole ensures }
  return { stx, ident := name.getId, outline, script }

private def checkedOutline (env : SpecEnv) (rf : ParsedRefineItem) : CommandElabM RefineOutline := do
  match rf.script with
  | .hole _ => pure rf.outline
  | .autoLi budget =>
    let result := dischargeOutline env budget rf.outline
    unless result.status.isDischarged do
      let (_, cone) := (checkOutlineProj budget rf.outline).evalWithLog env
      throwErrorAt rf.stx "`auto_li` failed to discharge outline `{rf.outline.name}` (budget := {budget}, accessed cone := {cone})"
    pure result

private def quoteRawOutline (outName : Name) (o : RefineOutline) (holeName : String) :
    CommandElabM (TSyntax `term) := do
  let progQ ← quoteProgram outName o.program
  let idL := Syntax.mkNumLit (toString o.nodeId)
  let nameL := Syntax.mkStrLit o.name
  let ownsQ ← quoteLiAssert o.owns
  let reqQ ← quoteLiAssert o.requires
  let ensQ ← quoteLiAssert o.ensures
  let tidsQ ← quoteNatList o.targetSpecIds
  let holeL := Syntax.mkStrLit holeName
  `({ nodeId := $idL
      name := $nameL
      owns := $ownsQ
      requires := $reqQ
      ensures := $ensQ
      targetSpecIds := $tidsQ
      program := $progQ
      specCount := $(natLit o.specCount)
      status := Aurora.Lithium.ObligationCone.ObligationStatus.openHole $holeL $ensQ :
      Aurora.Lithium.ObligationCone.RefineOutline })

/-- Emit the same declarations and singleton validity proof for module and standalone items. -/
private def emitOutline (outName : Name) (env : TSyntax `term) (rf : ParsedRefineItem) :
    CommandElabM (TSyntax `term) := do
  let outId := mkIdent outName
  let rawId := mkIdent (outName ++ `raw)
  let hn := match rf.script with
    | .autoLi _ => "auto_li"
    | .hole h => h
  let rawQ ← quoteRawOutline outName rf.outline hn
  elabCommand (← `(command|
    @[expose] def $rawId : Aurora.Lithium.ObligationCone.RefineOutline := $rawQ))
  let proof ← match rf.script with
    | .hole _ => do
      elabCommand (← `(command|
        @[expose] def $outId : Aurora.Lithium.ObligationCone.RefineOutline := $rawId))
      `(Aurora.Lithium.ObligationCone.validProofTelescope_open $env $outId rfl)
    | .autoLi b => do
      let budget := natLit b
      elabCommand (← `(command|
        @[expose] def $outId : Aurora.Lithium.ObligationCone.RefineOutline :=
          Aurora.Lithium.ObligationCone.dischargeOutline $env $budget $rawId))
      let ok := mkIdent (outName ++ `discharged_ok)
      elabCommand (← `(command|
        theorem $ok : ($outId).status.isDischarged = true := by decide +kernel))
      `(Aurora.Lithium.ObligationCone.dischargeOutline_valid $env $budget $rawId)
  let valid := mkIdent (outName ++ `valid)
  elabCommand (← `(command| theorem $valid :
    Aurora.Lithium.ObligationCone.ValidProofTelescope $env [$outId] := $proof))
  if let .autoLi b := rf.script then
    if rf.outline.program.isSome then
      let budget := natLit b
      let body := mkIdent (outName ++ `implementation)
      let ok := mkIdent (outName ++ `discharged_ok)
      let hoare := mkIdent (outName ++ `hoare)
      elabCommand (← `(command| theorem $hoare :
        Aurora.Lithium.ObligationCone.ProgOutlineValid $env $outId $body :=
          Aurora.Surface.Elab.validProgramRow $valid $outId (.head _) $body
            (Aurora.Lithium.ObligationCone.dischargeOutline_program $env $budget $rawId) $ok))
  return valid

@[command_elab auroraModuleCmd]
public def elabAuroraModule : CommandElab := fun stx => do
  let `(command| #aurora_module $modIdent:ident { $items:aurora_mod_item;* }) := stx
    | throwUnsupportedSyntax
  let modName := modIdent.getId
  let mut specs : Array SpecDef := #[]
  let mut rows : Array (Ident × Nat × TSyntax `aurora_obligation) := #[]
  let mut nextId := 1
  for item in items.getElems do
    match item with
    | `(aurora_mod_item| spec $s:ident $[$opts:aurora_spec_opts]? := $body) =>
      if specs.any (·.name == s.getId.toString) then throwErrorAt s "duplicate specification '{s}'"
      let specDef ← parseSpec specs s nextId [] opts body
      specs := specs.push specDef
      nextId := max nextId (specDef.id + 1)
    | `(aurora_mod_item| refine $r:ident $[[id := $n:num]]? $ob:aurora_obligation) =>
      let id := (n.map TSyntax.getNat).getD nextId
      if rows.any (·.2.1 == id) then throwErrorAt r "duplicate refinement ID {id}"
      rows := rows.push (r, id, ob)
      nextId := max nextId (id + 1)
    | _ => throwErrorAt item "invalid Aurora module item"
  validateGraph stx specs
  let parsed ← rows.mapM fun (name, n, ob) => parseObligation specs name n ob
  let checked ← parsed.mapM (checkedOutline (SpecEnv.ofList specs.toList))
  let specDefsId := mkIdent (modName ++ `specDefs)
  let env := mkIdent (modName ++ `specEnv)
  let specTerms ← specs.mapM quoteSpecDef
  elabCommand (← `(command|
    @[expose] def $specDefsId : List Aurora.Lithium.ObligationCone.SpecDef := [$specTerms,*]))
  elabCommand (← `(command|
    @[expose] def $env := Aurora.Lithium.ObligationCone.SpecEnv.ofList $specDefsId))
  let proofs ← parsed.mapM fun rf => emitOutline (modName ++ rf.ident) env rf
  let outIds : Array (TSyntax `term) := parsed.map fun rf => mkIdent (modName ++ rf.ident)
  let tele := mkIdent (modName ++ `outlines)
  elabCommand (← `(command|
    @[expose] def $tele : Aurora.Lithium.ObligationCone.ProofTelescope := [$outIds,*]))
  let mut pf ← `(Aurora.Lithium.ObligationCone.validProofTelescope_nil $env)
  for pr in proofs.reverse do
    pf ← `(Aurora.Lithium.ObligationCone.validProofTelescope_cons $pr $pf)
  let valid := mkIdent (modName ++ `valid)
  elabCommand (← `(command|
    theorem $valid : Aurora.Lithium.ObligationCone.ValidProofTelescope $env $tele := $pf))
  storeModule env { specs, decls := parsed.map (·.ident), localCache := some checked.toList } nextId

@[command_elab auroraRefineCmd]
public def elabAuroraRefine : CommandElab := fun stx => do
  let `(command| #aurora_refine $r:ident $[[id := $n:num]]? $[in $envStx]?
                 $ob:aurora_obligation) := stx | throwUnsupportedSyntax
  let env ← match envStx with
    | some e => pure e
    | none => `(Aurora.Lithium.ObligationCone.SpecEnv.empty)
  let key ← if env.raw.isIdent then resolveGlobalConstNoOverload env.raw else pure Name.anonymous
  let modules := moduleCache.getState (← getEnv)
  let info := if envStx.isNone then some ({} : RefinementModule) else modules.find? key
  let specs := (info.getD {}).specs
  let nextId ← nextRowId key
  let rf ← parseObligation specs r ((n.map TSyntax.getNat).getD nextId) ob
  if info.isSome then
    discard <| checkedOutline (SpecEnv.ofList specs.toList) rf
  discard <| emitOutline r.getId env rf
  modifyEnv fun e => idSupply.addEntry e (key, rf.outline.nodeId + 1)

@[command_elab auroraPatchCmd]
public def elabAuroraPatch : CommandElab := fun stx => do
  let `(command| #aurora_patch_module $base:ident as $dest:ident { $items:aurora_override;* }) := stx
    | throwUnsupportedSyntax
  let oldEnv := mkIdent (base.getId ++ `specEnv)
  let some source ← lookupModule? oldEnv
    | throwErrorAt base "expected a module declared by #aurora_module or #aurora_patch_module"
  let mut overrides : Array SpecDef := #[]
  for item in items.getElems do
    let `(aurora_override| override spec $s:ident $[$opts:aurora_spec_opts]? := $body) := item
      | throwUnsupportedSyntax
    let some d := source.specs.find? (·.name == s.getId.toString)
      | throwErrorAt s "unknown specification '{s}' in module '{base}'"
    let updated ← parseSpec source.specs s d.id d.parentDeps opts body
    if updated.id != d.id then throwErrorAt s "an override must preserve the ID of '{s}'"
    if overrides.any (·.id == d.id) then throwErrorAt s "duplicate override for '{s}'"
    overrides := overrides.push updated

  let mixin : SpecMixinLayer := { overrides := overrides.toList }
  let before := SpecEnv.ofList source.specs.toList
  let after := applySpecMixinLayer before mixin
  let changed := changedSpecIdsByDigest before after mixin.allModifiedIds
  let specs := source.specs.map fun d => (after d.id).getD d
  validateGraph stx specs
  let localCache := source.localCache.map (reopenAffectedObligations changed)
  if let some rows := localCache then
    for row in rows do
      if row.status.isBlocked then
        trace[Elab.command] "{dest}.{row.name} blocked on {row.status.deadSupports}"
  let layer := mkIdent (dest.getId ++ `layer)
  let env := mkIdent (dest.getId ++ `specEnv)
  let ids := mkIdent (dest.getId ++ `changedIds)
  let defs := mkIdent (dest.getId ++ `specDefs)
  let oldDefs := mkIdent (base.getId ++ `specDefs)
  let tele := mkIdent (dest.getId ++ `outlines)
  let oldTele := mkIdent (base.getId ++ `outlines)
  let valid := mkIdent (dest.getId ++ `valid)
  let oldValid := mkIdent (base.getId ++ `valid)
  let terms ← overrides.mapM quoteSpecDef
  elabCommand (← `(command|
    @[expose] def $layer : Aurora.Lithium.ObligationCone.SpecMixinLayer :=
      { overrides := [$terms,*] }))
  elabCommand (← `(command|
    @[expose] def $env := Aurora.Lithium.ObligationCone.applySpecMixinLayer $oldEnv $layer))
  elabCommand (← `(command|
    @[expose] def $defs := ($oldDefs).map fun d => ($env d.id).getD d))
  elabCommand (← `(command|
    @[expose] def $ids :=
      Aurora.Lithium.ObligationCone.changedSpecIdsByDigest $oldEnv $env ($layer).allModifiedIds))
  elabCommand (← `(command|
    @[expose] def $tele := Aurora.Lithium.ObligationCone.reopenAffectedObligations $ids $oldTele))
  elabCommand (← `(command|
    theorem $valid : Aurora.Lithium.ObligationCone.ValidProofTelescope $env $tele :=
      Aurora.Lithium.ObligationCone.reopenByDigest_valid $oldEnv $layer $oldTele $oldValid))
  for decl in source.decls do
    let prev := mkIdent (base.getId ++ decl)
    let next := mkIdent (dest.getId ++ decl)
    elabCommand (← `(command|
      @[expose] def $next := Aurora.Lithium.ObligationCone.reopenOutline $ids $prev))
  storeModule env { specs, decls := source.decls, localCache }
    (← nextRowId (← resolveGlobalConstNoOverload oldEnv))

end

end Aurora.Surface.Elab

end
