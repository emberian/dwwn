module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Aurora.Surface.Core
public import Aurora.Lithium.ObligationCone
public meta import Aurora.Surface.Core
public meta import Aurora.Lithium.ObligationCone

/-!
# `Aurora.Surface.Elab` — Live Lean 4 Custom Syntax & Elaborators (`aurora%`, `#aurora_module`, `#aurora_refine`)

Provides first-class Lean `v4.37.1` syntax categories and elaborators over the verified core
(`Aurora.Surface.Core` and `Aurora.Lithium.ObligationCone`):

1. **`aurora% { ... }` and open-scope `aurora% (x : pub word64, k : hid gf64) { ... }`** (term elaborators):
   Parses human-readable named-variable Polarized Adjoint syntax (`let_phi`, `need`, `commit[local]`,
   `if_mux`, `cap_load` / `cap_store` / `cap_check`, `park_cut` / `fill_cut`, `consume_uniq`,
   `read_cell`, `word64` & `gf64`/`gf192`/`fp61` arithmetic), runs `Aurora.Surface.Core.elabSurfTerm`
   at elaboration time (reporting precise `throwErrorAt` diagnostics on unbound variables, linear/unique
   misuse, `.zero`/`.bot` binding, `tyAllowsGrade` violations, or `@Hid → @Pub` secrecy leaks), and
   elaborates directly to a real kernel-typed
   `Aurora.Core.Syntax.Term Aurora.Core.Syntax.stdAlgSig (phiCtxOf φCtx) [] 0 0 ty.toCore sec`.
2. **`aurora_cam% { ... }` and `aurora_cam% (...) { ... }`** (term elaborators):
   Lowers surface syntax into `Aurora.Surface.Core.CamLoweringResult` (`ABT` + `CamSummary64` +
   packed 64-bit hardware header word) with FNV-1a symbol hashing and regime-faithful finite-field ops.
3. **`#aurora_module` & `#aurora_refine`** (command elaborators):
   Parses stratified acyclic 3-layer `SpecDef` telescopes (`deps := [...]`, checked by `noDupSpecIdsB`
   & `wfSpecTeleB` with structural `computeSpecBodyDigest` digests) and `RefineOutline` telescopes
   with `by auto_li` automatic `evalLi` discharge checks and typed open holes `by ?hole_name`.
-/

public section

namespace Aurora.Surface.Elab

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Umem
open Aurora.Lithium
open Aurora.Lithium.ObligationCone
open Aurora.Surface.Core

/-! ## 1. Custom Syntax Categories for `aurora% { ... }` -/

declare_syntax_cat aurora_ty (behavior := both)
syntax "unit" : aurora_ty
syntax "bool" : aurora_ty
syntax "word64" : aurora_ty
syntax "addr" : aurora_ty
syntax "cap" : aurora_ty
syntax "gf64" : aurora_ty
syntax "gf192" : aurora_ty
syntax "fp61" : aurora_ty
syntax "prod" "(" aurora_ty "," aurora_ty ")" : aurora_ty
syntax "cell" "(" aurora_ty ")" : aurora_ty
syntax "co_cut" "(" aurora_ty "," aurora_ty ")" : aurora_ty

declare_syntax_cat aurora_grade (behavior := both)
syntax "zero" : aurora_grade
syntax "uniq" : aurora_grade
syntax "lin" : aurora_grade
syntax "lin_exact" : aurora_grade
syntax "omega" : aurora_grade
syntax "bot" : aurora_grade

declare_syntax_cat aurora_sec (behavior := both)
syntax "pub" : aurora_sec
syntax "hid" : aurora_sec

declare_syntax_cat aurora_holder (behavior := both)
syntax "local" : aurora_holder
syntax "blinded" : aurora_holder
syntax "da" : aurora_holder

declare_syntax_cat aurora_param (behavior := both)
syntax ident " : " aurora_sec aurora_ty : aurora_param

declare_syntax_cat aurora_expr (behavior := both)
syntax "(" ")" : aurora_expr
syntax num noWs "#" noWs num : aurora_expr
syntax "addr" "(" num ")" : aurora_expr
syntax "cap" "(" num "," num "," num ")" : aurora_expr
syntax "gf64" "(" num ")" : aurora_expr
syntax "gf192" "(" num "," num "," num ")" : aurora_expr
syntax "fp61" "(" num ")" : aurora_expr
syntax "read_cell " ident : aurora_expr
syntax "consume_uniq " ident : aurora_expr
syntax "pair" "(" aurora_expr "," aurora_expr ")" : aurora_expr
syntax "scale" "(" num "," aurora_expr ")" : aurora_expr
syntax (priority := low) ident : aurora_expr
syntax "(" aurora_expr ")" : aurora_expr
syntax:70 aurora_expr:70 " *64 " aurora_expr:71 : aurora_expr
syntax:70 aurora_expr:70 " *r " aurora_expr:71 : aurora_expr
syntax:65 aurora_expr:65 " +64 " aurora_expr:66 : aurora_expr
syntax:65 aurora_expr:65 " -64 " aurora_expr:66 : aurora_expr
syntax:65 aurora_expr:65 " +r " aurora_expr:66 : aurora_expr
syntax:65 aurora_expr:65 " -r " aurora_expr:66 : aurora_expr
syntax:60 aurora_expr:60 " ^64 " aurora_expr:61 : aurora_expr
syntax:60 aurora_expr:60 " &64 " aurora_expr:61 : aurora_expr
syntax:50 aurora_expr:50 " <64 " aurora_expr:51 : aurora_expr

declare_syntax_cat aurora_term (behavior := both)
syntax "ret " aurora_expr : aurora_term
syntax "let_phi " ident " : " aurora_ty " := " aurora_term "; " aurora_term : aurora_term
syntax "need " ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "commit" "[" aurora_holder "]" ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "commit" "[" aurora_holder "," num "]" ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "if_mux " aurora_expr " then " "{" aurora_term "}" " else " "{" aurora_term "}" : aurora_term
syntax "cap_load" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num ")" " => " ident " : " aurora_grade "; " aurora_term : aurora_term
syntax "cap_store" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," aurora_expr "," num ")" "; " aurora_term : aurora_term
syntax "cap_check" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num "," &"write " aurora_expr ")" "; " aurora_term : aurora_term
syntax "cap_check" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num "," &"read" ")" " => " ident " : " aurora_grade "; " aurora_term : aurora_term
syntax "park_cut" "[" num "," num "," num "]" "(" aurora_ty "," aurora_expr ")" : aurora_term
syntax "fill_cut" "(" aurora_expr "," aurora_expr ")" " => " "(" ident " : " aurora_grade "," ident " : " aurora_grade ")" "; " aurora_term : aurora_term

/-- Elaborate closed named-variable Polarized Adjoint surface syntax into a real kernel-typed
`Aurora.Core.Syntax.Term Aurora.Core.Syntax.stdAlgSig [] [] 0 0 ty.toCore sec`. -/
syntax (name := auroraTermSyntax) "aurora%" "{" aurora_term "}" : term

/-- Elaborate open-`Φ` named-variable Polarized Adjoint surface syntax into a real kernel-typed
`Aurora.Core.Syntax.Term Aurora.Core.Syntax.stdAlgSig (phiCtxOf params) [] 0 0 ty.toCore sec`. -/
syntax (name := auroraOpenTermSyntax) "aurora%" "(" aurora_param,* ")" "{" aurora_term "}" : term

/-- Lower closed surface syntax into `Aurora.Surface.Core.CamLoweringResult`. -/
syntax (name := auroraCamSyntax) "aurora_cam%" "{" aurora_term "}" : term

/-- Lower open-`Φ` surface syntax into `Aurora.Surface.Core.CamLoweringResult`. -/
syntax (name := auroraOpenCamSyntax) "aurora_cam%" "(" aurora_param,* ")" "{" aurora_term "}" : term

/-! ## 2. Custom Syntax Categories for `#aurora_module` & `#aurora_refine` -/

declare_syntax_cat aurora_li (behavior := both)
syntax "emp" : aurora_li
syntax "pure_eq " num num : aurora_li
syntax "owns_anchor " "[" num,* "]" num : aurora_li
syntax "holds_sensory " "[" num,* "]" num : aurora_li
syntax "owns_soon " "[" num,* "]" num num : aurora_li
syntax:65 aurora_li:65 " * " aurora_li:66 : aurora_li
syntax:60 aurora_li:60 " -* " aurora_li:61 : aurora_li
syntax "(" aurora_li ")" : aurora_li

declare_syntax_cat aurora_proof (behavior := both)
syntax "auto_li" : aurora_proof
syntax "auto_li " num : aurora_proof
syntax "?" ident : aurora_proof

declare_syntax_cat aurora_mod_item (behavior := both)
syntax "spec " ident " [" &"id" " := " num "]" " := " aurora_li : aurora_mod_item
syntax "spec " ident " [" &"id" " := " num "," &" deps" " := " "[" num,* "]" "]" " := " aurora_li : aurora_mod_item
syntax "refine " ident " [" &"id" " := " num "]"
  &" owns " aurora_li
  &" requires " aurora_li
  &" ensures " aurora_li
  &" refines " "[" num,* "]"
  " by " aurora_proof : aurora_mod_item

/-- Define a stratified acyclic 3-layer specification graph (`Mod.specDefs`, `Mod.specEnv`) and
refinement telescope (`Mod.<Outline>`, `Mod.outlines`), discharging `by auto_li` items via
`Aurora.Lithium.evalLi` at elaboration time and recording typed open holes `by ?hole`. -/
syntax (name := auroraModuleCmd) "#aurora_module " ident " {" sepBy(aurora_mod_item, ";") "}" : command

/-- Define a standalone Layer-2 `RefineOutline` (optionally discharged against an existing `SpecEnv`). -/
syntax (name := auroraRefineCmd) "#aurora_refine " ident " [" &"id" " := " num "]"
  (" in " term:max)?
  &" owns " aurora_li
  &" requires " aurora_li
  &" ensures " aurora_li
  &" refines " "[" num,* "]"
  " by " aurora_proof : command

/-! ## 3. Meta-Level Parsers, Quoters, & Elaborators -/

meta section

open Lean Meta Elab Term Command

private partial def parseSurfTy (stx : TSyntax `aurora_ty) : CoreM SurfTy := do
  match stx with
  | `(aurora_ty| unit) => pure .unit
  | `(aurora_ty| bool) => pure .bool
  | `(aurora_ty| word64) => pure .word64
  | `(aurora_ty| addr) => pure .addr
  | `(aurora_ty| cap) => pure .cap
  | `(aurora_ty| gf64) => pure .gf2_64
  | `(aurora_ty| gf192) => pure .gf2_192
  | `(aurora_ty| fp61) => pure .fp61
  | `(aurora_ty| prod($a, $b)) => pure (.prod (← parseSurfTy a) (← parseSurfTy b))
  | `(aurora_ty| cell($a)) => pure (.downPos (← parseSurfTy a))
  | `(aurora_ty| co_cut($a, $b)) => pure (.coCut (← parseSurfTy a) (← parseSurfTy b))
  | _ => throwErrorAt stx "invalid Aurora surface type"

private def parseGrade (stx : TSyntax `aurora_grade) : CoreM FIPGrade := do
  match stx with
  | `(aurora_grade| zero) => pure .zero
  | `(aurora_grade| uniq) => pure .uniq
  | `(aurora_grade| lin) => pure .lin
  | `(aurora_grade| lin_exact) => pure .linExact
  | `(aurora_grade| omega) => pure .omega
  | `(aurora_grade| bot) => pure .bot
  | _ => throwErrorAt stx "invalid FIPGrade"

private def parseSec (stx : TSyntax `aurora_sec) : CoreM SecrecyLabel := do
  match stx with
  | `(aurora_sec| pub) => pure .pub
  | `(aurora_sec| hid) => pure .hid
  | _ => throwErrorAt stx "invalid SecrecyLabel"

private def parseHolder (stx : TSyntax `aurora_holder) : CoreM CommitHolder := do
  match stx with
  | `(aurora_holder| local) => pure .localProver
  | `(aurora_holder| blinded) => pure .blindedTwoParty
  | `(aurora_holder| da) => pure .offlineDA
  | _ => throwErrorAt stx "invalid CommitHolder"

private def parsePhiParams (ps : Array (TSyntax `aurora_param)) : CoreM PhiScope := do
  let mut out : PhiScope := []
  for p in ps do
    match p with
    | `(aurora_param| $x:ident : $s $ty) =>
      out := out ++ [(x.getId.toString, ← parseSurfTy ty, ← parseSec s)]
    | _ => throwErrorAt p "invalid Aurora Φ parameter"
  pure out

private partial def parseSurfExpr (stx : TSyntax `aurora_expr) : CoreM SurfExpr := do
  match stx with
  | `(aurora_expr| ()) => pure .litUnit
  | `(aurora_expr| $v:num#$w:num) =>
    if w.getNat != 64 then
      throwErrorAt w "expected 64-bit word literal `#64`, got `#{w.getNat}`"
    pure (.litWord64 (UInt64.ofNat v.getNat))
  | `(aurora_expr| addr($a:num)) => pure (.litAddr (UInt64.ofNat a.getNat))
  | `(aurora_expr| cap($nid:num, $bid:num, $r:num)) =>
    pure (.litCap nid.getNat bid.getNat (UInt8.ofNat r.getNat))
  | `(aurora_expr| gf64($v:num)) => pure (.litGf64 (UInt64.ofNat v.getNat))
  | `(aurora_expr| gf192($c0:num, $c1:num, $c2:num)) =>
    pure (.litGf192 (UInt64.ofNat c0.getNat) (UInt64.ofNat c1.getNat) (UInt64.ofNat c2.getNat))
  | `(aurora_expr| fp61($n:num)) => pure (.litFp61 n.getNat)
  | `(aurora_expr| read_cell $x:ident) => pure (.readCell x.getId.toString)
  | `(aurora_expr| consume_uniq $x:ident) => pure (.consumeUniq x.getId.toString)
  | `(aurora_expr| pair($a, $b)) => pure (.pair (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| scale($k:num, $e)) => pure (.ringScale k.getNat (← parseSurfExpr e))
  | `(aurora_expr| $a +64 $b) => pure (.add64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a -64 $b) => pure (.sub64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a *64 $b) => pure (.mul64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a ^64 $b) => pure (.xor64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a &64 $b) => pure (.and64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a <64 $b) => pure (.ult64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a +r $b) => pure (.ringAdd (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a -r $b) => pure (.ringSub (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a *r $b) => pure (.ringMul (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| ($e)) => parseSurfExpr e
  | `(aurora_expr| $x:ident) =>
    match x.getId.toString with
    | "true" => pure (.litBool true)
    | "false" => pure (.litBool false)
    | name => pure (.var name)
  | _ => throwErrorAt stx "invalid Aurora surface expression"

private partial def parseSurfTerm (stx : TSyntax `aurora_term) : CoreM SurfTerm := do
  match stx with
  | `(aurora_term| ret $e) => pure (.ret (← parseSurfExpr e))
  | `(aurora_term| let_phi $x:ident : $ty := $rhs; $body) =>
    pure (.letPhi x.getId.toString (← parseSurfTy ty) (← parseSurfTerm rhs) (← parseSurfTerm body))
  | `(aurora_term| need $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.letNeed x.getId.toString (← parseGrade g) (← parseSec s) (← parseSurfTy ty)
      (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| commit[$h] $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.shiftCommit (← parseHolder h) 0x1001 x.getId.toString (← parseGrade g)
      (← parseSec s) (← parseSurfTy ty) (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| commit[$h, $tag:num] $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.shiftCommit (← parseHolder h) (UInt64.ofNat tag.getNat) x.getId.toString
      (← parseGrade g) (← parseSec s) (← parseSurfTy ty)
      (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| if_mux $c then { $t } else { $e }) =>
    pure (.ifMux (← parseSurfExpr c) (← parseSurfTerm t) (← parseSurfTerm e))
  | `(aurora_term| cap_load[$bank:num, $space:num]($capability, $address, $bw:num) => $v:ident : $g; $body) =>
    pure (.capLoad bank.getNat space.getNat (← parseSurfExpr capability) (← parseSurfExpr address)
      bw.getNat v.getId.toString (← parseGrade g) (← parseSurfTerm body))
  | `(aurora_term| cap_store[$bank:num, $space:num]($capability, $address, $val, $bw:num); $body) =>
    pure (.capStore bank.getNat space.getNat (← parseSurfExpr capability) (← parseSurfExpr address)
      (← parseSurfExpr val) bw.getNat (← parseSurfTerm body))
  | `(aurora_term| cap_check[$bank:num, $space:num]($capability, $address, $bw:num, read) => $v:ident : $g; $body) =>
    pure (.capLoad bank.getNat space.getNat (← parseSurfExpr capability) (← parseSurfExpr address)
      bw.getNat v.getId.toString (← parseGrade g) (← parseSurfTerm body))
  | `(aurora_term| cap_check[$bank:num, $space:num]($capability, $address, $bw:num, write $val); $body) =>
    pure (.capStore bank.getNat space.getNat (← parseSurfExpr capability) (← parseSurfExpr address)
      (← parseSurfExpr val) bw.getNat (← parseSurfTerm body))
  | `(aurora_term| park_cut[$sIdx:num, $gen:num, $dTag:num]($negTy, $posExpr)) =>
    pure (.parkCut sIdx.getNat gen.getNat dTag.getNat (← parseSurfTy negTy) (← parseSurfExpr posExpr))
  | `(aurora_term| fill_cut($half, $plug) => ($p:ident : $gp, $n:ident : $gn); $body) =>
    pure (.fillCut (← parseSurfExpr half) (← parseSurfExpr plug)
      p.getId.toString n.getId.toString (← parseGrade gp) (← parseGrade gn) (← parseSurfTerm body))
  | _ => throwErrorAt stx "invalid Aurora surface term"

private def quoteSurfTy : SurfTy → TermElabM (TSyntax `term)
  | .unit => `(Aurora.Surface.Core.SurfTy.unit)
  | .bool => `(Aurora.Surface.Core.SurfTy.bool)
  | .word64 => `(Aurora.Surface.Core.SurfTy.word64)
  | .addr => `(Aurora.Surface.Core.SurfTy.addr)
  | .cap => `(Aurora.Surface.Core.SurfTy.cap)
  | .gf2_64 => `(Aurora.Surface.Core.SurfTy.gf2_64)
  | .gf2_192 => `(Aurora.Surface.Core.SurfTy.gf2_192)
  | .fp61 => `(Aurora.Surface.Core.SurfTy.fp61)
  | .prod a b => do `(Aurora.Surface.Core.SurfTy.prod $(← quoteSurfTy a) $(← quoteSurfTy b))
  | .downPos a => do `(Aurora.Surface.Core.SurfTy.downPos $(← quoteSurfTy a))
  | .coCut a b => do `(Aurora.Surface.Core.SurfTy.coCut $(← quoteSurfTy a) $(← quoteSurfTy b))

private def quoteGrade : FIPGrade → TermElabM (TSyntax `term)
  | .zero => `(Aurora.Core.FIPGrade.zero)
  | .uniq => `(Aurora.Core.FIPGrade.uniq)
  | .lin => `(Aurora.Core.FIPGrade.lin)
  | .linExact => `(Aurora.Core.FIPGrade.linExact)
  | .omega => `(Aurora.Core.FIPGrade.omega)
  | .bot => `(Aurora.Core.FIPGrade.bot)

private def quoteSec : SecrecyLabel → TermElabM (TSyntax `term)
  | .pub => `(Aurora.Core.Syntax.SecrecyLabel.pub)
  | .hid => `(Aurora.Core.Syntax.SecrecyLabel.hid)

private def quoteHolder : CommitHolder → TermElabM (TSyntax `term)
  | .localProver => `(Aurora.Core.Syntax.CommitHolder.localProver)
  | .blindedTwoParty => `(Aurora.Core.Syntax.CommitHolder.blindedTwoParty)
  | .offlineDA => `(Aurora.Core.Syntax.CommitHolder.offlineDA)

private def quotePhiScope (φs : PhiScope) : TermElabM (TSyntax `term) := do
  let elems ← φs.toArray.mapM fun (n, ty, sec) => do
    let s := Syntax.mkStrLit n
    `(($s, $(← quoteSurfTy ty), $(← quoteSec sec)))
  `(([$elems,*] : Aurora.Surface.Core.PhiScope))

private def quoteU64 (w : UInt64) : TermElabM (TSyntax `term) :=
  let n := Syntax.mkNumLit (toString w.toNat)
  `((UInt64.ofNat $n))

private def quoteU8 (w : UInt8) : TermElabM (TSyntax `term) :=
  let n := Syntax.mkNumLit (toString w.toNat)
  `((UInt8.ofNat $n))

private def quoteSurfExpr : SurfExpr → TermElabM (TSyntax `term)
  | .litUnit => `(Aurora.Surface.Core.SurfExpr.litUnit)
  | .litBool true => `(Aurora.Surface.Core.SurfExpr.litBool true)
  | .litBool false => `(Aurora.Surface.Core.SurfExpr.litBool false)
  | .litWord64 v => do `(Aurora.Surface.Core.SurfExpr.litWord64 $(← quoteU64 v))
  | .litAddr a => do `(Aurora.Surface.Core.SurfExpr.litAddr $(← quoteU64 a))
  | .litCap nid bid r => do
    let n1 := Syntax.mkNumLit (toString nid)
    let n2 := Syntax.mkNumLit (toString bid)
    `(Aurora.Surface.Core.SurfExpr.litCap $n1 $n2 $(← quoteU8 r))
  | .litGf64 v => do `(Aurora.Surface.Core.SurfExpr.litGf64 $(← quoteU64 v))
  | .litGf192 c0 c1 c2 => do
    `(Aurora.Surface.Core.SurfExpr.litGf192 $(← quoteU64 c0) $(← quoteU64 c1) $(← quoteU64 c2))
  | .litFp61 n => do
    let nl := Syntax.mkNumLit (toString n)
    `(Aurora.Surface.Core.SurfExpr.litFp61 $nl)
  | .var name => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfExpr.var $s)
  | .consumeUniq name => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfExpr.consumeUniq $s)
  | .xor64 a b => do `(Aurora.Surface.Core.SurfExpr.xor64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .and64 a b => do `(Aurora.Surface.Core.SurfExpr.and64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .add64 a b => do `(Aurora.Surface.Core.SurfExpr.add64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .sub64 a b => do `(Aurora.Surface.Core.SurfExpr.sub64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .mul64 a b => do `(Aurora.Surface.Core.SurfExpr.mul64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .ult64 a b => do `(Aurora.Surface.Core.SurfExpr.ult64 $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .ringAdd a b => do `(Aurora.Surface.Core.SurfExpr.ringAdd $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .ringSub a b => do `(Aurora.Surface.Core.SurfExpr.ringSub $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .ringMul a b => do `(Aurora.Surface.Core.SurfExpr.ringMul $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .ringScale k e => do
    let kl := Syntax.mkNumLit (toString k)
    `(Aurora.Surface.Core.SurfExpr.ringScale $kl $(← quoteSurfExpr e))
  | .pair a b => do `(Aurora.Surface.Core.SurfExpr.pair $(← quoteSurfExpr a) $(← quoteSurfExpr b))
  | .readCell name => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfExpr.readCell $s)

private def quoteSurfTerm : SurfTerm → TermElabM (TSyntax `term)
  | .ret e => do `(Aurora.Surface.Core.SurfTerm.ret $(← quoteSurfExpr e))
  | .letPhi name ty rhs body => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfTerm.letPhi $s $(← quoteSurfTy ty)
      $(← quoteSurfTerm rhs) $(← quoteSurfTerm body))
  | .letNeed name g sec ty rhs body => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfTerm.letNeed $s $(← quoteGrade g) $(← quoteSec sec)
      $(← quoteSurfTy ty) $(← quoteSurfExpr rhs) $(← quoteSurfTerm body))
  | .shiftCommit hld tag name g sec ty rhs body => do
    let s := Syntax.mkStrLit name
    `(Aurora.Surface.Core.SurfTerm.shiftCommit $(← quoteHolder hld) $(← quoteU64 tag) $s
      $(← quoteGrade g) $(← quoteSec sec) $(← quoteSurfTy ty)
      $(← quoteSurfExpr rhs) $(← quoteSurfTerm body))
  | .ifMux c t e => do
    `(Aurora.Surface.Core.SurfTerm.ifMux $(← quoteSurfExpr c)
      $(← quoteSurfTerm t) $(← quoteSurfTerm e))
  | .capLoad bank space capability address bw v g body => do
    let bL := Syntax.mkNumLit (toString bank)
    let spL := Syntax.mkNumLit (toString space)
    let bwL := Syntax.mkNumLit (toString bw)
    let vS := Syntax.mkStrLit v
    `(Aurora.Surface.Core.SurfTerm.capLoad $bL $spL $(← quoteSurfExpr capability) $(← quoteSurfExpr address)
      $bwL $vS $(← quoteGrade g) $(← quoteSurfTerm body))
  | .capStore bank space capability address val bw body => do
    let bL := Syntax.mkNumLit (toString bank)
    let spL := Syntax.mkNumLit (toString space)
    let bwL := Syntax.mkNumLit (toString bw)
    `(Aurora.Surface.Core.SurfTerm.capStore $bL $spL $(← quoteSurfExpr capability) $(← quoteSurfExpr address)
      $(← quoteSurfExpr val) $bwL $(← quoteSurfTerm body))
  | .parkCut sIdx gen dTag negTy posExpr => do
    let sL := Syntax.mkNumLit (toString sIdx)
    let gL := Syntax.mkNumLit (toString gen)
    let dL := Syntax.mkNumLit (toString dTag)
    `(Aurora.Surface.Core.SurfTerm.parkCut $sL $gL $dL $(← quoteSurfTy negTy) $(← quoteSurfExpr posExpr))
  | .fillCut half plug p n gp gn body => do
    let pS := Syntax.mkStrLit p
    let nS := Syntax.mkStrLit n
    `(Aurora.Surface.Core.SurfTerm.fillCut $(← quoteSurfExpr half) $(← quoteSurfExpr plug)
      $pS $nS $(← quoteGrade gp) $(← quoteGrade gn) $(← quoteSurfTerm body))

private def elabAuroraCore (stx : Syntax) (φCtx : PhiScope) (surfT : SurfTerm)
    (expectedType? : Option Lean.Expr) : TermElabM Lean.Expr := do
  match elabSurfTerm φCtx surfT with
  | .error msg =>
    throwErrorAt stx "aurora% elaboration error: {msg}"
  | .ok res =>
    let qPhi ← quotePhiScope φCtx
    let qTerm ← quoteSurfTerm surfT
    let qTy ← quoteSurfTy res.ty
    let qSec ← quoteSec res.sec
    let outStx ← `(Aurora.Surface.Core.extractElabTerm
      (Aurora.Surface.Core.elabSurfTerm $qPhi $qTerm) $qTy $qSec ⟨rfl, rfl⟩)
    elabTerm outStx expectedType?

@[term_elab auroraTermSyntax]
public def elabAuroraTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(aurora% { $t:aurora_term }) =>
    let surfT ← parseSurfTerm t
    elabAuroraCore stx [] surfT expectedType?
  | _ => throwUnsupportedSyntax

@[term_elab auroraOpenTermSyntax]
public def elabAuroraOpenTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(aurora% ($ps:aurora_param,*) { $t:aurora_term }) =>
    let φCtx ← parsePhiParams ps.getElems
    let surfT ← parseSurfTerm t
    elabAuroraCore stx φCtx surfT expectedType?
  | _ => throwUnsupportedSyntax

@[term_elab auroraCamSyntax]
public def elabAuroraCam : TermElab := fun stx expectedType? => do
  match stx with
  | `(aurora_cam% { $t:aurora_term }) =>
    let surfT ← parseSurfTerm t
    match elabSurfTerm [] surfT with
    | .error msg =>
      throwErrorAt stx "aurora_cam% elaboration error: {msg}"
    | .ok _ =>
      let qTerm ← quoteSurfTerm surfT
      let outStx ← `(Aurora.Surface.Core.elabSurfToCam [] $qTerm)
      elabTerm outStx expectedType?
  | _ => throwUnsupportedSyntax

@[term_elab auroraOpenCamSyntax]
public def elabAuroraOpenCam : TermElab := fun stx expectedType? => do
  match stx with
  | `(aurora_cam% ($ps:aurora_param,*) { $t:aurora_term }) =>
    let φCtx ← parsePhiParams ps.getElems
    let surfT ← parseSurfTerm t
    match elabSurfTerm φCtx surfT with
    | .error msg =>
      throwErrorAt stx "aurora_cam% elaboration error: {msg}"
    | .ok _ =>
      let qPhi ← quotePhiScope φCtx
      let qTerm ← quoteSurfTerm surfT
      let outStx ← `(Aurora.Surface.Core.elabSurfToCam $qPhi $qTerm)
      elabTerm outStx expectedType?
  | _ => throwUnsupportedSyntax

/-! ### Layer 1–3 `#aurora_module` & `#aurora_refine` Parsers & Command Elaborators -/

private def parseNibPath (nums : Array (TSyntax `num)) : CoreM NibPath := do
  let mut acc : List Nib := []
  for nStx in nums do
    let v := nStx.getNat
    if h : v < 16 then
      acc := acc ++ [⟨v, h⟩]
    else
      throwErrorAt nStx "nibble path component must be < 16, got {v}"
  pure acc

private partial def parseLiAssert (stx : TSyntax `aurora_li) : CoreM LiAssertion := do
  match stx with
  | `(aurora_li| emp) => pure .emp
  | `(aurora_li| pure_eq $a:num $b:num) =>
    pure (.pureEq (UInt64.ofNat a.getNat) (UInt64.ofNat b.getNat))
  | `(aurora_li| owns_anchor [$ns:num,*] $r:num) =>
    pure (.ownsAnchor (← parseNibPath ns.getElems) (UInt64.ofNat r.getNat))
  | `(aurora_li| holds_sensory [$ns:num,*] $r:num) =>
    pure (.holdsSensory (← parseNibPath ns.getElems) (UInt64.ofNat r.getNat))
  | `(aurora_li| owns_soon [$ns:num,*] $s:num $g:num) =>
    pure (.ownsSoonSlot (← parseNibPath ns.getElems) s.getNat g.getNat)
  | `(aurora_li| $p * $q) =>
    pure (.sep (← parseLiAssert p) (← parseLiAssert q))
  | `(aurora_li| $p -* $q) =>
    pure (.wand (← parseLiAssert p) (← parseLiAssert q))
  | `(aurora_li| ($p)) => parseLiAssert p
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

private def quoteRawOutline (o : RefineOutline) (holeName : String) :
    CommandElabM (TSyntax `term) := do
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
      status := Aurora.Lithium.ObligationCone.ObligationStatus.openHole $holeL $ensQ :
      Aurora.Lithium.ObligationCone.RefineOutline })

private structure ParsedRefineItem where
  stx      : Syntax
  ident    : Name
  outline  : RefineOutline
  script   : ParsedProofScript

@[command_elab auroraModuleCmd]
public def elabAuroraModule : CommandElab := fun stx => do
  match stx with
  | `(command| #aurora_module $modIdent:ident { $items:aurora_mod_item;* }) =>
    let modName := modIdent.getId
    let mut specs : Array SpecDef := #[]
    let mut parsedOutlines : Array ParsedRefineItem := #[]
    for item in items.getElems do
      match item with
      | `(aurora_mod_item| spec $sName:ident [id := $idStx:num] := $cStx) =>
        let contract ← liftCoreM <| parseLiAssert cStx
        let sid := idStx.getNat
        let sStr := sName.getId.toString
        if specs.any (fun d => d.name == sStr) then
          throwErrorAt sName "duplicate specification name {sStr}"
        let digest := computeSpecBodyDigest sid contract []
        specs := specs.push { id := sid, name := sStr, contract := contract, bodyDigest := digest, parentDeps := [] }
      | `(aurora_mod_item| spec $sName:ident [id := $idStx:num, deps := [$depStxs:num,*]] := $cStx) =>
        let contract ← liftCoreM <| parseLiAssert cStx
        let sid := idStx.getNat
        let sStr := sName.getId.toString
        if specs.any (fun d => d.name == sStr) then
          throwErrorAt sName "duplicate specification name {sStr}"
        let deps := depStxs.getElems.toList.map TSyntax.getNat
        let digest := computeSpecBodyDigest sid contract deps
        specs := specs.push { id := sid, name := sStr, contract := contract, bodyDigest := digest, parentDeps := deps }
      | `(aurora_mod_item| refine $rName:ident [id := $idStx:num]
            owns $ownsStx requires $reqStx ensures $ensStx
            refines [$tids:num,*] by $pStx) =>
        let owns ← liftCoreM <| parseLiAssert ownsStx
        let req ← liftCoreM <| parseLiAssert reqStx
        let ens ← liftCoreM <| parseLiAssert ensStx
        let targetIds := tids.getElems.toList.map TSyntax.getNat
        let script ← liftCoreM <| parseProofScript pStx
        let holeName := match script with
          | .autoLi _ => "auto_li"
          | .hole hn => hn
        let raw : RefineOutline :=
          { nodeId := idStx.getNat
            name := rName.getId.toString
            owns := owns
            requires := req
            ensures := ens
            targetSpecIds := targetIds
            status := .openHole holeName ens }
        parsedOutlines := parsedOutlines.push { stx := item, ident := rName.getId, outline := raw, script := script }
      | _ => throwErrorAt item "invalid item in `#aurora_module`"

    -- Check stratified acyclicity (`wfSpecTeleB`) and unique IDs (`noDupSpecIdsB`) at elaboration time:
    if !noDupSpecIdsB specs.toList then
      throwErrorAt stx "`#aurora_module {modName}`: duplicate `SpecDef` IDs detected"
    if !wfSpecTeleB [] specs.toList then
      throwErrorAt stx "`#aurora_module {modName}`: specification `deps` violate stratified acyclicity (every parent dep must be declared earlier)"

    -- Live elaboration-time `evalLi` verification for every `by auto_li` outline:
    let liveEnv : SpecEnv := SpecEnv.ofList specs.toList
    for rf in parsedOutlines do
      match rf.script with
      | .hole _ => pure ()
      | .autoLi budget =>
        let (ok, cone) := (checkOutlineProj budget rf.outline).evalWithLog liveEnv
        if !ok then
          throwErrorAt rf.stx
            "`auto_li` failed to discharge outline `{rf.outline.name}` against `{modName}` (budget := {budget}, accessed cone := {cone})"

    -- Emit `Mod.specDefs` and `Mod.specEnv`:
    let specDefsId := mkIdent (modName ++ `specDefs)
    let specEnvId := mkIdent (modName ++ `specEnv)
    let specTerms ← specs.mapM quoteSpecDef
    elabCommand (← `(command|
      def $specDefsId : List Aurora.Lithium.ObligationCone.SpecDef := [$specTerms,*]))
    elabCommand (← `(command|
      def $specEnvId : Aurora.Lithium.ObligationCone.SpecEnv :=
        Aurora.Lithium.ObligationCone.SpecEnv.ofList $specDefsId))

    -- Emit each `Mod.<OutlineName>` and collect into `Mod.outlines`:
    let mut outlineIds : Array (TSyntax `term) := #[]
    for rf in parsedOutlines do
      let outIdent := mkIdent (modName ++ rf.ident)
      match rf.script with
      | .autoLi budget =>
        let rawId := mkIdent (modName ++ rf.ident ++ `raw)
        let rawQ ← quoteRawOutline rf.outline "auto_li"
        let bLit := Syntax.mkNumLit (toString budget)
        elabCommand (← `(command|
          def $rawId : Aurora.Lithium.ObligationCone.RefineOutline := $rawQ))
        elabCommand (← `(command|
          def $outIdent : Aurora.Lithium.ObligationCone.RefineOutline :=
            Aurora.Lithium.ObligationCone.dischargeOutline $specEnvId $bLit $rawId))
        let chk := mkIdent (modName ++ rf.ident ++ `discharged_ok)
        elabCommand (← `(command|
          theorem $chk : ($outIdent).status.isDischarged = true := by decide))
      | .hole hn =>
        let rawQ ← quoteRawOutline rf.outline hn
        elabCommand (← `(command|
          def $outIdent : Aurora.Lithium.ObligationCone.RefineOutline := $rawQ))
      outlineIds := outlineIds.push outIdent

    let outlinesId := mkIdent (modName ++ `outlines)
    elabCommand (← `(command|
      def $outlinesId : Aurora.Lithium.ObligationCone.ProofTelescope := [$outlineIds,*]))
  | _ => throwUnsupportedSyntax

@[command_elab auroraRefineCmd]
public def elabAuroraRefine : CommandElab := fun stx => do
  match stx with
  | `(command| #aurora_refine $rName:ident [id := $idStx:num] $[in $envStx]?
        owns $ownsStx requires $reqStx ensures $ensStx
        refines [$tids:num,*] by $pStx) =>
    let owns ← liftCoreM <| parseLiAssert ownsStx
    let req ← liftCoreM <| parseLiAssert reqStx
    let ens ← liftCoreM <| parseLiAssert ensStx
    let targetIds := tids.getElems.toList.map TSyntax.getNat
    let script ← liftCoreM <| parseProofScript pStx
    let holeName := match script with
      | .autoLi _ => "auto_li"
      | .hole hn => hn
    let raw : RefineOutline :=
      { nodeId := idStx.getNat
        name := rName.getId.toString
        owns := owns
        requires := req
        ensures := ens
        targetSpecIds := targetIds
        status := .openHole holeName ens }
    let rawQ ← quoteRawOutline raw holeName
    match script with
    | .hole _ =>
      elabCommand (← `(command|
        def $rName : Aurora.Lithium.ObligationCone.RefineOutline := $rawQ))
    | .autoLi budget =>
      let bLit := Syntax.mkNumLit (toString budget)
      let envTerm ← match envStx with
        | some e => pure e
        | none => `(Aurora.Lithium.ObligationCone.SpecEnv.empty)
      elabCommand (← `(command|
        def $rName : Aurora.Lithium.ObligationCone.RefineOutline :=
          Aurora.Lithium.ObligationCone.dischargeOutline $envTerm $bLit $rawQ))
      let chkId := mkIdent (rName.getId ++ `discharged_ok)
      elabCommand (← `(command|
        theorem $chkId : ($rName).status.isDischarged = true := by decide))
  | _ => throwUnsupportedSyntax

end

end Aurora.Surface.Elab

end
