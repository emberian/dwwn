module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Aurora.Surface.TermElab
public import Aurora.Surface.Reify
public import Aurora.Surface.CamLower
public meta import Aurora.Surface.TermElab
public meta import Aurora.Surface.Reify

/-!
# Checked program syntax

1. `aurora% [phase] (params) { ... }` elaborates a program once and reifies its checked
   `Syntax.Term` constructors. Omit the input phase to start at zero and omit the
   parameters for a closed program. The result phase follows from the program.
   `squeeze_challenge[regime, tag]` absorbs the tag and advances one phase.
   `cap_check` checks permissions only. Use `cap_load` and `cap_store` for memory access.
   `scale(n, e)` takes an integer scalar. `gf64_scale(w, e)` takes a polynomial basis word.
2. `aurora_cam%` runs the same checks, then interns the typed program in a fresh
   `HomoiconicArena`. It returns the arena and root handle on success.
-/

public section

namespace Aurora.Surface.Elab

open Aurora.Core
open Aurora.Core.Syntax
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
syntax &"gf2" : aurora_ty
syntax &"int_ring" : aurora_ty
syntax &"cyclo_mod_q" : aurora_ty
syntax &"sum" "(" aurora_ty "," aurora_ty ")" : aurora_ty
syntax &"up_neg" "(" aurora_ty ")" : aurora_ty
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

declare_syntax_cat aurora_word (behavior := both)
syntax num (noWs "#" noWs num)? : aurora_word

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
syntax &"fst" "(" aurora_expr ")" : aurora_expr
syntax &"snd" "(" aurora_expr ")" : aurora_expr
syntax &"inl" "(" aurora_expr "," aurora_ty ")" : aurora_expr
syntax &"inr" "(" aurora_ty "," aurora_expr ")" : aurora_expr
syntax &"word_to_addr" "(" aurora_expr ")" : aurora_expr
syntax &"addr_offset" "(" aurora_expr "," aurora_word ")" : aurora_expr
syntax &"virt_lift" "(" aurora_expr ")" : aurora_expr
syntax &"virt_add" "(" aurora_expr "," aurora_expr ")" : aurora_expr
syntax &"virt_mul" "(" aurora_expr "," aurora_expr ")" : aurora_expr
syntax &"force_virt" "(" aurora_expr ")" : aurora_expr
syntax "scale" "(" num "," aurora_expr ")" : aurora_expr
syntax "scale" "(" "-" num "," aurora_expr ")" : aurora_expr
syntax &"ring_neg" "(" aurora_expr ")" : aurora_expr
syntax &"gf64_scale" "(" aurora_word "," aurora_expr ")" : aurora_expr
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
syntax "let " ident " := " aurora_expr "; " aurora_term : aurora_term
syntax "let_phi " ident " : " aurora_ty " := " aurora_term "; " aurora_term : aurora_term
syntax "need " ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "commit" "[" aurora_holder "]" ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "commit" "[" aurora_holder "," num "]" ident " : " aurora_grade aurora_sec aurora_ty " := " aurora_expr "; " aurora_term : aurora_term
syntax "if_mux " aurora_expr " then " "{" aurora_term "}" " else " "{" aurora_term "}" : aurora_term
syntax "cap_load" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num ")" " => " ident " : " aurora_grade "; " aurora_term : aurora_term
syntax "cap_store" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," aurora_expr "," num ")" "; " aurora_term : aurora_term
syntax "cap_check" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num "," &"write" ")" "; " aurora_term : aurora_term
syntax "cap_check" "[" num "," num "]" "(" aurora_expr "," aurora_expr "," num "," &"read" ")" "; " aurora_term : aurora_term
syntax "park_cut" "[" num "," num "," num "]" "(" aurora_ty "," aurora_expr
  ("," &"expect" " := " aurora_expr)? ")" : aurora_term
syntax &"let_pair " "(" ident " : " aurora_grade "," ident " : " aurora_grade ")" " := "
  aurora_expr "; " aurora_term : aurora_term
syntax &"case_sum " aurora_expr &" of " &"inl " ident " : " aurora_grade " => " "{" aurora_term "}"
  " | " &"inr " ident " : " aurora_grade " => " "{" aurora_term "}" : aurora_term
syntax &"squeeze_challenge" "[" aurora_ty "," num "]" ident " : " aurora_grade " => " aurora_term : aurora_term
syntax &"bridge_cut" "[" aurora_ty "," aurora_ty "]" "(" aurora_expr ")" " => "
  "(" ident " : " aurora_grade "," ident " : " aurora_grade ")" "; " aurora_term : aurora_term
syntax &"theta_loop" "[" num "," num "]" "(" aurora_expr ")"
  &" step " "(" ident " : " aurora_grade ")" " => " "{" aurora_term "}"
  &" exit " "(" ident " : " aurora_grade ")" " => " "{" aurora_term "}" : aurora_term
syntax "fill_cut" "(" aurora_expr "," aurora_expr ")" " => " "(" ident " : " aurora_grade "," ident " : " aurora_grade ")" "; " aurora_term : aurora_term

/-- A checked term with optional input phase and ambient parameters. -/
syntax (name := auroraTermSyntax) "aurora%" ("[" num "]")? ("(" aurora_param,* ")")? "{" aurora_term "}" : term

/-- Intern a checked term into a fresh arena, retaining its root handle. -/
syntax (name := auroraCamSyntax) "aurora_cam%" ("[" num "]")? ("(" aurora_param,* ")")? "{" aurora_term "}" : term

/-! ## 2. Parsing and elaboration -/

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
  | `(aurora_ty| gf2) => pure (.alg .gf2)
  | `(aurora_ty| int_ring) => pure (.alg .intRing)
  | `(aurora_ty| cyclo_mod_q) => pure (.alg .cycloModQ)
  | `(aurora_ty| sum($a, $b)) => pure (.sum (← parseSurfTy a) (← parseSurfTy b))
  | `(aurora_ty| up_neg($a)) =>
    let .alg r ← parseSurfTy a | throwErrorAt a "expected an algebraic regime"
    pure (.upNeg r)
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
      out := (x.getId.toString, ← parseSurfTy ty, ← parseSec s) :: out
    | _ => throwErrorAt p "invalid Aurora Φ parameter"
  pure out.reverse

/-- Check the original numeral before any machine-word conversion, including for
identifiers retained as naturals until CAM lowering. -/
public def parseNatU64Bound (stx : TSyntax `num) (label : String) : CoreM Nat := do
  let n := stx.getNat
  if n >= (1 <<< 64) then
    throwErrorAt stx "{label} literal {n} exceeds 64-bit UInt64 range"
  pure n

public def parseU64Lit (stx : TSyntax `num) (label : String) : CoreM UInt64 := do
  pure (UInt64.ofNat (← parseNatU64Bound stx label))

private def parseWord (stx : TSyntax `aurora_word) (label : String) : CoreM UInt64 := do
  let `(aurora_word| $x:num$[#$w:num]?) := stx | throwErrorAt stx "expected a 64-bit word"
  if let some width := w then
    if width.getNat != 64 then throwErrorAt width "expected 64-bit word literal `#64`"
  parseU64Lit x label

private def parseU8Lit (stx : TSyntax `num) (label : String) : CoreM UInt8 := do
  let n := stx.getNat
  if n >= 256 then
    throwErrorAt stx "{label} literal {n} exceeds 8-bit UInt8 range"
  pure (UInt8.ofNat n)

private def parseFp61Lit (stx : TSyntax `num) : CoreM Nat := do
  let n := stx.getNat
  if n >= fp61Mod then
    throwErrorAt stx "fp61 literal {n} must be less than {fp61Mod}"
  pure n

/-- Projections are positive tuple matches. Number the generated binders
locally so reparsing a program gives the same refinement digest. A leading
slash cannot start a printed Lean identifier (escaped names print with «»). -/
private abbrev ProjectionM := StateT (Nat × (SurfTerm → SurfTerm)) CoreM

private def projectPair (constant left : Bool) (e : SurfExpr) : ProjectionM SurfExpr := do
  let (i, wrap) ← get
  let x := s!"/fst/{i}"
  let y := s!"/snd/{i}"
  let select := if left then SurfTerm.letPair e x y .lin .omega
                else SurfTerm.letPair e x y .omega .lin
  let result := SurfExpr.var (if left then x else y)
  if constant then
    -- A parked contract stores a value. Check the whole match, including
    -- its discarded field, before reducing the closed tuple projection.
    match elabSurfTerm [] (select (.ret result)) with
    | .error msg => throwError "invalid park_cut expectation: {msg}"
    | .ok _ =>
      let .pair a b := e | throwError "expected a closed tuple"
      return if left then a else b
  set (i + 1, wrap ∘ select)
  return result

private partial def parseSurfExprAux (constant : Bool) (stx : TSyntax `aurora_expr) :
    ProjectionM SurfExpr := do
  let parseSurfExpr := parseSurfExprAux constant
  match stx with
  | `(aurora_expr| ()) => pure .litUnit
  | `(aurora_expr| $v:num#$w:num) =>
    if w.getNat != 64 then
      throwErrorAt w "expected 64-bit word literal `#64`, got `#{w.getNat}`"
    pure (.litWord64 (← parseU64Lit v "word64"))
  | `(aurora_expr| addr($a:num)) => pure (.litAddr (← parseU64Lit a "addr"))
  | `(aurora_expr| cap($nid:num, $bid:num, $r:num)) =>
    pure (.litCap (← parseNatU64Bound nid "cap node") (← parseNatU64Bound bid "cap bank")
      (← parseU8Lit r "cap rights"))
  | `(aurora_expr| gf64($v:num)) => pure (.litGf64 (← parseU64Lit v "gf64"))
  | `(aurora_expr| gf192($c0:num, $c1:num, $c2:num)) =>
    pure (.litGf192 (← parseU64Lit c0 "gf192 limb 0") (← parseU64Lit c1 "gf192 limb 1")
      (← parseU64Lit c2 "gf192 limb 2"))
  | `(aurora_expr| fp61($n:num)) => pure (.litFp61 (← parseFp61Lit n))
  | `(aurora_expr| read_cell $x:ident) => pure (.readCell x.getId.toString)
  | `(aurora_expr| consume_uniq $x:ident) => pure (.consumeUniq x.getId.toString)
  | `(aurora_expr| pair($a, $b)) => pure (.pair (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| fst($e)) => projectPair constant true (← parseSurfExpr e)
  | `(aurora_expr| snd($e)) => projectPair constant false (← parseSurfExpr e)
  | `(aurora_expr| inl($e, $b)) => pure (.inl (← parseSurfExpr e) (← parseSurfTy b))
  | `(aurora_expr| inr($a, $e)) => pure (.inr (← parseSurfTy a) (← parseSurfExpr e))
  | `(aurora_expr| word_to_addr($e)) => pure (.wordToAddr (← parseSurfExpr e))
  | `(aurora_expr| addr_offset($a, $off)) =>
    pure (.addrOffset (← parseSurfExpr a) (← parseWord off "address offset"))
  | `(aurora_expr| virt_lift($e)) => pure (.virtLift (← parseSurfExpr e))
  | `(aurora_expr| virt_add($u, $v)) => pure (.virtAdd (← parseSurfExpr u) (← parseSurfExpr v))
  | `(aurora_expr| virt_mul($u, $v)) => pure (.virtMul (← parseSurfExpr u) (← parseSurfExpr v))
  | `(aurora_expr| force_virt($e)) => pure (.forceVirt (← parseSurfExpr e))
  | `(aurora_expr| scale($k:num, $e)) => pure (.ringScale k.getNat (← parseSurfExpr e))
  | `(aurora_expr| scale(- $k:num, $e)) =>
    pure (.ringNeg (.ringScale k.getNat (← parseSurfExpr e)))
  | `(aurora_expr| ring_neg($e)) => pure (.ringNeg (← parseSurfExpr e))
  | `(aurora_expr| gf64_scale($k, $e)) =>
    pure (.gf64Scale (← parseWord k "gf64 basis coefficient") (← parseSurfExpr e))
  | `(aurora_expr| $a +64 $b) => pure (.bvBin .add (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a -64 $b) => pure (.bvBin .sub (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a *64 $b) => pure (.bvBin .mul (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a ^64 $b) => pure (.bvBin .bitXor (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a &64 $b) => pure (.bvBin .bitAnd (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a <64 $b) => pure (.ult64 (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a +r $b) => pure (.ringBin .add (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a -r $b) => pure (.ringBin .sub (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| $a *r $b) => pure (.ringBin .mul (← parseSurfExpr a) (← parseSurfExpr b))
  | `(aurora_expr| ($e)) => parseSurfExpr e
  | `(aurora_expr| $x:ident) =>
    match x.getId.toString with
    | "true" => pure (.litBool true)
    | "false" => pure (.litBool false)
    | name => pure (.var name)
  | _ => throwErrorAt stx "invalid Aurora surface expression"

private def parseSurfTermNode (parseSurfTerm : TSyntax `aurora_term → ProjectionM SurfTerm)
    (stx : TSyntax `aurora_term) : ProjectionM SurfTerm := do
  let parseSurfExpr := parseSurfExprAux false
  match stx with
  | `(aurora_term| ret $e) => pure (.ret (← parseSurfExpr e))
  | `(aurora_term| let $x:ident := $rhs; $body) =>
    pure (.letInfer x.getId.toString (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| let_phi $x:ident : $ty := $rhs; $body) =>
    pure (.letPhi x.getId.toString (← parseSurfTy ty) (← parseSurfTerm rhs) (← parseSurfTerm body))
  | `(aurora_term| need $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.letNeed x.getId.toString (← parseGrade g) (← parseSec s) (← parseSurfTy ty)
      (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| commit[$h] $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.shiftCommit (← parseHolder h) 0x1001 x.getId.toString (← parseGrade g)
      (← parseSec s) (← parseSurfTy ty) (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| commit[$h, $tag:num] $x:ident : $g $s $ty := $rhs; $body) =>
    pure (.shiftCommit (← parseHolder h) (← parseU64Lit tag "commit tag") x.getId.toString
      (← parseGrade g) (← parseSec s) (← parseSurfTy ty)
      (← parseSurfExpr rhs) (← parseSurfTerm body))
  | `(aurora_term| if_mux $c then { $t } else { $e }) =>
    pure (.ifMux (← parseSurfExpr c) (← parseSurfTerm t) (← parseSurfTerm e))
  | `(aurora_term| cap_load[$bank:num, $space:num]($capability, $address, $bw:num) => $v:ident : $g; $body) =>
    pure (.capLoad (← parseNatU64Bound bank "bank") (← parseNatU64Bound space "space")
      (← parseSurfExpr capability) (← parseSurfExpr address) bw.getNat
      v.getId.toString (← parseGrade g) (← parseSurfTerm body))
  | `(aurora_term| cap_store[$bank:num, $space:num]($capability, $address, $val, $bw:num); $body) =>
    pure (.capStore (← parseNatU64Bound bank "bank") (← parseNatU64Bound space "space")
      (← parseSurfExpr capability) (← parseSurfExpr address) (← parseSurfExpr val)
      bw.getNat (← parseSurfTerm body))
  | `(aurora_term| cap_check[$bank:num, $space:num]($c, $a, $bw:num, read); $body) =>
    pure (.capCheck (← parseNatU64Bound bank "bank") (← parseNatU64Bound space "space")
      (← parseSurfExpr c) (← parseSurfExpr a) bw.getNat false (← parseSurfTerm body))
  | `(aurora_term| cap_check[$bank:num, $space:num]($c, $a, $bw:num, write); $body) =>
    pure (.capCheck (← parseNatU64Bound bank "bank") (← parseNatU64Bound space "space")
      (← parseSurfExpr c) (← parseSurfExpr a) bw.getNat true (← parseSurfTerm body))
  | `(aurora_term| park_cut[$slot:num, $gen:num, $tag:num]($ty, $e $[, expect := $exp]?)) =>
    let slot ← parseNatU64Bound slot "park_cut slot"
    let gen ← parseNatU64Bound gen "park_cut generation"
    let tag ← parseNatU64Bound tag "park_cut demand tag"
    let ty ← parseSurfTy ty
    let pos ← parseSurfExpr e
    match exp with
    | none => pure (.parkCut slot gen tag ty pos)
    | some arg => pure (.parkCutExpected slot gen tag ty pos (← parseSurfExprAux true arg))
  | `(aurora_term| let_pair ($x:ident : $gx, $y:ident : $gy) := $e; $body) =>
    pure (.letPair (← parseSurfExpr e) x.getId.toString y.getId.toString
      (← parseGrade gx) (← parseGrade gy) (← parseSurfTerm body))
  | `(aurora_term| case_sum $e of inl $x:ident : $gx => { $l } | inr $y:ident : $gy => { $r }) =>
    pure (.caseSum (← parseSurfExpr e) x.getId.toString (← parseGrade gx) (← parseSurfTerm l)
      y.getId.toString (← parseGrade gy) (← parseSurfTerm r))
  | `(aurora_term| squeeze_challenge[$r, $tag:num] $x:ident : $g => $body) =>
    pure (.squeezeChallenge (← parseSurfTy r) (← parseU64Lit tag "challenge tag")
      x.getId.toString (← parseGrade g) (← parseSurfTerm body))
  | `(aurora_term| bridge_cut[$r1, $r2]($e) => ($x:ident : $gx, $y:ident : $gy); $body) =>
    pure (.bridgeCut (← parseSurfTy r1) (← parseSurfTy r2) (← parseSurfExpr e)
      x.getId.toString y.getId.toString (← parseGrade gx) (← parseGrade gy) (← parseSurfTerm body))
  | `(aurora_term| theta_loop[$fuel:num, $stride:num]($e)
      step ($x:ident : $gx) => { $stepBody } exit ($y:ident : $gy) => { $after }) =>
    pure (.thetaLoop fuel.getNat stride.getNat (← parseSurfExpr e)
      x.getId.toString (← parseGrade gx) (← parseSurfTerm stepBody)
      y.getId.toString (← parseGrade gy) (← parseSurfTerm after))
  | `(aurora_term| fill_cut($half, $plug) => ($p:ident : $gp, $n:ident : $gn); $body) =>
    pure (.fillCut (← parseSurfExpr half) (← parseSurfExpr plug)
      p.getId.toString n.getId.toString (← parseGrade gp) (← parseGrade gn) (← parseSurfTerm body))
  | _ => throwErrorAt stx "invalid Aurora surface term"

/-- Keep the matches under surrounding binders and inside branch or loop bodies. -/
private partial def parseSurfTermAux (stx : TSyntax `aurora_term) : ProjectionM SurfTerm := do
  let (i, outer) ← get
  set (i, @id SurfTerm)
  let t ← parseSurfTermNode parseSurfTermAux stx
  let (j, wrap) ← get
  set (j, outer)
  return wrap t

public def parseSurfTerm (stx : TSyntax `aurora_term) : CoreM SurfTerm :=
  (parseSurfTermAux stx).run' (0, id)

private def elabAuroraCore (stx : Syntax) (phase? : Option (TSyntax `num))
    (params : Array (TSyntax `aurora_param)) (t : TSyntax `aurora_term) : TermElabM Lean.Expr := do
  let φCtx ← parsePhiParams params
  let surfT ← parseSurfTerm t
  let phase := (phase?.map (·.getNat)).getD 0
  match elabSurfTermAt φCtx phase surfT with
  | .error msg => throwErrorAt stx "Aurora elaboration error: {msg}"
  | .ok res => reifyCheckedTerm res.term

@[term_elab auroraTermSyntax]
public def elabAuroraTerm : TermElab := fun stx expectedType? => do
  let `(aurora% $[[ $p:num ]]? $[($ps:aurora_param,*)]? { $t:aurora_term }) := stx
    | throwUnsupportedSyntax
  let e ← elabAuroraCore stx p ((ps.map (·.getElems)).getD #[]) t
  ensureHasType expectedType? e

@[term_elab auroraCamSyntax]
public def elabAuroraCam : TermElab := fun stx expectedType? => do
  let `(aurora_cam% $[[ $p:num ]]? $[($ps:aurora_param,*)]? { $t:aurora_term }) := stx
    | throwUnsupportedSyntax
  let e ← elabAuroraCore stx p ((ps.map (·.getElems)).getD #[]) t
  let emptyArena := Lean.mkConst ``Aurora.Core.ABT.HomoiconicArena.empty
  ensureHasType expectedType? (← mkAppM ``internTermToCam #[emptyArena, e])

end

end Aurora.Surface.Elab

end
