module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.HolMeta.OpenTheoryRules

/-!
OpenTheory v5/v6, monomorphic fragment. Object-stack and dictionary operations
elaborate into kernel commands. Each inference is emitted once, even when the
result is discarded. Theorems in the dictionary share checked slots rather
than duplicating their proof scripts. A source index cannot address a kernel
slot directly. Unsupported commands and malformed operands fail closed.

Names retain their complete escaped byte spelling, including the distinction
between an escaped dot and a component separator. Variables and constants use
the same representation as the kernel, with no hash or integer interning.
-/

public section
set_option backward.match.sparseCases false
namespace Aurora.HolMeta
namespace ArticleText

-- Use the structural comparison here to keep executable dependencies constructive.
local instance : BEq UInt8 where
  beq a b := a.toNat == b.toNat

abbrev Bytes := List UInt8

@[expose] def bytes (s : String) : Bytes := s.toUTF8.data.toList

inductive Obj where
  | num (i : Nat)
  | name (n : NameId)
  | typeOp (n : NameId)
  | ty (t : HolType)
  | var (n : NameId) (t : HolType)
  | const (n : NameId) (rhs : Option Term)
  | tm (x : Term)
  | thm (slot : Nat)
  | nil
  | cons (head tail : Obj)

structure Machine where
  version : Nat := 5
  defs : List (NameId × Term) := []
  stack : List Obj := []
  dict : List (Nat × Obj) := []
  nextSlot : Nat := 0
  revCode : List Cmd := []

@[expose] def Machine.push (s : Machine) (x : Obj) : Machine :=
  { s with stack := x :: s.stack }

@[expose] def Machine.emit (s : Machine) (tail : List Obj) (cmd : Cmd)
    (args : List Nat := []) : Machine :=
  { s with stack := .thm s.nextSlot :: tail, nextSlot := s.nextSlot + 1
           revCode := .keep s.nextSlot :: cmd :: (args.reverse.map Cmd.load ++ s.revCode) }

@[expose] def terms : Obj → Option (List Term)
  | .nil => some []
  | .cons (.tm x) xs => (terms xs).map (x :: ·)
  | _ => none

@[expose] def mkType (op : NameId) (args : Obj) : Option HolType := do
  match args with
  | .nil =>
    if op == bytes "bool" then return .bool
    if op == bytes "ind" then return .ind
    none
  | .cons (.ty a) (.cons (.ty b) .nil) =>
    guard (op == bytes "->")
    return .arr a b
  | _ => none

/-- Monomorphic instances of the primitive HOL4 constant schemes. Logical
connectives other than equality receive their meanings from the initial theory. -/
@[expose] def primitiveType (n : NameId) (t : HolType) : Bool :=
  if n == bytes "HOL4.bool.T" || n == bytes "HOL4.bool.F" then decide (t = .bool)
  else if n == bytes "HOL4.bool.~" then decide (t = .arr .bool .bool)
  else if n == bytes "HOL4.bool./\\\\" || n == bytes "HOL4.bool.\\\\/" ||
      n == bytes "HOL4.min.==>" then decide (t = .arr .bool (.arr .bool .bool))
  else if n == bytes "HOL4.bool.!" || n == bytes "HOL4.bool.?" then
    match t with
    | .arr (.arr _ .bool) .bool => true
    | _ => false
  else if n == bytes "HOL4.min.@" then
    match t with
    | .arr (.arr a .bool) b => decide (a = b)
    | _ => false
  else true

@[expose] def distinctHyps : List Term → Bool
  | [] => true
  | p :: ps => !(ps.any (fun q => decide (p = q))) && distinctHyps ps

@[expose] def mkConst (n : NameId) (rhs : Option Term) (t : HolType) : Option Term := do
  if let some body := rhs then
    guard (body.ty = t)
    return .defined n body
  if n == bytes "=" then
    let .arr a (.arr b .bool) := t | none
    guard (a = b)
    return .equal a
  guard (primitiveType n t)
  return .const n t

@[expose] def objectCmd (s : Machine) (op : Bytes) : Option Machine := do
  if op == bytes "nil" then return s.push .nil
  match s.stack with
  | [] => none
  | x :: rest =>
    let tail := { s with stack := rest }
    if op == bytes "pop" || op == bytes "pragma" then return tail
    if op == bytes "cons" then
      let h :: xs := rest | none
      match x with
      | .nil | .cons .. => return { s with stack := .cons h x :: xs }
      | _ => none
    if op == bytes "hdTl" then
      let .cons a b := x | none
      return (tail.push a).push b
    if op == bytes "def" then
      let .num i := x | none
      let a :: _ := rest | none
      return { tail with dict := (i, a) :: s.dict.filter (fun p => p.1 != i) }
    if op == bytes "ref" || op == bytes "remove" then
      let .num i := x | none
      let a ← s.dict.lookup i
      let d := if op == bytes "ref" then s.dict else s.dict.filter (fun p => p.1 != i)
      return { tail.push a with dict := d }
    if op == bytes "typeOp" then
      let .name n := x | none
      return tail.push (.typeOp n)
    if op == bytes "opType" then
      let .typeOp n :: xs := rest | none
      return { s with stack := .ty (← mkType n x) :: xs }
    if op == bytes "const" then
      let .name n := x | none
      return tail.push (.const n (s.defs.lookup n))
    if op == bytes "constTerm" then
      let .ty t := x | none
      let .const n rhs :: xs := rest | none
      return { s with stack := .tm (← mkConst n rhs t) :: xs }
    if op == bytes "var" then
      let .ty t := x | none
      let .name n :: xs := rest | none
      return { s with stack := .var n t :: xs }
    if op == bytes "varTerm" then
      let .var n t := x | none
      return tail.push (.tm (.var n t))
    if op == bytes "absTerm" then
      let .tm b := x | none
      let .var n t :: xs := rest | none
      return { s with stack := .tm (.abs n t b) :: xs }
    if op == bytes "appTerm" then
      let .tm a := x | none
      let .tm f :: xs := rest | none
      let .arr t _ := f.ty | none
      guard (a.ty = t)
      return { s with stack := .tm (.app f a) :: xs }
    none

@[expose] def replacements : Obj → Option (List (Key × Term))
  | .nil => some []
  | .cons (.cons (.var n t) (.cons (.tm x) .nil)) rest =>
    (replacements rest).map (((n, t), x) :: ·)
  | _ => none

@[expose] def proofCmd (s : Machine) (op : Bytes) : Option Machine := do
  if op == bytes "axiom" || op == bytes "thm" then
    let .tm c :: hs :: rest := s.stack | none
    let q : Sequent := ⟨← terms hs, c⟩
    guard (distinctHyps q.hyps)
    if op == bytes "axiom" then return s.emit rest (.axiomOf q)
    let .thm i :: xs := rest | none
    return { s with stack := xs, revCode := .thm q :: .load i :: s.revCode }
  match s.stack with
  | .tm x :: rest =>
    if op == bytes "refl" then return s.emit rest (.refl x)
    if op == bytes "assume" then return s.emit rest (.assume x)
    if op == bytes "betaConv" then return s.emit rest (.betaConv x)
    if op == bytes "defineConst" then
      let .name n :: xs := rest | none
      guard (n != bytes "=" && (s.defs.lookup n).isNone)
      let s := { s with defs := (n, x) :: s.defs }
      return s.emit (.const n (some x) :: xs) (.defineConst n x)
    none
  | .thm i :: .var n t :: rest =>
    guard (op == bytes "absThm")
    return s.emit rest (.absThm n t) [i]
  | .thm j :: .thm i :: rest =>
    let cmd ← if op == bytes "trans" && s.version == 6 then some Cmd.trans
      else if op == bytes "appThm" then some Cmd.appThm
      else if op == bytes "eqMp" then some Cmd.eqMp
      else if op == bytes "deductAntisym" then some Cmd.deductAntisym
      else none
    return s.emit rest cmd [i, j]
  | .thm i :: .cons .nil (.cons pairs .nil) :: rest =>
    guard (op == bytes "subst")
    return s.emit rest (.subst (← replacements pairs)) [i]
  | _ => none

@[expose] def nameBody : Bytes → Bool
  | [34] => true
  | 92 :: b :: rest => [34, 46, 92, 110, 116].contains b && nameBody rest
  | b :: rest => b >= 32 && b != 34 && b != 92 && nameBody rest
  | [] => false

@[expose] def whitespace (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

@[expose] def token (s : Machine) (line : Bytes) : Option Machine := do
  match line with
  | [] | 35 :: _ => return s
  | 34 :: bs =>
    guard (nameBody bs)
    return s.push (.name bs.dropLast)
  | b :: bs =>
    if 48 ≤ b && b ≤ 57 then
      guard (b != 48 || bs.isEmpty)
      guard (bs.all (fun d => 48 ≤ d && d ≤ 57))
      return s.push (.num (line.foldl (fun n d => 10 * n + (d.toNat - 48)) 0))
    proofCmd s line <|> objectCmd s line

@[expose] def finishLine (acc : List Bytes) (rev : Bytes) : List Bytes :=
  let line := (rev.dropWhile whitespace).reverse.dropWhile whitespace
  if line.isEmpty || line.head? == some 35 then acc else line :: acc

@[expose] def linesAux : Bytes → Bytes → List Bytes → List Bytes
  | [], rev, acc => (finishLine acc rev).reverse
  | b :: bs, rev, acc =>
    if b == 10 then linesAux bs [] (finishLine acc rev)
    else linesAux bs (b :: rev) acc

@[expose] def lines (raw : Bytes) : List Bytes := linesAux raw [] []

/-- Only unconditional defining equations register a name for use by later articles.
Conflicting definitions fail before the first command. Other imports remain available
to the axiom rule but cannot change how constants are parsed. -/
@[expose] def registerDef (defs : List (NameId × Term)) (q : Sequent) :
    Option (List (NameId × Term)) := do
  match q with
  | ⟨[], .app (.app (.equal t) (.defined n body)) rhs⟩ =>
    if body = rhs then
      guard (n != bytes "=" && body.wf && body.closedUnder [] && decide (t = body.ty))
      if let some old := defs.lookup n then
        guard (old = body)
        return defs
      return (n, body) :: defs
    return defs
  | _ => return defs

@[expose] def drive (input : List Bytes) (imports : List Sequent) : Option Machine := do
  let defs ← imports.foldlM registerDef []
  match input with
  | v :: op :: rest =>
    if op == bytes "version" then
      guard (v == [53] || v == [54])
      return ← rest.foldlM token { defs, version := if v == [54] then 6 else 5 }
    input.foldlM token { defs }
  | _ => input.foldlM token { defs }

end ArticleText

/-- Parse one command per line. The output still requires semantic kernel checking. -/
@[expose] def parseArticle (raw : List UInt8) (imports : List Sequent := []) : Option (List Cmd) := do
  let s ← ArticleText.drive (ArticleText.lines raw) imports
  return s.revCode.reverse

/-- A v6 article exporting the undischarged hypothesis p ⊢ p. -/
@[expose] def assumptionArticle : List UInt8 :=
  ArticleText.bytes "6\nversion\n\"p\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n0\ndef\nassume\n0\nref\nnil\ncons\n0\nremove\nthm\n"

theorem parse_assumptionArticle :
    let p := Term.var (ArticleText.bytes "p") .bool
    parseArticle assumptionArticle = some [.assume p, .keep 0, .load 0, .thm ⟨[p], p⟩] := by
  rfl

theorem parse_dangling_ref : parseArticle (ArticleText.bytes "2\nref\n") = none := by
  rfl

theorem parse_bad_truth_type :
    parseArticle (ArticleText.bytes "\"HOL4.bool.T\"\nconst\n\"ind\"\ntypeOp\nnil\nopType\nconstTerm\n") = none := by
  rfl

theorem parse_duplicate_hyp :
    parseArticle (ArticleText.bytes "\"p\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n0\ndef\n0\nref\nnil\ncons\ncons\n0\nremove\naxiom\n") = none := by
  rfl

end Aurora.HolMeta
end
