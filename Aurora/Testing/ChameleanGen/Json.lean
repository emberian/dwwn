module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Testing.ChameleanGen

/-! ## 1. Pure Zero-Dependency Arbitrary-Precision JSON Codec -/

inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jInt  (n : Int)
  | jStr  (s : String)
  | jArr  (xs : List JsonVal)
  | jObj  (kvs : List (String × JsonVal))
  deriving Inhabited

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def escapeJsonChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let code := c.toNat
    if code < 32 then
      let h1 := hexDigit (code / 16)
      let h0 := hexDigit (code % 16)
      s!"\\u00{h1}{h0}"
    else
      String.singleton c

def escapeJsonStr (s : String) : String :=
  let body := s.toList.foldl (fun acc c => acc ++ escapeJsonChar c) ""
  "\"" ++ body ++ "\""

def renderJsonFuel : Nat → JsonVal → String
  | 0, _ => "null"
  | _ + 1, .jNull => "null"
  | _ + 1, .jBool true => "true"
  | _ + 1, .jBool false => "false"
  | _ + 1, .jInt n => toString n
  | _ + 1, .jStr s => escapeJsonStr s
  | fuel + 1, .jArr xs => "[" ++ ",".intercalate (xs.map (renderJsonFuel fuel)) ++ "]"
  | fuel + 1, .jObj kvs =>
    let parts := kvs.map fun p => escapeJsonStr p.1 ++ ":" ++ renderJsonFuel fuel p.2
    "{" ++ ",".intercalate parts ++ "}"

def JsonVal.render (v : JsonVal) : String :=
  renderJsonFuel 256 v

/-- Share the bounded JSON renderer with diagnostics. -/
instance : Repr JsonVal where
  reprPrec v _ := Std.Format.text v.render

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if isSpace c then skipWs cs else c :: cs

private def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseJsonStrAux : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: esc :: rest, acc =>
    match esc with
    | '"'  => parseJsonStrAux fuel rest ('"' :: acc)
    | '\\' => parseJsonStrAux fuel rest ('\\' :: acc)
    | '/'  => parseJsonStrAux fuel rest ('/' :: acc)
    | 'n'  => parseJsonStrAux fuel rest ('\n' :: acc)
    | 'r'  => parseJsonStrAux fuel rest ('\r' :: acc)
    | 't'  => parseJsonStrAux fuel rest ('\t' :: acc)
    | 'b'  => parseJsonStrAux fuel rest (Char.ofNat 8 :: acc)
    | 'f'  => parseJsonStrAux fuel rest (Char.ofNat 12 :: acc)
    | 'u'  =>
      match rest with
      | a :: b :: c :: d :: tl =>
        match hexVal a, hexVal b, hexVal c, hexVal d with
        | some va, some vb, some vc, some vd =>
          let code := va * 4096 + vb * 256 + vc * 16 + vd
          parseJsonStrAux fuel tl (Char.ofNat code :: acc)
        | _, _, _, _ => none
      | _ => none
    | _ => none
  | fuel + 1, c :: rest, acc => parseJsonStrAux fuel rest (c :: acc)

private def parseNatDigits : List Char → Nat → Bool → Option (Nat × List Char)
  | [], acc, true => some (acc, [])
  | [], _, false => none
  | c :: cs, acc, seen =>
    if isDigit c then
      parseNatDigits cs (acc * 10 + (c.toNat - '0'.toNat)) true
    else if seen then
      some (acc, c :: cs)
    else
      none

private def parseJsonInt (cs : List Char) : Option (Int × List Char) :=
  match cs with
  | '-' :: rest =>
    match parseNatDigits rest 0 false with
    | some (n, tl) => some (-(Int.ofNat n), tl)
    | none => none
  | _ =>
    match parseNatDigits cs 0 false with
    | some (n, tl) => some (Int.ofNat n, tl)
    | none => none

private def parseJsonFuel : Nat → List Char → Option (JsonVal × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => none
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.jNull, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.jBool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.jBool false, rest)
    | '"' :: rest =>
      match parseJsonStrAux (rest.length + 1) rest [] with
      | some (s, tl) => some (.jStr s, tl)
      | none => none
    | '[' :: rest => parseJsonArr fuel (skipWs rest) []
    | '{' :: rest => parseJsonObj fuel (skipWs rest) []
    | c :: rest =>
      if c == '-' || isDigit c then
        match parseJsonInt (c :: rest) with
        | some (n, tl) => some (.jInt n, tl)
        | none => none
      else
        none
where
  parseJsonArr : Nat → List Char → List JsonVal → Option (JsonVal × List Char)
    | 0, _, _ => none
    | _, ']' :: rest, acc => some (.jArr acc.reverse, rest)
    | fuel + 1, cs, acc =>
      match parseJsonFuel fuel cs with
      | none => none
      | some (v, tl) =>
        match skipWs tl with
        | ',' :: more => parseJsonArr fuel (skipWs more) (v :: acc)
        | ']' :: more => some (.jArr (v :: acc).reverse, more)
        | _ => none
  parseJsonObj : Nat → List Char → List (String × JsonVal) → Option (JsonVal × List Char)
    | 0, _, _ => none
    | _, '}' :: rest, acc => some (.jObj acc.reverse, rest)
    | fuel + 1, '"' :: rest, acc =>
      match parseJsonStrAux (rest.length + 1) rest [] with
      | none => none
      | some (k, tl1) =>
        match skipWs tl1 with
        | ':' :: tl2 =>
          match parseJsonFuel fuel (skipWs tl2) with
          | none => none
          | some (v, tl3) =>
            match skipWs tl3 with
            | ',' :: more => parseJsonObj fuel (skipWs more) ((k, v) :: acc)
            | '}' :: more => some (.jObj ((k, v) :: acc).reverse, more)
            | _ => none
        | _ => none
    | _, _, _ => none

def parseJson (s : String) : Option JsonVal :=
  let cs := s.toList
  let fuel := cs.length * 4 + 32
  match parseJsonFuel fuel cs with
  | some (v, rest) =>
    match skipWs rest with
    | [] => some v
    | _ => none
  | none => none

def JsonVal.getField? (key : String) : JsonVal → Option JsonVal
  | .jObj kvs =>
    match kvs.find? (fun p => p.1 == key) with
    | some (_, v) => some v
    | none => none
  | _ => none

def JsonVal.asStr? : JsonVal → Option String
  | .jStr s => some s
  | _ => none

def JsonVal.asBool? : JsonVal → Option Bool
  | .jBool b => some b
  | _ => none

def JsonVal.asInt? : JsonVal → Option Int
  | .jInt n => some n
  | .jStr s =>
    match parseJsonInt s.toList with
    | some (n, []) => some n
    | _ => none
  | _ => none

def JsonVal.asNat? (v : JsonVal) : Option Nat :=
  match v.asInt? with
  | some n => if 0 ≤ n then some n.toNat else none
  | none => none

def JsonVal.asArr? : JsonVal → Option (List JsonVal)
  | .jArr xs => some xs
  | _ => none

def JsonVal.asUInt64? (v : JsonVal) : Option UInt64 :=
  match v.asNat? with
  | some n => some (UInt64.ofNat n)
  | none => none

def parseNatArg (s : String) : Option Nat :=
  match parseNatDigits s.toList 0 false with
  | some (n, []) => some n
  | _ => none

end Aurora.Testing.ChameleanGen

end
