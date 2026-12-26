module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Constraints
public import Aurora.Exec.CircuitDynamic

/-! # Filling the private wires of a book

A `BookWitness` is the prover's data: a refutation trace, the hidden nodes and
the choices of the two tapes. `BookStatement.assign` computes every wire from
it. Nothing here is trusted. `proveCircuitDynamic384` evaluates the rows on
the result and returns nothing when one fails, so a wrong choice, or a bug in
this file, is a refusal to prove.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.MicroKernel.AuroracMicro

/-- One general conversion step. Entry numbers are positions in the whole
table: nodes first, then unfoldings, foldings and earlier steps. -/
inductive ConvChoice where
  | symm (entry : Nat)
  | trans (first second : Nat)
  | cong (left right : Nat) (entries : List Nat)
  deriving DecidableEq, Repr, Inhabited

structure BookWitness where
  refutation : List LratStep
  hidden : List ArenaNode24
  /-- Operator node and result node of every folding. -/
  foldings : List (Nat × Nat)
  conversion : List ConvChoice
  /-- Rule instance of every derivation step and the steps of its premises. -/
  derivation : List (Nat × List Nat)

private def put (w : Array W) (i : Nat) (v : W) : Array W := w.setIfInBounds i v

/-- A one-hot block with its index wire. -/
private def putHot (w : Array W) (ix : Nat → Nat) (x j : Nat) : Array W :=
  put (put w (ix j) F.one) x (embNat j)

private def putBits (w : Array W) (ix : Nat → Nat) (n : Nat) (b : Nat → Bool) : Array W :=
  (List.range n).foldl (fun w k => put w (ix k) (bit (b k))) w

private def fillRup (B : RupBounds) (cnf : CnfFormula) (trace : List LratStep) (w : Array W) :
    Array W := Id.run do
  let m := 2 * B.vars
  let word := fun (b : Array Bool) => pack (fun k => b.getD k false) 0 m
  let read := fun (cl : CnfClause) => Array.ofFn fun j : Fin m => maskOf cl j.val
  let mut db := (cnf.map read).toArray
  let mut w := w
  let mut s := 0
  for step in trace do
    let new := read step.newClause
    w := putBits w (B.nc 0 s) m (fun j => new.getD j false)
    let mut units := Array.ofFn fun j : Fin m => new.getD (negIx j.val) false
    -- A repeated hint changes nothing, so short steps start by repeating one.
    let first := step.hints.headD 0
    let hints := List.replicate (B.hints - step.hints.length) first ++ step.hints
    let mut h := 0
    for i in hints do
      let clause := db.getD i #[]
      let before := units
      let left := Array.ofFn fun j : Fin m =>
        clause.getD j.val false && !before.getD (negIx j.val) false
      units := Array.ofFn fun j : Fin m => before.getD j.val false || left.getD j.val false
      w := putHot w (B.sel 0 s h) (B.xi 0 s h) i
      w := put w (B.tp 0 s h i) (word clause)
      w := putBits w (B.dbit 0 s h) m (fun j => clause.getD j false)
      w := putBits w (B.rr 0 s h) m (fun j => left.getD j false)
      let after := units
      w := putBits w (B.uu 0 s h) m (fun j => after.getD j false)
      w := put w (B.yy 0 s h) (embNat ((left.toList.findIdx? id).getD 0))
      h := h + 1
    db := db.push new
    s := s + 1
  return w

/-- The numeric content of every node, by handle. -/
private abbrev Parts := Array (Sh × Nat × Nat × Nat × Nat)

private def kidOf (x : Sh × Nat × Nat × Nat × Nat) : Nat → Nat
  | 0 => x.2.2.1
  | 1 => x.2.2.2.1
  | _ => x.2.2.2.2

private def fillArena (A : ArenaBounds) (o : Nat) (parts : Parts) (w : Array W) : Array W := Id.run do
  let mut w := w
  let mut words : Array W := #[]
  let mut i := 0
  for x in parts do
    let (sh, q, a, b, c) := x
    let sel := fun k => decide (k = sh.code)
    w := putHot w (A.sel o i) (A.shp o i) sh.code
    w := putBits w (A.pay o i) A.pbits q.testBit
    for j in List.range 3 do
      let h := kidOf x j
      w := putBits w (A.hnd o i j) A.hbits h.testBit
      w := putBits w (A.lt o i j) A.hbits (fun k => ltB h.testBit i.testBit (k+1))
    let code := codeOf A sel q.testBit a.testBit b.testBit c.testBit
    w := put w (A.hd o i) (headOf A sel q.testBit)
    w := put w (A.cd o i) code
    let mut k := 0
    for earlier in words do
      w := put w (A.inv o k i) (invW (F.add earlier code))
      k := k + 1
    words := words.push code
    i := i + 1
  return w

private def headWord (A : ArenaBounds) (x : Sh × Nat × Nat × Nat × Nat) : W :=
  headOf A (fun k => decide (k = x.1.code)) x.2.1.testBit

private def fillTape (T : TapeShape) (o : Nat) (parts : Parts) (foldings : List (Nat × Nat))
    (steps : List ConvChoice) (w : Array W) : Array W := Id.run do
  let node := fun i => parts.getD i (.hom, 0, 0, 0, 0)
  let head := fun i => headWord T.arena (node i)
  let mut table : Array (Nat × Nat) := (List.range T.C).toArray.map T.constPair
  let mut w := w
  let mut p := 0
  for (l, r) in foldings do
    let x := kidOf (node l) 0
    let y := kidOf (node l) 1
    let picks := [l, x, y, r]
    let mut s := 0
    for i in picks do
      w := putHot w (T.ps o p s) (T.px o p s) i
      s := s + 1
    w := put w (T.pt o p 0 l) (head l)
    w := put w (T.pt o p 1 l) (embNat x)
    w := put w (T.pt o p 2 l) (embNat y)
    w := put w (T.pt o p 3 x) (head x)
    w := put w (T.pt o p 4 y) (head y)
    w := put w (T.pt o p 5 r) (head r)
    let a := (node x).2.1
    let b := (node y).2.1
    let c := (node r).2.1
    w := putBits w (T.pb o p 0) 64 a.testBit
    w := putBits w (T.pb o p 1) 64 b.testBit
    w := putBits w (T.pb o p 2) 64 c.testBit
    match T.prims.getD p .mul with
    | .add => w := putBits w (T.pb o p 3) 64 (fun k => carryB a.testBit b.testBit (k+1))
    | .sub => w := putBits w (T.pb o p 3) 64 (fun k => carryB c.testBit b.testBit (k+1))
    | _ => pure ()
    w := put w (TapeShape.pr o p) (pairW l r)
    table := table.push (l, r)
    p := p + 1
  let mut t := 0
  for step in steps do
    let at_ := fun e => table.getD e (0, 0)
    let (kind, l, r, mid, reads) : Nat × Nat × Nat × Nat × List Nat := match step with
      | .symm i => (0, (at_ i).2, (at_ i).1, 0, [i])
      | .trans i j => (1, (at_ i).1, (at_ j).2, (at_ i).2, [i, j])
      | .cong l r is => (2, l, r, 0, is)
    w := putHot w (T.ss o t 0) (T.sx o t 0) l
    w := putHot w (T.ss o t 1) (T.sx o t 1) r
    w := putHot w (T.ss o t 2) (T.sx o t 2) mid
    w := putHot w (T.kd o t) (T.kx o t) kind
    w := put w (T.st o t 0 l) (head l)
    w := put w (T.st o t 1 r) (head r)
    for j in List.range 3 do
      w := put w (T.st o t (2+j) l) (embNat (kidOf (node l) j))
      w := put w (T.st o t (5+j) r) (embHi (kidOf (node r) j))
      -- An unused slot reads entry zero, the reflexivity of node zero.
      let e := reads.getD j 0
      w := putHot w (T.es o t j) (T.ex o t j) e
      if T.C ≤ e then
        w := put w (T.et o t j (e - T.C)) (pairW (at_ e).1 (at_ e).2)
    w := put w (TapeShape.pr o (T.P + t)) (pairW l r)
    table := table.push (l, r)
    t := t + 1
  return w

private def fillDeriv (S : DerivShape) (o : Nat) (steps : List (Nat × List Nat)) (w : Array W) :
    Array W := Id.run do
  let mut w := w
  let mut concls : Array Nat := #[]
  let mut s := 0
  for (k, prems) in steps do
    let concl := (S.inst k).concl
    w := putHot w (S.is o s) (S.ix o s) k
    w := put w (DerivShape.cw o s) (embNat (concl + 1))
    for j in List.range 3 do
      -- Entry zero stands for an absent premise.
      match prems[j]? with
      | none => w := putHot w (S.es o s j) (S.ex o s j) 0
      | some e =>
        w := putHot w (S.es o s j) (S.ex o s j) (e + 1)
        w := put w (S.et o s j e) (embNat (concls.getD e 0 + 1))
    concls := concls.push concl
    s := s + 1
  return w

namespace BookStatement

variable (S : BookStatement)

/-- The wires a witness determines. -/
def assign (x : BookWitness) : Array W :=
  let parts : Parts := ((S.goal.arena.nodes.toList ++ x.hidden).map fun nd =>
    (nodeParts nd).getD (.hom, 0, 0, 0, 0)).toArray
  let core := fillDeriv S.deriv S.derivAt x.derivation <|
    fillTape S.tape S.tapeAt parts x.foldings x.conversion <|
    fillArena S.arena S.arenaAt parts <|
    fillRup S.rup S.cnf x.refutation <|
    Array.replicate S.bindingAt F.zero
  core ++ S.bindings

end BookStatement

end Aurora.Lithium.ZkCircuit
end
