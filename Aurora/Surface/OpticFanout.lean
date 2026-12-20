module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsr
public import Aurora.Exec.CatgradGraph

set_option autoImplicit false

@[expose] public section

namespace Aurora.Surface.OpticVerifier

open Aurora.Exec.OpenHypergraph

variable {R : Type}

namespace Fanout

/-- Allocate one wire per use, in gate argument order and then result order.
An empty cursor rejects reads before a definition, including self-dependence. -/
def takeUses (next : Array (Option Nat)) (ports : List Nat) :
    Option (List Nat × Array (Option Nat)) := do
  let mut cursor := next
  let mut rev := []
  for w in ports do
    let p ← cursor[w]?.join
    rev := p :: rev
    cursor := cursor.setIfInBounds w (some (p + 1))
  return (rev.reverse, cursor)

/-- Keep original producer IDs. Give a multiply read wire a contiguous block
of fresh targets immediately after its definition. Single uses keep their ID,
and drops get a nullary-output copy. The input boundary acts as the first
producer, so free variables and bound terms have identical sharing semantics.
The histogram, cursor pass and CSR packing each take linear work. -/
def insertCopies (g : DiffGraph R) : Option (DiffGraph R) := do
  guard (hgValid g)
  let demand := wireCounts g.w.size (wireReaders g)
  let mut cursor : Array (Option Nat) := Array.replicate g.w.size none
  let mut edges : Array (DiffHgOp R × List Nat × List Nat) := #[]
  let mut fresh := g.w.size
  let inputs := g.s.table.toList
  for row in none :: (hgEdges g).map some do
    if let some e := row then
      guard (gateShaped e)
      let (args, next) ← takeUses cursor e.2.1
      cursor := next
      edges := edges.push (e.1, args, e.2.2)
    let targets := (row.map fun e => e.2.2).getD inputs
    for w in targets do
      guard (cursor.getD w none).isNone
      let k := demand.getD w 0
      cursor := cursor.setIfInBounds w (some (if k == 1 then w else fresh))
      if k != 1 then
        edges := edges.push (.copy k, [w], List.range' fresh k)
        fresh := fresh + k
  let (outputs, _) ← takeUses cursor g.t.table.toList
  return packHg fresh inputs outputs edges.toList

end Fanout

/-- Normalize a topologically ordered CSR graph before reverse compilation.
Reject malformed rows, duplicate writers and missing producers. -/
def explicitCopies (g : DiffGraph R) : Option (DiffGraph R) := do
  let h ← Fanout.insertCopies g
  if monogamousHypergraphOk h then some h else none

theorem explicitCopies_monogamous {g h : DiffGraph R} (ok : explicitCopies g = some h) :
    monogamousHypergraphOk h = true := by
  unfold explicitCopies at ok
  obtain ⟨h', _, he⟩ := Option.bind_eq_some_iff.mp ok
  split at he
  · cases Option.some.inj he
    assumption
  · contradiction

end Aurora.Surface.OpticVerifier

end
