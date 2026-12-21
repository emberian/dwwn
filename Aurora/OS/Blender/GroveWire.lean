module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.Decomposition
public import Aurora.Exec.KeccakBytes

/-!
# A concrete digest and a line protocol for Grove replicas

`digest` instantiates the digest parameter of `GroveCalculus` with Keccak-384
of the block key. `run` answers one request: which blocks a replica holding
the given blocks admits, which edges are live in its graph, and where the
decomposition places each vertex. The `aurora-grove` executable is `run` on
standard input, so a host program takes these three decisions from here
instead of computing them again.

A request line names a block's predecessors by the index of an earlier line.
The driver replaces each index by the digest of the block it built there. A
client therefore never supplies a digest, and cannot describe a pointer to a
block it has not shown.

    E <author> <grant> <remove> <uid> <parent> <position> <child> <pred>...
    R <author> <grant> <pred>...

The reply has one line `A <index> <0|1>` per block, one line
`L <uid> <parent> <position> <child>` per live edge and one line
`P <vertex> <placement>` per vertex of the live graph.
-/

@[expose] public section

namespace Aurora.OS.BlenderGrove.GroveWire

open Aurora.Exec.KeccakDuplexMerkle (keccak384Bytes)

/-- The block key as decimal fields separated by commas. -/
def keyText (b : GroveBlock) : String :=
  ",".intercalate (b.key.map toString)

/-- Keccak-384 of the block key, read as one number. -/
def digest (b : GroveBlock) : Nat :=
  let d := keccak384Bytes (keyText b).toUTF8
  [d.w5, d.w4, d.w3, d.w2, d.w1, d.w0].foldl (fun acc w => acc * 2 ^ 64 + w.toNat) 0

/-- Each block is hashed once, when it is built. Later questions about
its digest are answered from the table. -/
def lookupDigest (table : List (GroveBlock × Nat)) (b : GroveBlock) : Nat :=
  match table.find? fun p => p.1 == b with
  | some p => p.2
  | none => digest b

/-- The table is a cache: it does not change the digest function. -/
theorem lookupDigest_eq {table : List (GroveBlock × Nat)}
    (h : ∀ p ∈ table, p.2 = digest p.1) : lookupDigest table = digest := by
  funext b
  unfold lookupDigest
  cases hf : table.find? (fun p => p.1 == b) with
  | none => rfl
  | some p =>
    have found := List.find?_some hf
    have hb : p.1 = b := beq_iff_eq.mp found
    rw [← hb]
    exact h p (List.mem_of_find?_eq_some hf)

/-- The digests of the blocks built at the given earlier lines. -/
def predDigests (built : Array (GroveBlock × Nat)) (indices : List Nat) : Option (List Nat) :=
  indices.mapM fun k => built[k]?.map (·.2)

def parseLine (built : Array (GroveBlock × Nat)) (line : String) : Option GroveBlock :=
  match (line.splitOn " ").filter (· ≠ "") with
  | "E" :: fields =>
    match fields.mapM String.toNat? with
    | some (author :: grant :: remove :: uid :: parent :: position :: child :: indices) =>
      (predDigests built indices).map fun preds =>
        ⟨author, .edit ⟨⟨uid, parent, position, child⟩, remove != 0, grant⟩, preds⟩
    | _ => none
  | "R" :: fields =>
    match fields.mapM String.toNat? with
    | some (author :: grant :: indices) =>
      (predDigests built indices).map fun preds => ⟨author, .revoke grant, preds⟩
    | _ => none
  | _ => none

/-- Extend the table by one parsed line. -/
def parseStep (built : Array (GroveBlock × Nat)) (line : String) :
    Option (Array (GroveBlock × Nat)) :=
  (parseLine built line).map fun b => built.push (b, digest b)

def parse (input : String) : Option (Array (GroveBlock × Nat)) :=
  ((input.splitOn "\n").filter (· ≠ "")).foldlM parseStep #[]

private theorem foldlM_parseStep_table :
    ∀ (lines : List String) (acc built : Array (GroveBlock × Nat)),
      (∀ p ∈ acc.toList, p.2 = digest p.1) → lines.foldlM parseStep acc = some built →
      ∀ p ∈ built.toList, p.2 = digest p.1
  | [], acc, built, inv, h => by
    cases h
    exact inv
  | line :: lines, acc, built, inv, h => by
    rw [List.foldlM_cons] at h
    cases hs : parseStep acc line with
    | none => rw [hs] at h; cases h
    | some acc' =>
      rw [hs] at h
      refine foldlM_parseStep_table lines acc' built ?_ h
      unfold parseStep at hs
      cases hl : parseLine acc line with
      | none => rw [hl] at hs; cases hs
      | some b =>
        rw [hl] at hs
        cases hs
        intro p hp
        rw [Array.toList_push] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inv p hp
        · cases List.mem_singleton.mp hp
          rfl

/-- Every entry of a parsed table carries the digest of its block. -/
theorem parse_table {input : String} {built : Array (GroveBlock × Nat)}
    (h : parse input = some built) : ∀ p ∈ built.toList, p.2 = digest p.1 :=
  foldlM_parseStep_table _ #[] built (fun _ hp => by cases hp) h

def placementText : GroveIndex.Placement → String
  | .orphan => "orphan"
  | .ordinary => "ordinary"
  | .shared => "shared"
  | .unicycle uid => s!"unicycle {uid}"

/-- The decisions a host needs, for the replica holding exactly `store`. -/
def reportLines (H : GroveBlock → Nat) (store : List GroveBlock) : List String :=
  let admitted := admittedBlocks H store
  let live := (effectiveGraph H store).liveEdges
  let index := GroveIndex.build live
  let vertices := (live.flatMap fun e => [e.parent, e.child]).eraseDups
  store.zipIdx.map (fun p => s!"A {p.2} {if p.1 ∈ admitted then 1 else 0}") ++
    live.map (fun e => s!"L {e.uid} {e.parent} {e.position} {e.child}") ++
    vertices.map (fun v => s!"P {v} {placementText (index.placement v)}")

def report (built : Array (GroveBlock × Nat)) : String :=
  "\n".intercalate (reportLines (lookupDigest built.toList) (built.toList.map (·.1))) ++ "\n"

/-- What the executable prints for a parsed request is computed with the
Keccak digest itself. -/
theorem report_eq {input : String} {built : Array (GroveBlock × Nat)}
    (h : parse input = some built) :
    report built = "\n".intercalate (reportLines digest (built.toList.map (·.1))) ++ "\n" := by
  rw [report, lookupDigest_eq (parse_table h)]

def run (input : String) : String :=
  match parse input with
  | some built => report built
  | none => "X malformed request\n"

end Aurora.OS.BlenderGrove.GroveWire

end
