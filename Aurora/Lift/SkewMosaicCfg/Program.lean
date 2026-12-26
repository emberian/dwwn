module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FlatHeap256
public import Aurora.Lift.SkewMosaicCfg.Circuit
public import Aurora.Lift.SkewMosaicCfg.Promotion

/-!
# Code images and control-flow regions

Control flow is a scheduling hint. The PC, bytes and actual successor come
from the running machine, even inside a fused region. An incorrect hint can
shorten a run but cannot authorize a different instruction.
-/

@[expose] public section
set_option autoImplicit false
namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Core.Syntax Aurora.Exec.KeccakDuplexMerkle Aurora.Proof.ProvableCircuit

inductive Tier where
  | fast | base | fallback
  deriving DecidableEq, Repr

inductive Gear where
  | cold | warm | hot (budget : Nat)
  deriving DecidableEq, Repr

inductive Flow where
  | linear (next : Nat)
  | jump (target : Nat)
  | branch (fallthrough target : Nat)
  | fallback
  deriving DecidableEq, Repr

/-- No second instruction language. The words are those actually decoded,
including the decoder mode and any continuation word. -/
structure DecodedInsn where
  pc : Nat
  words : Array UInt64
  flow : Flow
  deriving DecidableEq, Repr

structure Block where
  entry : Nat
  pcs : List Nat
  exit : Flow

/-- One segment per invocation, with an instruction cap even for backedges. -/
structure Plan where
  tier : Tier
  entry : Nat
  pcs : Std.TreeMap Nat Unit
  limit : Nat
  parts : Nat

def pcSet (pcs : List Nat) : Std.TreeMap Nat Unit :=
  pcs.foldl (fun (m : Std.TreeMap Nat Unit) pc => m.insert pc ()) ∅

def fallback (pc : Nat) : Plan := ⟨.fallback, pc, pcSet [pc], 1, 1⟩

def Block.slab (b : Block) : Plan := ⟨.base, b.entry, pcSet b.pcs, b.pcs.length, 1⟩

def Flow.successor : Flow → Option Nat
  | .linear n | .jump n => some n
  | _ => none

def leaders (program : Array DecodedInsn) : Std.TreeMap Nat Unit :=
  program.foldl (fun (m : Std.TreeMap Nat Unit) row => match row.flow with
    | .jump k => m.insert k ()
    | .branch k l => (m.insert k ()).insert l ()
    | _ => m) ∅

/-- Cut before every branch destination, after every transfer, on holes,
and around instructions which require the single-step interpreter. -/
def basicBlocks (program : Array DecodedInsn) : Array Block := Id.run do
  let targets := leaders program
  let mut blocks : Array Block := #[]
  let mut pending : Option Block := none
  for insn in program do
    if let some b := pending then
      if b.exit != .linear insn.pc || targets.contains insn.pc || insn.flow == .fallback then
        blocks := blocks.push { b with pcs := b.pcs.reverse }
        pending := none
    if insn.flow != .fallback then
      let prev := pending.getD ⟨insn.pc, [], insn.flow⟩
      pending := some ⟨prev.entry, insn.pc :: prev.pcs, insn.flow⟩
  if let some b := pending then
    blocks := blocks.push { b with pcs := b.pcs.reverse }
  return blocks

/-- Recognize a forward, single-join diamond or a two-trip unrolling
of a loop with a conditional latch. Check both arms before fusion.
Actual dispatch stops immediately on an exit from the fused set. -/
def fuse (blocks : Std.TreeMap Nat Block) (head : Block) : Option Plan := do
  let .branch left right := head.exit | none
  if right == head.entry && left != right then
    return ⟨.fast, head.entry, pcSet head.pcs, 2 * head.pcs.length, 2⟩
  guard (left != right && head.entry < left && head.entry < right)
  let a ← blocks[left]?
  let b ← blocks[right]?
  let join ← a.exit.successor
  guard (b.exit.successor == some join && left < join && right < join)
  return ⟨.fast, head.entry, pcSet (head.pcs ++ a.pcs ++ b.pcs),
    head.pcs.length + max a.pcs.length b.pcs.length, 2⟩

structure SkewMosaicCfgBook where
  image : Array DecodedInsn
  index : Std.TreeMap Nat Nat
  slabs : Std.TreeMap Nat Plan
  candidates : Array Plan
  slots : Std.TreeMap Nat Nat

/-- Compilation is total on empty, sparse, malformed and disconnected images.
Each array is scanned in input order. Duplicate PCs select the last row.
The full image is retained for fallback, even when no block can be made. -/
def partitionProgramToSkewBook (program : Array DecodedInsn) : SkewMosaicCfgBook :=
  let blocks := basicBlocks program
  let byPc := blocks.foldl (fun (m : Std.TreeMap Nat Block) b => m.insert b.entry b) ∅
  let fast := blocks.filterMap (fuse byPc)
  ⟨program, program.zipIdx.foldl (fun (m : Std.TreeMap Nat Nat) p => m.insert p.1.pc p.2) ∅,
    byPc.map (fun _ block => Block.slab block), fast,
    fast.zipIdx.foldl (fun (m : Std.TreeMap Nat Nat) p => m.insert p.1.entry p.2) ∅⟩

variable (b : SkewMosaicCfgBook)

def warmPlan (pc : Nat) : Plan :=
  match b.slabs[pc]? with
  | some slab => if slab.tier == .base then slab else fallback pc
  | none => fallback pc

def promote? (pc budget : Nat) : Option Plan := do
  let slot ← b.slots[pc]?
  let candidate ← b.candidates[slot]?
  let ticket ← installHot? pc slot candidate.parts budget
  let registered ← b.candidates[ticket.slot]?
  if registered.entry = ticket.entry ∧ registered.tier = .fast then some registered else none

def dispatch (gear : Gear) (pc : Nat) : Plan :=
  match gear with
  | .cold => fallback pc
  | .warm => warmPlan b pc
  | .hot budget => (promote? b pc budget).getD (warmPlan b pc)

theorem cold_universal (pc : Nat) : dispatch b .cold pc = fallback pc := rfl

theorem unregistered_fallback (pc : Nat) (h : b.slabs[pc]? = none)
    (g : b.slots[pc]? = none) (gear : Gear) : dispatch b gear pc = fallback pc := by
  cases gear <;> simp [dispatch, warmPlan, promote?, h, g]

theorem promotion_certified {pc budget : Nat} {p : Plan} (h : promote? b pc budget = some p) :
    ∃ slot candidate ticket, b.slots[pc]? = some slot ∧ b.candidates[slot]? = some candidate ∧
      Promotion.Certified pc slot candidate.parts budget ticket ∧
      b.candidates[ticket.slot]? = some p ∧ p.entry = ticket.entry ∧ p.tier = .fast := by
  simp only [promote?, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨slot, hs, candidate, hc, ticket, ht, registered, hr, h⟩ := h
  split at h
  · rename_i valid
    cases h
    exact ⟨slot, candidate, ticket, hs, hc, installHot?_sound ht, hr, valid⟩
  · cases h

/-- Even a hand-assembled book cannot substitute a long path for the
universal one-instruction fallback. -/
theorem fallback_exact (gear : Gear) (pc : Nat)
    (h : (dispatch b gear pc).tier = .fallback) :
    dispatch b gear pc = fallback pc := by
  have warm : (warmPlan b pc).tier = .fallback → warmPlan b pc = fallback pc := by
    unfold warmPlan
    cases b.slabs[pc]? with
    | none => exact fun _ => rfl
    | some block =>
      cases ht : block.tier <;> simp [ht]
  cases gear with
  | cold => rfl
  | warm => exact warm h
  | hot budget =>
    simp only [dispatch] at h ⊢
    cases hp : promote? b pc budget with
    | none => rw [hp] at h; exact warm h
    | some p =>
      rw [hp] at h
      obtain ⟨_, _, _, _, _, _, _, _, tier⟩ := promotion_certified b hp
      change p.tier = .fallback at h
      rw [tier] at h
      cases h

/-! ## Authenticated code reads -/

/-- Domain, PC, word count and all raw words. Tree positions and architectural
PCs are distinct for variable instruction lengths and sparse images. -/
def codeLeaf (pc : Nat) (words : Array UInt64) : Hash256 :=
  keccakLeafHash256 (#[0x434647, UInt64.ofNat pc, UInt64.ofNat words.size] ++ words)

def codeLeaves : Array Hash256 :=
  Array.ofFn fun (i : Fin (2 ^ circuitDepth b.image.size)) =>
    match b.image[i.val]? with
    | none => zeroHash256
    | some row => codeLeaf row.pc row.words

def imageRoot : Hash256 := (buildMerkleTree256 (codeLeaves b)).root

def readIndex (pc : Nat) : Nat := b.index.getD pc b.image.size

/-- Even a stale index cannot authenticate an instruction at another PC. -/
def readCode (pc : Nat) (words : Array UInt64) : Bool :=
  match b.image[readIndex b pc]? with
  | none => false
  | some row => pc < 2^64 && pc == row.pc && words == row.words

def codePath (pc : Nat) : List MerkleStep256 :=
  extractMerklePath256 (buildMerkleTree256 (codeLeaves b)) (readIndex b pc)

def authenticatedRead (root : Hash256) (pc : Nat) (words : Array UInt64) : Bool :=
  readCode b pc words && verifyMerklePath256 keccakCompress256 (codeLeaf pc words)
    root (codePath b pc)

/-- For synthesis with the complete local image, the indexed comparison
suffices. A verifier can independently check the path against the pinned root. -/
theorem readCode_authenticated {pc : Nat} {words : Array UInt64} (h : readCode b pc words = true) :
    authenticatedRead b (imageRoot b) pc words = true := by
  unfold authenticatedRead
  rw [h, Bool.true_and]
  unfold readCode at h
  cases hr : b.image[readIndex b pc]? with
  | none => rw [hr] at h; cases h
  | some row =>
    rw [hr] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hi : readIndex b pc < b.image.size := by
      by_cases lt : readIndex b pc < b.image.size
      · exact lt
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt lt)] at hr; cases hr
    have sz : (codeLeaves b).size = 2 ^ circuitDepth b.image.size := by
      simp only [codeLeaves, Array.size_ofFn]
    have hi' : readIndex b pc < (codeLeaves b).size := by
      rw [sz]; exact Nat.lt_of_lt_of_le hi (circuitDepth_fits _)
    have hv := extractMerklePath256_verifies (codeLeaves b) _ _ sz hi'
    have hl : (codeLeaves b)[readIndex b pc] = codeLeaf pc words := by
      simp only [codeLeaves, Array.getElem_ofFn, hr]
      rw [h.1.2, h.2]
    rw [hl] at hv
    exact hv

end Aurora.Lift.SkewMosaicCfg
end
