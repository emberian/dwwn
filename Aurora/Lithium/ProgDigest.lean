module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ConeBase

/-!
# Editing the program of an existing refinement

An outline observes its own implementation as well as the contracts read by
its proof. The implementation is a surface term, including binders and both
branches. Comparing only a lowered result could miss a change to an untaken
branch whose verification conditions still matter. A matching digest always
requires a structural comparison before we reuse a proof.
-/

@[expose] public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Surface.Core

namespace ProgramDigest

/-- Each node starts with its sort and constructor index. Field order is significant.
Constructor indices belong to this syntax version, so this is a local cache key. -/
def node (family : UInt64) (tag : Nat) (fields : List UInt64) : UInt64 :=
  fields.foldl (fun h w => mixDigest64 (h ^^^ w)) (mixDigest64 (family + UInt64.ofNat tag))

def binder (name : String) : UInt64 :=
  let bs := name.toUTF8.data
  bs.foldl (fun h b => mixDigest64 (h ^^^ b.toUInt64)) (mixSpecNat bs.size)

def ty (t : SurfTy) : UInt64 :=
  node 0x100 t.ctorIdx (match t with
    | .unit | .bool | .word64 | .addr | .cap => []
    | .alg r | .upNeg r => [UInt64.ofNat r.ctorIdx]
    | .sum a b | .prod a b | .coCut a b => [ty a, ty b]
    | .downPos a => [ty a])

def expr (e : SurfExpr) : UInt64 :=
  node 0x200 e.ctorIdx (match e with
    | .litUnit => []
    | .litBool b => [if b then 1 else 0]
    | .litWord64 w | .litAddr w | .litGf64 w => [w]
    | .litGf192 a b c => [a, b, c]
    | .litFp61 n => [mixSpecNat n]
    | .litCap n b r => [mixSpecNat n, mixSpecNat b, r.toUInt64]
    | .var x | .consumeUniq x | .readCell x => [binder x]
    | .bvBin op a b => [UInt64.ofNat op.ctorIdx, expr a, expr b]
    | .ringBin op a b => [UInt64.ofNat op.ctorIdx, expr a, expr b]
    | .ult64 a b | .pair a b | .virtAdd a b | .virtMul a b => [expr a, expr b]
    | .wordToAddr x | .virtLift x | .forceVirt x | .ringNeg x => [expr x]
    | .addrOffset x off => [expr x, off]
    | .ringScale k x => [mixSpecNat k, expr x]
    | .gf64Scale k x => [k, expr x]
    | .inl x b => [expr x, ty b]
    | .inr a x => [ty a, expr x])

def program (t : SurfTerm) : UInt64 :=
  node 0x300 t.ctorIdx (match t with
    | .ret e => [expr e]
    | .letPhi n a rhs k => [binder n, ty a, program rhs, program k]
    | .letInfer n e k => [binder n, expr e, program k]
    | .letNeed n g s a e k =>
      [binder n, UInt64.ofNat g.ctorIdx, UInt64.ofNat s.ctorIdx, ty a, expr e, program k]
    | .shiftCommit h tag n g s a e k =>
      [h.tagWord, tag, binder n, UInt64.ofNat g.ctorIdx, UInt64.ofNat s.ctorIdx,
       ty a, expr e, program k]
    | .ifMux c t₁ t₂ => [expr c, program t₁, program t₂]
    | .capLoad b sp cap addr width x g k =>
      [mixSpecNat b, mixSpecNat sp, expr cap, expr addr, mixSpecNat width,
       binder x, UInt64.ofNat g.ctorIdx, program k]
    | .capStore b sp cap addr val width k =>
      [mixSpecNat b, mixSpecNat sp, expr cap, expr addr, expr val, mixSpecNat width, program k]
    | .parkCut slot gen tag neg pos =>
      [mixSpecNat slot, mixSpecNat gen, mixSpecNat tag, ty neg, expr pos]
    | .fillCut half plug x y gx gy k =>
      [expr half, expr plug, binder x, binder y, UInt64.ofNat gx.ctorIdx,
       UInt64.ofNat gy.ctorIdx, program k]
    | .squeezeChallenge r tag n g k =>
      [ty r, tag, binder n, UInt64.ofNat g.ctorIdx, program k]
    | .bridgeCut r s e x y gx gy k =>
      [ty r, ty s, expr e, binder x, binder y, UInt64.ofNat gx.ctorIdx,
       UInt64.ofNat gy.ctorIdx, program k]
    | .letPair e x y gx gy k =>
      [expr e, binder x, binder y, UInt64.ofNat gx.ctorIdx, UInt64.ofNat gy.ctorIdx, program k]
    | .caseSum e x gx l y gy r =>
      [expr e, binder x, UInt64.ofNat gx.ctorIdx, program l, binder y,
       UInt64.ofNat gy.ctorIdx, program r]
    | .capCheck b sp cap addr width wr k =>
      [mixSpecNat b, mixSpecNat sp, expr cap, expr addr, mixSpecNat width, if wr then 1 else 0,
       program k]
    | .parkCutExpected slot gen tag neg pos expected =>
      [mixSpecNat slot, mixSpecNat gen, mixSpecNat tag, ty neg, expr pos, expr expected]
    | .thetaLoop fuel stride init x gx step y gy k =>
      [mixSpecNat fuel, mixSpecNat stride, expr init, binder x, UInt64.ofNat gx.ctorIdx,
       program step, binder y, UInt64.ofNat gy.ctorIdx, program k])

def body : Option SurfTerm → UInt64
  | none => node 0x400 0 []
  | some t => node 0x400 1 [program t]

end ProgramDigest

/-- Derive the digest from the body so record updates cannot leave a stale key. -/
def RefineOutline.progDigest (o : RefineOutline) : UInt64 :=
  ProgramDigest.body o.program

def programChanged (o : RefineOutline) (newProgram : Option SurfTerm) : Bool :=
  decide (o.progDigest ≠ ProgramDigest.body newProgram) || decide (o.program ≠ newProgram)

theorem programChanged_iff (o : RefineOutline) (newProgram : Option SurfTerm) :
    programChanged o newProgram = true ↔ o.program ≠ newProgram := by
  constructor
  · intro changed same
    subst newProgram
    simp [programChanged, RefineOutline.progDigest] at changed
  · intro changed
    simp [programChanged, changed]

/-- Keep the interface, but discard all evidence for the previous body on change.
An open hole has no recorded support until the new program is verified. -/
def replaceProgram (o : RefineOutline) (newProgram : Option SurfTerm) : RefineOutline :=
  if programChanged o newProgram then
    { o with program := newProgram, status := .openHole o.name o.ensures, proofSource := .autoLi }
  else o

theorem replaceProgram_same (o : RefineOutline) : replaceProgram o o.program = o := by
  unfold replaceProgram
  exact ite_eq_right (fun h => (programChanged_iff ..).mp h rfl)

theorem replaceProgram_changed (o : RefineOutline) (newProgram : Option SurfTerm)
    (changed : o.program ≠ newProgram) :
    replaceProgram o newProgram =
      { o with program := newProgram, status := .openHole o.name o.ensures, proofSource := .autoLi } := by
  unfold replaceProgram
  exact ite_eq_left ((programChanged_iff ..).mpr changed)

theorem replaceProgram_reopens (o : RefineOutline) (newProgram : Option SurfTerm)
    (changed : o.program ≠ newProgram) :
    (replaceProgram o newProgram).status = .openHole o.name o.ensures := by
  rw [replaceProgram_changed o newProgram changed]

/-- Refinement IDs are separate from contract IDs. An implementation edit
cannot accidentally invalidate callers of a contract bearing the same ID. -/
def patchProgramById (nodeId : Nat) (newProgram : Option SurfTerm) (tele : ProofTelescope) :
    ProofTelescope :=
  tele.map fun o => if o.nodeId = nodeId then replaceProgram o newProgram else o

theorem patchProgramById_retains (nodeId : Nat) (newProgram : Option SurfTerm)
    (tele : ProofTelescope) (o : RefineOutline) (mem : o ∈ tele)
    (same : o.nodeId ≠ nodeId ∨ o.program = newProgram) :
    o ∈ patchProgramById nodeId newProgram tele := by
  unfold patchProgramById
  refine List.mem_map.mpr ⟨o, mem, ?_⟩
  split
  · rename_i he
    rw [← same.resolve_left (fun hn => hn he), replaceProgram_same]
  · rfl

theorem patchProgramById_reopens (newProgram : Option SurfTerm)
    (tele : ProofTelescope) (o : RefineOutline) (mem : o ∈ tele)
    (changed : o.program ≠ newProgram) :
    { o with program := newProgram, status := .openHole o.name o.ensures, proofSource := .autoLi } ∈
      patchProgramById o.nodeId newProgram tele := by
  unfold patchProgramById
  refine List.mem_map.mpr ⟨o, mem, ?_⟩
  rw [ite_eq_left rfl, replaceProgram_changed o newProgram changed]

/-- Every surviving certificate still proves its full obligation. No call to
the program verifier or the spatial solver is needed during invalidation. -/
theorem patchProgramById_valid (env : SpecEnv) (nodeId : Nat) (newProgram : Option SurfTerm)
    (tele : ProofTelescope) (valid : ValidProofTelescope env tele) :
    ValidProofTelescope env (patchProgramById nodeId newProgram tele) := by
  intro o mem budget frame cone discharged
  unfold patchProgramById at mem
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp mem
  split at discharged
  · rename_i hit
    rw [ite_eq_left hit]
    by_cases same : old.program = newProgram
    · subst newProgram
      rw [replaceProgram_same] at discharged ⊢
      exact valid old hold budget frame cone discharged
    · rw [replaceProgram_reopens old newProgram same] at discharged
      cases discharged
  · rename_i miss
    rw [ite_eq_right miss]
    exact valid old hold budget frame cone discharged

/-- Changes under an untaken branch, to a generation, and to arithmetic
opcodes all affect the structural key. -/
theorem programDigest_witness :
    ProgramDigest.program (.ifMux (.litBool true) (.ret .litUnit) (.ret (.litWord64 1))) ≠
      ProgramDigest.program (.ifMux (.litBool true) (.ret .litUnit) (.ret (.litWord64 2))) ∧
    ProgramDigest.program (.parkCut 7 1 0 .word64 (.litWord64 40)) ≠
      ProgramDigest.program (.parkCut 7 2 0 .word64 (.litWord64 40)) ∧
    ProgramDigest.expr (.bvBin .add (.litWord64 2) (.litWord64 3)) ≠
      ProgramDigest.expr (.bvBin .mul (.litWord64 2) (.litWord64 3)) ∧
    ProgramDigest.expr (.ringBin .add (.litGf64 2) (.litGf64 3)) ≠
      ProgramDigest.expr (.ringBin .mul (.litGf64 2) (.litGf64 3)) := by
  decide

end Aurora.Lithium.ObligationCone
