module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.ProgSem
public import Aurora.Surface.TermElab
public import Aurora.Core.SpatialHeap

/-!
Spatial interpretation of the closed Aurora surface. The authoritative memory
for spatial loads is the owned cell. Machine replay additionally checks those
reads and the meter against the supplied machine. The distinction matters:
a heap-only assertion cannot constrain an independently quantified machine.
-/
public section
namespace Aurora.Lithium
open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Surface.Core

/-- Values of the supported surface fragment, including the linear ticket
returned by park. The source program is always a SurfTerm. -/
inductive SpatialValue where
  | unit
  | word (v : UInt64)
  | bit (b : Bool)
  | addr (v : UInt64)
  | cap (node bank : Nat) (rights : UInt8)
  | ticket (p : NibPath) (slot gen tag : Nat) (payload : SpatialValue)
  | pair (a b : SpatialValue)
  deriving DecidableEq, Repr

abbrev ProgEnv := String → Option SpatialValue

@[expose] def bindVal (env : ProgEnv) (x : String) (a : SpatialValue) : ProgEnv :=
  fun y => if x == y then some a else env y

@[expose] def readExpr (env : ProgEnv) : SurfExpr → Option SpatialValue
  | .litUnit => some .unit
  | .litWord64 w => some (.word w)
  | .litBool b => some (.bit b)
  | .litAddr a => some (.addr a)
  | .litCap n b r => some (.cap n b r)
  -- Surface elaboration checks downPos before execution. The spatial
  -- environment stores only the payload of each committed cell.
  | .var x | .consumeUniq x | .readCell x => env x
  | .bvBin op a b => do
    let .word x ← readExpr env a | none
    let .word y ← readExpr env b | none
    some (.word (UInt64.ofBitVec (evalBvBin op x.toBitVec y.toBitVec)))
  | .ult64 a b => do
    let .word x ← readExpr env a | none
    let .word y ← readExpr env b | none
    some (.bit (decide (x < y)))
  | .wordToAddr a => do
    let .word x ← readExpr env a | none
    some (.addr x)
  | .addrOffset a off => do
    let .addr x ← readExpr env a | none
    some (.addr (x + off))
  | .pair a b => do
    let x ← readExpr env a
    some (.pair x (← readExpr env b))
  | _ => none

/-- A Lithium bank contains the suffix of the spatial word path. Its root
header supplies the address space, and the radix indexes whole words. -/
@[expose] def addressPath (addr : UInt64) : NibPath :=
  Spatial.radix (addr.toNat / 8)

theorem addressPath_wordPath (bank : Nat) (addr : UInt64) :
    Spatial.wordPath bank addr.toBitVec = 1 :: Spatial.radix bank ++ addressPath addr := rfl

/-- Surface stores and their guards are public. A load binds a public word,
so a private region cannot supply its value. Check these constraints again
at replay time, even for traces constructed independently of the surface. -/
@[expose] def accessAllowed (space : Nat) (addr : UInt64) (write : Bool) : Bool :=
  Spatial.alignedWord addr.toBitVec &&
    (if write then (SecrecyLabel.pub.join .pub).le (Spatial.regionSec space)
     else (Spatial.regionSec space).le .pub)

/-- At an owned anchor, the executable guards agree with both physical
permission checks for every machine width, including subword accesses. -/
theorem accessAllowed_anchor {space : Nat} {addr : UInt64} {v : UmemView} {d : ByteArray}
    (h : Spatial.focus (Spatial.wordPath space addr.toBitVec) v = .exclLeaf (.anchoredCell d))
    (width : ByteWidth) :
    (accessAllowed space addr true = true ↔ Spatial.CanWrite v space addr.toBitVec width) ∧
    (accessAllowed space addr false = true ↔ Spatial.CanRead v space addr.toBitVec width) := by
  have fit : width.byteCount ≤ 8 := by cases width <;> decide
  have wr : accessAllowed space addr true = true ↔ Spatial.CanWrite v space addr.toBitVec width :=
    ⟨fun ok => ⟨⟨(Bool.and_eq_true_iff.mp ok).1, fit, rfl⟩, .inr ⟨d, h⟩⟩,
      fun ok => Bool.and_eq_true_iff.mpr ⟨ok.1.1, rfl⟩⟩
  refine ⟨wr, fun ok => ?_, fun ok => ?_⟩
  · obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨hs, .inl (wr.mp (Bool.and_eq_true_iff.mpr ⟨ha, rfl⟩))⟩
  · refine Bool.and_eq_true_iff.mpr ⟨?_, ok.1⟩
    exact ok.2.elim (fun hw => hw.1.1) (fun hr => hr.1)

@[expose] def capAddress (env : ProgEnv) (bank space : Nat) (cap addr : SurfExpr)
    (width : Nat) (rights : UInt8) : Option (UInt64 × ByteWidth) := do
  let .cap _ b bits ← readExpr env cap | none
  let .addr a ← readExpr env addr | none
  guard (b == bank && space == bank && u8And bits rights == rights)
  return (a, ← (parseByteWidth width).toOption)

/-- Little-endian anchor contents. Reject malformed or non-canonical data. -/
@[expose] def decodeAnchor (d : ByteArray) : Option UInt64 := do
  guard (d.size == 8)
  let w := d.data.foldr (fun b n => b.toUInt64 + 256 * n) (0 : UInt64)
  guard (u64ToBytes8 w == d)
  return w

/-- Slot names are resolved in the precondition. A lease holds the address
between fill and the next park. No allocation can overwrite a framed cell. -/
@[expose] def slotPath (slot : Nat) : LiAssertion → Option NibPath
  | .ownsSoonSlot p s _ | .ownsLease p s _ => if s == slot then some p else none
  | .sep a b => slotPath slot a <|> slotPath slot b
  | _ => none

structure SpatialAccess where
  space : Nat
  addr : UInt64
  width : ByteWidth
  word : UInt64
  write : Bool

namespace SpatialAccess

@[expose] def apply (st : MachineState) (a : SpatialAccess) : MachineState :=
  let next := { st with meter := st.meter - 1 }
  if a.write then
    { next with mem := fun sp ad =>
        if sp == a.space && ad == a.addr.toBitVec then a.word.toBitVec else st.mem sp ad }
  else next

@[expose] def agrees (st : MachineState) (a : SpatialAccess) : Bool :=
  st.meter != 0 && (accessAllowed a.space a.addr a.write &&
    (a.width.maskWord64 (if a.write then a.word.toBitVec else st.mem a.space a.addr.toBitVec)
      == a.word.toBitVec))

theorem apply_other (st : MachineState) (a : SpatialAccess) (sp : Nat) (ad : BitVec 64)
    (h : sp ≠ a.space ∨ ad ≠ a.addr.toBitVec) :
    (apply st a).mem sp ad = st.mem sp ad := by
  have hne : (sp == a.space && ad == a.addr.toBitVec) = false := by
    cases h with
    | inl hs => simp [hs]
    | inr ha => simp [ha]
  simp only [apply]
  split
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · rfl

end SpatialAccess

structure ProgTrace where
  accesses : Array SpatialAccess := #[]
  loads : Array UInt64 := #[]
  steps : Nat := 0

@[expose] def ProgTrace.apply (tr : ProgTrace) (st : MachineState) : MachineState :=
  tr.accesses.foldl SpatialAccess.apply st

/-- Strict replay fails at an exhausted meter or an incoherent load. -/
@[expose] def ProgTrace.replay (tr : ProgTrace) (st : MachineState) : Option MachineState :=
  tr.accesses.foldlM (fun s a =>
    if a.agrees s then some (a.apply s) else none) st

structure SpatialExit where
  result : SpatialValue
  trace : ProgTrace

namespace SpatialAction

@[expose] def require (test : Bool) : SpatialAction Unit :=
  lift (if test then some () else none)

@[expose] def parkSoon (p : NibPath) (slot gen : Nat) : SpatialAction Unit := do
  let ((some kind, _), _) ← read p | lift none
  match kind with
  | .soonSlot i g => require (i == slot && g == gen)
  | .inFlightLease i g =>
    require (i == slot && gen == g + 1)
    exchange p (.inFlightLease i g) (.soonSlot slot gen) (by intro h; cases h)
  | _ => lift none

@[expose] def consumeSoon (p : NibPath) (slot gen : Nat) : SpatialAction Unit :=
  exchange p (.soonSlot slot gen) (.inFlightLease slot gen) (by intro h; cases h)

/-- A successful core fill agrees with the operational transition once the
exclusive reservation is released. Keeping it allows the next generation to park. -/
theorem consumeSoon_of_fill {Sig : AlgSig} {posA negB : Ty Sig}
    (v after : UmemView) (ticket : CoSubHole Sig posA negB)
    (plug : negB.denote) (result : posA.denote × negB.denote)
    (h : fillCoSubUmem v ticket plug = some (result, after)) :
    ∃ reserved, (consumeSoon ticket.slotPath ticket.slotIdx ticket.gen).run v =
      some ((), reserved) ∧ writeExcl ticket.slotPath none reserved = after := by
  obtain ⟨ho, _, hf⟩ := fillCoSubUmem_lease v after ticket plug result h
  refine ⟨_, ?_, hf⟩
  simp only [consumeSoon, exchange, ho, ↓reduceIte]

@[expose] def writeAnchor (bank : Nat) (a w : UInt64) : SpatialAction Unit := do
  require (accessAllowed bank a true)
  let p := addressPath a
  let ((some (.anchoredCell old), _), b) ← read p | lift none
  require (b == bank)
  exchange p (.anchoredCell old) (.anchoredCell (u64ToBytes8 w)) id

@[expose] def readAnchor (bank : Nat) (a : UInt64) : SpatialAction UInt64 := do
  require (accessAllowed bank a false)
  let (leaf, b) ← read (addressPath a)
  require (b == bank)
  match leaf with
  | (some (.anchoredCell d), none) | (none, some d) => lift (decodeAnchor d)
  | _ => lift none

end SpatialAction

open SpatialAction in
/-- Only the mux runner chooses a branch. Its WP checks the continuation
in both heaps, including when a branch occurs in a let-phi right hand side.
Unsupported forms fail closed. -/
@[expose] def spatialExec (pre : LiAssertion) (env : ProgEnv) (tr : ProgTrace) :
    SurfTerm → SpatialAction SpatialExit
  | .ret val => do
    let v ← lift (readExpr env val)
    return ⟨v, {tr with steps := tr.steps + 1}⟩
  | .letInfer x rhs body | .letNeed x _ _ _ rhs body => do
    let v ← lift (readExpr env rhs)
    spatialExec pre (bindVal env x v) {tr with steps := tr.steps + 1} body
  | .letPhi x _ rhs body => do
    let r ← spatialExec pre env tr rhs
    spatialExec pre (bindVal env x r.result) r.trace body
  | .ifMux cond yes no => do
    let .bit c ← lift (readExpr env cond) | lift none
    let tr' := {tr with steps := tr.steps + 1}
    mux c (spatialExec pre env tr' yes) (spatialExec pre env tr' no)
  | .letPair e x y _ _ body => do
    let .pair a b ← lift (readExpr env e) | lift none
    spatialExec pre (bindVal (bindVal env y b) x a) {tr with steps := tr.steps + 1} body
  | .capCheck bank sp cap addr width write body => do
    let _ ← lift (capAddress env bank sp cap addr width (if write then 0x03 else 0x01))
    let cost := match addr with | .litAddr _ => 1 | _ => 2
    spatialExec pre env {tr with steps := tr.steps + cost} body
  | .capLoad bank sp cap addr width x _ body => do
    let (a, bw) ← lift (capAddress env bank sp cap addr width 0x01)
    let raw ← readAnchor bank a
    let w := UInt64.ofBitVec (bw.maskWord64 raw.toBitVec)
    let tr' : ProgTrace := ⟨tr.accesses.push ⟨sp, a, bw, w, false⟩, tr.loads.push w, tr.steps + 5⟩
    spatialExec pre (bindVal env x (.word w)) tr' body
  | .capStore bank sp cap addr val width body => do
    let (a, bw) ← lift (capAddress env bank sp cap addr width 0x03)
    let .word raw ← lift (readExpr env val) | lift none
    let w := UInt64.ofBitVec (bw.maskWord64 raw.toBitVec)
    writeAnchor bank a w
    let tr' : ProgTrace := ⟨tr.accesses.push ⟨sp, a, bw, w, true⟩, tr.loads, tr.steps + 5⟩
    spatialExec pre env tr' body
  | .parkCut slot gen tag _ e => do
    let payload ← lift (readExpr env e)
    let p ← lift (slotPath slot pre)
    parkSoon p slot gen
    return ⟨.ticket p slot gen tag payload, {tr with steps := tr.steps + 1}⟩
  | .fillCut half plug pos neg _ _ body => do
    let .ticket p slot gen _ v ← lift (readExpr env half) | lift none
    let w ← lift (readExpr env plug)
    consumeSoon p slot gen
    spatialExec pre (bindVal (bindVal env neg w) pos v) {tr with steps := tr.steps + 2} body
  | _ => lift none

/-- Type checking and exact-use checking precede any spatial execution. -/
@[expose] def progAction (pre : LiAssertion) (body : SurfTerm) : SpatialAction SpatialExit :=
  match elabSurfTerm [] body with
  | .ok _ => spatialExec pre (fun _ => none) {} body
  | .error _ => SpatialAction.lift none

end Aurora.Lithium
