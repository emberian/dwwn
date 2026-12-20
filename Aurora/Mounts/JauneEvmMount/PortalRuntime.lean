module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! Portal storage, receipt verification, runtime bytes and two public test vectors. -/

/-- The era and roots a Dregg portal pins in persistent EVM storage (`Dreggference/Evm/VaultRefine.lean:310`). -/
structure PortalRoots where
  era       : EvmWord
  stateRoot : EvmWord
  gapRoot   : EvmWord
  wheelRoot : EvmWord
  deriving DecidableEq, Repr, Inhabited

/-- What a spine rotation claims beyond its starting roots (`Dreggference/Evm/VaultRefine.lean:318`). -/
structure RotateNext where
  next         : PortalRoots
  batchDaRoot  : EvmWord
  outboxRoot   : EvmWord
  reserveDelta : EvmWord
  deriving DecidableEq, Repr, Inhabited

/-- Fields in VaultRefine order. The Aurora ABI encodes all thirteen as full words. -/
structure RotateStmt where
  scope : EvmWord
  vk    : EvmWord
  prev  : PortalRoots
  step  : RotateNext
  deriving DecidableEq, Repr, Inhabited

/-- Persistent storage slot indices for the 4 pinned portal roots. -/
@[expose] def slotEra       : EvmWord := 0#256
@[expose] def slotStateRoot : EvmWord := 1#256
@[expose] def slotGapRoot   : EvmWord := 2#256
@[expose] def slotWheelRoot : EvmWord := 3#256

/-- Project the 4 pinned `PortalRoots` from persistent EVM storage. -/
@[expose] def readPortalRoots (st : EvmWord → EvmWord) : PortalRoots where
  era       := st slotEra
  stateRoot := st slotStateRoot
  gapRoot   := st slotGapRoot
  wheelRoot := st slotWheelRoot

/-- Canonical 416-byte (`13 × 32` bytes) big-endian serialization of `RotateStmt` matching the
exact EVM memory buffer `[0x00 .. 0x1a0)` hashed by `KECCAK256` inside `portalRotateCode`. -/
@[expose] def encodeRotateStmtBytes (stmt : RotateStmt) : List UInt8 :=
  wordToBytes32BE stmt.scope ++
  wordToBytes32BE stmt.vk ++
  wordToBytes32BE stmt.prev.era ++
  wordToBytes32BE stmt.prev.stateRoot ++
  wordToBytes32BE stmt.prev.gapRoot ++
  wordToBytes32BE stmt.prev.wheelRoot ++
  wordToBytes32BE stmt.step.next.era ++
  wordToBytes32BE stmt.step.next.stateRoot ++
  wordToBytes32BE stmt.step.next.gapRoot ++
  wordToBytes32BE stmt.step.next.wheelRoot ++
  wordToBytes32BE stmt.step.batchDaRoot ++
  wordToBytes32BE stmt.step.outboxRoot ++
  wordToBytes32BE stmt.step.reserveDelta

/-- Concrete EVM `KECCAK256` digest of `RotateStmt`. -/
@[expose] def portalStmtDigest (stmt : RotateStmt) : EvmWord :=
  keccakSlice (encodeRotateStmtBytes stmt)

/-- Storage slots 4 and 5 are the deployment scope and verifier ID. Slot 6 is
the independently pinned root of the receipt tree. Separating the ID from the
root avoids a circular definition of a leaf containing its own root. -/
@[expose] def slotScope : EvmWord := 4
@[expose] def slotVk : EvmWord := 5
@[expose] def slotReceipts : EvmWord := 6

/-- A one-round opening for a two-leaf batch. The leaf commits to the statement
and affine polynomial x + yT. The claim is the sum of its square on {0,1}.
The fixed batch authorizes at most two distinct leaves per pinned root.
The verifier checks g(0) + g(1) and g(r) at the transcript challenge, in the
base field used by WhirKeccakVerifier. This layout is specific to Aurora and
does not implement the multi-round WHIR opening format. -/
structure PortalReceipt where
  digest : EvmWord
  x : EvmWord
  y : EvmWord
  c0 : EvmWord
  c1 : EvmWord
  c2 : EvmWord
  sibling : EvmWord
  deriving DecidableEq, Inhabited

abbrev Slots := EvmWord → EvmWord

@[expose] def portalStatement (st : Slots) (step : RotateNext) : RotateStmt :=
  ⟨st slotScope, st slotVk, readPortalRoots st, step⟩

@[expose] def encodePortalCalldata (step : RotateNext) (p : PortalReceipt) : List UInt8 :=
  [step.next.era, step.next.stateRoot, step.next.gapRoot, step.next.wheelRoot,
    step.batchDaRoot, step.outboxRoot, step.reserveDelta, p.digest, p.x, p.y,
    p.c0, p.c1, p.c2, p.sibling].flatMap wordToBytes32BE

@[expose] def receiptModulus : EvmWord := BitVec.ofNat 256 (2^61 - 2^54 + 1)

@[expose] def receiptHash (xs : List EvmWord) : EvmWord :=
  keccakSlice (xs.flatMap wordToBytes32BE)

@[expose] def receiptLeaf (p : PortalReceipt) : EvmWord :=
  receiptHash [p.digest, p.x, p.y]

@[expose] def receiptChallenge (root : EvmWord) (p : PortalReceipt) : EvmWord :=
  receiptHash [p.digest, p.x, p.y, p.c0, p.c1, p.c2, root]

@[expose] def receiptPath (root : EvmWord) (p : PortalReceipt) : Bool :=
  (receiptHash [p.sibling, receiptLeaf p] == root) ||
  (receiptHash [receiptLeaf p, p.sibling] == root)

@[expose] def receiptSum (p : PortalReceipt) : EvmWord :=
  let q := receiptModulus
  evmAddmod (evmAddmod (evmAddmod p.c0 p.c1 q) p.c2 q) p.c0 q

@[expose] def receiptEval (p : PortalReceipt) (r : EvmWord) : Bool :=
  let q := receiptModulus
  let value := evmAddmod (evmMulmod r p.y q) p.x q
  let g := evmAddmod (evmMulmod (evmAddmod (evmMulmod r p.c2 q) p.c1 q) r q) p.c0 q
  g == evmMulmod value value q

@[expose] def verifyReceipt (root claim : EvmWord) (p : PortalReceipt) : Bool :=
  let lt (a : EvmWord) := decide (a.toNat < receiptModulus.toNat)
  receiptEval p (receiptChallenge root p) && (receiptSum p == claim) &&
    receiptPath root p && lt p.c2 && lt p.c1 && lt p.c0 && lt p.y && lt p.x

/-- Binding of the two-leaf authorization batch. If an opening was not
issued, the unequal preimages are the two child lists at the root or the
triples at the particular leaf. The sumcheck verifies the reserve claim,
while this path authorizes the entire statement. -/
theorem verifyReceipt_batch_binding (l r p : PortalReceipt) (claim : EvmWord)
    (h : verifyReceipt (receiptHash [receiptLeaf l, receiptLeaf r]) claim p = true) :
    let names (t : PortalReceipt) := [t.digest, t.x, t.y]
    names p = names l ∨ names p = names r ∨
      ∃ a b, a ≠ b ∧ receiptHash a = receiptHash b ∧
        (a = names p ∨ a = [receiptLeaf p, p.sibling] ∨ a = [p.sibling, receiptLeaf p]) := by
  intro names
  simp only [verifyReceipt, Bool.and_eq_true] at h
  have path := h.1.1.1.1.1.2
  simp only [receiptPath, Bool.or_eq_true, beq_iff_eq] at path
  by_cases hl : names p = names l
  · exact .inl hl
  by_cases hr : names p = names r
  · exact .inr (.inl hr)
  right
  right
  rcases path with hright | hleft
  · by_cases he : [p.sibling, receiptLeaf p] = [receiptLeaf l, receiptLeaf r]
    · have he' : receiptLeaf p = receiptLeaf r := (List.cons.inj (List.cons.inj he).2).1
      exact ⟨_, _, hr, he', .inl rfl⟩
    · exact ⟨_, _, he, hright, .inr (.inr rfl)⟩
  · by_cases he : [receiptLeaf p, p.sibling] = [receiptLeaf l, receiptLeaf r]
    · exact ⟨_, _, hl, (List.cons.inj he).1, .inl rfl⟩
    · exact ⟨_, _, he, hleft, .inr (.inl rfl)⟩


@[expose] def portalAccept (st : Slots) (step : RotateNext) (p : PortalReceipt) : Bool :=
  verifyReceipt (st slotReceipts) step.reserveDelta p &&
    (portalStmtDigest (portalStatement st step) == p.digest) &&
    decide (step.next.stateRoot ≠ 0#256) && decide ((st slotEra).toNat ≤ step.next.era.toNat)

@[expose] def commitRoots (st : Slots) (r : PortalRoots) : Slots :=
  storageSet (storageSet (storageSet (storageSet st slotEra r.era) slotStateRoot r.stateRoot)
    slotGapRoot r.gapRoot) slotWheelRoot r.wheelRoot

theorem readPortalRoots_commitRoots (st : Slots) (r : PortalRoots) :
    readPortalRoots (commitRoots st r) = r := by rfl

theorem commitRoots_other (st : Slots) (r : PortalRoots) (i : EvmWord)
    (h0 : i ≠ slotEra) (h1 : i ≠ slotStateRoot) (h2 : i ≠ slotGapRoot) (h3 : i ≠ slotWheelRoot) :
    commitRoots st r i = st i := by
  simp only [commitRoots, storageSet, beq_iff_eq, h0, h1, h2, h3, ↓reduceIte]


/-- Historical 471-byte receipt oracle used by the mount's conformance tests.
It assumes preconfigured storage and accepts value. The deployable bound
portal uses the nonpayable compiler in Aurora.Target.BoundPortal. -/
@[expose] def portalRotateCode : List UInt8 :=
  -- Exactly fourteen calldata words. Accumulate the guards with AND.
  [0x36, 0x61, 0x01, 0xc0, 0x14] ++
  -- Monotone era and nonzero next state root.
  [0x5f, 0x54, 0x5f, 0x35, 0x10, 0x15, 0x16, 0x60, 0x20, 0x35, 0x15, 0x15, 0x16] ++
  -- SLOAD scope, verifier ID and all four prior roots.
  [0x60, 0x04, 0x54, 0x5f, 0x52, 0x60, 0x05, 0x54, 0x60, 0x20, 0x52, 0x5f, 0x54, 0x60,
   0x40, 0x52, 0x60, 0x01, 0x54, 0x60, 0x60, 0x52, 0x60, 0x02, 0x54, 0x60, 0x80, 0x52,
   0x60, 0x03, 0x54, 0x60, 0xa0, 0x52] ++
  -- Load the seven next-step words into memory following the pins.
  [0x5f, 0x35, 0x60, 0xc0, 0x52, 0x60, 0x20, 0x35, 0x60, 0xe0, 0x52, 0x60, 0x40, 0x35,
   0x61, 0x01, 0x00, 0x52, 0x60, 0x60, 0x35, 0x61, 0x01, 0x20, 0x52, 0x60, 0x80, 0x35,
   0x61, 0x01, 0x40, 0x52, 0x60, 0xa0, 0x35, 0x61, 0x01, 0x60, 0x52, 0x60, 0xc0, 0x35,
   0x61, 0x01, 0x80, 0x52] ++
  -- Bind the attested digest to all thirteen words.
  [0x60, 0xe0, 0x35, 0x61, 0x01, 0xa0, 0x5f, 0x20, 0x14, 0x16] ++
  -- The two opening limbs and three coefficients must be canonical.
  [0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x00, 0x35, 0x10,
   0x16, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x20, 0x35,
   0x10, 0x16, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x40,
   0x35, 0x10, 0x16, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01,
   0x60, 0x35, 0x10, 0x16, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61,
   0x01, 0x80, 0x35, 0x10, 0x16] ++
  -- Leaf H(d, x, y). Keep sibling, leaf, sibling for both path directions.
  [0x60, 0xe0, 0x35, 0x5f, 0x52, 0x61, 0x01, 0x00, 0x35, 0x60, 0x20, 0x52, 0x61, 0x01,
   0x20, 0x35, 0x60, 0x40, 0x52, 0x60, 0x60, 0x5f, 0x20, 0x60, 0x20, 0x52, 0x61, 0x01,
   0xa0, 0x35, 0x80, 0x5f, 0x52, 0x60, 0x40, 0x52] ++
  -- Compare both ordered parents to the stored receipt root.
  [0x60, 0x06, 0x54, 0x60, 0x40, 0x60, 0x20, 0x20, 0x14, 0x60, 0x06, 0x54, 0x60, 0x40,
   0x5f, 0x20, 0x14, 0x17, 0x16] ++
  -- Check g(0) + g(1) = reserveDelta in the base field.
  [0x60, 0xc0, 0x35, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01,
   0x40, 0x35, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x80,
   0x35, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x60, 0x35,
   0x61, 0x01, 0x40, 0x35, 0x08, 0x08, 0x08, 0x14, 0x16] ++
  -- Fiat–Shamir input d, x, y, c0, c1, c2, root.
  [0x60, 0xe0, 0x35, 0x5f, 0x52, 0x61, 0x01, 0x00, 0x35, 0x60, 0x20, 0x52, 0x61, 0x01,
   0x20, 0x35, 0x60, 0x40, 0x52, 0x61, 0x01, 0x40, 0x35, 0x60, 0x60, 0x52, 0x61, 0x01,
   0x60, 0x35, 0x60, 0x80, 0x52, 0x61, 0x01, 0x80, 0x35, 0x60, 0xa0, 0x52, 0x60, 0x06,
   0x54, 0x60, 0xc0, 0x52] ++
  -- Squeeze r once. Evaluate (x + yr)^2 and g(r) with Horner's rule.
  [0x60, 0xe0, 0x5f, 0x20, 0x5f, 0x52, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x00, 0x35,
   0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x20, 0x35, 0x5f,
   0x51, 0x09, 0x08, 0x80, 0x09, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
   0x61, 0x01, 0x40, 0x35, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x5f,
   0x51, 0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x60, 0x35,
   0x67, 0x1f, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x61, 0x01, 0x80, 0x35, 0x5f,
   0x51, 0x09, 0x08, 0x09, 0x08, 0x14, 0x16] ++
  -- The only branch. Fall through to REVERT or jump to commit.
  [0x61, 0x01, 0xbf, 0x57, 0x5f, 0x5f, 0xfd] ++
  -- Four root updates and STOP.
  [0x5b, 0x5f, 0x35, 0x5f, 0x55, 0x60, 0x20, 0x35, 0x60, 0x01, 0x55, 0x60, 0x40, 0x35,
   0x60, 0x02, 0x55, 0x60, 0x60, 0x35, 0x60, 0x03, 0x55, 0x00]

@[expose] def portalCommitJumpDest : Nat := 447
@[expose] def portalRotateGasBudget : Nat := 120000
@[expose] def portalRotateFuel : Nat := 241
abbrev branchPc := 443


@[expose] def initPortalState (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (gas : Nat) : CancunState :=
  startFrame portalRotateCode (encodePortalCalldata step p) gas st (fun _ => 0)

/- The opening is f(T) = 2 + 3T, with f(0)^2 + f(1)^2 = 29.
The two sibling leaves authorize successive rotations in the same batch. -/
@[expose] def demoNext : RotateNext := ⟨⟨6,31,32,33⟩,1,2,29⟩
@[expose] def demoLast : RotateNext := ⟨⟨7,41,42,43⟩,2,3,29⟩
@[expose] def demoPrev : PortalRoots := ⟨5,21,22,23⟩
@[expose] def demoReceipt (prev : PortalRoots) (step : RotateNext) (other : EvmWord) :
    PortalReceipt :=
  ⟨portalStmtDigest ⟨7,9,prev,step⟩,2,3,4,12,9,other⟩
@[expose] def demoFirst := demoReceipt demoPrev demoNext
  (receiptLeaf (demoReceipt demoNext.next demoLast 0))
@[expose] def demoSecond := demoReceipt demoNext.next demoLast (receiptLeaf demoFirst)
@[expose] def demoStore : Slots :=
  let root := receiptHash [receiptLeaf demoFirst, receiptLeaf demoSecond]
  commitRoots (storageSet (storageSet (storageSet (fun _ => 0) slotScope 7) slotVk 9)
    slotReceipts root) demoPrev

end Aurora.Mounts.JauneEvmMount
