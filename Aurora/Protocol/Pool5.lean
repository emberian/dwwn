module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

set_option autoImplicit false

public section

namespace Aurora.Protocol.CustodyAndSettlement
open Aurora.Prelude (Hash256 MerkleStep256 defaultCompress256 keccakF1600 zeroKState)

/-- Directions are derived from the low bits first. The final check enforces
the index range even for an empty path. A right sibling means a left child. -/
@[expose] def indexedPathOk : Nat → List MerkleStep256 → Bool
  | idx, [] => idx == 0
  | idx, step :: rest =>
    (step.isRight == (idx % 2 == 0)) && indexedPathOk (idx / 2) rest

/-- `Pool5JoinSplit` 4-ary depth-16 Keccak note tree parameters (`4^16 = 2^32` leaves). -/
@[expose] def pool5Arity : Nat := 4
@[expose] def pool5Depth : Nat := 16

/-- Distinct domain tags separating `jsRouteTag` from `jsBindTag`. -/
@[expose] def jsRouteTag : UInt64 := 0x504F4F4C35524F55
@[expose] def jsBindTag  : UInt64 := 0x504F4F4C3542494E

/-- Strict 64-bit unsigned overflow ceiling (`2^64`). -/
@[expose] def u64Ceiling : Nat := 18446744073709551616

/-- Structural sum of a list of natural values. -/
@[expose] def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- Trusted ledger state anchors both the note tree and the clock.
Pending notes have two preimage locks and one immutable spend tag. -/
structure PendingNote where
  createdAt : Nat
  claimKey : Hash256
  reclaimKey : Hash256
  spendTag : Hash256

structure NullifierLedger where
  root : Hash256
  spent : Hash256 → Bool
  nowSeconds : Nat
  pending : Hash256 → Option PendingNote
  /-- Length of the authenticated contiguous prefix. At capacity this is 2^32. -/
  nextLeaf : Nat

structure Pool5Note where
  assetId : Hash256
  amount : UInt64
  owner : Hash256
  salt : Hash256
  deriving DecidableEq

@[expose] def pool5Commit (H : Hash256 → Hash256 → Hash256) (n : Pool5Note) : Hash256 :=
  H (H ⟨jsBindTag, n.amount, 0, 0⟩ n.assetId) (H n.owner n.salt)

/-! ## Depth-16 Ethereum Pool5 note tree

The four children occupy 128 bytes. The wallet's seven-byte DRGQN5K
prefix and Keccak's final 0x81 byte complete a *single* 136-byte rate
block. Numbering the slots from the low end of a UInt32 consumes the
full index in exactly sixteen steps. -/

theorem pool5_geometry :
    pool5Arity ^ pool5Depth = 2 ^ 32 ∧ 7 + pool5Arity * 32 + 1 = 136 := by
  decide

@[inline, expose] def pool5PackLane (prev next : UInt64) : UInt64 := (prev >>> 8) ||| (next <<< 56)

@[expose] def pool5QuadHash (a b c d : Hash256) : Hash256 :=
  let s := keccakF1600 { zeroKState with
    a00 := (0x4b354e51475244 : UInt64) ||| (a.w0 <<< 56)
    a01 := pool5PackLane a.w0 a.w1, a02 := pool5PackLane a.w1 a.w2
    a03 := pool5PackLane a.w2 a.w3, a04 := pool5PackLane a.w3 b.w0
    a05 := pool5PackLane b.w0 b.w1, a06 := pool5PackLane b.w1 b.w2
    a07 := pool5PackLane b.w2 b.w3, a08 := pool5PackLane b.w3 c.w0
    a09 := pool5PackLane c.w0 c.w1, a10 := pool5PackLane c.w1 c.w2
    a11 := pool5PackLane c.w2 c.w3, a12 := pool5PackLane c.w3 d.w0
    a13 := pool5PackLane d.w0 d.w1, a14 := pool5PackLane d.w1 d.w2
    a15 := pool5PackLane d.w2 d.w3, a16 := pool5PackLane d.w3 0x81 }
  ⟨s.a00, s.a01, s.a02, s.a03⟩

set_option maxRecDepth 4096 in
/-- Independent Keccak-256 vector on DRGQN5K followed by bytes 0 through 127. -/
theorem pool5_quad_wire_vector :
    pool5QuadHash
      ⟨0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918⟩
      ⟨0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938⟩
      ⟨0x4746454443424140, 0x4f4e4d4c4b4a4948, 0x5756555453525150, 0x5f5e5d5c5b5a5958⟩
      ⟨0x6766656463626160, 0x6f6e6d6c6b6a6968, 0x7776757473727170, 0x7f7e7d7c7b7a7978⟩ =
      ⟨0x52c865927d6fa47f, 0xf435b3f0c9c8a89e, 0x4aa320ea02a7d102, 0xc507f2d565d9a604⟩ := by
  rfl

/-- Siblings in left-to-right order, omitting the child at this level.
The index itself supplies the slot, so there is no second direction witness. -/
structure Pool5QuadStep where
  a : Hash256
  b : Hash256
  c : Hash256
  deriving DecidableEq

@[expose] def pool5QuadRoot : UInt32 → Hash256 → List Pool5QuadStep → Hash256
  | _, x, [] => x
  | idx, x, s :: path =>
    let parent := match idx.toNat % 4 with
      | 0 => pool5QuadHash x s.a s.b s.c
      | 1 => pool5QuadHash s.a x s.b s.c
      | 2 => pool5QuadHash s.a s.b x s.c
      | _ => pool5QuadHash s.a s.b s.c x
    pool5QuadRoot (idx / 4) parent path

@[expose] def verifyPool5Path (idx : UInt32) (leaf root : Hash256)
    (path : List Pool5QuadStep) : Bool :=
  (path.length == pool5Depth) && (pool5QuadRoot idx leaf path == root)

@[expose] def pool5Empty : Hash256 := ⟨0, 0, 0, 0⟩

/-- A new output replaces an authenticated *empty* slot. Each opening
is relative to the previous output's updated root. Any failure, including
an extra or missing opening, rejects the entire transaction. -/
@[expose] def pool5InstallOutputs :
    Hash256 → Nat → List (Pool5Note × Hash256) → List (UInt32 × List Pool5QuadStep) → Option Hash256
  | root, _, [], [] => some root
  | root, count, (_,cm)::rest, (idx,path)::more =>
    if idx.toNat == count && cm != pool5Empty && verifyPool5Path idx pool5Empty root path then
      pool5InstallOutputs (pool5QuadRoot idx cm path) (count+1) rest more
    else none
  | _, _, _, _ => none

theorem pool5InstallOutputs_step (root next cm : Hash256) (count : Nat) (note : Pool5Note)
    (idx : UInt32) (path : List Pool5QuadStep) (rest : List (Pool5Note × Hash256))
    (more : List (UInt32 × List Pool5QuadStep))
    (ok : pool5InstallOutputs root count ((note,cm)::rest) ((idx,path)::more) = some next) :
    idx.toNat = count ∧ cm ≠ pool5Empty ∧ verifyPool5Path idx pool5Empty root path = true ∧
      verifyPool5Path idx cm (pool5QuadRoot idx cm path) path = true ∧
      pool5InstallOutputs (pool5QuadRoot idx cm path) (count+1) rest more = some next := by
  rw [pool5InstallOutputs] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    refine ⟨h.1.1, h.1.2, h.2, ?_, ok⟩
    have hp := h.2
    simp only [verifyPool5Path, Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1, beq_iff_eq.mpr rfl⟩
  · cases ok

/-! ## One nullifier for recipient, sender, and JoinSplit

The ledger provisions a pending note with the *same* spend tag derived
from the spending key and leaf index. JoinSplit checks that binding and
the recipient lock for pending inputs. Reclaim uses its own preimage,
never a finder-supplied replacement spend tag. -/

@[expose] def uniformMemoBytes : Nat := 6386
@[expose] def pendingReclaimDays : Nat := 7

inductive NoteClaimPath where
  | recipientClaim (preimage : Hash256)
  | senderReclaim (preimage : Hash256)
  deriving DecidableEq, Repr

@[expose] def deriveNoteNullifier (H : Hash256 → Hash256 → Hash256)
    (noteCm spendTag : Hash256) (_path : NoteClaimPath) : Hash256 :=
  H (H ⟨jsRouteTag, 0, 0, 2⟩ noteCm) spendTag

@[expose] def noteClaimAllowed (H : Hash256 → Hash256 → Hash256)
    (now : Nat) (cm : Hash256) (n : PendingNote) : NoteClaimPath → Bool
  | .recipientClaim key => H cm key == n.claimKey
  | .senderReclaim key =>
    decide (n.createdAt + pendingReclaimDays * 86400 ≤ now) && (H cm key == n.reclaimKey)

@[expose] def spendNoteWithPath (H : Hash256 → Hash256 → Hash256) (ledger : NullifierLedger)
    (cm : Hash256) (path : NoteClaimPath) : Option NullifierLedger :=
  match ledger.pending cm with
  | none => none
  | some n =>
    let nf := deriveNoteNullifier H cm n.spendTag path
    if noteClaimAllowed H ledger.nowSeconds cm n path && !ledger.spent nf then
      some { ledger with spent := fun x => ledger.spent x || (x == nf) }
    else none

theorem recipient_and_reclaim_share_nullifier_no_double_spend (H : Hash256 → Hash256 → Hash256)
    (ledger ledger' : NullifierLedger) (cm : Hash256) (p₁ p₂ : NoteClaimPath)
    (hSpent : spendNoteWithPath H ledger cm p₁ = some ledger') :
    (∀ tag, deriveNoteNullifier H cm tag p₁ = deriveNoteNullifier H cm tag p₂) ∧
    spendNoteWithPath H ledger' cm p₂ = none := by
  refine ⟨fun _ => rfl, ?_⟩
  unfold spendNoteWithPath at hSpent
  cases h : ledger.pending cm with
  | none => simp [h] at hSpent
  | some n =>
    simp only [h] at hSpent
    split at hSpent
    · cases hSpent
      simp [spendNoteWithPath, h, deriveNoteNullifier]
    · cases hSpent

theorem noteClaim_missing_key_or_early_rejected (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (cm k s : Hash256) (n : PendingNote) (hp : ledger.pending cm = some n)
    (wrong : H cm k ≠ n.claimKey) (early : ledger.nowSeconds < n.createdAt + 7 * 86400) :
    spendNoteWithPath H ledger cm (.recipientClaim k) = none ∧
    spendNoteWithPath H ledger cm (.senderReclaim s) = none := by
  simp [spendNoteWithPath, hp, noteClaimAllowed, wrong, pendingReclaimDays, Nat.not_le.mpr early]

structure Pool5Spend where
  note : Pool5Note
  spendKey : Hash256
  leafIdx : UInt32
  path : List Pool5QuadStep
  nullifier : Hash256
  deriving DecidableEq

@[expose] def pool5Owner (H : Hash256 → Hash256 → Hash256) (key : Hash256) : Hash256 :=
  H ⟨jsBindTag, 0, 0, 1⟩ key

@[expose] def pool5SpendTag (H : Hash256 → Hash256 → Hash256)
    (key : Hash256) (idx : UInt32) : Hash256 :=
  H ⟨jsRouteTag, idx.toUInt64, 0, 1⟩ key

@[expose] def pool5Nullifier (H : Hash256 → Hash256 → Hash256)
    (cm key : Hash256) (idx : UInt32) : Hash256 :=
  deriveNoteNullifier H cm (pool5SpendTag H key idx) (.recipientClaim key)

@[expose] def pool5PendingOk (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (cm : Hash256) (p : Pool5Spend) : Bool :=
  match ledger.pending cm with
  | none => true
  | some n =>
    (pool5SpendTag H p.spendKey p.leafIdx == n.spendTag) &&
      noteClaimAllowed H ledger.nowSeconds cm n (.recipientClaim p.spendKey)

@[expose] def pool5SpendOk (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (asset : Hash256) (p : Pool5Spend) : Bool :=
  let cm := pool5Commit H p.note
  (p.note.assetId == asset) && (pool5Owner H p.spendKey == p.note.owner) &&
    decide (p.leafIdx.toNat < ledger.nextLeaf) && (cm != pool5Empty) &&
    pool5PendingOk H ledger cm p &&
    verifyPool5Path p.leafIdx cm ledger.root p.path &&
    (p.nullifier == pool5Nullifier H cm p.spendKey p.leafIdx) && !ledger.spent p.nullifier

structure Pool5JoinSplitTx where
  assetId : Hash256
  inputs : List Pool5Spend
  outputs : List (Pool5Note × Hash256)
  publicDeposit : Nat
  publicWithdraw : Nat
  relayerFee : Nat
  routeTag : UInt64
  bindTag : UInt64
  insertions : List (UInt32 × List Pool5QuadStep) := []
  deriving DecidableEq

/-- Widen before addition so neither an intermediate nor the final sum wraps. -/
@[expose] def Pool5JoinSplitTx.inValues (tx : Pool5JoinSplitTx) :=
  tx.inputs.map fun p => p.note.amount.toNat

@[expose] def Pool5JoinSplitTx.outValues (tx : Pool5JoinSplitTx) :=
  tx.outputs.map fun p => p.1.amount.toNat

@[expose] def Pool5JoinSplitTx.nullifiers (tx : Pool5JoinSplitTx) :=
  tx.inputs.map Pool5Spend.nullifier

@[expose] def pool5TransactionOk (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (tx : Pool5JoinSplitTx) : Bool :=
  decide (ledger.nextLeaf + tx.outputs.length ≤ pool5Arity ^ pool5Depth) &&
  (tx.routeTag == jsRouteTag) && (tx.bindTag == jsBindTag) && (tx.routeTag != tx.bindTag) &&
  decide tx.nullifiers.Nodup &&
  tx.inputs.all (pool5SpendOk H ledger tx.assetId) &&
  tx.outputs.all (fun p => (p.1.assetId == tx.assetId) && (pool5Commit H p.1 == p.2)) &&
  decide (listSumNat tx.inValues + tx.publicDeposit < u64Ceiling) &&
  (listSumNat tx.inValues + tx.publicDeposit ==
   listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee)

/-- The transfer and output installation form one atomic transition. The ledger
adapter authenticates public deposits and applies withdrawals and fees on success. -/
@[expose] def applyPool5JoinSplitWith (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (tx : Pool5JoinSplitTx) : Option NullifierLedger :=
  if pool5TransactionOk H ledger tx then
    (pool5InstallOutputs ledger.root ledger.nextLeaf tx.outputs tx.insertions).map fun root =>
      { ledger with root, nextLeaf := ledger.nextLeaf + tx.outputs.length,
                    spent := fun nf => ledger.spent nf || tx.nullifiers.contains nf }
  else none

@[expose] def applyPool5JoinSplit : NullifierLedger → Pool5JoinSplitTx → Option NullifierLedger :=
  applyPool5JoinSplitWith defaultCompress256

@[expose] def checkPool5JoinSplit (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (tx : Pool5JoinSplitTx) : Bool :=
  (applyPool5JoinSplitWith H ledger tx).isSome

theorem applyPool5JoinSplit_effects (H : Hash256 → Hash256 → Hash256)
    (ledger ledger' : NullifierLedger) (tx : Pool5JoinSplitTx)
    (ok : applyPool5JoinSplitWith H ledger tx = some ledger') :
    checkPool5JoinSplit H ledger tx = true ∧
    pool5InstallOutputs ledger.root ledger.nextLeaf tx.outputs tx.insertions = some ledger'.root ∧
    ledger'.nextLeaf = ledger.nextLeaf + tx.outputs.length ∧
    ledger'.pending = ledger.pending ∧ ledger'.nowSeconds = ledger.nowSeconds ∧
    (∀ nf, ledger'.spent nf = (ledger.spent nf || tx.nullifiers.contains nf)) := by
  refine ⟨by rw [checkPool5JoinSplit, ok]; rfl, ?_⟩
  unfold applyPool5JoinSplitWith at ok
  split at ok
  · cases h : pool5InstallOutputs ledger.root ledger.nextLeaf tx.outputs tx.insertions with
    | none => rw [h] at ok; cases ok
    | some r =>
      rw [h] at ok
      cases ok
      exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · cases ok

theorem pool5JoinSplit_value_conserved (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (tx : Pool5JoinSplitTx)
    (hOk : checkPool5JoinSplit H ledger tx = true) :
    listSumNat tx.inValues + tx.publicDeposit =
      listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee ∧
    listSumNat tx.inValues + tx.publicDeposit < u64Ceiling ∧ tx.routeTag ≠ tx.bindTag ∧
    tx.nullifiers.Nodup ∧
    (∀ p ∈ tx.inputs, p.note.assetId = tx.assetId ∧
      verifyPool5Path p.leafIdx (pool5Commit H p.note) ledger.root p.path = true ∧
      p.nullifier = pool5Nullifier H (pool5Commit H p.note) p.spendKey p.leafIdx ∧
      ledger.spent p.nullifier = false ∧
      pool5PendingOk H ledger (pool5Commit H p.note) p = true ∧
      p.leafIdx.toNat < ledger.nextLeaf) ∧
    (∀ p ∈ tx.outputs, p.1.assetId = tx.assetId ∧ pool5Commit H p.1 = p.2) ∧
    ledger.nextLeaf + tx.outputs.length ≤ pool5Arity ^ pool5Depth := by
  have hv : pool5TransactionOk H ledger tx = true := by
    unfold checkPool5JoinSplit applyPool5JoinSplitWith at hOk
    split at hOk
    · assumption
    · cases hOk
  simp only [pool5TransactionOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨cap, _⟩, _⟩, ht⟩, hn⟩, hi⟩, ho⟩, hb⟩, he⟩ := hv
  refine ⟨he, hb, ht, hn, ?_, ho, cap⟩
  intro p hp
  have ok := hi p hp
  simp only [pool5SpendOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1.1, ok.1.1.2, ok.1.2, ok.2, ok.1.1.1.2, ok.1.1.1.1.1.2⟩

theorem pool5_pending_input_nullifier (H : Hash256 → Hash256 → Hash256)
    (ledger : NullifierLedger) (tx : Pool5JoinSplitTx) (p : Pool5Spend) (n : PendingNote)
    (path : NoteClaimPath) (ok : checkPool5JoinSplit H ledger tx = true)
    (mem : p ∈ tx.inputs) (hp : ledger.pending (pool5Commit H p.note) = some n) :
    p.nullifier = deriveNoteNullifier H (pool5Commit H p.note) n.spendTag path ∧
      ledger.spent p.nullifier = false := by
  obtain ⟨_, _, nf, fresh, pending, _⟩ :=
    (pool5JoinSplit_value_conserved H ledger tx ok).2.2.2.2.1 p mem
  simp only [pool5PendingOk, hp, Bool.and_eq_true, beq_iff_eq] at pending
  have htag := pending.1
  refine ⟨?_, fresh⟩
  rw [nf, pool5Nullifier, htag]
  rfl

/-- Any previously claimed or reclaimed commitment is excluded, even if
the later transaction supplies another index, key, path or nullifier. -/
theorem reclaimed_note_cannot_joinsplit_double_spend (H : Hash256 → Hash256 → Hash256)
    (ledger ledger' : NullifierLedger) (path : NoteClaimPath)
    (tx : Pool5JoinSplitTx) (p : Pool5Spend) (mem : p ∈ tx.inputs)
    (used : spendNoteWithPath H ledger (pool5Commit H p.note) path = some ledger') :
    checkPool5JoinSplit H ledger' tx = false ∧ applyPool5JoinSplitWith H ledger' tx = none := by
  have blocked : checkPool5JoinSplit H ledger' tx ≠ true := by
    intro ok
    unfold spendNoteWithPath at used
    cases hp : ledger.pending (pool5Commit H p.note) with
    | none => rw [hp] at used; cases used
    | some n =>
      simp only [hp] at used
      split at used
      · cases used
        obtain ⟨nf, fresh⟩ := pool5_pending_input_nullifier H _ tx p n path ok mem hp
        simp only [nf, beq_self_eq_true, Bool.or_true] at fresh
        cases fresh
      · cases used
  unfold checkPool5JoinSplit at blocked ⊢
  cases h : applyPool5JoinSplitWith H ledger' tx with
  | none => exact ⟨rfl, rfl⟩
  | some l =>
    exact absurd (by rw [h]; rfl) blocked

theorem joinsplit_spent_note_cannot_reclaim (H : Hash256 → Hash256 → Hash256)
    (ledger ledger' : NullifierLedger) (path : NoteClaimPath)
    (tx : Pool5JoinSplitTx) (p : Pool5Spend) (mem : p ∈ tx.inputs)
    (used : applyPool5JoinSplitWith H ledger tx = some ledger') :
    spendNoteWithPath H ledger' (pool5Commit H p.note) path = none := by
  obtain ⟨ok, _, _, hp, _, spent⟩ := applyPool5JoinSplit_effects H _ _ _ used
  rw [spendNoteWithPath, hp]
  cases h : ledger.pending (pool5Commit H p.note) with
  | none => rfl
  | some n =>
    have hn := (pool5_pending_input_nullifier H ledger tx p n path ok mem h).1
    have burned : ledger'.spent p.nullifier = true := by
      rw [spent, List.contains_iff_mem.mpr (show p.nullifier ∈ tx.nullifiers from
        List.mem_map.mpr ⟨p, mem, rfl⟩), Bool.or_true]
    rw [hn] at burned
    simp only [burned, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ## Atomic batch execution

The equality sums the public and private legs separately for each asset.
The nullifier list covers *all* assets and includes every transaction. -/

@[expose] def applyPool5Batch : NullifierLedger → List Pool5JoinSplitTx → Option NullifierLedger
  | l, [] => some l
  | l, tx::ts => (applyPool5JoinSplit l tx).bind fun l' => applyPool5Batch l' ts

@[expose] def Pool5JoinSplitTx.supply (asset : Hash256) (tx : Pool5JoinSplitTx) : Nat :=
  if tx.assetId == asset then listSumNat tx.inValues + tx.publicDeposit else 0

@[expose] def Pool5JoinSplitTx.uses (asset : Hash256) (tx : Pool5JoinSplitTx) : Nat :=
  if tx.assetId == asset then listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee else 0

theorem applyPool5Batch_conservation (ledger final : NullifierLedger)
    (ts : List Pool5JoinSplitTx) (ok : applyPool5Batch ledger ts = some final) (asset : Hash256) :
    (ts.map (Pool5JoinSplitTx.supply asset)).sum =
      (ts.map (Pool5JoinSplitTx.uses asset)).sum := by
  induction ts generalizing ledger with
  | nil => rfl
  | cons tx ts ih =>
    rw [applyPool5Batch] at ok
    cases h : applyPool5JoinSplit ledger tx with
    | none => rw [h] at ok; cases ok
    | some next =>
      rw [h] at ok
      have valid := (applyPool5JoinSplit_effects defaultCompress256 ledger next tx h).1
      have balance := (pool5JoinSplit_value_conserved _ _ _ valid).1
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih next ok,
        Pool5JoinSplitTx.supply, Pool5JoinSplitTx.uses, balance]

theorem applyPool5Batch_no_double_spend (ledger final : NullifierLedger)
    (ts : List Pool5JoinSplitTx) (ok : applyPool5Batch ledger ts = some final) :
    let nfs := ts.flatMap Pool5JoinSplitTx.nullifiers
    nfs.Nodup ∧ (∀ nf ∈ nfs, ledger.spent nf = false) ∧
      (∀ nf, final.spent nf = (ledger.spent nf || nfs.contains nf)) := by
  induction ts generalizing ledger with
  | nil =>
    cases ok
    simp
  | cons tx ts ih =>
    rw [applyPool5Batch] at ok
    cases h : applyPool5JoinSplit ledger tx with
    | none => rw [h] at ok; cases ok
    | some next =>
      rw [h] at ok
      obtain ⟨nodup, later, finalSpent⟩ := ih next ok
      obtain ⟨valid, _, _, _, _, update⟩ :=
        applyPool5JoinSplit_effects defaultCompress256 ledger next tx h
      obtain ⟨_, _, _, unique, inputs, _⟩ := pool5JoinSplit_value_conserved _ _ _ valid
      dsimp only
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨⟨unique, nodup, ?_⟩, ?_, ?_⟩
      · intro a ha b hb e
        subst b
        have fresh := later a hb
        rw [update, List.contains_iff_mem.mpr ha, Bool.or_true] at fresh
        cases fresh
      · intro x mem
        rcases List.mem_append.mp mem with now | after
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp now
          exact (inputs p hp).2.2.2.1
        · have fresh := later x after
          rw [update, Bool.or_eq_false_iff] at fresh
          exact fresh.1
      · intro nf
        rw [finalSpent, update, List.contains_append, Bool.or_assoc]

/-- A spend and a seven-day reclaim are both individually permitted at the
same checkpoint. They exclude each other only after the first transition.
The authorization fixture uses a projection, retaining the real tree. -/
theorem pool5_pending_interleaving_witness :
    let H := fun (_ y : Hash256) => y
    let x : Hash256 := ⟨1, 2, 3, 4⟩
    let y : Hash256 := ⟨5, 6, 7, 8⟩
    let note : Pool5Note := ⟨x, 7, x, y⟩
    let path := List.replicate pool5Depth (Pool5QuadStep.mk pool5Empty pool5Empty pool5Empty)
    let p : Pool5Spend := ⟨note, x, 0, path, x⟩
    let tx : Pool5JoinSplitTx := ⟨x, [p], [], 0, 6, 1, jsRouteTag, jsBindTag, []⟩
    let ledger : NullifierLedger :=
      ⟨pool5QuadRoot 0 y path, fun _ => false, 604800, fun _ => some ⟨0,x,y,x⟩, 1⟩
    ∃ reclaimed paid,
      spendNoteWithPath H ledger y (.senderReclaim y) = some reclaimed ∧
      applyPool5JoinSplitWith H ledger tx = some paid ∧
      applyPool5JoinSplitWith H reclaimed tx = none ∧
      spendNoteWithPath H paid y (.senderReclaim y) = none := by
  intro H x y note path p tx ledger
  have claimable : ∃ l, spendNoteWithPath H ledger y (.senderReclaim y) = some l := by
    have allowed : noteClaimAllowed H 604800 y ⟨0,x,y,x⟩ (.senderReclaim y) = true := by
      simp [noteClaimAllowed,H,pendingReclaimDays]
    simp only [spendNoteWithPath, ledger, allowed, Bool.not_false, Bool.true_and, ↓reduceIte]
    exact ⟨_,rfl⟩
  have payable : ∃ l, applyPool5JoinSplitWith H ledger tx = some l := by
    have member : verifyPool5Path p.leafIdx (pool5Commit H p.note) ledger.root p.path = true := by
      simp [verifyPool5Path, p, ledger, H, pool5Commit, note, path]
    have spend : pool5SpendOk H ledger x p = true := by
      simp only [pool5SpendOk, member]
      simp [p, note, H, pool5Owner, pool5PendingOk, ledger, pool5Commit, pool5Empty,
        pool5Nullifier, pool5SpendTag, deriveNoteNullifier, noteClaimAllowed, y]
    have valid : pool5TransactionOk H ledger tx = true := by
      simp only [pool5TransactionOk, tx, List.all_cons, spend]
      rfl
    simp only [applyPool5JoinSplitWith, valid, ↓reduceIte, tx, pool5InstallOutputs, Option.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨reclaimed, reclaim⟩ := claimable
  obtain ⟨paid, spent⟩ := payable
  exact ⟨reclaimed, paid, reclaim, spent,
    (reclaimed_note_cannot_joinsplit_double_spend H ledger reclaimed (.senderReclaim y)
      tx p (.head _) reclaim).2,
    joinsplit_spent_note_cannot_reclaim H ledger paid (.senderReclaim y) tx p (.head _) spent⟩

end Aurora.Protocol.CustodyAndSettlement
end
