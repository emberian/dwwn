module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VenueAuthority

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi

/-! ## Stateless MMR opening

The authenticated root is a ledger input. Untrusted witnesses supply the
peaks from lowest to highest, with one empty slot per zero bit of the size.
Only append can extend the log. No per-recipient public spent table is used. -/

abbrev MmrFrontier := List (Option Hash256)

structure MmrReceipt where
  vaultId : UInt64
  epoch : UInt64
  note : Pool5Note
  deriving DecidableEq

@[expose] def mmrSize : MmrFrontier → Nat
  | [] => 0
  | none :: ps => 2 * mmrSize ps
  | some _ :: ps => 2 * mmrSize ps + 1

@[expose] def mmrRoot (H : Hash256 → Hash256 → Hash256) : MmrFrontier → Hash256
  | [] => ⟨0x4d4d52524f4f54, 0, 0, 0⟩
  | none :: ps => H ⟨0x4d4d52524f4f54, 1, 0, 0⟩ (mmrRoot H ps)
  | some p :: ps => H (H ⟨0x4d4d52524f4f54, 2, 0, 0⟩ p) (mmrRoot H ps)

@[expose] def mmrCarry (H : Hash256 → Hash256 → Hash256) : Hash256 → MmrFrontier → MmrFrontier
  | x, [] => [some x]
  | x, none :: ps => some x :: ps
  | x, some left :: ps => none :: mmrCarry H (H left x) ps

theorem mmrCarry_size (H : Hash256 → Hash256 → Hash256) (x : Hash256) (ps : MmrFrontier) :
    mmrSize (mmrCarry H x ps) = mmrSize ps + 1 := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | none => rfl
    | some left => rw [mmrCarry, mmrSize, mmrSize, ih, Nat.mul_succ]

/-- The scanner only needs the note commitment to authenticate the local
slot. Waiving an unreadable note is an explicit irreversible owner action. -/
@[expose] def sealedMmrLeaf (H : Hash256 → Hash256 → Hash256) (id epoch : UInt64)
    (i : Nat) (cm : Hash256) : Hash256 :=
  H ⟨0x4d4d524c454146, id, epoch, UInt64.ofNat i⟩ cm

@[expose] def mmrLeaf (H : Hash256 → Hash256 → Hash256) (r : MmrReceipt) (i : Nat) : Hash256 :=
  sealedMmrLeaf H r.vaultId r.epoch i (pool5Commit H r.note)

@[expose] def appendMmrReceipt (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (r : MmrReceipt) : Option Hash256 :=
  if ps.length ≤ 64 ∧ mmrSize ps + 1 < u64Ceiling ∧ r.note.amount.toNat < u64Ceiling ∧
      mmrRoot H ps = root then
    let next := mmrCarry H (mmrLeaf H r (mmrSize ps)) ps
    if next.length ≤ 64 then some (mmrRoot H next) else none
  else none

/-- Climb one peak level per sibling. At the terminal level all larger
mountains must be to our left, so the remaining index is exactly twice
the size of the remaining frontier. This also fixes the empty-path case. -/
@[expose] def mmrMember (H : Hash256 → Hash256 → Hash256) :
    MmrFrontier → Nat → Hash256 → List MerkleStep256 → Bool
  | [], _, _, _ => false
  | p :: ps, i, x, [] => decide (i = 2 * mmrSize ps ∧ p = some x)
  | _ :: ps, i, x, s :: path =>
    indexedPathOk (i % 2) [s] && mmrMember H ps (i / 2) (computeMerkleRoot256 H x [s]) path

@[expose] def checkMmrReceipt (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (r : MmrReceipt) (i : Nat) (path : List MerkleStep256) : Bool :=
  decide (ps.length ≤ 64 ∧ i < mmrSize ps ∧ r.note.amount.toNat < u64Ceiling ∧ mmrRoot H ps = root) &&
    mmrMember H ps i (mmrLeaf H r i) path

@[expose] def mmrFreshPath : MmrFrontier → List MerkleStep256
  | [] => []
  | none :: _ => []
  | some left :: ps => ⟨left, false⟩ :: mmrFreshPath ps

theorem mmrMember_carry (H : Hash256 → Hash256 → Hash256) (ps : MmrFrontier) (x : Hash256) :
    mmrMember H (mmrCarry H x ps) (mmrSize ps) x (mmrFreshPath ps) = true := by
  induction ps generalizing x with
  | nil => rw [mmrCarry, mmrFreshPath, mmrMember, decide_eq_true_eq]; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    cases p with
    | none => rw [mmrCarry, mmrFreshPath, mmrMember, decide_eq_true_eq]; exact ⟨rfl,rfl⟩
    | some left =>
      rw [mmrCarry, mmrFreshPath, mmrMember, mmrSize, Nat.add_comm _ 1, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add]
      exact ih (H left x)

/-- Every accepted stateless append supplies an opening for its new leaf. -/
theorem appendMmrReceipt_opens (H : Hash256 → Hash256 → Hash256) (root root' : Hash256)
    (ps : MmrFrontier) (r : MmrReceipt) (ok : appendMmrReceipt H root ps r = some root') :
    let next := mmrCarry H (mmrLeaf H r (mmrSize ps)) ps
    mmrRoot H ps = root ∧ mmrSize next = mmrSize ps + 1 ∧
    checkMmrReceipt H root' next r (mmrSize ps) (mmrFreshPath ps) = true := by
  unfold appendMmrReceipt at ok
  split at ok
  · rename_i h
    dsimp only at ok
    split at ok
    · rename_i len
      cases ok
      refine ⟨h.2.2.2, mmrCarry_size _ _ _, ?_⟩
      rw [checkMmrReceipt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨len, by rw [mmrCarry_size]; exact Nat.lt_succ_self _, h.2.2.1, rfl⟩,
        mmrMember_carry _ _ _⟩
    · cases ok
  · cases ok

/-! ## The 64-bit private window

Arithmetic extraction avoids a machine shift by 64 (which wraps the shift
count on some targets). Packing is a fixed 64-iteration circuit. -/

@[expose] def windowBit (word i : Nat) : Bool := decide (word / 2 ^ i % 2 = 1)

@[expose] def packWindow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (f 0).toNat + 2 * packWindow n (fun j => f (j + 1))

theorem packWindow_lt (n : Nat) (f : Nat → Bool) : packWindow n f < 2 ^ n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [packWindow, Nat.pow_succ, Nat.mul_comm (2 ^ n)]
    have le := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (ih fun j => f (j + 1)))
    rw [Nat.mul_succ, Nat.add_comm _ 2] at le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (f 0).toNat_lt _) le

theorem windowBit_pack (n : Nat) (f : Nat → Bool) (i : Nat) (lt : i < n) :
    windowBit (packWindow n f) i = f i := by
  induction n generalizing i f with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases i with
    | zero =>
      rw [windowBit, packWindow, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      cases f 0 <;> rfl
    | succ i =>
      rw [windowBit, packWindow, Nat.pow_succ, Nat.mul_comm (2 ^ i), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (f 0).toNat_lt, Nat.zero_add]
      exact ih (fun j => f (j + 1)) i (Nat.lt_of_succ_lt_succ lt)

@[expose] def BonsaiVault.spent (v : BonsaiVault) (i : Nat) : Bool :=
  if i < v.mmrCursor.toNat then true
  else if i - v.mmrCursor.toNat < 64 then
    windowBit v.spentWindowBitmap.toNat (i - v.mmrCursor.toNat)
  else false

@[expose] def BonsaiVault.mark (v : BonsaiVault) (i : Nat) : Option BonsaiVault :=
  if i - v.mmrCursor.toNat < 64 ∧ v.spent i = false then
    let word := packWindow 64 fun j =>
      decide (v.mmrCursor.toNat + j = i) || v.spent (v.mmrCursor.toNat + j)
    some { v with spentWindowBitmap := UInt64.ofNat word }
  else none

/-- Exact update for all absolute indices, including those outside the window. -/
theorem mark_spent (v w : BonsaiVault) (i : Nat) (ok : v.mark i = some w) (j : Nat) :
    w.spent j = (decide (j = i) || v.spent j) := by
  unfold BonsaiVault.mark at ok
  split at ok
  · rename_i h
    cases ok
    unfold BonsaiVault.spent
    dsimp only
    rcases Nat.lt_or_ge j v.mmrCursor.toNat with old | fresh
    · simp only [ite_eq_left old, Bool.or_true]
    rw [ite_eq_right (Nat.not_lt_of_ge fresh), ite_eq_right (Nat.not_lt_of_ge fresh)]
    rcases Nat.lt_or_ge (j - v.mmrCursor.toNat) 64 with inside | outside
    · rw [ite_eq_left inside, UInt64.toNat_ofNat_of_lt' (packWindow_lt 64 _),
        windowBit_pack _ _ _ inside, Nat.add_sub_of_le fresh]
      simp only [ite_eq_right (Nat.not_lt_of_ge fresh), ite_eq_left inside]
    · have ne : j ≠ i := fun e => Nat.not_lt_of_ge outside (e.symm ▸ h.1)
      simp only [ite_eq_right (Nat.not_lt_of_ge outside), decide_eq_false ne, Bool.false_or]
  · cases ok

@[expose] def BonsaiVault.shifted (v : BonsaiVault) (d : Nat) : BonsaiVault :=
  { v with mmrCursor := UInt64.ofNat (v.mmrCursor.toNat + d)
           spentWindowBitmap := UInt64.ofNat (v.spentWindowBitmap.toNat / 2 ^ d) }

private theorem shifted_spent (v : BonsaiVault) (d : Nat)
    (bound : v.mmrCursor.toNat + d < u64Ceiling) :
    let w := v.shifted d
    w.mmrCursor.toNat = v.mmrCursor.toNat + d ∧
      ∀ i, w.spent i = (decide (i < w.mmrCursor.toNat) || v.spent i) := by
  dsimp only [BonsaiVault.shifted]
  have cur := UInt64.toNat_ofNat_of_lt' bound
  refine ⟨cur, fun i => ?_⟩
  unfold BonsaiVault.spent
  dsimp only
  have word : v.spentWindowBitmap.toNat / 2 ^ d < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le v.spentWindowBitmap.toNat_lt
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  rw [cur, UInt64.toNat_ofNat_of_lt' word]
  rcases Nat.lt_or_ge i (v.mmrCursor.toNat + d) with before | after
  · rw [ite_eq_left before, decide_eq_true before, Bool.true_or]
  · have old := Nat.le_trans (Nat.le_add_right _ _) after
    rw [ite_eq_right (Nat.not_lt_of_ge after), ite_eq_right (Nat.not_lt_of_ge old),
      decide_eq_false (Nat.not_lt_of_ge after), Bool.false_or]
    have align : d + (i - (v.mmrCursor.toNat + d)) = i - v.mmrCursor.toNat := by
      symm
      apply (Nat.sub_eq_iff_eq_add' old).mpr
      rw [← Nat.add_assoc, Nat.add_sub_of_le after]
    rcases Nat.lt_or_ge (i - v.mmrCursor.toNat) 64 with inside | outside
    · have lt := Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_add_right _ d) i) inside
      rw [ite_eq_left lt, ite_eq_left inside, windowBit, windowBit, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, align]
    · rw [ite_eq_right (Nat.not_lt_of_ge outside)]
      split
      · rw [windowBit, Nat.div_div_eq_div_mul, ← Nat.pow_add, align, Nat.div_eq_of_lt
          (Nat.lt_of_lt_of_le v.spentWindowBitmap.toNat_lt (Nat.pow_le_pow_right (by decide) outside))]
        rfl
      · rfl

/-- Advance only across a consumed prefix. Do the addition in Nat before narrowing. -/
@[expose] def BonsaiVault.prune (v : BonsaiVault) (d : Nat) : Option BonsaiVault :=
  if d ≤ 64 ∧ v.mmrCursor.toNat + d < u64Ceiling ∧
      (List.range d).all (fun j => v.spent (v.mmrCursor.toNat + j)) = true then
    some (v.shifted d)
  else none

theorem prune_spent (v w : BonsaiVault) (d : Nat) (ok : v.prune d = some w) :
    w.mmrCursor.toNat = v.mmrCursor.toNat + d ∧ ∀ i, w.spent i = v.spent i := by
  unfold BonsaiVault.prune at ok
  split at ok
  · rename_i h
    cases ok
    obtain ⟨cur,spent⟩ := shifted_spent v d h.2.1
    refine ⟨cur, fun i => ?_⟩
    rw [spent,cur]
    rcases Nat.lt_or_ge i (v.mmrCursor.toNat + d) with before | after
    · rw [decide_eq_true before, Bool.true_or]
      rcases Nat.lt_or_ge i v.mmrCursor.toNat with prior | later
      · rw [BonsaiVault.spent, ite_eq_left prior]
      · have used := List.all_eq_true.mp h.2.2 _ (List.mem_range.mpr
          (Nat.sub_lt_left_of_lt_add later before))
        rw [Nat.add_sub_of_le later] at used
        exact used.symm
    · rw [decide_eq_false (Nat.not_lt_of_ge after), Bool.false_or]
  · cases ok

/-- A sparse recipient scans an authenticated public envelope. No amount,
asset, owner key, salt or spend preimage is needed for this operation. -/
structure PublicMmrHeader where
  recipientTag : UInt64
  epoch : UInt64
  noteCommit : Hash256
  deriving DecidableEq, Repr

abbrev PublicMmrOpening := Nat × PublicMmrHeader × List MerkleStep256

@[expose] def PublicMmrHeader.ofReceipt (H : Hash256 → Hash256 → Hash256)
    (r : MmrReceipt) : PublicMmrHeader := ⟨r.vaultId, r.epoch, pool5Commit H r.note⟩

@[expose] def foreignMmrSlot (H : Hash256 → Hash256 → Hash256) (ps : MmrFrontier)
    (v : BonsaiVault) (j : Nat) (x : PublicMmrOpening) : Bool :=
  let h := x.2.1
  decide (x.1 = v.mmrCursor.toNat + j ∧ h.recipientTag ≠ v.vaultId ∧ x.1 < mmrSize ps) &&
    mmrMember H ps x.1 (sealedMmrLeaf H h.recipientTag h.epoch x.1 h.noteCommit) x.2.2

/-- Check the root once, prove exact coverage with no gap, then shift once.
The ledger installs the returned vault only against its current opening. -/
@[expose] def skipForeignMmrRange (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (v : BonsaiVault) (headers : List PublicMmrOpening) : Option BonsaiVault :=
  if ps.length ≤ 64 ∧ headers.length ≤ 64 ∧ v.mmrCursor.toNat + headers.length < u64Ceiling ∧
      mmrRoot H ps = root ∧ headers.zipIdx.all (fun x => foreignMmrSlot H ps v x.2 x.1) = true then
    some (v.shifted headers.length)
  else none

theorem skipForeignMmrRange_sound (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (v w : BonsaiVault) (xs : List PublicMmrOpening)
    (ok : skipForeignMmrRange H root ps v xs = some w) :
    mmrRoot H ps = root ∧ w.mmrCursor.toNat = v.mmrCursor.toNat + xs.length ∧
    w.portfolioDigest = v.portfolioDigest ∧
    (∀ i, w.spent i = (decide (i < w.mmrCursor.toNat) || v.spent i)) ∧
    ∀ (x : PublicMmrOpening) j, (x,j) ∈ xs.zipIdx →
      x.1 = v.mmrCursor.toNat + j ∧ x.2.1.recipientTag ≠ v.vaultId ∧
      mmrMember H ps x.1 (sealedMmrLeaf H x.2.1.recipientTag x.2.1.epoch x.1
        x.2.1.noteCommit) x.2.2 = true := by
  unfold skipForeignMmrRange at ok
  split at ok
  · rename_i h
    cases ok
    obtain ⟨cur, spent⟩ := shifted_spent v xs.length h.2.2.1
    refine ⟨h.2.2.2.1,cur,rfl,spent,fun x j member => ?_⟩
    have gate := List.all_eq_true.mp h.2.2.2.2 _ member
    simp only [foreignMmrSlot, Bool.and_eq_true, decide_eq_true_eq] at gate
    exact ⟨gate.1.1,gate.1.2.1,gate.2⟩
  · cases ok

/-- Project a history of marks (left) and prefix advances (right) onto
private replay state. Every successful prefix preserves prior consumption. -/
@[expose] def replayTrace : BonsaiVault → List (Nat ⊕ Nat) → Option BonsaiVault
  | v, [] => some v
  | v, a :: actions => (Sum.elim v.mark v.prune a).bind fun w => replayTrace w actions

theorem receipts_never_reopen (v w : BonsaiVault) (actions : List (Nat ⊕ Nat))
    (ok : replayTrace v actions = some w) (i : Nat) (used : v.spent i = true) :
    w.mark i = none := by
  induction actions generalizing v with
  | nil =>
    cases ok
    simp only [BonsaiVault.mark, used, Bool.true_eq_false, and_false, ↓reduceIte]
  | cons a rest ih =>
    rw [replayTrace] at ok
    cases h : Sum.elim v.mark v.prune a with
    | none => rw [h] at ok; cases ok
    | some u =>
      rw [h] at ok
      apply ih u ok
      cases a with
      | inl j => rw [mark_spent v u j h, used, Bool.or_true]
      | inr d => rw [(prune_spent v u d h).2, used]

/-- A foreign leaf may be skipped, but never credited. A local leaf also
requires the Pool5 spend key. The returned note is the exact credit leg. -/
@[expose] def scanMmrReceipt (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (v : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (spendKey : Hash256) :
    Option (BonsaiVault × Option Pool5Note) :=
  if v.custody.authorizes signers && checkMmrReceipt H root ps r i path then
    if r.vaultId = v.vaultId then
      if pool5Owner H spendKey = r.note.owner then (v.mark i).map (·, some r.note)
      else none
    else (v.mark i).map (·, none)
  else none

@[expose] def tachyonEpochNullifier (H : Hash256 → Hash256 → Hash256)
    (spendKey noteId : Hash256) (epoch : UInt64) : Hash256 :=
  H ⟨0x54414348594f4e, epoch, 0, 0⟩ (H spendKey noteId)

/-- Authenticated exit state, separate from private incoming-receipt marks.
Only nullifiers of the current epoch survive. -/
structure TachyonWindow where
  epoch : UInt64
  exits : List Hash256
  deriving DecidableEq

@[expose] def TachyonWindow.advance (w : TachyonWindow) (now : UInt64) : TachyonWindow :=
  if w.epoch.toNat < now.toNat then ⟨now, []⟩ else w

@[expose] def TachyonWindow.burn (w : TachyonWindow) (now expiryEpoch : UInt64)
    (nf : Hash256) : Option TachyonWindow :=
  let live := w.advance now
  if live.epoch = now ∧ expiryEpoch = now ∧ nf ∉ live.exits then
    some ⟨now, nf :: live.exits⟩
  else none

theorem tachyon_single_epoch (w w' : TachyonWindow) (now epoch : UInt64) (nf : Hash256)
    (ok : w.burn now epoch nf = some w') :
    epoch = now ∧ w'.burn now epoch nf = none ∧
    ∀ later : UInt64, now.toNat < later.toNat →
      w'.advance later = ⟨later, []⟩ ∧ w'.burn later epoch nf = none := by
  unfold TachyonWindow.burn at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨h.2.1, ?_, fun later lt => ?_⟩
    · simp only [TachyonWindow.burn, TachyonWindow.advance, Nat.lt_irrefl, ↓reduceIte,
        List.mem_cons, true_or, not_true_eq_false, and_false]
    · have ne : epoch ≠ later := by
        rw [h.2.1]
        exact fun eq => Nat.ne_of_lt lt (congrArg UInt64.toNat eq)
      simp only [TachyonWindow.burn, TachyonWindow.advance, lt, ne, false_and, and_false, ↓reduceIte, and_self]
  · cases ok

/-- The current authenticated vault opening is a compressed historical
non-spend witness. Every credit and exit marks its permanent MMR index.
After the epoch set rotates, a previous spend still prevents another mark,
including after pruning. The birth epoch stays bound to the MMR leaf.
Only the one-epoch public exit set uses the current epoch. -/
@[expose] def tachyonExit (H : Hash256 → Hash256 → Hash256) (root : Hash256)
    (ps : MmrFrontier) (v : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (spendKey : Hash256)
    (w : TachyonWindow) (now : UInt64) (historical : Option Hash256 := none) :
    Option (BonsaiVault × TachyonWindow × Pool5Note) := do
  guard (v.tachyonEpoch.toNat ≤ now.toNat ∧ r.epoch.toNat ≤ now.toNat ∧
    (r.epoch = now ∨ historical = some (commitBonsaiVault H v)))
  let (v', credit) ← scanMmrReceipt H root ps v signers r i path spendKey
  let note ← credit
  let nf := tachyonEpochNullifier H spendKey (mmrLeaf H r i) now
  let w' ← w.burn now now nf
  return ({v' with tachyonEpoch := now}, w', note)

theorem vault_window_witness :
    let p : Hash256 := ⟨1,0,0,0⟩
    let a : Hash256 := ⟨2,0,0,0⟩
    let b : Hash256 := ⟨3,0,0,0⟩
    let v : BonsaiVault := ⟨1, ⟨p,a,b⟩, p, b, 0, 2, 0, a⟩
    v.custody.valid = true ∧ v.custody.authorizes [p,p] = false ∧
    v.custody.authorizes [a,b] = true ∧ v.custody.authorizes [p,b] = true ∧
    v.mark 1 = none ∧ v.mark 64 = none ∧ v.prune 2 = none ∧
    (replayTrace v [.inl 0, .inr 2]).map (fun t => (t.mmrCursor, t.spentWindowBitmap)) = some (2,0) ∧
    (TachyonWindow.mk 7 [a]).burn 8 8 b = some ⟨8,[b]⟩ := by
  intro p a b v
  have valid : v.custody.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 3),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (2 : UInt64) ≠ 3)⟩
  refine ⟨valid, (p12_no_vault_moves_on_program_alone v [p,p] ?_),
    (parties_quorum v valid).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hk
    exact hk
  · rw [ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    exact .inr ⟨List.mem_cons_self, .inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · unfold v a b p
    decide +kernel
  · rfl
  · unfold v a b p
    decide +kernel
  · unfold v a b p
    decide +kernel
  · rfl

@[expose] def waiveMmrReceipt (H : Hash256 → Hash256 → Hash256) (old root : Hash256)
    (ps : MmrFrontier) (v : BonsaiVault) (signers : List Hash256)
    (epoch : UInt64) (i : Nat) (path : List MerkleStep256) (cm : Hash256) : Option BonsaiVault :=
  if commitBonsaiVault H v = old ∧ v.custody.ownerKey ∈ signers ∧
      v.custody.authorizes signers = true ∧ ps.length ≤ 64 ∧ i < mmrSize ps ∧
      mmrRoot H ps = root ∧ mmrMember H ps i (sealedMmrLeaf H v.vaultId epoch i cm) path = true
  then v.mark i else none

theorem waiver_no_credit_no_replay (H : Hash256 → Hash256 → Hash256) (old root : Hash256)
    (ps : MmrFrontier) (v w : BonsaiVault) (signers : List Hash256)
    (epoch : UInt64) (i : Nat) (path : List MerkleStep256) (cm : Hash256)
    (ok : waiveMmrReceipt H old root ps v signers epoch i path cm = some w) :
    commitBonsaiVault H v = old ∧ v.custody.ownerKey ∈ signers ∧
    v.custody.authorizes signers = true ∧ w.portfolioDigest = v.portfolioDigest ∧
    ∀ actions u, replayTrace w actions = some u → u.mark i = none := by
  unfold waiveMmrReceipt at ok
  split at ok
  · rename_i h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, fun actions u trace => ?_⟩
    · unfold BonsaiVault.mark at ok
      split at ok <;> cases ok
      rfl
    · apply receipts_never_reopen w u actions trace
      rw [mark_spent v w i ok, decide_eq_true rfl, Bool.true_or]
  · cases ok

/-- The adapter must atomically replace the authenticated commitment and
the live epoch window. The authenticated receipt supplies the exact payout. -/
@[expose] def exitCurrentVault (H : Hash256 → Hash256 → Hash256) (old root : Hash256)
    (ps : MmrFrontier) (v : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (spendKey : Hash256)
    (w : TachyonWindow) (now : UInt64) : Option (BonsaiVault × TachyonWindow × Pool5Note) :=
  if commitBonsaiVault H v = old ∧ v.custody.ownerKey ∈ signers then
    tachyonExit H root ps v signers r i path spendKey w now (some old)
  else none

variable {m : Nat}

/-- The ledger atomically replaces the prior commitment with the returned one.
Registry, root, slot and transaction-bound signer set come from the adapter. -/
@[expose] def collectReceipt (H : Compress) (registry : Fin m → Hash256) (a : Fin m)
    (old root : Hash256) (ps : MmrFrontier) (s : Account m) (signers : List Hash256)
    (r : MmrReceipt) (i : Nat) (path : List MerkleStep256) (key : Hash256) :
    Option (Account m) := do
  guard (wireAccount s && decide (commitBonsaiVault H s.vault = old ∧ ownerAuthorized H s signers = true))
  let (v, credit) ← scanMmrReceipt H root ps s.vault signers r i path key
  match credit with
  | none => return {s with vault := v}
  | some note =>
    guard (registry a = note.assetId ∧ s.cash a + note.amount.toNat < 2^128)
    return refresh H {s with vault := v, cash := fun j => (
      if j = a then s.cash j + note.amount.toNat else s.cash j)}

theorem tachyonExit_historical (H : Compress) (root : Hash256) (ps : MmrFrontier)
    (v v' : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (key : Hash256)
    (w w' : TachyonWindow) (now : UInt64) (paid : Pool5Note)
    (historical : Option Hash256)
    (ok : tachyonExit H root ps v signers r i path key w now historical = some (v',w',paid)) :
    r.vaultId = v.vaultId ∧ r.epoch.toNat ≤ now.toNat ∧
    (r.epoch = now ∨ historical = some (commitBonsaiVault H v)) ∧ paid = r.note ∧
    v.spent i = false ∧ v'.spent i = true := by
  have take {α β : Type} {x : Option α} {f : α → Option β} {b : β}
      (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b :=
    Option.bind_eq_some_iff.mp h
  unfold tachyonExit at ok
  obtain ⟨_, timing, h⟩ := take ok
  unfold guard at timing
  split at timing
  case isFalse => cases timing
  rename_i time
  obtain ⟨⟨u, cr⟩, hs, h⟩ := take h
  obtain ⟨note, hc, h⟩ := take h
  obtain ⟨live, hb, h⟩ := take h
  cases h
  cases hc
  unfold scanMmrReceipt at hs
  split at hs
  · split at hs
    · next owner =>
      split at hs
      · obtain ⟨marked, hm, eq⟩ := Option.map_eq_some_iff.mp hs
        cases eq
        have spent := mark_spent v u i hm i
        unfold BonsaiVault.mark at hm
        split at hm
        · next unspent =>
          exact ⟨owner, time.2.1, time.2.2, rfl, unspent.2,
            spent.trans (by rw [decide_eq_true rfl, Bool.true_or])⟩
        · cases hm
      · cases hs
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp hs
      cases eq
  · cases hs

/-- Without the historical opening, an exit can only use this epoch. -/
theorem tachyonExit_bound (H : Compress) (root : Hash256) (ps : MmrFrontier)
    (v v' : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (key : Hash256)
    (w w' : TachyonWindow) (now : UInt64) (paid : Pool5Note)
    (ok : tachyonExit H root ps v signers r i path key w now = some (v',w',paid)) :
    r.vaultId = v.vaultId ∧ r.epoch = now ∧ paid = r.note ∧ v'.spent i = true := by
  obtain ⟨id, _, time, note, _, spent⟩ := tachyonExit_historical _ _ _ _ _ _ _ _ _ _ _ _ _ _ none ok
  exact ⟨id, time.elim (fun h => h) (fun h => by cases h), note, spent⟩

/-- A successful historical exit proves that its slot was unspent at every
earlier opening of the monotone mark/prune history, regardless of nullifier
set rotations between the two openings. -/
theorem historical_exit_unspent (H : Compress) (root : Hash256) (ps : MmrFrontier)
    (v v' : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (key : Hash256)
    (w w' : TachyonWindow) (now : UInt64) (paid : Pool5Note)
    (old : Hash256)
    (ok : exitCurrentVault H old root ps v signers r i path key w now = some (v',w',paid)) :
    ∀ before actions, replayTrace before actions = some v → before.spent i = false := by
  unfold exitCurrentVault at ok
  split at ok
  · obtain ⟨_,_,_,_,unspent,_⟩ := tachyonExit_historical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
    suffices ∀ before actions after, replayTrace before actions = some after →
        after.spent i = false → before.spent i = false from
      fun before actions tr => this before actions v tr unspent
    intro before actions
    induction actions generalizing before with
    | nil => intro after h; cases h; exact id
    | cons a rest ih =>
      intro after h free
      rw [replayTrace] at h
      obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp h
      have clean := ih mid after tail free
      cases a with
      | inl j =>
        rw [mark_spent before mid j step] at clean
        exact (Bool.or_eq_false_iff.mp clean).2
      | inr d =>
        rw [(prune_spent before mid d step).2] at clean
        exact clean
  · cases ok

theorem historical_exit_no_replay (H : Compress) (root : Hash256) (ps : MmrFrontier)
    (v v' : BonsaiVault) (signers : List Hash256) (r : MmrReceipt)
    (i : Nat) (path : List MerkleStep256) (key : Hash256)
    (w w' : TachyonWindow) (now : UInt64) (paid : Pool5Note)
    (old : Hash256)
    (ok : exitCurrentVault H old root ps v signers r i path key w now = some (v',w',paid)) :
    commitBonsaiVault H v = old ∧ r.epoch.toNat ≤ now.toNat ∧
    ∀ actions z, replayTrace v' actions = some z → z.mark i = none := by
  unfold exitCurrentVault at ok
  split at ok
  · next anchor =>
    obtain ⟨_,time,_,_,_,spent⟩ := tachyonExit_historical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
    exact ⟨anchor.1,time,fun actions z tr => receipts_never_reopen v' z actions tr i spent⟩
  · cases ok

/-! ## Ledger-facing dispatch

The ledger pins the authority, clock, asset registry, MMR root, current vault
commitment, next nonce and epoch set. The returned nonce, digest, epoch set
and optional payout are installed atomically. A proof path is a witness for
a committed leaf; changing its recipient, amount, slot or epoch changes the
message covered by the signature. -/

inductive ReceiptAction (m : Nat) where
  | credit (a : Fin m) (r : MmrReceipt) (i : UInt64) (path : List MerkleStep256) (key : Hash256)
  | exit (r : MmrReceipt) (i : UInt64) (path : List MerkleStep256) (key : Hash256)
  | waive (epoch i : UInt64) (path : List MerkleStep256) (cm : Hash256)
  | skip (headers : List PublicMmrOpening)
  | prune (distance : UInt64)

structure ReceiptRequest (m : Nat) where
  nonce : UInt64
  action : ReceiptAction m
  peaks : MmrFrontier
  roles : List Hash256
  endorsements : List Endorsement

@[expose] def ReceiptAction.digest (root : Hash256) (epoch : UInt64) (v : BonsaiVault)
    (op : ReceiptAction m) : Hash256 :=
  let H := defaultCompress256
  let bind := fun tag x => H (H ⟨0x52435054,tag,epoch,v.vaultId⟩ root) x
  match op with
  | .credit a r i .. => bind 1 (H (natDigest H a.val) (mmrLeaf H r i.toNat))
  | .exit r i .. => bind 2 (mmrLeaf H r i.toNat)
  | .waive e i _ cm => bind 3 (sealedMmrLeaf H v.vaultId e i.toNat cm)
  | .skip xs => bind 4 (xs.foldl (fun acc x =>
      H acc (sealedMmrLeaf H x.2.1.recipientTag x.2.1.epoch x.1 x.2.1.noteCommit))
      (natDigest H xs.length))
  | .prune d => bind 5 ⟨d,0,0,0⟩

@[expose] def ReceiptRequest.execute (epoch : UInt64) (registry : Fin m → Hash256)
    (root old : Hash256) (w : TachyonWindow) (s : Account m) (req : ReceiptRequest m) :
    Option (Account m × TachyonWindow × Option Pool5Note) := do
  let H := defaultCompress256
  let v := s.vault
  let roles := req.roles
  let finish := fun (z : Account m) (next : TachyonWindow) (paid : Option Pool5Note) =>
    some (z, next, paid)
  match req.action with
  | .credit a r i path key =>
    guard (v.vaultId = r.vaultId ∧ r.epoch.toNat ≤ epoch.toNat)
    let z ← collectReceipt H registry a old root req.peaks s roles r i.toNat path key
    finish z w none
  | .exit r i path key =>
    let (u, next, note) ← exitCurrentVault H old root req.peaks v roles r i.toNat path key w epoch
    finish (refresh H {s with vault := u}) next (some note)
  | .waive e i path cm =>
    let u ← waiveMmrReceipt H old root req.peaks v roles e i.toNat path cm
    finish (refresh H {s with vault := u}) w none
  | .skip xs =>
    let u ← skipForeignMmrRange H root req.peaks v xs
    finish (refresh H {s with vault := u}) w none
  | .prune d =>
    let u ← v.prune d.toNat
    finish (refresh H {s with vault := u}) w none

@[expose] def dispatchReceipt (auth : VenueAuthority) (now epoch : UInt64)
    (registry : Fin m → Hash256) (root old : Hash256) (nonce : UInt64) (w : TachyonWindow)
    (s : Account m) (req : ReceiptRequest m) :
    Option (UInt64 × Hash256 × TachyonWindow × Account m × Option Pool5Note) :=
  let H := defaultCompress256
  let v := s.vault
  if req.nonce = nonce ∧ nonce.toNat + 1 < u64Ceiling ∧
      commitBonsaiVault H v = old ∧ wireAccount s = true ∧
      ownerAuthorized H s req.roles = true ∧
      checkEndorsements auth nonce now s (req.action.digest root epoch v)
        req.roles req.endorsements = true then
    (req.execute epoch registry root old w s).map fun (z,next,paid) =>
      (UInt64.ofNat (nonce.toNat + 1), commitBonsaiVault H z.vault, next, z, paid)
  else none

theorem dispatchReceipt_verified (auth : VenueAuthority) (now epoch : UInt64)
    (registry : Fin m → Hash256) (root old : Hash256) (nonce : UInt64) (w : TachyonWindow)
    (s : Account m) (req : ReceiptRequest m)
    {fresh : UInt64} {digest : Hash256} {next : TachyonWindow} {z : Account m} {paid : Option Pool5Note}
    (ok : dispatchReceipt auth now epoch registry root old nonce w s req =
      some (fresh, digest, next, z, paid)) :
    fresh.toNat = req.nonce.toNat + 1 ∧ commitBonsaiVault defaultCompress256 s.vault = old ∧
    digest = commitBonsaiVault defaultCompress256 z.vault ∧
    (∃ sig ∈ req.endorsements, sig.key = s.vault.custody.ownerKey ∧
      sig.verifies (signedMessage auth nonce now s.vault (req.action.digest root epoch s.vault)) = true) ∧
    dispatchReceipt auth now epoch registry root digest fresh next z req = none := by
  unfold dispatchReceipt at ok
  dsimp only at ok
  split at ok
  · rename_i h
    obtain ⟨⟨acct,win,note⟩,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have advanced : (UInt64.ofNat (nonce.toNat + 1)).toNat = req.nonce.toNat + 1 := by
      rw [UInt64.toNat_ofNat_of_lt' h.2.1, h.1]
    obtain ⟨_, _, oldBound, _, owner, verified⟩ := h
    refine ⟨advanced, oldBound, rfl, ?_, ?_⟩
    · have fields := of_decide_eq_true (Bool.and_eq_true_iff.mp verified).1
      have valid := of_decide_eq_true fields.2.1
      exact signed_role_verified _ _ _ _ _ _ _ verified _
        (of_decide_eq_true (Bool.and_eq_true_iff.mp owner).2)
        (fun h => valid.1 (fields.1.trans h.symm))
    · unfold dispatchReceipt
      exact ite_eq_right fun gate => Nat.ne_of_lt (Nat.lt_succ_self req.nonce.toNat)
        ((congrArg UInt64.toNat gate.1).trans advanced)
  · cases ok

/-- Public keys alone never suffice, even if the list contains the entire
custody quorum. -/
theorem dispatchReceipt_without_wires (auth : VenueAuthority) (now epoch : UInt64)
    (registry : Fin m → Hash256) (root old : Hash256) (nonce : UInt64) (w : TachyonWindow)
    (s : Account m) (req : ReceiptRequest m) :
    dispatchReceipt auth now epoch registry root old nonce w s {req with endorsements := []} = none := by
  cases h : dispatchReceipt auth now epoch registry root old nonce w s {req with endorsements := []} with
  | none => rfl
  | some result =>
    obtain ⟨fresh,digest,next,z,paid⟩ := result
    obtain ⟨_,_,_,⟨e,mem,_⟩,_⟩ := dispatchReceipt_verified _ _ _ _ _ _ _ _ _ _ h
    exact False.elim (List.not_mem_nil mem)

/-- Completeness matters when a sequencer would benefit from censorship. -/
theorem appendMmrReceipt_complete (H : Compress) (ps : MmrFrontier) (r : MmrReceipt)
    (len : ps.length ≤ 64) (room : mmrSize ps + 1 < u64Ceiling)
    (next : (mmrCarry H (mmrLeaf H r (mmrSize ps)) ps).length ≤ 64) :
    appendMmrReceipt H (mmrRoot H ps) ps r =
      some (mmrRoot H (mmrCarry H (mmrLeaf H r (mmrSize ps)) ps)) := by
  unfold appendMmrReceipt
  rw [ite_eq_left ⟨len,room,r.note.amount.toNat_lt,rfl⟩]
  exact ite_eq_left next

theorem waiveMmrReceipt_complete (H : Compress) (ps : MmrFrontier) (v z : BonsaiVault)
    (roles : List Hash256) (e : UInt64) (i : Nat) (path : List MerkleStep256) (cm : Hash256)
    (owner : v.custody.ownerKey ∈ roles) (ok : v.custody.authorizes roles = true)
    (len : ps.length ≤ 64) (index : i < mmrSize ps)
    (member : mmrMember H ps i (sealedMmrLeaf H v.vaultId e i cm) path = true)
    (mark : v.mark i = some z) :
    waiveMmrReceipt H (commitBonsaiVault H v) (mmrRoot H ps) ps v roles e i path cm = some z := by
  unfold waiveMmrReceipt
  rw [ite_eq_left ⟨rfl,owner,ok,len,index,rfl,member⟩,mark]

theorem collectReceipt_exact (H : Compress) (registry : Fin m → Hash256) (a : Fin m)
    (root : Hash256) (ps : MmrFrontier) (s : Account m) (roles : List Hash256)
    (r : MmrReceipt) (i : Nat) (path : List MerkleStep256) (key : Hash256)
    (wire : wireAccount s = true) (owner : ownerAuthorized H s roles = true)
    (recipient : r.vaultId = s.vault.vaultId) (auth : pool5Owner H key = r.note.owner)
    (member : checkMmrReceipt H root ps r i path = true) (asset : registry a = r.note.assetId)
    (fits : s.cash a + r.note.amount.toNat < 2^128)
    (v : BonsaiVault) (mark : s.vault.mark i = some v) :
    ∃ z, collectReceipt H registry a (commitBonsaiVault H s.vault) root ps s roles r i path key =
      some z ∧ z.cash a = s.cash a + r.note.amount.toNat ∧
      (∀ j, j ≠ a → z.cash j = s.cash j) ∧ z.vault.spent i = true := by
  have quorum := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp owner).1).2
  have spent : v.spent i = true := by rw [mark_spent _ _ _ mark, decide_eq_true rfl, Bool.true_or]
  refine ⟨refresh H {s with vault := v, cash := fun j =>
    (if j = a then s.cash j + r.note.amount.toNat else s.cash j)}, ?_,
    ite_eq_left rfl,fun _ h => ite_eq_right h,spent⟩
  simp only [collectReceipt, scanMmrReceipt, quorum, member, recipient, auth, mark, asset, fits,
    wire, owner, and_self, decide_true, Bool.true_and, guard, ↓reduceIte, Option.map_some,
    bind, Option.bind, pure]

section ReceiptEffects
variable (epoch : UInt64) (registry : Fin m → Hash256) (root old : Hash256)
    (w : TachyonWindow) (s : Account m) (req : ReceiptRequest m)

theorem ReceiptRequest.credit_effect (a : Fin m) (r : MmrReceipt) (i : UInt64)
    (path : List MerkleStep256) (key : Hash256) (z : Account m)
    (action : req.action = .credit a r i path key)
    (dest : s.vault.vaultId = r.vaultId) (past : r.epoch.toNat ≤ epoch.toNat)
    (ok : collectReceipt defaultCompress256 registry a old root req.peaks s req.roles r
      i.toNat path key = some z) :
    req.execute epoch registry root old w s = some (z,w,none) := by
  simp only [ReceiptRequest.execute, action, guard, dest, past, and_self, ↓reduceIte, ok]
  rfl

theorem ReceiptRequest.exit_effect (r : MmrReceipt) (i : UInt64)
    (path : List MerkleStep256) (key : Hash256) (u : BonsaiVault) (next : TachyonWindow)
    (note : Pool5Note) (action : req.action = .exit r i path key)
    (ok : exitCurrentVault defaultCompress256 old root req.peaks s.vault req.roles r
      i.toNat path key w epoch = some (u,next,note)) :
    req.execute epoch registry root old w s =
      some (refresh defaultCompress256 {s with vault := u}, next, some note) := by
  simp only [ReceiptRequest.execute, action, ok]
  rfl

theorem ReceiptRequest.waive_effect (e i : UInt64) (path : List MerkleStep256)
    (cm : Hash256) (u : BonsaiVault) (action : req.action = .waive e i path cm)
    (ok : waiveMmrReceipt defaultCompress256 old root req.peaks s.vault req.roles e
      i.toNat path cm = some u) :
    req.execute epoch registry root old w s =
      some (refresh defaultCompress256 {s with vault := u}, w, none) := by
  simp only [ReceiptRequest.execute, action, ok]
  rfl

theorem ReceiptRequest.skip_effect (xs : List PublicMmrOpening) (u : BonsaiVault)
    (action : req.action = .skip xs)
    (ok : skipForeignMmrRange defaultCompress256 root req.peaks s.vault xs = some u) :
    req.execute epoch registry root old w s =
      some (refresh defaultCompress256 {s with vault := u}, w, none) := by
  simp only [ReceiptRequest.execute, action, ok]
  rfl

theorem ReceiptRequest.prune_effect (d : UInt64) (u : BonsaiVault)
    (action : req.action = .prune d) (ok : s.vault.prune d.toNat = some u) :
    req.execute epoch registry root old w s =
      some (refresh defaultCompress256 {s with vault := u}, w, none) := by
  simp only [ReceiptRequest.execute, action, ok]
  rfl

end ReceiptEffects

end Aurora.Protocol.DreggFiSpine

end
