module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Soonvar.LVarAndWheel

public section

namespace Aurora.OS.Soonvar

open Aurora.Core
open Aurora.Core.Syntax
open Regression

/-! ## 4. Four Policy-Free `Anchorcall`s + Two Zoe Offer-Safe `Powercall`s (`Mode A` vs `Mode B`) -/

/-- Ring capacity of the `StatelessGapAccumulator` (`4,096` concurrent deltas). -/
@[expose] def gapRingCapacity : Nat := 4096

/-- Open sorted-gap non-membership interval `(lo, hi)`. -/
structure GapInterval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Key `x` lies strictly inside the open gap `(g.lo, g.hi)`. -/
@[expose] def GapInterval.covers (g : GapInterval) (x : Nat) : Bool :=
  decide (g.lo < x ∧ x < g.hi)

/-- An inserted key `k` is non-overlapping with open gap `(g.lo, g.hi)` iff `k ≤ lo ∨ hi ≤ k`. -/
@[expose] def gapNonOverlapping (g : GapInterval) (insertedKey : Nat) : Bool :=
  decide (insertedKey ≤ g.lo ∨ g.hi ≤ insertedKey)

/-- Strictly domain-separated nullifier classes for `SYS_BURN_NULLIFIERS`. -/
inductive NullifierDomain where
  | eternal
  | mortal (expiryEra : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain-tagged nullifier burned via `SYS_BURN_NULLIFIERS`. -/
structure ScopedNullifier where
  domain  : NullifierDomain
  payload : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Zero denotes the eternal domain. All mortal eras retain their full precision. -/
@[expose] def encodeNullifierDomainTag : NullifierDomain → Nat
  | .eternal => 0
  | .mortal era => era + 1

theorem encodeNullifierDomainTag_injective {a b : NullifierDomain}
    (h : encodeNullifierDomainTag a = encodeNullifierDomainTag b) : a = b := by
  cases a <;> cases b <;> simp_all [encodeNullifierDomainTag]

theorem eternal_mortal_nullifiers_disjoint (era : Nat) (nf₁ nf₂ : Hash256) :
    ScopedNullifier.mk .eternal nf₁ ≠ ScopedNullifier.mk (.mortal era) nf₂ ∧
    encodeNullifierDomainTag .eternal ≠ encodeNullifierDomainTag (.mortal era) :=
  by
    constructor
    · intro h
      cases h
    · intro h
      cases encodeNullifierDomainTag_injective h

theorem mortal_nullifiers_high_era_distinguished :
    encodeNullifierDomainTag (.mortal 0) ≠ encodeNullifierDomainTag (.mortal (2^63)) := by decide

/-- The sorter compares a faithful natural key. This lets the numeric and
scoped host interfaces share one merge algorithm and its proofs. -/
class NullifierKey (α : Type) where
  key : α → Nat
  injective : ∀ {x y : α}, key x = key y → x = y

open NullifierKey

instance : NullifierKey Nat := ⟨id, fun h => h⟩

@[expose] def appendLimb (n : Nat) (w : UInt64) : Nat := n * 2^64 + w.toNat

theorem appendLimb_injective {a b : Nat} {x y : UInt64}
    (h : appendLimb a x = appendLimb b y) : a = b ∧ x = y := by
  unfold appendLimb at h
  have hx : x.toNat < 2^64 := x.toNat_lt
  have hy : y.toNat < 2^64 := y.toNat_lt
  have he : a = b := by omega
  subst b
  exact ⟨rfl, UInt64.toNat_inj.mp (Nat.add_left_cancel h)⟩

/-- The wire encoding used by the spent-set digest. -/
@[expose] def ScopedNullifier.encodedKey (nf : ScopedNullifier) : Nat :=
  let p := nf.payload
  appendLimb (appendLimb (appendLimb (appendLimb
    (encodeNullifierDomainTag nf.domain) p.w3) p.w2) p.w1) p.w0

/-- Open gap intervals reserve zero for the boundary below the least possible
key. The all-zero eternal nullifier consequently sorts at 1. -/
@[expose] def ScopedNullifier.orderKey (nf : ScopedNullifier) : Nat := nf.encodedKey + 1

theorem ScopedNullifier.orderKey_pos (nf : ScopedNullifier) : 0 < nf.orderKey :=
  Nat.succ_pos _

theorem ScopedNullifier.orderKey_injective {a b : ScopedNullifier}
    (h : a.orderKey = b.orderKey) : a = b := by
  rcases a with ⟨d, ⟨a₀, a₁, a₂, a₃⟩⟩
  rcases b with ⟨e, ⟨b₀, b₁, b₂, b₃⟩⟩
  simp only [ScopedNullifier.orderKey, Nat.add_right_cancel_iff, ScopedNullifier.encodedKey] at h
  obtain ⟨h₁, rfl⟩ := appendLimb_injective h
  obtain ⟨h₂, rfl⟩ := appendLimb_injective h₁
  obtain ⟨h₃, rfl⟩ := appendLimb_injective h₂
  obtain ⟨h₄, rfl⟩ := appendLimb_injective h₃
  cases encodeNullifierDomainTag_injective h₄
  rfl

instance : NullifierKey ScopedNullifier :=
  ⟨ScopedNullifier.orderKey, fun h => ScopedNullifier.orderKey_injective h⟩

/-- One recorded insertion batch in the 4,096-slot `StatelessGapAccumulator` ring. -/
structure GapDelta where
  insertedKeys : List ScopedNullifier
  newRoot      : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Client non-membership witness anchored at an earlier `epochRoot`. -/
structure StatelessGapWitness where
  gap       : GapInterval
  queryKey  : ScopedNullifier
  epochRoot : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Output commitment batch anchored via `SYS_EMIT_COMMITS`. -/
structure CommitBatch where
  commits : List Hash256
  daRoot  : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Fold a commitment batch onto the current commitment root under `H`. -/
@[expose] def applyEmitCommits (H : Hash256 → Hash256 → Hash256)
    (curRoot : Hash256) (batch : CommitBatch) : Hash256 :=
  let header := absorbNat H curRoot 0x434F4D4D4954 batch.commits.length
  H (batch.commits.foldl H header) batch.daRoot

theorem emitCommits_batch_boundary_distinguished :
    let r := testWord 0
    let c₁ := testWord 1
    let c₂ := testWord 2
    let d := testWord 3
    applyEmitCommits testCompress r ⟨[c₁, c₂], d⟩ ≠
      applyEmitCommits testCompress (applyEmitCommits testCompress r ⟨[c₁], c₂⟩) ⟨[], d⟩ := by
  dsimp only
  intro h
  have e := congrArg Aurora.Prelude.Hash256.w0 h
  revert e
  decide

@[expose] public section
/-- Pessimistic per-domain escrow + atomic Flash-Sandwich settlement record for `SYS_HOST_IO`. -/
structure HostIoEscrow where
  domainBalance  : Nat
  borrowed       : Nat
  returned       : Nat
  minReturnFloor : Nat
  deriving DecidableEq, Repr, Inhabited
end

/-- Atomic Flash-Sandwich check: borrow stays within domain escrow, full borrow is repaid, and
`minReturnFloor` is satisfied. -/
@[expose] def checkFlashSandwich (io : HostIoEscrow) : Bool :=
  decide (io.borrowed ≤ io.domainBalance ∧ io.borrowed ≤ io.returned ∧ io.minReturnFloor ≤ io.returned)

/-- Execute atomic Flash-Sandwich settlement, returning post-settlement domain escrow balance. -/
@[expose] def applyFlashSandwich (io : HostIoEscrow) : Option Nat :=
  if checkFlashSandwich io then
    some (io.domainBalance - io.borrowed + io.returned)
  else
    none

/-- **Atomic Flash-Sandwich Net Solvency (`flashSandwich_net_solvent`):**
Any accepted Flash-Sandwich settlement leaves domain escrow at least as solvent as before
(`io.domainBalance ≤ postBal`) and enforces `io.minReturnFloor ≤ io.returned`. -/
theorem flashSandwich_net_solvent (io : HostIoEscrow) (postBal : Nat)
    (hOk : applyFlashSandwich io = some postBal) :
    io.domainBalance ≤ postBal ∧
    io.minReturnFloor ≤ io.returned ∧
    postBal = io.domainBalance + (io.returned - io.borrowed) := by
  unfold applyFlashSandwich at hOk
  cases hChk : checkFlashSandwich io with
  | false => rw [hChk] at hOk; cases hOk
  | true =>
    rw [hChk] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    simp only [checkFlashSandwich, decide_eq_true_eq] at hChk
    omega

/-- The four policy-free host-chain `Anchorcall` downcalls. -/
inductive Anchorcall where
  | sysReadRoots      (baseSpent : List ScopedNullifier) (witness : StatelessGapWitness) (deltas : List GapDelta)
  | sysBurnNullifiers (nfs : List ScopedNullifier)
  | sysEmitCommits    (batch : CommitBatch)
  | sysHostIo         (io : HostIoEscrow)

/-- Synchronous `IDreggPortal.consumePort` capability verification gate. -/
@[expose] def portalConsumePort (expectedVk actualVk expectedCtx actualCtx : Hash256) : Bool :=
  (expectedVk == actualVk) && (expectedCtx == actualCtx)

/-- Zoe offer-safe asynchronous `IDreggPortal.sendAsync` offer specification. -/
structure PortalOffer where
  callerId      : Nat
  escrowedAsset : Nat
  wantPred      : Nat → Bool
  expiryEra     : Nat
  skewDelta     : Nat

/-- Live generational `SoonSlot` state created by `portalSendAsync`. -/
structure PortalSlotState where
  offer               : PortalOffer
  escrowedBalance     : Nat
  callerBalance       : Nat
  counterpartyBalance : Nat
  deliveredWant       : Option Nat
  settled             : Bool

/-- `IDreggPortal.sendAsync`: escrows `escrowAmt` into a fresh `SoonSlot` under Zoe offer safety. -/
@[expose] def portalSendAsync (callerId escrowAmt : Nat) (wantPred : Nat → Bool)
    (expiryEra skewDelta : Nat) : PortalSlotState where
  offer               := ⟨callerId, escrowAmt, wantPred, expiryEra, skewDelta⟩
  escrowedBalance     := escrowAmt
  callerBalance       := 0
  counterpartyBalance := 0
  deliveredWant       := none
  settled             := false

/-- Counterparty callback `resumeSlot` satisfying `offer.wantPred` prior to $2\delta$-safe expiry. -/
@[expose] def portalResumeAsync (st : PortalSlotState) (wantVal nowEra : Nat) : PortalSlotState :=
  if !st.settled &&
     st.offer.wantPred wantVal &&
     !(clockWheelExpired nowEra st.offer.expiryEra st.offer.skewDelta) then
    { st with
      escrowedBalance     := 0
      counterpartyBalance := st.counterpartyBalance + st.escrowedBalance
      deliveredWant       := some wantVal
      settled             := true }
  else
    st

/-- Clock-wheel expiry fallback `abortClockWheel`: unconditionally refunds `100%` of escrowed
assets back to the caller once `nowEra ≥ expiryEra + 2 * skewDelta`. -/
@[expose] def portalAbortClockWheel (st : PortalSlotState) (nowEra : Nat) : PortalSlotState :=
  if !st.settled && clockWheelExpired nowEra st.offer.expiryEra st.offer.skewDelta then
    { st with
      escrowedBalance := 0
      callerBalance   := st.callerBalance + st.escrowedBalance
      settled         := true }
  else
    st

/-- **Zoe Offer-Safe `sendAsync` Guarantee (`sendAsync_offer_safe_refund`):**
For any offer escrowed via `portalSendAsync`:
1. If `portalResumeAsync` settles, the delivered value strictly satisfies `wantPred` before expiry
   and conserves `escrowAmt`.
2. If unsettled upon reaching `expiryEra + 2 * skewDelta`, `portalAbortClockWheel` refunds `100%`
   of `escrowAmt` to `callerBalance` with `0` counterparty leakage. -/
theorem sendAsync_offer_safe_refund (callerId escrowAmt expiryEra skewDelta : Nat)
    (wantPred : Nat → Bool) :
    let st0 := portalSendAsync callerId escrowAmt wantPred expiryEra skewDelta
    (∀ wantVal nowEra : Nat,
      (portalResumeAsync st0 wantVal nowEra).settled = true →
      wantPred wantVal = true ∧
      nowEra < expiryEra + 2 * skewDelta ∧
      (portalResumeAsync st0 wantVal nowEra).deliveredWant = some wantVal ∧
      (portalResumeAsync st0 wantVal nowEra).counterpartyBalance = escrowAmt) ∧
    (∀ nowEra : Nat,
      expiryEra + 2 * skewDelta ≤ nowEra →
      let stRef := portalAbortClockWheel st0 nowEra
      stRef.settled = true ∧
      stRef.callerBalance = escrowAmt ∧
      stRef.escrowedBalance = 0 ∧
      stRef.counterpartyBalance = 0) := by
  dsimp only
  constructor
  · intro wantVal nowEra hSet
    unfold portalResumeAsync at hSet ⊢
    cases hW : wantPred wantVal with
    | false =>
      simp only [portalSendAsync, hW, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at hSet
    | true =>
      cases hExp : clockWheelExpired nowEra expiryEra skewDelta with
      | true =>
        simp only [portalSendAsync, hW, hExp, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hSet
      | false =>
        have hLt : nowEra < expiryEra + 2 * skewDelta := by
          simp only [clockWheelExpired, decide_eq_false_iff_not] at hExp
          omega
        simp only [portalSendAsync, hW, hExp, Bool.not_false, Bool.true_and, ↓reduceIte,
          Nat.zero_add, and_true, true_and]
        exact hLt
  · intro nowEra hPast
    have hExp : clockWheelExpired nowEra expiryEra skewDelta = true := by
      simp only [clockWheelExpired, decide_eq_true_eq]
      exact hPast
    simp only [portalAbortClockWheel, portalSendAsync, hExp, Bool.not_false, Bool.true_and,
      ↓reduceIte, Nat.zero_add, and_self]

/-! ## 5. `Mode A` (`VK_LAIR_TURN`) vs `Mode B` (`VK_SPINE_ROTATE`) & Sorted Nullifier Batch Merge -/

/-- Host-chain verification modes (never conflated). -/
inductive HostVerifyMode where
  | modeA_lairTurn
  | modeB_spineRotate
  deriving DecidableEq, Repr, Inhabited

/-- Distinct 256-bit VK domain tags separating `Mode A` (`VK_LAIR_TURN`) from `Mode B` (`VK_SPINE_ROTATE`). -/
@[expose] def verifyModeVkDomain : HostVerifyMode → Hash256
  | .modeA_lairTurn    => { w0 := 0x4D4F4445415F5455, w1 := 1, w2 := 0, w3 := 0 }
  | .modeB_spineRotate => { w0 := 0x4D4F4445425F524F, w1 := 2, w2 := 0, w3 := 0 }

/-- **`Mode A` / `Mode B` VK Domain Separation (`modeA_modeB_vk_domain_separated`).** -/
theorem modeA_modeB_vk_domain_separated :
    verifyModeVkDomain .modeA_lairTurn ≠ verifyModeVkDomain .modeB_spineRotate := by
  intro h
  have h0 : (0x4D4F4445415F5455 : UInt64) = 0x4D4F4445425F524F :=
    congrArg (fun x : Hash256 => x.w0) h
  exact absurd h0 (by decide)

/-- $O(1)$ 4-slot host spine state `(era, R_tct, R_gap, R_wheel)` for `Mode B` `SLOAD → SSTORE`. -/
structure SpineRoots4 where
  era    : Nat
  rTct   : Hash256
  rGap   : Hash256
  rWheel : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- `Mode A` (`VK_LAIR_TURN`) per-transaction statement updating host-owned trees directly. -/
structure ModeATurnStmt where
  vk          : Hash256
  preTctRoot  : Hash256
  postTctRoot : Hash256
  nullifiers  : List ScopedNullifier
  commits     : List Hash256
  deriving DecidableEq, Repr

/-- `Mode B` (`VK_SPINE_ROTATE`) batched rotation statement with EIP-4844 public nullifier blob. -/
structure ModeBRotateStmt where
  vk             : Hash256
  prev           : SpineRoots4
  post           : SpineRoots4
  blobNullifiers : List ScopedNullifier
  deriving DecidableEq, Repr

/-- Decidable check that a `List α` is strictly ascending (`x₀ < x₁ < ...`). -/
@[expose] def isStrictlySorted {α : Type} [NullifierKey α] : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (key x < key y) && isStrictlySorted (y :: rest)

/-- Every element in the tail of a strictly sorted list `a :: as` is strictly greater than `a`. -/
theorem strictlySorted_head_lt_mem {α : Type} [NullifierKey α] :
    (a : α) → (as : List α) →
    isStrictlySorted (a :: as) = true →
    ∀ x : α, x ∈ as → key a < key x
  | _, [], _, _, hMem => by cases hMem
  | a, b :: rest, hSort, x, hMem => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hSort
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      exact hSort.1
    | inr hTail =>
      exact Nat.lt_trans hSort.1 (strictlySorted_head_lt_mem b rest hSort.2 x hTail)

/-- Strictly-sorted public-nullifier batch merge (EIP-4844 `Mode B` blob check):
rejects any duplicate (`none`) across two strictly-sorted batches, returning the merged
strictly-sorted list otherwise. -/
@[expose] def mergeSortedNullifiers {α : Type} [NullifierKey α] : List α → List α → Option (List α)
  | [], ys => some ys
  | xs, [] => some xs
  | x :: xs, y :: ys =>
    if key x < key y then
      (mergeSortedNullifiers xs (y :: ys)).map (x :: ·)
    else if key y < key x then
      (mergeSortedNullifiers (x :: xs) ys).map (y :: ·)
    else
      none

/-- **Batch Double-Spend Rejection (`mergeSortedNullifiers_rejects_duplicate`):**
If two strictly-sorted public-nullifier batches share ANY common nullifier `z`, `mergeSortedNullifiers`
unconditionally rejects the batch (`= none`). -/
theorem mergeSortedNullifiers_rejects_duplicate {α : Type} [NullifierKey α] :
    (xs ys : List α) →
    isStrictlySorted xs = true →
    isStrictlySorted ys = true →
    (∃ z : α, z ∈ xs ∧ z ∈ ys) →
    mergeSortedNullifiers xs ys = none
  | [], _, _, _, ⟨_, hX, _⟩ => by cases hX
  | _ :: _, [], _, _, ⟨_, _, hY⟩ => by cases hY
  | x :: xs, y :: ys, hSx, hSy, ⟨z, hzX, hzY⟩ => by
    unfold mergeSortedNullifiers
    by_cases hxy : key x < key y
    · simp only [hxy, ↓reduceIte]
      have hyLeZ : key y ≤ key z := by
        cases List.mem_cons.mp hzY with
        | inl hEq => subst hEq; exact Nat.le_refl _
        | inr hTail => exact Nat.le_of_lt (strictlySorted_head_lt_mem y ys hSy z hTail)
      have hzXs : z ∈ xs := by
        cases List.mem_cons.mp hzX with
        | inl hEq => subst hEq; omega
        | inr hTail => exact hTail
      have hSxTail : isStrictlySorted xs = true := by
        cases xs with
        | nil => rfl
        | cons x' xs' =>
          simp only [isStrictlySorted, Bool.and_eq_true] at hSx
          exact hSx.2
      rw [mergeSortedNullifiers_rejects_duplicate xs (y :: ys) hSxTail hSy ⟨z, hzXs, hzY⟩]
      rfl
    · by_cases hyx : key y < key x
      · simp only [hxy, hyx, ↓reduceIte]
        have hxLeZ : key x ≤ key z := by
          cases List.mem_cons.mp hzX with
          | inl hEq => subst hEq; exact Nat.le_refl _
          | inr hTail => exact Nat.le_of_lt (strictlySorted_head_lt_mem x xs hSx z hTail)
        have hzYs : z ∈ ys := by
          cases List.mem_cons.mp hzY with
          | inl hEq => subst hEq; omega
          | inr hTail => exact hTail
        have hSyTail : isStrictlySorted ys = true := by
          cases ys with
          | nil => rfl
          | cons y' ys' =>
            simp only [isStrictlySorted, Bool.and_eq_true] at hSy
            exact hSy.2
        rw [mergeSortedNullifiers_rejects_duplicate (x :: xs) ys hSx hSyTail ⟨z, hzX, hzYs⟩]
        rfl
      · simp only [hxy, hyx, ↓reduceIte]

/-- Any two strictly-sorted disjoint public-nullifier batches merge cleanly under
`mergeSortedNullifiers`, returning a strictly-sorted union containing every element of both batches. -/
theorem mergeSortedNullifiers_disjoint_succeeds {α : Type} [NullifierKey α] :
    (xs ys : List α) →
    isStrictlySorted xs = true →
    isStrictlySorted ys = true →
    (∀ z : α, z ∈ xs → z ∉ ys) →
    ∃ merged : List α,
      mergeSortedNullifiers xs ys = some merged ∧
      isStrictlySorted merged = true ∧
      (∀ z : α, z ∈ merged ↔ z ∈ xs ∨ z ∈ ys)
  | [], ys, _, hSy, _ =>
    ⟨ys, by simp [mergeSortedNullifiers], hSy, fun z => by simp⟩
  | x :: xs, [], hSx, _, _ =>
    ⟨x :: xs, by simp [mergeSortedNullifiers], hSx, fun z => by simp⟩
  | x :: xs, y :: ys, hSx, hSy, hDisj => by
    have hNe : x ≠ y := fun h => hDisj x (.head _) (h ▸ .head _)
    have hSxTail : isStrictlySorted xs = true := by
      cases xs with
      | nil => rfl
      | cons _ _ => exact (Bool.and_eq_true_iff.mp hSx).2
    have hSyTail : isStrictlySorted ys = true := by
      cases ys with
      | nil => rfl
      | cons _ _ => exact (Bool.and_eq_true_iff.mp hSy).2
    by_cases hxy : key x < key y
    · have hSubDisj : ∀ z, z ∈ xs → z ∉ y :: ys := fun z hz => hDisj z (.tail _ hz)
      obtain ⟨rest, hMerge, hSortRest, hMemRest⟩ :=
        mergeSortedNullifiers_disjoint_succeeds xs (y :: ys) hSxTail hSy hSubDisj
      refine ⟨x :: rest, ?_, ?_, ?_⟩
      · unfold mergeSortedNullifiers
        simp only [hxy, ↓reduceIte, hMerge, Option.map_some]
      · cases hR : rest with
        | nil => rfl
        | cons r rs =>
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, by rw [← hR]; exact hSortRest⟩
          have hrMem : r ∈ xs ∨ r ∈ y :: ys := (hMemRest r).mp (by rw [hR]; exact .head _)
          rcases hrMem with hrXs | hrY
          · exact strictlySorted_head_lt_mem x xs hSx r hrXs
          · cases List.mem_cons.mp hrY with
            | inl hEq => subst hEq; exact hxy
            | inr hrYs => exact Nat.lt_trans hxy (strictlySorted_head_lt_mem y ys hSy r hrYs)
      · intro z
        constructor
        · intro hz
          cases List.mem_cons.mp hz with
          | inl hEq => subst hEq; exact Or.inl (.head _)
          | inr hTail =>
            rcases (hMemRest z).mp hTail with hXs | hY
            · exact Or.inl (.tail _ hXs)
            · exact Or.inr hY
        · rintro (hX | hY)
          · cases List.mem_cons.mp hX with
            | inl hEq => subst hEq; exact .head _
            | inr hXs => exact .tail _ ((hMemRest z).mpr (Or.inl hXs))
          · exact .tail _ ((hMemRest z).mpr (Or.inr hY))
    · have hyx : key y < key x := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxy) (fun h => hNe (injective h.symm))
      have hSubDisj : ∀ z, z ∈ x :: xs → z ∉ ys := fun z hz hInYs => hDisj z hz (.tail _ hInYs)
      obtain ⟨rest, hMerge, hSortRest, hMemRest⟩ :=
        mergeSortedNullifiers_disjoint_succeeds (x :: xs) ys hSx hSyTail hSubDisj
      refine ⟨y :: rest, ?_, ?_, ?_⟩
      · unfold mergeSortedNullifiers
        simp only [hxy, hyx, ↓reduceIte, hMerge, Option.map_some]
      · cases hR : rest with
        | nil => rfl
        | cons r rs =>
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, by rw [← hR]; exact hSortRest⟩
          have hrMem : r ∈ x :: xs ∨ r ∈ ys := (hMemRest r).mp (by rw [hR]; exact .head _)
          rcases hrMem with hrX | hrYs
          · cases List.mem_cons.mp hrX with
            | inl hEq => subst hEq; exact hyx
            | inr hrXs => exact Nat.lt_trans hyx (strictlySorted_head_lt_mem x xs hSx r hrXs)
          · exact strictlySorted_head_lt_mem y ys hSy r hrYs
      · intro z
        constructor
        · intro hz
          cases List.mem_cons.mp hz with
          | inl hEq => subst hEq; exact Or.inr (.head _)
          | inr hTail =>
            rcases (hMemRest z).mp hTail with hX | hYs
            · exact Or.inl hX
            · exact Or.inr (.tail _ hYs)
        · rintro (hX | hY)
          · exact .tail _ ((hMemRest z).mpr (Or.inl hX))
          · cases List.mem_cons.mp hY with
            | inl hEq => subst hEq; exact .head _
            | inr hYs => exact .tail _ ((hMemRest z).mpr (Or.inr hYs))

theorem strictlySorted_nodup {α : Type} [NullifierKey α] (xs : List α)
    (h : isStrictlySorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl _ (strictlySorted_head_lt_mem x xs h x hx),
      ih ?_⟩
    cases xs with
    | nil => rfl
    | cons _ _ => exact (Bool.and_eq_true_iff.mp h).2

/-- Canonical commitment to a sorted spent set. Each key encodes the scope and all 256 payload bits. -/
@[expose] def spentRoot (H : Compress) (spent : List ScopedNullifier) : Hash256 :=
  spent.foldl (fun root nf => absorbNat H root 0x474150 nf.encodedKey) ⟨0x5350454E54,0,0,0⟩

/-- A gap delta is the spent-set projection of a rotation. A batch has
one claimed post-root, regardless of where its keys fall in the old set. -/
@[expose] def ModeBRotateStmt.gapDelta (s : ModeBRotateStmt) : GapDelta :=
  ⟨s.blobNullifiers, s.post.rGap⟩

/-- Both entry points start with a verified, sorted opening. Each batch
must be sorted and disjoint, and must authenticate the new canonical set. -/
@[expose] def GapDelta.advance (d : GapDelta) (H : Compress) (spent : List ScopedNullifier) :
    Option (List ScopedNullifier) :=
  if isStrictlySorted d.insertedKeys then
    match mergeSortedNullifiers spent d.insertedKeys with
    | none => none
    | some merged => if equalDigest d.newRoot (spentRoot H merged) then some merged else none
  else none

theorem GapDelta.advance_sound (d : GapDelta) (H : Compress) (spent merged : List ScopedNullifier)
    (hSorted : isStrictlySorted spent = true) (h : d.advance H spent = some merged) :
    (spent ++ d.insertedKeys).Nodup ∧ isStrictlySorted merged = true ∧
    (∀ z, z ∈ merged ↔ z ∈ spent ++ d.insertedKeys) ∧ d.newRoot = spentRoot H merged := by
  unfold advance at h
  split at h
  · next hBlob =>
      cases hm : mergeSortedNullifiers spent d.insertedKeys with
      | none => rw [hm] at h; contradiction
      | some xs =>
        have hd : ∀ z, z ∈ spent → z ∉ d.insertedKeys := by
          intro z hx hy
          rw [mergeSortedNullifiers_rejects_duplicate _ _ hSorted hBlob ⟨z, hx, hy⟩] at hm
          contradiction
        obtain ⟨ys, he, hs, hmem⟩ :=
          mergeSortedNullifiers_disjoint_succeeds _ _ hSorted hBlob hd
        rw [hm] at he h
        cases he
        dsimp only at h
        split at h
        · next hr =>
            cases h
            exact ⟨List.nodup_append.mpr ⟨strictlySorted_nodup _ hSorted, strictlySorted_nodup _ hBlob,
              fun a ha b hb heq => hd a ha (heq ▸ hb)⟩, hs,
              fun z => (hmem z).trans List.mem_append.symm, (equalDigest_iff _ _).mp hr⟩
        · contradiction
  · contradiction

/-- Replay every authenticated transition, including intermediate roots.
The final sorted set must also open the independently trusted head. -/
@[expose] def checkGapTransitions (H : Compress) (head : Hash256) :
    List ScopedNullifier → List GapDelta → Option (List ScopedNullifier)
  | spent, [] => if equalDigest head (spentRoot H spent) then some spent else none
  | spent, d :: rest =>
    match d.advance H spent with
    | none => none
    | some merged => checkGapTransitions H head merged rest

theorem checkGapTransitions_folds_to_head (H : Compress) (head : Hash256)
    (spent final : List ScopedNullifier) (deltas : List GapDelta)
    (hs : isStrictlySorted spent = true) (h : checkGapTransitions H head spent deltas = some final) :
    head = spentRoot H final ∧ isStrictlySorted final = true ∧
    ∀ z, z ∈ final ↔ z ∈ spent ++ deltas.flatMap GapDelta.insertedKeys := by
  induction deltas generalizing spent with
  | nil =>
    rw [checkGapTransitions] at h
    split at h
    · next hr =>
        cases h
        rw [List.flatMap_nil, List.append_nil]
        exact ⟨(equalDigest_iff _ _).mp hr, hs, fun _ => Iff.rfl⟩
    · contradiction
  | cons d rest ih =>
    rw [checkGapTransitions] at h
    cases hm : d.advance H spent with
    | none => rw [hm] at h; contradiction
    | some merged =>
      rw [hm] at h
      obtain ⟨_, hs', hmem, _⟩ := d.advance_sound H spent merged hs hm
      obtain ⟨hr, hsf, hf⟩ := ih merged hs' h
      refine ⟨hr, hsf, ?_⟩
      intro z
      rw [List.flatMap_cons, ← List.append_assoc, hf, List.mem_append, hmem, ← List.mem_append]

/-- The base opening is supplied with the request. Validate it against the
trusted root, then require the full claimed interval to remain empty across
both the initial set and every inserted batch. Only the refreshed witness
is retained by the client. -/
@[expose] def fastForwardGapWitness (H : Compress) (base head : Hash256)
    (baseSpent : List ScopedNullifier) (w : StatelessGapWitness) (deltas : List GapDelta) :
    Option StatelessGapWitness :=
  if decide (deltas.length ≤ gapRingCapacity) &&
     w.gap.covers w.queryKey.orderKey &&
     equalDigest w.epochRoot base && isStrictlySorted baseSpent &&
     equalDigest base (spentRoot H baseSpent) &&
     (baseSpent ++ deltas.flatMap GapDelta.insertedKeys).all
       (fun nf => gapNonOverlapping w.gap nf.orderKey) &&
     (checkGapTransitions H head baseSpent deltas).isSome then
    some { w with epochRoot := head }
  else none

theorem statelessGap_fastForward_preserves_nonMembership (H : Compress) (base head : Hash256)
    (baseSpent : List ScopedNullifier) (w w' : StatelessGapWitness) (deltas : List GapDelta)
    (hOk : fastForwardGapWitness H base head baseSpent w deltas = some w') :
    deltas.length ≤ gapRingCapacity ∧ w.epochRoot = base ∧ w'.epochRoot = head ∧
    w'.queryKey = w.queryKey ∧ w'.gap = w.gap ∧ w'.gap.covers w'.queryKey.orderKey = true ∧
    isStrictlySorted baseSpent = true ∧ base = spentRoot H baseSpent ∧
    (∀ nf ∈ baseSpent ++ deltas.flatMap GapDelta.insertedKeys,
      gapNonOverlapping w'.gap nf.orderKey = true ∧ nf ≠ w'.queryKey) ∧
    ∃ final, checkGapTransitions H head baseSpent deltas = some final ∧
      isStrictlySorted final = true ∧ head = spentRoot H final ∧
      w'.queryKey ∉ final ∧ ∀ nf ∈ final, gapNonOverlapping w'.gap nf.orderKey = true := by
  unfold fastForwardGapWitness at hOk
  split at hOk
  · next hCond =>
      cases hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, equalDigest_iff,
        Option.isSome_iff_exists] at hCond
      obtain ⟨⟨⟨⟨⟨⟨hLen, hCov⟩, hEpoch⟩, hs⟩, hBase⟩, hAll⟩, final, hr⟩ := hCond
      obtain ⟨hHead, hf, hm⟩ := checkGapTransitions_folds_to_head H head baseSpent final deltas hs hr
      have hMiss : w.queryKey ∉ baseSpent ++ deltas.flatMap GapDelta.insertedKeys := by
        intro hx
        have hNonOv := hAll _ hx
        simp only [gapNonOverlapping, decide_eq_true_eq] at hNonOv
        simp only [GapInterval.covers, decide_eq_true_eq] at hCov
        omega
      refine ⟨hLen, hEpoch, rfl, rfl, rfl, hCov, hs, hBase, ?_, final, hr, hf, hHead, ?_, ?_⟩
      · intro nf hx
        exact ⟨hAll nf hx, fun he => hMiss (he ▸ hx)⟩
      · exact fun hx => hMiss ((hm _).mp hx)
      · exact fun nf hx => hAll nf ((hm nf).mp hx)
  · contradiction

@[expose] def SpineRoots4.matchesRoot (a b : SpineRoots4) : Bool :=
  a.era == b.era && equalDigest a.rTct b.rTct &&
  equalDigest a.rGap b.rGap && equalDigest a.rWheel b.rWheel

theorem SpineRoots4.matchesRoot_iff (a b : SpineRoots4) : a.matchesRoot b = true ↔ a = b := by
  cases a; cases b
  simp only [matchesRoot, Bool.and_eq_true, beq_iff_eq, equalDigest_iff, SpineRoots4.mk.injEq,
    and_assoc]

/-- Thread the complete spent set from one rotation to the next. Any bad link,
out-of-order blob, repeat, or false spent-set root aborts the entire chain.
This is the gap projection of Mode B. It checks links across the full spine but
does not certify the commitment or wheel transition inside a rotation. -/
@[expose] def runModeBRotations (H : Compress) :
    SpineRoots4 → List ScopedNullifier → List ModeBRotateStmt → Option (List ScopedNullifier)
  | _, spent, [] => some spent
  | prev, spent, s :: rest =>
    if prev.matchesRoot s.prev && equalDigest s.vk (verifyModeVkDomain .modeB_spineRotate) &&
        decide (s.prev.era < s.post.era) then
      match s.gapDelta.advance H spent with
      | none => none
      | some merged => runModeBRotations H s.post merged rest
    else none

/-- Projection commutes with replay. A chain that computed a final spent
set supplies exactly the delta sequence a client checks against that root. -/
theorem runModeBRotations_projects (H : Compress) (prev : SpineRoots4)
    (spent final : List ScopedNullifier) (chain : List ModeBRotateStmt)
    (h : runModeBRotations H prev spent chain = some final) :
    checkGapTransitions H (spentRoot H final) spent (chain.map ModeBRotateStmt.gapDelta) =
      some final := by
  induction chain generalizing prev spent with
  | nil =>
    rw [runModeBRotations] at h
    cases h
    simp only [List.map_nil, checkGapTransitions, equalDigest_iff, ↓reduceIte]
  | cons s rest ih =>
    rw [runModeBRotations] at h
    split at h
    · cases hm : s.gapDelta.advance H spent with
      | none => rw [hm] at h; contradiction
      | some merged =>
        rw [hm] at h
        rw [List.map_cons, checkGapTransitions, hm]
        exact ih s.post merged h
    · contradiction

/-- Check against the host's trusted spine and spent set. Empty input cannot advance the spine. -/
@[expose] def validModeBRotationChain (H : Compress) (trusted : SpineRoots4)
    (initSpent : List ScopedNullifier) (chain : List ModeBRotateStmt) : Bool :=
  !chain.isEmpty && isStrictlySorted initSpent && equalDigest trusted.rGap (spentRoot H initSpent) &&
  (runModeBRotations H trusted initSpent chain).isSome

@[expose] def chainFinalRoots (first : ModeBRotateStmt) : List ModeBRotateStmt → SpineRoots4
  | [] => first.post
  | s :: rest => chainFinalRoots s rest

/-- Soundness of one successful transition, including the entire merged set. -/
theorem runModeBRotations_cons (H : Compress) (prev : SpineRoots4) (spent final : List ScopedNullifier)
    (s : ModeBRotateStmt) (rest : List ModeBRotateStmt)
    (hSorted : isStrictlySorted spent = true)
    (h : runModeBRotations H prev spent (s :: rest) = some final) :
    prev = s.prev ∧ s.vk = verifyModeVkDomain .modeB_spineRotate ∧ s.prev.era < s.post.era ∧
    (spent ++ s.blobNullifiers).Nodup ∧
    ∃ merged, isStrictlySorted merged = true ∧
      (∀ z, z ∈ merged ↔ z ∈ spent ++ s.blobNullifiers) ∧
      s.post.rGap = spentRoot H merged ∧ runModeBRotations H s.post merged rest = some final := by
  rw [runModeBRotations] at h
  split at h
  · next hGuards =>
      simp only [Bool.and_eq_true, SpineRoots4.matchesRoot_iff, equalDigest_iff,
        decide_eq_true_eq] at hGuards
      obtain ⟨⟨hLink, hVk⟩, hEra⟩ := hGuards
      cases hm : s.gapDelta.advance H spent with
      | none => rw [hm] at h; contradiction
      | some merged =>
        rw [hm] at h
        obtain ⟨hnd, hs, hmem, hr⟩ := s.gapDelta.advance_sound H spent merged hSorted hm
        exact ⟨hLink, hVk, hEra, hnd, merged, hs, hmem, hr, h⟩
  · contradiction

/-- The final set is the sorted union of the initial set and all blobs. No key
can occur twice anywhere in the flattened history, even across nonadjacent turns. -/
theorem runModeBRotations_sound (H : Compress) (prev : SpineRoots4) (spent final : List ScopedNullifier)
    (chain : List ModeBRotateStmt) (hSorted : isStrictlySorted spent = true)
    (h : runModeBRotations H prev spent chain = some final) :
    isStrictlySorted final = true ∧
    (spent ++ chain.flatMap ModeBRotateStmt.blobNullifiers).Nodup ∧
    (∀ z, z ∈ final ↔ z ∈ spent ++ chain.flatMap ModeBRotateStmt.blobNullifiers) := by
  induction chain generalizing prev spent with
  | nil =>
    cases h
    rw [List.flatMap_nil, List.append_nil]
    exact ⟨hSorted, strictlySorted_nodup _ hSorted, fun _ => Iff.rfl⟩
  | cons s rest ih =>
    obtain ⟨_, _, _, hnd, merged, hs, hmem, _, hr⟩ :=
      runModeBRotations_cons H prev spent final s rest hSorted h
    obtain ⟨hf, hAll, hm⟩ := ih s.post merged hs hr
    obtain ⟨_, hRest, hd⟩ := List.nodup_append.mp hAll
    rw [List.flatMap_cons, ← List.append_assoc]
    refine ⟨hf, List.nodup_append.mpr ⟨hnd, hRest, fun a ha => hd a ((hmem a).mpr ha)⟩, ?_⟩
    intro z
    rw [hm, List.mem_append, hmem, ← List.mem_append]

theorem validModeBRotationChain_no_double_spend (H : Compress) (trusted : SpineRoots4)
    (initSpent : List ScopedNullifier) (chain : List ModeBRotateStmt)
    (h : validModeBRotationChain H trusted initSpent chain = true) :
    (initSpent ++ chain.flatMap ModeBRotateStmt.blobNullifiers).Nodup := by
  simp only [validModeBRotationChain, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨_, hs⟩, _⟩, final, hr⟩ := h
  exact (runModeBRotations_sound H trusted initSpent final chain hs hr).2.1

/-- Repeating a spend cannot be repaired by choosing another post-root or by
inserting arbitrarily many intervening rotations. -/
theorem modeB_repeated_spend_any_post (H : Compress) (trusted : SpineRoots4)
    (initSpent : List ScopedNullifier) (first second : ModeBRotateStmt)
    (middle rest : List ModeBRotateStmt) (z : ScopedNullifier)
    (h₁ : z ∈ first.blobNullifiers) (h₂ : z ∈ second.blobNullifiers) :
    validModeBRotationChain H trusted initSpent (first :: (middle ++ second :: rest)) = false := by
  cases h : validModeBRotationChain H trusted initSpent (first :: (middle ++ second :: rest)) with
  | false => rfl
  | true =>
    have hd := (List.nodup_append.mp (validModeBRotationChain_no_double_spend _ _ _ _ h)).2.1
    rw [List.flatMap_cons] at hd
    have htail : z ∈ (middle ++ second :: rest).flatMap ModeBRotateStmt.blobNullifiers :=
      List.mem_flatMap.mpr ⟨second, List.mem_append.mpr (.inr (.head _)), h₂⟩
    exact False.elim ((List.nodup_append.mp hd).2.2 z h₁ z htail rfl)

/-- A nonempty accepted chain starts at the host's exact root, advances its era,
and ends with the commitment to the computed spent set. -/
theorem chained_modeB_rotations_telescope_roots (H : Compress) (trusted : SpineRoots4)
    (initSpent : List ScopedNullifier) (first : ModeBRotateStmt) (rest : List ModeBRotateStmt)
    (hValid : validModeBRotationChain H trusted initSpent (first :: rest) = true) :
    trusted = first.prev ∧ first.vk = verifyModeVkDomain .modeB_spineRotate ∧
    first.prev.era < (chainFinalRoots first rest).era ∧
    ∃ final, runModeBRotations H trusted initSpent (first :: rest) = some final ∧
      (chainFinalRoots first rest).rGap = spentRoot H final := by
  induction rest generalizing trusted initSpent first with
  | nil =>
    simp only [validModeBRotationChain, Bool.and_eq_true, Option.isSome_iff_exists] at hValid
    obtain ⟨⟨⟨_, hs⟩, _⟩, final, hr⟩ := hValid
    obtain ⟨hl, hv, he, _, merged, _, _, hRoot, hEnd⟩ :=
      runModeBRotations_cons H trusted initSpent final first [] hs hr
    cases hEnd
    exact ⟨hl, hv, he, final, hr, hRoot⟩
  | cons second rest ih =>
    simp only [validModeBRotationChain, Bool.and_eq_true, Option.isSome_iff_exists] at hValid
    obtain ⟨⟨⟨_, hs⟩, _⟩, final, hr⟩ := hValid
    obtain ⟨hl, hv, he, _, merged, hs', _, hRoot, htail⟩ :=
      runModeBRotations_cons H trusted initSpent final first (second :: rest) hs hr
    have ht : validModeBRotationChain H first.post merged (second :: rest) = true := by
      simp only [validModeBRotationChain, Bool.and_eq_true, Option.isSome_iff_exists, equalDigest_iff]
      exact ⟨⟨⟨rfl, hs'⟩, hRoot⟩, final, htail⟩
    obtain ⟨hl', _, he', final', hf, hfRoot⟩ := ih first.post merged second ht
    rw [htail] at hf
    cases hf
    rw [← hl'] at he'
    exact ⟨hl, hv, Nat.lt_trans he he', final, hr, hfRoot⟩

namespace Regression

@[expose] def testNF (n : UInt64) : ScopedNullifier := ⟨.eternal, testWord n⟩

@[expose] def testSpine (era : Nat) (spent : List ScopedNullifier) : SpineRoots4 :=
  ⟨era, testWord 1, spentRoot testCompress spent, testWord 3⟩

@[expose] def testRotation (before after : SpineRoots4) (blob : List ScopedNullifier) : ModeBRotateStmt :=
  ⟨verifyModeVkDomain .modeB_spineRotate, before, after, blob⟩

theorem first_rotation_advance :
    (testRotation (testSpine 0 []) (testSpine 1 [testNF 5]) [testNF 5]).gapDelta.advance
      testCompress [] = some [testNF 5] := by
  simp only [testRotation, ModeBRotateStmt.gapDelta, GapDelta.advance, mergeSortedNullifiers]
  rfl

end Regression

/-- The second statement is linked, sorted, and advances the era. Its single
nullifier was already spent in the first statement. -/
theorem modeB_linked_double_spend_rejected :
    let a := testSpine 0 []
    let b := testSpine 1 [testNF 5]
    let c := testSpine 2 [testNF 5]
    validModeBRotationChain testCompress a []
      [testRotation a b [testNF 5], testRotation b c [testNF 5]] = false := by
  simp only [validModeBRotationChain, runModeBRotations, first_rotation_advance]
  simp only [testRotation, ModeBRotateStmt.gapDelta, GapDelta.advance, mergeSortedNullifiers]
  decide

theorem modeB_initial_spend_rejected :
    let a := testSpine 1 [testNF 5]
    validModeBRotationChain testCompress a [testNF 5]
      [testRotation a (testSpine 2 [testNF 5]) [testNF 5]] = false := by
  simp only [validModeBRotationChain, runModeBRotations, testRotation, ModeBRotateStmt.gapDelta,
    GapDelta.advance, mergeSortedNullifiers]
  decide

theorem modeB_forged_spent_root_rejected :
    let a := testSpine 0 []
    validModeBRotationChain testCompress a []
      [testRotation a (testSpine 1 []) [testNF 5]] = false := by
  simp only [validModeBRotationChain, runModeBRotations, testRotation, ModeBRotateStmt.gapDelta,
    GapDelta.advance, mergeSortedNullifiers]
  decide

theorem modeB_linked_distinct_spends_accepted :
    let a := testSpine 0 []
    let b := testSpine 1 [testNF 5]
    let c := testSpine 2 [testNF 3, testNF 5]
    validModeBRotationChain testCompress a []
      [testRotation a b [testNF 5], testRotation b c [testNF 3]] = true := by
  simp only [validModeBRotationChain, runModeBRotations, first_rotation_advance]
  simp only [testRotation, ModeBRotateStmt.gapDelta, GapDelta.advance, mergeSortedNullifiers]
  decide

theorem fastForwardGapWitness_omitted_spend_rejected :
    let root := spentRoot testCompress []
    let head := spentRoot testCompress [testNF 5]
    let w : StatelessGapWitness := ⟨⟨3,9⟩, testNF 5, root⟩
    (fastForwardGapWitness testCompress root head [] w []).isNone = true ∧
    (fastForwardGapWitness testCompress root head [] w [⟨[testNF 12],head⟩]).isNone = true ∧
    (fastForwardGapWitness testCompress root head [] w [⟨[testNF 5],head⟩]).isNone = true := by
  simp only [fastForwardGapWitness, checkGapTransitions, GapDelta.advance, mergeSortedNullifiers]
  decide

/-- A genuine base opening can still refute the claimed gap, even when the
queried key itself is absent. A false opening must fail independently. -/
theorem fastForwardGapWitness_forged_base_rejected :
    let root := spentRoot testCompress [testNF 5]
    let w : StatelessGapWitness := ⟨⟨3,9⟩, testNF 7, root⟩
    (fastForwardGapWitness testCompress root root [testNF 5] w []).isNone = true ∧
    (fastForwardGapWitness testCompress root root [] w []).isNone = true := by decide

/-- Inserting 3 before 5 produces the root for [3, 5] on both paths.
A digest in insertion order [5, 3] fails even if offered as the claimed head. -/
theorem gap_and_rotation_smaller_key_agree :
    let a := testSpine 1 [testNF 5]
    let b := testSpine 2 [testNF 3, testNF 5]
    let s := testRotation a b [testNF 3]
    let w : StatelessGapWitness := ⟨⟨6,10⟩, testNF 7, a.rGap⟩
    let wrong := spentRoot testCompress [testNF 5, testNF 3]
    validModeBRotationChain testCompress a [testNF 5] [s] = true ∧
    (fastForwardGapWitness testCompress a.rGap b.rGap [testNF 5] w [s.gapDelta]).isSome = true ∧
    (fastForwardGapWitness testCompress a.rGap wrong [testNF 5] w
      [⟨[testNF 3], wrong⟩]).isNone = true := by
  simp only [validModeBRotationChain, runModeBRotations, fastForwardGapWitness, checkGapTransitions,
    testRotation, ModeBRotateStmt.gapDelta, GapDelta.advance, mergeSortedNullifiers]
  decide

/-- **`Mode B` Public-Nullifier Sort Eliminates Client `GapInterval` Contention
(`modeB_public_nullifier_sort_eliminates_client_gap_contention`):**
When two concurrent turns emit distinct nullifiers `nf₁ ≠ nf₂` whose stale per-client
`StatelessGapWitness`es share the exact same `GapInterval` (`g`, 100% overlap):
1. Per-client `fastForwardGapWitness` fails (`= none`) as soon as `nf₁` is appended to the delta ring;
2. `Mode B` batch `mergeSortedNullifiers [nf₁] [nf₂]` succeeds unconditionally, producing a strictly
   sorted public nullifier batch containing both `nf₁` and `nf₂`. -/
theorem modeB_public_nullifier_sort_eliminates_client_gap_contention
    (H : Compress) (g : GapInterval) (initSpent : List ScopedNullifier)
    (nf₁ nf₂ : ScopedNullifier) (epochRoot nextRoot : Hash256)
    (hDistinct : nf₁ ≠ nf₂)
    (hCov₁ : g.covers nf₁.orderKey = true)
    (_hCov₂ : g.covers nf₂.orderKey = true) :
    let w₂ : StatelessGapWitness := { gap := g, queryKey := nf₂, epochRoot := epochRoot }
    fastForwardGapWitness H epochRoot nextRoot initSpent w₂ [⟨[nf₁], nextRoot⟩] = none ∧
    ∃ merged : List ScopedNullifier,
      mergeSortedNullifiers [nf₁] [nf₂] = some merged ∧
      isStrictlySorted merged = true ∧
      nf₁ ∈ merged ∧ nf₂ ∈ merged := by
  have hNonOvFalse : gapNonOverlapping g nf₁.orderKey = false := by
    simp only [GapInterval.covers, decide_eq_true_eq] at hCov₁
    simp only [gapNonOverlapping, decide_eq_false_iff_not]
    omega
  constructor
  · simp only [fastForwardGapWitness, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all, hNonOvFalse, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨merged, hM, hSort, hMem⟩ :=
      mergeSortedNullifiers_disjoint_succeeds [nf₁] [nf₂] rfl rfl (fun z hz1 hz2 => by
        have h1 : z = nf₁ := List.mem_singleton.mp hz1
        have h2 : z = nf₂ := List.mem_singleton.mp hz2
        exact hDistinct (h1.symm.trans h2))
    exact ⟨merged, hM, hSort, (hMem nf₁).mpr (Or.inl (.head _)), (hMem nf₂).mpr (Or.inr (.head _))⟩

end Aurora.OS.Soonvar

end
