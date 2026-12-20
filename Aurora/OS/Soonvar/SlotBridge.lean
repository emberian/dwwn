module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.SoonSlot
public import Aurora.OS.Soonvar.LVarAndWheel

/-!
# Generational parking of open half-cuts

The continuation stays first-order. The contract lives in the caller's
directory beside the cell, and the timing wheel contains only an address
and a generation. The payload checked at settlement is precisely the
argument passed to the continuation.
-/

public section

namespace Aurora.OS.Soonvar

open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax

/-- The directory entry is typed by the kernel's continuation interface. -/
structure ParkedSoonvar (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  cell : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy
  state : SoonvarState payloadTy.denote

variable {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
  {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}

/-- The clock wheel wakes the abort at the skew-safe deadline. The final
tick before that wake-up must be both eligible and funded. -/
@[expose] def hasFillWindow {L : Type} (c : SoonvarContract L) (lastRun budget : Nat)
    (sc : SchedCtx) : Bool :=
  let deadline := c.expiryEra + 2 * c.skewDelta
  decide (lastRun < deadline ∧ c.openEra < deadline ∧ c.causalMinEra < deadline ∧
    budget ≤ sc.headRefill (deadline - 1))

/-- Admission has an operational witness at the final eligible tick,
including a successful debit from this exact sporadic server. -/
theorem hasFillWindow_iff {L : Type} (c : SoonvarContract L) (lastRun budget : Nat)
    (sc : SchedCtx) :
    let deadline := c.expiryEra + 2 * c.skewDelta
    hasFillWindow c lastRun budget sc = true ↔
      lastRun < deadline ∧ c.openEra < deadline ∧ c.causalMinEra < deadline ∧
      ∃ charged, consumeWcet sc (deadline - 1) budget = some charged := by
  intro deadline
  have funded : (∃ charged, consumeWcet sc (deadline - 1) budget = some charged) ↔
      budget ≤ sc.headRefill (deadline - 1) := by
    unfold consumeWcet
    split
    · next h => exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
    · next h => exact ⟨fun ⟨_, impossible⟩ => (nomatch impossible), fun ok => False.elim (h ok)⟩
  rw [funded, hasFillWindow, decide_eq_true_eq]

/-- Commit parking, the timed wake-up and escrow together. In particular a
failed admission leaves no orphan lease or wake-up in the caller's state. -/
@[expose] def parkSoonvarInSlot
    (lat : LVarLattice payloadTy.denote) (wheel : ClockWheel (Nat × Nat))
    (contract : SoonvarContract payloadTy.denote)
    (banks : SpaceBankTable) (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (index owner ownerGen budget : Nat) (dma : Bool)
    (released held total : UmemView) (splitView : SplitView total released held)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote) :
    Option (ClockWheel (Nat × Nat) × ParkedSoonvar Sig Φ pIn pOut stateTy payloadTy) :=
  if hasFillWindow contract slot.lastRun budget slot.schedule then
    (parkSoonSlot banks slot index owner ownerGen budget dma
      released held total splitView resumeTerm abortState).bind fun paired =>
      (initSoonvarState lat wheel (index, paired.2) contract).map fun timed =>
        (timed.1, ⟨paired.1, timed.2⟩)
  else none

/-- The admitted ticket agrees with the kernel's live lease, the continuation
and the deadline. The opening state pins the whole contract and escrows
exactly the promised value. -/
theorem parkSoonvarInSlot_spec
    (lat : LVarLattice payloadTy.denote) (wheel : ClockWheel (Nat × Nat))
    (contract : SoonvarContract payloadTy.denote)
    (banks : SpaceBankTable) (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (index owner ownerGen budget : Nat) (dma : Bool)
    (released held total : UmemView) (splitView : SplitView total released held)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote) (next : ClockWheel (Nat × Nat))
    (entry : ParkedSoonvar Sig Φ pIn pOut stateTy payloadTy)
    (ok : parkSoonvarInSlot lat wheel contract banks slot index owner ownerGen budget dma
      released held total splitView resumeTerm abortState = some (next, entry)) :
    hasFillWindow contract slot.lastRun budget slot.schedule = true ∧
    0 < contract.griefBond ∧
    entry.state = ⟨contract, lat.bot, false, .openPending, 0, contract.bounty,
      contract.griefBond, 0, 0, 0⟩ ∧
    ∃ gen, wheel.schedule (contract.expiryEra + 2 * contract.skewDelta) (index, gen) = some next ∧
      entry.cell.lease.state = .inFlight gen ∧
      entry.cell.pending = some ⟨index, gen, owner, ownerGen, budget, dma,
        released, held, resumeTerm, abortState⟩ ∧
      (resourceIds released).Nodup ∧ (resourceIds held).Nodup ∧
      ∀ x ∈ resourceIds released, ∀ y ∈ resourceIds held, x ≠ y := by
  unfold parkSoonvarInSlot at ok
  split at ok
  case isFalse => contradiction
  rename_i window
  obtain ⟨⟨cell, gen⟩, parked, timedState⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨clock, state⟩, fresh, eq⟩ := Option.map_eq_some_iff.mp timedState
  change (clock, ParkedSoonvar.mk cell state) = (next, entry) at eq
  cases eq
  obtain ⟨bond, timed, init⟩ :=
    (initSoonvarState_spec lat wheel (index, gen) contract next state).mp fresh
  have disjoint := parkSoonSlot_disjoint_resource_ids banks slot cell index owner ownerGen
    budget gen dma released held total splitView resumeTerm abortState parked
  refine ⟨window, bond, init, gen, timed, ?_, ?_, disjoint⟩
  all_goals
    unfold parkSoonSlot at parked
    split at parked
    · contradiction
    cases hs : slot.lease.state <;>
      simp only [GenLeaseSlot.acquire, hs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at parked
    all_goals first | contradiction | obtain ⟨rfl, rfl⟩ := parked; rfl

/-- An ordinary kernel resume can preserve a replayable continuation.
Settlement is terminal even for a persistent footprint, so close such a
slot using the charged schedule and the very same evaluation response. -/
@[expose] def terminalResume (banks : SpaceBankTable)
    (cell : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy) (gen now : Nat)
    (payload : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  match resumeSoonSlot banks cell gen now payload φ st with
  | .finished next released response =>
    if next.pending.isSome then next.finish gen response else .finished next released response
  | other => other

/-- Terminal settlement cannot leave the same callback pending for replay. -/
theorem terminalResume_closed (banks : SpaceBankTable)
    (cell next : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy) (gen now : Nat)
    (payload : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState)
    (released : UmemView) (response : StepOutcome stateTy.denote × StepObs)
    (ok : terminalResume banks cell gen now payload φ st = .finished next released response) :
    next.pending = none := by
  unfold terminalResume at ok
  cases hr : resumeSoonSlot banks cell gen now payload φ st <;> rw [hr] at ok
  case finished post view reply =>
    dsimp only at ok
    split at ok
    · unfold SoonSlotCell.finish at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      dsimp only at ok
      split at ok
      · contradiction
      split at ok
      · cases ok; rfl
      · contradiction
    · rename_i empty
      cases ok
      cases hp : next.pending with
      | none => rfl
      | some r => exact False.elim (empty (Option.isSome_of_eq_some hp))
  all_goals contradiction

/-- A valid opening earns the solver payout even if the caller's own
continuation traps. The trap remains in the kernel response. -/
@[expose] def commitDispatch (final : SoonvarState payloadTy.denote)
    (result : SlotOpResult Sig Φ pIn pOut stateTy payloadTy) :
    Option (SoonvarState payloadTy.denote × SlotOpResult Sig Φ pIn pOut stateTy payloadTy) :=
  match result with
  | .finished .. | .cancelingDrain _ => some (final, result)
  | _ => none

private theorem commitDispatch_eq (a b : SoonvarState payloadTy.denote)
    (x y : SlotOpResult Sig Φ pIn pOut stateTy payloadTy)
    (ok : commitDispatch a x = some (b, y)) : a = b ∧ x = y := by
  cases x <;> first | exact Prod.mk.inj (Option.some.inj ok) | contradiction

/-- Commit a terminal transition only if the kernel has actually taken the
slot. A stale wake-up, premature expiry, failed opening or rejected resume
cannot pay a solver. DMA completion still requires a separate fence. -/
@[expose] def dispatchSoonvar [DecidableEq payloadTy.denote]
    (H : Compress) (lat : LVarLattice payloadTy.denote)
    (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (entry : ParkedSoonvar Sig Φ pIn pOut stateTy payloadTy) (ticket : Nat × Nat)
    (action : PendingCutAction payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    Option (SoonvarState payloadTy.denote × SlotOpResult Sig Φ pIn pOut stateTy payloadTy) :=
  entry.cell.pending.bind fun r =>
    if ticket = (r.slotIdx, r.gen) ∧ entry.state.status = .openPending then
      let final := settleOrSlashPendingCut H lat clock entry.state action
      match final.status with
      | .openPending => none
      | .filled => commitDispatch final
          (terminalResume banks entry.cell ticket.2 clock.nowTick final.currentBound φ st)
      | .slashedExpired => commitDispatch final (abortSoonSlot entry.cell ticket.2 st)
    else none

theorem dispatchSoonvar_sound [DecidableEq payloadTy.denote]
    (H : Compress) (lat : LVarLattice payloadTy.denote)
    (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (entry : ParkedSoonvar Sig Φ pIn pOut stateTy payloadTy) (ticket : Nat × Nat)
    (action : PendingCutAction payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState)
    (final : SoonvarState payloadTy.denote) (result : SlotOpResult Sig Φ pIn pOut stateTy payloadTy)
    (ok : dispatchSoonvar H lat clock banks entry ticket action φ st = some (final, result)) :
    (∃ r, entry.cell.pending = some r ∧ ticket = (r.slotIdx, r.gen)) ∧
    entry.state.status = .openPending ∧ final.totalValue = entry.state.totalValue ∧
    ((final.status = .filled ∧
      result = terminalResume banks entry.cell ticket.2 clock.nowTick final.currentBound φ st) ∨
     (final.status = .slashedExpired ∧ result = abortSoonSlot entry.cell ticket.2 st)) := by
  have conserved := settleOrSlashPendingCut_conserves_value H lat clock entry.state action
  unfold dispatchSoonvar at ok
  obtain ⟨r, live, success⟩ := Option.bind_eq_some_iff.mp ok
  split at success
  case isFalse => contradiction
  rename_i valid
  refine ⟨⟨r, live, valid.1⟩, valid.2, ?_⟩
  generalize settleOrSlashPendingCut H lat clock entry.state action = after at conserved success
  dsimp only at success
  cases hs : after.status <;> rw [hs] at success
  · contradiction
  · obtain ⟨rfl, rfl⟩ := commitDispatch_eq _ _ _ _ success
    exact ⟨conserved, .inl ⟨hs, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := commitDispatch_eq _ _ _ _ success
    exact ⟨conserved, .inr ⟨hs, rfl⟩⟩

namespace Regression

@[expose] def boolLattice : LVarLattice Bool where
  bot := false
  join := (· || ·)
  join_comm := Bool.or_comm
  join_assoc := Bool.or_assoc
  join_idem := by decide
  bot_join := by decide

@[expose] def boolContract : SoonvarContract Bool where
  refineOk := id
  payloadDigest := fun b => testPayload b.toNat
  pinnedVk := testWord 0
  causalMinEra := 1
  openEra := 1
  expiryEra := 8
  skewDelta := 1
  bounty := 4
  griefBond := 2
  blindedPort := sealBlindedPort testCompress (testPayload 1) (testWord 9) 41
  coupledLockHash := testWord 2
  guardThreshold := true

/-- A one-shot continuation that actually returns the checked argument. -/
@[expose] def parkBool (bond : Nat) :
    Option (ClockWheel (Nat × Nat) × ParkedSoonvar stdAlgSig [] 0 0 .bool .bool) :=
  let held := UmemView.exclLeaf (.soonSlot 5 7)
  parkSoonvarInSlot (Sig := stdAlgSig) (stateTy := .bool) (payloadTy := .bool)
    boolLattice (.empty 1) { boolContract with griefBond := bond } (soonSlotExampleBanks 3)
    { lease := ⟨false, .idle 7⟩, pending := none, schedule := ⟨1, 10, 1, [⟨1, 0⟩], 0⟩ }
    5 0 3 1 false .hole held held rfl
    (.ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)) false

/-- Observe the kernel value, returned generation and escrow distribution. -/
@[expose] def runBool (st : MachineState) (time bankGen : Nat) (ticket : Nat × Nat)
    (act : PendingCutAction Bool) : Option (Bool × Nat × Nat × Nat × Nat) := do
  let _ : DecidableEq (Ty.bool (Sig := stdAlgSig)).denote := inferInstanceAs (DecidableEq Bool)
  let (wheel, entry) ← parkBool 2
  let (final, .finished next _ (.ok value _, _)) ←
    dispatchSoonvar (payloadTy := .bool) testCompress boolLattice
      { wheel with nowTick := time } (soonSlotExampleBanks bankGen) entry ticket act .nil st
    | none
  return (value, next.lease.curGen, final.solverPayout, final.ownerPayout, final.burnedStake)

theorem no_unfunded_window :
    hasFillWindow boolContract 0 1 ⟨1, 10, 1, [], 0⟩ = false ∧
    hasFillWindow boolContract 0 1 ⟨1, 10, 1, [⟨1, 10⟩], 0⟩ = false ∧
    hasFillWindow boolContract 0 1 ⟨1, 10, 1, [⟨1, 9⟩], 0⟩ = true :=
  ⟨rfl, rfl, rfl⟩

theorem parkSoonvar_roundtrip (st : MachineState) :
    let fill := PendingCutAction.fill true (testWord 0) (testWord 2) (testWord 9)
    parkBool 0 = none ∧
    (parkBool 2).map (fun p => p.1.buckets ⟨0, 10⟩) = some [(10, 5, 7)] ∧
    runBool st 1 3 (5, 6) fill = none ∧
    runBool st 1 3 (4, 7) fill = none ∧
    runBool st 1 4 (5, 7) fill = none ∧
    runBool st 1 3 (5, 7) fill = some (true, 8, 6, 0, 0) ∧
    runBool st 9 3 (5, 7) .expireSlash = none ∧
    runBool st 10 3 (5, 7) .expireSlash = some (false, 8, 0, 4, 2) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Regression

end Aurora.OS.Soonvar

end
