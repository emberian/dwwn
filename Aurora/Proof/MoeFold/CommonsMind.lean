module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.MxfpBlocks

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

private theorem countFin_le_add :
    {n : Nat} → (p q r : Fin n → Bool) →
    (∀ i, p i = true → q i = true ∨ r i = true) →
      countFin p ≤ countFin q + countFin r
  | 0, _, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, r, hImp => by
    unfold countFin
    have ih := countFin_le_add (tailFin p) (tailFin q) (tailFin r)
      (fun j hj => hImp ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hj)
    have hHead : (if headFin p then 1 else 0) ≤
        (if headFin q then 1 else 0) + (if headFin r then 1 else 0) := by
      cases hp : headFin p with
      | false => simp
      | true =>
        rcases hImp ⟨0, Nat.zero_lt_succ n⟩ hp with hq | hr
        · change headFin q = true at hq; simp [hq]
        · change headFin r = true at hr; simp [hr]
    omega

/-! ## 5. Hostless `CommonsMind` POA (`SpaceBank` `S_floor`, Stage-0 `TensorZoda` DA, & VRF `ClockWheel`) -/

/-- Hostless `CommonsMind` autonomous agent POA state separating protected `sFloor` reserves from
external (`sExt`) and untrusted inbox (`sInbox`) SpaceBank pools under a hard `totalBankCap`
conservation invariant (`sFloor + sExt + sInbox ≤ totalBankCap`). -/
structure CommonsMindState where
  sFloor           : Nat
  sExt             : Nat
  sInbox           : Nat
  totalBankCap     : Nat
  bankConserved    : sFloor + sExt + sInbox ≤ totalBankCap
  cortexStage0Root : List UInt64
  vrfSeed          : UInt64
  clockEpoch       : Nat

/-- Untrusted external / inbox / spam traffic events routed strictly against `sInbox`/`sExt`. -/
inductive InboxTurn where
  | externalMessage (bytes : Nat) (fee : Nat)
  | failedTurn      (gasBurned : Nat)
  | spamBurst       (count : Nat) (bytesPerMsg : Nat)
  | drainInbox      (reclaimed : Nat)
  deriving DecidableEq, Repr

/-- Process one untrusted inbox event under `SpaceBank` isolation: debits strictly against
`sInbox` without violating `totalBankCap`, leaving `sFloor`, `vrfSeed`, `clockEpoch`, and
`totalBankCap` structurally immutable and preserving `bankConserved`. -/
@[expose] def applyInboxTurn (st : CommonsMindState) (turn : InboxTurn) : CommonsMindState :=
  match turn with
  | .externalMessage bytes fee =>
    let cost := bytes + fee
    { st with
      sInbox := st.sInbox - cost
      bankConserved := Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) st.bankConserved }
  | .failedTurn gasBurned =>
    { st with
      sInbox := st.sInbox - gasBurned
      bankConserved := Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) st.bankConserved }
  | .spamBurst count bytesPerMsg =>
    let cost := count * bytesPerMsg
    { st with
      sInbox := st.sInbox - cost
      bankConserved := Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) st.bankConserved }
  | .drainInbox reclaimed =>
    let moved := Nat.min reclaimed st.sInbox
    { st with
      sInbox := st.sInbox - moved
      sExt := st.sExt + moved
      bankConserved := by
        have hMin : moved ≤ st.sInbox := Nat.min_le_right reclaimed st.sInbox
        rw [← Nat.add_assoc st.sFloor st.sExt, Nat.add_assoc (st.sFloor + st.sExt),
          Nat.add_sub_of_le hMin]
        exact st.bankConserved }

/-- Execute an arbitrary sequence of untrusted inbox turns. -/
@[expose] def runInboxTurns (st : CommonsMindState) : List InboxTurn → CommonsMindState
  | [] => st
  | t :: ts => runInboxTurns (applyInboxTurn st t) ts

/-- **`SpaceBank` `S_floor` Isolation & Bank Conservation (`commonsMind_inbox_spam_preserves_sFloor`):**
No arbitrary sequence of untrusted external messages, failed turns, spam bursts, or inbox drains
ever decreases `sFloor` or violates `totalBankCap` (`sFloor`, `vrfSeed`, `clockEpoch`, and
`totalBankCap` are strictly preserved, and `sFloor + sExt + sInbox ≤ totalBankCap` holds at every step). -/
theorem commonsMind_inbox_spam_preserves_sFloor (st : CommonsMindState) :
    (turns : List InboxTurn) →
      (runInboxTurns st turns).sFloor = st.sFloor ∧
      st.sFloor ≤ (runInboxTurns st turns).sFloor ∧
      (runInboxTurns st turns).vrfSeed = st.vrfSeed ∧
      (runInboxTurns st turns).clockEpoch = st.clockEpoch ∧
      (runInboxTurns st turns).totalBankCap = st.totalBankCap ∧
      (runInboxTurns st turns).sFloor + (runInboxTurns st turns).sExt +
        (runInboxTurns st turns).sInbox ≤ st.totalBankCap
  | [] => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, st.bankConserved⟩
  | t :: ts => by
    have hStep :
        (applyInboxTurn st t).sFloor = st.sFloor ∧
        (applyInboxTurn st t).vrfSeed = st.vrfSeed ∧
        (applyInboxTurn st t).clockEpoch = st.clockEpoch ∧
        (applyInboxTurn st t).totalBankCap = st.totalBankCap := by
      cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have ih := commonsMind_inbox_spam_preserves_sFloor (applyInboxTurn st t) ts
    rcases ih with ⟨hF, _, hS, hE, hCap, hCons⟩
    refine ⟨hF.trans hStep.1, ?_, hS.trans hStep.2.1, hE.trans hStep.2.2.1,
      hCap.trans hStep.2.2.2, by rw [← hStep.2.2.2]; exact hCons⟩
    change st.sFloor ≤ (runInboxTurns (applyInboxTurn st t) ts).sFloor
    rw [hF.trans hStep.1]
    exact Nat.le_refl _

/-! ### 5.1 Stage-0 `TensorZoda` Anti-Withholding & Unique Cortex Recovery -/

/-- Hamming distance between two length-`n` codewords over `Sym`. -/
@[expose] def hammingDist {Sym : Type} [DecidableEq Sym] {n : Nat}
    (u v : Fin n → Sym) : Nat :=
  countFin (fun i => decide (u i ≠ v i))

/-- Count positions where an observed symbol (which may be `none` for a withheld erasure or
`some s` for a potentially corrupted symbol) disagrees with `codeword i`. -/
@[expose] def mismatchCount {Sym : Type} [DecidableEq Sym] {n : Nat}
    (codeword : Fin n → Sym) (obs : Fin n → Option Sym) : Nat :=
  countFin (fun i => decide (obs i ≠ some (codeword i)))

/-- Stage-0 `TensorZoda` data-availability erasure/error-correcting code of minimum distance `minDist`. -/
structure TensorZodaCode (Sym : Type) [DecidableEq Sym] (n : Nat) where
  Cortex      : Type
  decEqCortex : DecidableEq Cortex
  encode      : Cortex → (Fin n → Sym)
  minDist     : Nat
  dist_ge     : ∀ x y : Cortex, x ≠ y → minDist ≤ hammingDist (encode x) (encode y)

attribute [instance] TensorZodaCode.decEqCortex

/-- Observation `obs` has at most `errBound` withheld (`none`) or corrupted (`some s ≠ some enc`)
symbols relative to `code.encode x`. -/
@[expose] def CorruptedView {Sym : Type} [DecidableEq Sym] {n : Nat}
    (code : TensorZodaCode Sym n) (x : code.Cortex)
    (obs : Fin n → Option Sym) (errBound : Nat) : Prop :=
  mismatchCount (code.encode x) obs ≤ errBound

/-- **Stage-0 `TensorZoda` Anti-Withholding Unique Recovery (`commonsMind_stage0_da_unique_recovery`):**
Given a `TensorZodaCode` of minimum distance `d` and an observed symbol view `obs` suffering
strictly fewer than `d / 2` (`2 * errBound < d`) withheld or corrupted symbols, any two candidate
cortex states consistent with `obs` are identically equal (`x₁ = x₂`), guaranteeing unique
unambiguous recovery by any successor Keeper. -/
theorem commonsMind_stage0_da_unique_recovery {Sym : Type} [DecidableEq Sym] {n : Nat}
    (code : TensorZodaCode Sym n) (obs : Fin n → Option Sym) (errBound : Nat)
    (hRadius : 2 * errBound < code.minDist)
    (x₁ x₂ : code.Cortex)
    (hView₁ : CorruptedView code x₁ obs errBound)
    (hView₂ : CorruptedView code x₂ obs errBound) :
    x₁ = x₂ := by
  by_cases hEq : x₁ = x₂
  · exact hEq
  · exfalso
    have hDistGe : code.minDist ≤ hammingDist (code.encode x₁) (code.encode x₂) :=
      code.dist_ge x₁ x₂ hEq
    have hTri :
        hammingDist (code.encode x₁) (code.encode x₂) ≤
          mismatchCount (code.encode x₁) obs + mismatchCount (code.encode x₂) obs := by
      unfold hammingDist mismatchCount
      apply countFin_le_add
      intro i hDiff
      have hNe : code.encode x₁ i ≠ code.encode x₂ i := of_decide_eq_true hDiff
      by_cases h1 : obs i = some (code.encode x₁ i)
      · right
        apply decide_eq_true
        intro h2
        rw [h1] at h2
        injection h2 with hSymEq
        exact hNe hSymEq
      · left
        exact decide_eq_true h1
    unfold CorruptedView at hView₁ hView₂
    omega

/-! ### 5.2 Deterministic VRF `ClockWheel` Lease Anti-Reroll -/

/-- Deterministic VRF `ClockWheel` Keeper election contract. -/
structure ClockWheelVrf where
  numKeepers : Nat
  hPos       : 0 < numKeepers
  vrfEval    : UInt64 → Nat → UInt64

/-- Unique winning Keeper index elected for `(seed, epoch)`. -/
@[expose] def ClockWheelVrf.winnerKeeper (v : ClockWheelVrf) (seed : UInt64) (epoch : Nat) :
    Fin v.numKeepers :=
  ⟨(v.vrfEval seed epoch).toNat % v.numKeepers, Nat.mod_lt _ v.hPos⟩

/-- Valid VRF lease binding `(keeper, ticket)` to `(st.vrfSeed, st.clockEpoch)`. -/
@[expose] def ValidVrfLease (v : ClockWheelVrf) (st : CommonsMindState)
    (keeper : Fin v.numKeepers) (ticket : UInt64) : Prop :=
  ticket = v.vrfEval st.vrfSeed st.clockEpoch ∧
  keeper = v.winnerKeeper st.vrfSeed st.clockEpoch

/-- **VRF `ClockWheel` Lease Anti-Reroll (`commonsMind_vrf_lease_blocks_reroll`):**
1. For a fixed `CommonsMindState` (`vrfSeed`, `clockEpoch`), any two valid VRF leases must elect
   the exact same winning Keeper and identical VRF ticket (`k₁ = k₂ ∧ t₁ = t₂`);
2. Any non-winning Keeper `k ≠ winnerKeeper` has zero valid leases;
3. Arbitrary untrusted inbox traffic (`runInboxTurns`) cannot alter the elected winner or ticket. -/
theorem commonsMind_vrf_lease_blocks_reroll (v : ClockWheelVrf) (st : CommonsMindState)
    (k₁ k₂ : Fin v.numKeepers) (t₁ t₂ : UInt64)
    (hL₁ : ValidVrfLease v st k₁ t₁) (hL₂ : ValidVrfLease v st k₂ t₂)
    (turns : List InboxTurn) :
    k₁ = k₂ ∧ t₁ = t₂ ∧
    ValidVrfLease v (runInboxTurns st turns) k₁ t₁ := by
  rcases hL₁ with ⟨ht₁, hk₁⟩
  rcases hL₂ with ⟨ht₂, hk₂⟩
  rcases commonsMind_inbox_spam_preserves_sFloor st turns with ⟨_, _, hSeed, hEpoch, _, _⟩
  refine ⟨hk₁.trans hk₂.symm, ht₁.trans ht₂.symm, ?_, ?_⟩
  · rw [hSeed, hEpoch]; exact ht₁
  · rw [hSeed, hEpoch]; exact hk₁

/-- Concrete 3-repetition `TensorZodaCode` on `Bool` (`n = 3`, `minDist = 3`, tolerates `< 1.5`,
i.e. `1` withheld/corrupted symbol). -/
@[expose] def rep3TensorZodaCode : TensorZodaCode Bool 3 where
  Cortex := Bool
  decEqCortex := inferInstance
  encode := fun b _ => b
  minDist := 3
  dist_ge := by
    intro x y hNe
    cases x <;> cases y
    · exact absurd rfl hNe
    · decide
    · decide
    · exact absurd rfl hNe

/-- Closed concrete witness establishing `CorruptedView` (1 withheld erasure out of 3 symbols) and
unique cortex recovery via `commonsMind_stage0_da_unique_recovery`. -/
theorem corruptedView_concrete_witness :
    let obs : Fin 3 → Option Bool := fun i => if i.val = 0 then none else some true
    CorruptedView rep3TensorZodaCode true obs 1 := by
  unfold CorruptedView rep3TensorZodaCode
  decide

/-- Concrete deterministic `ClockWheelVrf` over 4 Keepers (`ticket := seed + epoch`). -/
@[expose] def stdClockWheelVrf : ClockWheelVrf where
  numKeepers := 4
  hPos := by decide
  vrfEval := fun seed epoch => seed + UInt64.ofNat epoch

/-- Closed concrete witness establishing `ValidVrfLease` and `bankConserved` on a `CommonsMindState`. -/
theorem validVrfLease_concrete_witness :
    let st : CommonsMindState :=
      { sFloor := 1000, sExt := 250, sInbox := 100,
        totalBankCap := 1500, bankConserved := by decide,
        cortexStage0Root := [1, 2, 3, 4], vrfSeed := 7, clockEpoch := 2 }
    ValidVrfLease stdClockWheelVrf st (stdClockWheelVrf.winnerKeeper 7 2) (stdClockWheelVrf.vrfEval 7 2) :=
  ⟨rfl, rfl⟩

end Aurora.Proof.MoeFold

end
