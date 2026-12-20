module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.PortalProofs

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-- A failed binding produces two distinct statements and the equality of
their concrete digests. No global injectivity premise is needed. -/
structure PortalDigestCollision where
  a : RotateStmt
  b : RotateStmt
  different : a ≠ b
  same : portalStmtDigest a = portalStmtDigest b

theorem portalRotate_forged_proof_reverts_and_preserves_storage
    (st : Slots) (step : RotateNext) (p : PortalReceipt) (gas : Nat)
    (hg : portalRotateGasBudget ≤ gas)
    (bad : verifyReceipt (st slotReceipts) step.reserveDelta p = false) :
    ∃ u, runCancunFuel portalRotateFuel (initPortalState st step p gas) = .halted u 1 ∧
      u.world.reverted = true ∧ u.world.storage = st := by
  obtain ⟨u, he, hr, hs⟩ := portalRotate_evm_iff st step p gas hg
  have h : portalAccept st step p = false := by
    simp only [portalAccept, bad, Bool.false_and]
  simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he hr hs
  exact ⟨u, he, hr, hs⟩

/-- The digest in the actual calldata must be the digest of the statement
the receipt was issued for. A mismatch on acceptance identifies that precise
pair of statements as a collision. -/
theorem rotate_chained_sound (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (made : RotateStmt) (hMade : p.digest = portalStmtDigest made)
    (gas : Nat) (hg : portalRotateGasBudget ≤ gas) (u : CancunState)
    (hExec : runCancunFuel portalRotateFuel (initPortalState st step p gas) = .halted u 0) :
    (made = portalStatement st step ∧ made.prev = readPortalRoots st ∧
      readPortalRoots u.world.storage = made.step.next ∧
      (readPortalRoots st).era.toNat ≤ made.step.next.era.toNat ∧
      made.step.next.stateRoot ≠ 0#256 ∧
      verifyReceipt (st slotReceipts) step.reserveDelta p = true) ∨
    (∃ c : PortalDigestCollision, c.a = made ∧ c.b = portalStatement st step) := by
  obtain ⟨v, he, _, hs⟩ := portalRotate_evm_iff st step p gas hg
  rw [he] at hExec
  cases h : portalAccept st step p with
  | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hExec; cases hExec
  | true =>
    simp only [h, ↓reduceIte] at hExec hs
    injection hExec with hv
    subst u
    simp only [portalAccept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hvf, hd⟩, hn⟩, hEra⟩ := h
    by_cases heq : made = portalStatement st step
    · left
      subst made
      rw [hs, readPortalRoots_commitRoots]
      exact ⟨rfl, rfl, rfl, hEra, hn, hvf⟩
    · exact .inr ⟨⟨made, portalStatement st step, heq, hMade.symm.trans hd.symm⟩, rfl, rfl⟩

structure PortalChainEntry where
  step : RotateNext
  proof : PortalReceipt
  made : RotateStmt

@[expose] def runPortalChain (gas : Nat) : List PortalChainEntry → Slots → Option Slots
  | [], st => some st
  | e :: rest, st =>
    match runCancunFuel portalRotateFuel (initPortalState st e.step e.proof gas) with
    | .halted u 0 => runPortalChain gas rest u.world.storage
    | _ => none

/-- Includes the last link and the endpoint, even for chains of length one. -/
@[expose] def PortalLinks (scope vk : EvmWord) :
    PortalRoots → List PortalChainEntry → PortalRoots → Prop
  | start, [], last => start = last
  | start, e :: rest, last =>
    e.made = ⟨scope, vk, start, e.step⟩ ∧
    start.era.toNat ≤ e.step.next.era.toNat ∧ e.step.next.stateRoot ≠ 0#256 ∧
    PortalLinks scope vk e.step.next rest last

theorem portalLinks_witness :
    PortalLinks 7 9 ⟨5,21,22,23⟩ [] ⟨5,21,22,23⟩ := rfl

theorem rotate_chain_sound (gas : Nat) (hg : portalRotateGasBudget ≤ gas) :
    (entries : List PortalChainEntry) →
    (∀ e ∈ entries, e.proof.digest = portalStmtDigest e.made) →
    (st last : Slots) → runPortalChain gas entries st = some last →
    ((readPortalRoots st).era.toNat ≤ (readPortalRoots last).era.toNat ∧
      (entries ≠ [] → (readPortalRoots last).stateRoot ≠ 0#256) ∧
      PortalLinks (st slotScope) (st slotVk) (readPortalRoots st) entries (readPortalRoots last)) ∨
    (∃ pre e rest mid, ∃ c : PortalDigestCollision,
      entries = pre ++ e :: rest ∧ runPortalChain gas pre st = some mid ∧
      c.a = e.made ∧ c.b = portalStatement mid e.step)
  | [], _, st, last, h => by
    have e : st = last := Option.some.inj h
    subst last
    exact .inl ⟨Nat.le_refl _, fun hn => False.elim (hn rfl), rfl⟩
  | e :: es, hm, st, last, h => by
    rw [runPortalChain] at h
    cases he : runCancunFuel portalRotateFuel (initPortalState st e.step e.proof gas) with
    | next _ | fault _ | envCall _ _ => rw [he] at h; cases h
    | halted u code =>
      rw [he] at h
      cases code with
      | succ _ => cases h
      | zero =>
        rcases rotate_chained_sound st e.step e.proof e.made (hm e (.head _)) gas hg u he with
          ⟨hstmt, _, hroots, hEra, hnz, _⟩ | ⟨collision, ca, cb⟩
        · rcases rotate_chain_sound gas hg es (fun x hx => hm x (.tail _ hx))
            u.world.storage last h with ⟨hle, hnonzero, hlinks⟩ | collision
          · have heq : u.world.storage = commitRoots st e.step.next := by
              obtain ⟨v, hv, _, hs⟩ := portalRotate_evm_iff st e.step e.proof gas hg
              rw [he] at hv
              split at hv
              · rename_i ha
                injection hv with hue
                rw [hue, hs, ite_eq_left ha]
              · cases hv
            have hs : u.world.storage slotScope = st slotScope := by rw [heq]; rfl
            have hk : u.world.storage slotVk = st slotVk := by rw [heq]; rfl
            rw [hstmt] at hroots hEra hnz
            change readPortalRoots u.world.storage = e.step.next at hroots
            rw [hs, hk, hroots] at hlinks
            rw [hroots] at hle
            left
            refine ⟨Nat.le_trans hEra hle, ?_, hstmt, hEra, hnz, hlinks⟩
            intro _
            cases es with
            | nil =>
              change e.step.next = readPortalRoots last at hlinks
              rw [← hlinks]
              exact hnz
            | cons _ _ => exact hnonzero (by simp)
          · obtain ⟨pre, x, rest, mid, c, hlist, hr, ca, cb⟩ := collision
            right
            refine ⟨e :: pre, x, rest, mid, c, ?_, ?_, ca, cb⟩
            · rw [hlist, List.cons_append]
            · rw [runPortalChain, he]
              exact hr
        · exact .inr ⟨[], e, es, st, collision, rfl, rfl, ca, cb⟩

-- Cache the four concrete verifier evaluations separately from the
-- execution proofs. The two-step replay reuses the first acceptance.
section
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem demoFirst_accept :
    portalAccept demoStore demoNext demoFirst = true := by decide +kernel

private theorem demoSecond_accept :
    portalAccept (commitRoots demoStore demoNext.next) demoLast demoSecond = true := by
  decide +kernel

private theorem demoForeign_reject :
    portalAccept (commitRoots demoStore ⟨5,11,12,13⟩) demoNext demoFirst = false := by
  decide +kernel

private theorem demoChanged_path :
    receiptPath (demoStore slotReceipts) { demoFirst with c1 := 13, c2 := 8 } = true := by
  decide +kernel

private theorem demoChanged_reject :
    verifyReceipt (demoStore slotReceipts) demoNext.reserveDelta
      { demoFirst with c1 := 13, c2 := 8 } = false := by decide +kernel

end

theorem portalRotate_forgery_test :
    let bad := { demoFirst with c1 := 13, c2 := 8 }
    bad.digest = portalStmtDigest (portalStatement demoStore demoNext) ∧
    receiptPath (demoStore slotReceipts) bad = true ∧ receiptSum bad = demoNext.reserveDelta ∧
    (∃ u, runCancunFuel portalRotateFuel
      (initPortalState demoStore demoNext bad portalRotateGasBudget) = .halted u 1 ∧
      u.world.reverted = true ∧ u.world.storage = demoStore) := by
  let bad := { demoFirst with c1 := 13, c2 := 8 }
  have path : receiptPath (demoStore slotReceipts) bad = true := demoChanged_path
  have dig : bad.digest = portalStmtDigest (portalStatement demoStore demoNext) :=
    congrArg portalStmtDigest (show (⟨7,9,demoPrev,demoNext⟩ : RotateStmt) =
      portalStatement demoStore demoNext from rfl)
  exact ⟨dig, path, rfl, portalRotate_forged_proof_reverts_and_preserves_storage
    demoStore demoNext bad portalRotateGasBudget (Nat.le_refl _) demoChanged_reject⟩

private theorem accepted_rotation (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (h : portalAccept st step p = true) :
    ∃ u, runCancunFuel portalRotateFuel (initPortalState st step p portalRotateGasBudget) =
      .halted u 0 ∧ u.world.storage = commitRoots st step.next := by
  obtain ⟨u, he, _, hs⟩ := portalRotate_evm_iff st step p _ (Nat.le_refl _)
  simp only [h, ↓reduceIte] at he hs
  exact ⟨u, he, hs⟩

private theorem rejected_rotation (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (h : portalAccept st step p = false) :
    ∃ u, runCancunFuel portalRotateFuel (initPortalState st step p portalRotateGasBudget) =
      .halted u 1 ∧ u.world.storage = st := by
  obtain ⟨u, he, _, hs⟩ := portalRotate_evm_iff st step p _ (Nat.le_refl _)
  simp only [h, Bool.false_eq_true, ↓reduceIte] at he hs
  exact ⟨u, he, hs⟩

private theorem accepted_roots (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (h : portalAccept st step p = true) :
    ∃ u, runCancunFuel portalRotateFuel (initPortalState st step p portalRotateGasBudget) =
      .halted u 0 ∧ readPortalRoots u.world.storage = step.next := by
  obtain ⟨u, he, hs⟩ := accepted_rotation st step p h
  exact ⟨u, he, by rw [hs, readPortalRoots_commitRoots]⟩

theorem portalRotate_rejects_foreign_prev :
    let foreign := commitRoots demoStore ⟨5,11,12,13⟩
    (∃ u, runCancunFuel portalRotateFuel (initPortalState foreign demoNext demoFirst
      portalRotateGasBudget) = .halted u 1 ∧ u.world.storage = foreign) ∧
    (∃ u, runCancunFuel portalRotateFuel (initPortalState demoStore demoNext demoFirst
      portalRotateGasBudget) = .halted u 0 ∧ readPortalRoots u.world.storage = demoNext.next) :=
  ⟨rejected_rotation _ _ _ demoForeign_reject, accepted_roots _ _ _ demoFirst_accept⟩

private theorem accepted_cons (e : PortalChainEntry) (es : List PortalChainEntry)
    (st : Slots) (h : portalAccept st e.step e.proof = true) :
    runPortalChain portalRotateGasBudget (e :: es) st =
      runPortalChain portalRotateGasBudget es (commitRoots st e.step.next) := by
  obtain ⟨u, he, hs⟩ := accepted_rotation _ _ _ h
  rw [runPortalChain, he]
  exact congrArg (runPortalChain portalRotateGasBudget es) hs

theorem portal_two_rotations :
    let e₁ : PortalChainEntry := ⟨demoNext, demoFirst, ⟨7,9,demoPrev,demoNext⟩⟩
    let e₂ : PortalChainEntry := ⟨demoLast, demoSecond, ⟨7,9,demoNext.next,demoLast⟩⟩
    runPortalChain portalRotateGasBudget [e₁,e₂] demoStore =
      some (commitRoots (commitRoots demoStore demoNext.next) demoLast.next) ∧
    PortalLinks 7 9 demoPrev [e₁,e₂] demoLast.next := by
  intro e₁ e₂
  constructor
  · exact (accepted_cons e₁ [e₂] demoStore demoFirst_accept).trans
      (accepted_cons e₂ [] (commitRoots demoStore demoNext.next) demoSecond_accept)
  · exact ⟨rfl, by decide, by decide, rfl, by decide, by decide, rfl⟩



end Aurora.Mounts.JauneEvmMount
