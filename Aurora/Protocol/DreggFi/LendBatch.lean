module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.LocalLend

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

open Aurora.Proof.PresSquares

/-!
The live table contains only public vault digests. A packet spends exactly
one of those entries. The verifier for a packet is selected by the protocol,
as are the current pool, slot, risk frame and domain. The packet sender
does not choose these inputs. Logical opening witnesses occur only inside
the proof of the receiver theorem.
-/

abbrev VaultIndex := UInt64 → Option Hash256

structure LendBatch (κ n d : Nat) where
  packets : List (LendPacket κ d)
  aggregateMask : Fin n → NegacyclicElem d

variable {κ m S n d : Nat}

@[expose] def installPackets (roots : VaultIndex) (xs : List (LendPacket κ d)) : VaultIndex :=
  fun id => match xs.find? (fun x => decide (x.id = id)) with
  | some x => some x.successor
  | none => roots id

@[expose] def freshPackets (roots : VaultIndex) (xs : List (LendPacket κ d)) : Bool :=
  decide ((xs.map LendPacket.id).Nodup) &&
  xs.all (fun x => decide (roots x.id = some x.previous ∧ x.previous ≠ x.successor))

theorem installPackets_exact (roots : VaultIndex) (xs : List (LendPacket κ d))
    (fresh : freshPackets roots xs = true) :
    ∀ x ∈ xs, roots x.id = some x.previous ∧
      installPackets roots xs x.id = some x.successor ∧
      installPackets roots xs x.id ≠ some x.previous := by
  induction xs with
  | nil => intro x h; cases h
  | cons y ys ih =>
    rw [freshPackets, Bool.and_eq_true, decide_eq_true_eq, List.map_cons,
      List.nodup_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at fresh
    obtain ⟨⟨sep,nd⟩,⟨old,diff⟩,rest⟩ := fresh
    intro x mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      have new : installPackets roots (y :: ys) y.id = some y.successor := by
        rw [installPackets, List.find?_cons, decide_eq_true rfl]
      exact ⟨old,new,fun h => diff (Option.some.inj (h.symm.trans new))⟩
    · have ne : y.id ≠ x.id := fun e => sep (List.mem_map.mpr ⟨x,tail,e.symm⟩)
      have skip : installPackets roots (y :: ys) x.id = installPackets roots ys x.id := by
        rw [installPackets, List.find?_cons, decide_eq_false ne]
        rfl
      rw [skip]
      exact ih (Bool.and_eq_true_iff.mpr ⟨decide_eq_true nd,rest⟩) x tail

/-- The executable receiver never requests a portfolio, a mask per party,
or a vector of private witnesses. It drops all ephemeral material on success. -/
@[expose] def settleLendBatch (A : ModuleSisMatrix κ (lendWidth m+n) d)
    (B : Nat) (roots : VaultIndex) (e : LendEpoch m S)
    (verify : LendPacket κ d → Bool) (batch : LendBatch κ n d) :
    Option (SharePoolHeader m × VaultIndex) :=
  if freshPackets roots batch.packets && batch.packets.all verify && e.cone.valid &&
      decide (e.slot < e.expiry ∧ ∀ a, frozenTerms (e.before a) (e.after a) = true) &&
      checkBdlopAggregate A B (batch.packets.map LendPacket.commitment) (headerDelta e)
        batch.aggregateMask then
    some (e.after, installPackets roots batch.packets)
  else none

section Soundness

variable (H : Compress) (auth : RecoverSigners) (A : ModuleSisMatrix κ (lendWidth m+n) d)
    (B : Nat) (e : LendEpoch m S)

/-- A receipt for one statement, including the relation between its public
commitment and the changes actually made to that specific private opening. -/
theorem localLend_opening {x : LendPacket κ d}
    (ok : (localLendPresentation H auth A B e).Meaning x) :
    ∃ (w : LocalLendTransition m n d) (v : LendVault m),
      localResult H e w = some v ∧ x = localPacket H A w v ∧
      localAuthorized H auth e x w = true ∧
      shortLeg B (vaultDelta w.old v, w.mask) = true ∧
      costedLeg e.before (vaultDelta w.old v, w.mask) = true := by
  obtain ⟨w,h⟩ := ok
  unfold checkLocalLendTransition at h
  split at h
  · cases h
  · next v hv =>
    simp only [Bool.and_eq_true] at h
    exact ⟨w,v,hv,samePacket_eq h.1.1.1,h.2,h.1.1.2,h.1.2⟩

/-- Finite induction performs the logical extraction without a choice
principle. No extracted account is stored in the accumulator. -/
private theorem collect_legs (xs : List (LendPacket κ d))
    (proofs : ∀ x ∈ xs, (localLendPresentation H auth A B e).Meaning x) :
    ∃ ls : List (BdlopLeg (lendWidth m) n d),
      xs.map LendPacket.commitment = ls.map (commitLeg A) ∧
      (∀ l ∈ ls, shortLeg B l = true ∧ costedLeg e.before l = true) ∧
      (∀ l ∈ ls, ∃ (w : LocalLendTransition m n d) (v : LendVault m),
        localResult H e w = some v ∧ localPacket H A w v ∈ xs ∧
        l = (vaultDelta w.old v, w.mask)) := by
  induction xs with
  | nil => exact ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨w,v,res,hx,_,short,cost⟩ :=
      localLend_opening H auth A B e (proofs x List.mem_cons_self)
    obtain ⟨ls,he,bounds,actual⟩ := ih fun y hy => proofs y (List.mem_cons_of_mem x hy)
    subst x
    refine ⟨(vaultDelta w.old v,w.mask) :: ls,?_,?_,?_⟩
    · rw [List.map_cons, List.map_cons, he]; rfl
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact ⟨short,cost⟩
      · exact bounds l h
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact ⟨w,v,res,List.mem_cons_self,rfl⟩
      · obtain ⟨w',v',p,q,r⟩ := actual l h
        exact ⟨w',v',p,List.mem_cons_of_mem _ q,r⟩

private theorem budget_per_asset (ls : List (BdlopLeg (lendWidth m) n d))
    (initial : ∀ a, (e.before a).solvent)
    (terms : ∀ a, frozenTerms (e.before a) (e.after a) = true)
    (priced : ∀ l ∈ ls, costedLeg e.before l = true)
    (eq : ∀ i, netFlow ls i = headerDelta e i) (a : Fin m) : (e.after a).solvent := by
  apply batchBudget_solvent (e.before a) _ ls
    ((a.castAdd m).castAdd (m+m)) ((a.natAdd m).castAdd (m+m))
    ((a.castAdd m).natAdd (m+m)) ((a.natAdd m).natAdd (m+m)) (initial a) (terms a)
    (fun l hl => of_decide_eq_true (priced l hl) a)
  all_goals rw [eq]; simp only [headerDelta, lendColumns, Fin.addCases_left, Fin.addCases_right]

/-- Solvency follows from local rounded budgets at frozen terms and the
binding of the aggregate opening. There is no post-state solvency test.
The disjunction names the exact short witness, including any mask discrepancy. -/
theorem localLend_fold_solvent (roots : VaultIndex) (verify : LendPacket κ d → Bool)
    (batch : LendBatch κ n d) {pool : SharePoolHeader m} {next : VaultIndex}
    (initial : ∀ a, (e.before a).solvent)
    (sound : ∀ x ∈ batch.packets, verify x = true →
      (localLendPresentation H auth A B e).Meaning x)
    (ok : settleLendBatch A B roots e verify batch = some (pool,next)) :
    pool = e.after ∧
    (∀ x ∈ batch.packets, roots x.id = some x.previous ∧ next x.id = some x.successor ∧
      next x.id ≠ some x.previous) ∧
    ∃ ls : List (BdlopLeg (lendWidth m) n d),
      batch.packets.map LendPacket.commitment = ls.map (commitLeg A) ∧
      (∀ l ∈ ls, ∃ (w : LocalLendTransition m n d) (v : LendVault m),
        localResult H e w = some v ∧ localPacket H A w v ∈ batch.packets ∧
        l = (vaultDelta w.old v, w.mask)) ∧
      (((∀ i, netFlow ls i = headerDelta e i) ∧ sumBlind ls = batch.aggregateMask ∧
        ∀ a, (pool a).solvent) ∨
       (let diff := vecSub (bdlopOpening (netFlow ls) (sumBlind ls))
          (bdlopOpening (headerDelta e) batch.aggregateMask)
        IsModuleSisKernelSol qBdlop A (2 * (ls.length * flowCap)) diff ∧
          2 * vecInfNorm diff < qBdlop)) := by
  unfold settleLendBatch at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨fresh,all⟩,_⟩,_,terms⟩,balance⟩ := h
    obtain ⟨ls,he,bounds,actual⟩ := collect_legs H auth A B e batch.packets
      fun x hx => sound x hx (List.all_eq_true.mp all x hx)
    refine ⟨rfl,installPackets_exact roots batch.packets fresh,ls,he,actual,?_⟩
    rw [he] at balance
    rcases publicBalance_binding A B ls _ _ (fun l hl => (bounds l hl).1) balance with eq | h
    · exact .inl ⟨eq.1,eq.2,budget_per_asset e ls initial terms
        (fun l hl => (bounds l hl).2) eq.1⟩
    · exact .inr h
  · cases ok

end Soundness

end Aurora.Protocol.DreggFiSpine

end
