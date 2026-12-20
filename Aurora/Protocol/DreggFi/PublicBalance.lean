module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-!
The prover of a single update knows its own opening. The common receiver
gets only centered commitments and a proposed aggregate opening. A wrong
aggregate blind must be covered by the binding argument too. In particular
there is no premise identifying the supplied polynomial with the sum.
-/

variable {κ w n d : Nat}

/-- The same receiver checks retail four-column packets and zero-delta swaps. -/
abbrev publicBalance (A : ModuleSisMatrix κ (w+n) d) (B : Nat)
    (cs : List (CommittedBdlopLeg κ d)) (delta : Fin w → Int)
    (mask : Fin n → NegacyclicElem d) :=
  checkBdlopAggregate A B cs delta mask

private theorem coord_bound {x : Fin n → NegacyclicElem d} {b : Nat}
    (h : vecInfNorm x ≤ b) (j : Fin n) (t : Fin d) : (x j t).natAbs ≤ b := by
  rw [vecInfNorm, finMaxNat_le_iff] at h
  have hj := h j
  rw [Aurora.Proof.LatticeBackends.infNorm, finMaxNat_le_iff] at hj
  exact hj t

private theorem blind_bound (B : Nat) (ls : List (BdlopLeg w n d))
    (h : ∀ l ∈ ls, shortLeg B l = true) (j : Fin n) (t : Fin d) :
    (sumBlind ls j t).natAbs ≤ ls.length * B := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le (l.2 j t) (sumBlind ls j t))
      (Nat.add_le_add (coord_bound (of_decide_eq_true (h l List.mem_cons_self)).1 j t)
        (ih fun a ha => h a (List.mem_cons_of_mem l ha)))

private theorem open_bound (v : Fin w → Int) (r : Fin n → NegacyclicElem d) (b : Nat)
    (hv : ∀ a, (v a).natAbs ≤ b) (hr : ∀ j t, (r j t).natAbs ≤ b)
    (j : Fin (w+n)) (t : Fin d) : (bdlopOpening v r j t).natAbs ≤ b := by
  induction j using Fin.addCases with
  | left a =>
    rw [bdlop_open_left]
    split
    · exact hv a
    · exact Nat.zero_le _
  | right a => rw [bdlop_open_right]; exact hr a t

/-- Exact agreement over the integers, including the aggregate mask, or
a short nonzero-mod-q difference of the two openings. The factor two is
for two independently bounded openings. There is no challenge multiplier. -/
theorem publicBalance_binding (A : ModuleSisMatrix κ (w+n) d) (B : Nat)
    (ls : List (BdlopLeg w n d)) (delta : Fin w → Int) (mask : Fin n → NegacyclicElem d)
    (short : ∀ l ∈ ls, shortLeg B l = true)
    (ok : publicBalance A B (ls.map (commitLeg A)) delta mask = true) :
    ((∀ a, netFlow ls a = delta a) ∧ sumBlind ls = mask) ∨
    (let diff := vecSub (bdlopOpening (netFlow ls) (sumBlind ls)) (bdlopOpening delta mask)
     IsModuleSisKernelSol qBdlop A (2 * (ls.length * flowCap)) diff ∧
       2 * vecInfNorm diff < qBdlop) := by
  obtain ⟨params, checked⟩ := Bool.and_eq_true_iff.mp ok
  rw [List.length_map] at params
  obtain ⟨rank, _, degree, _, b, _, count⟩ := of_decide_eq_true params
  have dim : 0 < d := Nat.lt_of_lt_of_le (by decide) degree
  rw [aggregateEquation, decide_eq_true_eq, List.length_map] at checked
  obtain ⟨mr, dv, eq⟩ := checked
  let diff := vecSub (bdlopOpening (netFlow ls) (sumBlind ls)) (bdlopOpening delta mask)
  if nz : (List.finRange (w+n)).any (fun j =>
      (List.finRange d).any (fun t => decide (diff j t ≠ 0))) = true then
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at nz
    right
    have lim := Nat.mul_le_mul_left ls.length b
    have h₁ := open_bound (netFlow ls) (sumBlind ls) (ls.length * flowCap)
      (bdlop_batch_bound ls fun l hl => (of_decide_eq_true (short l hl)).2)
      (fun j t => Nat.le_trans (blind_bound B ls short j t) lim)
    have h₂ := open_bound delta mask _ dv (coord_bound (Nat.le_trans mr lim))
    have norm : vecInfNorm diff ≤ 2 * (ls.length * flowCap) := by
      rw [vecInfNorm, finMaxNat_le_iff, Nat.two_mul]
      intro j
      rw [Aurora.Proof.LatticeBackends.infNorm, finMaxNat_le_iff]
      intro t
      unfold diff vecSub negacyclicSub
      rw [Int.sub_eq_add_neg]
      refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h₁ j t) ?_)
      rw [Int.natAbs_neg]
      exact h₂ j t
    have small : 2 * vecInfNorm diff < qBdlop :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans norm
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ count))))
          (by decide : 2 * (2 * (batchCap * flowCap)) < qBdlop)
    refine ⟨⟨rank, norm, ?_, ?_⟩, small⟩
    · obtain ⟨j,t,h⟩ := nz
      refine ⟨j,t,fun dvd => ?_⟩
      have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr dvd)
      exact Nat.not_le_of_gt small (Nat.le_trans lo (Nat.le_trans
        (coord_bound (Nat.le_refl (vecInfNorm diff)) j t)
        (Nat.le_mul_of_pos_left _ (by decide))))
    · intro i t
      have row := List.all_eq_true.mp eq i (List.mem_finRange i)
      have he := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp row t (List.mem_finRange t))).2
      rw [List.map_map] at he
      rw [rawSis_vecSub]
      have h := Int.dvd_add (bdlop_linear_batch A ls i t)
        (dvd_sub_of_centerMod_eq (x := sumLegCommit A ls i t)
          (y := rawSis A (bdlopOpening delta mask) i t) he)
      rw [← Int.add_sub_assoc, Int.sub_add_cancel] at h
      exact h
  else
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at nz
    have same (j : Fin (w+n)) (t : Fin d) :
        bdlopOpening (netFlow ls) (sumBlind ls) j t = bdlopOpening delta mask j t :=
      Int.eq_of_sub_eq_zero (Decidable.byContradiction fun h => nz ⟨j,t,h⟩)
    left
    constructor
    · intro a
      have h := same (a.castAdd n) ⟨0,dim⟩
      simp only [bdlop_open_left, ↓reduceIte] at h
      exact h
    · apply funext
      intro j
      apply funext
      intro t
      have h := same (j.natAdd w) t
      rw [bdlop_open_right, bdlop_open_right] at h
      exact h

theorem publicBalance_witness :
    let A : ModuleSisMatrix 2 (2+1) 1 :=
      ⟨fun i j _ => if j.val = 2 then 2 else if i.val = j.val then 1 else 0⟩
    let l : BdlopLeg 2 1 1 := (fun a => if a.val = 0 then 5 else -3, fun _ _ => 1)
    let r : BdlopLeg 2 1 1 := (fun _ => 2, fun _ _ => 2)
    let cs := [l,r].map (commitLeg A)
    [l,r].all (shortLeg 2) = true ∧
    publicBalance A 2 cs (netFlow [l,r]) (fun _ _ => 3) = false ∧
    aggregateEquation A 2 cs (netFlow [l,r]) (fun _ _ => 3) = true ∧
    aggregateEquation A 2 cs (netFlow [l,r]) (fun _ _ => 2) = false ∧
    aggregateEquation A 2 cs (fun _ => 0) (fun _ _ => 3) = false := by decide

/-- Both CRT limbs individually accommodate the complete signed batch,
including a difference of two aggregate openings. The budget is an
arithmetic guarantee only. It does not assign a security level to a matrix. -/
theorem checkBdlopAggregate.bounds (A : ModuleSisMatrix κ (w+n) d) (B : Nat)
    (cs : List (CommittedBdlopLeg κ d)) (delta : Fin w → Int)
    (mask : Fin n → NegacyclicElem d) (ok : checkBdlopAggregate A B cs delta mask = true) :
    ModuleRankSafe κ ∧ 2 ≤ n ∧ 256 ≤ d ∧ 0 < cs.length ∧ cs.length ≤ batchCap ∧
    0 < B ∧ B ≤ maskCap ∧
    (∀ a, 2 * (delta a).natAbs < min p61First p61Second) ∧
    2 * vecInfNorm mask < min p61First p61Second ∧
    2 * cs.length * max flowCap B ≤ 2^60 ∧
    ∀ c ∈ cs, ∀ i t, 2 * (c i t).natAbs < qBdlop := by
  obtain ⟨params, agg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rank,masks,degree,bpos,bmax,pos,count⟩ := of_decide_eq_true params
  obtain ⟨mr,dv,cells⟩ := of_decide_eq_true agg
  have room : 2 * (cs.length * flowCap) < min p61First p61Second :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right flowCap count))
      (by decide : 2 * (batchCap * flowCap) < min p61First p61Second)
  refine ⟨rank,masks,degree,pos,count,bpos,bmax,
    fun a => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (dv a)) room,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans mr
      (Nat.mul_le_mul_left cs.length bmax))) room, ?_, ?_⟩
  · rw [Nat.max_eq_left (show B ≤ flowCap from bmax)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 count))
      (by decide : 2 * batchCap * flowCap ≤ 2^60)
  · intro c hc i t
    have row := List.all_eq_true.mp cells i (List.mem_finRange i)
    have cell := List.all_eq_true.mp row t (List.mem_finRange t)
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cell).1 c hc)

theorem checkBdlopBatch.no_wrap (A : ModuleSisMatrix κ (w+n) d) (B : Nat)
    (legs : List (BdlopLeg w n d)) (ok : checkBdlopBatch A B legs = true) :
    (∀ l ∈ legs, ∀ a, (l.1 a).natAbs ≤ flowCap) ∧
    ∀ a, 2 * (netFlow legs a).natAbs < min p61First p61Second := by
  have h := checkBdlopAggregate.bounds A B _ _ _ (Bool.and_eq_true_iff.mp ok).2
  have bound := h.2.2.2.2.1
  rw [List.length_map] at bound
  have short := fun l hl => (of_decide_eq_true (checkBdlopBatch.short A B legs ok l hl)).2
  exact ⟨short, fun a => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_trans (bdlop_batch_bound legs short a) (Nat.mul_le_mul_right _ bound)))
      (by decide : 2 * (batchCap * flowCap) < min p61First p61Second)⟩

theorem bdlop_profile_boundaries :
    bdlopParameters 2 2 256 maskCap batchCap = true ∧
    bdlopParameters 1 2 256 1 1 = false ∧ bdlopParameters 2 1 256 1 1 = false ∧
    bdlopParameters 2 2 255 1 1 = false ∧ bdlopParameters 2 2 256 (maskCap+1) 1 = false ∧
    bdlopParameters 2 2 256 1 (batchCap+1) = false ∧
    shortLeg 1 ((fun _ => flowCap, fun _ _ => 1) : BdlopLeg 1 2 1) = true ∧
    shortLeg 1 ((fun _ => (flowCap : Int)+1, fun _ _ => 1) : BdlopLeg 1 2 1) = false ∧
    shortLeg 1 ((fun _ => (p61Second : Int), fun _ _ => 1) : BdlopLeg 1 2 1) = false := by decide


/-- A nonempty, production-dimension receiver instance, uniform in the
pinned matrix. A closed transfer with nonzero signed legs is exercised by
the native regression suite. -/
theorem checkBdlopAggregate.zero_packet (A : ModuleSisMatrix 2 (2+2) 256) :
    checkBdlopAggregate (m := 2) (n := 2) A 1 [fun _ _ => 0]
      (fun _ => 0) (fun _ _ => 0) = true := by
  let mask : Fin 2 → NegacyclicElem 256 := fun _ _ => 0
  let z := bdlopOpening (fun _ : Fin 2 => 0) mask
  have zero (j : Fin (2+2)) (t : Fin 256) : z j t = 0 := by
    induction j using Fin.addCases with
    | left a => simp only [z, bdlop_open_left, ite_self]
    | right a => simp only [z, bdlop_open_right]; rfl
  have sub : vecSub z z = z := by
    funext j t
    exact (Int.sub_self (z j t)).trans (zero j t).symm
  let cs : List (CommittedBdlopLeg 2 256) := [fun _ _ => 0]
  change checkBdlopAggregate A 1 cs (fun _ : Fin 2 => 0) mask = true
  refine Bool.and_eq_true_iff.mpr ⟨by decide, ?_⟩
  rw [aggregateEquation, decide_eq_true_eq]
  refine ⟨?_, fun _ => Nat.zero_le _, List.all_eq_true.mpr fun i _ =>
    List.all_eq_true.mpr fun t _ => Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  · rw [vecInfNorm, finMaxNat_le_iff]
    intro j
    rw [Aurora.Proof.LatticeBackends.infNorm, finMaxNat_le_iff]
    exact fun _ => Nat.zero_le _
  · have hz := rawSis_vecSub A z z i t
    rw [sub, Int.sub_self] at hz
    rw [decide_eq_true_eq]
    change centerMod qBdlop 0 = centerMod qBdlop (rawSis A z i t)
    rw [hz]

/-- The same receiver accepts a zero commitment and rejects a noncanonical
encoding of that commitment, independently of matrix contents. -/
theorem checkBdlopAggregate.wire_regression (A : ModuleSisMatrix 2 (2+2) 256) :
    checkBdlopAggregate (m := 2) (n := 2) A 1 [fun _ _ => 0]
      (fun _ => 0) (fun _ _ => 0) = true ∧
    (∀ c ∈ ([fun _ _ => 0] : List (CommittedBdlopLeg 2 256)),
      ∀ i t, 2 * (c i t).natAbs < qBdlop) ∧
    checkBdlopAggregate (m := 2) (n := 2) A 1 [fun _ _ => (qBdlop : Int)]
      (fun _ => 0) (fun _ _ => 0) = false := by
  refine ⟨checkBdlopAggregate.zero_packet A,
    (checkBdlopAggregate.bounds A 1 _ _ _ (checkBdlopAggregate.zero_packet A)).2.2.2.2.2.2.2.2.2.2,
    Bool.eq_false_iff.mpr fun bad => ?_⟩
  have room := (checkBdlopAggregate.bounds A 1 _ _ _ bad).2.2.2.2.2.2.2.2.2.2
  exact (by decide : ¬ 2 * (qBdlop : Int).natAbs < qBdlop) (room _ List.mem_cons_self 0 0)

end Aurora.Protocol.DreggFiSpine

end
