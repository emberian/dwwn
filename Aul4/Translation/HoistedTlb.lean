module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Translation.RadixWalk
public import Aurora.Prelude.Overlay
public import Std.Data.TreeSet.Lemmas

public section
namespace Aul4

/-! ### 3.2 Region Memory Operations, Hoisted Per-Region TLB Table, & `hoisted_twostage_tlb_sound` -/

/-- Intra-region memory and TLB-barrier operations. Each address selects one
word in PhysMem. Byte overlap and accesses spanning pages require separate
checks in the ISA client before applying this region model. -/
inductive RegionOp where
  | load       (vaddr : Nat)
  | store      (vaddr : Nat) (val : UInt64)
  | aluStep    (tag : Nat)
  | sfenceVma
  | hfenceVvma
  | hfenceGvma
  deriving DecidableEq, Repr

namespace RegionOp

/-- True iff the operation is a TLB shootdown / address-space fence barrier. -/
@[expose] def isFence : RegionOp → Bool
  | .sfenceVma | .hfenceVvma | .hfenceGvma => true
  | .load _ | .store _ _ | .aluStep _ => false

end RegionOp

/-- Predicate certifying a lifted basic-block / loop region contains zero `sfence`/`hfence` barriers. -/
@[expose] def NoFenceIn (ops : List RegionOp) : Prop :=
  ∀ op, op ∈ ops → op.isFence = false

/-- Fill data permissions, then check the actual access at each use. Arm S2AP
permits write-only data leaves. Guest table reads always require read access. -/
@[expose] def RadixWalkSpec.dataPolicy (s : RadixWalkSpec) : RadixWalkSpec :=
  { s with access := .load, mixedFill := s.format == .armS1 }

/-- Full per-instruction 2-stage hardware page-walk executor (performing up to 15 PTE reads on
every `.load` and `.store`), returning `some (finalMem, loadedWordsRev)` or `none` on fault/fence. -/
@[expose] def execFullTwoStageWalk (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    match op with
    | .aluStep _ => execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match walkTwoStage vsSpec.dataPolicy gSpec vsRoot gRoot mem vaddr with
      | none => none
      | some (paddr, pt) =>
        if pt.permR then
          execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem (mem paddr :: loads) rest
        else
          none
    | .store vaddr val =>
      match walkTwoStage vsSpec.dataPolicy gSpec vsRoot gRoot mem vaddr with
      | none => none
      | some (paddr, pt) =>
        if pt.permW then
          execFullTwoStageWalk vsSpec gSpec vsRoot gRoot (writeMem mem paddr val) loads rest
        else
          none

/-- Hoisted per-region page-translation lookup table mapping `vpn ↦ Option PageTranslation`. -/
abbrev TlbLut := List (Nat × Option PageTranslation)

/-- Query `vpn` in a hoisted region TLB table (`0` memory-port reads into page tables!). -/
@[expose] def lookupTlbLut (vpn : Nat) : TlbLut → Option (Option PageTranslation)
  | [] => none
  | (k, entry) :: rest =>
    if vpn = k then some entry else lookupTlbLut vpn rest

/-- Insert `vpn` into `acc` if not already present (deduplicating touched virtual pages). -/
@[expose] def insertUniqueVpn (vpn : Nat) : List Nat → List Nat
  | [] => [vpn]
  | x :: xs => if vpn = x then x :: xs else x :: insertUniqueVpn vpn xs

private theorem mem_insertUniqueVpn_self (vpn : Nat) :
    (xs : List Nat) → vpn ∈ insertUniqueVpn vpn xs
  | [] => .head _
  | x :: xs => by
    unfold insertUniqueVpn
    if h : vpn = x then
      subst h
      simp only [↓reduceIte]
      exact .head _
    else
      simp only [h, ↓reduceIte]
      exact .tail _ (mem_insertUniqueVpn_self vpn xs)

private theorem mem_insertUniqueVpn_of_mem (vpn y : Nat) :
    (xs : List Nat) → y ∈ xs → y ∈ insertUniqueVpn vpn xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold insertUniqueVpn
    if heq : vpn = x then
      simp only [heq, ↓reduceIte]
      exact h
    else
      simp only [heq, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hyx => subst hyx; exact .head _
      | inr htl => exact .tail _ (mem_insertUniqueVpn_of_mem vpn y xs htl)

/-- Collect the deduplicated list of distinct virtual page numbers `vpn = vaddr / 2^pageOff`
touched by loads and stores in `ops`. -/
@[expose] def touchedVpns (pageOff : Nat) : List RegionOp → List Nat
  | [] => []
  | op :: rest =>
    let tailVpns := touchedVpns pageOff rest
    match op with
    | .load vaddr    => insertUniqueVpn (vaddr / (2 ^ pageOff)) tailVpns
    | .store vaddr _ => insertUniqueVpn (vaddr / (2 ^ pageOff)) tailVpns
    | .aluStep _ | .sfenceVma | .hfenceVvma | .hfenceGvma => tailVpns

private theorem insertUniqueVpn_eq (vpn : Nat) (xs : List Nat) :
    insertUniqueVpn vpn xs = if vpn ∈ xs then xs else xs ++ [vpn] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [insertUniqueVpn, ih]
    by_cases h : vpn = x
    · rw [ite_eq_left h, ite_eq_left (h ▸ List.mem_cons_self)]
    · rw [ite_eq_right h]
      by_cases hm : vpn ∈ xs
      · rw [ite_eq_left hm, ite_eq_left (List.mem_cons_of_mem _ hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h' => (List.mem_cons.mp h').elim h hm)]
        rfl

/-- The page of a load or store. -/
private def RegionOp.vpn? (pageSize : Nat) : RegionOp → Option Nat
  | .load vaddr | .store vaddr _ => some (vaddr / pageSize)
  | .aluStep _ | .sfenceVma | .hfenceVvma | .hfenceGvma => none

private def touchStep (pageSize : Nat) (op : RegionOp) (s : Std.TreeSet Nat × List Nat) :
    Std.TreeSet Nat × List Nat :=
  match op.vpn? pageSize with
  | some vpn => if s.1.contains vpn then s else (s.1.insert vpn, vpn :: s.2)
  | none => s

/-- Collect pages from the end of the region, with an ordered set for the
membership test. A new page is appended to the reference list, so the
accumulator holds that list backwards. -/
def touchedVpnsFast (pageOff : Nat) (ops : List RegionOp) : List Nat :=
  (ops.foldr (touchStep (2 ^ pageOff)) (∅, [])).2.reverse

@[csimp] theorem touchedVpns_csimp : @touchedVpns = @touchedVpnsFast := by
  funext pageOff ops
  suffices h : let s := ops.foldr (touchStep (2 ^ pageOff)) (∅, [])
      touchedVpns pageOff ops = s.2.reverse ∧ ∀ v, s.1.contains v = true ↔ v ∈ s.2 from h.1
  induction ops with
  | nil =>
    refine ⟨rfl, fun v => ?_⟩
    simp only [List.foldr_nil, Std.TreeSet.contains_emptyc, Bool.false_eq_true, List.not_mem_nil]
  | cons op ops ih =>
    obtain ⟨he, hm⟩ := ih
    have touch (vpn : Nat) (hv : op.vpn? (2 ^ pageOff) = some vpn)
        (hr : touchedVpns pageOff (op :: ops) = insertUniqueVpn vpn (touchedVpns pageOff ops)) :
        let s := (op :: ops).foldr (touchStep (2 ^ pageOff)) (∅, [])
        touchedVpns pageOff (op :: ops) = s.2.reverse ∧ ∀ v, s.1.contains v = true ↔ v ∈ s.2 := by
      dsimp only
      rw [hr, insertUniqueVpn_eq, he, List.foldr_cons, touchStep, hv]
      dsimp only
      by_cases hin : vpn ∈ (ops.foldr (touchStep (2 ^ pageOff)) (∅, [])).2
      · rw [ite_eq_left (List.mem_reverse.mpr hin), ite_eq_left ((hm vpn).mpr hin)]
        exact ⟨rfl, hm⟩
      · rw [ite_eq_right (fun h => hin (List.mem_reverse.mp h)),
          ite_eq_right (fun h => hin ((hm vpn).mp h))]
        refine ⟨List.reverse_cons.symm, fun v => ?_⟩
        dsimp only
        rw [Std.TreeSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
          Std.LawfulEqOrd.compare_eq_iff_eq, List.mem_cons, hm, eq_comm]
    cases op with
    | load vaddr => exact touch _ rfl rfl
    | store vaddr val => exact touch _ rfl rfl
    | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ⟨he, hm⟩

/-- Populate the hoisted per-region TLB lookup table by walking each distinct touched virtual page
**at most once** at region entry (`mem₀`). -/
@[expose] def buildHoistedTlbLut (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (ops : List RegionOp) : TlbLut :=
  (touchedVpns vsSpec.pageOffsetBits ops).map fun vpn =>
    (vpn, (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1)

/-- Execute region `ops` solely against the precomputed `tlbLut` (`0` per-access page-table walks!). -/
@[expose] def execHoistedTlb (vsSpec : RadixWalkSpec) (tlbLut : TlbLut) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    let pageSize := 2 ^ vsSpec.pageOffsetBits
    match op with
    | .aluStep _ => execHoistedTlb vsSpec tlbLut mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match lookupTlbLut (vaddr / pageSize) tlbLut with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permR then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlb vsSpec tlbLut mem (mem paddr :: loads) rest
          else
            none
    | .store vaddr val =>
      match lookupTlbLut (vaddr / pageSize) tlbLut with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permW then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlb vsSpec tlbLut (writeMem mem paddr val) loads rest
          else
            none

/-- Index the table once. A right fold leaves the first entry of a repeated page. -/
private def indexTlbLut (tlbLut : TlbLut) : Std.TreeMap Nat (Option PageTranslation) :=
  tlbLut.foldr (fun e m => m.insert e.1 e.2) ∅

private theorem indexTlbLut_get (vpn : Nat) (tlbLut : TlbLut) :
    (indexTlbLut tlbLut)[vpn]? = lookupTlbLut vpn tlbLut := by
  induction tlbLut with
  | nil => exact Std.TreeMap.getElem?_emptyc
  | cons e rest ih =>
    rw [indexTlbLut, List.foldr_cons, Std.TreeMap.getElem?_insert, lookupTlbLut]
    by_cases h : vpn = e.1
    · rw [ite_eq_left (Std.LawfulEqOrd.compare_eq_iff_eq.mpr h.symm), ite_eq_left h]
    · rw [ite_eq_right (fun c => h (Std.LawfulEqOrd.compare_eq_iff_eq.mp c).symm), ite_eq_right h]
      exact ih

open Aurora.Prelude (Overlay) in
private def runIndexedTlb (pageSize : Nat) (index : Std.TreeMap Nat (Option PageTranslation))
    (mem : PhysMem) : Overlay Nat UInt64 → List UInt64 → List RegionOp →
      Option (PhysMem × List UInt64)
  | dirty, loads, [] => some (dirty.view mem, loads.reverse)
  | dirty, loads, op :: rest =>
    match op with
    | .aluStep _ => runIndexedTlb pageSize index mem dirty loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match index[vaddr / pageSize]? with
      | some (some pt) =>
        if pt.permR then
          runIndexedTlb pageSize index mem dirty
            (dirty.view mem (pt.physPageBase + vaddr % pageSize) :: loads) rest
        else none
      | _ => none
    | .store vaddr val =>
      match index[vaddr / pageSize]? with
      | some (some pt) =>
        if pt.permW then
          runIndexedTlb pageSize index mem
            (dirty.insert (pt.physPageBase + vaddr % pageSize) val) loads rest
        else none
      | _ => none

/-- Run a region with an ordered page index and an ordered map of dirty words.
The final memory reads that map before the memory at region entry. -/
def execHoistedTlbIndexed (vsSpec : RadixWalkSpec) (tlbLut : TlbLut)
    (mem : PhysMem) (loads : List UInt64) (ops : List RegionOp) :
    Option (PhysMem × List UInt64) :=
  runIndexedTlb (2 ^ vsSpec.pageOffsetBits) (indexTlbLut tlbLut) mem ∅ loads ops

@[csimp] theorem execHoistedTlb_csimp : @execHoistedTlb = @execHoistedTlbIndexed := by
  funext vsSpec tlbLut mem loads ops
  suffices h : ∀ dirty : Aurora.Prelude.Overlay Nat UInt64,
      execHoistedTlb vsSpec tlbLut (dirty.view mem) loads ops =
        runIndexedTlb (2 ^ vsSpec.pageOffsetBits) (indexTlbLut tlbLut) mem dirty loads ops by
    have := h ∅
    rwa [Aurora.Prelude.Overlay.view_empty] at this
  induction ops generalizing loads with
  | nil => exact fun _ => rfl
  | cons op ops ih =>
    intro dirty
    cases op with
    | aluStep _ => exact ih loads dirty
    | sfenceVma | hfenceVvma | hfenceGvma => rfl
    | load vaddr =>
      rw [execHoistedTlb, runIndexedTlb, indexTlbLut_get]
      dsimp only
      cases lookupTlbLut (vaddr / 2 ^ vsSpec.pageOffsetBits) tlbLut with
      | none => rfl
      | some entry =>
        cases entry with
        | none => rfl
        | some pt =>
          dsimp only
          rw [ih]
    | store vaddr val =>
      rw [execHoistedTlb, runIndexedTlb, indexTlbLut_get]
      dsimp only
      cases lookupTlbLut (vaddr / 2 ^ vsSpec.pageOffsetBits) tlbLut with
      | none => rfl
      | some entry =>
        cases entry with
        | none => rfl
        | some pt =>
          dsimp only
          rw [← ih, Aurora.Prelude.Overlay.view_insert]
          rfl

/-- Disjointness guard certifying that every store in `ops` (when translated against region-entry
page tables) targets a data physical address outside `pteFootprint vsSpec.dataPolicy gSpec vsRoot gRoot mem₀`. -/
@[expose] def StoresDisjointFromPtes (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (ops : List RegionOp) : Prop :=
  ∀ (vaddr : Nat) (val : UInt64) (paddr : Nat) (pt : PageTranslation),
    RegionOp.store vaddr val ∈ ops →
    walkTwoStage vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vaddr = some (paddr, pt) →
    pt.permW = true →
    ¬ pteFootprint vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ paddr

private theorem lookupTlbLut_map (f : Nat → Option PageTranslation) (vpn : Nat) :
    (vpns : List Nat) → vpn ∈ vpns →
      lookupTlbLut vpn (vpns.map (fun q => (q, f q))) = some (f vpn)
  | [], h => by cases h
  | q :: qs, h => by
    unfold List.map lookupTlbLut
    if heq : vpn = q then
      subst heq
      simp only [↓reduceIte]
    else
      simp only [heq, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hEq => exact absurd hEq heq
      | inr htl => exact lookupTlbLut_map f vpn qs htl

/-- Every VPN in the region has a lookup result, including a cached fault. -/
theorem lookupTlbLut_build_mem (vs g : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (ops : List RegionOp) (vpn : Nat)
    (h : vpn ∈ touchedVpns vs.pageOffsetBits ops) :
    lookupTlbLut vpn (buildHoistedTlbLut vs g vsRoot gRoot mem ops) =
      some (walkTwoStagePageTrace vs.dataPolicy g vsRoot gRoot mem vpn).1 :=
  lookupTlbLut_map
    (fun q => (walkTwoStagePageTrace vs.dataPolicy g vsRoot gRoot mem q).1) vpn _ h

theorem sv39_dataPolicy : sv39Spec.dataPolicy = sv39Spec := rfl

theorem touchedVpns_contains_load (pageOff : Nat) :
    (ops : List RegionOp) → (vaddr : Nat) →
    RegionOp.load vaddr ∈ ops →
    (vaddr / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, h => by cases h
  | op :: rest, vaddr, h => by
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      unfold touchedVpns
      exact mem_insertUniqueVpn_self _ _
    | inr htl =>
      have ih := touchedVpns_contains_load pageOff rest vaddr htl
      unfold touchedVpns
      cases op with
      | load v'    => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | store v' _ => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

theorem touchedVpns_contains_store (pageOff : Nat) :
    (ops : List RegionOp) → (vaddr : Nat) → (val : UInt64) →
    RegionOp.store vaddr val ∈ ops →
    (vaddr / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, _, h => by cases h
  | op :: rest, vaddr, val, h => by
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      unfold touchedVpns
      exact mem_insertUniqueVpn_self _ _
    | inr htl =>
      have ih := touchedVpns_contains_store pageOff rest vaddr val htl
      unfold touchedVpns
      cases op with
      | load v'    => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | store v' _ => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

private theorem execHoistedTlb_loop_agree
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (tlbLut : TlbLut) :
    (ops : List RegionOp) →
    (curMem : PhysMem) →
    (loads : List UInt64) →
    NoFenceIn ops →
    StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops →
    (∀ vpn : Nat,
      walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot curMem vpn =
        walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn) →
    (∀ op, op ∈ ops →
      (∀ vaddr, op = .load vaddr →
        lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut =
          some (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀
            (vaddr / (2 ^ vsSpec.pageOffsetBits))).1) ∧
      (∀ vaddr val, op = .store vaddr val →
        lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut =
          some (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀
            (vaddr / (2 ^ vsSpec.pageOffsetBits))).1)) →
    execHoistedTlb vsSpec tlbLut curMem loads ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot curMem loads ops
  | [], _, _, _, _, _, _ => rfl
  | op :: rest, curMem, loads, hNoFence, hDisj, hTraceEq, hCov => by
    have hRestNoFence : NoFenceIn rest := fun o ho => hNoFence o (.tail _ ho)
    have hRestDisj : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ rest :=
      fun va vl pa pt hIn => hDisj va vl pa pt (.tail _ hIn)
    have hRestCov := fun o ho => hCov o (.tail _ ho)
    cases op with
    | aluStep _ =>
      exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest curMem loads
        hRestNoFence hRestDisj hTraceEq hRestCov
    | sfenceVma =>
      have hf := hNoFence .sfenceVma (.head _)
      cases hf
    | hfenceVvma =>
      have hf := hNoFence .hfenceVvma (.head _)
      cases hf
    | hfenceGvma =>
      have hf := hNoFence .hfenceGvma (.head _)
      cases hf
    | load vaddr =>
      let pageSize := 2 ^ vsSpec.pageOffsetBits
      let vpn := vaddr / pageSize
      have hLutEq : lookupTlbLut vpn tlbLut =
          some (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 :=
        (hCov (.load vaddr) (.head _)).1 vaddr rfl
      have hCurWalk : (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot curMem vpn).1 =
          (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 :=
        congrArg Prod.fst (hTraceEq vpn)
      unfold execHoistedTlb execFullTwoStageWalk walkTwoStage
      dsimp only
      rw [show vsSpec.dataPolicy.pageOffsetBits = vsSpec.pageOffsetBits from rfl, hLutEq, hCurWalk]
      cases (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 with
      | none => rfl
      | some pt =>
        dsimp only
        cases pt.permR with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest curMem
            (curMem (pt.physPageBase + vaddr % pageSize) :: loads)
            hRestNoFence hRestDisj hTraceEq hRestCov
    | store vaddr val =>
      let pageSize := 2 ^ vsSpec.pageOffsetBits
      let vpn := vaddr / pageSize
      have hLutEq : lookupTlbLut vpn tlbLut =
          some (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 :=
        (hCov (.store vaddr val) (.head _)).2 vaddr val rfl
      have hCurWalk : (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot curMem vpn).1 =
          (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 :=
        congrArg Prod.fst (hTraceEq vpn)
      unfold execHoistedTlb execFullTwoStageWalk walkTwoStage
      dsimp only
      rw [show vsSpec.dataPolicy.pageOffsetBits = vsSpec.pageOffsetBits from rfl, hLutEq, hCurWalk]
      cases hEntry : (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 with
      | none => rfl
      | some pt =>
        dsimp only
        cases hPermW : pt.permW with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          let paddr := pt.physPageBase + vaddr % pageSize
          have hWalk0 : walkTwoStage vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vaddr = some (paddr, pt) := by
            unfold walkTwoStage
            dsimp only
            rw [show vsSpec.dataPolicy.pageOffsetBits = vsSpec.pageOffsetBits from rfl, hEntry]
          have hNotIn0 : ¬ pteFootprint vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ paddr :=
            hDisj vaddr val paddr pt (.head _) hWalk0 hPermW
          have hNotInCur : ¬ pteFootprint vsSpec.dataPolicy gSpec vsRoot gRoot curMem paddr := by
            intro ⟨q, hq⟩
            rw [hTraceEq q] at hq
            exact hNotIn0 ⟨q, hq⟩
          have hTraceNext : ∀ q : Nat,
              walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot (writeMem curMem paddr val) q =
                walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ q := by
            intro q
            rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec.dataPolicy gSpec vsRoot gRoot curMem
                  paddr val hNotInCur q]
            exact hTraceEq q
          exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest
            (writeMem curMem paddr val) loads hRestNoFence hRestDisj hTraceNext hRestCov

/-- **Hoisted Two-Stage TLB Soundness (`hoisted_twostage_tlb_sound`):**
For any privileged/guest region `ops` containing no `sfence`/`hfence` instructions and whose
physical store addresses are disjoint from `pteFootprint vsSpec.dataPolicy gSpec vsRoot gRoot mem₀`:
walking each distinct touched virtual page **once** at region entry (`buildHoistedTlbLut`) and
executing all intra-region loads and stores against that table (`0` per-access page-table reads!)
produces the **exact same final physical memory state, loaded word trace, and fault behavior**
as executing the full 15-read two-stage (`VS ∘ G`) hardware page walk on every load and store! -/
theorem hoisted_twostage_tlb_sound
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (ops : List RegionOp)
    (hNoFence : NoFenceIn ops)
    (hDisjoint : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops) :
    let tlbLut := buildHoistedTlbLut vsSpec gSpec vsRoot gRoot mem₀ ops
    execHoistedTlb vsSpec tlbLut mem₀ [] ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem₀ [] ops := by
  intro tlbLut
  apply execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut ops mem₀ []
    hNoFence hDisjoint (fun _ => rfl)
  intro op hMem
  constructor
  · intro vaddr hEq
    subst hEq
    exact lookupTlbLut_build_mem vsSpec gSpec vsRoot gRoot mem₀ ops _
      (touchedVpns_contains_load vsSpec.pageOffsetBits ops vaddr hMem)
  · intro vaddr val hEq
    subst hEq
    exact lookupTlbLut_build_mem vsSpec gSpec vsRoot gRoot mem₀ ops _
      (touchedVpns_contains_store vsSpec.pageOffsetBits ops vaddr val hMem)

/-! ### 3.2b $O(|\text{ops}|)$ Direct-Indexed Hoisted TLB (`DirectTlbArray` / `execHoistedTlbFast`) -/

/-- Direct-indexed per-region TLB array mapping relative VPN `vpn - baseVpn` in $O(1)$
(`Array` index access, eliminating linear `List.find?` scans per memory op). -/
structure DirectTlbArray where
  baseVpn : Nat
  slots   : Array (Option PageTranslation)
  deriving DecidableEq, Repr

/-- $O(1)$ direct array lookup for virtual page `vpn`. -/
@[expose] def DirectTlbArray.lookup (tbl : DirectTlbArray) (vpn : Nat) :
    Option (Option PageTranslation) :=
  if vpn < tbl.baseVpn then
    none
  else
    let idx := vpn - tbl.baseVpn
    if h : idx < tbl.slots.size then
      some (tbl.slots[idx]'h)
    else
      none

/-- Precompute the direct-indexed hoisted TLB array over `[baseVpn, baseVpn + span)` once at region entry. -/
@[expose] def buildDirectTlbArray (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (baseVpn span : Nat) : DirectTlbArray :=
  { baseVpn := baseVpn
    slots   := Array.ofFn (n := span) fun i =>
      (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ (baseVpn + i.val)).1 }

/-- $O(|\text{ops}|)$ region executor indexing `DirectTlbArray` in $O(1)$ per load/store. -/
@[expose] def execHoistedTlbFast (vsSpec : RadixWalkSpec) (tlbArr : DirectTlbArray) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    let pageSize := 2 ^ vsSpec.pageOffsetBits
    match op with
    | .aluStep _ => execHoistedTlbFast vsSpec tlbArr mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match tlbArr.lookup (vaddr / pageSize) with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permR then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlbFast vsSpec tlbArr mem (mem paddr :: loads) rest
          else
            none
    | .store vaddr val =>
      match tlbArr.lookup (vaddr / pageSize) with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permW then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlbFast vsSpec tlbArr (writeMem mem paddr val) loads rest
          else
            none

/-- Window containment guard certifying every load/store VPN in `ops` lies inside `[baseVpn, baseVpn + span)`. -/
@[expose] def OpsInVpnWindow (pageOff baseVpn span : Nat) (ops : List RegionOp) : Prop :=
  ∀ op, op ∈ ops →
    (∀ vaddr, op = .load vaddr →
      baseVpn ≤ vaddr / (2 ^ pageOff) ∧ vaddr / (2 ^ pageOff) < baseVpn + span) ∧
    (∀ vaddr val, op = .store vaddr val →
      baseVpn ≤ vaddr / (2 ^ pageOff) ∧ vaddr / (2 ^ pageOff) < baseVpn + span)

/-- Closed non-vacuous witness establishing `OpsInVpnWindow`. -/
theorem opsInVpnWindow_witness :
    OpsInVpnWindow sv39Spec.pageOffsetBits 0 4 [.load 8, .store 16 0x42] := by
  intro op hMem
  cases List.mem_cons.mp hMem with
  | inl hEq =>
    subst hEq
    refine ⟨fun vaddr h => ?_, fun _ _ h => (by cases h)⟩
    injection h with hv; subst hv
    exact ⟨Nat.zero_le _, by decide⟩
  | inr hTail =>
    cases List.mem_cons.mp hTail with
    | inl hEq =>
      subst hEq
      refine ⟨fun _ h => (by cases h), fun vaddr _ h => ?_⟩
      injection h with hv _; subst hv
      exact ⟨Nat.zero_le _, by decide⟩
    | inr hNil => cases hNil

theorem directTlbArray_lookup_eq_walk
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (baseVpn span vpn : Nat) (hLo : baseVpn ≤ vpn) (hHi : vpn < baseVpn + span) :
    (buildDirectTlbArray vsSpec gSpec vsRoot gRoot mem₀ baseVpn span).lookup vpn =
      some (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ vpn).1 := by
  unfold DirectTlbArray.lookup buildDirectTlbArray
  have hNotLt : ¬ (vpn < baseVpn) := by omega
  have hIdxLt : vpn - baseVpn < span := by omega
  have hSz : (Array.ofFn (n := span) fun i =>
      (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ (baseVpn + i.val)).1).size = span :=
    Array.size_ofFn
  have hAdd : baseVpn + (vpn - baseVpn) = vpn := by omega
  simp only [hNotLt, ↓reduceIte, hSz, hIdxLt, ↓reduceDIte, Array.getElem_ofFn, hAdd]

private theorem execHoistedTlbFast_loop_eq_execHoistedTlb
    (vsSpec : RadixWalkSpec) (tlbArr : DirectTlbArray) (tlbLut : TlbLut) :
    (ops : List RegionOp) → (curMem : PhysMem) → (loads : List UInt64) →
    (∀ op, op ∈ ops →
      (∀ vaddr, op = .load vaddr →
        tlbArr.lookup (vaddr / (2 ^ vsSpec.pageOffsetBits)) =
          lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut) ∧
      (∀ vaddr val, op = .store vaddr val →
        tlbArr.lookup (vaddr / (2 ^ vsSpec.pageOffsetBits)) =
          lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut)) →
    execHoistedTlbFast vsSpec tlbArr curMem loads ops =
      execHoistedTlb vsSpec tlbLut curMem loads ops
  | [], _, _, _ => rfl
  | op :: rest, curMem, loads, hEq => by
    have hRestEq := fun o ho => hEq o (.tail _ ho)
    cases op with
    | aluStep _ =>
      exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest curMem loads hRestEq
    | sfenceVma | hfenceVvma | hfenceGvma => rfl
    | load vaddr =>
      have hLk := (hEq (.load vaddr) (.head _)).1 vaddr rfl
      unfold execHoistedTlbFast execHoistedTlb
      dsimp only
      rw [hLk]
      cases lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut with
      | none => rfl
      | some optPt =>
        cases optPt with
        | none => rfl
        | some pt =>
          cases hR : pt.permR with
          | false => simp only [hR, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hR, ↓reduceIte]
            exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest curMem _ hRestEq
    | store vaddr val =>
      have hLk := (hEq (.store vaddr val) (.head _)).2 vaddr val rfl
      unfold execHoistedTlbFast execHoistedTlb
      dsimp only
      rw [hLk]
      cases lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut with
      | none => rfl
      | some optPt =>
        cases optPt with
        | none => rfl
        | some pt =>
          cases hW : pt.permW with
          | false => simp only [hW, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hW, ↓reduceIte]
            exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest _ loads hRestEq

/-- **$O(|\text{ops}|)$ Direct-Indexed Hoisted TLB Exact Refinement (`execHoistedTlbFast_eq_execHoistedTlb`):**
Under `OpsInVpnWindow`, `NoFenceIn`, and `StoresDisjointFromPtes`, executing `ops` via $O(1)$
direct `Array` indexing (`execHoistedTlbFast`) yields bit-identical results to both `execHoistedTlb`
and full per-instruction 15-read `execFullTwoStageWalk`. -/
theorem execHoistedTlbFast_eq_execHoistedTlb
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (baseVpn span : Nat) (ops : List RegionOp)
    (hWin : OpsInVpnWindow vsSpec.pageOffsetBits baseVpn span ops)
    (hNoFence : NoFenceIn ops)
    (hDisjoint : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops) :
    let tlbArr := buildDirectTlbArray vsSpec gSpec vsRoot gRoot mem₀ baseVpn span
    let tlbLut := buildHoistedTlbLut vsSpec gSpec vsRoot gRoot mem₀ ops
    execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
      execHoistedTlb vsSpec tlbLut mem₀ [] ops ∧
    execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem₀ [] ops := by
  intro tlbArr tlbLut
  have hFastEqLut :
      execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
        execHoistedTlb vsSpec tlbLut mem₀ [] ops := by
    apply execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut ops mem₀ []
    intro op hMem
    constructor
    · intro vaddr hEq
      subst hEq
      obtain ⟨hLo, hHi⟩ := (hWin (.load vaddr) hMem).1 vaddr rfl
      rw [directTlbArray_lookup_eq_walk vsSpec gSpec vsRoot gRoot mem₀ baseVpn span _ hLo hHi]
      exact (lookupTlbLut_map
        (fun q => (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ q).1)
        (vaddr / (2 ^ vsSpec.pageOffsetBits))
        (touchedVpns vsSpec.pageOffsetBits ops)
        (touchedVpns_contains_load vsSpec.pageOffsetBits ops vaddr hMem)).symm
    · intro vaddr val hEq
      subst hEq
      obtain ⟨hLo, hHi⟩ := (hWin (.store vaddr val) hMem).2 vaddr val rfl
      rw [directTlbArray_lookup_eq_walk vsSpec gSpec vsRoot gRoot mem₀ baseVpn span _ hLo hHi]
      exact (lookupTlbLut_map
        (fun q => (walkTwoStagePageTrace vsSpec.dataPolicy gSpec vsRoot gRoot mem₀ q).1)
        (vaddr / (2 ^ vsSpec.pageOffsetBits))
        (touchedVpns vsSpec.pageOffsetBits ops)
        (touchedVpns_contains_store vsSpec.pageOffsetBits ops vaddr val hMem)).symm
  refine ⟨hFastEqLut, ?_⟩
  rw [hFastEqLut]
  exact hoisted_twostage_tlb_sound vsSpec gSpec vsRoot gRoot mem₀ ops hNoFence hDisjoint


end Aul4
end
