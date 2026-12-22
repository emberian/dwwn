module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.TableAndRefinement
public import Aurora.Mounts.Rv64SailMount.MemFree

/-!
# Hoisted translation and staged RV64 workload

The table-level argument covers successful data translations and architectural
trap entry on denied accesses. The final workload uses the explicit ROM image.
-/

set_option autoImplicit false

public section

namespace Aurora.Mounts.Rv64SailMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aul4

@[expose] def SailHoistedAgree (vsRoot gRoot : Nat) (mem₀ : PhysMem) (lut : TlbLut)
    (vFull vHoist : rv64SailSig.Val) : Prop :=
  vHoist = withLut vFull lut ∧
  vFull.mem.vsSpec = sv39Spec ∧ vFull.mem.gSpec = sv39x4Spec ∧
  vFull.mem.vsRoot = vsRoot ∧ vFull.mem.gRoot = gRoot ∧ vFull.mem.tlbOpt = none ∧
  (∀ vpn : Nat,
    walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot vFull.mem.phys vpn =
      walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot mem₀ vpn)

/-- Aul4 covers the guest store's first physical address. A misaligned store can
modify other aligned words. Host and physical stores can also alias guest PTEs.
Check those additional word addresses against the entry PTE footprint. -/
@[expose] def sailAccessCovered (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (ops : List RegionOp) (v : rv64SailSig.Val) : Rv64SailInstr → Prop
  | .load _ _ rs imm =>
    usesGuestPolicy v.mem (accessMode v.regs) = true →
      RegionOp.load (readGpr v.regs rs + imm.signExtend 64).toNat ∈ ops
  | .store w rs _ imm =>
    let va := (readGpr v.regs rs + imm.signExtend 64).toNat
    (usesGuestPolicy v.mem (accessMode v.regs) = true → ∃ val, RegionOp.store va val ∈ ops) ∧
    ∀ a pt, rv64SailTranslate v.mem (accessMode v.regs) va w.bytes = some (a, pt) →
      pt.permW = true → ∀ i < w.bytes,
        (usesGuestPolicy v.mem (accessMode v.regs) = true ∧ physBase (a + i) = a) ∨
        ¬ pteFootprint sv39Spec sv39x4Spec vsRoot gRoot mem₀ (physBase (a + i))
  | _ => True

@[expose] def SailBlockCoveredByRegion (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (regionOps : List RegionOp) : List Rv64SailInstr → rv64SailSig.Val → Prop
  | [], _ => True
  | instr :: rest, v =>
    sailAccessCovered vsRoot gRoot mem₀ regionOps v instr ∧
    (∀ v' obs, evalStepRegion (rv64SailSem instr) v = (.next v', obs) →
      SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps rest v')

private theorem rv64SailTranslate_hoisted_eq
    (vs g : Nat) (m : PhysMem) (ops : List RegionOp) (v : rv64SailSig.Val) (va n : Nat)
    (hAg : SailHoistedAgree vs g m (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)
      v (withLut v (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)))
    (hVpn : usesGuestPolicy v.mem (accessMode v.regs) = true → va / (2 ^ sv39Spec.pageOffsetBits) ∈
      touchedVpns sv39Spec.pageOffsetBits ops) :
    rv64SailTranslate (withLut v (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)).mem
        (accessMode v.regs) va n = rv64SailTranslate v.mem (accessMode v.regs) va n := by
  cases hmode : accessMode v.regs with
  | physical | host => rfl
  | guest user sum mxr hmxr =>
    have hs : usesGuestPolicy (withLut v (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)).mem
        (.guest user sum mxr hmxr) = usesGuestPolicy v.mem (.guest user sum mxr hmxr) := rfl
    unfold rv64SailTranslate
    rw [hs]
    cases hu : usesGuestPolicy v.mem (.guest user sum mxr hmxr) with
    | false => rfl
    | true =>
      obtain ⟨_, hv, hg, hvs, hgs, hl, ht⟩ := hAg
      rw [hmode] at hVpn
      simp only [translateGuest, withLut, walkTwoStage, hv, hg, hvs, hgs, hl,
        lookupTlbLut_build_mem sv39Spec sv39x4Spec vs g m ops _ (hVpn hu), sv39_dataPolicy, ht, ↓reduceIte]
      cases (walkTwoStagePageTrace sv39Spec sv39x4Spec vs g m
        (va / 2 ^ sv39Spec.pageOffsetBits)).1 <;> rfl

private theorem writePhysBytes_preserves_walk (vs g : Nat) (m : PhysMem) :
    ∀ (n : Nat) (cur : PhysMem) (a : Nat) (val : Rv64Word),
    (∀ vpn, walkTwoStagePageTrace sv39Spec sv39x4Spec vs g cur vpn =
      walkTwoStagePageTrace sv39Spec sv39x4Spec vs g m vpn) →
    (∀ i < n, ¬ pteFootprint sv39Spec sv39x4Spec vs g m (physBase (a + i))) →
    ∀ vpn, walkTwoStagePageTrace sv39Spec sv39x4Spec vs g (writePhysBytes cur a val n) vpn =
      walkTwoStagePageTrace sv39Spec sv39x4Spec vs g m vpn
  | 0, _, _, _, ht, _ => ht
  | n+1, cur, a, val, ht, hd => by
    have hn : ¬ pteFootprint sv39Spec sv39x4Spec vs g cur (physBase a) := by
      rintro ⟨q, p, hq, lo, hi⟩
      rw [ht q] at hq
      exact hd 0 (Nat.zero_lt_succ _) ⟨q, p, hq, lo, hi⟩
    rw [writePhysBytes]
    apply writePhysBytes_preserves_walk vs g m n
    · intro vpn
      rw [walkTwoStagePageTrace_writeMem_non_pte _ _ _ _ _ _ _ hn, ht]
    · intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact hd (i+1) (Nat.succ_lt_succ hi)

/-- Execute a list of decoded RV64IM+H instructions sequentially over `rv64SailTable`, collecting
exact `IsaStepObs Rv64Word` traces. -/
@[expose] def runRv64SailInstrs :
    List Rv64SailInstr → rv64SailSig.Val → Option (rv64SailSig.Val × List (IsaStepObs Rv64Word))
  | [], v => some (v, [])
  | instr :: rest, v =>
    let outObs := evalStepRegion (rv64SailTable.sem instr) v
    match outObs.1 with
    | .next v' =>
      match runRv64SailInstrs rest v' with
      | none => none
      | some (vFinal, trTail) => some (vFinal, outObs.2 :: trTail)
    | .envCall _ _ | .halted _ _ | .fault _ => none

/-- The code image agrees with fetch on the ECALL and the first handler instruction. -/
theorem rv64Sail_code_immutable_witness :
    let s : Rv64SailState := {
      pc := 0, regs := fun r => if r == .stvec then 4 else 1, mem := { phys := fun _ => 0 }
      code := (fun _ => some 0x73 : Rv64Word → Option UInt32), meter := 2 }
    let img : StaticImage Rv64Word Rv64SailInstr :=
      { lookup := fun pc => if aligned4 pc then some .ecall else none }
    CodeImmutableAlong rv64SailTable img 2 s := by
  intro s img
  refine ⟨rfl, ?_⟩
  intro t h
  let handler := match enterHs s 10 0 0 with | .next u => u | _ => s
  have he : rv64SailMachine.step s = .next handler := rfl
  rw [he] at h
  have ht : handler = t := IsaStepOutcome.next.inj h
  rw [← ht]
  exact ⟨rfl, fun _ _ => trivial⟩

/-- Same VA, different roots. A guest ECALL switches the next load to the host's
identity superpage. SRET switches it back to the precomputed guest mapping. -/
theorem rv64Sail_trap_switches_address_space :
    let mem : Rv64SailMem :=
      { phys := writeMem (writeMem sampleTwoStageMem 0x40000 0xc7) 8 0x1234
        hostRoot := 0x40000, vsRoot := 0x20000, gRoot := 0x10000
        vsSpec := { sv39Spec with isUserMode := false }
        tlbOpt := some [(0, some ⟨0x30000, true, true, false⟩)] }
    let v : rv64SailSig.Val :=
      { pc := 0, mem, meter := 8
        regs := fun r => match r with
          | .vBit | .priv => 1
          | .vsstatus => 0x42
          | .stvec => 0x80
          | _ => 0 }
    let ins := [Rv64SailInstr.load .ld 10 0 8, .ecall, .load .ld 11 0 8, .sret, .load .ld 12 0 8]
    (runRv64SailInstrs ins v).map (fun (u, _) =>
      (u.regs (.gpr 10), u.regs (.gpr 11), u.regs (.gpr 12), u.regs .scause, u.regs .vsstatus)) =
        some (0xfeedbeef, 0x1234, 0xfeedbeef, 10, 0x42) := by
  rfl

set_option maxHeartbeats 1600000 in
/-- The same switch with a supervisor leaf and a LUT filled by the actual two-stage walk. -/
theorem rv64Sail_trap_switches_address_space_walk :
    let phys := writeMem (writeMem (writeMem sampleTwoStageMem 0x22000 0xc0c7) 0x40000 0xc7) 8 0x1234
    let vs := { sv39Spec with isUserMode := false }
    let lut := buildHoistedTlbLut vs sv39x4Spec 0x20000 0x10000 phys [.load 8]
    let mem : Rv64SailMem :=
      { phys, hostRoot := 0x40000, vsRoot := 0x20000, gRoot := 0x10000
        vsSpec := vs, tlbOpt := some lut }
    let v : rv64SailSig.Val :=
      { pc := 0, mem, meter := 8
        regs := fun r => match r with
          | .vBit | .priv => 1
          | .vsstatus => 0x42
          | .stvec => 0x80
          | _ => 0 }
    let ins := [Rv64SailInstr.load .ld 10 0 8, .ecall, .load .ld 11 0 8, .sret, .load .ld 12 0 8]
    (runRv64SailInstrs ins v).map (fun (u, _) =>
      (u.regs (.gpr 10), u.regs (.gpr 11), u.regs (.gpr 12), u.regs .scause, u.regs .vsstatus)) =
        some (0xfeedbeef, 0x1234, 0xfeedbeef, 10, 0x42) := by
  rfl

set_option maxHeartbeats 1600000 in
/-- A cached guest store and load report the precise, unrounded byte span. -/
theorem rv64Sail_table_sd_ld_guest :
    let v : rv64SailSig.Val :=
      { pc := 0, meter := 4
        regs := fun r => if r == .vBit then 1 else if r == .gpr 2 then 0xdeadbeef_cafebabe else 0
        mem := { phys := fun _ => 0, tlbOpt := some [(0, some ⟨0x30000, true, true, false⟩)] } }
    (runRv64SailInstrs [.store .sd 0 2 4, .load .ld 3 0 4] v).map
      (fun (w, tr) => (w.regs (.gpr 3), tr.map (fun o => (o.memAccesses, o.writeCount)))) =
      some (0xdeadbeef_cafebabe, [([(0x30004, 8)], 1), ([(0x30004, 8)], 0)]) := by
  rfl

/-- Crossing a translated page cannot commit any store, even with a writable first page. -/
theorem rv64Sail_cross_page_faults :
    let m : Rv64SailMem :=
      { phys := sampleTwoStageMem, vsRoot := 0x20000, gRoot := 0x10000 }
    let v : rv64SailSig.Val :=
      { pc := 0, mem := m, meter := 2
        regs := fun r => if r == .gpr 1 then 0xffc else 1 }
    (evalStepRegion (rv64SailSem (.store .sd 1 2 0)) v).1 = .fault faultMemAccess ∧
    (evalStepRegion (rv64SailSem (.load .ld 2 1 0)) v).1 = .fault faultMemAccess ∧
    rv64SailTranslate m (.guest true false false false) 0x1000 8 = none ∧
    rv64SailTranslate m .physical 0xffc 8 = some (0xffc, ⟨0, true, true, true⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In machine mode a doubleword that would run past address `2^64` is refused as
an access fault, for loads and stores, and commits nothing. The last doubleword
below the top is still accessible. -/
theorem rv64Sail_wrapping_access_faults :
    let v : Rv64Word → rv64SailSig.Val := fun handler =>
      { pc := 0, mem := { phys := fun _ => 0 }, meter := 2
        regs := fun r => match r with
          | .priv => 3 | .gpr 1 => 0xfffffffffffffffc | .stvec => handler | _ => 0 }
    let cause := fun out : IsaStepOutcome rv64SailSig.Val Unit × IsaStepObs Rv64Word =>
      match out.1 with
      | .next u => some (u.regs .scause, u.regs .stval, u.mem.phys 0, u.mem.phys 0xfffffffffffffff8)
      | _ => none
    let code := fun out : IsaStepOutcome rv64SailSig.Val Unit × IsaStepObs Rv64Word =>
      match out.1 with | .fault c => some c | _ => none
    code (evalStepRegion (rv64SailSem (.store .sd 1 1 0)) (v 0)) = some faultMemAccess ∧
    code (evalStepRegion (rv64SailSem (.load .ld 2 1 0)) (v 0)) = some faultMemAccess ∧
    cause (evalStepRegion (rv64SailSem (.store .sd 1 1 0)) (v 0x100)) =
      some (7, 0xfffffffffffffffc, 0, 0) ∧
    cause (evalStepRegion (rv64SailSem (.load .ld 2 1 0)) (v 0x100)) =
      some (5, 0xfffffffffffffffc, 0, 0) ∧
    cause (evalStepRegion (rv64SailSem (.store .sd 1 1 (-4))) (v 0)) =
      some (0, 0, 0, 0xfffffffffffffffc) := by
  decide +kernel

/-- One covered table step preserves the translation invariant, including the
entry page-table footprint needed to count physical probes at the next step. -/
theorem rv64Sail_step_hoisted_agree
    (vs g : Nat) (m : PhysMem) (ops : List RegionOp)
    (hd : StoresDisjointFromPtes sv39Spec sv39x4Spec vs g m ops)
    (instr : Rv64SailInstr) (v u : rv64SailSig.Val)
    (ha : SailHoistedAgree vs g m (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops) v u)
    (hc : sailAccessCovered vs g m ops v instr)
    (v' : rv64SailSig.Val) (obs : IsaStepObs Rv64Word)
    (hs : evalStepRegion (rv64SailSem instr) v = (.next v', obs)) :
    ∃ u', evalStepRegion (rv64SailSem instr) u = (.next u', obs) ∧
      SailHoistedAgree vs g m (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops) v' u' := by
  let lut := buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops
  obtain ⟨rfl, hv, hg, hvs, hgs, hl, ht⟩ := ha
  have trans := rv64SailTranslate_hoisted_eq vs g m ops v
  have base : SailHoistedAgree vs g m lut v (withLut v lut) := ⟨rfl, hv, hg, hvs, hgs, hl, ht⟩
  refine ⟨withLut v' lut, ?_⟩
  have free (i : Rv64SailInstr) (hf : isMemFreeRegion (rv64SailSem i) = true)
      (h : evalStepRegion (rv64SailSem i) v = (.next v', obs)) :
      evalStepRegion (rv64SailSem i) (withLut v lut) = (.next (withLut v' lut), obs) ∧
      SailHoistedAgree vs g m lut v' (withLut v' lut) := by
    obtain ⟨he, hm⟩ := evalStepRegionAux_memFree_agree v (withLut v lut) rfl rfl rfl
      _ hf [] [] 0 0 true v' obs h
    constructor
    · unfold withLut
      rw [hm]
      exact he
    · exact ⟨rfl, by rw [hm]; exact base.2⟩
  have failed (kind : PageAccess) (va n : Nat)
      (h : pageFailure v kind va n = (.next v', obs)) :
      pageFailure (withLut v lut) kind va n = (.next (withLut v' lut), obs) ∧
      SailHoistedAgree vs g m lut v' (withLut v' lut) := by
    obtain ⟨he, hm⟩ := pageFailure_next_lut v kind va n lut v' obs h
    exact ⟨he, rfl, by rw [hm]; exact base.2⟩
  cases instr with
  | load op rd rs imm =>
    let va := (readGpr v.regs rs + imm.signExtend 64).toNat
    have he := trans va op.bytes base (fun h => touchedVpns_contains_load _ _ _ (hc h))
    rw [eval_load] at hs ⊢
    dsimp only at hs
    simp only [withLut] at he ⊢
    rw [he]
    cases h : rv64SailTranslate v.mem (accessMode v.regs) va op.bytes with
    | none => rw [h] at hs; exact failed .load va op.bytes hs
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      rw [h] at hs
      cases hr : pt.permR
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact failed .load va op.bytes hs
      cases hm : decide (2 ≤ v.meter) <;>
        simp only [hr, hm, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq,
          IsaStepOutcome.next.injEq] at hs ⊢
      · cases hs.1
      rcases hs with ⟨rfl, rfl⟩
      exact ⟨by split <;> first | rfl | contradiction, rfl, hv, hg, hvs, hgs, hl, ht⟩
  | store w rs rt imm =>
    let va := (readGpr v.regs rs + imm.signExtend 64).toNat
    obtain ⟨hc, hx⟩ := hc
    have he := trans va w.bytes base (fun h => by
      obtain ⟨val, hin⟩ := hc h
      exact touchedVpns_contains_store _ _ _ val hin)
    rw [eval_store] at hs ⊢
    dsimp only at hs
    simp only [withLut] at he ⊢
    rw [he]
    cases h : rv64SailTranslate v.mem (accessMode v.regs) va w.bytes with
    | none => rw [h] at hs; exact failed .store va w.bytes hs
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      rw [h] at hs
      cases hw : pt.permW
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact failed .store va w.bytes hs
      cases hm : decide (2 ≤ v.meter) <;>
        simp only [hw, hm, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq,
          IsaStepOutcome.next.injEq] at hs ⊢
      · cases hs.1
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨by split <;> first | rfl | contradiction, rfl, hv, hg, hvs, hgs, hl, ?_⟩
      apply writePhysBytes_preserves_walk vs g m w.bytes v.mem.phys a (readGpr v.regs rt) ht
      intro i hi
      rcases hx a pt h hw i hi with ⟨hm', ha⟩ | hn
      · rw [ha]
        obtain ⟨val, hin⟩ := hc hm'
        apply hd va val a pt hin _ hw
        cases hm0 : accessMode v.regs with
        | physical | host => rw [hm0] at hm'; cases hm'
        | guest user sum mxr hmxr =>
          rw [hm0] at hm' h
          simp only [rv64SailTranslate, hm', ↓reduceIte, translateGuest, hl, hv, hg, hvs, hgs,
            sv39_dataPolicy, walkTwoStage, ht] at h
          split at h
          · cases h
          · exact h
      · exact hn
  | csrrw _ _ csr | csrrs _ _ csr =>
    apply free _ _ hs
    rw [rv64SailSem]
    unfold checkedCsrRegion
    cases guestCsr csr <;> rfl
  | mul _ rd _ _ | mulw _ rd _ _ =>
    apply free _ _ hs
    rw [rv64SailSem]
    unfold mResultRegion
    split <;> rfl
  | utype op _ _ => apply free _ _ hs; cases op <;> rfl
  | _ => apply free _ _ hs; rfl

private theorem runRv64SailInstrs_hoisted_agree
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (hDisjoint : StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) :
    (instrs : List Rv64SailInstr) → (vFull vHoist : rv64SailSig.Val) →
    SailHoistedAgree vsRoot gRoot mem₀
      (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull vHoist →
    SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps instrs vFull →
    ∀ vFull' tr,
      runRv64SailInstrs instrs vFull = some (vFull', tr) →
      ∃ vHoist',
        runRv64SailInstrs instrs vHoist = some (vHoist', tr) ∧
        SailHoistedAgree vsRoot gRoot mem₀
          (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull' vHoist'
  | [], vFull, vHoist, hAg, _, vFull', tr, hRun => by
    injection hRun with hPair
    rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
    exact ⟨vHoist, rfl, hAg⟩
  | instr :: rest, vFull, vHoist, hAg, ⟨hCovHead, hCovTail⟩, vFull', tr, hRun => by
    simp only [runRv64SailInstrs, rv64SailTable] at hRun ⊢
    cases hStep : evalStepRegion (rv64SailSem instr) vFull with
    | mk out1 obs1 =>
      rw [hStep] at hRun
      cases out1 with
      | envCall _ _ | halted _ _ | fault _ => cases hRun
      | next vMid =>
        dsimp only at hRun
        cases hRest : runRv64SailInstrs rest vMid with
        | none => rw [hRest] at hRun; cases hRun
        | some pair =>
          obtain ⟨vf, tail⟩ := pair
          rw [hRest] at hRun
          injection hRun with hPair
          rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
          obtain ⟨u, he, ha⟩ :=
            rv64Sail_step_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
              instr vFull vHoist hAg hCovHead vMid obs1 hStep
          obtain ⟨uf, hu, haf⟩ :=
            runRv64SailInstrs_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
              rest vMid u ha (hCovTail vMid obs1 hStep) vf tail hRest
          refine ⟨uf, ?_, haf⟩
          simp only [he, hu]

/-- **Multi-Instruction Hoisted `Sv39 × Sv39x4` TLB Equivalence (`rv64Sail_hoisted_tlb_equiv`):**
For any multi-instruction RV64IM+H block `instrs` covered by `regionOps` whose guest stores satisfy
`Aul4.StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps`, executing `instrs`
over `rv64SailTable` with the 1-lookup hoisted TLB `buildHoistedTlbLut` produces the **exact same
`IsaStepObs` trace `tr`, final PC, all 32 GPRs and CSRs, meter, and physical memory** as running
full guest walks, single-stage host walks and direct physical accesses. The coverage check
also protects the guest PTE footprint against writes in the other modes. -/
theorem rv64Sail_hoisted_tlb_equiv
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (instrs : List Rv64SailInstr)
    (vFull vFull' : rv64SailSig.Val) (tr : List (IsaStepObs Rv64Word))
    (hMemInit : vFull.mem = { hostRoot := vFull.mem.hostRoot, vsSpec := sv39Spec, gSpec := sv39x4Spec,
                              vsRoot := vsRoot, gRoot := gRoot,
                              phys := mem₀, tlbOpt := none })
    (hDisjoint : StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps)
    (hCov : SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps instrs vFull)
    (hFullRun : runRv64SailInstrs instrs vFull = some (vFull', tr)) :
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps
    let vHoist : rv64SailSig.Val := { vFull with mem := { vFull.mem with tlbOpt := some lut } }
    ∃ vHoist' : rv64SailSig.Val,
      runRv64SailInstrs instrs vHoist = some (vHoist', tr) ∧
      vHoist'.pc = vFull'.pc ∧
      vHoist'.regs = vFull'.regs ∧
      vHoist'.meter = vFull'.meter ∧
      vHoist'.mem.phys = vFull'.mem.phys := by
  intro lut vHoist
  have hAg0 : SailHoistedAgree vsRoot gRoot mem₀ lut vFull vHoist := by
    exact ⟨rfl, by rw [hMemInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  obtain ⟨vHoist', hRunH, hAgF⟩ :=
    runRv64SailInstrs_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
      instrs vFull vHoist hAg0 hCov vFull' tr hFullRun
  obtain ⟨rfl, _⟩ := hAgF
  exact ⟨_, hRunH, rfl, rfl, rfl, rfl⟩

/-- A covered guest load from an actual two-stage mapping. -/
theorem rv64Sail_hoisted_predicates_witness :
    let v : rv64SailSig.Val :=
      { pc := 0#64, regs := fun r => if r == .vBit then 1 else 0,
        mem := { vsRoot := 0x20000, gRoot := 0x10000, phys := sampleTwoStageMem },
        meter := 16 }
    let ops : List RegionOp := [.load 8]
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem ops
    let i := Rv64SailInstr.load .ld 10 0 8#12
    SailHoistedAgree 0x20000 0x10000 sampleTwoStageMem lut v (withLut v lut) ∧
    sailAccessCovered 0x20000 0x10000 sampleTwoStageMem ops v i ∧
    SailBlockCoveredByRegion 0x20000 0x10000 sampleTwoStageMem ops [i] v := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ => .head _,
    fun _ => .head _, fun _ _ _ => trivial⟩

/-! ## 6. Concrete Staged RV64IM+H Workload `w1` Lowering to `Aurora.Core.Syntax.Term` -/

/-- Workload `w1` 4-instruction RV64IM+H staged block:
1. `pc = 0`:  `ADD  a0, a0, a1`
2. `pc = 4`:  `XOR  a0, a0, a2`
3. `pc = 8`:  `ADDI a1, a1, 8`
4. `pc = 12`: `XOR  a0, a0, a1` -/
@[expose] def rv64W1Code (pc : Rv64Word) : Option UInt32 :=
  match pc.toNat with
  | 0  => some (encodeRv64Word (.rtype .add ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩))
  | 4  => some (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨12, by decide⟩))
  | 8  => some (encodeRv64Word (.itype .addi ⟨11, by decide⟩ ⟨11, by decide⟩ 8#12))
  | 12 => some (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩))
  | _     => none

/-- The original functional-code hypothesis is equivalent to selecting this
ROM. The unified image cannot satisfy it since W1 has a word at address zero. -/
theorem rv64W1Code_lookup_iff (s : Rv64SailState) :
    (s.code : Rv64Word → Option UInt32) = rv64W1Code ↔ s.code = .rom rv64W1Code := by
  cases h : s.code with
  | unified =>
    constructor
    · intro e
      have impossible := congrFun e 0
      change none = some _ at impossible
      cases impossible
    · intro e; cases e
  | rom f =>
    change f = rv64W1Code ↔ Rv64ExecImage.rom f = .rom rv64W1Code
    exact ⟨congrArg Rv64ExecImage.rom, Rv64ExecImage.rom.inj⟩

/-- Closed staged `Aurora.Core.Syntax.Term` lowering of Workload `w1` (`rv64W1Code`):
snapshots `a0` (id 10), `a1` (id 11), `a2` (id 12) and commits `(a0', a1', pc := entryPc + 16)`
in one simultaneous `.parCommit`. -/
@[expose] def rv64W1CoreTerm (entryPc : BitVec 64) :
    Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg 12 .omega ⟨by decide, by decide⟩ <|
  .readReg 11 .omega ⟨by decide, by decide⟩ <|
  .readReg 10 .omega ⟨by decide, by decide⟩ <|
  let a0e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 0 (by decide))
  let a1e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 1 (by decide))
  let a2e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 2 (by decide))
  let a1Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) a1e (.litWord 8#64 (unusedOmegaCtx 3))
  let t0 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) a0e a1e
  let t1 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t0 a2e
  let a0Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t1 a1Next
  let writes : RegWriteBatch stdAlgSig [] (omegaCtx 3) :=
    .cons 10 (splitOmegaCtx 3) a0Next
      (.cons 11 (splitOmegaCtx 3) a1Next
        (.nil (unusedOmegaCtx 3)))
  .parCommit (splitOmegaCtx 3) (splitOmegaCtx 3) writes
    (some (.litAddr (BitVec.add entryPc 16#64) (unusedOmegaCtx 3)))
    (fun _ => unusedOmegaCtx 3)
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx 3)))

/-- Evaluate both XORs through the Core bitwise specification. The compact
and architectural consumers share this equation, independently of the
implementation of the bounded bitwise operators. -/
theorem rv64W1CoreTerm_eval (st : Aurora.Core.Syntax.MachineState) :
    evalSem .nil .nil st (rv64W1CoreTerm 0) =
      (.ok () {st with pc := 16, regs := (applyRegUpdates st.regs
          [(10, ((st.regs 10 + st.regs 11) ^^^ st.regs 12) ^^^ (st.regs 11 + 8)),
           (11, st.regs 11 + 8)])}, {StepObs.empty with pcTrace := [16]}) := by
  let a := st.regs 10 + st.regs 11
  let b := st.regs 11 + 8
  have hx : evalBvBin .bitXor (evalBvBin .bitXor a (st.regs 12)) b =
      (a ^^^ st.regs 12) ^^^ b := by
    rw [evalBvBin_bitXor, evalBvBin_bitXor]
    rfl
  rw [← hx]
  rfl

/-- **Workload `w1` `Sail RV64IM+H` → `Aurora.Core.Syntax.Term` Exact Refinement
(`rv64W1CoreTerm_refines_rv64Sail`):**
For any initial `Rv64SailState` `s₀` at `pc = 0#64` with `meter ≥ 4` and any matching
`Aurora.Core.Syntax.MachineState` `st`, executing `rv64W1CoreTerm 0#64` produces the **exact same
`a0` (x10), `a1` (x11), and `pc`** as running 4 decoded RV64IM+H binary steps in `rv64SailMachine`! -/
theorem rv64W1CoreTerm_refines_rv64Sail (s₀ : Rv64SailState) (st : Aurora.Core.Syntax.MachineState)
    (hCode : s₀.code = rv64W1Code)
    (hPc : s₀.pc = 0#64)
    (hMeter : 4 ≤ s₀.meter)
    (hA0 : st.regs 10 = s₀.regs (.gpr ⟨10, by decide⟩))
    (hA1 : st.regs 11 = s₀.regs (.gpr ⟨11, by decide⟩))
    (hA2 : st.regs 12 = s₀.regs (.gpr ⟨12, by decide⟩)) :
    ∃ sFinal st',
      runMachineSteps rv64SailMachine 4 s₀ = some sFinal ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (rv64W1CoreTerm 0#64)).1 = .ok () st' ∧
      st'.regs 10 = sFinal.regs (.gpr ⟨10, by decide⟩) ∧
      st'.regs 11 = sFinal.regs (.gpr ⟨11, by decide⟩) ∧
      st'.pc = sFinal.pc := by
  let a := s₀.regs (.gpr 10)
  let b := s₀.regs (.gpr 11)
  let c := s₀.regs (.gpr 12)
  let a' := (a + b) ^^^ c
  let b' := b + 8
  have hRom : (↑rv64W1Code : Rv64ExecImage) = .rom rv64W1Code := rfl
  let s := { s₀ with pc := 0#64, code := rv64W1Code }
  have he : s₀ = s := by unfold s; rw [← hCode, ← hPc]
  let step := fun (v : Rv64SailState) (rd : Rv64Gpr) (x : Rv64Word) =>
    { v with pc := v.pc + 4#64, regs := writeGpr (normRegs v.regs) rd x, meter := v.meter - 1 }
  let s1 := step s 10 (a + b)
  let s2 := step s1 10 a'
  let s3 := step s2 11 b'
  let s4 := step s3 10 (a' ^^^ b')
  have h0 : rv64SailRefStep s = .next s1 := by
    have hm : decide (1 ≤ s.meter) = true := decide_eq_true (by
      change 1 ≤ s₀.meter
      omega)
    change rv64SailRefExec s (.rtype .add 10 10 11) = _
    dsimp only [rv64SailRefExec]
    simp only [hm, ↓reduceIte] <;> rfl
  have h1 : rv64SailRefStep s1 = .next s2 := by
    have hm : decide (1 ≤ s1.meter) = true := decide_eq_true (by
      change 1 ≤ s₀.meter - 1
      omega)
    unfold rv64SailRefStep
    have hf : rv64SailFetch s1 = some (.rtype .xor 10 10 12) := by
      dsimp only [rv64SailFetch, hRom, s, step, s1]
      rw [show (0#64 + 4#64) = 4#64 from rfl]
      simp [aligned4, rv64W1Code]
      decide
    rw [hf]
    dsimp only [rv64SailRefExec]
    simp only [hm, ↓reduceIte] <;> rfl
  have h2 : rv64SailRefStep s2 = .next s3 := by
    have hm : decide (1 ≤ s2.meter) = true := decide_eq_true (by
      change 1 ≤ s₀.meter - 1 - 1
      omega)
    unfold rv64SailRefStep
    have hf : rv64SailFetch s2 = some (.itype .addi 11 11 8) := by
      dsimp only [rv64SailFetch, hRom, s, step, s1, s2]
      rw [show (0#64 + 4#64 + 4#64) = 8#64 from rfl]
      simp [aligned4, rv64W1Code]
      decide
    -- Reduce the immediate once, before substituting two nested register writes.
    have addi (v : Rv64SailState) (ok : decide (1 ≤ v.meter) = true) :
        rv64SailRefExec v (.itype .addi 11 11 8) =
          .next (step v 11 (v.regs (.gpr 11) + 8)) := by
      dsimp only [rv64SailRefExec]
      rw [ok]
      rfl
    rw [hf]
    have h := addi s2 hm
    rw [show s2.regs (.gpr 11) = b from rfl] at h
    exact h
  have h3 : rv64SailRefStep s3 = .next s4 := by
    have hm : decide (1 ≤ s3.meter) = true := decide_eq_true (by
      change 1 ≤ s₀.meter - 1 - 1 - 1
      omega)
    unfold rv64SailRefStep
    have hf : rv64SailFetch s3 = some (.rtype .xor 10 10 11) := by
      dsimp only [rv64SailFetch, hRom, s, step, s1, s2, s3]
      rw [show (0#64 + 4#64 + 4#64 + 4#64) = 12#64 from rfl]
      simp [aligned4, rv64W1Code]
      decide
    rw [hf]
    dsimp only [rv64SailRefExec]
    simp only [hm, ↓reduceIte] <;> rfl
  rw [show 0#64 = (0 : BitVec 64) from rfl, rv64W1CoreTerm_eval]
  refine ⟨s4, _, ?_, rfl, ?_, ?_, rfl⟩
  · rw [he]
    simp only [runMachineSteps, h0, h1, h2, h3]
  · change (((st.regs 10 + st.regs 11) ^^^ st.regs 12) ^^^ (st.regs 11 + 8#64)) = _
    rw [hA0, hA1, hA2]
    rfl
  · change st.regs 11 + 8#64 = _
    rw [hA1]
    rfl

/-- A real guest load is accepted by both runners with the same trace and data. -/
theorem rv64Sail_hoisted_load_witness :
    let v : rv64SailSig.Val :=
      { pc := 0#64, regs := fun r => if r == .vBit then 1 else 0,
        mem := { vsRoot := 0x20000, gRoot := 0x10000, phys := sampleTwoStageMem }, meter := 16 }
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.load 8]
    let code := [Rv64SailInstr.load .ld 10 0 8#12]
    ∃ u tr vf, runRv64SailInstrs code v = some (vf, tr) ∧
      runRv64SailInstrs code (withLut v lut) = some (u, tr) ∧
      u.regs (.gpr 10) = 0xfeedbeef ∧ u.pc = 4 ∧ u.meter = 14 := by
  intro v lut code
  have hx : (runRv64SailInstrs code v).map (fun r => (r.1.regs (.gpr 10), r.1.pc, r.1.meter)) =
      some ((0xfeedbeef : Rv64Word), (4 : Rv64Word), 14) := by decide +kernel
  generalize he : runRv64SailInstrs code v = run at hx
  obtain _ | ⟨vf, tr⟩ := run
  · cases hx
  have hdis : StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.load 8] := by
    intro _ _ _ _ h
    simp at h
  obtain ⟨u, hr, hp, hreg, hm, _⟩ :=
    rv64Sail_hoisted_tlb_equiv 0x20000 0x10000 sampleTwoStageMem [.load 8] code v vf tr rfl hdis
      rv64Sail_hoisted_predicates_witness.2.2 he
  refine ⟨u, tr, vf, rfl, hr, ?_⟩
  rw [hp, hreg, hm]
  exact Prod.mk.inj (Option.some.inj hx) |>.imp_right Prod.mk.inj

/-- A G-stage leaf with D clear still fills the data LUT for reads. A store
must take a guest page fault to HS, even if ordinary store page faults are
delegated to VS. The hoisted run transfers to the same vector with the same
trace, and commits no part of the store. -/
theorem rv64Sail_hoisted_guest_store_fault :
    let phys := writeMem sampleTwoStageMem 0x15180 0xc057
    let v : rv64SailSig.Val :=
      { pc := 0x24, meter := 2
        mem := { vsRoot := 0x20000, gRoot := 0x10000, phys }
        regs := fun r => match r with
          | .vBit => 1
          | .stvec => 0x101
          | .vstvec => 0x200
          | .hedeleg => 0x8000
          | _ => 0 }
    let ops := [RegionOp.store 8 0]
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 phys ops
    let code := [Rv64SailInstr.store .sd 0 0 8]
    ∃ u tr vf, runRv64SailInstrs code v = some (vf, tr) ∧
      runRv64SailInstrs code (withLut v lut) = some (u, tr) ∧
      u.pc = 0x100 ∧ u.regs .scause = 23 ∧ u.regs .sepc = 0x24 ∧
      u.regs .stval = 8 ∧ u.regs .vBit = 0 ∧ u.mem.phys = phys := by
  intro phys v ops lut code
  have denied : walkTwoStage sv39Spec sv39x4Spec 0x20000 0x10000 phys 8 =
      some (0x30008, ⟨0x30000, true, false, false⟩) := by decide +kernel
  have hdis : StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 phys ops := by
    intro va val a pt hin h hw
    cases List.mem_singleton.mp hin
    change walkTwoStage sv39Spec sv39x4Spec 0x20000 0x10000 phys 8 = some (a, pt) at h
    rw [denied] at h
    cases h
    cases hw
  let va := (readGpr v.regs 0 + (8 : BitVec 12).signExtend 64).toNat
  have hden : rv64SailTranslate v.mem (accessMode v.regs) va Rv64SWidth.sd.bytes =
      some (0x30008, ⟨0x30000, true, false, false⟩) := by decide +kernel
  dsimp only [va] at hden
  have hcov : SailBlockCoveredByRegion 0x20000 0x10000 phys ops code v := by
    refine ⟨⟨fun _ => ⟨0, .head _⟩, ?_⟩, fun _ _ _ => trivial⟩
    intro a pt h hw
    rw [hden] at h
    cases h
    cases hw
  have hx : (runRv64SailInstrs code v).map (fun r =>
      (r.1.pc, r.1.regs .scause, r.1.regs .sepc, r.1.regs .stval, r.1.regs .vBit)) =
      some (0x100, 23, 0x24, 8, 0) := by decide +kernel
  generalize hr : runRv64SailInstrs code v = run at hx
  obtain _ | ⟨vf, tr⟩ := run
  · cases hx
  obtain ⟨u, hu, hp, hreg, _, hm⟩ :=
    rv64Sail_hoisted_tlb_equiv 0x20000 0x10000 phys ops code v vf tr rfl hdis hcov hr
  refine ⟨u, tr, vf, rfl, hu, ?_⟩
  rw [hp, hreg, hm]
  have hmem : vf.mem = v.mem := by
    simp only [code, runRv64SailInstrs, rv64SailTable, eval_store, hden] at hr
    cases hpf : pageFailure v .store va Rv64SWidth.sd.bytes with
    | mk out obs =>
      rw [hpf] at hr
      cases out with
      | next w =>
        cases hr
        exact (pageFailure_next_lut v .store va Rv64SWidth.sd.bytes lut _ _ hpf).2
      | _ => cases hr
  rw [hmem]
  have h := Option.some.inj hx
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩

/-- Distinct host and guest status values remain distinct through the handler. -/
theorem rv64Sail_trap_return_witness :
    let s : Rv64SailState := {
      pc := 8, regs := fun r => match r with
        | .priv | .vBit => 1
        | .stvec => 0x80
        | .vsstatus => 0x42
        | _ => 0
      mem := { phys := fun _ => 0 }, code := (fun _ => none : Rv64Word → Option UInt32), meter := 2 }
    ∃ h t, rv64SailRefExec s (.vsToHsTrap 10 0 0) = .next h ∧
      h.regs .vsstatus = 0x42 ∧ rv64SailRefExec h .sret = .next t ∧
      t.pc = 8 ∧ t.regs .vBit = 1 ∧ t.regs .priv = 1 := by
  intro s
  have h := rv64Sail_vs_to_hs_trap_preserves_vsstatus s 10 0 0 (show 1 ≤ 2 by decide) rfl
  have h' := vsToHsTrap_then_sret_roundtrip s 10 0 0 (by decide) (.inr rfl) (.inr rfl) (Nat.le_refl 2)
  cases he : rv64SailRefExec s (.vsToHsTrap 10 0 0) <;> rw [he] at h h' <;> first | contradiction | skip
  rename_i handler
  obtain ⟨_, _, _, _, _, _, _, _, back⟩ := h'
  refine ⟨handler, ?_⟩
  cases hb : rv64SailRefExec handler .sret <;> rw [hb] at back <;> first | contradiction | skip
  exact ⟨_, rfl, h.1, rfl, back⟩

theorem rv64W1_refinement_witness :
    let s : Rv64SailState := {
      pc := 0, regs := fun _ => 7, mem := { phys := fun _ => 0 }, code := rv64W1Code, meter := 4 }
    let st : Aurora.Core.Syntax.MachineState := {
      pc := 0, regs := fun _ => 7, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 4 }
    ∃ v t, runMachineSteps rv64SailMachine 4 s = some v ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (rv64W1CoreTerm 0#64)).1 = .ok () t ∧
      t.regs 10 = v.regs (.gpr 10) ∧ t.regs 11 = v.regs (.gpr 11) ∧ t.pc = v.pc := by
  intro s st
  exact rv64W1CoreTerm_refines_rv64Sail s st rfl rfl (Nat.le_refl 4) rfl rfl rfl

end Aurora.Mounts.Rv64SailMount
end
