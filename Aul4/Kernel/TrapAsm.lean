module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.Blocks
import all Aul4.Translation.RadixWalk
public import Aurora.Lift.MountTableWeld.Rv64Bytes

/-!
# HS leaf handler for RV64H

`c99/traps_rv64.S` records t0, sepc, scause and htval in a private 32-byte
frame. The only GPRs it borrows are sp and t0. Return is to sepc, independent
of the end of the code image. We use the mount's SRET semantics (SPP/SPV
selection, without modelling interrupt-enable side effects).
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Link Aurora.Lift Aurora.Mounts.MountSemBridge Aul4
open Aurora.Lift.MountTableWeld.Rv64 (Cell load_cell store_cell)

/-- Little-endian .text cells. The final instruction uses the low half only. -/
def trapText : List UInt64 :=
  [0x0051302314011173, 0x00513423141012f3, 0x00513823142022f3,
   0x00513c23643022f3, 0x1412907300813283, 0x1401117300013283, 0x10200073]

def trapRows : List (Rv64Word × Rv64SailInstr) :=
  [(0, .csrrw 2 2 .sscratch), (4, .store .sd 2 5 0),
   (8, .csrrw 5 0 .sepc), (12, .store .sd 2 5 8),
   (16, .csrrs 5 0 .scause), (20, .store .sd 2 5 16),
   (24, .csrrs 5 0 .htval), (28, .store .sd 2 5 24),
   (32, .load .ld 5 2 8), (36, .csrrw 0 5 .sepc),
   (40, .load .ld 5 2 0), (44, .csrrw 2 2 .sscratch), (48, .sret)]

def trapImage (pc : Rv64Word) : Option UInt32 :=
  if aligned4 pc && pc.toNat < 52 then
    (trapText[pc.toNat / 8]?).map fun w => (w >>> (8 * (pc.toNat % 8)).toUInt64).toUInt32
  else none

theorem traps_rv64_decodes :
    lowerRv64SailBlock trapImage 0 13 = some (trapRows, 52) := by rfl

abbrev trapStack : Nat := 0x40000000

/-- Disjoint supervisor RX and RW mappings, with all other physical cells
and guest translation state supplied by the caller. -/
def trapMemory (m : Rv64SailMem) : Rv64SailMem :=
  { m with hostRoot := 0x40000, phys := fun a =>
      if a = 0x40000 then 0x4b
      else if a = 0x40008 then 0x100000c7
      else if a % 8 = 0 && a < 56 then trapText[a/8]?.getD 0
      else m.phys a }

abbrev TrapBank := Rv64SailReg → Rv64Word

def trapStart (ret : Rv64Word) (r : TrapBank) (m : Rv64SailMem) (fuel : Nat) :
    rv64SailSig.Val where
  pc := 0
  regs := fun q => match q with
    | .priv => 1
    | .vBit => 0
    | .sscratch => 0x40000000
    | .sepc => ret
    | _ => r q
  mem := trapMemory m
  meter := fuel + 19

def spill (v : rv64SailSig.Val) (a : Nat) : rv64SailSig.Val :=
  { v with pc := v.pc + 4, meter := v.meter - 2
           mem := { v.mem with phys := writeMem v.mem.phys a (UInt64.ofBitVec (v.regs (.gpr 5))) } }

def reload (v : rv64SailSig.Val) (a : Nat) : rv64SailSig.Val :=
  { v with pc := v.pc + 4, meter := v.meter - 2
           regs := writeGpr v.regs 5 (v.mem.phys a).toBitVec }

def csrStep (v : rv64SailSig.Val) (r : TrapBank) : rv64SailSig.Val :=
  { v with pc := v.pc + 4, meter := v.meter - 1, regs := r }

def swapSp (v : rv64SailSig.Val) : rv64SailSig.Val :=
  csrStep v (writeGpr (writeRegRaw v.regs .sscratch (v.regs (.gpr 2))) 2 (v.regs .sscratch))

def returnHs (v : rv64SailSig.Val) : rv64SailSig.Val :=
  { v with pc := v.regs .sepc, meter := v.meter - 1
           regs := writeRegRaw (writeRegRaw v.regs .priv (extractSstatusSpp (v.regs .sstatus)))
             .vBit (extractHstatusSpv (v.regs .hstatus)) }

def trapStoreObs (pc addr : Rv64Word) : IsaStepObs Rv64Word :=
  { IsaStepObs.silent pc with memAccesses := [(addr, 8)], stepCycles := 2, writeCount := 1 }

def trapLoadObs (pc addr : Rv64Word) : IsaStepObs Rv64Word :=
  { IsaStepObs.silent pc with memAccesses := [(addr, 8)], stepCycles := 2, committedCells := 1 }

def trapTrace : List (IsaStepObs Rv64Word) :=
  [.silent 0, trapStoreObs 4 0x40000000, .silent 8, trapStoreObs 12 0x40000008,
   .silent 16, trapStoreObs 20 0x40000010, .silent 24, trapStoreObs 28 0x40000018,
   trapLoadObs 32 0x40000008, .silent 36, trapLoadObs 40 0x40000000, .silent 44, .silent 48]

private theorem store_t0 (v : rv64SailSig.Val) (off : BitVec 12) (a : Nat)
    (ha : Cell a) (hm : 2 ≤ v.meter)
    (ht : rv64SailTranslate v.mem (accessMode v.regs)
      (readGpr v.regs 2 + off.signExtend 64).toNat 8 = some (a, ⟨trapStack, true, true, false⟩)) :
    evalStepRegion (rv64UnifiedTable.sem (.store .sd 2 5 off)) v =
      (.next (spill v a), trapStoreObs v.pc (BitVec.ofNat 64 a)) := by
  change evalStepRegion (rv64SailSem (.store .sd 2 5 off)) v = _
  rw [eval_store]
  simp only [Rv64SWidth.bytes, ht, decide_eq_true hm, ↓reduceIte]
  unfold spill
  rw [← store_cell v.mem.phys a ha]
  rfl

private theorem load_t0 (v : rv64SailSig.Val) (off : BitVec 12) (a : Nat)
    (ha : Cell a) (hm : 2 ≤ v.meter)
    (ht : rv64SailTranslate v.mem (accessMode v.regs)
      (readGpr v.regs 2 + off.signExtend 64).toNat 8 = some (a, ⟨trapStack, true, true, false⟩)) :
    evalStepRegion (rv64UnifiedTable.sem (.load .ld 5 2 off)) v =
      (.next (reload v a), trapLoadObs v.pc (BitVec.ofNat 64 a)) := by
  change evalStepRegion (rv64SailSem (.load .ld 5 2 off)) v = _
  rw [eval_load]
  simp only [Rv64LOp.bytes, ht, decide_eq_true hm, ↓reduceIte, load_cell _ a ha]
  rfl

private theorem return_hs (v : rv64SailSig.Val) (hp : v.regs .priv = 1)
    (hv : v.regs .vBit = 0) (ha : aligned4 (v.regs .sepc) = true) (hm : 1 ≤ v.meter) :
    evalStepRegion (rv64UnifiedTable.sem .sret) v =
      (.next (returnHs v), .silent v.pc) := by
  change evalStepRegion (rv64SailSem .sret) v = _
  dsimp only [rv64SailSem, byFlag, evalStepRegion, evalStepRegionAux,
    evalPred, evalTerm, rv64SailSig, Rv64BOp.cond, evalCommitStores, Nat.zero_add, Nat.add_zero]
  simp only [hp, hv, ha, decide_eq_true hm, ↓reduceIte, Bool.false_eq_true,
    show ((1 : Rv64Word) == 0) = false from rfl, show ((0 : Rv64Word) == 1) = false from rfl,
    evalStepRegionAux, evalPred, evalTerm, evalCommitStores, Nat.zero_add, Nat.add_zero]
  rfl

private theorem mapped_rx (mem : PhysMem) (h : mem 0x40000 = 0x4b) (sum mxr : Bool) :
    (walkOneStagePageTrace {sv39Spec with isUserMode := false, sumBit := sum, mxr, access := .fetch} 0x40000 mem 0).1 = some ⟨0,true,false,true⟩ := by
  rw [oneStage_agree _ _ (fun _ => 0x4b)]
  · cases sum <;> cases mxr <;> rfl
  · intro a ha
    have ha' : a ∈ [0x40000] := by cases sum <;> cases mxr <;> exact ha
    rw [List.mem_singleton.mp ha']
    exact h

private theorem mapped_rw (mem : PhysMem) (h : mem 0x40008 = 0x100000c7) (sum mxr : Bool) :
    (walkOneStagePageTrace {sv39Spec with isUserMode := false, sumBit := sum, mxr} 0x40000 mem 0x40000).1 = some ⟨trapStack,true,true,false⟩ := by
  rw [oneStage_agree _ _ (fun _ => 0x100000c7)]
  · cases sum <;> cases mxr <;> rfl
  · intro a ha
    have ha' : a ∈ [0x40008] := by cases sum <;> cases mxr <;> exact ha
    rw [List.mem_singleton.mp ha']
    exact h

private theorem fetch_row (v : rv64SailSig.Val) (pc : Rv64Word) (op : Rv64SailInstr)
    (hp : v.pc = pc) (hal : aligned4 pc = true) (hc : isCanonicalSv39Vaddr (UInt64.ofNat pc.toNat) = true)
    (hs : v.regs .priv = 1) (hv : v.regs .vBit = 0)
    (hr : v.mem.hostRoot = 0x40000) (hm : v.mem.phys 0x40000 = 0x4b)
    (hz : pc.toNat / 4096 % 2^27 = 0)
    (hd : readPhysBytes v.mem.phys (0 + pc.toNat % 4096) 4 = readPhysBytes
       (fun a => trapText[a/8]?.getD 0) pc.toNat 4)
    (ho : decodeRv64Word (UInt32.ofBitVec (lo32 (readPhysBytes
       (fun a => trapText[a/8]?.getD 0) pc.toNat 4))) = some op) :
    rv64UnifiedFetch v = some op := by
  have mode : accessMode v.regs =
      .host false ((v.regs .sstatus).getLsbD 18) ((v.regs .sstatus).getLsbD 19) := by
    rw [accessMode, hs, hv]; rfl
  simp only [rv64UnifiedFetch, rv64SailFetch, fetchPhysWord, translateExecAddr, hp,
    hal, hc, mode, hr, hz, mapped_rx _ hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hd, Option.bind_some, ho]

private theorem frame_addr (v : rv64SailSig.Val) (off : BitVec 12)
    (hs : v.regs .priv = 1) (hv : v.regs .vBit = 0)
    (hr : v.mem.hostRoot = 0x40000) (hm : v.mem.phys 0x40008 = 0x100000c7)
    (hp : readGpr v.regs 2 = 0x40000000)
    (hd : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    rv64SailTranslate v.mem (accessMode v.regs)
      (readGpr v.regs 2 + off.signExtend 64).toNat 8 =
        some (trapStack + off.toNat, ⟨trapStack,true,true,false⟩) := by
  have mode : accessMode v.regs =
      .host false ((v.regs .sstatus).getLsbD 18) ((v.regs .sstatus).getLsbD 19) := by
    rw [accessMode, hs, hv]; rfl
  have hz : ((0x40000000 : Rv64Word) + off.signExtend 64).toNat / 4096 % 2^27 = 0x40000 := by
    rcases hd with rfl|rfl|rfl|rfl <;> rfl
  simp only [rv64SailTranslate, hp, mode, hr, hz, mapped_rw _ hm]
  rcases hd with rfl|rfl|rfl|rfl <;> rfl

def trapFrame (v w : rv64SailSig.Val) : Prop :=
  (∀ q, q ≠ .priv → q ≠ .vBit → w.regs q = v.regs q) ∧
  (∀ a, a ∉ [trapStack, trapStack+8, trapStack+16, trapStack+24] →
    w.mem.phys a = v.mem.phys a) ∧
  { w.mem with phys := v.mem.phys } = v.mem

def trapDone (w : rv64SailSig.Val) : Prop :=
  w.pc = w.regs .sepc ∧ w.regs .priv = extractSstatusSpp (w.regs .sstatus) ∧
  w.regs .vBit = extractHstatusSpv (w.regs .hstatus) ∧
  (w.mem.phys trapStack).toBitVec = w.regs (.gpr 5) ∧
  (w.mem.phys (trapStack+8)).toBitVec = w.pc ∧
  (w.mem.phys (trapStack+16)).toBitVec = w.regs .scause ∧
  (w.mem.phys (trapStack+24)).toBitVec = w.regs .htval

-- The certificate checks the privilege, PTEs and current code after each store.
-- Keep intermediate PCs in normal form to avoid repeated reduction of the
-- accumulated XLEN additions inside later memory proofs.
local macro "fetchTrap " v:ident " at " pc:num : term =>
  `(fetch_row $v $pc _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

local macro "trapCell " v:ident " at " off:num : term =>
  `(frame_addr $v $off rfl rfl rfl rfl rfl (by decide))

theorem traps_rv64_run (ret : Rv64Word) (r : TrapBank) (m : Rv64SailMem) (k : Nat)
    (ha : aligned4 ret = true) :
    let v := trapStart ret r m k
    ∃ w, runStepList rv64UnifiedTable rv64UnifiedFetch trapRows v = some (w, trapTrace) ∧
      w.pc = ret ∧ w.meter = k ∧ trapFrame v w ∧ trapDone w := by
  intro v
  let a : rv64SailSig.Val := { swapSp v with pc := 4 }
  let b : rv64SailSig.Val := { spill a trapStack with pc := 8 }
  let c : rv64SailSig.Val := { csrStep b (writeGpr (writeRegRaw b.regs .sepc 0) 5 ret) with pc := 12 }
  let d : rv64SailSig.Val := { spill c (trapStack+8) with pc := 16 }
  let e : rv64SailSig.Val := { csrStep d (writeGpr d.regs 5 (r .scause)) with pc := 20 }
  let f : rv64SailSig.Val := { spill e (trapStack+16) with pc := 24 }
  let g : rv64SailSig.Val := { csrStep f (writeGpr f.regs 5 (r .htval)) with pc := 28 }
  let h : rv64SailSig.Val := { spill g (trapStack+24) with pc := 32 }
  let i : rv64SailSig.Val := { reload h (trapStack+8) with pc := 36 }
  let j : rv64SailSig.Val := { csrStep i (writeRegRaw i.regs .sepc ret) with pc := 40 }
  let l : rv64SailSig.Val := { reload j trapStack with pc := 44 }
  let u : rv64SailSig.Val := { swapSp l with pc := 48 }
  let w := returnHs u
  refine ⟨w, ?_, rfl, rfl, ⟨?_, ?_, rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · unfold trapRows trapTrace
    refine runStepList_cons _ _ (mid := a) rfl
      (fetchTrap v at 0)
      rfl rfl ?_
    refine runStepList_cons _ _ (mid := b) rfl
      (fetchTrap a at 4)
      (store_t0 a 0 trapStack ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 18) (Nat.le_add_left _ k))
        (trapCell a at 0)) rfl ?_
    refine runStepList_cons _ _ (mid := c) rfl
      (fetchTrap b at 8)
      rfl rfl ?_
    refine runStepList_cons _ _ (mid := d) rfl
      (fetchTrap c at 12)
      (store_t0 c 8 (trapStack+8) ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 15) (Nat.le_add_left _ k))
        (trapCell c at 8)) rfl ?_
    refine runStepList_cons _ _ (mid := e) rfl
      (fetchTrap d at 16)
      rfl rfl ?_
    refine runStepList_cons _ _ (mid := f) rfl
      (fetchTrap e at 20)
      (store_t0 e 16 (trapStack+16) ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 12) (Nat.le_add_left _ k))
        (trapCell e at 16)) rfl ?_
    refine runStepList_cons _ _ (mid := g) rfl
      (fetchTrap f at 24)
      rfl rfl ?_
    refine runStepList_cons _ _ (mid := h) rfl
      (fetchTrap g at 28)
      (store_t0 g 24 (trapStack+24) ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 9) (Nat.le_add_left _ k))
        (trapCell g at 24)) rfl ?_
    refine runStepList_cons _ _ (mid := i) rfl
      (fetchTrap h at 32)
      (load_t0 h 8 (trapStack+8) ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 7) (Nat.le_add_left _ k))
        (trapCell h at 8)) rfl ?_
    refine runStepList_cons _ _ (mid := j) rfl
      (fetchTrap i at 36)
      rfl rfl ?_
    refine runStepList_cons _ _ (mid := l) rfl
      (fetchTrap j at 40)
      (load_t0 j 0 trapStack ⟨rfl, by decide⟩ (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_left _ k))
        (trapCell j at 0)) rfl ?_
    refine runStepList_cons _ _ (mid := u) rfl
      (fetchTrap l at 44)
      rfl rfl ?_
    exact runStepList_cons _ _ rfl
      (fetchTrap u at 48)
      (return_hs u rfl rfl ha (Nat.le_add_left 1 k)) rfl rfl
  · intro q hp hv
    by_cases h2 : q = .gpr 2
    · subst q; rfl
    by_cases h5 : q = .gpr 5
    · subst q; rfl
    by_cases hs : q = .sscratch
    · subst q; rfl
    by_cases ht : q = .sepc
    · subst q; rfl
    simp [w, returnHs, u, swapSp, csrStep, l, reload, j, i, h, spill, g, f, e, d, c, b, a,
      writeGpr, writeRegRaw, hp, hv, h2, h5, hs, ht]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    change writeMem (writeMem (writeMem (writeMem v.mem.phys trapStack _)
      (trapStack+8) _) (trapStack+16) _) (trapStack+24) _ x = _
    simp only [writeMem, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ↓reduceIte]

def trapCc : CallingConv rv64SailSig where
  calleeSaved := [.sscratch, .sepc]
  scratchZero := []
  frameRel := fun _ => trapFrame
  frameRel_refl := fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  frameRel_trans := by
    rintro _ a b c ⟨ra,ma,ha⟩ ⟨rb,mb,hb⟩
    refine ⟨fun q hp hv => (rb q hp hv).trans (ra q hp hv),
      fun p h => (mb p h).trans (ma p h), ?_⟩
    exact (congrArg (fun m : Rv64SailMem => {m with phys := a.mem.phys}) hb).trans ha

def trapInput (ret : Rv64Word) : SemTypeSpec rv64SailSig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w =>
    (∃ r m k, v = trapStart ret r m k) ∧ (∃ r m k, w = trapStart ret r m k)
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h|h) <;> cases h

def trapOutput : SemTypeSpec rv64SailSig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w => trapDone v ∧ trapDone w
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h|h) <;> cases h

theorem traps_rv64_spec (ret : Rv64Word) (ha : aligned4 ret = true) :
    StagedBlockSpec rv64UnifiedTable rv64UnifiedFetch trapRows trapCc 0 ret
      True (trapInput ret) trapOutput ⟨13,6,2⟩ := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  rintro Δ frame total v w ⟨_,split,_,_,⟨⟨r,m,k,rfl⟩,⟨s,n,j,rfl⟩⟩,_⟩
  obtain ⟨a,ra,pa,_,fa,oa⟩ := traps_rv64_run ret r m k ha
  obtain ⟨b,rb,pb,_,fb,ob⟩ := traps_rv64_run ret s n j ha
  refine ⟨a,b,trapTrace,ra,rb,Nat.le_refl _,Nat.le_refl _,
    Δ,total,pa,pb,split,fa,fb,⟨oa,ob⟩,?_,?_⟩
  · intro q h
    change q ∈ [Rv64SailReg.sscratch, .sepc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;> exact ⟨fa.1 _ (by decide) (by decide),fb.1 _ (by decide) (by decide)⟩
  · intro q h; cases h

/-- Wipe the executable PTE's X bit or destroy the first instruction and
the same staged certificate rejects the image, with no ROM fallback. -/
theorem trap_rejects_changed_image :
    let v := trapStart 0 (fun _ => 0) { phys := fun _ => 0 } 0
    let check := fun a word => runStepList rv64UnifiedTable rv64UnifiedFetch trapRows
      {v with mem := {v.mem with phys := writeMem v.mem.phys a word}}
    check 0x40000 0x43 = none ∧ check 0 0 = none := by
  exact ⟨rfl, rfl⟩

theorem trap_distinct_inputs :
    let start := fun (secret : Rv64Word) => trapStart 0x8000
      (fun q => if q = .hstatus then 0x180 else if q = .sstatus then 0x100 else secret)
      {phys := fun _ => 0} 0
    (trapInput 0x8000).ViewRel .hole (start 1) (start 2) ∧
      (start 1).regs (.gpr 5) ≠ (start 2).regs (.gpr 5) ∧
      (∀ q, q ∈ trapCc.calleeSaved → (start 1).regs q = (start 2).regs q) := by
  intro start
  refine ⟨⟨⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩⟩, by decide +kernel, ?_⟩
  intro q h
  change q ∈ [Rv64SailReg.sscratch, .sepc] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl <;> rfl

end Aurora.Mounts.Rv64SailMount

namespace Aul4
open Aurora.Link Aurora.Mounts.MountSemBridge Aurora.Mounts.Rv64SailMount

/-- The static image ends at 52, while the dynamic exit is the supplied
aligned return address. The budget counts instructions, data accesses and
positive bindings respectively. -/
theorem aul4_assembled_trap_entry_exit_inhabits_semFn (ret : Rv64Word)
    (ha : aligned4 ret = true) :
    InhabitsSemFn rv64UnifiedTable trapCc 0 ret True (trapInput ret) trapOutput ⟨13,6,2⟩ :=
  stagedIsaBlock_inhabitsSemFn _ _ rv64UnifiedFetch_refines _ (traps_rv64_spec ret ha)

end Aul4
end
