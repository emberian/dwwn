module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.PageTablesAndExec
public import Aurora.Mounts.Rv64SailMount.MemFree

/-! # RV64 reflected step regions and soundness against reference execution -/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount
open Aurora.Core Aurora.Lift Aul4

/-! ### 4.1 `rv64SailSig : MachineSig` & Certified `rv64SailTable` -/

inductive Rv64SailOp1 where
  | vectorBase
  | add4
  | addImm12      (imm : BitVec 12)
  | addImm13      (imm : BitVec 13)
  | addImm21      (imm : BitVec 21)
  | addUimm       (imm : BitVec 20)
  | jalrTarget    (imm : BitVec 12)
  | iop           (op : Rv64IOp) (imm : BitVec 12)
  | sop           (op : Rv64SOp) (sh : BitVec 6)
  | sopW          (op : Rv64SOp) (sh : BitVec 5)
  | addiw         (imm : BitVec 12)
  | extractSpv
  | extractSpp
  deriving DecidableEq, Repr

inductive Rv64SailOp2 where
  | rop           (op : Rv64ROp)
  | rwop          (op : Rv64RWOp)
  | mop           (op : Rv64MOp)
  | mwop          (op : Rv64MWOp)
  | bitOr
  | ecallCause
  | setHstatSpv
  | setHstatSpvp
  | setSstatSpp
  deriving DecidableEq, Repr

inductive Rv64SailPredOp where
  | bop           (op : Rv64BOp)
  | testBit (bit : Nat)
  | aligned4Pred
  deriving DecidableEq, Repr

inductive Rv64LoadOp where
  | data (mode : Rv64AccessMode) (op : Rv64LOp)
  | check (mode : Rv64AccessMode) (kind : PageAccess) (bytes : Nat)

def accessAllowed (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess)
    (va n : Nat) : Bool :=
  match rv64SailTranslate m mode va n with
  | none => false
  | some (_, pt) => if kind == .store then pt.permW else pt.permR

/-- Translation result used by the privileged mux. No guest data are read
until the access and both stages of permission have been checked. -/
def probeStatus (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess)
    (va n : Nat) : Rv64Word :=
  if accessAllowed m mode kind va n then 0 else if gStageFault m mode kind va n then 2 else 1

/-- Concrete `Aurora.Lift.MachineSig` for full `Sail` `RV64IM+H` over `Aul4.walkTwoStage`. -/
abbrev rv64SailSig : Aurora.Lift.MachineSig where
  Reg        := Rv64SailReg
  Word       := Rv64Word
  Addr       := Rv64Word
  Mem        := Rv64SailMem
  Op1        := Rv64SailOp1
  Op2        := Rv64SailOp2
  PredOp     := Rv64SailPredOp
  LoadOp     := Rv64LoadOp
  StoreOp    := Rv64AccessMode × Rv64SWidth
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0#64
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := fun op w =>
    match op with
    | .vectorBase     => vectorBase w
    | .add4           => w + 4#64
    | .addImm12 imm   => w + imm.signExtend 64
    | .addImm13 imm   => w + imm.signExtend 64
    | .addImm21 imm   => w + imm.signExtend 64
    | .addUimm imm    => w + uimm imm
    | .jalrTarget imm => (w + imm.signExtend 64) &&& (~~~1#64)
    | .iop o imm      => o.eval w imm
    | .sop o sh       => o.eval w sh
    | .sopW o sh      => o.evalW w sh
    | .addiw imm      => addiwEval w imm
    | .extractSpv     => extractHstatusSpv w
    | .extractSpp     => extractSstatusSpp w
  evalOp2    := fun op a b =>
    match op with
    | .rop o        => o.eval a b
    | .rwop o       => o.eval a b
    | .mop o        => o.eval a b
    | .mwop o       => o.eval a b
    | .bitOr        => a ||| b
    | .ecallCause   => ecallCause a b
    | .setHstatSpv  => setHstatusSpv a b
    | .setHstatSpvp => setHstatusSpvp a b
    | .setSstatSpp  => setSstatusSpp a b
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .mop .div | .mop .divu | .mop .rem | .mop .remu
    | .mwop .divw | .mwop .divuw | .mwop .remw | .mwop .remuw => false
    | _ => true
  evalPred   := fun p a b =>
    match p with
    | .bop o        => o.cond a b
    | .testBit bit => a.getLsbD bit
    | .aligned4Pred => aligned4 a
  doitPred   := fun _ => true
  evalLoad   := fun op m addr =>
    match op with
    | .check mode kind bytes => some (probeStatus m mode kind addr.toNat bytes, [], 0)
    | .data mode lop =>
      match rv64SailTranslate m mode addr.toNat lop.bytes with
      | none => none
      | some (a, pt) =>
        if pt.permR then some (loadSubwordPhys lop m.phys a, [(BitVec.ofNat 64 a, lop.bytes)], 1)
        else none
  evalStore  := fun (mode, width) m addr val =>
    match rv64SailTranslate m mode addr.toNat width.bytes with
    | none => none
    | some (a, pt) =>
      if pt.permW then
        some ({ m with phys := storeSubwordPhys width m.phys a val },
          [(BitVec.ofNat 64 a, width.bytes)], 1)
      else none

/-- Read GPR `r` as a `StepTerm rv64SailSig` (`x0` hardwired to `.const 0#64`). -/
def gprTerm (r : Rv64Gpr) : StepTerm rv64SailSig :=
  if r == ⟨0, by decide⟩ then .const 0#64 else .reg (.gpr r)

/-- Conditional register write list skipping `x0`. -/
def gprWriteList (rd : Rv64Gpr) (val : StepTerm rv64SailSig) :
    List (Rv64SailReg × StepTerm rv64SailSig) :=
  if rd == ⟨0, by decide⟩ then [] else [(.gpr rd, val)]

/-- Generate active arms from the privilege and status bits of the entry snapshot. -/
def byFlag (r : Rv64SailReg) (p : Rv64SailPredOp) (w : Rv64Word)
    (k : Bool → StepRegion rv64SailSig Unit) : StepRegion rv64SailSig Unit :=
  .gammaMux (.cmp p (.reg r) (.const w)) (k true) (k false)

def accessRegion (rs1 : Rv64Gpr) (imm : BitVec 12)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit) : StepRegion rv64SailSig Unit :=
  .letVal .neg (.un (.addImm12 imm) (gprTerm rs1)) <|
    byFlag .priv (.bop .beq) 3 fun machine =>
    if machine then body .physical else
    byFlag .priv (.bop .beq) 0 fun user =>
    byFlag .sstatus (.testBit 19) 0 fun hmxr =>
    byFlag .vBit (.bop .beq) 1 fun guest =>
    if guest then
      byFlag .vsstatus (.testBit 18) 0 fun sum =>
      byFlag .vsstatus (.testBit 19) 0 fun mxr =>
      body (.guest user sum mxr hmxr)
    else byFlag .sstatus (.testBit 18) 0 fun sum => body (.host user sum hmxr)

def hsTrapRegion (cause tv ht target : StepTerm rv64SailSig) :
    StepRegion rv64SailSig Unit :=
  let h : StepTerm rv64SailSig := .bin .setHstatSpv (.reg .hstatus) (.reg .vBit)
  let h' : StepTerm rv64SailSig := .select (.bop .beq) (.reg .vBit) (.const 1#64)
    (.bin .setHstatSpvp h (.reg .priv)) h
  .commit [(.scause, cause), (.sepc, .pc), (.stval, tv), (.htval, ht),
    (.hstatus, h'), (.sstatus, .bin .setSstatSpp (.reg .sstatus) (.reg .priv)),
    (.vBit, .const 0#64), (.priv, .const 1#64)] [] 1 (.jump target)

def trapRegion (cause : StepTerm rv64SailSig) (tval htval : Rv64Word) :
    StepRegion rv64SailSig Unit :=
  hsTrapRegion cause (.const tval) (.const htval) (.reg .stvec)

def raiseRegion (cause : Nat) (tv : StepTerm rv64SailSig) (fallback : Nat) :
    StepRegion rv64SailSig Unit :=
  let c := StepTerm.const (Sig := rv64SailSig) (BitVec.ofNat 64 cause)
  let vs := StepTerm.un (Sig := rv64SailSig) .vectorBase (.reg .vstvec)
  let hs := StepTerm.un (Sig := rv64SailSig) .vectorBase (.reg .stvec)
  let noHandler := StepRegion.commit (Sig := rv64SailSig) (EnvReq := Unit) [] [] 0 (.fault fallback)
  byFlag .vBit (.bop .beq) 1 fun guest =>
  byFlag .hedeleg (.testBit cause) 0 fun delegated =>
  if (cause == 12 || cause == 13 || cause == 15) && guest && delegated then
    .gammaMux (.cmp (.bop .beq) vs (.const 0)) noHandler
      (.commit [(.vscause, c), (.vsepc, .pc), (.vstval, tv),
        (.vsstatus, .bin .setSstatSpp (.reg .vsstatus) (.reg .priv)),
        (.priv, .const 1)] [] 1 (.jump vs))
  else .gammaMux (.cmp (.bop .beq) hs (.const 0)) noHandler
    (hsTrapRegion c tv (.const 0) hs)

def checkedAccess (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat)
    (body : StepRegion rv64SailSig Unit) : StepRegion rv64SailSig Unit :=
  .letLoad .neg (.check mode kind n) (.bvar 0) <|
    .gammaMux (.cmp (.bop .beq) (.bvar 0) (.const 0)) body <|
      .gammaMux (.cmp (.bop .beq) (.bvar 0) (.const 2))
        (raiseRegion (accessCause mode kind true) (.bvar 1) faultMemAccess)
        (raiseRegion (accessCause mode kind false) (.bvar 1) faultMemAccess)

def csrRegion (rd rs : Rv64Gpr) (setBits : Bool) (csr : Rv64CsrId) : StepRegion rv64SailSig Unit :=
  let r := csrToReg csr
  let writes := if setBits && rs == 0 then [] else
    [(r, if setBits then .bin .bitOr (.reg r) (gprTerm rs) else gprTerm rs)]
  .commit (gprWriteList rd (.reg r) ++ writes) [] 1 (.jump (.un .add4 .pc))

def checkedCsrRegion (rd rs : Rv64Gpr) (setBits : Bool) (csr : Rv64CsrId) :
    StepRegion rv64SailSig Unit :=
  byFlag .priv (.bop .beq) 0 fun user =>
  if user then raiseRegion 2 (.const 0) 2 else
  byFlag .vBit (.bop .beq) 1 fun guest =>
  if guest then
    match guestCsr csr with
    | none => raiseRegion 22 (.const 0) 22
    | some dest => csrRegion rd rs setBits dest
  else csrRegion rd rs setBits csr

/-- A discarded M-extension result still executes. Retain its term in a
zero-commit binding so the DOIT flag observes division and remainder even
when the destination is x0. Other destinations keep the direct write. -/
def mResultRegion (rd : Rv64Gpr) (rhs : StepTerm rv64SailSig) : StepRegion rv64SailSig Unit :=
  if rd == ⟨0, by decide⟩ then
    .letVal .neg rhs (.commit [] [] 1 (.jump (.un .add4 .pc)))
  else .commit [(.gpr rd, rhs)] [] 1 (.jump (.un .add4 .pc))

/-- Full reflected `StepRegion` semantics for EVERY `Rv64SailInstr` constructor. -/
def rv64SailSem : Rv64SailInstr → StepRegion rv64SailSig Unit
  | .rtype op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.rop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .itype op rd rs1 imm =>
    .commit (gprWriteList rd (.un (.iop op imm) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .shiftiop op rd rs1 sh =>
    .commit (gprWriteList rd (.un (.sop op sh) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .rtypew op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.rwop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .shiftiwop op rd rs1 sh =>
    .commit (gprWriteList rd (.un (.sopW op sh) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .addiw rd rs1 imm =>
    .commit (gprWriteList rd (.un (.addiw imm) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .utype .lui rd imm =>
    .commit (gprWriteList rd (.const (uimm imm))) [] 1 (.jump (.un .add4 .pc))
  | .utype .auipc rd imm =>
    .commit (gprWriteList rd (.un (.addUimm imm) .pc)) [] 1 (.jump (.un .add4 .pc))
  | .mul op rd rs1 rs2 =>
    mResultRegion rd (.bin (.mop op) (gprTerm rs1) (gprTerm rs2))
  | .mulw op rd rs1 rs2 =>
    mResultRegion rd (.bin (.mwop op) (gprTerm rs1) (gprTerm rs2))
  | .load lop rd rs1 imm =>
    accessRegion rs1 imm fun mode =>
      checkedAccess mode .load lop.bytes <|
      .letLoad .pos (.data mode lop) (.bvar 1)
        (.commit (gprWriteList rd (.bvar 0)) [] 1 (.jump (.un .add4 .pc)))
  | .store width rs1 rs2 imm =>
    accessRegion rs1 imm fun mode =>
      checkedAccess mode .store width.bytes <|
      .commit [] [((mode, width), .bvar 1, gprTerm rs2)] 1 (.jump (.un .add4 .pc))
  | .branch op rs1 rs2 imm =>
    let tgt : StepTerm rv64SailSig := .un (.addImm13 imm) .pc
    .gammaMux (.cmp (.bop op) (gprTerm rs1) (gprTerm rs2))
      (.gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
        (.commit [] [] 1 (.jump tgt))
        (.commit [] [] 1 (.fault faultJumpMisaligned)))
      (.commit [] [] 1 (.jump (.un .add4 .pc)))
  | .jal rd imm =>
    let tgt : StepTerm rv64SailSig := .un (.addImm21 imm) .pc
    .gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
      (.commit (gprWriteList rd (.un .add4 .pc)) [] 1 (.jump tgt))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .jalr rd rs1 imm =>
    let tgt : StepTerm rv64SailSig := .un (.jalrTarget imm) (gprTerm rs1)
    .gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
      (.commit (gprWriteList rd (.un .add4 .pc)) [] 1 (.jump tgt))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .csrrw rd rs1 csr => checkedCsrRegion rd rs1 false csr
  | .csrrs rd rs1 csr => checkedCsrRegion rd rs1 true csr
  | .ecall => trapRegion (.bin .ecallCause (.reg .vBit) (.reg .priv)) 0 0
  | .vsToHsTrap cause tval htval => trapRegion (.const cause) tval htval
  | .sret =>
    byFlag .priv (.bop .beq) 0 fun user =>
    if user then raiseRegion 2 (.const 0) 2 else
    byFlag .vBit (.bop .beq) 1 fun guest =>
    if guest then
      byFlag .hstatus (.testBit 22) 0 fun vtsr =>
      if vtsr then raiseRegion 22 (.const 0) 22 else
      .gammaMux (.cmp .aligned4Pred (.reg .vsepc) (.const 0#64))
        (.commit [(.priv, .un .extractSpp (.reg .vsstatus))] [] 1 (.jump (.reg .vsepc)))
        (.commit [] [] 1 (.fault faultJumpMisaligned))
    else
    .gammaMux (.cmp .aligned4Pred (.reg .sepc) (.const 0#64))
      (.commit
        [ (.vBit, .un .extractSpv (.reg .hstatus)),
          (.priv, .un .extractSpp (.reg .sstatus)) ]
        [] 1 (.jump (.reg .sepc)))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .fence =>
    .commit [] [] 1 (.jump (.un .add4 .pc))

/-- Encode `Rv64SailState` into `rv64SailSig.Val` (normalizing `x0 = 0#64`). -/
def rv64SailEnc (s : Rv64SailState) : rv64SailSig.Val where
  pc    := s.pc
  regs  := normRegs s.regs
  mem   := s.mem
  meter := s.meter

private theorem normRegs_fixed (r : Rv64SailReg → Rv64Word) (hz : r (.gpr 0) = 0) :
    normRegs r = r := by
  funext q
  unfold normRegs
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    exact hz.symm
  · rfl

private theorem normRegs_idemp (regs : Rv64SailReg → Rv64Word) :
    normRegs (normRegs regs) = normRegs regs := normRegs_fixed _ rfl

private theorem writeGpr_zero (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    writeGpr regs r v (.gpr 0) = regs (.gpr 0) := by
  unfold writeGpr
  split
  · rfl
  · rename_i h
    have hn : Rv64SailReg.gpr 0 ≠ .gpr r := by
      intro he
      exact h (beq_iff_eq.mpr (Rv64SailReg.gpr.inj he).symm)
    simp only [decide_eq_true_eq, hn, ↓reduceIte]

private theorem normRegs_writeGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    normRegs (writeGpr (normRegs regs) r v) = writeGpr (normRegs regs) r v :=
  normRegs_fixed _ (writeGpr_zero _ _ _)

private theorem normRegs_writeGpr_after_csr (regs : Rv64SailReg → Rv64Word)
    (csr : Rv64CsrId) (rd : Rv64Gpr) (vCsr vRd : Rv64Word) :
    normRegs (writeGpr (writeRegRaw (normRegs regs) (csrToReg csr) vCsr) rd vRd) =
      writeGpr (writeRegRaw (normRegs regs) (csrToReg csr) vCsr) rd vRd := by
  apply normRegs_fixed
  rw [writeGpr_zero]
  cases csr <;> rfl

private theorem evalTerm_gprTerm (v : rv64SailSig.Val) (env : List Rv64Word) (r : Rv64Gpr) :
    evalTerm v env (gprTerm r) = readGpr v.regs r := by
  unfold gprTerm readGpr
  cases h : (r == ⟨0, by decide⟩) <;> rfl

private theorem eval_byFlag (v : rv64SailSig.Val) (env : List Rv64Word)
    (r : Rv64SailReg) (p : Rv64SailPredOp) (w : Rv64Word)
    (k : Bool → StepRegion rv64SailSig Unit) :
    evalStepRegionAux v env [] 0 0 true (byFlag r p w k) =
      evalStepRegionAux v env [] 0 0 true (k (rv64SailSig.evalPred p (v.regs r) w)) := by
  unfold byFlag
  rw [evalStepRegionAux]
  change (if rv64SailSig.evalPred p (v.regs r) w then
    evalStepRegionAux v env [] 0 0 true (k true)
    else evalStepRegionAux v env [] 0 0 true (k false)) = _
  cases rv64SailSig.evalPred p (v.regs r) w <;> rfl

private theorem eval_accessRegion (v : rv64SailSig.Val) (rs : Rv64Gpr) (imm : BitVec 12)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit) :
    evalStepRegion (accessRegion rs imm body) v =
      evalStepRegionAux v [readGpr v.regs rs + imm.signExtend 64] [] 0 0 true (body (accessMode v.regs)) := by
  have hd : termDoitSafe (gprTerm rs) = true := by unfold gprTerm; split <;> rfl
  have ht : evalTerm v [] (.un (.addImm12 imm) (gprTerm rs)) =
      readGpr v.regs rs + imm.signExtend 64 := by
    rw [evalTerm, evalTerm_gprTerm]
  unfold accessRegion evalStepRegion
  rw [evalStepRegionAux, ht]
  have hd' : termDoitSafe (StepTerm.un (Sig := rv64SailSig) (.addImm12 imm) (gprTerm rs)) =
      true := by rw [termDoitSafe, hd]; rfl
  rw [hd']
  have hp : polarityCommitCost .neg = 0 := rfl
  simp only [hp, Nat.add_zero, Bool.true_and]
  rw [eval_byFlag]
  unfold accessMode
  simp only [Rv64BOp.cond, show (3 : Rv64Word) = 3#64 from rfl]
  split
  · rfl
  · rw [eval_byFlag, eval_byFlag, eval_byFlag]
    simp only [Rv64BOp.cond, show (1 : Rv64Word) = 1#64 from rfl]
    split
    · rw [eval_byFlag, eval_byFlag]
    · rw [eval_byFlag]

/-- Installing the guest LUT changes no other field, including the host root. -/
def withLut (v : rv64SailSig.Val) (lut : TlbLut) : rv64SailSig.Val :=
  { v with mem := { v.mem with tlbOpt := some lut } }

def pageFailure (v : rv64SailSig.Val) (kind : PageAccess) (va n : Nat) :
    IsaStepOutcome rv64SailSig.Val Unit × IsaStepObs Rv64Word :=
  let g := gStageFault v.mem (accessMode v.regs) kind va n
  evalStepRegionAux v [if g then 2 else 1, BitVec.ofNat 64 va] [] 0 0 true
    (raiseRegion (accessCause (accessMode v.regs) kind g) (.bvar 1) faultMemAccess)

theorem pageFailure_next_lut (v : rv64SailSig.Val) (kind : PageAccess) (va n : Nat)
    (lut : TlbLut) (v' : rv64SailSig.Val) (obs : IsaStepObs Rv64Word)
    (h : pageFailure v kind va n = (.next v', obs)) :
    pageFailure (withLut v lut) kind va n = (.next (withLut v' lut), obs) ∧ v'.mem = v.mem := by
  let g := gStageFault v.mem (accessMode v.regs) kind va n
  have hf : isMemFreeRegion (raiseRegion (accessCause (accessMode v.regs) kind g) (.bvar 1)
      faultMemAccess) = true := by
    cases accessMode v.regs <;> cases kind <;> cases g <;> rfl
  obtain ⟨he, hm⟩ := evalStepRegionAux_memFree_agree v (withLut v lut) rfl rfl rfl
    _ hf [if g then 2 else 1, BitVec.ofNat 64 va] [] 0 0 true v' obs h
  refine ⟨?_, hm⟩
  unfold withLut
  rw [hm]
  exact he

private theorem eval_checkedAccess (v : rv64SailSig.Val) (kind : PageAccess) (va : Rv64Word) (n : Nat)
    (body : StepRegion rv64SailSig Unit) :
    evalStepRegionAux v [va] [] 0 0 true (checkedAccess (accessMode v.regs) kind n body) =
      if probeStatus v.mem (accessMode v.regs) kind va.toNat n == 0 then
        evalStepRegionAux v [0, va] [] 0 0 true body
      else pageFailure v kind va.toNat n := by
  let status := probeStatus v.mem (accessMode v.regs) kind va.toNat n
  change (if status == 0 then evalStepRegionAux v [status, va] [] 0 0 true body
    else if status == 2 then evalStepRegionAux v [status, va] [] 0 0 true
      (raiseRegion (accessCause (accessMode v.regs) kind true) (.bvar 1) faultMemAccess)
    else evalStepRegionAux v [status, va] [] 0 0 true
      (raiseRegion (accessCause (accessMode v.regs) kind false) (.bvar 1) faultMemAccess)) = _
  simp only [status, probeStatus, pageFailure, BitVec.ofNat_toNat]
  cases accessAllowed v.mem (accessMode v.regs) kind va.toNat n <;>
    cases gStageFault v.mem (accessMode v.regs) kind va.toNat n <;> rfl

theorem eval_load (v : rv64SailSig.Val) (op : Rv64LOp) (rd rs : Rv64Gpr) (imm : BitVec 12) :
    evalStepRegion (rv64SailSem (.load op rd rs imm)) v =
      let va := (readGpr v.regs rs + imm.signExtend 64).toNat
      let obs : IsaStepObs Rv64Word := { IsaStepObs.silent v.pc with committedCells := 1, stepCycles := 0 }
      match rv64SailTranslate v.mem (accessMode v.regs) va op.bytes with
      | none => pageFailure v .load va op.bytes
      | some (a, pt) =>
        if pt.permR then
          let obs := { obs with memAccesses := [(BitVec.ofNat 64 a, op.bytes)], stepCycles := 2 }
          if decide (2 ≤ v.meter) then
            (.next { v with
              pc := v.pc + 4
              regs := writeGpr v.regs rd (loadSubwordPhys op v.mem.phys a)
              meter := v.meter - 2 }, obs)
          else (.fault faultOutOfMeter, obs)
        else pageFailure v .load va op.bytes := by
  rw [rv64SailSem, eval_accessRegion, eval_checkedAccess]
  unfold probeStatus accessAllowed
  unfold gprWriteList writeGpr
  cases (rd == ⟨0, by decide⟩) <;>
    dsimp only [evalStepRegionAux, evalCommitStores, evalTerm, listGetD, rv64SailSig, id] <;>
    cases rv64SailTranslate v.mem (accessMode v.regs)
      (readGpr v.regs rs + imm.signExtend 64).toNat op.bytes with
    | none =>
      cases gStageFault v.mem (accessMode v.regs) .load
        (readGpr v.regs rs + imm.signExtend 64).toNat op.bytes <;> rfl
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      cases gStageFault v.mem (accessMode v.regs) .load
        (readGpr v.regs rs + imm.signExtend 64).toNat op.bytes <;>
      cases hr : pt.permR <;> cases hm : decide (2 ≤ v.meter) <;>
        simp only [Nat.zero_add, Nat.add_zero, hr, hm, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem eval_store (v : rv64SailSig.Val) (w : Rv64SWidth) (rs rt : Rv64Gpr) (imm : BitVec 12) :
    evalStepRegion (rv64SailSem (.store w rs rt imm)) v =
      let va := (readGpr v.regs rs + imm.signExtend 64).toNat
      let obs : IsaStepObs Rv64Word := { IsaStepObs.silent v.pc with stepCycles := 0 }
      match rv64SailTranslate v.mem (accessMode v.regs) va w.bytes with
      | none => pageFailure v .store va w.bytes
      | some (a, pt) =>
        if pt.permW then
          let obs := { obs with memAccesses := [(BitVec.ofNat 64 a, w.bytes)], stepCycles := 2, writeCount := 1 }
          if decide (2 ≤ v.meter) then
            let phys := storeSubwordPhys w v.mem.phys a (readGpr v.regs rt)
            (.next { v with pc := v.pc + 4, mem := { v.mem with phys }, meter := v.meter - 2 }, obs)
          else (.fault faultOutOfMeter, obs)
        else pageFailure v .store va w.bytes := by
  rw [rv64SailSem, eval_accessRegion, eval_checkedAccess]
  unfold probeStatus accessAllowed
  have hd : termDoitSafe (gprTerm rt) = true := by unfold gprTerm; split <;> rfl
  simp only [evalStepRegionAux, evalCommitStores, evalTerm_gprTerm, evalTerm, listGetD, hd]
  dsimp only [rv64SailSig, id]
  cases rv64SailTranslate v.mem (accessMode v.regs)
    (readGpr v.regs rs + imm.signExtend 64).toNat w.bytes with
  | none =>
    cases gStageFault v.mem (accessMode v.regs) .store
      (readGpr v.regs rs + imm.signExtend 64).toNat w.bytes <;> rfl
  | some pair =>
    obtain ⟨a, pt⟩ := pair
    cases gStageFault v.mem (accessMode v.regs) .store
      (readGpr v.regs rs + imm.signExtend 64).toNat w.bytes <;>
    cases hr : pt.permW <;> cases hm : decide (2 ≤ v.meter) <;>
      simp only [Nat.zero_add, Nat.add_zero, hr, hm, ↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem trap_sound (s : Rv64SailState) (cause : StepTerm rv64SailSig) (tv ht : Rv64Word) :
    (enterHs s (evalTerm (rv64SailEnc s) [] cause) tv ht).mapState rv64SailEnc =
      (evalStepRegion (trapRegion cause tv ht) (rv64SailEnc s)).1 := by
  dsimp only [enterHs, enterHsAt, trapRegion, hsTrapRegion, evalStepRegion, evalStepRegionAux, evalCommitStores, rv64SailEnc]
  cases decide (1 ≤ s.meter) with
  | false => rfl
  | true =>
    apply congrArg IsaStepOutcome.next
    apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig) (s.regs .stvec) r s.mem (s.meter - 1))
    exact normRegs_fixed _ rfl


private theorem raise_sound (s : Rv64SailState) (env : List Rv64Word)
    (cause : Nat) (tv : StepTerm rv64SailSig) (fallback : Nat) :
    (enterTrap s cause (evalTerm (rv64SailEnc s) env tv) fallback).mapState rv64SailEnc =
      (evalStepRegionAux (rv64SailEnc s) env [] 0 0 true (raiseRegion cause tv fallback)).1 := by
  unfold raiseRegion enterTrap
  rw [eval_byFlag, eval_byFlag]
  have hd : ((cause == 12 || cause == 13 || cause == 15) &&
      rv64SailSig.evalPred (.bop .beq) ((rv64SailEnc s).regs .vBit) 1 &&
      rv64SailSig.evalPred (.testBit cause) ((rv64SailEnc s).regs .hedeleg) 0) =
      delegatePage s.regs cause := rfl
  simp only [hd]
  cases delegatePage s.regs cause <;>
    simp only [Bool.false_eq_true, ↓reduceIte, evalStepRegionAux, hsTrapRegion, evalPred,
      evalTerm, rv64SailSig, rv64SailEnc, Rv64BOp.cond, evalCommitStores, enterHsAt,
      Nat.zero_add, Nat.add_zero, decide_eq_true (Nat.zero_le s.meter)]
  · change (if vectorBase (s.regs .stvec) == 0 then _ else _ :
      IsaStepOutcome Rv64SailState Unit).mapState rv64SailEnc =
      (if vectorBase (s.regs .stvec) == 0 then _ else _ :
        IsaStepOutcome rv64SailSig.Val Unit × IsaStepObs Rv64Word).1
    cases vectorBase (s.regs .stvec) == 0 <;> cases decide (1 ≤ s.meter) <;>
      first | rfl | skip
    apply congrArg IsaStepOutcome.next
    apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig)
      (vectorBase (s.regs .stvec)) r s.mem (s.meter - 1))
    exact normRegs_fixed _ rfl
  · change (if vectorBase (s.regs .vstvec) == 0 then _ else _ :
      IsaStepOutcome Rv64SailState Unit).mapState rv64SailEnc =
      (if vectorBase (s.regs .vstvec) == 0 then _ else _ :
        IsaStepOutcome rv64SailSig.Val Unit × IsaStepObs Rv64Word).1
    cases vectorBase (s.regs .vstvec) == 0 <;> cases decide (1 ≤ s.meter) <;>
      first | rfl | skip
    apply congrArg IsaStepOutcome.next
    apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig)
      (vectorBase (s.regs .vstvec)) r s.mem (s.meter - 1))
    exact normRegs_fixed _ rfl

private theorem page_sound (s : Rv64SailState) (kind : PageAccess) (va n : Nat) :
    (pageTrap s kind va n).mapState rv64SailEnc =
      (pageFailure (rv64SailEnc s) kind va n).1 :=
  raise_sound s [if gStageFault s.mem (accessMode (normRegs s.regs)) kind va n then 2 else 1,
    BitVec.ofNat 64 va] _ (.bvar 1) faultMemAccess

private theorem csr_sound (s : Rv64SailState) (rd rs : Rv64Gpr) (setBits : Bool) (csr : Rv64CsrId) :
    (csrExec s rd rs setBits csr).mapState rv64SailEnc =
      (evalStepRegion (csrRegion rd rs setBits csr) (rv64SailEnc s)).1 := by
  cases hm : decide (1 ≤ s.meter) <;> cases hr : (rd == ⟨0, by decide⟩) <;>
    cases hz : (setBits && rs == 0) <;>
    simp only [csrExec, csrRegion, evalStepRegion, evalStepRegionAux,
      evalCommitStores, gprWriteList, hr, hz, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append, List.map, evalTerm, rv64SailEnc, hm,
      IsaStepOutcome.mapState, normRegs_writeGpr_after_csr, normRegs_writeGpr] <;>
    cases setBits <;> first | rfl | (simp only [evalTerm, evalTerm_gprTerm, writeGpr, hr, ↓reduceIte, Bool.false_eq_true]; rfl)

private theorem checkedCsr_sound (s : Rv64SailState) (rd rs : Rv64Gpr) (setBits : Bool)
    (csr : Rv64CsrId) :
    (checkedCsr s rd rs setBits csr).mapState rv64SailEnc =
      (evalStepRegion (checkedCsrRegion rd rs setBits csr) (rv64SailEnc s)).1 := by
  unfold checkedCsr checkedCsrRegion evalStepRegion
  rw [eval_byFlag]
  have h : rv64SailSig.evalPred (.bop .beq) ((rv64SailEnc s).regs .priv) 0 =
      (s.regs .priv == 0) := rfl
  rw [h]
  cases (s.regs .priv == 0) with
  | true => exact raise_sound s [] 2 (.const 0) 2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_byFlag]
    have hv : rv64SailSig.evalPred (.bop .beq) ((rv64SailEnc s).regs .vBit) 1 =
        (s.regs .vBit == 1) := rfl
    rw [hv]
    cases (s.regs .vBit == 1) with
    | false => exact csr_sound s rd rs setBits csr
    | true =>
      cases guestCsr csr with
      | none => exact raise_sound s [] 22 (.const 0) 22
      | some c => exact csr_sound s rd rs setBits c

private theorem sret_sound (s : Rv64SailState) :
    (rv64SailRefExec s .sret).mapState rv64SailEnc =
      (evalStepRegion (rv64SailSem .sret) (rv64SailEnc s)).1 := by
  rw [rv64SailRefExec, rv64SailSem]
  unfold evalStepRegion
  rw [eval_byFlag]
  have h : rv64SailSig.evalPred (.bop .beq) ((rv64SailEnc s).regs .priv) 0 =
      (s.regs .priv == 0) := rfl
  rw [h]
  cases (s.regs .priv == 0) with
  | true => exact raise_sound s [] 2 (.const 0) 2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_byFlag]
    have hv : rv64SailSig.evalPred (.bop .beq) ((rv64SailEnc s).regs .vBit) 1 =
        (s.regs .vBit == 1) := rfl
    rw [hv]
    cases (s.regs .vBit == 1) with
    | true =>
      simp only [↓reduceIte]
      rw [eval_byFlag]
      have ht : rv64SailSig.evalPred (.testBit 22) ((rv64SailEnc s).regs .hstatus) 0 =
          (s.regs .hstatus).getLsbD 22 := rfl
      rw [ht]
      cases (s.regs .hstatus).getLsbD 22 with
      | true => exact raise_sound s [] 22 (.const 0) 22
      | false =>
        cases ha : aligned4 (normRegs s.regs .vsepc) <;> cases hm : decide (1 ≤ s.meter) <;>
          simp only [evalStepRegionAux, evalPred, evalTerm, evalCommitStores,
            rv64SailEnc, rv64SailSig, ha, hm, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add, Nat.add_zero, IsaStepOutcome.mapState]
        apply congrArg IsaStepOutcome.next
        apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig)
          (s.regs .vsepc) r s.mem (s.meter - 1))
        exact normRegs_fixed _ rfl
    | false =>
      cases ha : aligned4 (normRegs s.regs .sepc) <;> cases hm : decide (1 ≤ s.meter) <;>
        simp only [evalStepRegionAux, evalPred, evalTerm, evalCommitStores,
          rv64SailEnc, rv64SailSig, ha, hm, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add, Nat.add_zero, IsaStepOutcome.mapState]
      apply congrArg IsaStepOutcome.next
      apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig) (s.regs .sepc) r s.mem (s.meter - 1))
      exact normRegs_fixed _ rfl

set_option maxHeartbeats 800000 in
private theorem rv64SailExec_sound (s : Rv64SailState) (op : Rv64SailInstr) :
    (rv64SailRefExec s op).mapState rv64SailEnc =
      (evalStepRegion (rv64SailSem op) (rv64SailEnc s)).1 := by
  cases op with
  | load lop rd rs imm =>
    rw [eval_load]
    dsimp only [rv64SailRefExec, rv64SailEnc]
    cases rv64SailTranslate s.mem (accessMode (normRegs s.regs))
      (readGpr (normRegs s.regs) rs + imm.signExtend 64).toNat lop.bytes with
    | none => exact page_sound s .load _ _
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      dsimp only
      cases pt.permR
      · exact page_sound s .load _ _
      simp only [↓reduceIte]
      (repeat' split) <;>
        simp only [IsaStepOutcome.mapState, rv64SailEnc,
          normRegs_writeGpr] <;> first | rfl | contradiction
  | store w rs rt imm =>
    rw [eval_store]
    dsimp only [rv64SailRefExec, rv64SailEnc]
    cases rv64SailTranslate s.mem (accessMode (normRegs s.regs))
      (readGpr (normRegs s.regs) rs + imm.signExtend 64).toNat w.bytes with
    | none => exact page_sound s .store _ _
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      dsimp only
      cases pt.permW
      · exact page_sound s .store _ _
      simp only [↓reduceIte]
      (repeat' split) <;>
        simp only [IsaStepOutcome.mapState, rv64SailEnc,
          normRegs_idemp] <;> first | rfl | contradiction
  | ecall => exact trap_sound s (.bin .ecallCause (.reg .vBit) (.reg .priv)) 0 0
  | vsToHsTrap cause tv ht => exact trap_sound s (.const cause) tv ht
  | csrrw rd rs csr => exact checkedCsr_sound s rd rs false csr
  | csrrs rd rs csr => exact checkedCsr_sound s rd rs true csr
  | sret => exact sret_sound s
  | branch _ _ _ _ | fence =>
    simp only [rv64SailRefExec, rv64SailSem, evalStepRegion, evalStepRegionAux,
      evalCommitStores, evalTerm, evalPred, evalTerm_gprTerm, rv64SailEnc, List.map, updateRegs,
      rv64SailSig, id, Nat.zero_add, Nat.add_zero]
    (repeat' split) <;>
      simp only [IsaStepOutcome.mapState, rv64SailEnc, normRegs_idemp] <;> first | rfl | contradiction
  | rtype _ rd _ _ | itype _ rd _ _ | shiftiop _ rd _ _ | rtypew _ rd _ _
  | shiftiwop _ rd _ _ | addiw rd _ _ | utype _ rd _ | mul _ rd _ _
  | mulw _ rd _ _ | jal rd _ | jalr rd _ _ =>
    first | cases ‹Rv64UOp› | skip
    all_goals
      cases hr : (rd == ⟨0, by decide⟩) <;>
      simp only [rv64SailRefExec, rv64SailSem, evalStepRegion, evalStepRegionAux,
        evalCommitStores, gprWriteList, mResultRegion, evalTerm, evalPred, evalTerm_gprTerm,
        rv64SailEnc, hr, Bool.false_eq_true, ↓reduceIte, List.map, rv64SailSig, id,
        Nat.zero_add, Nat.add_zero] <;>
      (repeat' split) <;>
      simp only [IsaStepOutcome.mapState, rv64SailEnc, normRegs_writeGpr] <;>
      first | rfl | (simp only [writeGpr, hr, ↓reduceIte, Bool.false_eq_true]; rfl)

def rv64SailTable : Aurora.Lift.Table rv64SailMachine rv64SailSig where
  enc := rv64SailEnc
  sem := rv64SailSem
  sound := by
    intro s op h
    change rv64SailFetch s = some op at h
    change (rv64SailRefStep s).mapState rv64SailEnc = _
    unfold rv64SailRefStep
    rw [h]
    exact rv64SailExec_sound s op

/-- The leakage flag follows the selected M operation independently of
the register destination and available budget. -/
theorem rv64Sail_m_result_preserves_doit (v : rv64SailSig.Val) (rd a b : Rv64Gpr)
    (op : Rv64SailOp2) (hu : rv64SailSig.doitOp2 op = false) :
    (evalStepRegion (mResultRegion rd (.bin op (gprTerm a) (gprTerm b))) v).2.isDoitSafe = false := by
  have ht : termDoitSafe (StepTerm.bin op (gprTerm a) (gprTerm b)) = false := by
    rw [termDoitSafe, hu]
    rfl
  unfold mResultRegion evalStepRegion
  split <;> dsimp only [evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero] <;>
    cases decide (1 ≤ v.meter) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, ht,
      Bool.false_and, Bool.true_and]

theorem rv64Sail_discarded_division_not_clean (v : rv64SailSig.Val) (a b : Rv64Gpr) :
    AllObsClean [(evalStepRegion (rv64SailTable.sem (.mul .div 0 a b)) v).2] = false ∧
    AllObsClean [(evalStepRegion (rv64SailTable.sem (.mulw .remuw 0 a b)) v).2] = false := by
  simp only [AllObsClean, List.all_cons, IsaStepObs.isClean, rv64SailTable, rv64SailSem,
    rv64Sail_m_result_preserves_doit v 0 a b (.mop .div) rfl,
    rv64Sail_m_result_preserves_doit v 0 a b (.mwop .remuw) rfl, Bool.false_and, and_self]

end Aurora.Mounts.Rv64SailMount
end
