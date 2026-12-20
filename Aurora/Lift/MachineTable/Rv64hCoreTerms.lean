module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Rv64hTable

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aul4

private theorem bv64_or_eq_and_not_xor (a b : BitVec 64) :
    Aurora.Core.Syntax.bvXor (Aurora.Core.Syntax.bvAnd a (~~~b)) b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Aurora.Core.Syntax.bvXor, Aurora.Core.Syntax.bvAnd,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv64_add_self_eq_shl1 (a : BitVec 64) :
    BitVec.add a a = a <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  change (a + a).toNat = (a <<< 1).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem u64_add_toBitVec (a b : UInt64) :
    (a + b).toBitVec = BitVec.add a.toBitVec b.toBitVec :=
  rfl

/-! ### 7.1 Genuine Translator `compileStepToCoreTerm` & `compileStepToCoreTerm_sound` -/

open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv
  Expr Term RegWriteBatch BvBinOp evalExpr evalSem mkEntryVal splitDeltaEnv
  applyRegUpdates evalRegWriteBatch listNodupNat regWriteIds)

theorem splitOmegaCtx_env :
    (n : Nat) → (δ : DeltaEnv (omegaCtx n)) →
    splitDeltaEnv (splitOmegaCtx n) δ = (δ, δ)
  | 0, .nil => rfl
  | n + 1, .cons v rest => by
    have ih := splitOmegaCtx_env n rest
    change (let (v₁, v₂) :=
              @Aurora.Core.Syntax.splitEntryVal stdAlgSig (.word 64) .omega .omega .omega .pub
                (by decide) (by decide) v
            let (e₁, e₂) := splitDeltaEnv (splitOmegaCtx n) rest
            (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) =
      (DeltaEnv.cons v rest, DeltaEnv.cons v rest)
    rw [ih]
    rfl

/-- Iterated doubling expression computing `e <<< k` via pure `BvBinOp.add`. -/
@[expose] def exprShlBy {Φ} (n : Nat) : Nat →
    Expr stdAlgSig Φ (omegaCtx n) (.word 64) .pub →
    Expr stdAlgSig Φ (omegaCtx n) (.word 64) .pub
  | 0, e => e
  | k + 1, e =>
    let prev := exprShlBy n k e
    .bvBin .add (splitOmegaCtx n) prev prev

private theorem bv64_shiftLeft_zero (x : BitVec 64) : x = BitVec.shiftLeft x 0 := by
  apply BitVec.eq_of_toNat_eq
  change x.toNat = (x <<< 0).toNat
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
  exact (Nat.mod_eq_of_lt x.isLt).symm

private theorem bv64_shiftLeft_succ (x : BitVec 64) (k : Nat) :
    BitVec.add (BitVec.shiftLeft x k) (BitVec.shiftLeft x k) = BitVec.shiftLeft x (k + 1) := by
  rw [bv64_add_self_eq_shl1]
  apply BitVec.eq_of_toNat_eq
  change ((x <<< k) <<< 1).toNat = (x <<< (k + 1)).toNat
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

private theorem evalExpr_exprShlBy {Φ} (φ : PhiEnv Φ) (n : Nat) (δ : DeltaEnv (omegaCtx n))
    (e : Expr stdAlgSig Φ (omegaCtx n) (.word 64) .pub) :
    (k : Nat) →
    evalExpr φ δ (exprShlBy n k e) = BitVec.shiftLeft (evalExpr φ δ e) k
  | 0 => bv64_shiftLeft_zero (evalExpr φ δ e)
  | k + 1 => by
    simp only [exprShlBy, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin,
      evalExpr_exprShlBy φ n δ e k]
    exact bv64_shiftLeft_succ (evalExpr φ δ e) k

/- Helpers for the validated fragment. Clients enter through
`compileStepOpen` or `compileStepToCoreTerm`, which check every arm. -/
namespace Lowering

/-- Direct expression translator from `StepTerm rv64hSig` into `Aurora.Core.Syntax.Expr`
over `omegaCtx (17 + envDepth)` (slots `0 .. envDepth-1` hold `let`-bound values; slots
`envDepth + 0 .. envDepth + 16` hold the entry snapshot of all 17 `Rv64hReg`s). -/
@[expose] def compileStepTerm {Φ} (entryPc : BitVec 64) (envDepth : Nat) :
    StepTerm rv64hSig → Expr stdAlgSig Φ (omegaCtx (17 + envDepth)) (.word 64) .pub
  | .reg r =>
    .deltaVar (deltaVarOmega (17 + envDepth) ((rv64hRegSlot r).val + envDepth)
      (Nat.add_lt_add_right (rv64hRegSlot r).isLt envDepth))
  | .pc =>
    .litWord entryPc (unusedOmegaCtx (17 + envDepth))
  | .const w =>
    .litWord w.toBitVec (unusedOmegaCtx (17 + envDepth))
  | .bvar idx =>
    if h : idx < envDepth then
      .deltaVar (deltaVarOmega (17 + envDepth) idx (Nat.lt_of_lt_of_le h (Nat.le_add_left envDepth 17)))
    else
      .litWord 0#64 (unusedOmegaCtx (17 + envDepth))
  | .un op a =>
    let n := 17 + envDepth
    match op with
    | .add4 =>
      .bvBin .add (splitOmegaCtx n) (compileStepTerm entryPc envDepth a)
        (.litWord 4#64 (unusedOmegaCtx n))
    | .addImm imm =>
      .bvBin .add (splitOmegaCtx n) (compileStepTerm entryPc envDepth a)
        (.litWord (BitVec.ofNat 64 imm) (unusedOmegaCtx n))
    | .shl shamt =>
      exprShlBy n (shamt % 64) (compileStepTerm entryPc envDepth a)
    | .setSppBit =>
      .bvBin .bitXor (splitOmegaCtx n)
        (.bvBin .bitAnd (splitOmegaCtx n)
          (compileStepTerm entryPc envDepth a)
          (.litWord (~~~0x100#64) (unusedOmegaCtx n)))
        (.litWord 0x100#64 (unusedOmegaCtx n))
    | .shr2 =>
      match a with
      | .const w => .litWord (u64Shr2 w).toBitVec (unusedOmegaCtx n)
      | _ => .litWord 0#64 (unusedOmegaCtx n)
    | .extractSppBit | .extractSpv | .popStatus =>
      .litWord 0#64 (unusedOmegaCtx n)
  | .bin op a b =>
    let n := 17 + envDepth
    let ea := compileStepTerm entryPc envDepth a
    let eb := compileStepTerm entryPc envDepth b
    match op with
    | .add         => .bvBin .add (splitOmegaCtx n) ea eb
    | .bitXor      => .bvBin .bitXor (splitOmegaCtx n) ea eb
    | .bitAnd      => .bvBin .bitAnd (splitOmegaCtx n) ea eb
    | .udivVarTime => .litWord 0#64 (unusedOmegaCtx n)
  | .select _ _ _ t₁ _ =>
    compileStepTerm entryPc envDepth t₁

/-- Predicate translator compiling `StepPred rv64hSig` into nested `Aurora.Core.Syntax.Term.gammaMux`
trees using native `.bvUlt` comparisons (`a = b ↔ ¬(a < b) ∧ ¬(b < a)`). -/
@[expose] def compileStepPred {Φ} (entryPc : BitVec 64) (envDepth : Nat) :
    StepPred rv64hSig →
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub →
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub →
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub
  | .litBool b, thenBr, elseBr =>
    .gammaMux (secCond := .pub) (splitOmegaCtx (17 + envDepth))
      (.litBool (sec := .pub) b (unusedOmegaCtx (17 + envDepth))) thenBr elseBr
  | .cmp .eqWord a b, thenBr, elseBr =>
    let n := 17 + envDepth
    let ea := compileStepTerm entryPc envDepth a
    let eb := compileStepTerm entryPc envDepth b
    .gammaMux (splitOmegaCtx n) (.bvUlt (splitOmegaCtx n) ea eb) elseBr
      (.gammaMux (splitOmegaCtx n) (.bvUlt (splitOmegaCtx n) eb ea) elseBr thenBr)
  | .cmp .neWord a b, thenBr, elseBr =>
    let n := 17 + envDepth
    let ea := compileStepTerm entryPc envDepth a
    let eb := compileStepTerm entryPc envDepth b
    .gammaMux (splitOmegaCtx n) (.bvUlt (splitOmegaCtx n) ea eb) thenBr
      (.gammaMux (splitOmegaCtx n) (.bvUlt (splitOmegaCtx n) eb ea) thenBr elseBr)
  | .pnot p, thenBr, elseBr =>
    compileStepPred entryPc envDepth p elseBr thenBr
  | .pand p q, thenBr, elseBr =>
    compileStepPred entryPc envDepth p
      (compileStepPred entryPc envDepth q thenBr elseBr) elseBr
  | .por p q, thenBr, elseBr =>
    compileStepPred entryPc envDepth p
      thenBr (compileStepPred entryPc envDepth q thenBr elseBr)

/-- Compile simultaneous RV64-H register writes into an `Aurora.Core.Syntax.RegWriteBatch`. -/
@[expose] def compileRegWrites {Φ} (entryPc : BitVec 64) (envDepth : Nat) :
    List (Rv64hReg × StepTerm rv64hSig) →
    RegWriteBatch stdAlgSig Φ (omegaCtx (17 + envDepth))
  | [] => .nil (unusedOmegaCtx (17 + envDepth))
  | (r, rhs) :: rest =>
    .cons (rv64hRegId r) (splitOmegaCtx (17 + envDepth))
      (compileStepTerm entryPc envDepth rhs)
      (compileRegWrites entryPc envDepth rest)

/-- Space 0 is physical memory. The runtime exposes readable guest words in
space 1 and the writable guest-to-physical address map in space 2. -/
@[expose] def loadSpace : Rv64hLoadOp → Nat
  | .phys64 => 0
  | .guestTwoStage64 => 1

@[expose] def capFailure {Φ} (n : Nat) : Term stdAlgSig Φ (omegaCtx n) 0 0 .unit .pub :=
  .specCapCheck 1 1 (splitOmegaCtx n)
    (.litCap ⟨0, 0, 0, 0, 0⟩ (unusedOmegaCtx n))
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx n)))

@[expose] def compileStores {Φ} (entryPc : BitVec 64) (envDepth : Nat) :
    List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig) →
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub
  | [] => .ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx _))
  | [(.phys64, addrT, valT)] =>
    let n := 17 + envDepth
    .memStore 0 .b8 (splitOmegaCtx n) (splitOmegaCtx n)
      (.wordToAddr (compileStepTerm entryPc envDepth addrT))
      (compileStepTerm entryPc envDepth valT) (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx n)))
  | [(.guestTwoStage64, addrT, valT)] =>
    let n := 17 + envDepth
    .letPhi (a := .word 64) (splitOmegaCtx n)
      (.memLoad 2 .b8 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n)
        (.wordToAddr (compileStepTerm entryPc envDepth addrT))
        (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl (unusedOmegaCtx n)))))
      (.memStore 0 .b8 (splitOmegaCtx n) (splitOmegaCtx n)
        (.wordToAddr (.phiVar (.here rfl) (unusedOmegaCtx n)))
        (compileStepTerm entryPc envDepth valT) (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx n))))
  | _ :: _ :: _ => capFailure (17 + envDepth)

@[expose] def lowerValue {Φ} (entryPc : BitVec 64) (envDepth : Nat)
    (pol : SysDPolarity) (rhs : StepTerm rv64hSig)
    (body : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + (envDepth + 1))) 0 0 .unit .pub) :
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub :=
    let n := 17 + envDepth
    let eRhs := compileStepTerm entryPc envDepth rhs
    match pol with
    | .pos =>
      .letPhi (splitOmegaCtx n)
        (.shiftCommit .localProver 0x504f5300 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n) eRhs
          (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here rfl rfl (unusedOmegaCtx n))))))
        (.letNeed (a := .word 64) .omega (by decide) (splitOmegaCtx n)
          (.phiVar (.here rfl) (unusedOmegaCtx n))
          body)
    | .neg | .need | .coneed =>
      .letNeed (a := .word 64) .omega (by decide) (splitOmegaCtx n) eRhs
        body

@[expose] def lowerLoad {Φ} (entryPc : BitVec 64) (envDepth : Nat)
    (pol : SysDPolarity) (lop : Rv64hLoadOp) (addrT : StepTerm rv64hSig)
    (body : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + (envDepth + 1))) 0 0 .unit .pub) :
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub :=
    let n := 17 + envDepth
    match pol with
    | .pos =>
      .memLoad (loadSpace lop) .b8 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n)
        (.wordToAddr (compileStepTerm entryPc envDepth addrT))
        (.letPhi (splitOmegaCtx (n + 1))
          (.shiftCommit .localProver 0x4c4f4144 .omega ⟨by decide, by decide⟩
            (splitOmegaCtx (n + 1))
            (.deltaVar (deltaVarOmega (n + 1) 0 (Nat.zero_lt_succ n)))
            (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here rfl rfl (unusedOmegaCtx (n + 1)))))))
          body)
    | .neg | .need | .coneed =>
      .memLoad (loadSpace lop) .b8 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n)
        (.wordToAddr (compileStepTerm entryPc envDepth addrT))
        body

@[expose] def lowerRegisterCommit {Φ} (entryPc : BitVec 64) (envDepth : Nat)
    (writes : List (Rv64hReg × StepTerm rv64hSig))
    (next : NextCtrl rv64hSig Unit) :
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub :=
    let n := 17 + envDepth
    let pcExpr : Option (Expr stdAlgSig Φ (omegaCtx n) .addr .pub) :=
      match next with
      | .jump tgt => some (.wordToAddr (compileStepTerm entryPc envDepth tgt))
      | _ => none
    .parCommit (splitOmegaCtx n) (splitOmegaCtx n)
      (compileRegWrites entryPc envDepth writes) pcExpr (fun _ => unusedOmegaCtx n)
      (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx n)))

/-- Validate the write set at admission and run the only fallible effect
first. The register batch and next PC still use the entry snapshot. In
particular an exhausted physical store cannot publish a partial commit. -/
@[expose] def lowerCommit {Φ} (entryPc : BitVec 64) (envDepth : Nat)
    (writes : List (Rv64hReg × StepTerm rv64hSig))
    (stores : List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig))
    (next : NextCtrl rv64hSig Unit) :
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub :=
  match stores with
  | [] => lowerRegisterCommit entryPc envDepth writes next
  | _ :: _ =>
    .letPhi (a := .unit) (splitOmegaCtx (17 + envDepth))
      (compileStores entryPc envDepth stores)
      (lowerRegisterCommit entryPc envDepth writes next)

/-- Spaces 3 and 4 carry read and write permission independently of the
payload. A zero word or physical address zero can be a valid result. The
check runs before the payload load, transcript addition or PC/register commit. -/
@[expose] def guestGuard {Φ} (entryPc : BitVec 64) (d space : Nat)
    (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + d)) 0 0 .unit .pub) :
    Term stdAlgSig Φ (omegaCtx (17 + d)) 0 0 .unit .pub :=
  let n := 17 + d
  .letPhi (a := .word 64) (splitOmegaCtx n)
    (.memLoad space .b8 .omega ⟨by decide, by decide⟩ (splitOmegaCtx n)
      (.wordToAddr (compileStepTerm entryPc d addr))
      (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl (unusedOmegaCtx n)))))
    (.gammaMux (secCond := .pub) (splitOmegaCtx n)
      (.bvUlt (splitOmegaCtx n) (.litWord 0#64 (unusedOmegaCtx n))
        (.phiVar (.here rfl) (unusedOmegaCtx n))) pass (capFailure n))

@[expose] def guardLoad {Φ} (entryPc : BitVec 64) (d : Nat)
    (lop : Rv64hLoadOp) (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + d)) 0 0 .unit .pub) :
    Term stdAlgSig Φ (omegaCtx (17 + d)) 0 0 .unit .pub :=
  match lop with
  | .phys64 => pass
  | .guestTwoStage64 => guestGuard entryPc d 3 addr pass

@[expose] def guardStores {Φ} (entryPc : BitVec 64) (d : Nat)
    (ss : List (Rv64hStoreOp × StepTerm rv64hSig × StepTerm rv64hSig))
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + d)) 0 0 .unit .pub) :
    Term stdAlgSig Φ (omegaCtx (17 + d)) 0 0 .unit .pub :=
  match ss with
  | [(.guestTwoStage64, addr, _)] => guestGuard entryPc d 4 addr pass
  | _ => pass

/-- Inner `StepRegion → Aurora.Core.Syntax.Term` compiler over `omegaCtx (17 + envDepth)`.
Respects `SysDPolarity`: `.pos` emits `.shiftCommit` (absorbing into the Fiat-Shamir transcript),
whereas `.neg`/`.need`/`.coneed` emit zero-commitment `.letNeed` bindings. -/
@[expose] def compileStepRegionAux {Φ} (entryPc : BitVec 64)
    :
    (envDepth : Nat) → StepRegion rv64hSig Unit →
    Term stdAlgSig Φ (omegaCtx (17 + envDepth)) 0 0 .unit .pub
  | d, .letVal pol t b =>
    lowerValue entryPc d pol t (fun {Ψ} => compileStepRegionAux (Φ := Ψ) entryPc (d + 1) b)
  | d, .letLoad pol op addr b =>
    guardLoad entryPc d op addr (fun {Ω} =>
      lowerLoad (Φ := Ω) entryPc d pol op addr
        (fun {Ψ} => compileStepRegionAux (Φ := Ψ) entryPc (d + 1) b))
  | d, .specCapCheck guard b =>
    compileStepPred entryPc d guard (compileStepRegionAux entryPc d b) (capFailure (17 + d))
  | d, .gammaMux guard t f =>
    compileStepPred entryPc d guard (compileStepRegionAux entryPc d t) (compileStepRegionAux entryPc d f)
  | d, .commit ws ss _ next =>
    guardStores entryPc d ss (fun {Ω} => lowerCommit (Φ := Ω) entryPc d ws ss next)

end Lowering

open Lowering

/-- Snapshot prologue loading all 17 `Rv64hReg`s from `Aurora.Core.Syntax.MachineState` into
`omegaCtx 17` (in reverse slot order so slot `0` = `.a0` ... slot `16` = `.hstatus`). -/
@[expose] def loadRv64hSnapshotPrologue {Φ}
    (body : Term stdAlgSig Φ (omegaCtx 17) 0 0 .unit .pub) :
    Term stdAlgSig Φ [] 0 0 .unit .pub :=
  .readReg (rv64hRegId .hstatus)  .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .vsepc)    .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .vstvec)   .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .htval)    .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .stval)    .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .scause)   .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .sepc)     .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .stvec)    .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .vsstatus) .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .sstatus)  .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .vBit)     .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .priv)     .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .t1)       .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .t0)       .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .a2)       .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .a1)       .omega ⟨by decide, by decide⟩ <|
  .readReg (rv64hRegId .a0)       .omega ⟨by decide, by decide⟩ <|
  body

/-- State correspondence relating an `rv64hSig.Val` machine state to `Aurora.Core.Syntax.MachineState`. -/
@[expose] def CoreStateRel (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState) : Prop :=
  st.pc = BitVec.ofNat 64 v.pc ∧
  (∀ r : Rv64hReg, st.regs (rv64hRegId r) = (v.regs r).toBitVec) ∧
  (∀ a : Nat, a < 2 ^ 64 → st.mem 0 (BitVec.ofNat 64 a) = (v.mem.phys a).toBitVec)

/-- Syntactic lowerability condition for `StepTerm rv64hSig` into `Aurora.Core.Syntax.Expr`. -/
@[expose] def CoreLowerableTerm : StepTerm rv64hSig → Bool
  | .reg _ | .pc | .const _ | .bvar _ => true
  | .un .add4 a | .un (.addImm _) a | .un (.shl _) a | .un .setSppBit a => CoreLowerableTerm a
  | .un .shr2 (.const _) => true
  | .un .shr2 _ | .un .extractSppBit _ | .un .extractSpv _ | .un .popStatus _ => false
  | .bin .add a b | .bin .bitXor a b | .bin .bitAnd a b => CoreLowerableTerm a && CoreLowerableTerm b
  | .bin .udivVarTime _ _ => false
  | .select _ _ _ _ _ => false

/-- Syntactic lowerability condition for `StepPred rv64hSig`. -/
@[expose] def CoreLowerablePred : StepPred rv64hSig → Bool
  | .litBool _ => true
  | .cmp _ a b => CoreLowerableTerm a && CoreLowerableTerm b
  | .pnot p => CoreLowerablePred p
  | .pand p q | .por p q => CoreLowerablePred p && CoreLowerablePred q

/-- Check every arm before emitting code, including inactive branches and the PC expression. -/
@[expose] def CoreLowerableRegion : StepRegion rv64hSig Unit → Bool
  | .letVal _ t b | .letLoad _ _ t b => CoreLowerableTerm t && CoreLowerableRegion b
  | .specCapCheck g b => CoreLowerablePred g && CoreLowerableRegion b
  | .gammaMux g t f => CoreLowerablePred g && CoreLowerableRegion t && CoreLowerableRegion f
  | .commit ws ss _ (.jump t) =>
    listNodupNat (ws.map (fun p => rv64hRegId p.1)) &&
    ws.all (fun p => CoreLowerableTerm p.2) &&
    ss.all (fun p => CoreLowerableTerm p.2.1 && CoreLowerableTerm p.2.2) &&
    decide (ss.length ≤ 1) && CoreLowerableTerm t
  | .commit _ _ _ _ => false

abbrev CoreStep := Term stdAlgSig [] [] 0 0 .unit .pub

/-- The code address is static. All registers, next-PC targets and memory
operands are read or computed at execution time. -/
@[expose] def compileStepOpen {Φ} (entryPc : BitVec 64)
    (reg : StepRegion rv64hSig Unit) : Option (Term stdAlgSig Φ [] 0 0 .unit .pub) :=
  if CoreLowerableRegion reg then
    some (loadRv64hSnapshotPrologue (compileStepRegionAux entryPc 0 reg))
  else none

@[expose] def compileStepToCoreTerm (entryPc : BitVec 64)
    (reg : StepRegion rv64hSig Unit) : Option CoreStep := compileStepOpen entryPc reg

/-- A translation must allow the requested direction. A writable address
also has to fit in the target physical address space without truncation. -/
@[expose] def guestPermission (mem : Rv64hMem) (va : Nat) (write : Bool) : BitVec 64 :=
  match rv64hTranslateGuest mem va with
  | none => 0
  | some (pa, pt) =>
    if (if write then pt.permW && decide (pa < 2^64) else pt.permR) then 1 else 0

/-- Runtime view invariant at step entry. Validity is total, including
unmapped and permission-denied translations. Payloads matter only on success. -/
structure GuestMemoryView (v : rv64hSig.Val) (mem : Nat → BitVec 64 → BitVec 64) : Prop where
  readOK : ∀ va : UInt64, mem 3 va.toBitVec = guestPermission v.mem va.toNat false
  writeOK : ∀ va : UInt64, mem 4 va.toBitVec = guestPermission v.mem va.toNat true
  data : ∀ (va : UInt64) pa pt, rv64hTranslateGuest v.mem va.toNat = some (pa, pt) →
    (pt.permR = true → mem 1 va.toBitVec = (v.mem.phys pa).toBitVec) ∧
    (pt.permW = true → pa < 2^64 ∧ mem 2 va.toBitVec = BitVec.ofNat 64 pa)

abbrev CoreGuestView (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState) :=
  GuestMemoryView v st.mem

/-- Refresh the payload and permission views on entry, including after
a preceding store to a page table. Space 0 remains physical memory. -/
@[expose] def withGuestViews (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState) :
    Aurora.Core.Syntax.MachineState :=
  { st with mem := fun space addr =>
    match space with
    | 1 | 2 =>
      match rv64hTranslateGuest v.mem addr.toNat with
      | some (pa, pt) =>
        if space == 1 then
          if pt.permR then (v.mem.phys pa).toBitVec else 0
        else if pt.permW then BitVec.ofNat 64 pa else 0
      | none => 0
    | 3 => guestPermission v.mem addr.toNat false
    | 4 => guestPermission v.mem addr.toNat true
    | _ => st.mem space addr }

theorem withGuestViews_sound (v : rv64hSig.Val) (st : Aurora.Core.Syntax.MachineState)
    (hb : ∀ (va : UInt64) pa pt, rv64hTranslateGuest v.mem va.toNat = some (pa, pt) →
      pt.permW = true → pa < 2^64) : CoreGuestView v (withGuestViews v st) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro va pa pt ht
  have he : rv64hTranslateGuest v.mem va.toBitVec.toNat = some (pa, pt) := ht
  constructor
  · intro hr
    dsimp only [withGuestViews]
    rw [he]
    simp only [hr, ↓reduceIte]
    rfl
  · intro hw
    refine ⟨hb va pa pt ht hw, ?_⟩
    dsimp only [withGuestViews]
    rw [he]
    simp only [hw, ↓reduceIte]
    rfl

/-- Snapshot `DeltaEnv (omegaCtx 17)` storing all 17 `Rv64hReg` values from `v`. -/
@[expose] def rv64hSnapEnv (v : rv64hSig.Val) : DeltaEnv (omegaCtx 17) :=
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .a0).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .a1).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .a2).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .t0).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .t1).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .priv).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .vBit).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .sstatus).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .vsstatus).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .stvec).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .sepc).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .scause).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .stval).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .htval).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .vstvec).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .vsepc).toBitVec) <|
  .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (v.regs .hstatus).toBitVec) <|
  .nil

/-- Prepend `env : List UInt64` onto `rv64hSnapEnv v` to form `DeltaEnv (omegaCtx (17 + env.length))`. -/
@[expose] def mkCoreDeltaEnv (v : rv64hSig.Val) :
    (env : List UInt64) → DeltaEnv (omegaCtx (17 + env.length))
  | [] => rv64hSnapEnv v
  | w :: rest =>
    .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega w.toBitVec)
      (mkCoreDeltaEnv v rest)

private theorem lookupDelta_rv64hSnapEnv (v : rv64hSig.Val) (r : Rv64hReg) :
    Aurora.Core.Syntax.lookupDelta (rv64hSnapEnv v)
      (deltaVarOmega 17 (rv64hRegSlot r).val (rv64hRegSlot r).isLt) =
    (v.regs r).toBitVec := by
  cases r <;> rfl

private theorem lookupDelta_mkCoreDeltaEnv_reg (v : rv64hSig.Val) (r : Rv64hReg) :
    (env : List UInt64) →
    Aurora.Core.Syntax.lookupDelta (mkCoreDeltaEnv v env)
      (deltaVarOmega (17 + env.length) ((rv64hRegSlot r).val + env.length)
        (Nat.add_lt_add_right (rv64hRegSlot r).isLt env.length)) =
    (v.regs r).toBitVec
  | [] => lookupDelta_rv64hSnapEnv v r
  | _ :: rest => lookupDelta_mkCoreDeltaEnv_reg v r rest

private theorem lookupDelta_mkCoreDeltaEnv_bvar (v : rv64hSig.Val) :
    (env : List UInt64) → (idx : Nat) → (h : idx < env.length) →
    Aurora.Core.Syntax.lookupDelta (mkCoreDeltaEnv v env)
      (deltaVarOmega (17 + env.length) idx (Nat.lt_of_lt_of_le h (Nat.le_add_left env.length 17))) =
    (listGetD env idx 0).toBitVec
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rest, idx + 1, h => lookupDelta_mkCoreDeltaEnv_bvar v rest idx (Nat.lt_of_succ_lt_succ h)

private theorem listGetD_eq_default_of_ge {α : Type} (d : α) :
    (xs : List α) → (idx : Nat) → ¬ (idx < xs.length) → listGetD xs idx d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd (Nat.zero_lt_succ _) h
  | _ :: rest, idx + 1, h =>
    listGetD_eq_default_of_ge d rest idx (fun hlt => h (Nat.succ_lt_succ hlt))

theorem compileStepTerm_sound {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64) :
    (t : StepTerm rv64hSig) → CoreLowerableTerm t →
    evalExpr φ (mkCoreDeltaEnv v env) (compileStepTerm (BitVec.ofNat 64 v.pc) env.length t) =
      (evalTerm v env t).toBitVec
  | .reg r, _ => lookupDelta_mkCoreDeltaEnv_reg v r env
  | .pc, _ => rfl
  | .const _, _ => rfl
  | .bvar idx, _ => by
    unfold compileStepTerm
    split
    · rename_i h
      exact lookupDelta_mkCoreDeltaEnv_bvar v env idx h
    · rename_i h
      simp only [evalExpr, evalTerm, rv64hSig, listGetD_eq_default_of_ge 0 env idx h]
      rfl
  | .un op a, hLow => by
    cases op with
    | add4 =>
      have ih := compileStepTerm_sound φ v env a hLow
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin, ih]
      rfl
    | addImm imm =>
      have ih := compileStepTerm_sound φ v env a hLow
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin, ih]
      rfl
    | shl shamt =>
      have ih := compileStepTerm_sound φ v env a hLow
      simp only [compileStepTerm, evalExpr_exprShlBy, ih]
      rfl
    | setSppBit =>
      have ih := compileStepTerm_sound φ v env a hLow
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin_bitXor,
        Aurora.Core.Syntax.evalBvBin_bitAnd, ih, bv64_or_eq_and_not_xor]
      rfl
    | shr2 =>
      cases a with
      | const w => rfl
      | reg _ | pc | bvar _ | un _ _ | bin _ _ _ | select _ _ _ _ _ => cases hLow
    | extractSppBit | extractSpv | popStatus => cases hLow
  | .bin op a b, hLow => by
    cases op with
    | add =>
      have iha := compileStepTerm_sound φ v env a (Bool.and_eq_true_iff.mp hLow).1
      have ihb := compileStepTerm_sound φ v env b (Bool.and_eq_true_iff.mp hLow).2
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin, iha, ihb]
      rfl
    | bitXor =>
      have iha := compileStepTerm_sound φ v env a (Bool.and_eq_true_iff.mp hLow).1
      have ihb := compileStepTerm_sound φ v env b (Bool.and_eq_true_iff.mp hLow).2
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin_bitXor, iha, ihb]
      rfl
    | bitAnd =>
      have iha := compileStepTerm_sound φ v env a (Bool.and_eq_true_iff.mp hLow).1
      have ihb := compileStepTerm_sound φ v env b (Bool.and_eq_true_iff.mp hLow).2
      simp only [compileStepTerm, evalExpr, splitOmegaCtx_env, Aurora.Core.Syntax.evalBvBin_bitAnd, iha, ihb]
      rfl
    | udivVarTime => cases hLow
  | .select _ _ _ _ _, hLow => by cases hLow

theorem compileStepPred_sound {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState) :
    (p : StepPred rv64hSig) → CoreLowerablePred p →
    (thenBr elseBr : Term stdAlgSig Φ (omegaCtx (17 + env.length)) 0 0 .unit .pub) →
    (evalSem φ (mkCoreDeltaEnv v env) st
      (compileStepPred (BitVec.ofNat 64 v.pc) env.length p thenBr elseBr)).1 =
    (if evalPred v env p then
      (evalSem φ (mkCoreDeltaEnv v env) st thenBr).1
    else
      (evalSem φ (mkCoreDeltaEnv v env) st elseBr).1)
  | .litBool b, _, thenBr, elseBr => by
    cases b <;> simp only [compileStepPred, evalSem, splitOmegaCtx_env, evalExpr, evalPred] <;> rfl
  | .cmp op a b, hLow, thenBr, elseBr => by
    have iha := compileStepTerm_sound φ v env a (Bool.and_eq_true_iff.mp hLow).1
    have ihb := compileStepTerm_sound φ v env b (Bool.and_eq_true_iff.mp hLow).2
    cases op with
    | eqWord =>
      simp only [compileStepPred, evalSem, splitOmegaCtx_env, evalExpr, iha, ihb, evalPred, rv64hSig,
        BitVec.ult]
      by_cases hlt1 : (evalTerm v env a).toBitVec.toNat < (evalTerm v env b).toBitVec.toNat
      · have hne : (evalTerm v env a).toNat ≠ (evalTerm v env b).toNat := Nat.ne_of_lt hlt1
        simp only [hlt1, hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt2 : (evalTerm v env b).toBitVec.toNat < (evalTerm v env a).toBitVec.toNat
        · have hne : (evalTerm v env a).toNat ≠ (evalTerm v env b).toNat := (Nat.ne_of_lt hlt2).symm
          simp only [hlt2, hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        · have heq : (evalTerm v env a).toNat = (evalTerm v env b).toNat := by
            change (evalTerm v env a).toBitVec.toNat = (evalTerm v env b).toBitVec.toNat
            omega
          simp only [hlt2, heq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    | neWord =>
      simp only [compileStepPred, evalSem, splitOmegaCtx_env, evalExpr, iha, ihb, evalPred, rv64hSig,
        BitVec.ult]
      by_cases hlt1 : (evalTerm v env a).toBitVec.toNat < (evalTerm v env b).toBitVec.toNat
      · have hne : decide ((evalTerm v env a).toNat ≠ (evalTerm v env b).toNat) = true :=
          decide_eq_true (Nat.ne_of_lt hlt1)
        simp only [hlt1, decide_true, hne, ↓reduceIte]
      · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt2 : (evalTerm v env b).toBitVec.toNat < (evalTerm v env a).toBitVec.toNat
        · have hne : decide ((evalTerm v env a).toNat ≠ (evalTerm v env b).toNat) = true :=
            decide_eq_true (Nat.ne_of_lt hlt2).symm
          simp only [hlt2, decide_true, hne, ↓reduceIte]
        · have heq : (evalTerm v env a).toNat = (evalTerm v env b).toNat := by
            change (evalTerm v env a).toBitVec.toNat = (evalTerm v env b).toBitVec.toNat
            omega
          simp only [hlt2, heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  | .pnot p, hLow, thenBr, elseBr => by
    rw [compileStepPred, compileStepPred_sound φ v env st p hLow elseBr thenBr]
    cases hP : evalPred v env p <;> simp only [evalPred, hP, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
  | .pand p q, hLow, thenBr, elseBr => by
    rw [compileStepPred, compileStepPred_sound φ v env st p (Bool.and_eq_true_iff.mp hLow).1 _ elseBr]
    cases hP : evalPred v env p with
    | false => simp only [evalPred, hP, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte, evalPred, hP, Bool.true_and]
      exact compileStepPred_sound φ v env st q (Bool.and_eq_true_iff.mp hLow).2 thenBr elseBr
  | .por p q, hLow, thenBr, elseBr => by
    rw [compileStepPred, compileStepPred_sound φ v env st p (Bool.and_eq_true_iff.mp hLow).1 thenBr _]
    cases hP : evalPred v env p with
    | true => simp only [evalPred, hP, Bool.true_or, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPred, hP, Bool.false_or]
      exact compileStepPred_sound φ v env st q (Bool.and_eq_true_iff.mp hLow).2 thenBr elseBr

theorem regWriteIds_compileRegWrites {Φ} (entryPc : BitVec 64) (envDepth : Nat) :
    (writes : List (Rv64hReg × StepTerm rv64hSig)) →
    regWriteIds (compileRegWrites (Φ := Φ) entryPc envDepth writes) =
      writes.map (fun p => rv64hRegId p.1)
  | [] => rfl
  | (_, _) :: rest => congrArg (List.cons _) (regWriteIds_compileRegWrites entryPc envDepth rest)

theorem evalRegWriteBatch_compileRegWrites {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val)
    (env : List UInt64) :
    (writes : List (Rv64hReg × StepTerm rv64hSig)) →
    (∀ p, p ∈ writes → CoreLowerableTerm p.2) →
    evalRegWriteBatch φ (mkCoreDeltaEnv v env)
      (compileRegWrites (BitVec.ofNat 64 v.pc) env.length writes) =
    writes.map (fun p => (rv64hRegId p.1, (evalTerm v env p.2).toBitVec))
  | [], _ => rfl
  | (r, rhs) :: rest, hLow => by
    have hHead := compileStepTerm_sound φ v env rhs (hLow (r, rhs) (.head _))
    have hTail := evalRegWriteBatch_compileRegWrites φ v env rest (fun p hp => hLow p (.tail _ hp))
    simp only [compileRegWrites, evalRegWriteBatch, splitOmegaCtx_env, hHead, hTail, List.map]

theorem applyRegUpdates_matches_updateRegs (baseCore : Nat → BitVec 64)
    (baseRv : Rv64hReg → UInt64)
    (hBase : ∀ r : Rv64hReg, baseCore (rv64hRegId r) = (baseRv r).toBitVec)
    (q : Rv64hReg) :
    (writes : List (Rv64hReg × UInt64)) →
    applyRegUpdates baseCore (writes.map (fun p => (rv64hRegId p.1, p.2.toBitVec))) (rv64hRegId q) =
      (updateRegs rv64hSig baseRv writes q).toBitVec
  | [] => hBase q
  | (r, w) :: rest => by
    have ih := applyRegUpdates_matches_updateRegs baseCore baseRv hBase q rest
    simp only [List.map, applyRegUpdates, updateRegs, rv64hSig]
    by_cases hEq : q = r
    · subst hEq
      simp only [beq_self_eq_true, decide_true, ↓reduceIte]
    · have hIdNe : rv64hRegId q ≠ rv64hRegId r := fun h => hEq (rv64hRegId_injective h)
      have hBeqF : (rv64hRegId q == rv64hRegId r) = false := beq_false_of_ne hIdNe
      simp only [hBeqF, hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- One validity word is read for guest memory. Physical reads need none. -/
@[expose] def loadProbeCost : Rv64hLoadOp → Nat
  | .phys64 => 0
  | .guestTwoStage64 => 1

/-- Upper bound on core memory accesses, including permission probes. -/
@[expose] def regionCoreMemOps : StepRegion rv64hSig Unit → Nat
  | .letVal _ _ body => regionCoreMemOps body
  | .letLoad _ op _ body => loadProbeCost op + 1 + regionCoreMemOps body
  | .specCapCheck _ body => regionCoreMemOps body
  | .gammaMux _ t f => Nat.max (regionCoreMemOps t) (regionCoreMemOps f)
  | .commit _ stores _ _ =>
    match stores with
    | [] => 0
    | [(.phys64, _, _)] => 1
    | _ => 3

theorem guestGuard_pass {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState) (space : Nat) (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + env.length)) 0 0 .unit .pub)
    (ha : CoreLowerableTerm addr) (hm : 0 < st.meter)
    (hv : st.mem space (evalTerm v env addr).toBitVec = 1) :
    (evalSem φ (mkCoreDeltaEnv v env) st
      (guestGuard (BitVec.ofNat 64 v.pc) env.length space addr pass)).1 =
    (evalSem (PhiEnv.cons (ty := .word 64) (sec := .pub) 1#64 φ) (mkCoreDeltaEnv v env)
      { st with meter := st.meter - 1 } pass).1 := by
  have hz := beq_false_of_ne (Nat.ne_of_gt hm)
  simp only [guestGuard, evalSem, splitOmegaCtx_env, hz, Bool.false_eq_true, ↓reduceIte,
    evalExpr, compileStepTerm_sound φ v env addr ha, hv] <;> rfl

theorem guestGuard_denied {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState) (space : Nat) (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + env.length)) 0 0 .unit .pub)
    (ha : CoreLowerableTerm addr)
    (hv : st.mem space (evalTerm v env addr).toBitVec = 0) :
    evalSem φ (mkCoreDeltaEnv v env) st
      (guestGuard (BitVec.ofNat 64 v.pc) env.length space addr pass) =
      if st.meter == 0 then (.trapped .outOfMeter st, .empty)
      else (.trapped .capFault { st with meter := st.meter - 1 },
        { Aurora.Prelude.StepObs.empty with
          memAccesses := [⟨space, (evalTerm v env addr).toBitVec, 8, false⟩] }) := by
  cases hz : st.meter == 0 with
  | true => simp only [guestGuard, evalSem, hz, ↓reduceIte]
  | false =>
    simp only [guestGuard, evalSem, splitOmegaCtx_env, hz, Bool.false_eq_true, ↓reduceIte,
      evalExpr, compileStepTerm_sound φ v env addr ha, hv] <;> rfl

theorem guestGuard_fail {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState) (space : Nat) (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + env.length)) 0 0 .unit .pub)
    (ha : CoreLowerableTerm addr) (hm : 0 < st.meter)
    (hv : st.mem space (evalTerm v env addr).toBitVec = 0) :
    (evalSem φ (mkCoreDeltaEnv v env) st
      (guestGuard (BitVec.ofNat 64 v.pc) env.length space addr pass)).1 =
      .trapped .capFault { st with meter := st.meter - 1 } := by
  rw [guestGuard_denied φ v env st space addr pass ha hv, beq_false_of_ne (Nat.ne_of_gt hm)]
  rfl

/-- The guard may add a public binding and charge one probe. The memory
and register snapshot are unchanged when the data read begins. -/
theorem guardLoad_pass {Φ} (φ : PhiEnv Φ) (v : rv64hSig.Val) (env : List UInt64)
    (st : Aurora.Core.Syntax.MachineState) (lop : Rv64hLoadOp) (addr : StepTerm rv64hSig)
    (pass : ∀ {Ψ}, Term stdAlgSig Ψ (omegaCtx (17 + env.length)) 0 0 .unit .pub)
    (ha : CoreLowerableTerm addr) (hm : 0 < st.meter)
    (hv : lop = .guestTwoStage64 → st.mem 3 (evalTerm v env addr).toBitVec = 1) :
    ∃ (Ψ : List (Aurora.Core.Syntax.Ty stdAlgSig × Aurora.Core.Syntax.SecrecyLabel)) (ψ : PhiEnv Ψ),
      (evalSem φ (mkCoreDeltaEnv v env) st
        (guardLoad (BitVec.ofNat 64 v.pc) env.length lop addr pass)).1 =
      (evalSem ψ (mkCoreDeltaEnv v env)
        { st with meter := st.meter - loadProbeCost lop } pass).1 := by
  cases lop with
  | phys64 => exact ⟨_, φ, rfl⟩
  | guestTwoStage64 =>
    exact ⟨_, PhiEnv.cons (ty := .word 64) (sec := .pub) 1#64 φ,
      guestGuard_pass φ v env st 3 addr pass ha hm (hv rfl)⟩

end Aurora.Lift

end
