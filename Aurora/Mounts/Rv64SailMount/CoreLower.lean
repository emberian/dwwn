module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.CoreMemory

/-!
# Lowering step regions of the byte-decoded RV64 table to Core terms

`lowerStep` compiles a `StepRegion rv64SailSig Unit` into a closed
`Aurora.Core.Syntax.Term`. `lowerStep_sound` relates the term to the region for
every machine valuation: a successful step is a Core run with the same program
counter, registers and memory bytes, and an architectural fault is a Core
capability trap that leaves all three alone.

`sem_lowerable_iff` says which instructions have a lowering: all of them except
the four division and remainder operators and the three high products, in both
their 64-bit and 32-bit forms. Loads and stores of every width go byte by byte
through space 0. In machine mode nothing else is assumed. Under translation the
term asks the MMU spaces of `CoreMemory` for each access, and the caller must
have refreshed them for the current memory (`PortsAt`), because the term does
not walk page tables itself.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Core Aurora.Lift Aul4
open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv PhiVar
  Expr Term RegWriteBatch BvBinOp evalExpr evalSem mkEntryVal splitDeltaEnv lookupPhi
  applyRegUpdates evalRegWriteBatch listNodupNat regWriteIds MachineState)
open Core

/-! ## Register numbering -/

/-- Core register number of an architectural register. `x0 .. x31` keep their
numbers; the privilege state and CSRs follow. -/
def sailRegIdx : Rv64SailReg → Nat
  | .gpr r => r.val
  | .priv => 32 | .vBit => 33 | .sstatus => 34 | .hstatus => 35 | .vsstatus => 36
  | .stvec => 37 | .sepc => 38 | .scause => 39 | .stval => 40 | .sscratch => 41
  | .vsscratch => 42 | .vscause => 43 | .vstval => 44 | .hgatp => 45 | .hedeleg => 46
  | .htval => 47 | .vstvec => 48 | .vsepc => 49

def sailRegOfIdx (i : Nat) : Rv64SailReg :=
  if h : i < 32 then .gpr ⟨i, h⟩ else
  match i with
  | 32 => .priv | 33 => .vBit | 34 => .sstatus | 35 => .hstatus | 36 => .vsstatus
  | 37 => .stvec | 38 => .sepc | 39 => .scause | 40 => .stval | 41 => .sscratch
  | 42 => .vsscratch | 43 => .vscause | 44 => .vstval | 45 => .hgatp | 46 => .hedeleg
  | 47 => .htval | 48 => .vstvec | _ => .vsepc

theorem sailRegOfIdx_idx (r : Rv64SailReg) : sailRegOfIdx (sailRegIdx r) = r := by
  cases r with
  | gpr r => simp only [sailRegOfIdx, sailRegIdx, r.isLt, ↓reduceDIte]
  | _ => rfl

theorem sailRegIdx_injective {a b : Rv64SailReg} (h : sailRegIdx a = sailRegIdx b) : a = b := by
  rw [← sailRegOfIdx_idx a, ← sailRegOfIdx_idx b, h]

theorem sailRegIdx_lt (r : Rv64SailReg) : sailRegIdx r < 50 := by
  cases r with
  | gpr r => exact Nat.lt_trans r.isLt (by decide)
  | _ => decide

/-! ## Environments -/

/-- The entry snapshot: slot `j` of `omegaCtx k` holds register `k - 1 - j`. -/
def snapEnv (regs : Nat → BitVec 64) : (k : Nat) → DeltaEnv (omegaCtx k)
  | 0 => .nil
  | k + 1 =>
    .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega (regs k))
      (snapEnv regs k)

/-- Bound values in front of the fifty-register snapshot. -/
def coreEnv (regs : Nat → BitVec 64) :
    (env : List Rv64Word) → DeltaEnv (omegaCtx (50 + env.length))
  | [] => snapEnv regs 50
  | w :: rest =>
    .cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega w)
      (coreEnv regs rest)

/-- Read registers `k - 1, ..., 0` into the snapshot. -/
def snapPrologue {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)} :
    (k : Nat) → Term stdAlgSig Φ (omegaCtx k) 0 0 .unit .pub →
    Term stdAlgSig Φ [] 0 0 .unit .pub
  | 0, body => body
  | k + 1, body => snapPrologue k (.readReg k .omega ⟨by decide, by decide⟩ body)

theorem evalSem_snapPrologue {Φ : List (Syntax.Ty stdAlgSig × Syntax.SecrecyLabel)}
    (φ : PhiEnv Φ) (st : MachineState) :
    (k : Nat) → (body : Term stdAlgSig Φ (omegaCtx k) 0 0 .unit .pub) →
    evalSem φ .nil st (snapPrologue k body) = evalSem φ (snapEnv st.regs k) st body
  | 0, _ => rfl
  | k + 1, body => by
    rw [snapPrologue, evalSem_snapPrologue φ st k]
    rfl

private theorem lookup_snapEnv (regs : Nat → BitVec 64) :
    (k j : Nat) → (h : j < k) →
    Syntax.lookupDelta (snapEnv regs k) (deltaVarOmega k j h) = regs (k - 1 - j)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    have e : regs k = regs (k + 1 - 1 - 0) := congrArg regs (by omega)
    exact e
  | k + 1, j + 1, h =>
    (lookup_snapEnv regs k j (Nat.lt_of_succ_lt_succ h)).trans (congrArg regs (by omega))

private theorem lookup_coreEnv_reg (regs : Nat → BitVec 64) (i : Nat) (hi : i < 50) :
    (env : List Rv64Word) →
    Syntax.lookupDelta (coreEnv regs env)
      (deltaVarOmega (50 + env.length) ((49 - i) + env.length) (by omega)) = regs i
  | [] => (lookup_snapEnv regs 50 (49 - i) (by omega)).trans (congrArg regs (by omega))
  | _ :: rest => lookup_coreEnv_reg regs i hi rest

private theorem lookup_coreEnv_bvar (regs : Nat → BitVec 64) :
    (env : List Rv64Word) → (idx : Nat) → (h : idx < env.length) →
    Syntax.lookupDelta (coreEnv regs env)
      (deltaVarOmega (50 + env.length) idx (by omega)) = listGetD env idx 0#64
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rest, idx + 1, h => lookup_coreEnv_bvar regs rest idx (Nat.lt_of_succ_lt_succ h)

private theorem listGetD_ge {α : Type} (d : α) :
    (xs : List α) → (idx : Nat) → ¬ (idx < xs.length) → listGetD xs idx d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd (Nat.zero_lt_succ _) h
  | _ :: rest, idx + 1, h => listGetD_ge d rest idx (fun hlt => h (Nat.succ_lt_succ hlt))

/-! ## Terms -/

abbrev WTerm (Φ : Ports) (d : Nat) := WProg Φ (omegaCtx (50 + d))
abbrev UTerm (Φ : Ports) (d : Nat) := Prog Φ (omegaCtx (50 + d)) .unit
abbrev slots (d : Nat) : Shared (omegaCtx (50 + d)) := Shared.omega (50 + d)

def lowerableTerm : StepTerm rv64SailSig → Bool
  | .reg _ | .pc | .const _ | .bvar _ => true
  | .un _ a => lowerableTerm a
  | .bin op a b => lowerableOp2 op && lowerableTerm a && lowerableTerm b
  | .select p c₁ c₂ t f =>
    lowerablePred p && lowerableTerm c₁ && lowerableTerm c₂ && lowerableTerm t && lowerableTerm f

/-- Compile a table term. Every intermediate value gets its own persistent slot,
so the size is linear in the size of the term. -/
def compileT (pc : BitVec 64) (d : Nat) : StepTerm rv64SailSig → {Φ : Ports} → WTerm Φ d
  | .reg r, _ => ret (.deltaVar (deltaVarOmega (50 + d) ((49 - sailRegIdx r) + d) (by omega)))
  | .pc, _ => ret (eLit (slots d) pc)
  | .const w, _ => ret (eLit (slots d) w)
  | .bvar idx, _ =>
    if h : idx < d then ret (.deltaVar (deltaVarOmega (50 + d) idx (by omega)))
    else ret (eLit (slots d) 0#64)
  | .un op a, _ => bind (slots d) (compileT pc d a) (op1T (slots d) op top)
  | .bin op a b, _ =>
    bind (slots d) (compileT pc d a) <| bind (slots d) (compileT pc d b) <|
      op2T (slots d) op (.there top) top
  | .select p c₁ c₂ t f, _ =>
    bind (slots d) (compileT pc d c₁) <| bind (slots d) (compileT pc d c₂) <|
      predMux (slots d) p (eVar (slots d) (.there top)) (eVar (slots d) top)
        (compileT pc d t) (compileT pc d f)

theorem compileT_runs (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (t : StepTerm rv64SailSig) → lowerableTerm t = true → {Φ : Ports} → (φ : PhiEnv Φ) →
    Runs φ (coreEnv regs env) st (compileT v.pc env.length t) (evalTerm v env t)
  | .reg r, _, _, _ =>
    runs_ret ((lookup_coreEnv_reg regs (sailRegIdx r) (sailRegIdx_lt r) env).trans (hr r))
  | .pc, _, _, _ => runs_ret rfl
  | .const _, _, _, _ => runs_ret rfl
  | .bvar idx, _, _, _ => by
    by_cases h : idx < env.length
    · rw [compileT, dite_eq_left h]
      exact runs_ret (lookup_coreEnv_bvar regs env idx h)
    · rw [compileT, dite_eq_right h]
      exact runs_ret (listGetD_ge (0#64 : Rv64Word) env idx h).symm
  | .un op a, hl, _, φ =>
    runs_bind _ (compileT_runs regs v env hr st a hl φ) (op1T_runs _ _ st op top_val)
  | .bin op a b, hl, _, φ => by
    obtain ⟨hoa, hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hoa
    exact runs_bind _ (compileT_runs regs v env hr st a ha φ)
      (runs_bind _ (compileT_runs regs v env hr st b hb _)
        (op2T_runs _ _ st op ho (there_val top_val) top_val))
  | .select p c₁ c₂ t f, hl, _, φ => by
    obtain ⟨h4, hf⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨h3, ht⟩ := Bool.and_eq_true_iff.mp h4
    obtain ⟨h2, hc₂⟩ := Bool.and_eq_true_iff.mp h3
    obtain ⟨hp, hc₁⟩ := Bool.and_eq_true_iff.mp h2
    refine runs_bind _ (compileT_runs regs v env hr st c₁ hc₁ φ)
      (runs_bind _ (compileT_runs regs v env hr st c₂ hc₂ _) ?_)
    unfold Runs
    rw [predMux_eval _ _ _ st p hp, evalTerm]
    change (if rv64SailSig.evalPred p (evalTerm v env c₁) (evalTerm v env c₂) = true then _ else _) = _
    cases rv64SailSig.evalPred p (evalTerm v env c₁) (evalTerm v env c₂)
    · exact compileT_runs regs v env hr st f hf _
    · exact compileT_runs regs v env hr st t ht _

/-! ## Guards -/

def lowerableGuard : StepPred rv64SailSig → Bool
  | .litBool _ => true
  | .cmp op a b => lowerablePred op && lowerableTerm a && lowerableTerm b
  | .pnot p => lowerableGuard p
  | .pand p q | .por p q => lowerableGuard p && lowerableGuard q

def flag (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- Compile a guard to a word that is one or zero. -/
def compileB (pc : BitVec 64) (d : Nat) : StepPred rv64SailSig → {Φ : Ports} → WTerm Φ d
  | .litBool b, _ => ret (eLit (slots d) (flag b))
  | .cmp op a b, _ =>
    bind (slots d) (compileT pc d a) <| bind (slots d) (compileT pc d b) <|
      sel (slots d) op (eVar (slots d) (.there top)) (eVar (slots d) top)
        (eLit (slots d) 1#64) (eLit (slots d) 0#64)
  | .pnot p, _ =>
    bind (slots d) (compileB pc d p) <|
      ret (eBin (slots d) .bitXor (eVar (slots d) top) (eLit (slots d) 1#64))
  | .pand p q, _ =>
    bind (slots d) (compileB pc d p) <| bind (slots d) (compileB pc d q) <|
      ret (eBin (slots d) .bitAnd (eVar (slots d) (.there top)) (eVar (slots d) top))
  | .por p q, _ =>
    bind (slots d) (compileB pc d p) <| bind (slots d) (compileB pc d q) <|
      ret (eOr (slots d) (eVar (slots d) (.there top)) (eVar (slots d) top))

theorem compileB_runs (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (p : StepPred rv64SailSig) → lowerableGuard p = true → {Φ : Ports} → (φ : PhiEnv Φ) →
    Runs φ (coreEnv regs env) st (compileB v.pc env.length p) (flag (evalPred v env p))
  | .litBool _, _, _, _ => runs_ret rfl
  | .cmp op a b, hl, _, φ => by
    obtain ⟨hoa, hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hoa
    exact runs_bind _ (compileT_runs regs v env hr st a ha φ)
      (runs_bind _ (compileT_runs regs v env hr st b hb _)
        (runs_sel _ ho (var_val _ (there_val top_val)) (var_val _ top_val) (lit_val _ _) (lit_val _ _)))
  | .pnot p, hl, _, φ => by
    refine runs_cast (runs_bind _ (compileB_runs regs v env hr st p hl φ)
      (runs_ret (xor_val _ (var_val _ top_val) (lit_val _ _)))) ?_
    rw [evalPred]
    cases evalPred v env p <;> decide
  | .pand p q, hl, _, φ => by
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hl
    refine runs_cast (runs_bind _ (compileB_runs regs v env hr st p hp φ)
      (runs_bind _ (compileB_runs regs v env hr st q hq _)
        (runs_ret (and_val _ (var_val _ (there_val top_val)) (var_val _ top_val))))) ?_
    rw [evalPred]
    cases evalPred v env p <;> cases evalPred v env q <;> decide
  | .por p q, hl, _, φ => by
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hl
    refine runs_cast (runs_bind _ (compileB_runs regs v env hr st p hp φ)
      (runs_bind _ (compileB_runs regs v env hr st q hq _)
        (runs_ret (or_val _ (var_val _ (there_val top_val)) (var_val _ top_val))))) ?_
    rw [evalPred]
    cases evalPred v env p <;> cases evalPred v env q <;> decide

/-- Branch on a guard. Each arm appears once. -/
def branchT (pc : BitVec 64) (d : Nat) (g : StepPred rv64SailSig)
    (t e : {Φ : Ports} → UTerm Φ d) {Φ : Ports} : UTerm Φ d :=
  bind (slots d) (compileB pc d g)
    (mux (slots d) (eUlt (slots d) (eLit (slots d) 0#64) (eVar (slots d) top)) t e)

theorem branchT_eval (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) (g : StepPred rv64SailSig)
    (hg : lowerableGuard g = true) (t e : {Φ : Ports} → UTerm Φ env.length) {Φ : Ports}
    (φ : PhiEnv Φ) :
    ∃ ψ : PhiEnv ((.word 64, .pub) :: Φ),
      outcome φ (coreEnv regs env) st (branchT v.pc env.length g t e) =
        if evalPred v env g then outcome ψ (coreEnv regs env) st t
        else outcome ψ (coreEnv regs env) st e := by
  refine ⟨push φ (flag (evalPred v env g)), ?_⟩
  rw [branchT, bind_ok _ φ _ st _ _ _ _ (compileB_runs regs v env hr st g hg φ), mux_eval]
  have c : evalExpr (push φ (flag (evalPred v env g))) (coreEnv regs env)
      (eUlt (slots env.length) (eLit (slots env.length) 0#64) (eVar (slots env.length) top)) =
      evalPred v env g := by
    rw [eUlt_eval]
    change (0#64).ult (flag (evalPred v env g)) = _
    cases evalPred v env g <;> decide
  rw [c]
  cases evalPred v env g <;> rfl

/-! ## Commits -/

/-- Register numbers with the slots that hold their new values. -/
abbrev WriteSlots (Φ : Ports) := List (Nat × PVar Φ)

def WriteSlots.lift {Φ : Ports} (vs : WriteSlots Φ) : WriteSlots ((.word 64, .pub) :: Φ) :=
  vs.map fun p => (p.1, .there p.2)

def WriteSlots.values {Φ : Ports} (φ : PhiEnv Φ) (vs : WriteSlots Φ) : List (Nat × BitVec 64) :=
  vs.map fun p => (p.1, (lookupPhi φ p.2 : (Syntax.Ty.word (Sig := stdAlgSig) 64).denote))

/-- Compute the written values, last write first, and pass their slots on. -/
def bindWrites (pc : BitVec 64) (d : Nat) : List (Rv64SailReg × StepTerm rv64SailSig) →
    ({Ψ : Ports} → WriteSlots Ψ → UTerm Ψ d) → {Φ : Ports} → UTerm Φ d
  | [], k, _ => k []
  | (r, t) :: rest, k, _ =>
    bindWrites pc d rest fun vs => bind (slots d) (compileT pc d t)
      (k ((sailRegIdx r, top) :: WriteSlots.lift vs))

def batch {Φ : Ports} (d : Nat) :
    WriteSlots Φ → RegWriteBatch stdAlgSig Φ (omegaCtx (50 + d))
  | [] => .nil (slots d).unused
  | (r, x) :: rest => .cons r (slots d).split (eVar (slots d) x) (batch d rest)

theorem batch_ids {Φ : Ports} (d : Nat) :
    (vs : WriteSlots Φ) → regWriteIds (batch d vs) = vs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (batch_ids d rest)

theorem batch_eval {Φ : Ports} (φ : PhiEnv Φ) (d : Nat) (δ : DeltaEnv (omegaCtx (50 + d))) :
    (vs : WriteSlots Φ) →
    evalRegWriteBatch φ δ (batch d vs) = vs.values φ
  | [] => rfl
  | (r, x) :: rest => by
    simp only [batch, evalRegWriteBatch, (slots d).env, batch_eval φ d δ rest]
    rfl

theorem bindWrites_eval (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState) :
    (ws : List (Rv64SailReg × StepTerm rv64SailSig)) →
    (ws.all fun p => lowerableTerm p.2) = true →
    (k : {Ψ : Ports} → List (Nat × PVar Ψ) → UTerm Ψ env.length) → {Φ : Ports} → (φ : PhiEnv Φ) →
    ∃ (Ψ : Ports) (ψ : PhiEnv Ψ) (vs : WriteSlots Ψ),
      outcome φ (coreEnv regs env) st (bindWrites v.pc env.length ws k) =
        outcome ψ (coreEnv regs env) st (k vs) ∧
      vs.map Prod.fst = ws.map (fun p => sailRegIdx p.1) ∧
      vs.values ψ =
        ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2)
  | [], _, _, Φ, φ => ⟨Φ, φ, [], rfl, rfl, rfl⟩
  | (r, t) :: rest, hl, k, Φ, φ => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨Ψ, ψ, vs, run, ids, vals⟩ := bindWrites_eval regs v env hr st rest hl.2
      (fun vs => bind (slots env.length) (compileT v.pc env.length t)
        (k ((sailRegIdx r, top) :: WriteSlots.lift vs))) φ
    refine ⟨_, push ψ (evalTerm v env t), (sailRegIdx r, top) :: WriteSlots.lift vs,
      ?_, ?_, ?_⟩
    · rw [bindWrites, run]
      exact bind_ok _ ψ _ st _ _ _ _ (compileT_runs regs v env hr st t hl.1 ψ)
    · rw [List.map_cons, List.map_cons, WriteSlots.lift, List.map_map]
      exact congrArg (_ :: ·) ids
    · refine (congrArg (_ :: ·) ?_).trans (congrArg (_ :: ·) vals)
      rw [WriteSlots.lift, List.map_map]
      rfl

/-- Write the registers and jump. -/
def commitT (pc : BitVec 64) (d : Nat) (ws : List (Rv64SailReg × StepTerm rv64SailSig))
    (tgt : StepTerm rv64SailSig) {Φ : Ports} : UTerm Φ d :=
  bindWrites pc d ws fun vs => bind (slots d) (compileT pc d tgt) <|
    .parCommit (slots d).split (slots d).split (batch d (WriteSlots.lift vs))
      (some (.wordToAddr (eVar (slots d) top))) (fun _ => (slots d).unused)
      (.ret (Nat.le_refl 0) (.litUnit (slots d).unused))

theorem commitT_eval (regs : Nat → BitVec 64) (v : rv64SailSig.Val) (env : List Rv64Word)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (st : MachineState)
    (ws : List (Rv64SailReg × StepTerm rv64SailSig)) (tgt : StepTerm rv64SailSig)
    (hn : listNodupNat (ws.map fun p => sailRegIdx p.1) = true)
    (hw : (ws.all fun p => lowerableTerm p.2) = true) (ht : lowerableTerm tgt = true)
    {Φ : Ports} (φ : PhiEnv Φ) :
    outcome φ (coreEnv regs env) st (commitT v.pc env.length ws tgt) =
      .ok () { st with
        regs := applyRegUpdates st.regs (ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2))
        pc := evalTerm v env tgt } := by
  obtain ⟨Ψ, ψ, vs, run, ids, vals⟩ := bindWrites_eval regs v env hr st ws hw
    (fun vs => bind (slots env.length) (compileT v.pc env.length tgt) <|
      .parCommit (slots env.length).split (slots env.length).split
        (batch env.length (WriteSlots.lift vs))
        (some (.wordToAddr (eVar (slots env.length) top))) (fun _ => (slots env.length).unused)
        (.ret (Nat.le_refl 0) (.litUnit (slots env.length).unused))) φ
  have ids' : regWriteIds (batch env.length (WriteSlots.lift vs)) =
      ws.map fun p => sailRegIdx p.1 := by
    rw [batch_ids, WriteSlots.lift, List.map_map]
    exact ids
  have vals' : evalRegWriteBatch (push ψ (evalTerm v env tgt)) (coreEnv regs env)
      (batch env.length (WriteSlots.lift vs)) =
      ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2) := by
    rw [batch_eval, ← vals, WriteSlots.lift, WriteSlots.values, List.map_map]
    rfl
  rw [commitT, run, bind_ok _ ψ _ st _ _ _ _ (compileT_runs regs v env hr st tgt ht ψ)]
  unfold outcome
  simp only [evalSem, (slots env.length).env, ids', hn, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, vals']
  rfl

abbrev TableStore := (Rv64AccessMode × Rv64SWidth) × StepTerm rv64SailSig × StepTerm rv64SailSig

/-- One store before the register commit. The values it needs come from the
entry snapshot, as in the table. -/
def storeFirst (pc : BitVec 64) (d : Nat) (x : TableStore) {Φ : Ports} : UTerm Φ d :=
  bind (slots d) (compileT pc d x.2.1) <| bind (slots d) (compileT pc d x.2.2) <|
    storeOpT (slots d) x.1.1 x.1.2 (.there top) top

/-! ## Regions -/

def lowerableStores : List TableStore → Bool
  | [] => true
  | [(_, a, w)] => lowerableTerm a && lowerableTerm w
  | _ => false

def lowerableRegion : StepRegion rv64SailSig Unit → Bool
  | .letVal _ t b => lowerableTerm t && lowerableRegion b
  | .letLoad _ op a b => lowerableLoad op && lowerableTerm a && lowerableRegion b
  | .specCapCheck g b => lowerableGuard g && lowerableRegion b
  | .gammaMux g t f => lowerableGuard g && lowerableRegion t && lowerableRegion f
  | .commit ws ss _ (.jump t) =>
    listNodupNat (ws.map fun p => sailRegIdx p.1) && (ws.all fun p => lowerableTerm p.2) &&
      lowerableTerm t && lowerableStores ss
  | .commit _ [] _ (.fault _) => true
  | .commit _ _ _ _ => false

/-- Core memory operations of a lowered region, at most. The initial Core meter
must cover them. -/
def coreMemOps : StepRegion rv64SailSig Unit → Nat
  | .letVal _ _ b | .specCapCheck _ b => coreMemOps b
  | .letLoad _ op _ b => loadOps op + coreMemOps b
  | .gammaMux _ t f => max (coreMemOps t) (coreMemOps f)
  | .commit _ ss _ _ => match ss with | [] => 0 | x :: _ => 2 + x.1.2.bytes

/-- Move the top value into the environment of the region. A positive binding is
committed to the transcript first. -/
def bindValue (tag : UInt64) (d : Nat) (pol : SysDPolarity)
    (body : {Ψ : Ports} → UTerm Ψ (d + 1)) {Φ : Ports} : UTerm ((.word 64, .pub) :: Φ) d :=
  match pol with
  | .pos =>
    bind (slots d)
      (.shiftCommit .localProver tag .omega ⟨by decide, by decide⟩ (slots d).split
        (eVar (slots d) top)
        (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here rfl rfl (slots d).unused)))) :
          WTerm _ d)
      (.letNeed (a := .word 64) .omega (by decide) (slots d).split (eVar (slots d) top) body)
  | .neg | .need | .coneed =>
    .letNeed (a := .word 64) .omega (by decide) (slots d).split (eVar (slots d) top) body

def compileRegion (pc : BitVec 64) : (d : Nat) → StepRegion rv64SailSig Unit →
    {Φ : Ports} → UTerm Φ d
  | d, .letVal pol t b, _ =>
    bind (slots d) (compileT pc d t) (bindValue 0x504f5300 d pol (compileRegion pc (d + 1) b))
  | d, .letLoad pol op a b, _ =>
    bind (slots d) (compileT pc d a) <| bind (slots d) (loadOpT (slots d) op top)
      (bindValue 0x4c4f4144 d pol (compileRegion pc (d + 1) b))
  | d, .specCapCheck g b, _ =>
    branchT pc d g (compileRegion pc d b) (capFail (slots d) (.litUnit (slots d).unused))
  | d, .gammaMux g t f, _ => branchT pc d g (compileRegion pc d t) (compileRegion pc d f)
  | d, .commit ws ss _ next, _ =>
    match next, ss with
    | .jump tgt, [] => commitT pc d ws tgt
    | .jump tgt, x :: _ => bind (slots d) (storeFirst pc d x) (commitT pc d ws tgt)
    | _, _ => capFail (slots d) (.litUnit (slots d).unused)

/-! ## What the run must be -/

/-- `t` is `st` with other registers, program counter, memory and transcript,
and at most `ops` less Core meter. The sponge, cursor, phase offset and blinding
state are untouched. -/
structure Spent (ops : Nat) (st t : MachineState) : Prop where
  low : st.meter ≤ t.meter + ops
  high : t.meter ≤ st.meter
  rest : t = { st with pc := t.pc, regs := t.regs, mem := t.mem,
                       transcript := t.transcript, meter := t.meter }

/-- What a Core run must be for a given outcome of the step region. A step
reaches the same program counter, registers and memory bytes, and leaves Core
registers from fifty up and the MMU spaces alone. A fault other than meter
exhaustion is a capability trap with program counter, registers and memory
unchanged. No lowered region requests an environment call or halts. -/
def CoreOutcome (ops : Nat) (st : MachineState) (out : IsaStepOutcome rv64SailSig.Val Unit)
    (res : Syntax.StepOutcome Unit) : Prop :=
  match out with
  | .next v' => ∃ t, res = .ok () t ∧ Spent ops st t ∧ t.pc = v'.pc ∧
      (∀ r, t.regs (sailRegIdx r) = v'.regs r) ∧ (∀ i, 50 ≤ i → t.regs i = st.regs i) ∧
      BytesRel v'.mem.phys t ∧ (∀ c, c ≠ 0 → t.mem c = st.mem c)
  | .fault code =>
    code = faultOutOfMeter ∨ ∃ t, res = .trapped .capFault t ∧ Spent ops st t ∧
      t.pc = st.pc ∧ t.regs = st.regs ∧ t.mem = st.mem
  | _ => False

/-- `t` is `st` with a longer transcript and at most `ops` less meter. -/
structure Moved (ops : Nat) (st t : MachineState) : Prop where
  low : st.meter ≤ t.meter + ops
  high : t.meter ≤ st.meter
  rest : t = { st with transcript := t.transcript, meter := t.meter }

theorem Core.Read.moved {a : Nat} {st t : MachineState} (h : Read a st t) (tr : List UInt64) :
    Moved a st { t with transcript := tr } :=
  ⟨h.low, h.high, by rw [h.rest]⟩

theorem CoreOutcome.after {a b : Nat} {st st' : MachineState} (h : Moved a st st')
    {out : IsaStepOutcome rv64SailSig.Val Unit} {res : Syntax.StepOutcome Unit}
    (k : CoreOutcome b st' out res) : CoreOutcome (a + b) st out res := by
  have eMem : st'.mem = st.mem := by rw [h.rest]
  have eRegs : st'.regs = st.regs := by rw [h.rest]
  have ePc : st'.pc = st.pc := by rw [h.rest]
  have spend {t : MachineState} (s : Spent b st' t) : Spent (a + b) st t := by
    refine ⟨by have := h.low; have := s.low; omega, Nat.le_trans s.high h.high, ?_⟩
    have e := s.rest
    rw [h.rest] at e
    exact e
  cases out with
  | next v' =>
    obtain ⟨t, hres, s, hp, hr, hi, hb, hc⟩ := k
    exact ⟨t, hres, spend s, hp, hr, fun i l => (hi i l).trans (congrFun eRegs i), hb,
      fun c n => (hc c n).trans (congrFun eMem c)⟩
  | fault code =>
    rcases k with e | ⟨t, hres, s, hp, hr, hm⟩
    · exact .inl e
    · exact .inr ⟨t, hres, spend s, hp.trans ePc, hr.trans eRegs, hm.trans eMem⟩
  | envCall | halted => exact k

theorem CoreOutcome.weaken {a b : Nat} {st : MachineState} (le : a ≤ b)
    {out : IsaStepOutcome rv64SailSig.Val Unit} {res : Syntax.StepOutcome Unit}
    (k : CoreOutcome a st out res) : CoreOutcome b st out res := by
  have spend {t : MachineState} (s : Spent a st t) : Spent b st t :=
    ⟨by have := s.low; omega, s.high, s.rest⟩
  cases out with
  | next v' =>
    obtain ⟨t, hres, s, rest⟩ := k
    exact ⟨t, hres, spend s, rest⟩
  | fault code =>
    rcases k with e | ⟨t, hres, s, rest⟩
    · exact .inl e
    · exact .inr ⟨t, hres, spend s, rest⟩
  | envCall | halted => exact k

theorem CoreOutcome.trap {a : Nat} {st t : MachineState} (h : Moved a st t) (code : Nat) :
    CoreOutcome a st (.fault code) (.trapped .capFault t) :=
  .inr ⟨t, rfl, ⟨h.low, h.high, by rw [h.rest]⟩, by rw [h.rest], by rw [h.rest], by rw [h.rest]⟩

theorem Moved.refl (st : MachineState) : Moved 0 st st := ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩

/-- The MMU answers the run will ask for, along the arms it takes. -/
def PortsAt (v : rv64SailSig.Val) (mem : Nat → Rv64Word → Rv64Word) :
    List Rv64Word → StepRegion rv64SailSig Unit → Prop
  | env, .letVal _ t b => PortsAt v mem (evalTerm v env t :: env) b
  | env, .letLoad _ op a b =>
    LoadPort v.mem mem op (evalTerm v env a) ∧
      ∀ w spans cost, rv64SailSig.evalLoad op v.mem (evalTerm v env a) = some (w, spans, cost) →
        PortsAt v mem (w :: env) b
  | env, .specCapCheck _ b => PortsAt v mem env b
  | env, .gammaMux g t f =>
    (evalPred v env g = true → PortsAt v mem env t) ∧
      (evalPred v env g = false → PortsAt v mem env f)
  | env, .commit _ ss _ _ => ∀ x ∈ ss,
      PortAt v.mem mem x.1.1 .store x.1.2.bytes (evalTerm v env x.2.1)

/-- A memory whose MMU spaces are up to date answers every region. -/
theorem portsAt_coreMem (v : rv64SailSig.Val) :
    (reg : StepRegion rv64SailSig Unit) → (env : List Rv64Word) →
    PortsAt v (coreMem v.mem) env reg
  | .letVal _ t b, env => portsAt_coreMem v b (evalTerm v env t :: env)
  | .letLoad _ op _ b, env =>
    ⟨coreMem_loadPort _ op _, fun w _ _ _ => portsAt_coreMem v b (w :: env)⟩
  | .specCapCheck _ b, env => portsAt_coreMem v b env
  | .gammaMux _ t f, env => ⟨fun _ => portsAt_coreMem v t env, fun _ => portsAt_coreMem v f env⟩
  | .commit _ _ _ _, _ => fun _ _ => coreMem_portAt _ _ _ _ _

/-! ## Soundness -/

private theorem applyRegUpdates_matches (base : Nat → BitVec 64) (baseRv : Rv64SailReg → Rv64Word)
    (hb : ∀ r, base (sailRegIdx r) = baseRv r) (q : Rv64SailReg) :
    (ws : List (Rv64SailReg × Rv64Word)) →
    applyRegUpdates base (ws.map fun p => (sailRegIdx p.1, p.2)) (sailRegIdx q) =
      updateRegs rv64SailSig baseRv ws q
  | [] => hb q
  | (r, w) :: rest => by
    have ih := applyRegUpdates_matches base baseRv hb q rest
    simp only [List.map, applyRegUpdates, updateRegs, rv64SailSig]
    by_cases hq : q = r
    · subst hq
      simp only [beq_self_eq_true, decide_true, ↓reduceIte]
    · have hne : sailRegIdx q ≠ sailRegIdx r := fun h => hq (sailRegIdx_injective h)
      simp only [beq_false_of_ne hne, hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem applyRegUpdates_high (base : Nat → BitVec 64) (i : Nat) (hi : 50 ≤ i) :
    (ws : List (Rv64SailReg × Rv64Word)) →
    applyRegUpdates base (ws.map fun p => (sailRegIdx p.1, p.2)) i = base i
  | [] => rfl
  | (r, w) :: rest => by
    have hne : i ≠ sailRegIdx r := by have := sailRegIdx_lt r; omega
    simp only [List.map, applyRegUpdates, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact applyRegUpdates_high base i hi rest

private theorem bindValue_eval (regs : Nat → BitVec 64) (tag : UInt64) (env : List Rv64Word)
    (pol : SysDPolarity) (body : {Ψ : Ports} → UTerm Ψ (env.length + 1)) {Φ : Ports} (φ : PhiEnv Φ)
    (w : Rv64Word) (st : MachineState) :
    ∃ (Ψ : Ports) (ψ : PhiEnv Ψ) (tr : List UInt64),
      outcome (push φ w) (coreEnv regs env) st (bindValue tag env.length pol body) =
        outcome ψ (coreEnv regs (w :: env)) { st with transcript := tr } body := by
  cases pol with
  | pos =>
    refine ⟨_, push (push φ w) w, st.transcript ++ (tag :: UInt64.ofNat (0 + st.phaseOffset) ::
      Syntax.Ty.encodeWords (Sig := stdAlgSig) (.word 64) w), ?_⟩
    unfold outcome bindValue
    simp only [Core.bind, evalSem, (slots env.length).env]
    rfl
  | neg | need | coneed =>
    refine ⟨_, push φ w, st.transcript, ?_⟩
    unfold outcome bindValue
    simp only [evalSem, (slots env.length).env]
    rfl

private theorem commit_step (v : rv64SailSig.Val) (env : List Rv64Word)
    (ws : List (Rv64SailReg × StepTerm rv64SailSig)) (tgt : StepTerm rv64SailSig)
    (hn : listNodupNat (ws.map fun p => sailRegIdx p.1) = true)
    (hw : (ws.all fun p => lowerableTerm p.2) = true) (ht : lowerableTerm tgt = true)
    (regs : Nat → BitVec 64) (st : MachineState) (eq : st.regs = regs)
    (hr : ∀ r, regs (sailRegIdx r) = v.regs r) (mem : Rv64SailMem) (hb : BytesRel mem.phys st)
    (meter : Nat) {Φ : Ports} (φ : PhiEnv Φ) :
    CoreOutcome 0 st
      (.next ⟨evalTerm v env tgt,
        updateRegs rv64SailSig v.regs (ws.map fun p => (p.1, evalTerm v env p.2)), mem, meter⟩)
      (outcome φ (coreEnv regs env) st (commitT v.pc env.length ws tgt)) := by
  subst eq
  rw [commitT_eval st.regs v env hr st ws tgt hn hw ht φ]
  have hm : (ws.map fun p => (sailRegIdx p.1, evalTerm v env p.2)) =
      (ws.map fun p => (p.1, evalTerm v env p.2)).map (fun p => (sailRegIdx p.1, p.2)) := by
    rw [List.map_map]; rfl
  refine ⟨_, rfl, ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩, rfl, ?_, ?_, hb, fun _ _ => rfl⟩
  · intro r
    dsimp only
    rw [hm]
    exact applyRegUpdates_matches st.regs v.regs hr r _
  · intro i hi
    dsimp only
    rw [hm]
    exact applyRegUpdates_high st.regs i hi _

private theorem letLoad_none {Sig : MachineSig} {E : Type} (v : Sig.Val) (env : List Sig.Word)
    (spans : List (Sig.Addr × Nat)) (c₁ c₂ : Nat) (d : Bool) (ptes : List Sig.Addr)
    (pol : SysDPolarity) (op : Sig.LoadOp) (a : StepTerm Sig) (body : StepRegion Sig E)
    (plain : Sig.bindLoad op = none)
    (h : Sig.evalLoad op v.mem (Sig.addrOfWord (evalTerm v env a)) = none) :
    (evalStepRegionAux v env spans c₁ c₂ d (.letLoad pol op a body) ptes).1 =
      .fault faultMemAccess := by
  rw [evalStepRegionAux]
  simp only [plain, h]

private theorem letLoad_some {Sig : MachineSig} {E : Type} (v : Sig.Val) (env : List Sig.Word)
    (spans : List (Sig.Addr × Nat)) (c₁ c₂ : Nat) (d : Bool) (ptes : List Sig.Addr)
    (pol : SysDPolarity) (op : Sig.LoadOp) (a : StepTerm Sig) (body : StepRegion Sig E)
    (plain : Sig.bindLoad op = none) (w : Sig.Word) (new : List (Sig.Addr × Nat)) (cost : Nat)
    (h : Sig.evalLoad op v.mem (Sig.addrOfWord (evalTerm v env a)) = some (w, new, cost)) :
    ∃ spans' c₁' c₂' d' ptes',
      evalStepRegionAux v env spans c₁ c₂ d (.letLoad pol op a body) ptes =
        evalStepRegionAux v (w :: env) spans' c₁' c₂' d' body ptes' := by
  refine ⟨prependRev new spans, c₁ + cost, c₂ + polarityCommitCost pol, d && termDoitSafe a,
    prependRev (Sig.loadPtes op v.mem (Sig.addrOfWord (evalTerm v env a))) ptes, ?_⟩
  rw [evalStepRegionAux]
  simp only [plain, h]
  rfl

private theorem store_none {Sig : MachineSig} {E : Type} (v : Sig.Val) (env : List Sig.Word)
    (spans : List (Sig.Addr × Nat)) (c₁ c₂ : Nat) (d : Bool) (ptes : List Sig.Addr)
    (ws : List (Sig.Reg × StepTerm Sig)) (op : Sig.StoreOp) (a w : StepTerm Sig) (base : Nat)
    (next : NextCtrl Sig E)
    (h : Sig.evalStore op v.mem (Sig.addrOfWord (evalTerm v env a)) (evalTerm v env w) = none) :
    (evalStepRegionAux v env spans c₁ c₂ d (.commit ws [(op, a, w)] base next) ptes).1 =
      .fault faultMemAccess := by
  rw [evalStepRegionAux]
  simp only [evalCommitStores, h]

private theorem store_some {Sig : MachineSig} {E : Type} (v : Sig.Val) (env : List Sig.Word)
    (spans : List (Sig.Addr × Nat)) (c₁ c₂ : Nat) (d : Bool) (ptes : List Sig.Addr)
    (ws : List (Sig.Reg × StepTerm Sig)) (op : Sig.StoreOp) (a w tgt : StepTerm Sig) (base : Nat)
    (m : Sig.Mem) (new : List (Sig.Addr × Nat)) (cost : Nat)
    (h : Sig.evalStore op v.mem (Sig.addrOfWord (evalTerm v env a)) (evalTerm v env w) =
      some (m, new, cost)) :
    (evalStepRegionAux (EnvReq := E) v env spans c₁ c₂ d (.commit ws [(op, a, w)] base (.jump tgt)) ptes).1 =
      if c₁ + base + cost ≤ v.meter then
        .next { pc := Sig.addrOfWord (evalTerm v env tgt), mem := m, meter := v.meter - (c₁ + base + cost),
                regs := updateRegs Sig v.regs (ws.map fun p => (p.1, evalTerm v env p.2)) }
      else .fault faultOutOfMeter := by
  rw [evalStepRegionAux]
  simp only [evalCommitStores, h, Nat.add_zero, decide_eq_true_eq]
  split <;> rfl

theorem compileRegion_sound (v : rv64SailSig.Val) :
    (reg : StepRegion rv64SailSig Unit) → (env : List Rv64Word) → {Φ : Ports} → (φ : PhiEnv Φ) →
    (st : MachineState) → (∀ r, st.regs (sailRegIdx r) = v.regs r) → BytesRel v.mem.phys st →
    PortsAt v st.mem env reg → lowerableRegion reg = true → coreMemOps reg ≤ st.meter →
    ∀ (revPtes : List Rv64Word) (revSpans : List (Rv64Word × Nat)) (accCost accCommits : Nat)
      (accDoit : Bool),
      CoreOutcome (coreMemOps reg) st
        (evalStepRegionAux v env revSpans accCost accCommits accDoit reg revPtes).1
        (outcome φ (coreEnv st.regs env) st (compileRegion v.pc env.length reg))
  | .letVal pol rhs body, env, Φ, φ, st, hr, hb, hp, hl, hm, revPtes, revSpans, c₁, c₂, c₃ => by
    obtain ⟨hrhs, hbody⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨Ψ, ψ, tr, run⟩ := bindValue_eval st.regs 0x504f5300 env pol
      (compileRegion v.pc (env.length + 1) body) φ (evalTerm v env rhs) st
    rw [evalStepRegionAux, compileRegion,
      bind_ok _ φ _ st _ _ _ _ (compileT_runs st.regs v env hr st rhs hrhs φ), run]
    have ih := compileRegion_sound v body (evalTerm v env rhs :: env) ψ { st with transcript := tr }
      hr hb hp hbody hm revPtes revSpans c₁ (c₂ + polarityCommitCost pol) (c₃ && termDoitSafe rhs)
    exact (CoreOutcome.after ((Read.refl st).moved tr) ih).weaken (Nat.le_of_eq (Nat.zero_add _))
  | .letLoad pol op a body, env, Φ, φ, st, hr, hb, hp, hl, hm, revPtes, revSpans, c₁, c₂, c₃ => by
    obtain ⟨hoa, hbody⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hoa
    obtain ⟨port, next⟩ := hp
    have meter : loadOps op + coreMemOps body ≤ st.meter := hm
    have load := loadOpT_eval (slots env.length) (push φ (evalTerm v env a)) (coreEnv st.regs env)
      st v.mem op ho top_val hb port (by omega)
    rw [compileRegion, bind_ok _ φ _ st _ _ _ _ (compileT_runs st.regs v env hr st a ha φ)]
    cases he : rv64SailSig.evalLoad op v.mem (evalTerm v env a) with
    | none =>
      rw [he] at load
      obtain ⟨t, ht, rt⟩ := load
      rw [letLoad_none v env _ _ _ _ _ pol op a body rfl he, bind_trap _ _ _ st _ _ _ _ ht]
      exact (CoreOutcome.trap (rt.moved t.transcript) _).weaken (Nat.le_add_right _ _)
    | some triple =>
      obtain ⟨w, spans, cost⟩ := triple
      rw [he] at load
      obtain ⟨t, ht, rt⟩ := load
      obtain ⟨_, _, _, _, _, step⟩ := letLoad_some v env revSpans c₁ c₂ c₃ revPtes pol op a body rfl
        w spans cost he
      rw [step]
      obtain ⟨Ψ, ψ, tr, run⟩ := bindValue_eval st.regs 0x4c4f4144 env pol
        (compileRegion v.pc (env.length + 1) body) (push φ (evalTerm v env a)) w t
      rw [bind_ok _ _ _ st _ _ _ _ ht, run]
      have eRegs : t.regs = st.regs := rt.regs
      have ih := compileRegion_sound v body (w :: env) ψ { t with transcript := tr }
        (fun r => (congrFun eRegs _).trans (hr r)) (fun x => rt.bytes hb x)
        (by show PortsAt v t.mem _ _; rw [rt.mem]; exact next w spans cost he) hbody
        (by have := rt.low; show coreMemOps body ≤ t.meter; omega)
      rw [show coreEnv ({ t with transcript := tr } : MachineState).regs (w :: env) =
        coreEnv st.regs (w :: env) from congrArg (fun x => coreEnv x (w :: env)) eRegs] at ih
      exact CoreOutcome.after (rt.moved tr) (ih _ _ _ _ _)
  | .specCapCheck g body, env, Φ, φ, st, hr, hb, hp, hl, hm, revPtes, revSpans, c₁, c₂, c₃ => by
    obtain ⟨hg, hbody⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨ψ, run⟩ := branchT_eval st.regs v env hr st g hg (compileRegion v.pc env.length body)
      (capFail (slots env.length) (.litUnit (slots env.length).unused)) φ
    rw [evalStepRegionAux, compileRegion, run]
    cases evalPred v env g
    · simp only [Bool.false_eq_true, ↓reduceIte, capFail_eval]
      exact (CoreOutcome.trap (Moved.refl st) _).weaken (Nat.zero_le _)
    · simp only [↓reduceIte]
      exact compileRegion_sound v body env ψ st hr hb hp hbody hm _ _ _ _ _
  | .gammaMux g t f, env, Φ, φ, st, hr, hb, hp, hl, hm, revPtes, revSpans, c₁, c₂, c₃ => by
    obtain ⟨hgt, hf⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp hgt
    have mt : coreMemOps t ≤ max (coreMemOps t) (coreMemOps f) := Nat.le_max_left _ _
    have mf : coreMemOps f ≤ max (coreMemOps t) (coreMemOps f) := Nat.le_max_right _ _
    obtain ⟨ψ, run⟩ := branchT_eval st.regs v env hr st g hg (compileRegion v.pc env.length t)
      (compileRegion v.pc env.length f) φ
    rw [evalStepRegionAux, compileRegion, run]
    cases hc : evalPred v env g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (compileRegion_sound v f env ψ st hr hb (hp.2 hc) hf (Nat.le_trans mf hm) _ _ _ _ _).weaken mf
    · simp only [↓reduceIte]
      exact (compileRegion_sound v t env ψ st hr hb (hp.1 hc) ht (Nat.le_trans mt hm) _ _ _ _ _).weaken mt
  | .commit ws ss baseCost next, env, Φ, φ, st, hr, hb, hp, hl, hm, revPtes, revSpans, c₁, c₂, c₃ => by
    cases next with
    | envCall _ _ => cases ss <;> cases hl
    | halt _ => cases ss <;> cases hl
    | haltWord _ _ => cases ss <;> cases hl
    | fault code =>
      cases ss with
      | cons _ _ => cases hl
      | nil =>
        have run : outcome φ (coreEnv st.regs env) st
            (compileRegion v.pc env.length (.commit ws [] baseCost (.fault code))) =
            .trapped .capFault st :=
          capFail_eval (slots env.length) φ (coreEnv st.regs env) st (.litUnit (slots env.length).unused)
        rw [run]
        simp only [evalStepRegionAux, evalCommitStores]
        split
        · exact CoreOutcome.trap (Moved.refl st) code
        · exact .inl rfl
    | jump tgt =>
      simp only [lowerableRegion, Bool.and_eq_true] at hl
      obtain ⟨⟨⟨hn, hw⟩, ht⟩, hs⟩ := hl
      cases ss with
      | nil =>
        simp only [evalStepRegionAux, evalCommitStores]
        split
        · exact commit_step v env ws tgt hn hw ht st.regs st rfl hr v.mem hb _ φ
        · exact .inl rfl
      | cons x more =>
        obtain ⟨⟨mode, width⟩, addr, val⟩ := x
        cases more with
        | cons _ _ => cases hs
        | nil =>
          obtain ⟨hA, hV⟩ := Bool.and_eq_true_iff.mp hs
          have port : PortAt v.mem st.mem mode .store width.bytes (evalTerm v env addr) :=
            hp _ (List.mem_singleton.mpr rfl)
          have store := storeOpT_eval (slots env.length)
            (push (push φ (evalTerm v env addr)) (evalTerm v env val)) (coreEnv st.regs env) st v.mem
            mode width (there_val top_val) top_val hb port hm
          have first : outcome φ (coreEnv st.regs env) st
              (storeFirst v.pc env.length ((mode, width), addr, val)) =
              outcome (push (push φ (evalTerm v env addr)) (evalTerm v env val)) (coreEnv st.regs env)
                st (storeOpT (slots env.length) mode width (.there top) top) := by
            rw [storeFirst, bind_ok _ φ _ st _ _ _ _ (compileT_runs st.regs v env hr st addr hA φ),
              bind_ok _ _ _ st _ _ _ _ (compileT_runs st.regs v env hr st val hV _)]
          have shape : (compileRegion v.pc env.length
              (.commit ws [((mode, width), addr, val)] baseCost (.jump tgt)) : UTerm Φ env.length) =
              bind (slots env.length) (storeFirst v.pc env.length ((mode, width), addr, val))
                (commitT v.pc env.length ws tgt) := rfl
          rw [shape]
          cases he : rv64SailSig.evalStore (mode, width) v.mem (evalTerm v env addr)
              (evalTerm v env val) with
          | none =>
            rw [he] at store
            obtain ⟨t, hres, rt⟩ := store
            rw [store_none v env _ _ _ _ _ ws (mode, width) addr val baseCost (.jump tgt) he, bind_trap _ _ _ st _ _ _ _ (first.trans hres)]
            exact CoreOutcome.trap (rt.moved t.transcript) _
          | some triple =>
            obtain ⟨m', spans, cost⟩ := triple
            rw [he] at store
            obtain ⟨t, hres, bt, wt⟩ := store
            rw [store_some v env _ _ _ _ _ ws (mode, width) addr val tgt baseCost m' spans cost he]
            split
            · have eRegs : t.regs = st.regs := by rw [wt.rest]
              have ePc : t = { st with mem := t.mem, meter := t.meter } := wt.rest
              rw [bind_ok _ _ _ st _ _ _ _ (first.trans hres)]
              obtain ⟨u, hu, su, pu, ru, iu, bu, cu⟩ := commit_step v env ws tgt hn hw ht st.regs t
                eRegs hr m' bt (v.meter - (c₁ + baseCost + cost)) (push φ 0#64)
              refine ⟨u, ?_, ⟨?_, ?_, ?_⟩, pu, ru, fun i l => (iu i l).trans (congrFun eRegs i), bu,
                fun c n => (cu c n).trans (wt.other c n)⟩
              · rw [commitT_eval st.regs v env hr t ws tgt hn hw ht] at hu ⊢
                exact hu
              · show st.meter ≤ u.meter + (2 + width.bytes)
                have := wt.low; have := su.low; omega
              · exact Nat.le_trans su.high wt.high
              · have e := su.rest
                rw [ePc] at e
                exact e
            · exact .inl rfl

/-! ## One instruction -/

/-- Lower one step region at a known code address. Registers, branch targets
and comparison operands are read at run time. -/
def lowerStep {Φ : Ports} (pc : BitVec 64) (reg : StepRegion rv64SailSig Unit) :
    Option (Prog Φ [] .unit) :=
  if lowerableRegion reg then some (snapPrologue 50 (compileRegion pc 0 reg)) else none

/-- Core registers and memory bytes agree with the machine valuation. -/
structure CoreRel (v : rv64SailSig.Val) (st : MachineState) : Prop where
  regs : ∀ r, st.regs (sailRegIdx r) = v.regs r
  bytes : BytesRel v.mem.phys st

/-- **Soundness of the lowering, for every valuation and every Core state that
shows it.** The outcome of the region determines the outcome of the lowered term
as `CoreOutcome` says. `PortsAt` is about translated accesses only. -/
theorem lowerStep_sound {Φ : Ports} (φ : PhiEnv Φ) (reg : StepRegion rv64SailSig Unit)
    (term : Prog Φ [] .unit) (v : rv64SailSig.Val) (st : MachineState)
    (compiled : lowerStep v.pc reg = some term) (rel : CoreRel v st)
    (ports : PortsAt v st.mem [] reg) (meter : coreMemOps reg ≤ st.meter) :
    CoreOutcome (coreMemOps reg) st (evalStepRegion reg v).1 (evalSem φ .nil st term).1 := by
  unfold lowerStep at compiled
  split at compiled
  · rename_i hl
    cases compiled
    rw [evalSem_snapPrologue]
    exact compileRegion_sound v reg [] φ st rel.regs rel.bytes ports hl meter [] [] 0 0 true
  · cases compiled

/-- An instruction with no lowering: a quotient, a remainder or the high half of
a product. -/
def coreRefused : Rv64SailInstr → Bool
  | .mul .mul _ _ _ | .mulw .mulw _ _ _ => false
  | .mul _ _ _ _ | .mulw _ _ _ _ => true
  | _ => false

private theorem gpr_lowerable (r : Rv64Gpr) : lowerableTerm (gprTerm r) = true := by
  unfold gprTerm
  split <;> rfl

private theorem write_lowerable (rd : Rv64Gpr) (t : StepTerm rv64SailSig) (h : lowerableTerm t = true)
    (cost : Nat) (tgt : StepTerm rv64SailSig) (ht : lowerableTerm tgt = true) :
    lowerableRegion (.commit (gprWriteList rd t) [] cost (.jump tgt)) = true := by
  unfold gprWriteList
  split <;> simp [lowerableRegion, lowerableStores, listNodupNat, h, ht]

private theorem raise_lowerable (cause : Nat) (hc : cause < 64) (tv : StepTerm rv64SailSig)
    (h : lowerableTerm tv = true) (code : Nat) :
    lowerableRegion (raiseRegion cause tv code) = true := by
  unfold raiseRegion byFlag
  have t : lowerablePred (.testBit cause) = true := decide_eq_true hc
  cases (cause == 12 || cause == 13 || cause == 15) <;>
    simp [lowerableRegion, lowerableGuard, lowerablePred, lowerableTerm, lowerableStores,
      lowerableOp2, hsTrapRegion, listNodupNat, sailRegIdx, h, hc]

private theorem access_lowerable (rs : Rv64Gpr) (imm : BitVec 12)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit)
    (h : ∀ mode, lowerableRegion (body mode) = true) :
    lowerableRegion (accessRegion rs imm body) = true := by
  simp [accessRegion, byFlag, lowerableRegion, lowerableGuard, lowerablePred, lowerableTerm,
    gpr_lowerable, h]

private theorem cause_lt (mode : Rv64AccessMode) (kind : PageAccess) (g : Bool) :
    accessCause mode kind g < 64 := by
  cases mode <;> cases kind <;> cases g <;> simp [accessCause, pageCause]

private theorem checked_lowerable (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat)
    (hn : widthOk n = true) (body : StepRegion rv64SailSig Unit) (h : lowerableRegion body = true) :
    lowerableRegion (checkedAccess mode kind n body) = true := by
  simp [checkedAccess, lowerableRegion, lowerableLoad, lowerableGuard, lowerablePred, lowerableTerm,
    hn, h, raise_lowerable _ (cause_lt mode kind _) (.bvar 1) rfl]

private theorem csr_lowerable (rd rs : Rv64Gpr) (b : Bool) (csr : Rv64CsrId) :
    lowerableRegion (csrRegion rd rs b csr) = true := by
  have hrd := rd.isLt
  have ne : ∀ c : Rv64CsrId, sailRegIdx (csrToReg c) ≠ rd.val := by
    intro c
    cases c <;> simp only [csrToReg, sailRegIdx] <;> omega
  have num : sailRegIdx (.gpr rd) = rd.val := rfl
  unfold csrRegion gprWriteList
  cases b <;> cases (rs == 0) <;> cases (rd == ⟨0, by decide⟩) <;>
    simp [lowerableRegion, lowerableStores, listNodupNat, lowerableTerm, lowerableOp2, gpr_lowerable,
      num, Ne.symm (ne csr)]

private theorem checkedCsr_lowerable (rd rs : Rv64Gpr) (b : Bool) (csr : Rv64CsrId) :
    lowerableRegion (checkedCsrRegion rd rs b csr) = true := by
  unfold checkedCsrRegion byFlag
  cases guestCsr csr <;>
    simp [lowerableRegion, lowerableGuard, lowerablePred, lowerableTerm, csr_lowerable,
      raise_lowerable 2 (by decide) (.const 0) rfl, raise_lowerable 22 (by decide) (.const 0) rfl]

private theorem mResult_lowerable (rd : Rv64Gpr) (op : Rv64SailOp2) (a b : Rv64Gpr) :
    lowerableRegion (mResultRegion rd (.bin op (gprTerm a) (gprTerm b))) = lowerableOp2 op := by
  unfold mResultRegion
  split <;> simp [lowerableRegion, lowerableStores, listNodupNat, lowerableTerm, gpr_lowerable]

/-- Every instruction of the byte-decoded table lowers, except division,
remainder and the high products. -/
theorem sem_lowerable_iff (op : Rv64SailInstr) :
    lowerableRegion (rv64SailSem op) = !coreRefused op := by
  cases op with
  | rtype | rtypew | itype | shiftiop | shiftiwop | addiw =>
    exact write_lowerable _ _ (by simp [lowerableTerm, lowerableOp2, gpr_lowerable]) _ _ rfl
  | utype op rd imm => cases op <;> exact write_lowerable _ _ rfl _ _ rfl
  | mul op rd a b =>
    refine (mResult_lowerable rd (.mop op) a b).trans ?_
    cases op <;> rfl
  | mulw op rd a b =>
    refine (mResult_lowerable rd (.mwop op) a b).trans ?_
    cases op <;> rfl
  | load op rd rs imm =>
    refine access_lowerable rs imm _ fun mode => checked_lowerable mode _ _ (by cases op <;> decide) _ ?_
    show (lowerableLoad _ && true && _) = true
    rw [write_lowerable rd (.bvar 0) rfl 1 _ rfl]
    rfl
  | store w rs rt imm =>
    refine access_lowerable rs imm _ fun mode => checked_lowerable mode _ _ (by cases w <;> decide) _ ?_
    simp [lowerableRegion, lowerableStores, listNodupNat, lowerableTerm, gpr_lowerable]
  | branch op a b imm =>
    simp [rv64SailSem, lowerableRegion, lowerableStores, lowerableGuard, lowerablePred, lowerableTerm,
      listNodupNat, gpr_lowerable, coreRefused]
  | jal rd imm =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      write_lowerable rd (.un .add4 .pc) rfl 1 (.un (.addImm21 imm) .pc) rfl⟩, rfl⟩
  | jalr rd rs imm =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨by simp [lowerableGuard, lowerablePred, lowerableTerm, gpr_lowerable],
        write_lowerable rd (.un .add4 .pc) rfl 1 (.un (.jalrTarget imm) (gprTerm rs))
          (gpr_lowerable rs)⟩, rfl⟩
  | csrrw rd rs csr => exact checkedCsr_lowerable rd rs false csr
  | csrrs rd rs csr => exact checkedCsr_lowerable rd rs true csr
  | sret =>
    simp [rv64SailSem, byFlag, lowerableRegion, lowerableStores, lowerableGuard, lowerablePred,
      lowerableTerm, listNodupNat, sailRegIdx, coreRefused,
      raise_lowerable 2 (by decide) (.const 0) rfl, raise_lowerable 22 (by decide) (.const 0) rfl]
  | ecall | vsToHsTrap => rfl
  | fence => rfl

/-! ## Machine mode needs no MMU -/

private theorem byFlag_ports {v : rv64SailSig.Val} {mem : Nat → Rv64Word → Rv64Word}
    {env : List Rv64Word} {r : Rv64SailReg} {p : Rv64SailPredOp} {w : Rv64Word}
    {k : Bool → StepRegion rv64SailSig Unit}
    (h : PortsAt v mem env (k (rv64SailSig.evalPred p (v.regs r) w))) :
    PortsAt v mem env (byFlag r p w k) := by
  have e : evalPred v env (.cmp p (.reg r) (.const w)) = rv64SailSig.evalPred p (v.regs r) w := rfl
  constructor <;> intro t <;> rw [e] at t <;> rw [t] at h <;> exact h

private theorem raise_ports (v : rv64SailSig.Val) (mem : Nat → Rv64Word → Rv64Word)
    (env : List Rv64Word) (cause : Nat) (tv : StepTerm rv64SailSig) (code : Nat) :
    PortsAt v mem env (raiseRegion cause tv code) := by
  unfold raiseRegion
  refine byFlag_ports ?_
  refine byFlag_ports ?_
  split
  · exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  · exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩

private theorem machine_access (v : rv64SailSig.Val) (mem : Nat → Rv64Word → Rv64Word)
    (priv : v.regs .priv = 3) (rs : Rv64Gpr) (imm : BitVec 12) (kind : PageAccess) (n : Nat)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit)
    (h : ∀ env, PortsAt v mem env (body .physical)) :
    PortsAt v mem [] (accessRegion rs imm fun mode => checkedAccess mode kind n (body mode)) := by
  unfold accessRegion
  rw [PortsAt]
  refine byFlag_ports ?_
  have three : rv64SailSig.evalPred (.bop .beq) (v.regs .priv) 3 = true := by rw [priv]; rfl
  rw [three]
  show PortsAt v mem _ (checkedAccess .physical kind n (body .physical))
  refine ⟨.inl rfl, fun w _ _ _ => ⟨fun _ => h _, fun _ =>
    ⟨fun _ => raise_ports _ _ _ _ _ _, fun _ => raise_ports _ _ _ _ _ _⟩⟩⟩

private theorem storeless_ports (v : rv64SailSig.Val) (mem : Nat → Rv64Word → Rv64Word) :
    (reg : StepRegion rv64SailSig Unit) → isMemFreeRegion reg = true → (env : List Rv64Word) →
    PortsAt v mem env reg
  | .letVal _ t b, h, env => storeless_ports v mem b h (evalTerm v env t :: env)
  | .letLoad _ _ _ _, h, _ => by cases h
  | .specCapCheck _ b, h, env => storeless_ports v mem b h env
  | .gammaMux _ t f, h, env =>
    have h := Bool.and_eq_true_iff.mp h
    ⟨fun _ => storeless_ports v mem t h.1 env, fun _ => storeless_ports v mem f h.2 env⟩
  | .commit _ [] _ _, _, _ => fun _ m => (List.not_mem_nil m).elim
  | .commit _ (_ :: _) _ _, h, _ => by cases h

/-- In machine mode no instruction asks the MMU spaces anything. -/
theorem portsAt_machine (v : rv64SailSig.Val) (mem : Nat → Rv64Word → Rv64Word)
    (priv : v.regs .priv = 3) (op : Rv64SailInstr) : PortsAt v mem [] (rv64SailSem op) := by
  cases op with
  | load op rd rs imm =>
    exact machine_access v mem priv rs imm .load op.bytes
      (fun mode => .letLoad .pos (.data mode op) (.bvar 1)
        (.commit (gprWriteList rd (.bvar 0)) [] 1 (.jump (.un .add4 .pc))))
      fun _ => ⟨.inl rfl, fun _ _ _ _ _ m => (List.not_mem_nil m).elim⟩
  | store w rs rt imm =>
    exact machine_access v mem priv rs imm .store w.bytes
      (fun mode => .commit [] [((mode, w), .bvar 1, gprTerm rt)] 1 (.jump (.un .add4 .pc)))
      fun _ x m => by rw [List.mem_singleton.mp m]; exact .inl rfl
  | csrrw _ _ csr | csrrs _ _ csr =>
    refine storeless_ports v mem _ ?_ []
    rw [rv64SailSem]
    unfold checkedCsrRegion
    cases guestCsr csr <;> rfl
  | mul _ rd _ _ | mulw _ rd _ _ =>
    refine storeless_ports v mem _ ?_ []
    rw [rv64SailSem]
    unfold mResultRegion
    split <;> rfl
  | utype op _ _ => cases op <;> exact storeless_ports v mem _ rfl []
  | _ => exact storeless_ports v mem _ rfl []

/-! ## Fetched instructions -/

/-- An instruction fetched by the reference machine, run on both sides. The Core
state agrees with the machine again afterwards, so in machine mode steps can be
chained without refreshing anything. -/
theorem lowerTableStep_sound (s : Rv64SailState) (op : Rv64SailInstr) (st : MachineState)
    (fetched : rv64SailFetch s = some op) (accepted : coreRefused op = false)
    (rel : CoreRel (rv64SailEnc s) st)
    (ports : s.regs .priv = 3 ∨ PortsAt (rv64SailEnc s) st.mem [] (rv64SailSem op))
    (meter : coreMemOps (rv64SailSem op) ≤ st.meter) :
    ∃ term : Prog [] [] .unit, lowerStep s.pc (rv64SailSem op) = some term ∧
      CoreOutcome (coreMemOps (rv64SailSem op)) st ((rv64SailRefStep s).mapState rv64SailEnc)
        (evalSem .nil .nil st term).1 := by
  have low : lowerableRegion (rv64SailSem op) = true := by rw [sem_lowerable_iff, accepted]; rfl
  refine ⟨_, ite_eq_left low, ?_⟩
  have h := rv64SailTable.sound s op fetched
  change (rv64SailRefStep s).mapState rv64SailEnc =
    (evalStepRegion (rv64SailSem op) (rv64SailEnc s)).1 at h
  rw [h]
  exact lowerStep_sound .nil (rv64SailSem op) _ (rv64SailEnc s) st (ite_eq_left low) rel
    (ports.elim (fun p => portsAt_machine (rv64SailEnc s) st.mem p op) id) meter

/-- The Core state that shows a machine valuation, with enough meter for `n`
operations. -/
def coreInput (v : rv64SailSig.Val) (n : Nat) : MachineState :=
  { pc := v.pc
    regs := fun i => if i < 50 then v.regs (sailRegOfIdx i) else 0
    mem := coreMem v.mem
    transcript := [], squeezeCursor := 0, meter := n }

theorem coreInput_rel (v : rv64SailSig.Val) (n : Nat) : CoreRel v (coreInput v n) := by
  refine ⟨fun r => ?_, fun _ => rfl⟩
  dsimp only [coreInput]
  rw [ite_eq_left (sailRegIdx_lt r), sailRegOfIdx_idx]

/-- No hypothesis about a Core state is left: from any machine state, in any
privilege mode, the term run on the state's own Core view does what the
instruction does. -/
theorem lowerTableStep_run (s : Rv64SailState) (op : Rv64SailInstr)
    (fetched : rv64SailFetch s = some op) (accepted : coreRefused op = false) :
    ∃ term : Prog [] [] .unit, lowerStep s.pc (rv64SailSem op) = some term ∧
      let st := coreInput (rv64SailEnc s) (coreMemOps (rv64SailSem op))
      CoreOutcome (coreMemOps (rv64SailSem op)) st ((rv64SailRefStep s).mapState rv64SailEnc)
        (evalSem .nil .nil st term).1 :=
  lowerTableStep_sound s op _ fetched accepted (coreInput_rel _ _)
    (.inr (portsAt_coreMem _ _ _)) (Nat.le_refl _)

end Aurora.Mounts.Rv64SailMount
end
