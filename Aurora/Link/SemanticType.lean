module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec
public import Aurora.Lift.MachineTable

/-!
# `Aurora.Link.SemanticType` — Semantic Target-Code Linking `⟦Γ ⊢ τ⟧`, `BiCTree`, & Polytime `KnoxIPR`

Realizes Amal Ahmed's / PRL verified-linking architecture alongside `AuroraDimSum` constructive
Choice Trees (`BiCTree`) and polytime/probabilistic `KnoxIPR` wire refinement in Lean 4.37.1,
welded directly onto `Aurora.Core.Syntax.SecrecyLabel`, `Aurora.Core.Judge.ExecModel`,
`Aurora.Core.BunchedUmem`, and `Aurora.Lift.MachineTable`:

1. **Relational Bunched Target-Code Predicates (`SemTypeSpec`, `InhabitsSemFn` = `img ∈ ⟦(Φ ; τ₁) ⊢[B] τ₂⟧`)**:
   - Enforces `FIPGrade` closure-lock persistence (`omega_semType_persistent_core`), load-bearing
     `SecrecyLabel` flow discipline (`secrecy_no_downward_leak`, `semFn_rejects_hid_to_pub_downgrade`),
     multi-dimensional `WcetBudget` (`maxSteps`, `maxMemAccesses`, `maxCoins`), concrete `UmemView`
     frame preservation (`CallingConv.frameRel`), callee-saved preservation, scratch-register
     zeroization, and relational `IsaStepObs` constant-time + `SpecCapGate` noninterference;
   - Unifies four linking theorems under one semantic predicate:
     - **`sem_link_seq`**: compositional linking across heterogeneous producers;
     - **`fundamental_compiler_bridge`**: instantiated concretely by `coreTermBackendCert`
       compiling straight-line `Aurora.Core.Syntax.Term` programs onto `rv64hCodeTable`;
     - **`sydtv_cert_inhabits_semFn`**: `TableLoopCert` (`n = 0` & `n > 0`) membership;
     - **`aul4_trap_stub_inhabits_semFn`**: concludes `InhabitsSemFn` on the nose for the full
       8-write RV64-H `VS → HS` trap-entry stub over `rv64hCodeTable`.

2. **`AuroraDimSum` Constructive Bipolar Choice Trees (`BiCTree`) & `RobustDimSum` Back-Translation**:
   - Mode-`K` choice trees (`ret`, `outOfFuel`, `tau`, `visOut`, `visIn`, `brDem`, `brAng`, `coinAlloc`)
     where `linkBiCTree 0` transitions explicitly to `.outOfFuel` (never silently dropping `server`!),
     with `refinesBiCTree_refl`, `refinesBiCTree_trans`, `linkBiCTree_congr`, and
     `robust_confine_backtranslate`.

3. **Constructive Polytime + TRNG `KnoxIPR` (`TreeWithinBudget`, `PolyEmulator`, `KnoxIPR`)**:
   - `TreeWithinBudget` structurally bounds worst-case steps, wire accesses, and `coinAlloc` draws
     along every branch of `PolyEmulator.tree`;
   - Proves `knoxIpr_preserves_wire_indistinguishability`, `emulator_exceeding_bound_rejected`, and
     `knoxIpr_rejects_over_budget_leak` (both timing-step and coin-draw leaks cannot inhabit `PolyEmulator`).
-/

public section

namespace Aurora.Link

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Lift

/-! ## 1. Secrecy Flow, Deterministic `WcetBudget`, & Relational Bunched `SemTypeSpec` -/

/-- `@Hid` witnesses never flow downward into `@Pub` observations (`IsaStepObs` / branch targets). -/
theorem secrecy_no_downward_leak : Aurora.Core.Syntax.SecrecyLabel.le .hid .pub = false :=
  rfl

namespace SecrecyLabel

/-- Qualified re-export of `@Hid ⋢ @Pub` downward-leak refusal for documentation references. -/
theorem secrecy_no_downward_leak : Aurora.Core.Syntax.SecrecyLabel.le .hid .pub = false :=
  rfl

end SecrecyLabel

/-- Deterministic multi-dimensional TigerStyle resource & WCET budget (`0` empirical wall-clock loops). -/
structure WcetBudget where
  maxSteps       : Nat
  maxMemAccesses : Nat
  maxCoins       : Nat
  deriving DecidableEq, Repr, Inhabited

namespace WcetBudget

@[expose] def zero : WcetBudget :=
  { maxSteps := 0, maxMemAccesses := 0, maxCoins := 0 }

@[expose] def add (a b : WcetBudget) : WcetBudget where
  maxSteps       := a.maxSteps + b.maxSteps
  maxMemAccesses := a.maxMemAccesses + b.maxMemAccesses
  maxCoins       := a.maxCoins + b.maxCoins

@[expose] def le (a b : WcetBudget) : Prop :=
  a.maxSteps ≤ b.maxSteps ∧
  a.maxMemAccesses ≤ b.maxMemAccesses ∧
  a.maxCoins ≤ b.maxCoins

@[expose] def leB (a b : WcetBudget) : Bool :=
  decide (a.maxSteps ≤ b.maxSteps) &&
  decide (a.maxMemAccesses ≤ b.maxMemAccesses) &&
  decide (a.maxCoins ≤ b.maxCoins)

theorem leB_iff_le (a b : WcetBudget) : leB a b = true ↔ le a b := by
  unfold leB le
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem le_refl (b : WcetBudget) : le b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : WcetBudget} (h₁ : le a b) (h₂ : le b c) : le a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

theorem add_mono {a₁ a₂ b₁ b₂ : WcetBudget} (ha : le a₁ b₁) (hb : le a₂ b₂) :
    le (add a₁ a₂) (add b₁ b₂) :=
  ⟨Nat.add_le_add ha.1 hb.1,
   Nat.add_le_add ha.2.1 hb.2.1,
   Nat.add_le_add ha.2.2 hb.2.2⟩

end WcetBudget

/-- Semantic type & spatial-ownership specification over target machine valuations `Val`:
- `ViewRel Δ v₁ v₂` is a **relational** bunched PER so `@Pub` types enforce value agreement
  while `@Hid` types relate arbitrary distinct secret witnesses owning spatial view `Δ`;
- `secrecy` is enforced as a load-bearing flow condition inside `InhabitsSemFn`;
- `closure_lock_sound` enforces that duplicable/erased grades (`omega` / `zero`) cannot capture
  exclusive spatial leaves (`hasExcl Δ = false`). -/
structure SemTypeSpec (Val : Type) where
  fipGrade           : FIPGrade
  secrecy            : Aurora.Core.Syntax.SecrecyLabel
  ViewRel            : UmemView → Val → Val → Prop
  closure_lock_sound : (fipGrade = .omega ∨ fipGrade = .zero) →
    ∀ Δ v₁ v₂, ViewRel Δ v₁ v₂ → hasExcl Δ = false

/-- **Semantic Closure-Lock Persistence (`omega_semType_persistent_core`):**
Any spatial view `Δ` inhabited by a shared `.omega` or erased `.zero` `SemTypeSpec` equals its
persistent `pcmCore` (`pcmCore Δ = Δ`) and duplicates idempotently (`viewOp Δ Δ = some Δ`). -/
theorem omega_semType_persistent_core {Val : Type}
    (τ : SemTypeSpec Val) (Δ : UmemView) (v₁ v₂ : Val)
    (hGrade : τ.fipGrade = .omega ∨ τ.fipGrade = .zero)
    (hRel : τ.ViewRel Δ v₁ v₂) :
    pcmCore Δ = Δ ∧ viewOp Δ (pcmCore Δ) = some Δ := by
  have hNoExcl : hasExcl Δ = false := τ.closure_lock_sound hGrade Δ v₁ v₂ hRel
  exact ⟨(pcmCore_eq_self_iff_no_excl Δ).mpr hNoExcl, viewOp_self_pcmCore Δ⟩

/-! ## 2. Target Calling Convention, Traced Runs, & Semantic Membership `⟦(Φ ; τ₁) ⊢[B] τ₂⟧` -/

/-- Target ABI / architectural calling convention specifying callee-saved registers,
exit-wiped scratch registers (`vzeroall` / transient CSRs), and concrete `UmemView` memory-frame
preservation (`frameRel Δ_frame vPre vPost`). -/
structure CallingConv (Sig : MachineSig) where
  calleeSaved    : List Sig.Reg
  scratchZero    : List Sig.Reg
  frameRel       : UmemView → Sig.Val → Sig.Val → Prop
  frameRel_refl  : ∀ Δ v, frameRel Δ v v
  frameRel_trans : ∀ Δ v₁ v₂ v₃, frameRel Δ v₁ v₂ → frameRel Δ v₂ v₃ → frameRel Δ v₁ v₃

/-- Total memory-probe count across a `IsaStepObs` trace. -/
@[expose] def totalObsAccesses {Addr : Type} : List (Aurora.Lift.IsaStepObs Addr) → Nat
  | [] => 0
  | o :: rest => o.memAccesses.length + totalObsAccesses rest

/-- Total positive-cell / oracle commitment draws across a `IsaStepObs` trace. -/
@[expose] def totalObsCommits {Addr : Type} : List (Aurora.Lift.IsaStepObs Addr) → Nat
  | [] => 0
  | o :: rest => o.committedCells + totalObsCommits rest

theorem totalObsAccesses_append {Addr : Type} :
    (tr₁ tr₂ : List (Aurora.Lift.IsaStepObs Addr)) →
    totalObsAccesses (tr₁ ++ tr₂) = totalObsAccesses tr₁ + totalObsAccesses tr₂
  | [], _ => by simp only [List.nil_append, totalObsAccesses, Nat.zero_add]
  | o :: rest, tr₂ => by
    simp only [List.cons_append, totalObsAccesses,
      totalObsAccesses_append rest tr₂, Nat.add_assoc]

theorem totalObsCommits_append {Addr : Type} :
    (tr₁ tr₂ : List (Aurora.Lift.IsaStepObs Addr)) →
    totalObsCommits (tr₁ ++ tr₂) = totalObsCommits tr₁ + totalObsCommits tr₂
  | [], _ => by simp only [List.nil_append, totalObsCommits, Nat.zero_add]
  | o :: rest, tr₂ => by
    simp only [List.cons_append, totalObsCommits,
      totalObsCommits_append rest tr₂, Nat.add_assoc]

theorem allObsClean_append_pub {Addr : Type} (xs ys : List (Aurora.Lift.IsaStepObs Addr)) :
    AllObsClean xs = true → AllObsClean ys = true → AllObsClean (xs ++ ys) = true := by
  unfold AllObsClean
  rw [List.all_append, Bool.and_eq_true]
  exact fun hx hy => ⟨hx, hy⟩

/-- Execute `k` concrete steps of `M` while collecting the `Table`-derived `IsaStepObs` leakage trace. -/
@[expose] def runTracedSteps {M : Machine} {Sig : MachineSig} (T : Table M Sig) :
    Nat → M.State → Option (M.State × List (Aurora.Lift.IsaStepObs Sig.Addr))
  | 0, s => some (s, [])
  | k + 1, s =>
    match M.fetch s with
    | none => none
    | some op =>
      let obs := (evalStepRegion (T.sem op) (T.enc s)).2
      match M.step s with
      | .next s' =>
        match runTracedSteps T k s' with
        | none => none
        | some (sFinal, trTail) => some (sFinal, obs :: trTail)
      | .envCall _ _ | .halted _ _ | .fault _ => none

/-- Multi-step traced runs compose sequentially (`k₁` steps followed by `k₂` steps). -/
theorem runTracedSteps_append {M : Machine} {Sig : MachineSig} (T : Table M Sig) :
    (k₁ k₂ : Nat) → (s₀ s₁ s₂ : M.State) →
    (tr₁ tr₂ : List (Aurora.Lift.IsaStepObs Sig.Addr)) →
    runTracedSteps T k₁ s₀ = some (s₁, tr₁) →
    runTracedSteps T k₂ s₁ = some (s₂, tr₂) →
    runTracedSteps T (k₁ + k₂) s₀ = some (s₂, tr₁ ++ tr₂)
  | 0, _, _, s₁, s₂, _, tr₂, h₁, h₂ => by
    injection h₁ with hPair
    rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
    simpa only [Nat.zero_add, List.nil_append] using h₂
  | k + 1, k₂, s₀, s₁, s₂, tr₁, tr₂, h₁, h₂ => by
    unfold runTracedSteps at h₁
    cases hF : M.fetch s₀ with
    | none => rw [hF] at h₁; cases h₁
    | some op =>
      rw [hF] at h₁
      dsimp only at h₁
      cases hS : M.step s₀ with
      | envCall _ _ | halted _ _ | fault _ =>
        rw [hS] at h₁; cases h₁
      | next sMid =>
        rw [hS] at h₁
        dsimp only at h₁
        cases hTail : runTracedSteps T k sMid with
        | none => rw [hTail] at h₁; cases h₁
        | some midPair =>
          rw [hTail] at h₁
          rcases midPair with ⟨sMidEnd, trMid⟩
          injection h₁ with hPair
          rcases Prod.mk.inj hPair with ⟨hEndEq, hTrEq⟩
          subst hEndEq; subst hTrEq
          have ih := runTracedSteps_append T k k₂ sMid sMidEnd s₂ trMid tr₂ hTail h₂
          rw [show (k + 1) + k₂ = (k + k₂) + 1 from Nat.succ_add k k₂]
          unfold runTracedSteps
          rw [hF]
          dsimp only
          rw [hS]
          dsimp only
          rw [ih]
          rfl

/-- **Semantic Target-Code Membership `⟦(Φ ; τ_in) ⊢[B] τ_out⟧` (`InhabitsSemFn`):**
Every load-bearing contract field is enforced:
- `τ_in.secrecy.le τ_out.secrecy = true` (forbids `.hid → .pub` leaks);
- identical `IsaStepObs` trace `tr` with `AllObsClean tr = true` across `(s₁, s₂)`;
- full `WcetBudget` accounting (`k ≤ B.maxSteps`, `totalObsAccesses tr ≤ B.maxMemAccesses`,
  `totalObsCommits tr ≤ B.maxCoins`);
- concrete `UmemView` frame preservation (`cc.frameRel Δ_frame`);
- callee-saved preservation and scratch-register zeroization. -/
@[expose] def InhabitsSemFn {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (cc : CallingConv Sig)
    (entryPc exitPc : Sig.Addr)
    (Φ : Prop) (τ_in τ_out : SemTypeSpec Sig.Val) (B : WcetBudget) : Prop :=
  τ_in.secrecy.le τ_out.secrecy = true ∧
  ∀ (s₁ s₂ : M.State) (Δ_in Δ_frame Δ_tot : UmemView),
    Φ →
    SplitView Δ_tot Δ_in Δ_frame →
    (T.enc s₁).pc = entryPc →
    (T.enc s₂).pc = entryPc →
    τ_in.ViewRel Δ_in (T.enc s₁) (T.enc s₂) →
    (∀ r, r ∈ cc.calleeSaved →
      (T.enc s₁).regs r = (T.enc s₂).regs r) →
    ∃ (k : Nat) (s₁' s₂' : M.State) (tr : List (Aurora.Lift.IsaStepObs Sig.Addr))
      (Δ_out Δ_tot' : UmemView),
      runTracedSteps T k s₁ = some (s₁', tr) ∧
      runTracedSteps T k s₂ = some (s₂', tr) ∧
      k ≤ B.maxSteps ∧
      totalObsAccesses tr ≤ B.maxMemAccesses ∧
      totalObsCommits tr ≤ B.maxCoins ∧
      AllObsClean tr = true ∧
      (T.enc s₁').pc = exitPc ∧
      (T.enc s₂').pc = exitPc ∧
      SplitView Δ_tot' Δ_out Δ_frame ∧
      cc.frameRel Δ_frame (T.enc s₁) (T.enc s₁') ∧
      cc.frameRel Δ_frame (T.enc s₂) (T.enc s₂') ∧
      τ_out.ViewRel Δ_out (T.enc s₁') (T.enc s₂') ∧
      (∀ r, r ∈ cc.calleeSaved →
        (T.enc s₁').regs r = (T.enc s₁).regs r ∧
        (T.enc s₂').regs r = (T.enc s₂).regs r) ∧
      (∀ r, r ∈ cc.scratchZero →
        (T.enc s₁').regs r = Sig.zeroWord ∧
        (T.enc s₂').regs r = Sig.zeroWord)

/-- **Secrecy Non-Downgrade Enforcement (`semFn_rejects_hid_to_pub_downgrade`):**
No target routine can inhabit `InhabitsSemFn` from a `@Hid` input specification to a `@Pub` output
specification (`SemTypeSpec.secrecy` is strictly load-bearing). -/
theorem semFn_rejects_hid_to_pub_downgrade {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (cc : CallingConv Sig) (pc₀ pc₁ : Sig.Addr) (Φ : Prop)
    (τ_in τ_out : SemTypeSpec Sig.Val) (B : WcetBudget)
    (hHid : τ_in.secrecy = .hid) (hPub : τ_out.secrecy = .pub) :
    ¬ InhabitsSemFn T cc pc₀ pc₁ Φ τ_in τ_out B := by
  intro hInh
  have hFlow := hInh.1
  rw [hHid, hPub] at hFlow
  cases hFlow

/-- **Compositional Cross-Producer Semantic Linking (`sem_link_seq`).** -/
theorem sem_link_seq {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (cc : CallingConv Sig)
    (pc₀ pc₁ pc₂ : Sig.Addr)
    (Φ : Prop) (τ₁ τ₂ τ₃ : SemTypeSpec Sig.Val) (B₁ B₂ : WcetBudget)
    (hFirst  : InhabitsSemFn T cc pc₀ pc₁ Φ τ₁ τ₂ B₁)
    (hSecond : InhabitsSemFn T cc pc₁ pc₂ Φ τ₂ τ₃ B₂) :
    InhabitsSemFn T cc pc₀ pc₂ Φ τ₁ τ₃ (WcetBudget.add B₁ B₂) := by
  refine ⟨Aurora.Core.Syntax.SecrecyLabel.le_trans hFirst.1 hSecond.1, ?_⟩
  intro s₁ s₂ Δ₁ Δ_frame Δ_tot hΦ hSplit₀ hPc₁ hPc₂ hRel₁ hCallee₀
  obtain ⟨k₁, s₁Mid, s₂Mid, tr₁, Δ₂, Δ_totMid,
    hRun₁A, hRun₁B, hk₁, hMem₁, hCoins₁, hClean₁, hPcMid₁, hPcMid₂,
    hSplitMid, hFr₁A, hFr₁B, hRel₂, hCalleeMid, _⟩ :=
    hFirst.2 s₁ s₂ Δ₁ Δ_frame Δ_tot hΦ hSplit₀ hPc₁ hPc₂ hRel₁ hCallee₀
  have hCalleeAgreeMid : ∀ r, r ∈ cc.calleeSaved →
      (T.enc s₁Mid).regs r = (T.enc s₂Mid).regs r := by
    intro r hr
    rw [(hCalleeMid r hr).1, (hCalleeMid r hr).2]
    exact hCallee₀ r hr
  obtain ⟨k₂, s₁End, s₂End, tr₂, Δ₃, Δ_totEnd,
    hRun₂A, hRun₂B, hk₂, hMem₂, hCoins₂, hClean₂, hPcEnd₁, hPcEnd₂,
    hSplitEnd, hFr₂A, hFr₂B, hRel₃, hCalleeEnd, hScratchEnd⟩ :=
    hSecond.2 s₁Mid s₂Mid Δ₂ Δ_frame Δ_totMid hΦ hSplitMid hPcMid₁ hPcMid₂ hRel₂ hCalleeAgreeMid
  refine ⟨k₁ + k₂, s₁End, s₂End, tr₁ ++ tr₂, Δ₃, Δ_totEnd,
    runTracedSteps_append T k₁ k₂ s₁ s₁Mid s₁End tr₁ tr₂ hRun₁A hRun₂A,
    runTracedSteps_append T k₁ k₂ s₂ s₂Mid s₂End tr₁ tr₂ hRun₁B hRun₂B,
    Nat.add_le_add hk₁ hk₂,
    ?_,
    ?_,
    allObsClean_append_pub tr₁ tr₂ hClean₁ hClean₂,
    hPcEnd₁, hPcEnd₂, hSplitEnd,
    cc.frameRel_trans Δ_frame (T.enc s₁) (T.enc s₁Mid) (T.enc s₁End) hFr₁A hFr₂A,
    cc.frameRel_trans Δ_frame (T.enc s₂) (T.enc s₂Mid) (T.enc s₂End) hFr₁B hFr₂B,
    hRel₃, ?_, hScratchEnd⟩
  · rw [totalObsAccesses_append]
    exact Nat.add_le_add hMem₁ hMem₂
  · rw [totalObsCommits_append]
    exact Nat.add_le_add hCoins₁ hCoins₂
  · intro r hr
    exact ⟨(hCalleeEnd r hr).1.trans (hCalleeMid r hr).1,
           (hCalleeEnd r hr).2.trans (hCalleeMid r hr).2⟩

/-- Backend compiler simulation contract carrying explicit `Aurora.Core.Judge.ExecModel` attribution. -/
structure BackendCompilerCert {SrcTerm : Type} {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (cc : CallingConv Sig) (compile : SrcTerm → Sig.Addr × Sig.Addr) where
  trust       : ExecModel := .compiledExtractor
  SourceTyped : Prop → SemTypeSpec Sig.Val → SemTypeSpec Sig.Val → WcetBudget → SrcTerm → Prop
  simulates   : ∀ Φ τ_in τ_out B (e : SrcTerm),
    SourceTyped Φ τ_in τ_out B e →
    InhabitsSemFn T cc (compile e).1 (compile e).2 Φ τ_in τ_out B

/-- **Fundamental Compiler Correctness Bridge (`fundamental_compiler_bridge`):**
Lifts any typed `AuroraCore` source program under a trust ceiling `maxTrust` directly into
`InhabitsSemFn`, composing seamlessly with hand-written assembly stubs and `SydTv` SIMD kernels. -/
theorem fundamental_compiler_bridge {SrcTerm : Type} {M : Machine} {Sig : MachineSig}
    {T : Table M Sig} {cc : CallingConv Sig} {compile : SrcTerm → Sig.Addr × Sig.Addr}
    (Bcert : BackendCompilerCert T cc compile) (maxTrust : ExecModel)
    (hTrust : Bcert.trust.le maxTrust = true)
    (Φ : Prop) (τ_in τ_out : SemTypeSpec Sig.Val) (B : WcetBudget) (e : SrcTerm)
    (hTyped : Bcert.SourceTyped Φ τ_in τ_out B e) :
    Bcert.trust.le maxTrust = true ∧
    InhabitsSemFn T cc (compile e).1 (compile e).2 Φ τ_in τ_out B :=
  ⟨hTrust, Bcert.simulates Φ τ_in τ_out B e hTyped⟩

/-- **`SydTv` Cut-Point Certificate Membership (`sydtv_cert_inhabits_semFn`).** -/
theorem sydtv_cert_inhabits_semFn {M : Machine} {Sig : MachineSig} {SpecState : Type}
    (T : Table M Sig) (cc : CallingConv Sig)
    (entryPc exitPc : Sig.Addr) (n : Nat) (stepCount : Nat → Nat)
    (bodyCut : M.State → Option (M.State × List (Aurora.Lift.IsaStepObs Sig.Addr)))
    (specStep : SpecState → SpecState)
    (Post : Nat → M.State → SpecState → Prop)
    (C : TableLoopCert M.State SpecState Sig.Addr
      (fun trips s => runTracedSteps T (stepCount trips) s) bodyCut specStep Post)
    (Φ : Prop) (τ_in τ_out : SemTypeSpec Sig.Val) (B : WcetBudget)
    (hSecFlow   : τ_in.secrecy.le τ_out.secrecy = true)
    (hStepBound : stepCount n ≤ B.maxSteps)
    (hMemBound  : totalObsAccesses
      (fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n) ≤ B.maxMemAccesses)
    (hCoinBound : totalObsCommits
      (fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n) ≤ B.maxCoins)
    (hSeed : ∀ s₁ s₂ Δ_in,
      Φ → (T.enc s₁).pc = entryPc → (T.enc s₂).pc = entryPc →
      τ_in.ViewRel Δ_in (T.enc s₁) (T.enc s₂) →
      ∃ m₁ m₂, C.LoopRel n 0 s₁ m₁ ∧ C.LoopRel n 0 s₂ m₂ ∧
        ∀ s₁' s₂' Δ_frame Δ_tot,
          SplitView Δ_tot Δ_in Δ_frame →
          (∀ r, r ∈ cc.calleeSaved → (T.enc s₁).regs r = (T.enc s₂).regs r) →
          Post n s₁' (iterSpec specStep n m₁) →
          Post n s₂' (iterSpec specStep n m₂) →
          (T.enc s₁').pc = exitPc ∧ (T.enc s₂').pc = exitPc ∧
          cc.frameRel Δ_frame (T.enc s₁) (T.enc s₁') ∧
          cc.frameRel Δ_frame (T.enc s₂) (T.enc s₂') ∧
          (∃ Δ_out Δ_tot', SplitView Δ_tot' Δ_out Δ_frame ∧
            τ_out.ViewRel Δ_out (T.enc s₁') (T.enc s₂')) ∧
          (∀ r, r ∈ cc.calleeSaved →
            (T.enc s₁').regs r = (T.enc s₁).regs r ∧
            (T.enc s₂').regs r = (T.enc s₂).regs r) ∧
          (∀ r, r ∈ cc.scratchZero →
            (T.enc s₁').regs r = Sig.zeroWord ∧
            (T.enc s₂').regs r = Sig.zeroWord)) :
    InhabitsSemFn T cc entryPc exitPc Φ τ_in τ_out B := by
  refine ⟨hSecFlow, ?_⟩
  intro s₁ s₂ Δ_in Δ_frame Δ_tot hΦ hSplit hPc₁ hPc₂ hRelIn hCallee
  obtain ⟨m₁, m₂, hL₁, hL₂, hClose⟩ := hSeed s₁ s₂ Δ_in hΦ hPc₁ hPc₂ hRelIn
  obtain ⟨sF₁, sF₂, tr, hRun₁, hRun₂, hClean, hPost₁, hPost₂⟩ :=
    table_three_way_ct_noninterference C n s₁ s₂ m₁ m₂ hL₁ hL₂
  have hTrEq : tr = fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n := by
    obtain ⟨_, hR₁, _, _⟩ := table_sydtv_refines_all_n C n s₁ m₁ hL₁
    rw [hRun₁] at hR₁
    injection hR₁ with hPair
    exact (Prod.mk.inj hPair).2
  obtain ⟨hEx₁, hEx₂, hFr₁, hFr₂, ⟨Δ_out, Δ_tot', hSplit', hRelOut⟩, hCalleeOut, hScratchOut⟩ :=
    hClose sF₁ sF₂ Δ_frame Δ_tot hSplit hCallee hPost₁ hPost₂
  refine ⟨stepCount n, sF₁, sF₂, tr, Δ_out, Δ_tot', hRun₁, hRun₂,
    hStepBound, ?_, ?_, hClean, hEx₁, hEx₂, hSplit', hFr₁, hFr₂, hRelOut, hCalleeOut, hScratchOut⟩
  · rw [hTrEq]; exact hMemBound
  · rw [hTrEq]; exact hCoinBound

/-! ### 2.1 Concrete `aul4` RV64-H Trap-Stub Semantic Membership (`InhabitsSemFn` On The Nose!) -/

/-- Calling convention for `aul4` RV64-H trap entry with concrete physical-memory frame preservation. -/
@[expose] def rv64hTrapCc : CallingConv rv64hSig where
  calleeSaved    := [.vsepc, .vstvec]
  scratchZero    := [.vBit]
  frameRel       := fun _ vPre vPost => vPost.mem.phys = vPre.mem.phys
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1

@[expose] def rv64hGuestTrapInSpec (guestPc handlerPc : Nat) (trapDigest : ByteArray) :
    SemTypeSpec rv64hSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell trapDigest) ∧
    1 ≤ v₁.meter ∧ 1 ≤ v₂.meter ∧
    v₁.regs .vBit = 1 ∧ v₂.regs .vBit = 1 ∧
    (v₁.regs .stvec).toNat = handlerPc ∧ (v₂.regs .stvec).toNat = handlerPc ∧
    v₁.pc = guestPc ∧ v₂.pc = guestPc
  closure_lock_sound := by
    rintro (h | h) <;> cases h

@[expose] def rv64hHostTrapOutSpec (guestPc : Nat)
    (badVaddr guestPaddr : UInt64) (isWrite : Bool) (trapDigest : ByteArray) :
    SemTypeSpec rv64hSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell trapDigest) ∧
    v₁.regs .priv = 1 ∧ v₂.regs .priv = 1 ∧
    v₁.regs .vBit = 0 ∧ v₂.regs .vBit = 0 ∧
    v₁.regs .sepc = UInt64.ofNat guestPc ∧ v₂.regs .sepc = UInt64.ofNat guestPc ∧
    v₁.regs .scause = guestFaultCause isWrite ∧ v₂.regs .scause = guestFaultCause isWrite ∧
    v₁.regs .stval = badVaddr ∧ v₂.regs .stval = badVaddr ∧
    v₁.regs .htval = u64Shr2 guestPaddr ∧ v₂.regs .htval = u64Shr2 guestPaddr
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **`aul4` RV64-H Trap-Stub Semantic Membership (`aul4_trap_stub_inhabits_semFn`):**
Concludes **`InhabitsSemFn`** directly on the nose for the code-pinned `rv64hCodeTable trapCode`,
certifying all 8 `VS → HS` CSR writes, `@Hid` noninterference, physical-memory frame preservation,
callee-saved `.vsepc`/`.vstvec`, and scratch `.vBit := 0` in 1 step! -/
theorem aul4_trap_stub_inhabits_semFn
    (guestPc handlerPc : Nat) (badVaddr guestPaddr : UInt64) (isWrite : Bool)
    (trapDigest : ByteArray) :
    let trapCode : Nat → Option Rv64hOp :=
      fun pc => if pc = guestPc then some (.guestPageFaultTrap badVaddr guestPaddr isWrite) else none
    InhabitsSemFn (rv64hCodeTable trapCode) rv64hTrapCc guestPc handlerPc
      True
      (rv64hGuestTrapInSpec guestPc handlerPc trapDigest)
      (rv64hHostTrapOutSpec guestPc badVaddr guestPaddr isWrite trapDigest)
      { maxSteps := 1, maxMemAccesses := 0, maxCoins := 0 } := by
  intro trapCode
  refine ⟨rfl, ?_⟩
  intro v₁ v₂ Δ_in Δ_frame Δ_tot _ hSplit hPc₁ hPc₂ hIn _
  rcases hIn with ⟨hΔ, hM₁, hM₂, hV₁, hV₂, hStv₁, hStv₂, _, _⟩
  dsimp only [rv64hCodeTable, id] at hPc₁ hPc₂ hM₁ hM₂ hV₁ hV₂ hStv₁ hStv₂
  have hFetch₁ : trapCode v₁.pc = some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := by
    rw [hPc₁]; simp only [trapCode, ↓reduceIte]
  have hFetch₂ : trapCode v₂.pc = some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := by
    rw [hPc₂]; simp only [trapCode, ↓reduceIte]
  have hM₁B : decide (1 ≤ v₁.meter) = true := decide_eq_true hM₁
  have hM₂B : decide (1 ≤ v₂.meter) = true := decide_eq_true hM₂
  have hV₁B : decide ((v₁.regs .vBit).toNat = 1) = true := by rw [hV₁]; rfl
  have hV₂B : decide ((v₂.regs .vBit).toNat = 1) = true := by rw [hV₂]; rfl
  let v₁' : rv64hSig.Val :=
    { pc    := (v₁.regs .stvec).toNat
      regs  := updateRegs rv64hSig v₁.regs
        [ (.sepc,     UInt64.ofNat v₁.pc),
          (.scause,   guestFaultCause isWrite),
          (.stval,    badVaddr),
          (.htval,    u64Shr2 guestPaddr),
          (.sstatus,  u64Or (v₁.regs .sstatus) 0x100),
          (.vsstatus, v₁.regs .sstatus),
          (.priv,     1),
          (.vBit,     0) ]
      mem   := v₁.mem
      meter := v₁.meter - 1 }
  let v₂' : rv64hSig.Val :=
    { pc    := (v₂.regs .stvec).toNat
      regs  := updateRegs rv64hSig v₂.regs
        [ (.sepc,     UInt64.ofNat v₂.pc),
          (.scause,   guestFaultCause isWrite),
          (.stval,    badVaddr),
          (.htval,    u64Shr2 guestPaddr),
          (.sstatus,  u64Or (v₂.regs .sstatus) 0x100),
          (.vsstatus, v₂.regs .sstatus),
          (.priv,     1),
          (.vBit,     0) ]
      mem   := v₂.mem
      meter := v₂.meter - 1 }
  let trapObs : Aurora.Lift.IsaStepObs Nat :=
    { pc := guestPc, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }
  have hStep₁ : (rv64hCodeMachine trapCode).step v₁ = .next v₁' := by
    change (rv64hRefStep { val := v₁, code := trapCode }).mapState Rv64hState.val = .next v₁'
    unfold rv64hRefStep
    dsimp only
    rw [hFetch₁, hM₁B, hV₁B]
    rfl
  have hStep₂ : (rv64hCodeMachine trapCode).step v₂ = .next v₂' := by
    change (rv64hRefStep { val := v₂, code := trapCode }).mapState Rv64hState.val = .next v₂'
    unfold rv64hRefStep
    dsimp only
    rw [hFetch₂, hM₂B, hV₂B]
    rfl
  have hEval₁ : evalStepRegion (rv64hSem (.guestPageFaultTrap badVaddr guestPaddr isWrite)) v₁ =
      (.next v₁', trapObs) := by
    unfold evalStepRegion rv64hSem evalStepRegionAux
    change (if decide ((v₁.regs .vBit).toNat = 1) = true then _ else _) = _
    rw [hV₁B]
    simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, hM₁B,
      evalTerm, predDoitSafe, termDoitSafe, rv64hSig, List.map, List.all,
      prependRev, List.reverse_nil, Bool.and_self, hPc₁, v₁', trapObs]
  have hEval₂ : evalStepRegion (rv64hSem (.guestPageFaultTrap badVaddr guestPaddr isWrite)) v₂ =
      (.next v₂', trapObs) := by
    unfold evalStepRegion rv64hSem evalStepRegionAux
    change (if decide ((v₂.regs .vBit).toNat = 1) = true then _ else _) = _
    rw [hV₂B]
    simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, hM₂B,
      evalTerm, predDoitSafe, termDoitSafe, rv64hSig, List.map, List.all,
      prependRev, List.reverse_nil, Bool.and_self, hPc₂, v₂', trapObs]
  refine ⟨1, v₁', v₂', [trapObs], Δ_in, Δ_tot,
    ?_, ?_, Nat.le_refl 1, Nat.le_refl 0, Nat.le_refl 0, rfl,
    hStv₁, hStv₂, hSplit, rfl, rfl, ?_, ?_, ?_⟩
  · unfold runTracedSteps
    have hF₁ : (rv64hCodeMachine trapCode).fetch v₁ =
        some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := hFetch₁
    rw [hF₁, hStep₁]
    dsimp only [rv64hCodeTable, id]
    rw [hEval₁]
    rfl
  · unfold runTracedSteps
    have hF₂ : (rv64hCodeMachine trapCode).fetch v₂ =
        some (.guestPageFaultTrap badVaddr guestPaddr isWrite) := hFetch₂
    rw [hF₂, hStep₂]
    dsimp only [rv64hCodeTable, id]
    rw [hEval₂]
    rfl
  · refine ⟨hΔ, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change UInt64.ofNat v₁.pc = UInt64.ofNat guestPc; rw [hPc₁]
    · change UInt64.ofNat v₂.pc = UInt64.ofNat guestPc; rw [hPc₂]
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
    | inr hTail =>
      cases List.mem_cons.mp hTail with
      | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
      | inr hNil => cases hNil
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
    | inr hNil => cases hNil

/-! ### 2.2 Concrete `BackendCompilerCert` Over `Aurora.Core.Syntax.Term` (`coreTermBackendCert`) -/

/-- Straight-line ALU instruction in the compiled `Aurora.Core.Syntax.Term` source fragment. -/
inductive CoreAluInstr where
  | addReg  (rd rs1 rs2 : Rv64hReg)
  | xorReg  (rd rs1 rs2 : Rv64hReg)
  | slliReg (rd rs1 : Rv64hReg) (shamt : Nat)
  deriving DecidableEq, Repr

/-- Lower a `CoreAluInstr` directly to its `Rv64hOp` machine instruction. -/
@[expose] def CoreAluInstr.toRv64hOp : CoreAluInstr → Rv64hOp
  | .addReg rd rs1 rs2  => .aluAdd rd rs1 rs2
  | .xorReg rd rs1 rs2  => .aluXor rd rs1 rs2
  | .slliReg rd rs1 sh  => .slli rd rs1 sh

/-- Lower a `CoreAluInstr` at PC `pc` directly into a verified `Aurora.Core.Syntax.Term`. -/
@[expose] def CoreAluInstr.toCoreTerm (pc : Nat) (ins : CoreAluInstr) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  compileStepToCoreTerm (BitVec.ofNat 64 pc) (fun _ => 0#64)
    (fun _ => BitVec.ofNat 64 (pc + 4)) (rv64hSem ins.toRv64hOp)

/-- Pure register-bank semantics of one `CoreAluInstr`. -/
@[expose] def CoreAluInstr.evalRegs (regs : Rv64hReg → UInt64) : CoreAluInstr → (Rv64hReg → UInt64)
  | .addReg rd rs1 rs2 =>
    updateRegs rv64hSig regs [(rd, regs rs1 + regs rs2)]
  | .xorReg rd rs1 rs2 =>
    updateRegs rv64hSig regs [(rd, u64Xor (regs rs1) (regs rs2))]
  | .slliReg rd rs1 sh =>
    updateRegs rv64hSig regs [(rd, u64Shl (regs rs1) sh)]

/-- Execute a straight-line list of `CoreAluInstr`s over a register bank. -/
@[expose] def evalCoreAluList (regs : Rv64hReg → UInt64) : List CoreAluInstr → (Rv64hReg → UInt64)
  | [] => regs
  | ins :: rest => evalCoreAluList (ins.evalRegs regs) rest

/-- Straight-line source program bundling its `entryPc`, instruction list, and lowered
`Aurora.Core.Syntax.Term`s (each produced by `compileStepToCoreTerm`). -/
structure CoreSourceProg where
  entryPc   : Nat
  instrs    : List CoreAluInstr
  coreTerms : List (Term stdAlgSig [] [] 0 0 .unit .pub)

/-- Construct a `CoreSourceProg` from `(entryPc, instrs)`, emitting its `Aurora.Core.Syntax.Term`s. -/
@[expose] def mkCoreSourceProgAux (pc : Nat) :
    List CoreAluInstr → List (Term stdAlgSig [] [] 0 0 .unit .pub)
  | [] => []
  | ins :: rest => ins.toCoreTerm pc :: mkCoreSourceProgAux (pc + 4) rest

@[expose] def mkCoreSourceProg (entryPc : Nat) (instrs : List CoreAluInstr) : CoreSourceProg where
  entryPc   := entryPc
  instrs    := instrs
  coreTerms := mkCoreSourceProgAux entryPc instrs

/-- Assemble a `CoreSourceProg` into a static RV64-H code image starting at `entryPc`. -/
@[expose] def assembleCoreAluCode (basePc : Nat) : List CoreAluInstr → Nat → Option Rv64hOp
  | [], _ => none
  | ins :: rest, pc =>
    if pc = basePc then some ins.toRv64hOp else assembleCoreAluCode (basePc + 4) rest pc

/-- Check that `codeImg` holds `instrs` sequentially starting at `pc`. -/
@[expose] def CodeMatchesAluList (codeImg : Nat → Option Rv64hOp) :
    Nat → List CoreAluInstr → Prop
  | _, [] => True
  | pc, ins :: rest =>
    pc + 4 < 2 ^ 64 ∧
    codeImg pc = some ins.toRv64hOp ∧
    CodeMatchesAluList codeImg (pc + 4) rest

private theorem runTracedSteps_coreAlu_exec (codeImg : Nat → Option Rv64hOp) :
    (instrs : List CoreAluInstr) →
    (pc : Nat) →
    CodeMatchesAluList codeImg pc instrs →
    (v : rv64hSig.Val) →
    v.pc = pc →
    instrs.length ≤ v.meter →
    ∃ tr : List (Aurora.Lift.IsaStepObs Nat),
      runTracedSteps (rv64hCodeTable codeImg) instrs.length v =
        some ({ pc := pc + 4 * instrs.length
                regs := evalCoreAluList v.regs instrs
                mem := v.mem
                meter := v.meter - instrs.length }, tr) ∧
      tr = (List.range instrs.length).map (fun i =>
        { pc := pc + 4 * i, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }) ∧
      totalObsAccesses tr = 0 ∧
      totalObsCommits tr = 0 ∧
      AllObsClean tr = true
  | [], pc, _, v, hPc, _ => by
    refine ⟨[], ?_, rfl, rfl, rfl, rfl⟩
    cases v with
    | mk vpc vregs vmem vmeter =>
      dsimp only at hPc
      subst hPc
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
        evalCoreAluList, runTracedSteps]
  | ins :: rest, pc, hMatch, v, hPc, hMeter => by
    obtain ⟨hPcLt, hCodeAt, hRestMatch⟩ := hMatch
    have hM1 : decide (1 ≤ v.meter) = true := decide_eq_true (by simp only [List.length_cons] at hMeter; omega)
    have hNextPcNat : (UInt64.ofNat pc + 4).toNat = pc + 4 := by
      have hPcLt64 : pc < 2 ^ 64 := by omega
      change (BitVec.ofNat 64 pc + BitVec.ofNat 64 4).toNat = pc + 4
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPcLt64]
      have h4 : (4 : Nat) % 2 ^ 64 = 4 := by decide
      rw [h4, Nat.mod_eq_of_lt hPcLt]
    let v1 : rv64hSig.Val :=
      { pc := pc + 4, regs := ins.evalRegs v.regs, mem := v.mem, meter := v.meter - 1 }
    let obs0 : Aurora.Lift.IsaStepObs Nat :=
      { pc := pc, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 }
    have hStep1 : (rv64hCodeMachine codeImg).step v = .next v1 ∧
        (evalStepRegion (rv64hSem ins.toRv64hOp) v).2 = obs0 := by
      cases ins with
      | addReg rd rs1 rs2 =>
        dsimp only [CoreAluInstr.toRv64hOp] at hCodeAt ⊢
        constructor
        · change (rv64hRefStep { val := v, code := codeImg }).mapState Rv64hState.val = .next v1
          unfold rv64hRefStep; dsimp only; rw [hPc, hCodeAt, hM1]
          simp only [↓reduceIte, IsaStepOutcome.mapState, hNextPcNat, v1, CoreAluInstr.evalRegs]
        · unfold evalStepRegion rv64hSem evalStepRegionAux
          dsimp only [evalCommitStores, Nat.zero_add, Nat.add_zero]
          rw [hM1, hPc]
          rfl
      | xorReg rd rs1 rs2 =>
        dsimp only [CoreAluInstr.toRv64hOp] at hCodeAt ⊢
        constructor
        · change (rv64hRefStep { val := v, code := codeImg }).mapState Rv64hState.val = .next v1
          unfold rv64hRefStep; dsimp only; rw [hPc, hCodeAt, hM1]
          simp only [↓reduceIte, IsaStepOutcome.mapState, hNextPcNat, v1, CoreAluInstr.evalRegs]
        · unfold evalStepRegion rv64hSem evalStepRegionAux
          dsimp only [evalCommitStores, Nat.zero_add, Nat.add_zero]
          rw [hM1, hPc]
          rfl
      | slliReg rd rs1 sh =>
        dsimp only [CoreAluInstr.toRv64hOp] at hCodeAt ⊢
        constructor
        · change (rv64hRefStep { val := v, code := codeImg }).mapState Rv64hState.val = .next v1
          unfold rv64hRefStep; dsimp only; rw [hPc, hCodeAt, hM1]
          simp only [↓reduceIte, IsaStepOutcome.mapState, hNextPcNat, v1, CoreAluInstr.evalRegs]
        · unfold evalStepRegion rv64hSem evalStepRegionAux
          dsimp only [evalCommitStores, Nat.zero_add, Nat.add_zero]
          rw [hM1, hPc]
          rfl
    have hMeter1 : rest.length ≤ v1.meter := by
      simp only [List.length_cons] at hMeter; dsimp only [v1]; omega
    obtain ⟨trRest, hRunRest, hTrRest, hAccRest, hComRest, hCleanRest⟩ :=
      runTracedSteps_coreAlu_exec codeImg rest (pc + 4) hRestMatch v1 rfl hMeter1
    have hPcFinal : pc + 4 + 4 * rest.length = pc + 4 * (rest.length + 1) := by omega
    have hMeterFinal : v.meter - 1 - rest.length = v.meter - (rest.length + 1) := by omega
    refine ⟨obs0 :: trRest, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      unfold runTracedSteps
      have hFetch : (rv64hCodeMachine codeImg).fetch v = some ins.toRv64hOp := by
        change codeImg v.pc = some ins.toRv64hOp
        rw [hPc, hCodeAt]
      rw [hFetch, hStep1.1]
      dsimp only
      rw [hRunRest]
      dsimp only [rv64hCodeTable, id]
      rw [hStep1.2]
      simp only [v1, hPcFinal, hMeterFinal, evalCoreAluList]
    · rw [hTrRest, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      have hAddr : pc + 4 + 4 * i = pc + 4 * (i + 1) := by omega
      rw [hAddr]
    · simp only [totalObsAccesses, obs0, List.length_nil, Nat.zero_add, hAccRest]
    · simp only [totalObsCommits, obs0, Nat.zero_add, hComRest]
    · simp only [AllObsClean, List.all_cons, IsaStepObs.isClean, obs0, Bool.true_and]
      exact hCleanRest

/-- Concrete `BackendCompilerCert` (`coreTermBackendCert`) compiling straight-line
`Aurora.Core.Syntax.Term` programs (`CoreSourceProg`) onto `rv64hCodeTable codeImg` at
`ExecModel.leanKernel` trust! -/
@[expose] def coreTermBackendCert (codeImg : Nat → Option Rv64hOp) (cc : CallingConv rv64hSig)
    (hFrameMem : ∀ Δ v₁ v₂, v₁.mem = v₂.mem → cc.frameRel Δ v₁ v₂) :
    BackendCompilerCert (SrcTerm := CoreSourceProg)
      (rv64hCodeTable codeImg) cc
      (fun p => (p.entryPc, p.entryPc + 4 * p.instrs.length)) where
  trust := .leanKernel
  SourceTyped := fun Φ τ_in τ_out B p =>
    τ_in.secrecy.le τ_out.secrecy = true ∧
    p.instrs.length ≤ B.maxSteps ∧
    CodeMatchesAluList codeImg p.entryPc p.instrs ∧
    ∀ v₁ v₂ Δ_in,
      Φ → v₁.pc = p.entryPc → v₂.pc = p.entryPc →
      τ_in.ViewRel Δ_in v₁ v₂ →
      p.instrs.length ≤ v₁.meter ∧ p.instrs.length ≤ v₂.meter ∧
      τ_out.ViewRel Δ_in
        { pc := p.entryPc + 4 * p.instrs.length
          regs := evalCoreAluList v₁.regs p.instrs
          mem := v₁.mem
          meter := v₁.meter - p.instrs.length }
        { pc := p.entryPc + 4 * p.instrs.length
          regs := evalCoreAluList v₂.regs p.instrs
          mem := v₂.mem
          meter := v₂.meter - p.instrs.length } ∧
      (∀ r, r ∈ cc.calleeSaved →
        evalCoreAluList v₁.regs p.instrs r = v₁.regs r ∧
        evalCoreAluList v₂.regs p.instrs r = v₂.regs r) ∧
      (∀ r, r ∈ cc.scratchZero →
        evalCoreAluList v₁.regs p.instrs r = 0 ∧
        evalCoreAluList v₂.regs p.instrs r = 0)
  simulates := by
    intro Φ τ_in τ_out B p hTyped
    obtain ⟨hSecFlow, hStepBound, hCodeMatch, hSemSpec⟩ := hTyped
    refine ⟨hSecFlow, ?_⟩
    intro v₁ v₂ Δ_in Δ_frame Δ_tot hΦ hSplit hPc₁ hPc₂ hRelIn _
    obtain ⟨hM₁, hM₂, hRelOut, hCalleeOut, hScratchOut⟩ :=
      hSemSpec v₁ v₂ Δ_in hΦ hPc₁ hPc₂ hRelIn
    obtain ⟨tr₁, hRun₁, hTr₁, hAcc₁, hCom₁, hClean₁⟩ :=
      runTracedSteps_coreAlu_exec codeImg p.instrs p.entryPc hCodeMatch v₁ hPc₁ hM₁
    obtain ⟨tr₂, hRun₂, hTr₂, _, _, _⟩ :=
      runTracedSteps_coreAlu_exec codeImg p.instrs p.entryPc hCodeMatch v₂ hPc₂ hM₂
    have hTrEq : tr₁ = tr₂ := hTr₁.trans hTr₂.symm
    rw [← hTrEq] at hRun₂
    refine ⟨p.instrs.length, _, _, tr₁, Δ_in, Δ_tot, hRun₁, hRun₂, hStepBound,
      by rw [hAcc₁]; exact Nat.zero_le _,
      by rw [hCom₁]; exact Nat.zero_le _,
      hClean₁, rfl, rfl, hSplit,
      hFrameMem Δ_frame v₁ _ rfl, hFrameMem Δ_frame v₂ _ rfl,
      hRelOut, hCalleeOut, hScratchOut⟩

/-! ## 3. `AuroraDimSum` Constructive Choice Trees (`BiCTree`), Horizontal Cut, & `RobustDimSum` -/

/-- Constructive Mode-`K` Bipolar Choice Tree (`0 Classical.choice`, `0 Axiom K`, explicit
`.outOfFuel` constructor so `linkBiCTree 0` NEVER silently drops the server). -/
inductive BiCTree (Ev Ans Wit R : Type) where
  | ret       (v : R)
  | outOfFuel
  | tau       (next : BiCTree Ev Ans Wit R)
  | visOut    (ev : Ev) (k : Ans → BiCTree Ev Ans Wit R)
  | visIn     (ansOf : Ev → Ans) (contOf : Ev → BiCTree Ev Ans Wit R)
  | brDem     (arity : Nat) (k : Fin (arity + 1) → BiCTree Ev Ans Wit R)
  | brAng     (k : Wit → BiCTree Ev Ans Wit R)
  | coinAlloc (sides : Nat) (k : Fin (sides + 1) → BiCTree Ev Ans Wit R)

/-- Deterministic VOPR seeded fault-and-coin runner for closed `BiCTree` processes. -/
@[expose] def execVoprBiCTree {Ev Ans Wit R : Type}
    (envOracle : Ev → Ans) (defaultWit : Wit) :
    List Nat → BiCTree Ev Ans Wit R → Option R
  | _, .ret v => some v
  | _, .outOfFuel => none
  | [], .tau next => execVoprBiCTree envOracle defaultWit [] next
  | _ :: rest, .tau next => execVoprBiCTree envOracle defaultWit rest next
  | tape, .visOut ev k => execVoprBiCTree envOracle defaultWit tape (k (envOracle ev))
  | _, .visIn _ _ => none
  | [], .brDem _ k => execVoprBiCTree envOracle defaultWit [] (k ⟨0, Nat.zero_lt_succ _⟩)
  | seed :: rest, .brDem arity k =>
    let idx : Fin (arity + 1) := ⟨seed % (arity + 1), Nat.mod_lt seed (Nat.zero_lt_succ arity)⟩
    execVoprBiCTree envOracle defaultWit rest (k idx)
  | tape, .brAng k => execVoprBiCTree envOracle defaultWit tape (k defaultWit)
  | [], .coinAlloc _ k => execVoprBiCTree envOracle defaultWit [] (k ⟨0, Nat.zero_lt_succ _⟩)
  | seed :: rest, .coinAlloc sides k =>
    let idx : Fin (sides + 1) := ⟨seed % (sides + 1), Nat.mod_lt seed (Nat.zero_lt_succ sides)⟩
    execVoprBiCTree envOracle defaultWit rest (k idx)

/-- Constructive demonic/angelic `BiCTree` refinement (`impl ≼_bict spec`). -/
inductive RefinesBiCTree {Ev Ans Wit R : Type} :
    BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R → Prop where
  | ret (v : R) :
      RefinesBiCTree (.ret v) (.ret v)
  | outOfFuel :
      RefinesBiCTree .outOfFuel .outOfFuel
  | tau {t₁ t₂ : BiCTree Ev Ans Wit R} :
      RefinesBiCTree t₁ t₂ →
      RefinesBiCTree (.tau t₁) (.tau t₂)
  | visOut (ev : Ev) {k₁ k₂ : Ans → BiCTree Ev Ans Wit R} :
      (∀ a : Ans, RefinesBiCTree (k₁ a) (k₂ a)) →
      RefinesBiCTree (.visOut ev k₁) (.visOut ev k₂)
  | visIn {a₁ a₂ : Ev → Ans} {k₁ k₂ : Ev → BiCTree Ev Ans Wit R} :
      (∀ ev : Ev, a₁ ev = a₂ ev) →
      (∀ ev : Ev, RefinesBiCTree (k₁ ev) (k₂ ev)) →
      RefinesBiCTree (.visIn a₁ k₁) (.visIn a₂ k₂)
  | brDem {n₁ n₂ : Nat} {k₁ : Fin (n₁ + 1) → BiCTree Ev Ans Wit R}
      {k₂ : Fin (n₂ + 1) → BiCTree Ev Ans Wit R}
      (choiceMap : Fin (n₁ + 1) → Fin (n₂ + 1)) :
      (∀ i : Fin (n₁ + 1), RefinesBiCTree (k₁ i) (k₂ (choiceMap i))) →
      RefinesBiCTree (.brDem n₁ k₁) (.brDem n₂ k₂)
  | brAng {k₁ k₂ : Wit → BiCTree Ev Ans Wit R}
      (witMap : Wit → Wit) :
      (∀ w₂ : Wit, RefinesBiCTree (k₁ (witMap w₂)) (k₂ w₂)) →
      RefinesBiCTree (.brAng k₁) (.brAng k₂)
  | coinAlloc (s : Nat) {k₁ k₂ : Fin (s + 1) → BiCTree Ev Ans Wit R} :
      (∀ c : Fin (s + 1), RefinesBiCTree (k₁ c) (k₂ c)) →
      RefinesBiCTree (.coinAlloc s k₁) (.coinAlloc s k₂)

theorem refinesBiCTree_refl {Ev Ans Wit R : Type} :
    (t : BiCTree Ev Ans Wit R) → RefinesBiCTree t t
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (refinesBiCTree_refl next)
  | .visOut ev k => .visOut ev (fun a => refinesBiCTree_refl (k a))
  | .visIn _ k => .visIn (fun _ => rfl) (fun ev => refinesBiCTree_refl (k ev))
  | .brDem _ k => .brDem id (fun i => refinesBiCTree_refl (k i))
  | .brAng k => .brAng id (fun w => refinesBiCTree_refl (k w))
  | .coinAlloc s k => .coinAlloc s (fun c => refinesBiCTree_refl (k c))

theorem refinesBiCTree_trans {Ev Ans Wit R : Type}
    {t₁ t₂ t₃ : BiCTree Ev Ans Wit R}
    (h₁₂ : RefinesBiCTree t₁ t₂) :
    RefinesBiCTree t₂ t₃ → RefinesBiCTree t₁ t₃ := by
  induction h₁₂ generalizing t₃ with
  | ret _ =>
    intro h₂₃; exact h₂₃
  | outOfFuel =>
    intro h₂₃; exact h₂₃
  | tau _ ih =>
    intro h₂₃
    cases h₂₃ with
    | tau hNext => exact .tau (ih hNext)
  | visOut ev _ ih =>
    intro h₂₃
    cases h₂₃ with
    | visOut _ hNext => exact .visOut ev (fun a => ih a (hNext a))
  | visIn hAns₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | visIn hAns₂₃ hCont₂₃ =>
      exact .visIn (fun ev => (hAns₁₂ ev).trans (hAns₂₃ ev)) (fun ev => ih ev (hCont₂₃ ev))
  | brDem cMap₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | brDem cMap₂₃ hNext₂₃ =>
      exact .brDem (fun i => cMap₂₃ (cMap₁₂ i)) (fun i => ih i (hNext₂₃ (cMap₁₂ i)))
  | brAng wMap₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | brAng wMap₂₃ hNext₂₃ =>
      exact .brAng (fun w₃ => wMap₁₂ (wMap₂₃ w₃)) (fun w₃ => ih (wMap₂₃ w₃) (hNext₂₃ w₃))
  | coinAlloc s _ ih =>
    intro h₂₃
    cases h₂₃ with
    | coinAlloc _ hNext => exact .coinAlloc s (fun c => ih c (hNext c))

/-- Polarized `System D` horizontal cut `<client | Ev/Ans | server>`.
Fuel exhaustion (`fuel = 0`) explicitly emits `.outOfFuel` and NEVER drops `server` to expose `client`. -/
@[expose] def linkBiCTree {Ev Ans Wit R : Type} :
    Nat → BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit Unit → BiCTree Ev Ans Wit R
  | 0, _, _ => .outOfFuel
  | fuel + 1, client, server =>
    match client with
    | .ret v => .ret v
    | .outOfFuel => .outOfFuel
    | .tau cNext => .tau (linkBiCTree fuel cNext server)
    | .brDem n k => .brDem n (fun i => linkBiCTree fuel (k i) server)
    | .brAng k => .brAng (fun w => linkBiCTree fuel (k w) server)
    | .coinAlloc s k => .coinAlloc s (fun c => linkBiCTree fuel (k c) server)
    | .visIn a k => .visIn a (fun ev => linkBiCTree fuel (k ev) server)
    | .visOut ev k =>
      match server with
      | .visIn srvAns srvCont =>
        .tau (linkBiCTree fuel (k (srvAns ev)) (srvCont ev))
      | .ret _ | .outOfFuel | .tau _ | .visOut _ _ | .brDem _ _ | .brAng _ | .coinAlloc _ _ =>
        .visOut ev (fun a => linkBiCTree fuel (k a) server)

/-- **Fuel-0 Non-Drop Guarantee (`linkBiCTree_zero_fuel_exhausts`):**
At `fuel = 0`, `linkBiCTree` transitions explicitly to `.outOfFuel` (and VOPR returns `none`),
never silently exposing raw `client` with `server` dropped. -/
theorem linkBiCTree_zero_fuel_exhausts {Ev Ans Wit R : Type}
    (client : BiCTree Ev Ans Wit R) (server : BiCTree Ev Ans Wit Unit)
    (envOracle : Ev → Ans) (defaultWit : Wit) (tape : List Nat) :
    linkBiCTree 0 client server = .outOfFuel ∧
    execVoprBiCTree envOracle defaultWit tape (linkBiCTree 0 client server) = none :=
  ⟨rfl, rfl⟩

/-- **Polarized Horizontal Cut Congruence (`linkBiCTree_congr`).** -/
theorem linkBiCTree_congr {Ev Ans Wit R : Type} :
    (fuel : Nat) →
    {c₁ c₂ : BiCTree Ev Ans Wit R} →
    {s₁ s₂ : BiCTree Ev Ans Wit Unit} →
    RefinesBiCTree c₁ c₂ →
    RefinesBiCTree s₁ s₂ →
    RefinesBiCTree (linkBiCTree fuel c₁ s₁) (linkBiCTree fuel c₂ s₂)
  | 0, _, _, _, _, _, _ => .outOfFuel
  | fuel + 1, _, _, _, _, hC, hS => by
    cases hC with
    | ret v => exact .ret v
    | outOfFuel => exact .outOfFuel
    | tau hNext =>
      exact .tau (linkBiCTree_congr fuel hNext hS)
    | brDem cMap hBranches =>
      exact .brDem cMap (fun i => linkBiCTree_congr fuel (hBranches i) hS)
    | brAng wMap hBranches =>
      exact .brAng wMap (fun w₂ => linkBiCTree_congr fuel (hBranches w₂) hS)
    | coinAlloc n hCoins =>
      exact .coinAlloc n (fun c => linkBiCTree_congr fuel (hCoins c) hS)
    | visIn hAns hCont =>
      exact .visIn hAns (fun ev => linkBiCTree_congr fuel (hCont ev) hS)
    | visOut ev hCont =>
      cases hS with
      | visIn hSrvAns hSrvCont =>
        dsimp only [linkBiCTree]
        rw [hSrvAns ev]
        exact .tau (linkBiCTree_congr fuel (hCont _) (hSrvCont ev))
      | ret v =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.ret v))
      | outOfFuel =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) .outOfFuel)
      | tau hSrvNext =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.tau hSrvNext))
      | visOut srvEv hSrvCont =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.visOut srvEv hSrvCont))
      | brDem srvMap hSrvBranches =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.brDem srvMap hSrvBranches))
      | brAng srvWMap hSrvBranches =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.brAng srvWMap hSrvBranches))
      | coinAlloc srvN hSrvCoins =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.coinAlloc srvN hSrvCoins))

/-- Predicate asserting every outgoing `visOut` event emitted anywhere in `t` satisfies `allowEv`. -/
inductive OnlyAllowedOutEvents {Ev Ans Wit R : Type} (allowEv : Ev → Bool) :
    BiCTree Ev Ans Wit R → Prop where
  | ret (v : R) : OnlyAllowedOutEvents allowEv (.ret v)
  | outOfFuel : OnlyAllowedOutEvents allowEv .outOfFuel
  | tau {next} : OnlyAllowedOutEvents allowEv next → OnlyAllowedOutEvents allowEv (.tau next)
  | visOut {ev k} :
      allowEv ev = true →
      (∀ a, OnlyAllowedOutEvents allowEv (k a)) →
      OnlyAllowedOutEvents allowEv (.visOut ev k)
  | visIn (_a : Ev → Ans) {k} :
      (∀ ev, OnlyAllowedOutEvents allowEv (k ev)) →
      OnlyAllowedOutEvents allowEv (.visIn _a k)
  | brDem {n k} :
      (∀ i, OnlyAllowedOutEvents allowEv (k i)) →
      OnlyAllowedOutEvents allowEv (.brDem n k)
  | brAng {k} :
      (∀ w, OnlyAllowedOutEvents allowEv (k w)) →
      OnlyAllowedOutEvents allowEv (.brAng k)
  | coinAlloc {s k} :
      (∀ c, OnlyAllowedOutEvents allowEv (k c)) →
      OnlyAllowedOutEvents allowEv (.coinAlloc s k)

/-- Hardware Stage-2 / `CapNode` / `TCU` confinement wrapper. -/
@[expose] def confineMembrane {Ev Ans Wit R : Type}
    (allowEv : Ev → Bool) (trapAns : Ans) :
    BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (confineMembrane allowEv trapAns next)
  | .visOut ev k =>
    if allowEv ev then
      .visOut ev (fun a => confineMembrane allowEv trapAns (k a))
    else
      .tau (confineMembrane allowEv trapAns (k trapAns))
  | .visIn a k => .visIn a (fun ev => confineMembrane allowEv trapAns (k ev))
  | .brDem n k => .brDem n (fun i => confineMembrane allowEv trapAns (k i))
  | .brAng k => .brAng (fun w => confineMembrane allowEv trapAns (k w))
  | .coinAlloc s k => .coinAlloc s (fun c => confineMembrane allowEv trapAns (k c))

/-- **`RobustDimSum` Compartment Back-Translation (`robust_confine_backtranslate`).** -/
theorem robust_confine_backtranslate {Ev Ans Wit R : Type}
    (allowEv : Ev → Bool) (trapAns : Ans) :
    (untrusted : BiCTree Ev Ans Wit R) →
    OnlyAllowedOutEvents allowEv (confineMembrane allowEv trapAns untrusted)
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (robust_confine_backtranslate allowEv trapAns next)
  | .visOut ev k => by
    unfold confineMembrane
    cases hAllow : allowEv ev with
    | true =>
      simp only [↓reduceIte]
      exact .visOut hAllow (fun a => robust_confine_backtranslate allowEv trapAns (k a))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .tau (robust_confine_backtranslate allowEv trapAns (k trapAns))
  | .visIn _a k => .visIn _a (fun ev => robust_confine_backtranslate allowEv trapAns (k ev))
  | .brDem _ k => .brDem (fun i => robust_confine_backtranslate allowEv trapAns (k i))
  | .brAng k => .brAng (fun w => robust_confine_backtranslate allowEv trapAns (k w))
  | .coinAlloc _ k => .coinAlloc (fun c => robust_confine_backtranslate allowEv trapAns (k c))

/-! ## 4. Structural `TreeWithinBudget` & Constructive Polytime + TRNG `KnoxIPR` -/

/-- Structural worst-case cost predicate bounding steps (`maxSteps`), wire/memory interactions
(`maxMemAccesses`), and TRNG `coinAlloc` draws (`maxCoins`) along **every** branch of `t`. -/
inductive TreeWithinBudget {Ev Ans Wit R : Type} :
    BiCTree Ev Ans Wit R → WcetBudget → Prop where
  | ret (v : R) (b : WcetBudget) :
      TreeWithinBudget (.ret v) b
  | outOfFuel (b : WcetBudget) :
      TreeWithinBudget .outOfFuel b
  | tau {next : BiCTree Ev Ans Wit R} {s m c : Nat} :
      TreeWithinBudget next ⟨s, m, c⟩ →
      TreeWithinBudget (.tau next) ⟨s + 1, m, c⟩
  | visOut {ev : Ev} {k : Ans → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ a, TreeWithinBudget (k a) ⟨s, m, c⟩) →
      TreeWithinBudget (.visOut ev k) ⟨s + 1, m + 1, c⟩
  | visIn {a : Ev → Ans} {k : Ev → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ ev, TreeWithinBudget (k ev) ⟨s, m, c⟩) →
      TreeWithinBudget (.visIn a k) ⟨s + 1, m + 1, c⟩
  | brDem {n : Nat} {k : Fin (n + 1) → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ i, TreeWithinBudget (k i) ⟨s, m, c⟩) →
      TreeWithinBudget (.brDem n k) ⟨s + 1, m, c⟩
  | brAng {k : Wit → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ w, TreeWithinBudget (k w) ⟨s, m, c⟩) →
      TreeWithinBudget (.brAng k) ⟨s + 1, m, c⟩
  | coinAlloc {sides : Nat} {k : Fin (sides + 1) → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ r, TreeWithinBudget (k r) ⟨s, m, c⟩) →
      TreeWithinBudget (.coinAlloc sides k) ⟨s + 1, m, c + 1⟩
  | weaken {t : BiCTree Ev Ans Wit R} {b₁ b₂ : WcetBudget} :
      WcetBudget.le b₁ b₂ →
      TreeWithinBudget t b₁ →
      TreeWithinBudget t b₂

/-- Certified polynomial-WCET wire emulator (`L_SkewRig` + `coinAlloc` TRNG support):
`withinBudget` binds the actual `BiCTree` structure to `wcet`, preventing unbounded trees from
posing as polynomial emulators. -/
structure PolyEmulator (Ev Ans Wit R : Type) (polyBound : WcetBudget) where
  tree         : BiCTree Ev Ans Wit R
  wcet         : WcetBudget
  withinBudget : TreeWithinBudget tree wcet
  withinPoly   : WcetBudget.le wcet polyBound

/-- Constructive Information-Preserving Refinement (`KnoxIPR`). -/
structure KnoxIPR {Ev Ans Wit R : Type}
    (fuel : Nat) (rtlTree : BiCTree Ev Ans Wit R)
    (idealSpecTree : BiCTree Ev Ans Wit Unit) (polyBound : WcetBudget) where
  emulator : PolyEmulator Ev Ans Wit R polyBound
  ipr_sim  : RefinesBiCTree rtlTree (linkBiCTree fuel emulator.tree idealSpecTree)

/-- **`KnoxIPR` Wire-Indistinguishability & Budget Composition (`knoxIpr_preserves_wire_indistinguishability`):**
Composes driver and emulator WCET budgets, witnesses that `K.emulator.tree` structurally fits
within `polyBound` (steps, wire accesses, and TRNG coins), and preserves wire indistinguishability. -/
theorem knoxIpr_preserves_wire_indistinguishability {Ev Ans Wit R : Type}
    (fuel : Nat) (rtlTree : BiCTree Ev Ans Wit R)
    (idealSpecTree : BiCTree Ev Ans Wit Unit)
    (driverActual driverBound polyBound : WcetBudget)
    (hDrvLe : WcetBudget.le driverActual driverBound)
    (K : KnoxIPR fuel rtlTree idealSpecTree polyBound) :
    WcetBudget.le (WcetBudget.add driverActual K.emulator.wcet)
      (WcetBudget.add driverBound polyBound) ∧
    TreeWithinBudget K.emulator.tree polyBound ∧
    RefinesBiCTree rtlTree (linkBiCTree fuel K.emulator.tree idealSpecTree) :=
  ⟨WcetBudget.add_mono hDrvLe K.emulator.withinPoly,
   .weaken K.emulator.withinPoly K.emulator.withinBudget,
   K.ipr_sim⟩

/-- **General Polynomial-Bound Enforcement (`emulator_exceeding_bound_rejected`):**
Any candidate emulator whose step count exceeds `polyBound.maxSteps` is statically rejected by
`WcetBudget.leB` and cannot satisfy `PolyEmulator.withinPoly`. -/
theorem emulator_exceeding_bound_rejected (actual polyBound : WcetBudget)
    (hExceeds : polyBound.maxSteps < actual.maxSteps) :
    WcetBudget.leB actual polyBound = false ∧ ¬ WcetBudget.le actual polyBound := by
  have hNotLe : ¬ (actual.maxSteps ≤ polyBound.maxSteps) := Nat.not_le_of_gt hExceeds
  refine ⟨?_, fun h => hNotLe h.1⟩
  unfold WcetBudget.leB
  rw [decide_eq_false hNotLe, Bool.false_and, Bool.false_and]

/-- Construct a `BiCTree` executing `k` internal `.tau` steps before returning `r`. -/
@[expose] def tauChain {Ev Ans Wit R : Type} (r : R) : Nat → BiCTree Ev Ans Wit R
  | 0 => .ret r
  | k + 1 => .tau (tauChain r k)

/-- Construct a `BiCTree` drawing `k` TRNG `.coinAlloc` coins before returning `r`. -/
@[expose] def coinChain {Ev Ans Wit R : Type} (r : R) : Nat → BiCTree Ev Ans Wit R
  | 0 => .ret r
  | k + 1 => .coinAlloc 1 (fun _ => coinChain r k)

private theorem treeWithinBudget_tau_inv {Ev Ans Wit R : Type}
    {t : BiCTree Ev Ans Wit R} {b : WcetBudget}
    (h : TreeWithinBudget t b) :
    ∀ next, t = .tau next →
      1 ≤ b.maxSteps ∧
      TreeWithinBudget next { b with maxSteps := b.maxSteps - 1 } := by
  induction h with
  | ret _ _ => intro _ hEq; cases hEq
  | outOfFuel _ => intro _ hEq; cases hEq
  | tau hNext =>
    intro next hEq
    injection hEq with hN
    subst hN
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), hNext⟩
  | visOut _ => intro _ hEq; cases hEq
  | visIn _ => intro _ hEq; cases hEq
  | brDem _ => intro _ hEq; cases hEq
  | brAng _ => intro _ hEq; cases hEq
  | coinAlloc _ => intro _ hEq; cases hEq
  | weaken hLe _ ih =>
    intro next hEq
    obtain ⟨hPos, hSub⟩ := ih next hEq
    refine ⟨Nat.le_trans hPos hLe.1, .weaken ?_ hSub⟩
    exact ⟨Nat.sub_le_sub_right hLe.1 1, hLe.2.1, hLe.2.2⟩

private theorem treeWithinBudget_coin_inv {Ev Ans Wit R : Type}
    {t : BiCTree Ev Ans Wit R} {b : WcetBudget}
    (h : TreeWithinBudget t b) :
    ∀ s k, t = .coinAlloc s k →
      1 ≤ b.maxSteps ∧ 1 ≤ b.maxCoins ∧
      ∀ c, TreeWithinBudget (k c) { b with maxSteps := b.maxSteps - 1, maxCoins := b.maxCoins - 1 } := by
  induction h with
  | ret _ _ => intro _ _ hEq; cases hEq
  | outOfFuel _ => intro _ _ hEq; cases hEq
  | tau _ => intro _ _ hEq; cases hEq
  | visOut _ => intro _ _ hEq; cases hEq
  | visIn _ => intro _ _ hEq; cases hEq
  | brDem _ => intro _ _ hEq; cases hEq
  | brAng _ => intro _ _ hEq; cases hEq
  | coinAlloc hK =>
    intro s k hEq
    cases hEq
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), hK⟩
  | weaken hLe _ ih =>
    intro s k hEq
    obtain ⟨hS, hC, hSub⟩ := ih s k hEq
    refine ⟨Nat.le_trans hS hLe.1, Nat.le_trans hC hLe.2.2, fun c => .weaken ?_ (hSub c)⟩
    exact ⟨Nat.sub_le_sub_right hLe.1 1, hLe.2.1, Nat.sub_le_sub_right hLe.2.2 1⟩

private theorem tauChain_withinBudget_ge {Ev Ans Wit R : Type} (r : R) :
    (k : Nat) → (b : WcetBudget) →
    TreeWithinBudget (tauChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r k) b →
    k ≤ b.maxSteps
  | 0, _, _ => Nat.zero_le _
  | k + 1, b, h => by
    obtain ⟨hPos, hSub⟩ := treeWithinBudget_tau_inv h (tauChain r k) rfl
    have ih := tauChain_withinBudget_ge r k { b with maxSteps := b.maxSteps - 1 } hSub
    dsimp only at ih
    omega

private theorem coinChain_withinBudget_ge {Ev Ans Wit R : Type} (r : R) :
    (k : Nat) → (b : WcetBudget) →
    TreeWithinBudget (coinChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r k) b →
    k ≤ b.maxCoins
  | 0, _, _ => Nat.zero_le _
  | k + 1, b, h => by
    obtain ⟨_, hPosC, hSub⟩ := treeWithinBudget_coin_inv h 1 (fun _ => coinChain r k) rfl
    have ih := coinChain_withinBudget_ge r k
      { b with maxSteps := b.maxSteps - 1, maxCoins := b.maxCoins - 1 }
      (hSub ⟨0, Nat.zero_lt_succ 1⟩)
    dsimp only at ih
    omega

/-- **Over-Budget Timing & Coin-Leak Rejection (`knoxIpr_rejects_over_budget_leak`):**
A timing-leaking `BiCTree` (`tauChain k`) whose step count exceeds `polyBound.maxSteps` — or a
TRNG-leaking `BiCTree` (`coinChain c`) whose coin draws exceed `polyBound.maxCoins` — CANNOT
satisfy `TreeWithinBudget _ polyBound` and CANNOT inhabit `PolyEmulator` at `polyBound`! -/
theorem knoxIpr_rejects_over_budget_leak {Ev Ans Wit R : Type}
    (r : R) (steps coins : Nat) (polyBound : WcetBudget)
    (hOverSteps : polyBound.maxSteps < steps)
    (hOverCoins : polyBound.maxCoins < coins) :
    (∀ E : PolyEmulator Ev Ans Wit R polyBound,
      E.tree ≠ tauChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r steps) ∧
    (∀ E : PolyEmulator Ev Ans Wit R polyBound,
      E.tree ≠ coinChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r coins) := by
  constructor
  · intro E hEq
    have hInPoly : TreeWithinBudget E.tree polyBound := .weaken E.withinPoly E.withinBudget
    rw [hEq] at hInPoly
    have hLe := tauChain_withinBudget_ge r steps polyBound hInPoly
    omega
  · intro E hEq
    have hInPoly : TreeWithinBudget E.tree polyBound := .weaken E.withinPoly E.withinBudget
    rw [hEq] at hInPoly
    have hLe := coinChain_withinBudget_ge r coins polyBound hInPoly
    omega

/-! ### 4.1 `Knox` `Driver` + Arbitrary-Wire `Emulator` Duality & OSDI '22 Fig. 3 PIN-Timing Persistence Falsifier -/

/-- Functional HSM specification machine (Athalye–Kaashoek–Zeldovich, OSDI '22 §4.1):
exposes only spec-level operations `Op → Val` over abstract persistent state `SpecState`. -/
structure KnoxSpecMachine (SpecState Op Val : Type) where
  init : SpecState
  step : SpecState → Op → SpecState × Val

/-- Cycle-accurate physical HSM circuit machine (OSDI '22 §4.1): steps one clock cycle per wire
input `WireIn → WireOut` and supports `reset` (wiping volatile state while retaining FRAM). -/
structure KnoxCircuitMachine (CircState WireIn WireOut : Type) where
  init     : CircState
  stepWire : CircState → WireIn → CircState × WireOut
  reset    : CircState → CircState

/-- Execute a physical circuit over an arbitrary (possibly malformed or power-cut-truncated)
sequence of cycle-by-cycle wire inputs `ws : List WireIn`. -/
@[expose] def runCircuitTrace {CircState WireIn WireOut : Type}
    (circ : KnoxCircuitMachine CircState WireIn WireOut) :
    CircState → List WireIn → CircState × List WireOut
  | c, [] => (c, [])
  | c, w :: ws =>
    let (c₁, out) := circ.stepWire c w
    let (c₂, outs) := runCircuitTrace circ c₁ ws
    (c₂, out :: outs)

/-- Trusted `Knox` `Driver` (OSDI '22 §4.3): translates each spec-level method call `op : Op`
into protocol-compliant wire-level I/O against the physical HSM and decodes the return value. -/
structure KnoxDriver (Op Val WireIn WireOut : Type) where
  driveInputs  : Op → List WireIn
  decodeOutput : Op → List WireOut → Val

/-- One cycle of a black-box `Knox` `Emulator` (OSDI '22 §4.4): either computes a wire output
purely from its auxiliary state (`localStep`) or issues a black-box spec oracle query
(`querySpec op k`) seeing ONLY the returned `Val` (never `SpecState`). -/
inductive KnoxEmuAction (Op Val EmuState WireOut : Type) where
  | localStep (nextEmu : EmuState) (out : WireOut)
  | querySpec (op : Op) (k : Val → EmuState × WireOut)

/-- Dual wire-level `Knox` `Emulator` explaining arbitrary (including malformed / out-of-protocol)
wire inputs using ONLY auxiliary state and black-box spec oracle queries. -/
structure KnoxWireEmulator (Op Val EmuState WireIn WireOut : Type) where
  initEmu : EmuState
  stepEmu : EmuState → WireIn → KnoxEmuAction Op Val EmuState WireOut

/-- Execute a `KnoxWireEmulator` over an arbitrary wire sequence `ws : List WireIn` given only
black-box query access to `spec`, starting from spec state `f` and fresh emulator state `e`. -/
@[expose] def runEmulatorFrom {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut) :
    SpecState → EmuState → List WireIn → SpecState × List WireOut
  | f, _, [] => (f, [])
  | f, e, w :: ws =>
    match emu.stepEmu e w with
    | .localStep e₁ out =>
      let (f₂, outs) := runEmulatorFrom spec emu f e₁ ws
      (f₂, out :: outs)
    | .querySpec op k =>
      let (f₁, v) := spec.step f op
      let (e₁, out) := k v
      let (f₂, outs) := runEmulatorFrom spec emu f₁ e₁ ws
      (f₂, out :: outs)

/-- Run a freshly re-initialized `KnoxWireEmulator` over arbitrary wire sequence `ws`. -/
@[expose] def runEmulatorTrace {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut)
    (f : SpecState) (ws : List WireIn) : SpecState × List WireOut :=
  runEmulatorFrom spec emu f emu.initEmu ws

/-- **Reset-delimited `Knox` Information-Preserving Refinement (`KnoxDualIPR`, OSDI '22 §§4.2–4.4):**
Pairs BOTH:
1. A trusted `driver : KnoxDriver` witnessing **functional equivalence** (every spec call executed
   through the driver matches `spec.step` and preserves `rel` after reset); AND
2. Its dual `emulator : KnoxWireEmulator` witnessing **physical equivalence** (every arbitrary,
   possibly malformed or power-cut wire sequence `ws : List WireIn` produces byte/cycle-identical
   wire outputs using ONLY black-box spec oracle queries and preserves `rel` after reset). -/
structure KnoxDualIPR {SpecState CircState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (circ : KnoxCircuitMachine CircState WireIn WireOut) where
  rel        : SpecState → CircState → Prop
  driver     : KnoxDriver Op Val WireIn WireOut
  emulator   : KnoxWireEmulator Op Val EmuState WireIn WireOut
  init_rel   : rel spec.init circ.init
  func_equiv : ∀ f c op, rel f c →
    let (c', outs) := runCircuitTrace circ c (driver.driveInputs op)
    let (f', v) := spec.step f op
    driver.decodeOutput op outs = v ∧ rel f' (circ.reset c')
  phys_equiv : ∀ f c ws, rel f c →
    let (c', outsC) := runCircuitTrace circ c ws
    let (f', outsE) := runEmulatorTrace spec emulator f ws
    outsC = outsE ∧ rel f' (circ.reset c')

/-- Interleaved host interaction switching arbitrarily between trusted functional-view calls
(`functionalCall op`) and compromised arbitrary-wire physical I/O (`physicalCompromise wires`). -/
inductive KnoxHostAction (Op WireIn : Type) where
  | functionalCall (op : Op)
  | physicalCompromise (wires : List WireIn)
  deriving DecidableEq, Repr

/-- Observable per-action output in both real and ideal worlds. -/
inductive KnoxHostObs (Val WireOut : Type) where
  | funcVal (v : Val)
  | physWires (outs : List WireOut)
  deriving DecidableEq, Repr

/-- Real-world trace execution (`circ` + `driver`, resetting between view switches). -/
@[expose] def runKnoxRealWorld {CircState Op Val WireIn WireOut : Type}
    (circ : KnoxCircuitMachine CircState WireIn WireOut)
    (drv : KnoxDriver Op Val WireIn WireOut) :
    CircState → List (KnoxHostAction Op WireIn) → CircState × List (KnoxHostObs Val WireOut)
  | c, [] => (c, [])
  | c, .functionalCall op :: rest =>
    let (c₁, outs) := runCircuitTrace circ c (drv.driveInputs op)
    let (c₂, obs) := runKnoxRealWorld circ drv (circ.reset c₁) rest
    (c₂, .funcVal (drv.decodeOutput op outs) :: obs)
  | c, .physicalCompromise ws :: rest =>
    let (c₁, outs) := runCircuitTrace circ c ws
    let (c₂, obs) := runKnoxRealWorld circ drv (circ.reset c₁) rest
    (c₂, .physWires outs :: obs)

/-- Ideal-world trace execution (`spec` + `emulator`, re-initializing emulator per physical view). -/
@[expose] def runKnoxIdealWorld {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut) :
    SpecState → List (KnoxHostAction Op WireIn) → SpecState × List (KnoxHostObs Val WireOut)
  | f, [] => (f, [])
  | f, .functionalCall op :: rest =>
    let (f₁, v) := spec.step f op
    let (f₂, obs) := runKnoxIdealWorld spec emu f₁ rest
    (f₂, .funcVal v :: obs)
  | f, .physicalCompromise ws :: rest =>
    let (f₁, outs) := runEmulatorTrace spec emu f ws
    let (f₂, obs) := runKnoxIdealWorld spec emu f₁ rest
    (f₂, .physWires outs :: obs)

/-- **`Knox` View-Switching Trace Indistinguishability (`knox_ipr_view_switch_trace_sound`):**
Under `K : KnoxDualIPR spec circ`, ANY host trace freely interleaving trusted functional calls
(`Driver`) and compromised arbitrary/malformed wire sequences (`Emulator`) produces **identical**
real-world and ideal-world observations and preserves `K.rel` across every compromise & recovery! -/
theorem knox_ipr_view_switch_trace_sound
    {SpecState CircState Op Val EmuState WireIn WireOut : Type}
    {spec : KnoxSpecMachine SpecState Op Val}
    {circ : KnoxCircuitMachine CircState WireIn WireOut}
    (K : KnoxDualIPR (EmuState := EmuState) spec circ) :
    (trace : List (KnoxHostAction Op WireIn)) →
    ∀ f c, K.rel f c →
      (runKnoxRealWorld circ K.driver c trace).2 = (runKnoxIdealWorld spec K.emulator f trace).2 ∧
      K.rel (runKnoxIdealWorld spec K.emulator f trace).1 (runKnoxRealWorld circ K.driver c trace).1
  | [], f, c, hRel => ⟨rfl, hRel⟩
  | .functionalCall op :: rest, f, c, hRel => by
    have hFunc := K.func_equiv f c op hRel
    dsimp only [runKnoxRealWorld, runKnoxIdealWorld]
    have ih := knox_ipr_view_switch_trace_sound K rest
      (spec.step f op).1 (circ.reset (runCircuitTrace circ c (K.driver.driveInputs op)).1) hFunc.2
    exact ⟨by rw [hFunc.1, ih.1], ih.2⟩
  | .physicalCompromise ws :: rest, f, c, hRel => by
    have hPhys := K.phys_equiv f c ws hRel
    dsimp only [runKnoxRealWorld, runKnoxIdealWorld]
    have ih := knox_ipr_view_switch_trace_sound K rest
      (runEmulatorTrace spec K.emulator f ws).1 (circ.reset (runCircuitTrace circ c ws).1) hPhys.2
    exact ⟨by rw [hPhys.1, ih.1]; rfl, ih.2⟩

/-! #### OSDI '22 Fig. 3 & §7.1.1: PIN-Guess-Reset Power-Off Timing-Persistence Falsifier & Constant-Commit Fix -/

/-- Functional state of the `Knox` PIN-protected backup HSM (`maxBadGuesses = 2`). -/
structure PinBackupSpecState where
  pin        : Nat
  secret     : Nat
  badGuesses : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Spec-level operation for PIN-protected backup retrieval. -/
inductive PinBackupOp where
  | retrieve (guess : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Functional specification step of the PIN-protected backup HSM (max `2` bad guesses). -/
@[expose] def pinBackupSpec (initState : PinBackupSpecState) :
    KnoxSpecMachine PinBackupSpecState PinBackupOp (Option Nat) where
  init := initState
  step := fun st (.retrieve g) =>
    if st.badGuesses < 2 then
      if g == st.pin then
        ({ st with badGuesses := 0 }, some st.secret)
      else
        ({ st with badGuesses := st.badGuesses + 1 }, none)
    else
      (st, none)

/-- Wire-level input pins for the PIN-protected backup HSM circuit. -/
inductive PinWireIn where
  | startGuess (guess : Nat)
  | tick
  deriving DecidableEq, Repr, Inhabited

/-- Cycle-accurate physical circuit state: persistent FRAM (`fram*`) + volatile pipeline
registers (`activeGuess`, `cycle`), where `reset` clears volatile registers and keeps FRAM. -/
structure PinCircState where
  framPin        : Nat
  framSecret     : Nat
  framBadGuesses : Nat
  activeGuess    : Option Nat
  cycle          : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Persistent-FRAM-preserving circuit reset (models power-off / recovery). -/
@[expose] def pinCircReset (c : PinCircState) : PinCircState :=
  { c with activeGuess := none, cycle := 0 }

/-- **Buggy Fig. 3 PIN Circuit (OSDI '22 §7.1.1):** commits `framBadGuesses := 0` on a **correct**
PIN on tick 2 (fall-through path), but commits `framBadGuesses++` on an **incorrect** PIN
only on tick 4 (branch-taken delay). Functionally correct on full 4-tick driver runs, yet
vulnerable to a 2-tick power-cut reset attack! -/
@[expose] def buggyPinCircuit (initFram : PinBackupSpecState) :
    KnoxCircuitMachine PinCircState PinWireIn (Option Nat) where
  init := { framPin := initFram.pin, framSecret := initFram.secret,
            framBadGuesses := initFram.badGuesses, activeGuess := none, cycle := 0 }
  reset := pinCircReset
  stepWire := fun c w =>
    match w with
    | .startGuess g =>
      ({ c with activeGuess := some g, cycle := 0 }, none)
    | .tick =>
      match c.activeGuess with
      | none => (c, none)
      | some g =>
        let nxt := c.cycle + 1
        if nxt == 2 then
          if c.framBadGuesses < 2 && g == c.framPin then
            ({ c with framBadGuesses := 0, cycle := nxt }, none)
          else
            ({ c with cycle := nxt }, none)
        else if nxt == 4 then
          if c.framBadGuesses < 2 then
            if g == c.framPin then
              ({ c with activeGuess := none, cycle := 0 }, some c.framSecret)
            else
              ({ c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }, none)
          else
            ({ c with activeGuess := none, cycle := 0 }, none)
        else
          ({ c with cycle := nxt }, none)

/-- Standard 5-cycle driver for `PinBackupOp.retrieve`: `startGuess g` followed by `4` ticks. -/
@[expose] def pinBackupDriver : KnoxDriver PinBackupOp (Option Nat) PinWireIn (Option Nat) where
  driveInputs := fun (.retrieve g) => [.startGuess g, .tick, .tick, .tick, .tick]
  decodeOutput := fun _ outs =>
    match outs with
    | [_, _, _, _, v] => v
    | _ => none

private theorem pinSpec_locked_stays_locked (initS st : PinBackupSpecState) (op : PinBackupOp)
    (hLocked : 2 ≤ st.badGuesses) :
    2 ≤ ((pinBackupSpec initS).step st op).1.badGuesses ∧
    ((pinBackupSpec initS).step st op).2 = none := by
  cases op with
  | retrieve g =>
    unfold pinBackupSpec
    have hNotLt : ¬ (st.badGuesses < 2) := by omega
    simp only [hNotLt, ↓reduceIte, and_true]
    exact hLocked

private theorem runEmulatorFrom_locked_stays_locked {EmuState : Type}
    (initS : PinBackupSpecState)
    (emu : KnoxWireEmulator PinBackupOp (Option Nat) EmuState PinWireIn (Option Nat)) :
    (ws : List PinWireIn) → ∀ (st : PinBackupSpecState) (e : EmuState),
    2 ≤ st.badGuesses →
    2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu st e ws).1.badGuesses
  | [], st, _, hLocked => hLocked
  | w :: ws, st, e, hLocked => by
    unfold runEmulatorFrom
    cases emu.stepEmu e w with
    | localStep e₁ _ =>
      exact runEmulatorFrom_locked_stays_locked initS emu ws st e₁ hLocked
    | querySpec op k =>
      have hStep := pinSpec_locked_stays_locked initS st op hLocked
      exact runEmulatorFrom_locked_stays_locked initS emu ws
        ((pinBackupSpec initS).step st op).1 (k ((pinBackupSpec initS).step st op).2).1 hStep.1

private theorem runEmulatorFrom_first_query_cases {EmuState : Type}
    (initS : PinBackupSpecState)
    (emu : KnoxWireEmulator PinBackupOp (Option Nat) EmuState PinWireIn (Option Nat)) :
    (ws : List PinWireIn) → ∀ (e : EmuState) (s₁ s₂ : PinBackupSpecState),
    ((runEmulatorFrom (pinBackupSpec initS) emu s₁ e ws).1 = s₁ ∧
     (runEmulatorFrom (pinBackupSpec initS) emu s₂ e ws).1 = s₂) ∨
    (∃ g : Nat,
      (g = s₁.pin → 2 ≤ s₂.badGuesses ∨
        (g ≠ s₂.pin → s₂.badGuesses = 1 →
          2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu s₂ e ws).1.badGuesses)) ∧
      (g ≠ s₁.pin → s₁.badGuesses = 1 →
        2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu s₁ e ws).1.badGuesses))
  | [], _, _, _ => Or.inl ⟨rfl, rfl⟩
  | w :: ws, e, s₁, s₂ => by
    unfold runEmulatorFrom
    cases hAct : emu.stepEmu e w with
    | localStep e₁ _ =>
      exact runEmulatorFrom_first_query_cases initS emu ws e₁ s₁ s₂
    | querySpec op k =>
      cases op with
      | retrieve g =>
        right
        refine ⟨g, ?_, ?_⟩
        · intro _
          right
          intro hNe2 hBad2
          have hStep2 : ((pinBackupSpec initS).step s₂ (.retrieve g)).1.badGuesses = 2 := by
            unfold pinBackupSpec
            have hLt : s₂.badGuesses < 2 := by omega
            have hBeq : (g == s₂.pin) = false := beq_false_of_ne hNe2
            simp only [hLt, ↓reduceIte, hBeq, Bool.false_eq_true]
            omega
          exact runEmulatorFrom_locked_stays_locked initS emu ws
            ((pinBackupSpec initS).step s₂ (.retrieve g)).1
            (k ((pinBackupSpec initS).step s₂ (.retrieve g)).2).1 (by omega)
        · intro hNe1 hBad1
          have hStep1 : ((pinBackupSpec initS).step s₁ (.retrieve g)).1.badGuesses = 2 := by
            unfold pinBackupSpec
            have hLt : s₁.badGuesses < 2 := by omega
            have hBeq : (g == s₁.pin) = false := beq_false_of_ne hNe1
            simp only [hLt, ↓reduceIte, hBeq, Bool.false_eq_true]
            omega
          exact runEmulatorFrom_locked_stays_locked initS emu ws
            ((pinBackupSpec initS).step s₁ (.retrieve g)).1
            (k ((pinBackupSpec initS).step s₁ (.retrieve g)).2).1 (by omega)

/-- **OSDI '22 Fig. 3 PIN-Timing Persistence Falsifier (`knox_pin_timing_persistence_bug_refutes_ipr`):**
For the asymmetric-commit-point circuit `buggyPinCircuit` (which commits `badGuesses := 0` at
cycle 2 on a right PIN and `badGuesses++` at cycle 4 on a wrong PIN), **NO `KnoxDualIPR` emulator
can exist** — for ANY `EmuState`, ANY `stepEmu`, and ANY refinement relation `rel` relating
states with `badGuesses = 1` across `pin = 42` vs `pin = 77` — because a 2-tick power-cut
(`[.startGuess 42, .tick, .tick]`) resets the counter ONLY on `pin = 42` without penalizing
`pin = 77`, which is impossible to simulate using black-box spec queries! -/
theorem knox_pin_timing_persistence_bug_refutes_ipr
    (initS : PinBackupSpecState) {EmuState : Type}
    (K : KnoxDualIPR (EmuState := EmuState) (pinBackupSpec initS) (buggyPinCircuit initS))
    (hDrv : K.driver = pinBackupDriver)
    (hRel42 : K.rel { pin := 42, secret := 99, badGuesses := 1 }
                    { framPin := 42, framSecret := 99, framBadGuesses := 1,
                      activeGuess := none, cycle := 0 })
    (hRel77 : K.rel { pin := 77, secret := 99, badGuesses := 1 }
                    { framPin := 77, framSecret := 99, framBadGuesses := 1,
                      activeGuess := none, cycle := 0 }) :
    False := by
  let s42 : PinBackupSpecState := { pin := 42, secret := 99, badGuesses := 1 }
  let c42 : PinCircState := { framPin := 42, framSecret := 99, framBadGuesses := 1,
                              activeGuess := none, cycle := 0 }
  let s77 : PinBackupSpecState := { pin := 77, secret := 99, badGuesses := 1 }
  let c77 : PinCircState := { framPin := 77, framSecret := 99, framBadGuesses := 1,
                              activeGuess := none, cycle := 0 }
  let cutWires : List PinWireIn := [.startGuess 42, .tick, .tick]
  let probe42 : List (KnoxHostAction PinBackupOp PinWireIn) :=
    [.physicalCompromise cutWires, .functionalCall (.retrieve 0), .functionalCall (.retrieve 42)]
  let probe77 : List (KnoxHostAction PinBackupOp PinWireIn) :=
    [.physicalCompromise cutWires, .functionalCall (.retrieve 77)]
  have hSound42 := (knox_ipr_view_switch_trace_sound K probe42 s42 c42 hRel42).1
  have hSound77 := (knox_ipr_view_switch_trace_sound K probe77 s77 c77 hRel77).1
  rw [hDrv] at hSound42 hSound77
  have hReal42 : (runKnoxRealWorld (buggyPinCircuit initS) pinBackupDriver c42 probe42).2 =
      [.physWires [none, none, none], .funcVal none, .funcVal (some 99)] := rfl
  have hReal77 : (runKnoxRealWorld (buggyPinCircuit initS) pinBackupDriver c77 probe77).2 =
      [.physWires [none, none, none], .funcVal (some 99)] := rfl
  rw [hReal42] at hSound42
  rw [hReal77] at hSound77
  have hCases := runEmulatorFrom_first_query_cases initS K.emulator cutWires K.emulator.initEmu s42 s77
  rcases hCases with ⟨hNoQ42, _⟩ | ⟨g, hG77, hG42⟩
  · -- Case 1: Emulator made NO queries during `cutWires`, so `s42.badGuesses` stays `1`;
    -- then `.retrieve 0` locks it at `2`, so `.retrieve 42` returns `none ≠ some 99`!
    dsimp only [runKnoxIdealWorld, runEmulatorTrace, probe42] at hSound42
    rw [hNoQ42] at hSound42
    simp only [List.cons.injEq] at hSound42
    have h3 := hSound42.2.2.1
    injection h3
  · by_cases hg42 : g = 42
    · -- Case 2: First query is `g = 42`; on `s77` (`pin = 77`), this locks `badGuesses ≥ 2`,
      -- so subsequent `.retrieve 77` returns `none ≠ some 99`!
      have h77 := hG77 hg42
      have hLocked77 : 2 ≤ (runEmulatorTrace (pinBackupSpec initS) K.emulator s77 cutWires).1.badGuesses := by
        rcases h77 with hImp | hImpl
        · dsimp only [s77] at hImp; omega
        · exact hImpl (by dsimp only [s77]; omega) rfl
      dsimp only [runKnoxIdealWorld, probe77] at hSound77
      have hNone77 := (pinSpec_locked_stays_locked initS
        (runEmulatorTrace (pinBackupSpec initS) K.emulator s77 cutWires).1 (.retrieve 77) hLocked77).2
      simp only [List.cons.injEq] at hSound77
      have hVal : (some 99 : Option Nat) = none := by
        have h2 := hSound77.2.1
        injection h2 with hEq
        exact hEq.trans hNone77
      cases hVal
    · -- Case 3: First query is `g ≠ 42`; on `s42` (`pin = 42`), this locks `badGuesses ≥ 2`,
      -- so subsequent `.retrieve 0` + `.retrieve 42` returns `none ≠ some 99`!
      have hLocked42 : 2 ≤ (runEmulatorTrace (pinBackupSpec initS) K.emulator s42 cutWires).1.badGuesses :=
        hG42 hg42 rfl
      dsimp only [runKnoxIdealWorld, probe42] at hSound42
      have hStep1 := pinSpec_locked_stays_locked initS
        (runEmulatorTrace (pinBackupSpec initS) K.emulator s42 cutWires).1 (.retrieve 0) hLocked42
      have hNone42 := (pinSpec_locked_stays_locked initS _ (.retrieve 42) hStep1.1).2
      simp only [List.cons.injEq] at hSound42
      have hVal : (some 99 : Option Nat) = none := by
        have h3 := hSound42.2.2.1
        injection h3 with hEq
        exact hEq.trans hNone42
      cases hVal

/-- **Fixed Constant-Commit-Point PIN Circuit (OSDI '22 §7.1.1):** commits `framBadGuesses` at
the **exact same cycle (`cycle = 4`)** for both correct and incorrect PINs, eliminating the
power-cut timing-persistence leak. -/
@[expose] def fixedPinCircuit (initFram : PinBackupSpecState) :
    KnoxCircuitMachine PinCircState PinWireIn (Option Nat) where
  init := { framPin := initFram.pin, framSecret := initFram.secret,
            framBadGuesses := initFram.badGuesses, activeGuess := none, cycle := 0 }
  reset := pinCircReset
  stepWire := fun c w =>
    match w with
    | .startGuess g =>
      ({ c with activeGuess := some g, cycle := 0 }, none)
    | .tick =>
      match c.activeGuess with
      | none => (c, none)
      | some g =>
        let nxt := c.cycle + 1
        if nxt == 4 then
          if c.framBadGuesses < 2 then
            if g == c.framPin then
              ({ c with framBadGuesses := 0, activeGuess := none, cycle := 0 }, some c.framSecret)
            else
              ({ c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }, none)
          else
            ({ c with activeGuess := none, cycle := 0 }, none)
        else
          ({ c with cycle := nxt }, none)

/-- Constructive dual wire emulator for `fixedPinCircuit`: tracks ONLY the public volatile
pipeline `(activeGuess, cycle)` (zero access to `pin`/`secret`/`badGuesses`!) and queries
`PinBackupOp.retrieve g` strictly at the unified commit point `cycle = 4`. -/
@[expose] def fixedPinEmulator :
    KnoxWireEmulator PinBackupOp (Option Nat) (Option Nat × Nat) PinWireIn (Option Nat) where
  initEmu := (none, 0)
  stepEmu := fun (ag, cyc) w =>
    match w with
    | .startGuess g => .localStep (some g, 0) none
    | .tick =>
      match ag with
      | none => .localStep (none, cyc) none
      | some g =>
        let nxt := cyc + 1
        if nxt == 4 then
          .querySpec (.retrieve g) (fun v => ((none, 0), v))
        else
          .localStep (some g, nxt) none

private theorem fixedPin_step_sim (initS : PinBackupSpecState) :
    (ws : List PinWireIn) → ∀ (f : PinBackupSpecState) (c : PinCircState),
    f.pin = c.framPin → f.secret = c.framSecret → f.badGuesses = c.framBadGuesses →
    let (c', outsC) := runCircuitTrace (fixedPinCircuit initS) c ws
    let (f', outsE) := runEmulatorFrom (pinBackupSpec initS) fixedPinEmulator f (c.activeGuess, c.cycle) ws
    outsC = outsE ∧ f'.pin = c'.framPin ∧ f'.secret = c'.framSecret ∧ f'.badGuesses = c'.framBadGuesses
  | [], f, c, hp, hs, hb => ⟨rfl, hp, hs, hb⟩
  | w :: ws, f, c, hp, hs, hb => by
    cases w with
    | startGuess g =>
      dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
      have ih := fixedPin_step_sim initS ws f { c with activeGuess := some g, cycle := 0 } hp hs hb
      exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
    | tick =>
      cases hAg : c.activeGuess with
      | none =>
        dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
        rw [hAg]
        have ih := fixedPin_step_sim initS ws f c hp hs hb
        rw [hAg] at ih
        exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
      | some g =>
        by_cases hCyc : c.cycle + 1 = 4
        · have hBeq : (c.cycle + 1 == 4) = true := beq_iff_eq.mpr hCyc
          dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator, pinBackupSpec]
          rw [hAg, hBeq]
          simp only [↓reduceIte]
          by_cases hLt : c.framBadGuesses < 2
          · have hLtF : f.badGuesses < 2 := by omega
            by_cases hPin : g = c.framPin
            · have hPinF : (g == f.pin) = true := beq_iff_eq.mpr (hPin.trans hp.symm)
              have hPinC : (g == c.framPin) = true := beq_iff_eq.mpr hPin
              simp only [hLt, hLtF, hPinC, hPinF, ↓reduceIte]
              have ih := fixedPin_step_sim initS ws { f with badGuesses := 0 }
                { c with framBadGuesses := 0, activeGuess := none, cycle := 0 } hp hs rfl
              exact ⟨congr (congrArg List.cons (congrArg some hs.symm)) ih.1, ih.2⟩
            · have hPinF : (g == f.pin) = false := beq_false_of_ne (fun h => hPin (h.trans hp))
              have hPinC : (g == c.framPin) = false := beq_false_of_ne hPin
              simp only [hLt, hLtF, hPinC, hPinF, Bool.false_eq_true, ↓reduceIte]
              have ih := fixedPin_step_sim initS ws { f with badGuesses := f.badGuesses + 1 }
                { c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }
                hp hs (congrArg Nat.succ hb)
              exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
          · have hLtF : ¬ (f.badGuesses < 2) := by omega
            simp only [hLt, hLtF, ↓reduceIte]
            have ih := fixedPin_step_sim initS ws f
              { c with activeGuess := none, cycle := 0 } hp hs hb
            exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
        · have hBeq : (c.cycle + 1 == 4) = false := beq_false_of_ne hCyc
          dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
          rw [hAg, hBeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := fixedPin_step_sim initS ws f { c with activeGuess := some g, cycle := c.cycle + 1 } hp hs hb
          have hState : { c with activeGuess := some g, cycle := c.cycle + 1 } =
              { c with cycle := c.cycle + 1 } := by rw [← hAg]
          dsimp only at ih
          rw [hState] at ih
          exact ⟨congrArg (none :: ·) ih.1, ih.2⟩

/-- **Constructive `KnoxDualIPR` Witness (`fixedPinCircuit_satisfies_knoxDualIPR`):**
Certifies the retrieve-only `fixedPinCircuit` with a reset after each host action
(`init_rel`, `func_equiv` via `pinBackupDriver`, AND `phys_equiv` over ALL arbitrary/malformed
wire sequences `ws : List PinWireIn` via `fixedPinEmulator`)! -/
@[expose] def fixedPinCircuit_satisfies_knoxDualIPR (initS : PinBackupSpecState) :
    KnoxDualIPR (EmuState := Option Nat × Nat) (pinBackupSpec initS) (fixedPinCircuit initS) where
  rel := fun f c =>
    f.pin = c.framPin ∧ f.secret = c.framSecret ∧ f.badGuesses = c.framBadGuesses ∧
    c.activeGuess = none ∧ c.cycle = 0
  driver := pinBackupDriver
  emulator := fixedPinEmulator
  init_rel := ⟨rfl, rfl, rfl, rfl, rfl⟩
  func_equiv := fun f c (.retrieve g) ⟨hp, hs, hb, _, _⟩ => by
    -- On the driver's five inputs the emulator makes exactly one specification query.
    have hSim := fixedPin_step_sim initS (pinBackupDriver.driveInputs (.retrieve g)) f c hp hs hb
    exact ⟨congrArg (pinBackupDriver.decodeOutput (.retrieve g)) hSim.1,
      hSim.2.1, hSim.2.2.1, hSim.2.2.2, rfl, rfl⟩
  phys_equiv := fun f c ws ⟨hp, hs, hb, hAg, hCyc⟩ => by
    have hSim := fixedPin_step_sim initS ws f c hp hs hb
    have hInit : fixedPinEmulator.initEmu = (c.activeGuess, c.cycle) := by
      change (none, 0) = (c.activeGuess, c.cycle)
      rw [hAg, hCyc]
    unfold runEmulatorTrace
    rw [hInit]
    exact ⟨hSim.1, hSim.2.1, hSim.2.2.1, hSim.2.2.2, rfl, rfl⟩

/-! ## 5. Closed Multi-Step (`k ≥ 2`) Non-Vacuous Gate-4 Witnesses for All Link Predicates -/

/-- Concrete 2-instruction straight-line `Aurora.Core.Syntax.Term` program (`xor` + `add`)
compiled onto `rv64hCodeTable` at PC `0x1000 → 0x1008`. -/
@[expose] def sampleTwoStepInstrs : List CoreAluInstr :=
  [ .xorReg .a0 .a0 .a1,
    .addReg .a0 .a0 .a2 ]

@[expose] def sampleTwoStepProg : CoreSourceProg :=
  mkCoreSourceProg 0x1000 sampleTwoStepInstrs

@[expose] def sampleTwoStepCode : Nat → Option Rv64hOp :=
  assembleCoreAluCode 0x1000 sampleTwoStepInstrs

@[expose] def sampleAluCc : CallingConv rv64hSig where
  calleeSaved    := [.vsepc, .vstvec]
  scratchZero    := [.t0]
  frameRel       := fun _ vPre vPost => vPost.mem.phys = vPre.mem.phys
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1

@[expose] def sampleAluInSpec : SemTypeSpec rv64hSig.Val where
  fipGrade := .omega
  secrecy  := .pub
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .hole ∧
    v₁.pc = 0x1000 ∧ v₂.pc = 0x1000 ∧
    2 ≤ v₁.meter ∧ 2 ≤ v₂.meter ∧
    v₁.regs .t0 = 0 ∧ v₂.regs .t0 = 0 ∧
    v₁.regs .a0 = v₂.regs .a0 ∧
    v₁.regs .a1 = v₂.regs .a1 ∧
    v₁.regs .a2 = v₂.regs .a2
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

@[expose] def sampleAluOutSpec : SemTypeSpec rv64hSig.Val where
  fipGrade := .omega
  secrecy  := .pub
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .hole ∧
    v₁.pc = 0x1008 ∧ v₂.pc = 0x1008 ∧
    v₁.regs .a0 = v₂.regs .a0
  closure_lock_sound := fun _ _ _ _ h => by rw [h.1]; rfl

@[expose] def sampleAluBudget : WcetBudget :=
  { maxSteps := 2, maxMemAccesses := 0, maxCoins := 0 }

@[expose] def sampleAluBackendCert :
    BackendCompilerCert (SrcTerm := CoreSourceProg)
      (rv64hCodeTable sampleTwoStepCode) sampleAluCc
      (fun p => (p.entryPc, p.entryPc + 4 * p.instrs.length)) :=
  coreTermBackendCert sampleTwoStepCode sampleAluCc
    (fun _ _ _ hMem => by simp only [sampleAluCc, hMem])

@[expose] def sampleAluVal : rv64hSig.Val where
  pc    := 0x1000
  regs  := fun r => match r with | .a0 => 0x11 | .a1 => 0x22 | .a2 => 0x33 | _ => 0
  mem   := { phys := fun _ => 0 }
  meter := 4

@[expose] def sampleMultiStepBiCTree : BiCTree Nat Nat Unit Unit :=
  .coinAlloc 1 (fun _ => .visOut 1 (fun _ => .tau (.ret ())))

/-- Closed multi-step (`k = 2`) witness proving `sampleTwoStepProg` satisfies
`BackendCompilerCert.SourceTyped` on `sampleAluBackendCert`. -/
theorem sampleTwoStepProg_sourceTyped :
    BackendCompilerCert.SourceTyped sampleAluBackendCert True sampleAluInSpec sampleAluOutSpec
      sampleAluBudget sampleTwoStepProg := by
  dsimp only [sampleAluBackendCert, coreTermBackendCert]
  refine ⟨rfl, Nat.le_refl 2, ⟨by decide, rfl, by decide, rfl, trivial⟩, ?_⟩
  intro v₁ v₂ Δ_in _ _ _ hIn
  rcases hIn with ⟨hΔ, _, _, hM₁, hM₂, hT0₁, hT0₂, hA0, hA1, hA2⟩
  refine ⟨hM₁, hM₂, ⟨hΔ, rfl, rfl, ?_⟩, ?_, ?_⟩
  · dsimp only [sampleTwoStepProg, mkCoreSourceProg, sampleTwoStepInstrs,
      evalCoreAluList, CoreAluInstr.evalRegs, updateRegs, rv64hSig]
    rw [hA0, hA1, hA2]
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
    | inr hTail =>
      cases List.mem_cons.mp hTail with
      | inl hEq => subst hEq; exact ⟨rfl, rfl⟩
      | inr hNil => cases hNil
  · intro r hr
    cases List.mem_cons.mp hr with
    | inl hEq =>
      subst hEq
      exact ⟨hT0₁, hT0₂⟩
    | inr hNil => cases hNil

/-- **Closed Multi-Step (`k = 2 > 0`) Non-Vacuous Gate-4 Witnesses for All Link Predicates:**
Directly witnesses `SemTypeSpec.ViewRel`, `BackendCompilerCert.SourceTyped`, `InhabitsSemFn` (at
2 real RV64-H instructions via `fundamental_compiler_bridge`), `CodeMatchesAluList`,
`WcetBudget.le` (non-zero budget), `TreeWithinBudget` (with `coinAlloc` + `visOut` + `tau`),
`RefinesBiCTree` (multi-step), and `OnlyAllowedOutEvents` (non-trivial `visOut`). -/
theorem link_predicates_witnessed :
    SemTypeSpec.ViewRel sampleAluInSpec .hole sampleAluVal sampleAluVal ∧
    BackendCompilerCert.SourceTyped sampleAluBackendCert True sampleAluInSpec sampleAluOutSpec
      sampleAluBudget sampleTwoStepProg ∧
    InhabitsSemFn (rv64hCodeTable sampleTwoStepCode) sampleAluCc 0x1000 0x1008
      True sampleAluInSpec sampleAluOutSpec sampleAluBudget ∧
    CodeMatchesAluList sampleTwoStepCode 0x1000 sampleTwoStepInstrs ∧
    WcetBudget.le sampleAluBudget { maxSteps := 4, maxMemAccesses := 2, maxCoins := 1 } ∧
    TreeWithinBudget sampleMultiStepBiCTree { maxSteps := 3, maxMemAccesses := 1, maxCoins := 1 } ∧
    RefinesBiCTree sampleMultiStepBiCTree sampleMultiStepBiCTree ∧
    OnlyAllowedOutEvents (fun ev => ev == 1) sampleMultiStepBiCTree := by
  refine ⟨?_,
    sampleTwoStepProg_sourceTyped,
    (fundamental_compiler_bridge sampleAluBackendCert .compiledExtractor rfl
      True sampleAluInSpec sampleAluOutSpec sampleAluBudget sampleTwoStepProg
      sampleTwoStepProg_sourceTyped).2,
    ⟨by decide, rfl, by decide, rfl, trivial⟩,
    ⟨by decide, by decide, by decide⟩,
    .coinAlloc (fun _ => .visOut (fun _ => .tau (.ret () WcetBudget.zero))),
    refinesBiCTree_refl sampleMultiStepBiCTree,
    .coinAlloc (fun _ => .visOut rfl (fun _ => .tau (.ret ())))⟩
  dsimp only [sampleAluInSpec]
  exact ⟨rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Link

end
