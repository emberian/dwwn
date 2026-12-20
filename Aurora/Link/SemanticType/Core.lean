module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.WcetBudget
public import Aurora.Core.JudgeSpec
public import Aurora.Lift.MachineTable.Loop

/-! Generic calling conventions and relational target-code membership. -/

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
  pub_agrees         : secrecy = .pub → ∀ Δ v₁ v₂, ViewRel Δ v₁ v₂ → v₁ = v₂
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
  | o :: rest => o.probeCount + totalObsAccesses rest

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

end Aurora.Link
