module

public import Aurora.Core.SpatialCompiler

/-! Pad authorization at the actual intrinsic commitment constructor. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem

/-- Every checked hidden commit requires its ticket, even with an
unconstrained postcondition or a continuation that traps. -/
theorem hidden_shift_requires_pad {S : AlgSig} {Φ Δ₁ Δ₂ Δ p n a b sec}
    {holder : CommitHolder} {tag : UInt64} {g : FIPGrade} {hg : g ≠ .zero ∧ g ≠ .bot}
    {sp : SplitCtx Δ₁ Δ₂ Δ} {x : Expr S Φ Δ₁ a .hid}
    {k : Term S Φ (⟨.downPos a,g,.hid⟩ :: Δ₂) p n b sec}
    {q : Request (Inputs Φ Δ) b.denote} {pc : SecrecyLabel}
    (ok : Holds (compile (.shiftCommit holder tag g hg sp x k) pc).vcs q) :
    PadReady q.s q.own := by
  rw [compile] at ok
  exact (holds_single.mp (holds_append.mp ok).1).1

/-- Extract a trace entry directly from a generated obligation. No
subsequent accepted history can contain this nonce, regardless of which
saved evaluator states are proposed for subsequent commits. -/
theorem hidden_shift_fresh_in_history {S : AlgSig} {Φ Δ₁ Δ₂ Δ p n a b sec}
    {holder : CommitHolder} {tag : UInt64} {g : FIPGrade} {hg : g ≠ .zero ∧ g ≠ .bot}
    {sp : SplitCtx Δ₁ Δ₂ Δ} {x : Expr S Φ Δ₁ a .hid}
    {k : Term S Φ (⟨.downPos a,g,.hid⟩ :: Δ₂) p n b sec}
    {q : Request (Inputs Φ Δ) b.denote} {pc : SecrecyLabel} {rest : List MachineState}
    (ok : Holds (compile (.shiftCommit holder tag g hg sp x k) pc).vcs q)
    (tail : PadHistory (retirePad q.s q.own) rest) :
    ((q.s :: rest).map MachineState.blindNonce).Nodup := by
  have all : PadHistory q.own (q.s :: rest) := .cons (hidden_shift_requires_pad ok) tail
  exact all.no_reuse.1

/-- A single hidden word committed for an arbitrary holder. -/
@[expose] def hiddenShift (holder : CommitHolder) (tag : UInt64) (v : BitVec 64) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  .shiftCommit holder tag .omega ⟨by decide, by decide⟩ .nil
    (.litWord (sec := .hid) v .nil)
    (.ret (Nat.le_refl _) (.litUnit (.cons rfl .nil)))

/-- The postcondition fixes the full machine state, transcript, observation
and returned view. The result explicitly uses the provisioned mode. -/
@[expose] def hiddenShiftPost (holder : CommitHolder) (tag : UInt64) (v : BitVec 64)
    (s : MachineState) (w : UmemView) : Post Unit := fun out obs w' =>
  ∃ stream, s.padTape s.blindNonce = some stream ∧
    let words := defaultBlindCommit tag (0 + s.phaseOffset) holder
      ((Ty.word (Sig := stdAlgSig) 64).encodeWords v) (some stream)
    out = .ok () { s with transcript := s.transcript ++ words, blindNonce := s.blindNonce + 1 } ∧
    obs = { StepObs.empty with transcriptCount := words.length } ∧
    w' = retirePad s w ∧ focus (padPath s.blindNonce) w' = .exclLeaf (.retiredPad s.blindNonce)

theorem hidden_shift_vcs_iff (holder : CommitHolder) (tag : UInt64) (v : BitVec 64)
    (s : MachineState) (w : UmemView) :
    Holds (compile (hiddenShift holder tag v)).vcs
      ⟨(.nil,.nil),s,w,hiddenShiftPost holder tag v s w⟩ ↔ PadReady s w := by
  constructor
  · intro ok
    unfold hiddenShift at ok
    exact hidden_shift_requires_pad ok
  · intro ready
    simp only [hiddenShift, compile, effect, pureResult, holds_append, holds_single, holds_subst]
    refine ⟨⟨ready,?_⟩,?_⟩
    · intro f z split hr
      exact pad_update ready rfl rfl rfl split hr
    · obtain ⟨stream,hstream⟩ := ready.2.1
      refine ⟨stream,hstream,?_,?_,rfl,focus_replace ready.ticket _⟩
      all_goals rw [ready.2.2, hstream]; rfl

theorem hidden_shift_wp (holder : CommitHolder) (tag : UInt64) (v : BitVec 64)
    {s : MachineState} {w : UmemView} (ready : PadReady s w) :
    LocalWP concreteUmemHeapModel (fun st => evalSem .nil .nil st (hiddenShift holder tag v))
      (hiddenShiftPost holder tag v s w) s w :=
  (compile (hiddenShift holder tag v)).sound
    ⟨(.nil,.nil),s,w,hiddenShiftPost holder tag v s w⟩
    ((hidden_shift_vcs_iff holder tag v s w).mpr ready)

/-- Operating on a saved state cannot satisfy the next generated
conditions against the retired view, even for a new tag or new value. -/
theorem hidden_shift_no_replay (holder : CommitHolder) (tag : UInt64) (v : BitVec 64)
    {s : MachineState} {w : UmemView} (ready : PadReady s w) (Q : Post Unit) :
    ¬ Holds (compile (hiddenShift holder tag v)).vcs ⟨(.nil,.nil),s,retirePad s w,Q⟩ := by
  intro ok
  unfold hiddenShift at ok
  exact retired_pad_rejected ready rfl (hidden_shift_requires_pad ok)

/-- The positive rule is inhabited by a real execution. -/
theorem hidden_shift_live (holder : CommitHolder) (tag : UInt64) (v : BitVec 64)
    (stream : BlindPads) :
    let s := padInitial stream
    let run := evalSem .nil .nil s (hiddenShift holder tag v)
    ∃ w', concreteUmemHeapModel.realizes (resultState run.1) w' ∧
      hiddenShiftPost holder tag v s padOwn run.1 run.2 w' := by
  obtain ⟨u,z,hz,real,_,post⟩ := hidden_shift_wp holder tag v (pad_ready stream)
    .hole padOwn (viewOp_hole_right _) (pad_realized stream)
  rw [viewOp_hole_right] at hz
  cases hz
  exact ⟨u,real,post⟩

theorem hidden_shift_checked :
    Holds (compile (hiddenShift .localProver 9 42)).vcs
      ⟨(.nil,.nil),padInitial (fun _ => 37),padOwn,
        hiddenShiftPost .localProver 9 42 (padInitial (fun _ => 37)) padOwn⟩ ∧
    PadHistory (retirePad (padInitial (fun _ => 37)) padOwn) [] :=
  ⟨(hidden_shift_vcs_iff _ _ _ _ _).mpr pad_history_live.1, .nil⟩

end Aurora.Core.Spatial
