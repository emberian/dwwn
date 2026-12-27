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
  exact realized_execution ⟨[],[],0,0,.unit,.pub⟩ (hiddenShift holder tag v) .nil .nil
    (padInitial stream) padOwn (pad_realized stream) (hiddenShiftPost holder tag v _ _)
    ((hidden_shift_vcs_iff _ _ _ _ _).mpr (pad_ready stream))

/-- A retired leaf rules out every proposed replay, independently of the
saved machine, the new payload and even the requested postcondition. -/
theorem retired_focus_no_replay {n : Nat} {w : UmemView}
    (spent : focus (padPath n) w = .exclLeaf (.retiredPad n))
    (t : MachineState) (same : t.blindNonce = n)
    (holder : CommitHolder) (tag : UInt64) (v : BitVec 64) (Q : Post Unit) :
    ¬ Holds (compile (hiddenShift holder tag v)).vcs ⟨(.nil,.nil),t,w,Q⟩ := by
  intro ok
  unfold hiddenShift at ok
  have ticket := (hidden_shift_requires_pad ok).ticket
  change focus (padPath t.blindNonce) w = .exclLeaf (.padTicket t.blindNonce) at ticket
  rw [same,spent] at ticket
  cases ticket

/-- Apply a generated triple to a concrete split. The returned ownership
is determined by the postcondition, so it can feed the next triple. -/
private theorem hidden_shift_step (holder : CommitHolder) (tag : UInt64) (x : BitVec 64)
    {s : MachineState} {w f z : UmemView} (ready : PadReady s w)
    (split : viewOp w f = some z) (live : concreteUmemHeapModel.realizes s z) :
    let run := evalSem .nil .nil s (hiddenShift holder tag x)
    let t := resultState run.1
    hiddenShiftPost holder tag x s w run.1 run.2 (retirePad s w) ∧
    concreteUmemHeapModel.intact f s t ∧
    ∃ z', viewOp (retirePad s w) f = some z' ∧ concreteUmemHeapModel.realizes t z' := by
  obtain ⟨u,total,hu,hr,hi,post⟩ := hidden_shift_wp holder tag x ready f z split live
  have eq : u = retirePad s w := by
    obtain ⟨_,_,_,_,e,_⟩ := post
    exact e
  subst u
  exact ⟨post,hi,total,hu,hr⟩

/-- The second evaluation starts with both the state and ownership left by
the first. A frame stays intact throughout. Rewinding either machine snapshot
cannot pass the generated clauses against the final view. -/
theorem hidden_shift_pair (holder : CommitHolder) (a b : UInt64) (x y : BitVec 64)
    {s : MachineState} {w f z : UmemView} (ready : PadReady s w)
    (nextTicket : focus (padPath (s.blindNonce + 1)) w = .exclLeaf (.padTicket (s.blindNonce + 1)))
    (provision : ∃ q, s.padTape (s.blindNonce + 1) = some q)
    (split : viewOp w f = some z) (live : concreteUmemHeapModel.realizes s z) :
    let first := evalSem .nil .nil s (hiddenShift holder a x)
    let t := resultState first.1
    let middle := retirePad s w
    let second := evalSem .nil .nil t (hiddenShift holder b y)
    let u := resultState second.1
    let final := retirePad t middle
    hiddenShiftPost holder a x s w first.1 first.2 middle ∧
    hiddenShiftPost holder b y t middle second.1 second.2 final ∧
    concreteUmemHeapModel.intact f s u ∧
    (∃ total, viewOp final f = some total ∧ concreteUmemHeapModel.realizes u total) ∧
    PadHistory w [s,t] ∧ ([s,t].map MachineState.blindNonce).Nodup ∧
    t.blindNonce = s.blindNonce + 1 ∧ u.blindNonce = s.blindNonce + 2 ∧
    focus (padPath s.blindNonce) final = .exclLeaf (.retiredPad s.blindNonce) ∧
    focus (padPath t.blindNonce) final = .exclLeaf (.retiredPad t.blindNonce) ∧
    ∀ st : MachineState, st.blindNonce = s.blindNonce ∨ st.blindNonce = t.blindNonce →
      ∀ h tag v (Q : Post Unit),
        ¬ Holds (compile (hiddenShift h tag v)).vcs ⟨(.nil,.nil),st,final,Q⟩ := by
  intro first t middle second u final
  obtain ⟨post₁,frame₁,z₁,split₁,live₁⟩ := hidden_shift_step holder a x ready split live
  have ticket := ready.preserve (Nat.succ_ne_self _) nextTicket
  have ready₁ : PadReady t middle := by
    refine ⟨?_,provision,ready.2.2⟩
    change padGrade (s.blindNonce + 1) (retirePad s w) = .linExact
    rw [padGrade, ite_eq_left (focus_excl_iff.mp ticket)]
  obtain ⟨post₂,frame₂,total,split₂,live₂⟩ := hidden_shift_step holder b y ready₁ split₁ live₁
  have hist : PadHistory w [s,t] := .cons ready (.cons ready₁ .nil)
  have old : focus (padPath s.blindNonce) final = .exclLeaf (.retiredPad s.blindNonce) :=
    ready₁.preserve (Nat.ne_of_lt (Nat.lt_succ_self _)) (focus_replace ready.ticket _)
  have recent : focus (padPath t.blindNonce) final = .exclLeaf (.retiredPad t.blindNonce) :=
    focus_replace ready₁.ticket _
  refine ⟨post₁,post₂,concrete_intact_trans frame₁ frame₂,⟨total,split₂,live₂⟩,
    hist,hist.no_reuse.1,rfl,rfl,old,recent,?_⟩
  intro st same
  exact same.elim (retired_focus_no_replay old st) (retired_focus_no_replay recent st)

/-- Validate the nonce transitions, both retired leaves and all words of
the transcript, including the stream chosen by each tag. -/
@[expose] def padPairMatches (x y : BitVec 64) (t u : MachineState) (final : UmemView) : Bool :=
  (((decide (guardedExclAt (padPath 0) final = some (.retiredPad 0)) &&
    decide (guardedExclAt (padPath 1) final = some (.retiredPad 1))) &&
    t.blindNonce == 1) && u.blindNonce == 2) &&
    u.transcript == [9,7,1,1,1,UInt64.ofNat x.toNat ^^^ 37,
                     10,7,1,1,1,UInt64.ofNat y.toNat ^^^ 91]

theorem pad_pair_matches_iff (x y : BitVec 64) (t u : MachineState) (final : UmemView) :
    padPairMatches x y t u final = true ↔
    (((focus (padPath 0) final = .exclLeaf (.retiredPad 0) ∧
       focus (padPath 1) final = .exclLeaf (.retiredPad 1)) ∧
       t.blindNonce = 1) ∧ u.blindNonce = 2) ∧
    u.transcript = [9,7,1,1,1,UInt64.ofNat x.toNat ^^^ 37,
                    10,7,1,1,1,UInt64.ofNat y.toNat ^^^ 91] := by
  simp only [padPairMatches,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,focus_excl_iff]

/-- Two deterministic streams exercise mode one and the exact transcript.
The check reads both guarded leaves after the ownership updates. -/
@[expose] def padPairCheck (x y : BitVec 64) : Bool :=
  let s := padPairInitial (fun _ => 37) (fun _ => 91)
  let t := resultState (evalSem .nil .nil s (hiddenShift .localProver 9 x)).1
  let u := resultState (evalSem .nil .nil t (hiddenShift .localProver 10 y)).1
  let final := retirePad t (retirePad s padPairOwn)
  padPairMatches x y t u final

theorem hidden_shift_checked (x y : BitVec 64) : padPairCheck x y = true := by
  let s := padPairInitial (fun _ => 37) (fun _ => 91)
  have ready : PadReady s padPairOwn := ⟨rfl,⟨fun _ => 37,rfl⟩,rfl⟩
  obtain ⟨_,_,_,_,_,_,n₁,n₂,old,recent,_⟩ :=
    hidden_shift_pair .localProver 9 10 x y ready rfl ⟨fun _ => 91,rfl⟩
      (viewOp_hole_right _) (pad_pair_realized _ _)
  unfold padPairCheck
  exact (pad_pair_matches_iff _ _ _ _ _).mpr ⟨⟨⟨⟨old,recent⟩,n₁⟩,n₂⟩,rfl⟩

end Aurora.Core.Spatial
