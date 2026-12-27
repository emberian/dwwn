module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.PadCoupling
public import Aurora.Core.ExactBindings

/-!
# Scalar widths and execution

Circuit accounting reserves the larger sum arm and a slot for an optional
plug. A run commits the selected arm and only the plugs that are present.
The standard encoder spends at least one word per scalar in that value.
Framing, padding and multiword scalars can make the encoding longer.
-/

public section

namespace Aurora.Core.Syntax

/-- Width of a single value in the static circuit. A sum reserves space for
its larger payload. This metric excludes the sum discriminator, so
it measures payload slots only. An upward shift has a regime index and carries one
virtual algebraic wire in that regime. -/
@[expose] def Ty.reservedScalarWidth {Sig : AlgSig} : Ty Sig → Nat
  | .unit => 0
  | .bool | .word _ | .addr | .cap | .alg _ | .upNeg _ => 1
  | .prod a b | .coCut a b => a.reservedScalarWidth + b.reservedScalarWidth
  | .sum a b => Nat.max a.reservedScalarWidth b.reservedScalarWidth
  | .downPos a | .sharedNeed a => a.reservedScalarWidth

/-- Number of scalars guaranteed by a sort, independent of the value.
Only the payload is required in a pending cut. -/
@[expose] def Ty.scalarWidth {Sig : AlgSig} : Ty Sig → Nat
  | .unit => 0
  | .bool | .word _ | .addr | .cap | .alg _ | .upNeg _ => 1
  | .prod a b => a.scalarWidth + b.scalarWidth
  | .sum a b => Nat.min a.scalarWidth b.scalarWidth
  | .coCut a _ | .downPos a | .sharedNeed a => a.scalarWidth

/-- Scalar count including the selected variant and any actual plug.
Metadata such as the discriminator and the cut's demand are excluded. -/
@[expose] def Ty.carriedScalars {Sig : AlgSig} : (t : Ty Sig) → t.denote → Nat
  | .unit, _ => 0
  | .bool, _ | .word _, _ | .addr, _ | .cap, _ | .alg _, _ | .upNeg _, _ => 1
  | .prod a b, (x, y) => a.carriedScalars x + b.carriedScalars y
  | .sum a b, s =>
    match s with
    | .inl x => a.carriedScalars x
    | .inr y => b.carriedScalars y
  | .downPos a, cell => a.carriedScalars cell.val
  | .sharedNeed a, x => a.carriedScalars x
  | .coCut a b, pc =>
    a.carriedScalars pc.payload + (pc.expectedPlug.map b.carriedScalars).getD 0

private theorem alg_words (r : StdRegime) (v : stdAlgSig.Carrier r) :
    1 ≤ (stdAlgSig.encodeWords r v).length := by
  cases r with
  | intRing =>
    change 1 ≤ (intToWords v).length
    unfold intToWords
    split <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | gf2 | gf2_64 | gf2_192 | fp61 | cycloModQ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem frame_words (tail ws : List UInt64) :
    ws.length + tail.length ≤ (Ty.cutFrame tail ws).length := by
  induction ws <;> simp only [Ty.cutFrame, List.length_cons, List.length_nil] <;> omega

private theorem option_words (ws : Option (List UInt64)) (tail : List UInt64) :
    (ws.map List.length).getD 0 + tail.length ≤ (Ty.cutOption ws tail).length := by
  cases ws with
  | none => simp [Ty.cutOption]
  | some xs =>
    simp only [Ty.cutOption, Option.map_some, Option.getD_some, List.length_cons]
    exact Nat.le_succ_of_le (frame_words tail xs)

private theorem cut_words (u v w : Option (List UInt64)) (payload : List UInt64) :
    (w.map List.length).getD 0 + payload.length ≤
      (Ty.cutOption u (Ty.cutOption v
        (Ty.cutOption w (UInt64.ofNat payload.length :: payload)))).length := by
  have hw := option_words w (UInt64.ofNat payload.length :: payload)
  have hv := option_words v (Ty.cutOption w (UInt64.ofNat payload.length :: payload))
  have hu := option_words u (Ty.cutOption v (Ty.cutOption w (UInt64.ofNat payload.length :: payload)))
  rw [List.length_cons] at hw
  omega

/-- On the standard signature, every scalar carried by the value fits in
the reservation and occupies at least one encoded word. A generic
`AlgSig` places no such constraint on its own encoders. -/
theorem Ty.scalarWidth_bounds (t : Ty stdAlgSig) (v : t.denote) :
    t.scalarWidth ≤ t.carriedScalars v ∧
    t.carriedScalars v ≤ t.reservedScalarWidth ∧
    t.carriedScalars v ≤ (t.encodeWords v).length := by
  induction t with
  | unit => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩
  | bool => change Bool at v; cases v <;> decide
  | addr | cap => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.succ_le_succ (Nat.zero_le _)⟩
  | alg r => exact ⟨Nat.le_refl _, Nat.le_refl _, alg_words r v⟩
  | upNeg r => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.succ_le_succ (Nat.zero_le _)⟩
  | word w =>
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
    simp only [Ty.carriedScalars, Ty.encodeWords, beq_iff_eq]
    split
    · exact Nat.le_refl _
    · rw [natToFixedWords_length]; omega
  | sharedNeed _ ih => exact ih v
  | downPos _ ih =>
    have h := ih v.val
    exact ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
  | prod a b ia ib =>
    change a.denote × b.denote at v
    obtain ⟨x, y⟩ := v
    have hx := ia x
    have hy := ib y
    simp only [Ty.scalarWidth, Ty.carriedScalars, Ty.reservedScalarWidth, Ty.encodeWords,
      List.length_append, List.length_cons]
    omega
  | sum a b ia ib =>
    change Sum a.denote b.denote at v
    cases v with
    | inl x =>
      have h := ia x
      exact ⟨Nat.le_trans (Nat.min_le_left _ _) h.1, Nat.le_trans h.2.1 (Nat.le_max_left _ _),
        Nat.le_succ_of_le h.2.2⟩
    | inr y =>
      have h := ib y
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) h.1, Nat.le_trans h.2.1 (Nat.le_max_right _ _),
        Nat.le_succ_of_le h.2.2⟩
  | coCut a b ia ib =>
    have h := ia v.payload
    have hw := cut_words v.demandWords (v.demandHandle.map fun k => [k.raw.toUInt64])
      (v.expectedPlug.map b.encodeWords) (a.encodeWords v.payload)
    simp only [Ty.scalarWidth, Ty.carriedScalars, Ty.reservedScalarWidth, Ty.encodeWords,
      List.length_cons]
    cases hp : v.expectedPlug with
    | none =>
      simp only [hp, Option.map_none, Option.getD_none] at hw ⊢
      omega
    | some plug =>
      have hb := ib plug
      simp only [hp, Option.map_some, Option.getD_some] at hw ⊢
      omega

theorem Ty.scalarWidth_le_encodeWords (t : Ty stdAlgSig) (v : t.denote) :
    (t.encodeWords v).length ≥ t.scalarWidth := by
  have h := t.scalarWidth_bounds v
  exact Nat.le_trans h.1 h.2.2

/-- Static payload width. Charge both branches and all unrolled iterations,
as in `costStaticCircuitEnv`. A parallel update writes one scalar per
register and an additional address exactly when the PC is replaced. -/
@[expose] def Term.committedScalarElems {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Nat
  | .ret .. | .parkCut .. => 0
  | .shiftCommit (a := t) _ _ _ _ _ _ k => t.reservedScalarWidth + k.committedScalarElems
  | .parCommit _ _ ws pc _ k =>
      (regWriteIds ws).length + (if pc.isSome then 1 else 0) + k.committedScalarElems
  | .letPhi _ rhs k => rhs.committedScalarElems + k.committedScalarElems
  | .gammaMux _ _ l r | .caseSum _ _ _ _ _ _ l r => l.committedScalarElems + r.committedScalarElems
  | .thetaLoop fuel _ _ step k => fuel * step.committedScalarElems + k.committedScalarElems
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .squeezeChallenge _ _ _ k
  | .readReg _ _ _ k | .readPc _ _ k | .memLoad _ _ _ _ _ _ k
  | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k => k.committedScalarElems

/-- Strip the two clear or five masked framing words of the standard
codec. Its unprovisioned marker has only four words, so it contributes
zero payload words. A custom blinder can use a different wire format. -/
@[expose] def CommitEvent.payloadWords {S : AlgSig} (e : CommitEvent S) : Nat :=
  e.absorbed.length - (if e.clear then 2 else 5)

/-- An event with the standard, payload-preserving wire format. A clear
commitment never consults the blinder or the tape. -/
@[expose] def CommitEvent.Provisioned {S : AlgSig} (e : CommitEvent S) : Prop :=
  e.clear = true ∨ (e.blind = defaultBlindCommit ∧ e.pads.isSome = true)

theorem CommitEvent.payloadWords_eq {S : AlgSig} (e : CommitEvent S) (h : e.Provisioned) :
    e.payloadWords = (e.ty.encodeWords e.value).length := by
  by_cases hc : e.clear = true
  · simp [payloadWords, absorbed, hc]
  · simp only [payloadWords, absorbed, hc]
    obtain ⟨hb, hp⟩ := Or.resolve_left h hc
    cases he : e.pads with
    | none => simp [he] at hp
    | some pads => simp only [Bool.false_eq_true, ↓reduceIte, hb, defaultBlindCommit_length]; omega

/-- Supplying a pad stream to the default codec provisions every hidden
value, independently of the tag, holder or phase. -/
theorem CommitEvent.masked_provisioned {S : AlgSig} (a : Ty S) (v : a.denote)
    (pads : BlindPads) (tag : UInt64) (phase : Nat) (holder : CommitHolder) :
    Provisioned (S := S) ⟨a, v, false, some pads, tag, phase, holder, defaultBlindCommit⟩ :=
  .inr ⟨rfl, rfl⟩

theorem CommitEvent.masked_width (a : Ty stdAlgSig) (v : a.denote)
    (pads : BlindPads) (tag : UInt64) (phase : Nat) (holder : CommitHolder) :
    a.scalarWidth ≤ payloadWords (S := stdAlgSig)
      ⟨a, v, false, some pads, tag, phase, holder, defaultBlindCommit⟩ := by
  rw [payloadWords_eq _ (masked_provisioned a v pads tag phase holder)]
  exact a.scalarWidth_le_encodeWords v

/-- Count only executed `shiftCommit` events. A `parCommit` updates
registers and possibly the PC without appending a payload. -/
@[expose] def ExecTrace.committedScalars {S : AlgSig} (tr : ExecTrace S) : Nat :=
  (tr.commits.map fun e => e.ty.carriedScalars e.value).sum

private theorem sumMap_le {A : Type} {f g : A → Nat} (xs : List A)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

/-- Bounds on values presented to the encoder, even if the runtime
blinder discards its input. Only the chosen arms and actual iterations
count. -/
theorem ExecTrace.scalar_bounds (tr : ExecTrace stdAlgSig) :
    (tr.commits.map fun e => e.ty.scalarWidth).sum ≤ tr.committedScalars ∧
    tr.committedScalars ≤ (tr.commits.map fun e => e.ty.reservedScalarWidth).sum ∧
    tr.committedScalars ≤ (tr.commits.map fun e => (e.ty.encodeWords e.value).length).sum := by
  unfold committedScalars
  exact ⟨sumMap_le _ fun e _ => (e.ty.scalarWidth_bounds e.value).1,
    sumMap_le _ fun e _ => (e.ty.scalarWidth_bounds e.value).2.1,
    sumMap_le _ fun e _ => (e.ty.scalarWidth_bounds e.value).2.2⟩

private theorem TracedRun.join_width {α β : Type} {f : ControlPath → ControlPath → ControlPath}
    {r : TracedRun stdAlgSig α} {u : TracedRun stdAlgSig β} {m n : Nat}
    (hr : r.trace.committedScalars ≤ m) (hu : u.trace.committedScalars ≤ n) :
    (TracedRun.join f r u).trace.committedScalars ≤ m + n := by
  simp only [TracedRun.join, ExecTrace.committedScalars, List.map_append, List.sum_append]
  exact Nat.add_le_add hr hu

private theorem TracedRun.bind_width {α β : Type} (r : TracedRun stdAlgSig α)
    (k : α → MachineState → TracedRun stdAlgSig β) {m n : Nat}
    (hr : r.trace.committedScalars ≤ m) (hk : ∀ v st, (k v st).trace.committedScalars ≤ n) :
    (TracedRun.bindRun r k).trace.committedScalars ≤ m + n := by
  unfold TracedRun.bindRun
  split
  · exact Nat.le_trans hr (Nat.le_add_right _ _)
  · exact TracedRun.join_width hr (hk _ _)

private theorem TracedRun.loop_width {α A B : Type}
    (step : A → MachineState → TracedRun stdAlgSig (Sum A B))
    (exit : B → MachineState → TracedRun stdAlgSig α) (stride base : Nat)
    (fuel i : Nat) (x : A) (st : MachineState) {m n : Nat}
    (hs : ∀ v s, (step v s).trace.committedScalars ≤ m)
    (he : ∀ v s, (exit v s).trace.committedScalars ≤ n) :
    (TracedRun.loop step exit stride base fuel i x st).trace.committedScalars ≤ fuel * m + n := by
  induction fuel generalizing i x st with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := hs x (Spatial.rebase stride base i st)
    simp only [TracedRun.loop]
    rw [Nat.succ_mul, Nat.add_comm (k * m), Nat.add_assoc]
    split
    · exact Nat.le_trans h (Nat.le_add_right _ _)
    · exact TracedRun.join_width h (ih _ _ _)
    · exact TracedRun.join_width h (Nat.le_trans (he _ _) (Nat.le_add_left _ _))

set_option backward.match.sparseCases false in
/-- The static reservation covers every executed scalar. A branch reserves
both arms, a loop reserves its full fuel, and a failed check can cancel
the rest of the computation. No pad or success assumption is needed. -/
theorem evalTraced_committed_le_static {Φ Δ p q a s}
    (t : Term stdAlgSig Φ Δ p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    (evalTraced φ δ st t).trace.committedScalars ≤ t.committedScalarElems := by
  induction t generalizing st with
  | ret | parkCut => exact Nat.zero_le _
  | letPhi _ _ _ ix ik =>
    simp only [evalTraced, Term.committedScalarElems]
    exact TracedRun.bind_width _ _ (ix _ _ _) (fun _ _ => ik _ _ _)
  | thetaLoop _ _ _ _ _ ih ik =>
    simp only [evalTraced, Term.committedScalarElems]
    exact TracedRun.loop_width _ _ _ _ _ _ _ _ (fun _ _ => ih _ _ _) (fun _ _ => ik _ _ _)
  | shiftCommit _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems, TracedRun.commit,
      ExecTrace.committedScalars, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Ty.scalarWidth_bounds _ _).2.1 (ih _ _ _)
  | squeezeChallenge _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems, TracedRun.pre]
    exact ih _ _ _
  | memLoad _ _ _ _ _ _ _ ih | memStore _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems]
    split
    · exact Nat.zero_le _
    · exact ih _ _ _
  | parCommit _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems]
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (ih _ _ _) (Nat.le_add_left _ _)
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems]
    split
    · exact ih _ _ _
    · exact Nat.zero_le _
  | caseSum _ _ _ _ _ _ _ _ il ir | gammaMux _ _ _ _ il ir =>
    simp only [evalTraced, Term.committedScalarElems, TracedRun.pre]
    split
    · exact Nat.le_trans (il _ _ _) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ir _ _ _) (Nat.le_add_left _ _)
  | letPair _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems]
    split
    exact ih _ _ _
  | letNeed _ _ _ _ _ ih | readReg _ _ _ _ ih | readPc _ _ _ ih
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, Term.committedScalarElems]
    exact ih _ _ _

/-- For every bounded execution, including an executed prefix ending in a
trap, the carried scalar count lower-bounds the emitted commitment payload
and the payload fits inside the actual transcript growth. Squeezes and
headers can add words. The lower bound needs provisioned events because
the default blinder emits only a marker when pads are missing. -/
theorem evalSem_committed_scalar_bound {Φ Δ p q a s}
    (t : Term stdAlgSig Φ Δ p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (h : ∀ e ∈ (evalTraced φ δ st t).trace.commits, e.Provisioned) :
    let tr := (evalTraced φ δ st t).trace
    let payload := (tr.commits.map CommitEvent.payloadWords).sum
    (tr.commits.map fun e => e.ty.scalarWidth).sum ≤ tr.committedScalars ∧
    tr.committedScalars ≤ payload ∧
    st.transcript.length + payload ≤ (outcomeState (evalSem φ δ st t).1).transcript.length := by
  intro tr payload
  refine ⟨tr.scalar_bounds.1, Nat.le_trans tr.scalar_bounds.2.2 ?_, ?_⟩
  · exact sumMap_le tr.commits fun e he => Nat.le_of_eq (e.payloadWords_eq (h e he)).symm
  · rw [evalSem_transcript_accounting]
    apply Nat.add_le_add_left
    refine Nat.le_trans ?_ (evalTraced_commits_le t φ δ st)
    exact sumMap_le tr.commits fun e _ => Nat.sub_le _ _

/-- An exact commitment of any sort reserves its full static width in
one cell. The read returns the entire value even at hidden secrecy. -/
theorem tuple_packing_cannot_game_committedScalarElems {Sig : AlgSig}
    {Φ s} {a : Ty Sig} (p : Nat) (holder : CommitHolder) (tag : UInt64)
    (rhs : Expr Sig Φ [] a s) (φ : PhiEnv Φ) (st : MachineState) :
    let t : Term Sig Φ [] p p a s :=
      .shiftCommit holder tag .linExact (by decide) .nil rhs
        (.ret (Nat.le_refl p) (.readCommitted (.deltaVar
          (.here (by decide) (SecrecyLabel.le_refl s) .nil))))
    t.committedScalarElems = a.reservedScalarWidth ∧ (costStaticCircuit t).committedCells = 1 ∧
      ∃ post, (evalSem φ .nil st t).1 = .ok (evalExpr φ .nil rhs) post :=
  ⟨rfl, rfl, _, rfl⟩

/-- A single tag for a triple reserves three scalar slots and presents
at least three words to the commitment codec in every standard regime. -/
theorem tuple_commit_payload_words {Φ s} {r : StdRegime}
    (p : Nat) (holder : CommitHolder) (tag : UInt64)
    (rhs : Expr stdAlgSig Φ [] (.prod (.alg r) (.prod (.alg r) (.alg r))) s)
    (φ : PhiEnv Φ) (st : MachineState) :
    let a : Ty stdAlgSig := .prod (.alg r) (.prod (.alg r) (.alg r))
    let t : Term stdAlgSig Φ [] p p a s :=
      .shiftCommit holder tag .linExact (by decide) .nil rhs
        (.ret (Nat.le_refl p) (.readCommitted (.deltaVar
          (.here (by decide) (SecrecyLabel.le_refl s) .nil))))
    t.committedScalarElems = 3 ∧ (costStaticCircuit t).committedCells = 1 ∧
      (∃ post, (evalSem φ .nil st t).1 = .ok (evalExpr φ .nil rhs) post) ∧
      3 ≤ (a.encodeWords (evalExpr φ .nil rhs)).length ∧
      ∀ pads, 3 ≤ CommitEvent.payloadWords (S := stdAlgSig)
        ⟨a, evalExpr φ .nil rhs, false, some pads, tag, p + st.phaseOffset, holder,
          defaultBlindCommit⟩ := by
  intro a t
  obtain ⟨hw, hc, hr⟩ :=
    tuple_packing_cannot_game_committedScalarElems p holder tag rhs φ st
  exact ⟨hw, hc, hr, a.scalarWidth_le_encodeWords (evalExpr φ .nil rhs),
    fun pads => CommitEvent.masked_width a (evalExpr φ .nil rhs) pads tag (p + st.phaseOffset) holder⟩

/-- A small sum arm, then a two-iteration loop with three hidden
commitments. Repeating it without pads distinguishes the four-word
marker from a masked commitment that actually carries a scalar. -/
@[expose] def scalarWidthCheck : Bool :=
  let small : Ty stdAlgSig := .sum .unit (.prod .bool (.prod .bool .bool))
  let φ : PhiEnv [(.word (Sig := stdAlgSig) 64, .hid), (.alg .gf2_64, .hid)] :=
    .cons 0x1111#64 (.cons ⟨0x2222#64⟩ .nil)
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [],
      sponge := fun _ _ => 1, squeezeCursor := 0, meter := 16,
      padTape := fun _ => some (fun _ => 0xCAFE) }
  let run := evalTraced φ .nil st loopedCommitTerm
  let dry := evalTraced φ .nil { st with padTape := fun _ => none } loopedCommitTerm
  small.scalarWidth == 0 && small.reservedScalarWidth == 3 &&
    (small.encodeWords (.inl ())).length == 2 &&
    loopedCommitTerm.committedScalarElems == 5 && run.trace.committedScalars == 3 &&
    run.trace.commits.map CommitEvent.payloadWords == [1, 1, 1] &&
    run.result.2.transcriptCount == 20 &&
    dry.trace.commits.map CommitEvent.payloadWords == [0, 0, 0] &&
    dry.result.2.transcriptCount == 14

end Aurora.Core.Syntax

end
