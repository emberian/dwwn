module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.Polygraph
public import Aurora.Meta.LinearFrame
public import Aurora.Meta.CotermPullback
public import Aurora.Meta.PolarizedCuts
public import Aurora.Meta.PolarizedDependency
public import Aurora.Meta.PhaseModality
public import Aurora.Meta.GradedSubst
public import Aurora.Meta.StagingLaws

/-!
# Polarized metatheory

Cut traces use the System D command reducer. The resource and secrecy
proofs follow the same splits and environments as the executable evaluator.
The phase model separates proof relevance from physical representation.
-/

public section

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Polygraph

set_option backward.match.sparseCases false

/-! ## Branch rights and one-shot resumption -/

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {a b c : Ty S}
  {s : SecrecyLabel} {p q : Nat}

/-- The slot identity comes from the same pending value that is passed to
the evaluator. The two payload types occur in the continuation context. -/
structure CounterpartyHalfCut (Φ : List (Ty S × SecrecyLabel)) (p q : Nat)
    (a b c : Ty S) (s : SecrecyLabel) where
  pending : PendingCutVal a.denote b.denote
  rights : BranchRights
  path : NibPath
  owns : guardedExclAt path rights.heldView = some (.soonSlot pending.slotIdx pending.gen)
  resume : Term S Φ [⟨a,.linExact,s⟩, ⟨b,.linExact,s⟩, ⟨.coCut a b,.zero,s⟩] p q c s

private theorem viewOp_self_none_of_exclAt :
    (v : UmemView) → (p : NibPath) → (k : ExclKind) →
    exclAt p v = some k → viewOp v v = none
  | .hole, p, _, h => by rw [exclAt_hole] at h; cases h
  | .roSensory d, p, _, h => by rw [exclAt_roSensory] at h; cases h
  | .exclLeaf k₀, _, _, _ => exclLeaf_self_disjoint k₀
  | .capNode gb gl bank slots, [], _, h => by cases h
  | .capNode gb gl bank slots, i :: rest, k, h => by
    have hChildNone : viewOp (slots i) (slots i) = none :=
      viewOp_self_none_of_exclAt (slots i) rest k h
    cases hOp : viewOp (.capNode gb gl bank slots) (.capNode gb gl bank slots) with
    | none => rfl
    | some w =>
      obtain ⟨_, _, _, s, hSlots, _⟩ :=
        (viewOp_capNode_eq_some_iff gb gl bank slots gb gl bank slots w).mp hOp
      have hSome := hSlots i
      rw [hChildNone] at hSome
      cases hSome
termination_by structural _ p _ _ => p

private theorem hasExcl_true_of_exclAt :
    (v : UmemView) → (p : NibPath) → (k : ExclKind) →
    exclAt p v = some k → hasExcl v = true
  | .hole, p, _, h => by rw [exclAt_hole] at h; cases h
  | .roSensory d, p, _, h => by rw [exclAt_roSensory] at h; cases h
  | .exclLeaf _, _, _, _ => rfl
  | .capNode _ _ _ _, [], _, h => by cases h
  | .capNode gb gl bank slots, i :: rest, k, h => by
    have hChild : hasExcl (slots i) = true := hasExcl_true_of_exclAt (slots i) rest k h
    cases hNode : hasExcl (.capNode gb gl bank slots) with
    | true => rfl
    | false =>
      have hFalse := (hasExcl_capNode_eq_false_iff gb gl bank slots).mp hNode i
      rw [hChild] at hFalse
      cases hFalse
termination_by structural _ p _ _ => p

private theorem pathSelected_singleton : (p : NibPath) → pathSelected [p] p = true
  | [] => rfl
  | i :: rest => by
    have hStep : stepSupport i [i :: rest] = [rest] := by
      simp [stepSupport]
    simp only [pathSelected, hasRootPath, List.any, List.isEmpty, Bool.false_or, hStep]
    exact pathSelected_singleton rest
termination_by structural p => p

/-- A live demand that an exact slot can supply, with neither structural rule. -/
@[expose] def isStrictExactGrade (g : FIPGrade) : Bool :=
  FIPGrade.subB g .linExact

theorem isStrictExactGrade_iff (g : FIPGrade) :
    isStrictExactGrade g = true ↔ g = .lin ∨ g = .linExact := by
  cases g <;> decide

theorem uniq_allows_weakening_and_cannot_guard_halfCut :
    FIPGrade.SubFIP .zero .uniq ∧ ¬ FIPGrade.SubFIP .zero .linExact ∧
    ¬ FIPGrade.SubFIP .omega .linExact := by
  decide

set_option backward.match.sparseCases false in
/-- Check the resolved leaf against the pending value used by fillCut.
Only a SoonSlot with the same index and generation can authorize a fill. -/
@[expose] def halfCutGuard (a b : Ty S) (pc : PendingCutVal a.denote b.denote)
    (g : FIPGrade) (leaf : Option ExclKind) : Bool :=
  tyAllowsGrade (.coCut a b) g &&
    match leaf with
    | some (.soonSlot i gen) => i == pc.slotIdx && gen == pc.gen
    | _ => false

theorem halfCutGuard_iff (a b : Ty S) (pc : PendingCutVal a.denote b.denote)
    (g : FIPGrade) (leaf : Option ExclKind) :
    halfCutGuard a b pc g leaf = true ↔
      g = .linExact ∧ leaf = some (.soonSlot pc.slotIdx pc.gen) := by
  cases leaf with
  | none => simp [halfCutGuard]
  | some k =>
    cases k with
    | soonSlot i gen =>
      simp [halfCutGuard, tyAllowsGrade_exact_iff (t := .coCut a b) rfl]
    | _ => simp [halfCutGuard]

theorem halfCutGuard_witness :
    let pc : PendingCutVal Bool Unit := ⟨4, 2, true, 0, some (), none, none⟩
    let accept := halfCutGuard (S := stdAlgSig) .bool .unit pc
    accept .linExact (some (.soonSlot 4 2)) = true ∧
    accept .uniq (some (.soonSlot 4 2)) = false ∧
    accept .linExact (some (.soonSlot 4 1)) = false ∧
    accept .linExact (some (.soonSlot 3 2)) = false ∧
    accept .linExact (some (.inFlightLease 4 2)) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The binding itself must be exact. After splitting, one child can
use the live slot as a linear borrow or an exact obligation. Its sibling
receives only an erased placeholder. -/
theorem halfCutGuard_split (hc : CounterpartyHalfCut Φ p q a b c s)
    {g l r : FIPGrade} {L R D : List (BindEntry S)} (view : UmemView)
    (admit : halfCutGuard a b hc.pending g (guardedExclAt hc.path view) = true)
    (sp : SplitCtx (⟨.coCut a b,l,s⟩ :: L) (⟨.coCut a b,r,s⟩ :: R)
      (⟨.coCut a b,g,s⟩ :: D)) :
    guardedExclAt hc.path view = some (.soonSlot hc.pending.slotIdx hc.pending.gen) ∧
    isStrictExactGrade g = true ∧
    ((l = .zero ∧ isStrictExactGrade r = true) ∨ (r = .zero ∧ isStrictExactGrade l = true)) := by
  obtain ⟨rfl,slot⟩ := (halfCutGuard_iff a b hc.pending g _).mp admit
  refine ⟨slot,rfl,?_⟩
  rw [isStrictExactGrade_iff, isStrictExactGrade_iff]
  exact exact_grade_split rfl rfl sp

theorem halfCut_rejects_uniq (hc : CounterpartyHalfCut Φ p q a b c s) :
    tyAllowsGrade (.coCut a b) .uniq = false ∧
    FIPGrade.SubFIP .zero .uniq ∧ FIPGrade.SubFIP .omega .uniq ∧
    halfCutGuard a b hc.pending .uniq (guardedExclAt hc.path hc.rights.heldView) = false ∧
    halfCutGuard a b hc.pending .linExact (guardedExclAt hc.path hc.rights.heldView) = true := by
  exact ⟨rfl, uniq_allows_weakening_and_cannot_guard_halfCut.1,
    FIPGrade.uniqueness_linearity_opposite.2.1, rfl,
    (halfCutGuard_iff a b hc.pending _ _).mpr ⟨rfl,hc.owns⟩⟩

/-- Local safety of the counterparty wrapper. The spatial claim uses
the owned slot, and the structural claim uses its exact supply grade. -/
theorem halfCut_non_duplicable_non_droppable (hc : CounterpartyHalfCut Φ p q a b c s) :
    viewOp hc.rights.heldView hc.rights.heldView = none ∧
    canSnapshotMultiShot hc.rights = false ∧
    tyAllowsGrade (.coCut a b) .omega = false ∧
    tyAllowsGrade (.coCut a b) .linExact = true ∧
    ¬ FIPGrade.SubFIP .omega .linExact ∧ ¬ FIPGrade.SubFIP .zero .linExact := by
  obtain ⟨q, hq⟩ := guardedExclAt_slot_witness _ _ _ hc.owns
  obtain ⟨_,noDrop,noCopy⟩ := uniq_allows_weakening_and_cannot_guard_halfCut
  obtain ⟨_,noShare,exactSupply,_,_⟩ := coCut_forbids_omega_duplication a b
  refine ⟨viewOp_self_none_of_exclAt _ q _ hq, ?_, noShare, exactSupply, noCopy, noDrop⟩
  unfold canSnapshotMultiShot
  rw [hasExcl_true_of_exclAt _ q _ hq]
  rfl

@[expose] def fillTerm (hc : CounterpartyHalfCut Φ p q a b c s)
    (plug : Expr S Φ [⟨.coCut a b,.zero,s⟩] b s) :
    Term S Φ [⟨.coCut a b,.linExact,s⟩] p q c s :=
  .fillCut .linExact .linExact ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl .nil)
    (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here (by decide) (SecrecyLabel.le_refl s) .nil)) plug hc.resume

/-- Consume the selected token when attempting the cut, even on a demand
mismatch. The evaluator itself has no spatial state. -/
@[expose] def plugHalfCut (hc : CounterpartyHalfCut Φ p q a b c s)
    (φ : PhiEnv Φ) (st : MachineState) (view : UmemView)
    (plug : Expr S Φ [⟨.coCut a b,.zero,s⟩] b s) :
    Option ((StepOutcome c.denote × StepObs) × UmemView) :=
  if halfCutGuard a b hc.pending .linExact (guardedExclAt hc.path view) then
    some (evalSem (Δ := [⟨.coCut a b,.linExact,s⟩]) φ (.cons hc.pending .nil) st (fillTerm hc plug), complementView [hc.path] view)
  else none

theorem plugHalfCut_consumes_linExact_uniquely (hc : CounterpartyHalfCut Φ p q a b c s)
    (φ : PhiEnv Φ) (st : MachineState)
    (plug : Expr S Φ [⟨.coCut a b,.zero,s⟩] b s) :
    let after := complementView [hc.path] hc.rights.heldView
    let v := evalExpr (Δ := [⟨.coCut a b,.zero,s⟩]) φ (.cons () .nil) plug
    let out := if hc.pending.satisfiesDemand (posA := a) (negB := b) v then
        evalSem (Δ := [⟨a,.linExact,s⟩, ⟨b,.linExact,s⟩, ⟨.coCut a b,.zero,s⟩]) φ (.cons hc.pending.payload (.cons v (.cons () .nil))) st hc.resume
      else (.trapped .cutDemandMismatch st, StepObs.empty)
    plugHalfCut hc φ st hc.rights.heldView plug = some (out, after) ∧
    guardedExclAt hc.path after = none ∧
    ∀ φ' st' plug', plugHalfCut hc φ' st' after plug' = none := by
  intro after v out
  have gone : guardedExclAt hc.path after = none := by
    unfold after
    rw [exclAt_complementView, pathSelected_singleton]
    rfl
  refine ⟨?_, gone, ?_⟩
  · unfold plugHalfCut
    obtain ⟨_,_,_,_,allowed⟩ := halfCut_rejects_uniq hc
    rw [ite_eq_left allowed]
    rfl
  · intro φ' st' plug'
    unfold plugHalfCut halfCutGuard
    rw [gone]
    rfl

theorem counterpartyHalfCut_witness :
    let hc : CounterpartyHalfCut (S := stdAlgSig) [] 0 0 .bool .unit (.prod .bool .unit) .pub :=
      ⟨⟨3,1,true,0,some (),none,none⟩, ⟨1#64,.exclLeaf (.soonSlot 3 1)⟩, [], rfl,
       .ret (Nat.le_refl 0)
         (.pair (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
           (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) rfl
             (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)))
           (.deltaVar (.here (by decide) rfl (.cons rfl (.cons rfl .nil))))
           (.deltaVar (.there rfl (.here (by decide) rfl (.cons rfl .nil)))))⟩
    ∀ st, plugHalfCut hc .nil st hc.rights.heldView (.litUnit (.cons rfl .nil)) =
      some ((.ok (true, ()) st, StepObs.empty), .hole) := by
  intro hc st
  rw [(plugHalfCut_consumes_linExact_uniquely hc .nil st _).1]
  simp only [hc, complementView]
  rfl
end

/-- Any legal split of the actual half-cut context leaves precisely one
readable copy. This is a local property of the input to fillTerm. -/
theorem halfCut_split_unique {S : AlgSig} {a b : Ty S} {s : SecrecyLabel}
    {l r : FIPGrade}
    (sp : SplitCtx [⟨.coCut a b,l,s⟩] [⟨.coCut a b,r,s⟩] [⟨.coCut a b,.linExact,s⟩]) :
    (FIPGrade.SubFIP .lin l ∧ r = .zero) ∨
      (l = .zero ∧ FIPGrade.SubFIP .lin r) := by
  cases sp with
  | cons hn hs _ =>
    revert hn hs
    cases l <;> cases r <;> decide

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}

/-- Compatibility names for the shared core admission checks. -/
abbrev publicWrites (w : RegWriteBatch S Φ D) := w.isIfcSafe
abbrev publicEffects {p q : Nat} {a : Ty S} {s : SecrecyLabel}
    (t : Term S Φ D p q a s) := t.isIfcSafe

theorem pureTerm_pub_phase_noninterference (e : Term S Φ D p q a .pub)
    (he : publicEffects e = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (st : MachineState) :
    evalSem φ δ st e = evalSem ψ ε st e ∧
    ∀ x y st₁ st₂, (evalSem φ δ st e).1 = .ok x st₁ →
      (evalSem ψ ε st e).1 = .ok y st₂ → x = y ∧ st₁.transcript = st₂.transcript := by
  have h := evalSem_isIfcSafe_pub_noninterference e he φ ψ hp δ ε hd st
  refine ⟨h, ?_⟩
  intro x y st₁ st₂ hx hy
  rw [h, hy] at hx
  cases hx
  exact ⟨rfl,rfl⟩
end

@[expose] def secretControlReturn : Term stdAlgSig [(.bool,.hid)] [] 0 0 .bool .pub :=
  .gammaMux .nil (.phiVar (sec := .hid) (.here rfl) .nil)
    (.ret (Nat.le_refl 0) (.litBool true .nil)) (.ret (Nat.le_refl 0) (.litBool false .nil))

open Aurora.Meta.HigherOrderNbe in
/-- This program uses its resources correctly. Public export must still
reject it, including after quote/splice normalization. -/
theorem secretControlReturn_rejected :
    let t := quoteComputation (Γ := []) secretControlReturn
    stageChecked t = some secretControlReturn ∧ stagePublicAdmitted t = none :=
  ⟨rfl, rfl⟩

/-- A secret control edge alone invalidates the unrestricted claim,
even when neither branch commits anything. -/
theorem no_commit_counterexample (st : MachineState) :
    let Φ : List (Ty stdAlgSig × SecrecyLabel) := [(.bool,.hid)]
    let t := secretControlReturn
    let φ : PhiEnv Φ := .cons true .nil
    let ψ : PhiEnv Φ := .cons false .nil
    PhiPubEq φ ψ ∧ publicEffects t = false ∧
    (evalSem φ .nil st t).1 = .ok true st ∧ (evalSem ψ .nil st t).1 = .ok false st :=
  ⟨trivial,rfl,rfl,rfl⟩

/-- A blinded 64-bit write needs a coupling of the private tapes. The
public transcript and public result agree even when the hidden inputs differ. -/
theorem blinded_word_noninterference (tag : UInt64) (h : CommitHolder)
    (x y : BitVec 64) (st : MachineState) (pad : UInt64)
    (hb : st.blindCommit = defaultBlindCommit) :
    let Φ : List (Ty stdAlgSig × SecrecyLabel) := [(.word 64,.hid)]
    let t : Term stdAlgSig Φ [] 0 0 .unit .pub :=
      .shiftCommit (secA := .hid) h tag .omega ⟨by decide,by decide⟩ .nil
        (.phiVar (.here rfl) .nil) (.ret (Nat.le_refl 0) (.litUnit (.cons rfl .nil)))
    let masked := fun w => { st with padTape := fun i =>
      if i == st.blindNonce then some (fun _ => w) else st.padTape i }
    let a := (evalSem (Φ := Φ) (.cons x .nil) .nil (masked pad) t).1
    let b := (evalSem (Φ := Φ) (.cons y .nil) .nil
      (masked (pad ^^^ UInt64.ofBitVec (x ^^^ y))) t).1
    match a, b with
    | .ok v st₁, .ok w st₂ => v = w ∧ st₁.transcript = st₂.transcript ∧
        st₁.blindNonce = st₂.blindNonce
    | _, _ => False := by
  intro Φ t masked a b
  exact ⟨rfl, shiftCommit_hid_transcript_hiding (Sig := stdAlgSig) (pIn := 0)
    h tag x y pad .nil st hb⟩

/-- Blinding by itself does not give byte equality with the same pad. -/
theorem fixed_pad_separates (tag : UInt64) (pad : BlindPads) (h : CommitHolder) :
    defaultBlindCommit tag 0 h [0] (some pad) ≠ defaultBlindCommit tag 0 h [1] (some pad) := by
  intro he
  have e := defaultBlindCommit_injective tag 0 h pad [0] [1] he
  exact (by decide : ([0] : List UInt64) ≠ [1]) e

/-- A hidden boundary can precede an arbitrary public computation when
the absorber writes a payload-independent frame. This includes the
redacted (unprovisioned) mode and equal masked payloads. -/
theorem hidden_boundary_lockstep {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {L R D : List (BindEntry S)} {p q : Nat} {a b : Ty S}
    (holder : CommitHolder) (tag : UInt64) (sp : SplitCtx L R D)
    (rhs : Expr S Φ L a .hid)
    (k : Term S Φ (⟨.downPos a,.omega,.hid⟩ :: R) p q b .pub)
    (hs : publicEffects k = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (st : MachineState)
    (hm : ∀ x y : a.denote,
      st.blindCommit tag (p + st.phaseOffset) holder (a.encodeWords x) (st.padTape st.blindNonce) =
      st.blindCommit tag (p + st.phaseOffset) holder (a.encodeWords y) (st.padTape st.blindNonce)) :
    let t := Term.shiftCommit holder tag .omega ⟨by decide, by decide⟩ sp rhs k
    evalSem φ δ st t = evalSem ψ ε st t := by
  intro t
  let cell := fun x => mkEntryVal (ty := .downPos a) (sec := .hid)
    .omega (⟨x,p + st.phaseOffset⟩ : CommittedCell a.denote)
  have h := evalSem_isIfcSafe_pub_noninterference k hs φ ψ hp
    (.cons (cell (evalExpr φ (splitDeltaEnv sp δ).1 rhs)) (splitDeltaEnv sp δ).2)
    (.cons (cell (evalExpr ψ (splitDeltaEnv sp ε).1 rhs)) (splitDeltaEnv sp ε).2)
    (splitDeltaEnv_pub_eq sp δ ε hd).2
  dsimp only [t,evalSem]
  simp only [show (SecrecyLabel.hid == .pub && holder == .localProver) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hm _ (evalExpr ψ (splitDeltaEnv sp ε).1 rhs)]
  dsimp only [cell] at h
  rw [h]

theorem redacted_boundary_witness (tag : UInt64) (p : Nat) (holder : CommitHolder)
    (xs ys : List UInt64) :
    defaultBlindCommit tag p holder xs none = defaultBlindCommit tag p holder ys none ∧
    defaultBlindCommit tag p holder xs none = [tag,UInt64.ofNat p,holder.tagWord,0] :=
  ⟨rfl,rfl⟩

/-- Runtime observation forgets private state but includes the transcript
even on a trap. The unrestricted view retains the full machine state. -/
@[expose] def observePhase {α : Type} (ph : UnifiedPhase) (out : StepOutcome α) :
    Option α × List UInt64 × Option MachineState :=
  let (v, st) := match out with
    | .ok x st => (some x, st)
    | .trapped _ st => (none, st)
  (v, st.transcript, if ph.toCorePhaseEnv.pubView then none else some st)

theorem public_observation {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {D : List (BindEntry S)} {p q : Nat} {a : Ty S}
    (e : Term S Φ D p q a .pub) (he : publicEffects e = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (ph : UnifiedPhase) (h : ph.publicOnly = true) :
    observePhase ph (evalSem φ δ st e).1 =
      observePhase runtimePhase (evalSem ψ ε st e).1 ∧
    (observePhase ph (evalSem φ δ st e).1).2.2 = none := by
  rw [evalSem_isIfcSafe_pub_noninterference e he φ ψ hp δ ε hd st]
  cases (evalSem ψ ε st e).1 <;>
    simp [observePhase, UnifiedPhase.toCorePhaseEnv, h, runtimePhase]
section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D L R F T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}

/-- Retain the source witness under the ambient phase marker alongside
the physical execution. Only the second component is machine data. -/
@[expose] def observeZeroEntry {B : Type} (phase : PhaseEnv) (a : Ty S) (s : SecrecyLabel)
    (run : EntryDenote ⟨a,.zero,s⟩ → B) (v : a.denote) :
    ErasedModal (ErasedPhase phase) a.denote × B :=
  (liftErased v, run (mkEntryVal (ty := a) (sec := s) .zero v))

/-- Even a client that receives the marked witness alongside the result
cannot distinguish the inputs at runtime. With a phase token the
witness can be recovered, so the same observation is injective. -/
theorem zeroGrade_phase_separation {B : Type} (a : Ty S) (s : SecrecyLabel)
    (run : EntryDenote ⟨a,.zero,s⟩ → B) (v₁ v₂ : a.denote) :
    let obs := fun phase => observeZeroEntry phase a s run
    obs PhaseEnv.runtime v₁ = obs PhaseEnv.runtime v₂ ∧
    ∀ phase, ErasedPhase phase → (obs phase v₁ = obs phase v₂ ↔ v₁ = v₂) := by
  intro obs
  constructor
  · exact erased_runtime_noninterference (fun marked => (marked, run ())) v₁ v₂
  · intro phase h
    exact ⟨fun he => congrFun (congrArg ErasedModal.unmark (congrArg Prod.fst he)) h, congrArg (obs phase)⟩

/-- Execution analogue of Theocharis–Brady Theorem 27 at any position
in Δ. Distinct inputs to mkEntryVal become unit in the physical slot.
Whole-run equality covers traps, observations and transcript writes. -/
theorem zeroGrade_deltaEnv_evalSem_noninterference {p q : Nat}
    (e : Term S Φ (L ++ ⟨a,.zero,s⟩ :: R) p q b .pub)
    (φ : PhiEnv Φ) (left : DeltaEnv L) (right : DeltaEnv R) (st : MachineState)
    (v₁ v₂ : a.denote) :
    let run := fun v => evalSem φ (appendDeltaEnv left
      (.cons (mkEntryVal (ty := a) (sec := s) .zero v) right)) st e
    run v₁ = run v₂ ∧
    ∀ x y st₁ st₂, (run v₁).1 = .ok x st₁ → (run v₂).1 = .ok y st₂ →
      x = y ∧ st₁.transcript = st₂.transcript := by
  intro run
  have same : run v₁ = run v₂ := congrArg Prod.snd
    (zeroGrade_phase_separation a s (fun slot =>
      evalSem φ (appendDeltaEnv left (.cons slot right)) st e) v₁ v₂).1
  refine ⟨same, ?_⟩
  intro x y st₁ st₂ hx hy
  rw [same, hy] at hx
  cases hx
  exact ⟨rfl,rfl⟩

/-- A live public input precedes the erased secret. The commitment both
returns the public input and appends its encoding to the transcript. -/
theorem zeroGrade_deltaEnv_evalSem_noninterference_witness :
    let L : List (BindEntry stdAlgSig) := [⟨.bool,.linExact,.pub⟩]
    let e : Term stdAlgSig [] (L ++ [⟨.bool,.zero,.hid⟩]) 0 0 .bool .pub :=
      .shiftCommit (secA := .pub) .localProver 7 .linExact ⟨by decide,by decide⟩
        (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
          (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil))
        (.deltaVar (.here (by decide) rfl (.cons rfl .nil)))
        (.ret (Nat.le_refl 0)
          (.readCommitted (.deltaVar (.here (by decide) rfl (.cons rfl (.cons rfl .nil))))))
    ∀ (st : MachineState) (x : Bool),
      let run := fun v : Bool => evalSem .nil
        (appendDeltaEnv (Δ₁ := L) (.cons x .nil)
          (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .bool) (sec := .hid) .zero v) .nil)) st e
      let obs := observeZeroEntry (S := stdAlgSig) topPhase.toCorePhaseEnv .bool .hid
        (fun slot => evalSem .nil (appendDeltaEnv (Δ₁ := L) (.cons x .nil)
          (.cons (e := ⟨.bool,.zero,.hid⟩) slot .nil)) st e)
      obs true ≠ obs false ∧ run true = run false ∧ (run true).1 = .ok x
        { st with transcript := st.transcript ++
            (7 :: UInt64.ofNat (0 + st.phaseOffset) :: (Ty.bool (Sig := stdAlgSig)).encodeWords x) } := by
  intro L e st x run obs
  have distinct : obs true ≠ obs false := by
    intro he
    have eq := congrFun (congrArg ErasedModal.unmark (congrArg Prod.fst he))
      (show ErasedPhase topPhase.toCorePhaseEnv from rfl)
    exact Bool.noConfusion (show true = false from eq)
  exact ⟨distinct,
    (zeroGrade_deltaEnv_evalSem_noninterference (L := L) (R := []) (a := .bool)
      (s := .hid) e .nil (.cons x .nil) .nil st true false).1, rfl⟩

end

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel} {g : FIPGrade}

/-- The runtime cost measure hides proof-relevant witnesses, while
retaining degree in the circuit state that is threaded across binders. -/
theorem circuit_seq_monoid (x y z : CircuitMetrics) (hx : 1 ≤ x.maxDegree) :
    CircuitMetrics.seq CircuitMetrics.zero x = x ∧
    CircuitMetrics.seq x CircuitMetrics.zero = x ∧
    CircuitMetrics.seq (CircuitMetrics.seq x y) z =
      CircuitMetrics.seq x (CircuitMetrics.seq y z) := by
  cases x
  simp only [CircuitMetrics.zero, CircuitMetrics.seq, Nat.zero_add, Nat.add_zero,
    Nat.max_eq_right hx, Nat.max_eq_left hx, Nat.add_assoc, Nat.max_assoc, and_self]

/-- Two forces of one negative wire. In the strict variant both reads
refer to the same committed cell. -/
theorem sharing_pullback (r : S.Regime) (w : S.Carrier r)
    (x : Expr S Φ [] (.alg r) .pub) (φ : PhiEnv Φ) (st : MachineState) (p : Nat) :
    let v := Expr.virtPullbackLin w (.virtLift 1 x)
    let need : Term S Φ [] p p (.prod (.alg r) (.alg r)) .pub :=
      .letNeed .omega ⟨by decide, by rfl⟩ .nil v
        (.ret (Nat.le_refl p) (.pair
          (.cons (g₁ := .lin) (g₂ := .lin) (by decide) (by decide) .nil)
          (.forceVirt (.deltaVar (.here (by decide) rfl .nil)))
          (.forceVirt (.deltaVar (.here (by decide) rfl .nil)))))
    let strict : Term S Φ [] p p (.prod (.alg r) (.alg r)) .pub :=
      .shiftCommit .localProver 7 .omega ⟨by decide,by decide⟩ .nil v
        (.ret (Nat.le_refl p) (.pair
          (.cons (g₁ := .lin) (g₂ := .lin) (by decide) (by decide) .nil)
          (.forceVirt (.readCommitted (.deltaVar (.here (by decide) rfl .nil))))
          (.forceVirt (.readCommitted (.deltaVar (.here (by decide) rfl .nil))))))
    let value := (S.ring r).mul w (evalExpr φ .nil x)
    (costStaticCircuit need).committedCells = 0 ∧
    (costStaticCircuit strict).committedCells = 1 ∧
    (evalSem φ .nil st need).1 = .ok (value,value) st ∧
    (evalSem φ .nil st strict).1 = .ok (value,value)
      { st with transcript := st.transcript ++
        (7 :: UInt64.ofNat (p + st.phaseOffset) :: (Ty.upNeg (Sig := S) r).encodeWords (evalExpr φ .nil v)) } :=
  ⟨rfl,rfl,rfl,rfl⟩
end

/-- The cache contains the value of the checked term, even when it was
obtained from an observation-producing computation. A trap caches failure. -/
theorem checked_slot_twice (A : HomoiconicArena) (st : MachineState)
    (slots : Array ArenaSlot) (h : CamHandle)
    (t : ArenaWordTerm) (run : MachineState → ArenaRun)
    (hc : checkHomoiconicArena A = some slots) (hs : closedArenaSlot slots h = some (t,run)) :
    let v := match (evalSem .nil .nil st t).1 with
      | .ok w _ => some w
      | .trapped _ _ => none
    forceSlot A st h none [h,h] = ([v,v],1) ∧ forceSlot A st h none [] = ([],0) := by
  obtain ⟨he,ha⟩ := checkHomoiconicArena_sound st hc hs
  rw [he]
  cases hr : run st with
  | mk out obs =>
    cases out <;> simp [forceSlot, evalHomoiconicArena, ha, hr]

theorem calf_phase_change {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {D : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D p q a s) :
    let run := projectCalfTerm runtimePhase φ δ st t
    let beh := projectCalfTerm { runtimePhase with behaviorOnly := true } φ δ st t
    run.behavior = beh.behavior ∧ run.dynamicWcet = some (costDynamicWcet t) ∧
    run.staticCircuit = some (costStaticCircuit t) ∧ beh.dynamicWcet = none ∧
    beh.staticCircuit = none := by
  obtain ⟨hb,hr⟩ := behavior_forgets_costs φ δ st t
  simp only [hr,hb,and_self]

theorem phase_refinement_witness :
    PhaseLe botPhase topPhase ∧
    projectModeFlow runtimePhase .L .K = true ∧
    (∀ x y : ErasedPhase topPhase.toCorePhaseEnv, x = y) :=
  ⟨phaseLe_trans (phaseLe_bot runtimePhase) (phaseLe_top runtimePhase),
   projectModeFlow_monotone (phaseLe_bot runtimePhase) .L .K rfl,
   erasedPhase_subsingleton _⟩

/-- A hidden right-hand side is never demanded. Changing it leaves both
the public output and the public commitment to the constant unchanged. -/
@[expose] def publicClient : Term stdAlgSig [(.bool,.hid)] [] 0 0 .bool .pub :=
  .letNeed (secA := .hid) .omega ⟨by decide, by rfl⟩ .nil (.phiVar (.here rfl) .nil)
    (.shiftCommit (secA := .pub) .localProver 8 .linExact ⟨by decide,by decide⟩
      (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
      (.litBool true (.cons rfl .nil))
      (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) rfl (.cons rfl .nil))))))

theorem publicClient_result (b : Bool) (st : MachineState) :
    (evalSem (Φ := [(.bool,.hid)]) (Sig := stdAlgSig) (.cons b .nil) .nil st publicClient).1 =
      .ok true { st with transcript := st.transcript ++
        (8 :: UInt64.ofNat (0 + st.phaseOffset) :: (Ty.bool (Sig := stdAlgSig)).encodeWords true) } :=
  rfl

theorem publicClient_witness :
    publicEffects publicClient = true ∧
    ∀ st, evalSem (Φ := [(.bool,.hid)]) (Sig := stdAlgSig) (.cons true .nil) .nil st publicClient =
        evalSem (Φ := [(.bool,.hid)]) (Sig := stdAlgSig) (.cons false .nil) .nil st publicClient ∧
      (observePhase runtimePhase (evalSem (Φ := [(.bool,.hid)]) (Sig := stdAlgSig) (.cons true .nil) .nil st publicClient).1).2.2 = none := by
  refine ⟨rfl, fun st => ?_⟩
  let φ : PhiEnv (Sig := stdAlgSig) [(.bool,.hid)] := .cons true .nil
  let ψ : PhiEnv (Sig := stdAlgSig) [(.bool,.hid)] := .cons false .nil
  exact ⟨(pureTerm_pub_phase_noninterference publicClient rfl φ ψ trivial .nil .nil trivial st).1,
    (public_observation publicClient rfl φ ψ trivial .nil .nil trivial st runtimePhase rfl).2⟩

theorem letNeed_beta_witness :
    let arg : Expr stdAlgSig [] [] .bool .pub := .litBool true .nil
    let e : Expr stdAlgSig [] [⟨.bool,.uniq,.pub⟩] .bool .pub :=
      .deltaVar (.here (by decide) rfl .nil)
    ∀ st, evalSem .nil .nil st (.letNeed .uniq ⟨by decide, by rfl⟩ .nil arg
      (.ret (Nat.le_refl 0) e)) = evalSem .nil .nil st (.ret (Nat.le_refl 0)
        (substDeltaHead (u := .one) arg e (by unfold e; decide) .nil)) := by
  intro arg e st
  have h := letNeed_beta (g := .uniq) .nil .nil st 0 ⟨by decide,by rfl⟩ .nil arg e (by unfold e; decide)
  exact h

theorem checked_slot_twice_witness :
    let A : HomoiconicArena :=
      ⟨#[.opNode (.kernel (.Prim64 (.lit 11))) [] 1 false], #[], #[], ∅⟩
    let h := CamHandle.ofNat 0
    ∀ st, forceSlot A st h none [h,h] = ([some 11#64,some 11#64],1) ∧
      forceSlot A st h none [] = ([],0) := by
  intro A h st
  exact checked_slot_twice A st #[.word (.literal 11#64)] h
    (.ret (Nat.le_refl 0) (.litWord 11#64 .nil))
    (fun s => (.ok 11#64 s, .empty)) rfl rfl

theorem hidden_boundary_lockstep_witness :
    let Φ : List (Ty stdAlgSig × SecrecyLabel) := [(.bool,.hid)]
    let x : Expr stdAlgSig Φ [] .bool .hid := .phiVar (.here rfl) .nil
    let k : Term stdAlgSig Φ [⟨.downPos .bool,.omega,.hid⟩] 0 0 .unit .pub :=
      .ret (Nat.le_refl 0) (.litUnit (.cons rfl .nil))
    let t := Term.shiftCommit .localProver 5 .omega ⟨by decide,by decide⟩ .nil x k
    ∀ st : MachineState,
      let s := { st with blindCommit := defaultBlindCommit, padTape := fun _ => none }
      evalSem (Φ := Φ) (.cons true .nil) .nil s t =
        evalSem (Φ := Φ) (.cons false .nil) .nil s t := by
  intro Φ x k t st s
  exact hidden_boundary_lockstep .localProver 5 .nil x k rfl
    (.cons true .nil) (.cons false .nil) trivial .nil .nil trivial s (fun _ _ => rfl)

end Aurora.Meta.PolarizedMetatheory
end
