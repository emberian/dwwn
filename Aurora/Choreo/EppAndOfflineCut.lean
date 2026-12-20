module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.ProtocolAndRbrTree

public section

namespace Aurora.Choreo

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## Oracle erasure on protocols and transcripts -/

@[expose] def toPlainSpec : OracleProtocolSpec → ProtocolSpec
  | .pure () => .pure ()
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toPlainSpec (next x)
  | .liftBind (.oracle X _) next => .liftBind (.message X) fun _ => toPlainSpec (next ())
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun () => toPlainSpec (next ())

@[expose] def toPlainTranscript :
    (p : OracleProtocolSpec) → FullTranscript .oracle p → FullTranscript .plain (toPlainSpec p)
  | .pure (), () => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next x) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next ()) tr⟩
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ => ⟨ch, toPlainTranscript (next ()) tr⟩

@[expose] def ofPlainTranscript :
    (p : OracleProtocolSpec) → FullTranscript .plain (toPlainSpec p) → FullTranscript .oracle p
  | .pure (), () => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next x) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next ()) tr⟩
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ => ⟨ch, ofPlainTranscript (next ()) tr⟩

theorem toPlainTranscript_ofPlainTranscript :
    (p : OracleProtocolSpec) → (tr : FullTranscript .plain (toPlainSpec p)) →
    toPlainTranscript p (ofPlainTranscript p tr) = tr
  | .pure (), () => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next x) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next ()) tr)
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ =>
      congrArg (Sigma.mk ch) (toPlainTranscript_ofPlainTranscript (next ()) tr)

theorem ofPlainTranscript_toPlainTranscript :
    (p : OracleProtocolSpec) → (tr : FullTranscript .oracle p) →
    ofPlainTranscript p (toPlainTranscript p tr) = tr
  | .pure (), () => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next x) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next ()) tr)
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ =>
      congrArg (Sigma.mk ch) (ofPlainTranscript_toPlainTranscript (next ()) tr)

/-! ## Public evaluation and verification -/

namespace Public

/-- Evaluate a public choreography, accumulating verifier checks, `Aurora.Core.Syntax.CircuitMetrics`,
and output `(StmtOut × Out.Data)` without any dummy wire-0 statements. -/
@[expose] def eval : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {StmtOut : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Public m c R Out StmtOut p → c.bundle.Data → FullTranscript m p →
    List VerifierCheck × CircuitMetrics × StmtOut × Out.Data
  | _, _, _, _, _, _, _, C, S, .finish out decision, d, () =>
      let ev := decision.eval C S d
      (ev.1, ev.2.1, ev.2.2, out.f d)
  | .plain, _, _, _, _, _, _, C, S, .send _ k, d, ⟨x, tr⟩ =>
      let ev := (k x).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .oracle, _, _, _, _, _, _, C, S, .send _ k, d, ⟨x, tr⟩ =>
      let ev := (k x).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .oracle, c, _, _, _, _, _, C, S, .sendOracle X I k, d, ⟨x, tr⟩ =>
      let ev := (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval C S (d, x) tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .plain, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      let ev := (k ch).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 } ev.2.1, ev.2.2)
  | .oracle, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      let ev := (k ch).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 } ev.2.1, ev.2.2)
  | _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr =>
      let ev₁ := prog.eval C S d
      let ev₂ := (k ev₁.2.2).eval C S d tr
      (ev₁.1 ++ ev₂.1, CircuitMetrics.seq ev₁.2.1 ev₂.2.1, ev₂.2.2)

@[expose] def verify {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : Public m c R Out StmtOut p) (d : c.bundle.Data) (tr : FullTranscript m p) :
    Option (StmtOut × Out.Data) :=
  let ev := s.eval C S d tr
  if ev.1.all VerifierCheck.holds then some ev.2.2 else none

end Public

namespace Choreo

@[expose] def check {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : m.Tree} (name : String) (ok : Bool)
    (k : Choreo m c R Out P Q StmtOut p) : Choreo m c R Out P Q StmtOut p :=
  .verifierRun (VerifierComp.check name ok) fun () => k

@[expose] def mapBundle : {m : Mode} → {c c' : OracleScope} → {R : Type} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → OracleMap c'.bundle c.bundle →
    Choreo m c' R Out P Q StmtOut p
  | _, _, _, _, _, _, _, _, _, .finish out decision, m =>
      .finish (out.comp m) (decision.mapBundle m)
  | _, _, _, _, _, _, _, _, _, .send X msg k, m =>
      .send X (fun p d' => msg p (m.f d')) fun x => (k x).mapBundle m
  | .oracle, c, c', _, _, _, _, _, _, .sendOracle X I msg k, m =>
      .sendOracle X I (fun p d' => msg p (m.f d')) fun _ =>
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))).mapBundle
          (c' := .extend c' (OracleBundle.of X I))
          (m.par (OracleMap.id (OracleBundle.of X I)))
  | _, _, _, _, _, _, _, _, _, .challenge C k, m =>
      .challenge C fun ch => (k ch).mapBundle m
  | _, _, _, _, _, _, _, _, _, .proverUpdate step k, m =>
      .proverUpdate (fun p d' => step p (m.f d')) (k.mapBundle m)
  | _, _, _, _, _, _, _, _, _, .verifierRun prog k, m =>
      .verifierRun (prog.mapBundle m) fun a => (k a).mapBundle m

@[expose] def toPublic : {m : Mode} → {c : OracleScope} → {R : Type} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → Public m c R Out StmtOut p
  | _, _, _, _, _, _, _, _, .finish out decision => .finish out decision
  | _, _, _, _, _, _, _, _, .send X _ k => .send X fun x => (k x).toPublic
  | _, _, _, _, _, _, _, _, .sendOracle X I _ k => .sendOracle X I fun h => (k h).toPublic
  | _, _, _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).toPublic
  | _, _, _, _, _, _, _, _, .proverUpdate _ k => k.toPublic
  | _, _, _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).toPublic

@[expose] def eval : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Choreo m c R Out P Q StmtOut p → c.bundle.Data → FullTranscript m p →
    List VerifierCheck × StmtOut × Out.Data
  | _, _, _, _, _, _, _, _, _, C, S, .finish out decision, d, () =>
      let ev := decision.eval C S d
      (ev.1, ev.2.2, out.f d)
  | .plain, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval C S d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval C S d tr
  | .oracle, c, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval C S (d, x) tr
  | .plain, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval C S d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval C S d tr
  | _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, d, tr => k.eval C S d tr
  | _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr =>
      let ev₁ := prog.eval C S d
      let ev₂ := (k ev₁.2.2).eval C S d tr
      (ev₁.1 ++ ev₂.1, ev₂.2)

theorem eval_toPublic : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (d : c.bundle.Data) → (tr : FullTranscript m p) →
    (s.toPublic.eval C S d tr).1 = (s.eval C S d tr).1 ∧
    (s.toPublic.eval C S d tr).2.2 = (s.eval C S d tr).2
  | _, _, _, _, _, _, _, _, _, _, _, .finish _ _, _, () => ⟨rfl, rfl⟩
  | .plain, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic C S (k x) d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic C S (k x) d tr
  | .oracle, c, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_toPublic C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_toPublic C S (k ch) d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_toPublic C S (k ch) d tr
  | _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, d, tr => eval_toPublic C S k d tr
  | _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr => by
      have ih := eval_toPublic C S (k (prog.eval C S d).2.2) d tr
      dsimp only [toPublic, Public.eval, eval]
      exact ⟨congrArg (_ ++ ·) ih.1, ih.2⟩

@[expose] def verify {m : Mode} {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo m (.base In) R Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : FullTranscript m p) :
    Option (StmtOut × Out.Data) :=
  (s stmt).toPublic.verify C S inData tr

theorem verifier_eq_of_toPublic_eq {m : Mode} {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q P' Q' StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s₁ : StmtIn → Choreo m (.base In) R Out P Q StmtOut p)
    (s₂ : StmtIn → Choreo m (.base In) R Out P' Q' StmtOut p)
    (hPub : ∀ x, (s₁ x).toPublic = (s₂ x).toPublic) :
    verify C S s₁ = verify C S s₂ := by
  funext stmt inData tr
  unfold verify
  rw [hPub stmt]

/-! ## Sequential Composition (`bind`), Countdown `repeatDown`, EPP, & Definitional `erase` -/

@[expose] def bind {m : Mode} {c : OracleScope} {R : Type} {Mid Out : OracleBundle}
    {P Q W StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c R Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) R Out Q W StmtOut p₂) :
    Choreo m c R Out P W StmtOut (p₁.append p₂) :=
  match m, c, P, p₁, s₁ with
  | _, _, _, _, .finish out decision =>
      .verifierRun decision fun mid => (s₂ mid).mapBundle out
  | .plain, _, _, _, .send X msg k =>
      .send X msg fun x => (k x).bind s₂
  | .oracle, _, _, _, .send X msg k =>
      .send X msg fun x => (k x).bind s₂
  | .oracle, _, _, _, .sendOracle X I msg k =>
      .sendOracle X I msg fun h => (k h).bind s₂
  | .plain, _, _, _, .challenge C k =>
      .challenge C fun ch => (k ch).bind s₂
  | .oracle, _, _, _, .challenge C k =>
      .challenge C fun ch => (k ch).bind s₂
  | _, _, _, _, .proverUpdate step k =>
      .proverUpdate step (k.bind s₂)
  | _, _, _, _, .verifierRun prog k =>
      .verifierRun prog fun a => (k a).bind s₂

@[expose] def repeatDownTree {m : Mode} (roundTree : Nat → m.Tree) : Nat → m.Tree
  | 0 => .pure ()
  | k + 1 => (roundTree k).append (repeatDownTree roundTree k)

@[expose] def repeatDown {m : Mode} {B : OracleBundle} {R P Stmt : Type}
    {roundTree : Nat → m.Tree}
    (step : (k : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (roundTree k)) :
    (n : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (repeatDownTree roundTree n)
  | 0, st => .finish (OracleMap.id B) (.pure st)
  | k + 1, st => (step k st).bind (repeatDown step k)

theorem repeatDown_succ_eq {m : Mode} {B : OracleBundle} {R P Stmt : Type}
    {roundTree : Nat → m.Tree}
    (step : (k : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (roundTree k))
    (k : Nat) (st : Stmt) :
    repeatDown step (k + 1) st = (step k st).bind (repeatDown step k) ∧
    repeatDown step 0 st = .finish (OracleMap.id B) (.pure st) :=
  ⟨rfl, rfl⟩

@[expose] def execPlainEndpoint {OutVal Q : Type} :
    {p : ProtocolSpec} →
    ProverEndpoint OutVal Q .plain p → ChallengeSupply .plain p →
    FullTranscript .plain p × (OutVal × Q)
  | .pure (), res, () => ((), res)
  | .liftBind (.message _) _, ⟨x, k⟩, cs =>
      let ep := execPlainEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.challenge _) _, k, ⟨ch, cs⟩ =>
      let ep := execPlainEndpoint (k ch) cs
      (⟨ch, ep.1⟩, ep.2)

@[expose] def execOracleEndpoint {OutVal Q : Type} :
    {p : OracleProtocolSpec} →
    ProverEndpoint OutVal Q .oracle p → ChallengeSupply .oracle p →
    FullTranscript .oracle p × (OutVal × Q)
  | .pure (), res, () => ((), res)
  | .liftBind (.message _) _, ⟨x, k⟩, cs =>
      let ep := execOracleEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.oracle _ _) _, ⟨x, k⟩, cs =>
      let ep := execOracleEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.challenge _) _, k, ⟨ch, cs⟩ =>
      let ep := execOracleEndpoint (k ch) cs
      (⟨ch, ep.1⟩, ep.2)

@[expose] def execProverEndpoint {OutVal Q : Type} :
    {m : Mode} → {p : m.Tree} →
    ProverEndpoint OutVal Q m p → ChallengeSupply m p →
    FullTranscript m p × (OutVal × Q)
  | .plain, _, prov, cs => execPlainEndpoint prov cs
  | .oracle, _, prov, cs => execOracleEndpoint prov cs

@[expose] def runEndpoints {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (prov : ProverEndpoint (StmtOut × Out.Data) Q m p)
    (pub : Public m c R Out StmtOut p)
    (d : c.bundle.Data) (chals : ChallengeSupply m p) :
    RunOutcome m p StmtOut Out.Data Q :=
  let ep := execProverEndpoint prov chals
  { transcript := ep.1, proverOut := ep.2, verdict := pub.verify C S d ep.1 }

private theorem epp_aux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] → {P : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) →
    (okSoFar : Bool) → (chals : ChallengeSupply m p) →
    (let ep := execProverEndpoint (s.toProver C S pState d) chals
     let ev := s.toPublic.eval C S d ep.1
     ({ transcript := ep.1
        proverOut  := ep.2
        verdict    := if okSoFar && ev.1.all VerifierCheck.holds then some ev.2.2 else none } :
       RunOutcome m p StmtOut Out.Data Q)) =
    s.jointRunAux C S pState d okSoFar chals
  | m, _, _, _, _, _, _, _, .finish _ _, _, _, _, () => by
      cases m <;> rfl
  | .plain, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k x) p' d okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execPlainEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .oracle, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k x) p' d okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .oracle, c, _, _, _, _, C, S, .sendOracle X I msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p' (d, x)
        okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .plain, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ => by
      have ih := epp_aux C S (k ch) pState d okSoFar chals
      dsimp only [toProver, toPublic, jointRunAux, execProverEndpoint, execPlainEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
  | .oracle, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ => by
      have ih := epp_aux C S (k ch) pState d okSoFar chals
      dsimp only [toProver, toPublic, jointRunAux, execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
  | _, _, _, _, _, _, C, S, .proverUpdate step k, pState, d, okSoFar, chals =>
      epp_aux C S k (step pState d) d okSoFar chals
  | _, _, _, _, _, _, C, S, .verifierRun prog k, pState, d, okSoFar, chals => by
      have ih := epp_aux C S (k (prog.eval C S d).2.2) pState d
        (okSoFar && (prog.eval C S d).1.all VerifierCheck.holds) chals
      dsimp only [toProver, toPublic, jointRunAux, Public.eval]
      rw [← ih]
      simp only [List.all_append, Bool.and_assoc]

/-- **Unconditional Endpoint Projection Theorem (`epp_runEndpoints_eq_jointRun`).** -/
theorem epp_runEndpoints_eq_jointRun
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : Choreo m c R Out P Q StmtOut p) (wit : P) (d : c.bundle.Data)
    (chals : ChallengeSupply m p) :
    runEndpoints C S (s.toProver C S wit d) s.toPublic d chals = s.jointRun C S wit d chals := by
  have h := epp_aux C S s wit d true chals
  unfold runEndpoints Public.verify jointRun
  dsimp only at h ⊢
  rw [Bool.true_and] at h
  exact h

@[expose] def emitPlainChecks {R P Q α : Type} {p : ProtocolSpec} :
    List VerifierCheck → PlainChoreo R P Q α p → PlainChoreo R P Q α p
  | [], k => k
  | chk :: cs, k => check chk.name chk.holds (emitPlainChecks cs k)

theorem eval_emitPlainChecks {R P Q α : Type} [DecidableEq R] {p : ProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (cs : List VerifierCheck) (k : PlainChoreo R P Q α p) (tr : FullTranscript .plain p) :
    (emitPlainChecks cs k).eval C S () tr =
      let ev := k.eval C S () tr
      (cs ++ ev.1, ev.2) := by
  induction cs with
  | nil => rfl
  | cons chk rest ih =>
      dsimp only [emitPlainChecks, check, eval, VerifierComp.check, VerifierComp.eval]
      rw [ih]
      cases chk
      rfl

@[expose, reducible] def EraseAuxType (c : OracleScope) (R : Type) (Out : OracleBundle)
    (P Q StmtOut : Type) : (m : Mode) → m.Tree → Type 1
  | .plain, _ => PUnit.{2}
  | .oracle, p => c.bundle.Data → PlainChoreo R P Q (StmtOut × Out.Data) (toPlainSpec p)

@[expose] def eraseAux {R : Type} [DecidableEq R] {Out : OracleBundle} {P Q StmtOut : Type}
    (C : CommRingModel R) (S : AlgebraicStreams R) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → EraseAuxType c R Out P Q StmtOut m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish out decision => fun d =>
      let ev := decision.eval C S d
      emitPlainChecks ev.1 (.finish (OracleMap.id .empty) (.pure (ev.2.2, out.f d)))
  | .oracle, _, _, .send X msg k => fun d =>
      .send X (fun pState _ => msg pState d) fun x => eraseAux C S (k x) d
  | .oracle, c, _, .sendOracle X I msg k => fun d =>
      .send X (fun pState _ => Prod.casesOn (msg pState d) fun x p' => ⟨x, p'⟩) fun x =>
        eraseAux C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x)
  | .oracle, _, _, .challenge Ch k => fun d =>
      .challenge Ch fun ch => eraseAux C S (k ch) d
  | .oracle, _, _, .proverUpdate step k => fun d =>
      .proverUpdate (fun pState _ => step pState d) (eraseAux C S k d)
  | .oracle, _, _, .verifierRun prog k => fun d =>
      let ev := prog.eval C S d
      emitPlainChecks ev.1 (eraseAux C S (k ev.2.2) d)

@[expose] def erase {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo .oracle (.base In) R Out P Q StmtOut p) :
    (StmtIn × In.Data) → PlainChoreo R P Q (StmtOut × Out.Data) (toPlainSpec p) :=
  fun (stmt, inData) => (s stmt).eraseAux C S inData

private def EvalEraseProp {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Choreo m c R Out P Q StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (d : c.bundle.Data) (tr : FullTranscript .oracle p),
        (s.eraseAux C S d).eval C S () (toPlainTranscript p tr) =
          ((s.eval C S d tr).1, (s.eval C S d tr).2, ())

private theorem eval_eraseAux_prop {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    (s : Choreo m c R Out P Q StmtOut p) → EvalEraseProp C S Out P Q StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ _ => fun d () => by
      dsimp only [eraseAux, toPlainSpec, toPlainTranscript]
      rw [eval_emitPlainChecks]
      dsimp only [eval, VerifierComp.eval, OracleMap.id]
      rw [List.append_nil]
  | .oracle, _, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_eraseAux_prop C S (k x) d tr
  | .oracle, c, _, .sendOracle X I _ k => fun d ⟨x, tr⟩ =>
      eval_eraseAux_prop C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .oracle, _, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_eraseAux_prop C S (k ch) d tr
  | .oracle, _, _, .proverUpdate _ k => fun d tr => eval_eraseAux_prop C S k d tr
  | .oracle, _, _, .verifierRun prog k => fun d tr => by
      have ih := eval_eraseAux_prop C S (k (prog.eval C S d).2.2) d tr
      dsimp only [eraseAux, EvalEraseProp] at ih ⊢
      rw [eval_emitPlainChecks, ih]
      rfl

theorem eval_erase_eq {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo .oracle (.base In) R Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : FullTranscript .oracle p) :
    ((erase C S s (stmt, inData)).eval C S () (toPlainTranscript p tr)).1 =
      ((s stmt).eval C S inData tr).1 ∧
    ((erase C S s (stmt, inData)).eval C S () (toPlainTranscript p tr)).2.1 =
      ((s stmt).eval C S inData tr).2 := by
  have h := eval_eraseAux_prop C S (s stmt) inData tr
  unfold erase
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

end Choreo

/-! ## Lexical Challenge Scoping Causality and `pullWit` -/

/-- **Lexical Challenge Scoping Causality (`coin_order_causality`):**
A prover's first message in `send X msg (fun x => challenge C (k x))` cannot depend on the
subsequent challenge `c₁` vs `c₂`. -/
theorem coin_order_causality {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut X C : Type} {P' : X → Type} {rest : X → ProtocolSpec}
    (ring : CommRingModel R) (S : AlgebraicStreams R)
    (msg : P → c.bundle.Data → (x : X) × P' x)
    (k : (x : X) → C → Choreo .plain c R Out (P' x) Q StmtOut (rest x))
    (wit : P) (d : c.bundle.Data)
    (c₁ c₂ : C) (tailChals : (x : X) → Choreo.ChallengeSupply .plain (rest x)) :
    let script : Choreo .plain c R Out P Q StmtOut
        (Mode.message .plain X fun x => Mode.challenge .plain C (rest x)) :=
      .send X msg fun x => .challenge C (k x)
    (script.jointRun ring S wit d (fun x => ⟨c₁, tailChals x⟩)).transcript.1 =
    (script.jointRun ring S wit d (fun x => ⟨c₂, tailChals x⟩)).transcript.1 :=
  rfl

structure ExtractedChoreo (m : Mode) (In Out : OracleBundle) (R : Type) [DecidableEq R]
    (ring : CommRingModel R) (S : AlgebraicStreams R)
    (PIn POut : PresObj) (PState QState : Type) (p : m.Tree) where
  script  : PIn.Stmt → Choreo m (.base In) R Out PState QState POut.Stmt p
  pullWit : ∀ (a : PIn.Stmt) (inD : In.Data) (tr : FullTranscript m p)
              (b : POut.Stmt) (outD : Out.Data),
              Choreo.verify ring S script a inD tr = some (b, outD) →
              POut.Wit b → PIn.Wit a

private theorem eval_mapBundle_choreo :
    {m : Mode} → {c c' : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (om : OracleMap c'.bundle c.bundle) →
    (d' : c'.bundle.Data) → (tr : FullTranscript m p) →
    (s.mapBundle om).eval C S d' tr = s.eval C S (om.f d') tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .finish _ _, om, d', () => by
      simp only [Choreo.mapBundle, Choreo.eval, VerifierComp.eval_mapBundle, OracleMap.comp]
  | .plain, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k x) om d' tr
  | .oracle, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k x) om d' tr
  | .oracle, c, c', _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (c' := .extend c' (OracleBundle.of X I))
        (om.par (OracleMap.id (OracleBundle.of X I))) (d', x) tr
  | .plain, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, om, d', ⟨ch, tr⟩ =>
      eval_mapBundle_choreo C S (k ch) om d' tr
  | .oracle, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, om, d', ⟨ch, tr⟩ =>
      eval_mapBundle_choreo C S (k ch) om d' tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, om, d', tr =>
      eval_mapBundle_choreo C S k om d' tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, om, d', tr => by
      simp only [Choreo.mapBundle, Choreo.eval, VerifierComp.eval_mapBundle]
      exact congrArg (fun res => ((prog.eval C S (om.f d')).1 ++ res.1, res.2))
        (eval_mapBundle_choreo C S (k (prog.eval C S (om.f d')).2.2) om d' tr)

theorem eval_bind_choreo :
    {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Mid Out : OracleBundle} → {P Q W StmtMid StmtOut : Type} → {p₁ p₂ : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s₁ : Choreo m c R Mid P Q StmtMid p₁) →
    (s₂ : StmtMid → Choreo m (.base Mid) R Out Q W StmtOut p₂) →
    (d : c.bundle.Data) → (tr₁ : FullTranscript m p₁) → (tr₂ : FullTranscript m p₂) →
    (s₁.bind s₂).eval C S d (FullTranscript.append p₁ p₂ tr₁ tr₂) =
      let (cs₁, midS, midD) := s₁.eval C S d tr₁
      let (cs₂, outS, outD) := (s₂ midS).eval C S midD tr₂
      (cs₁ ++ cs₂, outS, outD)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .finish out decision, s₂, d, (), tr₂ => by
      dsimp only [Choreo.bind, FreeTree.append, FullTranscript.append, FreeTranscript.append,
        Choreo.eval]
      rw [eval_mapBundle_choreo C S (s₂ (decision.eval C S d).2.2) out d tr₂]
  | .plain, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k x) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k x) s₂ d tr₁ tr₂
  | .oracle, c, _, _, _, _, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) s₂ (d, x) tr₁ tr₂
  | .plain, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k ch) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k ch) s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, s₂, d, tr₁, tr₂ =>
      eval_bind_choreo C S k s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bind_choreo C S (k (prog.eval C S d).2.2) s₂ d tr₁ tr₂
      simp only [Choreo.bind, Choreo.eval, ih, List.append_assoc]

@[expose] def pullWit_choreo_bind {m : Mode} {In Mid Out : OracleBundle} {R : Type} [DecidableEq R]
    {ring : CommRingModel R} {S : AlgebraicStreams R}
    {PIn PMid POut : PresObj} {P Q W : Type} {p₁ p₂ : m.Tree}
    (e₁ : ExtractedChoreo m In Mid R ring S PIn PMid P Q p₁)
    (e₂ : ExtractedChoreo m Mid Out R ring S PMid POut Q W p₂)
    (a : PIn.Stmt) (inD : In.Data) (tr₁ : FullTranscript m p₁) (tr₂ : FullTranscript m p₂)
    (cOut : POut.Stmt) (outD : Out.Data)
    (hAcc : Choreo.verify ring S (fun x => (e₁.script x).bind e₂.script) a inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂) = some (cOut, outD))
    (wOut : POut.Wit cOut) : PIn.Wit a := by
  have h₁ := Choreo.eval_toPublic ring S ((e₁.script a).bind e₂.script) inD
    (FullTranscript.append p₁ p₂ tr₁ tr₂)
  have h₂ := eval_bind_choreo ring S (e₁.script a) e₂.script inD tr₁ tr₂
  cases hEv₁ : (e₁.script a).eval ring S inD tr₁ with
  | mk cs₁ midPair =>
    cases midPair with
    | mk midS midD =>
      cases hEv₂ : (e₂.script midS).eval ring S midD tr₂ with
      | mk cs₂ outPair =>
        cases outPair with
        | mk outS outDP =>
          rw [hEv₁] at h₂
          dsimp only at h₂
          rw [hEv₂] at h₂
          dsimp only at h₂
          have hPub₁ : (((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂)).1 = cs₁ ++ cs₂ :=
            h₁.1.trans (congrArg Prod.fst h₂)
          have hPub₂ : (((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂)).2.2 = (outS, outDP) :=
            h₁.2.trans (congrArg Prod.snd h₂)
          unfold Choreo.verify Public.verify at hAcc
          cases hPubFull : ((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂) with
          | mk pCs pRest =>
            cases pRest with
            | mk pMetrics pOut =>
              cases pOut with
              | mk pOutS pOutD =>
                rw [hPubFull] at hPub₁ hPub₂ hAcc
                dsimp only at hPub₁ hPub₂ hAcc
                rw [hPub₁, hPub₂] at hAcc
                cases hAll : (cs₁ ++ cs₂).all VerifierCheck.holds with
                | false =>
                    rw [hAll] at hAcc
                    cases hAcc
                | true =>
                    rw [hAll] at hAcc
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAcc
                    rw [List.all_append, Bool.and_eq_true] at hAll
                    have hV₁ : Choreo.verify ring S e₁.script a inD tr₁ = some (midS, midD) := by
                      unfold Choreo.verify Public.verify
                      have he₁ := Choreo.eval_toPublic ring S (e₁.script a) inD tr₁
                      dsimp only
                      rw [he₁.1, he₁.2, hEv₁]
                      dsimp only
                      rw [hAll.1]
                      rfl
                    have hV₂ : Choreo.verify ring S e₂.script midS midD tr₂ = some (cOut, outD) := by
                      unfold Choreo.verify Public.verify
                      have he₂ := Choreo.eval_toPublic ring S (e₂.script midS) midD tr₂
                      dsimp only
                      rw [he₂.1, he₂.2, hEv₂]
                      dsimp only
                      rw [hAll.2, hAcc.1, hAcc.2]
                      rfl
                    exact e₁.pullWit a inD tr₁ midS midD hV₁
                      (e₂.pullWit midS midD tr₂ cOut outD hV₂ wOut)

/-! ## Offline Data-Availability Cut Freezing (`freezeCutDA`) -/

/-- Project an offline sender choreography `s` and its parked co-dependent half-cut `pc` into an
open DA commitment record (`holder := .offlineDA`), stripping all private prover state via
`s.toPublic`, canonicalizing `pc` into length-framed `UInt64` DA commitment words, and checking
that the verified public statement's committed cut words (`stmtCutWords stmtOut`) equal `cutWords`. -/
@[expose] def freezeCutDA {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (stmtCutWords : StmtOut → List UInt64)
    (s : Choreo m c R Out P Q StmtOut p)
    (wit : P) (d : c.bundle.Data) (chals : Choreo.ChallengeSupply m p)
    (pc : PendingCutVal posA.denote negB.denote) :
    FrozenCutDARecord Sig posA negB m c R Out StmtOut p :=
  let outcome := s.jointRun C S wit d chals
  let expectedWords := (Ty.coCut posA negB).encodeWords pc
  let bound : Bool :=
    match outcome.verdict with
    | some (stmtOut, _) => decide (stmtCutWords stmtOut = expectedWords)
    | none => false
  { holder               := .offlineDA
    pendingCut           := pc
    cutWords             := expectedWords
    cutBoundInTranscript := bound
    publicScript         := s.toPublic
    transcript           := outcome.transcript
    verdict              := outcome.verdict }

/-- Counterparty re-verification of a `FrozenCutDARecord` checking BOTH public choreography
acceptance AND exact binding of `(Ty.coCut posA negB).encodeWords rec.pendingCut` into the
verified public statement/transcript words `stmtCutWords stmtOut`. -/
@[expose] def FrozenCutDARecord.verifyBound {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {StmtOut : Type} {p : m.Tree}
    (rec : FrozenCutDARecord Sig posA negB m c R Out StmtOut p)
    (C : CommRingModel R) (S : AlgebraicStreams R) (d : c.bundle.Data)
    (stmtCutWords : StmtOut → List UInt64) : Option (StmtOut × Out.Data) :=
  match rec.publicScript.verify C S d rec.transcript with
  | none => none
  | some (stmtOut, outD) =>
      let payloadWords := (Ty.coCut posA negB).encodeWords rec.pendingCut
      if stmtCutWords stmtOut == payloadWords && rec.cutWords == payloadWords then
        some (stmtOut, outD)
      else
        none

/-- Check whether an asynchronous counterparty plug `plugged : negB.denote` validly fills a
frozen DA commitment record (public choreography acceptance, transcript cut binding, AND negative
demand satisfaction). -/
@[expose] def FrozenCutDARecord.canCounterpartyFill {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut : Type} {p : m.Tree}
    (rec : FrozenCutDARecord Sig posA negB m c R Out StmtOut p) (plugged : negB.denote) : Bool :=
  rec.verdict.isSome && rec.cutBoundInTranscript && rec.pendingCut.satisfiesDemand plugged

/-- **Public Verifiability of `freezeCutDA` (`freezeCutDA_verdict_eq_public_verify`):**
A counterparty verifies a frozen DA record using solely `rec.publicScript` and `rec.transcript`
(with zero sender witness `wit : P`), obtaining the exact same verdict as the sender's `jointRun`
and certifying that `cutBoundInTranscript = true` implies `stmtCutWords stmtOut = encodeWords pc`. -/
theorem freezeCutDA_verdict_eq_public_verify {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (stmtCutWords : StmtOut → List UInt64)
    (s : Choreo m c R Out P Q StmtOut p)
    (wit : P) (d : c.bundle.Data) (chals : Choreo.ChallengeSupply m p)
    (pc : PendingCutVal posA.denote negB.denote) :
    let daRec := freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc
    daRec.verdict = daRec.publicScript.verify C S d daRec.transcript ∧
    daRec.holder = .offlineDA ∧
    daRec.cutWords = (Ty.coCut posA negB).encodeWords pc ∧
    (daRec.cutBoundInTranscript = true →
      ∃ stmtOut outD,
        daRec.publicScript.verify C S d daRec.transcript = some (stmtOut, outD) ∧
        stmtCutWords stmtOut = (Ty.coCut posA negB).encodeWords pc) := by
  have hEpp := Choreo.epp_runEndpoints_eq_jointRun C S s wit d chals
  have hVerd : (s.jointRun C S wit d chals).verdict =
      s.toPublic.verify C S d (s.jointRun C S wit d chals).transcript := by
    rw [← hEpp]; rfl
  dsimp only [freezeCutDA]
  refine ⟨hVerd, rfl, rfl, ?_⟩
  intro hBound
  rw [hVerd] at hBound
  cases hV : s.toPublic.verify C S d (s.jointRun C S wit d chals).transcript with
  | none => rw [hV] at hBound; cases hBound
  | some pair =>
      rcases pair with ⟨stmtOut, outD⟩
      rw [hV] at hBound
      exact ⟨stmtOut, outD, rfl, of_decide_eq_true hBound⟩

/-- **Asynchronous Counterparty Fill Soundness (`freezeCutDA_fill_sound`):**
When `canCounterpartyFill` accepts `plugged`, `pc.satisfiesDemand plugged = true`, public
choreography verification succeeds, AND `pc`'s encoded payload words are bound into the verified
public statement `stmtCutWords stmtOut`. -/
theorem freezeCutDA_fill_sound {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (stmtCutWords : StmtOut → List UInt64)
    (s : Choreo m c R Out P Q StmtOut p)
    (wit : P) (d : c.bundle.Data) (chals : Choreo.ChallengeSupply m p)
    (pc : PendingCutVal posA.denote negB.denote)
    (plugged : negB.denote)
    (hFill : (freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc).canCounterpartyFill
      plugged = true) :
    pc.satisfiesDemand plugged = true ∧
    ∃ stmtOut outD,
      s.toPublic.verify C S d
        (freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc).transcript =
        some (stmtOut, outD) ∧
      stmtCutWords stmtOut = (Ty.coCut posA negB).encodeWords pc := by
  have hVer := freezeCutDA_verdict_eq_public_verify (Sig := Sig) (posA := posA) (negB := negB)
    C S stmtCutWords s wit d chals pc
  unfold FrozenCutDARecord.canCounterpartyFill at hFill
  rw [Bool.and_eq_true, Bool.and_eq_true] at hFill
  exact ⟨hFill.2, hVer.2.2.2 hFill.1.2⟩

/-- **Tampered `PendingCutVal` Payload Rejection (`freezeCutDA_rejects_tampered_cut_payload`):**
If the verified public statement binds `stmtCutWords stmtOut = (Ty.coCut posA negB).encodeWords pc`,
then substituting any tampered `pc'` with distinct encoded words `(Ty.coCut posA negB).encodeWords pc' ≠
(Ty.coCut posA negB).encodeWords pc` is unconditionally rejected both by `freezeCutDA`
(`cutBoundInTranscript = false`, `canCounterpartyFill = false`) and by `FrozenCutDARecord.verifyBound`
(`= none`). -/
theorem freezeCutDA_rejects_tampered_cut_payload {Sig : AlgSig} {posA negB : Ty Sig}
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (stmtCutWords : StmtOut → List UInt64)
    (s : Choreo m c R Out P Q StmtOut p)
    (wit : P) (d : c.bundle.Data) (chals : Choreo.ChallengeSupply m p)
    (pc pc' : PendingCutVal posA.denote negB.denote)
    (stmtOut : StmtOut) (outD : Out.Data) (plugged : negB.denote)
    (hVerified : s.toPublic.verify C S d (s.jointRun C S wit d chals).transcript = some (stmtOut, outD))
    (hBoundPc : stmtCutWords stmtOut = (Ty.coCut posA negB).encodeWords pc)
    (hTampered : (Ty.coCut posA negB).encodeWords pc' ≠ (Ty.coCut posA negB).encodeWords pc) :
    let recBad := freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc'
    let recOrig := freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc
    recBad.cutBoundInTranscript = false ∧
    recBad.canCounterpartyFill plugged = false ∧
    ({ recOrig with pendingCut := pc' }).verifyBound C S d stmtCutWords = none := by
  have hEpp := Choreo.epp_runEndpoints_eq_jointRun C S s wit d chals
  have hVerdEq : (s.jointRun C S wit d chals).verdict =
      s.toPublic.verify C S d (s.jointRun C S wit d chals).transcript := by
    rw [← hEpp]; rfl
  have hVerd : (s.jointRun C S wit d chals).verdict = some (stmtOut, outD) :=
    hVerdEq.trans hVerified
  have hNe : stmtCutWords stmtOut ≠ (Ty.coCut posA negB).encodeWords pc' := by
    rw [hBoundPc]
    exact Ne.symm hTampered
  have hBoundFalse :
      (freezeCutDA (Sig := Sig) (posA := posA) (negB := negB) C S stmtCutWords s wit d chals pc').cutBoundInTranscript =
        false := by
    dsimp only [freezeCutDA]
    rw [hVerd]
    exact decide_eq_false hNe
  refine ⟨hBoundFalse, ?_, ?_⟩
  · unfold FrozenCutDARecord.canCounterpartyFill
    rw [hBoundFalse, Bool.and_false, Bool.false_and]
  · unfold FrozenCutDARecord.verifyBound
    dsimp only [freezeCutDA]
    rw [hVerified]
    have hBeqFalse : (stmtCutWords stmtOut == (Ty.coCut posA negB).encodeWords pc') = false :=
      beq_eq_false_iff_ne.mpr hNe
    simp only [hBeqFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ### Two-phase cuts. Only the projected sender endpoint runs before publication. -/

section Offline
variable {Sig : AlgSig} {posA negB : Ty Sig} {m n : Mode} {c k : OracleScope}
  {R P Q Stmt LocalState Next Result : Type} {Out Final : OracleBundle} {p : m.Tree} {q : n.Tree}

/-- The continuation receives the publicly verified output, the actual plug, and
its own private state. The sender has no parameter for that state or plug. -/
structure SplitCutChoreo (posA negB : Ty Sig) (m n : Mode) (c k : OracleScope)
    (R : Type) (Out Final : OracleBundle) (P Q Stmt LocalState Next Result : Type)
    (p : m.Tree) (q : n.Tree) where
  senderPhase : Choreo m c R Out P Q Stmt p
  stmtCutWords : Stmt → List UInt64
  counterpartyPhase : Choreo n k R Final
    (LocalState × (Stmt × Out.Data) × PendingCutVal posA.denote negB.denote × negB.denote) Next Result q

/-- Only public data crosses the cut. Verification uses the expected script from
the protocol, so the record cannot substitute a verifier or supply a cached verdict. -/
structure FrozenSenderPhase (posA negB : Ty Sig) (m : Mode) (p : m.Tree) where
  pendingCut : PendingCutVal posA.denote negB.denote
  cutWords : List UInt64
  transcript : FullTranscript m p

variable [DecidableEq R] (C : CommRingModel R) (S : AlgebraicStreams R)
  (split : SplitCutChoreo posA negB m n c k R Out Final P Q Stmt LocalState Next Result p q)

/-- Execute just the sender with an offline supply of challenges. -/
@[expose] def freezeSenderPhaseOffline
    (senderPhase : Choreo m c R Out P Q Stmt p) (wit : P) (d : c.bundle.Data)
    (cs : Choreo.ChallengeSupply m p) (pc : PendingCutVal posA.denote negB.denote) :
    FrozenSenderPhase posA negB m p :=
  let ep := Choreo.execProverEndpoint (senderPhase.toProver C S wit d) cs
  ⟨pc, (Ty.coCut posA negB).encodeWords pc, ep.1⟩

/-- Run the second pair of endpoints only after checking both bindings and the demand. -/
@[expose] def resumeFrozenSenderPhase
    (frozen : FrozenSenderPhase posA negB m p) (d : c.bundle.Data)
    (localState : LocalState) (plugged : negB.denote) (e : k.bundle.Data)
    (ds : Choreo.ChallengeSupply n q) : Option (Choreo.RunOutcome n q Result Final.Data Next) := do
  let out ← split.senderPhase.toPublic.verify C S d frozen.transcript
  let words := (Ty.coCut posA negB).encodeWords frozen.pendingCut
  if decide (frozen.cutWords = words) && decide (split.stmtCutWords out.1 = words) &&
      frozen.pendingCut.satisfiesDemand plugged then
    let state := (localState, out, frozen.pendingCut, plugged)
    return Choreo.runEndpoints C S (split.counterpartyPhase.toProver C S state e)
      split.counterpartyPhase.toPublic e ds
  else none

/-- Synchronous reference semantics. A rejected sender or mismatched cut has no second run. -/
@[expose] def SplitCutChoreo.jointRun
    (wit : P) (d : c.bundle.Data) (cs : Choreo.ChallengeSupply m p)
    (pc : PendingCutVal posA.denote negB.denote) (localState : LocalState)
    (plugged : negB.denote) (e : k.bundle.Data) (ds : Choreo.ChallengeSupply n q) :
    Option (Choreo.RunOutcome n q Result Final.Data Next) := do
  let out ← (split.senderPhase.jointRun C S wit d cs).verdict
  if decide (split.stmtCutWords out.1 = (Ty.coCut posA negB).encodeWords pc) && pc.satisfiesDemand plugged then
    return split.counterpartyPhase.jointRun C S (localState, out, pc, plugged) e ds
  else none

theorem epp_offlineSenderFreeze_resume_eq_jointRun
    (wit : P) (d : c.bundle.Data) (cs : Choreo.ChallengeSupply m p)
    (pc : PendingCutVal posA.denote negB.denote) (localState : LocalState)
    (plugged : negB.denote) (e : k.bundle.Data) (ds : Choreo.ChallengeSupply n q) :
    resumeFrozenSenderPhase C S split
      (freezeSenderPhaseOffline (posA := posA) (negB := negB) C S split.senderPhase wit d cs pc)
      d localState plugged e ds =
    split.jointRun C S wit d cs pc localState plugged e ds := by
  unfold SplitCutChoreo.jointRun
  rw [← Choreo.epp_runEndpoints_eq_jointRun C S split.senderPhase]
  simp only [resumeFrozenSenderPhase, freezeSenderPhaseOffline, decide_true, Bool.true_and,
    Choreo.epp_runEndpoints_eq_jointRun C S split.counterpartyPhase]
  rfl

/-- Modifying a published demand while keeping the committed cut words makes
resumption fail, even when the replacement demand would allow the supplied plug. -/
theorem resumeFrozenSenderPhase_demand_bound
    (frozen : FrozenSenderPhase posA negB m p) (d : c.bundle.Data)
    (localState : LocalState) (plugged : negB.denote) (e : k.bundle.Data)
    (ds : Choreo.ChallengeSupply n q)
    (bound : frozen.cutWords = (Ty.coCut posA negB).encodeWords frozen.pendingCut)
    (other : PendingCutVal posA.denote negB.denote)
    (changed : frozen.pendingCut.demandWords ≠ other.demandWords ∨
      frozen.pendingCut.demandHandle ≠ other.demandHandle) :
    resumeFrozenSenderPhase C S split { frozen with pendingCut := other }
      d localState plugged e ds = none := by
  have ne : frozen.cutWords ≠ (Ty.coCut posA negB).encodeWords other := by
    intro eq
    have demands := Ty.coCut_demands_bound (bound.symm.trans eq)
    exact changed.elim (fun h => h demands.1) (fun h => h demands.2.1)
  unfold resumeFrozenSenderPhase
  cases hv : split.senderPhase.toPublic.verify C S d frozen.transcript <;>
    simp [ne]

end Offline

/-- Two messages separated by an offline cut. The second message uses the
counterparty's local state and the typed plug, neither of which is in the first run. -/
@[expose] def offlineCutExample (Sig : AlgSig) :
    SplitCutChoreo (Sig := Sig) .bool .bool .plain .plain (.base .empty) (.base .empty)
      GF2_64 .empty .empty (List UInt64) Unit (List UInt64) Nat Unit Nat
      (Mode.message .plain (List UInt64) fun _ => .pure ())
      (Mode.message .plain Nat fun _ => .pure ()) where
  senderPhase := .send (List UInt64) (P' := fun _ => Unit) (fun ws _ => ⟨ws,()⟩)
    fun ws => .finish (.id .empty) (.pure ws)
  stmtCutWords := id
  counterpartyPhase := .send Nat (P' := fun _ => Unit)
    (fun (s : Nat × (List UInt64 × Unit) × PendingCutVal Bool Bool × Bool) _ =>
      ⟨cond s.2.2.2 (s.1 + 1) s.1,()⟩)
    fun x => .finish (.id .empty) (.pure x)

theorem offlineCutExample_accept_reject :
    let pc : PendingCutVal Bool Bool := ⟨3,1,true,2,none,some [1],none⟩
    let words := (Ty.coCut (Sig := stdAlgSig) .bool .bool).encodeWords pc
    let frozen := freezeSenderPhaseOffline (Sig := stdAlgSig) (posA := .bool) (negB := .bool)
      GF2_64.ringModel witnessGf2_64Streams (offlineCutExample stdAlgSig).senderPhase words () (fun _ => ()) pc
    let resume := fun plug => resumeFrozenSenderPhase GF2_64.ringModel witnessGf2_64Streams
      (offlineCutExample stdAlgSig) frozen () 7 plug () (fun _ => ())
    (resume true).bind Choreo.RunOutcome.verdict = some (8,()) ∧ resume false = none := by
  exact ⟨rfl,rfl⟩

/-- A false plug can also be authorized. In this case the second endpoint
must return its original local state without incrementing it. -/
theorem offlineCutExample_false_plug :
    let pc : PendingCutVal Bool Bool := ⟨3,1,true,2,none,some [0],none⟩
    let words := (Ty.coCut (Sig := stdAlgSig) .bool .bool).encodeWords pc
    let protocol := offlineCutExample stdAlgSig
    let frozen := freezeSenderPhaseOffline (Sig := stdAlgSig) (posA := .bool) (negB := .bool)
      GF2_64.ringModel witnessGf2_64Streams protocol.senderPhase words () (fun _ => ()) pc
    (resumeFrozenSenderPhase GF2_64.ringModel witnessGf2_64Streams
      protocol frozen () 7 false () (fun _ => ())).bind Choreo.RunOutcome.verdict = some (7,()) := by
  rfl

end Aurora.Choreo

end
