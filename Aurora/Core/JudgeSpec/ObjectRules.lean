module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.DependentTyping
public import Aurora.Core.JudgeSpec.Accounting
public import Aurora.Core.JudgeSpec.GroundSchemas
public import Aurora.Core.JudgeSpec.Upgrade
public import Aurora.Lithium.Judges

/-! # Object rules for the shared arena derivation checker

The ground arena stores *judgments*. Their atom labels are indices into a
separate fixed code arena or payload table. A rule generator checks its
side conditions against those tables before emitting a finite first-order
schema. No host predicate is stored on the replay tape.
-/
public section

namespace Aurora.Core.Judge.ObjectRules

open Aurora.Core Aurora.Core.ABT Aurora.Proof.PresSquares Aurora.Lithium

structure Context where
  code : HomoiconicArena
  env : GlobalEnv
  policy : UnfoldSet
  cuts : Array CertCutPayload

@[expose] def Context.read (C : Context) (i : Nat) : Option ABT :=
  C.code.readAt C.code.nodes.size i

@[expose] def typed (i ty : Nat) : GroundTerm := .sym 102 [.sym i [], .sym ty []]
@[expose] def discharged (k : Nat) : GroundTerm := .sym 103 [.sym k []]
@[expose] def certified (i j ty k : Nat) : GroundTerm :=
  .sym 104 [.sym i [], .sym j [], .sym ty [], .sym k []]

/-- Closed runtime typing in the ordinary mode. The application rule checks
the substituted codomain, including its dependence on the argument. -/
inductive Meaning (C : Context) : GroundTerm → Prop where
  | conv {i j x y} : C.read i = some x → C.read j = some y →
      ConvRel C.env C.policy x y → Meaning C (convEq i j)
  | hasType {i ty x A} : C.read i = some x → C.read ty = some A →
      DependentTyping.HasType C.env C.policy [] .one .M0 [] x A → Meaning C (typed i ty)
  | cut {k p} : C.cuts[k]? = some p → CertCutMeaning p → Meaning C (discharged k)
  | join {i j ty k} : Meaning C (convEq i j) → Meaning C (typed i ty) →
      Meaning C (discharged k) → Meaning C (certified i j ty k)

@[expose] def literalContext : Context :=
  ⟨(HomoiconicArena.empty.internABT (mkPrimLit 42)).1, fun _ => none, fun _ => false, #[]⟩

theorem literalContext_witness :
    Meaning literalContext (convEq 0 0) ∧
      literalContext.read 0 = some (mkPrimLit 42) ∧ literalContext.read 1 = none :=
  ⟨.conv (x := mkPrimLit 42) (y := mkPrimLit 42) rfl rfl (.refl _), rfl, rfl⟩

theorem Meaning.equality {C : Context} {i j x y}
    (proof : Meaning C (convEq i j)) (hx : C.read i = some x) (hy : C.read j = some y) :
    ConvRel C.env C.policy x y := by
  cases proof with
  | conv h₁ h₂ e =>
    cases Option.some.inj (h₁.symm.trans hx)
    cases Option.some.inj (h₂.symm.trans hy)
    exact e

theorem Meaning.typing {C : Context} {i ty x A}
    (proof : Meaning C (typed i ty)) (hx : C.read i = some x) (hA : C.read ty = some A) :
    DependentTyping.HasType C.env C.policy [] .one .M0 [] x A := by
  cases proof with
  | hasType h₁ h₂ e =>
    cases Option.some.inj (h₁.symm.trans hx)
    cases Option.some.inj (h₂.symm.trans hA)
    exact e

abbrev Entry (C : Context) := CheckedEntry (Meaning C)

@[expose] def reflRule (C : Context) (i : Nat) {x} (h : C.read i = some x) : Entry C :=
  groundRule (Meaning C) 0 0 [] (convEq i i) (fun _ => .conv h h (.refl x))

@[expose] def eqPattern (x y : Nat) : SchemaTerm :=
  .sym convEqTag [.mvar x, .mvar y]

/-- A single reversal schema works at every pair of handles. Any non-atom
substitution would have to appear in an already proved equality. -/
@[expose] def symmRule (C : Context) : Entry C :=
  ⟨⟨1, .kernelOnly, 0, [eqPattern 0 1], eqPattern 1 0⟩, by
    intro σ ps g hp hg hs
    cases hx : lookupBinding σ 0 <;> cases hy : lookupBinding σ 1 <;>
      simp [eqPattern, instSchema, instSchemaList, hx, hy] at hp
    simp only [eqPattern, instSchema, instSchemaList, hx, hy, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.head _) with
    | conv hi hj e => exact .conv hj hi (.symm e)⟩

@[expose] def transRule (C : Context) : Entry C :=
  ⟨⟨2, .kernelOnly, 0, [eqPattern 0 1, eqPattern 1 2], eqPattern 0 2⟩, by
    intro σ ps g hp hg hs
    cases hx : lookupBinding σ 0 <;> cases hy : lookupBinding σ 1 <;>
      cases hz : lookupBinding σ 2 <;>
      simp [eqPattern, instSchema, instSchemaList, hx, hy, hz] at hp
    simp only [eqPattern, instSchema, instSchemaList, hx, hz, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.head _) with
    | conv hi hj e =>
      cases hs _ (.tail _ (.head _)) with
      | conv hj' hk e' =>
        cases Option.some.inj (hj.symm.trans hj')
        exact .conv hi hk (.trans e e')⟩

@[expose] def observed {α : Type} (o : Option α) : Option { x // o = some x } :=
  match o with
  | none => none
  | some x => some ⟨x, rfl⟩

theorem observed_exact {α : Type} (o : Option α) : (observed o).map Subtype.val = o := by
  cases o <;> rfl

@[expose] def Context.matchesAt (C : Context) (i : Nat) (x : ABT) :
    Option { _u : Unit // C.read i = some x } := do
  let y ← observed (C.read i)
  if h : abtEq y.val x = true then
    return ⟨(), y.property.trans (congrArg some (eq_of_abtEq h))⟩
  else none

/-- The two arena representations have independent numberings. Reconcile
the endpoints structurally before importing a verified conversion. -/
@[expose] def conversion? (C : Context) (i j : Nat) (cam : CamArena)
    (tape : Array ConvTapeStep) : Option (Entry C) := do
  let pair ← observed (checkConvTape cam C.env C.policy tape)
  let a ← observed (arenaGet? cam pair.val.1)
  let b ← observed (arenaGet? cam pair.val.2)
  let hi ← C.matchesAt i a.val
  let hj ← C.matchesAt j b.val
  return groundRule (Meaning C) 3 0 [] (convEq i j) (by
    intro _
    obtain ⟨_, _, e₁, e₂, conv⟩ := checkConvTape_sound cam C.env C.policy tape
      (lhsH := pair.val.1) (rhsH := pair.val.2) pair.property
    rw [Option.some.inj (e₁.symm.trans a.property),
        Option.some.inj (e₂.symm.trans b.property)] at conv
    exact .conv hi.property hj.property conv)

@[expose] def congruence? (C : Context) (q : FIPGrade)
    (f g a b fa gb : Nat) : Option (Entry C) := do
  let F ← observed (C.read f)
  let G ← observed (C.read g)
  let A ← observed (C.read a)
  let B ← observed (C.read b)
  let lhs ← C.matchesAt fa (DependentTyping.mkApp q F.val A.val)
  let rhs ← C.matchesAt gb (DependentTyping.mkApp q G.val B.val)
  return groundRule (Meaning C) 4 0 [convEq f g, convEq a b] (convEq fa gb) (by
    intro hs
    have h₁ := (hs _ (.head _)).equality F.property G.property
    have h₂ := (hs _ (.tail _ (.head _))).equality A.property B.property
    exact .conv lhs.property rhs.property
      (.congNode (.Obs (100 + DependentTyping.gradeToCode q) 1) (.cons 0 h₁ (.cons 0 h₂ .nil))))

@[expose] def checkType? (C : Context) (fuel i ty : Nat) : Option (Entry C) := do
  let x ← observed (C.read i)
  let A ← observed (C.read ty)
  match ok : DependentTyping.checkCore C.env C.policy fuel [] .one .M0 fuel x.val A.val with
  | some [] =>
    return groundRule (Meaning C) 5 0 [] (typed i ty) (fun _ =>
      .hasType x.property A.property (DependentTyping.checkCore_sound fuel ok))
  | _ => none

/-- Two typed premises, the actual function type, application node and
instantiated result type. The body is a scoped ABT under one binder. -/
@[expose] def application? (C : Context) (q : FIPGrade)
    (f pi a dom body app out : Nat) : Option (Entry C) := do
  let F ← observed (C.read f)
  let X ← observed (C.read a)
  let A ← observed (C.read dom)
  let B ← observed (C.read body)
  let hp ← C.matchesAt pi (DependentTyping.mkPi q A.val B.val)
  let ha ← C.matchesAt app (DependentTyping.mkApp q F.val X.val)
  let ht ← C.matchesAt out (substAt 0 X.val B.val)
  if valid : q ≠ .bot ∧ q ≠ .zero then
    return groundRule (Meaning C) 6 0 [typed f pi, typed a dom] (typed app out) (by
      intro hs
      have hf := (hs _ (.head _)).typing F.property hp.property
      have hx := (hs _ (.tail _ (.head _))).typing X.property A.property
      have eq : DependentTyping.argStratum .one q = .one := by
        cases q <;> first | rfl | exact False.elim (valid.2 rfl)
      apply Meaning.hasType ha.property ht.property
      exact DependentTyping.HasType.app (γ₂ := []) valid.1 hf (by rw [eq]; exact hx) .nil .nil)
  else none

/-- Discharge exactly the indexed payload, with the domain checker executing
under kernel-only authority. Its acceptance is the justification for the leaf. -/
@[expose] def certCut? (C : Context) (fuel k : Nat) : Option (Entry C) := do
  let p ← observed (C.cuts[k]?)
  if ok : checkCertCutPayload .kernelOnly fuel p.val = true then
    return groundRule (Meaning C) 7 1 [] (discharged k) (fun _ =>
      .cut p.property (checkCertCutPayload_sound _ _ _ ok))
  else none

@[expose] def joinRule (C : Context) (i j ty k : Nat) : Entry C :=
  groundRule (Meaning C) 8 0 [convEq i j, typed i ty, discharged k] (certified i j ty k) (by
    intro hs
    exact .join (hs _ (.head _)) (hs _ (.tail _ (.head _))) (hs _ (.tail _ (.tail _ (.head _)))))

/-- The witness is a single checked read. This leaves the checker free to
reject a malformed or empty code arena before instantiating a judge. -/
@[expose] def objectJudge? (C : Context) (i : Nat) (entries : List (Entry C)) :
    Option (GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr) := do
  let x ← observed (C.read i)
  let all := reflRule C i x.property :: entries
  let cert : ArenaDerivCert :=
    ⟨⟨#[⟨i, #[]⟩, ⟨convEqTag, #[0,0]⟩]⟩, #[⟨0, [], [], 1⟩], .kernelOnly, 0⟩
  let witness ← observed (cert.conclusionWith? (checkedRuleSet all))
  return mkGoalBoundArenaJudge (Meaning C) (checkedRuleSet all) (checkedRuleSet_sound all)
    (fun _ => false) (by intro _ h; cases h) ⟨cert, witness.val, witness.property⟩

/-- The judge can be constructed for a real code arena, and its witness
cannot be retargeted to a missing node even if the budget increases. -/
theorem literalJudge_witness :
    let c : ArenaDerivCert :=
      ⟨⟨#[⟨0, #[]⟩, ⟨convEqTag, #[0,0]⟩]⟩, #[⟨0, [], [], 1⟩], .kernelOnly, 0⟩
    literalContext.code.readAt 1 0 = some (mkPrimLit 42) ∧
    (∀ n, literalContext.policy n = false) ∧
    ∃ J, objectJudge? literalContext 0 [] = some J ∧
      J.check .kernelOnly 1 (convEq 0 0) c = .ok ∧
      J.check .kernelOnly 2 (convEq 0 1) c = .refused .conclusionMismatch :=
  ⟨rfl, fun _ => rfl, _, rfl, rfl, rfl⟩

theorem objectJudge_sound {C : Context} {i : Nat} {entries : List (Entry C)}
    {J : GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr}
    (made : objectJudge? C i entries = some J)
    {m : ExecModel} {budget : Nat} {claim : GroundTerm} {c : ArenaDerivCert}
    (ok : J.check m budget claim c = .ok) :
    J.decodeClaim c = some claim ∧ Meaning C claim := by
  have sem := J.sound m budget claim c ok
  refine ⟨J.decode_ok m budget claim c ok, ?_⟩
  simp only [objectJudge?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at made
  obtain ⟨_, _, _, _, rfl⟩ := made
  exact sem

/-- Every certified goal carries an actual conversion, typing derivation,
and checked payload in the same arena and environment. -/
theorem Meaning.certified_elim {C : Context} {i j ty k : Nat}
    (ok : Meaning C (certified i j ty k)) :
    ∃ x y A p, C.read i = some x ∧ C.read j = some y ∧ C.read ty = some A ∧
      C.cuts[k]? = some p ∧ ConvRel C.env C.policy x y ∧
      DependentTyping.HasType C.env C.policy [] .one .M0 [] x A ∧ CertCutMeaning p := by
  cases ok with
  | join eq ht cut =>
    cases eq with
    | conv hx hy e =>
      cases ht with
      | hasType hx' hA t =>
        cases Option.some.inj (hx.symm.trans hx')
        cases cut with
        | cut hp proof => exact ⟨_, _, _, _, hx, hy, hA, hp, e, t, proof⟩

/-- Replay with both limits yields the same object-level semantics as the judge. -/
theorem accounted_sound (C : Context) (entries : List (Entry C)) (c : ArenaDerivCert)
    {cap : Nat} {g : GroundTerm} {s : ReplayCosts}
    (ok : replayWithAccounting? (checkedRuleSet entries) c cap = some (g,s)) :
    Meaning C g ∧ s.horizons.size = c.tape.size ∧ s.tapeWork ≤ c.lobBudget ∧
      ∃ h, s.maxPlusHorizon = some h ∧ h ≤ cap ∧ h ≤ s.tapeWork :=
  replayWithAccounting_sound (Meaning C) _ c (checkedRuleSet_sound entries _) ok

open Aurora.Core.DependentTyping in
/-- One typed application, with a genuine arithmetic conversion below it
and a discharged domain proof. Mutations target the result handle, a
premise index, the expected type and both replay budgets. -/
@[expose] def registrySmoke : Bool := Id.run do
  let fn := mkLam .omega mkWord64Ty (mkPrimLit 7)
  let arg := mkPrimBin .add (mkPrimLit 2) (mkPrimLit 3)
  let (arena, fH) := HomoiconicArena.empty.internABT fn
  let (arena, pH) := arena.internABT (mkPi .omega mkWord64Ty mkWord64Ty)
  let (arena, tH) := arena.internABT mkWord64Ty
  let (arena, aH) := arena.internABT arg
  let (arena, bH) := arena.internABT (mkPrimLit 5)
  let (arena, xH) := arena.internABT (mkApp .omega fn arg)
  let (arena, yH) := arena.internABT (mkApp .omega fn (mkPrimLit 5))
  let f := fH.toNat
  let p := pH.toNat
  let t := tH.toNat
  let a := aH.toNat
  let b := bH.toNat
  let x := xH.toNat
  let y := yH.toNat
  let C : Context := ⟨arena, fun _ => none, fun _ => false,
    #[.grobner sampleGrobnerClaim sampleGrobnerCert]⟩
  let some cv := conversion? C a b diamondConvArena #[.prim64Bin .add 2 3 0 1] | return false
  let some cg := congruence? C .omega f f a b x y | return false
  let some ft := checkType? C 8 f p | return false
  let some atp := checkType? C 8 a t | return false
  let some ap := application? C .omega f p a t t x t | return false
  let some cut := certCut? C 45 0 | return false
  let rows := [cv, symmRule C, transRule C,
               cg, ft, atp, ap, cut, joinRule C x y t 0]
  let some J := objectJudge? C f rows | return false
  let G : GroundArena := ⟨#[
    ⟨f, #[]⟩, ⟨p, #[]⟩, ⟨t, #[]⟩, ⟨a, #[]⟩, ⟨b, #[]⟩, ⟨x, #[]⟩, ⟨y, #[]⟩, ⟨0, #[]⟩,
    ⟨convEqTag, #[0,0]⟩, ⟨convEqTag, #[3,4]⟩, ⟨convEqTag, #[4,3]⟩, ⟨convEqTag, #[3,3]⟩,
    ⟨convEqTag, #[5,6]⟩, ⟨102, #[0,1]⟩, ⟨102, #[3,2]⟩, ⟨102, #[5,2]⟩,
    ⟨103, #[7]⟩, ⟨104, #[5,6,2,7]⟩]⟩
  let tape : Array DerivTapeEntry := #[
    ⟨0, [], [], 8⟩, ⟨1, [], [], 9⟩, ⟨2, [(0,3),(1,4)], [1], 10⟩,
    ⟨3, [(0,3),(1,4),(2,3)], [1,2], 11⟩,
    ⟨3, [(0,3),(1,3),(2,4)], [3,1], 9⟩, ⟨4, [], [0,4], 12⟩, ⟨5, [], [], 13⟩, ⟨6, [], [], 14⟩,
    ⟨7, [], [6,7], 15⟩, ⟨8, [], [], 16⟩, ⟨9, [], [5,8,9], 17⟩]
  let c : ArenaDerivCert := ⟨G, tape, .kernelOnly, 1⟩
  let goal := certified x y t 0
  let some readF := observed (C.read f) | return false
  let rules := checkedRuleSet (reflRule C f readF.property :: rows)
  return isJudgeOk (J.check .kernelOnly 12 goal c) &&
    !isJudgeOk (J.check .kernelOnly 12 (certified y x t 0) c) &&
    !isJudgeOk (J.check .kernelOnly 12 goal {c with tape := tape.set 10 ⟨9, [], [5,8,8], 17⟩}) &&
    (application? C .omega f p a t t x p).isNone &&
    (replayWithAccounting? rules c 1).isSome &&
    (replayWithAccounting? rules c 0).isNone &&
    (replayWithAccounting? rules {c with lobBudget := 0} 1).isNone

end Aurora.Core.Judge.ObjectRules
end
