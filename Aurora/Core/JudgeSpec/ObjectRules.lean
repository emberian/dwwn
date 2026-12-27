module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.DependentTyping
public import Aurora.Core.EvalConvSound
public import Aurora.Core.JudgeSpec.Accounting
public import Aurora.Core.JudgeSpec.ArenaView
public import Aurora.Core.JudgeSpec.GroundSchemas
public import Aurora.Core.JudgeSpec.Upgrade
public import Aurora.Lithium.Judges

/-! # Object rules for the shared arena derivation checker

The ground arena stores *judgments*. Their atom labels are handles of the
code arena or indices into the payload table. The code arena is an interning
arena read as a `CamArena` (`KernelArena.cam`), so the handles in a judgment
are the handles a conversion tape names. A rule generator checks its side
conditions against those tables before emitting a finite first-order
schema. No host predicate is stored on the replay tape.
-/
public section

namespace Aurora.Core.Judge.ObjectRules

open Aurora.Core Aurora.Core.ABT Aurora.Proof.PresSquares Aurora.Lithium

structure Context where
  code : KernelArena
  env : GlobalEnv
  policy : UnfoldSet
  cuts : Array CertCutPayload
  /-- Conversion can identify different literals under a malformed environment.
  Only a model satisfying this very environment licenses word refutations. -/
  model : Option { M : WordModel // M.Satisfies env policy } := none

/-- No model evidence is requested from the submitter for closed code. -/
@[expose] def Context.withoutDefinitions (code : KernelArena) (cuts : Array CertCutPayload) :
    Context :=
  ⟨code, fun _ => none, fun _ => false, cuts,
    some ⟨WordModel.zero, WordModel.zero.satisfies_of_undefined _ (fun _ => rfl)⟩⟩

/-- The code arena as conversion tapes see it. -/
@[expose] def Context.cam (C : Context) : CamArena := C.code.cam

@[expose] def Context.read (C : Context) (i : Nat) : Option ABT :=
  arenaGet? C.cam i

/-- A read is the interning arena's own read-back at that handle. -/
theorem Context.read_eq (C : Context) (i : Nat) :
    C.read i = C.code.arena.readAt C.code.arena.nodes.size i :=
  arenaGet?_cam C.code i

@[expose] def typed (i ty : Nat) : GroundTerm := .sym 102 [.sym i [], .sym ty []]
@[expose] def discharged (k : Nat) : GroundTerm := .sym 103 [.sym k []]
@[expose] def certified (i j ty k : Nat) : GroundTerm :=
  .sym 104 [.sym i [], .sym j [], .sym ty [], .sym k []]

@[expose] def atom (i : Nat) : GroundTerm := .sym i []
@[expose] def wellFormed (ty : Nat) : GroundTerm := .sym 105 [atom ty]
@[expose] def defEq (i j : Nat) : GroundTerm := .sym 106 [atom i, atom j]
@[expose] def isApp (code f a t : Nat) : GroundTerm := .sym 110 [atom code, atom f, atom a, atom t]
@[expose] def isPi (code a b p : Nat) : GroundTerm := .sym 111 [atom code, atom a, atom b, atom p]
@[expose] def isInst (b x r : Nat) : GroundTerm := .sym 112 [atom b, atom x, atom r]
@[expose] def isLit (t : Nat) : GroundTerm := .sym 113 [atom t]
@[expose] def isBin (a b t : Nat) : GroundTerm := .sym 114 [atom a, atom b, atom t]
@[expose] def isWord64 (w : Nat) : GroundTerm := .sym 115 [atom w]

/-- Closed runtime typing in the ordinary mode, definitional equality, type
well-formedness, and the facts about the code arena that the typing rules
consult: the shape of a node and the result of an instantiation. A fact about
the arena holds only if the arena reads back accordingly. -/
inductive Meaning (C : Context) : GroundTerm → Prop where
  | conv {i j x y} : C.read i = some x → C.read j = some y →
      ConvRel C.env C.policy x y → Meaning C (convEq i j)
  | hasType {i ty x A} : C.read i = some x → C.read ty = some A →
      DependentTyping.HasType C.env C.policy [] .one .M0 [] x A → Meaning C (typed i ty)
  | wellFormed {ty A l g} : C.read ty = some A →
      DependentTyping.HasType C.env C.policy [] .zero .M0 [] A (DependentTyping.mkUniv l g) →
      Meaning C (wellFormed ty)
  | defEq {i j x y} : C.read i = some x → C.read j = some y →
      DependentTyping.ConvABT C.env C.policy x y → Meaning C (defEq i j)
  | isApp {q code f a t F X} : DependentTyping.gradeToCode q = code →
      C.read f = some F → C.read a = some X →
      C.read t = some (DependentTyping.mkApp q F X) → Meaning C (isApp code f a t)
  | isPi {q code a b p A B} : DependentTyping.gradeToCode q = code →
      C.read a = some A → C.read b = some B →
      C.read p = some (DependentTyping.mkPi q A B) → Meaning C (isPi code a b p)
  | isInst {b x r B X} : C.read b = some B → C.read x = some X →
      C.read r = some (substAt 0 X B) → Meaning C (isInst b x r)
  | isLit {t w} : C.read t = some (mkPrimLit w) → Meaning C (isLit t)
  | isBin {op a b t A B} : C.read a = some A → C.read b = some B →
      C.read t = some (mkPrimBin op A B) → Meaning C (isBin a b t)
  | isWord64 {w} : C.read w = some DependentTyping.mkWord64Ty → Meaning C (isWord64 w)
  | cut {k p} : C.cuts[k]? = some p → CertCutMeaning p → Meaning C (discharged k)
  | join {i j ty k} : Meaning C (convEq i j) → Meaning C (typed i ty) →
      Meaning C (discharged k) → Meaning C (certified i j ty k)

@[expose] def literalContext : Context :=
  .withoutDefinitions (KernelArena.empty.intern (mkPrimLit 42) (by decide)).1 #[]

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

/-- Replay a conversion tape over the code arena. The handles the tape
returns are code handles, so acceptance at `(i, j)` is the judgment. -/
@[expose] def conversion? (C : Context) (i j : Nat) (tape : Array ConvTapeStep) :
    Option (Entry C) :=
  if ok : checkConvTape C.cam C.env C.policy tape = some (i, j) then
    some (groundRule (Meaning C) 3 0 [] (convEq i j) (by
      intro _
      obtain ⟨_, _, e₁, e₂, conv⟩ := checkConvTape_sound C.cam C.env C.policy tape ok
      exact .conv e₁ e₂ conv))
  else none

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

/-! ### Checked facts about the code arena

Each generator reads the arena and emits a premise-free fact only when the
read agrees. No typing judgment is decided here. -/

@[expose] def isApp? (C : Context) (q : FIPGrade) (f a t : Nat) : Option (Entry C) := do
  let F ← observed (C.read f)
  let X ← observed (C.read a)
  let ht ← C.matchesAt t (DependentTyping.mkApp q F.val X.val)
  return groundRule (Meaning C) 20 0 [] (isApp (DependentTyping.gradeToCode q) f a t)
    (fun _ => .isApp rfl F.property X.property ht.property)

@[expose] def isPi? (C : Context) (q : FIPGrade) (a b p : Nat) : Option (Entry C) := do
  let A ← observed (C.read a)
  let B ← observed (C.read b)
  let hp ← C.matchesAt p (DependentTyping.mkPi q A.val B.val)
  return groundRule (Meaning C) 21 0 [] (isPi (DependentTyping.gradeToCode q) a b p)
    (fun _ => .isPi rfl A.property B.property hp.property)

@[expose] def isInst? (C : Context) (b x r : Nat) : Option (Entry C) := do
  let B ← observed (C.read b)
  let X ← observed (C.read x)
  let hr ← C.matchesAt r (substAt 0 X.val B.val)
  return groundRule (Meaning C) 22 0 [] (isInst b x r)
    (fun _ => .isInst B.property X.property hr.property)

@[expose] def isLit? (C : Context) (t : Nat) : Option (Entry C) := do
  let x ← observed (C.read t)
  match asPrimLit64? x.val with
  | some w =>
    let ht ← C.matchesAt t (mkPrimLit w)
    return groundRule (Meaning C) 23 0 [] (isLit t) (fun _ => .isLit ht.property)
  | none => none

@[expose] def isBin? (C : Context) (op : BinPrim64) (a b t : Nat) : Option (Entry C) := do
  let A ← observed (C.read a)
  let B ← observed (C.read b)
  let ht ← C.matchesAt t (mkPrimBin op A.val B.val)
  return groundRule (Meaning C) 24 0 [] (isBin a b t)
    (fun _ => .isBin A.property B.property ht.property)

@[expose] def isWord64? (C : Context) (w : Nat) : Option (Entry C) := do
  let hw ← C.matchesAt w DependentTyping.mkWord64Ty
  return groundRule (Meaning C) 25 0 [] (isWord64 w) (fun _ => .isWord64 hw.property)

/-- A conversion tape over the code arena that stays inside the typed
profile proves a definitional equality between its two endpoints. -/
@[expose] def defEq? (C : Context) (i j : Nat) (tape : Array ConvTapeStep) :
    Option (Entry C) :=
  if ok : checkConvTape C.cam C.env C.policy tape = some (i, j) ∧
      tapeGuard .typed C.cam C.env tape = true then
    some (groundRule (Meaning C) 26 0 [] (defEq i j) (by
      intro _
      obtain ⟨_, _, e₁, e₂, conv⟩ := DependentTyping.checkConvTape_typed_convABT C.cam C.env
        C.policy tape ok.2 ok.1
      exact .defEq e₁ e₂ conv))
  else none

/-! ### Typing rules as schemas

One table row per rule. Metavariables range over code handles. Side
conditions are premises about the arena. -/

private theorem gradeToCode_inj {q r : FIPGrade}
    (h : DependentTyping.gradeToCode q = DependentTyping.gradeToCode r) : q = r := by
  cases q <;> cases r <;> first | rfl | cases h

@[expose] def var (v : Nat) : SchemaTerm := .mvar v
@[expose] def typedP (i ty : Nat) : SchemaTerm := .sym 102 [var i, var ty]

/-- A literal has the word type. -/
@[expose] def litRule (C : Context) : Entry C :=
  ⟨⟨30, .kernelOnly, 0, [.sym 113 [var 0], .sym 115 [var 1]], typedP 0 1⟩, by
    intro σ ps g hp hg hs
    cases h0 : lookupBinding σ 0 <;> cases h1 : lookupBinding σ 1 <;>
      simp [var, instSchema, instSchemaList, h0, h1] at hp
    simp only [var, typedP, instSchema, instSchemaList, h0, h1, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.head _) with
    | isLit ht =>
      cases hs _ (.tail _ (.head _)) with
      | isWord64 hw =>
        exact .hasType ht hw (DependentTyping.HasType.primLit (Ξ := []) trivial (by decide) _)⟩

/-- A binary operation on two words is a word. -/
@[expose] def binRule (C : Context) : Entry C :=
  ⟨⟨31, .kernelOnly, 0,
      [typedP 0 2, typedP 1 2, .sym 115 [var 2], .sym 114 [var 0, var 1, var 3]],
      typedP 3 2⟩, by
    intro σ ps g hp hg hs
    cases h0 : lookupBinding σ 0 <;> cases h1 : lookupBinding σ 1 <;>
      cases h2 : lookupBinding σ 2 <;> cases h3 : lookupBinding σ 3 <;>
      simp [var, typedP, instSchema, instSchemaList, h0, h1, h2, h3] at hp
    simp only [var, typedP, instSchema, instSchemaList, h2, h3, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.tail _ (.tail _ (.head _))) with
    | isWord64 hw =>
      cases hs _ (.tail _ (.tail _ (.tail _ (.head _)))) with
      | isBin hA hB ht =>
        have ta := (hs _ (.head _)).typing hA hw
        have tb := (hs _ (.tail _ (.head _))).typing hB hw
        exact .hasType ht hw (DependentTyping.HasType.primBin (γ₁ := []) (γ₂ := []) _ ta tb .nil)⟩

/-- The word type is a type. -/
@[expose] def wordTypeRule (C : Context) : Entry C :=
  ⟨⟨32, .kernelOnly, 0, [.sym 115 [var 0]], .sym 105 [var 0]⟩, by
    intro σ ps g hp hg hs
    cases h0 : lookupBinding σ 0 <;>
      simp [var, instSchema, instSchemaList, h0] at hp
    simp only [var, instSchema, instSchemaList, h0, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.head _) with
    | isWord64 hw =>
      exact .wellFormed hw (DependentTyping.HasType.word64Ty (Ξ := []) trivial (by decide))⟩

/-- Conversion: a term of type `A` has every well-formed type definitionally
equal to `A`. -/
@[expose] def convRule (C : Context) : Entry C :=
  ⟨⟨33, .kernelOnly, 0, [typedP 0 1, .sym 106 [var 1, var 2], .sym 105 [var 2]], typedP 0 2⟩, by
    intro σ ps g hp hg hs
    cases h0 : lookupBinding σ 0 <;> cases h1 : lookupBinding σ 1 <;>
      cases h2 : lookupBinding σ 2 <;>
      simp [var, typedP, instSchema, instSchemaList, h0, h1, h2] at hp
    simp only [var, typedP, instSchema, instSchemaList, h0, h2, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.head _) with
    | hasType hx hA ht =>
      cases hs _ (.tail _ (.head _)) with
      | defEq hA' hB conv =>
        cases Option.some.inj (hA.symm.trans hA')
        cases hs _ (.tail _ (.tail _ (.head _))) with
        | wellFormed hB' wf =>
          cases Option.some.inj (hB.symm.trans hB')
          exact .hasType hx hB (.subType ht (.conv conv) wf)⟩

/-- Application at a usable grade: the function has a dependent function
type, the argument has its domain, and the result type is the codomain
instantiated at the argument. -/
@[expose] def appRule (C : Context) (q : FIPGrade) (valid : q ≠ .bot ∧ q ≠ .zero) : Entry C :=
  ⟨⟨34, .kernelOnly, 0,
      [typedP 0 1, typedP 2 3,
       .sym 111 [.sym (DependentTyping.gradeToCode q) [], var 3, var 4, var 1],
       .sym 110 [.sym (DependentTyping.gradeToCode q) [], var 0, var 2, var 5],
       .sym 112 [var 4, var 2, var 6]],
      typedP 5 6⟩, by
    intro σ ps g hp hg hs
    cases h0 : lookupBinding σ 0 <;> cases h1 : lookupBinding σ 1 <;>
      cases h2 : lookupBinding σ 2 <;> cases h3 : lookupBinding σ 3 <;>
      cases h4 : lookupBinding σ 4 <;> cases h5 : lookupBinding σ 5 <;>
      cases h6 : lookupBinding σ 6 <;>
      simp [var, typedP, instSchema, instSchemaList, h0, h1, h2, h3, h4, h5, h6] at hp
    simp only [var, typedP, instSchema, instSchemaList, h5, h6, Option.some.injEq] at hg
    subst ps g
    cases hs _ (.tail _ (.tail _ (.head _))) with
    | isPi hc₁ hA hB hP =>
      cases gradeToCode_inj hc₁
      cases hs _ (.tail _ (.tail _ (.tail _ (.head _)))) with
      | isApp hc₂ hF hX hT =>
        cases gradeToCode_inj hc₂
        cases hs _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) with
        | isInst hB' hX' hR =>
          cases Option.some.inj (hB.symm.trans hB')
          cases Option.some.inj (hX.symm.trans hX')
          have hf := (hs _ (.head _)).typing hF hP
          have hx := (hs _ (.tail _ (.head _))).typing hX hA
          have eq : DependentTyping.argStratum .one q = .one := by
            cases q <;> first | rfl | exact False.elim (valid.2 rfl)
          exact .hasType hT hR
            (DependentTyping.HasType.app (γ₂ := []) valid.1 hf (by rw [eq]; exact hx) .nil .nil)⟩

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

/-- Admission by controlled evaluation uses the same environments and arena
handles as tape replay. A fuel stop with unequal results gives no rule. -/
@[expose] def controlledConversion? (C : Context) (fuel i j : Nat) : Option (Entry C) := do
  let x ← observed (C.read i)
  let y ← observed (C.read j)
  if ok : convUnder C.env C.policy fuel x.val y.val = true then
    return groundRule (Meaning C) 6 0 [] (convEq i j) (fun _ =>
      .conv x.property y.property (convUnder_sound C.env C.policy fuel x.val y.val ok))
  else none

/-- Data supplied by the caller. Rule indices are positions in this list.
The builder checks the required side conditions. In particular, a join
requires its conversion, typing and payload facts when the tape runs. -/
inductive ObjectRuleSpec where
  | refl (i : Nat)
  | symm
  | trans
  | conversion (i j : Nat) (tape : Array ConvTapeStep)
  | congruence (q : FIPGrade) (f g a b fa gb : Nat)
  | checkType (fuel i ty : Nat)
  | controlled (fuel i j : Nat)
  | certCut (fuel k : Nat)
  | join (i j ty k : Nat)
  | isApp (q : FIPGrade) (f a t : Nat)
  | isPi (q : FIPGrade) (a b p : Nat)
  | isInst (b x r : Nat)
  | isLit (t : Nat)
  | isBin (op : BinPrim64) (a b t : Nat)
  | isWord64 (w : Nat)
  | defEq (i j : Nat) (tape : Array ConvTapeStep)
  | lit
  | bin
  | wordType
  | conv
  | app (q : FIPGrade)

@[expose] def buildObjectEntry? (C : Context) : ObjectRuleSpec → Option (Entry C)
  | .refl i => (observed (C.read i)).map fun x => reflRule C i x.property
  | .symm => some (symmRule C)
  | .trans => some (transRule C)
  | .conversion i j tape => conversion? C i j tape
  | .congruence q f g a b fa gb => congruence? C q f g a b fa gb
  | .checkType fuel i ty => checkType? C fuel i ty
  | .controlled fuel i j => controlledConversion? C fuel i j
  | .certCut fuel k => certCut? C fuel k
  | .join i j ty k => some (joinRule C i j ty k)
  | .isApp q f a t => isApp? C q f a t
  | .isPi q a b p => isPi? C q a b p
  | .isInst b x r => isInst? C b x r
  | .isLit t => isLit? C t
  | .isBin op a b t => isBin? C op a b t
  | .isWord64 w => isWord64? C w
  | .defEq i j tape => defEq? C i j tape
  | .lit => some (litRule C)
  | .bin => some (binRule C)
  | .wordType => some (wordTypeRule C)
  | .conv => some (convRule C)
  | .app q => if h : q ≠ .bot ∧ q ≠ .zero then some (appRule C q h) else none

private theorem observed_some {α : Type} {o : Option α} {x : α} (h : o = some x) :
    observed o = some ⟨x, h⟩ := by
  subst o
  rfl

/-- Admission of a controlled leaf is exact on readable handles, including
the positive direction when the evaluator finds a common result. -/
theorem controlled_admission {C : Context} {i j : Nat} {x y : ABT}
    (hx : C.read i = some x) (hy : C.read j = some y) (fuel : Nat) :
    (buildObjectEntry? C (.controlled fuel i j)).isSome =
      convUnder C.env C.policy fuel x y := by
  simp only [buildObjectEntry?, controlledConversion?, observed_some hx, observed_some hy,
    bind, Option.bind]
  split
  · rename_i ok
    exact ok.symm
  · rename_i bad
    exact (Bool.eq_false_iff.mpr bad).symm

/-- Exact arena-handle matching characterization. -/
private theorem observed_bind_isSome {α β : Type} {o : Option α}
    {f : { x // o = some x } → Option β} :
    ((observed o).bind f).isSome = true ↔
      ∃ (x : α) (hx : o = some x), (f ⟨x, hx⟩).isSome = true := by
  cases o with
  | none => simp [observed]
  | some x => simp [observed]

theorem Context.matchesAt_isSome_iff (C : Context) (i : Nat) (x : ABT) :
    (C.matchesAt i x).isSome = true ↔ C.read i = some x := by
  change ((observed (C.read i)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨y, hy, hok⟩
    dsimp only at hok
    by_cases he : abtEq y x = true
    · rw [eq_of_abtEq he] at hy
      exact hy
    · simp [he] at hok
  · intro hx
    refine ⟨x, hx, ?_⟩
    dsimp only
    simp [abtEq_refl x]

private theorem matchesAt_bind_isSome {C : Context} {i : Nat} {x : ABT} {β : Type}
    {f : { _u : Unit // C.read i = some x } → Option β} :
    ((C.matchesAt i x).bind f).isSome = true ↔
      ∃ (h : C.read i = some x), (f ⟨(), h⟩).isSome = true := by
  cases hm : C.matchesAt i x with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro h
    have hSome := (C.matchesAt_isSome_iff i x).mpr h
    rw [hm] at hSome
    cases hSome
  | some u =>
    rcases u with ⟨⟨⟩, hu⟩
    simp only [Option.bind_some]
    exact ⟨fun hf => ⟨hu, hf⟩, fun ⟨_, hf⟩ => hf⟩

theorem literalContext_matchesAt_witness :
    (literalContext.matchesAt 0 (mkPrimLit 42)).isSome = true ∧
    (literalContext.matchesAt 0 (mkPrimLit 43)).isSome = false ∧
    (literalContext.matchesAt 1 (mkPrimLit 42)).isSome = false := by
  refine ⟨(literalContext.matchesAt_isSome_iff 0 (mkPrimLit 42)).mpr rfl, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    have heq := (literalContext.matchesAt_isSome_iff 0 (mkPrimLit 43)).mp h
    change some (mkPrimLit 42) = some (mkPrimLit 43) at heq
    cases heq
  · apply Bool.eq_false_iff.mpr
    intro h
    have heq := (literalContext.matchesAt_isSome_iff 1 (mkPrimLit 42)).mp h
    change none = some (mkPrimLit 42) at heq
    cases heq

/-- Unconditional structural rule constructors always admit their exact schema entry. -/
theorem buildObjectEntry_structural_some (C : Context) (i j ty k : Nat) :
    buildObjectEntry? C .symm = some (symmRule C) ∧
    buildObjectEntry? C .trans = some (transRule C) ∧
    buildObjectEntry? C (.join i j ty k) = some (joinRule C i j ty k) ∧
    buildObjectEntry? C .lit = some (litRule C) ∧
    buildObjectEntry? C .bin = some (binRule C) ∧
    buildObjectEntry? C .wordType = some (wordTypeRule C) ∧
    buildObjectEntry? C .conv = some (convRule C) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem observed_isSome {α : Type} (o : Option α) :
    (observed o).isSome = o.isSome := by
  cases o <;> rfl

theorem refl_admission (C : Context) (i : Nat) :
    (buildObjectEntry? C (.refl i)).isSome = true ↔ (C.read i).isSome = true := by
  change ((observed (C.read i)).map _).isSome = true ↔ _
  rw [Option.isSome_map, observed_isSome]

theorem app_admission (C : Context) (q : FIPGrade) :
    (buildObjectEntry? C (.app q)).isSome = true ↔ q ≠ .bot ∧ q ≠ .zero := by
  unfold buildObjectEntry?
  by_cases h : q ≠ .bot ∧ q ≠ .zero
  · simp [h]
  · simp [h]

theorem app_admission_grades (C : Context) :
    (buildObjectEntry? C (.app .omega)).isSome = true ∧
    (buildObjectEntry? C (.app .lin)).isSome = true ∧
    (buildObjectEntry? C (.app .linExact)).isSome = true ∧
    (buildObjectEntry? C (.app .uniq)).isSome = true ∧
    buildObjectEntry? C (.app .bot) = none ∧
    buildObjectEntry? C (.app .zero) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem conversion_admission (C : Context) (i j : Nat) (tape : Array ConvTapeStep) :
    (buildObjectEntry? C (.conversion i j tape)).isSome = true ↔
      checkConvTape C.cam C.env C.policy tape = some (i, j) := by
  unfold buildObjectEntry? conversion?
  by_cases h : checkConvTape C.cam C.env C.policy tape = some (i, j)
  · simp [h]
  · simp [h]

theorem defEq_admission (C : Context) (i j : Nat) (tape : Array ConvTapeStep) :
    (buildObjectEntry? C (.defEq i j tape)).isSome = true ↔
      checkConvTape C.cam C.env C.policy tape = some (i, j) ∧
      tapeGuard .typed C.cam C.env tape = true := by
  unfold buildObjectEntry? defEq?
  by_cases h : checkConvTape C.cam C.env C.policy tape = some (i, j) ∧
      tapeGuard .typed C.cam C.env tape = true
  · simp [h]
  · simp [h]

theorem certCut_admission (C : Context) (fuel k : Nat) :
    (buildObjectEntry? C (.certCut fuel k)).isSome = true ↔
      ∃ p, C.cuts[k]? = some p ∧ checkCertCutPayload .kernelOnly fuel p = true := by
  change ((observed C.cuts[k]?).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨p, hp, hok⟩
    dsimp only at hok
    by_cases h : checkCertCutPayload .kernelOnly fuel p = true
    · exact ⟨p, hp, h⟩
    · simp [h] at hok
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    dsimp only
    simp [h]

theorem isWord64_admission (C : Context) (w : Nat) :
    (buildObjectEntry? C (.isWord64 w)).isSome = true ↔
      C.read w = some DependentTyping.mkWord64Ty := by
  change ((C.matchesAt w DependentTyping.mkWord64Ty).bind _).isSome = true ↔ _
  rw [matchesAt_bind_isSome]
  simp

theorem isLit_admission (C : Context) (t : Nat) :
    (buildObjectEntry? C (.isLit t)).isSome = true ↔
      ∃ w, C.read t = some (mkPrimLit w) := by
  change ((observed (C.read t)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨x, hx, hok⟩
    dsimp only at hok
    cases hl : asPrimLit64? x with
    | none => rw [hl] at hok; cases hok
    | some w =>
      rw [hl] at hok
      change ((C.matchesAt t (mkPrimLit w)).bind _).isSome = true at hok
      obtain ⟨ht, _⟩ := matchesAt_bind_isSome.mp hok
      exact ⟨w, ht⟩
  · rintro ⟨w, ht⟩
    refine ⟨mkPrimLit w, ht, ?_⟩
    dsimp only [asPrimLit64?, mkPrimLit]
    change ((C.matchesAt t (mkPrimLit w)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨ht, rfl⟩

theorem isApp_admission (C : Context) (q : FIPGrade) (f a t : Nat) :
    (buildObjectEntry? C (.isApp q f a t)).isSome = true ↔
      ∃ F X, C.read f = some F ∧ C.read a = some X ∧ C.read t = some (DependentTyping.mkApp q F X) := by
  change ((observed (C.read f)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨F, hF, h1⟩
    change ((observed (C.read a)).bind _).isSome = true at h1
    obtain ⟨X, hX, h2⟩ := observed_bind_isSome.mp h1
    change ((C.matchesAt t (DependentTyping.mkApp q F X)).bind _).isSome = true at h2
    obtain ⟨hT, _⟩ := matchesAt_bind_isSome.mp h2
    exact ⟨F, X, hF, hX, hT⟩
  · rintro ⟨F, X, hF, hX, hT⟩
    refine ⟨F, hF, ?_⟩
    change ((observed (C.read a)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨X, hX, ?_⟩
    change ((C.matchesAt t (DependentTyping.mkApp q F X)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨hT, rfl⟩

theorem isPi_admission (C : Context) (q : FIPGrade) (a b p : Nat) :
    (buildObjectEntry? C (.isPi q a b p)).isSome = true ↔
      ∃ A B, C.read a = some A ∧ C.read b = some B ∧ C.read p = some (DependentTyping.mkPi q A B) := by
  change ((observed (C.read a)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨A, hA, h1⟩
    change ((observed (C.read b)).bind _).isSome = true at h1
    obtain ⟨B, hB, h2⟩ := observed_bind_isSome.mp h1
    change ((C.matchesAt p (DependentTyping.mkPi q A B)).bind _).isSome = true at h2
    obtain ⟨hP, _⟩ := matchesAt_bind_isSome.mp h2
    exact ⟨A, B, hA, hB, hP⟩
  · rintro ⟨A, B, hA, hB, hP⟩
    refine ⟨A, hA, ?_⟩
    change ((observed (C.read b)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨B, hB, ?_⟩
    change ((C.matchesAt p (DependentTyping.mkPi q A B)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨hP, rfl⟩

theorem isInst_admission (C : Context) (b x r : Nat) :
    (buildObjectEntry? C (.isInst b x r)).isSome = true ↔
      ∃ B X, C.read b = some B ∧ C.read x = some X ∧ C.read r = some (substAt 0 X B) := by
  change ((observed (C.read b)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨B, hB, h1⟩
    change ((observed (C.read x)).bind _).isSome = true at h1
    obtain ⟨X, hX, h2⟩ := observed_bind_isSome.mp h1
    change ((C.matchesAt r (substAt 0 X B)).bind _).isSome = true at h2
    obtain ⟨hR, _⟩ := matchesAt_bind_isSome.mp h2
    exact ⟨B, X, hB, hX, hR⟩
  · rintro ⟨B, X, hB, hX, hR⟩
    refine ⟨B, hB, ?_⟩
    change ((observed (C.read x)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨X, hX, ?_⟩
    change ((C.matchesAt r (substAt 0 X B)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨hR, rfl⟩

theorem isBin_admission (C : Context) (op : BinPrim64) (a b t : Nat) :
    (buildObjectEntry? C (.isBin op a b t)).isSome = true ↔
      ∃ A B, C.read a = some A ∧ C.read b = some B ∧ C.read t = some (mkPrimBin op A B) := by
  change ((observed (C.read a)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨A, hA, h1⟩
    change ((observed (C.read b)).bind _).isSome = true at h1
    obtain ⟨B, hB, h2⟩ := observed_bind_isSome.mp h1
    change ((C.matchesAt t (mkPrimBin op A B)).bind _).isSome = true at h2
    obtain ⟨hT, _⟩ := matchesAt_bind_isSome.mp h2
    exact ⟨A, B, hA, hB, hT⟩
  · rintro ⟨A, B, hA, hB, hT⟩
    refine ⟨A, hA, ?_⟩
    change ((observed (C.read b)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨B, hB, ?_⟩
    change ((C.matchesAt t (mkPrimBin op A B)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨hT, rfl⟩

theorem congruence_admission (C : Context) (q : FIPGrade) (f g a b fa gb : Nat) :
    (buildObjectEntry? C (.congruence q f g a b fa gb)).isSome = true ↔
      ∃ F G A B, C.read f = some F ∧ C.read g = some G ∧ C.read a = some A ∧ C.read b = some B ∧
        C.read fa = some (DependentTyping.mkApp q F A) ∧
        C.read gb = some (DependentTyping.mkApp q G B) := by
  change ((observed (C.read f)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨F, hF, h1⟩
    change ((observed (C.read g)).bind _).isSome = true at h1
    obtain ⟨G, hG, h2⟩ := observed_bind_isSome.mp h1
    change ((observed (C.read a)).bind _).isSome = true at h2
    obtain ⟨A, hA, h3⟩ := observed_bind_isSome.mp h2
    change ((observed (C.read b)).bind _).isSome = true at h3
    obtain ⟨B, hB, h4⟩ := observed_bind_isSome.mp h3
    change ((C.matchesAt fa (DependentTyping.mkApp q F A)).bind _).isSome = true at h4
    obtain ⟨hFa, h5⟩ := matchesAt_bind_isSome.mp h4
    change ((C.matchesAt gb (DependentTyping.mkApp q G B)).bind _).isSome = true at h5
    obtain ⟨hGb, _⟩ := matchesAt_bind_isSome.mp h5
    exact ⟨F, G, A, B, hF, hG, hA, hB, hFa, hGb⟩
  · rintro ⟨F, G, A, B, hF, hG, hA, hB, hFa, hGb⟩
    refine ⟨F, hF, ?_⟩
    change ((observed (C.read g)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨G, hG, ?_⟩
    change ((observed (C.read a)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨A, hA, ?_⟩
    change ((observed (C.read b)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨B, hB, ?_⟩
    change ((C.matchesAt fa (DependentTyping.mkApp q F A)).bind _).isSome = true
    refine matchesAt_bind_isSome.mpr ⟨hFa, ?_⟩
    change ((C.matchesAt gb (DependentTyping.mkApp q G B)).bind _).isSome = true
    exact matchesAt_bind_isSome.mpr ⟨hGb, rfl⟩

theorem checkType_admission (C : Context) (fuel i ty : Nat) :
    (buildObjectEntry? C (.checkType fuel i ty)).isSome = true ↔
      ∃ x A, C.read i = some x ∧ C.read ty = some A ∧
        DependentTyping.checkCore C.env C.policy fuel [] .one .M0 fuel x A = some [] := by
  change ((observed (C.read i)).bind _).isSome = true ↔ _
  rw [observed_bind_isSome]
  constructor
  · rintro ⟨x, hx, h1⟩
    change ((observed (C.read ty)).bind _).isSome = true at h1
    obtain ⟨A, hA, h2⟩ := observed_bind_isSome.mp h1
    dsimp only at h2
    cases hc : DependentTyping.checkCore C.env C.policy fuel [] .one .M0 fuel x A with
    | none => simp [hc] at h2
    | some cs =>
      cases cs with
      | nil => exact ⟨x, A, hx, hA, hc⟩
      | cons _ _ => simp [hc] at h2
  · rintro ⟨x, A, hx, hA, hc⟩
    refine ⟨x, hx, ?_⟩
    change ((observed (C.read ty)).bind _).isSome = true
    refine observed_bind_isSome.mpr ⟨A, hA, ?_⟩
    dsimp only
    split
    · rfl
    · grind

/-- Closed positive and negative witnesses for `conversion?`, `defEq?`, and `certCut?`. -/
theorem objectRule_admission_witnesses :
    let ccCtx : Context := { literalContext with cuts := #[.cc sampleCcClaim sampleCcCert] }
    (buildObjectEntry? literalContext (.conversion 0 0 #[.refl 0])).isSome = true ∧
    (buildObjectEntry? literalContext (.conversion 0 1 #[.refl 0])).isSome = false ∧
    (buildObjectEntry? literalContext (.defEq 0 0 #[.refl 0])).isSome = true ∧
    (buildObjectEntry? literalContext (.defEq 0 1 #[.refl 0])).isSome = false ∧
    (buildObjectEntry? ccCtx (.certCut 10 0)).isSome = true ∧
    (buildObjectEntry? ccCtx (.certCut 0 0)).isSome = false ∧
    (buildObjectEntry? ccCtx (.certCut 10 1)).isSome = false := by
  intro ccCtx
  refine ⟨(conversion_admission _ _ _ _).mpr rfl,
    Bool.eq_false_iff.mpr (fun h => by have heq := (conversion_admission _ _ _ _).mp h; cases heq),
    (defEq_admission _ _ _ _).mpr ⟨rfl, by
      rw [tapeGuard, Array.all_eq_true]
      intro i hi
      have h0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst h0
      rfl⟩,
    Bool.eq_false_iff.mpr (fun h => by have heq := ((defEq_admission _ _ _ _).mp h).1; cases heq),
    (certCut_admission _ _ _).mpr ⟨_, rfl, rfl⟩,
    Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨p, hp, hok⟩ := (certCut_admission _ _ _).mp h
      cases Option.some.inj hp
      cases hok),
    Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨_, hp, _⟩ := (certCut_admission _ _ _).mp h
      cases hp)⟩

/-- Failure to establish a model, a missing handle, or agreement in this
model is inconclusive. Only separation refutes a conversion. -/
@[expose] def refuteSem (C : Context) (g : GroundTerm) : Bool :=
  match C.model with
  | none => false
  | some M => refuteConversion C.cam M.val g

theorem refuteSem_sound (C : Context) (g : GroundTerm)
    (flag : refuteSem C g = true) : ¬ Meaning C g := by
  unfold refuteSem at flag
  cases h : C.model with
  | none => rw [h] at flag; cases flag
  | some M =>
    rw [h] at flag
    intro proof
    cases proof with
    | conv hi hj e => exact refuteConversion_sound M.property flag (.intro hi hj e)
    | _ => cases flag

/-- With no global definitions, two different literal words are separated
at every fuel budget. They can neither be asserted as a controlled rule
nor proved by another admitted rule in the same context. -/
theorem distinct_literals {code : KernelArena} {cuts : Array CertCutPayload}
    {i j : Nat} {a b : UInt64}
    (hx : arenaGet? code.cam i = some (mkPrimLit a))
    (hy : arenaGet? code.cam j = some (mkPrimLit b)) (ne : a ≠ b) (fuel : Nat) :
    let C := Context.withoutDefinitions code cuts
    refuteSem C (convEq i j) = true ∧ ¬ Meaning C (convEq i j) ∧
      (buildObjectEntry? C (.controlled fuel i j)).isSome = false := by
  intro C
  have flag : refuteSem C (convEq i j) = true := by
    simp only [C, Context.withoutDefinitions, refuteSem, Context.cam, convEq, refuteConversion,
      ↓reduceIte, hx, hy, WordModel.den_lit]
    exact decide_eq_true ne
  have impossible := refuteSem_sound C _ flag
  refine ⟨flag, impossible, ?_⟩
  rw [controlled_admission (C := C) (i := i) (j := j)
    (x := mkPrimLit a) (y := mkPrimLit b) hx hy]
  apply Bool.eq_false_iff.mpr
  intro h
  exact impossible (.conv (x := mkPrimLit a) (y := mkPrimLit b) hx hy
    (convUnder_sound C.env C.policy fuel _ _ h))

/-- Register exactly the supplied rules. Replay a supplied tape to establish
liveness, so an empty registry or a registry without a derivation fails. -/
@[expose] def objectJudge? (C : Context) (specs : List ObjectRuleSpec) (live : ArenaDerivCert) :
    Option (GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr) := do
  let entries ← mapOptionList (buildObjectEntry? C) specs
  let witness ← observed (live.conclusionWith? (checkedRuleSet entries))
  return mkGoalBoundArenaJudge (Meaning C) (checkedRuleSet entries) (checkedRuleSet_sound entries)
    (refuteSem C) (refuteSem_sound C) ⟨live, witness.val, witness.property⟩

/-- The judge can be constructed for a real code arena, and its witness
cannot be retargeted to a missing node even if the budget increases. -/
theorem literalJudge_witness :
    let c : ArenaDerivCert :=
      ⟨⟨#[⟨0, #[]⟩, ⟨convEqTag, #[0,0]⟩]⟩, #[⟨0, [], [], 1⟩], .kernelOnly, 0⟩
    literalContext.code.arena.readAt 1 0 = some (mkPrimLit 42) ∧
    (∀ n, literalContext.policy n = false) ∧
    ∃ J, objectJudge? literalContext [.refl 0] c = some J ∧
      J.check .kernelOnly 1 (convEq 0 0) c = .ok ∧
      J.check .kernelOnly 2 (convEq 0 1) c = .refused .conclusionMismatch :=
  ⟨rfl, fun _ => rfl, _, rfl, rfl, rfl⟩

theorem objectJudge_sound {C : Context} {specs : List ObjectRuleSpec} {live : ArenaDerivCert}
    {J : GoalBoundJudgeSpec GroundTerm ArenaDerivCert DerivJudgeErr}
    (made : objectJudge? C specs live = some J)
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

/-- Replay with explicit accounting admits descriptors by the same checks as
judge registration. One malformed descriptor invalidates the whole table. -/
@[expose] def replayObject? (C : Context) (specs : List ObjectRuleSpec) (c : ArenaDerivCert)
    (cap : Nat) : Option (GroundTerm × ReplayCosts) := do
  let entries ← mapOptionList (buildObjectEntry? C) specs
  replayWithAccounting? (checkedRuleSet entries) c cap

theorem replayObject_sound {C : Context} {specs : List ObjectRuleSpec} {c : ArenaDerivCert}
    {cap : Nat} {g : GroundTerm} {s : ReplayCosts}
    (ok : replayObject? C specs c cap = some (g,s)) :
    Meaning C g ∧ s.horizons.size = c.tape.size ∧ s.tapeWork ≤ c.lobBudget ∧
      ∃ h, s.maxPlusHorizon = some h ∧ h ≤ cap ∧ h ≤ s.tapeWork := by
  obtain ⟨entries, _, replay⟩ := Option.bind_eq_some_iff.mp ok
  exact accounted_sound C entries c replay

open Aurora.Core.DependentTyping in
/-- One typed application, with a genuine arithmetic conversion below it
and a discharged domain proof. The typing of the argument and of the
application is derived on the tape from the schematic rules and arena facts.
Mutations target the result handle, a premise index, a withheld fact, two
false arena facts and both replay budgets. -/
@[expose] def registrySmoke : Bool := Id.run do
  let fn := mkLam .omega mkWord64Ty (mkPrimLit 7)
  let arg := mkPrimBin .add (mkPrimLit 2) (mkPrimLit 3)
  let some (arena, f) := KernelArena.empty.intern? fn | return false
  let some (arena, p) := arena.intern? (mkPi .omega mkWord64Ty mkWord64Ty) | return false
  let some (arena, t) := arena.intern? mkWord64Ty | return false
  let some (arena, a) := arena.intern? arg | return false
  let some (arena, b) := arena.intern? (mkPrimLit 5) | return false
  let some (arena, x) := arena.intern? (mkApp .omega fn arg) | return false
  let some (arena, y) := arena.intern? (mkApp .omega fn (mkPrimLit 5)) | return false
  let some (arena, l2) := arena.intern? (mkPrimLit 2) | return false
  let some (arena, l3) := arena.intern? (mkPrimLit 3) | return false
  let w := gradeToCode .omega
  let C := Context.withoutDefinitions arena #[.grobner sampleGrobnerClaim sampleGrobnerCert]
  -- The application needs reflexivity on its function and controlled
  -- conversion on its argument. Its abstraction is typed by checkCore.
  let specs : List ObjectRuleSpec :=
    [.refl f, .controlled 1 a b, .symm, .trans, .congruence .omega f f a b x y,
     .checkType 8 f p, .isWord64 t, .isLit l2, .isLit l3, .isBin .add l2 l3 a,
     .lit, .bin, .isPi .omega t t p, .isApp .omega f a x, .isInst t a t,
     .app .omega, .certCut 45 0, .join x y t 0]
  let G : GroundArena := ⟨#[
    ⟨f, #[]⟩, ⟨p, #[]⟩, ⟨t, #[]⟩, ⟨a, #[]⟩, ⟨b, #[]⟩, ⟨x, #[]⟩, ⟨y, #[]⟩, ⟨0, #[]⟩,
    ⟨l2, #[]⟩, ⟨l3, #[]⟩, ⟨w, #[]⟩,
    ⟨convEqTag, #[0,0]⟩, ⟨convEqTag, #[3,4]⟩, ⟨convEqTag, #[5,6]⟩,
    ⟨102, #[0,1]⟩, ⟨115, #[2]⟩, ⟨113, #[8]⟩, ⟨113, #[9]⟩,
    ⟨102, #[8,2]⟩, ⟨102, #[9,2]⟩, ⟨114, #[8,9,3]⟩, ⟨102, #[3,2]⟩,
    ⟨111, #[10,2,2,1]⟩, ⟨110, #[10,0,3,5]⟩, ⟨112, #[2,3,2]⟩,
    ⟨102, #[5,2]⟩, ⟨103, #[7]⟩, ⟨104, #[5,6,2,7]⟩]⟩
  let tape : Array DerivTapeEntry := #[
    ⟨0, [], [], 11⟩, ⟨1, [], [], 12⟩, ⟨4, [], [0,1], 13⟩, ⟨5, [], [], 14⟩,
    ⟨6, [], [], 15⟩, ⟨7, [], [], 16⟩, ⟨8, [], [], 17⟩,
    ⟨10, [(0,8),(1,2)], [5,4], 18⟩, ⟨10, [(0,9),(1,2)], [6,4], 19⟩,
    ⟨9, [], [], 20⟩, ⟨11, [(0,8),(1,9),(2,2),(3,3)], [7,8,4,9], 21⟩,
    ⟨12, [], [], 22⟩, ⟨13, [], [], 23⟩, ⟨14, [], [], 24⟩,
    ⟨15, [(0,0),(1,1),(2,3),(3,2),(4,2),(5,5),(6,2)], [3,10,11,12,13], 25⟩,
    ⟨16, [], [], 26⟩, ⟨17, [], [2,14,15], 27⟩]
  let c : ArenaDerivCert := ⟨G, tape, .kernelOnly, 1⟩
  let goal := certified x y t 0
  let some J := objectJudge? C specs c | return false
  return isJudgeOk (J.check .kernelOnly 18 goal c) &&
    refuteSem C (convEq l2 b) &&
    decide (J.check .kernelOnly 18 (convEq l2 b) c = .refused .claimRefuted) &&
    !refuteSem C (convEq a b) &&
    (objectJudge? C (specs ++ [.controlled 1 l2 b]) c).isNone &&
    (objectJudge? C specs {c with lobBudget := 0}).isNone &&
    (buildObjectEntry? C (.app .zero)).isNone &&
    (buildObjectEntry? C (.app .bot)).isNone &&
    (buildObjectEntry? C (.certCut 0 0)).isNone &&
    (buildObjectEntry? C (.certCut 45 1)).isNone &&
    (buildObjectEntry? C (.conversion a b #[.prim64Bin .add 2 3 a b])).isSome &&
    (buildObjectEntry? C (.defEq a l2 #[.prim64Bin .add 2 3 a b])).isNone &&
    (buildObjectEntry? C (.controlled 0 a b)).isNone &&
    !isJudgeOk (J.check .kernelOnly 18 (certified y x t 0) c) &&
    !isJudgeOk (J.check .kernelOnly 18 goal {c with tape := tape.set 16 ⟨17, [], [2,14,14], 27⟩}) &&
    -- The argument's type is not derivable once its word-type fact is withheld.
    !isJudgeOk (J.check .kernelOnly 18 goal {c with tape := tape.set 4 ⟨6, [], [], 16⟩}) &&
    (buildObjectEntry? C (.isInst t a p)).isNone &&
    -- A tape that ends at other handles proves nothing about `a` and `b`.
    (buildObjectEntry? C (.conversion a l2 #[.prim64Bin .add 2 3 a b])).isNone &&
    (buildObjectEntry? C (.defEq a b #[.prim64Bin .add 2 3 a b])).isSome &&
    (buildObjectEntry? C (.isApp .omega f b x)).isNone &&
    (replayObject? C specs c 1).isSome &&
    (replayObject? C specs c 0).isNone &&
    (replayObject? C specs {c with lobBudget := 0} 1).isNone

end Aurora.Core.Judge.ObjectRules
end
