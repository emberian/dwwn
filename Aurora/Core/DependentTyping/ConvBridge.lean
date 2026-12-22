module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Typing
public import Aurora.Core.JudgeSpec.ConvModel
public import Aurora.Core.JudgeSpec.ConvTapeSound
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

/-!
# The typed profile of conversion and definitional equality

`ConvABT` is joinability under parallel reduction and is the definitional
equality of `HasType`. The conversion relation replayed by tapes is
`ConvRelIn G`, indexed by a guard.

The typed guard disables the ring laws, requires the producer of a contracted
cut to be substitution-safe, and requires an unfolded body to be closed and
substitution-safe. Under it, conversion is included in `ConvABT`, so a
derivation in that profile discharges the conversion premise of a typing rule,
in every environment.

The kernel profile as it stands cannot simply be extended with application β:
on untyped terms, with its unrestricted negative cut, the two together make
zero and one convertible (`ring_and_betaApp_collapse`; the witness is a
self-application, which has no type). Nothing here speaks about a profile
with a restricted cut, or about a relation on well-typed terms only.
-/

public section

namespace Aurora.Core.Judge

open Aurora.Core Aurora.Core.ABT Aurora.Core.DependentTyping

/-- The fragment of conversion that is definitional for typing. -/
@[expose] def ConvGuard.typed : ConvGuard :=
  ⟨false, isSubstSafeABT, fun body => !(summaryOf body).looseB && isSubstSafeABT body⟩

end Aurora.Core.Judge

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## Congruence of joinability -/

/-- Reflexive-transitive closure of parallel reduction on a spine. -/
inductive ParStepsKids (E : GlobalEnv) (U : UnfoldSet) :
    {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop where
  | refl {ks : List Nat} (k : ScopedKids ks) : ParStepsKids E U k k
  | step {ks : List Nat} {a b c : ScopedKids ks} :
      ParRedKids E U a b → ParStepsKids E U b c → ParStepsKids E U a c

theorem ParStepsKids.trans {E : GlobalEnv} {U : UnfoldSet} {ks : List Nat}
    {a b c : ScopedKids ks} (h₁ : ParStepsKids E U a b) (h₂ : ParStepsKids E U b c) :
    ParStepsKids E U a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem ParStepsKids.node {E : GlobalEnv} {U : UnfoldSet} (op : KernelOp)
    {a b : ScopedKids op.valence} (h : ParStepsKids E U a b) :
    ParStepsABT E U (.node op a) (.node op b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.congNode op hs) ih

private theorem ParStepsKids.consHead {E : GlobalEnv} {U : UnfoldSet} (k : Nat) {ks : List Nat}
    {b₁ b₂ : ABT} (r : ScopedKids ks) (hb : ParStepsABT E U b₁ b₂) :
    ParStepsKids E U (.cons k b₁ r) (.cons k b₂ r) := by
  induction hb with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.cons k hs (.refl r)) ih

private theorem ParStepsKids.consTail {E : GlobalEnv} {U : UnfoldSet} (k : Nat) {ks : List Nat}
    (b : ABT) {r₁ r₂ : ScopedKids ks} (hr : ParStepsKids E U r₁ r₂) :
    ParStepsKids E U (.cons k b r₁) (.cons k b r₂) := by
  induction hr with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.cons k (.refl b) hs) ih

theorem ParStepsKids.cons {E : GlobalEnv} {U : UnfoldSet} (k : Nat) {ks : List Nat}
    {b₁ b₂ : ABT} {r₁ r₂ : ScopedKids ks}
    (hb : ParStepsABT E U b₁ b₂) (hr : ParStepsKids E U r₁ r₂) :
    ParStepsKids E U (.cons k b₁ r₁) (.cons k b₂ r₂) :=
  (ParStepsKids.consHead k r₁ hb).trans (ParStepsKids.consTail k b₂ hr)

/-- Joinability of two spines. -/
@[expose] def ConvKids (E : GlobalEnv) (U : UnfoldSet) {ks : List Nat}
    (a b : ScopedKids ks) : Prop :=
  ∃ c : ScopedKids ks, ParStepsKids E U a c ∧ ParStepsKids E U b c

/-- Definitional equality is a congruence for every operator. -/
theorem ConvABT.congNode {E : GlobalEnv} {U : UnfoldSet} (op : KernelOp)
    {a b : ScopedKids op.valence} (h : ConvKids E U a b) :
    ConvABT E U (.node op a) (.node op b) :=
  let ⟨c, ha, hb⟩ := h
  ⟨.node op c, ha.node op, hb.node op⟩

/-! ## The typed profile is definitional -/

mutual
  /-- A conversion in the typed profile is a definitional equality. -/
  theorem convRelIn_typed_convABT {E : GlobalEnv} {U : UnfoldSet} {a b : ABT} :
      ConvRelIn .typed E U a b → ConvABT E U a b
    | .refl t => .refl t
    | .symm h => (convRelIn_typed_convABT h).symm
    | .trans h₁ h₂ => (convRelIn_typed_convABT h₁).trans (convRelIn_typed_convABT h₂)
    | .congNode op hk => .congNode op (convRelKidsIn_typed_convKids hk)
    | .betaCut pol prod ty body _ safe =>
      ⟨_, .single (.betaCut pol (A := ty) safe (.refl prod) (.refl body)), .refl _⟩
    | .deltaUnfold sym body envSealed hDef ok guard => by
      have g : (!(summaryOf body).looseB && isSubstSafeABT body) = true := guard
      rw [Bool.and_eq_true, Bool.not_eq_true'] at g
      exact ⟨_, .single (.deltaConst sym body envSealed hDef g.1 g.2 ok), .refl _⟩
    | .prim64Bin op w₁ w₂ => ⟨_, .single (.prim64Bin op w₁ w₂), .refl _⟩
    | .prim64AddComm _ _ _ _ r | .prim64AddAssoc _ _ _ _ _ _ r | .prim64AddZero _ _ r
    | .prim64MulComm _ _ _ _ r | .prim64MulAssoc _ _ _ _ _ _ r | .prim64MulOne _ _ r
    | .prim64MulZero _ _ r | .prim64LeftDistrib _ _ _ _ _ _ r
    | .prim64SubAsAddNeg _ _ _ _ r => by cases r

  theorem convRelKidsIn_typed_convKids {E : GlobalEnv} {U : UnfoldSet} {ks : List Nat}
      {k₁ k₂ : ScopedKids ks} : ConvRelKidsIn .typed E U k₁ k₂ → ConvKids E U k₁ k₂
    | .nil => ⟨.nil, .refl _, .refl _⟩
    | .cons k hb hr =>
      let ⟨c, ha, hc⟩ := convRelIn_typed_convABT hb
      let ⟨cs, has, hcs⟩ := convRelKidsIn_typed_convKids hr
      ⟨.cons k c cs, .cons k ha has, .cons k hc hcs⟩
end

/-- The typed profile is a fragment of the relation the kernel replays. -/
theorem convRelIn_typed_convRel {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ConvRelIn .typed E U a b) : ConvRel E U a b :=
  h.weaken (ConvGuard.le_kernel _)

/-- A conversion in the typed profile discharges the conversion premise of
the typing rule, for open terms and every environment. -/
theorem HasType.convert {E : GlobalEnv} {U : UnfoldSet} {Ξ : DepCtx} {σ : Stratum}
    {m : AuroraMode} {γ : FIPVec} {t A B : ABT} {l : Nat} {g : Bool}
    (ht : HasType E U Ξ σ m γ t A) (conv : ConvRelIn .typed E U A B)
    (wf : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l g)) :
    HasType E U Ξ σ m γ t B :=
  .subType ht (.conv (convRelIn_typed_convABT conv)) wf

/-- A conversion tape that stays inside the typed profile proves a
definitional equality between the terms at its two endpoints. -/
theorem checkConvTape_typed_convABT (arena : Aurora.Proof.PresSquares.CamArena)
    (E : GlobalEnv) (U : UnfoldSet) (tape : Array ConvTapeStep)
    (guard : tapeGuard .typed arena E tape = true) {lhsH rhsH : Nat}
    (ok : checkConvTape arena E U tape = some (lhsH, rhsH)) :
    ∃ lhs rhs, arenaGet? arena lhsH = some lhs ∧ arenaGet? arena rhsH = some rhs ∧
      ConvABT E U lhs rhs := by
  obtain ⟨lhs, rhs, hl, hr, conv⟩ := checkConvTape_sound_in arena E U tape guard ok
  exact ⟨lhs, rhs, hl, hr, convRelIn_typed_convABT conv⟩

/-- Replaying such a tape discharges the conversion premise of the typing
rule for the terms stored at its endpoints. -/
theorem HasType.convert_by_tape {E : GlobalEnv} {U : UnfoldSet} {Ξ : DepCtx} {σ : Stratum}
    {m : AuroraMode} {γ : FIPVec} {t A B : ABT} {l : Nat} {g : Bool}
    (arena : Aurora.Proof.PresSquares.CamArena) (tape : Array ConvTapeStep) {lhsH rhsH : Nat}
    (ht : HasType E U Ξ σ m γ t A)
    (hA : arenaGet? arena lhsH = some A) (hB : arenaGet? arena rhsH = some B)
    (guard : tapeGuard .typed arena E tape = true)
    (ok : checkConvTape arena E U tape = some (lhsH, rhsH))
    (wf : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l g)) :
    HasType E U Ξ σ m γ t B := by
  obtain ⟨lhs, rhs, hl, hr, conv⟩ := checkConvTape_typed_convABT arena E U tape guard ok
  cases Option.some.inj (hl.symm.trans hA)
  cases Option.some.inj (hr.symm.trans hB)
  exact .subType ht (.conv conv) wf

/-! ## Consistency of definitional equality -/

theorem parSteps_lit_inv {E : GlobalEnv} {U : UnfoldSet} {w : UInt64} {C : ABT}
    (h : ParStepsABT E U (mkPrimLit w) C) : C = mkPrimLit w := by
  suffices ∀ {src C : ABT}, ParStepsABT E U src C → src = mkPrimLit w → C = mkPrimLit w from
    this h rfl
  intro src C hs
  induction hs with
  | refl _ => exact id
  | step hr _ ih =>
    intro hSrc
    subst hSrc
    cases hr with
    | congNode _ hk =>
      cases parRedKids_nil_inv hk
      exact ih rfl

/-- Definitional equality never identifies distinct literals, in any environment. -/
theorem convABT_lit_inj {E : GlobalEnv} {U : UnfoldSet} {v w : UInt64}
    (h : ConvABT E U (mkPrimLit v) (mkPrimLit w)) : v = w := by
  obtain ⟨C, h₁, h₂⟩ := h
  have e := (parSteps_lit_inv h₁).symm.trans (parSteps_lit_inv h₂)
  injection e with hOp _
  cases hOp
  rfl

/-- Hence the typed profile is consistent with no hypothesis on the
environment, including recursive definitions. -/
theorem convRelIn_typed_lit_inj {E : GlobalEnv} {U : UnfoldSet} {v w : UInt64}
    (h : ConvRelIn .typed E U (mkPrimLit v) (mkPrimLit w)) : v = w :=
  convABT_lit_inj (convRelIn_typed_convABT h)

/-! ## Ring laws and application β do not share a profile -/

private theorem conv_bin {E : GlobalEnv} {U : UnfoldSet} (op : BinPrim64) {a a' b b' : ABT}
    (ha : ConvRel E U a a') (hb : ConvRel E U b b') :
    ConvRel E U (mkPrimBin op a b) (mkPrimBin op a' b') :=
  .congNode (.Prim64 (.bin op)) (.cons 0 ha (.cons 0 hb .nil))

/-- `x + (0 - 1) * x` is zero for a variable, by the ring laws. -/
private theorem var_cancel (E : GlobalEnv) (U : UnfoldSet) :
    ConvRel E U (mkPrimBin .add (.bvar 0) (mkPrimBin .mul (mkPrimLit (0 - 1)) (.bvar 0)))
      (mkPrimLit 0) :=
  .trans (conv_bin .add (.symm (.prim64MulOne (.bvar 0) rfl))
      (.prim64MulComm (mkPrimLit (0 - 1)) (.bvar 0) rfl rfl))
    (.trans (.symm (.prim64LeftDistrib (.bvar 0) (mkPrimLit 1) (mkPrimLit (0 - 1)) rfl rfl rfl))
      (.trans (conv_bin .mul (.refl _) (.prim64Bin .add 1 (0 - 1)))
        (.prim64MulZero (.bvar 0) rfl)))

/-- `(x + 1) + (0 - 1) * x` is one for a variable, by the ring laws. -/
private theorem var_succ_cancel (E : GlobalEnv) (U : UnfoldSet) :
    ConvRel E U
      (mkPrimBin .add (mkPrimBin .add (.bvar 0) (mkPrimLit 1))
        (mkPrimBin .mul (mkPrimLit (0 - 1)) (.bvar 0)))
      (mkPrimLit 1) :=
  .trans (conv_bin .add (.prim64AddComm (.bvar 0) (mkPrimLit 1) rfl rfl) (.refl _))
    (.trans (.prim64AddAssoc (mkPrimLit 1) (.bvar 0)
        (mkPrimBin .mul (mkPrimLit (0 - 1)) (.bvar 0)) rfl rfl rfl)
      (.trans (conv_bin .add (.refl _) (var_cancel E U)) (.prim64AddZero (mkPrimLit 1) rfl)))

/-- A negative cut instantiates an identity between word expressions of a
variable at an arbitrary term: in the kernel profile the ring laws hold for
every term, not only for pure words. -/
theorem convRel_instantiate {E : GlobalEnv} {U : UnfoldSet} {l r : ABT}
    (h : ConvRel E U l r) (w : ABT) : ConvRel E U (substAt 0 w l) (substAt 0 w r) :=
  .trans (.symm (.betaCut .neg w (mkPrimLit 0) l rfl))
    (.trans (.congNode (.Cut .neg) (.cons 0 (.refl _) (.cons 0 (.refl _) (.cons 1 h .nil))))
      (.betaCut .neg w (mkPrimLit 0) r rfl))

/-- A term convertible to its own successor makes zero and one convertible
in the kernel profile. -/
theorem convRel_collapse_of_succ_fixpoint {E : GlobalEnv} {U : UnfoldSet} {w : ABT}
    (fix : ConvRel E U w (mkPrimBin .add w (mkPrimLit 1))) :
    ConvRel E U (mkPrimLit 0) (mkPrimLit 1) := by
  have zero := convRel_instantiate (var_cancel E U) w
  have one := convRel_instantiate (var_succ_cancel E U) w
  simp only [substAt, subst, substKids, mkPrimBin, mkPrimLit, liftSubst_zero, substAtEnv,
    Nat.lt_irrefl, ↓reduceIte, rename_add_zero] at zero one
  exact .trans (.symm zero)
    (.trans (.congNode (.Prim64 (.bin .add)) (.cons 0 fix (.cons 0 (.refl _) .nil))) one)

/-- The self-applying successor loop `(λx. x x + 1) (λx. x x + 1)`. -/
@[expose] def succLoop (q : FIPGrade) (A : ABT) : ABT :=
  let half := mkLam q A (mkPrimBin .add (mkApp q (.bvar 0) (.bvar 0)) (mkPrimLit 1))
  mkApp q half half

/-- Application β rewrites the loop to its successor. -/
theorem succLoop_step (E : GlobalEnv) (U : UnfoldSet) (q : FIPGrade) (A : ABT)
    (safe : isSubstSafeABT A = true) :
    StepABT E U (succLoop q A) (mkPrimBin .add (succLoop q A) (mkPrimLit 1)) := by
  have half : isSubstSafeABT
      (mkLam q A (mkPrimBin .add (mkApp q (.bvar 0) (.bvar 0)) (mkPrimLit 1))) = true := by
    simp [mkLam, mkApp, mkPrimBin, mkPrimLit, mkGradeTagNode, isSubstSafeABT, isSubstSafeHead,
      isSubstSafeKids, safe]
  have step := StepABT.betaApp (E := E) (U := U) q A
    (mkPrimBin .add (mkApp q (.bvar 0) (.bvar 0)) (mkPrimLit 1)) _ half
  simpa only [succLoop, substAt, subst, substKids, mkPrimBin, mkPrimLit, mkApp, liftSubst_zero,
    substAtEnv, Nat.lt_irrefl, ↓reduceIte, rename_add_zero] using step

/-- Any transitive relation that contains the kernel profile of conversion and
application β, and is compatible with the left operand of addition, relates
zero and one. The witness is the untyped self-application `succLoop`, and
the argument instantiates a ring identity at it through a negative cut. So the
statement is about untyped terms under the kernel guard. It does not exclude
ring laws beside application β on well-typed terms. -/
theorem ring_and_betaApp_collapse (E : GlobalEnv) (U : UnfoldSet) (R : ABT → ABT → Prop)
    (kernel : ∀ {a b}, ConvRel E U a b → R a b)
    (beta : ∀ {a b}, StepABT E U a b → R a b)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (addLeft : ∀ {a a'} (c : ABT), R a a' → R (mkPrimBin .add a c) (mkPrimBin .add a' c)) :
    R (mkPrimLit 0) (mkPrimLit 1) := by
  let w := succLoop .omega (mkPrimLit 0)
  let neg := mkPrimBin .mul (mkPrimLit (0 - 1)) w
  have zero := convRel_instantiate (E := E) (U := U) (var_cancel E U) w
  have one := convRel_instantiate (E := E) (U := U) (var_succ_cancel E U) w
  simp only [substAt, subst, substKids, mkPrimBin, mkPrimLit, liftSubst_zero, substAtEnv,
    Nat.lt_irrefl, ↓reduceIte, rename_add_zero] at zero one
  have loop : R w (mkPrimBin .add w (mkPrimLit 1)) :=
    beta (succLoop_step E U .omega (mkPrimLit 0) rfl)
  exact trans (kernel (.symm zero)) (trans (addLeft neg loop) (kernel one))

end Aurora.Core.DependentTyping

end
