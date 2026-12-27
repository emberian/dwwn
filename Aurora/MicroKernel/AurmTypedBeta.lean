module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AuroracMicro
public import Aurora.Core.DependentTyping.ConvBridge
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ModesAndGrades

/-!
# Typed, arithmetic-safe cut replay

The typed profile and arithmetic reflection impose independent conditions on
a producer. Check the first in a topological pass and read the second from
the flag of the actual contraction. Neither check unfolds a shared DAG.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.DependentTyping

private def Marked (ts : Array ABT) (P : ABT → Bool) (bits : Array Bool) : Prop :=
  ∀ i : Nat, bits[i]? = some true → ∃ t, ts[i]? = some t ∧ P t = true

private theorem marked_fold {ts : Array ABT} {nodes : Array AurmCamNode} (rb : Readback nodes ts)
    (P : ABT → Bool) (step : Array Bool → AurmCamNode → Array Bool)
    (sound : ∀ acc nd t, Marked ts P acc → NodeAt ts nd t →
      ∃ v, step acc nd = acc.push v ∧ (v = true → P t = true)) :
    Marked ts P (nodes.foldl step #[]) := by
  have key : (nodes.foldl step #[]).size = nodes.size ∧ Marked ts P (nodes.foldl step #[]) := by
    refine Array.foldl_induction (as := nodes)
      (fun n (acc : Array Bool) => acc.size = n ∧ Marked ts P acc)
      ⟨rfl, by intro i h; simp at h⟩ ?_
    intro i acc ⟨size, prior⟩
    obtain ⟨t, ht, hn, _⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    obtain ⟨v, eq, ok⟩ := sound acc nodes[i] t prior hn
    rw [eq]
    refine ⟨by rw [Array.size_push, size], ?_⟩
    intro j hj
    rw [Array.getElem?_push] at hj
    split at hj
    · rename_i he
      exact ⟨t, by rw [he, size]; exact ht, ok (Option.some.inj hj)⟩
    · exact prior j hj
  exact key.2

/-- Every handle accepted by the alias policy reads back as a public word. -/
theorem trusted_pure {b : AurmBundle} {ts : Array ABT} (rb : Readback b.camNodes ts) :
    PureOk ts b.tables.trusted := by
  suffices ∀ fuel prior, PureOk ts prior →
      PureOk ts (resolveWordAliases b.camNodes b.envEntries fuel prior) from
    this (b.envEntries.size + 1) #[] (by intro i h; simp at h)
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro prior _
    rw [resolveWordAliases]
    apply ih
    apply marked_fold rb isPurePrim64Term
    intro acc nd t prev hn
    refine ⟨_, rfl, fun yes => hn.pure (prior := acc) (fun e _ he => prev e.2 he) ?_⟩
    split at yes
    · rfl
    · exact yes

/-- A term headed by a shift or cocase can decide safety immediately.
Other heads require all children to be safe. -/
@[expose] def safeNode (acc : Array Bool) : AurmCamNode → Bool
  | .bvar _ _ => true
  | nd@(.opNode _ kids _ _) =>
    let op := (plainOp? nd).getD (.Cocase (kids.map Prod.fst ++ [0]))
    match isSubstSafeHead op with
    | some b => b
    | none => kids.all fun e => acc[e.2]? == some true

private theorem KidsAt.safe {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)}
    {K : ScopedKids ks} {acc : Array Bool} (atK : KidsAt ts ks kids K)
    (prior : Marked ts isSubstSafeABT acc)
    (ok : kids.all (fun e => acc[e.2]? == some true) = true) :
    isSubstSafeKids K = true := by
  induction atK with
  | nil => rfl
  | @cons k h ks rest t K ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨u, hu, safe⟩ := prior h ok.1
    cases Option.some.inj (hu.symm.trans ht)
    simp only [isSubstSafeKids, safe, ih ok.2, Bool.and_self]

private theorem marker_safe (key : Nat) : {ks : List Nat} → (K : ScopedKids ks) →
    isSubstSafeKids (appendMarker key K) = isSubstSafeKids K
  | _, .nil => rfl
  | _, .cons _ t rest => congrArg (fun b => isSubstSafeABT t && b) (marker_safe key rest)

private theorem safeNode_sound {ts : Array ABT} {nd : AurmCamNode} {t : ABT} {acc : Array Bool}
    (prior : Marked ts isSubstSafeABT acc) (hn : NodeAt ts nd t) (ok : safeNode acc nd = true) :
    isSubstSafeABT t = true := by
  cases hn with
  | var | hid => rfl
  | plain op hk =>
    simp only [safeNode, plainOp?, and_self, ↓reduceIte, Option.getD] at ok
    rw [isSubstSafeABT]
    split at ok
    · rename_i head
      rw [head]; exact ok
    · rename_i head
      rw [head]; exact hk.safe prior ok
  | ext op kids w hid plain hk =>
    rename_i ks K
    simp only [safeNode, plain, Option.getD, hk.scopes] at ok
    let key := opaqueKey (.opNode op kids w hid)
    change (match isSubstSafeHead (.Cocase (ks ++ [0])) with
      | some b => b
      | none => isSubstSafeKids (appendMarker key K)) = true
    split at ok
    · exact ok
    · exact (marker_safe key K).trans (hk.safe prior ok)

@[expose] def safeNodes (nodes : Array AurmCamNode) : Array Bool :=
  nodes.foldl (fun acc nd => acc.push (safeNode acc nd)) #[]

theorem safeNodes_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (i : Nat) (ok : (safeNodes nodes)[i]? = some true) :
    ∃ t, ts[i]? = some t ∧ isSubstSafeABT t = true :=
  marked_fold rb isSubstSafeABT (fun acc nd => acc.push (safeNode acc nd))
    (fun _ _ _ prior hn => ⟨_, rfl, safeNode_sound prior hn⟩) i ok

/-- Check one cut independently of a tape. Validate the arena,
test the typed guard on the producer, and require the untrusted arithmetic substitution flag to be clear. -/
@[expose] def checkTypedBeta (b : AurmBundle) (l r : Nat) : Bool :=
  let T := b.tables
  isCamArenaNodes b.camNodes &&
    match (b.camNodes[l]?).bind cutParts? with
    | none => false
    | some (_, p, _, _) =>
      (safeNodes b.camNodes)[p]? == some true &&
      (betaRun b.camNodes T.bound T.least T.values T.hidden T.trusted T.work l r).1 == some false

/-- Successful replay gives typed conversion and hence definitional equality.
At any public arithmetic use of the cut variable the substituted producer
also passes alias resolution and denotes a pure word. -/
theorem checkTypedBeta_sound (b : AurmBundle) (l r : Nat) (ok : checkTypedBeta b l r = true)
    (E : Judge.GlobalEnv) (U : UnfoldSet) :
    ∃ ts lhs rhs, lowerTerms b.camNodes = some ts ∧ ts[l]? = some lhs ∧ ts[r]? = some rhs ∧
      ConvRelIn .typed E U lhs rhs ∧ ConvABT E U lhs rhs ∧
      ∀ pol p t c, (b.camNodes[l]?).bind cutParts? = some (pol, p, t, c) →
        WordUse b.camNodes c 0 false → b.tables.trusted[p]? = some true ∧
          ∃ P, ts[p]? = some P ∧ isPurePrim64Term P = true := by
  simp only [checkTypedBeta, isCamArenaNodes, Bool.and_eq_true, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨ts, lower⟩, fit⟩, _⟩, ok⟩ := ok
  have rb := lowerTerms_readback lower
  cases parts : (b.camNodes[l]?).bind cutParts? with
  | none => rw [parts] at ok; cases ok
  | some parts' =>
    obtain ⟨pol, p, t, c⟩ := parts'
    simp only [parts, Bool.and_eq_true, beq_iff_eq] at ok
    have run := betaRun_sound rb (boundNodes_spec rb).2 (leastNodes_spec rb)
      (valueNodes_spec rb).2 E U ok.2
    obtain ⟨P, atP, safe⟩ := safeNodes_sound rb p ok.1
    obtain ⟨lhs, rhs, hl, hr, conv⟩ := run.2.1 .typed (by
      intro pol' p' t' c' P' cut producer
      cases Option.some.inj (parts.symm.trans cut)
      cases Option.some.inj (atP.symm.trans producer)
      exact safe)
    refine ⟨ts, lhs, rhs, lower, hl, hr, conv, convRelIn_typed_convABT conv, ?_⟩
    intro pol' p' t' c' cut use
    have word : b.tables.trusted[p']? = some true := by
      by_cases no : b.tables.trusted[p']? = some true
      · exact no
      cases (run.2.2 (boundNodes_spec rb).1 fit _ _ _ _ (parts.trans cut)).mpr ⟨no, use⟩
    exact ⟨word, trusted_pure (b := b) rb p' word⟩

/-- Apply a checked conversion of types to a typing derivation. -/
theorem convert_by_typedBeta {E : Judge.GlobalEnv} {U : UnfoldSet} {Ξ : DepCtx} {σ : Stratum}
    {m : AuroraMode} {γ : FIPVec} {t A B : ABT} {l r level : Nat} {g : Bool}
    {b : AurmBundle} {ts : Array ABT}
    (ht : HasType E U Ξ σ m γ t A)
    (lower : lowerTerms b.camNodes = some ts) (hl : ts[l]? = some A) (hr : ts[r]? = some B)
    (ok : checkTypedBeta b l r = true)
    (wf : HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv level g)) :
    HasType E U Ξ σ m γ t B := by
  obtain ⟨ts', lhs, rhs, readback, left, right, conv, _⟩ := checkTypedBeta_sound b l r ok E U
  cases Option.some.inj (readback.symm.trans lower)
  cases Option.some.inj (left.symm.trans hl)
  cases Option.some.inj (right.symm.trans hr)
  exact ht.convert conv wf

/-- A register read is safe for typed substitution but cannot be reflected
as a public arithmetic variable. A downward shift fails the typed guard
even in an identity cut with a clear scalar flag. -/
@[expose] def typedBetaCheck : Bool :=
  let b := sample #[appNode (.readReg 7) [], lit 5, .bvar 0 false, bin .add 2 1,
    appNode (.kernel (.Cut .neg)) [0, 1, 3], bin .add 0 1,
    appNode (.kernel (.Cut .neg)) [0, 1, 2], appNode (.kernel (.Shift .downM0K)) [1],
    appNode (.kernel (.Cut .neg)) [7, 1, 2]] 4 5 #[.betaCut 4 5]
  let T := b.tables
  let flag := fun l r =>
    (betaRun b.camNodes T.bound T.least T.values T.hidden T.trusted T.work l r).1
  checkTypedBeta (cutBundle true) 4 5 &&
    flag 4 5 == some true && !checkTypedBeta b 4 5 &&
    checkTypedBeta b 6 0 && flag 8 7 == some false && !checkTypedBeta b 8 7

theorem typedBetaCheck_verified : typedBetaCheck = true := by decide +kernel

end Aurora.MicroKernel.AuroracMicro

end
