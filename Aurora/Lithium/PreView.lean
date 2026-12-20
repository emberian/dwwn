module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem
public import Aurora.Lithium.EvalLi

/-!
# Transfer from canonical precondition heaps

The checker executes against uncompressed tries. A real precondition may use
compressed guards. Transfer preserves the exact observed leaf at each path and
the bank for every capability-mediated load or store.
-/

public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Core.Umem

/-- Only anchor and sensory observations license capability memory operations. -/
@[expose] def banked : LeafReads → Bool
  | (_, some _) | (some (.anchoredCell _), none) => true
  | _ => false

@[expose] def ViewSubsumes (vReal vSyn : UmemView) : Prop :=
  ∀ p, guardedReads p vSyn ≠ (none, none) →
    guardedReads p vReal = guardedReads p vSyn ∧
      (banked (guardedReads p vSyn) = true → rootBank vReal = rootBank vSyn)

theorem viewSubsumes_witness : ViewSubsumes sampleLithiumView .hole :=
  fun _ h => False.elim (h rfl)

theorem guardedReads_merge :
    (p : NibPath) →
    (a b v : UmemView) → viewOp a b = some v →
    guardedReads p v = if guardedReads p a = (none, none) then guardedReads p b else guardedReads p a
  | _, .hole, _, _, h => by cases h; rfl
  | p, .roSensory d, b, v, h => by
    cases b with
    | hole => cases h; cases p <;> rfl
    | roSensory d' =>
      simp only [viewOp] at h
      split at h
      · cases h; cases p <;> rfl
      · cases h
    | exclLeaf | capNode => cases h
  | p, .exclLeaf _, b, _, h => by
    cases b with
    | hole => cases h; cases p <;> rfl
    | roSensory | exclLeaf | capNode => cases h
  | p, .capNode gb gl bank a, b, v, h => by
    cases b with
    | hole =>
      cases h
      split
      · assumption
      · rfl
    | roSensory | exclLeaf => cases h
    | capNode gb' gl' bank' b =>
      obtain ⟨rfl, rfl, rfl, s, hs, rfl⟩ :=
        (viewOp_capNode_eq_some_iff gb gl bank a gb' gl' bank' b v).mp h
      simp only [guardedReads_node]
      cases stripGuardNibs (guardBitsToNibs gb gl) p with
      | none => rfl
      | some r =>
        cases r with
        | nil => rfl
        | cons i rest => exact guardedReads_merge rest (a i) (b i) (s i) (hs i)

private theorem guardedReads_path (bank : Nat) (leaf : UmemView)
    (h : ∀ i t, guardedReads (i :: t) leaf = (none, none)) :
    (p q : NibPath) → guardedReads q (mkBankPathView bank p leaf) =
      if q = p then guardedReads [] leaf else (none, none)
  | [], [] => rfl
  | [], i :: t => h i t
  | _ :: _, [] => rfl
  | i :: p, j :: q => by
    simp only [mkBankPathView, guardedReads_node, guardBitsToNibs, stripGuardNibs,
      List.cons.injEq, beq_iff_eq]
    by_cases e : j = i
    · subst j
      simp only [↓reduceIte, true_and]
      exact guardedReads_path bank leaf h p q
    · simp only [e, false_and, ↓reduceIte]
      rfl


/-- Validate the pure premises before symbolic execution. Synthesis already
checks legacy equalities, spatial aliasing and bank constraints. -/
@[expose] def checkPurePre (budget : Nat) : LiAssertion → Bool
  | .pureRel c => c.check budget
  | .sep p q => checkPurePre budget p && checkPurePre budget q
  | _ => true

@[expose] def synthCheckedPreView (budget : Nat) (pre : LiAssertion) : Option UmemView :=
  if checkPurePre budget pre then synthPreView pre else none

private theorem synth_pre_inhabited (budget hint : Nat) :
    (P : LiAssertion) → (v : UmemView) → checkPurePre budget P = true →
    synthPreViewAt hint P = some v → LiSat v P
  | .emp, _, _, hp => by cases hp; rfl
  | .pureEq a b, _, _, hp => by
    simp only [synthPreViewAt] at hp
    split at hp
    · rename_i he; cases hp
      exact ⟨rfl, beq_iff_eq.mp he⟩
    · cases hp
  | .pureRel c, _, hc, hp => by
    cases hp; exact ⟨rfl, c.check_sound budget hc⟩
  | .ownsAnchor p k, _, _, hp => by
    cases hp
    refine ⟨?_, guardedReads_path 0 (.exclLeaf (.anchoredCell (u64ToBytes8 k)))
      (by intros; rfl) p⟩
    cases p <;> rfl
  | .ownsBankAnchor b p k, _, _, hp => by
    simp only [synthPreViewAt] at hp
    split at hp
    · cases hp
    · rename_i hn; cases hp
      refine ⟨?_, guardedReads_path b (.exclLeaf (.anchoredCell (u64ToBytes8 k)))
        (by intros; rfl) p⟩
      cases p with
      | cons => rfl
      | nil =>
        have hz : b = 0 := by simpa using hn
        exact hz.symm
  | .holdsSensory p k, _, _, hp => by
    cases hp
    refine ⟨?_, guardedReads_path 0 (.roSensory (u64ToBytes8 k)) (by intros; rfl) p⟩
    cases p <;> rfl
  | .ownsSoonSlot p s g, _, _, hp => by
    cases hp; exact guardedReads_path hint (.exclLeaf (.soonSlot s g)) (by intros; rfl) p
  | .ownsTwistPage p n, _, _, hp => by
    cases hp; exact guardedReads_path hint (.exclLeaf (.rwTwistPage n)) (by intros; rfl) p
  | .ownsLease p b g, _, _, hp => by
    cases hp; exact guardedReads_path hint (.exclLeaf (.inFlightLease b g)) (by intros; rfl) p
  | .ownsReuseCredit p n, _, _, hp => by
    cases hp; exact guardedReads_path hint (.exclLeaf (.reuseCredit n)) (by intros; rfl) p
  | .sep p q, _, hc, hp => by
    rw [synthPreViewAt] at hp
    simp only [checkPurePre, Bool.and_eq_true] at hc
    obtain ⟨l, hl, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨r, hr, hop⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨l, r, hop, synth_pre_inhabited budget hint p l hc.1 hl,
      synth_pre_inhabited budget hint q r hc.2 hr⟩
  | .wand .., _, _, hp => by cases hp

/-- A successful precheck gives a concrete model of the asserted precondition.
False symbolic equalities and failed certificate checks cannot certify vacuous programs. -/
theorem synthCheckedPreView_sound (budget : Nat) (pre : LiAssertion) (v : UmemView)
    (h : synthCheckedPreView budget pre = some v) :
    synthPreView pre = some v ∧ LiSat v pre := by
  unfold synthCheckedPreView at h
  split at h
  · rename_i hc
    exact ⟨h, synth_pre_inhabited budget (bankHint pre) pre v hc h⟩
  · cases h

theorem false_symbolic_premise_rejected :
    synthCheckedPreView 32 (.pureRel (.eqExpr (.const 1) (.const 2))) = none := by
  rfl

private def Agree (v w : UmemView) (p : NibPath) : Prop :=
  guardedReads p v = guardedReads p w ∧
    (banked (guardedReads p w) = true → rootBank v = rootBank w)

private theorem agree_guarded_witness :
    Agree guardedLithiumView
      (mkPathView [5, 0] (.exclLeaf (.anchoredCell (u64ToBytes8 42)))) [5, 0] :=
  ⟨rfl, fun _ => rfl⟩

private theorem Agree.refl (v : UmemView) (p : NibPath) : Agree v v p :=
  ⟨rfl, fun _ => rfl⟩

private theorem agree_merged_bank {a b v x y w : UmemView} {p : NibPath}
    (hv : viewOp a b = some v) (hw : viewOp x y = some w)
    (h : Agree a x p) (hp : banked (guardedReads p x) = true) :
    rootBank v = rootBank w := by
  have ha : a ≠ .hole := by
    intro he
    rw [← h.1, he] at hp
    cases hp
  have hx : x ≠ .hole := by intro he; rw [he] at hp; cases hp
  exact (rootBank_merged hv ha).trans ((h.2 hp).trans (rootBank_merged hw hx).symm)

private theorem agree_merge {a b v x y w : UmemView} {p : NibPath}
    (hv : viewOp a b = some v) (hw : viewOp x y = some w)
    (hl : Agree a x p) (hr : Agree b y p) : Agree v w p := by
  unfold Agree
  rw [guardedReads_merge p a b v hv, guardedReads_merge p x y w hw, hl.1, hr.1]
  refine ⟨rfl, ?_⟩
  split
  · exact agree_merged_bank ((viewOp_comm _ _).trans hv) ((viewOp_comm _ _).trans hw) hr
  · exact agree_merged_bank hv hw hl

private theorem agree_bank_leaf {v : UmemView} {p : NibPath} {b : Nat}
    (leaf : UmemView) (h : ∀ i t, guardedReads (i :: t) leaf = (none, none))
    (ha : AtLeaf v p (guardedReads [] leaf)) (hb : rootBank v = b)
    (hr : p = [] → rootBank leaf = b) (q : NibPath) :
    Agree v (mkBankPathView b p leaf) q := by
  refine ⟨(ha q).trans (guardedReads_path b leaf h p q).symm, fun _ => ?_⟩
  cases p with
  | nil => exact hb.trans (hr rfl).symm
  | cons => exact hb

private theorem agree_plain_leaf (hint : Nat) {v : UmemView} {p : NibPath}
    (k : ExclKind) (hu : banked (some k, none) = false)
    (ha : AtLeaf v p (some k, none)) (q : NibPath) :
    Agree v (mkBankPathView hint p (.exclLeaf k)) q := by
  have he := guardedReads_path hint (.exclLeaf k) (by intros; rfl) p q
  refine ⟨(ha q).trans he.symm, fun h => ?_⟩
  rw [he] at h
  split at h
  · exact False.elim (Bool.noConfusion (hu.symm.trans h))
  · cases h

private theorem synth_agree_at (hint : Nat) :
    (P : LiAssertion) → (v w : UmemView) →
    LiSat v P → synthPreViewAt hint P = some w → ∀ q, Agree v w q
  | .emp, _, _, h, hs, q => by
    change _ = UmemView.hole at h
    cases h; cases hs; exact Agree.refl _ q
  | .pureEq a b, _, _, h, hs, q => by
    obtain ⟨rfl, rfl⟩ := h
    simp only [synthPreViewAt, beq_self_eq_true, ↓reduceIte] at hs
    cases hs; exact Agree.refl _ q
  | .pureRel _, _, _, h, hs, q => by
    obtain ⟨rfl, _⟩ := h
    cases hs; exact Agree.refl _ q
  | .ownsAnchor p k, _, _, h, hs, q => by
    cases hs
    exact agree_bank_leaf (.exclLeaf (.anchoredCell (u64ToBytes8 k)))
      (by intros; rfl) h.2 h.1 (fun _ => rfl) q
  | .ownsBankAnchor b p k, _, _, h, hs, q => by
    simp only [synthPreViewAt] at hs
    split at hs
    · cases hs
    · rename_i hn; cases hs
      refine agree_bank_leaf (.exclLeaf (.anchoredCell (u64ToBytes8 k)))
        (by intros; rfl) h.2 h.1 ?_ q
      intro he
      subst p
      have hz : b = 0 := by simpa using hn
      exact hz.symm
  | .holdsSensory p k, _, _, h, hs, q => by
    cases hs
    exact agree_bank_leaf (.roSensory (u64ToBytes8 k))
      (by intros; rfl) h.2 h.1 (fun _ => rfl) q
  | .ownsSoonSlot p s g, _, _, h, hs, q => by
    cases hs; exact agree_plain_leaf hint (.soonSlot s g) rfl h q
  | .ownsTwistPage p w, _, _, h, hs, q => by
    cases hs; exact agree_plain_leaf hint (.rwTwistPage w) rfl h q
  | .ownsLease p b g, _, _, h, hs, q => by
    cases hs; exact agree_plain_leaf hint (.inFlightLease b g) rfl h q
  | .ownsReuseCredit p w, _, _, h, hs, q => by
    cases hs; exact agree_plain_leaf hint (.reuseCredit w) rfl h q
  | .sep P Q, v, w, h, hs, q => by
    obtain ⟨a, b, hop, ha, hb⟩ := h
    rw [synthPreViewAt] at hs
    obtain ⟨x, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨y, hq, hm⟩ := Option.bind_eq_some_iff.mp hs
    exact agree_merge hop hm (synth_agree_at hint P a x ha hp q) (synth_agree_at hint Q b y hb hq q)
  | .wand _ _, _, _, _, hs, _ => by cases hs

private theorem synth_agree (P : LiAssertion) (v w : UmemView)
    (h : LiSat v P) (hs : synthPreView P = some w) : ∀ q, Agree v w q :=
  synth_agree_at (bankHint P) P v w h hs

theorem synthPreView_exact (P : LiAssertion) (vReal vSyn : UmemView)
    (h : LiSat vReal P) (hs : synthPreView P = some vSyn) :
    ∀ q, guardedReads q vReal = guardedReads q vSyn :=
  fun q => (synth_agree P vReal vSyn h hs q).1

theorem synthPreView_banks (P : LiAssertion) (vReal vSyn : UmemView)
    (h : LiSat vReal P) (hs : synthPreView P = some vSyn) :
    ∀ p, banked (guardedReads p vSyn) = true → rootBank vReal = rootBank vSyn :=
  fun p => (synth_agree P vReal vSyn h hs p).2

theorem synthPreView_subsumes (P : LiAssertion) (vReal vSyn : UmemView)
    (h : LiSat vReal P) (hs : synthPreView P = some vSyn) : ViewSubsumes vReal vSyn :=
  fun q _ => synth_agree P vReal vSyn h hs q

theorem synthPreView_subsumes_rev (P : LiAssertion) (vReal vSyn : UmemView)
    (h : LiSat vReal P) (hs : synthPreView P = some vSyn) : ViewSubsumes vSyn vReal :=
  fun q _ =>
    let e := synth_agree P vReal vSyn h hs q
    ⟨e.1.symm, fun hb => (e.2 (e.1 ▸ hb)).symm⟩

private theorem banked_core (a : LeafReads) :
    banked (none, a.2) = true → banked a = true := by
  rcases a with ⟨k, s⟩
  cases s with
  | none => intro h; cases h
  | some => intro _; rfl

private theorem viewSubsumes_complement (p : NibPath) {vReal vSyn : UmemView}
    (hSub : ViewSubsumes vReal vSyn) (h : guardedReads p vSyn ≠ (none, none)) :
    ViewSubsumes (guardedComplementView [p] vReal) (guardedComplementView [p] vSyn) := by
  have he := (hSub p h).1
  have hr : guardedReads p vReal ≠ (none, none) := he.symm ▸ h
  intro q hq
  rw [(guardedReads_split vSyn p h q).2] at hq ⊢
  rw [(guardedReads_split vReal p hr q).2, he, rootBank_complement, rootBank_complement]
  split at hq <;> rename_i hqp
  · simp only [hqp, ↓reduceIte]
    exact ⟨trivial, fun hb => (hSub p h).2 (banked_core _ hb)⟩
  · simp only [hqp, ↓reduceIte]
    exact hSub q hq

theorem noExcl_of_subsumes {a b : UmemView}
    (h : ViewSubsumes a b) (ha : hasExcl a = false) : hasExcl b = false := by
  have hnone : ∀ p, guardedExclAt p b = none := by
    intro p
    cases hb : guardedExclAt p b with
    | none => rfl
    | some k =>
      have he := h p (by rw [guardedReads_excl hb]; intro e; cases e)
      have hx : guardedExclAt p a = some k := (congrArg Prod.fst he.1).trans hb
      rw [← (pcmCore_eq_self_iff_no_excl a).mpr ha, guardedExclAt_pcmCore] at hx
      cases hx
  exact noExclOfNoReads b hnone


private theorem evalLeaf_mono (p : NibPath) (e : LeafReads) (b : Option Nat)
    (n : Nat) {vReal vSyn left : UmemView} {r : Nat} (hSub : ViewSubsumes vReal vSyn)
    (hn : e ≠ (none, none)) (hb : ∀ k, b = some k → banked e = true)
    (h : evalLeaf vSyn n p e b = some (left, r)) :
    ∃ leftReal : UmemView,
      evalLeaf vReal n p e b = some (leftReal, r) ∧ ViewSubsumes leftReal left := by
  obtain ⟨he, hk, rfl, rfl⟩ := (evalLeaf_iff ..).mp h
  have hx : guardedReads p vSyn ≠ (none, none) := he.symm ▸ hn
  obtain ⟨heq, hbank⟩ := hSub p hx
  refine ⟨_, (evalLeaf_iff ..).mpr ⟨heq.trans he, ?_, rfl, rfl⟩, viewSubsumes_complement p hSub hx⟩
  intro k hbk
  exact (hbank (he.symm ▸ hb k hbk)).trans (hk k hbk)

private theorem evalPlain_mono :
    (goal : LiAssertion) → (budget : Nat) →
    (vReal vSyn leftSyn : UmemView) → (rem : Nat) →
    ViewSubsumes vReal vSyn →
    evalPlain budget vSyn goal = some (leftSyn, rem) →
    ∃ leftReal : UmemView,
      evalPlain budget vReal goal = some (leftReal, rem) ∧
      ViewSubsumes leftReal leftSyn
  | _, 0, _, _, _, _, _, h => by unfold evalPlain at h; cases h
  | .emp, _ + 1, v, _, _, _, hSub, h => by
    cases h; exact ⟨v, rfl, hSub⟩
  | .pureEq a b, _ + 1, v, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    split at h
    · rename_i he; cases h
      exact ⟨v, ite_eq_left he, hSub⟩
    · cases h
  | .pureRel c, _ + 1, v, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    split at h
    · rename_i he; cases h
      exact ⟨v, ite_eq_left he, hSub⟩
    · cases h
  | .ownsAnchor p k, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (fun _ _ => rfl) h
  | .ownsBankAnchor b p k, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (fun _ _ => rfl) h
  | .holdsSensory p k, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (fun _ _ => rfl) h
  | .ownsSoonSlot p s g, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (by intro _ he; cases he) h
  | .ownsTwistPage p w, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (by intro _ he; cases he) h
  | .ownsLease p b g, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (by intro _ he; cases he) h
  | .ownsReuseCredit p w, n + 1, _, _, _, _, hSub, h => by
    simp only [evalPlain] at h ⊢
    exact evalLeaf_mono p _ _ n hSub (by intro e; cases e)
      (by intro _ he; cases he) h
  | .sep P Q, b + 1, vReal, vSyn, leftSyn, rem, hSub, h => by
    simp only [evalPlain, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨midSyn, rem1⟩, hP, hQ⟩ := h
    obtain ⟨midReal, hp, hm⟩ := evalPlain_mono P b vReal vSyn midSyn rem1 hSub hP
    obtain ⟨leftReal, hq, hl⟩ := evalPlain_mono Q rem1 midReal midSyn leftSyn rem hm hQ
    exact ⟨leftReal, ⟨(midReal, rem1), hp, hq⟩, hl⟩
  | .wand .., _ + 1, _, _, _, _, _, h => by cases h

/-- Replay a successful search at the same cost on any subsuming real view. -/
theorem evalLi_mono_subsumes (goal : LiAssertion) (budget : Nat)
    (vReal vSyn leftSyn : UmemView) (rem : Nat)
    (hSub : ViewSubsumes vReal vSyn) (h : evalLi budget vSyn goal = some (leftSyn, rem)) :
    ∃ leftReal : UmemView, evalLi budget vReal goal = some (leftReal, rem) ∧
      ViewSubsumes leftReal leftSyn := by
  unfold evalLi at h ⊢
  obtain ⟨g, hg, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨real, hr, hs⟩ := evalPlain_mono g budget vReal vSyn leftSyn rem hSub he
  exact ⟨real, Option.bind_eq_some_iff.mpr ⟨g, hg, hr⟩, hs⟩

theorem evalLiNoExclDrop_subsumes (post : LiAssertion) (budget : Nat)
    (v vPre leftover : UmemView) (rem : Nat)
    (fwd : ViewSubsumes v vPre) (rev : ViewSubsumes vPre v)
    (h : evalLiNoExclDrop budget vPre post = some (leftover, rem)) :
    ∃ owned frame : UmemView, viewOp owned frame = some v ∧ LiSat owned post ∧ hasExcl frame = false := by
  obtain ⟨hr, hf⟩ := (evalLiNoExclDrop_iff ..).mp h
  obtain ⟨leftReal, hReal, _⟩ := evalLi_mono_subsumes post budget v vPre leftover rem fwd hr
  obtain ⟨leftSyn, hSyn, hReverse⟩ := evalLi_mono_subsumes post budget vPre v leftReal rem rev hReal
  rw [hr] at hSyn
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hSyn)
  obtain ⟨owned, hop, hs⟩ := evalLi_sound post budget v leftReal rem hReal
  exact ⟨owned, leftReal, hop, hs, noExcl_of_subsumes hReverse hf⟩

theorem evalLiNoExclDrop_transfer (pre post : LiAssertion) (budget : Nat)
    (vPre leftover : UmemView) (rem : Nat)
    (hs : synthPreView pre = some vPre)
    (he : evalLiNoExclDrop budget vPre post = some (leftover, rem))
    (v : UmemView) (hv : LiSat v pre) :
    ∃ owned frame : UmemView, viewOp owned frame = some v ∧ LiSat owned post ∧ hasExcl frame = false :=
  evalLiNoExclDrop_subsumes post budget v vPre leftover rem
    (synthPreView_subsumes pre v vPre hv hs) (synthPreView_subsumes_rev pre v vPre hv hs) he

end Aurora.Lithium.ObligationCone
