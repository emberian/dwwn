module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem
public import Aurora.Core.BunchedUmem.GuardedWrite
public import Aurora.Lithium.Pure
public import Aurora.Lithium.Judges

/-!
# Goal-directed Lithium over guarded radix heaps

Separating conjunction consumes linear leaves and preserves sensory leaves.
Wand introduction extends the symbolic heap by its antecedent. The residual
proof is parametric in guard compression and in the actual antecedent view.
The exported certificate judges and activation book live in separate modules.
-/

public section

namespace Aurora.Lithium

open Aurora.Core.Umem

/-- Canonical 8-byte little-endian digest encoding of a 64-bit anchor root word. -/
@[expose] def u64ToBytes8 (w : UInt64) : ByteArray :=
  let n := w.toNat
  ByteArray.mk #[
    UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256)
  ]

export Aurora.Core.Umem (guardedSensoryAt guardedReads guardedReads_node
  guardedReads_excl guardedReads_sensory)

/-- Compatibility name for persistent reads. Both names resolve guards. -/
@[expose] def sensoryAt (p : NibPath) (v : UmemView) : Option ByteArray :=
  guardedSensoryAt p v

/-- At a resolved leaf, a singleton split takes precisely that path. The frame
retains all other leaves and the selected leaf's persistent component. -/
theorem guardedReads_split (v : UmemView) (p : NibPath)
    (h : guardedReads p v ≠ (none, none)) (q : NibPath) :
    guardedReads q (guardedRestrictView [p] v) =
      (if q = p then guardedReads p v else (none, none)) ∧
    guardedReads q (guardedComplementView [p] v) =
      (if q = p then (none, (guardedReads p v).2) else guardedReads q v) := by
  induction v generalizing p q with
  | hole => exact False.elim (h rfl)
  | roSensory d | exclLeaf k =>
    cases p with
    | cons => exact False.elim (h rfl)
    | nil => cases q <;> exact ⟨rfl, rfl⟩
  | capNode gb gl bank slots ih =>
    rw [guardedReads_node] at h
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rw [hp] at h; exact False.elim (h rfl)
    | some r =>
      rw [hp] at h
      cases r with
      | nil => exact False.elim (h rfl)
      | cons i rest =>
        have hs : stripSupportPrefix (guardBitsToNibs gb gl) [p] = [i :: rest] := by
          simp [stripSupportPrefix, hp]
        simp only [guardedRestrictView, guardedComplementView, hs, hasRootPath, List.any,
          List.isEmpty, Bool.false_or, Bool.false_eq_true, ↓reduceIte, guardedReads_node, hp]
        cases hq : stripGuardNibs (guardBitsToNibs gb gl) q with
        | none =>
          have hne : q ≠ p := fun e => by subst q; rw [hp] at hq; cases hq
          simp [hne]
        | some r' =>
          have heq : q = p ↔ r' = i :: rest := by
            rw [stripGuardNibs_eq_some_imp _ _ _ hq, stripGuardNibs_eq_some_imp _ _ _ hp,
              List.append_cancel_left_eq]
          cases r' with
          | nil => simp [heq]
          | cons j tail =>
            by_cases he : j = i
            · subst j
              simp only [heq, List.cons.injEq, true_and, stepSupport, List.filterMap_cons,
                ↓reduceIte, List.filterMap_nil]
              exact ih i rest h tail
            · have hstep : stepSupport j [i :: rest] = [] := by simp [stepSupport, Ne.symm he]
              simp only [heq, List.cons.injEq, he, false_and, ↓reduceIte, hstep, guardedRestrictView, guardedComplementView]
              exact ⟨rfl, trivial⟩


/-- Capabilities are scoped to the bank that owns the root of this radix view.
A bare leaf is in the implicit bank zero. -/
@[expose] def rootBank : UmemView → Nat
  | .capNode _ _ bank _ => bank
  | _ => 0

theorem rootBank_merged {a b z : UmemView} (op : viewOp a b = some z)
    (ha : a ≠ .hole) : rootBank z = rootBank a := by
  cases a with
  | hole => exact False.elim (ha rfl)
  | roSensory d =>
    cases b with
    | roSensory d' =>
      simp only [viewOp] at op
      split at op <;> cases op
      rfl
    | hole => cases op; rfl
    | exclLeaf | capNode => cases op
  | exclLeaf => cases b <;> cases op; rfl
  | capNode gb gl bank slots =>
    cases b with
    | hole => cases op; rfl
    | roSensory | exclLeaf => cases op
    | capNode =>
      obtain ⟨_, _, _, _, _, rfl⟩ := (viewOp_capNode_eq_some_iff ..).mp op
      rfl

theorem rootBank_complement (p : NibPath) (v : UmemView) :
    rootBank (guardedComplementView [p] v) = rootBank v := by
  cases v with
  | hole | roSensory => rfl
  | exclLeaf => simp only [guardedComplementView]; split <;> rfl
  | capNode => simp only [guardedComplementView]; split <;> first | rfl | split <;> rfl

-- Exact mixin comparisons and wand cancellation both reduce across module boundaries.
@[expose] public section
/-- The original anchor and sensory spellings denote the implicit bank zero. -/
inductive LiAssertion : Type where
  | emp
  | pureEq (a b : UInt64)
  | pureRel (claim : PureClaim)
  | ownsAnchor (path : NibPath) (expectedRoot : UInt64)
  | ownsBankAnchor (bank : Nat) (path : NibPath) (expectedRoot : UInt64)
  | holdsSensory (path : NibPath) (expectedRoot : UInt64)
  | ownsSoonSlot (path : NibPath) (slotIdx gen : Nat)
  | ownsTwistPage (path : NibPath) (logWords : Nat)
  | ownsLease (path : NibPath) (bufIdx gen : Nat)
  | ownsParked (path : NibPath) (bufIdx gen : Nat)
  | ownsReuseCredit (path : NibPath) (wordArity : Nat)
  | sep (P Q : LiAssertion)
  | wand (P Q : LiAssertion)
  deriving DecidableEq, Repr
end

abbrev LeafReads := Option ExclKind × Option ByteArray

/-- Exactness prevents an atom from smuggling unrelated leaves into a wand. -/
@[expose] def AtLeaf (v : UmemView) (p : NibPath) (expected : LeafReads) : Prop :=
  ∀ q, guardedReads q v = if q = p then expected else (none, none)

@[expose] def LiSat : UmemView → LiAssertion → Prop
  | v, .emp => v = .hole
  | v, .pureEq a b => v = .hole ∧ a = b
  | v, .pureRel c => v = .hole ∧ c.Valid
  | v, .ownsAnchor p k =>
    rootBank v = 0 ∧ AtLeaf v p (some (.anchoredCell (u64ToBytes8 k)), none)
  | v, .ownsBankAnchor b p k =>
    rootBank v = b ∧ AtLeaf v p (some (.anchoredCell (u64ToBytes8 k)), none)
  | v, .holdsSensory p k => rootBank v = 0 ∧ AtLeaf v p (none, some (u64ToBytes8 k))
  | v, .ownsSoonSlot p s g => AtLeaf v p (some (.soonSlot s g), none)
  | v, .ownsTwistPage p n => AtLeaf v p (some (.rwTwistPage n), none)
  | v, .ownsLease p b g => AtLeaf v p (some (.inFlightLease b g), none)
  | v, .ownsParked p b g => AtLeaf v p (some (.parkedSlot b g), none)
  | v, .ownsReuseCredit p n => AtLeaf v p (some (.reuseCredit n), none)
  | v, .sep P Q =>
    ∃ x y : UmemView, viewOp x y = some v ∧ LiSat x P ∧ LiSat y Q
  | v, .wand P Q =>
    ∀ x z : UmemView, LiSat x P → viewOp v x = some z → LiSat z Q

namespace ObligationCone

/-- The canonical layout is uncompressed. Use a uniform bank on the canonical path. -/
@[expose] def mkBankPathView (bank : Nat) : NibPath → UmemView → UmemView
  | [], leaf => leaf
  | i :: rest, leaf =>
    .capNode 0 0 bank (fun j => if j == i then mkBankPathView bank rest leaf else .hole)

@[expose] def mkPathView := mkBankPathView 0

/-- Linear slots, leases, twist pages and credits can live in any bank.
Place them under the same canonical header as an explicit anchor. Inconsistent
requirements for banked atoms are still rejected by the actual merge. -/
@[expose] def bankHint : LiAssertion → Nat
  | .ownsBankAnchor b _ _ => b
  | .sep p q => max (bankHint p) (bankHint q)
  | _ => 0

/-- Pure premises add no heap. Their truth is supplied by semantic satisfaction.
An empty nonzero-bank anchor path would have no header on which to check the bank. -/
@[expose] def synthPreViewAt (hint : Nat) : LiAssertion → Option UmemView
  | .emp | .pureRel _ => some .hole
  | .pureEq a b => if a == b then some .hole else none
  | .ownsAnchor p k => some (mkPathView p (.exclLeaf (.anchoredCell (u64ToBytes8 k))))
  | .ownsBankAnchor b p k =>
    if p.isEmpty && b != 0 then none
    else some (mkBankPathView b p (.exclLeaf (.anchoredCell (u64ToBytes8 k))))
  | .holdsSensory p k => some (mkPathView p (.roSensory (u64ToBytes8 k)))
  | .ownsSoonSlot p s g => some (mkBankPathView hint p (.exclLeaf (.soonSlot s g)))
  | .ownsTwistPage p n => some (mkBankPathView hint p (.exclLeaf (.rwTwistPage n)))
  | .ownsLease p b g => some (mkBankPathView hint p (.exclLeaf (.inFlightLease b g)))
  | .ownsParked p b g => some (mkBankPathView hint p (.exclLeaf (.parkedSlot b g)))
  | .ownsReuseCredit p n => some (mkBankPathView hint p (.exclLeaf (.reuseCredit n)))
  | .sep P Q => do
    let l ← synthPreViewAt hint P
    let r ← synthPreViewAt hint Q
    viewOp l r
  | .wand _ _ => none

@[expose] def synthPreView (p : LiAssertion) : Option UmemView :=
  synthPreViewAt (bankHint p) p

end ObligationCone

open ObligationCone

/-- Use the exposed structural decision procedure, including exact protocol tickets. -/
@[expose] def exclKindEq (a b : ExclKind) : Bool := decide (a = b)

@[expose] def optExclEq (a b : Option ExclKind) : Bool := decide (a = b)

theorem eq_of_optExclEq {a b : Option ExclKind} (h : optExclEq a b = true) : a = b :=
  of_decide_eq_true h

theorem optExclEq_refl (x : Option ExclKind) : optExclEq x x = true :=
  decide_eq_true rfl

/-- Match one observed leaf, with an optional required capability bank.
A persistent sensory read (`expected = (none, some d)`) consumes nothing and returns `v` itself,
which equals `guardedComplementView [p] v` there (`guardedSensoryAt_complement_self`). -/
@[expose] def evalLeaf (v : UmemView) (rem : Nat) (p : NibPath)
    (expected : LeafReads) (bank : Option Nat) : Option (UmemView × Nat) :=
  let found := guardedReads p v
  if optExclEq found.1 expected.1 && found.2 == expected.2 &&
      bank.all (fun b => rootBank v == b) then
    some (if expected.1.isNone && expected.2.isSome then v else guardedComplementView [p] v, rem)
  else none

theorem evalLeaf_iff (v : UmemView) (n : Nat) (p : NibPath)
    (e : LeafReads) (b : Option Nat) (left : UmemView) (r : Nat) :
    evalLeaf v n p e b = some (left, r) ↔
      guardedReads p v = e ∧ (∀ k, b = some k → rootBank v = k) ∧
        guardedComplementView [p] v = left ∧ n = r := by
  simp only [evalLeaf]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have he := Prod.ext (eq_of_optExclEq h.1.1) h.1.2
    have hb : ∀ k, b = some k → rootBank v = k := by
      intro k hk
      subst b
      exact beq_iff_eq.mp h.2
    have hComp : (if e.1.isNone && e.2.isSome then v else guardedComplementView [p] v) =
        guardedComplementView [p] v := by
      rcases e with ⟨e1, e2⟩
      cases e1 with
      | some _ => rfl
      | none =>
        cases e2 with
        | none => rfl
        | some d =>
          have hSens : guardedSensoryAt p v = some d := congrArg Prod.snd he
          simp only [Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte]
          exact (guardedSensoryAt_complement_self p v d hSens).symm
    rw [hComp]
    constructor
    · intro hEq
      exact ⟨he, hb, Prod.mk.inj (Option.some.inj hEq)⟩
    · rintro ⟨_, _, rfl, rfl⟩; rfl
  · rename_i h
    refine ⟨(fun hz => by cases hz), ?_⟩
    rintro ⟨he, hb, _, _⟩
    apply False.elim
    apply h
    rw [he, optExclEq_refl, beq_self_eq_true]
    cases b with
    | none => rfl
    | some k => simp [Option.all, hb k rfl]

/-- Straight-line, wand-free subtraction. Exposed for the symbolic join check. -/
@[expose] def evalPlain (budget : Nat) (v : UmemView) (goal : LiAssertion) :
    Option (UmemView × Nat) :=
  match budget with
  | 0 => none
  | n + 1 =>
    match goal with
    | .emp => some (v, n)
    | .pureEq a b => if a == b then some (v, n) else none
    | .pureRel c => if c.check n then some (v, c.remaining n) else none
    | .ownsAnchor p k => evalLeaf v n p (some (.anchoredCell (u64ToBytes8 k)), none) (some 0)
    | .ownsBankAnchor b p k => evalLeaf v n p (some (.anchoredCell (u64ToBytes8 k)), none) (some b)
    | .holdsSensory p k => evalLeaf v n p (none, some (u64ToBytes8 k)) (some 0)
    | .ownsSoonSlot p s g => evalLeaf v n p (some (.soonSlot s g), none) none
    | .ownsTwistPage p w => evalLeaf v n p (some (.rwTwistPage w), none) none
    | .ownsLease p b g => evalLeaf v n p (some (.inFlightLease b g), none) none
    | .ownsParked p b g => evalLeaf v n p (some (.parkedSlot b g), none) none
    | .ownsReuseCredit p w => evalLeaf v n p (some (.reuseCredit w), none) none
    | .sep P Q => (evalPlain n v P).bind fun z => evalPlain z.2 z.1 Q
    | .wand .. => none

private theorem leafSound (v : UmemView) (n : Nat) (p : NibPath)
    (e : LeafReads) (b : Option Nat) (left : UmemView) (r : Nat)
    (hne : e ≠ (none, none)) (h : evalLeaf v n p e b = some (left, r)) :
    ∃ owned, viewOp owned left = some v ∧
      (∀ k, b = some k → rootBank owned = k) ∧ AtLeaf owned p e := by
  obtain ⟨he, hb, rfl, _⟩ := (evalLeaf_iff ..).mp h
  have op := guardedSplitView_support_valid [p] v
  have ha : AtLeaf (guardedRestrictView [p] v) p e := by
    intro q
    rw [(guardedReads_split v p (fun h0 => hne (he.symm.trans h0)) q).1, he]
  have hn : guardedRestrictView [p] v ≠ .hole := by
    intro hh
    have hp := ha p
    rw [hh, ite_eq_left rfl] at hp
    exact hne hp.symm
  refine ⟨_, op, ?_, ha⟩
  exact fun k hk => (rootBank_merged op hn).symm.trans (hb k hk)

theorem li_reassociate {a b c ab z : UmemView}
    (h : viewOp a b = some ab) (hop : viewOp ab c = some z) :
    ∃ bc, viewOp b c = some bc ∧ viewOp a bc = some z := by
  have hh := viewOp_assoc a b c
  rw [h, Option.bind_some, hop] at hh
  exact Option.bind_eq_some_iff.mp hh.symm

theorem li_reassociate_rev {a b c bc z : UmemView}
    (h : viewOp b c = some bc) (hop : viewOp a bc = some z) :
    ∃ ab, viewOp a b = some ab ∧ viewOp ab c = some z := by
  have hh := viewOp_assoc a b c
  rw [h, Option.bind_some, hop] at hh
  exact Option.bind_eq_some_iff.mp hh

theorem evalPlain_sound :
    (goal : LiAssertion) → (budget : Nat) → (v left : UmemView) → (rem : Nat) →
    evalPlain budget v goal = some (left, rem) →
    ∃ owned, viewOp owned left = some v ∧ LiSat owned goal
  | _, 0, _, _, _, h => by unfold evalPlain at h; cases h
  | .emp, _ + 1, v, _, _, h => by
    cases h
    exact ⟨.hole, viewOp_hole_left v, rfl⟩
  | .pureEq a b, n + 1, v, _, _, h => by
    simp only [evalPlain] at h
    split at h
    · rename_i he; cases h
      exact ⟨.hole, viewOp_hole_left v, rfl, beq_iff_eq.mp he⟩
    · cases h
  | .pureRel c, n + 1, v, _, _, h => by
    simp only [evalPlain] at h
    split at h
    · rename_i he; cases h
      exact ⟨.hole, viewOp_hole_left v, rfl, c.check_sound n he⟩
    · cases h
  | .ownsAnchor p k, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, hb, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, hb _ rfl, ha⟩
  | .ownsBankAnchor b p k, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, hb, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, hb _ rfl, ha⟩
  | .holdsSensory p k, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, hb, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, hb _ rfl, ha⟩
  | .ownsSoonSlot p s g, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, _, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, ha⟩
  | .ownsTwistPage p w, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, _, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, ha⟩
  | .ownsLease p b g, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, _, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, ha⟩
  | .ownsParked p b g, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, _, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, ha⟩
  | .ownsReuseCredit p w, n + 1, v, left, r, h => by
    simp only [evalPlain] at h
    obtain ⟨o, hop, _, ha⟩ := leafSound v n p _ _ left r (by intro e; cases e) h
    exact ⟨o, hop, ha⟩
  | .sep P Q, n + 1, v, left, r, h => by
    simp only [evalPlain, Option.bind_eq_some_iff] at h
    obtain ⟨⟨mid, r₁⟩, hP, hQ⟩ := h
    obtain ⟨a, ha, hp⟩ := evalPlain_sound P n v mid r₁ hP
    obtain ⟨b, hb, hq⟩ := evalPlain_sound Q r₁ mid left r hQ
    obtain ⟨ab, hab, hop⟩ := li_reassociate_rev hb ha
    exact ⟨ab, hop, a, b, hab, hp, hq⟩
  | .wand .., _ + 1, _, _, _, h => by cases h

/-! ## Wand introduction

Keep a proof-relevant residual formula as well as running the consequent on the
joined heap. Eliminating an assumption under a separating conjunction uses
associativity and commutativity, never uniqueness of the concrete radix layout.
-/

theorem noExclOfNoReads (b : UmemView) (hnone : ∀ p, guardedExclAt p b = none) :
    hasExcl b = false := by
  induction b with
  | hole | roSensory => rfl
  | exclLeaf => cases hnone []
  | capNode gb gl bank slots ih =>
    apply (hasExcl_capNode_eq_false_iff ..).mpr
    intro i
    apply ih i
    intro p
    have hp := hnone (guardBitsToNibs gb gl ++ i :: p)
    unfold guardedExclAt resolveGuardedView at hp
    rw [stripGuardNibs_append_self] at hp
    exact hp

/-- Anchor spellings that name the same bank have the same semantics. -/
@[expose] def LiAssertion.canonicalAtom : LiAssertion → LiAssertion
  | .ownsAnchor p k => .ownsBankAnchor 0 p k
  | a => a

private theorem satCanonical (a : LiAssertion) (v : UmemView) :
    LiSat v a.canonicalAtom ↔ LiSat v a := by
  cases a <;> rfl

private theorem supplyAtom {a q : LiAssertion} {v : UmemView}
    (h : (a.canonicalAtom == q.canonicalAtom) = true) (ha : LiSat v a) : LiSat v q := by
  rw [← satCanonical q, ← beq_iff_eq.mp h]
  exact (satCanonical a v).mpr ha

@[expose] def LiAssertion.reusable : LiAssertion → Bool
  | .holdsSensory .. => true
  | _ => false

private theorem reusable_idem {a : LiAssertion} {x : UmemView} (ha : LiSat x a)
    (hd : a.reusable = true) : viewOp x x = some x := by
  cases a with
  | holdsSensory p k =>
    have hnone : ∀ q, guardedExclAt q x = none := by
      intro q
      have h := congrArg Prod.fst (ha.2 q)
      split at h <;> exact h
    have hc := (pcmCore_eq_self_iff_no_excl x).mpr (noExclOfNoReads x hnone)
    have hop := viewOp_self_pcmCore x
    rw [hc] at hop
    exact hop
  | _ => cases hd

/-- An exclusive assumption supplies a single demand. A persistent one may
also satisfy demands in the other subtree, by idempotence of its actual view. -/
@[expose] def removeLiAtom (a : LiAssertion) : LiAssertion → Option LiAssertion
  | .sep l r =>
    match removeLiAtom a l with
    | some x =>
      some (.sep x (if a.reusable then (removeLiAtom a r).getD r else r))
    | none => (removeLiAtom a r).map (.sep l)
  | q => if a.canonicalAtom == q.canonicalAtom then some .emp else none

private def Extend (a r q : LiAssertion) : Prop :=
  ∀ {x y z}, LiSat x a → LiSat y r → viewOp x y = some z → LiSat z q

private theorem removeLiAtom_sound (a q : LiAssertion) :
    ∀ {r}, removeLiAtom a q = some r → Extend a r q := by
  induction q with
  | sep l r ihl ihr =>
    intro res h
    rw [removeLiAtom] at h
    cases hl : removeLiAtom a l with
    | some left =>
      rw [hl] at h
      cases h
      intro x y z hx hy hop
      obtain ⟨u, v, huv, hu, hv⟩ := hy
      obtain ⟨xu, hxu, hz⟩ := li_reassociate_rev huv hop
      have hleft := ihl hl hx hu hxu
      split at hv
      · rename_i hd
        cases hr : removeLiAtom a r with
        | none =>
          rw [hr] at hv
          exact ⟨xu, v, hz, hleft, hv⟩
        | some right =>
          rw [hr] at hv
          have hdup := viewOp_assoc x x u
          rw [reusable_idem hx hd, Option.bind_some, hxu, Option.bind_some] at hdup
          have hxu' : viewOp xu x = some xu := (viewOp_comm _ _).trans hdup.symm
          obtain ⟨xv, hxv, hz'⟩ := li_reassociate hxu' hz
          exact ⟨xu, xv, hz', hleft, ihr hr hx hv hxv⟩
      · exact ⟨xu, v, hz, hleft, hv⟩
    | none =>
      rw [hl] at h
      obtain ⟨right, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x y z hx hy hop
      obtain ⟨u, v, huv, hu, hv⟩ := hy
      obtain ⟨vx, hvx, hz⟩ := li_reassociate huv ((viewOp_comm _ _).trans hop)
      exact ⟨u, vx, hz, hu, ihr hr hx hv ((viewOp_comm _ _).trans hvx)⟩
  | _ =>
    intro res h
    rw [removeLiAtom] at h
    split at h
    · rename_i he
      cases h
      intro x y z hx hy hop
      change y = .hole at hy
      rw [hy, viewOp_hole_right] at hop
      cases hop
      exact supplyAtom he hx
    · cases h
    · intro l r he; cases he

@[expose] def removeLiContext : LiAssertion → LiAssertion → Option LiAssertion
  | .emp, q | .pureEq .., q | .pureRel .., q => some q
  | .sep l r, q => (removeLiContext l q).bind (removeLiContext r)
  | a, q => removeLiAtom a q

private theorem removeLiContext_sound (p : LiAssertion) :
    ∀ {q r}, removeLiContext p q = some r → Extend p r q := by
  induction p with
  | emp =>
    intro q r h
    cases h
    intro x y z hx hy hop
    change x = .hole at hx
    rw [hx, viewOp_hole_left] at hop
    cases hop
    exact hy
  | pureEq | pureRel =>
    intro q r h
    cases h
    intro x y z hx hy hop
    rw [hx.1, viewOp_hole_left] at hop
    cases hop
    exact hy
  | sep l r ihl ihr =>
    intro q res h
    rw [removeLiContext] at h
    obtain ⟨mid, hl, hr⟩ := Option.bind_eq_some_iff.mp h
    intro x y z hx hy hop
    obtain ⟨u, v, huv, hu, hv⟩ := hx
    obtain ⟨vy, hvy, hz⟩ := li_reassociate huv hop
    exact ihl hl hu (ihr hr hv hy hvy) hz
  | _ => exact fun {q r} h => removeLiAtom_sound _ q h

/-- The hypothetical heap is added only to the footprint needed by the wand.
Unused ambient resources may alias the assumption and stay in the caller's frame. -/
@[expose] def joinWandContext (budget : Nat) (p q r : LiAssertion) : Bool :=
  (do
    let hint := max (bankHint p) (bankHint r)
    let vP ← synthPreViewAt hint p
    let v ← synthPreViewAt hint r
    let joined ← viewOp v vP
    let (left, _) ← evalPlain budget joined q
    pure (!hasExcl left) : Option Bool).getD false

/-- The proof quantifies over arbitrary actual extensions, including different
compressed guards and extra empty nodes. Testing just one canonical join would
not establish this property. -/
theorem evalLi_wand_sound {p q r : LiAssertion} {v : UmemView}
    (h : removeLiContext p q = some r) (hs : LiSat v r) : LiSat v (.wand p q) :=
  fun _ _ hp hop => removeLiContext_sound p h hp hs ((viewOp_comm _ _).trans hop)

/-- Introduce nested wands from the inside out. Each residual is checked against
the extended context before the outer search consumes any ambient resources. -/
@[expose] def introduceWands (budget : Nat) : LiAssertion → Option LiAssertion
  | .sep p q => (introduceWands budget p).bind fun l =>
    (introduceWands budget q).map (.sep l)
  | .wand p q => (introduceWands budget q).bind fun q' =>
    (removeLiContext p q').filter (joinWandContext budget p q')
  | a => some a

theorem introduceWands_sound (budget : Nat) (goal : LiAssertion) :
    ∀ {r v}, introduceWands budget goal = some r → LiSat v r → LiSat v goal := by
  induction goal with
  | sep p q ihp ihq =>
    intro r v h hs
    rw [introduceWands] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨right, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, y, hop, hx, hy⟩ := hs
    exact ⟨x, y, hop, ihp hl hx, ihq hr hy⟩
  | wand p q _ ihq =>
    intro r v h hs
    rw [introduceWands] at h
    obtain ⟨q', hq, hr⟩ := Option.bind_eq_some_iff.mp h
    have hw := evalLi_wand_sound (Option.filter_eq_some_iff.mp hr).1 hs
    exact fun x z hx hop => ihq hq (hw x z hx hop)
  | _ => intro r v h hs; cases h; exact hs

/-- One unit per ordinary goal. A certificate also spends its checked work.
Wand join probes have the same local search bound as the main derivation. -/
@[expose] def evalLi (budget : Nat) (v : UmemView) (goal : LiAssertion) :
    Option (UmemView × Nat) :=
  (introduceWands budget goal).bind (evalPlain budget v)

theorem evalLi_sound (goal : LiAssertion) (budget : Nat) (view leftoverFrame : UmemView)
    (remBudget : Nat) (h : evalLi budget view goal = some (leftoverFrame, remBudget)) :
    ∃ owned : UmemView, viewOp owned leftoverFrame = some view ∧ LiSat owned goal := by
  unfold evalLi at h
  obtain ⟨r, hr, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, hop, hs⟩ := evalPlain_sound r budget view leftoverFrame remBudget he
  exact ⟨o, hop, introduceWands_sound budget goal hr hs⟩

theorem evalLiWithCerts_sound (claim : PureClaim) (budget : Nat)
    (v left : UmemView) (rem : Nat)
    (h : evalLi budget v (.pureRel claim) = some (left, rem)) :
    left = v ∧ claim.Valid := by
  obtain ⟨o, hop, hs, hc⟩ := evalLi_sound _ _ _ _ _ h
  rw [hs, viewOp_hole_left] at hop
  exact ⟨Option.some.inj hop, hc⟩

/-- Discharge when the caller will discard the frame. Persistent reads may remain. -/
@[expose] def evalLiNoExclDrop (budget : Nat) (v : UmemView) (goal : LiAssertion) :
    Option (UmemView × Nat) :=
  (evalLi budget v goal).filter fun result => !hasExcl result.1

theorem evalLiNoExclDrop_iff (budget : Nat) (v : UmemView) (goal : LiAssertion)
    (leftover : UmemView) (rem : Nat) :
    evalLiNoExclDrop budget v goal = some (leftover, rem) ↔
      evalLi budget v goal = some (leftover, rem) ∧ hasExcl leftover = false := by
  simp [evalLiNoExclDrop, Option.filter_eq_some_iff]

theorem evalLiNoExclDrop_sound (budget : Nat) (v : UmemView) (goal : LiAssertion)
    (leftover : UmemView) (rem : Nat)
    (h : evalLiNoExclDrop budget v goal = some (leftover, rem)) :
    (∃ owned, viewOp owned leftover = some v ∧ LiSat owned goal) ∧ hasExcl leftover = false := by
  obtain ⟨hr, he⟩ := (evalLiNoExclDrop_iff ..).mp h
  exact ⟨evalLi_sound goal budget v leftover rem hr, he⟩

theorem unconsumed_soonSlot_rejected_by_noExclDrop (budget slot gen : Nat) :
    evalLiNoExclDrop budget (.exclLeaf (.soonSlot slot gen)) .emp = none ∧
    evalLiNoExclDrop budget (.exclLeaf (.inFlightLease slot gen)) .emp = none := by
  cases budget <;> exact ⟨rfl, rfl⟩

@[expose] def guardedLithiumView : UmemView :=
  .capNode 5 1 0 fun i =>
    if i.val = 0 then .exclLeaf (.anchoredCell (u64ToBytes8 42))
    else if i.val = 1 then .roSensory (u64ToBytes8 17)
    else .hole

theorem atLeaf_guarded_witness :
    AtLeaf (guardedRestrictView [[5, 0]] guardedLithiumView) [5, 0]
      (some (.anchoredCell (u64ToBytes8 42)), none) :=
  fun q => (guardedReads_split guardedLithiumView [5, 0] (by intro e; cases e) q).1

theorem guardedLithium_witness :
    (evalLi 1 guardedLithiumView (.ownsAnchor [5, 0] 42)).isSome = true ∧
    evalLi 1 guardedLithiumView (.ownsAnchor [0] 42) = none ∧
    evalLi 1 guardedLithiumView (.holdsSensory [1] 17) = none ∧
    (evalLiNoExclDrop 3 guardedLithiumView
      (.sep (.ownsAnchor [5, 0] 42) (.holdsSensory [5, 1] 17))).isSome = true ∧
    evalLiNoExclDrop 1 guardedLithiumView (.holdsSensory [5, 1] 17) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete 16-ary `capNode` holding an exclusive `anchoredCell` at slot `0`, a persistent
`roSensory` mount at slot `1`, and a `soonSlot` at slot `2`. -/
@[expose] def sampleLithiumView : UmemView :=
  .capNode 0 0 0 fun i =>
    if i.val = 0 then .exclLeaf (.anchoredCell (u64ToBytes8 0xAA01))
    else if i.val = 1 then .roSensory (u64ToBytes8 0xBB02)
    else if i.val = 2 then .exclLeaf (.soonSlot 7 3)
    else .hole

/-- Concrete multi-atom `LiAssertion` exercising `.sep`, `.ownsAnchor`, `.holdsSensory`,
`.ownsSoonSlot`, `.pureEq`, and `.wand`. -/
@[expose] def sampleLithiumGoal : LiAssertion :=
  .sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01)
    (.sep (.holdsSensory [⟨1, by omega⟩] 0xBB02)
      (.sep (.pureEq 42 42)
        (.wand (.emp) (.sep .emp (.ownsSoonSlot [⟨2, by omega⟩] 7 3)))))

/-- **Closed Non-Degenerate Execution Witness (`evalLi_nonempty_witness`):**
Demonstrates deterministic single-pass `evalLi` succeeding on `sampleLithiumView` against
`sampleLithiumGoal` and constructively witnesses `LiSat`. -/
theorem evalLi_nonempty_witness :
    (evalLi 16 sampleLithiumView sampleLithiumGoal).isSome = true ∧
    LiSat (guardedRestrictView [[0]] sampleLithiumView) (.ownsAnchor [0] 0xAA01) := by
  refine ⟨by decide, rfl, fun q => ?_⟩
  exact (guardedReads_split sampleLithiumView [0] (by intro e; cases e) q).1

/-- **Anti-Aliasing Refusal Witness (`evalLi_anti_aliasing_refusal`):**
Attempting to claim the same exclusive `ownsAnchor` twice in `.sep` deterministically fails (`none`). -/
theorem evalLi_anti_aliasing_refusal :
    evalLi 16 sampleLithiumView
      (.sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01) (.ownsAnchor [⟨0, by omega⟩] 0xAA01)) = none := by
  have hNone : (evalLi 16 sampleLithiumView
      (.sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01) (.ownsAnchor [⟨0, by omega⟩] 0xAA01))).isNone = true := by
    decide
  exact Option.isNone_iff_eq_none.mp hNone

/-- **Persistent Sensory Reuse Witness (`evalLi_sensory_reusable_witness`):**
Claiming a persistent `holdsSensory` mount twice in `.sep` succeeds deterministically because
`guardedComplementView` retains `.roSensory` leaves. -/
theorem evalLi_sensory_reusable_witness :
    (evalLi 16 sampleLithiumView
      (.sep (.holdsSensory [⟨1, by omega⟩] 0xBB02) (.holdsSensory [⟨1, by omega⟩] 0xBB02))).isSome = true := by
  decide


theorem evalLi_wand_reorders_and_frames :
    let a := LiAssertion.ownsSoonSlot [1] 7 3
    let b := LiAssertion.ownsAnchor [2] 40
    (evalLi 12 .hole (.wand (.sep a b) (.sep b a))).isSome = true ∧
    (evalLi 12 .hole (.wand a (.sep .emp (.sep a .emp)))).isSome = true ∧
    (evalLiNoExclDrop 12 (mkPathView [2] (.exclLeaf (.anchoredCell (u64ToBytes8 40))))
      (.wand a (.sep b (.sep .emp a)))).isSome = true ∧
    (evalLi 12 .hole (.wand a (.sep a a))).isSome = false := by
  decide

theorem evalLi_banks_and_leases :
    let v := mkBankPathView 7 [2] (.exclLeaf (.anchoredCell (u64ToBytes8 40)))
    (evalLi 1 v (.ownsBankAnchor 7 [2] 40)).isSome = true ∧
    (evalLi 1 v (.ownsBankAnchor 3 [2] 40)).isSome = false ∧
    (evalLi 1 v (.ownsAnchor [2] 40)).isSome = false ∧
    (evalLi 1 (.exclLeaf (.rwTwistPage 4)) (.ownsTwistPage [] 4)).isSome = true ∧
    (evalLi 1 (.exclLeaf (.inFlightLease 2 5)) (.ownsLease [] 2 5)).isSome = true ∧
    (evalLi 1 (.exclLeaf (.reuseCredit 7)) (.ownsReuseCredit [] 7)).isSome = true := by
  decide

theorem evalLi_mixed_bank_context :
    let slot := LiAssertion.ownsSoonSlot [3] 7 1
    let anchor := LiAssertion.ownsBankAnchor 9 [2] 40
    let both := LiAssertion.sep slot anchor
    ((synthPreView both).bind fun v => evalLiNoExclDrop 3 v both).isSome = true ∧
    (evalLi 9 .hole (.wand both (.sep anchor slot))).isSome = true ∧
    (synthPreView (.sep anchor (.ownsBankAnchor 8 [1] 3))).isSome = false := by
  decide

theorem evalLi_wand_persistent_and_pure :
    let s := LiAssertion.holdsSensory [3] 7
    let a := LiAssertion.ownsAnchor [2] 40
    (evalLi 9 .hole (.wand s (.sep s (.sep .emp s)))).isSome = true ∧
    (evalLi 9 .hole (.wand (.pureEq 3 3) .emp)).isSome = true ∧
    (evalLi 9 .hole (.wand a (.ownsBankAnchor 0 [2] 40))).isSome = true ∧
    (evalLi 9 .hole (.wand a (.ownsBankAnchor 1 [2] 40))).isSome = false := by
  decide

theorem evalLi_judges_live :
    (evalLi 33 .hole (.pureRel samplePureIdentity)).isSome = true ∧
    (evalLi 33 .hole (.pureRel samplePureFarkas)).isSome = true ∧
    (evalLi 33 .hole (.pureRel samplePureCc)).isSome = true ∧
    (evalLi 33 .hole (.pureRel samplePureLrat)).isSome = true := by
  simp only [evalLi, introduceWands, Option.bind_some, evalPlain, samplePureIdentity_ok,
    samplePureFarkas_ok, samplePureCc_ok, samplePureLrat_ok, ↓reduceIte, Option.isSome_some, and_self]

end Aurora.Lithium
