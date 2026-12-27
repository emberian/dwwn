module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmEval
public import Aurora.MicroKernel.AurmPool

/-!
# The ring normalizer on handles

One pass computes a polynomial for every node the two endpoints need. Sums,
differences and products combine the polynomials of their operands. Every
other public word is an indeterminate named by its own handle, so two
monomials are compared by comparing handles and no term is read.

The polynomial of a handle is the core normal form of a word expression whose
variables are handles, and the term at the handle is that expression with each
variable replaced by the term it names. Equal polynomials make the two
expressions convertible by the core ring judge, and a derivation that uses
only the ring laws, literal folding and congruence survives the replacement of
its variables by public words. So the check is sound for the terms themselves
without comparing them, and without assuming that distinct handles hold
distinct terms.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## Ring derivations under substitution -/

theorem subst_mkPrimLit (σ : Nat → ABT) (w : UInt64) : subst σ (mkPrimLit w) = mkPrimLit w := by
  simp only [mkPrimLit, subst, substKids]

theorem subst_mkPrimBin (σ : Nat → ABT) (op : BinPrim64) (a b : ABT) :
    subst σ (mkPrimBin op a b) = mkPrimBin op (subst σ a) (subst σ b) := by
  simp only [mkPrimBin, subst, substKids, liftSubst_zero]

mutual
  /-- A derivation from the ring laws, literal folding and congruence stays one
  when public words are substituted for its variables. -/
  theorem ringConv_subst {E : Judge.GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
      (hσ : ∀ i, isPurePrim64Term (σ i) = true) {a b : ABT} :
      ConvRelIn .ringOnly E U a b → ConvRelIn .ringOnly E U (subst σ a) (subst σ b)
    | .refl t => .refl _
    | .symm h => .symm (ringConv_subst σ hσ h)
    | .trans h₁ h₂ => .trans (ringConv_subst σ hσ h₁) (ringConv_subst σ hσ h₂)
    | .congNode op hk => by
      simp only [subst]
      exact .congNode op (ringConvKids_subst σ hσ hk)
    | .betaCut _ _ _ _ _ g => by simp [ConvGuard.ringOnly] at g
    | .deltaUnfold _ _ _ _ _ g => by simp [ConvGuard.ringOnly] at g
    | .prim64Bin op w₁ w₂ => by
      simp only [subst, substKids]
      exact .prim64Bin op w₁ w₂
    | .prim64AddComm a b ha hb r => by
      simp only [subst_mkPrimBin]
      exact .prim64AddComm _ _ (isPurePrim64Term_subst σ hσ ha) (isPurePrim64Term_subst σ hσ hb) r
    | .prim64AddAssoc a b c ha hb hc r => by
      simp only [subst_mkPrimBin]
      exact .prim64AddAssoc _ _ _ (isPurePrim64Term_subst σ hσ ha) (isPurePrim64Term_subst σ hσ hb)
        (isPurePrim64Term_subst σ hσ hc) r
    | .prim64AddZero a ha r => by
      simp only [subst_mkPrimBin, subst_mkPrimLit]
      exact .prim64AddZero _ (isPurePrim64Term_subst σ hσ ha) r
    | .prim64MulComm a b ha hb r => by
      simp only [subst_mkPrimBin]
      exact .prim64MulComm _ _ (isPurePrim64Term_subst σ hσ ha) (isPurePrim64Term_subst σ hσ hb) r
    | .prim64MulAssoc a b c ha hb hc r => by
      simp only [subst_mkPrimBin]
      exact .prim64MulAssoc _ _ _ (isPurePrim64Term_subst σ hσ ha) (isPurePrim64Term_subst σ hσ hb)
        (isPurePrim64Term_subst σ hσ hc) r
    | .prim64MulOne a ha r => by
      simp only [subst_mkPrimBin, subst_mkPrimLit]
      exact .prim64MulOne _ (isPurePrim64Term_subst σ hσ ha) r
    | .prim64MulZero a ha r => by
      simp only [subst_mkPrimBin, subst_mkPrimLit]
      exact .prim64MulZero _ (isPurePrim64Term_subst σ hσ ha) r
    | .prim64LeftDistrib a b c ha hb hc r => by
      simp only [subst_mkPrimBin]
      exact .prim64LeftDistrib _ _ _ (isPurePrim64Term_subst σ hσ ha)
        (isPurePrim64Term_subst σ hσ hb) (isPurePrim64Term_subst σ hσ hc) r
    | .prim64SubAsAddNeg a b ha hb r => by
      simp only [subst_mkPrimBin, subst_mkPrimLit]
      exact .prim64SubAsAddNeg _ _ (isPurePrim64Term_subst σ hσ ha) (isPurePrim64Term_subst σ hσ hb) r

  theorem ringConvKids_subst {E : Judge.GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
      (hσ : ∀ i, isPurePrim64Term (σ i) = true) {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ConvRelKidsIn .ringOnly E U k₁ k₂ →
        ConvRelKidsIn .ringOnly E U (substKids σ k₁) (substKids σ k₂)
    | .nil => by
      simp only [substKids]
      exact .nil
    | .cons k hb hr => by
      simp only [substKids]
      exact .cons k (ringConv_subst (liftSubst k σ) (isPurePrim64Term_liftSubst k σ hσ) hb)
        (ringConvKids_subst σ hσ hr)
end

/-! ## Public words in the arena -/

/-- Purity is computed in topological order, including both inputs of
bitwise operations even though they become indivisible polynomial atoms. -/
@[expose] def isPurePrim64ArenaNode (prior : Array Bool) : AurmCamNode → Bool
  | .bvar _ false => true
  | .opNode (.kernel (.Const ⟨_, false, .L⟩)) [] 1 false => true
  | .opNode (.kernel (.Prim64 (.lit _))) [] 1 false => true
  | .opNode (.kernel (.Prim64 (.bin _))) [(0, x), (0, y)] 1 false =>
    prior[x]? == some true && prior[y]? == some true
  | _ => false

@[expose] def pureNodes (nodes : Array AurmCamNode) : Array Bool :=
  nodes.foldl (fun ps nd => ps.push (isPurePrim64ArenaNode ps nd)) #[]

/-- Every handle marked pure holds a public word. -/
@[expose] def PureOk (ts : Array ABT) (purity : Array Bool) : Prop :=
  ∀ (i : Nat), purity[i]? = some true → ∃ t, ts[i]? = some t ∧ isPurePrim64Term t = true

theorem NodeAt.pure {ts : Array ABT} {prior : Array Bool} {nd : AurmCamNode} {t : ABT}
    (hn : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, prior[e.2]? = some true →
      ∃ u, ts[e.2]? = some u ∧ isPurePrim64Term u = true)
    (h : isPurePrim64ArenaNode prior nd = true) : isPurePrim64Term t = true := by
  unfold isPurePrim64ArenaNode at h
  split at h
  · cases hn
    rfl
  · cases hn with
    | plain op hk => rfl
    | ext _ _ _ _ hp' _ => simp [plainOp?] at hp'
  · cases hn with
    | plain op hk => rfl
    | ext _ _ _ _ hp' _ => simp [plainOp?] at hp'
  · rename_i x y
    cases hn with
    | ext _ _ _ _ hp' _ => simp [plainOp?] at hp'
    | plain op hk =>
      cases hk with
      | cons hx hk =>
        cases hk with
        | cons hy hk =>
          cases hk
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨a, ha, pa⟩ := hp (0, x) (by simp [camKids]) h.1
          obtain ⟨b, hb, pb⟩ := hp (0, y) (by simp [camKids]) h.2
          cases Option.some.inj (ha.symm.trans hx)
          cases Option.some.inj (hb.symm.trans hy)
          exact isPurePrim64Term_bin _ pa pb
  · cases h

theorem pureNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts) :
    PureOk ts (pureNodes nodes) := by
  have key : (pureNodes nodes).size = nodes.size ∧ PureOk ts (pureNodes nodes) := by
    unfold pureNodes PureOk
    refine Array.foldl_induction (as := nodes)
      (fun n (acc : Array Bool) => acc.size = n ∧
        ∀ (i : Nat), acc[i]? = some true → ∃ t, ts[i]? = some t ∧ isPurePrim64Term t = true)
      ⟨rfl, by intro i h; simp at h⟩ ?_
    intro i acc ⟨hsz, hacc⟩
    refine ⟨by rw [Array.size_push, hsz], ?_⟩
    intro j hj
    rw [Array.getElem?_push] at hj
    split at hj
    · rename_i heq
      obtain ⟨t, ht, hn, _⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
      exact ⟨t, by rw [heq, hsz]; exact ht,
        hn.pure (fun e _ he => hacc e.2 he) (Option.some.inj hj)⟩
    · exact hacc j hj
  exact key.2

/-- The public word a handle names. Any other handle names zero, so the map
is a substitution of public words. -/
@[expose] def wordAt (ts : Array ABT) (h : Nat) : ABT :=
  match ts[h]? with
  | some t => if isPurePrim64Term t then t else mkPrimLit 0
  | none => mkPrimLit 0

theorem wordAt_pure (ts : Array ABT) (h : Nat) : isPurePrim64Term (wordAt ts h) = true := by
  unfold wordAt
  split
  · split
    · assumption
    · rfl
  · rfl

theorem wordAt_eq {ts : Array ABT} {h : Nat} {t : ABT} (ht : ts[h]? = some t)
    (p : isPurePrim64Term t = true) : wordAt ts h = t := by
  simp only [wordAt, ht, p, ↓reduceIte]

/-! ## Polynomials over handles -/

/-- C stores monomials as a u64 coefficient and up to sixteen sorted 16-bit
handles. Reuse the ring operations on variables named by those handles. Only
the requested subgraphs consume the 1024 term pool. Bound each Cartesian
product before expansion, including terms which may subsequently cancel.
Return the retained row and its reservation size. -/
@[expose] def handlePoly (purity : Array Bool) (i : Nat) (nd : AurmCamNode) (ps : Array PrimPoly)
    (used : UInt16) : Option (PrimPoly × Nat) :=
  if (used < 1024 && isPurePrim64ArenaNode purity nd) = true then
    match nd with
    | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => some (addPolyTerm w [] [], 1)
    | .opNode (.kernel (.Prim64 (.bin op))) [(_, l), (_, r)] 1 false =>
      match ps[l]?, ps[r]? with
      | some x, some y =>
        match op with
        | .add =>
          if C99.reserve used x.length y.length false then some (addPoly x y, x.length + y.length) else none
        | .sub =>
          if C99.reserve used x.length y.length false then
            some (addPoly x (mulPolyTerm (0 - 1) [] y), x.length + y.length)
          else none
        | .mul =>
          if C99.reserve used x.length y.length true &&
              x.all (fun a => y.all fun b => C99.degreeFits a.2.length b.2.length) then
            some (mulPoly x y, x.length * y.length)
          else none
        | _ => (C99.atom i).map (fun a => (a, 1))
      | _, _ => none
    | _ => (C99.atom i).map (fun a => (a, 1))
  else none

/-- The operands of a sum, difference or product. -/
@[expose] def ringArgs? : AurmCamNode → Option (Nat × Nat)
  | .opNode (.kernel (.Prim64 (.bin op))) [(_, l), (_, r)] 1 false =>
    match op with
    | .add | .mul | .sub => some (l, r)
    | _ => none
  | _ => none

/-- A needed sum, difference or product needs both operands. -/
@[expose] def markPoly (nodes : Array AurmCamNode) (i : Nat) (need : Array Bool) : Array Bool :=
  if need[i]? != some true then need else
  match (nodes[i]?).bind ringArgs? with
  | some (l, r) => (need.setIfInBounds l true).setIfInBounds r true
  | none => need

/-- The handles whose polynomials the two endpoints depend on, marked from the
last node down so that every parent is seen before its operands. -/
@[expose] def polyNeed (nodes : Array AurmCamNode) (l r : Nat) : Array Bool :=
  (List.range nodes.size).foldr (markPoly nodes)
    (((Array.replicate nodes.size false).setIfInBounds l true).setIfInBounds r true)

/-- One node of the forward pass: a placeholder when it is not needed,
otherwise its polynomial, charged to the pool. -/
@[expose] def polyStep (need purity : Array Bool) (st : Array PrimPoly × UInt16 × Nat) (nd : AurmCamNode) :
    Option (Array PrimPoly × UInt16 × Nat) :=
  if need[st.1.size]? != some true then some (st.1.push [], st.2)
  else
    match handlePoly purity st.1.size nd st.1 st.2.1 with
    | some (p, slots) =>
      match C99.advance st.2.1 p.length with
      | some next => some (st.1.push p, next, max st.2.2 (st.2.1.toNat + slots))
      | none => none
    | none => none

/-- During the forward pass, the cursor counts surviving terms and the peak
tracks the furthest reservation, including space released by cancellation.
Charge the full array on refusal before the end of the pass. -/
@[expose] def ringRun (nodes : Array AurmCamNode) (l r : Nat) : Bool × Nat :=
  match nodes.foldlM (polyStep (polyNeed nodes l r) (pureNodes nodes)) (#[], 0, 0) with
  | some (ps, _, peak) =>
    let verdict := match ps[l]?, ps[r]? with
      | some x, some y => polyEq x y
      | _, _ => false
    (verdict, peak)
  | none => (false, 1024)

@[expose] def checkHandlePoly (nodes : Array AurmCamNode) (l r : Nat) : Bool :=
  (ringRun nodes l r).1

/-! ## The flat scratch array

The prefix consists of all rows in handle order. Empty rows occupy no
slots. The next node may temporarily use its entire reservation before
cancellation, and advances the cursor only by its surviving terms.
-/

@[expose] def flatTerms (ps : Array PrimPoly) : Array (UInt64 × List PrimAtom) :=
  ps.toList.flatten.toArray

structure PoolLayout (ps : Array PrimPoly) (used : UInt16) (peak : Nat) : Prop where
  cursor : (flatTerms ps).size = used.toNat
  live : used.toNat ≤ peak
  bound : peak ≤ 1024
  degrees : ∀ t ∈ ps.toList.flatten, t.2.length ≤ 16

private theorem PoolLayout.row {ps : Array PrimPoly} {used : UInt16}
    {peak : Nat} (inv : PoolLayout ps used peak) {i : Nat} {p : PrimPoly} (h : ps[i]? = some p) :
    C99.Packed p p.length :=
  ⟨Nat.le_refl _, fun t ht => inv.degrees _ (List.mem_flatten.mpr
    ⟨p, List.mem_iff_getElem?.mpr ⟨i, Array.getElem?_toList.trans h⟩, ht⟩)⟩

private theorem PoolLayout.push {ps : Array PrimPoly} {used next : UInt16} {p : PrimPoly}
    {peak : Nat} (inv : PoolLayout ps used peak) {slots : Nat} (fit : C99.Packed p slots)
    {peak' : Nat} (cursor : next.toNat = used.toNat + p.length)
    (live : next.toNat ≤ peak') (bound : peak' ≤ 1024) :
    PoolLayout (ps.push p) next peak' := by
  have flat : (ps.push p).toList.flatten = ps.toList.flatten ++ p := by
    rw [Array.toList_push, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ⟨?_, live, bound, ?_⟩
  · have prior := inv.cursor
    rw [flatTerms, List.size_toArray] at prior
    rw [flatTerms, List.size_toArray, flat, List.length_append, prior, cursor]
  · rw [flat]
    intro t ht
    exact (List.mem_append.mp ht).elim (inv.degrees t) (fit.2 t)

/-- The natural-number span of every admitted allocation fits the remaining
slice, even before coalescing. The result fits that same span. -/
theorem handlePoly_safe {purity : Array Bool} {i : Nat} {nd : AurmCamNode}
    {ps : Array PrimPoly} {used : UInt16} {p : PrimPoly} {slots : Nat}
    {peak : Nat} (inv : PoolLayout ps used peak)
    (h : handlePoly purity i nd ps used = some (p, slots)) :
    C99.Packed p slots ∧ used.toNat + slots ≤ 1024 := by
  unfold handlePoly at h
  split at h
  · rename_i guard
    have lt : used < 1024 := of_decide_eq_true (Bool.and_eq_true_iff.mp guard).1
    have room : used.toNat + 1 ≤ 1024 := UInt16.lt_iff_toNat_lt.mp lt
    have atom : (C99.atom i).map (fun a => (a, (1 : Nat))) = some (p, slots) →
        C99.Packed p slots ∧ used.toNat + slots ≤ 1024 := by
      intro ha
      by_cases hi : i < 1024
      · rw [C99.atom_exact hi, Option.map_some] at ha
        cases ha
        refine ⟨⟨Nat.le_refl _, ?_⟩, room⟩
        intro t ht
        cases List.mem_singleton.mp ht
        exact show 1 ≤ 16 by decide
      · simp only [C99.atom, hi, ↓reduceIte, Option.map_none] at ha
        cases ha
    split at h
    · rename_i w
      cases h
      exact ⟨C99.Packed.addTerm w [] (Nat.zero_le _) []
        ⟨Nat.le_refl _, fun _ h => nomatch h⟩, room⟩
    · split at h
      · rename_i x y hx hy
        have left := inv.row hx
        have right := inv.row hy
        split at h
        · split at h
          · rename_i reserve
            cases h
            exact ⟨C99.Packed.add x y left right, ((C99.reserve_iff ..).mp reserve).2⟩
          · cases h
        · split at h
          · rename_i reserve
            cases h
            have scaled := C99.Packed.scale (0 - 1) [] y
              (fun t ht => by rw [List.length_nil, Nat.zero_add]; exact right.2 _ ht)
            exact ⟨C99.Packed.add _ _ left scaled, ((C99.reserve_iff ..).mp reserve).2⟩
          · cases h
        · split at h
          · rename_i tests
            cases h
            obtain ⟨reserve, degrees⟩ := Bool.and_eq_true_iff.mp tests
            simp only [List.all_eq_true, C99.degreeFits_iff] at degrees
            exact ⟨C99.Packed.mul x y degrees, ((C99.reserve_iff ..).mp reserve).2⟩
          · cases h
        · exact atom h
      · cases h
    · exact atom h
  · cases h

private theorem polyStep_layout {need purity : Array Bool} {nd : AurmCamNode}
    {ps : Array PrimPoly} {used : UInt16} {out : Array PrimPoly × UInt16 × Nat}
    {peak : Nat} (inv : PoolLayout ps used peak) (h : polyStep need purity (ps, used, peak) nd = some out) :
    PoolLayout out.1 out.2.1 out.2.2 ∧ peak ≤ out.2.2 := by
  unfold polyStep at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨inv.push (p := []) (slots := 0) ⟨Nat.le_refl _, fun _ h => nomatch h⟩
      rfl inv.live inv.bound, Nat.le_refl _⟩
  · split at h
    · rename_i p slots hp
      split at h
      · rename_i next hn
        cases h
        obtain ⟨fit, room⟩ := handlePoly_safe inv hp
        have cursor := (C99.advance_exact hn).1
        refine ⟨inv.push fit cursor ?_ (Nat.max_le.mpr ⟨inv.bound, room⟩), Nat.le_max_left _ _⟩
        rw [cursor]
        exact Nat.le_trans (Nat.add_le_add_left fit.1 _) (Nat.le_max_right _ _)
      · cases h
    · cases h

private theorem polyFold_layout (need purity : Array Bool) (front : List AurmCamNode)
    (st out : Array PrimPoly × UInt16 × Nat) (inv : PoolLayout st.1 st.2.1 st.2.2)
    (h : front.foldlM (polyStep need purity) st = some out) :
    PoolLayout out.1 out.2.1 out.2.2 ∧ st.2.2 ≤ out.2.2 := by
  induction front generalizing st with
  | nil => cases h; exact ⟨inv, Nat.le_refl _⟩
  | cons nd rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, step, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, used, peak⟩ := st
    obtain ⟨valid, le⟩ := polyStep_layout inv step
    obtain ⟨final, le'⟩ := ih next valid more
    exact ⟨final, Nat.le_trans le le'⟩

/-- Safety at every completed prefix, including before a later refusal.
The reported charge covers every such peak. At the next node every
admissible reservation fits, and all surviving terms have degree at most sixteen. -/
@[expose] def PoolSafe (nodes : Array AurmCamNode) (l r : Nat) : Prop :=
  ∀ (n : Nat) (ps : Array PrimPoly) (used : UInt16) (peak : Nat),
    (nodes.toList.take n).foldlM (polyStep (polyNeed nodes l r) (pureNodes nodes))
        (#[], 0, 0) = some (ps, used, peak) →
    PoolLayout ps used peak ∧ peak ≤ (ringRun nodes l r).2 ∧ ∀ nd p slots,
      handlePoly (pureNodes nodes) ps.size nd ps used = some (p, slots) →
      C99.Packed p slots ∧ used.toNat + slots ≤ 1024

theorem ringRun_safe (nodes : Array AurmCamNode) (l r : Nat) : PoolSafe nodes l r := by
  intro n ps used peak run
  obtain ⟨inv, _⟩ := polyFold_layout (polyNeed nodes l r) (pureNodes nodes) (nodes.toList.take n)
    (#[], 0, 0) (ps, used, peak) ⟨rfl, by decide, by decide, fun _ h => nomatch h⟩ run
  refine ⟨inv, ?_, fun _ _ _ h => handlePoly_safe inv h⟩
  unfold ringRun
  split
  · rename_i final cursor high done
    rw [← Array.foldlM_toList, ← List.take_append_drop n nodes.toList,
      List.foldlM_append, run] at done
    exact (polyFold_layout (polyNeed nodes l r) (pureNodes nodes) (nodes.toList.drop n)
      (ps, used, peak) (final, cursor, high) inv done).2
  · exact inv.bound

theorem ringRun_bound (nodes : Array AurmCamNode) (l r : Nat) :
    (ringRun nodes l r).2 ≤ 1024 := by
  unfold ringRun
  split
  · rename_i ps used peak run
    rw [← Array.foldlM_toList] at run
    have safe := ringRun_safe nodes l r nodes.toList.length ps used peak
    rw [List.take_length] at safe
    exact (safe run).1.bound
  · exact Nat.le_refl _

/-- Squaring one variable four times fills the degree field exactly.
A further multiplication by the same variable is rejected. Subtraction
of a row from itself releases the full reservation of two slots, which
still count towards the peak. -/
@[expose] def ringPoolCheck : Bool :=
  let node := fun (op : BinPrim64) (x y : Nat) =>
    ArenaNode24.opNode (.kernel (.Prim64 (.bin op))) [(0, x), (0, y)] 1 false
  let ns := #[ArenaNode24.bvar 0 false, node .mul 0 0, node .mul 1 1,
    node .mul 2 2, node .mul 3 3, node .mul 4 0, node .sub 4 4]
  ringRun ns 4 4 == (true, 5) && ringRun ns 5 5 == (false, 1024) &&
    ringRun ns 6 6 == (true, 7) &&
    !C99.reserve 0 256 256 true && C99.reserve 0 32 32 true && !C99.reserve 1 32 32 true &&
    C99.degreeFits 8 8 && !C99.degreeFits 8 9 &&
    C99.advance 1023 1 == some 1024 && (C99.advance 1024 1).isNone

theorem ringPoolCheck_passes : ringPoolCheck = true := by
  obtain ⟨a, b, c, d, e, f, g⟩ := C99.pool_boundaries
  simp only [ringPoolCheck, a, b, c, d, e, f, g]
  decide +kernel

/-! ## The marking pass reaches every operand -/

theorem ringArgs?_kids {nd : AurmCamNode} {l r : Nat} (h : ringArgs? nd = some (l, r)) :
    ∃ k₁ k₂, camKids nd = [(k₁, l), (k₂, r)] := by
  unfold ringArgs? at h
  split at h
  · split at h
    all_goals first
      | cases h
        exact ⟨_, _, rfl⟩
      | cases h
  · cases h

private theorem setTrue_mono {need : Array Bool} {j : Nat} (l : Nat) (h : need[j]? = some true) :
    (need.setIfInBounds l true)[j]? = some true := by
  rw [Array.getElem?_setIfInBounds]
  split
  · rename_i e
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
    rw [ite_eq_left (by omega)]
  · exact h

theorem markPoly_mono (nodes : Array AurmCamNode) (i : Nat) {need : Array Bool} {j : Nat}
    (h : need[j]? = some true) : (markPoly nodes i need)[j]? = some true := by
  unfold markPoly
  split
  · exact h
  · split
    · exact setTrue_mono _ (setTrue_mono _ h)
    · exact h

theorem markPoly_frame {nodes : Array AurmCamNode} {i : Nat} {need : Array Bool} {j : Nat}
    (hj : ∀ nd l r, nodes[i]? = some nd → ringArgs? nd = some (l, r) → l ≠ j ∧ r ≠ j) :
    (markPoly nodes i need)[j]? = need[j]? := by
  unfold markPoly
  split
  · rfl
  · split
    · rename_i l r heq
      obtain ⟨nd, hnd, hr⟩ := Option.bind_eq_some_iff.mp heq
      obtain ⟨h1, h2⟩ := hj nd l r hnd hr
      rw [Array.getElem?_setIfInBounds_ne h2, Array.getElem?_setIfInBounds_ne h1]
    · rfl

theorem markPoly_here {nodes : Array AurmCamNode} {i : Nat} {need : Array Bool} {nd : AurmCamNode}
    {l r : Nat} (hnd : nodes[i]? = some nd) (ha : ringArgs? nd = some (l, r))
    (hi : need[i]? = some true) (hl : l < need.size) (hr : r < need.size) :
    (markPoly nodes i need)[l]? = some true ∧ (markPoly nodes i need)[r]? = some true := by
  have c : (need[i]? != some true) = false := by simp [hi]
  simp only [markPoly, c, Bool.false_eq_true, ↓reduceIte, hnd, Option.bind_some, ha]
  exact ⟨setTrue_mono _ (Array.getElem?_setIfInBounds_self_of_lt hl),
    Array.getElem?_setIfInBounds_self_of_lt (by rw [Array.size_setIfInBounds]; exact hr)⟩

/-- Whenever a needed node is expanded, its operands are needed. -/
@[expose] def NeedClosed (nodes : Array AurmCamNode) (need : Array Bool) : Prop :=
  ∀ (i : Nat) (nd : AurmCamNode) (l r : Nat), nodes[i]? = some nd → ringArgs? nd = some (l, r) →
    need[i]? = some true → need[l]? = some true ∧ need[r]? = some true

theorem foldr_markPoly_mono (nodes : Array AurmCamNode) {need : Array Bool} {j : Nat}
    (h : need[j]? = some true) :
    ∀ (is : List Nat), (is.foldr (markPoly nodes) need)[j]? = some true
  | [] => h
  | i :: is => markPoly_mono nodes i (foldr_markPoly_mono nodes h is)

theorem foldr_markPoly_closed {nodes : Array AurmCamNode}
    (kidsLt : ∀ i nd, nodes[i]? = some nd → ∀ e ∈ camKids nd, e.2 < i) (need : Array Bool) :
    ∀ (is : List Nat), is.Pairwise (· < ·) →
      ∀ i ∈ is, ∀ (nd : AurmCamNode) (l r : Nat), nodes[i]? = some nd →
        ringArgs? nd = some (l, r) → (is.foldr (markPoly nodes) need)[i]? = some true →
        (is.foldr (markPoly nodes) need)[l]? = some true ∧
          (is.foldr (markPoly nodes) need)[r]? = some true
  | [], _, i, hi, _, _, _, _, _, _ => by cases hi
  | i₀ :: rest, pw, i, hi, nd, l, r, hnd, ha, h => by
    obtain ⟨first, pw'⟩ := List.pairwise_cons.mp pw
    have below : ∀ nd' l' r', nodes[i₀]? = some nd' → ringArgs? nd' = some (l', r') →
        l' < i₀ ∧ r' < i₀ := by
      intro nd' l' r' hnd' ha'
      obtain ⟨k₁, k₂, hk⟩ := ringArgs?_kids ha'
      have lt := kidsLt i₀ nd' hnd'
      rw [hk] at lt
      exact ⟨lt (k₁, l') (by simp), lt (k₂, r') (by simp)⟩
    simp only [List.foldr_cons] at h ⊢
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [markPoly_frame (fun nd' l' r' hnd' ha' => by
        obtain ⟨a, b⟩ := below nd' l' r' hnd' ha'
        exact ⟨by omega, by omega⟩)] at h
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
      obtain ⟨a, b⟩ := below nd l r hnd ha
      exact markPoly_here hnd ha h (by omega) (by omega)
    · have gt := first i hi
      rw [markPoly_frame (fun nd' l' r' hnd' ha' => by
        obtain ⟨a, b⟩ := below nd' l' r' hnd' ha'
        exact ⟨by omega, by omega⟩)] at h
      obtain ⟨a, b⟩ := foldr_markPoly_closed kidsLt need rest pw' i hi nd l r hnd ha h
      exact ⟨markPoly_mono nodes i₀ a, markPoly_mono nodes i₀ b⟩

theorem polyNeed_closed {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (l r : Nat) : NeedClosed nodes (polyNeed nodes l r) := by
  intro i nd x y hnd ha h
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp hnd
  exact foldr_markPoly_closed
    (fun i nd hnd => by obtain ⟨_, _, _, hk⟩ := rb.node i nd hnd; exact hk) _ (List.range nodes.size)
    List.pairwise_lt_range i (List.mem_range.mpr lt) nd x y hnd ha h

theorem polyNeed_roots (nodes : Array AurmCamNode) {l r : Nat} (hl : l < nodes.size)
    (hr : r < nodes.size) :
    (polyNeed nodes l r)[l]? = some true ∧ (polyNeed nodes l r)[r]? = some true := by
  unfold polyNeed
  exact ⟨foldr_markPoly_mono nodes
      (setTrue_mono _ (Array.getElem?_setIfInBounds_self_of_lt (by rw [Array.size_replicate]; exact hl))) _,
    foldr_markPoly_mono nodes (Array.getElem?_setIfInBounds_self_of_lt
      (by rw [Array.size_setIfInBounds, Array.size_replicate]; exact hr)) _⟩

/-! ## Soundness -/

/-- The polynomial at a handle is the core normal form of a word expression
over handle-named variables, and the term at the handle is that expression
with every variable replaced by the word it names. -/
@[expose] def PolyAt (ts : Array ABT) (i : Nat) (p : PrimPoly) : Prop :=
  ∃ (s : ABT) (hs : isPurePrim64Term s = true) (t : ABT),
    normPolyOfPure s hs = p ∧ ts[i]? = some t ∧ subst (wordAt ts) s = t

theorem polyAt_add_witness :
    let e := mkPrimBin .add (mkPrimLit 5) (mkPrimLit 7)
    PolyAt #[mkPrimLit 5, e] 1 (normPolyOfPure e rfl) := by
  intro e
  exact ⟨e, rfl, e, rfl, rfl, by simp only [e, subst_mkPrimBin, subst_mkPrimLit]⟩

theorem handlePoly_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {need : Array Bool} (closed : NeedClosed nodes need) {i : Nat} {nd : AurmCamNode}
    (hnd : nodes[i]? = some nd) (hneed : need[i]? = some true) {ps : Array PrimPoly}
    {used : UInt16} {p : PrimPoly} {slots : Nat}
    (inv : ∀ (j : Nat) (q : PrimPoly), ps[j]? = some q → need[j]? = some true → PolyAt ts j q)
    (h : handlePoly (pureNodes nodes) i nd ps used = some (p, slots)) : PolyAt ts i p := by
  obtain ⟨t, ht, hn, hlt⟩ := rb.node i nd hnd
  have pok := pureNodes_spec rb
  unfold handlePoly at h
  split at h
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    have pure : isPurePrim64Term t = true := hn.pure (fun e _ he => pok e.2 he) guard.2
    have atom : (C99.atom i).map (fun a => (a, (1 : Nat))) = some (p, slots) →
        PolyAt ts i p := by
      intro ha
      by_cases hi : i < 1024
      · rw [C99.atom_exact hi, Option.map_some] at ha
        cases ha
        exact ⟨.bvar i, rfl, t, rfl, ht, wordAt_eq ht pure⟩
      · simp only [C99.atom, hi, ↓reduceIte, Option.map_none] at ha
        cases ha
    split at h
    · cases h
      cases hn with
      | plain op hk =>
        cases hk
        exact ⟨mkPrimLit _, rfl, _, rfl, ht, subst_mkPrimLit _ _⟩
      | ext _ _ _ _ hp _ => simp [plainOp?] at hp
    · rename_i op k₁ l k₂ r
      cases hn with
      | ext _ _ _ _ hp _ => simp [plainOp?] at hp
      | plain _ hk =>
        cases hk with
        | cons hl hk =>
          cases hk with
          | cons hr hk =>
            cases hk
            rename_i a b
            split at h
            · rename_i x y hx hy
              have operands : ringArgs? (.opNode (.kernel (.Prim64 (.bin op))) [(0, l), (0, r)] 1 false) =
                  some (l, r) →
                  ∃ (sx : ABT) (hsx : isPurePrim64Term sx = true) (sy : ABT)
                    (hsy : isPurePrim64Term sy = true),
                    normPolyOfPure sx hsx = x ∧ normPolyOfPure sy hsy = y ∧
                    subst (wordAt ts) (mkPrimBin op sx sy) = mkPrimBin op a b := by
                intro ha
                obtain ⟨nl, nr⟩ := closed i _ l r hnd ha hneed
                obtain ⟨sx, hsx, tx, ex, htx, etx⟩ := inv l x hx nl
                obtain ⟨sy, hsy, ty, ey, hty, ety⟩ := inv r y hy nr
                cases Option.some.inj (htx.symm.trans hl)
                cases Option.some.inj (hty.symm.trans hr)
                exact ⟨sx, hsx, sy, hsy, ex, ey, by rw [subst_mkPrimBin, etx, ety]⟩
              split at h
              · split at h
                · cases h
                  obtain ⟨sx, hsx, sy, hsy, rfl, rfl, e⟩ := operands rfl
                  exact ⟨mkPrimBin .add sx sy, isPurePrim64Term_bin .add hsx hsy, _, rfl, ht, e⟩
                · cases h
              · split at h
                · cases h
                  obtain ⟨sx, hsx, sy, hsy, rfl, rfl, e⟩ := operands rfl
                  exact ⟨mkPrimBin .sub sx sy, isPurePrim64Term_bin .sub hsx hsy, _, rfl, ht, e⟩
                · cases h
              · split at h
                · cases h
                  obtain ⟨sx, hsx, sy, hsy, rfl, rfl, e⟩ := operands rfl
                  exact ⟨mkPrimBin .mul sx sy, isPurePrim64Term_bin .mul hsx hsy, _, rfl, ht, e⟩
                · cases h
              · exact atom h
            · cases h
    · exact atom h
  · cases h

private theorem polyFold_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {need : Array Bool} (closed : NeedClosed nodes need) :
    ∀ (rest : List AurmCamNode) (ps : Array PrimPoly) (used : UInt16) (peak : Nat)
      (out : Array PrimPoly × UInt16 × Nat),
      (∀ (j : Nat) (nd : AurmCamNode), rest[j]? = some nd → nodes[ps.size + j]? = some nd) →
      (∀ (j : Nat) (q : PrimPoly), ps[j]? = some q → need[j]? = some true → PolyAt ts j q) →
      rest.foldlM (polyStep need (pureNodes nodes)) (ps, used, peak) = some out →
      out.1.size = ps.size + rest.length ∧
        ∀ (j : Nat) (q : PrimPoly), out.1[j]? = some q → need[j]? = some true → PolyAt ts j q
  | [], ps, used, peak, out, _, inv, run => by
    cases run
    exact ⟨rfl, inv⟩
  | nd :: rest, ps, used, peak, out, here, inv, run => by
    rw [List.foldlM_cons] at run
    have hnd : nodes[ps.size]? = some nd := here 0 nd rfl
    cases hs : polyStep need (pureNodes nodes) (ps, used, peak) nd with
    | none => simp only [hs, Bind.bind, Option.bind] at run; cases run
    | some st =>
      simp only [hs, Bind.bind, Option.bind] at run
      obtain ⟨ps', used', peak'⟩ := st
      have step : ps'.size = ps.size + 1 ∧
          ∀ (j : Nat) (q : PrimPoly), ps'[j]? = some q → need[j]? = some true → PolyAt ts j q := by
        unfold polyStep at hs
        dsimp only at hs
        by_cases hneed : need[ps.size]? = some true
        · have c : (need[ps.size]? != some true) = false := by simp [hneed]
          simp only [c, Bool.false_eq_true, ↓reduceIte] at hs
          cases hp : handlePoly (pureNodes nodes) ps.size nd ps used with
          | none => rw [hp] at hs; cases hs
          | some pair =>
            obtain ⟨p, slots⟩ := pair
            rw [hp] at hs
            dsimp only at hs
            cases ha : C99.advance used p.length with
            | none => rw [ha] at hs; cases hs
            | some next =>
              rw [ha] at hs
              cases hs
              refine ⟨Array.size_push _, ?_⟩
              intro j q hj hn
              rw [Array.getElem?_push] at hj
              split at hj
              · rename_i e
                cases Option.some.inj hj
                rw [e]
                exact handlePoly_sound rb closed hnd hneed inv hp
              · exact inv j q hj hn
        · have c : (need[ps.size]? != some true) = true := by simp [hneed]
          simp only [c, ↓reduceIte] at hs
          cases hs
          refine ⟨Array.size_push _, ?_⟩
          intro j q hj hn
          rw [Array.getElem?_push] at hj
          split at hj
          · rename_i e
            rw [e] at hn
            exact (hneed hn).elim
          · exact inv j q hj hn
      obtain ⟨sz, inv'⟩ := polyFold_sound rb closed rest ps' used' peak' out
        (by
          intro j nd' hj
          have := here (j + 1) nd' (by rw [List.getElem?_cons_succ]; exact hj)
          rw [step.1]
          rwa [show ps.size + 1 + j = ps.size + (j + 1) by omega])
        step.2 run
      refine ⟨?_, inv'⟩
      rw [sz, step.1, List.length_cons]
      omega

/-- An accepted ring step is a conversion between the terms at its two handles. -/
theorem checkHandlePoly_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {l r : Nat} (h : checkHandlePoly nodes l r = true) :
    Rel ts E U l r := by
  unfold checkHandlePoly ringRun at h
  split at h
  · rename_i ps used peak run
    dsimp only at h
    split at h
    · rename_i x y hx hy
      rw [← Array.foldlM_toList] at run
      obtain ⟨sz, inv⟩ := polyFold_sound rb (polyNeed_closed rb l r) nodes.toList #[] 0 0 (ps, used, peak)
        (by intro j nd hj; simpa using hj) (by intro j q hj; simp at hj) run
      have size : ps.size = nodes.size := by simpa using sz
      have ll : l < nodes.size := by
        obtain ⟨hlx, _⟩ := Array.getElem?_eq_some_iff.mp hx
        rwa [← size]
      have rl : r < nodes.size := by
        obtain ⟨hly, _⟩ := Array.getElem?_eq_some_iff.mp hy
        rwa [← size]
      obtain ⟨nl, nr⟩ := polyNeed_roots nodes ll rl
      obtain ⟨sl, hsl, tl, rfl, htl, rfl⟩ := inv l x hx nl
      obtain ⟨sr, hsr, tr, rfl, htr, rfl⟩ := inv r y hy nr
      have e : normPolyEq sl sr = true := by
        simp only [normPolyEq, normPoly, hsl, hsr, ↓reduceDIte]
        exact h
      exact ⟨_, _, htl, htr,
        (ringConv_subst (wordAt ts) (wordAt_pure ts)
          (normPolyEq_sound_in (G := .ringOnly) rfl E U sl sr e)).weaken (ConvGuard.ringOnly_le rfl)⟩
    · cases h
  · cases h

end Aurora.MicroKernel.AuroracMicro

end
