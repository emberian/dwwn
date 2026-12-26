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
product before expansion, including terms which may subsequently cancel. -/
@[expose] def handlePoly (purity : Array Bool) (i : Nat) (nd : AurmCamNode) (ps : Array PrimPoly)
    (used : UInt16) : Option PrimPoly :=
  if (used < 1024 && isPurePrim64ArenaNode purity nd) = true then
    match nd with
    | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => some (addPolyTerm w [] [])
    | .opNode (.kernel (.Prim64 (.bin op))) [(_, l), (_, r)] 1 false =>
      match ps[l]?, ps[r]? with
      | some x, some y =>
        match op with
        | .add =>
          if C99.reserve used x.length y.length false then some (addPoly x y) else none
        | .sub =>
          if C99.reserve used x.length y.length false then
            some (addPoly x (mulPolyTerm (0 - 1) [] y))
          else none
        | .mul =>
          if C99.reserve used x.length y.length true &&
              x.all (fun a => y.all fun b => C99.degreeFits a.2.length b.2.length) then
            some (mulPoly x y)
          else none
        | _ => C99.atom i
      | _, _ => none
    | _ => C99.atom i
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
@[expose] def polyStep (need purity : Array Bool) (st : Array PrimPoly × UInt16) (nd : AurmCamNode) :
    Option (Array PrimPoly × UInt16) :=
  if need[st.1.size]? != some true then some (st.1.push [], st.2)
  else
    match handlePoly purity st.1.size nd st.1 st.2 with
    | some p =>
      match C99.advance st.2 p.length with
      | some next => some (st.1.push p, next)
      | none => none
    | none => none

@[expose] def checkHandlePoly (nodes : Array AurmCamNode) (l r : Nat) : Bool :=
  match nodes.foldlM (polyStep (polyNeed nodes l r) (pureNodes nodes)) (#[], 0) with
  | some (ps, _) =>
    match ps[l]?, ps[r]? with
    | some x, some y => polyEq x y
    | _, _ => false
  | none => false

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
    {used : UInt16} {p : PrimPoly}
    (inv : ∀ (j : Nat) (q : PrimPoly), ps[j]? = some q → need[j]? = some true → PolyAt ts j q)
    (h : handlePoly (pureNodes nodes) i nd ps used = some p) : PolyAt ts i p := by
  obtain ⟨t, ht, hn, hlt⟩ := rb.node i nd hnd
  have pok := pureNodes_spec rb
  unfold handlePoly at h
  split at h
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    have pure : isPurePrim64Term t = true := hn.pure (fun e _ he => pok e.2 he) guard.2
    have atom : ∀ {q : PrimPoly}, C99.atom i = some q → PolyAt ts i q := by
      intro q ha
      unfold C99.atom at ha
      split at ha
      · rename_i lt
        cases ha
        have hi : i.toUInt16.toNat = i :=
          UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
        rw [hi]
        exact ⟨.bvar i, rfl, t, rfl, ht, wordAt_eq ht pure⟩
      · cases ha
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
    ∀ (rest : List AurmCamNode) (ps : Array PrimPoly) (used : UInt16)
      (out : Array PrimPoly × UInt16),
      (∀ (j : Nat) (nd : AurmCamNode), rest[j]? = some nd → nodes[ps.size + j]? = some nd) →
      (∀ (j : Nat) (q : PrimPoly), ps[j]? = some q → need[j]? = some true → PolyAt ts j q) →
      rest.foldlM (polyStep need (pureNodes nodes)) (ps, used) = some out →
      out.1.size = ps.size + rest.length ∧
        ∀ (j : Nat) (q : PrimPoly), out.1[j]? = some q → need[j]? = some true → PolyAt ts j q
  | [], ps, used, out, _, inv, run => by
    cases run
    exact ⟨rfl, inv⟩
  | nd :: rest, ps, used, out, here, inv, run => by
    rw [List.foldlM_cons] at run
    have hnd : nodes[ps.size]? = some nd := here 0 nd rfl
    cases hs : polyStep need (pureNodes nodes) (ps, used) nd with
    | none => simp only [hs, Bind.bind, Option.bind] at run; cases run
    | some st =>
      simp only [hs, Bind.bind, Option.bind] at run
      obtain ⟨ps', used'⟩ := st
      have step : ps'.size = ps.size + 1 ∧
          ∀ (j : Nat) (q : PrimPoly), ps'[j]? = some q → need[j]? = some true → PolyAt ts j q := by
        unfold polyStep at hs
        dsimp only at hs
        by_cases hneed : need[ps.size]? = some true
        · have c : (need[ps.size]? != some true) = false := by simp [hneed]
          simp only [c, Bool.false_eq_true, ↓reduceIte] at hs
          cases hp : handlePoly (pureNodes nodes) ps.size nd ps used with
          | none => rw [hp] at hs; cases hs
          | some p =>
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
      obtain ⟨sz, inv'⟩ := polyFold_sound rb closed rest ps' used' out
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
  unfold checkHandlePoly at h
  split at h
  · rename_i ps used run
    split at h
    · rename_i x y hx hy
      rw [← Array.foldlM_toList] at run
      obtain ⟨sz, inv⟩ := polyFold_sound rb (polyNeed_closed rb l r) nodes.toList #[] 0 (ps, used)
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
