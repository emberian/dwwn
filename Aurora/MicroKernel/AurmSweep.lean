module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmBeta

/-!
# One congruence sweep on handles

A sweep seeds a union-find forest with every pair already verified by the
tape, asks whether the two endpoints are congruent, and if not merges each node
with an earlier congruent node in one bottom-up pass before asking again.

Congruence of two nodes compares heads and recurses into the children. On a
shared DAG that recursion revisits pairs, so a pair found congruent is recorded
as the node's mate, and every recursive call spends one unit of the allowance
of the step. The forest only gains unions during a sweep, so a recorded mate
stays congruent.

Every union and every recorded mate is a conversion between the terms at the
two handles. That invariant is all soundness needs.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-- `work` is what remains of the allowance and `calls` what has been spent.
`probes` counts the queries a sweep asks at top level, which are not paid. -/
structure SweepMemo where
  uf : Array Nat
  mate : Array (Option Nat)
  work : Nat
  calls : Nat
  spent : Bool
  probes : Nat

@[expose] def SweepMemo.pay (s : SweepMemo) : Bool × SweepMemo :=
  if s.work = 0 then (false, { s with spent := true })
  else (true, { s with work := s.work - 1, calls := s.calls + 1 })

@[expose] def SweepMemo.total (s : SweepMemo) : Nat := s.work + s.calls

theorem SweepMemo.pay_total (s : SweepMemo) : s.pay.2.total = s.total := by
  unfold SweepMemo.pay SweepMemo.total
  split
  · rfl
  · simp only
    omega

@[expose] def hasPair : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (a, b) :: rest, l, r => (a == l && b == r) || hasPair rest l r

/-- Compare children pairwise. A pair identical to an earlier sibling pair
has been answered. Every other pair costs one unit before it is examined. -/
@[expose] def congKids (f : Nat → Nat → SweepMemo → Bool × SweepMemo) :
    List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → SweepMemo → Bool × SweepMemo
  | _, [], [], s => (true, s)
  | done, (_, l) :: as, (_, r) :: bs, s =>
    if hasPair done l r then congKids f done as bs s
    else
      match s.pay with
      | (false, s) => (false, s)
      | (true, s) =>
        match f l r s with
        | (true, s) => congKids f ((l, r) :: done) as bs s
        | (false, s) => (false, s)
  | _, [], _ :: _, s => (false, s)
  | _, _ :: _, [], s => (false, s)

/-- Are the nodes at `x` and `y` congruent modulo the forest? Equal roots
suffice. Otherwise the heads must agree and the children be congruent. -/
@[expose] def congruent (nodes : Array AurmCamNode) (n : Nat) :
    Nat → Nat → Nat → SweepMemo → Bool × SweepMemo
  | 0, _, _, s => (false, { s with spent := true })
  | fuel + 1, x, y, s =>
    if (decide (x < nodes.size) && decide (y < nodes.size)) = false then (false, s)
    else if ufFind s.uf n x == ufFind s.uf n y then (true, s)
    else
      match nodes[x]? with
      | none => (false, s)
      | some a =>
        match nodes[y]? with
        | none => (false, s)
        | some b =>
          if sameHead a b = false then (false, s)
          else if s.mate[x]? == some (some y) then (true, s)
          else
            match congKids (congruent nodes n fuel) [] (camKids a) (camKids b) s with
            | (true, s) => (true, { s with mate := setAt s.mate x (some y) })
            | (false, s) => (false, s)

/-- The greatest earlier node congruent to `i`, scanning downward from `j - 1`. -/
@[expose] def findRep (nodes : Array AurmCamNode) (n fuel i : Nat) :
    Nat → SweepMemo → Option Nat × SweepMemo
  | 0, s => (none, s)
  | j + 1, s =>
    match congruent nodes n fuel j i { s with probes := s.probes + 1 } with
    | (true, s) => (some j, s)
    | (false, s) => findRep nodes n fuel i j s

/-- One bottom-up pass: merge each node with its representative, if any. -/
@[expose] def sweepLoop (nodes : Array AurmCamNode) (n fuel : Nat) : Nat → SweepMemo → SweepMemo
  | 0, s => s
  | rem + 1, s =>
    match findRep nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s with
    | (some j, s) => sweepLoop nodes n fuel rem { s with uf := ufUnion s.uf n (n - (rem + 1)) j }
    | (none, s) => sweepLoop nodes n fuel rem s

@[expose] def seedUf (n : Nat) (verified : Array (Nat × Nat)) : Array Nat :=
  verified.foldl (fun uf p => ufUnion uf n p.1 p.2) (ufInit n)

/-- Replay one sweep step for the pair `x`, `y`. The final state is returned
for every verdict. Running out of allowance anywhere refuses the step. -/
@[expose] def sweepRun (nodes : Array AurmCamNode) (verified : Array (Nat × Nat))
    (work x y : Nat) : Bool × SweepMemo :=
  match congruent nodes nodes.size (work + 1) x y
      ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩ with
  | (true, s1) => (true, s1)
  | (false, s1) =>
    match congruent nodes nodes.size (work + 1) x y
        (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }) with
    | (ok, s3) => (ok && !s3.spent, s3)

/-! ## Soundness -/

/-- The terms at two handles are convertible. -/
@[expose] def Rel (ts : Array ABT) (E : Judge.GlobalEnv) (U : UnfoldSet) (i j : Nat) : Prop :=
  ∃ a b, ts[i]? = some a ∧ ts[j]? = some b ∧ ConvRel E U a b

theorem Rel.refl {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {i : Nat}
    (h : i < ts.size) : Rel ts E U i i :=
  ⟨ts[i], ts[i], Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem h, .refl _⟩

theorem Rel.symm {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {i j : Nat}
    (h : Rel ts E U i j) : Rel ts E U j i := by
  obtain ⟨a, b, ha, hb, r⟩ := h
  exact ⟨b, a, hb, ha, .symm r⟩

theorem Rel.trans {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {i j k : Nat}
    (h1 : Rel ts E U i j) (h2 : Rel ts E U j k) : Rel ts E U i k := by
  obtain ⟨a, b, ha, hb, r1⟩ := h1
  obtain ⟨b', c, hb', hc, r2⟩ := h2
  cases Option.some.inj (hb.symm.trans hb')
  exact ⟨a, c, ha, hc, .trans r1 r2⟩

theorem Rel.lt {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {i j : Nat}
    (h : Rel ts E U i j) : i < ts.size ∧ j < ts.size := by
  obtain ⟨_, _, ha, hb, _⟩ := h
  obtain ⟨hla, _⟩ := Array.getElem?_eq_some_iff.mp ha
  obtain ⟨hlb, _⟩ := Array.getElem?_eq_some_iff.mp hb
  exact ⟨hla, hlb⟩

/-- Every parent link joins convertible terms. -/
@[expose] def UfOk (ts : Array ABT) (E : Judge.GlobalEnv) (U : UnfoldSet) (uf : Array Nat) : Prop :=
  uf.size = ts.size ∧
  ∀ h, h < ts.size → ∃ p, p < ts.size ∧ uf[h]? = some p ∧ Rel ts E U h p

theorem ufInit_ok (ts : Array ABT) (E : Judge.GlobalEnv) (U : UnfoldSet) :
    UfOk ts E U (ufInit ts.size) :=
  ⟨ufInit_size _, fun h hl => ⟨h, hl, ufInit_getElem? _ h hl, Rel.refl hl⟩⟩

theorem ufFind_ok {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {uf : Array Nat}
    (ok : UfOk ts E U uf) :
    ∀ (fuel h : Nat), h < ts.size → ufFind uf fuel h < ts.size ∧ Rel ts E U h (ufFind uf fuel h)
  | 0, h, hl => ⟨hl, Rel.refl hl⟩
  | fuel + 1, h, hl => by
    obtain ⟨p, hp, hg, hr⟩ := ok.2 h hl
    unfold ufFind
    rw [hg]
    simp only
    split
    · exact ⟨hl, Rel.refl hl⟩
    · obtain ⟨h1, h2⟩ := ufFind_ok ok fuel p hp
      exact ⟨h1, hr.trans h2⟩

theorem ufUnion_ok {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {uf : Array Nat}
    (ok : UfOk ts E U uf) (fuel : Nat) {x y : Nat} (hxy : Rel ts E U x y) :
    UfOk ts E U (ufUnion uf fuel x y) := by
  obtain ⟨hx, hy⟩ := hxy.lt
  obtain ⟨hrx, rx⟩ := ufFind_ok ok fuel x hx
  obtain ⟨hry, ry⟩ := ufFind_ok ok fuel y hy
  unfold ufUnion
  dsimp only
  split
  · exact ok
  · have hRxP : ufFind uf fuel x < uf.size := by rw [ok.1]; exact hrx
    have hRyP : ufFind uf fuel y < uf.size := by rw [ok.1]; exact hry
    simp only [hRxP, hRyP, ↓reduceDIte, ↓reduceIte]
    refine ⟨by rw [Array.size_set, ok.1], ?_⟩
    intro h hl
    by_cases e : ufFind uf fuel x = h
    · refine ⟨ufFind uf fuel y, hry, ?_, ?_⟩
      · have hLt : h < (uf.set (ufFind uf fuel x) (ufFind uf fuel y) hRxP).size := by
          rw [Array.size_set, ok.1]; exact hl
        rw [Array.getElem?_eq_getElem hLt]
        subst e
        rw [Array.getElem_set_self]
      · subst e
        exact rx.symm.trans (hxy.trans ry)
    · obtain ⟨p, hp, hg, hr⟩ := ok.2 h hl
      refine ⟨p, hp, ?_, hr⟩
      have hLt1 : h < uf.size := by rw [ok.1]; exact hl
      have hLt2 : h < (uf.set (ufFind uf fuel x) (ufFind uf fuel y) hRxP).size := by
        rw [Array.size_set]; exact hLt1
      rw [Array.getElem?_eq_getElem hLt2, Array.getElem_set_ne hRxP hLt1 e]
      rwa [Array.getElem?_eq_getElem hLt1] at hg

structure SweepOk (ts : Array ABT) (E : Judge.GlobalEnv) (U : UnfoldSet) (s : SweepMemo) : Prop where
  uf : UfOk ts E U s.uf
  mate : ∀ (x y : Nat), s.mate[x]? = some (some y) → Rel ts E U x y

theorem SweepOk.pay {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {s : SweepMemo}
    (h : SweepOk ts E U s) : SweepOk ts E U s.pay.2 := by
  unfold SweepMemo.pay
  split <;> exact ⟨h.uf, h.mate⟩

/-- Children related pairwise by position, ignoring binder counts. -/
inductive PairRel (R : Nat → Nat → Prop) : List (Nat × Nat) → List (Nat × Nat) → Prop where
  | nil : PairRel R [] []
  | cons {ka l kb r : Nat} {as bs : List (Nat × Nat)} :
      R l r → PairRel R as bs → PairRel R ((ka, l) :: as) ((kb, r) :: bs)

theorem hasPair_cons {R : Nat → Nat → Prop} {done : List (Nat × Nat)} {a b : Nat}
    (hd : ∀ l r, hasPair done l r = true → R l r) (hab : R a b) :
    ∀ l r, hasPair ((a, b) :: done) l r = true → R l r := by
  intro l r h
  simp only [hasPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | h
  · exact hab
  · exact hd l r h

theorem congKids_inv {Inv : SweepMemo → Prop} {R : Nat → Nat → Prop}
    {f : Nat → Nat → SweepMemo → Bool × SweepMemo}
    (hpay : ∀ s, Inv s → Inv s.pay.2)
    (hf : ∀ l r s, Inv s → Inv (f l r s).2 ∧ ((f l r s).1 = true → R l r)) :
    ∀ (done kA kB : List (Nat × Nat)) (s : SweepMemo), Inv s →
      (∀ l r, hasPair done l r = true → R l r) →
      Inv (congKids f done kA kB s).2 ∧ ((congKids f done kA kB s).1 = true → PairRel R kA kB)
  | done, [], [], s, inv, _ => ⟨inv, fun _ => .nil⟩
  | done, (ka, l) :: as, (kb, r) :: bs, s, inv, hd => by
    simp only [congKids]
    split
    · rename_i hhit
      obtain ⟨i2, rest⟩ := congKids_inv hpay hf done as bs s inv hd
      exact ⟨i2, fun h => .cons (hd l r hhit) (rest h)⟩
    · have invp := hpay s inv
      revert invp
      cases s.pay with
      | mk okp s1 =>
        intro invp
        cases okp with
        | false => exact ⟨invp, fun h => by simp at h⟩
        | true =>
          have hfr := hf l r s1 invp
          revert hfr
          simp only
          cases f l r s1 with
          | mk ok s2 =>
            intro hfr
            cases ok with
            | false => exact ⟨hfr.1, fun h => by simp at h⟩
            | true =>
              have rlr := hfr.2 rfl
              obtain ⟨i3, rest⟩ :=
                congKids_inv hpay hf ((l, r) :: done) as bs s2 hfr.1 (hasPair_cons hd rlr)
              exact ⟨i3, fun h => .cons rlr (rest h)⟩
  | _, [], _ :: _, s, inv, _ => ⟨inv, fun h => by simp [congKids] at h⟩
  | _, _ :: _, [], s, inv, _ => ⟨inv, fun h => by simp [congKids] at h⟩

theorem KidsAt.conv {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet} {ks : List Nat}
    {kA : List (Nat × Nat)} {KA : ScopedKids ks} (hA : KidsAt ts ks kA KA) :
    ∀ (kB : List (Nat × Nat)) (KB : ScopedKids ks), KidsAt ts ks kB KB →
      PairRel (Rel ts E U) kA kB → ConvRelKids E U KA KB := by
  induction hA with
  | nil =>
    intro kB KB hB _
    cases hB
    exact .nil
  | cons hk _ ih =>
    intro kB KB hB hr
    cases hB with
    | cons hk' hB' =>
      cases hr with
      | cons hd tl =>
        obtain ⟨a, b, h1, h2, r⟩ := hd
        cases Option.some.inj (h1.symm.trans hk)
        cases Option.some.inj (h2.symm.trans hk')
        exact .cons _ r (ih _ _ hB' tl)

theorem appendMarker_conv {G : ConvGuard} {E : Judge.GlobalEnv} {U : UnfoldSet} (key : Nat) :
    {ks : List Nat} → {K1 K2 : ScopedKids ks} → ConvRelKidsIn G E U K1 K2 →
      ConvRelKidsIn G E U (appendMarker key K1) (appendMarker key K2)
  | _, _, _, .nil => .cons 0 (.refl _) .nil
  | _, _, _, .cons k h t => .cons k h (appendMarker_conv key t)

/-- Nodes with equal heads and pairwise convertible children denote convertible terms. -/
theorem node_conv {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {x y : Nat} {a b : AurmCamNode}
    (hx : nodes[x]? = some a) (hy : nodes[y]? = some b) (hh : sameHead a b = true)
    (hk : PairRel (Rel ts E U) (camKids a) (camKids b)) : Rel ts E U x y := by
  obtain ⟨S, hS, nS, _⟩ := rb.node x _ hx
  obtain ⟨T, hT, nT, _⟩ := rb.node y _ hy
  refine ⟨S, T, hS, hT, ?_⟩
  cases a with
  | bvar i h =>
    cases b with
    | opNode => simp [sameHead] at hh
    | bvar j g =>
      simp only [sameHead, Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rw [nS.var_eq, nT.var_eq]
      exact .refl _
  | opNode o ks w h =>
    cases b with
    | bvar => simp [sameHead] at hh
    | opNode o' ks' w' h' =>
      simp only [sameHead, Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsc⟩ := hh
      simp only [camKids] at hk
      cases nS with
      | plain op hkS =>
        cases nT with
        | plain _ hkT => exact ConvRelIn.congNode op (hkS.conv _ _ hkT hk)
        | ext _ _ _ _ hp _ => simp [plainOp?] at hp
      | ext _ _ _ _ hpS hkS =>
        cases nT with
        | plain op hkT => simp [plainOp?] at hpS
        | ext _ _ _ _ hpT hkT =>
          have e := hkT.scopes.symm.trans (hsc.symm.trans hkS.scopes)
          subst e
          exact ConvRelIn.congNode (.Cocase _) (appendMarker_conv _ (hkS.conv _ _ hkT hk))

/-- A congruence query keeps every union and every recorded mate true, whatever
it answers, and a positive answer is a conversion between the two terms. -/
theorem congruent_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) (n : Nat) :
    ∀ (fuel x y : Nat) (s : SweepMemo), SweepOk ts E U s →
      SweepOk ts E U (congruent nodes n fuel x y s).2 ∧
      ((congruent nodes n fuel x y s).1 = true → Rel ts E U x y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x y s inv
    exact ⟨⟨inv.uf, inv.mate⟩, fun h => by simp [congruent] at h⟩
  | succ fuel ih =>
    intro x y s inv
    simp only [congruent]
    split
    · exact ⟨inv, fun h => by simp at h⟩
    · rename_i hrange
      have hr : x < nodes.size ∧ y < nodes.size := by simpa using hrange
      rw [← rb.size] at hr
      split
      · rename_i hroot
        obtain ⟨_, rx⟩ := ufFind_ok inv.uf n x hr.1
        obtain ⟨_, ry⟩ := ufFind_ok inv.uf n y hr.2
        rw [beq_iff_eq.mp hroot] at rx
        exact ⟨inv, fun _ => rx.trans ry.symm⟩
      · cases hx : nodes[x]? with
        | none => exact ⟨inv, fun h => by simp at h⟩
        | some a =>
          simp only
          cases hy : nodes[y]? with
          | none => exact ⟨inv, fun h => by simp at h⟩
          | some b =>
            simp only
            split
            · exact ⟨inv, fun h => by simp at h⟩
            · rename_i hsame
              have hsame : sameHead a b = true := by simpa using hsame
              split
              · rename_i hmate
                exact ⟨inv, fun _ => inv.mate x y (beq_iff_eq.mp hmate)⟩
              · have hk := congKids_inv (Inv := SweepOk ts E U) (R := Rel ts E U)
                  (f := congruent nodes n fuel) (fun _ i => i.pay) (fun l r sa i => ih l r sa i)
                  [] (camKids a) (camKids b) s inv (by intro l r hp; simp [hasPair] at hp)
                revert hk
                cases congKids (congruent nodes n fuel) [] (camKids a) (camKids b) s with
                | mk ok s2 =>
                  intro hk
                  cases ok with
                  | false => exact ⟨hk.1, fun h => by simp at h⟩
                  | true =>
                    have rxy := node_conv rb E U hx hy hsame (hk.2 rfl)
                    refine ⟨⟨hk.1.uf, ?_⟩, fun _ => rxy⟩
                    intro x' y' hm
                    rcases getElem?_setAt _ _ _ _ _ hm with ⟨rfl, e⟩ | old
                    · cases e
                      exact rxy
                    · exact hk.1.mate x' y' old

theorem findRep_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) (n fuel i : Nat) :
    ∀ (j : Nat) (s : SweepMemo), SweepOk ts E U s →
      SweepOk ts E U (findRep nodes n fuel i j s).2 ∧
      ∀ k, (findRep nodes n fuel i j s).1 = some k → Rel ts E U k i
  | 0, s, inv => ⟨inv, fun k hk => by simp [findRep] at hk⟩
  | j + 1, s, inv => by
    simp only [findRep]
    have hc := congruent_sound rb E U n fuel j i { s with probes := s.probes + 1 } ⟨inv.uf, inv.mate⟩
    revert hc
    cases congruent nodes n fuel j i { s with probes := s.probes + 1 } with
    | mk ok s1 =>
      intro hc
      cases ok with
      | true =>
        refine ⟨hc.1, fun k hk => ?_⟩
        cases Option.some.inj hk
        exact hc.2 rfl
      | false => exact findRep_sound rb E U n fuel i j s1 hc.1

theorem sweepLoop_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) (n fuel : Nat) :
    ∀ (rem : Nat) (s : SweepMemo), SweepOk ts E U s →
      SweepOk ts E U (sweepLoop nodes n fuel rem s)
  | 0, s, inv => inv
  | rem + 1, s, inv => by
    simp only [sweepLoop]
    have hf := findRep_sound rb E U n fuel (n - (rem + 1)) (n - (rem + 1)) s inv
    revert hf
    cases findRep nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s with
    | mk rep s1 =>
      intro hf
      cases rep with
      | none => exact sweepLoop_sound rb E U n fuel rem s1 hf.1
      | some j =>
        exact sweepLoop_sound rb E U n fuel rem _
          ⟨ufUnion_ok hf.1.uf n (hf.2 j rfl).symm, hf.1.mate⟩

theorem seedUf_ok {ts : Array ABT} {E : Judge.GlobalEnv} {U : UnfoldSet}
    {verified : Array (Nat × Nat)}
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → Rel ts E U p.1 p.2) :
    UfOk ts E U (seedUf ts.size verified) := by
  unfold seedUf
  refine Array.foldl_induction (as := verified) (fun _ (uf : Array Nat) => UfOk ts E U uf)
    (ufInit_ok ts E U) ?_
  intro i uf ok
  exact ufUnion_ok ok _ (valid i.val _ (Array.getElem?_eq_getElem i.isLt))

/-- An accepted sweep is a conversion between the terms at its two handles. -/
theorem sweepRun_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {verified : Array (Nat × Nat)}
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → Rel ts E U p.1 p.2)
    {work x y : Nat} (h : (sweepRun nodes verified work x y).1 = true) : Rel ts E U x y := by
  have inv0 : SweepOk ts E U
      ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩ := by
    refine ⟨?_, ?_⟩
    · rw [← rb.size]; exact seedUf_ok valid
    · intro a b hm
      obtain ⟨_, e⟩ := Array.getElem?_eq_some_iff.mp hm
      simp at e
  simp only [sweepRun] at h
  have h1 := congruent_sound rb E U nodes.size (work + 1) x y _ inv0
  revert h1 h
  cases congruent nodes nodes.size (work + 1) x y
      ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩ with
  | mk ok s1 =>
    cases ok with
    | true => intro _ h1; exact h1.2 rfl
    | false =>
      intro h h1
      simp only at h
      have h2 := congruent_sound rb E U nodes.size (work + 1) x y _
        (sweepLoop_sound rb E U nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }
          ⟨h1.1.uf, h1.1.mate⟩)
      revert h2 h
      cases congruent nodes nodes.size (work + 1) x y
          (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }) with
      | mk ok2 s3 =>
        intro h h2
        simp only [Bool.and_eq_true] at h
        exact h2.2 h.1

/-! ## Work accounting -/

theorem congKids_total {f : Nat → Nat → SweepMemo → Bool × SweepMemo}
    (hf : ∀ l r s, (f l r s).2.total = s.total) :
    ∀ (done kA kB : List (Nat × Nat)) (s : SweepMemo), (congKids f done kA kB s).2.total = s.total
  | _, [], [], _ => rfl
  | done, (_, l) :: as, (_, r) :: bs, s => by
    simp only [congKids]
    split
    · exact congKids_total hf done as bs s
    · have hp := s.pay_total
      revert hp
      cases s.pay with
      | mk okp s1 =>
        intro hp
        cases okp with
        | false => exact hp
        | true =>
          have h1 := hf l r s1
          revert h1
          simp only
          cases f l r s1 with
          | mk ok s2 =>
            intro h1
            cases ok with
            | false => exact h1.trans hp
            | true => exact (congKids_total hf _ as bs s2).trans (h1.trans hp)
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl

theorem congruent_total (nodes : Array AurmCamNode) (n : Nat) :
    ∀ (fuel x y : Nat) (s : SweepMemo), (congruent nodes n fuel x y s).2.total = s.total := by
  intro fuel
  induction fuel with
  | zero => intro x y s; rfl
  | succ fuel ih =>
    intro x y s
    simp only [congruent]
    split
    · rfl
    · split
      · rfl
      · cases nodes[x]? with
        | none => rfl
        | some a =>
          simp only
          cases nodes[y]? with
          | none => rfl
          | some b =>
            simp only
            split
            · rfl
            · split
              · rfl
              · have hk := congKids_total (f := congruent nodes n fuel) (fun l r sa => ih l r sa)
                  [] (camKids a) (camKids b) s
                revert hk
                cases congKids (congruent nodes n fuel) [] (camKids a) (camKids b) s with
                | mk ok s2 =>
                  intro hk
                  cases ok <;> exact hk

theorem findRep_total (nodes : Array AurmCamNode) (n fuel i : Nat) :
    ∀ (j : Nat) (s : SweepMemo), (findRep nodes n fuel i j s).2.total = s.total
  | 0, _ => rfl
  | j + 1, s => by
    simp only [findRep]
    have hc : (congruent nodes n fuel j i { s with probes := s.probes + 1 }).2.total = s.total :=
      congruent_total nodes n fuel j i { s with probes := s.probes + 1 }
    revert hc
    cases congruent nodes n fuel j i { s with probes := s.probes + 1 } with
    | mk ok s1 =>
      intro hc
      cases ok with
      | true => exact hc
      | false => exact (findRep_total nodes n fuel i j s1).trans hc

theorem sweepLoop_total (nodes : Array AurmCamNode) (n fuel : Nat) :
    ∀ (rem : Nat) (s : SweepMemo), (sweepLoop nodes n fuel rem s).total = s.total
  | 0, _ => rfl
  | rem + 1, s => by
    simp only [sweepLoop]
    have hf := findRep_total nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s
    revert hf
    cases findRep nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s with
    | mk rep s1 =>
      intro hf
      cases rep with
      | none => exact (sweepLoop_total nodes n fuel rem s1).trans hf
      | some j => exact (sweepLoop_total nodes n fuel rem _).trans hf

/-- For every arena, every seed set, every pair of handles and every verdict,
the recursion of one sweep makes at most `work` paid calls. -/
theorem sweepRun_calls (nodes : Array AurmCamNode) (verified : Array (Nat × Nat))
    (work x y : Nat) : (sweepRun nodes verified work x y).2.calls ≤ work := by
  have key : (sweepRun nodes verified work x y).2.total = work := by
    simp only [sweepRun]
    have h1 := congruent_total nodes nodes.size (work + 1) x y
      ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩
    revert h1
    cases congruent nodes nodes.size (work + 1) x y
        ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩ with
    | mk ok s1 =>
      intro h1
      have h1 : s1.total = work := h1
      cases ok with
      | true => exact h1
      | false =>
        simp only
        have h2 := congruent_total nodes nodes.size (work + 1) x y
          (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 })
        revert h2
        cases congruent nodes nodes.size (work + 1) x y
            (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }) with
        | mk ok2 s3 =>
          intro h2
          exact h2.trans ((sweepLoop_total nodes nodes.size (work + 1) nodes.size
            { s1 with probes := s1.probes + 1 }).trans h1)
  unfold SweepMemo.total at key
  omega

/-! ## Top-level queries -/

theorem SweepMemo.pay_probes (s : SweepMemo) : s.pay.2.probes = s.probes := by
  unfold SweepMemo.pay
  split <;> rfl

theorem congKids_probes {f : Nat → Nat → SweepMemo → Bool × SweepMemo}
    (hf : ∀ l r s, (f l r s).2.probes = s.probes) :
    ∀ (done kA kB : List (Nat × Nat)) (s : SweepMemo), (congKids f done kA kB s).2.probes = s.probes
  | _, [], [], _ => rfl
  | done, (_, l) :: as, (_, r) :: bs, s => by
    simp only [congKids]
    split
    · exact congKids_probes hf done as bs s
    · have hp := s.pay_probes
      revert hp
      cases s.pay with
      | mk okp s1 =>
        intro hp
        cases okp with
        | false => exact hp
        | true =>
          have h1 := hf l r s1
          revert h1
          simp only
          cases f l r s1 with
          | mk ok s2 =>
            intro h1
            cases ok with
            | false => exact h1.trans hp
            | true => exact (congKids_probes hf _ as bs s2).trans (h1.trans hp)
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl

/-- A congruence query asks no top-level query of its own. -/
theorem congruent_probes (nodes : Array AurmCamNode) (n : Nat) :
    ∀ (fuel x y : Nat) (s : SweepMemo), (congruent nodes n fuel x y s).2.probes = s.probes := by
  intro fuel
  induction fuel with
  | zero => intro x y s; rfl
  | succ fuel ih =>
    intro x y s
    simp only [congruent]
    split
    · rfl
    · split
      · rfl
      · cases nodes[x]? with
        | none => rfl
        | some a =>
          simp only
          cases nodes[y]? with
          | none => rfl
          | some b =>
            simp only
            split
            · rfl
            · split
              · rfl
              · have hk := congKids_probes (f := congruent nodes n fuel) (fun l r sa => ih l r sa)
                  [] (camKids a) (camKids b) s
                revert hk
                cases congKids (congruent nodes n fuel) [] (camKids a) (camKids b) s with
                | mk ok s2 =>
                  intro hk
                  cases ok <;> exact hk

theorem findRep_probes (nodes : Array AurmCamNode) (n fuel i : Nat) :
    ∀ (j : Nat) (s : SweepMemo), (findRep nodes n fuel i j s).2.probes ≤ s.probes + j
  | 0, _ => Nat.le_refl _
  | j + 1, s => by
    simp only [findRep]
    have hc : (congruent nodes n fuel j i { s with probes := s.probes + 1 }).2.probes = s.probes + 1 :=
      congruent_probes nodes n fuel j i { s with probes := s.probes + 1 }
    revert hc
    cases congruent nodes n fuel j i { s with probes := s.probes + 1 } with
    | mk ok s1 =>
      intro hc
      cases ok with
      | true =>
        have : s1.probes = s.probes + 1 := hc
        show s1.probes ≤ s.probes + (j + 1)
        omega
      | false =>
        have h2 := findRep_probes nodes n fuel i j s1
        have : s1.probes = s.probes + 1 := hc
        show (findRep nodes n fuel i j s1).2.probes ≤ s.probes + (j + 1)
        omega

theorem sweepLoop_probes (nodes : Array AurmCamNode) (n fuel : Nat) :
    ∀ (rem : Nat) (s : SweepMemo), (sweepLoop nodes n fuel rem s).probes ≤ s.probes + rem * n
  | 0, s => by simp [sweepLoop]
  | rem + 1, s => by
    simp only [sweepLoop]
    have hf := findRep_probes nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s
    revert hf
    cases findRep nodes n fuel (n - (rem + 1)) (n - (rem + 1)) s with
    | mk rep s1 =>
      intro hf
      have hf : s1.probes ≤ s.probes + (n - (rem + 1)) := hf
      have step : (rem + 1) * n = rem * n + n := Nat.succ_mul rem n
      cases rep with
      | none =>
        have h2 := sweepLoop_probes nodes n fuel rem s1
        show (sweepLoop nodes n fuel rem s1).probes ≤ s.probes + (rem + 1) * n
        omega
      | some j =>
        have h2 := sweepLoop_probes nodes n fuel rem { s1 with uf := ufUnion s1.uf n (n - (rem + 1)) j }
        have h2 : (sweepLoop nodes n fuel rem { s1 with uf := ufUnion s1.uf n (n - (rem + 1)) j }).probes ≤
            s1.probes + rem * n := h2
        show (sweepLoop nodes n fuel rem { s1 with uf := ufUnion s1.uf n (n - (rem + 1)) j }).probes ≤
          s.probes + (rem + 1) * n
        omega

/-- For every arena, every seed set, every pair of handles and every verdict,
one sweep asks at most `n * n + 2` top-level queries. -/
theorem sweepRun_probes (nodes : Array AurmCamNode) (verified : Array (Nat × Nat))
    (work x y : Nat) :
    (sweepRun nodes verified work x y).2.probes ≤ nodes.size * nodes.size + 2 := by
  simp only [sweepRun]
  have h1 := congruent_probes nodes nodes.size (work + 1) x y
    ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩
  revert h1
  cases congruent nodes nodes.size (work + 1) x y
      ⟨seedUf nodes.size verified, .replicate nodes.size none, work, 0, false, 1⟩ with
  | mk ok s1 =>
    intro h1
    have h1 : s1.probes = 1 := h1
    cases ok with
    | true =>
      show s1.probes ≤ nodes.size * nodes.size + 2
      omega
    | false =>
      simp only
      have h2 := congruent_probes nodes nodes.size (work + 1) x y
        (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 })
      have h3 := sweepLoop_probes nodes nodes.size (work + 1) nodes.size
        { s1 with probes := s1.probes + 1 }
      have h3 : (sweepLoop nodes nodes.size (work + 1) nodes.size
          { s1 with probes := s1.probes + 1 }).probes ≤ s1.probes + 1 + nodes.size * nodes.size := h3
      revert h2
      cases congruent nodes nodes.size (work + 1) x y
          (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }) with
      | mk ok2 s3 =>
        intro h2
        have h2 : s3.probes = (sweepLoop nodes nodes.size (work + 1) nodes.size
          { s1 with probes := s1.probes + 1 }).probes := h2
        show s3.probes ≤ nodes.size * nodes.size + 2
        omega

end Aurora.MicroKernel.AuroracMicro

end
