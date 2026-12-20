module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares.Sampling

/-!
# Witness-dependent round-by-round knowledge

Each `Recv` round pairs a sender message with the following verifier draw.
The message is fixed by the completed rounds. The witness tested after the
draw may depend on the whole subsequent execution. The bad-coin predicate
therefore quantifies over **all possible post-move witnesses**, as in
ArkLib's `Interactive/Security/RoundByRound/KnowledgeSoundness`.

The same transcript drives the receiver, the backward extractor and
the probability calculation. An accepting run that extracts a wrong witness
for a true statement contributes to failure just like a missing witness.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Proof.PresSquares

open Aurora.Proof.BridgeCut (sumBadCard)
open Aurora.Prob.FinProb (SampleDist)

/-- Public-coin knowledge certificate. The receiver owns the length and
acceptance test. The state and extractor may use different witness types
at every prefix. `flip_bound` gives the maximum number of distinct draws
at which at least one post-state witness would fail the backward step. -/
structure RbrKnowledgeGhost {C M : Type} [DecidableEq C] {P Q : PresObj}
    (p : Realizes P) (q : Realizes Q) (r : Recv C M P.Stmt Q.Stmt) where
  Witness : P.Stmt → List (M × C) → Type
  state : ∀ a tr, Witness a tr → Prop
  extractRoot : ∀ a, Witness a [] → Option (P.Wit a)
  /-- The reversed prefix is shared across extraction steps. The two
  witness indices are still the chronological post- and pre-histories. -/
  extractRev : ∀ a (rev : List (M × C)) m c,
    Witness a ((m,c)::rev).reverse → Witness a rev.reverse
  extractLeaf : ∀ a tr b, r.run a tr = some b → Q.Wit b → Witness a tr
  emptyTranscript : ∀ a w, state a [] w → ∃ u, extractRoot a w = some u ∧ p.valid a u
  fullTranscript : ∀ a tr b (run : r.run a tr = some b) w,
    tr.length = r.N → q.valid b w → state a tr (extractLeaf a tr b run w)
  badCard : Nat → Nat
  flip_bound_rev : ∀ a rev m, rev.reverse.length < r.N → ∀ L : List C, ListNodup L →
    (∀ c ∈ L, ¬¬ ∃ w, ¬ state a rev.reverse (extractRev a rev m c w) ∧
                       state a ((m,c)::rev).reverse w) →
    L.length ≤ badCard rev.reverse.length

namespace RbrKnowledgeGhost

variable {C M : Type} [DecidableEq C] {P Q : PresObj}
    {p : Realizes P} {q : Realizes Q} {r : Recv C M P.Stmt Q.Stmt}
    (g : RbrKnowledgeGhost p q r)

/-- Each step uses the tail of the previous list as its prefix. The
chronological witness indices are erased. No prefix is rebuilt at runtime. -/
@[expose] def descend (a : P.Stmt) :
    (xs : List (M × C)) → g.Witness a xs.reverse → Option (P.Wit a)
  | [], w => g.extractRoot a w
  | (m,c)::xs, w => descend a xs (g.extractRev a xs m c w)

/-- Recover the public chronological interface by a single index transport. -/
@[expose] def walkRev (a : P.Stmt) (xs pref : List (M × C)) (eq : xs.reverse = pref) :
    g.Witness a pref → Option (P.Wit a) :=
  eq ▸ g.descend a xs

/-- Pull any intermediate witness all the way to the input. -/
@[expose] def toRoot (a : P.Stmt) (tr : List (M × C)) :=
  g.walkRev a tr.reverse tr (List.reverse_reverse tr)

/-- At the empty prefix the backwards walk invokes the actual root decoder.
The result need not be the intermediate witness or even have its type. -/
theorem toRoot_nil (a : P.Stmt) (w : g.Witness a []) :
    g.toRoot a [] w = g.extractRoot a w := rfl

theorem toRoot_reverse (a : P.Stmt) (xs : List (M × C)) (w : g.Witness a xs.reverse) :
    g.toRoot a xs.reverse w = g.descend a xs w := by
  simp only [toRoot, List.reverse_reverse]
  rfl

/-- Reindex the step once at a chronological API boundary. The reverse
walk does not call this transport. -/
@[expose] def stepOn (a : P.Stmt) (rev : List (M × C)) (m : M) (c : C)
    (pre post : List (M × C)) (p₀ : rev.reverse = pre)
    (p₁ : ((m,c)::rev).reverse = post) : g.Witness a post → g.Witness a pre := by
  subst pre
  subst post
  exact g.extractRev a rev m c

@[expose] def extractStep (a : P.Stmt) (pref : List (M × C)) (m : M) (c : C) :
    g.Witness a (pref ++ [(m,c)]) → g.Witness a pref :=
  g.stepOn a pref.reverse m c pref _ (List.reverse_reverse pref)
    (List.reverse_cons.trans (congrArg (· ++ [(m,c)]) (List.reverse_reverse pref)))

private theorem toRoot_transport (a : P.Stmt) (rev : List (M × C)) (m : M) (c : C)
    (pre post : List (M × C)) (p₀ : rev.reverse = pre) (p₁ : ((m,c)::rev).reverse = post)
    (w : g.Witness a post) :
    g.toRoot a post w = g.toRoot a pre (g.stepOn a rev m c pre post p₀ p₁ w) := by
  subst pre
  subst post
  rw [toRoot_reverse, toRoot_reverse, descend]
  rfl

theorem toRoot_step (a : P.Stmt) (pref : List (M × C)) (m : M) (c : C)
    (w : g.Witness a (pref ++ [(m,c)])) :
    g.toRoot a (pref ++ [(m,c)]) w = g.toRoot a pref (g.extractStep a pref m c w) :=
  g.toRoot_transport a pref.reverse m c pref _ (List.reverse_reverse pref)
    (List.reverse_cons.trans (congrArg (· ++ [(m,c)]) (List.reverse_reverse pref))) w

/-- Existential failure at a public chronological prefix. -/
theorem flip_bound (a : P.Stmt) (pref : List (M × C)) (m : M) (lt : pref.length < r.N)
    (L : List C) (nd : ListNodup L)
    (bad : ∀ c ∈ L, ¬¬ ∃ w, ¬ g.state a pref (g.extractStep a pref m c w) ∧
                       g.state a (pref ++ [(m,c)]) w) :
    L.length ≤ g.badCard pref.length := by
  have h (rev : List (M × C)) (eq : rev.reverse = pref) (post : C → List (M × C))
      (e : ∀ c, ((m,c)::rev).reverse = post c)
      (w : ∀ c ∈ L, ¬¬ ∃ u, ¬ g.state a pref (g.stepOn a rev m c pref (post c) eq (e c) u) ∧
        g.state a (post c) u) : L.length ≤ g.badCard pref.length := by
    subst pref
    apply g.flip_bound_rev a rev m lt L nd
    intro c hc
    have transport (ys : List (M × C)) (ey : ((m,c)::rev).reverse = ys) :
        (¬¬ ∃ u, ¬ g.state a rev.reverse (g.stepOn a rev m c _ ys rfl ey u) ∧ g.state a ys u) →
        ¬¬ ∃ u, ¬ g.state a rev.reverse (g.extractRev a rev m c u) ∧
          g.state a ((m,c)::rev).reverse u := by subst ys; exact id
    exact transport (post c) (e c) (w c hc)
  exact h pref.reverse (List.reverse_reverse pref) (fun c => pref ++ [(m,c)])
    (fun c => List.reverse_cons.trans (congrArg (· ++ [(m,c)]) (List.reverse_reverse pref))) bad

/-- Executable extractor fixed before choosing a strategy. All information
about the terminal witness enters through the specified output relation. -/
@[expose] def extract (a : P.Stmt) (tr : List (M × C)) (b : Q.Stmt)
    (run : r.run a tr = some b) (w : Q.Wit b) : Option (P.Wit a) :=
  g.toRoot a tr (g.extractLeaf a tr b run w)

/-- This event charges the existence of a failing assignment. It need
not itself be decidable to bound every observable subevent. -/
@[expose] def failure (a : P.Stmt) (tr : List (M × C)) : Prop :=
  ∃ b, ∃ run : r.run a tr = some b, ∃ w, q.valid b w ∧
    ¬ ∃ u, g.extract a tr b run w = some u ∧ p.valid a u

private def fault (a : P.Stmt) (tr : List (M × C)) : Prop :=
  ∃ w, g.state a tr w ∧ ¬ ∃ u, g.toRoot a tr w = some u ∧ p.valid a u

private theorem fault_step (a : P.Stmt) (pref : List (M × C)) (m : M) (c : C)
    (clean : ¬ g.fault a pref) (bad : g.fault a (pref ++ [(m,c)])) :
    ∃ w, ¬ g.state a pref (g.extractStep a pref m c w) ∧
      g.state a (pref ++ [(m,c)]) w := by
  obtain ⟨w,post,fail⟩ := bad
  refine ⟨w, fun pre => clean ⟨_, pre, ?_⟩,post⟩
  rw [toRoot_step] at fail
  exact fail

/-- Every Boolean event covered by failed extraction has at most the
sum of the branch charges, even on an input with a valid witness. -/
theorem adaptive_knowledge_count (a : P.Stmt) (send : List (M × C) → M)
    (coins : List C) (nd : ListNodup coins) (bad : List (M × C) → Bool)
    (covered : ∀ tr, tr.length = r.N → bad tr = true → g.failure a tr) :
    ((coinDraws coins r.N).filter (fun cs => bad (play send cs))).length * coins.length ≤
      sumBadCard g.badCard r.N * (coinDraws coins r.N).length := by
  have count := adaptive_tape_bound r.N g.badCard (g.fault a) send coins bad
    (fun tr len ok => by
      obtain ⟨b,run,w,valid,fail⟩ := covered tr len ok
      exact ⟨_,g.fullTranscript a tr b run w len valid, fail⟩)
    (fun pref lt clean test revive =>
      g.flip_bound a pref (send pref) lt (coins.filter test) (nd.filter test)
        (fun c hc h => revive c (List.mem_filter.mp hc).2
          (fun fail => h (g.fault_step a pref (send pref) c clean fail))))
    r.N [] (Nat.zero_add _) (by
      rintro ⟨w,hw,h⟩
      rw [toRoot_nil] at h
      exact h (g.emptyTranscript a w hw))
  simp only [List.length_nil, Nat.zero_add] at count
  exact count

open Aurora.Proof.Soundcalc (ExactRat)

theorem adaptive_knowledge_probability (a : P.Stmt) (send : List (M × C) → M)
    (coins : List C) (nd : ListNodup coins) (pos : 0 < coins.length)
    (bad : List (M × C) → Bool)
    (covered : ∀ tr, tr.length = r.N → bad tr = true → g.failure a tr) :
    ((samplePlay send coins pos r.N).probOf bad).le
      ⟨sumBadCard g.badCard r.N, coins.length, pos⟩ := by
  unfold Aurora.Prob.FinProb.QProb.le ExactRat.le
  rw [samplePlay_count]
  exact g.adaptive_knowledge_count a send coins nd bad covered

/-- Count only the clean part of an event against the algebraic budget.
No independence between authentication loss and this event is assumed. -/
private theorem charge_loss {X : Type} (d : SampleDist X) (bad loss : X → Bool)
    (ε δ : ExactRat) (clean : (d.probOf (fun x => bad x && !loss x)).le ε)
    (charge : (d.probOf loss).le δ) : (d.probOf bad).le (ε.add δ) := by
  have splitCount (xs : List (Fin d.card)) :
      (xs.filter (fun i => bad (d.sample i))).length ≤
        (xs.filter (fun i => bad (d.sample i) && !loss (d.sample i))).length +
        (xs.filter (fun i => loss (d.sample i))).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      cases h : loss (d.sample i) <;> cases hb : bad (d.sample i) <;>
        simp only [List.filter_cons, h, hb, Bool.not_false, Bool.not_true, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_add]
      · exact ih
      · exact Nat.succ_le_succ ih
      · exact Nat.le.step ih
      · exact Nat.succ_le_succ ih
  refine ExactRat.le_trans ?_ (Aurora.Prob.FinProb.QProb.add_le_add clean charge)
  unfold ExactRat.le Aurora.Prob.FinProb.QProb.add ExactRat.add
  dsimp only [SampleDist.probOf]
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (splitCount _)

/-- Transfer an independently bounded terminal authentication loss to the
full adaptive experiment. Both the verifier and the candidate extractor
see the completed transcript. On clean accepting draws, the terminal
response must yield a valid witness at the *actual* receiver output, and
pulling it back must reproduce the candidate extractor's return value.
This handles extractors that may fail with `none` or return an invalid input. -/
theorem authenticated_knowledge (a : P.Stmt) (send : List (M × C) → M)
    (coins : List C) (nd : ListNodup coins) (pos : 0 < coins.length)
    (check loss : List (M × C) → Bool) (candidate : List (M × C) → Option (P.Wit a))
    (valid : P.Wit a → Bool) (agrees : ∀ w, valid w = true ↔ p.valid a w)
    (terminal : ∀ tr, tr.length = r.N → check tr = true → loss tr = false →
      ∃ b, ∃ run : r.run a tr = some b, ∃ w, q.valid b w ∧ g.extract a tr b run w = candidate tr)
    (δ : ExactRat) (charge : ((samplePlay send coins pos r.N).probOf loss).le δ) :
    ((samplePlay send coins pos r.N).probOf (fun tr =>
      check tr && !((candidate tr).map valid).getD false)).le
        ((ExactRat.mkPos (sumBadCard g.badCard r.N) coins.length pos).add δ) := by
  refine charge_loss _ _ _ _ δ (g.adaptive_knowledge_probability a send coins nd pos _ ?_) charge
  intro tr len bad
  obtain ⟨fail,clean⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨ok,wrong⟩ := Bool.and_eq_true_iff.mp fail
  rw [Bool.not_eq_true'] at clean
  obtain ⟨b,run,w,hw,eq⟩ := terminal tr len ok clean
  refine ⟨b,run,w,hw,?_⟩
  rintro ⟨u,hu,good⟩
  rw [← eq, hu, Option.map_some, Option.getD_some, (agrees u).mpr good] at wrong
  contradiction

/-! ### A satisfiable input with both kinds of failure

The receiver records the sender's second message if the two draws
coincide. Otherwise it returns the input. Every input has a witness,
but this particular backward map can still extract the wrong one. -/

namespace Example

abbrev Draw := Fin 4
abbrev Trace := List (Draw × Draw)

abbrev identityClaim : PresObj where
  Stmt := Draw
  Meaning a := ∃ w : Draw, w = a
  Wit _ := Draw

@[expose] def identityRelation : Realizes identityClaim where
  valid a w := w = a
  exactMeaning _ := Iff.rfl

@[expose] def echo : Recv Draw Draw Draw Draw where
  N := 2
  run a tr :=
    match tr with
    | [(_,c),(m,d)] => if c = d then some m else some a
    | _ => none

@[expose] def charge : Nat → Nat
  | 1 => 1
  | _ => 0

@[expose] def certificate : RbrKnowledgeGhost identityRelation identityRelation echo where
  Witness _ _ := Draw
  state a pref w := (echo.run a pref).getD a = w
  extractRoot _ w := some w
  extractRev _ _ _ _ w := w
  extractLeaf _ _ _ _ w := w
  emptyTranscript a w eq := ⟨w,rfl,Eq.symm eq⟩
  fullTranscript a tr b run w _ valid := by
    rw [run]
    exact Eq.symm valid
  badCard := charge
  flip_bound_rev := by
    intro a pref m lt coins nd flip
    rw [List.length_reverse] at lt ⊢
    cases pref with
    | nil =>
      cases coins with
      | nil => exact Nat.zero_le _
      | cons c cs =>
        apply False.elim
        apply flip c (.head _)
        rintro ⟨w,pre,post⟩
        exact pre post
    | cons mc rest =>
      cases rest with
      | cons x xs => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ lt)))
      | nil =>
        have only : ∀ c ∈ coins, c = mc.2 := by
          intro c hc
          apply Decidable.byContradiction
          intro hne
          apply flip c hc
          rintro ⟨w,pre,post⟩
          have same : echo.run a ([mc] ++ [(m,c)]) = some a := by
            simp only [echo, List.cons_append, List.nil_append, Ne.symm hne, ↓reduceIte]
          change (echo.run a ([mc] ++ [(m,c)])).getD a = w at post
          rw [same] at post
          exact pre post
        cases coins with
        | nil => exact Nat.zero_le _
        | cons c cs =>
          cases cs with
          | nil => exact Nat.le_refl _
          | cons d ds =>
            have eq := (only c (.head _)).trans (only d (.tail _ (.head _))).symm
            exact False.elim (nd.1 (eq.symm ▸ List.Mem.head _))

/-- Depend on the previous coin, never on the second one. -/
@[expose] def send : Trace → Draw
  | [] => 0
  | (_,c) :: _ => if c = 0 then 1 else 2

@[expose] def loss : Trace → Bool
  | [(_,c),(_,d)] => decide (c = 0 ∧ d = 1)
  | _ => false

@[expose] def answer (tr : Trace) : Option Draw :=
  if loss tr then none else echo.run 0 tr

@[expose] def alphabet : List Draw := [0,1,2,3]

private theorem distinct : ListNodup alphabet := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil] <;> decide

/-- The adaptive strategy has four wrong answers and one missed answer.
The exact event count attains the sum of the two positive charges. -/
theorem adaptive_witness :
    let d := samplePlay send alphabet (by decide) echo.N
    let check := fun tr => (echo.run 0 tr).isSome
    let wrong := fun tr => check tr && !((answer tr).map (fun x => decide (x = 0))).getD false
    identityRelation.valid (0 : Draw) (0 : Draw) ∧
    (d.probOf loss).num = 1 ∧ (d.probOf wrong).num = 5 ∧ d.card = 16 ∧
    (d.probOf wrong).le ((ExactRat.mkPos 1 4).add (ExactRat.mkPos 1 16)) := by
  intro d check wrong
  refine ⟨rfl,by decide,by decide,by decide,?_⟩
  refine certificate.authenticated_knowledge (0 : Draw) send alphabet distinct (by decide)
    (fun tr => (echo.run 0 tr).isSome) loss answer (fun x => decide (x = 0))
    (fun _ => iff_of_eq decide_eq_true_eq) ?_
    (ExactRat.mkPos 1 16) (by decide)
  intro tr len ok clean
  rcases tr with _ | ⟨x,_ | ⟨y,_ | ⟨z,t⟩⟩⟩
  · cases len
  · cases len
  · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
    refine ⟨b,hb,b,rfl,?_⟩
    rw [answer, clean, ite_eq_right Bool.false_ne_true, hb]
    rcases x with ⟨m,c⟩
    rcases y with ⟨n,e⟩
    rfl
  · cases len

/-- A pure extraction failure, before charging the separately counted missing
answer. The returned wire is different from the prescribed input. -/
@[expose] def unequal (tr : Trace) : Bool :=
  match echo.run 0 tr with
  | none => false
  | some b => decide (b ≠ 0)

private theorem unequal_failure (tr : Trace) (len : tr.length = echo.N) (ok : unequal tr = true) :
    certificate.failure (0 : Draw) tr := by
  rcases tr with _ | ⟨x,_ | ⟨y,_ | ⟨z,t⟩⟩⟩
  · cases len
  · cases len
  · obtain ⟨m,c⟩ := x
    obtain ⟨n,d⟩ := y
    unfold unequal at ok
    cases h : echo.run 0 [(m,c),(n,d)] with
    | none => rw [h] at ok; contradiction
    | some b =>
      rw [h] at ok
      refine ⟨b,h,b,rfl,?_⟩
      rintro ⟨u,eq,valid⟩
      change some b = some u at eq
      exact (of_decide_eq_true ok) ((Option.some.inj eq).trans valid)
  · cases len

/-- Once the first answer is zero, the single coin zero makes the
second message change the accepted output. -/
theorem zero_coin_loss :
    [(0 : Draw)].length ≤ certificate.badCard ([(0,0)] : Trace).length := by
  refine certificate.flip_bound (0 : Draw) [(0,0)] 1 (by decide) [0]
    ((show ListNodup ([(0 : Draw)]) from ⟨List.not_mem_nil, trivial⟩)) ?_
  intro c h missing
  obtain rfl := List.mem_singleton.mp h
  exact missing ⟨(1 : Draw),fun h => (show (0 : Draw) ≠ 1 by decide) h,rfl⟩

/-- The four bad draws attain the bound, both in integer counts and as
a probability, although the input has a valid witness. -/
theorem unequal_mass :
    ((coinDraws alphabet echo.N).filter (fun cs => unequal (play send cs))).length * alphabet.length ≤
      (sumBadCard certificate.badCard echo.N) * (coinDraws alphabet echo.N).length ∧
    ((samplePlay send alphabet (by decide) echo.N).probOf unequal).eq (ExactRat.mkPos 1 4) ∧
    ((samplePlay send alphabet (by decide) echo.N).probOf unequal).le (ExactRat.mkPos 1 4) :=
  ⟨certificate.adaptive_knowledge_count (0 : Draw) send alphabet distinct unequal unequal_failure,
    rfl, certificate.adaptive_knowledge_probability (0 : Draw) send alphabet distinct
      (by decide) unequal unequal_failure⟩

/-- A successful receiver result whose unique output witness maps to
a wrong witness on a satisfiable input. -/
theorem failure_witness :
    certificate.failure (0 : Draw) [(0,0),(1,0)] :=
  unequal_failure _ rfl rfl

private theorem fault_witness :
    certificate.fault (0 : Draw) [(0,0),(1,0)] := by
  refine ⟨(1 : Draw),rfl,?_⟩
  rintro ⟨u,he,hu⟩
  change some (1 : Draw) = some u at he
  exact (show (1 : Draw) ≠ 0 by decide) ((Option.some.inj he).trans hu)

end Example

end RbrKnowledgeGhost

end Aurora.Proof.PresSquares

end
