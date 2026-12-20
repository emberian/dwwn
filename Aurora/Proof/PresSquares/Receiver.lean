module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares.Adaptive

set_option autoImplicit false

public section

namespace Aurora.Proof.PresSquares

/-- Typed presentation object in `ℙres` (`Stmt` in `L`, `Meaning` in `G`, `Wit` for extraction). -/
structure PresObj where
  Stmt    : Type
  Meaning : Stmt → Prop
  Wit     : Stmt → Type

/-- Vertical deterministic statement & witness translation `P →_v Q` in `ℙres`. -/
structure VerticalArrow (P Q : PresObj) where
  mapStmt : P.Stmt → Q.Stmt
  pullWit : ∀ s : P.Stmt, Q.Wit (mapStmt s) → P.Wit s
  sound   : ∀ s : P.Stmt, Q.Meaning (mapStmt s) → P.Meaning s

/-- **No Vertical Weak Terminal Object (`no_vertical_weak_terminal`, cf. `breadstuffs` `no_weakTerminal`):**
No single presentation `T` with an inhabited true statement can simultaneously receive a sound
vertical arrow from a presentation possessing a false statement via a constant collapse — proving
that the post-opening Fiat–Shamir target must be a **horizontally** trivial claim `ℐ_⊤` rather
than a vertical terminal object of `ℙres`. -/
theorem no_vertical_weak_terminal :
    ¬ ∃ (T : PresObj), (∀ t : T.Stmt, T.Meaning t) ∧
        ∀ (P : PresObj), Nonempty (VerticalArrow P T) := by
  rintro ⟨T, hAllTrue, hUniv⟩
  let PFalse : PresObj := { Stmt := Unit, Meaning := fun _ => False, Wit := fun _ => Empty }
  obtain ⟨f⟩ := hUniv PFalse
  exact f.sound () (hAllTrue (f.mapStmt ()))

/-- Horizontally trivial post-opening presentation `ℐ_⊤` (`Meaning := True`). -/
@[expose] def trivialTargetPres : PresObj where
  Stmt    := Unit
  Meaning := fun _ => True
  Wit     := fun _ => Unit

/-- Computable multi-round public-coin receiver (`L` / `M0`, zero ghost fields, zero `Strat` coupling). -/
structure Recv (Coin Msg A B : Type) where
  N   : Nat
  run : A → List (Msg × Coin) → Option B

/-- Sequential composition of two computable receivers (`N₁ + N₂` rounds). -/
@[expose] def Recv.comp {Coin Msg A B C : Type}
    (r₁ : Recv Coin Msg A B) (r₂ : Recv Coin Msg B C) : Recv Coin Msg A C where
  N := r₁.N + r₂.N
  run a tr :=
    match r₁.run a (tr.take r₁.N) with
    | none => none
    | some b => r₂.run b (tr.drop r₁.N)

/-- Re-index a receiver along vertical statement maps `f : A' → A` (input) and `g : B → B'` (output). -/
@[expose] def Recv.reindex {Coin Msg A A' B B' : Type}
    (f : A' → A) (g : B → B') (r : Recv Coin Msg A B) : Recv Coin Msg A' B' where
  N := r.N
  run a' tr := (r.run (f a') tr).map g

/-- Constructive duplicate-free list predicate (`0` Mathlib). -/
@[expose] def ListNodup {α : Type} [DecidableEq α] : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

/-- Prefix-causal round-by-round soundness & knowledge-extraction ghost witness (`G` mode):
- `Live` depends **only** on the public transcript prefix `List (Msg × Coin)` (causal by construction!);
- `pullWit` extracts a source witness `P.Wit a` from any accepted target witness `Q.Wit b`. -/
structure RbrGhost {Coin Msg : Type} [DecidableEq Coin]
    (P Q : PresObj) (r : Recv Coin Msg P.Stmt Q.Stmt) where
  Live        : P.Stmt → List (Msg × Coin) → Prop
  badCard     : Nat → Nat
  doomed_init : ∀ a : P.Stmt, ¬ P.Meaning a → ¬ Live a []
  accept_live : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  tr.length = r.N → r.run a tr = some b → Q.Meaning b → Live a tr
  flip_bound  : ∀ (a : P.Stmt) (pref : List (Msg × Coin)) (m : Msg),
                  pref.length < r.N →
                  ¬ Live a pref →
                  ∀ (L : List Coin), ListNodup L →
                    (∀ c ∈ L, ¬¬ Live a (pref ++ [(m, c)])) →
                    L.length ≤ badCard pref.length
  pullWit     : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  r.run a tr = some b → Q.Wit b → P.Wit a

/-- A realization ties the claim's meaning to validity of a *particular* witness. -/
structure Realizes (P : PresObj) where
  valid : (x : P.Stmt) → P.Wit x → Prop
  exactMeaning : ∀ x, P.Meaning x ↔ ∃ w, valid x w

/-- Pulling back a valid output succeeds and yields a valid input. -/
@[expose] def Pulls {P Q : PresObj} (p : Realizes P) (q : Realizes Q)
    (x : P.Stmt) (y : Q.Stmt) (f : Q.Wit y → Option (P.Wit x)) : Prop :=
  ∀ w, q.valid y w → ∃ u, f w = some u ∧ p.valid x u

theorem pulls_comp {P Q R : PresObj} {p : Realizes P} {q : Realizes Q}
    {r : Realizes R} {x : P.Stmt} {y : Q.Stmt} {z : R.Stmt}
    {f : Q.Wit y → Option (P.Wit x)} {g : R.Wit z → Option (Q.Wit y)}
    (h₁ : Pulls p q x y f) (h₂ : Pulls q r y z g) :
    Pulls p r x z (fun w => (g w).bind f) := by
  intro w hw
  obtain ⟨v, hg, hv⟩ := h₂ w hw
  obtain ⟨u, hf, hu⟩ := h₁ v hv
  exact ⟨u, by dsimp only; rw [hg]; exact hf, hu⟩

/-- On a clean transcript the extractor must work for *every* valid target witness.
The public charge covers existence of a single failing witness, including failure
to return a value. Decidability is required only of the returned witness's validity. -/
theorem pulls_off_bad {P Q : PresObj} (p : Realizes P) (q : Realizes Q)
    (x : P.Stmt) (y : Q.Stmt) (f : Q.Wit y → Option (P.Wit x))
    [DecidablePred (p.valid x)] (bad : Bool)
    (cover : (∃ w, q.valid y w ∧ ¬ ∃ u, f w = some u ∧ p.valid x u) → bad = true)
    (clean : bad = false) : Pulls p q x y f := by
  intro w hw
  have ok : ¬¬ ∃ u, f w = some u ∧ p.valid x u :=
    fun fail => Bool.false_ne_true (clean.symm.trans (cover ⟨w, hw, fail⟩))
  cases h : f w with
  | none =>
    exact False.elim (ok (fun ⟨_, he, _⟩ => by cases (h.symm.trans he)))
  | some u =>
    refine ⟨u, rfl, ?_⟩
    exact Decidable.byContradiction fun hn => ok fun ⟨v, he, hv⟩ =>
      hn ((Option.some.inj (he.symm.trans h)) ▸ hv)

/-- Witness preservation implies semantic soundness on the same transcript. -/
theorem Pulls.meaning {P Q : PresObj} {p : Realizes P} {q : Realizes Q}
    {x : P.Stmt} {y : Q.Stmt} {f : Q.Wit y → Option (P.Wit x)}
    (h : Pulls p q x y f) (hy : Q.Meaning y) : P.Meaning x := by
  obtain ⟨w, hw⟩ := (q.exactMeaning y).mp hy
  obtain ⟨u, _, hu⟩ := h w hw
  exact (p.exactMeaning x).mpr ⟨u, hu⟩

/-- Both local pullbacks use the exact split and intermediate statement returned by
the composed receiver. A caller can discharge the two local obligations off its
two bad events with `pulls_off_bad`. -/
theorem Recv.comp_pulls {C M : Type} {P Q R : PresObj}
    (r₁ : Recv C M P.Stmt Q.Stmt) (r₂ : Recv C M Q.Stmt R.Stmt)
    (p : Realizes P) (q : Realizes Q) (r : Realizes R)
    (x : P.Stmt) (tr : List (M × C)) (z : R.Stmt)
    (f : List (M × C) → (y : Q.Stmt) → Q.Wit y → Option (P.Wit x))
    (g : (y : Q.Stmt) → List (M × C) → R.Wit z → Option (Q.Wit y))
    (ok : (r₁.comp r₂).run x tr = some z)
    (first : ∀ y, r₁.run x (tr.take r₁.N) = some y → Pulls p q x y (f (tr.take r₁.N) y))
    (second : ∀ y, r₁.run x (tr.take r₁.N) = some y →
      r₂.run y (tr.drop r₁.N) = some z → Pulls q r y z (g y (tr.drop r₁.N))) :
    ∃ y, r₁.run x (tr.take r₁.N) = some y ∧ r₂.run y (tr.drop r₁.N) = some z ∧
      Pulls p r x z (fun w => (g y (tr.drop r₁.N) w).bind (f (tr.take r₁.N) y)) := by
  unfold Recv.comp at ok
  dsimp only at ok
  cases mid : r₁.run x (tr.take r₁.N) with
  | none => rw [mid] at ok; cases ok
  | some y =>
    rw [mid] at ok
    exact ⟨y, rfl, ok, pulls_comp (first y mid) (second y mid ok)⟩

/-- Honest forward validity uses the same split as the backward extractor.
The second sender need only handle intermediate statements reached in the
first execution. Both successful pieces certify their actual transcript length. -/
theorem Recv.comp_honest {C M : Type} {P Q R : PresObj}
    (r₁ : Recv C M P.Stmt Q.Stmt) (r₂ : Recv C M Q.Stmt R.Stmt)
    (p : Realizes P) (q : Realizes Q) (r : Realizes R)
    (x : P.Stmt) (l t : List (M × C))
    (first : ∀ w, p.valid x w → l.length = r₁.N ∧
      ∃ y v, r₁.run x l = some y ∧ q.valid y v)
    (second : ∀ y, r₁.run x l = some y → ∀ v, q.valid y v → t.length = r₂.N ∧
      ∃ z u, r₂.run y t = some z ∧ r.valid z u) :
    ∀ w, p.valid x w → (l ++ t).length = (r₁.comp r₂).N ∧
      ∃ z u, (r₁.comp r₂).run x (l ++ t) = some z ∧ r.valid z u := by
  intro w hw
  obtain ⟨hl, y, v, hy, hv⟩ := first w hw
  obtain ⟨ht, z, u, hz, hu⟩ := second y hy v hv
  refine ⟨by rw [List.length_append, hl, ht]; rfl, z, u, ?_, hu⟩
  unfold Recv.comp
  dsimp only
  rw [List.take_left' hl, List.drop_left' hl, hy]
  exact hz

theorem ListNodup.filter {C : Type} [DecidableEq C] {xs : List C} (nd : ListNodup xs)
    (test : C → Bool) : ListNodup (xs.filter test) := by
  induction xs with
  | nil => exact nd
  | cons x xs ih =>
    cases h : test x with
    | false =>
      rw [List.filter_cons_of_neg ((Bool.not_eq_true _).mpr h)]
      exact ih nd.2
    | true =>
      rw [List.filter_cons_of_pos h]
      exact ⟨fun hm => nd.1 (List.mem_filter.mp hm).1, ih nd.2⟩

/-- Exact count for any adaptive sender, using the real receiver at the leaves.
A positive alphabet gives a well-defined uniform distribution. The counting
inequality itself also holds for an empty alphabet. -/
theorem adaptive_recv_bound {C M : Type} [DecidableEq C] {P Q : PresObj}
    {r : Recv C M P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (a : P.Stmt) (ha : ¬ P.Meaning a) (send : List (M × C) → M)
    (coins : List C) (nd : ListNodup coins) (_pos : 0 < coins.length)
    (accept : List (M × C) → Bool)
    (ok : ∀ tr, accept tr = true ↔ ∃ b, r.run a tr = some b ∧ Q.Meaning b) :
    let tapes := List.ofFn (fun _ : Fin r.N => coins)
    let draws := tapes.foldr (fun S (D : List (List C)) => S.flatMap fun c => D.map (c :: ·)) [[]]
    (draws.filter (fun cs => accept (play send cs))).length * coins.length ≤
      Aurora.Proof.BridgeCut.sumBadCard g.badCard r.N * draws.length := by
  have leaves : ∀ tr, tr.length = r.N → accept tr = true → g.Live a tr := by
    intro tr len accepted
    obtain ⟨b, hrun, hb⟩ := (ok tr).mp accepted
    exact g.accept_live a tr b len hrun hb
  have h := adaptive_tape_bound r.N g.badCard (g.Live a) send coins accept leaves
    (fun p lt dead test revive =>
      g.flip_bound a p (send p) lt dead (coins.filter test) (nd.filter test)
        (fun c hc => revive c (List.mem_filter.mp hc).2))
    r.N [] (Nat.zero_add _) (g.doomed_init a ha)
  simp only [List.length_nil, Nat.zero_add] at h
  exact h

/-- Closed concrete witness establishing `ListNodup` on `[0, 1]`. -/
theorem listNodup_witness : ListNodup ([0, 1] : List Nat) :=
  ⟨by decide, ⟨by decide, trivial⟩⟩

/-- Presentation object for checking `s == 0` on `Nat` statements. -/
abbrev zeroCheckPresObj : PresObj where
  Stmt    := Nat
  Meaning := fun s => (s == 0) = true
  Wit     := fun _ => Unit

/-- Closed concrete witness establishing `PresObj.Meaning` on `zeroCheckPresObj`. -/
theorem presObj_meaning_witness : zeroCheckPresObj.Meaning (0 : Nat) :=
  rfl

/-- Genuine 1-round (`N := 1`) challenge receiver over `Fin 4`: accepts iff `s == 0` or the
single round challenge coin hits `0 : Fin 4` (`badCard 0 = 1` out of `4`). -/
@[expose] def oneRoundMod4Recv : Recv (Fin 4) Unit Nat Nat where
  N := 1
  run s tr :=
    match tr with
    | [] => none
    | mc :: rest =>
      match rest with
      | [] => if (s == 0) || (mc.2.val == 0) then some 0 else none
      | _ :: _ => none

/-- Genuine 1-round `RbrGhost` over `oneRoundMod4Recv`: `Live` holds on true statements `s == 0`
or transcripts hitting the lucky coin `0 : Fin 4`, proving `flip_bound` non-vacuously via
uniqueness of `0 : Fin 4` (`badCard 0 = 1`). -/
@[expose] def oneRoundMod4RbrGhost : RbrGhost (Coin := Fin 4) (Msg := Unit)
    zeroCheckPresObj zeroCheckPresObj oneRoundMod4Recv where
  Live s pref := (s == 0) = true ∨ ∃ m c, pref = [(m, c)] ∧ c.val = 0
  badCard _ := 1
  doomed_init s hNot hLive := by
    cases hLive with
    | inl hTrue => exact hNot hTrue
    | inr hEx =>
      rcases hEx with ⟨_, _, hNil, _⟩
      cases hNil
  accept_live s tr b hLen hRun _ := by
    cases tr with
    | nil => cases hLen
    | cons mc rest =>
      cases rest with
      | cons _ _ => cases hLen
      | nil =>
        rcases mc with ⟨m, c⟩
        unfold oneRoundMod4Recv at hRun
        dsimp only at hRun
        cases hCond : ((s == 0) || (c.val == 0)) with
        | false =>
          rw [hCond] at hRun
          cases hRun
        | true =>
          cases Bool.or_eq_true_iff.mp hCond with
          | inl hs => exact Or.inl hs
          | inr hc => exact Or.inr ⟨m, c, rfl, beq_iff_eq.mp hc⟩
  flip_bound s pref m hLt hDoom L hNodup hFlip := by
    cases pref with
    | cons _ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hLt))
    | nil =>
      have hNotZero : (s == 0) ≠ true := fun hs => hDoom (Or.inl hs)
      have hMustBeZero : ∀ c ∈ L, c = ⟨0, by decide⟩ := by
        intro c hc
        have hNN := hFlip c hc
        have hVal0 : c.val = 0 := by
          cases hEq : c.val with
          | zero => rfl
          | succ k =>
            exfalso
            apply hNN
            intro hLive
            cases hLive with
            | inl hs => exact hNotZero hs
            | inr hEx =>
              rcases hEx with ⟨_, c', hList, hC'0⟩
              injection hList with hHead _
              injection hHead with _ hCEq
              rw [← hCEq, hEq] at hC'0
              cases hC'0
        cases c with
        | mk v hv =>
          simp only at hVal0
          subst hVal0
          rfl
      cases L with
      | nil => exact Nat.zero_le 1
      | cons c₁ rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons c₂ tail =>
          have h1 : c₁ = ⟨0, by decide⟩ := hMustBeZero c₁ (.head _)
          have h2 : c₂ = ⟨0, by decide⟩ := hMustBeZero c₂ (.tail _ (.head _))
          have hDup : c₁ ∈ c₂ :: tail := by
            rw [h1, ← h2]
            exact .head _
          exact False.elim (hNodup.1 hDup)
  pullWit _ _ _ _ w := w

/-- A unit proof is valid only at the zero statement. -/
@[expose] def zeroCheckRealizes : Realizes zeroCheckPresObj where
  valid s _ := (s == 0) = true
  exactMeaning _ := ⟨fun hs => ⟨(), hs⟩, fun ⟨_, hs⟩ => hs⟩

/-- The identity extractor on the true branch of the actual receiver. -/
theorem zeroCheck_pulls_witness :
    Pulls zeroCheckRealizes zeroCheckRealizes 0 0 some ∧
    zeroCheckRealizes.valid 0 () ∧
    oneRoundMod4Recv.run 0 [((), 2)] = some 0 := by
  exact ⟨fun w hw => ⟨w, rfl, hw⟩, rfl, rfl⟩

/-- On the false input 1 exactly one of four transcripts accepts.
Exercise the adaptive bound with a nonempty bad event and a rejected branch. -/
theorem oneRoundMod4_adaptive_witness :
    let coins : List (Fin 4) := [0, 1, 2, 3]
    let accept := fun tr => decide (oneRoundMod4Recv.run 1 tr = some 0)
    let draws := coinDraws coins oneRoundMod4Recv.N
    let wins := (draws.filter (fun cs => accept (play (fun _ => ()) cs))).length
    wins * coins.length ≤
      Aurora.Proof.BridgeCut.sumBadCard oneRoundMod4RbrGhost.badCard oneRoundMod4Recv.N * draws.length
      ∧ wins = 1 ∧ draws.length = 4 := by
  let coins : List (Fin 4) := [0, 1, 2, 3]
  have nd : ListNodup coins :=
    by
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil] <;> decide
  refine ⟨adaptive_recv_bound oneRoundMod4RbrGhost 1 (by intro h; cases h)
    (fun _ => ()) coins nd (by decide) (fun tr => decide (oneRoundMod4Recv.run 1 tr = some 0)) ?_,
    rfl, rfl⟩
  intro tr
  constructor
  · intro h
    exact ⟨0, of_decide_eq_true h, rfl⟩
  · rintro ⟨b, hr, hb⟩
    exact decide_eq_true (hr.trans (congrArg some (Nat.eq_of_beq_eq_true hb)))

end Aurora.Proof.PresSquares

end
