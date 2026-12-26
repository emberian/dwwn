module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb
public import Aurora.Prob.OwlAgility.Genealogy

public section

namespace Aurora.Prob.OwlAgility

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Prob.FinProb

/-! ## Budgeted Free-Monad Oracle Computations (`OracleComp`), Handlers, Lazy-Caching RO Equivalence,
       & Reduction-Based Game-Hopping (`OracleEmulates`)

Replaces unbounded arbitrary-closure environments with an explicit polynomial-functor free monad
`OracleComp Σ α` (`[VCVio26]`, `0` Mathlib, `0` `Classical.choice` on `Type` definitions):
- Every adversary is an explicit syntax tree `OracleComp Σ α` whose interaction budget is a
  syntactic bound: `WithinTotalQueries` counts all queries, `WithinBudget` counts the two families
  of a sum interface separately, and `OracleComp.queryCount` computes the total;
- Randomized stateful handlers `OracleHandler Σ` interpret any `OracleComp Σ α` into an exact
  constructive `FinProb.SampleDist α`;
- Lazy on-the-fly random-oracle caching produces the **exact same `SampleDist α`**
  (`(SampleDist.tv ...).num = 0`) as pre-sampling a full uniform function table on `Fin domCard → Fin rngCard`;
- Budgeted emulation `OracleEmulates` composes transitively (`oracleEmulates_trans`, adding
  advantages `ε₁ + ε₂` and assumption cones `C₁ ++ C₂`), frames independent disjoint-state handlers
  with zero advantage loss (`oracleEmulates_bunched_frame`; by `oracleEmulates_frame_withinBudget`
  queries to the frame are not charged to the emulation budget), and revokes compromised
  assumption cones (`deprecateAssumption_revokes_oracleEmulates`);
- The seeded random-oracle PRF `x ↦ H(k, x)` is within `qRo / seedCard` of an independent random
  function for every adaptive adversary with at most `qRo` direct oracle queries and any number
  of queries to the keyed function (`roPrf_tv_le_of_withinBudget`; total-budget form
  `roPrf_emulates_idealRo_within_budget`; composed with the lazy-to-eager hop in
  `roPrf_emulates_eagerTable`). An over-budget brute-force tree distinguishes with strict TV > 0
  (`roPrf_overBudget_bruteForce_distinguishes`).

Every adversary in this file is a classical query tree: the bounds are classical random-oracle
bounds, and none of them is a statement about superposition queries.
-/

/-- Constructive free-monad computation over a polynomial-functor oracle signature `(I, O : I → Type)`.
Using explicit positions `i : I` and response fibers `O i` keeps `OracleComp I O α : Type` in
universe `0` with zero large-universe elimination! -/
inductive OracleComp (I : Type) (O : I → Type) (α : Type) : Type where
  | pure  : α → OracleComp I O α
  | query : (op : I) → (O op → OracleComp I O α) → OracleComp I O α

namespace OracleComp

/-- Monadic bind sequencing two `OracleComp I O` syntax trees. -/
@[expose] def bind {I : Type} {O : I → Type} {α β : Type} :
    OracleComp I O α → (α → OracleComp I O β) → OracleComp I O β
  | .pure a, k => k a
  | .query op cont, k => .query op (fun r => bind (cont r) k)

/-- Functorial map over an `OracleComp I O` syntax tree. -/
@[expose] def map {I : Type} {O : I → Type} {α β : Type}
    (f : α → β) (c : OracleComp I O α) : OracleComp I O β :=
  c.bind (fun a => .pure (f a))

/-- Perform a single oracle call `op : I` and immediately return its response `O op`. -/
@[expose] def call {I : Type} {O : I → Type} (op : I) : OracleComp I O (O op) :=
  .query op .pure

theorem bind_pure {I : Type} {O : I → Type} {α : Type} :
    (c : OracleComp I O α) → c.bind .pure = c
  | .pure _ => rfl
  | .query op cont => by
    simp only [bind]
    exact congrArg (OracleComp.query op) (funext fun r => bind_pure (cont r))

theorem pure_bind {I : Type} {O : I → Type} {α β : Type}
    (a : α) (k : α → OracleComp I O β) :
    (OracleComp.pure a : OracleComp I O α).bind k = k a := rfl

theorem bind_assoc {I : Type} {O : I → Type} {α β γ : Type}
    (c : OracleComp I O α) (f : α → OracleComp I O β) (g : β → OracleComp I O γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  induction c with
  | pure a => rfl
  | query op cont ih =>
    simp only [bind]
    exact congrArg (OracleComp.query op) (funext fun r => ih r)

end OracleComp

/-- Disjoint sum of two oracle response families `(I₁, O₁) ⊕ (I₂, O₂)`. -/
@[expose] def SumOut {I₁ I₂ : Type} (O₁ : I₁ → Type) (O₂ : I₂ → Type) : Sum I₁ I₂ → Type
  | .inl i₁ => O₁ i₁
  | .inr i₂ => O₂ i₂

/-- Syntactic total query-depth bound: every execution branch of `c` makes at most `q` oracle calls. -/
inductive WithinTotalQueries {I : Type} {O : I → Type} {α : Type} :
    Nat → OracleComp I O α → Prop where
  | pure (n : Nat) (a : α) : WithinTotalQueries n (.pure a)
  | query {n : Nat} (op : I) (cont : O op → OracleComp I O α)
      (hCont : ∀ r : O op, WithinTotalQueries n (cont r)) :
      WithinTotalQueries (n + 1) (.query op cont)

theorem withinTotalQueries_mono {I : Type} {O : I → Type} {α : Type}
    {m n : Nat} {c : OracleComp I O α}
    (h : WithinTotalQueries m c) (hle : m ≤ n) : WithinTotalQueries n c := by
  induction h generalizing n with
  | pure _ a => exact .pure n a
  | @query m' op cont _ ih =>
    cases n with
    | zero => omega
    | succ n' =>
      exact .query op cont (fun r => ih r (Nat.le_of_succ_le_succ hle))

/-- Per-family query budget `(qLeft, qRight)` on a sum interface `Sum I₁ I₂`:
every execution branch makes at most `qLeft` queries in `I₁` and at most `qRight` queries in `I₂`. -/
structure OracleBudget where
  qLeft  : Nat
  qRight : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Inductive syntactic budget witness on `OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α`. -/
inductive WithinBudget {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type} {α : Type} :
    OracleBudget → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α → Prop where
  | pure (B : OracleBudget) (a : α) : WithinBudget B (.pure a)
  | queryLeft {qL qR : Nat} (op : I₁)
      (cont : O₁ op → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α)
      (hCont : ∀ r : O₁ op, WithinBudget ⟨qL, qR⟩ (cont r)) :
      WithinBudget ⟨qL + 1, qR⟩ (.query (.inl op) cont)
  | queryRight {qL qR : Nat} (op : I₂)
      (cont : O₂ op → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α)
      (hCont : ∀ r : O₂ op, WithinBudget ⟨qL, qR⟩ (cont r)) :
      WithinBudget ⟨qL, qR + 1⟩ (.query (.inr op) cont)

theorem withinBudget_mono {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type} {α : Type}
    {B₁ B₂ : OracleBudget} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinBudget B₁ c) (hL : B₁.qLeft ≤ B₂.qLeft) (hR : B₁.qRight ≤ B₂.qRight) :
    WithinBudget B₂ c := by
  induction h generalizing B₂ with
  | pure _ a => exact .pure B₂ a
  | @queryLeft qL qR op cont _ ih =>
    rcases B₂ with ⟨bL, bR⟩
    dsimp only at hL hR
    cases bL with
    | zero => omega
    | succ bL' =>
      exact .queryLeft op cont (fun r => ih r (Nat.le_of_succ_le_succ hL) hR)
  | @queryRight qL qR op cont _ ih =>
    rcases B₂ with ⟨bL, bR⟩
    dsimp only at hL hR
    cases bR with
    | zero => omega
    | succ bR' =>
      exact .queryRight op cont (fun r => ih r hL (Nat.le_of_succ_le_succ hR))

/-- A per-family budget bounds the total: every branch makes at most `qLeft + qRight` queries. -/
theorem withinBudget_withinTotalQueries {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} {B : OracleBudget} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinBudget B c) : WithinTotalQueries (B.qLeft + B.qRight) c := by
  induction h with
  | pure B a => exact .pure _ a
  | @queryLeft qL qR op cont _ ih =>
    have hEq : qL + 1 + qR = qL + qR + 1 := by omega
    change WithinTotalQueries (qL + 1 + qR) _
    rw [hEq]
    exact WithinTotalQueries.query (O := SumOut O₁ O₂) (Sum.inl op) cont ih
  | @queryRight qL qR op cont _ ih =>
    change WithinTotalQueries (qL + qR + 1) _
    exact WithinTotalQueries.query (O := SumOut O₁ O₂) (Sum.inr op) cont ih

/-- A total budget is a per-family budget in which either family may use the whole total. -/
theorem withinTotalQueries_withinBudget {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} {q : Nat} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinTotalQueries q c) : WithinBudget ⟨q, q⟩ c := by
  induction h with
  | pure n a => exact .pure _ a
  | @query n op cont _ ih =>
    cases op with
    | inl op₁ =>
      exact .queryLeft op₁ cont
        (fun r => withinBudget_mono (ih r) (Nat.le_refl n) (Nat.le_succ n))
    | inr op₂ =>
      exact .queryRight op₂ cont
        (fun r => withinBudget_mono (ih r) (Nat.le_succ n) (Nat.le_refl n))

/-- Computable syntactic worst-case query count when every response fiber `O op` is enumerated by
a finite list `enumOut op`. -/
@[expose] def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMaxNat xs)

@[expose] def OracleComp.queryCount {I : Type} {O : I → Type} {α : Type}
    (enumOut : (op : I) → List (O op)) : OracleComp I O α → Nat
  | .pure _ => 0
  | .query op cont => 1 + listMaxNat ((enumOut op).map fun r => (cont r).queryCount enumOut)

private theorem le_listMaxNat_of_mem {x : Nat} : {l : List Nat} → x ∈ l → x ≤ listMaxNat l
  | [], h => by cases h
  | y :: ys, h => by
    simp only [listMaxNat]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMaxNat_of_mem htl) (Nat.le_max_right _ _)

theorem queryCount_withinTotalQueries {I : Type} {O : I → Type} {α : Type}
    (enumOut : (op : I) → List (O op))
    (hComplete : ∀ (op : I) (r : O op), r ∈ enumOut op) :
    (c : OracleComp I O α) → WithinTotalQueries (c.queryCount enumOut) c
  | .pure a => .pure 0 a
  | .query op cont => by
    have hEq : 1 + listMaxNat ((enumOut op).map fun r => (cont r).queryCount enumOut) =
        listMaxNat ((enumOut op).map fun r => (cont r).queryCount enumOut) + 1 :=
      Nat.add_comm 1 _
    simp only [OracleComp.queryCount, hEq]
    refine .query op cont fun r => ?_
    have hSub := queryCount_withinTotalQueries enumOut hComplete (cont r)
    refine withinTotalQueries_mono hSub ?_
    exact le_listMaxNat_of_mem (List.mem_map.mpr ⟨r, hComplete op r, rfl⟩)

/-! ### 1.1 Randomized Stateful `OracleHandler` & `SampleDist` Denotational Semantics -/

/-- Randomized stateful handler interpreting oracle signature `(I, O)` into `SampleDist`:
- `initDist` samples the initial private handler state (e.g., secret key, full RO table, or empty cache);
- `handle st op` samples `(st', out)` from a uniform finite coin space on each query. -/
structure OracleHandler (I : Type) (O : I → Type) where
  State    : Type
  initDist : SampleDist State
  handle   : State → (op : I) → SampleDist (State × O op)

/-- Deterministic stateful handler (`UcModule` retained as a clean special case for trace framing
in `AuroraSoundness.BunchedLilacEris`). -/
structure UcModule (In Out : Type) where
  State    : Type
  coins    : Nat
  coinsPos : 0 < coins
  init     : Fin coins → State
  step     : State → In → State × Out

/-- Multi-turn deterministic trace execution of a `UcModule` starting from state `st`. -/
@[expose] def UcModule.runTraceFrom {In Out : Type} (M : UcModule In Out) :
    M.State → List In → M.State × List Out
  | st, [] => (st, [])
  | st, x :: xs =>
    let (st', y) := M.step st x
    let (stFinal, ys) := M.runTraceFrom st' xs
    (stFinal, y :: ys)

/-- Multi-turn deterministic trace execution of a `UcModule` starting from `M.init ω`. -/
@[expose] def UcModule.runTrace {In Out : Type} (M : UcModule In Out) (xs : List In)
    (ω : Fin M.coins := ⟨0, M.coinsPos⟩) : M.State × List Out :=
  M.runTraceFrom (M.init ω) xs

/-- Embed any `UcModule In Out` into a constant-fiber `OracleHandler In (fun _ => Out)`. -/
@[expose] def UcModule.toOracleHandler {In Out : Type} (M : UcModule In Out) :
    OracleHandler In (fun _ => Out) where
  State    := M.State
  initDist := { card := M.coins, cardPos := M.coinsPos, sample := M.init }
  handle   := fun st inp => SampleDist.pure (M.step st inp)

/-- Run an `OracleComp I O α` from fixed handler state `st : H.State` into `SampleDist (H.State × α)`. -/
@[expose] def OracleHandler.evalFrom {I : Type} {O : I → Type} {α : Type}
    (H : OracleHandler I O) (st : H.State) :
    OracleComp I O α → SampleDist (H.State × α)
  | .pure a => SampleDist.pure (st, a)
  | .query op cont =>
      (H.handle st op).bind (fun p => H.evalFrom p.1 (cont p.2))

/-- Run an `OracleComp I O α` from `H.initDist` and return the output distribution `SampleDist α`. -/
@[expose] def OracleHandler.evalDist {I : Type} {O : I → Type} {α : Type}
    (H : OracleHandler I O) (c : OracleComp I O α) : SampleDist α :=
  (H.initDist.bind (fun st => H.evalFrom st c)).map Prod.snd

/-- Parallel composition `parHandler H₁ H₂` of two independent disjoint-state oracle handlers over
`Sum I₁ I₂` (zero global heap aliasing; state separation is enforced directly by typing!). -/
@[expose] def parHandler {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    (H₁ : OracleHandler I₁ O₁) (H₂ : OracleHandler I₂ O₂) :
    OracleHandler (Sum I₁ I₂) (SumOut O₁ O₂) where
  State    := H₁.State × H₂.State
  initDist := H₁.initDist.product H₂.initDist
  handle   := fun (s₁, s₂) op =>
    match op with
    | .inl i₁ => (H₁.handle s₁ i₁).map (fun (s₁', r₁) => ((s₁', s₂), r₁))
    | .inr i₂ => (H₂.handle s₂ i₂).map (fun (s₂', r₂) => ((s₁, s₂'), r₂))

/-! ### 1.2 Reductions / Simulators (`OracleSim`) & Syntactic Tree Substitution -/

/-- Stateful oracle simulator / reduction translating outer queries `(I_A, O_A)` into inner
oracle computations `OracleComp I_B O_B` while maintaining private simulator state `SimState`
(never touching or reading the inner handler's hidden state!). -/
structure OracleSim (I_A : Type) (O_A : I_A → Type) (I_B : Type) (O_B : I_B → Type) where
  SimState : Type
  initSim  : SampleDist SimState
  simQuery : SimState → (op : I_A) → OracleComp I_B O_B (SimState × O_A op)

/-- Lift a left-branch computation `OracleComp I_B O_B γ` into `OracleComp (Sum I_B I_F) (SumOut O_B O_F) γ`. -/
@[expose] def liftLeftComp {I_B I_F : Type} {O_B : I_B → Type} {O_F : I_F → Type} {γ : Type} :
    OracleComp I_B O_B γ → OracleComp (Sum I_B I_F) (SumOut O_B O_F) γ
  | .pure x => .pure x
  | .query opB k => .query (.inl opB) (fun r => liftLeftComp (k r))

namespace OracleSim

/-- Identity passthrough simulator (`0` query overhead). -/
@[expose] def id (I : Type) (O : I → Type) : OracleSim I O I O where
  SimState := Unit
  initSim  := SampleDist.pure ()
  simQuery := fun _ op => (OracleComp.call op).map (fun r => ((), r))

/-- Translate an `OracleComp I_A O_A α` syntax tree through `S` from simulator state `sSt`. -/
@[expose] def translateFrom {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type} {α : Type}
    (S : OracleSim I_A O_A I_B O_B) (sSt : S.SimState) :
    OracleComp I_A O_A α → OracleComp I_B O_B (S.SimState × α)
  | .pure a => .pure (sSt, a)
  | .query op cont =>
      (S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))

/-- Wrap an ideal handler `H_B : OracleHandler I_B O_B` inside simulator `S` to expose `(I_A, O_A)`. -/
@[expose] def wrap {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B) :
    OracleHandler I_A O_A where
  State    := S.SimState × H_B.State
  initDist := S.initSim.product H_B.initDist
  handle   := fun (sSt, bSt) op =>
    (H_B.evalFrom bSt (S.simQuery sSt op)).map (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))

/-- Sequential composition of simulators `S₁.comp S₂`. -/
@[expose] def comp {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    (S₁ : OracleSim I_A O_A I_B O_B) (S₂ : OracleSim I_B O_B I_C O_C) :
    OracleSim I_A O_A I_C O_C where
  SimState := S₁.SimState × S₂.SimState
  initSim  := S₁.initSim.product S₂.initSim
  simQuery := fun (s₁, s₂) op =>
    (S₂.translateFrom s₂ (S₁.simQuery s₁ op)).map (fun (s₂', (s₁', out)) => ((s₁', s₂'), out))

/-- Lift simulator `S` across an independent framed interface `(I_F, O_F)`. -/
@[expose] def liftFrame {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (S : OracleSim I_A O_A I_B O_B) (I_F : Type) (O_F : I_F → Type) :
    OracleSim (Sum I_A I_F) (SumOut O_A O_F) (Sum I_B I_F) (SumOut O_B O_F) where
  SimState := S.SimState
  initSim  := S.initSim
  simQuery := fun sSt op =>
    match op with
    | .inl opA => liftLeftComp (S.simQuery sSt opA)
    | .inr opF => .query (.inr opF) (fun rF => .pure (sSt, rF))

end OracleSim

/-! ### 1.3 Exact `SampleDist` Algebra Lemmas for `OracleHandler` & `OracleSim` -/

/-- Uniform distribution over `Fin n` (`0 < n`). -/
@[expose] def uniformFin (n : Nat) (hn : 0 < n) : SampleDist (Fin n) where
  card    := n
  cardPos := hn
  sample  := fun i => i

private theorem mass_count_local {α : Type} [DecidableEq α] (d : SampleDist α) (x : α) :
    d.mass (fun y => if y = x then 1 else 0) = countIn x d.vals := by
  rw [SampleDist.mass, SampleDist.vals, List.map_map, countIn_map_eq_listSumNat]
  rfl

private theorem mass_map_local {α β : Type} (d : SampleDist α) (g : α → β) (f : β → Nat) :
    (d.map g).mass f = d.mass (fun x => f (g x)) := by
  simp only [SampleDist.mass, SampleDist.vals, SampleDist.map, List.map_map, Function.comp_def]

private theorem mass_const_local {α : Type} (d : SampleDist α) (c : Nat) :
    d.mass (fun _ => c) = d.card * c := by
  rw [SampleDist.mass, listSumNat_map_const, SampleDist.vals, List.length_map, length_finRange_eq]

private theorem period_dvd_local {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {x : α} (hx : x ∈ d.vals) : (k x).card ∣ d.period k :=
  period_dvd hx

private theorem listLcmNat_ones : (n : Nat) → listLcmNat (List.replicate n 1) = 1
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, listLcmNat, listLcmNat_ones n]
    rfl

private theorem period_const_one {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (h1 : ∀ x ∈ d.vals, (k x).card = 1) : d.period k = 1 := by
  rw [SampleDist.period_def]
  have aux : ∀ l : List α, (∀ x ∈ l, (k x).card = 1) → listLcmNat (l.map fun x => (k x).card) = 1 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, listLcmNat, hl a (.head _), ih (fun x hx => hl x (.tail _ hx))]
      rfl
  exact aux d.vals h1

private theorem seqStep_sample_at {α β : Type}
    (d₁ : SampleDist α) (n₂ : Nat) (hn₂ : 0 < n₂) (k : α → Fin n₂ → β)
    (ia : Fin d₁.card) (ib : Fin n₂) :
    ∃ idx : Fin (d₁.card * n₂), (seqStep d₁ n₂ hn₂ k).sample idx = (d₁.sample ia, k (d₁.sample ia) ib) := by
  have hLt : ia.val * n₂ + ib.val < d₁.card * n₂ := by
    have h1 := Nat.add_lt_add_left ib.isLt (ia.val * n₂)
    have h2 : ia.val * n₂ + n₂ = (ia.val + 1) * n₂ := by rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right n₂ ia.isLt)
  refine ⟨⟨ia.val * n₂ + ib.val, hLt⟩, ?_⟩
  dsimp only [seqStep]
  have hDiv : (ia.val * n₂ + ib.val) / n₂ = ia.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₂, Nat.div_eq_of_lt ib.isLt, Nat.zero_add]
  have hMod : (ia.val * n₂ + ib.val) % n₂ = ib.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ib.isLt]
  have hIa : (⟨(ia.val * n₂ + ib.val) / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr hLt⟩ : Fin d₁.card) = ia :=
    Fin.ext hDiv
  have hIb : (⟨(ia.val * n₂ + ib.val) % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) = ib :=
    Fin.ext hMod
  exact Prod.ext (congrArg d₁.sample hIa) (by rw [hIa, hIb])

private theorem mem_product_vals {α β : Type} {d₁ : SampleDist α} {d₂ : SampleDist β}
    {a : α} {b : β} (ha : a ∈ d₁.vals) (hb : b ∈ d₂.vals) :
    (a, b) ∈ (d₁.product d₂).vals := by
  obtain ⟨ia, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ib, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨idx, hSample⟩ := seqStep_sample_at d₁ d₂.card d₂.cardPos (fun _ => d₂.sample) ia ib
  exact List.mem_map.mpr ⟨idx, mem_finRange idx, hSample⟩

private theorem mem_bind_vals {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {a : α} {b : β} (ha : a ∈ d.vals) (hb : b ∈ (k a).vals) :
    b ∈ (d.bind k).vals := by
  obtain ⟨ia, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ib, _, rfl⟩ := List.mem_map.mp hb
  let P := d.period k
  have hPosP : 0 < P := period_pos d k
  have hDvd : (k (d.sample ia)).card ∣ P :=
    period_dvd (List.mem_map.mpr ⟨ia, mem_finRange ia, rfl⟩)
  have hIbLtP : ib.val < P := by
    obtain ⟨m, hm⟩ := hDvd
    cases m with
    | zero => rw [Nat.mul_zero] at hm; omega
    | succ m' =>
      have : (k (d.sample ia)).card * 1 ≤ (k (d.sample ia)).card * (m' + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_pos m')
      omega
  obtain ⟨idx, hSample⟩ := seqStep_sample_at d P hPosP (fun x => (k x).draw P) ia ⟨ib.val, hIbLtP⟩
  refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
  dsimp only [SampleDist.bind, SampleDist.map]
  rw [hSample]
  dsimp only [SampleDist.draw]
  exact congrArg (k (d.sample ia)).sample (Fin.ext (Nat.mod_eq_of_lt ib.isLt))

private theorem draw_mass_local {α : Type} (d : SampleDist α) (n : Nat) (hd : d.card ∣ n)
    (f : α → Nat) :
    listSumNat ((finRange n).map fun i => f (d.draw n i)) = d.mass f * (n / d.card) := by
  obtain ⟨q, hq⟩ := hd
  rw [Nat.mul_comm] at hq
  subst n
  unfold SampleDist.draw
  rw [finRange_prod_sum q d.card d.cardPos (fun _ j => f (d.sample j)),
      listSumNat_map_const, length_finRange_eq, Nat.mul_div_cancel _ d.cardPos, Nat.mul_comm]
  simp only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def]

private theorem bind_mass_local {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (f : β → Nat) :
    (d.bind k).mass f =
      d.mass (fun x => (k x).mass f * (d.period k / (k x).card)) := by
  rw [SampleDist.bind, mass_map_local]
  simp only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def, seqStep]
  rw [finRange_prod_sum d.card (d.period k) (period_pos d k)
    (fun i j => f ((k (d.sample i)).draw _ j))]
  apply congrArg listSumNat
  apply List.map_congr_left
  intro i hi
  simpa only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def] using
    draw_mass_local (k (d.sample i)) (d.period k)
      (period_dvd_local (d := d) (k := k) (List.mem_map.mpr ⟨i, hi, rfl⟩)) f

private theorem product_mass_local {α β : Type} (d : SampleDist α) (e : SampleDist β)
    (f : α × β → Nat) :
    (d.product e).mass f = d.mass (fun x => e.mass (fun y => f (x, y))) := by
  simp only [SampleDist.mass, SampleDist.product, SampleDist.vals, seqStep,
    List.map_map, Function.comp_def]
  exact finRange_prod_sum d.card e.card e.cardPos (fun i j => f (d.sample i, e.sample j))

private theorem mass_transfer_local {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) (f : α → Nat) :
    d.mass f * e.card = e.mass f * d.card := by
  let s := dedupList (d.vals ++ e.vals)
  have expand : ∀ xs : List α, (∀ x ∈ xs, x ∈ s) →
      listSumNat (xs.map f) = listSumNat (s.map fun x => f x * countIn x xs) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [countIn, listSumNat_map_const, listSumNat]
    | cons a xs ih =>
      intro cov
      have ha := cov a (.head _)
      have eq : (fun x => f x * (if a = x then 1 else 0)) =
          (fun x => if a = x then f a else 0) := by
        funext x; by_cases he : a = x <;> simp [he]
      simp only [List.map_cons, listSumNat, countIn, Nat.mul_add, listSumNat_map_add]
      rw [eq, listSumNat_map_single s (nodup_dedupList _) _ ha,
        ih (fun x hx => cov x (.tail _ hx))]
  unfold SampleDist.mass
  rw [expand d.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_left _ hx)),
      expand e.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_right _ hx)),
      ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  simp only [Nat.mul_assoc, tv_zero_counts h]

/-- Cross-multiplied expected mass law for `SampleDist.bind`:
`(d.bind k).mass f * d.card * P = ∑_{x ∈ d.vals} ((k x).mass f * (P / (k x).card)) * d.card`,
and specifically two `SampleDist`s `d₁, d₂` satisfy `(SampleDist.tv d₁ d₂).num = 0` iff for every
`f : α → Nat`, `d₁.mass f * d₂.card = d₂.mass f * d₁.card`! -/
theorem tv_zero_iff_forall_mass {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α) :
    (SampleDist.tv d₁ d₂).num = 0 ↔
      ∀ f : α → Nat, d₁.mass f * d₂.card = d₂.mass f * d₁.card := by
  constructor
  · exact mass_transfer_local
  · intro h
    apply counts_tv_zero
    intro x
    rw [← mass_count_local, ← mass_count_local]
    exact h (fun y => if y = x then 1 else 0)

/-- Associativity of `SampleDist.bind` up to exact `0` total-variation distance! -/
theorem sampleDist_bind_assoc_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (f : α → SampleDist β) (g : β → SampleDist γ) :
    (SampleDist.tv ((d.bind f).bind g) (d.bind (fun a => (f a).bind g))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := d.period f
  let P2 := (d.bind f).period g
  let Q := fun a => (f a).period g
  let P3 := d.period (fun a => (f a).bind g)
  have hCardL : ((d.bind f).bind g).card = d.card * P1 * P2 := rfl
  have hCardR : (d.bind (fun a => (f a).bind g)).card = d.card * P3 := rfl
  rw [hCardL, hCardR]
  rw [bind_mass_local (d.bind f) g obs, bind_mass_local d f, bind_mass_local d (fun a => (f a).bind g) obs]
  have hSubVals : ∀ a ∈ d.vals, ∀ b ∈ (f a).vals, b ∈ (d.bind f).vals :=
    fun _ ha _ hb => mem_bind_vals ha hb
  -- Now compare term-by-term over `a ∈ d.vals` and `b ∈ (f a).vals`!
  have hLhsExpand :
      d.mass (fun x => (f x).mass (fun b => (g b).mass obs * (P2 / (g b).card)) * (P1 / (f x).card)) =
      listSumNat (d.vals.map fun a =>
        listSumNat ((f a).vals.map fun b => (g b).mass obs * (P2 / (g b).card)) * (P1 / (f a).card)) := rfl
  have hRhsExpand :
      d.mass (fun a => ((f a).bind g).mass obs * (P3 / ((f a).bind g).card)) =
      listSumNat (d.vals.map fun a =>
        listSumNat ((f a).vals.map fun b => (g b).mass obs * (Q a / (g b).card)) *
          (P3 / ((f a).card * Q a))) := by
    unfold SampleDist.mass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    have hInner := bind_mass_local (f a) g obs
    have hCardFa : ((f a).bind g).card = (f a).card * Q a := rfl
    rw [hCardFa]
    exact congrArg (· * (P3 / ((f a).card * Q a))) hInner
  change d.mass (fun x => (f x).mass (fun b => (g b).mass obs * (P2 / (g b).card)) * (P1 / (f x).card)) *
      (d.card * P3) =
    d.mass (fun a => ((f a).bind g).mass obs * (P3 / ((f a).bind g).card)) * (d.card * P1 * P2)
  rw [hLhsExpand, hRhsExpand, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right,
      ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hDvdF : (f a).card ∣ P1 := period_dvd_local ha
  have hDvdG2 : (g b).card ∣ P2 := period_dvd_local (hSubVals a ha b hb)
  have hDvdGQ : (g b).card ∣ Q a := period_dvd_local hb
  have hBindCard : ((f a).bind g).card = (f a).card * Q a := rfl
  have hDvdP3 : ((f a).card * Q a) ∣ P3 := by
    rw [← hBindCard]
    exact period_dvd_local ha
  have hCancelF : (f a).card * (P1 / (f a).card) = P1 := Nat.mul_div_cancel' hDvdF
  have hCancelG2 : (g b).card * (P2 / (g b).card) = P2 := Nat.mul_div_cancel' hDvdG2
  have hCancelGQ : (g b).card * (Q a / (g b).card) = Q a := Nat.mul_div_cancel' hDvdGQ
  have hCancelP3 : ((f a).card * Q a) * (P3 / ((f a).card * Q a)) = P3 := Nat.mul_div_cancel' hDvdP3
  have hPosAll : 0 < (f a).card * (g b).card := Nat.mul_pos (f a).cardPos (g b).cardPos
  apply Nat.eq_of_mul_eq_mul_right hPosAll
  let M_gb := (g b).mass obs
  change M_gb * (P2 / (g b).card) * (P1 / (f a).card) * (d.card * P3) * ((f a).card * (g b).card) =
    M_gb * (Q a / (g b).card) * (P3 / ((f a).card * Q a)) * (d.card * P1 * P2) * ((f a).card * (g b).card)
  have hLHS :
      M_gb * (P2 / (g b).card) * (P1 / (f a).card) * (d.card * P3) * ((f a).card * (g b).card) =
      M_gb * d.card * P1 * P2 * P3 := by
    calc
      _ = M_gb * d.card * ((f a).card * (P1 / (f a).card)) * ((g b).card * (P2 / (g b).card)) * P3 := by ac_rfl
      _ = M_gb * d.card * P1 * P2 * P3 := by rw [hCancelF, hCancelG2]
  have hRHS :
      M_gb * (Q a / (g b).card) * (P3 / ((f a).card * Q a)) * (d.card * P1 * P2) * ((f a).card * (g b).card) =
      M_gb * d.card * P1 * P2 * P3 := by
    calc
      _ = M_gb * d.card * P1 * P2 * (((f a).card * ((g b).card * (Q a / (g b).card))) * (P3 / ((f a).card * Q a))) := by ac_rfl
      _ = M_gb * d.card * P1 * P2 * (((f a).card * Q a) * (P3 / ((f a).card * Q a))) := by rw [hCancelGQ]
      _ = M_gb * d.card * P1 * P2 * P3 := by rw [hCancelP3]
  rw [hLHS, hRHS]

/-- Pure left-identity for `SampleDist.bind`: `(SampleDist.pure a).bind k` has `0` TV distance to `k a`. -/
theorem sampleDist_pure_bind_tv_zero {α β : Type} [DecidableEq β]
    (a : α) (k : α → SampleDist β) :
    (SampleDist.tv ((SampleDist.pure a).bind k) (k a)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPer : (SampleDist.pure a).period k = (k a).card := by
    rw [SampleDist.period_def]
    change Nat.lcm (k a).card 1 = (k a).card
    exact Nat.lcm_one_right (k a).card
  have hCard : ((SampleDist.pure a).bind k).card = 1 * (SampleDist.pure a).period k := rfl
  rw [hCard, bind_mass_local, hPer, Nat.one_mul]
  have hPureEval :
      (SampleDist.pure a).mass (fun x => (k x).mass obs * ((k a).card / (k x).card)) =
        (k a).mass obs * ((k a).card / (k a).card) := by
    simp [SampleDist.mass, SampleDist.pure, SampleDist.vals, finRange, listSumNat]
  rw [hPureEval, Nat.div_self (k a).cardPos, Nat.mul_one]

/-- Map-into-bind identity for `SampleDist`: `(d.map f).bind k` has `0` TV distance to `d.bind (k ∘ f)`. -/
theorem sampleDist_map_bind_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (f : α → β) (k : β → SampleDist γ) :
    (SampleDist.tv ((d.map f).bind k) (d.bind (fun a => k (f a)))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPerEq : (d.map f).period k = d.period (fun a => k (f a)) := by
    simp [SampleDist.period_def, SampleDist.vals, SampleDist.map, List.map_map, Function.comp_def]
  have hCardL : ((d.map f).bind k).card = d.card * (d.map f).period k := rfl
  have hCardR : (d.bind (fun a => k (f a))).card = d.card * d.period (fun a => k (f a)) := rfl
  rw [hCardL, hCardR, hPerEq, bind_mass_local, bind_mass_local, mass_map_local]
  simp only [hPerEq]

/-- Bind-into-map identity: `(d.bind k).map f` has `0` TV distance to `d.bind (fun a => (k a).map f)`. -/
theorem sampleDist_bind_map_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (k : α → SampleDist β) (f : β → γ) :
    (SampleDist.tv ((d.bind k).map f) (d.bind (fun a => (k a).map f))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPerEq : d.period (fun a => (k a).map f) = d.period k := by
    rw [SampleDist.period_def, SampleDist.period_def]
    rfl
  have hCardL : ((d.bind k).map f).card = d.card * d.period k := rfl
  have hCardR : (d.bind (fun a => (k a).map f)).card = d.card * d.period k := by
    change d.card * d.period (fun a => (k a).map f) = _
    rw [hPerEq]
  rw [hCardL, hCardR, mass_map_local, bind_mass_local, bind_mass_local, hPerEq]
  congr 1
  unfold SampleDist.mass
  refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
  have hM := mass_map_local (k a) f obs
  unfold SampleDist.mass at hM
  rw [hM]
  rfl

/-- Congruence of `SampleDist.bind` under `0`-TV equivalence on both outer and inner distributions! -/
theorem sampleDist_bind_congr_tv_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    {d₁ d₂ : SampleDist α} {k₁ k₂ : α → SampleDist β}
    (hd : (SampleDist.tv d₁ d₂).num = 0)
    (hk : ∀ a, (SampleDist.tv (k₁ a) (k₂ a)).num = 0) :
    (SampleDist.tv (d₁.bind k₁) (d₂.bind k₂)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := d₁.period k₁
  let P2 := d₂.period k₂
  have hCard1 : (d₁.bind k₁).card = d₁.card * P1 := rfl
  have hCard2 : (d₂.bind k₂).card = d₂.card * P2 := rfl
  rw [hCard1, hCard2, bind_mass_local, bind_mass_local]
  have hValMem : ∀ a ∈ d₁.vals, a ∈ d₂.vals := by
    intro a ha
    by_cases hIn2 : a ∈ d₂.vals
    · exact hIn2
    · have hPosSum : ∀ (xs : List α), a ∈ xs → 0 < listSumNat (xs.map fun y => if y = a then 1 else 0) := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons u us ih =>
          intro h
          simp only [List.map_cons, listSumNat]
          rcases List.mem_cons.mp h with rfl | htl
          · simp; omega
          · have := ih htl; omega
      have hCnt1 : 0 < countIn a d₁.vals := by
        rw [← mass_count_local]
        exact hPosSum d₁.vals ha
      have hEq := tv_zero_counts hd a
      rw [countIn_eq_zero_of_not_mem a hIn2, Nat.zero_mul] at hEq
      exact False.elim (Nat.ne_of_gt (Nat.mul_pos hCnt1 d₂.cardPos) hEq)
  have hRow : ∀ a ∈ d₁.vals,
      ((k₁ a).mass obs * (P1 / (k₁ a).card)) * P2 =
      ((k₂ a).mass obs * (P2 / (k₂ a).card)) * P1 := by
    intro a ha1
    have ha2 := hValMem a ha1
    have hTrans := mass_transfer_local (hk a) obs
    have hCancel1 : (k₁ a).card * (P1 / (k₁ a).card) = P1 :=
      Nat.mul_div_cancel' (period_dvd_local ha1)
    have hCancel2 : (k₂ a).card * (P2 / (k₂ a).card) = P2 :=
      Nat.mul_div_cancel' (period_dvd_local ha2)
    calc
      ((k₁ a).mass obs * (P1 / (k₁ a).card)) * P2
          = ((k₁ a).mass obs * (P1 / (k₁ a).card)) * ((k₂ a).card * (P2 / (k₂ a).card)) := by
              rw [hCancel2]
      _ = ((k₁ a).mass obs * (k₂ a).card) * (P1 / (k₁ a).card) * (P2 / (k₂ a).card) := by ac_rfl
      _ = ((k₂ a).mass obs * (k₁ a).card) * (P1 / (k₁ a).card) * (P2 / (k₂ a).card) := by
            rw [hTrans]
      _ = ((k₂ a).mass obs * (P2 / (k₂ a).card)) * ((k₁ a).card * (P1 / (k₁ a).card)) := by ac_rfl
      _ = ((k₂ a).mass obs * (P2 / (k₂ a).card)) * P1 := by rw [hCancel1]
  let g2 : α → Nat := fun a => (k₂ a).mass obs * (P2 / (k₂ a).card)
  have hD1ToG2 :
      d₁.mass (fun a => (k₁ a).mass obs * (P1 / (k₁ a).card)) * P2 =
        d₁.mass g2 * P1 := by
    unfold SampleDist.mass
    rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact congrArg listSumNat (List.map_congr_left hRow)
  have hD1D2 : d₁.mass g2 * d₂.card = d₂.mass g2 * d₁.card :=
    mass_transfer_local hd g2
  calc
    d₁.mass (fun a => (k₁ a).mass obs * (P1 / (k₁ a).card)) * (d₂.card * P2)
        = (d₁.mass (fun a => (k₁ a).mass obs * (P1 / (k₁ a).card)) * P2) * d₂.card := by ac_rfl
    _ = (d₁.mass g2 * d₂.card) * P1 := by rw [hD1ToG2]; ac_rfl
    _ = (d₂.mass g2 * d₁.card) * P1 := by rw [hD1D2]
    _ = d₂.mass g2 * (d₁.card * P1) := by ac_rfl

/-- Unprojected congruence of `SampleDist.bind` when only the inner continuation requires `[DecidableEq]`! -/
theorem sampleDist_bind_inner_congr_tv_zero {α β : Type} [DecidableEq β]
    (d : SampleDist α) {k₁ k₂ : α → SampleDist β}
    (hk : ∀ a ∈ d.vals, (SampleDist.tv (k₁ a) (k₂ a)).num = 0) :
    (SampleDist.tv (d.bind k₁) (d.bind k₂)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := d.period k₁
  let P2 := d.period k₂
  have hCard1 : (d.bind k₁).card = d.card * P1 := rfl
  have hCard2 : (d.bind k₂).card = d.card * P2 := rfl
  rw [hCard1, hCard2, bind_mass_local, bind_mass_local]
  unfold SampleDist.mass
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  have hTrans := mass_transfer_local (hk a ha) obs
  have hCancel1 : (k₁ a).card * (P1 / (k₁ a).card) = P1 := Nat.mul_div_cancel' (period_dvd_local ha)
  have hCancel2 : (k₂ a).card * (P2 / (k₂ a).card) = P2 := Nat.mul_div_cancel' (period_dvd_local ha)
  calc
    (k₁ a).mass obs * (P1 / (k₁ a).card) * (d.card * P2)
        = d.card * ((k₁ a).mass obs * ((k₂ a).card * (P2 / (k₂ a).card))) * (P1 / (k₁ a).card) := by
            rw [hCancel2]; ac_rfl
    _ = d.card * (((k₁ a).mass obs * (k₂ a).card) * (P2 / (k₂ a).card)) * (P1 / (k₁ a).card) := by ac_rfl
    _ = d.card * (((k₂ a).mass obs * (k₁ a).card) * (P2 / (k₂ a).card)) * (P1 / (k₁ a).card) := by
          rw [hTrans]
    _ = (k₂ a).mass obs * (P2 / (k₂ a).card) * (d.card * ((k₁ a).card * (P1 / (k₁ a).card))) := by ac_rfl
    _ = (k₂ a).mass obs * (P2 / (k₂ a).card) * (d.card * P1) := by rw [hCancel1]

/-- Pushing `map` across a `0`-TV equivalence preserves `0` TV! -/
theorem sampleDist_map_tv_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) {d₁ d₂ : SampleDist α} (h : (SampleDist.tv d₁ d₂).num = 0) :
    (SampleDist.tv (d₁.map f) (d₂.map f)).num = 0 := by
  have hLe := sampleDist_tv_map_le f d₁ d₂
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hLe
  rw [h, Nat.zero_mul, Nat.le_zero] at hLe
  exact (Nat.mul_eq_zero.mp hLe).resolve_right (Nat.ne_of_gt (SampleDist.tv d₁ d₂).denPos)

/-- Product distribution equivalence with `bind`: `d₁.product d₂` has `0` TV distance to
`d₁.bind (fun a => d₂.map (fun b => (a, b)))`. -/
theorem sampleDist_product_eq_bind_tv_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    (d₁ : SampleDist α) (d₂ : SampleDist β) :
    (SampleDist.tv (d₁.product d₂) (d₁.bind (fun a => d₂.map (fun b => (a, b))))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P := d₁.period (fun _ => d₂.map (fun b => (d₁.sample ⟨0, d₁.cardPos⟩, b)))
  have hCardL : (d₁.product d₂).card = d₁.card * d₂.card := rfl
  have hCardR : (d₁.bind (fun a => d₂.map (fun b => (a, b)))).card =
      d₁.card * d₁.period (fun a => d₂.map (fun b => (a, b))) := rfl
  rw [hCardL, hCardR, product_mass_local, bind_mass_local]
  let P_actual := d₁.period (fun a => d₂.map (fun b => (a, b)))
  change d₁.mass (fun x => d₂.mass (fun y => obs (x, y))) * (d₁.card * P_actual) =
    d₁.mass (fun x => (d₂.map (fun b => (x, b))).mass obs * (P_actual / d₂.card)) *
      (d₁.card * d₂.card)
  unfold SampleDist.mass
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  have hDvd : d₂.card ∣ P_actual :=
    period_dvd_local (d := d₁) (k := fun x => d₂.map (fun b => (x, b))) ha
  have hCancel : d₂.card * (P_actual / d₂.card) = P_actual := Nat.mul_div_cancel' hDvd
  have hM := mass_map_local d₂ (fun b => (a, b)) obs
  unfold SampleDist.mass at hM
  rw [hM]
  calc
    listSumNat (d₂.vals.map fun y => obs (a, y)) * (d₁.card * P_actual)
        = listSumNat (d₂.vals.map fun y => obs (a, y)) * d₁.card * (d₂.card * (P_actual / d₂.card)) := by
            rw [hCancel]; ac_rfl
    _ = listSumNat (d₂.vals.map fun b => obs (a, b)) * (P_actual / d₂.card) * (d₁.card * d₂.card) := by
          ac_rfl

/-- Homomorphism law for `OracleHandler.evalFrom` across `OracleComp.bind`! -/
theorem evalFrom_bind_tv_zero {I : Type} {O : I → Type} {α β : Type}
    (H : OracleHandler I O) [DecidableEq H.State] [DecidableEq β]
    (c : OracleComp I O α) (k : α → OracleComp I O β) (st : H.State) :
    (SampleDist.tv (H.evalFrom st (c.bind k))
      ((H.evalFrom st c).bind (fun p => H.evalFrom p.1 (k p.2)))).num = 0 := by
  induction c generalizing st with
  | pure a =>
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    exact sampleDist_tv_zero_symm (sampleDist_pure_bind_tv_zero (st, a) _)
  | query op cont ih =>
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    have hStep1 :
        (SampleDist.tv
          ((H.handle st op).bind (fun p => H.evalFrom p.1 ((cont p.2).bind k)))
          ((H.handle st op).bind (fun p =>
            (H.evalFrom p.1 (cont p.2)).bind (fun q => H.evalFrom q.1 (k q.2))))).num = 0 :=
      sampleDist_bind_inner_congr_tv_zero (H.handle st op) (fun p _ => ih p.2 p.1)
    have hStep2 := sampleDist_tv_zero_symm
      (sampleDist_bind_assoc_tv_zero (H.handle st op)
        (fun p => H.evalFrom p.1 (cont p.2))
        (fun q => H.evalFrom q.1 (k q.2)))
    have hLe := sampleDist_tv_le_of_zero_left (ε := QProb.zero) hStep1
      (sampleDist_tv_zero_le hStep2)
    unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hLe
    simp only [QProb.zero, Aurora.Proof.Soundcalc.ExactRat.zero, Nat.zero_mul, Nat.mul_one,
      Nat.le_zero] at hLe
    exact hLe

theorem tv_zero_trans {α : Type} [DecidableEq α] {d₁ d₂ d₃ : SampleDist α}
    (h12 : (SampleDist.tv d₁ d₂).num = 0) (h23 : (SampleDist.tv d₂ d₃).num = 0) :
    (SampleDist.tv d₁ d₃).num = 0 := by
  have hLe := sampleDist_tv_le_of_zero_left (ε := QProb.zero) h12 (sampleDist_tv_zero_le h23)
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hLe
  simp only [QProb.zero, Aurora.Proof.Soundcalc.ExactRat.zero, Nat.zero_mul, Nat.mul_one,
    Nat.le_zero] at hLe
  exact hLe

private theorem tv_zero_of_eq {α : Type} [DecidableEq α] {a a' b b' : SampleDist α}
    (ha : a = a') (hb : b = b') (h : (SampleDist.tv a' b').num = 0) :
    (SampleDist.tv a b).num = 0 := by
  subst ha; subst hb; exact h

private instance instDecidableEqFinFun {n m : Nat} : DecidableEq (Fin n → Fin m) := fun f₁ f₂ =>
  if h : ((finRange n).all fun i => decide (f₁ i = f₂ i)) = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (mem_finRange i)))
  else
    isFalse (fun hEq => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun hEq i)))

/-- General cross-type relational simulation invariant for `OracleHandler.evalFrom`:
if relation `R : H₁.State → H₂.State → Prop` is preserved by `handle` in the sense that for all
`(s₁, s₂)` with `R s₁ s₂`, every query `op`, and every continuation pair `(k₁, k₂)` agreeing on `R`,
`(H₁.handle s₁ op).bind k₁` and `(H₂.handle s₂ op).bind k₂` have `0` TV distance, then
`(H₁.evalFrom s₁ c).map Prod.snd` and `(H₂.evalFrom s₂ c).map Prod.snd` have `0` TV distance! -/
theorem evalFrom_rel_tv_zero {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H₁ H₂ : OracleHandler I O)
    (R : H₁.State → H₂.State → Prop)
    (hStep : ∀ {γ : Type} [DecidableEq γ] (s₁ : H₁.State) (s₂ : H₂.State),
      R s₁ s₂ → ∀ (op : I)
        (k₁ : H₁.State × O op → SampleDist γ)
        (k₂ : H₂.State × O op → SampleDist γ),
        (∀ p₁ p₂, R p₁.1 p₂.1 → p₁.2 = p₂.2 → (SampleDist.tv (k₁ p₁) (k₂ p₂)).num = 0) →
        (SampleDist.tv ((H₁.handle s₁ op).bind k₁) ((H₂.handle s₂ op).bind k₂)).num = 0) :
    ∀ (c : OracleComp I O α) (s₁ : H₁.State) (s₂ : H₂.State),
      R s₁ s₂ →
      (SampleDist.tv ((H₁.evalFrom s₁ c).map Prod.snd) ((H₂.evalFrom s₂ c).map Prod.snd)).num = 0
  | .pure a, s₁, s₂, _ => sampleDist_tv_self (SampleDist.pure a)
  | .query op cont, s₁, s₂, hR => by
    simp only [OracleHandler.evalFrom]
    refine tv_zero_trans (sampleDist_bind_map_tv_zero (H₁.handle s₁ op) _ Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero (H₂.handle s₂ op) _ Prod.snd))
    refine hStep s₁ s₂ hR op
      (fun p₁ => (H₁.evalFrom p₁.1 (cont p₁.2)).map Prod.snd)
      (fun p₂ => (H₂.evalFrom p₂.1 (cont p₂.2)).map Prod.snd) ?_
    intro p₁ p₂ hR' hOutEq
    rw [hOutEq]
    exact evalFrom_rel_tv_zero H₁ H₂ R hStep (cont p₂.2) p₁.1 p₂.1 hR'

/-! ### 1.4 Lazy-Caching Random Oracle vs. Full Uniform Function Table (`SampleDist.tv = 0`) -/

/-- Random-oracle query interface over finite domain `Fin domCard` and range `Fin rngCard`. -/
abbrev RoIn (domCard : Nat) := Fin domCard
abbrev RoOut (domCard rngCard : Nat) : RoIn domCard → Type := fun _ => Fin rngCard

/-- Enumerate all function tables `(Fin m → Fin r)` (`0 < r`) of length `r ^ m`. -/
@[expose] def allFinTables (r : Nat) : (m : Nat) → List (Fin m → Fin r)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (finRange r).flatMap fun v =>
      (allFinTables r m).map fun tbl (idx : Fin (m + 1)) =>
        match idx with
        | ⟨0, _⟩ => v
        | ⟨k + 1, hk⟩ => tbl ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem allFinTables_length (r : Nat) : (m : Nat) → (allFinTables r m).length = r ^ m
  | 0 => rfl
  | m + 1 => by
    have hMapLen : ∀ (l : List (Fin r)),
        (l.flatMap fun v =>
          (allFinTables r m).map fun tbl (idx : Fin (m + 1)) =>
            match idx with
            | ⟨0, _⟩ => v
            | ⟨k + 1, hk⟩ => tbl ⟨k, Nat.lt_of_succ_lt_succ hk⟩).length =
        l.length * (allFinTables r m).length := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
          List.length_cons, Nat.succ_mul]
        exact Nat.add_comm _ _
    rw [allFinTables, hMapLen, length_finRange_eq, allFinTables_length r m,
        Nat.pow_succ, Nat.mul_comm]

/-- Eager Random-Oracle Handler (`eagerRoHandler`): pre-samples a uniformly random total function
table `H : Fin domCard → Fin rngCard` across all `rngCard ^ domCard` functions at initialization,
then answers every query deterministically with `H x`! -/
@[expose] def eagerRoHandler (domCard rngCard : Nat) (hRng : 0 < rngCard) :
    OracleHandler (RoIn domCard) (RoOut domCard rngCard) where
  State := Fin domCard → Fin rngCard
  initDist :=
    { card    := (allFinTables rngCard domCard).length
      cardPos := by rw [allFinTables_length]; exact Nat.pow_pos hRng
      sample  := (allFinTables rngCard domCard).get }
  handle := fun H x => SampleDist.pure (H, H x)

/-- Partial cache `Fin domCard → Option (Fin rngCard)` for the lazy on-the-fly random oracle. -/
abbrev RoCache (domCard rngCard : Nat) := Fin domCard → Option (Fin rngCard)

/-- Update a cache at key `x` with `some y`. -/
@[expose] def RoCache.insert {domCard rngCard : Nat}
    (cache : RoCache domCard rngCard) (x : Fin domCard) (y : Fin rngCard) :
    RoCache domCard rngCard :=
  fun x' => if x' = x then some y else cache x'

/-- Lazy On-The-Fly Caching Random-Oracle Handler (`lazyRoHandler`): starts from the empty cache
`fun _ => none` (`1` coin!) and on query `x` either returns the cached value deterministically or
samples a fresh uniform `y ← Fin rngCard` and caches `x ↦ some y`! -/
@[expose] def lazyRoHandler (domCard rngCard : Nat) (hRng : 0 < rngCard) :
    OracleHandler (RoIn domCard) (RoOut domCard rngCard) where
  State    := RoCache domCard rngCard
  initDist := SampleDist.pure (fun _ => none)
  handle   := fun cache x =>
    match cache x with
    | some y => SampleDist.pure (cache, y)
    | none   => (uniformFin rngCard hRng).map (fun y => (cache.insert x y, y))

/-- Exact count of total tables in `allFinTables rngCard m` compatible with partial `cache` and
satisfying `obs : (Fin m → Fin rngCard) → Nat`. -/
private theorem allFinTables_nodup (r : Nat) :
    (m : Nat) → VecNodup (allFinTables r m)
  | 0 => .cons (fun h => by cases h) .nil
  | m + 1 => by
    have hApp : ∀ {α : Type} (l₁ l₂ : List α), VecNodup l₁ → VecNodup l₂ →
        (∀ x ∈ l₁, x ∉ l₂) → VecNodup (l₁ ++ l₂) := by
      intro α l₁ l₂ h1 h2 hDisj
      induction h1 with
      | nil => exact h2
      | @cons x xs hNot _ ih =>
        refine .cons ?_ (ih (fun z hz => hDisj z (.tail _ hz)))
        intro hMem
        rcases List.mem_append.mp hMem with hInXs | hIn2
        · exact hNot hInXs
        · exact hDisj x (.head _) hIn2
    let mkCons (v : Fin r) (tbl : Fin m → Fin r) : Fin (m + 1) → Fin r := fun idx =>
      match idx with
      | ⟨0, _⟩ => v
      | ⟨k + 1, hk⟩ => tbl ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hRow : ∀ (v : Fin r) (l : List (Fin m → Fin r)), VecNodup l →
        VecNodup (l.map (mkCons v)) := by
      intro v l hl
      induction hl with
      | nil => exact .nil
      | @cons t ts hNot _ ih =>
        refine .cons ?_ ih
        intro hIn
        obtain ⟨t', ht', hEq⟩ := List.mem_map.mp hIn
        have htEq : t' = t := funext fun j =>
          congrFun hEq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        exact hNot (htEq ▸ ht')
    have aux : ∀ (vs : List (Fin r)), VecNodup vs →
        VecNodup (vs.flatMap fun v => (allFinTables r m).map (mkCons v)) := by
      intro vs hvs
      induction hvs with
      | nil => exact .nil
      | @cons v rest hNotV _ ih =>
        simp only [List.flatMap_cons]
        refine hApp _ _ (hRow v _ (allFinTables_nodup r m)) ih ?_
        intro f hf1 hf2
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hf1
        obtain ⟨v', hv', hf'⟩ := List.mem_flatMap.mp hf2
        obtain ⟨t₂, _, hEq⟩ := List.mem_map.mp hf'
        have hvEq : v' = v := congrFun hEq ⟨0, Nat.zero_lt_succ m⟩
        exact hNotV (hvEq ▸ hv')
    exact aux (finRange r) (nodup_finRange r)

private theorem mem_allFinTables (r : Nat) :
    {m : Nat} → (f : Fin m → Fin r) → f ∈ allFinTables r m
  | 0, f => by
    simp only [allFinTables, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | m + 1, f => by
    let v0 : Fin r := f ⟨0, Nat.zero_lt_succ m⟩
    let tailF : Fin m → Fin r := fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    refine List.mem_flatMap.mpr ⟨v0, mem_finRange v0, ?_⟩
    refine List.mem_map.mpr ⟨tailF, mem_allFinTables r tailF, ?_⟩
    funext ⟨idx, hIdx⟩
    cases idx with
    | zero => rfl
    | succ k => rfl

/-- Uniform distribution of total functions compatible with `cache : RoCache domCard rngCard`:
enumerates all total functions `H ∈ allFinTables rngCard domCard` matching `cache` on its defined
entries! -/
@[expose] def cacheMatches {domCard rngCard : Nat}
    (cache : RoCache domCard rngCard) (H : Fin domCard → Fin rngCard) : Bool :=
  (finRange domCard).all fun x =>
    match cache x with
    | none => true
    | some y => decide (H x = y)

private theorem cacheMatches_iff {domCard rngCard : Nat}
    (cache : RoCache domCard rngCard) (H : Fin domCard → Fin rngCard) :
    cacheMatches cache H = true ↔ ∀ x : Fin domCard, ∀ y : Fin rngCard, cache x = some y → H x = y := by
  unfold cacheMatches
  rw [List.all_eq_true]
  constructor
  · intro h x y hSome
    have hx := h x (mem_finRange x)
    rw [hSome] at hx
    exact of_decide_eq_true hx
  · intro h x _
    cases hcx : cache x with
    | none => rfl
    | some y => exact decide_eq_true (h x y hcx)

theorem exists_compatible_table {domCard rngCard : Nat} (hRng : 0 < rngCard)
    (cache : RoCache domCard rngCard) :
    0 < ((allFinTables rngCard domCard).filter (cacheMatches cache)).length := by
  let witnessH : Fin domCard → Fin rngCard := fun x =>
    match cache x with
    | some y => y
    | none => ⟨0, hRng⟩
  have hMatch : cacheMatches cache witnessH = true := by
    rw [cacheMatches_iff]
    intro x y hSome
    dsimp only [witnessH]
    rw [hSome]
  have hMem : witnessH ∈ (allFinTables rngCard domCard).filter (cacheMatches cache) :=
    List.mem_filter.mpr ⟨mem_allFinTables rngCard witnessH, hMatch⟩
  cases hList : (allFinTables rngCard domCard).filter (cacheMatches cache) with
  | nil => rw [hList] at hMem; cases hMem
  | cons _ _ => simp

/-- Conditional uniform table distribution given `cache`. -/
@[expose] def compatibleTablesDist (domCard rngCard : Nat) (hRng : 0 < rngCard)
    (cache : RoCache domCard rngCard) : SampleDist (Fin domCard → Fin rngCard) :=
  let l := (allFinTables rngCard domCard).filter (cacheMatches cache)
  { card    := l.length
    cardPos := exists_compatible_table hRng cache
    sample  := l.get }

private theorem get_finRange_map {α : Type} : (xs : List α) → (finRange xs.length).map xs.get = xs
  | [] => rfl
  | a :: xs => by
    simp only [List.length_cons, finRange, List.map_cons, List.map_map]
    exact congrArg (a :: ·) (get_finRange_map xs)

private theorem compatibleTablesDist_vals (domCard rngCard : Nat) (hRng : 0 < rngCard)
    (cache : RoCache domCard rngCard) :
    (compatibleTablesDist domCard rngCard hRng cache).vals =
      (allFinTables rngCard domCard).filter (cacheMatches cache) :=
  get_finRange_map _

private theorem vecNodup_filter {α : Type} (p : α → Bool) :
    {l : List α} → VecNodup l → VecNodup (l.filter p)
  | [], .nil => .nil
  | a :: as, .cons hNot hTl => by
    simp only [List.filter]
    cases p a with
    | false => exact vecNodup_filter p hTl
    | true =>
      refine .cons ?_ (vecNodup_filter p hTl)
      intro hIn
      exact hNot (List.mem_filter.mp hIn).1

/-- Bijection between `{H | cacheMatches (cache.insert x y) H}` (when `cache x = none`) and
`{H | cacheMatches cache H ∧ H x = y₂}` via coordinate update at `x` (proved by indicator sum over
`allFinTables` with zero `[DecidableEq]` on function spaces!). -/
private theorem compatibleTables_insert_card_eq {domCard rngCard : Nat} (_hRng : 0 < rngCard)
    (cache : RoCache domCard rngCard) (x : Fin domCard) (_hNone : cache x = none)
    (y₁ y₂ : Fin rngCard) :
    ((allFinTables rngCard domCard).filter (cacheMatches (cache.insert x y₁))).length =
    ((allFinTables rngCard domCard).filter (cacheMatches (cache.insert x y₂))).length := by
  let allT := allFinTables rngCard domCard
  -- Prove by induction on `domCard` or directly by pairing `H` with `swapY H`:
  -- Every `H ∈ allT` has `H x` in `finRange rngCard`; count by filtering `(allT.map swapY)` vs `allT`!
  -- Actually even simpler: define `swapY12 : (Fin domCard → Fin rngCard) → (Fin domCard → Fin rngCard)`
  -- swapping `y₁ ↔ y₂` at coordinate `x`! `swapY12` is an **INVOLUTION** on `Fin domCard → Fin rngCard`!
  -- Wait: we only need `(l1.length ≤ l2.length)` by injectivity of `swapTo (y : Fin rngCard)` on `VecNodup`!
  -- Let's prove a tiny general `VecNodup` injection lemma `vecNodup_length_le_of_inj` that requires ZERO `[DecidableEq]`!
  have leOfSwap : ∀ (a b : Fin rngCard),
      ((allT.filter (cacheMatches (cache.insert x a))).length) ≤
      ((allT.filter (cacheMatches (cache.insert x b))).length) := by
    intro a b
    let la := allT.filter (cacheMatches (cache.insert x a))
    let lb := allT.filter (cacheMatches (cache.insert x b))
    let setAtX : (Fin domCard → Fin rngCard) → (Fin domCard → Fin rngCard) :=
      fun H w => if w = x then b else H w
    have hMapSub : ∀ H ∈ la.map setAtX, H ∈ lb := by
      intro H hIn
      obtain ⟨H₀, hH₀, rfl⟩ := List.mem_map.mp hIn
      have hm0 := (cacheMatches_iff _ H₀).mp (List.mem_filter.mp hH₀).2
      refine List.mem_filter.mpr ⟨mem_allFinTables rngCard _, (cacheMatches_iff _ _).mpr ?_⟩
      intro w z hIns
      by_cases hw : w = x
      · subst hw
        simp only [RoCache.insert, ↓reduceIte, Option.some.injEq] at hIns
        simp [setAtX, hIns]
      · simp only [RoCache.insert, hw, ↓reduceIte] at hIns
        have h0 := hm0 w z (by simp [RoCache.insert, hw, hIns])
        simp [setAtX, hw, h0]
    have hNodupMap : VecNodup (la.map setAtX) := by
      have hInj : ∀ H₁ ∈ la, ∀ H₂ ∈ la, setAtX H₁ = setAtX H₂ → H₁ = H₂ := by
        intro H₁ h1 H₂ h2 hEq
        have hm1 := (cacheMatches_iff _ H₁).mp (List.mem_filter.mp h1).2 x a (by simp [RoCache.insert])
        have hm2 := (cacheMatches_iff _ H₂).mp (List.mem_filter.mp h2).2 x a (by simp [RoCache.insert])
        funext w
        by_cases hw : w = x
        · subst hw; exact hm1.trans hm2.symm
        · have := congrFun hEq w
          simpa [setAtX, hw] using this
      have aux : ∀ (xs : List (Fin domCard → Fin rngCard)), VecNodup xs →
          (∀ u ∈ xs, ∀ v ∈ xs, setAtX u = setAtX v → u = v) → VecNodup (xs.map setAtX) := by
        intro xs hnd hinj
        induction hnd with
        | nil => exact .nil
        | @cons u us hNot _ ih =>
          refine .cons ?_ (ih fun p hp q hq => hinj p (.tail _ hp) q (.tail _ hq))
          intro hIn
          obtain ⟨v, hv, hEq⟩ := List.mem_map.mp hIn
          exact hNot (hinj v (.tail _ hv) u (.head _) hEq ▸ hv)
      exact aux la (vecNodup_filter _ (allFinTables_nodup rngCard domCard)) hInj
    -- General zero-DecidableEq subset length lemma for `VecNodup`!
    have nodupSubLen : ∀ {T : Type} {xs : List T}, VecNodup xs →
        ∀ {ys : List T}, (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length := by
      intro T xs hnd
      induction hnd with
      | nil => intros; exact Nat.zero_le _
      | @cons u us hNot _ ih =>
        intro ys hSub
        -- Split `ys = pre ++ u :: post` via `List.mem_iff_append`!
        obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp (hSub u (.head _))
        have hSubDrop : ∀ z ∈ us, z ∈ pre ++ post := by
          intro z hz
          have hzIn := hSub z (.tail _ hz)
          rcases List.mem_append.mp hzIn with hPre | hCons
          · exact List.mem_append_left _ hPre
          · rcases List.mem_cons.mp hCons with rfl | hPost
            · exact False.elim (hNot hz)
            · exact List.mem_append_right _ hPost
        have hIH := ih hSubDrop
        simp only [List.length_cons, List.length_append] at hIH ⊢
        omega
    rw [← List.length_map (as := la) setAtX]
    exact nodupSubLen hNodupMap hMapSub
  exact Nat.le_antisymm (leOfSwap y₁ y₂) (leOfSwap y₂ y₁)

/-- Key Lazy-Sampling Partition Identity (stated directly via `mass` so zero `[DecidableEq]` on
function spaces is needed!): when `cache x = none`, the uniform distribution over tables compatible
with `cache` has identical normalized mass to drawing `y ← uniformFin rngCard` and then drawing
uniformly from tables compatible with `cache.insert x y`! -/
private theorem lazy_step_partition_mass {domCard rngCard : Nat} (hRng : 0 < rngCard)
    (cache : RoCache domCard rngCard) (x : Fin domCard) (hNone : cache x = none)
    (obs : (Fin domCard → Fin rngCard) → Nat) :
    let D_base := compatibleTablesDist domCard rngCard hRng cache
    let D_bind := (uniformFin rngCard hRng).bind (fun y =>
      compatibleTablesDist domCard rngCard hRng (cache.insert x y))
    D_base.mass obs * D_bind.card = D_bind.mass obs * D_base.card := by
  let D_base := compatibleTablesDist domCard rngCard hRng cache
  let D_sub (y : Fin rngCard) := compatibleTablesDist domCard rngCard hRng (cache.insert x y)
  let y₀ : Fin rngCard := ⟨0, hRng⟩
  let cSub := (D_sub y₀).card
  have hSubCardEq : ∀ y : Fin rngCard, (D_sub y).card = cSub := fun y =>
    compatibleTables_insert_card_eq hRng cache x hNone y y₀
  have hAppSum : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
    intro a b; induction a with
    | nil => simp [listSumNat]
    | cons u us ih => simp [listSumNat, ih, Nat.add_assoc]
  -- Partition `D_base.vals` by `y = H x`: for any `g : (Fin domCard → Fin rngCard) → Nat`,
  -- `D_base.mass g = ∑_{y : Fin rngCard} (D_sub y).mass g`!
  -- Prove directly by summing over `(allFinTables rngCard domCard)` via indicator matching!
  have hPartitionMass : ∀ g : (Fin domCard → Fin rngCard) → Nat,
      D_base.mass g = listSumNat ((finRange rngCard).map fun y => (D_sub y).mass g) := by
    intro g
    unfold SampleDist.mass
    rw [compatibleTablesDist_vals]
    have hSubVals : ∀ y : Fin rngCard,
        (D_sub y).vals = (allFinTables rngCard domCard).filter (cacheMatches (cache.insert x y)) :=
      fun y => compatibleTablesDist_vals domCard rngCard hRng (cache.insert x y)
    have hMapSub :
        ((finRange rngCard).map fun y => listSumNat ((D_sub y).vals.map g)) =
        (finRange rngCard).map fun y =>
          listSumNat (((allFinTables rngCard domCard).filter (cacheMatches (cache.insert x y))).map g) :=
      List.map_congr_left fun y _ => by rw [hSubVals y]
    rw [hMapSub]
    have hFilterAsInd : ∀ (p : (Fin domCard → Fin rngCard) → Bool)
        (l : List (Fin domCard → Fin rngCard)),
        listSumNat ((l.filter p).map g) =
          listSumNat (l.map fun H => if p H then g H else 0) := by
      intro p l
      induction l with
      | nil => rfl
      | cons H rest ih =>
        simp only [List.filter]
        cases hp : p H <;> simp [hp, List.map_cons, listSumNat, ih]
    rw [hFilterAsInd]
    have hEachY :
        ((finRange rngCard).map fun y =>
          listSumNat (((allFinTables rngCard domCard).filter
            (cacheMatches (cache.insert x y))).map g)) =
        (finRange rngCard).map fun y =>
          listSumNat ((allFinTables rngCard domCard).map fun H =>
            if cacheMatches (cache.insert x y) H then g H else 0) := by
      refine List.map_congr_left fun y _ => hFilterAsInd _ _
    rw [hEachY, listSumNat_map_swap]
    refine congrArg listSumNat (List.map_congr_left fun H _ => ?_)
    cases hBaseMatch : cacheMatches cache H with
    | true =>
      have hm := (cacheMatches_iff cache H).mp hBaseMatch
      have hExactY : ∀ y : Fin rngCard,
          cacheMatches (cache.insert x y) H = true ↔ H x = y := by
        intro y
        rw [cacheMatches_iff]
        constructor
        · intro hIns; exact hIns x y (by simp [RoCache.insert])
        · intro hEq w z hIns
          by_cases hw : w = x
          · subst hw
            simp only [RoCache.insert, ↓reduceIte, Option.some.injEq] at hIns
            exact hEq.trans hIns
          · simp only [RoCache.insert, hw, ↓reduceIte] at hIns
            exact hm w z hIns
      have hRew :
          ((finRange rngCard).map fun y =>
            if cacheMatches (cache.insert x y) H then g H else 0) =
          (finRange rngCard).map (fun y => if H x = y then g H else 0) := by
        refine List.map_congr_left fun y _ => ?_
        by_cases hy : H x = y
        · rw [(hExactY y).mpr hy]; simp [hy]
        · cases hc : cacheMatches (cache.insert x y) H with
          | false => simp [hy]
          | true => exact False.elim (hy ((hExactY y).mp hc))
      rw [hRew, listSumNat_map_single (finRange rngCard) (nodup_finRange rngCard) (H x)
        (mem_finRange (H x)) (g H)]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine listSumNat_map_eq_zero (finRange rngCard) _ fun y _ => ?_
      cases hc : cacheMatches (cache.insert x y) H with
      | false => rfl
      | true =>
        exfalso
        have hmIns := (cacheMatches_iff _ H).mp hc
        have hmBase : cacheMatches cache H = true := by
          rw [cacheMatches_iff]
          intro w z hSome
          have hwNe : w ≠ x := fun hEq => by rw [hEq, hNone] at hSome; cases hSome
          exact hmIns w z (by simp [RoCache.insert, hwNe, hSome])
        rw [hmBase] at hBaseMatch
        cases hBaseMatch
  have hBaseCard : D_base.card = rngCard * cSub := by
    have h1 := hPartitionMass (fun _ => 1)
    rw [mass_const_local, Nat.mul_one] at h1
    have h2 : ((finRange rngCard).map fun y => (D_sub y).mass (fun _ => 1)) =
        (finRange rngCard).map (fun _ => cSub) := by
      refine List.map_congr_left fun y _ => ?_
      rw [mass_const_local, Nat.mul_one, hSubCardEq y]
    rw [h2, listSumNat_map_const, length_finRange_eq] at h1
    exact h1
  intro D_base' D_bind
  change D_base.mass obs * ((uniformFin rngCard hRng).bind D_sub).card =
    ((uniformFin rngCard hRng).bind D_sub).mass obs * D_base.card
  let P := (uniformFin rngCard hRng).period D_sub
  have hCardBind : ((uniformFin rngCard hRng).bind D_sub).card = rngCard * P := rfl
  rw [hCardBind, hBaseCard, bind_mass_local, hPartitionMass obs]
  have hValsUnif : (uniformFin rngCard hRng).vals = finRange rngCard := by
    unfold SampleDist.vals uniformFin
    exact List.map_id _
  unfold SampleDist.mass
  rw [hValsUnif]
  have hDvdSub : cSub ∣ P := by
    rw [← hSubCardEq y₀]
    exact period_dvd_local (d := uniformFin rngCard hRng) (k := D_sub)
      (by rw [hValsUnif]; exact mem_finRange y₀)
  have hCancelSub : cSub * (P / cSub) = P := Nat.mul_div_cancel' hDvdSub
  have hRewriteBind :
      ((finRange rngCard).map fun y =>
        listSumNat ((D_sub y).vals.map obs) * (P / (D_sub y).card)) =
      (finRange rngCard).map (fun y => listSumNat ((D_sub y).vals.map obs) * (P / cSub)) := by
    refine List.map_congr_left fun y _ => by rw [hSubCardEq y]
  rw [hRewriteBind, listSumNat_map_mul_right]
  let S := listSumNat ((finRange rngCard).map fun y => listSumNat ((D_sub y).vals.map obs))
  change S * (rngCard * P) = S * (P / cSub) * (rngCard * cSub)
  calc
    S * (rngCard * P) = S * rngCard * (cSub * (P / cSub)) := by rw [hCancelSub]; ac_rfl
    _ = S * (P / cSub) * (rngCard * cSub) := by ac_rfl

/-- Transfer `SampleDist.bind` across an un-`DecidableEq` outer mass equivalence! -/
private theorem sampleDist_bind_outer_mass_tv_zero {α β : Type} [DecidableEq β]
    (d₁ d₂ : SampleDist α) (k : α → SampleDist β)
    (hMass : ∀ g : α → Nat, d₁.mass g * d₂.card = d₂.mass g * d₁.card)
    (hSupp12 : ∀ a ∈ d₁.vals, a ∈ d₂.vals) :
    (SampleDist.tv (d₁.bind k) (d₂.bind k)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := d₁.period k
  let P2 := d₂.period k
  have hCard1 : (d₁.bind k).card = d₁.card * P1 := rfl
  have hCard2 : (d₂.bind k).card = d₂.card * P2 := rfl
  rw [hCard1, hCard2, bind_mass_local, bind_mass_local]
  let g2 : α → Nat := fun a => (k a).mass obs * (P2 / (k a).card)
  have hRow : ∀ a ∈ d₁.vals,
      ((k a).mass obs * (P1 / (k a).card)) * P2 = g2 a * P1 := by
    intro a ha1
    have ha2 := hSupp12 a ha1
    have hC1 : (k a).card * (P1 / (k a).card) = P1 := Nat.mul_div_cancel' (period_dvd_local ha1)
    have hC2 : (k a).card * (P2 / (k a).card) = P2 := Nat.mul_div_cancel' (period_dvd_local ha2)
    dsimp only [g2]
    calc
      ((k a).mass obs * (P1 / (k a).card)) * P2
          = (k a).mass obs * (P1 / (k a).card) * ((k a).card * (P2 / (k a).card)) := by rw [hC2]
      _ = ((k a).mass obs * (P2 / (k a).card)) * ((k a).card * (P1 / (k a).card)) := by ac_rfl
      _ = ((k a).mass obs * (P2 / (k a).card)) * P1 := by rw [hC1]
  have hD1 :
      d₁.mass (fun a => (k a).mass obs * (P1 / (k a).card)) * P2 = d₁.mass g2 * P1 := by
    unfold SampleDist.mass
    rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact congrArg listSumNat (List.map_congr_left hRow)
  calc
    d₁.mass (fun a => (k a).mass obs * (P1 / (k a).card)) * (d₂.card * P2)
        = (d₁.mass (fun a => (k a).mass obs * (P1 / (k a).card)) * P2) * d₂.card := by ac_rfl
    _ = (d₁.mass g2 * d₂.card) * P1 := by rw [hD1]; ac_rfl
    _ = (d₂.mass g2 * d₁.card) * P1 := by rw [hMass g2]
    _ = d₂.mass g2 * (d₁.card * P1) := by ac_rfl

/-- **Exact Lazy-Caching vs. Eager-Table Random-Oracle Equivalence (`lazyRo_eq_eagerRo_tv_zero`):**
For **every** finite-domain/range random-oracle signature `(Fin domCard, Fin rngCard)` (`0 < rngCard`)
and **every** computation tree `c : OracleComp (RoIn domCard) (RoOut domCard rngCard) α`,
running `c` against the stateful on-the-fly lazy-caching handler `lazyRoHandler` produces the
**exact same output distribution** (`(SampleDist.tv ...).num = 0`) as pre-sampling a uniform full
function table `Fin domCard → Fin rngCard` in `eagerRoHandler`! -/
theorem lazyRo_eq_eagerRo_tv_zero {domCard rngCard : Nat} (hRng : 0 < rngCard)
    {α : Type} [DecidableEq α]
    (c : OracleComp (RoIn domCard) (RoOut domCard rngCard) α) :
    (SampleDist.tv
      ((lazyRoHandler domCard rngCard hRng).evalDist c)
      ((eagerRoHandler domCard rngCard hRng).evalDist c)).num = 0 := by
  let H_lazy := lazyRoHandler domCard rngCard hRng
  let H_eager := eagerRoHandler domCard rngCard hRng
  have hCond : ∀ (t : OracleComp (RoIn domCard) (RoOut domCard rngCard) α)
      (cache : RoCache domCard rngCard),
      (SampleDist.tv
        ((H_lazy.evalFrom cache t).map Prod.snd)
        (((compatibleTablesDist domCard rngCard hRng cache).bind
          (fun H => H_eager.evalFrom H t)).map Prod.snd)).num = 0 := by
    intro t
    induction t with
    | pure a =>
      intro cache
      rw [tv_zero_iff_forall_mass]
      intro obs
      let D_c := compatibleTablesDist domCard rngCard hRng cache
      have hCardL : ((H_lazy.evalFrom cache (.pure a)).map Prod.snd).card = 1 := rfl
      have hPerEager : D_c.period (fun H => H_eager.evalFrom H (.pure a)) = 1 :=
        period_const_one D_c _ (fun _ _ => rfl)
      have hCardR : ((D_c.bind (fun H => H_eager.evalFrom H (.pure a))).map Prod.snd).card =
          D_c.card * 1 := by
        change D_c.card * D_c.period (fun H => H_eager.evalFrom H (.pure a)) = D_c.card * 1
        rw [hPerEager]
      rw [hCardL, hCardR, mass_map_local, mass_map_local, bind_mass_local, hPerEager]
      have hPureCard : ∀ {γ : Type} (z : γ), (SampleDist.pure z).card = 1 := fun _ => rfl
      dsimp only [D_c, H_lazy, lazyRoHandler, H_eager, eagerRoHandler] at *
      simp only [OracleHandler.evalFrom, hPureCard, Nat.div_one, Nat.mul_one]
      have hPureEach :
          ((compatibleTablesDist domCard rngCard hRng cache).mass fun H =>
            (SampleDist.pure (H, a)).mass (fun p => obs p.2)) =
          (compatibleTablesDist domCard rngCard hRng cache).mass (fun _ => obs a) := by
        unfold SampleDist.mass
        refine congrArg listSumNat (List.map_congr_left fun H _ => ?_)
        simp [SampleDist.pure, SampleDist.vals, finRange, listSumNat]
      rw [hPureEach, mass_const_local]
      have hL : (SampleDist.pure (cache, a)).mass (fun p => obs p.2) = obs a := by
        simp [SampleDist.mass, SampleDist.pure, SampleDist.vals, finRange, listSumNat]
      rw [hL, Nat.mul_comm]
    | query x cont ih =>
      intro cache
      let D_c := compatibleTablesDist domCard rngCard hRng cache
      have hEagerStep : ∀ H : Fin domCard → Fin rngCard,
          (SampleDist.tv
            ((H_eager.evalFrom H (.query x cont)).map Prod.snd)
            ((H_eager.evalFrom H (cont (H x))).map Prod.snd)).num = 0 := by
        intro H
        simp only [OracleHandler.evalFrom, H_eager, eagerRoHandler]
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        exact sampleDist_pure_bind_tv_zero (H, H x)
          (fun p => (H_eager.evalFrom p.1 (cont p.2)).map Prod.snd)
      have hRhsUnfold :
          (SampleDist.tv
            (((D_c.bind (fun H => H_eager.evalFrom H (.query x cont)))).map Prod.snd)
            (D_c.bind (fun H => (H_eager.evalFrom H (cont (H x))).map Prod.snd))).num = 0 := by
        refine tv_zero_trans (sampleDist_bind_map_tv_zero D_c _ Prod.snd) ?_
        exact sampleDist_bind_inner_congr_tv_zero D_c (fun H _ => hEagerStep H)
      refine tv_zero_trans ?_ (sampleDist_tv_zero_symm hRhsUnfold)
      cases hcx : cache x with
      | some y =>
        have hHitEq : ∀ H ∈ D_c.vals, H x = y := by
          intro H hH
          rw [compatibleTablesDist_vals] at hH
          exact (cacheMatches_iff cache H).mp (List.mem_filter.mp hH).2 x y hcx
        have hLazyHit :
            (SampleDist.tv
              ((H_lazy.evalFrom cache (.query x cont)).map Prod.snd)
              ((H_lazy.evalFrom cache (cont y)).map Prod.snd)).num = 0 := by
          simp only [OracleHandler.evalFrom, H_lazy, lazyRoHandler, hcx]
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          exact sampleDist_pure_bind_tv_zero (cache, y)
            (fun p => (H_lazy.evalFrom p.1 (cont p.2)).map Prod.snd)
        refine tv_zero_trans hLazyHit ?_
        refine tv_zero_trans (ih y cache) ?_
        refine tv_zero_trans (sampleDist_bind_map_tv_zero D_c _ Prod.snd) ?_
        refine sampleDist_bind_inner_congr_tv_zero D_c (fun H hH => ?_)
        rw [hHitEq H hH]
        exact sampleDist_tv_self _
      | none =>
        have hLazyMiss :
            (SampleDist.tv
              ((H_lazy.evalFrom cache (.query x cont)).map Prod.snd)
              ((uniformFin rngCard hRng).bind (fun y =>
                (H_lazy.evalFrom (cache.insert x y) (cont y)).map Prod.snd))).num = 0 := by
          simp only [OracleHandler.evalFrom, H_lazy, lazyRoHandler, hcx]
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          exact sampleDist_map_bind_tv_zero (uniformFin rngCard hRng)
            (fun y => (cache.insert x y, y))
            (fun p => (H_lazy.evalFrom p.1 (cont p.2)).map Prod.snd)
        refine tv_zero_trans hLazyMiss ?_
        let D_sub (y : Fin rngCard) := compatibleTablesDist domCard rngCard hRng (cache.insert x y)
        have hUseIH :
            (SampleDist.tv
              ((uniformFin rngCard hRng).bind (fun y =>
                (H_lazy.evalFrom (cache.insert x y) (cont y)).map Prod.snd))
              ((uniformFin rngCard hRng).bind (fun y =>
                ((D_sub y).bind (fun H => H_eager.evalFrom H (cont y))).map Prod.snd))).num = 0 :=
          sampleDist_bind_inner_congr_tv_zero (uniformFin rngCard hRng)
            (fun y _ => ih y (cache.insert x y))
        refine tv_zero_trans hUseIH ?_
        have hPushMap :
            (SampleDist.tv
              ((uniformFin rngCard hRng).bind (fun y =>
                ((D_sub y).bind (fun H => H_eager.evalFrom H (cont y))).map Prod.snd))
              ((uniformFin rngCard hRng).bind (fun y =>
                (D_sub y).bind (fun H => (H_eager.evalFrom H (cont (H x))).map Prod.snd)))).num = 0 := by
          refine sampleDist_bind_inner_congr_tv_zero (uniformFin rngCard hRng) (fun y _ => ?_)
          refine tv_zero_trans (sampleDist_bind_map_tv_zero (D_sub y) _ Prod.snd) ?_
          refine sampleDist_bind_inner_congr_tv_zero (D_sub y) (fun H hH => ?_)
          have hHxEq : H x = y := by
            rw [compatibleTablesDist_vals] at hH
            exact (cacheMatches_iff _ H).mp (List.mem_filter.mp hH).2 x y (by simp [RoCache.insert])
          rw [hHxEq]
          exact sampleDist_tv_self _
        refine tv_zero_trans hPushMap ?_
        refine tv_zero_trans
          (sampleDist_tv_zero_symm
            (sampleDist_bind_assoc_tv_zero (uniformFin rngCard hRng) D_sub
              (fun H => (H_eager.evalFrom H (cont (H x))).map Prod.snd))) ?_
        apply sampleDist_tv_zero_symm
        refine sampleDist_bind_outer_mass_tv_zero D_c ((uniformFin rngCard hRng).bind D_sub)
          (fun H => (H_eager.evalFrom H (cont (H x))).map Prod.snd)
          (lazy_step_partition_mass hRng cache x hcx) ?_
        intro H hH
        rw [compatibleTablesDist_vals] at hH
        have hm := (cacheMatches_iff cache H).mp (List.mem_filter.mp hH).2
        have hValsUnif : (uniformFin rngCard hRng).vals = finRange rngCard := List.map_id _
        have hHInSub : H ∈ (D_sub (H x)).vals := by
          rw [compatibleTablesDist_vals]
          refine List.mem_filter.mpr ⟨mem_allFinTables rngCard H, (cacheMatches_iff _ H).mpr ?_⟩
          intro w z hIns
          by_cases hw : w = x
          · subst hw
            simp only [RoCache.insert, ↓reduceIte, Option.some.injEq] at hIns
            exact hIns
          · simp only [RoCache.insert, hw, ↓reduceIte] at hIns
            exact hm w z hIns
        exact mem_bind_vals (a := H x) (by rw [hValsUnif]; exact mem_finRange (H x)) hHInSub
  -- Specialize `hCond c (fun _ => none)`:
  have hEmpty := hCond c (fun _ => none)
  -- Left-hand side: `H_lazy.evalDist c = ((pure empty).bind (H_lazy.evalFrom · c)).map Prod.snd`
  have hLhsEq :
      (SampleDist.tv (H_lazy.evalDist c) ((H_lazy.evalFrom (fun _ => none) c).map Prod.snd)).num = 0 := by
    unfold OracleHandler.evalDist
    dsimp only [H_lazy, lazyRoHandler]
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    exact sampleDist_pure_bind_tv_zero (fun _ : Fin domCard => (none : Option (Fin rngCard)))
      (fun st => (H_lazy.evalFrom st c).map Prod.snd)
  -- Right-hand side: for `cache = fun _ => none`, `compatibleTablesDist` has `filter (fun _ => true) = allFinTables`,
  -- which is definitionally identical in `.vals` and `.card` to `H_eager.initDist`!
  have hEmptyFilter :
      (allFinTables rngCard domCard).filter (cacheMatches (fun _ : Fin domCard => (none : Option (Fin rngCard)))) =
        allFinTables rngCard domCard := by
    rw [List.filter_eq_self]
    intro H _
    rw [cacheMatches_iff]
    intro _ _ h; cases h
  have hRhsEq :
      (SampleDist.tv
        (((compatibleTablesDist domCard rngCard hRng (fun _ => none)).bind
          (fun H => H_eager.evalFrom H c)).map Prod.snd)
        (H_eager.evalDist c)).num = 0 := by
    unfold OracleHandler.evalDist
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero _ _ Prod.snd))
    refine sampleDist_bind_outer_mass_tv_zero
      (compatibleTablesDist domCard rngCard hRng (fun _ => none))
      H_eager.initDist
      (fun H => (H_eager.evalFrom H c).map Prod.snd) ?_ ?_
    · intro g
      unfold SampleDist.mass
      rw [compatibleTablesDist_vals, hEmptyFilter]
      dsimp only [H_eager, eagerRoHandler, SampleDist.vals]
      rw [get_finRange_map]
      have hCardEq : (compatibleTablesDist domCard rngCard hRng (fun _ => none)).card =
          (allFinTables rngCard domCard).length := by
        dsimp only [compatibleTablesDist]
        rw [hEmptyFilter]
      rw [hCardEq]
    · intro H hH
      dsimp only [H_eager, eagerRoHandler, SampleDist.vals]
      rw [get_finRange_map]
      exact mem_allFinTables rngCard H
  exact tv_zero_trans hLhsEq (tv_zero_trans hEmpty hRhsEq)

/-! ### 1.5 Budgeted Game-Hopping & Reduction Emulation (`OracleEmulates`) -/

/-- Multiplicative query-amplification bound `(amp : Nat)` of an `OracleSim`: every simulated query
`S.simQuery sSt op` makes at most `amp` inner queries (`WithinTotalQueries amp`). -/
@[expose] def SimWithinAmp {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (amp : Nat) (S : OracleSim I_A O_A I_B O_B) : Prop :=
  ∀ (sSt : S.SimState) (op : I_A), WithinTotalQueries amp (S.simQuery sSt op)

theorem simWithinAmp_id (I : Type) (O : I → Type) : SimWithinAmp 1 (OracleSim.id I O) := by
  intro _ op
  exact .query op _ (fun _ => .pure 0 _)

/-- Budgets add under sequential composition: `q₁` queries followed by at most `q₂` more. -/
theorem withinTotalQueries_bind {I : Type} {O : I → Type} {α β : Type}
    {q₁ q₂ : Nat} {c : OracleComp I O α} {k : α → OracleComp I O β}
    (hc : WithinTotalQueries q₁ c) (hk : ∀ a, WithinTotalQueries q₂ (k a)) :
    WithinTotalQueries (q₁ + q₂) (c.bind k) := by
  induction hc with
  | pure n a =>
    simp only [OracleComp.bind]
    exact withinTotalQueries_mono (hk a) (Nat.le_add_left q₂ n)
  | @query n op cont _ ih =>
    have hEq : n + 1 + q₂ = n + q₂ + 1 := by omega
    rw [hEq]
    exact .query op (fun r => (cont r).bind k) ih

theorem translateFrom_withinTotalQueries {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} {amp q : Nat} {S : OracleSim I_A O_A I_B O_B}
    (hAmp : SimWithinAmp amp S) :
    ∀ {c : OracleComp I_A O_A α}, WithinTotalQueries q c →
      ∀ sSt : S.SimState, WithinTotalQueries (q * amp) (S.translateFrom sSt c) := by
  intro c hc
  induction hc with
  | pure n a =>
    intro sSt
    exact .pure (n * amp) (sSt, a)
  | @query n op cont _ ih =>
    intro sSt
    simp only [OracleSim.translateFrom]
    have hEq : (n + 1) * amp = amp + n * amp := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hEq]
    exact withinTotalQueries_bind (hAmp sSt op) (fun p => ih p.2 p.1)

theorem simWithinAmp_comp {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    {amp₁ amp₂ : Nat}
    {S₁ : OracleSim I_A O_A I_B O_B} {S₂ : OracleSim I_B O_B I_C O_C}
    (h₁ : SimWithinAmp amp₁ S₁) (h₂ : SimWithinAmp amp₂ S₂) :
    SimWithinAmp (amp₁ * amp₂) (S₁.comp S₂) := by
  rintro ⟨s₁, s₂⟩ op
  simp only [OracleSim.comp, OracleComp.map]
  have hTr := translateFrom_withinTotalQueries h₂ (h₁ s₁ op) s₂
  have hBind := withinTotalQueries_bind hTr (fun p => .pure 0 ((p.2.1, p.1), p.2.2))
  simpa using hBind

/-- Fundamental `evalFrom` functoriality law: `H.evalFrom` commutes with `OracleComp.map` on the
output projection (`0` TV distance, zero `[DecidableEq H.State]` needed!). -/
theorem evalFrom_map_snd_tv_zero {I : Type} {O : I → Type} {α β : Type} [DecidableEq β]
    (H : OracleHandler I O) (f : α → β) :
    ∀ (c : OracleComp I O α) (st : H.State),
      (SampleDist.tv
        ((H.evalFrom st (c.map f)).map Prod.snd)
        ((H.evalFrom st c).map (fun p => f p.2))).num = 0
  | .pure a, st => sampleDist_tv_self (SampleDist.pure (f a))
  | .query op cont, st => by
    simp only [OracleComp.map, OracleComp.bind, OracleHandler.evalFrom]
    refine tv_zero_trans
      (sampleDist_bind_map_tv_zero (H.handle st op)
        (fun p => H.evalFrom p.1 ((cont p.2).bind (fun a => .pure (f a)))) Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm
        (sampleDist_bind_map_tv_zero (H.handle st op)
          (fun p => H.evalFrom p.1 (cont p.2)) (fun p : H.State × α => f p.2)))
    exact sampleDist_bind_inner_congr_tv_zero (H.handle st op)
      (fun p _ => evalFrom_map_snd_tv_zero H f (cont p.2) p.1)

/-- `evalFrom` bind-projection law (zero `[DecidableEq H.State]` needed!). -/
theorem evalFrom_bind_snd_tv_zero {I : Type} {O : I → Type} {α β : Type} [DecidableEq β]
    (H : OracleHandler I O)
    (m : OracleComp I O α) (k : α → OracleComp I O β) :
    ∀ (st : H.State),
      (SampleDist.tv
        ((H.evalFrom st (m.bind k)).map Prod.snd)
        ((H.evalFrom st m).bind (fun p => (H.evalFrom p.1 (k p.2)).map Prod.snd))).num = 0 := by
  induction m with
  | pure x =>
    intro st
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    exact sampleDist_tv_zero_symm
      (sampleDist_pure_bind_tv_zero (st, x)
        (fun p => (H.evalFrom p.1 (k p.2)).map Prod.snd))
  | query opB kB ihB =>
    intro st
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    refine tv_zero_trans (sampleDist_bind_map_tv_zero (H.handle st opB) _ Prod.snd) ?_
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero (H.handle st opB) (fun p _ => ihB p.2 p.1)) ?_
    exact sampleDist_tv_zero_symm
      (sampleDist_bind_assoc_tv_zero (H.handle st opB)
        (fun p => H.evalFrom p.1 (kB p.2))
        (fun q => (H.evalFrom q.1 (k q.2)).map Prod.snd))

/-- Fundamental Reduction Identity (`wrap_evalFrom_tv_zero`):
Evaluating an adversary tree `Adv : OracleComp I_A O_A α` against the wrapped handler `S.wrap H_B`
produces the **exact same `SampleDist α`** (`(SampleDist.tv ...).num = 0`) as syntactically
translating `Adv` into `OracleComp I_B O_B α` via `S.translateFrom` and running it against `H_B`! -/
theorem wrap_evalFrom_tv_zero {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B) :
    ∀ (c : OracleComp I_A O_A α) (sSt : S.SimState) (bSt : H_B.State),
      (SampleDist.tv
        (((S.wrap H_B).evalFrom (sSt, bSt) c).map Prod.snd)
        ((H_B.evalFrom bSt (S.translateFrom sSt c)).map (fun p => p.2.2))).num = 0
  | .pure a, sSt, bSt => sampleDist_tv_self (SampleDist.pure a)
  | .query op cont, sSt, bSt => by
    have hEvL : (S.wrap H_B).evalFrom (sSt, bSt) (.query op cont) =
        ((H_B.evalFrom bSt (S.simQuery sSt op)).map
          (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).bind
            (fun p => (S.wrap H_B).evalFrom p.1 (cont p.2)) := rfl
    have hEvR : S.translateFrom sSt (.query op cont) =
        (S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2)) := rfl
    rw [hEvL, hEvR]
    apply tv_zero_trans
    · apply sampleDist_bind_map_tv_zero
    apply tv_zero_trans
    · apply sampleDist_map_bind_tv_zero
    apply tv_zero_trans
    · refine sampleDist_bind_inner_congr_tv_zero (H_B.evalFrom bSt (S.simQuery sSt op))
        (k₂ := fun q => (H_B.evalFrom q.1 (S.translateFrom q.2.1 (cont q.2.2))).map (fun p => p.2.2))
        (fun ⟨bSt', sSt', out⟩ _ => ?_)
      dsimp only
      exact wrap_evalFrom_tv_zero S H_B (cont out) sSt' bSt'
    have hCompMap :
        (S.simQuery sSt op).bind (fun p => (S.translateFrom p.1 (cont p.2)).map Prod.snd) =
        ((S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))).map Prod.snd := by
      unfold OracleComp.map
      rw [OracleComp.bind_assoc]
    have hBindSnd := evalFrom_bind_snd_tv_zero H_B (S.simQuery sSt op)
      (fun p => (S.translateFrom p.1 (cont p.2)).map Prod.snd) bSt
    have hInnerMap :
        (SampleDist.tv
          ((H_B.evalFrom bSt (S.simQuery sSt op)).bind (fun q =>
            (H_B.evalFrom q.1 (S.translateFrom q.2.1 (cont q.2.2))).map (fun p => p.2.2)))
          ((H_B.evalFrom bSt (S.simQuery sSt op)).bind (fun q =>
            (H_B.evalFrom q.1 ((S.translateFrom q.2.1 (cont q.2.2)).map Prod.snd)).map Prod.snd))).num = 0 :=
      sampleDist_bind_inner_congr_tv_zero (H_B.evalFrom bSt (S.simQuery sSt op))
        (fun q _ => sampleDist_tv_zero_symm
          (evalFrom_map_snd_tv_zero H_B Prod.snd (S.translateFrom q.2.1 (cont q.2.2)) q.1))
    refine tv_zero_trans hInnerMap ?_
    refine tv_zero_trans (sampleDist_tv_zero_symm hBindSnd) ?_
    rw [hCompMap]
    exact evalFrom_map_snd_tv_zero H_B Prod.snd
      ((S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))) bSt

/-- Product-initialization mass transfer without `[DecidableEq]`:
`(d₁.product d₂).bind k` has `0` TV distance to `d₁.bind (fun a => d₂.bind (fun b => k (a, b)))`! -/
theorem sampleDist_product_bind_tv_zero {α β γ : Type} [DecidableEq γ]
    (d₁ : SampleDist α) (d₂ : SampleDist β) (k : α × β → SampleDist γ) :
    (SampleDist.tv
      ((d₁.product d₂).bind k)
      (d₁.bind (fun a => d₂.bind (fun b => k (a, b))))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P_prod := (d₁.product d₂).period k
  let P_b := fun a => d₂.period (fun b => k (a, b))
  let P_a := d₁.period (fun a => d₂.bind (fun b => k (a, b)))
  have hCardL : ((d₁.product d₂).bind k).card = d₁.card * d₂.card * P_prod := rfl
  have hCardR : (d₁.bind (fun a => d₂.bind (fun b => k (a, b)))).card = d₁.card * P_a := rfl
  rw [hCardL, hCardR, bind_mass_local, bind_mass_local, product_mass_local]
  have hInProd : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (a, b) ∈ (d₁.product d₂).vals :=
    fun _ ha _ hb => mem_product_vals ha hb
  have hLhsExp :
      d₁.mass (fun x => d₂.mass (fun y => (k (x, y)).mass obs * (P_prod / (k (x, y)).card))) =
      listSumNat (d₁.vals.map fun a =>
        listSumNat (d₂.vals.map fun b => (k (a, b)).mass obs * (P_prod / (k (a, b)).card))) := rfl
  have hRhsExp :
      d₁.mass (fun a => (d₂.bind (fun b => k (a, b))).mass obs * (P_a / (d₂.bind (fun b => k (a, b))).card)) =
      listSumNat (d₁.vals.map fun a =>
        listSumNat (d₂.vals.map fun b => (k (a, b)).mass obs * (P_b a / (k (a, b)).card)) *
          (P_a / (d₂.card * P_b a))) := by
    unfold SampleDist.mass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    have hInner := bind_mass_local d₂ (fun b => k (a, b)) obs
    have hCardB : (d₂.bind (fun b => k (a, b))).card = d₂.card * P_b a := rfl
    rw [hCardB]
    exact congrArg (· * (P_a / (d₂.card * P_b a))) hInner
  change d₁.mass (fun x => d₂.mass (fun y => (k (x, y)).mass obs * (P_prod / (k (x, y)).card))) *
      (d₁.card * P_a) =
    d₁.mass (fun a => (d₂.bind (fun b => k (a, b))).mass obs * (P_a / (d₂.bind (fun b => k (a, b))).card)) *
      (d₁.card * d₂.card * P_prod)
  rw [hLhsExp, hRhsExp, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hDvdProd : (k (a, b)).card ∣ P_prod := period_dvd_local (hInProd a ha b hb)
  have hDvdB : (k (a, b)).card ∣ P_b a := period_dvd_local hb
  have hCardBindB : (d₂.bind (fun b' => k (a, b'))).card = d₂.card * P_b a := rfl
  have hDvdA : (d₂.card * P_b a) ∣ P_a := by
    rw [← hCardBindB]
    exact period_dvd_local ha
  have hCProd : (k (a, b)).card * (P_prod / (k (a, b)).card) = P_prod := Nat.mul_div_cancel' hDvdProd
  have hCB : (k (a, b)).card * (P_b a / (k (a, b)).card) = P_b a := Nat.mul_div_cancel' hDvdB
  have hCA : (d₂.card * P_b a) * (P_a / (d₂.card * P_b a)) = P_a := Nat.mul_div_cancel' hDvdA
  apply Nat.eq_of_mul_eq_mul_right (k (a, b)).cardPos
  let M_k := (k (a, b)).mass obs
  change M_k * (P_prod / (k (a, b)).card) * (d₁.card * P_a) * (k (a, b)).card =
    M_k * (P_b a / (k (a, b)).card) * (P_a / (d₂.card * P_b a)) * (d₁.card * d₂.card * P_prod) * (k (a, b)).card
  have hL :
      M_k * (P_prod / (k (a, b)).card) * (d₁.card * P_a) * (k (a, b)).card =
      M_k * d₁.card * P_prod * P_a := by
    calc
      _ = M_k * d₁.card * ((k (a, b)).card * (P_prod / (k (a, b)).card)) * P_a := by ac_rfl
      _ = M_k * d₁.card * P_prod * P_a := by rw [hCProd]
  have hR :
      M_k * (P_b a / (k (a, b)).card) * (P_a / (d₂.card * P_b a)) *
        (d₁.card * d₂.card * P_prod) * (k (a, b)).card =
      M_k * d₁.card * P_prod * P_a := by
    calc
      _ = M_k * d₁.card * P_prod *
          ((d₂.card * ((k (a, b)).card * (P_b a / (k (a, b)).card))) * (P_a / (d₂.card * P_b a))) := by ac_rfl
      _ = M_k * d₁.card * P_prod * ((d₂.card * P_b a) * (P_a / (d₂.card * P_b a))) := by rw [hCB]
      _ = M_k * d₁.card * P_prod * P_a := by rw [hCA]
  rw [hL, hR]

/-- Commutativity of independent `SampleDist.bind`s (`Fubini` for `SampleDist` with `0` `[DecidableEq]`
on the outer domains!): `d₁.bind (fun a => d₂.bind (fun b => k a b))` has `0` TV distance to
`d₂.bind (fun b => d₁.bind (fun a => k a b))`! -/
theorem sampleDist_bind_comm_tv_zero {α β γ : Type} [DecidableEq γ]
    (d₁ : SampleDist α) (d₂ : SampleDist β) (k : α → β → SampleDist γ) :
    (SampleDist.tv
      (d₁.bind (fun a => d₂.bind (fun b => k a b)))
      (d₂.bind (fun b => d₁.bind (fun a => k a b)))).num = 0 := by
  refine tv_zero_trans
    (sampleDist_tv_zero_symm (sampleDist_product_bind_tv_zero d₁ d₂ (fun p => k p.1 p.2))) ?_
  refine tv_zero_trans ?_
    (sampleDist_product_bind_tv_zero d₂ d₁ (fun q => k q.2 q.1))
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P12 := (d₁.product d₂).period (fun p => k p.1 p.2)
  let P21 := (d₂.product d₁).period (fun q => k q.2 q.1)
  have hCard12 : ((d₁.product d₂).bind (fun p => k p.1 p.2)).card = d₁.card * d₂.card * P12 := rfl
  have hCard21 : ((d₂.product d₁).bind (fun q => k q.2 q.1)).card = d₂.card * d₁.card * P21 := rfl
  rw [hCard12, hCard21, bind_mass_local, bind_mass_local, product_mass_local, product_mass_local]
  have hIn12 : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (a, b) ∈ (d₁.product d₂).vals :=
    fun _ ha _ hb => mem_product_vals ha hb
  have hIn21 : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (b, a) ∈ (d₂.product d₁).vals :=
    fun _ ha _ hb => mem_product_vals hb ha
  unfold SampleDist.mass
  rw [listSumNat_map_swap d₂.vals d₁.vals]
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hC12 : (k a b).card * (P12 / (k a b).card) = P12 :=
    Nat.mul_div_cancel' (period_dvd_local (hIn12 a ha b hb))
  have hC21 : (k a b).card * (P21 / (k a b).card) = P21 :=
    Nat.mul_div_cancel' (period_dvd_local (hIn21 a ha b hb))
  apply Nat.eq_of_mul_eq_mul_right (k a b).cardPos
  let M_k := listSumNat ((k a b).vals.map obs)
  change M_k * (P12 / (k a b).card) * (d₂.card * d₁.card * P21) * (k a b).card =
    M_k * (P21 / (k a b).card) * (d₁.card * d₂.card * P12) * (k a b).card
  have hL : M_k * (P12 / (k a b).card) * (d₂.card * d₁.card * P21) * (k a b).card =
      M_k * d₁.card * d₂.card * P12 * P21 := by
    calc
      _ = M_k * d₁.card * d₂.card * ((k a b).card * (P12 / (k a b).card)) * P21 := by ac_rfl
      _ = M_k * d₁.card * d₂.card * P12 * P21 := by rw [hC12]
  have hR : M_k * (P21 / (k a b).card) * (d₁.card * d₂.card * P12) * (k a b).card =
      M_k * d₁.card * d₂.card * P12 * P21 := by
    calc
      _ = M_k * d₁.card * d₂.card * P12 * ((k a b).card * (P21 / (k a b).card)) := by ac_rfl
      _ = M_k * d₁.card * d₂.card * P12 * P21 := by rw [hC21]
  rw [hL, hR]

/-- Convexity of `SampleDist.tv` over a common outer sampling `s ← d`:
if `TV(k₁ s, k₂ s) ≤ ε` for every `s ∈ d.vals`, then `TV(d.bind k₁, d.bind k₂) ≤ ε`! -/
theorem sampleDist_tv_bind_le_of_pointwise {α β : Type} [DecidableEq β]
    (d : SampleDist α) (k₁ k₂ : α → SampleDist β) (ε : QProb)
    (hk : ∀ s ∈ d.vals, QProb.le (SampleDist.tv (k₁ s) (k₂ s)) ε) :
    QProb.le (SampleDist.tv (d.bind k₁) (d.bind k₂)) ε := by
  let D1 := d.bind k₁
  let D2 := d.bind k₂
  let P1 := d.period k₁
  let P2 := d.period k₂
  let supp := dedupList (D1.vals ++ D2.vals)
  have hNodup : VecNodup supp := nodup_dedupList _
  -- For each `x : β`, `countIn x D1.vals = ∑_{s ∈ d.vals} countIn x (k₁ s).vals * (P1 / (k₁ s).card)`!
  have hCountBind1 : ∀ x : β,
      countIn x D1.vals =
        listSumNat (d.vals.map fun s => countIn x (k₁ s).vals * (P1 / (k₁ s).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    change listSumNat (d.vals.map fun s => (k₁ s).mass (fun y => if y = x then 1 else 0) * (P1 / (k₁ s).card)) = _
    refine congrArg listSumNat (List.map_congr_left fun s _ => ?_)
    rw [mass_count_local]
  have hCountBind2 : ∀ x : β,
      countIn x D2.vals =
        listSumNat (d.vals.map fun s => countIn x (k₂ s).vals * (P2 / (k₂ s).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    change listSumNat (d.vals.map fun s => (k₂ s).mass (fun y => if y = x then 1 else 0) * (P2 / (k₂ s).card)) = _
    refine congrArg listSumNat (List.map_congr_left fun s _ => ?_)
    rw [mass_count_local]
  -- Notice `D1.card = d.card * P1` and `D2.card = d.card * P2`!
  have hCard1 : D1.card = d.card * P1 := rfl
  have hCard2 : D2.card = d.card * P2 := rfl
  -- Pointwise at each `x ∈ supp`, apply `absDiff_sum_le` across `s ∈ d.vals`!
  have hNumBound :
      (SampleDist.tv D1 D2).num ≤
        listSumNat (d.vals.map fun s =>
          d.card * (listSumNat (supp.map fun x =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))))) := by
    -- Wait: without the extra `d.card *`, let's check exact scaling!
    -- `absDiff (countIn x D1.vals * D2.card) (countIn x D2.vals * D1.card)`
    -- `= absDiff (∑_s countIn x (k₁ s).vals * (P1 / c1 s) * (d.card * P2))`
    --           `(∑_s countIn x (k₂ s).vals * (P2 / c2 s) * (d.card * P1))`
    -- `≤ ∑_s absDiff (...) (...)`!
    have h1 :
        listSumNat (supp.map fun x =>
          absDiff (countIn x D1.vals * D2.card) (countIn x D2.vals * D1.card)) ≤
        listSumNat (supp.map fun x =>
          listSumNat (d.vals.map fun s =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)))) := by
      apply listSumNat_map_le
      intro x _
      rw [hCountBind1 x, hCountBind2 x, hCard1, hCard2,
          ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
      exact absDiff_sum_le d.vals _ _
    rw [listSumNat_map_swap] at h1
    refine Nat.le_trans h1 (listSumNat_map_le d.vals _ _ fun s _ => ?_)
    exact Nat.le_mul_of_pos_left _ d.cardPos
  -- Actually, even cleaner WITHOUT multiplying by an extra `d.card`:
  have hExactNumBound :
      (SampleDist.tv D1 D2).num ≤
        listSumNat (d.vals.map fun s =>
          listSumNat (supp.map fun x =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)))) := by
    unfold SampleDist.tv
    dsimp only
    rw [← listSumNat_map_swap]
    apply listSumNat_map_le
    intro x _
    rw [hCountBind1 x, hCountBind2 x, hCard1, hCard2,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact absDiff_sum_le d.vals _ _
  -- For each `s ∈ d.vals`, notice that `(P1 / c1) * P2 = (P1 * P2) / c1`?
  -- Even better: multiply each term by `c1 * c2 = (k₁ s).card * (k₂ s).card`?
  -- Wait: `(P1 / c1) = P1 / (k₁ s).card` and `c1 ∣ P1`, `c2 ∣ P2`, so:
  -- `countIn x (k₁ s).vals * (P1 / c1) * (d.card * P2)`
  -- `= (countIn x (k₁ s).vals * c2) * (d.card * (P1 / c1) * (P2 / c2))`!!
  -- AND `countIn x (k₂ s).vals * (P2 / c2) * (d.card * P1)`
  -- `= (countIn x (k₂ s).vals * c1) * (d.card * (P1 / c1) * (P2 / c2))`!!
  -- BINGO!! `d.card * (P1 / c1) * (P2 / c2)` factors right out of `absDiff_mul_right`!!
  have hRowBound : ∀ s ∈ d.vals,
      listSumNat (supp.map fun x =>
        absDiff
          (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
          (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) * ε.den ≤
      ε.num * (2 * d.card * P1 * P2) := by
    intro s hs
    have hC1 : (k₁ s).card * (P1 / (k₁ s).card) = P1 := Nat.mul_div_cancel' (period_dvd_local hs)
    have hC2 : (k₂ s).card * (P2 / (k₂ s).card) = P2 := Nat.mul_div_cancel' (period_dvd_local hs)
    let mult := d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)
    have hTermFactor : ∀ x : β,
        absDiff
          (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
          (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)) =
        absDiff (countIn x (k₁ s).vals * (k₂ s).card) (countIn x (k₂ s).vals * (k₁ s).card) * mult := by
      intro x
      rw [← absDiff_mul_right]
      congr 1
      · dsimp only [mult]
        calc
          countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2)
              = countIn x (k₁ s).vals * (P1 / (k₁ s).card) *
                  (d.card * ((k₂ s).card * (P2 / (k₂ s).card))) := by rw [hC2]
          _ = countIn x (k₁ s).vals * (k₂ s).card *
                (d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)) := by ac_rfl
      · dsimp only [mult]
        calc
          countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)
              = countIn x (k₂ s).vals * (P2 / (k₂ s).card) *
                  (d.card * ((k₁ s).card * (P1 / (k₁ s).card))) := by rw [hC1]
          _ = countIn x (k₂ s).vals * (k₁ s).card *
                (d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)) := by ac_rfl
    have hSumEq :
        listSumNat (supp.map fun x =>
          absDiff
            (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
            (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) =
        (SampleDist.tv (k₁ s) (k₂ s)).num * mult := by
      have hMap :
          (supp.map fun x =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) =
          supp.map (fun x =>
            absDiff (countIn x (k₁ s).vals * (k₂ s).card) (countIn x (k₂ s).vals * (k₁ s).card) * mult) :=
        List.map_congr_left fun x _ => hTermFactor x
      rw [hMap, listSumNat_map_mul_right]
      congr 1
      -- Show `supp` covers `(k₁ s).vals` and `(k₂ s).vals`!
      have hInSupp1 : ∀ x ∈ (k₁ s).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_left _ (mem_bind_vals hs hx))
      have hInSupp2 : ∀ x ∈ (k₂ s).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_right _ (mem_bind_vals hs hx))
      apply listSumNat_map_eq_of_support _ supp (dedupList ((k₁ s).vals ++ (k₂ s).vals))
        hNodup (nodup_dedupList _)
      intro x hne
      have hMem12 : x ∈ (k₁ s).vals ∨ x ∈ (k₂ s).vals := by
        by_cases h1 : x ∈ (k₁ s).vals
        · exact Or.inl h1
        · by_cases h2 : x ∈ (k₂ s).vals
          · exact Or.inr h2
          · exfalso
            rw [countIn_eq_zero_of_not_mem x h1, countIn_eq_zero_of_not_mem x h2] at hne
            simp [absDiff] at hne
      rcases hMem12 with hx1 | hx2
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx1),
               fun _ => hInSupp1 x hx1⟩
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx2),
               fun _ => hInSupp2 x hx2⟩
    rw [hSumEq]
    have hKs := hk s hs
    unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hKs
    have hDenKs : (SampleDist.tv (k₁ s) (k₂ s)).den = 2 * (k₁ s).card * (k₂ s).card := rfl
    rw [hDenKs] at hKs
    have hScaled := Nat.mul_le_mul_right mult hKs
    calc
      (SampleDist.tv (k₁ s) (k₂ s)).num * mult * ε.den
          = (SampleDist.tv (k₁ s) (k₂ s)).num * ε.den * mult := by ac_rfl
      _ ≤ ε.num * (2 * (k₁ s).card * (k₂ s).card) * mult := hScaled
      _ = ε.num * (2 * d.card * ((k₁ s).card * (P1 / (k₁ s).card)) *
            ((k₂ s).card * (P2 / (k₂ s).card))) := by dsimp only [mult]; ac_rfl
      _ = ε.num * (2 * d.card * P1 * P2) := by rw [hC1, hC2]
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le
  have hDenD : (SampleDist.tv D1 D2).den = 2 * (d.card * P1) * (d.card * P2) := rfl
  rw [hDenD]
  have hStep1 := Nat.mul_le_mul_right ε.den hExactNumBound
  rw [← listSumNat_map_mul_right] at hStep1
  have hStep2 := Nat.le_trans hStep1
    (listSumNat_map_le d.vals _ (fun _ => ε.num * (2 * d.card * P1 * P2)) hRowBound)
  rw [listSumNat_map_const] at hStep2
  have hLenD : d.vals.length = d.card := by
    rw [SampleDist.vals, List.length_map, length_finRange_eq]
  rw [hLenD] at hStep2
  refine Nat.le_trans hStep2 (Nat.le_of_eq ?_)
  ac_rfl

/-- Top-level Reduction Identity (`wrap_evalDist_tv_zero`):
Running `c` against `S.wrap H_B` has `0` TV distance to sampling `sSt ← S.initSim` and running
`S.translateFrom sSt c` (projected to `Prod.snd`) against `H_B`! -/
theorem wrap_evalDist_tv_zero {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B)
    (c : OracleComp I_A O_A α) :
    (SampleDist.tv
      ((S.wrap H_B).evalDist c)
      (S.initSim.bind (fun sSt => H_B.evalDist ((S.translateFrom sSt c).map Prod.snd)))).num = 0 := by
  unfold OracleHandler.evalDist
  dsimp only [OracleSim.wrap]
  refine tv_zero_trans (sampleDist_bind_map_tv_zero (S.initSim.product H_B.initDist) _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_product_bind_tv_zero S.initSim H_B.initDist _) ?_
  refine sampleDist_bind_inner_congr_tv_zero S.initSim (fun sSt _ => ?_)
  refine tv_zero_trans ?_
    (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero H_B.initDist _ Prod.snd))
  refine sampleDist_bind_inner_congr_tv_zero H_B.initDist (fun bSt _ => ?_)
  refine tv_zero_trans (wrap_evalFrom_tv_zero S H_B c sSt bSt) ?_
  exact sampleDist_tv_zero_symm (evalFrom_map_snd_tv_zero H_B Prod.snd (S.translateFrom sSt c) bSt)

/-- **Budgeted Oracle Emulation (`OracleEmulates`):**
Under deprecated-assumption policy `deprecated`, real handler `H₁ : OracleHandler I_A O_A`
emulates ideal handler `H₂ : OracleHandler I_B O_B` via simulator `S : OracleSim I_A O_A I_B O_B`
at query budget `qMax : Nat` within exact rational advantage `ε : QProb` under assumption cone
`cone` iff:
1. `ConeActive deprecated cone` (every cryptographic assumption in `cone` is active), and
2. For **every** syntax-tree adversary `Adv : OracleComp I_A O_A Bool` obeying
   **`WithinTotalQueries qMax Adv`**,
   `TV(H₁.evalDist Adv, (S.wrap H₂).evalDist Adv) ≤ ε`!

The simulator `S` is a parameter of the relation, not an existential. The statement is that
`H₁` is indistinguishable from `S.wrap H₂`, and it means what `S` makes it mean: a simulator can
answer from its own state without consulting `H₂`, so `S` is read before the bound is
(`OracleSim.id` in the seeded random-oracle theorems below). Adversaries return a `Bool`; a
view-valued tree followed by a decidable test of its view is such an adversary, with the same
budget.

Why unbounded state enumeration is structurally impossible: `Adv` is a finite query syntax tree
bounded by `WithinTotalQueries qMax Adv`; it receives only the responses `O_A op` emitted by
`H₁.handle` / `(S.wrap H₂).handle`, never a Lean function pointer to `H₁.State` or unbounded
query depth! -/
@[expose] def OracleEmulates {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (deprecated : List CryptoPrimitiveTag)
    (qMax : Nat)
    (H₁ : OracleHandler I_A O_A) (H₂ : OracleHandler I_B O_B)
    (S : OracleSim I_A O_A I_B O_B) (ε : QProb)
    (cone : List CryptoPrimitiveTag) : Prop :=
  ConeActive deprecated cone ∧
  ∀ (Adv : OracleComp I_A O_A Bool),
    WithinTotalQueries qMax Adv →
    QProb.le (SampleDist.tv (H₁.evalDist Adv) ((S.wrap H₂).evalDist Adv)) ε

/-- Associativity of simulator wrapping: `(S₁.wrap (S₂.wrap H₃)).evalDist c` has `0` TV distance
to `((S₁.comp S₂).wrap H₃).evalDist c`! -/
private theorem translateFrom_bind {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α β : Type} (S : OracleSim I_A O_A I_B O_B) :
    (m : OracleComp I_A O_A α) → (k : α → OracleComp I_A O_A β) → (sSt : S.SimState) →
      S.translateFrom sSt (m.bind k) =
        (S.translateFrom sSt m).bind (fun p => S.translateFrom p.1 (k p.2))
  | .pure a, k, sSt => rfl
  | .query op cont, k, sSt => by
    simp only [OracleComp.bind, OracleSim.translateFrom, OracleComp.bind_assoc]
    exact congrArg ((S.simQuery sSt op).bind) (funext fun p => translateFrom_bind S (cont p.2) k p.1)

private theorem translateFrom_comp_eq {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type} {α : Type}
    (S₁ : OracleSim I_A O_A I_B O_B) (S₂ : OracleSim I_B O_B I_C O_C) :
    (c : OracleComp I_A O_A α) → (s₁ : S₁.SimState) → (s₂ : S₂.SimState) →
      ((S₁.comp S₂).translateFrom (s₁, s₂) c).map Prod.snd =
        (S₂.translateFrom s₂ ((S₁.translateFrom s₁ c).map Prod.snd)).map Prod.snd
  | .pure a, s₁, s₂ => rfl
  | .query op cont, s₁, s₂ => by
    have hMapPure : ∀ {γ : Type} (p : S₁.SimState × γ) (s₂' : S₂.SimState),
        (S₂.translateFrom s₂' (OracleComp.pure p.2)).bind (fun q => OracleComp.pure q.2) =
          OracleComp.pure p.2 := fun _ _ => rfl
    change (((S₁.comp S₂).simQuery (s₁, s₂) op).bind (fun p => (S₁.comp S₂).translateFrom p.1 (cont p.2))).map Prod.snd =
      (S₂.translateFrom s₂ (((S₁.simQuery s₁ op).bind (fun p => S₁.translateFrom p.1 (cont p.2))).map Prod.snd)).map Prod.snd
    unfold OracleComp.map
    dsimp only [OracleSim.comp]
    unfold OracleComp.map
    simp only [OracleComp.bind_assoc, translateFrom_bind, OracleComp.pure_bind]
    refine congrArg ((S₂.translateFrom s₂ (S₁.simQuery s₁ op)).bind) (funext fun ⟨s₂', s₁', out⟩ => ?_)
    have hIH := translateFrom_comp_eq S₁ S₂ (cont out) s₁' s₂'
    unfold OracleComp.map at hIH
    dsimp only [OracleSim.comp] at hIH
    unfold OracleComp.map at hIH
    dsimp only
    rw [hIH, translateFrom_bind, OracleComp.bind_assoc]

/-- **Budgeted Reduction Transitivity (`oracleEmulates_trans`):**
If `H₁` emulates `H₂` via `S₁` (with query amplification `SimWithinAmp amp₁ S₁`) at budget `qMax`
within advantage `ε₁` under cone `C₁`, and `H₂` emulates `H₃` via `S₂` at the amplified budget
`qMax * amp₁` within advantage `ε₂` under cone `C₂`, then `H₁` emulates `H₃` via `S₁.comp S₂` at
budget `qMax` within advantage **`ε₁ + ε₂`** under assumption cone **`C₁ ++ C₂`**! -/
theorem oracleEmulates_trans {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    {deprecated : List CryptoPrimitiveTag}
    {qMax amp₁ : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B} {H₃ : OracleHandler I_C O_C}
    {S₁ : OracleSim I_A O_A I_B O_B} {S₂ : OracleSim I_B O_B I_C O_C}
    {ε₁ ε₂ : QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (hAmp₁ : SimWithinAmp amp₁ S₁)
    (h₁ : OracleEmulates deprecated qMax H₁ H₂ S₁ ε₁ C₁)
    (h₂ : OracleEmulates deprecated (qMax * amp₁) H₂ H₃ S₂ ε₂ C₂) :
    OracleEmulates deprecated qMax H₁ H₃ (S₁.comp S₂) (QProb.add ε₁ ε₂) (C₁ ++ C₂) := by
  refine ⟨?_, ?_⟩
  · intro tag hMem
    rcases List.mem_append.mp hMem with hIn1 | hIn2
    · exact h₁.1 tag hIn1
    · exact h₂.1 tag hIn2
  · intro Adv hBudget
    -- Triangle inequality: `H₁` -> `S₁.wrap H₂` -> `S₁.wrap (S₂.wrap H₃)` = `(S₁.comp S₂).wrap H₃`!
    have hStep1 : QProb.le (SampleDist.tv (H₁.evalDist Adv) ((S₁.wrap H₂).evalDist Adv)) ε₁ :=
      h₁.2 Adv hBudget
    -- For each `s₁ ∈ S₁.initSim.vals`, `Adv_B s₁ := (S₁.translateFrom s₁ Adv).map Prod.snd` obeys `WithinTotalQueries (qMax * amp₁)`!
    let Adv_B (s₁ : S₁.SimState) : OracleComp I_B O_B Bool :=
      (S₁.translateFrom s₁ Adv).map Prod.snd
    have hAdvBBudget : ∀ s₁ : S₁.SimState, WithinTotalQueries (qMax * amp₁) (Adv_B s₁) := by
      intro s₁
      dsimp only [Adv_B, OracleComp.map]
      have hTr := translateFrom_withinTotalQueries hAmp₁ hBudget s₁
      have hBind := withinTotalQueries_bind hTr (fun p => .pure 0 p.2)
      simpa using hBind
    have hPointwise2 : ∀ s₁ ∈ S₁.initSim.vals,
        QProb.le (SampleDist.tv (H₂.evalDist (Adv_B s₁)) ((S₂.wrap H₃).evalDist (Adv_B s₁))) ε₂ :=
      fun s₁ _ => h₂.2 (Adv_B s₁) (hAdvBBudget s₁)
    have hBindLe :
        QProb.le
          (SampleDist.tv
            (S₁.initSim.bind (fun s₁ => H₂.evalDist (Adv_B s₁)))
            (S₁.initSim.bind (fun s₁ => (S₂.wrap H₃).evalDist (Adv_B s₁))))
          ε₂ :=
      sampleDist_tv_bind_le_of_pointwise S₁.initSim _ _ ε₂ hPointwise2
    have hL1 := wrap_evalDist_tv_zero S₁ H₂ Adv
    have hR1 := sampleDist_tv_zero_symm (wrap_evalDist_tv_zero S₁ (S₂.wrap H₃) Adv)
    have hStep2 :
        QProb.le
          (SampleDist.tv ((S₁.wrap H₂).evalDist Adv) ((S₁.wrap (S₂.wrap H₃)).evalDist Adv))
          ε₂ :=
      sampleDist_tv_le_of_zero_left hL1 (sampleDist_tv_le_of_zero_right hR1 hBindLe)
    -- Show `(S₁.wrap (S₂.wrap H₃)).evalDist Adv` has `0` TV to `((S₁.comp S₂).wrap H₃).evalDist Adv`!
    have hAssocZero :
        (SampleDist.tv
          ((S₁.wrap (S₂.wrap H₃)).evalDist Adv)
          (((S₁.comp S₂).wrap H₃).evalDist Adv)).num = 0 := by
      refine tv_zero_trans (wrap_evalDist_tv_zero S₁ (S₂.wrap H₃) Adv) ?_
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero S₁.initSim
          (fun s₁ _ => wrap_evalDist_tv_zero S₂ H₃ (Adv_B s₁))) ?_
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm (wrap_evalDist_tv_zero (S₁.comp S₂) H₃ Adv))
      dsimp only [OracleSim.comp]
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm
          (sampleDist_product_bind_tv_zero S₁.initSim S₂.initSim
            (fun p => H₃.evalDist (((S₁.comp S₂).translateFrom p Adv).map Prod.snd))))
      refine sampleDist_bind_inner_congr_tv_zero S₁.initSim (fun s₁ _ => ?_)
      refine sampleDist_bind_inner_congr_tv_zero S₂.initSim (fun s₂ _ => ?_)
      rw [translateFrom_comp_eq S₁ S₂ Adv s₁ s₂]
      exact sampleDist_tv_self _
    have hTri := sampleDistTv_triangle
      (H₁.evalDist Adv)
      ((S₁.wrap H₂).evalDist Adv)
      ((S₁.wrap (S₂.wrap H₃)).evalDist Adv)
    exact sampleDist_tv_le_of_zero_right hAssocZero
      (QProb.le_trans hTri (QProb.add_le_add hStep1 hStep2))

/-! ### 1.6 Bunched Parallel Framing (`oracleEmulates_bunched_frame`) & Assumption Deprecation -/

/-- Absorb a pre-sampled `Frame` coin tape `(fSt : Frame.State, tape : List (Fin stepPeriod))` into
an adversary syntax tree `OracleComp (Sum I_A I_F) (SumOut O_A O_F) α`, producing an explicit
`OracleComp I_A O_A α` syntax tree! Advancing `c :: cs ↦ cs` at every tree level ensures slot `t`
of `tape` belongs exclusively to tree depth `t` with zero adaptive coin aliasing! -/
@[expose] def absorbFrameTape {I_A I_F : Type} {O_A : I_A → Type} {O_F : I_F → Type} {α : Type}
    (Frame : OracleHandler I_F O_F) (stepPeriod : Nat) :
    List (Fin stepPeriod) → Frame.State →
    OracleComp (Sum I_A I_F) (SumOut O_A O_F) α →
    OracleComp I_A O_A α
  | _, _, .pure a => .pure a
  | [], fSt, .query (.inl opA) cont =>
      .query opA (fun rA => absorbFrameTape Frame stepPeriod [] fSt (cont rA))
  | [], fSt, .query (.inr opF) cont =>
      let d := Frame.handle fSt opF
      let (fSt', rF) := d.sample ⟨0, d.cardPos⟩
      absorbFrameTape Frame stepPeriod [] fSt' (cont rF)
  | _ :: cs, fSt, .query (.inl opA) cont =>
      .query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA))
  | c :: cs, fSt, .query (.inr opF) cont =>
      let (fSt', rF) := (Frame.handle fSt opF).draw stepPeriod c
      absorbFrameTape Frame stepPeriod cs fSt' (cont rF)

/-- Absorbing `Frame` never increases the total query depth of `Adv`! -/
theorem absorbFrameTape_withinTotalQueries {I_A I_F : Type} {O_A : I_A → Type} {O_F : I_F → Type}
    {α : Type} (Frame : OracleHandler I_F O_F) (stepPeriod : Nat) :
    ∀ {q : Nat} {c : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α},
      WithinTotalQueries q c →
      ∀ (tape : List (Fin stepPeriod)) (fSt : Frame.State),
        WithinTotalQueries q (absorbFrameTape Frame stepPeriod tape fSt c) := by
  intro q c hc
  induction hc with
  | pure n a =>
    intro tape fSt
    exact .pure n a
  | @query n op cont _ ih =>
    intro tape fSt
    cases op with
    | inl opA =>
      cases tape with
      | nil =>
        simp only [absorbFrameTape]
        exact .query opA _ (fun rA => ih rA [] fSt)
      | cons c cs =>
        simp only [absorbFrameTape]
        exact .query opA _ (fun rA => ih rA cs fSt)
    | inr opF =>
      cases tape with
      | nil =>
        simp only [absorbFrameTape]
        exact withinTotalQueries_mono (ih _ [] _) (Nat.le_succ n)
      | cons c cs =>
        simp only [absorbFrameTape]
        exact withinTotalQueries_mono (ih _ cs _) (Nat.le_succ n)

/-- Absorbing `Frame` removes every frame query: a tree within the per-family budget
`⟨qA, qF⟩` becomes an `I_A`-only tree within `qA` queries, whatever `qF` is. -/
theorem absorbFrameTape_withinBudget {I_A I_F : Type} {O_A : I_A → Type} {O_F : I_F → Type}
    {α : Type} (Frame : OracleHandler I_F O_F) (stepPeriod : Nat) :
    ∀ {B : OracleBudget} {c : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α},
      WithinBudget B c →
      ∀ (tape : List (Fin stepPeriod)) (fSt : Frame.State),
        WithinTotalQueries B.qLeft (absorbFrameTape Frame stepPeriod tape fSt c) := by
  intro B c hc
  induction hc with
  | pure B a =>
    intro tape fSt
    exact .pure _ a
  | @queryLeft qL qR op cont _ ih =>
    intro tape fSt
    cases tape with
    | nil =>
      simp only [absorbFrameTape]
      exact .query op _ (fun rA => ih rA [] fSt)
    | cons c cs =>
      simp only [absorbFrameTape]
      exact .query op _ (fun rA => ih rA cs fSt)
  | @queryRight qL qR op cont _ ih =>
    intro tape fSt
    cases tape with
    | nil =>
      simp only [absorbFrameTape]
      exact ih _ [] _
    | cons c cs =>
      simp only [absorbFrameTape]
      exact ih _ cs _

/-- Uniform distribution of length-`k` coin lists `List (Fin p)` (`0 < p`). -/
@[expose] def allCoinLists (p : Nat) : (k : Nat) → List (List (Fin p))
  | 0 => [[]]
  | k + 1 =>
    (finRange p).flatMap fun c =>
      (allCoinLists p k).map fun cs => c :: cs

theorem allCoinLists_length (p : Nat) : (k : Nat) → (allCoinLists p k).length = p ^ k
  | 0 => rfl
  | k + 1 => by
    have aux : ∀ (l : List (Fin p)),
        (l.flatMap fun c => (allCoinLists p k).map (c :: ·)).length =
          l.length * (allCoinLists p k).length := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
          List.length_cons, Nat.succ_mul]
        exact Nat.add_comm _ _
    rw [allCoinLists, aux, length_finRange_eq, allCoinLists_length p k,
        Nat.pow_succ, Nat.mul_comm]

@[expose] def coinListDist (p : Nat) (hp : 0 < p) (k : Nat) : SampleDist (List (Fin p)) where
  card    := (allCoinLists p k).length
  cardPos := by rw [allCoinLists_length]; exact Nat.pow_pos hp
  sample  := (allCoinLists p k).get

private theorem coinListDist_cons_tv_zero {γ : Type} [DecidableEq γ]
    (p : Nat) (hp : 0 < p) (k : Nat) (g : Fin p → List (Fin p) → SampleDist γ) :
    (SampleDist.tv
      ((coinListDist p hp (k + 1)).bind (fun l =>
        match l with
        | [] => g ⟨0, hp⟩ []
        | c :: cs => g c cs))
      ((uniformFin p hp).bind (fun c => (coinListDist p hp k).bind (fun cs => g c cs)))).num = 0 := by
  refine tv_zero_trans ?_
    (sampleDist_product_bind_tv_zero (uniformFin p hp) (coinListDist p hp k)
      (fun q => g q.1 q.2))
  -- Show `(coinListDist p hp (k + 1))` has identical mass to `((uniformFin p hp).product (coinListDist p hp k)).map (fun q => q.1 :: q.2)`!
  let D_cons := ((uniformFin p hp).product (coinListDist p hp k)).map
    (fun q : Fin p × List (Fin p) => q.1 :: q.2)
  let fn : List (Fin p) → SampleDist γ := fun l =>
    match l with
    | [] => g ⟨0, hp⟩ []
    | c :: cs => g c cs
  have hRhsMapBind := sampleDist_map_bind_tv_zero
    ((uniformFin p hp).product (coinListDist p hp k))
    (fun q : Fin p × List (Fin p) => q.1 :: q.2) fn
  refine tv_zero_trans ?_ hRhsMapBind
  refine sampleDist_bind_outer_mass_tv_zero (coinListDist p hp (k + 1)) D_cons fn ?_ ?_
  · intro obs
    have hVals1 : (coinListDist p hp (k + 1)).vals = allCoinLists p (k + 1) := get_finRange_map _
    have hCard1 : (coinListDist p hp (k + 1)).card = p * (allCoinLists p k).length := by
      change (allCoinLists p (k + 1)).length = _
      rw [allCoinLists_length, allCoinLists_length, Nat.pow_succ, Nat.mul_comm]
    have hCard2 : D_cons.card = p * (allCoinLists p k).length := rfl
    rw [hCard1, hCard2, mass_map_local, product_mass_local]
    unfold SampleDist.mass
    rw [hVals1]
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    have hValsK : (coinListDist p hp k).vals = allCoinLists p k := get_finRange_map _
    rw [hValsU, hValsK]
    congr 1
    dsimp only [allCoinLists]
    have hFlatSum : ∀ (cs : List (Fin p)),
        listSumNat ((cs.flatMap fun c => (allCoinLists p k).map (c :: ·)).map obs) =
        listSumNat (cs.map fun c => listSumNat ((allCoinLists p k).map fun l => obs (c :: l))) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        have hApp : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
          intro a b; induction a with
          | nil => simp [listSumNat]
          | cons u us ihu => simp [listSumNat, ihu, Nat.add_assoc]
        simp only [List.flatMap_cons, List.map_append, listSumNat, hApp, ih,
          List.map_cons, List.map_map, Function.comp_def]
    exact hFlatSum (finRange p)
  · intro l hl
    have hVals1 : (coinListDist p hp (k + 1)).vals = allCoinLists p (k + 1) := get_finRange_map _
    rw [hVals1] at hl
    obtain ⟨c, hcMem, hlMem⟩ := List.mem_flatMap.mp hl
    obtain ⟨cs, hcsMem, rfl⟩ := List.mem_map.mp hlMem
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    have hValsK : (coinListDist p hp k).vals = allCoinLists p k := get_finRange_map _
    rw [← hValsU] at hcMem
    rw [← hValsK] at hcsMem
    have hInProd : (c, cs) ∈ ((uniformFin p hp).product (coinListDist p hp k)).vals :=
      mem_product_vals hcMem hcsMem
    obtain ⟨idx, _, hSampleProd⟩ := List.mem_map.mp hInProd
    refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
    dsimp only [D_cons, SampleDist.map]
    rw [hSampleProd]

/-- Uniform draw expansion: if `d.card ∣ p` (`0 < p`), `(uniformFin p hp).bind (fun c => k (d.draw p c))`
has `0` TV distance to `d.bind k`! -/
private theorem uniformFin_draw_bind_tv_zero {α γ : Type} [DecidableEq γ]
    (d : SampleDist α) (p : Nat) (hp : 0 < p) (hDvd : d.card ∣ p)
    (k : α → SampleDist γ) :
    (SampleDist.tv
      ((uniformFin p hp).bind (fun c => k (d.draw p c)))
      (d.bind k)).num = 0 := by
  have hMapBind := sampleDist_tv_zero_symm
    (sampleDist_map_bind_tv_zero (uniformFin p hp) (d.draw p) k)
  refine tv_zero_trans hMapBind ?_
  refine sampleDist_bind_outer_mass_tv_zero ((uniformFin p hp).map (d.draw p)) d k ?_ ?_
  · intro obs
    rw [mass_map_local]
    unfold SampleDist.mass
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    rw [hValsU]
    have hDraw := draw_mass_local d p hDvd obs
    rw [hDraw]
    have hCardL : ((uniformFin p hp).map (d.draw p)).card = p := rfl
    rw [hCardL]
    have hCancel : d.card * (p / d.card) = p := Nat.mul_div_cancel' hDvd
    unfold SampleDist.mass
    calc
      listSumNat (d.vals.map obs) * (p / d.card) * d.card
          = listSumNat (d.vals.map obs) * (d.card * (p / d.card)) := by ac_rfl
      _ = listSumNat (d.vals.map obs) * p := by rw [hCancel]
  · intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨⟨c.val % d.card, Nat.mod_lt _ d.cardPos⟩, mem_finRange _, rfl⟩

/-- Core Framing Absorption Identity (`parHandler_evalFrom_absorb_tv_zero`):
For any main handler `M : OracleHandler I_A O_A`, any independent framed handler
`Frame : OracleHandler I_F O_F` with finite per-step period `stepPeriod` (`0 < stepPeriod`,
`∀ st op, (Frame.handle st op).card ∣ stepPeriod`), and any adversary tree `Adv` with
`WithinTotalQueries q Adv`, running `Adv` against `parHandler M Frame` from `(mSt, fSt)` produces
the **exact same `SampleDist`** (`0` TV distance) as pre-sampling a length-`q` `Frame` coin tape
and running the absorbed `I_A`-only tree `absorbFrameTape Frame stepPeriod tape fSt Adv` against `M`! -/
theorem parHandler_evalFrom_absorb_tv_zero {I_A I_F : Type}
    {O_A : I_A → Type} {O_F : I_F → Type} {α : Type} [DecidableEq α]
    (M : OracleHandler I_A O_A) (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod) :
    ∀ {q : Nat} {c : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α},
      WithinTotalQueries q c →
      ∀ (mSt : M.State) (fSt : Frame.State),
        (SampleDist.tv
          (((parHandler M Frame).evalFrom (mSt, fSt) c).map Prod.snd)
          ((coinListDist stepPeriod hStepPos q).bind (fun tape =>
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt c)).map Prod.snd))).num = 0 := by
  intro q c hc
  induction hc with
  | pure n a =>
    intro mSt fSt
    have hPureEach : ∀ tape : List (Fin stepPeriod),
        (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd =
          SampleDist.pure a := fun _ => rfl
    rw [tv_zero_iff_forall_mass]
    intro obs
    let D_t := coinListDist stepPeriod hStepPos n
    have hPer : D_t.period (fun tape => (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd) = 1 :=
      period_const_one D_t _ (fun tape _ => by rw [hPureEach tape]; rfl)
    have hCardR : (D_t.bind (fun tape => (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd)).card = D_t.card * 1 := by
      change D_t.card * D_t.period _ = _; rw [hPer]
    have hCardL : (((parHandler M Frame).evalFrom (mSt, fSt) (.pure a)).map Prod.snd).card = 1 := rfl
    rw [hCardL, hCardR, bind_mass_local, hPer]
    simp only [Nat.mul_one]
    have hRhsMass :
        (D_t.mass fun tape =>
          ((M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd).mass obs *
            (1 / ((M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd).card)) =
        D_t.mass (fun _ => obs a) := by
      unfold SampleDist.mass
      refine congrArg listSumNat (List.map_congr_left fun tape _ => ?_)
      rw [hPureEach tape]
      simp [SampleDist.pure, SampleDist.vals, finRange, listSumNat]
    rw [hRhsMass, mass_const_local]
    have hML : (((parHandler M Frame).evalFrom (mSt, fSt) (.pure a)).map Prod.snd).mass obs = obs a := by
      simp [OracleHandler.evalFrom, SampleDist.map, SampleDist.mass, SampleDist.pure,
        SampleDist.vals, finRange, listSumNat]
    rw [hML, Nat.mul_comm]
  | @query n op cont _ ih =>
    intro mSt fSt
    have hConstBind : ∀ {β γ : Type} [DecidableEq γ] (d : SampleDist β) (e : SampleDist γ),
        (SampleDist.tv (d.bind (fun _ => e)) e).num = 0 := by
      intro β γ _ d e
      rw [tv_zero_iff_forall_mass]
      intro obs
      let P := d.period (fun _ => e)
      have hCardL : (d.bind (fun _ => e)).card = d.card * P := rfl
      rw [hCardL, bind_mass_local]
      have hSampleMem : d.sample ⟨0, d.cardPos⟩ ∈ d.vals :=
        List.mem_map.mpr ⟨⟨0, d.cardPos⟩, mem_finRange _, rfl⟩
      have hDvd : e.card ∣ P := period_dvd_local (d := d) (k := fun _ => e) hSampleMem
      have hCancel : e.card * (P / e.card) = P := Nat.mul_div_cancel' hDvd
      rw [mass_const_local]
      calc
        d.card * (e.mass obs * (P / e.card)) * e.card
            = e.mass obs * (d.card * (e.card * (P / e.card))) := by ac_rfl
        _ = e.mass obs * (d.card * P) := by rw [hCancel]
    cases op with
    | inl opA =>
      have hEv : (parHandler M Frame).evalFrom (mSt, fSt) (.query (.inl opA) cont) =
          ((M.handle mSt opA).map (fun (mSt', rA) => ((mSt', fSt), rA))).bind
            (fun p => (parHandler M Frame).evalFrom p.1 (cont p.2)) := rfl
      rw [hEv]
      apply tv_zero_trans
      · apply sampleDist_bind_map_tv_zero
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero (M.handle mSt opA)
          (fun p _ => ih p.2 p.1 fSt)) ?_
      refine tv_zero_trans
        (sampleDist_bind_comm_tv_zero (M.handle mSt opA) (coinListDist stepPeriod hStepPos n)
          (fun p tape => (M.evalFrom p.1 (absorbFrameTape Frame stepPeriod tape fSt (cont p.2))).map Prod.snd)) ?_
      apply sampleDist_tv_zero_symm
      have hSplitCons := coinListDist_cons_tv_zero stepPeriod hStepPos n
        (fun _c cs => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd)
      have hMatchEq :
          (coinListDist stepPeriod hStepPos (n + 1)).bind (fun tape =>
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.query (.inl opA) cont))).map Prod.snd) =
          (coinListDist stepPeriod hStepPos (n + 1)).bind (fun l =>
            match l with
            | [] => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod [] fSt (cont rA)))).map Prod.snd
            | _c :: cs => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd) := by
        congr 1; funext l; cases l <;> rfl
      rw [hMatchEq]
      refine tv_zero_trans hSplitCons ?_
      refine tv_zero_trans
        (hConstBind (uniformFin stepPeriod hStepPos)
          ((coinListDist stepPeriod hStepPos n).bind fun cs =>
            (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd)) ?_
      refine sampleDist_bind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos n) (fun cs _ => ?_)
      simp only [OracleHandler.evalFrom]
      exact sampleDist_bind_map_tv_zero (M.handle mSt opA)
        (fun p => M.evalFrom p.1 (absorbFrameTape Frame stepPeriod cs fSt (cont p.2))) Prod.snd
    | inr opF =>
      have hEv : (parHandler M Frame).evalFrom (mSt, fSt) (.query (.inr opF) cont) =
          ((Frame.handle fSt opF).map (fun (fSt', rF) => ((mSt, fSt'), rF))).bind
            (fun p => (parHandler M Frame).evalFrom p.1 (cont p.2)) := rfl
      rw [hEv]
      apply tv_zero_trans
      · apply sampleDist_bind_map_tv_zero
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero (Frame.handle fSt opF)
          (fun p _ => ih p.2 mSt p.1)) ?_
      refine tv_zero_trans
        (sampleDist_tv_zero_symm
          (uniformFin_draw_bind_tv_zero (Frame.handle fSt opF) stepPeriod hStepPos
            (hStepDvd fSt opF)
            (fun p => (coinListDist stepPeriod hStepPos n).bind fun tape =>
              (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape p.1 (cont p.2))).map Prod.snd))) ?_
      apply sampleDist_tv_zero_symm
      have hSplitCons := coinListDist_cons_tv_zero stepPeriod hStepPos n
        (fun c cs =>
          let p := (Frame.handle fSt opF).draw stepPeriod c
          (M.evalFrom mSt (absorbFrameTape Frame stepPeriod cs p.1 (cont p.2))).map Prod.snd)
      have hNonEmpty : ∀ l ∈ (coinListDist stepPeriod hStepPos (n + 1)).vals,
          (M.evalFrom mSt (absorbFrameTape Frame stepPeriod l fSt (.query (.inr opF) cont))).map Prod.snd =
          match l with
          | [] =>
            let p := (Frame.handle fSt opF).draw stepPeriod ⟨0, hStepPos⟩
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod [] p.1 (cont p.2))).map Prod.snd
          | c :: cs =>
            let p := (Frame.handle fSt opF).draw stepPeriod c
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod cs p.1 (cont p.2))).map Prod.snd := by
        intro l hl
        have hVals : (coinListDist stepPeriod hStepPos (n + 1)).vals = allCoinLists stepPeriod (n + 1) :=
          get_finRange_map _
        rw [hVals] at hl
        obtain ⟨c, _, hlMem⟩ := List.mem_flatMap.mp hl
        obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hlMem
        rfl
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos (n + 1))
          (fun l hl => by rw [hNonEmpty l hl]; exact sampleDist_tv_self _)) ?_
      exact hSplitCons

/-- Lift-frame simulationcommutation (`liftFrame_wrap_parHandler_tv_zero`):
Wrapping `parHandler M₂ Frame` inside `S.liftFrame I_F O_F` has `0` TV distance on every `Adv` to
`parHandler (S.wrap M₂) Frame`! -/
theorem liftFrame_wrap_parHandler_tv_zero {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B)
    (M₂ : OracleHandler I_B O_B) (Frame : OracleHandler I_F O_F)
    (Adv : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α) :
    (SampleDist.tv
      (((S.liftFrame I_F O_F).wrap (parHandler M₂ Frame)).evalDist Adv)
      ((parHandler (S.wrap M₂) Frame).evalDist Adv)).num = 0 := by
  -- Use `evalFrom_rel_tv_zero` with state bijection `(sSt, (mSt, fSt)) ↔ ((sSt, mSt), fSt)`!
  let H_left := (S.liftFrame I_F O_F).wrap (parHandler M₂ Frame)
  let H_right := parHandler (S.wrap M₂) Frame
  -- Helper: running a left-lifted computation `liftLeftComp m` on `parHandler M₂ Frame` from `(mSt, fSt)`
  -- leaves `fSt` untouched and matches `M₂.evalFrom mSt m`!
  have hLiftLeftEval : ∀ {γ δ : Type} [DecidableEq δ]
      (m : OracleComp I_B O_B γ) (mSt : M₂.State) (fSt : Frame.State)
      (kL : (M₂.State × Frame.State) × γ → SampleDist δ)
      (kR : M₂.State × γ → SampleDist δ),
      (∀ mSt' g, (SampleDist.tv (kL ((mSt', fSt), g)) (kR (mSt', g))).num = 0) →
      (SampleDist.tv
        (((parHandler M₂ Frame).evalFrom (mSt, fSt) (liftLeftComp m)).bind kL)
        ((M₂.evalFrom mSt m).bind kR)).num = 0 := by
    intro γ δ _ m
    induction m with
    | pure g =>
      intro mSt fSt kL kR hk
      simp only [liftLeftComp, OracleHandler.evalFrom]
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero ((mSt, fSt), g) kL) ?_
      refine tv_zero_trans (hk mSt g) ?_
      exact sampleDist_tv_zero_symm (sampleDist_pure_bind_tv_zero (mSt, g) kR)
    | query opB kB ihB =>
      intro mSt fSt kL kR hk
      have hEvL : (parHandler M₂ Frame).evalFrom (mSt, fSt) (liftLeftComp (.query opB kB)) =
          ((M₂.handle mSt opB).map (fun (mSt', rB) => ((mSt', fSt), rB))).bind
            (fun p => (parHandler M₂ Frame).evalFrom p.1 (liftLeftComp (kB p.2))) := rfl
      have hEvR : M₂.evalFrom mSt (.query opB kB) =
          (M₂.handle mSt opB).bind (fun p => M₂.evalFrom p.1 (kB p.2)) := rfl
      rw [hEvL, hEvR]
      apply tv_zero_trans
      · apply sampleDist_bind_assoc_tv_zero
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply sampleDist_bind_assoc_tv_zero
      apply sampleDist_tv_zero_symm
      exact sampleDist_bind_inner_congr_tv_zero (M₂.handle mSt opB)
        (fun ⟨mSt', rB⟩ _ => ihB rB mSt' fSt kL kR hk)
  have hStateRel : ∀ (sSt : S.SimState) (mSt : M₂.State) (fSt : Frame.State),
      (SampleDist.tv
        ((H_left.evalFrom (sSt, (mSt, fSt)) Adv).map Prod.snd)
        ((H_right.evalFrom ((sSt, mSt), fSt) Adv).map Prod.snd)).num = 0 := by
    intro sSt mSt fSt
    refine evalFrom_rel_tv_zero H_left H_right
      (fun stL stR => stL = (stR.1.1, (stR.1.2, stR.2))) ?_ Adv
      (sSt, (mSt, fSt)) ((sSt, mSt), fSt) rfl
    intro γ _ stL ⟨⟨s₀, m₀⟩, f₀⟩ hEq op k₁ k₂ hk
    subst hEq
    dsimp only
    cases op with
    | inl opA =>
      have hEqL : (H_left.handle (s₀, (m₀, f₀)) (.inl opA)).bind k₁ =
          (((parHandler M₂ Frame).evalFrom (m₀, f₀) (liftLeftComp (S.simQuery s₀ opA))).map
            (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).bind k₁ := rfl
      have hEqR : (H_right.handle ((s₀, m₀), f₀) (.inl opA)).bind k₂ =
          ((((M₂.evalFrom m₀ (S.simQuery s₀ opA)).map
            (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).map
              (fun (s₁', r₁) => ((s₁', f₀), r₁)))).bind k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply sampleDist_tv_zero_symm
      refine hLiftLeftEval (S.simQuery s₀ opA) m₀ f₀ _ _ ?_
      intro mSt' ⟨sSt', outA⟩
      exact hk ((sSt', (mSt', f₀)), outA) (((sSt', mSt'), f₀), outA) rfl rfl
    | inr opF =>
      have hEqL : (H_left.handle (s₀, (m₀, f₀)) (.inr opF)).bind k₁ =
          ((((Frame.handle f₀ opF).map (fun (s₂', r₂) => ((m₀, s₂'), r₂))).bind
            (fun p => SampleDist.pure (p.1, (s₀, p.2)))).map
              (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).bind k₁ := rfl
      have hEqR : (H_right.handle ((s₀, m₀), f₀) (.inr opF)).bind k₂ =
          ((Frame.handle f₀ opF).map (fun (s₂', r₂) => (((s₀, m₀), s₂'), r₂))).bind k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply tv_zero_trans
      · apply sampleDist_bind_assoc_tv_zero
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply sampleDist_map_bind_tv_zero
      apply sampleDist_tv_zero_symm
      refine sampleDist_bind_inner_congr_tv_zero (Frame.handle f₀ opF) (fun ⟨f', rF⟩ _ => ?_)
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero ((m₀, f'), (s₀, rF)) _) ?_
      exact hk ((s₀, (m₀, f')), rF) (((s₀, m₀), f'), rF) rfl rfl
  -- Now integrate over `initDist` (`S.initSim × (M₂.initDist × Frame.initDist)` vs `(S.initSim × M₂.initDist) × Frame.initDist`)!
  unfold OracleHandler.evalDist
  refine tv_zero_trans
    (sampleDist_bind_map_tv_zero H_left.initDist (fun st => H_left.evalFrom st Adv) Prod.snd) ?_
  refine tv_zero_trans ?_
    (sampleDist_tv_zero_symm
      (sampleDist_bind_map_tv_zero H_right.initDist (fun st => H_right.evalFrom st Adv) Prod.snd))
  have hInitL : H_left.initDist = S.initSim.product (M₂.initDist.product Frame.initDist) := rfl
  have hInitR : H_right.initDist = (S.initSim.product M₂.initDist).product Frame.initDist := rfl
  rw [hInitL, hInitR]
  refine tv_zero_trans
    (sampleDist_product_bind_tv_zero S.initSim (M₂.initDist.product Frame.initDist)
      (fun p => (H_left.evalFrom p Adv).map Prod.snd)) ?_
  refine tv_zero_trans
    (sampleDist_bind_inner_congr_tv_zero S.initSim (fun sSt _ =>
      sampleDist_product_bind_tv_zero M₂.initDist Frame.initDist
        (fun q => (H_left.evalFrom (sSt, q) Adv).map Prod.snd))) ?_
  refine tv_zero_trans
    (sampleDist_bind_inner_congr_tv_zero S.initSim (fun sSt _ =>
      sampleDist_bind_inner_congr_tv_zero M₂.initDist (fun mSt _ =>
        sampleDist_bind_inner_congr_tv_zero Frame.initDist (fun fSt _ =>
          hStateRel sSt mSt fSt)))) ?_
  apply sampleDist_tv_zero_symm
  refine tv_zero_trans
    (sampleDist_product_bind_tv_zero (S.initSim.product M₂.initDist) Frame.initDist
      (fun p => (H_right.evalFrom p Adv).map Prod.snd)) ?_
  exact sampleDist_product_bind_tv_zero S.initSim M₂.initDist
    (fun sm => Frame.initDist.bind (fun fSt => (H_right.evalFrom (sm, fSt) Adv).map Prod.snd))

/-- **Framing with a per-family budget (`oracleEmulates_frame_withinBudget`).**
Let `H₁` emulate `H₂` via `S` at budget `qMax` within `ε`, and let `Frame` be a handler with its
own state, its own initial coins and a finite per-query coin period `stepPeriod` (`1` for a
deterministic `UcModule`, `rngCard` for `lazyRoHandler`). Then every adversary on the sum
interface that makes at most `qMax` queries to the emulated side and at most `qF` queries to
`Frame`, in any adaptive interleaving, distinguishes `parHandler H₁ Frame` from
`(S.liftFrame I_F O_F).wrap (parHandler H₂ Frame)` with advantage at most `ε`.

`qF` is arbitrary and does not appear in the bound: queries to the frame are not charged to the
emulation budget. What is assumed of `Frame` is only what `parHandler` gives by construction:
its state is a separate product component, its initial distribution is sampled independently of
`H₁` and `H₂`, the same `Frame` stands on both sides, and `S.liftFrame` forwards frame queries
unchanged. -/
theorem oracleEmulates_frame_withinBudget {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {deprecated : List CryptoPrimitiveTag} {qMax : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B}
    {S : OracleSim I_A O_A I_B O_B} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod)
    (hEmul : OracleEmulates deprecated qMax H₁ H₂ S ε C)
    {qF : Nat} (Adv : OracleComp (Sum I_A I_F) (SumOut O_A O_F) Bool)
    (hBudget : WithinBudget ⟨qMax, qF⟩ Adv) :
    QProb.le
      (SampleDist.tv ((parHandler H₁ Frame).evalDist Adv)
        (((S.liftFrame I_F O_F).wrap (parHandler H₂ Frame)).evalDist Adv)) ε := by
  have hTot : WithinTotalQueries (qMax + qF) Adv := withinBudget_withinTotalQueries hBudget
  -- Pre-sample the frame's coins for all `qMax + qF` steps and absorb them into the adversary.
  have hParAbsorb : ∀ (M : OracleHandler I_A O_A),
      (SampleDist.tv
        ((parHandler M Frame).evalDist Adv)
        (Frame.initDist.bind (fun fSt =>
          (coinListDist stepPeriod hStepPos (qMax + qF)).bind (fun tape =>
            M.evalDist (absorbFrameTape Frame stepPeriod tape fSt Adv))))).num = 0 := by
    intro M
    unfold OracleHandler.evalDist
    dsimp only [parHandler]
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans (sampleDist_product_bind_tv_zero M.initDist Frame.initDist _) ?_
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero M.initDist (fun mSt _ =>
        sampleDist_bind_inner_congr_tv_zero Frame.initDist (fun fSt _ =>
          parHandler_evalFrom_absorb_tv_zero M Frame stepPeriod hStepPos hStepDvd hTot mSt fSt))) ?_
    refine tv_zero_trans (sampleDist_bind_comm_tv_zero M.initDist Frame.initDist _) ?_
    refine sampleDist_bind_inner_congr_tv_zero Frame.initDist (fun fSt _ => ?_)
    refine tv_zero_trans
      (sampleDist_bind_comm_tv_zero M.initDist (coinListDist stepPeriod hStepPos (qMax + qF)) _) ?_
    refine sampleDist_bind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos (qMax + qF))
      (fun tape _ => ?_)
    exact sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero M.initDist _ Prod.snd)
  have hLeftZero := hParAbsorb H₁
  have hRightZero := sampleDist_tv_zero_symm
    (tv_zero_trans
      (liftFrame_wrap_parHandler_tv_zero S H₂ Frame Adv)
      (hParAbsorb (S.wrap H₂)))
  refine sampleDist_tv_le_of_zero_left hLeftZero (sampleDist_tv_le_of_zero_right hRightZero ?_)
  refine sampleDist_tv_bind_le_of_pointwise Frame.initDist _ _ ε (fun fSt _ => ?_)
  refine sampleDist_tv_bind_le_of_pointwise (coinListDist stepPeriod hStepPos (qMax + qF)) _ _ ε
    (fun tape _ => ?_)
  -- The absorbed tree asks only the emulated side, at most `qMax` times.
  exact hEmul.2 (absorbFrameTape Frame stepPeriod tape fSt Adv)
    (absorbFrameTape_withinBudget Frame stepPeriod hBudget tape fSt)

/-- **Framing preserves `OracleEmulates` (`oracleEmulates_bunched_frame`).**
The total-budget form of `oracleEmulates_frame_withinBudget`: an adversary with at most `qMax`
queries in all is within the per-family budget `⟨qMax, qMax⟩`, so framing keeps the budget, the
advantage `ε` and the cone `C`. -/
theorem oracleEmulates_bunched_frame {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {deprecated : List CryptoPrimitiveTag} {qMax : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B}
    {S : OracleSim I_A O_A I_B O_B} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod)
    (hEmul : OracleEmulates deprecated qMax H₁ H₂ S ε C) :
    OracleEmulates deprecated qMax
      (parHandler H₁ Frame) (parHandler H₂ Frame) (S.liftFrame I_F O_F) ε C :=
  ⟨hEmul.1, fun Adv hBudget =>
    oracleEmulates_frame_withinBudget Frame stepPeriod hStepPos hStepDvd hEmul Adv
      (withinTotalQueries_withinBudget hBudget)⟩

/-- **Assumption Deprecation Revokes / Preserves Budgeted Oracle Emulation
(`deprecateAssumption_revokes_oracleEmulates`):**
Deprecating `tag` unconditionally revokes any `OracleEmulates` certificate whose assumption cone
contains `tag`, while preserving every `OracleEmulates` certificate whose cone excludes `tag`! -/
theorem deprecateAssumption_revokes_oracleEmulates
    {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (deprecated : List CryptoPrimitiveTag) (tag : CryptoPrimitiveTag)
    (qMax : Nat)
    (H₁ : OracleHandler I_A O_A) (H₂ : OracleHandler I_B O_B)
    (S : OracleSim I_A O_A I_B O_B) (ε : QProb) (cone : List CryptoPrimitiveTag) :
    (tag ∈ cone → ¬ OracleEmulates (tag :: deprecated) qMax H₁ H₂ S ε cone) ∧
    (tag ∉ cone → OracleEmulates deprecated qMax H₁ H₂ S ε cone →
      OracleEmulates (tag :: deprecated) qMax H₁ H₂ S ε cone) := by
  constructor
  · intro hIn hEmul
    exact hEmul.1 tag hIn (.head _)
  · intro hNotIn hEmul
    refine ⟨?_, hEmul.2⟩
    intro t ht hMem
    rcases List.mem_cons.mp hMem with hEq | hOld
    · exact hNotIn (hEq ▸ ht)
    · exact hEmul.1 t ht hOld

/-! ### 1.7 Non-Vacuous Seeded-RO PRF Game-Hop Witness (`TV ≤ q / seedCard`) & Over-Budget Refutation! -/

/-- Interface of a Seeded Random-Oracle PRF Game (`PrfRoIn seedCard domCard`):
- `.inl x` (`x : Fin domCard`): evaluate `PRF_k(x) := H(k, x)`;
- `.inr (s, x)` (`s : Fin seedCard`, `x : Fin domCard`): direct public query to the random oracle
  `H(s, x)`!

Why this exposes the exact flaw of the old unbounded `UcEmulates`:
1. Within query budget `qMax` (`qMax < seedCard`), no syntax-tree adversary `Adv` can query more
   than `qMax` candidate seeds `s`, so the secret key `k ← Fin seedCard` is guessed with probability
   at most `qMax / seedCard`, and `realSeededRoPrf` emulates an **independent ideal random function
   `F(x)` paired with an independent public RO `H(s, x)`** within TV distance `qMax / seedCard`!
2. Once the query budget is lifted (`qMax = seedCard + 1`), an explicit brute-force `OracleComp`
   tree queries `PRF(x₀)` (`1` query) and then enumerates all `seedCard` seeds `H(0, x₀), ..., H(seedCard - 1, x₀)`
   (`seedCard` queries), distinguishing `realSeededRoPrf` (where `PRF(x₀) ∈ {H(s, x₀)}` with
   probability `1`) from `idealIndepRoPrf` (where an independent `F(x₀)` misses `{H(s, x₀)}` with
   positive probability whenever `rngCard ≥ 2`) with **strictly positive TV > 0**! -/
abbrev PrfRoIn (seedCard domCard : Nat) :=
  Sum (Fin domCard) (Fin seedCard × Fin domCard)

abbrev PrfRoOut (seedCard domCard rngCard : Nat) : PrfRoIn seedCard domCard → Type :=
  SumOut (fun _ => Fin rngCard) (fun _ => Fin rngCard)

/-- Pack `(s : Fin seedCard, x : Fin domCard)` into `Fin (seedCard * domCard)`. -/
@[expose] def packSeedDom {seedCard domCard : Nat} (s : Fin seedCard) (x : Fin domCard) :
    Fin (seedCard * domCard) :=
  ⟨s.val * domCard + x.val, by
    have h1 := Nat.add_lt_add_left x.isLt (s.val * domCard)
    have h2 : s.val * domCard + domCard = (s.val + 1) * domCard := by rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right domCard s.isLt)⟩

/-- **Real Seeded-RO PRF Handler (`realSeededRoPrf`):**
Samples a uniform secret key `k ← Fin seedCard` and a lazy random-oracle cache on
`Fin (seedCard * domCard) → Option (Fin rngCard)`; answers `.inl x` with `H(k, x)` and `.inr (s, x)`
with `H(s, x)` (sharing the same underlying random oracle `H`!). -/
@[expose] def realSeededRoPrf (seedCard domCard rngCard : Nat)
    (hSeed : 0 < seedCard) (hRng : 0 < rngCard) :
    OracleHandler (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) where
  State    := Fin seedCard × RoCache (seedCard * domCard) rngCard
  initDist := (uniformFin seedCard hSeed).product (SampleDist.pure (fun _ => none))
  handle   := fun (k, cache) op =>
    match op with
    | .inl x =>
      let idx := packSeedDom k x
      match cache idx with
      | some y => SampleDist.pure ((k, cache), y)
      | none   => (uniformFin rngCard hRng).map (fun y => ((k, cache.insert idx y), y))
    | .inr (s, x) =>
      let idx := packSeedDom s x
      match cache idx with
      | some y => SampleDist.pure ((k, cache), y)
      | none   => (uniformFin rngCard hRng).map (fun y => ((k, cache.insert idx y), y))

/-- Lazy random oracle indexed directly by pairs `(s : Fin seedCard, x : Fin domCard)`. -/
@[expose] def lazyPairRoHandler (seedCard domCard rngCard : Nat) (hRng : 0 < rngCard) :
    OracleHandler (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) where
  State    := RoCache (seedCard * domCard) rngCard
  initDist := SampleDist.pure (fun _ => none)
  handle   := fun cache (s, x) =>
    let idx := packSeedDom s x
    match cache idx with
    | some y => SampleDist.pure (cache, y)
    | none   => (uniformFin rngCard hRng).map (fun y => (cache.insert idx y, y))

/-- Eager random oracle indexed directly by pairs `(s : Fin seedCard, x : Fin domCard)`. -/
@[expose] def eagerPairRoHandler (seedCard domCard rngCard : Nat) (hRng : 0 < rngCard) :
    OracleHandler (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) where
  State    := (eagerRoHandler (seedCard * domCard) rngCard hRng).State
  initDist := (eagerRoHandler (seedCard * domCard) rngCard hRng).initDist
  handle   := fun H (s, x) => SampleDist.pure (H, H (packSeedDom s x))

/-- **Ideal Independent-Function + Independent-RO Handler (`idealIndepRoPrf`):**
Answers `.inl x` using a completely independent lazy random function `F : Fin domCard ⇀ Fin rngCard`
and `.inr (s, x)` using an independent lazy random oracle `H : Fin (seedCard * domCard) ⇀ Fin rngCard`
(zero secret key `k`, zero correlation between `.inl` and `.inr`!). -/
@[expose] def idealIndepRoPrf (seedCard domCard rngCard : Nat) (hRng : 0 < rngCard) :
    OracleHandler (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) :=
  parHandler
    (lazyRoHandler domCard rngCard hRng)
    (lazyPairRoHandler seedCard domCard rngCard hRng)

/-- Deterministic table runner for `PrfRoIn seedCard domCard`. -/
@[expose] def runPrfOnTables {seedCard domCard rngCard : Nat} {α : Type}
    (fnL : Fin domCard → Fin rngCard)
    (fnR : Fin (seedCard * domCard) → Fin rngCard) :
    OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α → α
  | .pure a => a
  | .query (.inl x) cont => runPrfOnTables fnL fnR (cont (fnL x))
  | .query (.inr (s, x)) cont => runPrfOnTables fnL fnR (cont (fnR (packSeedDom s x)))

/-- Collect the list of `.inr` seeds queried along the deterministic execution of `(fnL, fnR)`. -/
@[expose] def tracePrfInrSeeds {seedCard domCard rngCard : Nat} {α : Type}
    (fnL : Fin domCard → Fin rngCard)
    (fnR : Fin (seedCard * domCard) → Fin rngCard) :
    OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α → List (Fin seedCard)
  | .pure _ => []
  | .query (.inl x) cont => tracePrfInrSeeds fnL fnR (cont (fnL x))
  | .query (.inr (s, x)) cont => s :: tracePrfInrSeeds fnL fnR (cont (fnR (packSeedDom s x)))

/-- Route a `PrfRoIn` syntax tree with fixed key `k` into a flat `RoIn (seedCard * domCard)` tree. -/
@[expose] def routePrfReal {seedCard domCard rngCard : Nat} {α : Type} (k : Fin seedCard) :
    OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α →
    OracleComp (RoIn (seedCard * domCard)) (RoOut (seedCard * domCard) rngCard) α
  | .pure a => .pure a
  | .query (.inl x) cont => .query (packSeedDom k x) (fun y => routePrfReal k (cont y))
  | .query (.inr (s, x)) cont => .query (packSeedDom s x) (fun y => routePrfReal k (cont y))

/-- Route a pair-indexed RO tree into a flat `RoIn (seedCard * domCard)` tree. -/
@[expose] def routePairToFlat {seedCard domCard rngCard : Nat} {α : Type} :
    OracleComp (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) α →
    OracleComp (RoIn (seedCard * domCard)) (RoOut (seedCard * domCard) rngCard) α
  | .pure a => .pure a
  | .query (s, x) cont => .query (packSeedDom s x) (fun y => routePairToFlat (cont y))

/-- Swap left and right branches of a `PrfRoIn` syntax tree. -/
@[expose] def swapPrfComp {seedCard domCard rngCard : Nat} {α : Type} :
    OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α →
    OracleComp (Sum (Fin seedCard × Fin domCard) (RoIn domCard))
      (SumOut (fun _ => Fin rngCard) (RoOut domCard rngCard)) α
  | .pure a => .pure a
  | .query (.inl x) cont => .query (.inr x) (fun y => swapPrfComp (cont y))
  | .query (.inr sx) cont => .query (.inl sx) (fun y => swapPrfComp (cont y))

/-- Lazy vs. eager equivalence for `lazyPairRoHandler` / `eagerPairRoHandler`, reduced directly to
`lazyRo_eq_eagerRo_tv_zero` via `routePairToFlat`! -/
theorem lazyPairRo_eq_eagerPairRo_tv_zero {seedCard domCard rngCard : Nat} (hRng : 0 < rngCard)
    {α : Type} [DecidableEq α]
    (c : OracleComp (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) α) :
    (SampleDist.tv
      ((lazyPairRoHandler seedCard domCard rngCard hRng).evalDist c)
      ((eagerPairRoHandler seedCard domCard rngCard hRng).evalDist c)).num = 0 := by
  have hLazyRoute : ∀ (t : OracleComp (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) α)
      (cache : RoCache (seedCard * domCard) rngCard),
      (SampleDist.tv
        (((lazyPairRoHandler seedCard domCard rngCard hRng).evalFrom cache t).map Prod.snd)
        (((lazyRoHandler (seedCard * domCard) rngCard hRng).evalFrom cache (routePairToFlat t)).map Prod.snd)).num = 0 := by
    intro t
    induction t with
    | pure a => intro _; exact sampleDist_tv_self (SampleDist.pure a)
    | query sx cont ih =>
      rcases sx with ⟨s, x⟩
      intro cache
      simp only [routePairToFlat, OracleHandler.evalFrom, lazyPairRoHandler, lazyRoHandler]
      cases cache (packSeedDom s x) with
      | some y =>
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        refine tv_zero_trans (sampleDist_pure_bind_tv_zero (cache, y) _) ?_
        refine tv_zero_trans (ih y cache) ?_
        apply sampleDist_tv_zero_symm
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        exact sampleDist_pure_bind_tv_zero (cache, y) _
      | none =>
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        refine tv_zero_trans (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _) ?_
        refine tv_zero_trans ?_
          (sampleDist_tv_zero_symm
            (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
              (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _)))
        exact sampleDist_bind_inner_congr_tv_zero (uniformFin rngCard hRng)
          (fun y _ => ih y (cache.insert (packSeedDom s x) y))
  have hEagerRoute : ∀ (t : OracleComp (Fin seedCard × Fin domCard) (fun _ => Fin rngCard) α)
      (H : Fin (seedCard * domCard) → Fin rngCard),
      (SampleDist.tv
        (((eagerPairRoHandler seedCard domCard rngCard hRng).evalFrom H t).map Prod.snd)
        (((eagerRoHandler (seedCard * domCard) rngCard hRng).evalFrom H (routePairToFlat t)).map Prod.snd)).num = 0 := by
    intro t
    induction t with
    | pure a => intro _; exact sampleDist_tv_self (SampleDist.pure a)
    | query sx cont ih =>
      rcases sx with ⟨s, x⟩
      intro H
      simp only [routePairToFlat, OracleHandler.evalFrom, eagerPairRoHandler, eagerRoHandler]
      refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero (H, H (packSeedDom s x)) _) ?_
      refine tv_zero_trans (ih (H (packSeedDom s x)) H) ?_
      apply sampleDist_tv_zero_symm
      refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
      exact sampleDist_pure_bind_tv_zero (H, H (packSeedDom s x)) _
  have hL :
      (SampleDist.tv
        ((lazyPairRoHandler seedCard domCard rngCard hRng).evalDist c)
        ((lazyRoHandler (seedCard * domCard) rngCard hRng).evalDist (routePairToFlat c))).num = 0 := by
    unfold OracleHandler.evalDist
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero _ _ Prod.snd))
    exact sampleDist_bind_inner_congr_tv_zero _ (fun cache _ => hLazyRoute c cache)
  have hR :
      (SampleDist.tv
        ((eagerRoHandler (seedCard * domCard) rngCard hRng).evalDist (routePairToFlat c))
        ((eagerPairRoHandler seedCard domCard rngCard hRng).evalDist c)).num = 0 := by
    unfold OracleHandler.evalDist
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm (sampleDist_bind_map_tv_zero _ _ Prod.snd))
    exact sampleDist_bind_inner_congr_tv_zero _
      (fun H _ => sampleDist_tv_zero_symm (hEagerRoute c H))
  exact tv_zero_trans hL (tv_zero_trans (lazyRo_eq_eagerRo_tv_zero hRng (routePairToFlat c)) hR)

/-- Identity simulator translation identity (`translateFrom_id_map_snd`):
`((OracleSim.id I O).translateFrom () t).map Prod.snd = t`! -/
theorem translateFrom_id_map_snd {I : Type} {O : I → Type} {α : Type} :
    (t : OracleComp I O α) → ((OracleSim.id I O).translateFrom () t).map Prod.snd = t
  | .pure _ => rfl
  | .query op cont => by
    change ((((OracleComp.call op).map (fun r => ((), r))).bind
      (fun p => (OracleSim.id I O).translateFrom p.1 (cont p.2)))).map Prod.snd =
      OracleComp.query op cont
    unfold OracleComp.call OracleComp.map OracleComp.bind
    dsimp only
    exact congrArg (OracleComp.query op) (funext fun r => translateFrom_id_map_snd (cont r))

private theorem packSeedDom_inj {seedCard domCard : Nat} (hDom : 0 < domCard)
    {s₁ s₂ : Fin seedCard} {x₁ x₂ : Fin domCard}
    (h : packSeedDom s₁ x₁ = packSeedDom s₂ x₂) : s₁ = s₂ ∧ x₁ = x₂ := by
  have hv : s₁.val * domCard + x₁.val = s₂.val * domCard + x₂.val := congrArg Fin.val h
  have hDiv1 : (s₁.val * domCard + x₁.val) / domCard = s₁.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hDom, Nat.div_eq_of_lt x₁.isLt, Nat.zero_add]
  have hDiv2 : (s₂.val * domCard + x₂.val) / domCard = s₂.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hDom, Nat.div_eq_of_lt x₂.isLt, Nat.zero_add]
  have hs : s₁ = s₂ := Fin.ext (by rw [← hDiv1, hv, hDiv2])
  subst hs
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel hv)⟩

/-- Exact rational error bound `q / seedCard` for `q`-query Seeded-RO PRF security. -/
@[expose] def roPrfAdvBound (q seedCard : Nat) (hSeed : 0 < seedCard) : QProb where
  num    := q
  den    := seedCard
  denPos := hSeed

/-- Wrapping a handler in the identity simulator changes no output distribution. -/
theorem wrap_id_evalDist_tv_zero {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H : OracleHandler I O) (c : OracleComp I O α) :
    (SampleDist.tv (((OracleSim.id I O).wrap H).evalDist c) (H.evalDist c)).num = 0 := by
  refine tv_zero_trans (wrap_evalDist_tv_zero (OracleSim.id I O) H c) ?_
  have hInitId : (OracleSim.id I O).initSim = SampleDist.pure () := rfl
  rw [hInitId]
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero () _) ?_
  rw [translateFrom_id_map_snd c]
  exact sampleDist_tv_self _

/-- The lazy random oracle emulates the eager table at every budget with advantage `0`, under
the empty cone and therefore under every deprecation policy. -/
theorem lazyRo_emulates_eagerRo {domCard rngCard : Nat}
    (deprecated : List CryptoPrimitiveTag) (hRng : 0 < rngCard) (qMax : Nat) :
    OracleEmulates deprecated qMax
      (lazyRoHandler domCard rngCard hRng)
      (eagerRoHandler domCard rngCard hRng)
      (OracleSim.id _ _) QProb.zero [] := by
  refine ⟨(fun _ h => by cases h), fun t _ => ?_⟩
  exact sampleDist_tv_zero_le
    (tv_zero_trans (lazyRo_eq_eagerRo_tv_zero hRng t)
      (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ t)))

/-- The pair-indexed lazy random oracle emulates its eager table with advantage `0`. -/
theorem lazyPairRo_emulates_eagerPairRo {seedCard domCard rngCard : Nat}
    (deprecated : List CryptoPrimitiveTag) (hRng : 0 < rngCard) (qMax : Nat) :
    OracleEmulates deprecated qMax
      (lazyPairRoHandler seedCard domCard rngCard hRng)
      (eagerPairRoHandler seedCard domCard rngCard hRng)
      (OracleSim.id _ _) QProb.zero [] := by
  refine ⟨(fun _ h => by cases h), fun t _ => ?_⟩
  exact sampleDist_tv_zero_le
    (tv_zero_trans (lazyPairRo_eq_eagerPairRo_tv_zero hRng t)
      (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ t)))

/-- Every step of `lazyPairRoHandler` uses `1` or `rngCard` coins. -/
theorem lazyPairRoHandler_card_dvd {seedCard domCard rngCard : Nat} (hRng : 0 < rngCard)
    (st : RoCache (seedCard * domCard) rngCard) (op : Fin seedCard × Fin domCard) :
    ((lazyPairRoHandler seedCard domCard rngCard hRng).handle st op).card ∣ rngCard := by
  rcases op with ⟨s, x⟩
  dsimp only [lazyPairRoHandler]
  cases st (packSeedDom s x) with
  | some _ => exact Nat.one_dvd rngCard
  | none => exact Nat.dvd_refl rngCard

/-- Along any deterministic execution, the seeds an adversary sends to the public oracle number
at most its `.inr` budget. Queries to the keyed function do not count. -/
theorem tracePrfInrSeeds_length_le {seedCard domCard rngCard : Nat} {α : Type}
    {B : OracleBudget}
    {t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α}
    (ht : WithinBudget B t)
    (fnL : Fin domCard → Fin rngCard) (fnR : Fin (seedCard * domCard) → Fin rngCard) :
    (tracePrfInrSeeds fnL fnR t).length ≤ B.qRight := by
  induction ht with
  | pure _ _ =>
    dsimp only [tracePrfInrSeeds]
    exact Nat.zero_le _
  | @queryLeft qL qR x cont _ ih =>
    dsimp only [tracePrfInrSeeds]
    exact ih (fnL x)
  | @queryRight qL qR sx cont _ ih =>
    rcases sx with ⟨s, x⟩
    dsimp only [tracePrfInrSeeds, List.length_cons]
    exact Nat.succ_le_succ (ih (fnR (packSeedDom s x)))
/-- **Seeded random-oracle PRF, per-family bound (`roPrf_tv_le_of_withinBudget`).**
`realSeededRoPrf` answers `.inl x` with `H(k, x)` for a uniform secret seed `k` and `.inr (s, x)`
with `H(s, x)`, where `H` is one lazily sampled random oracle. `idealIndepRoPrf` answers `.inl x`
from an independent random function and `.inr (s, x)` from an independent random oracle.

For every adaptive adversary tree that makes at most `qPrf` queries to the keyed function and at
most `qRo` direct queries to the public oracle, the two output distributions are within
total-variation distance **`qRo / seedCard`**. `qPrf` is arbitrary and does not appear in the
bound: only a direct oracle query can hit the secret seed.

The statement is information-theoretic and its adversary is a classical query tree. It is a
classical random-oracle bound for the construction `x ↦ H(k, x)`. It says nothing about a
concrete hash function, and nothing about superposition queries: quantum search over the seed
gains on the order of `qRo² / seedCard`, so this bound is not the quantum one.

Proof: sample `k`, an eager table `F` for the ideal function and an eager table `H` for the
ideal oracle. Overwriting row `k` of `H` by `F` gives a table `H'` that is uniform for each
fixed `k` (swapping row `k` between `F` and `H` is a bijection), so `(k, H')` is the real game
and `(F, H)` the ideal one, on one sample space. The two deterministic runs return the same
value unless `k` is among the seeds the ideal run sends to the public oracle. That list is
fixed by `(F, H)` alone and has length at most `qRo`, so at most `qRo` of the `seedCard` values
of `k` are bad for each `(F, H)`. -/
theorem roPrf_tv_le_of_withinBudget
    (seedCard domCard rngCard : Nat)
    (hSeed : 0 < seedCard) (hDom : 0 < domCard) (hRng : 0 < rngCard)
    (qPrf qRo : Nat)
    (Adv : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool)
    (hBudget : WithinBudget ⟨qPrf, qRo⟩ Adv) :
    QProb.le
      (SampleDist.tv
        ((realSeededRoPrf seedCard domCard rngCard hSeed hRng).evalDist Adv)
        ((idealIndepRoPrf seedCard domCard rngCard hRng).evalDist Adv))
      (roPrfAdvBound qRo seedCard hSeed) := by
  let H_real := realSeededRoPrf seedCard domCard rngCard hSeed hRng
  let H_ideal := idealIndepRoPrf seedCard domCard rngCard hRng
  have hTot : WithinTotalQueries (qPrf + qRo) Adv := withinBudget_withinTotalQueries hBudget
  -- 1. Use top-level `@[expose]` deterministic tree runner and `.inr`-seed tracer:
  let runOnTables {α : Type} := @runPrfOnTables seedCard domCard rngCard α
  let traceInrSeeds {α : Type} := @tracePrfInrSeeds seedCard domCard rngCard α

  -- Row-replacement helper: overwrite row `k` of `H` with `F`:
  let patchRow (k : Fin seedCard) (F : Fin domCard → Fin rngCard)
      (H : Fin (seedCard * domCard) → Fin rngCard) :
      Fin (seedCard * domCard) → Fin rngCard :=
    fun idx =>
      if idx.val / domCard = k.val then
        F ⟨idx.val % domCard, Nat.mod_lt _ hDom⟩
      else
        H idx

  have hPatchAt : ∀ (k : Fin seedCard) (F : Fin domCard → Fin rngCard)
      (H : Fin (seedCard * domCard) → Fin rngCard) (s : Fin seedCard) (x : Fin domCard),
      patchRow k F H (packSeedDom s x) = if s = k then F x else H (packSeedDom s x) := by
    intro k F H s x
    dsimp only [patchRow, packSeedDom]
    have hDiv : (s.val * domCard + x.val) / domCard = s.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hDom, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
    have hMod : (s.val * domCard + x.val) % domCard = x.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
    rw [hDiv]
    by_cases hsk : s = k
    · subst hsk
      simp only [↓reduceIte]
      exact congrArg F (Fin.ext hMod)
    · have hvNe : s.val ≠ k.val := fun h => hsk (Fin.ext h)
      simp [hsk, hvNe]

  -- Fundamental Identical-Until-Bad Lemma on `runOnTables`:
  -- If `k ∉ traceInrSeeds F H t`, then running `t` on `(fun x => patchRow k F H (packSeedDom k x), patchRow k F H)`
  -- returns the **EXACT SAME VALUE** as running `t` on `(F, H)`!
  have hSameOffTrace : ∀ {α : Type}
      (t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) α)
      (k : Fin seedCard) (F : Fin domCard → Fin rngCard)
      (H : Fin (seedCard * domCard) → Fin rngCard),
      k ∉ traceInrSeeds F H t →
      runOnTables (fun x => patchRow k F H (packSeedDom k x)) (patchRow k F H) t =
        runOnTables F H t := by
    intro α t
    induction t with
    | pure a => intros; rfl
    | query op cont ih =>
      intro k F H hNotMem
      cases op with
      | inl x =>
        dsimp only [runOnTables, runPrfOnTables, traceInrSeeds, tracePrfInrSeeds] at hNotMem ⊢
        rw [hPatchAt k F H k x, ite_eq_left rfl]
        exact ih (F x) k F H hNotMem
      | inr sx =>
        rcases sx with ⟨s, x⟩
        dsimp only [runOnTables, runPrfOnTables, traceInrSeeds, tracePrfInrSeeds] at hNotMem ⊢
        have hsk : s ≠ k := fun hEq => hNotMem (hEq ▸ .head _)
        have hNotTail : k ∉ traceInrSeeds F H (cont (H (packSeedDom s x))) :=
          fun hIn => hNotMem (.tail _ hIn)
        rw [hPatchAt k F H s x, ite_eq_right hsk]
        exact ih (H (packSeedDom s x)) k F H hNotTail

  -- 2. Connect `H_ideal.evalDist Adv` to `(D_F.product D_H).map (fun (F, H) => runOnTables F H Adv)`!
  let D_K := uniformFin seedCard hSeed
  let D_F : SampleDist (Fin domCard → Fin rngCard) :=
    (eagerRoHandler domCard rngCard hRng).initDist
  let D_H : SampleDist (Fin (seedCard * domCard) → Fin rngCard) :=
    (eagerRoHandler (seedCard * domCard) rngCard hRng).initDist

  let routeReal (k : Fin seedCard) {α : Type} := @routePrfReal seedCard domCard rngCard α k

  -- Check `H_real.evalFrom (k, cache) t` vs `(lazyRoHandler (seedCard * domCard)).evalFrom cache (routeReal k t)`:
  have hRealToLazy : ∀ (k : Fin seedCard)
      (t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool)
      (cache : RoCache (seedCard * domCard) rngCard),
      (SampleDist.tv
        ((H_real.evalFrom (k, cache) t).map Prod.snd)
        (((lazyRoHandler (seedCard * domCard) rngCard hRng).evalFrom cache (routeReal k t)).map Prod.snd)).num = 0 := by
    intro k t
    induction t with
    | pure b => intro _; exact sampleDist_tv_self _
    | query op cont ih =>
      intro cache
      cases op with
      | inl x =>
        dsimp only [OracleHandler.evalFrom, H_real, realSeededRoPrf, routeReal, routePrfReal, lazyRoHandler]
        cases hcx : cache (packSeedDom k x) with
        | some y =>
          dsimp only
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero ((k, cache), y) _) ?_
          refine tv_zero_trans (ih y cache) ?_
          apply sampleDist_tv_zero_symm
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          exact sampleDist_pure_bind_tv_zero (cache, y) _
        | none =>
          dsimp only
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          refine tv_zero_trans (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _) ?_
          refine tv_zero_trans ?_
            (sampleDist_tv_zero_symm
              (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
                (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _)))
          exact sampleDist_bind_inner_congr_tv_zero (uniformFin rngCard hRng)
            (fun y _ => ih y (cache.insert (packSeedDom k x) y))
      | inr sx =>
        rcases sx with ⟨s, x⟩
        dsimp only [OracleHandler.evalFrom, H_real, realSeededRoPrf, routeReal, routePrfReal, lazyRoHandler]
        cases hcx : cache (packSeedDom s x) with
        | some y =>
          dsimp only
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero ((k, cache), y) _) ?_
          refine tv_zero_trans (ih y cache) ?_
          apply sampleDist_tv_zero_symm
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          exact sampleDist_pure_bind_tv_zero (cache, y) _
        | none =>
          dsimp only
          refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
          refine tv_zero_trans (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _) ?_
          refine tv_zero_trans ?_
            (sampleDist_tv_zero_symm
              (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
                (sampleDist_map_bind_tv_zero (uniformFin rngCard hRng) _ _)))
          exact sampleDist_bind_inner_congr_tv_zero (uniformFin rngCard hRng)
            (fun y _ => ih y (cache.insert (packSeedDom s x) y))

  -- Check `(eagerRoHandler (seedCard * domCard)).evalFrom H (routeReal k t)` vs `runOnTables (fun x => H (packSeedDom k x)) H t`:
  have hEagerRouteReal : ∀ (k : Fin seedCard) (H : Fin (seedCard * domCard) → Fin rngCard)
      (t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool),
      (SampleDist.tv
        (((eagerRoHandler (seedCard * domCard) rngCard hRng).evalFrom H (routeReal k t)).map Prod.snd)
        (SampleDist.pure (runOnTables (fun x => H (packSeedDom k x)) H t))).num = 0 := by
    intro k H t
    induction t with
    | pure b => exact sampleDist_tv_self _
    | query op cont ih =>
      cases op with
      | inl x =>
        dsimp only [routeReal, routePrfReal, OracleHandler.evalFrom, eagerRoHandler, runOnTables, runPrfOnTables]
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        refine tv_zero_trans (sampleDist_pure_bind_tv_zero (H, H (packSeedDom k x)) _) ?_
        exact ih (H (packSeedDom k x))
      | inr sx =>
        rcases sx with ⟨s, x⟩
        dsimp only [routeReal, routePrfReal, OracleHandler.evalFrom, eagerRoHandler, runOnTables, runPrfOnTables]
        refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
        refine tv_zero_trans (sampleDist_pure_bind_tv_zero (H, H (packSeedDom s x)) _) ?_
        exact ih (H (packSeedDom s x))

  -- Combine to express `H_real.evalDist Adv` as `(D_K.product D_H).map (fun (k, H) => runOnTables (fun x => H (packSeedDom k x)) H Adv)`!
  have hRealEagerDist :
      (SampleDist.tv
        (H_real.evalDist Adv)
        ((D_K.product D_H).map (fun (k, H) =>
          runOnTables (fun x => H (packSeedDom k x)) H Adv))).num = 0 := by
    unfold OracleHandler.evalDist
    dsimp only [H_real, realSeededRoPrf]
    refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans (sampleDist_product_bind_tv_zero D_K (SampleDist.pure (fun _ => none)) _) ?_
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero D_K (fun k _ =>
        tv_zero_trans (sampleDist_pure_bind_tv_zero (fun _ => none) _)
          (hRealToLazy k Adv (fun _ => none)))) ?_
    -- Replace `((lazyRoHandler ...).evalFrom empty ...).map Prod.snd` by `(lazyRoHandler ...).evalDist ...`, then `eagerRoHandler`!
    have hLazyEvalFromEmpty : ∀ k,
        (SampleDist.tv
          (((lazyRoHandler (seedCard * domCard) rngCard hRng).evalFrom (fun _ => none) (routeReal k Adv)).map Prod.snd)
          ((eagerRoHandler (seedCard * domCard) rngCard hRng).evalDist (routeReal k Adv))).num = 0 := by
      intro k
      refine tv_zero_trans ?_ (lazyRo_eq_eagerRo_tv_zero hRng (routeReal k Adv))
      unfold OracleHandler.evalDist
      dsimp only [lazyRoHandler]
      apply sampleDist_tv_zero_symm
      refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
      exact sampleDist_pure_bind_tv_zero (fun _ => none) _
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero D_K (fun k _ => hLazyEvalFromEmpty k)) ?_
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero D_K (fun k _ => by
        unfold OracleHandler.evalDist
        refine tv_zero_trans (sampleDist_bind_map_tv_zero D_H _ Prod.snd) ?_
        exact sampleDist_bind_inner_congr_tv_zero D_H (fun H _ => hEagerRouteReal k H Adv))) ?_
    -- Now `D_K.bind (fun k => D_H.bind (fun H => SampleDist.pure (f (k, H))))` has `0` TV to `(D_K.product D_H).map f`!
    refine tv_zero_trans
      (sampleDist_tv_zero_symm
        (sampleDist_product_bind_tv_zero D_K D_H
          (fun p => SampleDist.pure (runOnTables (fun x => p.2 (packSeedDom p.1 x)) p.2 Adv)))) ?_
    have hMapPairEq :
        (D_K.product D_H).map (fun (k, H) => runOnTables (fun x => H (packSeedDom k x)) H Adv) =
        (D_K.product D_H).map (fun p => runOnTables (fun x => p.2 (packSeedDom p.1 x)) p.2 Adv) := rfl
    rw [hMapPairEq, tv_zero_iff_forall_mass]
    intro obs
    have hPer1 : (D_K.product D_H).period
        (fun p => SampleDist.pure (runOnTables (fun x => p.2 (packSeedDom p.1 x)) p.2 Adv)) = 1 :=
      period_const_one _ _ (fun _ _ => rfl)
    have hCardL : ((D_K.product D_H).bind
        (fun p => SampleDist.pure (runOnTables (fun x => p.2 (packSeedDom p.1 x)) p.2 Adv))).card =
        (D_K.product D_H).card * 1 := by
      change (D_K.product D_H).card * (D_K.product D_H).period _ = _; rw [hPer1]
    have hCardR : ((D_K.product D_H).map
        (fun p => runOnTables (fun x => p.2 (packSeedDom p.1 x)) p.2 Adv)).card =
        (D_K.product D_H).card := rfl
    rw [hCardL, hCardR, bind_mass_local, mass_map_local, hPer1, Nat.mul_one]
    have hPureCard1 : ∀ (b : Bool), (SampleDist.pure b).card = 1 := fun _ => rfl
    simp only [hPureCard1, Nat.div_one, Nat.mul_one]
    rfl

  -- Similarly express `H_ideal.evalDist Adv` as `(D_F.product D_H).map (fun (F, H) => runOnTables F H Adv)`!
  -- Notice `H_ideal = parHandler (lazyRoHandler domCard) (lazyPairRoHandler seedCard domCard)`!
  have hIdealToBothEager :
      (SampleDist.tv
        (H_ideal.evalDist Adv)
        ((parHandler
          (eagerRoHandler domCard rngCard hRng)
          (eagerPairRoHandler seedCard domCard rngCard hRng)).evalDist Adv)).num = 0 := by
    have hHopA := (oracleEmulates_bunched_frame
      (lazyPairRoHandler seedCard domCard rngCard hRng)
      rngCard hRng (lazyPairRoHandler_card_dvd hRng)
      (lazyRo_emulates_eagerRo (domCard := domCard) [] hRng (qPrf + qRo))).2 Adv hTot
    have hLeZeroToNum : ∀ {d₁ d₂ : SampleDist Bool},
        QProb.le (SampleDist.tv d₁ d₂) QProb.zero → (SampleDist.tv d₁ d₂).num = 0 := by
      intro d₁ d₂ hLe
      unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hLe
      simp only [QProb.zero, Aurora.Proof.Soundcalc.ExactRat.zero, Nat.zero_mul, Nat.mul_one,
        Nat.le_zero] at hLe
      exact hLe
    have hIdLiftZero : ∀ (M_L : OracleHandler (RoIn domCard) (RoOut domCard rngCard))
        (M_R : OracleHandler (Fin seedCard × Fin domCard) (fun _ => Fin rngCard)),
        (SampleDist.tv
          ((((OracleSim.id _ _).liftFrame _ _).wrap (parHandler M_L M_R)).evalDist Adv)
          ((parHandler M_L M_R).evalDist Adv)).num = 0 := by
      intro M_L M_R
      refine tv_zero_trans (liftFrame_wrap_parHandler_tv_zero (OracleSim.id _ _) M_L M_R Adv) ?_
      let P1 := parHandler ((OracleSim.id _ _).wrap M_L) M_R
      let P2 := parHandler M_L M_R
      have hRel : ∀ (mSt : M_L.State) (rSt : M_R.State),
          (SampleDist.tv
            ((P1.evalFrom (((), mSt), rSt) Adv).map Prod.snd)
            ((P2.evalFrom (mSt, rSt) Adv).map Prod.snd)).num = 0 := by
        intro mSt rSt
        refine evalFrom_rel_tv_zero P1 P2 (fun s1 s2 => s1 = (((), s2.1), s2.2)) ?_
          Adv (((), mSt), rSt) (mSt, rSt) rfl
        intro γ _ s1 ⟨m₀, r₀⟩ hEq op k₁ k₂ hk
        subst hEq
        dsimp only
        cases op with
        | inl x =>
          have hEqL : (P1.handle (((), m₀), r₀) (.inl x)).bind k₁ =
              ((((M_L.handle m₀ x).bind (fun p => SampleDist.pure (p.1, ((), p.2)))).map
                (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).map
                  (fun (s₁', r₁) => ((s₁', r₀), r₁))).bind k₁ := rfl
          have hEqR : (P2.handle (m₀, r₀) (.inl x)).bind k₂ =
              ((M_L.handle m₀ x).map (fun (s₁', r₁) => ((s₁', r₀), r₁))).bind k₂ := rfl
          refine tv_zero_of_eq hEqL hEqR ?_
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_bind_assoc_tv_zero
          apply sampleDist_bind_inner_congr_tv_zero
          rintro ⟨m', y⟩ _
          dsimp only
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero (m', ((), y)) _) ?_
          exact hk ((((), m'), r₀), y) ((m', r₀), y) rfl rfl
        | inr sx =>
          have hEqL : (P1.handle (((), m₀), r₀) (.inr sx)).bind k₁ =
              ((M_R.handle r₀ sx).map (fun (s₂', r₂) => ((((), m₀), s₂'), r₂))).bind k₁ := rfl
          have hEqR : (P2.handle (m₀, r₀) (.inr sx)).bind k₂ =
              ((M_R.handle r₀ sx).map (fun (s₂', r₂) => ((m₀, s₂'), r₂))).bind k₂ := rfl
          refine tv_zero_of_eq hEqL hEqR ?_
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply sampleDist_bind_inner_congr_tv_zero
          rintro ⟨r', y⟩ _
          exact hk ((((), m₀), r'), y) ((m₀, r'), y) rfl rfl
      unfold OracleHandler.evalDist
      refine tv_zero_trans
        (sampleDist_bind_map_tv_zero P1.initDist (fun st => P1.evalFrom st Adv) Prod.snd) ?_
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm
          (sampleDist_bind_map_tv_zero P2.initDist (fun st => P2.evalFrom st Adv) Prod.snd))
      have hInit1 : P1.initDist = ((SampleDist.pure ()).product M_L.initDist).product M_R.initDist := rfl
      have hInit2 : P2.initDist = M_L.initDist.product M_R.initDist := rfl
      rw [hInit1, hInit2]
      refine tv_zero_trans
        (sampleDist_product_bind_tv_zero ((SampleDist.pure ()).product M_L.initDist) M_R.initDist
          (fun p => (P1.evalFrom p Adv).map Prod.snd)) ?_
      refine tv_zero_trans
        (sampleDist_product_bind_tv_zero (SampleDist.pure ()) M_L.initDist
          (fun um => M_R.initDist.bind (fun rSt => (P1.evalFrom (um, rSt) Adv).map Prod.snd))) ?_
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero () _) ?_
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero M_L.initDist (fun mSt _ =>
          sampleDist_bind_inner_congr_tv_zero M_R.initDist (fun rSt _ => hRel mSt rSt))) ?_
      exact sampleDist_tv_zero_symm
        (sampleDist_product_bind_tv_zero M_L.initDist M_R.initDist
          (fun p => (P2.evalFrom p Adv).map Prod.snd))
    have hZeroA :
        (SampleDist.tv
          (H_ideal.evalDist Adv)
          ((parHandler (eagerRoHandler domCard rngCard hRng)
            (lazyPairRoHandler seedCard domCard rngCard hRng)).evalDist Adv)).num = 0 :=
      tv_zero_trans (hLeZeroToNum hHopA) (hIdLiftZero _ _)
    let swapComp {α : Type} := @swapPrfComp seedCard domCard rngCard α
    have hSwapBudget : WithinTotalQueries (qPrf + qRo) (swapComp Adv) := by
      have aux : ∀ {q : Nat} {t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool},
          WithinTotalQueries q t → WithinTotalQueries q (swapComp t) := by
        intro q t ht
        induction ht with
        | pure n a => exact .pure n a
        | query op cont _ ih =>
          cases op with
          | inl x => exact .query (Sum.inr x) _ ih
          | inr sx => exact .query (Sum.inl sx) _ ih
      exact aux hTot
    have hSwapPar : ∀ (M_R : OracleHandler (Fin seedCard × Fin domCard) (fun _ => Fin rngCard)),
        (SampleDist.tv
          ((parHandler (eagerRoHandler domCard rngCard hRng) M_R).evalDist Adv)
          ((parHandler M_R (eagerRoHandler domCard rngCard hRng)).evalDist (swapComp Adv))).num = 0 := by
      intro M_R
      let E_L := eagerRoHandler domCard rngCard hRng
      have hFrom : ∀ (t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool)
          (f : E_L.State) (r : M_R.State),
          (SampleDist.tv
            (((parHandler E_L M_R).evalFrom (f, r) t).map Prod.snd)
            (((parHandler M_R E_L).evalFrom (r, f) (swapComp t)).map Prod.snd)).num = 0 := by
        intro t
        induction t with
        | pure b => intros; exact sampleDist_tv_self _
        | query op cont ih =>
          intro f r
          cases op with
          | inl x =>
            have hEvL : (parHandler E_L M_R).evalFrom (f, r) (.query (.inl x) cont) =
                ((SampleDist.pure (f, f x)).map (fun (s₁', r₁) => ((s₁', r), r₁))).bind
                  (fun p => (parHandler E_L M_R).evalFrom p.1 (cont p.2)) := rfl
            have hEvR : (parHandler M_R E_L).evalFrom (r, f) (swapComp (.query (.inl x) cont)) =
                ((SampleDist.pure (f, f x)).map (fun (s₂', r₂) => ((r, s₂'), r₂))).bind
                  (fun p => (parHandler M_R E_L).evalFrom p.1 (swapComp (cont p.2))) := rfl
            rw [hEvL, hEvR]
            apply tv_zero_trans
            · apply sampleDist_bind_map_tv_zero
            apply tv_zero_trans
            · apply sampleDist_map_bind_tv_zero
            refine tv_zero_trans (sampleDist_pure_bind_tv_zero (f, f x) _) ?_
            refine tv_zero_trans (ih (f x) f r) ?_
            apply sampleDist_tv_zero_symm
            apply tv_zero_trans
            · apply sampleDist_bind_map_tv_zero
            apply tv_zero_trans
            · apply sampleDist_map_bind_tv_zero
            exact sampleDist_pure_bind_tv_zero (f, f x) _
          | inr sx =>
            have hEvL : (parHandler E_L M_R).evalFrom (f, r) (.query (.inr sx) cont) =
                ((M_R.handle r sx).map (fun (s₂', r₂) => ((f, s₂'), r₂))).bind
                  (fun p => (parHandler E_L M_R).evalFrom p.1 (cont p.2)) := rfl
            have hEvR : (parHandler M_R E_L).evalFrom (r, f) (swapComp (.query (.inr sx) cont)) =
                ((M_R.handle r sx).map (fun (s₁', r₁) => ((s₁', f), r₁))).bind
                  (fun p => (parHandler M_R E_L).evalFrom p.1 (swapComp (cont p.2))) := rfl
            rw [hEvL, hEvR]
            apply tv_zero_trans
            · apply sampleDist_bind_map_tv_zero
            apply tv_zero_trans
            · apply sampleDist_map_bind_tv_zero
            apply sampleDist_tv_zero_symm
            apply tv_zero_trans
            · apply sampleDist_bind_map_tv_zero
            apply tv_zero_trans
            · apply sampleDist_map_bind_tv_zero
            apply sampleDist_tv_zero_symm
            exact sampleDist_bind_inner_congr_tv_zero (M_R.handle r sx)
              (fun ⟨r', y⟩ _ => ih y f r')
      let P_LM := parHandler E_L M_R
      let P_ML := parHandler M_R E_L
      change (SampleDist.tv (P_LM.evalDist Adv) (P_ML.evalDist (swapComp Adv))).num = 0
      unfold OracleHandler.evalDist
      refine tv_zero_trans
        (sampleDist_bind_map_tv_zero P_LM.initDist (fun st => P_LM.evalFrom st Adv) Prod.snd) ?_
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm
          (sampleDist_bind_map_tv_zero P_ML.initDist (fun st => P_ML.evalFrom st (swapComp Adv)) Prod.snd))
      have hIL : P_LM.initDist = E_L.initDist.product M_R.initDist := rfl
      have hIM : P_ML.initDist = M_R.initDist.product E_L.initDist := rfl
      rw [hIL, hIM]
      refine tv_zero_trans
        (sampleDist_product_bind_tv_zero E_L.initDist M_R.initDist
          (fun p => (P_LM.evalFrom p Adv).map Prod.snd)) ?_
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero E_L.initDist (fun f _ =>
          sampleDist_bind_inner_congr_tv_zero M_R.initDist (fun r _ => hFrom Adv f r))) ?_
      refine tv_zero_trans
        (sampleDist_bind_comm_tv_zero E_L.initDist M_R.initDist
          (fun f r => (P_ML.evalFrom (r, f) (swapComp Adv)).map Prod.snd)) ?_
      exact sampleDist_tv_zero_symm
        (sampleDist_product_bind_tv_zero M_R.initDist E_L.initDist
          (fun p => (P_ML.evalFrom p (swapComp Adv)).map Prod.snd))
    have hHopB := (oracleEmulates_bunched_frame
      (eagerRoHandler domCard rngCard hRng)
      1 Nat.zero_lt_one (fun _ _ => Nat.dvd_refl 1)
      (lazyPairRo_emulates_eagerPairRo [] hRng (qPrf + qRo))).2 (swapComp Adv) hSwapBudget
    have hStripSwapped :
        (SampleDist.tv
          ((((OracleSim.id _ _).liftFrame _ _).wrap
            (parHandler (eagerPairRoHandler seedCard domCard rngCard hRng)
              (eagerRoHandler domCard rngCard hRng))).evalDist (swapComp Adv))
          ((parHandler (eagerPairRoHandler seedCard domCard rngCard hRng)
            (eagerRoHandler domCard rngCard hRng)).evalDist (swapComp Adv))).num = 0 := by
      let E_R := eagerPairRoHandler seedCard domCard rngCard hRng
      let E_L := eagerRoHandler domCard rngCard hRng
      refine tv_zero_trans (liftFrame_wrap_parHandler_tv_zero (OracleSim.id _ _) E_R E_L (swapComp Adv)) ?_
      let P1 := parHandler ((OracleSim.id _ _).wrap E_R) E_L
      let P2 := parHandler E_R E_L
      have hRel : ∀ (rSt : E_R.State) (lSt : E_L.State),
          (SampleDist.tv
            ((P1.evalFrom (((), rSt), lSt) (swapComp Adv)).map Prod.snd)
            ((P2.evalFrom (rSt, lSt) (swapComp Adv)).map Prod.snd)).num = 0 := by
        intro rSt lSt
        refine evalFrom_rel_tv_zero P1 P2 (fun s1 s2 => s1 = (((), s2.1), s2.2)) ?_
          (swapComp Adv) (((), rSt), lSt) (rSt, lSt) rfl
        intro γ _ s1 ⟨r₀, l₀⟩ hEq op k₁ k₂ hk
        subst hEq
        dsimp only
        cases op with
        | inl sx =>
          have hEqL : (P1.handle (((), r₀), l₀) (.inl sx)).bind k₁ =
              ((((E_R.handle r₀ sx).bind (fun p => SampleDist.pure (p.1, ((), p.2)))).map
                (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).map
                  (fun (s₁', r₁) => ((s₁', l₀), r₁))).bind k₁ := rfl
          have hEqR : (P2.handle (r₀, l₀) (.inl sx)).bind k₂ =
              ((E_R.handle r₀ sx).map (fun (s₁', r₁) => ((s₁', l₀), r₁))).bind k₂ := rfl
          refine tv_zero_of_eq hEqL hEqR ?_
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_bind_assoc_tv_zero
          apply sampleDist_bind_inner_congr_tv_zero
          rintro ⟨r', y⟩ _
          dsimp only
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero (r', ((), y)) _) ?_
          exact hk ((((), r'), l₀), y) ((r', l₀), y) rfl rfl
        | inr x =>
          have hEqL : (P1.handle (((), r₀), l₀) (.inr x)).bind k₁ =
              ((E_L.handle l₀ x).map (fun (s₂', r₂) => ((((), r₀), s₂'), r₂))).bind k₁ := rfl
          have hEqR : (P2.handle (r₀, l₀) (.inr x)).bind k₂ =
              ((E_L.handle l₀ x).map (fun (s₂', r₂) => ((r₀, s₂'), r₂))).bind k₂ := rfl
          refine tv_zero_of_eq hEqL hEqR ?_
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          apply sampleDist_tv_zero_symm
          apply sampleDist_bind_inner_congr_tv_zero
          rintro ⟨l', y⟩ _
          exact hk ((((), r₀), l'), y) ((r₀, l'), y) rfl rfl
      unfold OracleHandler.evalDist
      refine tv_zero_trans
        (sampleDist_bind_map_tv_zero P1.initDist (fun st => P1.evalFrom st (swapComp Adv)) Prod.snd) ?_
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm
          (sampleDist_bind_map_tv_zero P2.initDist (fun st => P2.evalFrom st (swapComp Adv)) Prod.snd))
      have hInit1 : P1.initDist = ((SampleDist.pure ()).product E_R.initDist).product E_L.initDist := rfl
      have hInit2 : P2.initDist = E_R.initDist.product E_L.initDist := rfl
      rw [hInit1, hInit2]
      refine tv_zero_trans
        (sampleDist_product_bind_tv_zero ((SampleDist.pure ()).product E_R.initDist) E_L.initDist
          (fun p => (P1.evalFrom p (swapComp Adv)).map Prod.snd)) ?_
      refine tv_zero_trans
        (sampleDist_product_bind_tv_zero (SampleDist.pure ()) E_R.initDist
          (fun ur => E_L.initDist.bind (fun lSt => (P1.evalFrom (ur, lSt) (swapComp Adv)).map Prod.snd))) ?_
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero () _) ?_
      refine tv_zero_trans
        (sampleDist_bind_inner_congr_tv_zero E_R.initDist (fun rSt _ =>
          sampleDist_bind_inner_congr_tv_zero E_L.initDist (fun lSt _ => hRel rSt lSt))) ?_
      exact sampleDist_tv_zero_symm
        (sampleDist_product_bind_tv_zero E_R.initDist E_L.initDist
          (fun p => (P2.evalFrom p (swapComp Adv)).map Prod.snd))
    refine tv_zero_trans hZeroA ?_
    refine tv_zero_trans (hSwapPar _) ?_
    refine tv_zero_trans (hLeZeroToNum hHopB) ?_
    refine tv_zero_trans hStripSwapped ?_
    exact sampleDist_tv_zero_symm (hSwapPar _)

  -- Connect `parHandler (eagerRo domCard) (eagerPairRo seedCard domCard)` to `(D_F.product D_H).map (fun (F, H) => runOnTables F H Adv)`!
  have hBothEagerToRun :
      (SampleDist.tv
        ((parHandler
          (eagerRoHandler domCard rngCard hRng)
          (eagerPairRoHandler seedCard domCard rngCard hRng)).evalDist Adv)
        ((D_F.product D_H).map (fun (F, H) => runOnTables F H Adv))).num = 0 := by
    let P_E := parHandler (eagerRoHandler domCard rngCard hRng)
      (eagerPairRoHandler seedCard domCard rngCard hRng)
    have hEvalE : ∀ (t : OracleComp (PrfRoIn seedCard domCard) (PrfRoOut seedCard domCard rngCard) Bool)
        (F : Fin domCard → Fin rngCard) (H : Fin (seedCard * domCard) → Fin rngCard),
        (SampleDist.tv
          ((P_E.evalFrom (F, H) t).map Prod.snd)
          (SampleDist.pure (runOnTables F H t))).num = 0 := by
      intro t
      induction t with
      | pure b => intros; exact sampleDist_tv_self _
      | query op cont ih =>
        intro F H
        cases op with
        | inl x =>
          have hEv : P_E.evalFrom (F, H) (.query (.inl x) cont) =
              ((SampleDist.pure (F, F x)).map (fun (s₁', r₁) => ((s₁', H), r₁))).bind
                (fun p => P_E.evalFrom p.1 (cont p.2)) := rfl
          have hRun : runOnTables F H (.query (.inl x) cont) = runOnTables F H (cont (F x)) := rfl
          rw [hEv, hRun]
          apply tv_zero_trans
          · apply sampleDist_bind_map_tv_zero
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero (F, F x) _) ?_
          exact ih (F x) F H
        | inr sx =>
          rcases sx with ⟨s, x⟩
          have hEv : P_E.evalFrom (F, H) (.query (.inr (s, x)) cont) =
              ((SampleDist.pure (H, H (packSeedDom s x))).map (fun (s₂', r₂) => ((F, s₂'), r₂))).bind
                (fun p => P_E.evalFrom p.1 (cont p.2)) := rfl
          have hRun : runOnTables F H (.query (.inr (s, x)) cont) =
              runOnTables F H (cont (H (packSeedDom s x))) := rfl
          rw [hEv, hRun]
          apply tv_zero_trans
          · apply sampleDist_bind_map_tv_zero
          apply tv_zero_trans
          · apply sampleDist_map_bind_tv_zero
          refine tv_zero_trans (sampleDist_pure_bind_tv_zero (H, H (packSeedDom s x)) _) ?_
          exact ih (H (packSeedDom s x)) F H
    change (SampleDist.tv (P_E.evalDist Adv) ((D_F.product D_H).map (fun (F, H) => runOnTables F H Adv))).num = 0
    unfold OracleHandler.evalDist
    refine tv_zero_trans
      (sampleDist_bind_map_tv_zero P_E.initDist (fun st => P_E.evalFrom st Adv) Prod.snd) ?_
    have hInitPE : P_E.initDist = D_F.product D_H := rfl
    rw [hInitPE]
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero (D_F.product D_H)
        (fun p _ => hEvalE Adv p.1 p.2)) ?_
    have hMapPairEq2 :
        (D_F.product D_H).map (fun (F, H) => runOnTables F H Adv) =
        (D_F.product D_H).map (fun p => runOnTables p.1 p.2 Adv) := rfl
    rw [hMapPairEq2, tv_zero_iff_forall_mass]
    intro obs
    have hPer1 : (D_F.product D_H).period (fun p => SampleDist.pure (runOnTables p.1 p.2 Adv)) = 1 :=
      period_const_one _ _ (fun _ _ => rfl)
    have hCardL : ((D_F.product D_H).bind (fun p => SampleDist.pure (runOnTables p.1 p.2 Adv))).card =
        (D_F.product D_H).card * 1 := by
      change (D_F.product D_H).card * (D_F.product D_H).period _ = _; rw [hPer1]
    have hCardR : ((D_F.product D_H).map (fun p => runOnTables p.1 p.2 Adv)).card =
        (D_F.product D_H).card := rfl
    rw [hCardL, hCardR, bind_mass_local, mass_map_local, hPer1, Nat.mul_one]
    have hPureCard2 : ∀ (b : Bool), (SampleDist.pure b).card = 1 := fun _ => rfl
    simp only [hPureCard2, Nat.div_one, Nat.mul_one]
    rfl

  have hIdealEagerDist :
      (SampleDist.tv
        (H_ideal.evalDist Adv)
        ((D_F.product D_H).map (fun (F, H) => runOnTables F H Adv))).num = 0 :=
    tv_zero_trans hIdealToBothEager hBothEagerToRun

  -- 3. Now exhibit the explicit joint `ApproxCoupling` `μ : SampleDist (Bool × Bool)` on
  --    `D_joint := D_K.product (D_F.product D_H)`!
  refine sampleDist_tv_le_of_zero_left hRealEagerDist
    (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm hIdealEagerDist) ?_)
  apply approxCoupling_eq_tv_le
  let D_joint := D_K.product (D_F.product D_H)
  let μ : SampleDist (Bool × Bool) := D_joint.map fun (k, (F, H)) =>
    let H' := patchRow k F H
    (runOnTables (fun x => H' (packSeedDom k x)) H' Adv, runOnTables F H Adv)
  refine ⟨μ, ?_, ?_, ?_⟩
  · -- First marginal `μ.map Prod.fst` has `0` TV to `(D_K.product D_H).map ...`!
    -- For fixed `k`, `(F, H) ↦ (fun x => H (packSeedDom k x), patchRow k F H)` swaps row `k`
    -- between `F` and `H`. It is an involution of `D_F × D_H`, so `patchRow k F H` is uniform.
    rw [tv_zero_iff_forall_mass]
    intro obs
    have hMapFst : (μ.map Prod.fst).mass obs =
        D_joint.mass (fun (k, (F, H)) =>
          let H' := patchRow k F H
          obs (runOnTables (fun x => H' (packSeedDom k x)) H' Adv)) := by
      dsimp only [μ]; rw [mass_map_local, mass_map_local]
    rw [hMapFst]
    have hCardMu : (μ.map Prod.fst).card = D_K.card * (D_F.card * D_H.card) := rfl
    have hCardReal : ((D_K.product D_H).map (fun (k, H) =>
        runOnTables (fun x => H (packSeedDom k x)) H Adv)).card = D_K.card * D_H.card := rfl
    rw [hCardMu, hCardReal, mass_map_local, product_mass_local, product_mass_local]
    -- Show that for EVERY fixed `k : Fin seedCard`,
    -- `(D_F.product D_H).mass (fun (F, H) => g (patchRow k F H)) = D_F.card * D_H.mass g`!
    have hRowPreserve : ∀ (k : Fin seedCard) (g : (Fin (seedCard * domCard) → Fin rngCard) → Nat),
        (D_F.product D_H).mass (fun (F, H) => g (patchRow k F H)) = D_F.card * D_H.mass g := by
      intro k g
      let allF := allFinTables rngCard domCard
      let allH := allFinTables rngCard (seedCard * domCard)
      have hValsF : D_F.vals = allF := get_finRange_map _
      have hValsH : D_H.vals = allH := get_finRange_map _
      let pairsFH : List ((Fin domCard → Fin rngCard) × (Fin (seedCard * domCard) → Fin rngCard)) :=
        allF.flatMap fun F => allH.map fun H => (F, H)
      have hProdAsFlat : ∀ fn : (Fin domCard → Fin rngCard) × (Fin (seedCard * domCard) → Fin rngCard) → Nat,
          (D_F.product D_H).mass fn = listSumNat (pairsFH.map fn) := by
        intro fn
        rw [product_mass_local]
        unfold SampleDist.mass
        rw [hValsF, hValsH]
        have hApp : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
          intro a b; induction a with
          | nil => simp [listSumNat]
          | cons u us ih => simp [listSumNat, ih, Nat.add_assoc]
        have aux : ∀ fs : List (Fin domCard → Fin rngCard),
            listSumNat (fs.map fun F => listSumNat (allH.map fun H => fn (F, H))) =
            listSumNat ((fs.flatMap fun F => allH.map fun H => (F, H)).map fn) := by
          intro fs; induction fs with
          | nil => rfl
          | cons F rest ih =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append, listSumNat, hApp, ih,
              List.map_map, Function.comp_def]
        exact aux allF
      let swapFH : (Fin domCard → Fin rngCard) × (Fin (seedCard * domCard) → Fin rngCard) →
          (Fin domCard → Fin rngCard) × (Fin (seedCard * domCard) → Fin rngCard) :=
        fun (F, H) => (fun x => H (packSeedDom k x), patchRow k F H)
      have hSwapInvol : ∀ p, swapFH (swapFH p) = p := by
        rintro ⟨F, H⟩
        dsimp only [swapFH]
        apply Prod.ext
        · funext x; exact (hPatchAt k F H k x).trans (ite_eq_left rfl)
        · funext idx
          dsimp only [patchRow]
          by_cases hDiv : idx.val / domCard = k.val
          · simp only [hDiv, ↓reduceIte, packSeedDom]
            congr 1; apply Fin.ext; dsimp only
            rw [← hDiv, Nat.mul_comm (idx.val / domCard) domCard, Nat.div_add_mod]
          · simp [hDiv]
      have hNodupPairs : VecNodup pairsFH := by
        have hApp : ∀ {α : Type} (l₁ l₂ : List α), VecNodup l₁ → VecNodup l₂ →
            (∀ z ∈ l₁, z ∉ l₂) → VecNodup (l₁ ++ l₂) := by
          intro α l₁ l₂ h1 h2 hDisj
          induction h1 with
          | nil => exact h2
          | @cons u us hNot _ ih =>
            refine .cons ?_ (ih fun z hz => hDisj z (.tail _ hz))
            intro hMem; rcases List.mem_append.mp hMem with h1 | h2
            · exact hNot h1
            · exact hDisj u (.head _) h2
        have hRow : ∀ (F : Fin domCard → Fin rngCard) (hs : List (Fin (seedCard * domCard) → Fin rngCard)),
            VecNodup hs → VecNodup (hs.map fun H => (F, H)) := by
          intro F hs hnd; induction hnd with
          | nil => exact .nil
          | @cons H rest hNot _ ih =>
            refine .cons ?_ ih
            intro hIn; obtain ⟨H', hH', hEq⟩ := List.mem_map.mp hIn
            exact hNot ((Prod.mk.inj hEq).2 ▸ hH')
        have aux : ∀ fs : List (Fin domCard → Fin rngCard), VecNodup fs →
            VecNodup (fs.flatMap fun F => allH.map fun H => (F, H)) := by
          intro fs hfs; induction hfs with
          | nil => exact .nil
          | @cons F rest hNotF _ ih =>
            simp only [List.flatMap_cons]
            refine hApp _ _ (hRow F allH (allFinTables_nodup rngCard _)) ih ?_
            intro p hp1 hp2
            obtain ⟨H1, _, rfl⟩ := List.mem_map.mp hp1
            obtain ⟨F', hF', hp2'⟩ := List.mem_flatMap.mp hp2
            obtain ⟨H2, _, hEq⟩ := List.mem_map.mp hp2'
            exact hNotF ((Prod.mk.inj hEq).1 ▸ hF')
        exact aux allF (allFinTables_nodup rngCard domCard)
      have hNodupMapped : VecNodup (pairsFH.map swapFH) := by
        have hInj : ∀ p₁ p₂, swapFH p₁ = swapFH p₂ → p₁ = p₂ := by
          intro p₁ p₂ hEq
          have := congrArg swapFH hEq
          rwa [hSwapInvol p₁, hSwapInvol p₂] at this
        have aux : ∀ l, VecNodup l → VecNodup (l.map swapFH) := by
          intro l hl; induction hl with
          | nil => exact .nil
          | @cons a as hNot _ ih =>
            refine .cons ?_ ih
            intro hIn; obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hIn
            exact hNot (hInj b a hEq ▸ hb)
        exact aux pairsFH hNodupPairs
      rw [hProdAsFlat]
      have hPermSum :
          listSumNat (pairsFH.map fun (F, H) => g (patchRow k F H)) =
            listSumNat (pairsFH.map fun p => g p.2) := by
        have hMapComp :
            pairsFH.map (fun (F, H) => g (patchRow k F H)) =
              (pairsFH.map swapFH).map (fun p => g p.2) := by
          rw [List.map_map]; rfl
        rw [hMapComp]
        apply listSumNat_map_eq_of_support (fun p => g p.2)
          (pairsFH.map swapFH) pairsFH hNodupMapped hNodupPairs
        intro ⟨F, H⟩ _
        constructor
        · intro _
          exact List.mem_flatMap.mpr ⟨F, mem_allFinTables rngCard F,
            List.mem_map.mpr ⟨H, mem_allFinTables rngCard H, rfl⟩⟩
        · intro _
          refine List.mem_map.mpr ⟨swapFH (F, H), ?_, hSwapInvol (F, H)⟩
          exact List.mem_flatMap.mpr ⟨(swapFH (F, H)).1, mem_allFinTables rngCard _,
            List.mem_map.mpr ⟨(swapFH (F, H)).2, mem_allFinTables rngCard _, rfl⟩⟩
      rw [hPermSum, ← hProdAsFlat (fun p => g p.2), product_mass_local]
      dsimp only
      rw [mass_const_local]
    unfold SampleDist.mass
    rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    refine congrArg listSumNat (List.map_congr_left fun k _ => ?_)
    have hUse := hRowPreserve k (fun H' => obs (runOnTables (fun x => H' (packSeedDom k x)) H' Adv))
    unfold SampleDist.mass at hUse
    rw [hUse]
    ac_rfl
  · -- Second marginal `μ.map Prod.snd` has `0` TV to `(D_F.product D_H).map (fun (F, H) => runOnTables F H Adv)`!
    rw [tv_zero_iff_forall_mass]
    intro obs
    have hMapSnd : (μ.map Prod.snd).mass obs =
        D_joint.mass (fun p => obs (runOnTables p.2.1 p.2.2 Adv)) := by
      dsimp only [μ]
      rw [mass_map_local, mass_map_local]
    rw [hMapSnd]
    have hCardMu : (μ.map Prod.snd).card = D_K.card * (D_F.card * D_H.card) := rfl
    have hCardIdeal : ((D_F.product D_H).map (fun (F, H) => runOnTables F H Adv)).card =
        D_F.card * D_H.card := rfl
    have hMapIdealEq :
        (D_F.product D_H).map (fun (F, H) => runOnTables F H Adv) =
        (D_F.product D_H).map (fun q => runOnTables q.1 q.2 Adv) := rfl
    rw [hCardMu, hCardIdeal, hMapIdealEq, mass_map_local]
    change (D_K.product (D_F.product D_H)).mass (fun p => obs (runOnTables p.2.1 p.2.2 Adv)) *
        (D_F.card * D_H.card) = _
    rw [product_mass_local]
    dsimp only
    rw [mass_const_local]
    ac_rfl
  · -- Failure probability `μ.probOf (fun p => !(p.1 == p.2)) ≤ qRo / seedCard`!
    unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le roPrfAdvBound SampleDist.probOf
    dsimp only
    rw [filter_length_eq_sum]
    have hCardMu : μ.card = D_K.card * (D_F.card * D_H.card) := rfl
    have hDKCard : D_K.card = seedCard := rfl
    -- Express `((finRange μ.card).map ...)` as `D_joint.mass ...` and swap `(F, H)` outside `k`!
    have hMassMu :
        listSumNat ((finRange μ.card).map fun i => if !((μ.sample i).1 == (μ.sample i).2) then 1 else 0) =
        (D_F.product D_H).mass (fun (F, H) =>
          D_K.mass (fun k =>
            let H' := patchRow k F H
            if !(runOnTables (fun x => H' (packSeedDom k x)) H' Adv == runOnTables F H Adv) then 1 else 0)) := by
      have h1 :
          listSumNat ((finRange μ.card).map fun i => if !((μ.sample i).1 == (μ.sample i).2) then 1 else 0) =
          μ.mass (fun p => if !(p.1 == p.2) then 1 else 0) := by
        unfold SampleDist.mass SampleDist.vals
        rw [List.map_map]; rfl
      rw [h1]
      dsimp only [μ]
      rw [mass_map_local, product_mass_local]
      unfold SampleDist.mass
      exact listSumNat_map_swap D_K.vals (D_F.product D_H).vals _
    rw [hMassMu, hCardMu, hDKCard]
    -- For every fixed `(F, H)`, whenever `runOnTables ... ≠ runOnTables F H Adv`, `k ∈ traceInrSeeds F H Adv`,
    -- and there are at most `(traceInrSeeds F H Adv).length ≤ qRo` such values of `k` in `finRange seedCard`!
    have hPerFH : ∀ p ∈ (D_F.product D_H).vals,
        D_K.mass (fun k =>
          let H' := patchRow k p.1 p.2
          if !(runOnTables (fun x => H' (packSeedDom k x)) H' Adv == runOnTables p.1 p.2 Adv) then 1 else 0) ≤
        qRo := by
      rintro ⟨F, H⟩ _
      let badSeeds := traceInrSeeds F H Adv
      have hValsK : D_K.vals = finRange seedCard := List.map_id _
      unfold SampleDist.mass
      rw [hValsK]
      -- Pointwise: if `!(a == b)` is true, then `a ≠ b`, so by `hSameOffTrace`, `k ∈ badSeeds`!
      have hLeMem :
          listSumNat ((finRange seedCard).map fun k =>
            let H' := patchRow k F H
            if !(runOnTables (fun x => H' (packSeedDom k x)) H' Adv == runOnTables F H Adv) then 1 else 0) ≤
          listSumNat ((finRange seedCard).map fun k => if memBool k badSeeds then 1 else 0) := by
        apply listSumNat_map_le
        intro k _
        dsimp only
        cases hEqB : (runOnTables (fun x => patchRow k F H (packSeedDom k x)) (patchRow k F H) Adv ==
            runOnTables F H Adv) with
        | true => simp
        | false =>
          have hNe : runOnTables (fun x => patchRow k F H (packSeedDom k x)) (patchRow k F H) Adv ≠
              runOnTables F H Adv := fun h => by rw [beq_iff_eq.mpr h] at hEqB; cases hEqB
          have hIn : k ∈ badSeeds := by
            by_cases hkIn : k ∈ badSeeds
            · exact hkIn
            · exact False.elim (hNe (hSameOffTrace Adv k F H hkIn))
          rw [(memBool_eq_true_iff k badSeeds).mpr hIn]
          exact Nat.le_refl 1
      -- And `∑_{k ∈ finRange seedCard} [k ∈ badSeeds] ≤ badSeeds.length` since `finRange seedCard` is `VecNodup`!
      have hSubLen : ∀ (bs : List (Fin seedCard)),
          listSumNat ((finRange seedCard).map fun k => if memBool k bs then 1 else 0) ≤ bs.length := by
        intro bs
        induction bs with
        | nil =>
          simp only [List.length_nil]
          have h0 : listSumNat ((finRange seedCard).map fun _ => 0) = 0 := by
            rw [listSumNat_map_const, Nat.mul_zero]
          exact Nat.le_of_eq h0
        | cons b rest ih =>
          have hPoint : ∀ k : Fin seedCard,
              (if memBool k (b :: rest) then 1 else 0) ≤
              (if b = k then 1 else 0) + (if memBool k rest then 1 else 0) := by
            intro k
            by_cases hbk : b = k
            · subst hbk; simp [memBool]
            · have hkb : k ≠ b := fun e => hbk e.symm
              simp [memBool, hbk, hkb]
          refine Nat.le_trans (listSumNat_map_le _ _ _ fun k _ => hPoint k) ?_
          rw [listSumNat_map_add,
              listSumNat_map_single (finRange seedCard) (nodup_finRange seedCard) b (mem_finRange b) 1,
              List.length_cons, Nat.add_comm 1]
          exact Nat.add_le_add_right ih 1
      exact Nat.le_trans hLeMem (Nat.le_trans (hSubLen badSeeds) (tracePrfInrSeeds_length_le hBudget F H))
    have hTotalMassLe :
        (D_F.product D_H).mass (fun (F, H) =>
          D_K.mass (fun k =>
            let H' := patchRow k F H
            if !(runOnTables (fun x => H' (packSeedDom k x)) H' Adv == runOnTables F H Adv) then 1 else 0)) ≤
        (D_F.card * D_H.card) * qRo := by
      have h1 : (D_F.product D_H).mass (fun (F, H) =>
          D_K.mass (fun k =>
            let H' := patchRow k F H
            if !(runOnTables (fun x => H' (packSeedDom k x)) H' Adv == runOnTables F H Adv) then 1 else 0)) ≤
          (D_F.product D_H).mass (fun _ => qRo) :=
        listSumNat_map_le _ _ _ hPerFH
      rw [mass_const_local] at h1
      exact h1
    calc
      _ ≤ ((D_F.card * D_H.card) * qRo) * seedCard := Nat.mul_le_mul_right seedCard hTotalMassLe
      _ = qRo * (seedCard * (D_F.card * D_H.card)) := by ac_rfl

/-- **Seeded random-oracle PRF game hop (`roPrf_emulates_idealRo_within_budget`).**
The total-budget form of `roPrf_tv_le_of_withinBudget`: at total query budget `qMax`,
`realSeededRoPrf` emulates `idealIndepRoPrf` via the identity simulator within
`qMax / seedCard`. The cone `[.sha3Qrom]` names the hash assumption whose deprecation revokes
the certificate. The bound itself is for classical queries to a random oracle (see
`roPrf_tv_le_of_withinBudget`); the tag is not a claim about quantum queries. -/
theorem roPrf_emulates_idealRo_within_budget
    (seedCard domCard rngCard : Nat)
    (hSeed : 0 < seedCard) (hDom : 0 < domCard) (hRng : 0 < rngCard)
    (qMax : Nat) :
    OracleEmulates [] qMax
      (realSeededRoPrf seedCard domCard rngCard hSeed hRng)
      (idealIndepRoPrf seedCard domCard rngCard hRng)
      (OracleSim.id _ _)
      (roPrfAdvBound qMax seedCard hSeed)
      [.sha3Qrom] := by
  refine ⟨(fun _ _ h => by cases h), fun Adv hBudget => ?_⟩
  exact sampleDist_tv_le_of_zero_right
    (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ Adv))
    (roPrf_tv_le_of_withinBudget seedCard domCard rngCard hSeed hDom hRng qMax qMax Adv
      (withinTotalQueries_withinBudget hBudget))

/-- **The keyed function against a fixed uniform table (`roPrf_emulates_eagerTable`).**
Composes the game hop above with the lazy-to-eager hop for the ideal function, framed by the
ideal public oracle: `realSeededRoPrf` emulates a uniformly random function table sampled in
advance, in parallel with an independent lazy public oracle, within `qMax / seedCard + 0`.
The hops are joined by `oracleEmulates_trans` (identity simulator, amplification `1`) and the
second hop is `oracleEmulates_bunched_frame` applied to `lazyRo_emulates_eagerRo`. -/
theorem roPrf_emulates_eagerTable
    (seedCard domCard rngCard : Nat)
    (hSeed : 0 < seedCard) (hDom : 0 < domCard) (hRng : 0 < rngCard)
    (qMax : Nat) :
    OracleEmulates [] qMax
      (realSeededRoPrf seedCard domCard rngCard hSeed hRng)
      (parHandler (eagerRoHandler domCard rngCard hRng)
        (lazyPairRoHandler seedCard domCard rngCard hRng))
      ((OracleSim.id _ _).comp
        ((OracleSim.id (RoIn domCard) (RoOut domCard rngCard)).liftFrame
          (Fin seedCard × Fin domCard) (fun _ => Fin rngCard)))
      (QProb.add (roPrfAdvBound qMax seedCard hSeed) QProb.zero)
      ([.sha3Qrom] ++ []) :=
  oracleEmulates_trans (simWithinAmp_id _ _)
    (roPrf_emulates_idealRo_within_budget seedCard domCard rngCard hSeed hDom hRng qMax)
    (oracleEmulates_bunched_frame
      (lazyPairRoHandler seedCard domCard rngCard hRng) rngCard hRng
      (lazyPairRoHandler_card_dvd hRng)
      (lazyRo_emulates_eagerRo (domCard := domCard) [] hRng (qMax * 1)))

/-- Concrete over-budget brute-force `OracleComp` syntax tree (`seedCard = 2, domCard = 1, rngCard = 2`,
budget `q = 3 > seedCard = 2`):
1. Queries `.inl 0` (`y_prf ← PRF(0)`);
2. Queries `.inr (0, 0)` (`y_0 ← H(0, 0)`) and `.inr (1, 0)` (`y_1 ← H(1, 0)`);
3. Outputs `true` iff `y_prf == y_0 || y_prf == y_1`! -/
@[expose] def overBudgetBruteForceAdv :
    OracleComp (PrfRoIn 2 1) (PrfRoOut 2 1 2) Bool :=
  .query (.inl ⟨0, Nat.zero_lt_one⟩) fun yPrf =>
    .query (.inr (⟨0, by decide⟩, ⟨0, Nat.zero_lt_one⟩)) fun y0 =>
      .query (.inr (⟨1, by decide⟩, ⟨0, Nat.zero_lt_one⟩)) fun y1 =>
        .pure (@BEq.beq (Fin 2) _ yPrf y0 || @BEq.beq (Fin 2) _ yPrf y1)

/-- **Over-Budget Brute-Force Refutation (`roPrf_overBudget_bruteForce_distinguishes`):**
While `roPrf_emulates_idealRo_within_budget` guarantees `TV ≤ 0` at `qMax = 0` and `TV ≤ 1 / 2` at
`qMax = 1`, lifting the query budget to `qMax = 3 > seedCard = 2` lets `overBudgetBruteForceAdv`
enumerate every seed in `Fin 2` and distinguish `realSeededRoPrf 2 1 2` (which outputs `true` with
probability `1`) from `idealIndepRoPrf 2 1 2` (which outputs `true` with probability `3 / 4`) with
**exact total-variation distance `1 / 4 > 0`** — refuting `0`-advantage emulation at `qMax = 3`! -/
theorem roPrf_overBudget_bruteForce_distinguishes :
    WithinTotalQueries 3 overBudgetBruteForceAdv ∧
    0 < (SampleDist.tv
      ((realSeededRoPrf 2 1 2 (by decide) (by decide)).evalDist overBudgetBruteForceAdv)
      ((idealIndepRoPrf 2 1 2 (by decide)).evalDist overBudgetBruteForceAdv)).num ∧
    ¬ OracleEmulates [] 3
      (realSeededRoPrf 2 1 2 (by decide) (by decide))
      (idealIndepRoPrf 2 1 2 (by decide))
      (OracleSim.id _ _)
      QProb.zero
      [.sha3Qrom] := by
  have hW : WithinTotalQueries 3 overBudgetBruteForceAdv :=
    .query _ _ fun _ => .query _ _ fun _ => .query _ _ fun _ => .pure 0 _
  have hPos :
      0 < (SampleDist.tv
        ((realSeededRoPrf 2 1 2 (by decide) (by decide)).evalDist overBudgetBruteForceAdv)
        ((idealIndepRoPrf 2 1 2 (by decide)).evalDist overBudgetBruteForceAdv)).num := by
    simp only [OracleHandler.evalDist, OracleHandler.evalFrom, realSeededRoPrf, idealIndepRoPrf,
      parHandler, lazyRoHandler, lazyPairRoHandler, overBudgetBruteForceAdv, SampleDist.bind_def]
    decide
  refine ⟨hW, hPos, ?_⟩
  intro hEmul
  have hWrapZero :
      (SampleDist.tv
        (((OracleSim.id _ _).wrap (idealIndepRoPrf 2 1 2 (by decide))).evalDist overBudgetBruteForceAdv)
        ((idealIndepRoPrf 2 1 2 (by decide)).evalDist overBudgetBruteForceAdv)).num = 0 := by
    refine tv_zero_trans (wrap_evalDist_tv_zero (OracleSim.id _ _) _ overBudgetBruteForceAdv) ?_
    have hInitId : (OracleSim.id (PrfRoIn 2 1) (PrfRoOut 2 1 2)).initSim = SampleDist.pure () := rfl
    rw [hInitId]
    refine tv_zero_trans (sampleDist_pure_bind_tv_zero () _) ?_
    rw [translateFrom_id_map_snd overBudgetBruteForceAdv]
    exact sampleDist_tv_self _
  have hLe := sampleDist_tv_le_of_zero_right hWrapZero (hEmul.2 overBudgetBruteForceAdv hW)
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hLe
  simp only [QProb.zero, Aurora.Proof.Soundcalc.ExactRat.zero, Nat.zero_mul, Nat.mul_one] at hLe
  omega

/-- Closed concrete witnesses establishing `SimWithinAmp`, `WithinBudget`, and `OracleComp.queryCount`
for `aurora-lint` Gate 4 (`dragons-net` premise-inhabitedness gate)! -/
theorem oracleComp_budget_and_amp_witness :
    SimWithinAmp 1 (OracleSim.id (RoIn 2) (RoOut 2 2)) ∧
    WithinBudget ⟨1, 2⟩ overBudgetBruteForceAdv ∧
    overBudgetBruteForceAdv.queryCount
      (fun op => match op with | .inl _ => finRange 2 | .inr _ => finRange 2) = 3 := by
  refine ⟨simWithinAmp_id _ _, ?_, by decide⟩
  exact .queryLeft _ _ fun _ =>
    .queryRight _ _ fun _ =>
      .queryRight _ _ fun _ =>
        .pure ⟨0, 0⟩ _

/-! ### 1.8 Closed instances: the per-family frame rule, and why a hybrid needs a state invariant -/

/-- A closed instance of `oracleEmulates_frame_withinBudget` in which the per-family budget
matters. `overBudgetBruteForceAdv` asks the function side once and the public oracle twice. The
lazy-to-eager hop for the function side is used at emulation budget `1`, where the total-budget
rule would need `3`, and framing it by the public oracle leaves the output distribution of the
brute-force tree unchanged. -/
theorem frame_withinBudget_bruteForce_witness :
    QProb.le
      (SampleDist.tv
        ((idealIndepRoPrf 2 1 2 (by decide)).evalDist overBudgetBruteForceAdv)
        ((((OracleSim.id (RoIn 1) (RoOut 1 2)).liftFrame (Fin 2 × Fin 1) (fun _ => Fin 2)).wrap
          (parHandler (eagerRoHandler 1 2 (by decide))
            (lazyPairRoHandler 2 1 2 (by decide)))).evalDist overBudgetBruteForceAdv))
      QProb.zero :=
  oracleEmulates_frame_withinBudget (lazyPairRoHandler 2 1 2 (by decide)) 2 (by decide)
    (lazyPairRoHandler_card_dvd (by decide))
    (lazyRo_emulates_eagerRo (domCard := 1) [] (by decide) 1) overBudgetBruteForceAdv
    (.queryLeft _ _ fun _ => .queryRight _ _ fun _ => .queryRight _ _ fun _ => .pure ⟨0, 0⟩ _)

/-- Answers `false` to every query. The state records whether a query has been made. -/
@[expose] def constFalseHandler : OracleHandler Unit (fun _ => Bool) where
  State    := Bool
  initDist := SampleDist.pure false
  handle   := fun _ _ => SampleDist.pure (true, false)

/-- Answers `false` to the first query and `true` to every later one. -/
@[expose] def falseThenTrueHandler : OracleHandler Unit (fun _ => Bool) where
  State    := Bool
  initDist := SampleDist.pure false
  handle   := fun st _ => SampleDist.pure (true, st)

/-- Asks twice and returns the second answer. -/
@[expose] def secondAnswerAdv : OracleComp Unit (fun _ => Bool) Bool :=
  .query () fun _ => .query () fun r => .pure r

private theorem withinTotalQueries_zero_pure {I : Type} {O : I → Type} {α : Type}
    {c : OracleComp I O α} (h : WithinTotalQueries 0 c) : ∃ a, c = .pure a := by
  cases h with
  | pure _ a => exact ⟨a, rfl⟩

/-- **Emulation at one query does not give emulation at two.** Handlers carry state, so two
handlers can answer the first query alike and later queries differently. `constFalseHandler`
and `falseThenTrueHandler` are indistinguishable (advantage `0`) to every one-query adversary,
and `secondAnswerAdv` tells them apart with certainty. A hybrid over queries therefore needs a
hypothesis about every reachable pair of states (as in `evalFrom_rel_tv_zero`), not emulation at
budget `1`. -/
theorem oracleEmulates_one_query_not_two :
    OracleEmulates [] 1 constFalseHandler falseThenTrueHandler (OracleSim.id _ _) QProb.zero [] ∧
    WithinTotalQueries 2 secondAnswerAdv ∧
    QProb.eq
      (SampleDist.tv (constFalseHandler.evalDist secondAnswerAdv)
        (falseThenTrueHandler.evalDist secondAnswerAdv)) QProb.one := by
  refine ⟨⟨(fun _ h => by cases h), fun Adv hAdv => ?_⟩,
    .query _ _ fun _ => .query _ _ fun _ => .pure 0 _, ?_⟩
  · refine sampleDist_tv_zero_le
      (tv_zero_trans ?_ (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ Adv)))
    cases hAdv with
    | pure _ b => exact sampleDist_tv_self _
    | query op cont hCont =>
      obtain ⟨b, hb⟩ := withinTotalQueries_zero_pure (hCont false)
      unfold OracleHandler.evalDist
      refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero false _) ?_
      refine tv_zero_trans ?_ (sampleDist_tv_zero_symm
        (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
          (sampleDist_pure_bind_tv_zero false _)))
      change (SampleDist.tv
        (((SampleDist.pure (true, false)).bind
          (fun p => constFalseHandler.evalFrom p.1 (cont p.2))).map Prod.snd)
        (((SampleDist.pure (true, false)).bind
          (fun p => falseThenTrueHandler.evalFrom p.1 (cont p.2))).map Prod.snd)).num = 0
      refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
      refine tv_zero_trans (sampleDist_pure_bind_tv_zero (true, false) _) ?_
      refine tv_zero_trans ?_ (sampleDist_tv_zero_symm
        (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
          (sampleDist_pure_bind_tv_zero (true, false) _)))
      dsimp only
      rw [hb]
      exact sampleDist_tv_self _
  · simp only [OracleHandler.evalDist, OracleHandler.evalFrom, constFalseHandler,
      falseThenTrueHandler, secondAnswerAdv, SampleDist.bind_def]
    unfold QProb.eq
    decide

end Aurora.Prob.OwlAgility

end



