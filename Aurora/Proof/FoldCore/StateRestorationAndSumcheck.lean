module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares

public section

namespace Aurora.Proof.FoldCore

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## Straight-Line `RbrGhost` State-Restoration Counting Bound -/

/-- One round-grouped adversarial state-restoration query batch against a doomed transcript prefix
`pref` and prover message `msg`, recording distinct queried challenge coins `flipCoins` that
attempt to flip `RbrGhost.Live` from false to true. -/
structure StateRestorationRoundEntry (Coin Msg : Type) where
  pref      : List (Msg × Coin)
  msg       : Msg
  flipCoins : List Coin

/-- Validity of a round-grouped state-restoration entry against `g : RbrGhost P Q r` and statement `a`:
the prefix lies within the protocol's `r.N` rounds, is doomed (`¬ g.Live a pref`), its queried
challenge coins are pairwise distinct (`ListNodup`), and every queried coin triggers a `Live` flip. -/
@[expose] def ValidStateRestorationEntry {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (e : StateRestorationRoundEntry Coin Msg) : Prop :=
  e.pref.length < r.N ∧
  ¬ g.Live a e.pref ∧
  ListNodup e.flipCoins ∧
  ∀ c ∈ e.flipCoins, ¬¬ g.Live a (e.pref ++ [(e.msg, c)])

/-- Validity of a multi-round adversarial state-restoration query log: every entry satisfies
`ValidStateRestorationEntry`, and all queried `(pref, msg)` state-restoration points are pairwise
distinct (`queriesNodup`) so no adversarial state-restoration entry can be double-counted. -/
structure ValidStateRestorationLog {Coin Msg : Type} [DecidableEq Coin] [DecidableEq Msg]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt)
    (log : List (StateRestorationRoundEntry Coin Msg)) : Prop where
  entriesValid : ∀ e ∈ log, ValidStateRestorationEntry g a e
  queriesNodup : ListNodup (log.map fun e => (e.pref, e.msg))

/-- Total bad state-restoration flip queries accumulated across a query log. -/
@[expose] def totalBadFlipQueries {Coin Msg : Type} :
    List (StateRestorationRoundEntry Coin Msg) → Nat
  | [] => 0
  | e :: rest => e.flipCoins.length + totalBadFlipQueries rest

/-- Additive cumulative RBR bad-coin bound summed across the round indices visited by `log`. -/
@[expose] def cumulativeBadCard {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) : List (StateRestorationRoundEntry Coin Msg) → Nat
  | [] => 0
  | e :: rest => g.badCard e.pref.length + cumulativeBadCard g rest

/-- **Single-Round State-Restoration Counting Bound (`rbr_round_state_restoration_bound`):**
At any doomed transcript prefix `e.pref` (`e.pref.length < r.N`), the number of distinct
state-restoration challenge queries flipping `g.Live a` is bounded constructively by
`g.badCard e.pref.length`. -/
theorem rbr_round_state_restoration_bound {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (e : StateRestorationRoundEntry Coin Msg)
    (hValid : ValidStateRestorationEntry g a e) :
    e.flipCoins.length ≤ g.badCard e.pref.length :=
  g.flip_bound a e.pref e.msg hValid.1 hValid.2.1 e.flipCoins hValid.2.2.1 hValid.2.2.2

/-- **Round-0 Doomed-Statement State-Restoration Bound (`rbr_state_restoration_doomed_init_round0`):**
For any false statement `¬ P.Meaning a`, `g.doomed_init` establishes `¬ g.Live a []`, bounding
all distinct round-0 state-restoration flip queries by `g.badCard 0`. -/
theorem rbr_state_restoration_doomed_init_round0 {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (hFalse : ¬ P.Meaning a)
    (hNonEmpty : 0 < r.N) (m : Msg) (coins : List Coin) (hNodup : ListNodup coins)
    (hFlip : ∀ c ∈ coins, ¬¬ g.Live a [(m, c)]) :
    coins.length ≤ g.badCard 0 :=
  g.flip_bound a [] m hNonEmpty (g.doomed_init a hFalse) coins hNodup hFlip

private theorem rbr_union_bound_entries {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) :
    (log : List (StateRestorationRoundEntry Coin Msg)) →
    (∀ e ∈ log, ValidStateRestorationEntry g a e) →
    totalBadFlipQueries log ≤ cumulativeBadCard g log
  | [], _ => by simp [totalBadFlipQueries]
  | e :: rest, hAll =>
    Nat.add_le_add
      (rbr_round_state_restoration_bound g a e (hAll e (.head _)))
      (rbr_union_bound_entries g a rest (fun x hx => hAll x (.tail _ hx)))

/-- **Straight-Line State-Restoration Union Bound (`rbr_state_restoration_union_bound`):**
Across any schedule of `T = log.length` distinct state-restoration round entries against
`g : RbrGhost P Q r`, total bad state-restoration flip queries sum additively
(`≤ cumulativeBadCard g log`) with zero rewinding blowup. -/
theorem rbr_state_restoration_union_bound {Coin Msg : Type} [DecidableEq Coin] [DecidableEq Msg]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt)
    (log : List (StateRestorationRoundEntry Coin Msg))
    (hLog : ValidStateRestorationLog g a log) :
    totalBadFlipQueries log ≤ cumulativeBadCard g log :=
  rbr_union_bound_entries g a log hLog.entriesValid

private theorem rbr_uniform_bound_entries {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (bMax : Nat)
    (hCap : ∀ i, i < r.N → g.badCard i ≤ bMax) :
    (log : List (StateRestorationRoundEntry Coin Msg)) →
    (∀ e ∈ log, ValidStateRestorationEntry g a e) →
    totalBadFlipQueries log ≤ log.length * bMax
  | [], _ => by simp [totalBadFlipQueries]
  | e :: rest, hAll => by
    have hE := hAll e (.head _)
    have hHead : e.flipCoins.length ≤ bMax :=
      Nat.le_trans (rbr_round_state_restoration_bound g a e hE) (hCap e.pref.length hE.1)
    have hTail := rbr_uniform_bound_entries g a bMax hCap rest (fun x hx => hAll x (.tail _ hx))
    simp only [totalBadFlipQueries, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (rest.length * bMax) bMax]
    exact Nat.add_le_add hHead hTail

/-- Uniform per-round cap corollary: if every round `i < r.N` satisfies `g.badCard i ≤ bMax`,
then `totalBadFlipQueries log ≤ log.length * bMax`. -/
theorem rbr_state_restoration_uniform_bound {Coin Msg : Type} [DecidableEq Coin] [DecidableEq Msg]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (bMax : Nat)
    (hCap : ∀ i, i < r.N → g.badCard i ≤ bMax)
    (log : List (StateRestorationRoundEntry Coin Msg))
    (hLog : ValidStateRestorationLog g a log) :
    totalBadFlipQueries log ≤ log.length * bMax :=
  rbr_uniform_bound_entries g a bMax hCap log hLog.entriesValid

private theorem exists_first_flip_nat (P : Nat → Bool) :
    (n : Nat) → P 0 = false → P n = true → ∃ k, k < n ∧ P k = false ∧ P (k + 1) = true
  | 0, h0, hn => by rw [h0] at hn; cases hn
  | n + 1, h0, hn =>
      match hPn : P n with
      | true =>
          let ⟨k, hk, hnk, hk1⟩ := exists_first_flip_nat P n h0 hPn
          ⟨k, Nat.lt_succ_of_lt hk, hnk, hk1⟩
      | false =>
          ⟨n, Nat.lt_succ_self n, hPn, hn⟩

/-- **Constructive State-Restoration First-Flip Extraction (`rbr_state_restoration_first_flip`, `0 Classical.choice`):**
For any doomed statement `¬ P.Meaning a`, decidable `Live` predicate `(liveDec, hLiveIff)`, and
accepting full transcript `tr` (`tr.length = r.N`, `r.run a tr = some b`, `Q.Meaning b`), there
exists a round prefix index `k < tr.length` at which `g.Live a` flips from false
(`¬ g.Live a (tr.take k)`) to true (`g.Live a (tr.take (k + 1))`). -/
theorem rbr_state_restoration_first_flip {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (hDoom : ¬ P.Meaning a)
    (liveDec : List (Msg × Coin) → Bool)
    (hLiveIff : ∀ pref, liveDec pref = true ↔ g.Live a pref)
    (tr : List (Msg × Coin)) (b : Q.Stmt)
    (hLen : tr.length = r.N) (hRun : r.run a tr = some b) (hOut : Q.Meaning b) :
    ∃ k, k < tr.length ∧ ¬ g.Live a (tr.take k) ∧ g.Live a (tr.take (k + 1)) := by
  have h0Prop : ¬ g.Live a (tr.take 0) := by
    simpa [List.take] using g.doomed_init a hDoom
  have h0 : liveDec (tr.take 0) = false := by
    cases hd : liveDec (tr.take 0) with
    | false => rfl
    | true => exact False.elim (h0Prop ((hLiveIff _).mp hd))
  have hEndProp : g.Live a (tr.take tr.length) := by
    rw [List.take_length]
    exact g.accept_live a tr b hLen hRun hOut
  have hEnd : liveDec (tr.take tr.length) = true := (hLiveIff _).mpr hEndProp
  obtain ⟨k, hk, hFalse, hTrue⟩ :=
    exists_first_flip_nat (fun i => liveDec (tr.take i)) tr.length h0 hEnd
  refine ⟨k, hk, ?_, (hLiveIff _).mp hTrue⟩
  intro hLiveK
  have hEqT := (hLiveIff _).mpr hLiveK
  rw [hFalse] at hEqT
  cases hEqT

/-! ## Gruen `ZeroCheck` $g_1$-Omission Exact Reconstruction -/

/-- Evaluate a cubic univariate round polynomial $g(X) = g_0 + g_1 X + g_2 X^2 + g_3 X^3$. -/
@[expose] def evalCubic {R : Type} (C : CommRingModel R) (g0 g1 g2 g3 x : R) : R :=
  let x2 := C.mul x x
  let x3 := C.mul x2 x
  C.add g0 (C.add (C.mul g1 x) (C.add (C.mul g2 x2) (C.mul g3 x3)))

/-- Receiver reconstruction of omitted coefficient $g_1 = s - (2 g_0 + g_2 + g_3)$. -/
@[expose] def reconstructG1 {R : Type} (C : CommRingModel R) (s g0 g2 g3 : R) : R :=
  let knownSum := C.add (C.add g0 g0) (C.add g2 g3)
  C.add s (C.neg knownSum)

theorem evalCubic_zero {R : Type} (C : CommRingModel R) (g0 g1 g2 g3 : R) :
    evalCubic C g0 g1 g2 g3 C.zero = g0 := by
  simp [evalCubic, C.mul_zero, C.add_zero]

theorem evalCubic_one {R : Type} (C : CommRingModel R) (g0 g1 g2 g3 : R) :
    evalCubic C g0 g1 g2 g3 C.one = C.add g0 (C.add g1 (C.add g2 g3)) := by
  simp [evalCubic, C.mul_one]

/-- **Gruen $g_1$-Omission Exact Sum (`gruen_omit_g1_reconstruct_exact`):**
Reconstructing $g_1$ from $(s, g_0, g_2, g_3)$ guarantees $g(0) + g(1) = s$ identically over
every commutative ring `R`. -/
theorem gruen_omit_g1_reconstruct_exact {R : Type} (C : CommRingModel R) (s g0 g2 g3 : R) :
    let g1 := reconstructG1 C s g0 g2 g3
    C.add (evalCubic C g0 g1 g2 g3 C.zero) (evalCubic C g0 g1 g2 g3 C.one) = s := by
  intro g1
  rw [evalCubic_zero, evalCubic_one]
  dsimp [g1, reconstructG1]
  rw [← C.add_assoc g0 g0 _,
      C.add_comm (C.add s _) (C.add g2 g3),
      ← C.add_assoc (C.add g0 g0) (C.add g2 g3) _]
  let K := C.add (C.add g0 g0) (C.add g2 g3)
  change C.add K (C.add s (C.neg K)) = s
  rw [C.add_comm s (C.neg K), ← C.add_assoc K (C.neg K) s, C.add_right_neg, C.zero_add]

/-- **Gruen $g_1$ Uniqueness (`gruen_reconstructG1_unique`):**
Any cubic polynomial satisfying $g(0) + g(1) = s$ has $g_1 = \mathrm{reconstructG1}(s, g_0, g_2, g_3)$. -/
theorem gruen_reconstructG1_unique {R : Type} (C : CommRingModel R) (s g0 g1 g2 g3 : R)
    (hSum : C.add (evalCubic C g0 g1 g2 g3 C.zero) (evalCubic C g0 g1 g2 g3 C.one) = s) :
    reconstructG1 C s g0 g2 g3 = g1 := by
  rw [evalCubic_zero, evalCubic_one] at hSum
  subst hSum
  unfold reconstructG1
  rw [← C.add_assoc g0 g0 (C.add g1 (C.add g2 g3)),
      C.add_comm g1 (C.add g2 g3),
      ← C.add_assoc (C.add g0 g0) (C.add g2 g3) g1]
  let K := C.add (C.add g0 g0) (C.add g2 g3)
  change C.add (C.add K g1) (C.neg K) = g1
  rw [C.add_comm K g1, C.add_assoc g1 K (C.neg K), C.add_right_neg, C.add_zero]

/-! ## Dao–Thaler Small-Value Optimization (`SVO`) Bucket Accumulation -/

/-- Direct inner product $\sum_{(b, w)} w \cdot \mathrm{palette}(b)$ performing one multiplication per row. -/
@[expose] def directPaletteSum {R : Type} (C : CommRingModel R) (palette : Nat → R) :
    List (Nat × R) → R
  | [] => C.zero
  | (b, w) :: rest => C.add (C.mul w (palette b)) (directPaletteSum C palette rest)

/-- Sum weights matching bucket `targetB` (`0` multiplications). -/
@[expose] def bucketWeight {R : Type} (C : CommRingModel R) (targetB : Nat) :
    List (Nat × R) → R
  | [] => C.zero
  | (b, w) :: rest =>
    if b == targetB then
      C.add w (bucketWeight C targetB rest)
    else
      bucketWeight C targetB rest

/-- Contract `numBuckets` accumulated bucket weights with `palette` (`numBuckets` multiplications total). -/
@[expose] def svoContractBuckets {R : Type} (C : CommRingModel R) (palette : Nat → R)
    (rows : List (Nat × R)) : Nat → R
  | 0 => C.zero
  | k + 1 =>
    C.add (svoContractBuckets C palette rows k)
          (C.mul (bucketWeight C k rows) (palette k))

private theorem svoContract_prefix_unchanged {R : Type} (C : CommRingModel R) (palette : Nat → R)
    (b : Nat) (w : R) (rest : List (Nat × R)) :
    (m : Nat) → (hm : m ≤ b) →
    svoContractBuckets C palette ((b, w) :: rest) m =
      svoContractBuckets C palette rest m
  | 0, _ => rfl
  | m + 1, hm => by
    have hNe : (b == m) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_succ_le hm))
    simp only [svoContractBuckets, bucketWeight, hNe, Bool.false_eq_true, ↓reduceIte,
      svoContract_prefix_unchanged C palette b w rest m (Nat.le_of_succ_le hm)]

private theorem svoContract_step_cons {R : Type} (C : CommRingModel R) (palette : Nat → R)
    (b : Nat) (w : R) (rest : List (Nat × R)) :
    (K : Nat) → (hb : b < K) →
    svoContractBuckets C palette ((b, w) :: rest) K =
      C.add (C.mul w (palette b)) (svoContractBuckets C palette rest K)
  | 0, hb => absurd hb (Nat.not_lt_zero _)
  | k + 1, hb => by
    by_cases hEq : b = k
    · subst hEq
      simp only [svoContractBuckets, bucketWeight, beq_self_eq_true, ↓reduceIte,
        svoContract_prefix_unchanged C palette b w rest b (Nat.le_refl b), C.right_distrib]
      rw [C.add_comm (svoContractBuckets C palette rest b) _,
          C.add_assoc (C.mul w (palette b)) _ (svoContractBuckets C palette rest b),
          C.add_comm (C.mul (bucketWeight C b rest) (palette b)) (svoContractBuckets C palette rest b)]
    · have hLtK : b < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb) hEq
      have hNe : (b == k) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [svoContractBuckets, bucketWeight, hNe, Bool.false_eq_true, ↓reduceIte,
        svoContract_step_cons C palette b w rest k hLtK, C.add_assoc]

/-- **Dao–Thaler SVO Bucket Accumulation Theorem (`daoThaler_svo_bucket_accum_eq`):**
For any row trace whose palette indices lie in `0..K-1`, contracting `K` additively accumulated
buckets equals the full $N$-multiplication inner product identically over every `CommRingModel R`. -/
theorem daoThaler_svo_bucket_accum_eq {R : Type} (C : CommRingModel R)
    (palette : Nat → R) (K : Nat) :
    (rows : List (Nat × R)) → (hBounds : ∀ p ∈ rows, p.1 < K) →
    svoContractBuckets C palette rows K = directPaletteSum C palette rows
  | [], _ => by
    induction K with
    | zero => rfl
    | succ k ih => simp [svoContractBuckets, bucketWeight, C.zero_mul, C.add_zero, ih]
  | (b, w) :: rest, hBounds => by
    have hb : b < K := hBounds (b, w) (.head _)
    have hRest : ∀ p ∈ rest, p.1 < K := fun p hp => hBounds p (.tail _ hp)
    rw [svoContract_step_cons C palette b w rest K hb,
        daoThaler_svo_bucket_accum_eq C palette K rest hRest, directPaletteSum]

/-! ## Slot-First `BitZ` v4 `MappedSumcheck` Channel & Fiber-Pigeonhole Scaling -/

/-- Degree-1 affine exponent channel $\Phi_g(x) = 1 + x \cdot (g - 1)$ mapping $\{0, 1\} \to \{1, g\}$. -/
@[expose] def mappedExpChannel {R : Type} (C : CommRingModel R) (g x : R) : R :=
  C.add C.one (C.mul x (C.add g (C.neg C.one)))

/-- **Exact `BitZ` `MappedSumcheck` Boolean Channel (`mapped_flip_channel_exact`):**
On every Boolean witness $b \in \{0, 1\}$, the degree-1 polynomial $\Phi_g(b_R) = 1 + b_R \cdot (g - 1)$
equals the exact multiplicative group power $g^b \in \{1, g\}$ and satisfies $b_R \cdot (1 - b_R) = 0$. -/
theorem mapped_flip_channel_exact {R : Type} (C : CommRingModel R) (g : R) (b : Bool) :
    let bR := if b then C.one else C.zero
    mappedExpChannel C g bR = (if b then g else C.one) ∧
    C.mul bR (C.add C.one (C.neg bR)) = C.zero := by
  cases b with
  | false =>
    simp [mappedExpChannel, C.zero_mul, C.add_zero]
  | true =>
    simp only [↓reduceIte, mappedExpChannel, C.one_mul, C.add_right_neg, and_true]
    rw [C.add_comm g (C.neg C.one), ← C.add_assoc C.one (C.neg C.one) g, C.add_right_neg, C.zero_add]

/-- Bounded-fiber challenge homomorphism from squeezed challenge space `SrcCoin` into target ring `DstCoin`. -/
structure CoinMapping (SrcCoin DstCoin : Type) [DecidableEq SrcCoin] where
  toDst    : SrcCoin → DstCoin
  maxFiber : Nat
  fiber_le : ∀ (y : DstCoin) (L : List SrcCoin),
               ListNodup L → (∀ x ∈ L, toDst x = y) → L.length ≤ maxFiber

private def foldSumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + foldSumNat f xs

@[expose] def dedupMap {α β : Type} [DecidableEq β] (f : α → β) : List α → List β
  | [] => []
  | x :: xs =>
      let ys := dedupMap f xs
      if memBool (f x) ys then ys else f x :: ys

private theorem dedupMap_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    (L : List α) → ListNodup (dedupMap f L)
  | [] => trivial
  | x :: xs => by
      dsimp only [dedupMap]
      cases hMem : memBool (f x) (dedupMap f xs) with
      | true => exact dedupMap_nodup f xs
      | false =>
          refine ⟨?_, dedupMap_nodup f xs⟩
          intro hIn
          have hTrue := (memBool_eq_true_iff (f x) (dedupMap f xs)).mpr hIn
          rw [hTrue] at hMem
          cases hMem

private theorem mem_dedupMap_of_mem {α β : Type} [DecidableEq β] (f : α → β) {x : α} :
    {L : List α} → x ∈ L → f x ∈ dedupMap f L
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [dedupMap]
      cases h with
      | head =>
          cases hMem : memBool (f x) (dedupMap f ys) with
          | true => exact (memBool_eq_true_iff (f x) (dedupMap f ys)).mp hMem
          | false => exact .head _
      | tail _ hTl =>
          have ih := mem_dedupMap_of_mem f hTl
          cases hMem : memBool (f y) (dedupMap f ys) with
          | true => exact ih
          | false => exact .tail _ ih

private theorem exists_src_of_mem_dedupMap {α β : Type} [DecidableEq β] (f : α → β) {y : β} :
    {L : List α} → y ∈ dedupMap f L → ∃ x ∈ L, f x = y
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [dedupMap] at h
      cases hMem : memBool (f x) (dedupMap f xs) with
      | true =>
          rw [hMem] at h
          obtain ⟨z, hzMem, hzf⟩ := exists_src_of_mem_dedupMap f h
          exact ⟨z, .tail _ hzMem, hzf⟩
      | false =>
          rw [hMem] at h
          cases h with
          | head => exact ⟨x, .head _, rfl⟩
          | tail _ hTl =>
              obtain ⟨z, hzMem, hzf⟩ := exists_src_of_mem_dedupMap f hTl
              exact ⟨z, .tail _ hzMem, hzf⟩

private theorem countCover_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    (L : List α) → (ys : List β) →
    (∀ x ∈ L, f x ∈ ys) →
    L.length ≤ foldSumNat (fun y => (L.filter (fun x => decide (f x = y))).length) ys
  | [], _, _ => Nat.zero_le _
  | x :: xs, ys, hCov => by
      have ih := countCover_le f xs ys (fun z hz => hCov z (.tail _ hz))
      have hxIn : f x ∈ ys := hCov x (.head _)
      have hBump :
          ∀ (zs : List β), f x ∈ zs →
          foldSumNat (fun y => (xs.filter (fun z => decide (f z = y))).length) zs + 1 ≤
          foldSumNat (fun y => ((x :: xs).filter (fun z => decide (f z = y))).length) zs := by
        intro zs hIn
        induction zs with
        | nil => cases hIn
        | cons y rest ihZ =>
            if hxy : f x = y then
              subst hxy
              have hHeadEq :
                  ((x :: xs).filter (fun z => decide (f z = f x))).length =
                    (xs.filter (fun z => decide (f z = f x))).length + 1 := by
                dsimp only [List.filter]
                rw [decide_eq_true (rfl : f x = f x)]
                rfl
              have hPt : ∀ (ws : List β),
                  foldSumNat (fun y' => (xs.filter (fun z => decide (f z = y'))).length) ws ≤
                  foldSumNat (fun y' => ((x :: xs).filter (fun z => decide (f z = y'))).length) ws := by
                intro ws
                induction ws with
                | nil => exact Nat.le_refl 0
                | cons w ws' ihW =>
                    dsimp only [foldSumNat]
                    refine Nat.add_le_add ?_ ihW
                    dsimp only [List.filter]
                    cases decide (f x = w)
                    · exact Nat.le_refl _
                    · exact Nat.le_succ _
              dsimp only [foldSumNat]
              rw [hHeadEq, Nat.add_right_comm]
              exact Nat.add_le_add_left (hPt rest) _
            else
              have hHeadEq :
                  ((x :: xs).filter (fun z => decide (f z = y))).length =
                    (xs.filter (fun z => decide (f z = y))).length := by
                dsimp only [List.filter]
                rw [decide_eq_false hxy]
              dsimp only [foldSumNat]
              rw [hHeadEq]
              cases hIn with
              | head => cases (hxy rfl)
              | tail _ hInRest =>
                  rw [Nat.add_assoc]
                  exact Nat.add_le_add_left (ihZ hInRest) _
      exact Nat.le_trans (Nat.succ_le_succ ih) (hBump ys hxIn)

private theorem filter_nodup_local {α : Type} [DecidableEq α] (p : α → Bool) :
    {l : List α} → ListNodup l → ListNodup (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hNot, hTl⟩ => by
      dsimp only [List.filter]
      cases p x with
      | false => exact filter_nodup_local p hTl
      | true =>
          have hMemSub : ∀ {z : α} {ws : List α}, z ∈ ws.filter p → z ∈ ws := by
            intro z ws
            induction ws with
            | nil => intro h; cases h
            | cons w ws' ihW =>
                dsimp only [List.filter]
                cases p w with
                | false => intro h; exact .tail _ (ihW h)
                | true =>
                    intro h
                    cases h with
                    | head => exact .head _
                    | tail _ hT => exact .tail _ (ihW hT)
          exact ⟨fun hIn => hNot (hMemSub hIn), filter_nodup_local p hTl⟩

private theorem filter_pred_local {α : Type} (p : α → Bool) {z : α} :
    {l : List α} → z ∈ l.filter p → p z = true
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [List.filter] at h
      cases hpx : p x with
      | false =>
          rw [hpx] at h
          exact filter_pred_local p h
      | true =>
          rw [hpx] at h
          cases h with
          | head => exact hpx
          | tail _ hT => exact filter_pred_local p hT

/-- **Constructive Fiber-Pigeonhole Scaling Bound (`mapped_flip_bound_exact`):**
Mapping challenges through `cm : CoinMapping SrcCoin DstCoin` inflates bad-coin cardinality by
at most `cm.maxFiber`. -/
theorem mapped_flip_bound_exact {SrcCoin DstCoin : Type}
    [DecidableEq SrcCoin] [DecidableEq DstCoin]
    (cm : CoinMapping SrcCoin DstCoin)
    (BadDst : DstCoin → Prop) (badDst : Nat)
    (hDstBound : ∀ (Yd : List DstCoin), ListNodup Yd → (∀ y ∈ Yd, BadDst y) → Yd.length ≤ badDst)
    (L : List SrcCoin) (hNodup : ListNodup L)
    (hSrcBad : ∀ x ∈ L, BadDst (cm.toDst x)) :
    L.length ≤ cm.maxFiber * badDst := by
  let Y := dedupMap cm.toDst L
  have hYLen : Y.length ≤ badDst := by
    refine hDstBound Y (dedupMap_nodup cm.toDst L) ?_
    intro y hy
    obtain ⟨x, hxMem, hxf⟩ := exists_src_of_mem_dedupMap cm.toDst hy
    rw [← hxf]
    exact hSrcBad x hxMem
  have hCover : L.length ≤ foldSumNat
      (fun y => (L.filter (fun x => decide (cm.toDst x = y))).length) Y :=
    countCover_le cm.toDst L Y (fun _ hx => mem_dedupMap_of_mem cm.toDst hx)
  have hSumLe : ∀ (ys : List DstCoin),
      foldSumNat (fun y => (L.filter (fun x => decide (cm.toDst x = y))).length) ys ≤
      ys.length * cm.maxFiber := by
    intro ys
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y rest ih =>
        dsimp only [foldSumNat, List.length_cons]
        have hFib : (L.filter (fun x => decide (cm.toDst x = y))).length ≤ cm.maxFiber :=
          cm.fiber_le y _ (filter_nodup_local (fun x => decide (cm.toDst x = y)) hNodup)
            (fun x hx => of_decide_eq_true (filter_pred_local (fun z => decide (cm.toDst z = y)) hx))
        rw [Nat.succ_mul, Nat.add_comm (rest.length * cm.maxFiber) cm.maxFiber]
        exact Nat.add_le_add hFib ih
  calc
    L.length ≤ Y.length * cm.maxFiber := Nat.le_trans hCover (hSumLe Y)
    _ = cm.maxFiber * Y.length := Nat.mul_comm _ _
    _ ≤ cm.maxFiber * badDst := Nat.mul_le_mul_left cm.maxFiber hYLen

@[expose] def mapRecvCoins {SrcCoin DstCoin Msg A B : Type}
    (toDst : SrcCoin → DstCoin) (r : Recv DstCoin Msg A B) : Recv SrcCoin Msg A B where
  N := r.N
  run a tr := r.run a (tr.map fun mc => (mc.1, toDst mc.2))

/-- **Constructive `MappedSumcheck` `RbrGhost` Scaling (`mapped_rbrGhost_scale`):**
Re-indexes any `RbrGhost` along a bounded-fiber `CoinMapping`, scaling `badCard` by `cm.maxFiber`
while preserving `pullWit` witness extraction. -/
@[expose] def mapped_rbrGhost_scale {SrcCoin DstCoin Msg : Type}
    [DecidableEq SrcCoin] [DecidableEq DstCoin]
    {P Q : PresObj} {r : Recv DstCoin Msg P.Stmt Q.Stmt}
    (cm : CoinMapping SrcCoin DstCoin) (g : RbrGhost P Q r) :
    RbrGhost P Q (mapRecvCoins cm.toDst r) where
  Live a pref := g.Live a (pref.map fun mc => (mc.1, cm.toDst mc.2))
  badCard k := cm.maxFiber * g.badCard k
  doomed_init a hNot := g.doomed_init a hNot
  accept_live a tr b hLen hRun hMean := by
    apply g.accept_live a (tr.map fun mc => (mc.1, cm.toDst mc.2)) b
    · rw [List.length_map]; exact hLen
    · exact hRun
    · exact hMean
  flip_bound a pref m hLt hDoom L hNodup hFlip := by
    have hLtMap : (pref.map fun mc => (mc.1, cm.toDst mc.2)).length < r.N := by
      rw [List.length_map]; exact hLt
    have hDstBound := g.flip_bound a (pref.map fun mc => (mc.1, cm.toDst mc.2)) m hLtMap hDoom
    have hLenEq : (pref.map fun mc => (mc.1, cm.toDst mc.2)).length = pref.length :=
      List.length_map _
    rw [← hLenEq]
    refine mapped_flip_bound_exact cm
      (fun y => ¬¬ g.Live a ((pref.map fun mc => (mc.1, cm.toDst mc.2)) ++ [(m, y)]))
      (g.badCard (pref.map fun mc => (mc.1, cm.toDst mc.2)).length)
      hDstBound L hNodup ?_
    intro x hx
    have hApp : (pref ++ [(m, x)]).map (fun mc => (mc.1, cm.toDst mc.2)) =
        (pref.map fun mc => (mc.1, cm.toDst mc.2)) ++ [(m, cm.toDst x)] :=
      List.map_append
    rw [← hApp]
    exact hFlip x hx
  pullWit a tr b hRun wb :=
    g.pullWit a (tr.map fun mc => (mc.1, cm.toDst mc.2)) b
      (show r.run a (tr.map fun mc => (mc.1, cm.toDst mc.2)) = some b from hRun) wb

/-! ## Frigo–Shelat Characteristic-2 Hilbert-90 1-Square & $M$-Term Batch Collapse -/

/-- Artin–Schreier / Hilbert-90 blinding polynomial $\mathcal{H}(z) = z^2 + z$. -/
@[expose] def hilbert90Mask {R : Type} (C : CommRingModel R) (z : R) : R :=
  C.add (C.mul z z) z

/-- Characteristic-2 Frobenius additivity: $(x + y)^2 = x^2 + y^2$ in every char-2 `CommRingModel`. -/
theorem char2_frobenius_add {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ z : R, C.add z z = C.zero) (x y : R) :
    C.mul (C.add x y) (C.add x y) = C.add (C.mul x x) (C.mul y y) := by
  rw [C.left_distrib, C.right_distrib, C.right_distrib, C.mul_comm y x,
      C.add_comm (C.mul x y) (C.mul y y),
      C.add_four_interchange (C.mul x x) (C.mul y y) (C.mul x y) (C.mul x y),
      hChar2 (C.mul x y), C.add_zero]

/-- **Char-2 Hilbert-90 $\mathbb{F}_2$-Linearity & 2-to-1 Fiber Collapse (`hilbert90_char2_one_square_collapse`):**
In every characteristic-2 commutative ring (`∀ x, x + x = 0`), $\mathcal{H}(z) = z^2 + z$ satisfies
$\mathcal{H}(z_1 + z_2) = \mathcal{H}(z_1) + \mathcal{H}(z_2)$ and $\mathcal{H}(z + 1) = \mathcal{H}(z)$. -/
theorem hilbert90_char2_one_square_collapse {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ x : R, C.add x x = C.zero) (z₁ z₂ : R) :
    hilbert90Mask C (C.add z₁ z₂) = C.add (hilbert90Mask C z₁) (hilbert90Mask C z₂) ∧
    hilbert90Mask C (C.add z₁ C.one) = hilbert90Mask C z₁ := by
  have hLin : ∀ a b : R, hilbert90Mask C (C.add a b) = C.add (hilbert90Mask C a) (hilbert90Mask C b) := by
    intro a b
    unfold hilbert90Mask
    rw [char2_frobenius_add C hChar2 a b, C.add_four_interchange (C.mul a a) a (C.mul b b) b]
  refine ⟨hLin z₁ z₂, ?_⟩
  rw [hLin z₁ C.one]
  have hOne : hilbert90Mask C C.one = C.zero := by
    unfold hilbert90Mask
    rw [C.mul_one, hChar2 C.one]
  rw [hOne, C.add_zero]

/-- $M$-term squared-challenge Hilbert-90 batch sum $\sum_{k} \delta_k^2 (t_k^2 + t_k)$. -/
@[expose] def hilbert90BatchLHS {R : Type} (C : CommRingModel R) : List (R × R) → R
  | [] => C.zero
  | (δ, t) :: rest =>
      let δSq := C.mul δ δ
      let tBit := hilbert90Mask C t
      C.add (C.mul δSq tBit) (hilbert90BatchLHS C rest)

/-- Collapsed linear combination $r = \sum_{k} \delta_k t_k$ committed as a single square $r^2$. -/
@[expose] def hilbert90LinT {R : Type} (C : CommRingModel R) : List (R × R) → R
  | [] => C.zero
  | (δ, t) :: rest => C.add (C.mul δ t) (hilbert90LinT C rest)

/-- Squared-challenge linear remainder $\sum_{k} \delta_k^2 t_k$. -/
@[expose] def hilbert90SqWeightLin {R : Type} (C : CommRingModel R) : List (R × R) → R
  | [] => C.zero
  | (δ, t) :: rest => C.add (C.mul (C.mul δ δ) t) (hilbert90SqWeightLin C rest)

/-- **Frigo–Shelat $M$-Term Squared-Challenge Batch Collapse (`frigo_shelat_batched_hilbert90_one_square`):**
In any characteristic-2 `CommRingModel`, batching $M$ trace-zero bit-packing masks under squared
challenges $\delta_k^2$ collapses identically into **one** committed square $r^2$ plus a linear sum:
$$\sum_k \delta_k^2 (t_k^2 + t_k) = \left(\sum_k \delta_k t_k\right)^2 + \sum_k \delta_k^2 t_k.$$ -/
theorem frigo_shelat_batched_hilbert90_one_square {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ z : R, C.add z z = C.zero) :
    (pairs : List (R × R)) →
    hilbert90BatchLHS C pairs =
      C.add (C.mul (hilbert90LinT C pairs) (hilbert90LinT C pairs))
            (hilbert90SqWeightLin C pairs)
  | [] => by
      dsimp only [hilbert90BatchLHS, hilbert90LinT, hilbert90SqWeightLin]
      rw [C.mul_zero, C.add_zero]
  | (δ, t) :: rest => by
      dsimp only [hilbert90BatchLHS, hilbert90LinT, hilbert90SqWeightLin, hilbert90Mask]
      rw [frigo_shelat_batched_hilbert90_one_square C hChar2 rest,
          char2_frobenius_add C hChar2 (C.mul δ t) (hilbert90LinT C rest),
          C.left_distrib (C.mul δ δ) (C.mul t t) t,
          C.mul_four_interchange δ t δ t]
      exact C.add_four_interchange
        (C.mul (C.mul δ δ) (C.mul t t))
        (C.mul (hilbert90LinT C rest) (hilbert90LinT C rest))
        (C.mul (C.mul δ δ) t)
        (hilbert90SqWeightLin C rest)

/-- Concrete instantiation of single-term Hilbert-90 linearity on `GF2Ext3`. -/
theorem gf2Ext3_hilbert90_instance (z₁ z₂ : GF2Ext3) :
    hilbert90Mask GF2Ext3.ringModel (GF2Ext3.add z₁ z₂) =
      GF2Ext3.add (hilbert90Mask GF2Ext3.ringModel z₁) (hilbert90Mask GF2Ext3.ringModel z₂) ∧
    hilbert90Mask GF2Ext3.ringModel (GF2Ext3.add z₁ GF2Ext3.one) =
      hilbert90Mask GF2Ext3.ringModel z₁ :=
  hilbert90_char2_one_square_collapse GF2Ext3.ringModel GF2Ext3.char2_add_self z₁ z₂

/-- Concrete instantiation of the $M$-term squared-challenge Hilbert-90 1-square batch collapse on `GF2Ext3`. -/
theorem gf2Ext3_frigo_shelat_batched_hilbert90 (pairs : List (GF2Ext3 × GF2Ext3)) :
    hilbert90BatchLHS GF2Ext3.ringModel pairs =
      GF2Ext3.add
        (GF2Ext3.mul (hilbert90LinT GF2Ext3.ringModel pairs)
                     (hilbert90LinT GF2Ext3.ringModel pairs))
        (hilbert90SqWeightLin GF2Ext3.ringModel pairs) :=
  frigo_shelat_batched_hilbert90_one_square GF2Ext3.ringModel GF2Ext3.char2_add_self pairs

/-! ## `[CWYZ26]` Ground-Zero Open `FoldAcc`, Staggered Entry, & $k$-Phase Mutual Agreement -/

/-- Finite linear evaluation contraction $\langle \mathrm{basis}, \mathrm{table} \rangle_m = \sum_{i < m} \mathrm{basis}(i) \cdot \mathrm{table}(i)$. -/
@[expose] def linearEval {R : Type} (C : CommRingModel R) (basis table : Nat → R) : Nat → R
  | 0 => C.zero
  | i + 1 => C.add (linearEval C basis table i) (C.mul (basis i) (table i))

/-- `[CWYZ26]` affine folding step combining accumulator vector `acc` with staggered table `tbl` at challenge `γ`. -/
@[expose] def foldVec {R : Type} (C : CommRingModel R) (acc : Nat → R) (γ : R) (tbl : Nat → R) : Nat → R :=
  fun i => C.add (acc i) (C.mul γ (tbl i))

/-- `[CWYZ26]` claim combiner `accClaim + γ * tblClaim`. -/
@[expose] def foldClaim {R : Type} (C : CommRingModel R) (accClaim γ tblClaim : R) : R :=
  C.add accClaim (C.mul γ tblClaim)

/-- **Single-Phase `[CWYZ26]` Folding Soundness (`cwyz26_fold_step_sound`):**
Linear evaluation commutes identically with `[CWYZ26]` affine codeword/table folding. -/
theorem cwyz26_fold_step_sound {R : Type} (C : CommRingModel R)
    (basis acc tbl : Nat → R) (γ : R) :
    (m : Nat) →
    linearEval C basis (foldVec C acc γ tbl) m =
      foldClaim C (linearEval C basis acc m) γ (linearEval C basis tbl m)
  | 0 => by simp [linearEval, foldClaim, C.mul_zero, C.add_zero]
  | i + 1 => by
    simp only [linearEval, foldVec, cwyz26_fold_step_sound C basis acc tbl γ i, foldClaim]
    rw [C.left_distrib (basis i) (acc i) (C.mul γ (tbl i)),
        ← C.mul_assoc (basis i) γ (tbl i),
        C.mul_comm (basis i) γ,
        C.mul_assoc γ (basis i) (tbl i),
        C.left_distrib γ (linearEval C basis tbl i) (C.mul (basis i) (tbl i))]
    exact C.add_four_interchange
      (linearEval C basis acc i) (C.mul (basis i) (acc i))
      (C.mul γ (linearEval C basis tbl i)) (C.mul γ (C.mul (basis i) (tbl i)))

/-- Fold an arbitrary list of $k$ staggered `(γ_j, table_j)` phases into an initial open accumulator. -/
@[expose] def foldPhasesVec {R : Type} (C : CommRingModel R) :
    (Nat → R) → List (R × (Nat → R)) → (Nat → R)
  | acc, [] => acc
  | acc, (γ, tbl) :: rest => foldPhasesVec C (foldVec C acc γ tbl) rest

@[expose] def foldPhasesClaim {R : Type} (C : CommRingModel R) (basis : Nat → R) (m : Nat) :
    R → List (R × (Nat → R)) → R
  | cl, [] => cl
  | cl, (γ, tbl) :: rest => foldPhasesClaim C basis m (foldClaim C cl γ (linearEval C basis tbl m)) rest

/-- **Iterated $k$-Phase `[CWYZ26]` Staggered Folding Soundness (`cwyz26_iterated_k_phase_sound`):**
Folding $k$ staggered tables into a single open accumulator defers all openings to one terminal
check while preserving exact linear evaluation claims at every phase. -/
theorem cwyz26_iterated_k_phase_sound {R : Type} (C : CommRingModel R)
    (basis : Nat → R) (m : Nat) :
    (phases : List (R × (Nat → R))) → (acc : Nat → R) →
    linearEval C basis (foldPhasesVec C acc phases) m =
      foldPhasesClaim C basis m (linearEval C basis acc m) phases
  | [], _ => rfl
  | (γ, tbl) :: rest, acc => by
    simp only [foldPhasesVec, foldPhasesClaim,
      cwyz26_iterated_k_phase_sound C basis m rest (foldVec C acc γ tbl),
      cwyz26_fold_step_sound C basis acc tbl γ m]

/-- `[CWYZ26]` degree-1 affine combiner $w_{\alpha, \beta}(i) = f(i) + (\alpha + \beta \cdot x(i)) \cdot g(i)$. -/
@[expose] def cwyzCombine {Idx R : Type} (C : CommRingModel R)
    (xCoord : Idx → R) (α β : R) (f g : Idx → R) : Idx → R :=
  fun i => C.add (f i) (C.mul (C.add α (C.mul β (xCoord i))) (g i))

/-- Iterated $k$-phase `[CWYZ26]` affine folding across staggered phase oracles. -/
@[expose] def iteratedCwyzFold {Idx R : Type} (C : CommRingModel R) (xCoord : Idx → R) :
    (Idx → R) → List (Idx → R) → List (R × R) → (Idx → R)
  | acc, [], _ => acc
  | acc, _ :: _, [] => acc
  | acc, g :: gs, (α, β) :: chs =>
      iteratedCwyzFold C xCoord (cwyzCombine C xCoord α β acc g) gs chs

/-- **Staggered Phase Entry Commutation (`staggered_cwyz_entry_commutes`):**
Folding early phase-1 oracles `gs₁` under `chs₁` and then folding late-arriving phase-2 oracles `gs₂`
under `chs₂` (`chs₁.length = gs₁.length`) equals one unified `iteratedCwyzFold`. -/
theorem staggered_cwyz_entry_commutes {Idx R : Type} (C : CommRingModel R) (xCoord : Idx → R) :
    (acc : Idx → R) → (gs₁ gs₂ : List (Idx → R)) → (chs₁ chs₂ : List (R × R)) →
    chs₁.length = gs₁.length →
    iteratedCwyzFold C xCoord (iteratedCwyzFold C xCoord acc gs₁ chs₁) gs₂ chs₂ =
      iteratedCwyzFold C xCoord acc (gs₁ ++ gs₂) (chs₁ ++ chs₂)
  | _, [], _, [], _, _ => rfl
  | _, [], _, _ :: _, _, h => by cases h
  | _, _ :: _, _, [], _, h => by cases h
  | acc, g :: gs₁, gs₂, (α, β) :: chs₁, chs₂, h =>
      staggered_cwyz_entry_commutes C xCoord (cwyzCombine C xCoord α β acc g)
        gs₁ gs₂ chs₁ chs₂ (Nat.succ.inj h)

@[expose] def CloseOn {Idx R : Type} (InCode : (Idx → R) → Prop)
    (S : List Idx) (f : Idx → R) : Prop :=
  ∃ c : Idx → R, InCode c ∧ ∀ i ∈ S, f i = c i

@[expose] def MutualCloseOn {Idx R : Type} (InCode : (Idx → R) → Prop)
    (S : List Idx) (words : List (Idx → R)) : Prop :=
  ∀ w ∈ words, CloseOn InCode S w

/-- 2-word `[CWYZ26]` Theorem 4.10 step contract (`S ⊆ S'` with per-step agreement slack `loss`). -/
structure CwyzSubsetStep {Idx R : Type} [DecidableEq Idx]
    (C : CommRingModel R) (xCoord : Idx → R) (InCode : (Idx → R) → Prop)
    (loss : Nat) where
  GoodChal : (Idx → R) → (Idx → R) → (R × R) → Prop
  step_mca : ∀ (f g : Idx → R) (α β : R) (S' : List Idx) (target : Nat),
               GoodChal f g (α, β) →
               ListNodup S' →
               target + loss ≤ S'.length →
               CloseOn InCode S' (cwyzCombine C xCoord α β f g) →
               ∃ S : List Idx, ListNodup S ∧ (∀ i ∈ S, i ∈ S') ∧ target ≤ S.length ∧
                 CloseOn InCode S f ∧ CloseOn InCode S g

@[expose] def AllGoodSubsetChals {Idx R : Type} [DecidableEq Idx]
    {C : CommRingModel R} {xCoord : Idx → R} {InCode : (Idx → R) → Prop} {loss : Nat}
    (step : CwyzSubsetStep C xCoord InCode loss) :
    (Idx → R) → List (Idx → R) → List (R × R) → Prop
  | _, [], _ => True
  | _, _ :: _, [] => False
  | acc, g :: gs, (α, β) :: chs =>
      step.GoodChal acc g (α, β) ∧
      AllGoodSubsetChals step (cwyzCombine C xCoord α β acc g) gs chs

private theorem closeOn_mono {Idx R : Type} {InCode : (Idx → R) → Prop}
    {S S' : List Idx} (hSub : ∀ i ∈ S, i ∈ S') {w : Idx → R}
    (hClose : CloseOn InCode S' w) : CloseOn InCode S w := by
  rcases hClose with ⟨c, hC, hEq⟩
  exact ⟨c, hC, fun i hi => hEq i (hSub i hi)⟩

/-- **`[CWYZ26]` $k$-Phase Mutual Agreement Bridge (`cwyz26_mutual_agreement_k_phase`):**
Inductively lifts 2-word `[CWYZ26]` correlated agreement to $k$ staggered phase oracles. -/
theorem cwyz26_mutual_agreement_k_phase {Idx R : Type} [DecidableEq Idx]
    {C : CommRingModel R} {xCoord : Idx → R} {InCode : (Idx → R) → Prop} {loss : Nat}
    (step : CwyzSubsetStep C xCoord InCode loss) :
    (gs : List (Idx → R)) → (acc : Idx → R) → (chs : List (R × R)) →
    (SFinal : List Idx) → (target : Nat) →
    AllGoodSubsetChals step acc gs chs →
    ListNodup SFinal →
    target + gs.length * loss ≤ SFinal.length →
    CloseOn InCode SFinal (iteratedCwyzFold C xCoord acc gs chs) →
    ∃ S₀ : List Idx, ListNodup S₀ ∧ (∀ i ∈ S₀, i ∈ SFinal) ∧ target ≤ S₀.length ∧
      MutualCloseOn InCode S₀ (acc :: gs)
  | [], acc, _, SFinal, target, _, hNd, hLen, hClose => by
      rw [List.length_nil, Nat.zero_mul, Nat.add_zero] at hLen
      refine ⟨SFinal, hNd, (fun _ h => h), hLen, ?_⟩
      intro w hw
      cases hw with
      | head => exact hClose
      | tail _ hNil => cases hNil
  | _ :: _, _, [], _, _, hGood, _, _, _ => False.elim hGood
  | g :: gs, acc, (α, β) :: chs, SFinal, target, ⟨hGoodHead, hGoodTail⟩, hNd, hLen, hClose => by
      have hArith : (target + loss) + gs.length * loss ≤ SFinal.length := by
        rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc,
            Nat.add_right_comm target (gs.length * loss) loss] at hLen
        exact hLen
      obtain ⟨SMid, hNdMid, hSubMid, hLenMid, hMutMid⟩ :=
        cwyz26_mutual_agreement_k_phase step gs (cwyzCombine C xCoord α β acc g)
          chs SFinal (target + loss) hGoodTail hNd hArith hClose
      have hCombClose : CloseOn InCode SMid (cwyzCombine C xCoord α β acc g) :=
        hMutMid _ (.head _)
      obtain ⟨S₀, hNd₀, hSub₀, hLen₀, hCloseAcc, hCloseG⟩ :=
        step.step_mca acc g α β SMid target hGoodHead hNdMid hLenMid hCombClose
      refine ⟨S₀, hNd₀, (fun i hi => hSubMid i (hSub₀ i hi)), hLen₀, ?_⟩
      intro w hw
      cases hw with
      | head => exact hCloseAcc
      | tail _ hwTail =>
        cases hwTail with
        | head => exact hCloseG
        | tail _ hwGs =>
            exact closeOn_mono hSub₀ (hMutMid w (.tail _ hwGs))

/-! ## Genuine Non-Empty Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Genuine rate-3/4 binary parity code on `Fin 4`: `(f 0 ^^ f 1) == (f 2 ^^ f 3)`. -/
@[expose] def parityCode4 (f : Fin 4 → Bool) : Prop :=
  (xor (f 0) (f 1) == xor (f 2) (f 3)) = true

/-- Coordinate evaluation domain on `Fin 4` for `parity4CwyzStep`. -/
@[expose] def xCoord4 : Fin 4 → Bool :=
  fun i => (i.val % 2 == 1)

theorem xCoord4_odd (i : Fin 4) : xCoord4 i = true ↔ i.val % 2 = 1 :=
  beq_iff_eq

/-- Repair `f : Fin 4 → Bool` at one excluded index `j` so the result lies in `parityCode4`. -/
@[expose] def repairParity4 (f : Fin 4 → Bool) (j : Fin 4) : Fin 4 → Bool :=
  fun i =>
    if i == j then
      match j.val with
      | 0 => xor (f 1) (xor (f 2) (f 3))
      | 1 => xor (f 0) (xor (f 2) (f 3))
      | 2 => xor (f 3) (xor (f 0) (f 1))
      | _ => xor (f 2) (xor (f 0) (f 1))
    else
      f i

private theorem repairParity4_inCode (f : Fin 4 → Bool) (j : Fin 4) :
    parityCode4 (repairParity4 f j) := by
  unfold parityCode4 repairParity4
  rcases j with ⟨jv, hjv⟩
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    match jv with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | _ + 4 => omega

private theorem repairParity4_agrees_ne (f : Fin 4 → Bool) (j i : Fin 4) (hNe : i ≠ j) :
    f i = repairParity4 f j i := by
  unfold repairParity4
  have hFalse : (i == j) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hFalse]

@[expose] def allFin4 : List (Fin 4) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

private theorem fin4_missing_or_full (S : List (Fin 4)) :
    (∀ i : Fin 4, i ∈ S) ∨ (∃ j : Fin 4, j ∉ S) := by
  if h0 : (⟨0, by decide⟩ : Fin 4) ∈ S then
    if h1 : (⟨1, by decide⟩ : Fin 4) ∈ S then
      if h2 : (⟨2, by decide⟩ : Fin 4) ∈ S then
        if h3 : (⟨3, by decide⟩ : Fin 4) ∈ S then
          refine Or.inl fun i => ?_
          rcases i with ⟨v, hv⟩
          match v with
          | 0 => exact h0
          | 1 => exact h1
          | 2 => exact h2
          | 3 => exact h3
          | _ + 4 => omega
        else exact Or.inr ⟨⟨3, by decide⟩, h3⟩
      else exact Or.inr ⟨⟨2, by decide⟩, h2⟩
    else exact Or.inr ⟨⟨1, by decide⟩, h1⟩
  else exact Or.inr ⟨⟨0, by decide⟩, h0⟩

/-- Genuine rate-3/4 parity-code `CwyzSubsetStep` on `Fin 4` with `loss := 1`:
`GoodChal f g (α, β)` genuinely enforces that folding into `parityCode4` implies both input
words lie in `parityCode4` (refuted on non-codeword cancellation challenges!). -/
@[expose] def parity4CwyzStep :
    CwyzSubsetStep gf2RingModel xCoord4 parityCode4 1 where
  GoodChal f g ch :=
    parityCode4 (cwyzCombine gf2RingModel xCoord4 ch.1 ch.2 f g) →
      parityCode4 f ∧ parityCode4 g
  step_mca f g α β S' target hGood hNd hLen hClose := by
    cases fin4_missing_or_full S' with
    | inl hFull =>
        rcases hClose with ⟨c, hInC, hEqC⟩
        have hCombEq : cwyzCombine gf2RingModel xCoord4 α β f g = c :=
          funext fun i => hEqC i (hFull i)
        have hCombIn : parityCode4 (cwyzCombine gf2RingModel xCoord4 α β f g) := by
          rw [hCombEq]; exact hInC
        obtain ⟨hF, hG⟩ := hGood hCombIn
        exact ⟨S', hNd, fun _ h => h, Nat.le_trans (Nat.le_succ target) hLen,
          ⟨f, hF, fun _ _ => rfl⟩, ⟨g, hG, fun _ _ => rfl⟩⟩
    | inr hMiss =>
        rcases hMiss with ⟨j, hjNot⟩
        refine ⟨S', hNd, fun _ h => h, Nat.le_trans (Nat.le_succ target) hLen,
          ⟨repairParity4 f j, repairParity4_inCode f j,
            fun i hi => repairParity4_agrees_ne f j i (fun hEq => hjNot (hEq ▸ hi))⟩,
          ⟨repairParity4 g j, repairParity4_inCode g j,
            fun i hi => repairParity4_agrees_ne g j i (fun hEq => hjNot (hEq ▸ hi))⟩⟩

/-- Two explicit non-zero parity codewords on `Fin 4`: `[1, 0, 1, 0]` and `[0, 1, 0, 1]`. -/
@[expose] def parityCwA : Fin 4 → Bool := fun i => i.val == 0 || i.val == 2
@[expose] def parityCwB : Fin 4 → Bool := fun i => i.val == 1 || i.val == 3

/-- Non-codeword `[1, 0, 0, 0]` on `Fin 4` demonstrating `GoodChal` is strictly non-vacuous. -/
@[expose] def parityNonCw : Fin 4 → Bool := fun i => i.val == 0

/-- Complementing all four bits preserves odd parity but changes the received word. -/
theorem parityNonCw_support (i : Fin 4) : parityNonCw i = true ↔ i.val = 0 :=
  beq_iff_eq

/-- Refutation showing `parity4CwyzStep.GoodChal` rejects bad cancellation challenges on non-codewords. -/
theorem parity4CwyzStep_bad_chal_refuted :
    ¬ parity4CwyzStep.GoodChal parityNonCw parityNonCw (true, false) := by
  intro hGood
  have hComb : parityCode4 (cwyzCombine gf2RingModel xCoord4 true false parityNonCw parityNonCw) := by
    unfold parityCode4
    decide
  have hBad : parityCode4 parityNonCw := (hGood hComb).1
  unfold parityCode4 at hBad
  revert hBad
  decide

/-- Genuine 1-round accepting receiver + `RbrGhost` over `Bool` (`a = false` true statement,
`c = true` lucky challenge coin, `badCard 0 = 1`). -/
@[expose] def bitZeroPres : PresObj where
  Stmt    := Bool
  Meaning := fun b => b = false
  Wit     := fun _ => Unit

@[expose] def oneRoundAcceptRecv : Recv Bool Unit Bool Unit where
  N   := 1
  run := fun a tr =>
    match tr with
    | [(_, c)] => if !a || c then some () else none
    | _ => none

@[expose] def oneRoundAcceptGhost : RbrGhost bitZeroPres trivialTargetPres oneRoundAcceptRecv where
  Live a pref := a = false ∨ ∃ m, pref = [(m, true)]
  badCard _ := 1
  doomed_init a hNot hLive := by
    cases hLive with
    | inl ha => exact hNot ha
    | inr hEx => rcases hEx with ⟨_, hNil⟩; cases hNil
  accept_live a tr b hLen hRun _ := by
    cases tr with
    | nil => cases hLen
    | cons mc rest =>
      cases rest with
      | cons _ _ => cases hLen
      | nil =>
        rcases mc with ⟨m, c⟩
        unfold oneRoundAcceptRecv at hRun
        dsimp only at hRun
        cases a <;> cases c
        · exact Or.inl rfl
        · exact Or.inl rfl
        · cases hRun
        · exact Or.inr ⟨m, rfl⟩
  flip_bound a pref m hLt hDoom L hNodup hFlip := by
    cases pref with
    | cons _ _ =>
      simp only [oneRoundAcceptRecv, List.length_cons] at hLt
      omega
    | nil =>
      have hNotFalse : a ≠ false := fun ha => hDoom (Or.inl ha)
      have hOnlyTrue : ∀ c ∈ L, c = true := by
        intro c hc
        cases c with
        | true => rfl
        | false =>
          exfalso
          apply hFlip false hc
          intro hLive
          cases hLive with
          | inl ha => exact hNotFalse ha
          | inr hEx =>
            rcases hEx with ⟨_, hEq⟩
            injection hEq with hHd _
            injection hHd with _ hF
            cases hF
      cases L with
      | nil => exact Nat.zero_le 1
      | cons c₁ rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons c₂ tail =>
          have h1 := hOnlyTrue c₁ (.head _)
          have h2 := hOnlyTrue c₂ (.tail _ (.head _))
          exact False.elim (hNodup.1 (by rw [h1, ← h2]; exact .head _))
  pullWit _ _ _ _ _ := ()

/-- Concrete non-empty 1-flip state-restoration entry (`flipCoins := [true]`) on false statement `true`. -/
@[expose] def oneFlipSrEntry : StateRestorationRoundEntry Bool Unit :=
  { pref := [], msg := (), flipCoins := [true] }

/-- Constructive `0 Classical.choice` first-flip extraction witness on `oneRoundAcceptGhost`. -/
theorem oneRoundAcceptGhost_first_flip_witness :
    ∃ k, k < ([((), true)] : List (Unit × Bool)).length ∧
      ¬ oneRoundAcceptGhost.Live true (([((), true)] : List (Unit × Bool)).take k) ∧
      oneRoundAcceptGhost.Live true (([((), true)] : List (Unit × Bool)).take (k + 1)) := by
  refine rbr_state_restoration_first_flip oneRoundAcceptGhost true
    (fun h => by cases h)
    (fun pref => match pref with | [(_, true)] => true | _ => false)
    (fun pref => ?_)
    [((), true)] () rfl rfl trivial
  cases pref with
  | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h with
        | inl ha => cases ha
        | inr hEx => rcases hEx with ⟨_, hNil⟩; cases hNil
  | cons mc rest =>
      rcases mc with ⟨m, c⟩
      cases rest with
      | nil =>
          cases c with
          | false =>
              constructor
              · intro h; cases h
              · intro h; cases h with
                | inl ha => cases ha
                | inr hEx =>
                    rcases hEx with ⟨_, hEq⟩
                    injection hEq with hHd _
                    injection hHd
          | true =>
              constructor
              · intro _; exact Or.inr ⟨m, rfl⟩
              · intro _; rfl
      | cons _ _ =>
          constructor
          · cases c <;> (intro h; cases h)
          · intro h; cases h with
            | inl ha => cases ha
            | inr hEx => rcases hEx with ⟨_, hEq⟩; cases hEq

end Aurora.Proof.FoldCore

end
