module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares

/-!
# `Aurora.Proof.FoldCore` — Straight-Line QROM Folding, State-Restoration `RbrGhost`, Gruen/SVO Sumcheck, `BitZ`, Hilbert-90, `[CWYZ26]`, `SealC`, `OpeningShipped`, `Hotwire`, `<P | B | Q>` Cut-Folding, & 4-Tier Dispatch

Mechanizes the load-bearing algebraic reductions of Aurora's straight-line ROM/QROM proof spine
over arbitrary constructive `CommRingModel R` carriers (`0` Mathlib, `0 Classical.choice`,
`0` non-QROM rewinding):

1. **Straight-Line `RbrGhost` State-Restoration Counting Bound**:
   - `rbr_round_state_restoration_bound`, `rbr_state_restoration_union_bound`,
     `rbr_state_restoration_doomed_init_round0`: constructive additive counting over
     `Aurora.Proof.PresSquares.RbrGhost` without rewinding exponents.
2. **Gruen `ZeroCheck` $g_1$-Omission (`gruen_omit_g1_reconstruct_exact`, `gruen_reconstructG1_unique`)**:
   Exact division-free reconstruction of $g_1$ from $s = g(0) + g(1)$ and $(g_0, g_2, g_3)$.
3. **Dao–Thaler Small-Value Optimization (`daoThaler_svo_bucket_accum_eq`)**:
   Replaces $N$ full ring multiplications with $N$ bucket additions plus $K$ palette multiplications.
4. **Slot-First `BitZ` v4 `MappedSumcheck` (`mapped_flip_channel_exact`, `mapped_flip_bound_exact`, `mapped_rbrGhost_scale`)**:
   Degree-1 affine realization $1 + b_R \cdot (g - 1) = g^b$ plus bounded-fiber `CoinMapping` RBR scaling.
5. **Frigo–Shelat Char-2 Hilbert-90 1-Square Batch Collapse**:
   - `hilbert90_char2_one_square_collapse`, `frigo_shelat_batched_hilbert90_one_square`,
     `gf2Ext3_frigo_shelat_batched_hilbert90`: proves
     $\sum_k \delta_k^2 (t_k^2 + t_k) = (\sum_k \delta_k t_k)^2 + \sum_k \delta_k^2 t_k$ over any
     characteristic-2 `CommRingModel` and instantiates on `GF2Ext3`.
6. **`[CWYZ26]` Multi-Phase Open `FoldAcc`, Staggered Entry, & Correlated Agreement**:
   `cwyz26_fold_step_sound`, `cwyz26_iterated_k_phase_sound`, `staggered_cwyz_entry_commutes`,
   `cwyz26_mutual_agreement_k_phase`.
7. **`SealC` Blinded Product Check (`sealC_blinded_product_iff`) & `OpeningShipped` Involutive Fiber Bijection (`maskedOpening_fiber_bijective`, `maskCodeword_fiber_bijective`)**.
8. **`Hotwire` Char-Agnostic Mirror Check (`hotwire_mirror_bit_zero_iff_chunk_sum_one`), Open RAM Cospan Cancellation (`sparseRam_chain_telescope`, `mergeSparseRamSlots_deltaSum_additive`), & `<P | B | Q>` Cut-Folding (`foldCutCoReceipt_common_cut_sound`)**.
9. **Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `ProofBackendSpec`, `routeProofBackend`)**:
   First-class dispatch across `.clearWitness` (`SlbcCheckC`), `.voleInTheHead`, `.hashCodewordBcs`
   (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`), and `.latticeAjtaiFold` (`Akita`+`Whiteout`,
   pay-per-support/one-hot Ajtai, and threshold `co-Lattice` MPC), proving
   `routeProofBackend_hid_never_clear`, `routeProofBackend_hid_lattice_masked`,
   `routeProofBackend_strictQrom_excludes_rewinding`, `routeProofBackend_lattice_first_class`,
   and `routeProofBackend_admitted`.
-/

public section

namespace Aurora.Proof.FoldCore

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 1. Straight-Line `RbrGhost` State-Restoration Counting Bound -/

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

/-- Inductive validity of a multi-round adversarial state-restoration query log. -/
@[expose] def ValidStateRestorationLog {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) :
    List (StateRestorationRoundEntry Coin Msg) → Prop
  | [] => True
  | e :: rest => ValidStateRestorationEntry g a e ∧ ValidStateRestorationLog g a rest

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

/-- **Straight-Line State-Restoration Union Bound (`rbr_state_restoration_union_bound`):**
Across any schedule of `T = log.length` state-restoration round entries against `g : RbrGhost P Q r`,
total bad state-restoration flip queries sum additively (`≤ cumulativeBadCard g log`) with zero
rewinding blowup. -/
theorem rbr_state_restoration_union_bound {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) :
    (log : List (StateRestorationRoundEntry Coin Msg)) →
    ValidStateRestorationLog g a log →
    totalBadFlipQueries log ≤ cumulativeBadCard g log
  | [], _ => by simp [totalBadFlipQueries]
  | e :: rest, ⟨hE, hRest⟩ =>
    Nat.add_le_add
      (rbr_round_state_restoration_bound g a e hE)
      (rbr_state_restoration_union_bound g a rest hRest)

/-- Uniform per-round cap corollary: if every round `i < r.N` satisfies `g.badCard i ≤ bMax`,
then `totalBadFlipQueries log ≤ log.length * bMax`. -/
theorem rbr_state_restoration_uniform_bound {Coin Msg : Type} [DecidableEq Coin]
    {P Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (bMax : Nat)
    (hCap : ∀ i, i < r.N → g.badCard i ≤ bMax) :
    (log : List (StateRestorationRoundEntry Coin Msg)) →
    ValidStateRestorationLog g a log →
    totalBadFlipQueries log ≤ log.length * bMax
  | [], _ => by simp [totalBadFlipQueries]
  | e :: rest, ⟨hE, hRest⟩ => by
    have hHead : e.flipCoins.length ≤ bMax :=
      Nat.le_trans (rbr_round_state_restoration_bound g a e hE) (hCap e.pref.length hE.1)
    have hTail := rbr_state_restoration_uniform_bound g a bMax hCap rest hRest
    simp only [totalBadFlipQueries, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (rest.length * bMax) bMax]
    exact Nat.add_le_add hHead hTail

/-! ## 2. Gruen `ZeroCheck` $g_1$-Omission Exact Reconstruction -/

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

/-! ## 3. Dao–Thaler Small-Value Optimization (`SVO`) Bucket Accumulation -/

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

/-! ## 4. Slot-First `BitZ` v4 `MappedSumcheck` Channel & Fiber-Pigeonhole Scaling -/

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

/-! ## 5. Frigo–Shelat Characteristic-2 Hilbert-90 1-Square & $M$-Term Batch Collapse -/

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

/-! ## 6. `[CWYZ26]` Ground-Zero Open `FoldAcc`, Staggered Entry, & $k$-Phase Mutual Agreement -/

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

/-! ## 7. `SealC` Blinded Product Check & `OpeningShipped` Involutive Fiber Bijection -/

/-- Correlated linear cross-mask $r_{ab} = a \cdot r_b + b \cdot r_a + r_a \cdot r_b - r_c$
for `SealC` blinded values $\hat{a} = a + r_a$, $\hat{b} = b + r_b$, $\hat{c} = c + r_c$. -/
@[expose] def sealCCrossMask {R : Type} (C : CommRingModel R) (a b ra rb rc : R) : R :=
  C.add (C.add (C.mul a rb) (C.mul b ra)) (C.add (C.mul ra rb) (C.neg rc))

private theorem neg_add_eq {R : Type} (C : CommRingModel R) (x y : R) :
    C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  have h0 : C.add (C.add (C.neg x) (C.neg y)) (C.add x y) = C.zero := by
    rw [C.add_four_interchange (C.neg x) x (C.neg y) y, C.add_left_neg, C.add_left_neg, C.zero_add]
  have h1 := congrArg (fun z => C.add z (C.neg (C.add x y))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1.symm

/-- **`SealC` Blinded Product Soundness & Completeness (`sealC_blinded_product_iff`):**
Over any commutative ring `R`, the blinded relation $(\hat{a} \cdot \hat{b}) - \hat{c} = r_{ab}$
holds **if and only if** the underlying witness triple satisfies $a \cdot b = c$, requiring `0`
outer R1CS circuits and `0` double-mask codewords. -/
theorem sealC_blinded_product_iff {R : Type} (C : CommRingModel R)
    (a b c ra rb rc : R) :
    let aHat := C.add a ra
    let bHat := C.add b rb
    let cHat := C.add c rc
    let rCross := sealCCrossMask C a b ra rb rc
    C.add (C.mul aHat bHat) (C.neg cHat) = rCross ↔ C.mul a b = c := by
  intro aHat bHat cHat rCross
  have hDecomp : C.add (C.mul aHat bHat) (C.neg cHat) =
      C.add (C.add (C.mul a b) (C.neg c)) rCross := by
    dsimp [aHat, bHat, cHat, rCross, sealCCrossMask]
    rw [C.left_distrib, C.right_distrib, C.right_distrib, C.mul_comm ra b, neg_add_eq C c rc]
    rw [C.add_four_interchange (C.mul a b) (C.mul a rb) (C.mul b ra) (C.mul ra rb)]
    rw [C.add_assoc (C.mul a b) (C.mul a rb) (C.add (C.mul b ra) (C.mul ra rb)),
        ← C.add_assoc (C.mul a rb) (C.mul b ra) (C.mul ra rb)]
    let M := C.add (C.mul a rb) (C.mul b ra)
    change C.add (C.add (C.mul a b) (C.add M (C.mul ra rb))) (C.add (C.neg c) (C.neg rc)) =
      C.add (C.add (C.mul a b) (C.neg c)) (C.add M (C.add (C.mul ra rb) (C.neg rc)))
    rw [C.add_four_interchange (C.mul a b) (C.neg c) (C.add M (C.mul ra rb)) (C.neg rc),
        C.add_assoc M (C.mul ra rb) (C.neg rc)]
  rw [hDecomp]
  constructor
  · intro hEq
    have hSub := congrArg (fun z => C.add z (C.neg rCross)) hEq
    rw [C.add_assoc, C.add_right_neg, C.add_zero] at hSub
    have hAddC := congrArg (fun z => C.add z c) hSub
    rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at hAddC
    exact hAddC
  · intro hMul
    rw [hMul, C.add_right_neg, C.zero_add]

/-- `OpeningShipped` (`UniformPlan`) reversible pad-shift witness masking structure (`0`-TV shift). -/
structure MaskedOpening (Wit Pad : Type) where
  maskShift   : Pad → Wit → Wit
  unmaskShift : Pad → Wit → Wit
  left_inv    : ∀ (p : Pad) (w : Wit), unmaskShift p (maskShift p w) = w
  right_inv   : ∀ (p : Pad) (w : Wit), maskShift p (unmaskShift p w) = w

/-- Pointwise codeword pad-masking `maskCodeword C pad cw i := cw i + pad i` over `CommRingModel R`. -/
@[expose] def maskCodeword {Idx R : Type} (C : CommRingModel R)
    (pad : Idx → R) (cw : Idx → R) : Idx → R :=
  fun i => C.add (cw i) (pad i)

/-- Pointwise codeword pad-unmasking `unmaskCodeword C pad cw i := cw i - pad i`. -/
@[expose] def unmaskCodeword {Idx R : Type} (C : CommRingModel R)
    (pad : Idx → R) (cw : Idx → R) : Idx → R :=
  fun i => C.add (cw i) (C.neg (pad i))

/-- Construct an `OpeningShipped` `MaskedOpening` instance on codeword functions `Idx → R`. -/
@[expose] def codewordMaskedOpening {Idx R : Type} (C : CommRingModel R) :
    MaskedOpening (Idx → R) (Idx → R) where
  maskShift   := maskCodeword C
  unmaskShift := unmaskCodeword C
  left_inv := fun p w => by
    funext i
    unfold maskCodeword unmaskCodeword
    rw [C.add_assoc, C.add_right_neg, C.add_zero]
  right_inv := fun p w => by
    funext i
    unfold maskCodeword unmaskCodeword
    rw [C.add_assoc, C.add_left_neg, C.add_zero]

/-- In characteristic-2 rings (`∀ x, x + x = 0`), `maskCodeword C pad` is a strict two-sided involution. -/
theorem maskCodeword_char2_involutive {Idx R : Type} (C : CommRingModel R)
    (hChar2 : ∀ x : R, C.add x x = C.zero) (pad cw : Idx → R) :
    maskCodeword C pad (maskCodeword C pad cw) = cw := by
  funext i
  unfold maskCodeword
  rw [C.add_assoc, hChar2 (pad i), C.add_zero]

/-- **`OpeningShipped` Exact Fiber Bijection (`maskedOpening_fiber_bijective`):**
For every pad `p`, `M.maskShift p` is a two-sided bijection on witness fibers (injective and surjective),
and in particular `maskCodeword C pad` induces an exact fiber bijection on codewords (involutive in char 2). -/
theorem maskedOpening_fiber_bijective {Wit Pad : Type} (M : MaskedOpening Wit Pad) (p : Pad) :
    (∀ w₁ w₂ : Wit, M.maskShift p w₁ = M.maskShift p w₂ → w₁ = w₂) ∧
    (∀ y : Wit, ∃ w : Wit, M.maskShift p w = y) := by
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ hEq
    calc
      w₁ = M.unmaskShift p (M.maskShift p w₁) := (M.left_inv p w₁).symm
      _  = M.unmaskShift p (M.maskShift p w₂) := by rw [hEq]
      _  = w₂ := M.left_inv p w₂
  · intro y
    exact ⟨M.unmaskShift p y, M.right_inv p y⟩

theorem maskCodeword_fiber_bijective {Idx R : Type} (C : CommRingModel R) (pad : Idx → R) :
    (∀ cw₁ cw₂ : Idx → R, maskCodeword C pad cw₁ = maskCodeword C pad cw₂ → cw₁ = cw₂) ∧
    (∀ y : Idx → R, ∃ cw : Idx → R, maskCodeword C pad cw = y) :=
  maskedOpening_fiber_bijective (codewordMaskedOpening C) pad

/-! ## 8. `Hotwire` Mirror Check, Open RAM Cospans, & `<P | B | Q>` Cut-Folding -/

/-- Char-agnostic degree-3 `Hotwire` mirror one-hot residual:
checks `(1 - mirrorBit) · (chunkSum - 1)` alongside `mirrorBit + chunkSum = 1`. -/
@[expose] def hotwireMirrorResidual {R : Type} (C : CommRingModel R)
    (mirrorBit chunkSum : R) : R :=
  C.mul (C.add C.one (C.neg mirrorBit)) (C.add chunkSum (C.neg C.one))

/-- **`Hotwire` Char-Agnostic Mirror-Bit Activation (`hotwire_mirror_bit_zero_iff_chunk_sum_one`):**
Over *any* `CommRingModel R` (independent of characteristic), given the mirror partition identity
`mirrorBit + chunkSum = 1`, the mirror bit vanishes iff `chunkSum = 1` (and when it vanishes,
`hotwireMirrorResidual C mirrorBit chunkSum = 0`). -/
theorem hotwire_mirror_bit_zero_iff_chunk_sum_one {R : Type} (C : CommRingModel R)
    (mirrorBit chunkSum : R)
    (hUnit : C.add mirrorBit chunkSum = C.one) :
    (mirrorBit = C.zero ↔ chunkSum = C.one) ∧
    (mirrorBit = C.zero → hotwireMirrorResidual C mirrorBit chunkSum = C.zero) := by
  have hIff : mirrorBit = C.zero ↔ chunkSum = C.one := by
    constructor
    · intro hM
      rw [hM, C.zero_add] at hUnit
      exact hUnit
    · intro hS
      rw [hS] at hUnit
      calc
        mirrorBit = C.add mirrorBit C.zero := (C.add_zero mirrorBit).symm
        _ = C.add mirrorBit (C.add C.one (C.neg C.one)) := by rw [C.add_right_neg]
        _ = C.add (C.add mirrorBit C.one) (C.neg C.one) := (C.add_assoc _ _ _).symm
        _ = C.add C.one (C.neg C.one) := by rw [hUnit]
        _ = C.zero := C.add_right_neg C.one
  refine ⟨hIff, fun hM => ?_⟩
  have hS : chunkSum = C.one := hIff.mp hM
  unfold hotwireMirrorResidual
  rw [hS, C.add_right_neg, C.mul_zero]

/-- Additive RAM cospan boundary delta $\Delta(\mathrm{pre}, \mathrm{post}) = \mathrm{post} - \mathrm{pre}$. -/
@[expose] def cospanDelta {R : Type} (C : CommRingModel R) (preFp postFp : R) : R :=
  C.add postFp (C.neg preFp)

/-- **Two-Cospan Boundary Cancellation (`sparseRam_cospan_cancel`):**
Composing two adjacent RAM regions across shared intermediate state `midFp` cancels `midFp`
identically without global RAM sorting. -/
theorem sparseRam_cospan_cancel {R : Type} (C : CommRingModel R) (initFp midFp finalFp : R) :
    C.add (cospanDelta C initFp midFp) (cospanDelta C midFp finalFp) =
      cospanDelta C initFp finalFp := by
  unfold cospanDelta
  rw [C.add_comm (C.add midFp (C.neg initFp)) (C.add finalFp (C.neg midFp)),
      C.add_assoc finalFp (C.neg midFp) (C.add midFp (C.neg initFp)),
      ← C.add_assoc (C.neg midFp) midFp (C.neg initFp),
      C.add_left_neg, C.zero_add]

/-- Sum cospan boundary deltas along a chain of intermediate RAM handoff snapshots. -/
@[expose] def chainCospanDeltas {R : Type} (C : CommRingModel R) : R → List R → R
  | _, [] => C.zero
  | cur, next :: rest => C.add (cospanDelta C cur next) (chainCospanDeltas C next rest)

@[expose] def lastState {R : Type} : R → List R → R
  | cur, [] => cur
  | _, next :: rest => lastState next rest

/-- **Multi-Segment Open RAM Cospan Telescope (`sparseRam_chain_telescope`):**
Across any number of open dynamic jump/syscall cospan boundaries, intermediate RAM fingerprints
cancel to `cospanDelta C initFp (lastState initFp chain)`. -/
theorem sparseRam_chain_telescope {R : Type} (C : CommRingModel R) :
    (chain : List R) → (initFp : R) →
    chainCospanDeltas C initFp chain = cospanDelta C initFp (lastState initFp chain)
  | [], initFp => by
    simp [chainCospanDeltas, lastState, cospanDelta, C.add_right_neg]
  | next :: rest, initFp => by
    simp only [chainCospanDeltas, lastState, sparseRam_chain_telescope C rest next,
      sparseRam_cospan_cancel C initFp next (lastState next rest)]

/-- Sorted per-address `(preVal, postVal)` boundary entry of a coarse macro-shard step. -/
structure RamSlotVal where
  addr    : Nat
  preVal  : Nat
  postVal : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def ramNetDelta : List RamSlotVal → Int
  | [] => 0
  | s :: rest => ((s.postVal : Int) - (s.preVal : Int)) + ramNetDelta rest

@[expose] def mergeConsSlot (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal)) :
    List RamSlotVal → Option (List RamSlotVal)
  | [] => some (x :: xs)
  | y :: ys =>
      if x.addr < y.addr then
        (mergeXs (y :: ys)).map (x :: ·)
      else if y.addr < x.addr then
        (mergeConsSlot x xs mergeXs ys).map (y :: ·)
      else if x.postVal = y.preVal then
        (mergeXs ys).map ({ addr := x.addr, preVal := x.preVal, postVal := y.postVal } :: ·)
      else
        none

/-- Linear $O(|L_1| + |L_2|)$ structural sorted merge-scan cancelling intermediate `s₁.postVal = s₂.preVal`
states across adjacent macro-shards (`0` `WellFounded.fix`, failing closed on stale reads). -/
@[expose] def mergeSparseRamSlots : List RamSlotVal → List RamSlotVal → Option (List RamSlotVal)
  | [], ys => some ys
  | x :: xs, ys => mergeConsSlot x xs (mergeSparseRamSlots xs) ys

private theorem mergeConsSlot_deltaSum_additive (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihX : ∀ s₂ res, mergeXs s₂ = some res → ramNetDelta res = ramNetDelta xs + ramNetDelta s₂) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ramNetDelta res = ramNetDelta (x :: xs) + ramNetDelta ys
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      dsimp only [ramNetDelta]
      rw [Int.add_zero]
  | y :: ys', res, hStep => by
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            have hSub := ihX (y :: ys') tl hRec
            dsimp only [ramNetDelta] at hSub ⊢
            rw [hSub, Int.add_assoc]
      else
        simp only [hxy, ↓reduceIte] at hStep
        if hyx : y.addr < x.addr then
          simp only [hyx, ↓reduceIte] at hStep
          cases hRec : mergeConsSlot x xs mergeXs ys' with
          | none => rw [hRec] at hStep; cases hStep
          | some tl =>
              rw [hRec] at hStep
              injection hStep with hEq
              subst hEq
              have hSub := mergeConsSlot_deltaSum_additive x xs mergeXs ihX ys' tl hRec
              dsimp only [ramNetDelta] at hSub ⊢
              rw [hSub]
              let dx : Int := (x.postVal : Int) - (x.preVal : Int)
              let dy : Int := (y.postVal : Int) - (y.preVal : Int)
              change dy + ((dx + ramNetDelta xs) + ramNetDelta ys') =
                (dx + ramNetDelta xs) + (dy + ramNetDelta ys')
              rw [← Int.add_assoc dy (dx + ramNetDelta xs) _,
                  Int.add_comm dy (dx + ramNetDelta xs),
                  Int.add_assoc (dx + ramNetDelta xs) dy _]
        else
          simp only [hyx, ↓reduceIte] at hStep
          if hMatch : x.postVal = y.preVal then
            simp only [hMatch, ↓reduceIte] at hStep
            cases hRec : mergeXs ys' with
            | none => rw [hRec] at hStep; cases hStep
            | some tl =>
                rw [hRec] at hStep
                injection hStep with hEq
                subst hEq
                have hSub := ihX ys' tl hRec
                dsimp only [ramNetDelta]
                rw [hSub, hMatch]
                let a : Int := (x.preVal : Int)
                let b : Int := (y.preVal : Int)
                let c : Int := (y.postVal : Int)
                have hTele : c - a = (b - a) + (c - b) := by
                  rw [Int.sub_eq_add_neg (a := c) (b := a),
                      Int.sub_eq_add_neg (a := b) (b := a),
                      Int.sub_eq_add_neg (a := c) (b := b),
                      Int.add_comm b (-a), Int.add_assoc (-a) b (c + -b),
                      ← Int.add_assoc b c (-b), Int.add_comm b c, Int.add_assoc c b (-b),
                      Int.add_right_neg b, Int.add_zero c, Int.add_comm (-a) c]
                change (c - a) + (ramNetDelta xs + ramNetDelta ys') =
                  ((b - a) + ramNetDelta xs) + ((c - b) + ramNetDelta ys')
                rw [hTele, Int.add_assoc (b - a) (c - b) _,
                    ← Int.add_assoc (c - b) (ramNetDelta xs) _,
                    Int.add_comm (c - b) (ramNetDelta xs),
                    Int.add_assoc (ramNetDelta xs) (c - b) _,
                    ← Int.add_assoc (b - a) (ramNetDelta xs) _]
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Telescoping Macro-Shard RAM Conservation (`mergeSparseRamSlots_deltaSum_additive`).** -/
theorem mergeSparseRamSlots_deltaSum_additive :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    ramNetDelta merged = ramNetDelta s₁ + ramNetDelta s₂
  | [], ys, merged, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      dsimp only [ramNetDelta]
      rw [Int.zero_add]
  | x :: xs, s₂, merged, h =>
      mergeConsSlot_deltaSum_additive x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_deltaSum_additive xs) s₂ merged h

@[expose] def sumPortDeltas : List Int → Int
  | [] => 0
  | d :: ds => d + sumPortDeltas ds

private theorem sumPortDeltas_append :
    (xs ys : List Int) → sumPortDeltas (xs ++ ys) = sumPortDeltas xs + sumPortDeltas ys
  | [], ys => (Int.zero_add (sumPortDeltas ys)).symm
  | x :: xs, ys => by
      dsimp only [List.cons_append, sumPortDeltas]
      rw [sumPortDeltas_append xs ys, Int.add_assoc]

/-- Open half-turn `<P | B` or `B | Q>` `CoReceipt` parameterized by `Aurora.Core.Syntax.CommitHolder`
and carrying an open accumulated claim `openAccClaim : R`. -/
structure HalfTurnReceipt (R InPort OutPort : Type) (Rel : InPort → OutPort → Prop) where
  inPort           : InPort
  outPort          : OutPort
  holder           : CommitHolder
  openAccClaim     : R
  signedPortDeltas : List Int
  relHolds         : Rel inPort outPort

/-- Composed `<P | B | Q>` cut-folded receipt over open `FoldAcc` claims proving the common cut
relation `∃ y : CutPort, RelA inVal y ∧ RelB y outVal` and folded open claim conservation. -/
structure CutFoldedReceipt (R X CutPort Z : Type)
    (RelA : X → CutPort → Prop) (RelB : CutPort → Z → Prop) where
  inVal           : X
  outVal          : Z
  foldedAccClaim  : R
  combinedDeltas  : List Int
  commonCutHolds  : ∃ y : CutPort, RelA inVal y ∧ RelB y outVal
  portBalanced    : sumPortDeltas combinedDeltas = 0

/-- Fold two open `<P | B` and `B | Q>` half-turns at folding challenge `γ` into one `<P | B | Q>`
cut-folded receipt over `CommRingModel R`. -/
@[expose] def foldCutCoReceipt {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB) :
    Option (CutFoldedReceipt R X CutPort Z RelA RelB) :=
  if hCut : left.outPort = right.inPort then
    let deltas := left.signedPortDeltas ++ right.signedPortDeltas
    if hBal : sumPortDeltas deltas = 0 then
      some
        { inVal          := left.inPort
          outVal         := right.outPort
          foldedAccClaim := foldClaim C left.openAccClaim γ right.openAccClaim
          combinedDeltas := deltas
          commonCutHolds := ⟨left.outPort, left.relHolds, by rw [hCut]; exact right.relHolds⟩
          portBalanced   := hBal }
    else
      none
  else
    none

/-- **Common-Cut `<P | B | Q>` Open `FoldAcc` Soundness (`foldCutCoReceipt_common_cut_sound`):**
When `foldCutCoReceipt` accepts two open half-turn receipts, the common cut relation
`∃ y, RelA res.inVal y ∧ RelB y res.outVal` holds, signed port deltas sum to zero, and the
combined open accumulator claim equals `foldClaim C left.openAccClaim γ right.openAccClaim`. -/
theorem foldCutCoReceipt_common_cut_sound {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (res : CutFoldedReceipt R X CutPort Z RelA RelB)
    (hFold : foldCutCoReceipt C γ left right = some res) :
    (∃ y : CutPort, RelA res.inVal y ∧ RelB y res.outVal) ∧
    sumPortDeltas left.signedPortDeltas + sumPortDeltas right.signedPortDeltas = 0 ∧
    res.foldedAccClaim = foldClaim C left.openAccClaim γ right.openAccClaim := by
  refine ⟨res.commonCutHolds, ?_⟩
  unfold foldCutCoReceipt at hFold
  if hCut : left.outPort = right.inPort then
    simp only [hCut, ↓reduceDIte] at hFold
    if hBal : sumPortDeltas (left.signedPortDeltas ++ right.signedPortDeltas) = 0 then
      simp only [hBal, ↓reduceDIte, Option.some.injEq] at hFold
      subst hFold
      refine ⟨?_, rfl⟩
      rw [← sumPortDeltas_append]
      exact hBal
    else
      simp only [hBal, ↓reduceDIte] at hFold
      cases hFold
  else
    simp only [hCut, ↓reduceDIte] at hFold
    cases hFold

/-- Mismatched cut ports (`left.outPort ≠ right.inPort`) are unconditionally rejected. -/
theorem foldCutCoReceipt_mismatch_none {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (hMismatch : left.outPort ≠ right.inPort) :
    foldCutCoReceipt C γ left right = none := by
  unfold foldCutCoReceipt
  simp only [hMismatch, ↓reduceDIte]

/-! ## 9. Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `routeProofBackend`) -/

/-- Cryptographic assumption cone explicitly attached to every routed proof backend. -/
inductive AssumptionCone where
  | clearExact
  | hashRomQrom   (digestBits : Nat)
  | voleSymmetric (securityBits : Nat)
  | moduleSis     (rankKappa : Nat) (normBound : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Knowledge-extractor regime explicitly distinguishing straight-line QROM/VOLE from rewinding ROM/M-SIS. -/
inductive ExtractorRegime where
  | exactWitness
  | straightLineQrom
  | straightLineVole
  | rewindingRomMsis
  deriving DecidableEq, Repr, Inhabited

/-- Transparent hash-based BCS codeword PCS varieties. -/
inductive HashBcsVariety where
  | binPcsCwyz26
  | whirLiftWhir
  | tensorZoda
  deriving DecidableEq, Repr, Inhabited

/-- First-class lattice commitment & folding varieties (usable across VM traces, one-hot lookups,
Datalog/descriptors, collaborative MPC, and large tables):
- `akitaWhiteout`: `Akita` + `SetupDeferral` + `Whiteout` statistical hiding (flat ~46–79 KB up to $2^{34}$);
- `payPerSupportAjtai`: addition-only pay-per-support / one-hot Ajtai commitments for `Hotwire`/`Twist`;
- `coLatticeThresholdMpc`: linearly homomorphic $N$-party secret-shared collaborative MPC proving. -/
inductive LatticeVariety where
  | akitaWhiteout
  | payPerSupportAjtai
  | coLatticeThresholdMpc
  deriving DecidableEq, Repr, Inhabited

/-- Blinding discipline for lattice commitments: `.hid` workloads forbid `.unblindedRaw`. -/
inductive LatticeHidingMode where
  | unblindedRaw
  | whiteoutStatHiding
  | mpcSecretShared
  deriving DecidableEq, Repr, Inhabited

/-- First-class crypto-agile proof backend families:
1. `clearWitness`: `SlbcCheckC` direct verification for small `.pub` claims (`0` error);
2. `voleInTheHead`: linear-in-wires VOLE-in-the-head (`~4–14 KB` floor for `< 10^4`-wire `.hid` mini-books);
3. `hashCodewordBcs`: transparent `0 B`-setup straight-line QROM BCS (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`);
4. `latticeAjtaiFold`: rank-scaled `Module-SIS` (`κ ≥ 2`) linearly homomorphic lattice folding & commitments. -/
inductive PcsBackendFamily where
  | clearWitness
  | voleInTheHead
  | hashCodewordBcs  (variety : HashBcsVariety)
  | latticeAjtaiFold (variety : LatticeVariety) (hidingMode : LatticeHidingMode)
  deriving DecidableEq, Repr, Inhabited

/-- Full routed backend specification pairing family, cryptographic assumption cone, extractor regime,
and challenge-field RBR width (`challengeBits ≥ tierRbrBits`). -/
structure ProofBackendSpec where
  family        : PcsBackendFamily
  assumption    : AssumptionCone
  extractor     : ExtractorRegime
  challengeBits : Nat
  tierRbrBits   : Nat
  deriving DecidableEq, Repr, Inhabited

namespace ProofBackendSpec

/-- Semantic admission predicate enforcing:
- challenge-field width clears `tierRbrBits` (including wide 256/512-bit extensions on lattice folding);
- `.hid` secrets never use `.clearWitness` and never use `.unblindedRaw` lattice openings;
- `Module-SIS` assumptions enforce rank `κ ≥ 2` and positive norm bound;
- strict straight-line QROM callers (`requireStraightLineQrom = true`) exclude `.rewindingRomMsis`. -/
@[expose] def Admitted (sec : SecrecyLabel) (requireStraightLineQrom : Bool)
    (spec : ProofBackendSpec) : Prop :=
  spec.tierRbrBits ≤ spec.challengeBits ∧
  (sec = .hid → spec.family ≠ .clearWitness) ∧
  (sec = .hid → ∀ v, spec.family ≠ .latticeAjtaiFold v .unblindedRaw) ∧
  (∀ k b, spec.assumption = .moduleSis k b → 2 ≤ k ∧ 0 < b) ∧
  (requireStraightLineQrom = true → spec.extractor ≠ .rewindingRomMsis)

end ProofBackendSpec

/-- Workload-agnostic dispatch policy across all 4 crypto-agile proof backend families. -/
structure DispatchPolicy where
  secrecy                 : SecrecyLabel
  statementLog2Size       : Nat
  voleMaxLog2Size         : Nat
  clearMaxLog2Size        : Nat
  requireStraightLineQrom : Bool
  preferLatticeFold       : Bool
  preferredHashVariety    : HashBcsVariety
  preferredLatticeVariety : LatticeVariety
  tierRbrBits             : Nat
  hashChallengeBits       : Nat
  latticeChallengeBits    : Nat
  latticeRankKappa        : Nat
  latticeNormBound        : Nat
  hashDigestBits          : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Choose lattice hiding mode cleanly: `.coLatticeThresholdMpc` uses `.mpcSecretShared`,
any other `.hid` workload uses `.whiteoutStatHiding` (statistical hiding, 0 HNDL risk), and
`.pub` workloads may use `.unblindedRaw` when desired. -/
@[expose] def selectLatticeHiding (sec : SecrecyLabel) (v : LatticeVariety) : LatticeHidingMode :=
  match v with
  | .coLatticeThresholdMpc => .mpcSecretShared
  | .akitaWhiteout | .payPerSupportAjtai =>
      match sec with
      | .hid => .whiteoutStatHiding
      | .pub => .unblindedRaw

/-- Boolean predicate certifying whether `pol` satisfies all `Module-SIS` (`κ ≥ 2`) and
challenge-width preconditions for `.latticeAjtaiFold`. -/
@[expose] def DispatchPolicy.isLatticeEligible (pol : DispatchPolicy) : Bool :=
  !pol.requireStraightLineQrom &&
  pol.preferLatticeFold &&
  decide (2 ≤ pol.latticeRankKappa) &&
  decide (0 < pol.latticeNormBound) &&
  decide (pol.tierRbrBits ≤ pol.latticeChallengeBits)

/-- Deterministic crypto-agile 4-family proof dispatcher (`routeProofBackend`):
selects among `.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs`, and `.latticeAjtaiFold`
without artificially restricting lattice varieties to static weights. -/
@[expose] def routeProofBackend (pol : DispatchPolicy) : ProofBackendSpec :=
  if pol.isLatticeEligible then
    { family        := .latticeAjtaiFold pol.preferredLatticeVariety
                         (selectLatticeHiding pol.secrecy pol.preferredLatticeVariety)
      assumption    := .moduleSis pol.latticeRankKappa pol.latticeNormBound
      extractor     := .rewindingRomMsis
      challengeBits := pol.latticeChallengeBits
      tierRbrBits   := pol.tierRbrBits }
  else
    match pol.secrecy with
    | .hid =>
        if pol.statementLog2Size ≤ pol.voleMaxLog2Size then
          { family        := .voleInTheHead
            assumption    := .voleSymmetric pol.tierRbrBits
            extractor     := .straightLineVole
            challengeBits := pol.hashChallengeBits
            tierRbrBits   := pol.tierRbrBits }
        else
          { family        := .hashCodewordBcs pol.preferredHashVariety
            assumption    := .hashRomQrom pol.hashDigestBits
            extractor     := .straightLineQrom
            challengeBits := pol.hashChallengeBits
            tierRbrBits   := pol.tierRbrBits }
    | .pub =>
        if pol.statementLog2Size ≤ pol.clearMaxLog2Size then
          { family        := .clearWitness
            assumption    := .clearExact
            extractor     := .exactWitness
            challengeBits := pol.hashChallengeBits
            tierRbrBits   := pol.tierRbrBits }
        else
          { family        := .hashCodewordBcs pol.preferredHashVariety
            assumption    := .hashRomQrom pol.hashDigestBits
            extractor     := .straightLineQrom
            challengeBits := pol.hashChallengeBits
            tierRbrBits   := pol.tierRbrBits }

/-- **Privacy Routing Invariant (`routeProofBackend_hid_never_clear`):**
A `.hid` secret workload NEVER routes to `.clearWitness`. -/
theorem routeProofBackend_hid_never_clear (pol : DispatchPolicy)
    (hHid : pol.secrecy = .hid) :
    (routeProofBackend pol).family ≠ .clearWitness := by
  unfold routeProofBackend
  cases hElig : pol.isLatticeEligible with
  | true =>
      simp only [↓reduceIte]
      intro h; cases h
  | false =>
      rw [hHid]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size <;>
        simp only [hSmall, ↓reduceIte] <;> intro h <;> cases h

/-- **Lattice Statistical-Hiding Invariant (`routeProofBackend_hid_lattice_masked`):**
Whenever a `.hid` workload routes to `.latticeAjtaiFold`, its hiding mode is NEVER `.unblindedRaw`
(enforcing `.whiteoutStatHiding` or `.mpcSecretShared`). -/
theorem routeProofBackend_hid_lattice_masked (pol : DispatchPolicy)
    (hHid : pol.secrecy = .hid) (v : LatticeVariety) (h : LatticeHidingMode)
    (hFam : (routeProofBackend pol).family = .latticeAjtaiFold v h) :
    h ≠ .unblindedRaw := by
  unfold routeProofBackend at hFam
  cases hElig : pol.isLatticeEligible with
  | true =>
      rw [hElig] at hFam
      simp only [↓reduceIte] at hFam
      injection hFam with _ hh
      rw [← hh, hHid]
      cases pol.preferredLatticeVariety <;> decide
  | false =>
      rw [hElig, hHid] at hFam
      simp only [Bool.false_eq_true, ↓reduceIte] at hFam
      by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size <;>
        simp only [hSmall, ↓reduceIte] at hFam <;> cases hFam

/-- **Strict Straight-Line QROM Quarantine (`routeProofBackend_strictQrom_excludes_rewinding`):**
Whenever `requireStraightLineQrom = true`, dispatch NEVER selects `.rewindingRomMsis`. -/
theorem routeProofBackend_strictQrom_excludes_rewinding (pol : DispatchPolicy)
    (hStrict : pol.requireStraightLineQrom = true) :
    (routeProofBackend pol).extractor ≠ .rewindingRomMsis := by
  have hNotElig : pol.isLatticeEligible = false := by
    unfold DispatchPolicy.isLatticeEligible
    rw [hStrict]
    simp only [Bool.not_true, Bool.false_and]
  unfold routeProofBackend
  rw [hNotElig]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pol.secrecy with
  | hid =>
      by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size <;>
        simp only [hSmall, ↓reduceIte] <;> intro h <;> cases h
  | pub =>
      by_cases hSmall : pol.statementLog2Size ≤ pol.clearMaxLog2Size <;>
        simp only [hSmall, ↓reduceIte] <;> intro h <;> cases h

/-- **First-Class Workload-Agnostic Lattice Admission (`routeProofBackend_lattice_first_class`):**
Any caller admitting `Module-SIS` (`requireStraightLineQrom = false`, `preferLatticeFold = true`,
`κ ≥ 2`, positive norm bound, and wide extension field `challengeBits ≥ tierRbrBits`) routes
directly to `.latticeAjtaiFold pol.preferredLatticeVariety` across any workload size or kind. -/
theorem routeProofBackend_lattice_first_class (pol : DispatchPolicy)
    (hAllow : pol.requireStraightLineQrom = false)
    (hPref : pol.preferLatticeFold = true)
    (hRank : 2 ≤ pol.latticeRankKappa)
    (hNorm : 0 < pol.latticeNormBound)
    (hWidth : pol.tierRbrBits ≤ pol.latticeChallengeBits) :
    (routeProofBackend pol).family =
      .latticeAjtaiFold pol.preferredLatticeVariety
        (selectLatticeHiding pol.secrecy pol.preferredLatticeVariety) ∧
    (routeProofBackend pol).assumption =
      .moduleSis pol.latticeRankKappa pol.latticeNormBound := by
  have hElig : pol.isLatticeEligible = true := by
    unfold DispatchPolicy.isLatticeEligible
    rw [hAllow, hPref, decide_eq_true hRank, decide_eq_true hNorm, decide_eq_true hWidth]
    rfl
  unfold routeProofBackend
  rw [hElig]
  exact ⟨rfl, rfl⟩

/-- **Full Semantic Admission Theorem (`routeProofBackend_admitted`):**
Whenever `tierRbrBits ≤ hashChallengeBits`, `routeProofBackend pol` unconditionally satisfies
`ProofBackendSpec.Admitted pol.secrecy pol.requireStraightLineQrom`. -/
theorem routeProofBackend_admitted (pol : DispatchPolicy)
    (hHashWidth : pol.tierRbrBits ≤ pol.hashChallengeBits) :
    (routeProofBackend pol).Admitted pol.secrecy pol.requireStraightLineQrom := by
  refine ⟨?_, routeProofBackend_hid_never_clear pol, ?_, ?_,
    routeProofBackend_strictQrom_excludes_rewinding pol⟩
  · unfold routeProofBackend
    cases hElig : pol.isLatticeEligible with
    | true =>
        simp only [↓reduceIte]
        unfold DispatchPolicy.isLatticeEligible at hElig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hElig
        exact hElig.2
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases pol.secrecy with
        | hid =>
            by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size <;>
              simp only [hSmall, ↓reduceIte] <;> exact hHashWidth
        | pub =>
            by_cases hSmall : pol.statementLog2Size ≤ pol.clearMaxLog2Size <;>
              simp only [hSmall, ↓reduceIte] <;> exact hHashWidth
  · intro hHid v hEq
    exact routeProofBackend_hid_lattice_masked pol hHid v .unblindedRaw hEq rfl
  · intro k b hAssump
    unfold routeProofBackend at hAssump
    cases hElig : pol.isLatticeEligible with
    | true =>
        rw [hElig] at hAssump
        simp only [↓reduceIte] at hAssump
        injection hAssump with hk hb
        subst hk; subst hb
        unfold DispatchPolicy.isLatticeEligible at hElig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hElig
        exact ⟨hElig.1.1.2, hElig.1.2⟩
    | false =>
        rw [hElig] at hAssump
        simp only [Bool.false_eq_true, ↓reduceIte] at hAssump
        cases hSec : pol.secrecy with
        | hid =>
            rw [hSec] at hAssump
            by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size <;>
              simp only [hSmall, ↓reduceIte] at hAssump <;> cases hAssump
        | pub =>
            rw [hSec] at hAssump
            by_cases hSmall : pol.statementLog2Size ≤ pol.clearMaxLog2Size <;>
              simp only [hSmall, ↓reduceIte] at hAssump <;> cases hAssump

/-! ## 10. Closed Non-Schematic Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

@[expose] def unitFalsePres : PresObj where
  Stmt    := Unit
  Meaning := fun _ => False
  Wit     := fun _ => Empty

@[expose] def oneRoundBoolRecv : Recv Bool Unit Unit Unit where
  N   := 1
  run := fun _ _ => none

@[expose] def oneRoundBoolGhost : RbrGhost unitFalsePres trivialTargetPres oneRoundBoolRecv where
  Live        := fun _ _ => False
  badCard     := fun _ => 0
  doomed_init := fun _ _ h => h
  accept_live := fun _ _ _ _ hRun _ => by cases hRun
  flip_bound  := fun _ _ _ _ _ L _ hFlip => by
    cases L with
    | nil => exact Nat.le_refl 0
    | cons c _ => exact False.elim (hFlip c (.head _) id)
  pullWit     := fun _ _ _ hRun _ => by cases hRun

@[expose] def trivialCwyzStep :
    CwyzSubsetStep gf2RingModel (fun _ : Unit => false) (fun _ : Unit → Bool => True) 0 where
  GoodChal := fun _ _ _ => True
  step_mca := fun f g _ _ S' target _ hNd hLen _ =>
    ⟨S', hNd, fun _ h => h, by simpa [Nat.add_zero] using hLen,
     ⟨f, trivial, fun _ _ => rfl⟩, ⟨g, trivial, fun _ _ => rfl⟩⟩

/-- Closed inhabitedness witness for `ValidStateRestorationEntry`, `ValidStateRestorationLog`,
`AllGoodSubsetChals`, and `CloseOn`. -/
theorem foldCore_predicates_witnessed :
    ValidStateRestorationEntry oneRoundBoolGhost () { pref := [], msg := (), flipCoins := [] } ∧
    ValidStateRestorationLog oneRoundBoolGhost () [{ pref := [], msg := (), flipCoins := [] }] ∧
    AllGoodSubsetChals trivialCwyzStep (fun _ => false) [] [] ∧
    CloseOn (fun _ : Unit → Bool => True) [()] (fun _ => false) :=
  ⟨⟨Nat.zero_lt_one, id, trivial, fun _ h => nomatch h⟩,
   ⟨⟨Nat.zero_lt_one, id, trivial, fun _ h => nomatch h⟩, trivial⟩,
   trivial,
   ⟨fun _ => false, trivial, fun _ _ => rfl⟩⟩

end Aurora.Proof.FoldCore

end
