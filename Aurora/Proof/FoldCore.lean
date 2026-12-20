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
7. **`SealC` Blinded Product & QuickSilver 2-Equation Check (`sealC_blinded_product_iff`, `sealC_line_point_bad_challenge_unique`) & `OpeningShipped` (`UniformPlanLayout`, `uniformPlan_padNull_refuses_under5`, `maskUniformPlanSupport_char2_involutive`)**.
8. **`Hotwire` Multilinear Antipodal Mirror Theorem (`hotwire_mirror_unit_basis_exact`, `hotwire_char2_weight3_refuted`), Open RAM Cospan Cancellation (`mergeSparseRamSlots_preserves_strictSort`, `mergeSparseRamSlots_poly_cancel`), Ground-Zero `FoldAcc` & 3-Way `CommitHolder` (`foldAccStep`), & `<P | B | Q>` Cut-Folding (`foldCutCoReceipt_common_cut_sound`)**.
9. **Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `ProofBackendSpec`, `routeProofBackend`)**:
   First-class dispatch across `.clearWitness` (`SlbcCheckC`), `.voleInTheHead`, `.hashCodewordBcs`
   (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`), and `.latticeAjtaiFold` (`Akita`+`Whiteout`,
   pay-per-support/one-hot Ajtai, and threshold `co-Lattice` MPC) with `[LS18]` no-wraparound guard
   `2 * normBound < modulusQ` (`admitted_rejects_moduleSis_wraparound`), proving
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

/-! ## 7. `SealC` Blinded Product & QuickSilver Line-Point Check, & `OpeningShipped` (`UniformPlanLayout`) -/

/-- Ring subtraction `a - b := a + (-b)` over any `CommRingModel R`. -/
@[expose] def ringSub {R : Type} (C : CommRingModel R) (a b : R) : R :=
  C.ringSub a b

private theorem neg_add_eq {R : Type} (C : CommRingModel R) (x y : R) :
    C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  have h0 : C.add (C.add (C.neg x) (C.neg y)) (C.add x y) = C.zero := by
    rw [C.add_four_interchange (C.neg x) x (C.neg y) y, C.add_left_neg, C.add_left_neg, C.zero_add]
  have h1 := congrArg (fun z => C.add z (C.neg (C.add x y))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1.symm

private theorem neg_neg_eq {R : Type} (C : CommRingModel R) (x : R) :
    C.neg (C.neg x) = x := by
  calc
    C.neg (C.neg x) = C.add (C.neg (C.neg x)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.neg x)) (C.add (C.neg x) x) := by rw [C.add_left_neg]
    _ = C.add (C.add (C.neg (C.neg x)) (C.neg x)) x := (C.add_assoc _ _ _).symm
    _ = C.add C.zero x := by rw [C.add_left_neg]
    _ = x := C.zero_add x

private theorem ringSub_one_involutive {R : Type} (C : CommRingModel R) (x : R) :
    ringSub C C.one (ringSub C C.one x) = x := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [neg_add_eq, neg_neg_eq, ← C.add_assoc, C.add_right_neg, C.zero_add]

private theorem eq_of_ringSub_eq_zero {R : Type} (C : CommRingModel R) {x y : R}
    (h : ringSub C x y = C.zero) : x = y := by
  calc
    x = C.add x C.zero := (C.add_zero x).symm
    _ = C.add x (C.add (C.neg y) y) := by rw [C.add_left_neg]
    _ = C.add (ringSub C x y) y := (C.add_assoc x (C.neg y) y).symm
    _ = C.add C.zero y := by rw [h]
    _ = y := C.zero_add y

private theorem mul_neg_right_fc {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have hSum : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, C.add_right_neg, C.mul_zero]
  calc
    C.mul a (C.neg b) = C.add C.zero (C.mul a (C.neg b)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a b)) (C.mul a b)) (C.mul a (C.neg b)) := by
          rw [C.add_left_neg]
    _ = C.add (C.neg (C.mul a b)) (C.add (C.mul a b) (C.mul a (C.neg b))) :=
          C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a b)) C.zero := by rw [hSum]
    _ = C.neg (C.mul a b) := C.add_zero _

private theorem mul_neg_left_fc {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg_right_fc, C.mul_comm]

private theorem ringSub_add_cancel_right {R : Type} (C : CommRingModel R) (x y k : R) :
    ringSub C (C.add x k) (C.add y k) = ringSub C x y := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [neg_add_eq C y k, C.add_four_interchange x (C.neg y) k (C.neg k),
      C.add_right_neg k, C.add_zero]

private theorem mul_ringSub_right {R : Type} (C : CommRingModel R) (a b c : R) :
    C.mul (ringSub C a b) c = ringSub C (C.mul a c) (C.mul b c) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.right_distrib, mul_neg_left_fc]

private theorem mul_ringSub_left {R : Type} (C : CommRingModel R) (c a b : R) :
    C.mul c (ringSub C a b) = ringSub C (C.mul c a) (C.mul c b) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.left_distrib, mul_neg_right_fc]

/-- Correlated linear cross-mask $r_{ab} = a \cdot r_b + b \cdot r_a + r_a \cdot r_b - r_c$
for `SealC` blinded values $\hat{a} = a + r_a$, $\hat{b} = b + r_b$, $\hat{c} = c + r_c$. -/
@[expose] def sealCCrossMask {R : Type} (C : CommRingModel R) (a b ra rb rc : R) : R :=
  C.add (C.add (C.mul a rb) (C.mul b ra)) (C.add (C.mul ra rb) (C.neg rc))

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

/-- QuickSilver / `SealC` 2-equation line-point verification predicate:
there exists blinded wire evaluation `z` such that `e · a + α = z` and `z · b = e · w + t`. -/
@[expose] def sealCLinePointCheck {R : Type} (C : CommRingModel R)
    (a b w alpha t e : R) : Prop :=
  ∃ z : R, C.add (C.mul e a) alpha = z ∧ C.mul z b = C.add (C.mul e w) t

/-- **`SealC` QuickSilver 2-Equation Bad-Challenge Uniqueness (`sealC_line_point_bad_challenge_unique`):**
Over any integral domain (`∀ x y, x · y = 0 → x = 0 ∨ y = 0`), if `w ≠ a · b`, then any two
challenges `e₁, e₂` satisfying both QuickSilver line-point equations (`e · a + α = z` and
`z · b = e · w + t`) for fixed `(a, b, w, α, t)` must be equal (`e₁ = e₂`). -/
theorem sealC_line_point_bad_challenge_unique {R : Type} (C : CommRingModel R)
    (hDomain : ∀ x y : R, C.mul x y = C.zero → x = C.zero ∨ y = C.zero)
    (a b w alpha t e₁ e₂ : R)
    (hBad : w ≠ C.mul a b)
    (h₁ : sealCLinePointCheck C a b w alpha t e₁)
    (h₂ : sealCLinePointCheck C a b w alpha t e₂) :
    e₁ = e₂ := by
  rcases h₁ with ⟨z₁, hz₁, hEq₁⟩
  rcases h₂ with ⟨z₂, hz₂, hEq₂⟩
  have hLine₁ : C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b) = C.add (C.mul e₁ w) t := by
    calc
      C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b)
          = C.add (C.mul (C.mul e₁ a) b) (C.mul alpha b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e₁ a) alpha) b := (C.right_distrib _ _ _).symm
      _   = C.mul z₁ b := by rw [hz₁]
      _   = C.add (C.mul e₁ w) t := hEq₁
  have hLine₂ : C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b) = C.add (C.mul e₂ w) t := by
    calc
      C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b)
          = C.add (C.mul (C.mul e₂ a) b) (C.mul alpha b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e₂ a) alpha) b := (C.right_distrib _ _ _).symm
      _   = C.mul z₂ b := by rw [hz₂]
      _   = C.add (C.mul e₂ w) t := hEq₂
  have hDiff : C.mul (ringSub C e₁ e₂) (C.mul a b) = C.mul (ringSub C e₁ e₂) w := by
    calc
      C.mul (ringSub C e₁ e₂) (C.mul a b)
          = ringSub C (C.mul e₁ (C.mul a b)) (C.mul e₂ (C.mul a b)) :=
              mul_ringSub_right C e₁ e₂ (C.mul a b)
      _   = ringSub C
              (C.add (C.mul e₁ (C.mul a b)) (C.mul alpha b))
              (C.add (C.mul e₂ (C.mul a b)) (C.mul alpha b)) :=
              (ringSub_add_cancel_right C _ _ (C.mul alpha b)).symm
      _   = ringSub C (C.add (C.mul e₁ w) t) (C.add (C.mul e₂ w) t) := by rw [hLine₁, hLine₂]
      _   = ringSub C (C.mul e₁ w) (C.mul e₂ w) := ringSub_add_cancel_right C _ _ t
      _   = C.mul (ringSub C e₁ e₂) w := (mul_ringSub_right C e₁ e₂ w).symm
  have hProdZero : C.mul (ringSub C e₁ e₂) (ringSub C (C.mul a b) w) = C.zero := by
    rw [mul_ringSub_left, hDiff]
    exact C.add_right_neg _
  cases hDomain _ _ hProdZero with
  | inl hE => exact eq_of_ringSub_eq_zero C hE
  | inr hW => exact absurd (eq_of_ringSub_eq_zero C hW).symm hBad

/-- Cardinality corollary: over any integral domain, if `w ≠ a · b`, any duplicate-free list `L`
of challenges satisfying `sealCLinePointCheck` has length at most `1`. -/
theorem sealC_line_point_bad_challenge_card_le_one {R : Type} [DecidableEq R]
    (C : CommRingModel R)
    (hDomain : ∀ x y : R, C.mul x y = C.zero → x = C.zero ∨ y = C.zero)
    (a b w alpha t : R) (hBad : w ≠ C.mul a b)
    (L : List R) (hNd : ListNodup L)
    (hAll : ∀ e ∈ L, sealCLinePointCheck C a b w alpha t e) :
    L.length ≤ 1 := by
  cases L with
  | nil => exact Nat.zero_le 1
  | cons e₁ rest =>
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons e₂ tail =>
      have hEq : e₁ = e₂ :=
        sealC_line_point_bad_challenge_unique C hDomain a b w alpha t e₁ e₂ hBad
          (hAll e₁ (.head _)) (hAll e₂ (.tail _ (.head _)))
      exact False.elim (hNd.1 (hEq ▸ .head _))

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

/-- Single-codeword `OpeningShipped` (`UniformPlan`) layout partitioning rows into the
unmasked `Off` data region `[0, dataRows)` and the masked `Supp` uniform+pad region
`[dataRows, dataRows + uniformRows + 2^padBits)` (`uniformRows := 16` by default), with
pad-nullity guard `5 + queries ≤ 2 ^ padBits`. -/
structure UniformPlanLayout where
  dataRows    : Nat
  uniformRows : Nat := 16
  padBits     : Nat
  queries     : Nat
  deriving DecidableEq, Repr, Inhabited

namespace UniformPlanLayout

/-- Total rows inside the single unified codeword (`Off` + `Supp`). -/
@[expose] def totalRows (p : UniformPlanLayout) : Nat :=
  p.dataRows + p.uniformRows + 2 ^ p.padBits

/-- Membership in the `Off` (data) region of the single codeword. -/
@[expose] def inOff (p : UniformPlanLayout) (i : Nat) : Bool :=
  decide (i < p.dataRows)

/-- Membership in the `Supp` (uniform + pad) region of the single codeword. -/
@[expose] def inSupp (p : UniformPlanLayout) (i : Nat) : Bool :=
  decide (p.dataRows ≤ i ∧ i < p.totalRows)

/-- Pad-nullity safety guard: requires at least 5 free pad dimensions (`5 + queries ≤ 2 ^ padBits`). -/
@[expose] def padNullityOk (p : UniformPlanLayout) : Bool :=
  decide (5 + p.queries ≤ 2 ^ p.padBits)

end UniformPlanLayout

/-- `Off` and `Supp` regions are strictly disjoint inside the single unified codeword. -/
theorem uniformPlan_off_supp_disjoint (p : UniformPlanLayout) (i : Nat) :
    ¬ (p.inOff i = true ∧ p.inSupp i = true) := by
  intro ⟨hOff, hSupp⟩
  unfold UniformPlanLayout.inOff at hOff
  unfold UniformPlanLayout.inSupp at hSupp
  have h1 : i < p.dataRows := of_decide_eq_true hOff
  have h2 : p.dataRows ≤ i ∧ i < p.totalRows := of_decide_eq_true hSupp
  omega

/-- **Pad-Nullity Refusal Under 5 Free Dimensions (`uniformPlan_padNull_refuses_under5`):**
Whenever `2 ^ p.padBits - p.queries < 5`, `p.padNullityOk` unconditionally returns `false`. -/
theorem uniformPlan_padNull_refuses_under5 (p : UniformPlanLayout)
    (hUnder : 2 ^ p.padBits - p.queries < 5) :
    p.padNullityOk = false := by
  unfold UniformPlanLayout.padNullityOk
  exact decide_eq_false (by omega)

/-- Single-codeword support-restricted pad masking: shifts indices inside `Supp` (`uniform + pad`)
by `pad` while leaving the `Off` (data) region untouched. -/
@[expose] def maskUniformPlanSupport {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad cw : Nat → R) : Nat → R :=
  fun i => if p.inSupp i then C.add (cw i) (pad i) else cw i

/-- Inverse support-restricted pad unmasking on `UniformPlanLayout`. -/
@[expose] def unmaskUniformPlanSupport {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad cw : Nat → R) : Nat → R :=
  fun i => if p.inSupp i then C.add (cw i) (C.neg (pad i)) else cw i

/-- `MaskedOpening` instance for single-codeword `UniformPlanLayout` support masking. -/
@[expose] def uniformPlanMaskedOpening {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) : MaskedOpening (Nat → R) (Nat → R) where
  maskShift   := maskUniformPlanSupport C p
  unmaskShift := unmaskUniformPlanSupport C p
  left_inv := fun pad cw => by
    funext i
    unfold maskUniformPlanSupport unmaskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    · simp only [hS, ↓reduceIte, C.add_assoc, C.add_right_neg, C.add_zero]
  right_inv := fun pad cw => by
    funext i
    unfold maskUniformPlanSupport unmaskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, C.add_assoc, C.add_left_neg, C.add_zero]

/-- In characteristic-2 rings, `maskUniformPlanSupport C p pad` is a strict involution on the
uniform/pad support while preserving every `Off` coordinate identically. -/
theorem maskUniformPlanSupport_char2_involutive {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ x : R, C.add x x = C.zero) (p : UniformPlanLayout) (pad cw : Nat → R) :
    maskUniformPlanSupport C p pad (maskUniformPlanSupport C p pad cw) = cw ∧
    (∀ i, p.inOff i = true → maskUniformPlanSupport C p pad cw i = cw i) := by
  refine ⟨?_, ?_⟩
  · funext i
    unfold maskUniformPlanSupport
    cases hS : p.inSupp i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, C.add_assoc, hChar2 (pad i), C.add_zero]
  · intro i hOff
    have hNotSupp : p.inSupp i = false := by
      cases hS : p.inSupp i with
      | false => rfl
      | true => exact False.elim (uniformPlan_off_supp_disjoint p i ⟨hOff, hS⟩)
    simp [maskUniformPlanSupport, hNotSupp]

/-- Support-restricted `UniformPlanLayout` masking is an exact fiber bijection on `Nat → R`. -/
theorem maskUniformPlanSupport_fiber_bijective {R : Type} (C : CommRingModel R)
    (p : UniformPlanLayout) (pad : Nat → R) :
    (∀ cw₁ cw₂ : Nat → R,
      maskUniformPlanSupport C p pad cw₁ = maskUniformPlanSupport C p pad cw₂ → cw₁ = cw₂) ∧
    (∀ y : Nat → R, ∃ cw : Nat → R, maskUniformPlanSupport C p pad cw = y) :=
  maskedOpening_fiber_bijective (uniformPlanMaskedOpening C p) pad

/-! ## 8. `Hotwire` Multilinear Antipodal Mirror Theorem, Open RAM Cospans, Ground-Zero `FoldAcc`, & `<P | B | Q>` Cut-Folding -/

/-- Antipodal reflection `r ↦ (1 - r_0, ..., 1 - r_{k-1})` over any `CommRingModel R`. -/
@[expose] def antipodalPt {R : Type} (C : CommRingModel R) (r : List R) : List R :=
  r.map (fun x => ringSub C C.one x)

/-- `Hotwire` mirror equation right-hand side `∏_{j=0}^{k-1} r_j · (1 - r_j)`. -/
@[expose] def hotwireMirrorRhs {R : Type} (C : CommRingModel R) (r : List R) : R :=
  r.foldl (fun acc x => C.mul acc (C.mul x (ringSub C C.one x))) C.one

/-- Unit basis hypercube table `e_idx : Nat → R` (`1` at `idx`, `0` elsewhere). -/
@[expose] def unitTable {R : Type} (C : CommRingModel R) (idx : Nat) : Nat → R :=
  fun i => if i == idx then C.one else C.zero

/-- Multilinear equality weight `eq(bits, r) = ∏_j ((1 - r_j) if bit_j = false else r_j)`. -/
@[expose] def eqWeight {R : Type} (C : CommRingModel R) : List Bool → List R → R
  | [], _ => C.one
  | _, [] => C.one
  | b :: bs, x :: xs =>
      C.mul (if b then x else ringSub C C.one x) (eqWeight C bs xs)

/-- Exact multilinear extension of a `2^k`-entry LSB-first hypercube table `f : Nat → R` at `r`. -/
@[expose] def mleTable {R : Type} (C : CommRingModel R) : Nat → (Nat → R) → List R → R
  | 0, f, _ => f 0
  | _ + 1, f, [] => f 0
  | k + 1, f, x :: xs =>
      let lo := mleTable C k (fun i => f (2 * i)) xs
      let hi := mleTable C k (fun i => f (2 * i + 1)) xs
      C.add (C.mul (ringSub C C.one x) lo) (C.mul x hi)

private theorem mleTable_zero {R : Type} (C : CommRingModel R) :
    (k : Nat) → (r : List R) → r.length = k → mleTable C k (fun _ => C.zero) r = C.zero
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | k + 1, x :: xs, h => by
      have ih := mleTable_zero C k xs (Nat.succ.inj h)
      simp only [mleTable, ih, C.mul_zero, C.add_zero]

private theorem mleTable_ext {R : Type} (C : CommRingModel R) :
    (k : Nat) → (f g : Nat → R) → (∀ i, i < 2 ^ k → f i = g i) →
    (r : List R) → r.length = k → mleTable C k f r = mleTable C k g r
  | 0, f, g, hfg, _, _ => hfg 0 (by decide)
  | _ + 1, _, _, _, [], h => by cases h
  | k + 1, f, g, hfg, x :: xs, h => by
      have hLen : xs.length = k := Nat.succ.inj h
      have hLo := mleTable_ext C k (fun i => f (2 * i)) (fun i => g (2 * i))
        (fun i hi => hfg (2 * i) (by rw [Nat.pow_succ]; omega)) xs hLen
      have hHi := mleTable_ext C k (fun i => f (2 * i + 1)) (fun i => g (2 * i + 1))
        (fun i hi => hfg (2 * i + 1) (by rw [Nat.pow_succ]; omega)) xs hLen
      simp only [mleTable, hLo, hHi]

private theorem foldl_mul_init {R : Type} (C : CommRingModel R) (g : R → R) :
    (xs : List R) → (init : R) →
    xs.foldl (fun acc y => C.mul acc (g y)) init =
      C.mul init (xs.foldl (fun acc y => C.mul acc (g y)) C.one)
  | [], init => (C.mul_one init).symm
  | y :: ys, init => by
      dsimp only [List.foldl]
      rw [foldl_mul_init C g ys (C.mul init (g y)),
          foldl_mul_init C g ys (C.mul C.one (g y)),
          C.one_mul, C.mul_assoc]

private theorem hotwireMirrorRhs_cons {R : Type} (C : CommRingModel R) (x : R) (xs : List R) :
    hotwireMirrorRhs C (x :: xs) =
      C.mul (C.mul x (ringSub C C.one x)) (hotwireMirrorRhs C xs) := by
  unfold hotwireMirrorRhs
  dsimp only [List.foldl]
  rw [C.one_mul, foldl_mul_init C (fun y => C.mul y (ringSub C C.one y)) xs]

/-- **Multilinear Antipodal Mirror Theorem (`hotwire_mirror_unit_basis_exact`):**
Over **any** commutative ring `CommRingModel R` (regardless of characteristic), every unit basis
vector `unitTable C idx` (`idx < 2 ^ k`) satisfies the exact `Hotwire` antipodal mirror identity
`MLE(e_idx, r) · MLE(e_idx, 1 - r) = ∏_{j=0}^{k-1} r_j · (1 - r_j)` for all `r` of length `k`. -/
theorem hotwire_mirror_unit_basis_exact {R : Type} (C : CommRingModel R) :
    (k : Nat) → (idx : Nat) → idx < 2 ^ k → (r : List R) → r.length = k →
    C.mul (mleTable C k (unitTable C idx) r)
          (mleTable C k (unitTable C idx) (antipodalPt C r)) =
      hotwireMirrorRhs C r
  | 0, idx, hIdx, r, hLen => by
      have h0 : idx = 0 := by
        simp only [Nat.pow_zero] at hIdx
        omega
      subst h0
      cases r with
      | cons _ _ => cases hLen
      | nil =>
        simp only [mleTable, unitTable, beq_self_eq_true, ↓reduceIte,
          hotwireMirrorRhs, List.foldl_nil, C.mul_one]
  | k + 1, idx, hIdx, [], hLen => by cases hLen
  | k + 1, idx, hIdx, x :: xs, hLen => by
      have hXsLen : xs.length = k := Nat.succ.inj hLen
      have hAntiLen : (antipodalPt C xs).length = k := by
        rw [antipodalPt, List.length_map, hXsLen]
      have hQlt : idx / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hIdx
        omega
      have ih := hotwire_mirror_unit_basis_exact C k (idx / 2) hQlt xs hXsLen
      rw [hotwireMirrorRhs_cons]
      by_cases hEven : idx % 2 = 0
      · have hLoEq : ∀ i, i < 2 ^ k → unitTable C idx (2 * i) = unitTable C (idx / 2) i := by
          intro i _
          unfold unitTable
          have hIff : (2 * i = idx) ↔ (i = idx / 2) := by omega
          by_cases h : i = idx / 2
          · have h2 : 2 * i = idx := hIff.mpr h
            rw [beq_iff_eq.mpr h2, beq_iff_eq.mpr h]
          · have h2 : 2 * i ≠ idx := fun e => h (hIff.mp e)
            rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h]
        have hHiZero : ∀ i, i < 2 ^ k → unitTable C idx (2 * i + 1) = C.zero := by
          intro i _
          unfold unitTable
          have hNe : 2 * i + 1 ≠ idx := by omega
          rw [beq_eq_false_iff_ne.mpr hNe]
          rfl
        have hMleR :
            mleTable C (k + 1) (unitTable C idx) (x :: xs) =
              C.mul (ringSub C C.one x) (mleTable C k (unitTable C (idx / 2)) xs) := by
          dsimp only [mleTable]
          rw [mleTable_ext C k _ _ hLoEq xs hXsLen,
              mleTable_ext C k _ _ hHiZero xs hXsLen,
              mleTable_zero C k xs hXsLen, C.mul_zero, C.add_zero]
        have hMleA :
            mleTable C (k + 1) (unitTable C idx) (antipodalPt C (x :: xs)) =
              C.mul x (mleTable C k (unitTable C (idx / 2)) (antipodalPt C xs)) := by
          change mleTable C (k + 1) (unitTable C idx) (ringSub C C.one x :: antipodalPt C xs) = _
          dsimp only [mleTable]
          rw [ringSub_one_involutive C x,
              mleTable_ext C k _ _ hLoEq (antipodalPt C xs) hAntiLen,
              mleTable_ext C k _ _ hHiZero (antipodalPt C xs) hAntiLen,
              mleTable_zero C k (antipodalPt C xs) hAntiLen, C.mul_zero, C.add_zero]
        rw [hMleR, hMleA, C.mul_four_interchange, C.mul_comm (ringSub C C.one x) x, ih]
      · have hLoZero : ∀ i, i < 2 ^ k → unitTable C idx (2 * i) = C.zero := by
          intro i _
          unfold unitTable
          have hNe : 2 * i ≠ idx := by omega
          rw [beq_eq_false_iff_ne.mpr hNe]
          rfl
        have hHiEq : ∀ i, i < 2 ^ k → unitTable C idx (2 * i + 1) = unitTable C (idx / 2) i := by
          intro i _
          unfold unitTable
          have hIff : (2 * i + 1 = idx) ↔ (i = idx / 2) := by omega
          by_cases h : i = idx / 2
          · have h2 : 2 * i + 1 = idx := hIff.mpr h
            rw [beq_iff_eq.mpr h2, beq_iff_eq.mpr h]
          · have h2 : 2 * i + 1 ≠ idx := fun e => h (hIff.mp e)
            rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h]
        have hMleR :
            mleTable C (k + 1) (unitTable C idx) (x :: xs) =
              C.mul x (mleTable C k (unitTable C (idx / 2)) xs) := by
          dsimp only [mleTable]
          rw [mleTable_ext C k _ _ hLoZero xs hXsLen,
              mleTable_ext C k _ _ hHiEq xs hXsLen,
              mleTable_zero C k xs hXsLen, C.mul_zero, C.zero_add]
        have hMleA :
            mleTable C (k + 1) (unitTable C idx) (antipodalPt C (x :: xs)) =
              C.mul (ringSub C C.one x) (mleTable C k (unitTable C (idx / 2)) (antipodalPt C xs)) := by
          change mleTable C (k + 1) (unitTable C idx) (ringSub C C.one x :: antipodalPt C xs) = _
          dsimp only [mleTable]
          rw [ringSub_one_involutive C x,
              mleTable_ext C k _ _ hLoZero (antipodalPt C xs) hAntiLen,
              mleTable_ext C k _ _ hHiEq (antipodalPt C xs) hAntiLen,
              mleTable_zero C k (antipodalPt C xs) hAntiLen, C.mul_zero, C.zero_add]
        rw [hMleR, hMleA, C.mul_four_interchange, ih]

/-- Weight-3 Boolean table `[1, 1, 1, 0]` over `GF2_64` on `k = 2`. -/
@[expose] def weight3TableGF2_64 : Nat → GF2_64 :=
  fun i => if i < 3 then GF2_64.one else GF2_64.zero

/-- **Characteristic-2 Weight-3 Refutation (`hotwire_char2_weight3_refuted`):**
On `k = 2` over `GF2_64`, the non-one-hot weight-3 table `[1, 1, 1, 0]` passes a naive sum-equals-1
check (`1 + 1 + 1 + 0 = 1` in characteristic 2!), yet is **refuted** by the `Hotwire` antipodal
mirror equation at the explicit challenge point `r = [X, X^2]` (`[⟨2#64⟩, ⟨4#64⟩]`). -/
theorem hotwire_char2_weight3_refuted :
    let r : List GF2_64 := [⟨2#64⟩, ⟨4#64⟩]
    GF2_64.add (GF2_64.add (GF2_64.add (weight3TableGF2_64 0) (weight3TableGF2_64 1))
                           (weight3TableGF2_64 2)) (weight3TableGF2_64 3) = GF2_64.one ∧
    GF2_64.mul (mleTable GF2_64.ringModel 2 weight3TableGF2_64 r)
               (mleTable GF2_64.ringModel 2 weight3TableGF2_64
                 (antipodalPt GF2_64.ringModel r)) ≠
      hotwireMirrorRhs GF2_64.ringModel r := by
  refine ⟨rfl, fun hEq => ?_⟩
  have hv := congrArg GF2_64.val hEq
  revert hv
  decide

/-! ### Hotwire §5.1. Aligned blocks, least significant chunk first. -/

section Hotwire
variable {R S : Type} (C : CommRingModel R)

/-- Sum over the half-open interval [0,n). -/
@[expose] def hotwireSum (f : Nat → R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (hotwireSum f n) (f n)

private theorem hwSum_split (f : Nat → R) (n : Nat) :
    hotwireSum C f (n * 2) =
      C.add (hotwireSum C (fun j => f (2*j)) n) (hotwireSum C (fun j => f (2*j+1)) n) := by
  induction n with
  | zero => simp only [hotwireSum, C.add_zero]
  | succ n ih =>
    rw [Nat.succ_mul, hotwireSum, hotwireSum, ih, Nat.mul_comm n 2]
    simp only [hotwireSum]
    rw [C.add_assoc (C.add _ _), C.add_four_interchange]

private theorem hwSum_scale (x : R) (f : Nat → R) (n : Nat) :
    hotwireSum C (fun j => C.mul x (f j)) n = C.mul x (hotwireSum C f n) := by
  induction n with
  | zero => exact (C.mul_zero x).symm
  | succ n ih => rw [hotwireSum, ih, hotwireSum, C.left_distrib]

/-- LSB-first equality kernel, extended by zero outside the Boolean cube. -/
@[expose] def hotwireEq : List R → Nat → R
  | [], j => if j = 0 then C.one else C.zero
  | x :: xs, j => C.mul (if j % 2 = 0 then C.ringSub C.one x else x) (hotwireEq xs (j / 2))

private theorem hwEq_even (x : R) (xs : List R) (j : Nat) :
    hotwireEq C (x :: xs) (2*j) = C.mul (C.ringSub C.one x) (hotwireEq C xs j) := by
  rw [hotwireEq, ite_eq_left (by omega), show 2*j / 2 = j by omega]

private theorem hwEq_odd (x : R) (xs : List R) (j : Nat) :
    hotwireEq C (x :: xs) (2*j+1) = C.mul x (hotwireEq C xs j) := by
  rw [hotwireEq, ite_eq_right (by omega), show (2*j+1) / 2 = j by omega]

theorem hotwireEq_outside (r : List R) (j : Nat) (hj : 2^r.length ≤ j) :
    hotwireEq C r j = C.zero := by
  induction r generalizing j with
  | nil => simp only [List.length_nil, Nat.pow_zero] at hj; exact ite_eq_right (by omega)
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at hj
    rw [hotwireEq, ih (j / 2) (by omega), C.mul_zero]

/-- The same MLE used in the antipodal mirror proof, expanded on the Boolean basis. -/
theorem hotwire_mle_expansion (r : List R) (e : Nat → R) :
    hotwireSum C (fun j => C.mul (e j) (hotwireEq C r j)) (2^r.length) =
      mleTable C r.length e r := by
  induction r generalizing e with
  | nil => simp [hotwireSum, hotwireEq, mleTable, C.mul_one, C.zero_add]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, hwSum_split, mleTable]
    have swap (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
      rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
    simp only [hwEq_even, hwEq_odd]
    simp only [swap _ (C.ringSub C.one x), swap _ x]
    rw [hwSum_scale, hwSum_scale, ih (fun i => e (2*i)), ih (fun i => e (2*i+1))]
    rfl

/-- Equation (7). Zero extension implements the window indicator even for a gated-off offset. -/
@[expose] def hotwireChi (r : List R) (e : Nat → R) (offset : Nat) : R :=
  hotwireSum C (fun v => C.mul (e v) (hotwireEq C r (v + offset))) (2^r.length)

theorem hotwireChi_zero (r : List R) (e : Nat → R) :
    hotwireChi C r e 0 = mleTable C r.length e r := hotwire_mle_expansion C r e

private theorem hwSum_unit (f : Nat → R) (n i : Nat) :
    hotwireSum C (fun v => C.mul (unitTable C i v) (f v)) n =
      if i < n then f i else C.zero := by
  induction n with
  | zero => simp [hotwireSum]
  | succ n ih =>
    rw [hotwireSum, ih]
    by_cases h : n = i
    · subst n; simp [unitTable, C.one_mul, C.zero_add]
    · simp [unitTable, h, C.zero_mul, C.add_zero, show i < n + 1 ↔ i < n by omega]

theorem hotwireChi_unit (r : List R) (i : Fin (2^r.length)) (offset : Nat) :
    hotwireChi C r (unitTable C i.val) offset = hotwireEq C r (i.val + offset) := by
  unfold hotwireChi
  rw [hwSum_unit C (fun v => hotwireEq C r (v + offset)), ite_eq_left i.isLt]

/-- A chunk consists of its challenge point and its committed table. -/
@[expose] def hotwireHighProduct : List (List R × (Nat → R)) → R
  | [] => C.one
  | (r,e) :: rest => C.mul (mleTable C r.length e r) (hotwireHighProduct rest)

@[expose] def hotwireAlignedWindowEq (r : List R) (e : Nat → R)
    (high : List (List R × (Nat → R))) (offset : Nat) : R :=
  C.mul (hotwireChi C r e offset) (hotwireHighProduct C high)

structure HotwireChunk (R : Type) where
  point : List R
  digit : Fin (2^point.length)

@[expose] def hotwirePack : List (HotwireChunk R) → Nat
  | [] => 0
  | a :: rest => a.digit.val + 2^a.point.length * hotwirePack rest

private theorem hwEq_append (r t : List R) (i j : Nat) (hi : i < 2^r.length) :
    hotwireEq C (r ++ t) (i + 2^r.length * j) =
      C.mul (hotwireEq C r i) (hotwireEq C t j) := by
  induction r generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hi
    simp [show i = 0 by omega, hotwireEq, C.one_mul]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at hi ⊢
    rw [List.cons_append, hotwireEq, hotwireEq,
        Nat.mul_right_comm (2^xs.length) 2 j,
        show (i + 2^xs.length * j * 2) % 2 = i % 2 by omega,
        show (i + 2^xs.length * j * 2) / 2 = i / 2 + 2^xs.length * j by omega,
        ih (i/2) (by omega), C.mul_assoc]

private theorem hwHigh_unit (high : List (HotwireChunk R)) :
    hotwireHighProduct C (high.map fun a => (a.point, unitTable C a.digit.val)) =
      hotwireEq C (high.flatMap HotwireChunk.point) (hotwirePack high) := by
  induction high with
  | nil => simp [hotwireHighProduct, hotwireEq, hotwirePack]
  | cons a high ih =>
    simp only [List.map_cons, List.flatMap_cons, hotwireHighProduct, hotwirePack]
    rw [← hotwireChi_zero, hotwireChi_unit, Nat.add_zero, ih, hwEq_append C _ _ _ _ a.digit.isLt]

/-- A valid offset increments the packed address. Overflow contributes zero, with no carry
into the next committed chunk. -/
theorem hotwireAlignedWindowEq_sound (r : List R) (i : Fin (2^r.length))
    (high : List (HotwireChunk R)) (offset : Nat) :
    hotwireAlignedWindowEq C r (unitTable C i.val)
      (high.map fun a => (a.point, unitTable C a.digit.val)) offset =
    if i.val + offset < 2^r.length then
      hotwireEq C (r ++ high.flatMap HotwireChunk.point) (hotwirePack (⟨r,i⟩ :: high) + offset)
    else C.zero := by
  rw [hotwireAlignedWindowEq, hotwireChi_unit, hwHigh_unit]
  split
  next h => rw [hotwirePack, Nat.add_right_comm, hwEq_append C _ _ _ _ h]
  next h => rw [hotwireEq_outside C _ _ (Nat.le_of_not_gt h), C.zero_mul]

theorem hotwireAlignedWindowEq_batch (r : List R) (e : Nat → R)
    (high : List (List R × (Nat → R))) (offsets : List Nat) (ξ : Nat → R) :
    offsets.foldr (fun l s => C.add (C.mul (ξ l) (hotwireAlignedWindowEq C r e high l)) s) C.zero =
    C.mul (offsets.foldr (fun l s => C.add (C.mul (ξ l) (hotwireChi C r e l)) s) C.zero)
      (hotwireHighProduct C high) := by
  induction offsets with
  | nil => exact (C.zero_mul _).symm
  | cons l ls ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, hotwireAlignedWindowEq, C.right_distrib, C.mul_assoc]

/-! ### Equation (8). Suffix products for equality and increment, in one traversal. -/

/-- The first accumulator multiplies equality factors for the high bits. The second
sums over the lowest zero bit, propagating a carry when the current bit is one. -/
@[expose] def eqPlusProducts : List R → List R → R × R
  | [], [] => (C.one, C.zero)
  | z :: zs, x :: xs =>
    let p := eqPlusProducts zs xs
    let nz := C.ringSub C.one z
    let nx := C.ringSub C.one x
    (C.mul (C.add (C.mul nx nz) (C.mul x z)) p.1,
     C.add (C.mul (C.mul nx z) p.1) (C.mul (C.mul x nz) p.2))
  | _, _ => (C.zero, C.zero)

@[expose] def eqPlusFast (ζ r : List R) : R := (eqPlusProducts C ζ r).2

private theorem hwSum_pair (x y : R) (f g : Nat → R) (n : Nat) :
    hotwireSum C (fun j => C.mul (C.mul x (f j)) (C.mul y (g j))) n =
    C.mul (C.mul x y) (hotwireSum C (fun j => C.mul (f j) (g j)) n) := by
  rw [← hwSum_scale]
  exact congrArg (fun k => hotwireSum C k n)
    (funext fun j => C.mul_four_interchange x (f j) y (g j))

private theorem hwProducts_exact (ζ r : List R) (h : ζ.length = r.length) :
    eqPlusProducts C ζ r =
      (hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ j)) (2^r.length),
       hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ (j+1))) (2^r.length)) := by
  induction r generalizing ζ with
  | nil =>
    have : ζ = [] := List.eq_nil_of_length_eq_zero h
    subst ζ
    simp [eqPlusProducts, hotwireSum, hotwireEq, C.mul_one, C.mul_zero, C.zero_add]
  | cons x xs ih =>
    cases ζ with
    | nil => cases h
    | cons z zs =>
      rw [eqPlusProducts, ih zs (Nat.succ.inj h), List.length_cons, Nat.pow_succ,
        hwSum_split, hwSum_split]
      have carry (j : Nat) : hotwireEq C (z :: zs) (2*j+1+1) =
          C.mul (C.ringSub C.one z) (hotwireEq C zs (j+1)) := by
        rw [show 2*j+1+1 = 2*(j+1) by omega, hwEq_even]
      simp only [carry, hwEq_even, hwEq_odd, hwSum_pair, C.right_distrib]

theorem hotwire_eqPlus_running_product_exact (ζ r : List R) (h : ζ.length = r.length) :
    eqPlusFast C ζ r =
      hotwireSum C (fun j => C.mul (hotwireEq C r j) (hotwireEq C ζ (j+1))) (2^r.length - 1) := by
  rw [eqPlusFast, hwProducts_exact C ζ r h]
  dsimp only
  have last : 2^r.length - 1 + 1 = 2^r.length := Nat.sub_add_cancel (Nat.two_pow_pos _)
  conv => lhs; arg 3; rw [← last]
  rw [hotwireSum, last, hotwireEq_outside C ζ _ (by rw [h]; exact Nat.le_refl _),
    C.mul_zero, C.add_zero]

/-! ### Hotwire §§5.2–5.3. The list concatenates just the active rows of all tables. -/

structure HotwireActiveRow (S : Type) where
  cyc : Nat
  sPre : S
  sPost : S

/-- A gated read of all columns of one entry. The target contains only real entries. -/
structure HotwireAccess (V : Type) where
  target : List V
  base : Nat
  offset : Nat
  gate : Bool
  value : V

@[expose] def lookupLinkHolds {V : Type} (reads : List (HotwireAccess V)) : Prop :=
  ∀ a ∈ reads, a.gate = true → a.target[a.base + a.offset]? = some a.value

theorem lookupLinkHolds_witness :
    lookupLinkHolds [⟨[7,8], 0, 1, true, 8⟩, ⟨[], 2, 3, false, 4⟩] := by
  simp [lookupLinkHolds]

@[expose] def cycleRows (rows : List (HotwireActiveRow S)) (j : Nat) :=
  rows.filter (fun a => a.cyc == j)

@[expose] def actualRowCount (rows : List (HotwireActiveRow S)) (j : Nat) : Nat :=
  (cycleRows rows j).length

@[expose] def cycleSum (rows : List (HotwireActiveRow S)) (j : Nat)
    (f : HotwireActiveRow S → R) : R :=
  (cycleRows rows j).foldr (fun a acc => C.add (f a) acc) C.zero

/-- One coordinate of Definition 5.3. The predecessor of zero never wraps around. -/
@[expose] def stateLinkErr (rows : List (HotwireActiveRow S)) (T j : Nat)
    (encode : S → R) (sInit sFin : S) : R :=
  C.ringSub
    (C.add (cycleSum C rows j (fun a => encode a.sPre)) (if j = T then encode sFin else C.zero))
    (if j = 0 then encode sInit else cycleSum C rows (j-1) (fun a => encode a.sPost))

/-- Both coordinates of the error vanish throughout the padded index space. -/
@[expose] def stateLinkHolds (encodeS : S → R) (rows : List (HotwireActiveRow S))
    (T W : Nat) (sInit sFin : S) : Prop :=
  rows.length = T ∧ T < 2^W ∧ (∀ a ∈ rows, a.cyc < 2^W) ∧
  ∀ j < 2^W,
    stateLinkErr C rows T j (fun _ => C.one) sInit sFin = C.zero ∧
    stateLinkErr C rows T j encodeS sInit sFin = C.zero

/-- Ring counts give coverage. No inference from a residue to an integer count is needed. -/
theorem hotwire_ring_count_one {encodeS : S → R} {rows : List (HotwireActiveRow S)}
    {T W : Nat} {sInit sFin : S} (h : stateLinkHolds C encodeS rows T W sInit sFin)
    (j : Nat) (hj : j < T) :
    cycleSum C rows j (fun _ => C.one) = C.one := by
  have recCount (i : Nat) (hi : i < T) :
      cycleSum C rows i (fun _ => C.one) =
        if i = 0 then C.one else cycleSum C rows (i-1) (fun _ => C.one) := by
    have he := (h.2.2.2 i (Nat.lt_trans hi h.2.1)).1
    unfold stateLinkErr at he
    rw [ite_eq_right (Nat.ne_of_lt hi), C.add_zero] at he
    exact eq_of_ringSub_eq_zero C he
  induction j with
  | zero => exact recCount 0 hj
  | succ j ih => rw [recCount _ hj, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]; exact ih (by omega)

/-- Constructive pigeonhole argument. Remove one occurrence per required cycle.
Equal lengths force the residual multiset to be empty. -/
private theorem hwPerm (required actual : List Nat) (nd : required.Nodup)
    (sub : required ⊆ actual) (len : actual.length = required.length) :
    actual.Perm required := by
  induction required generalizing actual with
  | nil =>
    have : actual = [] := List.eq_nil_of_length_eq_zero len
    subst actual; exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hit, rest⟩ := List.cons_subset.mp sub
    refine (List.perm_cons_erase hit).trans (.cons x (ih (actual.erase x) tail ?_ ?_))
    · intro i hi
      have ne : i ≠ x := fun e => fresh (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (rest hi)
    · rw [List.length_erase_of_mem hit, len, List.length_cons, Nat.add_sub_cancel]

/-- Proposition 5.4. The cycle permutation counts occurrences even when entire rows
are duplicated. The trace equation includes both boundaries, including T = 0. -/
theorem hotwire_stateLink_cycle_bijection_sound (nontrivial : C.one ≠ C.zero)
    {encodeS : S → R} (inj : ∀ x y, encodeS x = encodeS y → x = y)
    {rows : List (HotwireActiveRow S)} {T W : Nat} {sInit sFin : S}
    (h : stateLinkHolds C encodeS rows T W sInit sFin) :
    (rows.map HotwireActiveRow.cyc).Perm (List.range T) ∧
    (∀ j, actualRowCount rows j = if j < T then 1 else 0) ∧
    ∃ step : Nat → HotwireActiveRow S,
      (∀ j < T, cycleRows rows j = [step j] ∧ step j ∈ rows ∧ (step j).cyc = j) ∧
      (∀ j ≤ T, (if j < T then (step j).sPre else sFin) =
        (if j = 0 then sInit else (step (j-1)).sPost)) := by
  have coverage : List.range T ⊆ rows.map HotwireActiveRow.cyc := by
    intro j hj
    have one := hotwire_ring_count_one C h j (List.mem_range.mp hj)
    cases hs : cycleRows rows j with
    | nil =>
      unfold cycleSum at one
      rw [hs, List.foldr_nil] at one
      exact False.elim (nontrivial one.symm)
    | cons a as =>
      have mem : a ∈ cycleRows rows j := by rw [hs]; exact .head _
      obtain ⟨ha, he⟩ := List.mem_filter.mp mem
      exact List.mem_map.mpr ⟨a, ha, beq_iff_eq.mp he⟩
  have perm := hwPerm _ _ List.nodup_range coverage (by rw [List.length_map, h.1, List.length_range])
  have count (j : Nat) : actualRowCount rows j = if j < T then 1 else 0 := by
    have he := List.perm_iff_count.mp perm j
    rw [List.nodup_range.count, List.count_eq_length_filter, List.filter_map, List.length_map] at he
    simpa only [actualRowCount, cycleRows, Function.comp_def, List.mem_range] using he
  let step (j : Nat) := (cycleRows rows j).headD ⟨j, sInit, sFin⟩
  have uniqueRow (j : Nat) (hj : j < T) : cycleRows rows j = [step j] := by
    have hc := count j
    rw [ite_eq_left hj] at hc
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hc
    unfold step
    rw [ha]; rfl
  refine ⟨perm, count, step, ?_, ?_⟩
  · intro j hj
    have mem : step j ∈ cycleRows rows j := by rw [uniqueRow j hj]; exact .head _
    obtain ⟨hm, he⟩ := List.mem_filter.mp mem
    exact ⟨uniqueRow j hj, hm, beq_iff_eq.mp he⟩
  · intro j hj
    have he := (h.2.2.2 j (Nat.lt_of_le_of_lt hj h.2.1)).2
    unfold stateLinkErr at he
    have before :
        C.add (cycleSum C rows j (fun a => encodeS a.sPre)) (if j = T then encodeS sFin else C.zero) =
        encodeS (if j < T then (step j).sPre else sFin) := by
      by_cases lt : j < T
      · simp only [cycleSum, uniqueRow j lt, List.foldr_cons, List.foldr_nil, C.add_zero,
          ite_eq_left lt, ite_eq_right (Nat.ne_of_lt lt)]
      · have empty : cycleRows rows j = [] :=
          List.eq_nil_of_length_eq_zero ((count j).trans (ite_eq_right lt))
        simp only [cycleSum, empty, List.foldr_nil, ite_eq_left (show j = T by omega),
          C.zero_add, ite_eq_right lt]
    have after :
        (if j = 0 then encodeS sInit else cycleSum C rows (j-1) (fun a => encodeS a.sPost)) =
        encodeS (if j = 0 then sInit else (step (j-1)).sPost) := by
      by_cases hz : j = 0
      · rw [ite_eq_left hz, ite_eq_left hz]
      · rw [ite_eq_right hz, ite_eq_right hz, cycleSum, uniqueRow _ (by omega),
          List.foldr_cons, List.foldr_nil, C.add_zero]
    rw [before, after] at he
    exact inj _ _ (eq_of_ringSub_eq_zero C he)

/-- Two active rows in reverse order, including a nonconstant state coordinate in characteristic two. -/
theorem stateLinkHolds_witness :
    stateLinkHolds gf2RingModel id [⟨1,true,false⟩, ⟨0,false,true⟩] 2 2 false false := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · simp
  · intro j hj
    have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem stateLinkHolds_empty_witness :
    stateLinkHolds gf2RingModel id [] 0 0 true true := by
  refine ⟨rfl, by decide, by simp, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j; exact ⟨rfl,rfl⟩

end Hotwire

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

/-- Strict ascending address-order check on sparse RAM boundary slots. -/
@[expose] def StrictlySortedRamSlots : List RamSlotVal → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.addr < b.addr) && StrictlySortedRamSlots (b :: rest)

@[expose] def ramNetDelta : List RamSlotVal → Int
  | [] => 0
  | s :: rest => ((s.postVal : Int) - (s.preVal : Int)) + ramNetDelta rest

/-- Multiplicative grand-product over pre-state `(addr, preVal)` slot fingerprints. -/
@[expose] def ramPreProd {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    List RamSlotVal → R
  | [] => C.one
  | s :: rest => C.mul (fp s.addr s.preVal) (ramPreProd C fp rest)

/-- Multiplicative grand-product over post-state `(addr, postVal)` slot fingerprints. -/
@[expose] def ramPostProd {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    List RamSlotVal → R
  | [] => C.one
  | s :: rest => C.mul (fp s.addr s.postVal) (ramPostProd C fp rest)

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

private theorem strictlySorted_cons_iff (a : RamSlotVal) :
    (xs : List RamSlotVal) →
    (StrictlySortedRamSlots (a :: xs) = true ↔
      (∀ s ∈ xs, a.addr < s.addr) ∧ StrictlySortedRamSlots xs = true)
  | [] => by simp [StrictlySortedRamSlots]
  | b :: rest => by
      change (decide (a.addr < b.addr) && StrictlySortedRamSlots (b :: rest)) = true ↔ _
      rw [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hab, hTail⟩
        have hRest := (strictlySorted_cons_iff b rest).mp hTail
        refine ⟨?_, hTail⟩
        intro s hs
        cases hs with
        | head => exact hab
        | tail _ hIn => exact Nat.lt_trans hab (hRest.1 s hIn)
      · intro ⟨hAll, hTail⟩
        exact ⟨hAll b (.head _), hTail⟩

private theorem mergeConsSlot_addr_mem (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihMem : ∀ s₂ res, mergeXs s₂ = some res →
      ∀ s ∈ res, (∃ a ∈ xs, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr)) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ∀ s ∈ res, (∃ a ∈ x :: xs, s.addr = a.addr) ∨ (∃ b ∈ ys, s.addr = b.addr)
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      intro s hs
      exact Or.inl ⟨s, hs, rfl⟩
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
            intro s hs
            cases hs with
            | head => exact Or.inl ⟨x, .head _, rfl⟩
            | tail _ hIn =>
                cases ihMem (y :: ys') tl hRec s hIn with
                | inl hA => rcases hA with ⟨a, ha, hEqA⟩; exact Or.inl ⟨a, .tail _ ha, hEqA⟩
                | inr hB => exact Or.inr hB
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
              intro s hs
              cases hs with
              | head => exact Or.inr ⟨y, .head _, rfl⟩
              | tail _ hIn =>
                  cases mergeConsSlot_addr_mem x xs mergeXs ihMem ys' tl hRec s hIn with
                  | inl hA => exact Or.inl hA
                  | inr hB => rcases hB with ⟨b, hb, hEqB⟩; exact Or.inr ⟨b, .tail _ hb, hEqB⟩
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
                intro s hs
                cases hs with
                | head => exact Or.inl ⟨x, .head _, rfl⟩
                | tail _ hIn =>
                    cases ihMem ys' tl hRec s hIn with
                    | inl hA => rcases hA with ⟨a, ha, hEqA⟩; exact Or.inl ⟨a, .tail _ ha, hEqA⟩
                    | inr hB => rcases hB with ⟨b, hb, hEqB⟩; exact Or.inr ⟨b, .tail _ hb, hEqB⟩
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

private theorem mergeSparseRamSlots_addr_mem :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    ∀ s ∈ merged, (∃ a ∈ s₁, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr)
  | [], ys, merged, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      intro s hs
      exact Or.inr ⟨s, hs, rfl⟩
  | x :: xs, s₂, merged, h =>
      mergeConsSlot_addr_mem x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_addr_mem xs) s₂ merged h

private theorem mergeConsSlot_strictSort (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihMem : ∀ s₂ res, mergeXs s₂ = some res →
      ∀ s ∈ res, (∃ a ∈ xs, s.addr = a.addr) ∨ (∃ b ∈ s₂, s.addr = b.addr))
    (ihSort : ∀ s₂ res, StrictlySortedRamSlots xs = true → StrictlySortedRamSlots s₂ = true →
      mergeXs s₂ = some res → StrictlySortedRamSlots res = true) :
    (ys res : List RamSlotVal) →
    StrictlySortedRamSlots (x :: xs) = true →
    StrictlySortedRamSlots ys = true →
    mergeConsSlot x xs mergeXs ys = some res →
    StrictlySortedRamSlots res = true
  | [], res, hSx, _, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      exact hSx
  | y :: ys', res, hSx, hSy, hStep => by
      have ⟨hGtXs, hSortXs⟩ := (strictlySorted_cons_iff x xs).mp hSx
      have ⟨hGtYs, hSortYs⟩ := (strictlySorted_cons_iff y ys').mp hSy
      dsimp only [mergeConsSlot] at hStep
      if hxy : x.addr < y.addr then
        simp only [hxy, ↓reduceIte] at hStep
        cases hRec : mergeXs (y :: ys') with
        | none => rw [hRec] at hStep; cases hStep
        | some tl =>
            rw [hRec] at hStep
            injection hStep with hEq
            subst hEq
            rw [strictlySorted_cons_iff]
            refine ⟨?_, ihSort (y :: ys') tl hSortXs hSy hRec⟩
            intro s hs
            cases ihMem (y :: ys') tl hRec s hs with
            | inl hA =>
                rcases hA with ⟨a, ha, hEqA⟩
                rw [hEqA]; exact hGtXs a ha
            | inr hB =>
                rcases hB with ⟨b, hb, hEqB⟩
                rw [hEqB]
                cases hb with
                | head => exact hxy
                | tail _ hIn => exact Nat.lt_trans hxy (hGtYs b hIn)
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
              rw [strictlySorted_cons_iff]
              refine ⟨?_, mergeConsSlot_strictSort x xs mergeXs ihMem ihSort ys' tl hSx hSortYs hRec⟩
              intro s hs
              cases mergeConsSlot_addr_mem x xs mergeXs ihMem ys' tl hRec s hs with
              | inl hA =>
                  rcases hA with ⟨a, ha, hEqA⟩
                  rw [hEqA]
                  cases ha with
                  | head => exact hyx
                  | tail _ hIn => exact Nat.lt_trans hyx (hGtXs a hIn)
              | inr hB =>
                  rcases hB with ⟨b, hb, hEqB⟩
                  rw [hEqB]; exact hGtYs b hb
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
                have hAddrEq : x.addr = y.addr := by omega
                rw [strictlySorted_cons_iff]
                refine ⟨?_, ihSort ys' tl hSortXs hSortYs hRec⟩
                intro s hs
                cases ihMem ys' tl hRec s hs with
                | inl hA =>
                    rcases hA with ⟨a, ha, hEqA⟩
                    rw [hEqA]; exact hGtXs a ha
                | inr hB =>
                    rcases hB with ⟨b, hb, hEqB⟩
                    rw [hEqB, hAddrEq]; exact hGtYs b hb
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Strict Address-Order Preservation (`mergeSparseRamSlots_preserves_strictSort`):**
Merging two strictly sorted sparse RAM boundaries yields a strictly sorted merged boundary. -/
theorem mergeSparseRamSlots_preserves_strictSort :
    (s₁ s₂ merged : List RamSlotVal) →
    StrictlySortedRamSlots s₁ = true →
    StrictlySortedRamSlots s₂ = true →
    mergeSparseRamSlots s₁ s₂ = some merged →
    StrictlySortedRamSlots merged = true
  | [], ys, merged, _, hSy, h => by
      dsimp only [mergeSparseRamSlots] at h
      injection h with hEq
      subst hEq
      exact hSy
  | x :: xs, s₂, merged, hSx, hSy, h =>
      mergeConsSlot_strictSort x xs (mergeSparseRamSlots xs)
        (mergeSparseRamSlots_addr_mem xs)
        (mergeSparseRamSlots_preserves_strictSort xs) s₂ merged hSx hSy h

private theorem mergeConsSlot_poly_cancel {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R)
    (x : RamSlotVal) (xs : List RamSlotVal)
    (mergeXs : List RamSlotVal → Option (List RamSlotVal))
    (ihPoly : ∀ s₂ res, mergeXs s₂ = some res →
      ∃ mid : R,
        C.mul (ramPreProd C fp xs) (ramPreProd C fp s₂) = C.mul (ramPreProd C fp res) mid ∧
        C.mul (ramPostProd C fp xs) (ramPostProd C fp s₂) = C.mul (ramPostProd C fp res) mid) :
    (ys res : List RamSlotVal) →
    mergeConsSlot x xs mergeXs ys = some res →
    ∃ mid : R,
      C.mul (ramPreProd C fp (x :: xs)) (ramPreProd C fp ys) = C.mul (ramPreProd C fp res) mid ∧
      C.mul (ramPostProd C fp (x :: xs)) (ramPostProd C fp ys) = C.mul (ramPostProd C fp res) mid
  | [], res, h0 => by
      dsimp only [mergeConsSlot] at h0
      injection h0 with hEq
      subst hEq
      refine ⟨C.one, ?_, ?_⟩
      · simp [ramPreProd, C.mul_one]
      · simp [ramPostProd, C.mul_one]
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
            obtain ⟨mid, hPre, hPost⟩ := ihPoly (y :: ys') tl hRec
            refine ⟨mid, ?_, ?_⟩
            · change C.mul (C.mul (fp x.addr x.preVal) (ramPreProd C fp xs))
                (ramPreProd C fp (y :: ys')) =
                C.mul (C.mul (fp x.addr x.preVal) (ramPreProd C fp tl)) mid
              rw [C.mul_assoc, hPre, C.mul_assoc]
            · change C.mul (C.mul (fp x.addr x.postVal) (ramPostProd C fp xs))
                (ramPostProd C fp (y :: ys')) =
                C.mul (C.mul (fp x.addr x.postVal) (ramPostProd C fp tl)) mid
              rw [C.mul_assoc, hPost, C.mul_assoc]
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
              obtain ⟨mid, hPre, hPost⟩ :=
                mergeConsSlot_poly_cancel C fp x xs mergeXs ihPoly ys' tl hRec
              refine ⟨mid, ?_, ?_⟩
              · change C.mul (ramPreProd C fp (x :: xs))
                  (C.mul (fp y.addr y.preVal) (ramPreProd C fp ys')) =
                  C.mul (C.mul (fp y.addr y.preVal) (ramPreProd C fp tl)) mid
                rw [← C.mul_assoc (ramPreProd C fp (x :: xs)) (fp y.addr y.preVal) _,
                    C.mul_comm (ramPreProd C fp (x :: xs)) (fp y.addr y.preVal),
                    C.mul_assoc (fp y.addr y.preVal) _ (ramPreProd C fp ys'), hPre, C.mul_assoc]
              · change C.mul (ramPostProd C fp (x :: xs))
                  (C.mul (fp y.addr y.postVal) (ramPostProd C fp ys')) =
                  C.mul (C.mul (fp y.addr y.postVal) (ramPostProd C fp tl)) mid
                rw [← C.mul_assoc (ramPostProd C fp (x :: xs)) (fp y.addr y.postVal) _,
                    C.mul_comm (ramPostProd C fp (x :: xs)) (fp y.addr y.postVal),
                    C.mul_assoc (fp y.addr y.postVal) _ (ramPostProd C fp ys'), hPost, C.mul_assoc]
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
                have hAddrEq : x.addr = y.addr := by omega
                obtain ⟨mid, hPre, hPost⟩ := ihPoly ys' tl hRec
                refine ⟨C.mul (fp x.addr x.postVal) mid, ?_, ?_⟩
                · dsimp only [ramPreProd]
                  rw [C.mul_four_interchange, hPre, hAddrEq, hMatch,
                      C.mul_four_interchange (fp y.addr x.preVal) (ramPreProd C fp tl)
                        (fp y.addr y.preVal) mid]
                · dsimp only [ramPostProd]
                  rw [C.mul_four_interchange, hPost, hAddrEq,
                      C.mul_comm (fp y.addr x.postVal) (fp y.addr y.postVal),
                      C.mul_four_interchange (fp y.addr y.postVal) (ramPostProd C fp tl)
                        (fp y.addr x.postVal) mid]
          else
            simp only [hMatch, ↓reduceIte] at hStep
            cases hStep

/-- **Polynomial Grand-Product Boundary Cancellation (`mergeSparseRamSlots_poly_cancel`):**
Over **any** `CommRingModel R` and slot fingerprint `fp : Nat → Nat → R`, merging two sparse RAM
boundaries cancels every matched intermediate `(addr, mid)` factor `midProd` simultaneously from
`(∏ pre_L) · (∏ pre_R)` and `(∏ post_L) · (∏ post_R)`, establishing the division-free cross-product
identity `(∏ post_L · ∏ post_R) · (∏ pre_merged) = (∏ pre_L · ∏ pre_R) · (∏ post_merged)`. -/
theorem mergeSparseRamSlots_poly_cancel {R : Type} (C : CommRingModel R) (fp : Nat → Nat → R) :
    (s₁ s₂ merged : List RamSlotVal) →
    mergeSparseRamSlots s₁ s₂ = some merged →
    (∃ mid : R,
      C.mul (ramPreProd C fp s₁) (ramPreProd C fp s₂) = C.mul (ramPreProd C fp merged) mid ∧
      C.mul (ramPostProd C fp s₁) (ramPostProd C fp s₂) = C.mul (ramPostProd C fp merged) mid) ∧
    C.mul (C.mul (ramPostProd C fp s₁) (ramPostProd C fp s₂)) (ramPreProd C fp merged) =
      C.mul (C.mul (ramPreProd C fp s₁) (ramPreProd C fp s₂)) (ramPostProd C fp merged) := by
  intro s₁ s₂ merged hMerge
  have hAux : ∀ a b m, mergeSparseRamSlots a b = some m →
      ∃ mid : R,
        C.mul (ramPreProd C fp a) (ramPreProd C fp b) = C.mul (ramPreProd C fp m) mid ∧
        C.mul (ramPostProd C fp a) (ramPostProd C fp b) = C.mul (ramPostProd C fp m) mid := by
    intro a
    induction a with
    | nil =>
        intro b m hm
        dsimp only [mergeSparseRamSlots] at hm
        injection hm with hEq
        subst hEq
        exact ⟨C.one, by simp [ramPreProd, C.one_mul, C.mul_one],
                       by simp [ramPostProd, C.one_mul, C.mul_one]⟩
    | cons x xs ih =>
        intro b m hm
        exact mergeConsSlot_poly_cancel C fp x xs (mergeSparseRamSlots xs) ih b m hm
  have hEx := hAux s₁ s₂ merged hMerge
  refine ⟨hEx, ?_⟩
  rcases hEx with ⟨mid, hPre, hPost⟩
  rw [hPre, hPost, C.mul_assoc, C.mul_comm mid (ramPreProd C fp merged), ← C.mul_assoc,
      C.mul_comm (ramPostProd C fp merged) (ramPreProd C fp merged),
      C.mul_assoc (ramPreProd C fp merged) (ramPostProd C fp merged) mid,
      C.mul_comm (ramPostProd C fp merged) mid, ← C.mul_assoc]

/-- Ground-zero open folding accumulator carrying `[CWYZ26]` staggered phases, deferred `SealC` /
Frigo–Shelat Hilbert-90 linear bank word claims + optional 1-square claim `(r, r^2)`, strictly
sorted sparse RAM boundary, RBR numerator, live Fiat-Shamir digest, and Veiled query budget. -/
structure FoldAcc (R : Type) where
  cwyzPhases         : List (R × R)
  phaseCount         : Nat
  deferredWordClaims : List (Nat × R)
  hilbertSquareClaim : Option (R × R)
  ramBoundary        : List RamSlotVal
  rbrNum             : Nat
  transcriptDigest   : List UInt64
  veiledQueriesUsed  : Nat
  padBits            : Nat
  deriving DecidableEq, Repr

/-- Per-step incremental folding payload fed into `foldAccStep`. -/
structure FoldStepPayload (R : Type) where
  cwyzChallenge   : R × R
  ramDelta        : List RamSlotVal
  rbrStepNum      : Nat
  stepDigestWords : List UInt64
  blindedClaims   : List (Nat × R)
  hilbertSquare   : Option (R × R)
  daStage0Root    : List UInt64
  newQueries      : Nat
  deriving DecidableEq, Repr

/-- Fold two optional Hilbert-90 1-square claims `(rAcc, rAcc^2)` and `(rStep, rStep^2)` at
batching challenge `δ` into `(rAcc + δ·rStep, sqAcc + δ^2·sqStep)` without overwriting prior steps. -/
@[expose] def combineHilbertSquare {R : Type} (C : CommRingModel R) (δ : R) :
    Option (R × R) → Option (R × R) → Option (R × R)
  | none, stepSq => stepSq
  | some accSq, none => some accSq
  | some (rAcc, sqAcc), some (rStep, sqStep) =>
      some (C.add rAcc (C.mul δ rStep),
            C.add sqAcc (C.mul (C.mul δ δ) sqStep))

theorem combineHilbertSquare_none {R : Type} (C : CommRingModel R) (δ : R)
    (claim : Option (R × R)) : combineHilbertSquare C δ claim none = claim := by
  cases claim <;> rfl

/-- **3-Way `CommitHolder` Ground-Zero Folding Step (`foldAccStep`):**
Enforces strict ascending RAM address sorting on both `acc.ramBoundary` and `step.ramDelta`,
prepends `step.cwyzChallenge :: acc.cwyzPhases` in $O(1)$ time, folds Hilbert-90 1-square claims
via `combineHilbertSquare` (never overwriting prior steps), and dispatches on `CommitHolder`:
- `.localProver`: transparent `DagPcd` merge (`0` added `deferredWordClaims` mask slots!) +
  `mergeSparseRamSlots`;
- `.blindedTwoParty`: appends `SealC` + folds Frigo–Shelat Hilbert-90 claims while enforcing
  `5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits`;
- `.offlineDA`: binds a 6-word (`384`-bit `[CDHZ25]`) `TensorZoda` pre-butterfly Stage-0 root
  into `transcriptDigest` and enforces `acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits`
  (failing closed to `none` when unsorted, exhausted, or wrong Stage-0 root length). -/
@[expose] def foldAccStep {R : Type} (C : CommRingModel R) (holder : CommitHolder)
    (acc : FoldAcc R) (step : FoldStepPayload R) : Option (FoldAcc R) :=
  if StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta then
    match mergeSparseRamSlots acc.ramBoundary step.ramDelta with
    | none => none
    | some mergedRam =>
        let foldedHilbert :=
          combineHilbertSquare C step.cwyzChallenge.1 acc.hilbertSquareClaim step.hilbertSquare
        match holder with
        | .localProver =>
            some
              { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                phaseCount         := acc.phaseCount + 1
                deferredWordClaims := acc.deferredWordClaims
                hilbertSquareClaim := foldedHilbert
                ramBoundary        := mergedRam
                rbrNum             := acc.rbrNum + step.rbrStepNum
                transcriptDigest   := acc.transcriptDigest ++ step.stepDigestWords
                veiledQueriesUsed  := acc.veiledQueriesUsed
                padBits            := acc.padBits }
        | .blindedTwoParty =>
            let nextQ := acc.veiledQueriesUsed + step.newQueries
            if 5 + nextQ ≤ 2 ^ acc.padBits then
              some
                { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                  phaseCount         := acc.phaseCount + 1
                  deferredWordClaims := acc.deferredWordClaims ++ step.blindedClaims
                  hilbertSquareClaim := foldedHilbert
                  ramBoundary        := mergedRam
                  rbrNum             := acc.rbrNum + step.rbrStepNum
                  transcriptDigest   := acc.transcriptDigest ++ step.stepDigestWords
                  veiledQueriesUsed  := nextQ
                  padBits            := acc.padBits }
            else
              none
        | .offlineDA =>
            let nextQ := acc.veiledQueriesUsed + step.newQueries
            if nextQ + 5 ≤ 2 ^ acc.padBits ∧ step.daStage0Root.length == 6 then
              some
                { cwyzPhases         := step.cwyzChallenge :: acc.cwyzPhases
                  phaseCount         := acc.phaseCount + 1
                  deferredWordClaims := acc.deferredWordClaims ++ step.blindedClaims
                  hilbertSquareClaim := foldedHilbert
                  ramBoundary        := mergedRam
                  rbrNum             := acc.rbrNum + step.rbrStepNum
                  transcriptDigest   := acc.transcriptDigest ++ (0xda00 :: step.daStage0Root) ++
                                          step.stepDigestWords
                  veiledQueriesUsed  := nextQ
                  padBits            := acc.padBits }
            else
              none
  else
    none

/-- **Hilbert-90 1-Square Claim Preservation under Folding (`foldAccStep_hilbert90_square_preserved`):**
In any characteristic-2 `CommRingModel R`, if both `acc.hilbertSquareClaim` and `step.hilbertSquare`
satisfy `sq = r^2`, then every accepted `foldAccStep` preserves `sq' = r'^2` without overwriting
prior steps' square claims. -/
theorem foldAccStep_hilbert90_square_preserved {R : Type} (C : CommRingModel R)
    (hChar2 : ∀ z : R, C.add z z = C.zero)
    (holder : CommitHolder) (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hAccSq : ∀ r sq, acc.hilbertSquareClaim = some (r, sq) → sq = C.mul r r)
    (hStepSq : ∀ r sq, step.hilbertSquare = some (r, sq) → sq = C.mul r r)
    (hStep : foldAccStep C holder acc step = some acc') :
    ∀ r' sq', acc'.hilbertSquareClaim = some (r', sq') → sq' = C.mul r' r' := by
  have hCombSq : ∀ r' sq',
      combineHilbertSquare C step.cwyzChallenge.1 acc.hilbertSquareClaim step.hilbertSquare =
        some (r', sq') → sq' = C.mul r' r' := by
    intro r' sq' hEq
    cases hA : acc.hilbertSquareClaim with
    | none =>
        rw [hA] at hEq
        exact hStepSq r' sq' hEq
    | some pA =>
        rcases pA with ⟨rAcc, sqAcc⟩
        cases hS : step.hilbertSquare with
        | none =>
            rw [hA, hS] at hEq
            injection hEq with hPair
            injection hPair with hr hsq
            subst hr; subst hsq
            exact hAccSq rAcc sqAcc hA
        | some pS =>
            rcases pS with ⟨rStep, sqStep⟩
            rw [hA, hS] at hEq
            unfold combineHilbertSquare at hEq
            injection hEq with hPair
            injection hPair with hr hsq
            subst hr; subst hsq
            have ha := hAccSq rAcc sqAcc hA
            have hs := hStepSq rStep sqStep hS
            rw [ha, hs, char2_frobenius_add C hChar2 rAcc (C.mul step.cwyzChallenge.1 rStep),
                C.mul_four_interchange step.cwyzChallenge.1 rStep step.cwyzChallenge.1 rStep]
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          cases holder with
          | localProver =>
              injection hStep with hEq
              subst hEq
              exact hCombSq
          | blindedTwoParty =>
              dsimp only at hStep
              if hG : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
                simp only [hG, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                exact hCombSq
              else
                simp only [hG, ↓reduceIte] at hStep
                cases hStep
          | offlineDA =>
              dsimp only at hStep
              if hG : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
                  step.daStage0Root.length == 6 then
                simp only [hG, and_self, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                exact hCombSq
              else
                simp only [hG, ↓reduceIte] at hStep
                cases hStep

/-- **Strict Ascending RAM Sort Preservation (`foldAccStep_preserves_strictSort`):**
Every accepted `foldAccStep` unconditionally guarantees `StrictlySortedRamSlots acc'.ramBoundary = true`. -/
theorem foldAccStep_preserves_strictSort {R : Type} (C : CommRingModel R)
    (holder : CommitHolder) (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C holder acc step = some acc') :
    StrictlySortedRamSlots acc'.ramBoundary = true := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      rw [Bool.and_eq_true] at hSort
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          have hSorted := mergeSparseRamSlots_preserves_strictSort _ _ _ hSort.1 hSort.2 hRam
          cases holder with
          | localProver =>
              injection hStep with hEq; subst hEq; exact hSorted
          | blindedTwoParty =>
              dsimp only at hStep
              if hG : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
                simp only [hG, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hSorted
              else
                simp only [hG, ↓reduceIte] at hStep; cases hStep
          | offlineDA =>
              dsimp only at hStep
              if hG : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
                  step.daStage0Root.length == 6 then
                simp only [hG, and_self, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hSorted
              else
                simp only [hG, ↓reduceIte] at hStep; cases hStep

/-- `foldAccStep` unconditionally rejects unsorted RAM boundaries or deltas. -/
theorem foldAccStep_rejects_unsorted_ram {R : Type} (C : CommRingModel R)
    (holder : CommitHolder) (acc : FoldAcc R) (step : FoldStepPayload R)
    (hUnsorted : (StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta) = false) :
    foldAccStep C holder acc step = none := by
  unfold foldAccStep
  rw [hUnsorted]
  rfl

/-- Transparent `.localProver` folding incurs `0` added mask claims and preserves RAM conservation. -/
theorem foldAccStep_localProver_zero_mask_overhead {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .localProver acc step = some acc') :
    acc'.deferredWordClaims = acc.deferredWordClaims ∧
    acc'.phaseCount = acc.phaseCount + 1 ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          injection hStep with hEq
          subst hEq
          exact ⟨rfl, rfl, mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩

/-- `.blindedTwoParty` folding appends `SealC`/Hilbert-90 claims and enforces `5 + q ≤ 2^padBits`. -/
theorem foldAccStep_blindedTwoParty_sound {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .blindedTwoParty acc step = some acc') :
    5 + acc'.veiledQueriesUsed ≤ 2 ^ acc.padBits ∧
    acc'.deferredWordClaims = acc.deferredWordClaims ++ step.blindedClaims ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          dsimp only at hStep
          if hGuard : 5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits then
            simp only [hGuard, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            exact ⟨hGuard, rfl, mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩
          else
            simp only [hGuard, ↓reduceIte] at hStep
            cases hStep

/-- `.offlineDA` folding enforces the `VeiledStage1Overlay` query budget, exact 6-word (`384`-bit)
Stage-0 root, and RAM conservation. -/
theorem foldAccStep_offlineDA_sound {R : Type} (C : CommRingModel R)
    (acc acc' : FoldAcc R) (step : FoldStepPayload R)
    (hStep : foldAccStep C .offlineDA acc step = some acc') :
    acc'.veiledQueriesUsed + 5 ≤ 2 ^ acc.padBits ∧
    step.daStage0Root.length = 6 ∧
    ramNetDelta acc'.ramBoundary = ramNetDelta acc.ramBoundary + ramNetDelta step.ramDelta := by
  unfold foldAccStep at hStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rw [hSort] at hStep; cases hStep
  | true =>
      rw [hSort] at hStep
      simp only [↓reduceIte] at hStep
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rw [hRam] at hStep; cases hStep
      | some mergedRam =>
          rw [hRam] at hStep
          dsimp only at hStep
          if hGuard : acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
              step.daStage0Root.length == 6 then
            simp only [hGuard, and_self, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            exact ⟨hGuard.1, beq_iff_eq.mp hGuard.2,
                   mergeSparseRamSlots_deltaSum_additive _ _ _ hRam⟩
          else
            simp only [hGuard, ↓reduceIte] at hStep
            cases hStep

/-- `.offlineDA` unconditionally refuses (`none`) when `step.daStage0Root.length ≠ 6`. -/
theorem foldAccStep_offlineDA_refuses_bad_root_length {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hBadLen : step.daStage0Root.length ≠ 6) :
    foldAccStep C .offlineDA acc step = none := by
  unfold foldAccStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rfl
      | some mergedRam =>
          dsimp only
          have hNot : ¬ (acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
              step.daStage0Root.length == 6) :=
            fun h => hBadLen (beq_iff_eq.mp h.2)
          simp only [hNot, ↓reduceIte]

/-- `.offlineDA` unconditionally refuses (`none`) when the `VeiledStage1Overlay` query budget is exhausted. -/
theorem foldAccStep_offlineDA_refuses_budget_exhaustion {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hExhaust : 2 ^ acc.padBits < acc.veiledQueriesUsed + step.newQueries + 5) :
    foldAccStep C .offlineDA acc step = none := by
  unfold foldAccStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rfl
      | some mergedRam =>
          dsimp only
          have hNot : ¬ (acc.veiledQueriesUsed + step.newQueries + 5 ≤ 2 ^ acc.padBits ∧
              step.daStage0Root.length == 6) := fun h => Nat.not_le_of_gt hExhaust h.1
          simp only [hNot, ↓reduceIte]

/-- `.blindedTwoParty` unconditionally refuses (`none`) when `5 + q > 2 ^ acc.padBits`. -/
theorem foldAccStep_blindedTwoParty_refuses_budget_exhaustion {R : Type} (C : CommRingModel R)
    (acc : FoldAcc R) (step : FoldStepPayload R)
    (hExhaust : 2 ^ acc.padBits < 5 + (acc.veiledQueriesUsed + step.newQueries)) :
    foldAccStep C .blindedTwoParty acc step = none := by
  unfold foldAccStep
  cases hSort : StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots step.ramDelta with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      cases hRam : mergeSparseRamSlots acc.ramBoundary step.ramDelta with
      | none => rfl
      | some mergedRam =>
          dsimp only
          have hNot : ¬ (5 + (acc.veiledQueriesUsed + step.newQueries) ≤ 2 ^ acc.padBits) :=
            Nat.not_le_of_gt hExhaust
          simp only [hNot, ↓reduceIte]

@[expose] def sumPortDeltas : List Int → Int
  | [] => 0
  | d :: ds => d + sumPortDeltas ds

private theorem sumPortDeltas_append :
    (xs ys : List Int) → sumPortDeltas (xs ++ ys) = sumPortDeltas xs + sumPortDeltas ys
  | [], ys => (Int.zero_add (sumPortDeltas ys)).symm
  | x :: xs, ys => by
      dsimp only [List.cons_append, sumPortDeltas]
      rw [sumPortDeltas_append xs ys, Int.add_assoc]

/-- Enforce `<P | B | Q>` custody compatibility across two composed half-turn holders:
refuses mixing `.localProver` directly with `.blindedTwoParty` (preventing silent blinding
downgrades), while permitting homogeneous compositions and asynchronous `.offlineDA` fills. -/
@[expose] def combinedHolder (h₁ h₂ : CommitHolder) : Option CommitHolder :=
  match h₁, h₂ with
  | .localProver,     .localProver     => some .localProver
  | .blindedTwoParty, .blindedTwoParty => some .blindedTwoParty
  | .offlineDA,       .offlineDA       => some .offlineDA
  | .offlineDA,       .blindedTwoParty => some .blindedTwoParty
  | .blindedTwoParty, .offlineDA       => some .blindedTwoParty
  | .localProver,     .offlineDA       => some .offlineDA
  | .offlineDA,       .localProver     => some .offlineDA
  | .localProver,     .blindedTwoParty => none
  | .blindedTwoParty, .localProver     => none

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
relation `∃ y : CutPort, RelA inVal y ∧ RelB y outVal`, custody enforcement `holder`, and folded
open claim conservation. -/
structure CutFoldedReceipt (R X CutPort Z : Type)
    (RelA : X → CutPort → Prop) (RelB : CutPort → Z → Prop) where
  inVal           : X
  outVal          : Z
  holder          : CommitHolder
  foldedAccClaim  : R
  combinedDeltas  : List Int
  commonCutHolds  : ∃ y : CutPort, RelA inVal y ∧ RelB y outVal
  portBalanced    : sumPortDeltas combinedDeltas = 0

/-- Fold two open `<P | B` and `B | Q>` half-turns at folding challenge `γ` into one `<P | B | Q>`
cut-folded receipt over `CommRingModel R`, enforcing cut-port equality, zero-sum signed port
deltas, and `CommitHolder` custody compatibility (`combinedHolder`). -/
@[expose] def foldCutCoReceipt {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB) :
    Option (CutFoldedReceipt R X CutPort Z RelA RelB) :=
  match combinedHolder left.holder right.holder with
  | none => none
  | some hComb =>
      if hCut : left.outPort = right.inPort then
        let deltas := left.signedPortDeltas ++ right.signedPortDeltas
        if hBal : sumPortDeltas deltas = 0 then
          some
            { inVal          := left.inPort
              outVal         := right.outPort
              holder         := hComb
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
`∃ y, RelA res.inVal y ∧ RelB y res.outVal` holds, signed port deltas sum to zero, the
combined open accumulator claim equals `foldClaim C left.openAccClaim γ right.openAccClaim`,
and `combinedHolder left.holder right.holder = some res.holder`. -/
theorem foldCutCoReceipt_common_cut_sound {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (res : CutFoldedReceipt R X CutPort Z RelA RelB)
    (hFold : foldCutCoReceipt C γ left right = some res) :
    (∃ y : CutPort, RelA res.inVal y ∧ RelB y res.outVal) ∧
    sumPortDeltas left.signedPortDeltas + sumPortDeltas right.signedPortDeltas = 0 ∧
    res.foldedAccClaim = foldClaim C left.openAccClaim γ right.openAccClaim ∧
    combinedHolder left.holder right.holder = some res.holder := by
  refine ⟨res.commonCutHolds, ?_⟩
  unfold foldCutCoReceipt at hFold
  cases hHold : combinedHolder left.holder right.holder with
  | none =>
      rw [hHold] at hFold
      cases hFold
  | some hComb =>
      rw [hHold] at hFold
      dsimp only at hFold
      if hCut : left.outPort = right.inPort then
        simp only [hCut, ↓reduceDIte] at hFold
        if hBal : sumPortDeltas (left.signedPortDeltas ++ right.signedPortDeltas) = 0 then
          simp only [hBal, ↓reduceDIte, Option.some.injEq] at hFold
          subst hFold
          refine ⟨?_, rfl, rfl⟩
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
  cases hHold : combinedHolder left.holder right.holder with
  | none => rfl
  | some _ => simp only [hMismatch, ↓reduceDIte]

/-- Incompatible commitment custody (`combinedHolder left.holder right.holder = none`, e.g. mixing
`.localProver` and `.blindedTwoParty`) is unconditionally rejected. -/
theorem foldCutCoReceipt_rejects_holder_mismatch {R X CutPort Z : Type} [DecidableEq CutPort]
    (C : CommRingModel R) (γ : R)
    {RelA : X → CutPort → Prop} {RelB : CutPort → Z → Prop}
    (left : HalfTurnReceipt R X CutPort RelA)
    (right : HalfTurnReceipt R CutPort Z RelB)
    (hIncompat : combinedHolder left.holder right.holder = none) :
    foldCutCoReceipt C γ left right = none := by
  unfold foldCutCoReceipt
  rw [hIncompat]

/-! ## 9. Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `routeProofBackend`) -/

/-- Cryptographic assumption cone explicitly attached to every routed proof backend
(`moduleSis` carries `(rankKappa, normBound, modulusQ)` to enforce `[LS18]` no-wraparound). -/
inductive AssumptionCone where
  | clearExact
  | hashRomQrom   (digestBits : Nat)
  | voleSymmetric (securityBits : Nat)
  | moduleSis     (rankKappa : Nat) (normBound : Nat) (modulusQ : Nat)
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
challenge-field RBR width (`challengeBits ≥ tierRbrBits`), and lattice ring dimension `latticeRingDimD`. -/
structure ProofBackendSpec where
  family          : PcsBackendFamily
  assumption      : AssumptionCone
  extractor       : ExtractorRegime
  challengeBits   : Nat
  tierRbrBits     : Nat
  latticeRingDimD : Nat := 256
  deriving DecidableEq, Repr, Inhabited

/-- `[CDHZ25]` straight-line QROM Merkle/BCS digest-width floor (`tierQromBits + 3 * logQ + 13`):
at `tierBits = 128, logQ = 64`, requires `≥ 333` bits (rejecting 256-bit Keccak, admitting 384-bit `Digest48`). -/
@[expose] def qromDigestFloor (tierQromBits logQ : Nat) : Nat :=
  tierQromBits + 3 * logQ + 13

namespace ProofBackendSpec

/-- Semantic admission predicate enforcing:
- challenge-field width clears `tierRbrBits` (including wide 256/512-bit extensions on lattice folding);
- `.hid` secrets never use `.clearWitness` and never use `.unblindedRaw` lattice openings;
- `Module-SIS` assumptions enforce rank `κ ≥ 2`, positive norm bound, `[LS18]` no-wraparound
  `2 * normBound < modulusQ`, and Micciancio–Regev Hermite-factor dimension floor
  `minDimRank ≤ latticeRingDimD * rankKappa` (blocking toy `d = 64, κ = 2` BKZ-40 configs);
- strict straight-line QROM callers (`requireStraightLineQrom = true`) exclude `.rewindingRomMsis`
  and enforce `[CDHZ25]` digest width `qromDigestFloor tierRbrBits qromLogQ ≤ digestBits`. -/
@[expose] def Admitted (sec : SecrecyLabel) (requireStraightLineQrom : Bool)
    (spec : ProofBackendSpec) (qromLogQ : Nat := 64) (minDimRank : Nat := 1024) : Prop :=
  spec.tierRbrBits ≤ spec.challengeBits ∧
  (sec = .hid → spec.family ≠ .clearWitness) ∧
  (sec = .hid → ∀ v, spec.family ≠ .latticeAjtaiFold v .unblindedRaw) ∧
  (∀ k b q, spec.assumption = .moduleSis k b q →
    2 ≤ k ∧ 0 < b ∧ 2 * b < q ∧ minDimRank ≤ spec.latticeRingDimD * k) ∧
  (requireStraightLineQrom = true →
    spec.extractor ≠ .rewindingRomMsis ∧
    ∀ digestBits, spec.assumption = .hashRomQrom digestBits →
      qromDigestFloor spec.tierRbrBits qromLogQ ≤ digestBits)

end ProofBackendSpec

/-- **`[LS18]` Module-SIS No-Wraparound Refusal (`admitted_rejects_moduleSis_wraparound`):**
Any lattice backend whose modulus satisfies `modulusQ ≤ 2 * normBound` is unconditionally rejected
by `ProofBackendSpec.Admitted`. -/
theorem admitted_rejects_moduleSis_wraparound
    (sec : SecrecyLabel) (requireStraightLineQrom : Bool) (spec : ProofBackendSpec)
    (k b q : Nat)
    (hAssump : spec.assumption = .moduleSis k b q)
    (hWrap : q ≤ 2 * b) :
    ¬ spec.Admitted sec requireStraightLineQrom := by
  intro hAdm
  have hCheck := hAdm.2.2.2.1 k b q hAssump
  omega

/-- **Micciancio–Regev Hermite-Factor Dimension Refusal (`admitted_rejects_toy_moduleSis_dimRank`):**
Blocks under-dimensioned `Module-SIS` parameters (such as toy `d = 64, κ = 2` with `d·κ = 128 < 1024`). -/
theorem admitted_rejects_toy_moduleSis_dimRank
    (sec : SecrecyLabel) (requireStraightLineQrom : Bool) (spec : ProofBackendSpec)
    (k b q minDimRank : Nat)
    (hAssump : spec.assumption = .moduleSis k b q)
    (hLowDim : spec.latticeRingDimD * k < minDimRank) :
    ¬ spec.Admitted sec requireStraightLineQrom 64 minDimRank := by
  intro hAdm
  have hCheck := hAdm.2.2.2.1 k b q hAssump
  omega

/-- **`[CDHZ25]` QROM Digest-Width Refusal (`admitted_rejects_keccak256_qrom64`):**
At `tierRbrBits = 128` and `Q = 2^64` (`qromLogQ = 64`, floor `333` bits), 256-bit Keccak is
unconditionally rejected under `requireStraightLineQrom = true` (requiring `≥ 384`-bit `Digest48`). -/
theorem admitted_rejects_keccak256_qrom64 :
    let spec256 : ProofBackendSpec :=
      { family := .hashCodewordBcs .binPcsCwyz26
        assumption := .hashRomQrom 256
        extractor := .straightLineQrom
        challengeBits := 192
        tierRbrBits := 128 }
    ¬ spec256.Admitted .hid true 64 1024 := by
  intro spec256 hAdm
  have hDig := (hAdm.2.2.2.2 rfl).2 256 rfl
  dsimp only [spec256, qromDigestFloor] at hDig
  omega

/-- Unified interleaved linear-code folding schedule `(m0, r0, kStep, dStep)` subsuming
`BinPcs`, `GentleWHIR`, `LiftWHIR`, and `TensorZoda` Stage-0 opening as one parameterized fold. -/
structure InterleavedCodeSchedule where
  m0                 : Nat
  r0                 : Nat
  kStep              : Nat
  dStep              : Nat
  stage0PreButterfly : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace InterleavedCodeSchedule

/-- Admissibility of an interleaved linear-code folding schedule (`0 < m0, r0, kStep, dStep`
and `dStep ≤ kStep`). -/
@[expose] def WellFormed (s : InterleavedCodeSchedule) : Prop :=
  0 < s.m0 ∧ 0 < s.r0 ∧ 0 < s.kStep ∧ 0 < s.dStep ∧ s.dStep ≤ s.kStep

/-- Remaining log2 codeword dimension after `rounds` fold iterations. -/
@[expose] def foldedLog2Len (s : InterleavedCodeSchedule) (log2Len rounds : Nat) : Nat :=
  log2Len - rounds * s.kStep

/-- `BinPcs` (`[CWYZ26]`) specialization (`m0 = 1, r0 = 2, kStep = 1, dStep = 1`). -/
@[expose] def binPcs : InterleavedCodeSchedule :=
  { m0 := 1, r0 := 2, kStep := 1, dStep := 1, stage0PreButterfly := false }

/-- `GentleWHIR` specialization (`m0 = 1, r0 = 2, kStep = 4, dStep = 3`). -/
@[expose] def gentleWhir : InterleavedCodeSchedule :=
  { m0 := 1, r0 := 2, kStep := 4, dStep := 3, stage0PreButterfly := false }

/-- `LiftWHIR` specialization (`m0 = 8, r0 = 2, kStep = 4, dStep = 3`). -/
@[expose] def liftWhir : InterleavedCodeSchedule :=
  { m0 := 8, r0 := 2, kStep := 4, dStep := 3, stage0PreButterfly := false }

/-- `TensorZoda` Stage-0 opening specialization (opens pre-butterfly Stage-0 rows via `GentleWHIR`). -/
@[expose] def tensorZodaStage0 : InterleavedCodeSchedule :=
  { m0 := 1, r0 := 2, kStep := 4, dStep := 3, stage0PreButterfly := true }

/-- Canonical schedule assigned to each `HashBcsVariety`. -/
@[expose] def ofHashVariety : HashBcsVariety → InterleavedCodeSchedule
  | .binPcsCwyz26 => binPcs
  | .whirLiftWhir => liftWhir
  | .tensorZoda   => tensorZodaStage0

end InterleavedCodeSchedule

/-- All four unified `InterleavedCodeSchedule` specializations (`BinPcs`, `GentleWHIR`, `LiftWHIR`,
and `TensorZoda` Stage-0 opening) are well-formed and match their characterizing parameters. -/
theorem interleavedCodeSchedule_specializations_wellFormed :
    InterleavedCodeSchedule.binPcs.WellFormed ∧
    InterleavedCodeSchedule.gentleWhir.WellFormed ∧
    InterleavedCodeSchedule.liftWhir.WellFormed ∧
    InterleavedCodeSchedule.tensorZodaStage0.WellFormed ∧
    InterleavedCodeSchedule.binPcs.m0 = 1 ∧ InterleavedCodeSchedule.binPcs.dStep = 1 ∧
    InterleavedCodeSchedule.gentleWhir.kStep = 4 ∧ InterleavedCodeSchedule.gentleWhir.dStep = 3 ∧
    InterleavedCodeSchedule.liftWhir.m0 = 8 ∧
    InterleavedCodeSchedule.tensorZodaStage0.stage0PreButterfly = true := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    unfold InterleavedCodeSchedule.WellFormed <;> decide

/-- Every `HashBcsVariety` maps to a well-formed `InterleavedCodeSchedule`. -/
theorem interleavedCodeSchedule_ofHashVariety_wellFormed (v : HashBcsVariety) :
    (InterleavedCodeSchedule.ofHashVariety v).WellFormed := by
  cases v <;> unfold InterleavedCodeSchedule.WellFormed <;> decide

/-- Folded log2 codeword length shrinks monotonically with round count. -/
theorem interleavedCodeSchedule_foldedLog2Len_monotone (s : InterleavedCodeSchedule)
    (log2Len r₁ r₂ : Nat) (hLe : r₁ ≤ r₂) :
    s.foldedLog2Len log2Len r₂ ≤ s.foldedLog2Len log2Len r₁ := by
  unfold InterleavedCodeSchedule.foldedLog2Len
  have hMul : r₁ * s.kStep ≤ r₂ * s.kStep := Nat.mul_le_mul_right s.kStep hLe
  omega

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
  latticeRingDimD         : Nat := 256
  latticeRankKappa        : Nat
  latticeNormBound        : Nat
  latticeModulusQ         : Nat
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

/-- Boolean predicate certifying whether `pol` satisfies all `Module-SIS` (`κ ≥ 2`, `0 < b`,
`2 * b < q`, `1024 ≤ d * κ`) and challenge-width preconditions for `.latticeAjtaiFold`. -/
@[expose] def DispatchPolicy.isLatticeEligible (pol : DispatchPolicy) : Bool :=
  !pol.requireStraightLineQrom &&
  pol.preferLatticeFold &&
  decide (2 ≤ pol.latticeRankKappa) &&
  decide (0 < pol.latticeNormBound) &&
  decide (2 * pol.latticeNormBound < pol.latticeModulusQ) &&
  decide (1024 ≤ pol.latticeRingDimD * pol.latticeRankKappa) &&
  decide (pol.tierRbrBits ≤ pol.latticeChallengeBits)

/-- Deterministic crypto-agile 4-family proof dispatcher (`routeProofBackend`):
selects among `.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs`, and `.latticeAjtaiFold`
without artificially restricting lattice varieties to static weights. -/
@[expose] def routeProofBackend (pol : DispatchPolicy) : ProofBackendSpec :=
  if pol.isLatticeEligible then
    { family          := .latticeAjtaiFold pol.preferredLatticeVariety
                           (selectLatticeHiding pol.secrecy pol.preferredLatticeVariety)
      assumption      := .moduleSis pol.latticeRankKappa pol.latticeNormBound pol.latticeModulusQ
      extractor       := .rewindingRomMsis
      challengeBits   := pol.latticeChallengeBits
      tierRbrBits     := pol.tierRbrBits
      latticeRingDimD := pol.latticeRingDimD }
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
`κ ≥ 2`, `0 < normBound`, `2 * normBound < modulusQ`, `1024 ≤ d * κ`, and wide extension field
`challengeBits ≥ tierRbrBits`) routes directly to `.latticeAjtaiFold pol.preferredLatticeVariety`. -/
theorem routeProofBackend_lattice_first_class (pol : DispatchPolicy)
    (hAllow : pol.requireStraightLineQrom = false)
    (hPref : pol.preferLatticeFold = true)
    (hRank : 2 ≤ pol.latticeRankKappa)
    (hNorm : 0 < pol.latticeNormBound)
    (hNoWrap : 2 * pol.latticeNormBound < pol.latticeModulusQ)
    (hDimRank : 1024 ≤ pol.latticeRingDimD * pol.latticeRankKappa)
    (hWidth : pol.tierRbrBits ≤ pol.latticeChallengeBits) :
    (routeProofBackend pol).family =
      .latticeAjtaiFold pol.preferredLatticeVariety
        (selectLatticeHiding pol.secrecy pol.preferredLatticeVariety) ∧
    (routeProofBackend pol).assumption =
      .moduleSis pol.latticeRankKappa pol.latticeNormBound pol.latticeModulusQ := by
  have hElig : pol.isLatticeEligible = true := by
    unfold DispatchPolicy.isLatticeEligible
    rw [hAllow, hPref, decide_eq_true hRank, decide_eq_true hNorm,
        decide_eq_true hNoWrap, decide_eq_true hDimRank, decide_eq_true hWidth]
    rfl
  unfold routeProofBackend
  rw [hElig]
  exact ⟨rfl, rfl⟩

/-- **Full Semantic Admission Theorem (`routeProofBackend_admitted`):**
Whenever `tierRbrBits ≤ hashChallengeBits` and (under `requireStraightLineQrom = true`)
`qromDigestFloor tierRbrBits qromLogQ ≤ hashDigestBits`, `routeProofBackend pol` unconditionally
satisfies `ProofBackendSpec.Admitted pol.secrecy pol.requireStraightLineQrom qromLogQ 1024`. -/
theorem routeProofBackend_admitted (pol : DispatchPolicy) (qromLogQ : Nat := 64)
    (hHashWidth : pol.tierRbrBits ≤ pol.hashChallengeBits)
    (hQromDigest : pol.requireStraightLineQrom = true →
      qromDigestFloor pol.tierRbrBits qromLogQ ≤ pol.hashDigestBits) :
    (routeProofBackend pol).Admitted pol.secrecy pol.requireStraightLineQrom qromLogQ 1024 := by
  refine ⟨?_, routeProofBackend_hid_never_clear pol, ?_, ?_, ?_⟩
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
  · intro k b q hAssump
    unfold routeProofBackend at hAssump ⊢
    cases hElig : pol.isLatticeEligible with
    | true =>
        rw [hElig] at hAssump
        simp only [↓reduceIte] at hAssump ⊢
        injection hAssump with hk hb hq
        subst hk; subst hb; subst hq
        unfold DispatchPolicy.isLatticeEligible at hElig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hElig
        exact ⟨hElig.1.1.1.1.2, hElig.1.1.1.2, hElig.1.1.2, hElig.1.2⟩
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
  · intro hStrict
    refine ⟨routeProofBackend_strictQrom_excludes_rewinding pol hStrict, ?_⟩
    intro digestBits hAssump
    have hNotElig : pol.isLatticeEligible = false := by
      unfold DispatchPolicy.isLatticeEligible
      rw [hStrict]
      simp only [Bool.not_true, Bool.false_and]
    unfold routeProofBackend at hAssump ⊢
    rw [hNotElig] at hAssump ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hAssump ⊢
    cases hSec : pol.secrecy with
    | hid =>
        rw [hSec] at hAssump
        dsimp only at hAssump ⊢
        by_cases hSmall : pol.statementLog2Size ≤ pol.voleMaxLog2Size
        · simp only [hSmall, ↓reduceIte] at hAssump; cases hAssump
        · simp only [hSmall, ↓reduceIte] at hAssump ⊢
          injection hAssump with hDig
          rw [← hDig]
          exact hQromDigest hStrict
    | pub =>
        rw [hSec] at hAssump
        dsimp only at hAssump ⊢
        by_cases hSmall : pol.statementLog2Size ≤ pol.clearMaxLog2Size
        · simp only [hSmall, ↓reduceIte] at hAssump; cases hAssump
        · simp only [hSmall, ↓reduceIte] at hAssump ⊢
          injection hAssump with hDig
          rw [← hDig]
          exact hQromDigest hStrict

/-- Micciancio–Regev Hermite-factor log-form guard (`Standard128` minimum `d * k ≥ 1336`):
checks `4 * d * k * log2Q * log2Delta0Scaled ≥ (log2B)^2 * scale` alongside `minDimRank ≤ d * k`. -/
@[expose] def minDimRankStandard128 : Nat := 1336

@[expose] def micciancioRegevHermiteGuard
    (d k log2Q log2B log2Delta0Scaled scale : Nat) (minDimRank : Nat := minDimRankStandard128) : Bool :=
  decide (minDimRank ≤ d * k) &&
  decide (log2B * log2B * scale ≤ 4 * d * k * log2Q * log2Delta0Scaled)

/-- Micciancio–Regev guard admits `Standard128` (`d = 256, k = 6, d*k = 1536 ≥ 1336`) and
refuses toy `d = 64, k = 2` (`d*k = 128 < 1336`). -/
theorem micciancioRegevHermiteGuard_standard128_witness :
    micciancioRegevHermiteGuard 256 6 30 24 450 100000 = true ∧
    micciancioRegevHermiteGuard 64 2 30 24 450 100000 = false := by
  decide

/-! ## 9b. Standardized Binary Towers (`SoA3_GF2_192`, Zero-Const-CLMUL `GF2_256`, `GF2_192x2`) & `BitZ` Moduli -/

/-- 3-plane Structure-of-Arrays representation of `GF(2^192)` vectors (`0%` 64-byte cache-line splits,
6 `CLMUL`s per Karatsuba multiplication). -/
structure SoA3_GF2_192 where
  c0s : Array GF2_64
  c1s : Array GF2_64
  c2s : Array GF2_64
  deriving DecidableEq, Repr, Inhabited

/-- Read element `i` from a 3-plane `SoA3_GF2_192` array (zero-padded out of bounds). -/
@[expose] def soa3Get (arr : SoA3_GF2_192) (i : Nat) : GF2_192 :=
  ⟨arr.c0s.getD i GF2_64.zero, arr.c1s.getD i GF2_64.zero, arr.c2s.getD i GF2_64.zero⟩

/-- 6-CLMUL Karatsuba multiplication at index `i` over `SoA3_GF2_192` mod $Z^3 + Z + 1$. -/
@[expose] def soa3MulAt (a b : SoA3_GF2_192) (i : Nat) : GF2_192 :=
  let a0 := a.c0s.getD i GF2_64.zero
  let a1 := a.c1s.getD i GF2_64.zero
  let a2 := a.c2s.getD i GF2_64.zero
  let b0 := b.c0s.getD i GF2_64.zero
  let b1 := b.c1s.getD i GF2_64.zero
  let b2 := b.c2s.getD i GF2_64.zero
  let p00 := GF2_64.mul a0 b0
  let p11 := GF2_64.mul a1 b1
  let p22 := GF2_64.mul a2 b2
  let k01 := GF2_64.add (GF2_64.add (GF2_64.mul (GF2_64.add a0 a1) (GF2_64.add b0 b1)) p00) p11
  let k02 := GF2_64.add (GF2_64.add (GF2_64.mul (GF2_64.add a0 a2) (GF2_64.add b0 b2)) p00) p22
  let k12 := GF2_64.add (GF2_64.add (GF2_64.mul (GF2_64.add a1 a2) (GF2_64.add b1 b2)) p11) p22
  ⟨GF2_64.add p00 k12,
   GF2_64.add (GF2_64.add k01 k12) p22,
   GF2_64.add (GF2_64.add k02 p11) p22⟩

private theorem gf2_64_karatsuba_cross_fc (u₀ u₁ v₀ v₁ : GF2_64) :
    GF2_64.add
      (GF2_64.add (GF2_64.mul (GF2_64.add u₀ u₁) (GF2_64.add v₀ v₁)) (GF2_64.mul u₀ v₀))
      (GF2_64.mul u₁ v₁) =
    GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.mul u₁ v₀) := by
  rw [GF2_64.right_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
  have h1 :
      GF2_64.add
        (GF2_64.add (GF2_64.add (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁))
          (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)))
        (GF2_64.mul u₀ v₀) =
      GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) := by
    rw [GF2_64.add_comm (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₀),
        GF2_64.add_comm (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) (GF2_64.mul u₀ v₀),
        ← GF2_64.add_assoc (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₀),
        GF2_64.char2_add_self, GF2_64.zero_add]
  rw [h1, GF2_64.add_assoc, GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]

/-- **3-Plane SoA Karatsuba Equivalence (`soa3MulAt_eq_gf2_192_mul`):**
The 6-CLMUL Karatsuba product `soa3MulAt a b i` over `SoA3_GF2_192` equals `GF2_192.mul`
on `soa3Get a i` and `soa3Get b i` identically for every array pair and index. -/
theorem soa3MulAt_eq_gf2_192_mul (a b : SoA3_GF2_192) (i : Nat) :
    soa3MulAt a b i = GF2_192.mul (soa3Get a i) (soa3Get b i) := by
  unfold soa3MulAt soa3Get GF2_192.mul
  dsimp only
  rw [gf2_64_karatsuba_cross_fc, gf2_64_karatsuba_cross_fc, gf2_64_karatsuba_cross_fc]
  congr 1
  · rw [← GF2_64.add_assoc]
  · rw [← GF2_64.add_assoc (GF2_64.add (GF2_64.mul (a.c0s.getD i GF2_64.zero) (b.c1s.getD i GF2_64.zero))
          (GF2_64.mul (a.c1s.getD i GF2_64.zero) (b.c0s.getD i GF2_64.zero)))]
  · rw [GF2_64.add_assoc (GF2_64.mul (a.c0s.getD i GF2_64.zero) (b.c2s.getD i GF2_64.zero)),
        GF2_64.add_comm (GF2_64.mul (a.c2s.getD i GF2_64.zero) (b.c0s.getD i GF2_64.zero))
          (GF2_64.mul (a.c1s.getD i GF2_64.zero) (b.c1s.getD i GF2_64.zero)),
        ← GF2_64.add_assoc (GF2_64.mul (a.c0s.getD i GF2_64.zero) (b.c2s.getD i GF2_64.zero))]

/-- Constant $X^{63} \in \mathbb{F}_{2^{64}}$ ($\mathrm{Tr}_{\mathbb{F}_{2^{64}}/\mathbb{F}_2}(X^{63}) = 1$). -/
@[expose] def cX63 : GF2_64 := ⟨1#64 <<< 63⟩

/-- Multiplication by $X^{63}$ in `GF2_64`. -/
@[expose] def mulX63 (a : GF2_64) : GF2_64 :=
  GF2_64.mul cX63 a

/-- Zero-CLMUL shift-XOR realization of $X^{63} \cdot a \bmod (X^{64} + X^4 + X^3 + X + 1)$:
decomposes $a = a_0 + X \cdot a_{\text{hi}}$, yielding $a_0 X^{63} + (X^4 + X^3 + X + 1) \cdot a_{\text{hi}}$
via 4 shift-XOR `mulX` steps and 4 XORs (`0` carryless multiplies). -/
@[expose] def mulX63Fast (a : GF2_64) : GF2_64 :=
  let lo0 := (a.val &&& 1#64) <<< 63
  let hi := a.val >>> 1
  let h1 := GF2_64.mulX hi
  let h2 := GF2_64.mulX h1
  let h3 := GF2_64.mulX h2
  let h4 := GF2_64.mulX h3
  ⟨lo0 ^^^ hi ^^^ h1 ^^^ h3 ^^^ h4⟩

private theorem mulAux_zero_left_fc : (k : Nat) → (b : BitVec 64) → GF2_64.mulAux k 0#64 b = 0#64
  | 0, _ => rfl
  | k + 1, b => by
      have hBit : (0#64).getLsbD 0 = false := rfl
      have hShr : (0#64) >>> 1 = 0#64 := rfl
      simp only [GF2_64.mulAux, hBit, hShr, Bool.false_eq_true, ↓reduceIte,
        mulAux_zero_left_fc k (GF2_64.mulX b)]

private theorem gf2_64_mul_two (b : BitVec 64) :
    GF2_64.mul ⟨2#64⟩ ⟨b⟩ = ⟨GF2_64.mulX b⟩ := by
  unfold GF2_64.mul
  congr 1
  have h1 : (2#64).getLsbD 0 = false := rfl
  have h2 : (2#64) >>> 1 = 1#64 := rfl
  have h3 : (1#64).getLsbD 0 = true := rfl
  have h4 : (1#64) >>> 1 = 0#64 := rfl
  rw [GF2_64.mulAux, h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [GF2_64.mulAux, h3, h4, mulAux_zero_left_fc 62]
  simp only [↓reduceIte, BitVec.xor_zero]

private theorem gf2_64_mul_0x1b (b : BitVec 64) :
    GF2_64.mul ⟨0x1b#64⟩ ⟨b⟩ =
      ⟨b ^^^ GF2_64.mulX b ^^^
        GF2_64.mulX (GF2_64.mulX (GF2_64.mulX b)) ^^^
        GF2_64.mulX (GF2_64.mulX (GF2_64.mulX (GF2_64.mulX b)))⟩ := by
  unfold GF2_64.mul
  congr 1
  have hb0 : (0x1b#64).getLsbD 0 = true := rfl
  have hs0 : (0x1b#64) >>> 1 = 0x0d#64 := rfl
  have hb1 : (0x0d#64).getLsbD 0 = true := rfl
  have hs1 : (0x0d#64) >>> 1 = 0x06#64 := rfl
  have hb2 : (0x06#64).getLsbD 0 = false := rfl
  have hs2 : (0x06#64) >>> 1 = 0x03#64 := rfl
  have hb3 : (0x03#64).getLsbD 0 = true := rfl
  have hs3 : (0x03#64) >>> 1 = 0x01#64 := rfl
  have hb4 : (0x01#64).getLsbD 0 = true := rfl
  have hs4 : (0x01#64) >>> 1 = 0#64 := rfl
  rw [GF2_64.mulAux, hb0, hs0]
  simp only [↓reduceIte]
  rw [GF2_64.mulAux, hb1, hs1]
  simp only [↓reduceIte]
  rw [GF2_64.mulAux, hb2, hs2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [GF2_64.mulAux, hb3, hs3]
  simp only [↓reduceIte]
  rw [GF2_64.mulAux, hb4, hs4, mulAux_zero_left_fc 59]
  simp only [↓reduceIte, BitVec.xor_zero, BitVec.xor_assoc]

private theorem gf2_64_decomp_bit0 (a : GF2_64) :
    a = GF2_64.add ⟨a.val &&& 1#64⟩ (GF2_64.mul ⟨2#64⟩ ⟨a.val >>> 1⟩) := by
  rcases a with ⟨av⟩
  rw [gf2_64_mul_two]
  have hMsb : (av >>> 1).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp
  unfold GF2_64.mulX GF2_64.add
  rw [hMsb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
      simp
  | succ k =>
      have hNotLt : ¬ (k + 1 < 1) := by omega
      have hOneBit : (1#64).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_one]
        simp
      simp only [hNotLt, hOneBit, Bool.and_false, Bool.false_xor, decide_false, Bool.not_false,
        Nat.add_sub_cancel, Nat.add_comm 1 k, Bool.true_and]

private theorem gf2_64_mul_cX63_bit0 (v : BitVec 64) :
    GF2_64.mul cX63 ⟨v &&& 1#64⟩ = ⟨(v &&& 1#64) <<< 63⟩ := by
  cases h0 : v.getLsbD 0 with
  | false =>
      have hEq : v &&& 1#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases i with
        | zero =>
            simp only [BitVec.getLsbD_one, h0, Bool.false_and]
        | succ k =>
            have hOne : (1#64).getLsbD (k + 1) = false := by rw [BitVec.getLsbD_one]; simp
            simp [hOne]
      rw [hEq]
      exact GF2_64.mul_zero cX63
  | true =>
      have hEq : v &&& 1#64 = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and]
        cases i with
        | zero =>
            simp only [BitVec.getLsbD_one, h0, Bool.true_and]
        | succ k =>
            have hOne : (1#64).getLsbD (k + 1) = false := by rw [BitVec.getLsbD_one]; simp
            simp [hOne]
      rw [hEq]
      exact GF2_64.mul_one cX63

private theorem gf2_64_mul_cX63_two : GF2_64.mul cX63 ⟨2#64⟩ = ⟨0x1b#64⟩ := by
  rw [GF2_64.mul_comm, gf2_64_mul_two]
  rfl

/-- **Zero-Constant-CLMUL Shift-XOR Equivalence (`mulX63Fast_eq_mulX63`):**
For every `a : GF2_64`, the 0-CLMUL shift-XOR routine `mulX63Fast a` equals `GF2_64.mul ⟨1#64 <<< 63⟩ a`
identically (`0 bv_decide`, direct algebraic reduction via $X^{64} \equiv X^4 + X^3 + X + 1$). -/
theorem mulX63Fast_eq_mulX63 (a : GF2_64) : mulX63Fast a = mulX63 a := by
  unfold mulX63
  conv => rhs; rw [gf2_64_decomp_bit0 a]
  rw [GF2_64.left_distrib, ← GF2_64.mul_assoc, gf2_64_mul_cX63_two,
      gf2_64_mul_cX63_bit0, gf2_64_mul_0x1b]
  dsimp only [mulX63Fast, GF2_64.add]
  apply congrArg GF2_64.mk
  simp only [BitVec.xor_assoc]

/-- Quadratic Artin–Schreier extension $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U] / (U^2 + U + X^{63})$
($\mathrm{Tr}_{\mathbb{F}_{2^{64}}/\mathbb{F}_2}(X^{63}) = 1$, zero constant CLMULs). -/
structure GF2_128 where
  lo : GF2_64
  hi : GF2_64
  deriving DecidableEq, Repr, Inhabited

namespace GF2_128

@[expose] def zero : GF2_128 := ⟨GF2_64.zero, GF2_64.zero⟩
@[expose] def one  : GF2_128 := ⟨GF2_64.one, GF2_64.zero⟩

@[expose] def add (a b : GF2_128) : GF2_128 :=
  ⟨GF2_64.add a.lo b.lo, GF2_64.add a.hi b.hi⟩

/-- Multiplication modulo $U^2 = U + X^{63}$ over `GF2_64`. -/
@[expose] def mul (a b : GF2_128) : GF2_128 :=
  let p00 := GF2_64.mul a.lo b.lo
  let p11 := GF2_64.mul a.hi b.hi
  let p01 := GF2_64.add (GF2_64.mul a.lo b.hi) (GF2_64.mul a.hi b.lo)
  ⟨GF2_64.add p00 (mulX63 p11), GF2_64.add p01 p11⟩

private local instance : Std.Associative GF2_64.add := ⟨GF2_64.add_assoc⟩
private local instance : Std.Commutative GF2_64.add := ⟨GF2_64.add_comm⟩
private local instance : Std.Associative GF2_64.mul := ⟨GF2_64.mul_assoc⟩
private local instance : Std.Commutative GF2_64.mul := ⟨GF2_64.mul_comm⟩

theorem add_assoc (a b c : GF2_128) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, GF2_64.add_assoc]

theorem add_comm (a b : GF2_128) : add a b = add b a := by
  cases a; cases b; simp only [add, GF2_64.add_comm]

theorem zero_add (a : GF2_128) : add zero a = a := by
  cases a; simp only [add, zero, GF2_64.zero_add]

theorem add_zero (a : GF2_128) : add a zero = a := by
  cases a; simp only [add, zero, GF2_64.add_zero]

theorem char2_add_self (a : GF2_128) : add a a = zero := by
  cases a; simp only [add, zero, GF2_64.char2_add_self]

theorem one_mul (a : GF2_128) : mul one a = a := by
  cases a
  simp only [mul, one, mulX63, GF2_64.one_mul, GF2_64.zero_mul, GF2_64.mul_zero,
    GF2_64.add_zero]

theorem mul_one (a : GF2_128) : mul a one = a := by
  cases a
  simp only [mul, one, mulX63, GF2_64.mul_one, GF2_64.mul_zero, GF2_64.add_zero, GF2_64.zero_add]

theorem zero_mul (a : GF2_128) : mul zero a = zero := by
  cases a
  simp only [mul, zero, mulX63, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]

theorem mul_zero (a : GF2_128) : mul a zero = zero := by
  cases a
  simp only [mul, zero, mulX63, GF2_64.mul_zero, GF2_64.add_zero]

theorem mul_comm (a b : GF2_128) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul, mulX63]
  congr 1 <;> ac_rfl

theorem left_distrib (a b c : GF2_128) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add, mulX63, GF2_64.left_distrib]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : GF2_128) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : GF2_128) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, mulX63, GF2_64.left_distrib, GF2_64.right_distrib]
  congr 1 <;> ac_rfl

/-- Lawful `CommRingModel` for Artin–Schreier $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U]/(U^2 + U + X^{63})$. -/
@[expose] def ringModel : CommRingModel GF2_128 where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := fun a => a
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := char2_add_self
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end GF2_128

/-- Quadratic Artin–Schreier extension $\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V] / (V^2 + V + X^{63} U)$
($\mathrm{Tr}_{\mathbb{F}_{2^{128}}/\mathbb{F}_2}(X^{63} U) = 1$, zero constant CLMULs). -/
structure GF2_256 where
  lo : GF2_128
  hi : GF2_128
  deriving DecidableEq, Repr, Inhabited

namespace GF2_256

@[expose] def zero : GF2_256 := ⟨GF2_128.zero, GF2_128.zero⟩
@[expose] def one  : GF2_256 := ⟨GF2_128.one, GF2_128.zero⟩

/-- Irreducible Artin–Schreier trace-1 constant $X^{63} U \in \mathbb{F}_{2^{128}}$. -/
@[expose] def betaX63U : GF2_128 := ⟨GF2_64.zero, cX63⟩

@[expose] def add (a b : GF2_256) : GF2_256 :=
  ⟨GF2_128.add a.lo b.lo, GF2_128.add a.hi b.hi⟩

/-- Multiplication modulo $V^2 = V + X^{63} U$ over `GF2_128`. -/
@[expose] def mul (a b : GF2_256) : GF2_256 :=
  let p00 := GF2_128.mul a.lo b.lo
  let p11 := GF2_128.mul a.hi b.hi
  let p01 := GF2_128.add (GF2_128.mul a.lo b.hi) (GF2_128.mul a.hi b.lo)
  ⟨GF2_128.add p00 (GF2_128.mul betaX63U p11), GF2_128.add p01 p11⟩

private local instance : Std.Associative GF2_128.add := ⟨GF2_128.add_assoc⟩
private local instance : Std.Commutative GF2_128.add := ⟨GF2_128.add_comm⟩
private local instance : Std.Associative GF2_128.mul := ⟨GF2_128.mul_assoc⟩
private local instance : Std.Commutative GF2_128.mul := ⟨GF2_128.mul_comm⟩

theorem add_assoc (a b c : GF2_256) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, GF2_128.add_assoc]

theorem add_comm (a b : GF2_256) : add a b = add b a := by
  cases a; cases b; simp only [add, GF2_128.add_comm]

theorem zero_add (a : GF2_256) : add zero a = a := by
  cases a; simp only [add, zero, GF2_128.zero_add]

theorem add_zero (a : GF2_256) : add a zero = a := by
  cases a; simp only [add, zero, GF2_128.add_zero]

theorem char2_add_self (a : GF2_256) : add a a = zero := by
  cases a; simp only [add, zero, GF2_128.char2_add_self]

theorem one_mul (a : GF2_256) : mul one a = a := by
  cases a
  simp only [mul, one, GF2_128.one_mul, GF2_128.zero_mul, GF2_128.mul_zero,
    GF2_128.add_zero]

theorem mul_one (a : GF2_256) : mul a one = a := by
  cases a
  simp only [mul, one, GF2_128.mul_one, GF2_128.mul_zero, GF2_128.add_zero, GF2_128.zero_add]

theorem zero_mul (a : GF2_256) : mul zero a = zero := by
  cases a
  simp only [mul, zero, GF2_128.zero_mul, GF2_128.mul_zero, GF2_128.add_zero]

theorem mul_zero (a : GF2_256) : mul a zero = zero := by
  cases a
  simp only [mul, zero, GF2_128.mul_zero, GF2_128.add_zero]

theorem mul_comm (a b : GF2_256) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul]
  congr 1 <;> ac_rfl

theorem left_distrib (a b c : GF2_256) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add, GF2_128.left_distrib]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : GF2_256) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : GF2_256) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, GF2_128.left_distrib, GF2_128.right_distrib]
  congr 1 <;> ac_rfl

/-- Lawful `CommRingModel` for zero-constant-CLMUL Artin–Schreier
$\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V] / (V^2 + V + X^{63} U)$ (`0 bv_decide`). -/
@[expose] def ringModel : CommRingModel GF2_256 where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := fun a => a
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := char2_add_self
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end GF2_256

/-- Top-level char-2 identity for `GF2_256`. -/
theorem gf2_256_char2_add_self (a : GF2_256) : GF2_256.add a a = GF2_256.zero :=
  GF2_256.char2_add_self a

/-- 2-Lane `GF(2^192)^2` (`384`-bit challenge pair for `Qrom128`, `12 CLMUL`s per lane-pair mul,
retiring 40-byte `GF(2^320)`). -/
abbrev GF2_192x2 := GF2_192 × GF2_192

namespace GF2_192x2

@[expose] def zero : GF2_192x2 := (GF2_192.zero, GF2_192.zero)
@[expose] def one  : GF2_192x2 := (GF2_192.one, GF2_192.one)

@[expose] def add (a b : GF2_192x2) : GF2_192x2 :=
  (GF2_192.add a.1 b.1, GF2_192.add a.2 b.2)

@[expose] def mul (a b : GF2_192x2) : GF2_192x2 :=
  (GF2_192.mul a.1 b.1, GF2_192.mul a.2 b.2)

@[expose] def encodeWords (a : GF2_192x2) : List UInt64 :=
  GF2_192.encodeWords a.1 ++ GF2_192.encodeWords a.2

theorem char2_add_self (a : GF2_192x2) : add a a = zero := by
  rcases a with ⟨a1, a2⟩
  simp only [add, zero, GF2_192.char2_add_self]

/-- Lawful product `CommRingModel` on 2-lane `GF2_192x2`. -/
@[expose] def ringModel : CommRingModel GF2_192x2 where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := fun a => a
  add_assoc     := fun a b c => by simp only [add, GF2_192.add_assoc]
  add_comm      := fun a b => by simp only [add, GF2_192.add_comm]
  zero_add      := fun a => by simp only [add, zero, GF2_192.zero_add]
  add_zero      := fun a => by simp only [add, zero, GF2_192.add_zero]
  add_left_neg  := char2_add_self
  mul_assoc     := fun a b c => by simp only [mul, GF2_192.mul_assoc]
  mul_comm      := fun a b => by simp only [mul, GF2_192.mul_comm]
  one_mul       := fun a => by simp only [mul, one, GF2_192.one_mul]
  mul_one       := fun a => by simp only [mul, one, GF2_192.mul_one]
  zero_mul      := fun a => by simp only [mul, zero, GF2_192.zero_mul]
  mul_zero      := fun a => by simp only [mul, zero, GF2_192.mul_zero]
  left_distrib  := fun a b c => by simp only [mul, add, GF2_192.left_distrib]
  right_distrib := fun a b c => by simp only [mul, add, GF2_192.right_distrib]

end GF2_192x2

/-- `BitZ` 184-bit prime modulus $q_{184} = 2^{184} - 33$ (`Y = 2^8` fiber bound = `+8b` RBR on `GF(2^192)`). -/
@[expose] def bitzPrimeQ184 : Nat := 2 ^ 184 - 33

/-- `BitZ` 240-bit prime modulus $q_{240} = 2^{240} - 467$ (for Artin–Schreier `GF(2^256)`). -/
@[expose] def bitzPrimeQ240 : Nat := 2 ^ 240 - 467

/-- Exact fiber-size bounds for `bitzPrimeQ184` on `GF(2^192)` (`≤ 2^8 + 1` preimages/residue) and
`bitzPrimeQ240` on `GF(2^256)` (`≤ 2^16 + 1` preimages/residue). -/
theorem bitz_primes_fiber_bounds :
    0 < bitzPrimeQ184 ∧ bitzPrimeQ184 < 2 ^ 184 ∧
    (2 ^ 192 + bitzPrimeQ184 - 1) / bitzPrimeQ184 ≤ 2 ^ 8 + 1 ∧
    0 < bitzPrimeQ240 ∧ bitzPrimeQ240 < 2 ^ 240 ∧
    (2 ^ 256 + bitzPrimeQ240 - 1) / bitzPrimeQ240 ≤ 2 ^ 16 + 1 := by
  decide

/-! ## 10. Genuine Non-Empty Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Genuine rate-3/4 binary parity code on `Fin 4`: `(f 0 ^^ f 1) == (f 2 ^^ f 3)`. -/
@[expose] def parityCode4 (f : Fin 4 → Bool) : Prop :=
  (xor (f 0) (f 1) == xor (f 2) (f 3)) = true

/-- Coordinate evaluation domain on `Fin 4` for `parity4CwyzStep`. -/
@[expose] def xCoord4 : Fin 4 → Bool :=
  fun i => (i.val % 2 == 1)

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

/-- Closed non-schematic witness directly establishing `CwyzSubsetStep.GoodChal`,
`AllGoodSubsetChals` on a length-1 non-empty list `[parityCwB]`, `CloseOn`, `MutualCloseOn`,
`ValidStateRestorationEntry` (with non-empty `flipCoins := [true]`), `ValidStateRestorationLog`
(with `queriesNodup`), and `sealCLinePointCheck`. -/
theorem foldCore_predicates_witnessed :
    parity4CwyzStep.GoodChal parityCwA parityCwB (true, false) ∧
    AllGoodSubsetChals parity4CwyzStep parityCwA [parityCwB] [(true, false)] ∧
    CloseOn parityCode4 allFin4 parityCwA ∧
    MutualCloseOn parityCode4 allFin4 [parityCwA, parityCwB] ∧
    ValidStateRestorationEntry oneRoundAcceptGhost true oneFlipSrEntry ∧
    ValidStateRestorationLog oneRoundAcceptGhost true [oneFlipSrEntry] ∧
    oneRoundAcceptRecv.run true [((), true)] = some () ∧
    sealCLinePointCheck intRingModel (3 : Int) 4 12 5 20 7 := by
  have hCwA : parityCode4 parityCwA := by unfold parityCode4; decide
  have hCwB : parityCode4 parityCwB := by unfold parityCode4; decide
  have hGoodAB : parity4CwyzStep.GoodChal parityCwA parityCwB (true, false) :=
    fun _ => ⟨hCwA, hCwB⟩
  have hSrEntry : ValidStateRestorationEntry oneRoundAcceptGhost true oneFlipSrEntry := by
    refine ⟨Nat.zero_lt_one, ?_, ⟨by decide, trivial⟩, ?_⟩
    · intro hLive
      cases hLive with
      | inl h => cases h
      | inr hEx => rcases hEx with ⟨_, hNil⟩; cases hNil
    · intro c hc
      cases hc with
      | head => exact fun hNot => hNot (Or.inr ⟨(), rfl⟩)
      | tail _ hNil => cases hNil
  refine ⟨hGoodAB, ⟨hGoodAB, trivial⟩, ⟨parityCwA, hCwA, fun _ _ => rfl⟩, ?_,
          hSrEntry, ⟨?_, ⟨by decide, trivial⟩⟩, rfl, ⟨26, rfl, rfl⟩⟩
  · intro w hw
    cases hw with
    | head => exact ⟨parityCwA, hCwA, fun _ _ => rfl⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨parityCwB, hCwB, fun _ _ => rfl⟩
      | tail _ hNil => cases hNil
  · intro e he
    cases he with
    | head => exact hSrEntry
    | tail _ hNil => cases hNil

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

/-- Closed concrete witnesses establishing `ProofBackendSpec.Admitted` across all 4 crypto-agile
proof backend families (`.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs` with 384-bit
`Digest48`, and `.latticeAjtaiFold` with `d = 256, κ = 4, d·κ = 1024, 2·1024 < 4096`). -/
theorem proofBackendSpec_all4_families_admitted :
    let specClear : ProofBackendSpec :=
      { family := .clearWitness, assumption := .clearExact,
        extractor := .exactWitness, challengeBits := 128, tierRbrBits := 128 }
    let specVole : ProofBackendSpec :=
      { family := .voleInTheHead, assumption := .voleSymmetric 128,
        extractor := .straightLineVole, challengeBits := 128, tierRbrBits := 128 }
    let specHash : ProofBackendSpec :=
      { family := .hashCodewordBcs .binPcsCwyz26, assumption := .hashRomQrom 384,
        extractor := .straightLineQrom, challengeBits := 192, tierRbrBits := 128 }
    let specLattice : ProofBackendSpec :=
      { family := .latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding,
        assumption := .moduleSis 4 1024 4096,
        extractor := .rewindingRomMsis, challengeBits := 256, tierRbrBits := 128,
        latticeRingDimD := 256 }
    specClear.Admitted .pub true ∧
    specVole.Admitted .hid true ∧
    specHash.Admitted .hid true ∧
    specLattice.Admitted .hid false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨Nat.le_refl 128, (fun h => by cases h), (fun h => by cases h),
           (fun _ _ _ h => by cases h),
           (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h)⟩)⟩
  · exact ⟨Nat.le_refl 128, (fun _ h => by cases h), (fun _ _ h => by cases h),
           (fun _ _ _ h => by cases h),
           (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h)⟩)⟩
  · refine ⟨by decide, (fun _ h => by cases h), (fun _ _ h => by cases h),
           (fun _ _ _ h => by cases h), fun _ => ⟨(fun h => by cases h), ?_⟩⟩
    intro d hEq
    injection hEq with hd
    subst hd
    decide
  · refine ⟨by decide, (fun _ h => by cases h), (fun _ _ h => by cases h), ?_, (fun h => by cases h)⟩
    intro k b q hEq
    injection hEq with hk hb hq
    subst hk; subst hb; subst hq
    decide

end Aurora.Proof.FoldCore

end
