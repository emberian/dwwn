module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.LatticeBackends.FiniteSums
public import Aurora.Proof.PresSquares.Receiver

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Proof.MBP
open Aurora.Proof.PresSquares (ListNodup)

universe u

/-! ## 2. `Akita` + `SetupDeferral` + `Whiteout` Statistical Hiding -/

/-- Matrix-vector product `(A · w)_i = ∑_j A_{i,j} w_j` over any `CommRingModel R`. -/
@[expose] def matVecMul {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (A : Fin κ → Fin n → R) (w : Fin n → R) : Fin κ → R :=
  fun i => finSum C (fun j => C.mul (A i j) (w j))

/-- Deferred linear setup vector `S(r)_j = ∑_i r_i A_{i,j}` compressing `κ` matrix rows into
a single column vector over any `CommRingModel R`. -/
@[expose] def deferredSetupVec {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) : Fin n → R :=
  fun j => finSum C (fun i => C.mul (r i) (A i j))

/-- **`SetupDeferral` Exact Bilinear Reduction (`setupDeferral_reduces_matrix_scan`):**
Over any `CommRingModel R`, testing `∑_i r_i (∑_j A_{i,j} w_j)` equals the single deferred inner
product `⟨S(r), w⟩ = ∑_j (∑_i r_i A_{i,j}) w_j`, eliminating the $O(\kappa \cdot n)$ verifier scan. -/
theorem setupDeferral_reduces_matrix_scan {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) (w : Fin n → R) :
    vecDot C r (matVecMul C A w) = vecDot C (deferredSetupVec C r A) w := by
  unfold vecDot matVecMul deferredSetupVec
  have hL : (fun i : Fin κ => C.mul (r i) (finSum C (fun j : Fin n => C.mul (A i j) (w j)))) =
      (fun i : Fin κ => finSum C (fun j : Fin n => C.mul (C.mul (r i) (A i j)) (w j))) := by
    funext i
    rw [mul_finSum C (r i)]
    refine congrArg (finSum C) ?_
    funext j
    exact (C.mul_assoc (r i) (A i j) (w j)).symm
  rw [hL, finSum_swap C (fun i j => C.mul (C.mul (r i) (A i j)) (w j))]
  refine congrArg (finSum C) ?_
  funext j
  exact (finSum_mul_right C (w j) (fun i => C.mul (r i) (A i j))).symm

/-- Corollary: any valid opening `A · w = t` satisfies the compressed deferred claim `⟨S(r), w⟩ = ⟨r, t⟩`. -/
theorem setupDeferral_commit_sound {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) (w : Fin n → R) (t : Fin κ → R)
    (hOpen : matVecMul C A w = t) :
    vecDot C (deferredSetupVec C r A) w = vecDot C r t := by
  rw [← setupDeferral_reduces_matrix_scan C r A w, hOpen]

/-- Power-of-two extension challenge fields for `Akita` (`256`-bit and `512`-bit). -/
inductive AkitaChallengeExt where
  | ext256
  | ext512
  deriving DecidableEq, Repr, Inhabited

namespace AkitaChallengeExt

@[expose] def bits : AkitaChallengeExt → Nat
  | .ext256 => 256
  | .ext512 => 512

end AkitaChallengeExt

/-- Security target tiers (`Everyday80` = `168b` RBR, `Standard128` = `264b` QROM RBR). -/
inductive AkitaSecurityTier where
  | everyday80
  | standard128
  deriving DecidableEq, Repr, Inhabited

namespace AkitaSecurityTier

@[expose] def rbrFloorBits : AkitaSecurityTier → Nat
  | .everyday80  => 168
  | .standard128 => 264

end AkitaSecurityTier

/-- Effective `Akita` round-by-round security bits after `logVars` degree-2 sumcheck rounds and
`16` bits of Fiat-Shamir domain separation slack. -/
@[expose] def akitaRbrBits (ext : AkitaChallengeExt) (logVars : Nat) : Nat :=
  ext.bits - (2 * logVars + 16)

/-- **`Akita` Extension Challenge Floor Theorem (`akitaExt_clears_rbr_floor`):**
Across every witness size up to $2^{34}$ variables (`logVars ≤ 34`), `ext256` clears `Everyday80`
(`168b` RBR), `ext512` clears `Standard128` (`264b` QROM RBR), while `ext256` falls short of
`Standard128` (justifying the `512`-bit extension tier). -/
theorem akitaExt_clears_rbr_floor (logVars : Nat) (hVars : logVars ≤ 34) :
    AkitaSecurityTier.everyday80.rbrFloorBits ≤ akitaRbrBits .ext256 logVars ∧
    AkitaSecurityTier.standard128.rbrFloorBits ≤ akitaRbrBits .ext512 logVars ∧
    akitaRbrBits .ext256 logVars < AkitaSecurityTier.standard128.rbrFloorBits := by
  dsimp only [akitaRbrBits, AkitaChallengeExt.bits, AkitaSecurityTier.rbrFloorBits]
  omega

/-- Discrete uniform box-masking configuration for `Whiteout` statistical hiding:
mask `m ∈ [-bMask, bMask]`, secret shift `|c · w| ≤ bCw ≤ bMask`, accepted when
`|m + c · w| ≤ bMask - bCw`. -/
structure WhiteoutBoxMask where
  bMask  : Nat
  bCw    : Nat
  hBound : bCw ≤ bMask

/-- Centered integer interval membership `|x| ≤ B`. -/
@[expose] def inBox (B : Nat) (x : Int) : Prop := x.natAbs ≤ B

/-- Closed non-schematic witness inhabiting `inBox`. -/
theorem inBox_witness : inBox 8 5 := by
  unfold inBox
  decide

/-- Masked linear response `z = m + cw`. -/
@[expose] def whiteoutResponse (m cw : Int) : Int := m + cw

/-- `Whiteout` acceptance predicate: mask lies in `[-bMask, bMask]` and masked response lies in
the witness-independent inner box `|m + cw| ≤ bMask - bCw`. -/
@[expose] def WhiteoutAccepts (cfg : WhiteoutBoxMask) (cw m : Int) : Prop :=
  inBox cfg.bMask m ∧ inBox (cfg.bMask - cfg.bCw) (whiteoutResponse m cw)

/-- Closed non-schematic witness inhabiting `WhiteoutAccepts`. -/
theorem whiteoutAccepts_witness :
    WhiteoutAccepts ⟨16, 4, by decide⟩ 3 2 := by
  unfold WhiteoutAccepts inBox whiteoutResponse
  decide

/-- **`Whiteout` Witness-Independent Bijection (`whiteout_accepted_bijection_witness_independent`):**
For any two bounded secret shifts `|cw₁|, |cw₂| ≤ bCw`, the shift `m ↦ m + cw₁ - cw₂` is an exact
bijection between `cw₁`-accepting masks and `cw₂`-accepting masks that preserves the emitted
transcript `z = m + cw` identically. -/
theorem whiteout_accepted_bijection_witness_independent
    (cfg : WhiteoutBoxMask) (cw₁ cw₂ : Int)
    (h1 : inBox cfg.bCw cw₁) (h2 : inBox cfg.bCw cw₂) :
    let fwd : Int → Int := fun m => m + cw₁ - cw₂
    let bwd : Int → Int := fun m => m + cw₂ - cw₁
    (∀ m : Int, WhiteoutAccepts cfg cw₁ m →
      WhiteoutAccepts cfg cw₂ (fwd m) ∧ whiteoutResponse (fwd m) cw₂ = whiteoutResponse m cw₁) ∧
    (∀ m : Int, WhiteoutAccepts cfg cw₂ m →
      WhiteoutAccepts cfg cw₁ (bwd m) ∧ whiteoutResponse (bwd m) cw₁ = whiteoutResponse m cw₂) ∧
    (∀ m : Int, bwd (fwd m) = m ∧ fwd (bwd m) = m) := by
  intro fwd bwd
  have hStep : ∀ (a b m : Int), inBox cfg.bCw b → WhiteoutAccepts cfg a m →
      WhiteoutAccepts cfg b (m + a - b) ∧ whiteoutResponse (m + a - b) b = whiteoutResponse m a := by
    intro a b m hb ⟨_, hResp⟩
    have hSameResp : whiteoutResponse (m + a - b) b = whiteoutResponse m a := by
      unfold whiteoutResponse; omega
    have hMaskIn : inBox cfg.bMask (m + a - b) := by
      unfold inBox at hResp hb ⊢
      unfold whiteoutResponse at hResp
      have hTri : (m + a - b).natAbs ≤ (m + a).natAbs + b.natAbs := by
        have hAdd := Int.natAbs_add_le (m + a) (-b)
        rw [Int.natAbs_neg] at hAdd
        exact hAdd
      have hBnd := cfg.hBound
      omega
    exact ⟨⟨hMaskIn, by rw [hSameResp]; exact hResp⟩, hSameResp⟩
  refine ⟨fun m hm => hStep cw₁ cw₂ m h2 hm,
          fun m hm => hStep cw₂ cw₁ m h1 hm,
          fun m => ⟨by dsimp only [fwd, bwd]; omega, by dsimp only [fwd, bwd]; omega⟩⟩

/-- Contiguous integer range `[lo, lo + 1, ..., lo + len - 1]`. -/
@[expose] def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | len + 1 => lo :: intRange (lo + 1) len

theorem intRange_length (lo : Int) : (len : Nat) → (intRange lo len).length = len
  | 0 => rfl
  | len + 1 => congrArg Nat.succ (intRange_length (lo + 1) len)

/-- All `2 * B + 1` discrete mask values in `[-B, B]`. -/
@[expose] def boxElems (B : Nat) : List Int :=
  intRange (-(B : Int)) (2 * B + 1)

/-- Concrete finite list of masks in `[-bMask, bMask]` accepted by `Whiteout` for shift `cw`. -/
@[expose] def acceptingMasks (cfg : WhiteoutBoxMask) (cw : Int) : List Int :=
  (boxElems cfg.bMask).filter (fun m => decide ((m + cw).natAbs ≤ cfg.bMask - cfg.bCw))

private theorem filter_intRange_subinterval (a : Int) (k : Nat) :
    (lo : Int) → (n : Nat) →
    lo ≤ a → a + (k : Int) ≤ lo + (n : Int) →
    (intRange lo n).filter (fun x => decide (a ≤ x ∧ x < a + (k : Int))) = intRange a k
  | lo, 0, hLo, hHi => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | lo, n + 1, hLo, hHi => by
    rw [show intRange lo (n + 1) = lo :: intRange (lo + 1) n from rfl, List.filter_cons]
    by_cases hLt : lo < a
    · have hCond : decide (a ≤ lo ∧ lo < a + (k : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact filter_intRange_subinterval a k (lo + 1) n (by omega) (by omega)
    · have hEq : lo = a := by omega
      subst hEq
      cases k with
      | zero =>
        have hCond : decide (lo ≤ lo ∧ lo < lo + ((0 : Nat) : Int)) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        have hEmpty : ∀ (s : Int) (m : Nat), lo < s →
            (intRange s m).filter (fun x => decide (lo ≤ x ∧ x < lo + ((0 : Nat) : Int))) = [] := by
          intro s m hs
          induction m generalizing s with
          | zero => rfl
          | succ m ih =>
            rw [show intRange s (m + 1) = s :: intRange (s + 1) m from rfl, List.filter_cons]
            have hf : decide (lo ≤ s ∧ s < lo + ((0 : Nat) : Int)) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            exact ih (s + 1) (by omega)
        exact hEmpty (lo + 1) n (by omega)
      | succ k' =>
        have hCond : decide (lo ≤ lo ∧ lo < lo + ((k' + 1 : Nat) : Int)) = true := by
          simp only [decide_eq_true_eq]; omega
        simp only [hCond, ↓reduceIte]
        rw [show intRange lo (k' + 1) = lo :: intRange (lo + 1) k' from rfl]
        refine congrArg (lo :: ·) ?_
        have hFilterTail : ∀ (s : Int) (m : Nat), lo < s →
            (intRange s m).filter (fun x => decide (lo ≤ x ∧ x < lo + ((k' + 1 : Nat) : Int))) =
            (intRange s m).filter (fun x => decide (lo + 1 ≤ x ∧ x < (lo + 1) + (k' : Int))) := by
          intro s m hs
          induction m generalizing s with
          | zero => rfl
          | succ m ih =>
            rw [show intRange s (m + 1) = s :: intRange (s + 1) m from rfl,
                List.filter_cons, List.filter_cons]
            have hSame : decide (lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int)) =
                decide (lo + 1 ≤ s ∧ s < (lo + 1) + (k' : Int)) := by
              by_cases h1 : lo + 1 ≤ s ∧ s < (lo + 1) + (k' : Int)
              · have h2 : lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int) := by omega
                rw [decide_eq_true h2, decide_eq_true h1]
              · have h2 : ¬ (lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int)) := by omega
                rw [decide_eq_false h2, decide_eq_false h1]
            rw [hSame, ih (s + 1) (by omega)]
        rw [hFilterTail (lo + 1) n (by omega)]
        exact filter_intRange_subinterval (lo + 1) k' (lo + 1) n (by omega) (by omega)

/-- **`Whiteout` Exact Non-Abort Probability Witness-Independence (`whiteout_accept_count_witness_independent`):**
For every bounded secret shift `|cw| ≤ bCw`, the exact accepting mask count is
`2 * (bMask - bCw) + 1` out of `2 * bMask + 1` total uniform masks—100% independent of `cw`. -/
theorem whiteout_accept_count_witness_independent (cfg : WhiteoutBoxMask) (cw : Int)
    (hCw : inBox cfg.bCw cw) :
    (acceptingMasks cfg cw).length = 2 * (cfg.bMask - cfg.bCw) + 1 ∧
    (boxElems cfg.bMask).length = 2 * cfg.bMask + 1 := by
  constructor
  · unfold acceptingMasks boxElems
    let B := cfg.bMask - cfg.bCw
    have hPred : (fun m : Int => decide ((m + cw).natAbs ≤ B)) =
        (fun m : Int => decide ((-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int))) := by
      funext m
      by_cases h : (m + cw).natAbs ≤ B
      · have h2 : (-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int) := by omega
        rw [decide_eq_true h, decide_eq_true h2]
      · have h2 : ¬ ((-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int)) := by omega
        rw [decide_eq_false h, decide_eq_false h2]
    change ((intRange (-(cfg.bMask : Int)) (2 * cfg.bMask + 1)).filter
      (fun m : Int => decide ((m + cw).natAbs ≤ B))).length = 2 * B + 1
    rw [hPred]
    have hLo : -(cfg.bMask : Int) ≤ -(B : Int) - cw := by
      unfold inBox at hCw
      have hBnd := cfg.hBound
      omega
    have hHi : (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int) ≤
        -(cfg.bMask : Int) + ((2 * cfg.bMask + 1 : Nat) : Int) := by
      unfold inBox at hCw
      have hBnd := cfg.hBound
      omega
    rw [filter_intRange_subinterval (-(B : Int) - cw) (2 * B + 1) (-(cfg.bMask : Int)) (2 * cfg.bMask + 1) hLo hHi]
    exact intRange_length _ _
  · exact intRange_length _ _

/-! ## 3. `payPerSupportAjtai` Sparse One-Hot Commitments & `coLatticeThresholdMpc` -/

/-- One-hot indicator vector over `CommRingModel R` (`1` at `idx`, `0` elsewhere). -/
@[expose] def oneHotVec {R : Type u} (C : CommRingModel R) (_n idx : Nat) (j : Nat) : R :=
  if j == idx then C.one else C.zero

/-- Addition-only (`0`-multiplication!) `payPerSupportAjtai` sparse commitment summing the
matrix columns indexed by `support`. -/
@[expose] def payPerSupportAjtai {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) : List Nat → Fin m → R
  | [] => fun _ => C.zero
  | idx :: rest => fun i => C.add (cols idx i) (payPerSupportAjtai C cols rest i)

/-- Dense $n$-column Ajtai matrix-vector dot product `∑_{j < n} cols j i * w j`. -/
@[expose] def denseAjtaiCommit {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) (n : Nat) (w : Nat → R) : Fin m → R :=
  fun i => finSum C (fun (j : Fin n) => C.mul (cols j.val i) (w j.val))

/-- **`payPerSupportAjtai` 1-Hot Equivalence (`payPerSupportAjtai_one_eq_dense_matVec`):**
Committing a 1-hot pointer `idx < n` via `0`-multiplication column lookup equals the full
$n$-column dense matrix-vector product over any `CommRingModel R`. -/
theorem payPerSupportAjtai_one_eq_dense_matVec {R : Type u} (C : CommRingModel R) {m n idx : Nat}
    (cols : Nat → Fin m → R) (hIdx : idx < n) :
    payPerSupportAjtai C cols [idx] = denseAjtaiCommit C cols n (oneHotVec C n idx) := by
  funext i
  simp only [payPerSupportAjtai, denseAjtaiCommit, oneHotVec, C.add_zero]
  have hPt : (fun (j : Fin n) => C.mul (cols j.val i) (if j.val == idx then C.one else C.zero)) =
      (fun (j : Fin n) => if j = ⟨idx, hIdx⟩ then cols j.val i else C.zero) := by
    funext j
    by_cases hj : j = ⟨idx, hIdx⟩
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte, C.mul_one]
    · have hvNe : (j.val == idx) = false := by
        cases hEq : (j.val == idx) with
        | false => rfl
        | true =>
          exfalso
          exact hj (Fin.ext (Nat.eq_of_beq_eq_true hEq))
      simp only [hj, hvNe, Bool.false_eq_true, ↓reduceIte, C.mul_zero]
  rw [hPt, finSum_delta C ⟨idx, hIdx⟩ (fun j : Fin n => cols j.val i)]

theorem payPerSupportAjtai_append {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) (s₁ s₂ : List Nat) (i : Fin m) :
    payPerSupportAjtai C cols (s₁ ++ s₂) i =
      C.add (payPerSupportAjtai C cols s₁ i) (payPerSupportAjtai C cols s₂ i) := by
  induction s₁ with
  | nil =>
    unfold payPerSupportAjtai
    exact (C.zero_add _).symm
  | cons idx rest ih =>
    simp only [List.cons_append, payPerSupportAjtai, ih, C.add_assoc]

/-- Linear hiding Ajtai commitment `A · w + B · r` over any `CommRingModel R`. -/
@[expose] def ajtaiCommit {R : Type u} (C : CommRingModel R) {m n k : Nat}
    (A : Fin m → Fin n → R) (B : Fin m → Fin k → R)
    (w : Fin n → R) (r : Fin k → R) : Fin m → R :=
  fun i => C.add (matVecMul C A w i) (matVecMul C B r i)

/-- **Co-Lattice Threshold MPC Homomorphism (`coLatticeThresholdMpc_homomorphic`):**
Across $S$ secret-sharing seats (`w = ∑_s w_s`, `r = ∑_s r_s`), summing each seat's local linear
Ajtai commitment equals the commitment of the reconstructed `(w, r)` over any `CommRingModel R`. -/
theorem coLatticeThresholdMpc_homomorphic {R : Type u} (C : CommRingModel R) {S m n k : Nat}
    (A : Fin m → Fin n → R) (B : Fin m → Fin k → R)
    (wShare : Fin S → Fin n → R) (rShare : Fin S → Fin k → R) (i : Fin m) :
    finSum C (fun s : Fin S => ajtaiCommit C A B (wShare s) (rShare s) i) =
      ajtaiCommit C A B
        (fun j => finSum C (fun s : Fin S => wShare s j))
        (fun t => finSum C (fun s : Fin S => rShare s t)) i := by
  unfold ajtaiCommit matVecMul
  rw [finSum_add C]
  have hA : finSum C (fun s : Fin S => finSum C (fun j : Fin n => C.mul (A i j) (wShare s j))) =
      finSum C (fun j : Fin n => C.mul (A i j) (finSum C (fun s : Fin S => wShare s j))) := by
    rw [finSum_swap C (fun s j => C.mul (A i j) (wShare s j))]
    refine congrArg (finSum C) ?_
    funext j
    exact (mul_finSum C (A i j) (fun s => wShare s j)).symm
  have hB : finSum C (fun s : Fin S => finSum C (fun t : Fin k => C.mul (B i t) (rShare s t))) =
      finSum C (fun t : Fin k => C.mul (B i t) (finSum C (fun s : Fin S => rShare s t))) := by
    rw [finSum_swap C (fun s t => C.mul (B i t) (rShare s t))]
    refine congrArg (finSum C) ?_
    funext t
    exact (mul_finSum C (B i t) (fun s => rShare s t)).symm
  rw [hA, hB]

/-! ## 4. Galois Ring `GR(2^k, d)` Teichmüller Root Bound -/

/-- Teichmüller challenge set predicate: every pair of distinct elements has an invertible
difference (`∃ u, u * (x - y) = 1`), holding in Galois rings $\mathrm{GR}(2^k, d)$ despite
zero divisors! -/
@[expose] def IsTeichmullerSet {R : Type u} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (ringSub C x y) = C.one

/-- Concrete zero-divisor Galois ring $\mathbb{Z}/4\mathbb{Z} = \mathrm{GR}(2^2, 1)$ (`Fin 4`),
where `2 * 2 = 0` is a zero divisor yet the Teichmüller set `[0, 1]` has unit differences. -/
@[expose] def zmod4RingModel : CommRingModel (Fin 4) where
  zero          := ⟨0, by decide⟩
  one           := ⟨1, by decide⟩
  add           := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul           := fun a b => ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg           := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Witness that `zmod4RingModel` has genuine non-zero zero divisors (`2 * 2 = 0`). -/
theorem zmod4_has_zero_divisor :
    (⟨2, by decide⟩ : Fin 4) ≠ zmod4RingModel.zero ∧
    zmod4RingModel.mul ⟨2, by decide⟩ ⟨2, by decide⟩ = zmod4RingModel.zero := by
  decide

/-- Closed non-schematic witness inhabiting `IsTeichmullerSet` over the zero-divisor ring `Z/4Z`. -/
theorem isTeichmullerSet_zmod4_witness :
    IsTeichmullerSet zmod4RingModel [⟨0, by decide⟩, ⟨1, by decide⟩] := by
  intro x hx y hy hne
  rcases List.mem_cons.mp hx with rfl | hx1
  · rcases List.mem_cons.mp hy with rfl | hy1
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact ⟨⟨3, by decide⟩, by decide⟩
      · cases hy2
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · rcases List.mem_cons.mp hy with rfl | hy1
      · exact ⟨⟨1, by decide⟩, by decide⟩
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact absurd rfl hne
        · cases hy2
    · cases hx2

/-- Pairwise root uniqueness over any Teichmüller challenge set (even with zero divisors). -/
theorem galoisRing_teichmuller_linear_root_unique {R : Type u} (C : CommRingModel R)
    (T : List R) (hTeich : IsTeichmullerSet C T) (a b c₁ c₂ : R)
    (ha : a ≠ C.zero) (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T)
    (hr₁ : C.add (C.mul a c₁) b = C.zero) (hr₂ : C.add (C.mul a c₂) b = C.zero) :
    c₁ = c₂ := by
  by_cases hEq : c₁ = c₂
  · exact hEq
  · exfalso
    obtain ⟨u, hu⟩ := hTeich c₁ hc₁ c₂ hc₂ hEq
    have hDiffZero : C.mul a (ringSub C c₁ c₂) = C.zero := by
      rw [mul_ringSub_right, ← ringSub_add_cancel C (C.mul a c₁) (C.mul a c₂) b,
          hr₁, hr₂, ringSub_self]
    have haZero : a = C.zero := by
      calc a = C.mul a C.one := (C.mul_one a).symm
        _ = C.mul a (C.mul u (ringSub C c₁ c₂)) := by rw [hu]
        _ = C.mul (C.mul a u) (ringSub C c₁ c₂) := (C.mul_assoc a u (ringSub C c₁ c₂)).symm
        _ = C.mul (C.mul u a) (ringSub C c₁ c₂) := by rw [C.mul_comm a u]
        _ = C.mul u (C.mul a (ringSub C c₁ c₂)) := C.mul_assoc u a (ringSub C c₁ c₂)
        _ = C.mul u C.zero := by rw [hDiffZero]
        _ = C.zero := C.mul_zero u
    exact ha haZero

private theorem filter_length_le_one_of_unique {α : Type} [DecidableEq α] (p : α → Bool) :
    (l : List α) → ListNodup l →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
    (l.filter p).length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, ⟨hNotIn, hTlNodup⟩, hUniq => by
    simp only [List.filter]
    cases hx : p x with
    | false =>
      exact filter_length_le_one_of_unique p xs hTlNodup
        (fun a ha b hb => hUniq a (.tail _ ha) b (.tail _ hb))
    | true =>
      have hRestEmpty : xs.filter p = [] := by
        have hNoMatch : ∀ y ∈ xs, p y = false := by
          intro y hy
          cases hpy : p y with
          | false => rfl
          | true =>
            have hEq := hUniq x (.head _) y (.tail _ hy) hx hpy
            subst hEq
            exact absurd hy hNotIn
        clear hTlNodup hUniq hNotIn hx
        induction xs with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.filter, hNoMatch z (.head _)]
          exact ih (fun w hw => hNoMatch w (.tail _ hw))
      rw [hRestEmpty]
      exact Nat.le_refl 1

/-- **Galois Ring Teichmüller Linear Root Bound (`galoisRing_teichmuller_linear_root_bound`):**
Over any `CommRingModel R` (including zero-divisor rings like $\mathrm{GR}(2^{128}, 5)$), if
`a ≠ 0` and `T` is a duplicate-free Teichmüller set (reusing `Aurora.Proof.PresSquares.ListNodup`),
at most **1** challenge `c ∈ T` satisfies `a · c + b = 0`. -/
theorem galoisRing_teichmuller_linear_root_bound {R : Type} [DecidableEq R]
    (C : CommRingModel R) (T : List R)
    (hNodup : ListNodup T) (hTeich : IsTeichmullerSet C T)
    (a b : R) (ha : a ≠ C.zero) :
    (T.filter (fun c => decide (C.add (C.mul a c) b = C.zero))).length ≤ 1 := by
  refine filter_length_le_one_of_unique _ T hNodup ?_
  intro c₁ hc₁ c₂ hc₂ hp₁ hp₂
  exact galoisRing_teichmuller_linear_root_unique C T hTeich a b c₁ c₂ ha hc₁ hc₂
    (of_decide_eq_true hp₁) (of_decide_eq_true hp₂)

/-- One deferred public-setup inner product (setup deferral, Eq. 26). -/
structure DeferredSetupClaim (R : Type u) (m : Nat) where
  claimedEval : R
  weights : Fin m → R

@[expose] def claimValid {R : Type u} {m : Nat} (C : CommRingModel R)
    (sPub : Fin m → R) (cl : DeferredSetupClaim R m) : Prop :=
  cl.claimedEval = vecDot C cl.weights sPub

/-- Check the single folded vector against the public setup. -/
@[expose] def checkDeferredSetupBatch {R : Type u} [DecidableEq R] {K m : Nat}
    (C : CommRingModel R) (sPub : Fin m → R) (claims : Fin K → DeferredSetupClaim R m)
    (γ : Fin K → R) : Bool :=
  decide (vecDot C γ (fun j => (claims j).claimedEval) =
    vecDot C (deferredSetupVec C γ (fun j => (claims j).weights)) sPub)

/-- With every other coefficient fixed, at most one challenge masks a
false claim. Unit differences suffice even when the residual is a zero divisor. -/
theorem setupDeferral_batched_claim_sound {R : Type} [DecidableEq R] {K m : Nat}
    (C : CommRingModel R) (sPub : Fin m → R) (claims : Fin K → DeferredSetupClaim R m)
    (j₀ : Fin K) (hFalse : ¬ claimValid C sPub (claims j₀)) (γ : Fin K → R)
    (E : List R) (hNd : ListNodup E) (hUnit : IsTeichmullerSet C E) :
    (E.filter fun c => checkDeferredSetupBatch C sPub claims
      (fun j => if j = j₀ then c else γ j)).length ≤ 1 := by
  let y := fun j => (claims j).claimedEval
  let A := fun j => (claims j).weights
  let δ := fun j => ringSub C (y j) (matVecMul C A sPub j)
  let rest := fun j => if j = j₀ then C.zero else C.mul (γ j) (δ j)
  have hn : δ j₀ ≠ C.zero := by
    intro hz
    apply hFalse
    change y j₀ = matVecMul C A sPub j₀
    have he := congrArg (fun z => C.add z (matVecMul C A sPub j₀)) hz
    simp only [δ, ringSub, Aurora.Prelude.CommRingModel.ringSub, C.add_assoc,
      C.add_left_neg, C.add_zero, C.zero_add] at he
    exact he
  have root (c : R) (h : checkDeferredSetupBatch C sPub claims
      (fun j => if j = j₀ then c else γ j) = true) :
      C.add (C.mul (δ j₀) c) (finSum C rest) = C.zero := by
    let r := fun j => if j = j₀ then c else γ j
    have eq : vecDot C r y = vecDot C r (matVecMul C A sPub) := by
      rw [setupDeferral_reduces_matrix_scan]
      exact of_decide_eq_true h
    have pt : (fun j => C.add (if j = j₀ then C.mul (δ j) c else C.zero) (rest j)) =
        (fun j => C.mul (r j) (δ j)) := by
      funext j
      by_cases hj : j = j₀ <;>
        simp only [rest, r, hj, ↓reduceIte, C.add_zero, C.zero_add, C.mul_comm c]
    rw [← finSum_delta C j₀ (fun j => C.mul (δ j) c), ← finSum_add C, pt]
    simp only [δ, mul_ringSub_right, finSum_sub]
    change ringSub C (vecDot C r y) (vecDot C r (matVecMul C A sPub)) = C.zero
    rw [eq, ringSub_self]
  apply filter_length_le_one_of_unique _ E hNd
  intro x hx y' hy hx' hy'
  exact galoisRing_teichmuller_linear_root_unique C E hUnit _ _ x y' hn hx hy
    (root x hx') (root y' hy')

theorem setupDeferral_zmod4_witness :
    let s : Fin 1 → Fin 4 := fun _ => 1
    let claims : Fin 2 → DeferredSetupClaim (Fin 4) 1 :=
      fun j => ⟨if j.val = 0 then 3 else 1, fun _ => 1⟩
    claimValid zmod4RingModel s (claims 1) ∧ ¬ claimValid zmod4RingModel s (claims 0) ∧
    ([0, 1].filter fun c => checkDeferredSetupBatch zmod4RingModel s claims
      (fun j => if j = 0 then c else 1)) = [0] := by
  intro s claims
  exact ⟨rfl, (by change (3 : Fin 4) ≠ 1; decide), by decide⟩

end Aurora.Proof.LatticeBackends

end
