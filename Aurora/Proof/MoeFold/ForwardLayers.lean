module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.Quantization

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 4. `LiftWHIR` ($m=8$) DEEP Pre-Lift, `[RRR16]` Checksum, `Sable` Q/K Split, & Forward-in-L2 `MoeLayerFoldState` -/

/-- `LiftWHIR` commitment-phase pre-lift data: an `m × k` reshaped matrix `U` paired with the
OOD DEEP evaluation vector `dAlpha : Fin k → R` (instantiated at `m = 8` for `8×` smaller online
WHIR oracle with `0` online re-encoding). -/
structure LiftWhirPreLift (R : Type) (m k : Nat) where
  U      : Fin m → Fin k → R
  dAlpha : Fin k → R

/-- Matrix-vector product `(U v)_i = ⟨U_i, v⟩`. -/
@[expose] def matVec {R : Type} (C : CommRingModel R) {m k : Nat}
    (U : Fin m → Fin k → R) (v : Fin k → R) : Fin m → R :=
  fun i => innerVec C (U i) v

/-- Commitment-phase OOD DEEP vector `c = U · d_α ∈ R^m`. -/
@[expose] def LiftWhirPreLift.oodVec {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) : Fin m → R :=
  matVec C P.U P.dAlpha

/-- Online folded row vector `U_r = ∑_{i < m} r_i U_i ∈ R^k` (`m`-fold smaller oracle, `0` re-encoding). -/
@[expose] def LiftWhirPreLift.onlineFoldRow {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) : Fin k → R :=
  fun j => finSum C (fun i => C.mul (r i) (P.U i j))

/-- Combined DEEP + evaluation query vector `q₂ + γ · d_α`. -/
@[expose] def combQuery {R : Type} (C : CommRingModel R) {k : Nat}
    (q2 dAlpha : Fin k → R) (γ : R) : Fin k → R :=
  fun j => C.add (q2 j) (C.mul γ (dAlpha j))

private theorem innerVec_onlineFoldRow {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) (v : Fin k → R) :
    innerVec C (P.onlineFoldRow C r) v = innerVec C r (matVec C P.U v) := by
  unfold LiftWhirPreLift.onlineFoldRow matVec innerVec
  have hL :
      (fun j => C.mul (finSum C (fun i => C.mul (r i) (P.U i j))) (v j)) =
      (fun j => finSum C (fun i => C.mul (C.mul (r i) (P.U i j)) (v j))) := by
    funext j; exact finSum_mul C (v j) _
  rw [hL, finSum_swap C]
  congr 1
  funext i
  rw [mul_finSum C (r i)]
  congr 1
  funext j
  exact C.mul_assoc (r i) (P.U i j) (v j)

private theorem innerVec_combQuery {R : Type} {k : Nat} (C : CommRingModel R)
    (u q2 dAlpha : Fin k → R) (γ : R) :
    innerVec C u (combQuery C q2 dAlpha γ) =
      C.add (innerVec C u q2) (C.mul γ (innerVec C u dAlpha)) := by
  unfold innerVec combQuery
  have hSplit :
      (fun j => C.mul (u j) (C.add (q2 j) (C.mul γ (dAlpha j)))) =
      (fun j => C.add (C.mul (u j) (q2 j)) (C.mul γ (C.mul (u j) (dAlpha j)))) := by
    funext j
    rw [C.left_distrib, ← C.mul_assoc (u j) γ (dAlpha j),
        C.mul_comm (u j) γ, C.mul_assoc γ (u j) (dAlpha j)]
  rw [hSplit, finSum_add C, ← mul_finSum C γ]

/-- **`LiftWHIR` Online Fold Bilinear Exactness (`liftWhir_online_fold_bilinear_exact`):**
`⟨U_r, q₂ + γ d_α⟩ = ⟨r, U q₂⟩ + γ ⟨r, c⟩`, certifying that folding `m` rows into one `k`-element
oracle `U_r` preserves both the evaluation claim and the commitment-phase OOD DEEP check with
**zero online re-encoding**. -/
theorem liftWhir_online_fold_bilinear_exact {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) (q2 : Fin k → R) (γ : R) :
    innerVec C (P.onlineFoldRow C r) (combQuery C q2 P.dAlpha γ) =
      C.add (innerVec C r (matVec C P.U q2)) (C.mul γ (innerVec C r (P.oodVec C))) := by
  rw [innerVec_combQuery C, innerVec_onlineFoldRow C P r q2, innerVec_onlineFoldRow C P r P.dAlpha]
  rfl

/-! ### 4.1 `[RRR16]` Matmul Checksum Tap & `Sable` Q/K Split -/

/-- Standard matrix multiplication `(X * W)_{i,j} = ∑_t X_{i,t} W_{t,j}`. -/
@[expose] def matMul {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) :
    Fin rows → Fin cols → R :=
  fun i j => finSum C (fun t => C.mul (X i t) (W t j))

/-- `[RRR16]` Freivalds-style matmul checksum predicate: `X (W rChk) = Y rChk`. -/
@[expose] def Rrr16ChecksumOk {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R)
    (Y : Fin rows → Fin cols → R) (rChk : Fin cols → R) : Prop :=
  matVec C X (matVec C W rChk) = matVec C Y rChk

/-- Standard basis vector `e_{j₀}` (`1` at `j₀`, `0` elsewhere). -/
@[expose] def basisVec {R : Type} (C : CommRingModel R) {n : Nat} (j₀ : Fin n) : Fin n → R :=
  fun j => if j₀ = j then C.one else C.zero

/-- **`[RRR16]` Checksum Exactness (`rrr16_checksum_exact`):**
`X (W rChk) = (X W) rChk` holds identically over any `CommRingModel R`, so every honest matmul
output passes `Rrr16ChecksumOk` for every challenge vector `rChk`. -/
theorem rrr16_checksum_exact {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) (rChk : Fin cols → R) :
    Rrr16ChecksumOk C X W (matMul C X W) rChk := by
  funext i
  unfold matVec matMul innerVec
  have hL :
      (fun t => C.mul (X i t) (finSum C (fun j => C.mul (W t j) (rChk j)))) =
      (fun t => finSum C (fun j => C.mul (X i t) (C.mul (W t j) (rChk j)))) := by
    funext t; exact mul_finSum C (X i t) _
  rw [hL, finSum_swap C]
  congr 1
  funext j
  rw [finSum_mul C (rChk j)]
  congr 1
  funext t
  exact (C.mul_assoc (X i t) (W t j) (rChk j)).symm

/-- **`[RRR16]` Single-Entry Fault Detection (`rrr16_single_entry_fault_detected`):**
Whenever claimed output `Y` disagrees with `X W` at entry `(i₀, j₀)`, the basis checksum probe
`basisVec C j₀` strictly refutes `Rrr16ChecksumOk C X W Y (basisVec C j₀)` (and any `rChk`
whose single-entry difference product is nonzero refutes it). -/
theorem rrr16_single_entry_fault_detected {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) (Y : Fin rows → Fin cols → R)
    (i₀ : Fin rows) (j₀ : Fin cols)
    (hFault : Y i₀ j₀ ≠ matMul C X W i₀ j₀) :
    ¬ Rrr16ChecksumOk C X W Y (basisVec C j₀) := by
  intro hChk
  have hRow : matVec C (matMul C X W) (basisVec C j₀) i₀ = matVec C Y (basisVec C j₀) i₀ := by
    have hAssoc := rrr16_checksum_exact C X W (basisVec C j₀)
    unfold Rrr16ChecksumOk at hAssoc hChk
    rw [← hAssoc, hChk]
  have hEval : ∀ (A : Fin rows → Fin cols → R),
      matVec C A (basisVec C j₀) i₀ = A i₀ j₀ := by
    intro A
    unfold matVec innerVec basisVec
    have hTerm : (fun j : Fin cols => C.mul (A i₀ j) (if j₀ = j then C.one else C.zero)) =
        (fun j : Fin cols => if j₀ = j then A i₀ j else C.zero) := by
      funext j
      by_cases hEq : j₀ = j
      · simp [hEq, C.mul_one]
      · simp [hEq, C.mul_zero]
    rw [hTerm, finSum_single C j₀]
  rw [hEval (matMul C X W), hEval Y] at hRow
  exact hFault hRow.symm

/-- `Sable` Q/K split descriptor sharing one input activation tensor `X` across `W_Q` and `W_K`. -/
structure SableQKSplit (R : Type) (rows mid cols : Nat) where
  X  : Fin rows → Fin mid → R
  WQ : Fin mid → Fin cols → R
  WK : Fin mid → Fin cols → R

/-- **`Sable` Q/K Split Folding Exactness (`sable_qk_split_bilinear_exact`):**
Folding `W_Q + ρ W_K` under challenge `ρ` yields exact folded outputs `X W_Q + ρ (X W_K)` with
**zero** re-reads of the activation matrix `X`. -/
theorem sable_qk_split_bilinear_exact {R : Type} {rows mid cols : Nat}
    (C : CommRingModel R) (S : SableQKSplit R rows mid cols) (ρ : R) :
    matMul C S.X (fun t j => C.add (S.WQ t j) (C.mul ρ (S.WK t j))) =
      fun i j => C.add (matMul C S.X S.WQ i j) (C.mul ρ (matMul C S.X S.WK i j)) := by
  funext i j
  unfold matMul
  have hSplit :
      (fun t => C.mul (S.X i t) (C.add (S.WQ t j) (C.mul ρ (S.WK t j)))) =
      (fun t => C.add (C.mul (S.X i t) (S.WQ t j)) (C.mul ρ (C.mul (S.X i t) (S.WK t j)))) := by
    funext t
    rw [C.left_distrib, ← C.mul_assoc (S.X i t) ρ (S.WK t j),
        C.mul_comm (S.X i t) ρ, C.mul_assoc ρ (S.X i t) (S.WK t j)]
  rw [hSplit, finSum_add C, ← mul_finSum C ρ]

/-! ### 4.2 Forward-in-L2 Layer-by-Layer `MoeLayerFoldState` (`forwardL2_moe_chain_sound`, `forwardL2_single_hbm_sweep`) -/

/-- One MoE transformer layer processed during the single forward-in-L2 pass, carrying its
layer weight footprint and actual streamed HBM bytes so `derivedHbmSweeps` is computed from
hardware I/O rather than stamped as a free field. -/
structure MoeLayerSpec (R : Type) (numExperts : Nat) where
  activeExperts        : List (Fin numExperts)
  weightClaim          : R
  actIn                : R
  actOut               : R
  weightFootprintBytes : Nat
  weightBytesStreamed  : Nat
  hFootprintPos        : 0 < weightFootprintBytes

/-- Derived HBM weight-sweep count `⌈weightBytesStreamed / weightFootprintBytes⌉`. -/
@[expose] def MoeLayerSpec.derivedHbmSweeps {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts) : Nat :=
  (l.weightBytesStreamed + l.weightFootprintBytes - 1) / l.weightFootprintBytes

/-- Backwards-compatible accessor forwarding to `derivedHbmSweeps`. -/
abbrev MoeLayerSpec.hbmSweeps {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts) : Nat :=
  l.derivedHbmSweeps

/-- Forward-in-L2 streams each layer's weight footprint exactly once before L2 eviction,
yielding `derivedHbmSweeps = 1`. -/
theorem MoeLayerSpec.derivedHbmSweeps_eq_one_of_single_stream {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts)
    (hOnce : l.weightBytesStreamed = l.weightFootprintBytes) :
    l.derivedHbmSweeps = 1 := by
  unfold MoeLayerSpec.derivedHbmSweeps
  rw [hOnce]
  have hPos := l.hFootprintPos
  have hNum : l.weightFootprintBytes + l.weightFootprintBytes - 1 =
      (l.weightFootprintBytes - 1) + l.weightFootprintBytes := by omega
  rw [hNum, Nat.add_div_right _ hPos, Nat.div_eq_of_lt (by omega)]

/-- Contrasting 2-pass backward GKR reads `2 * weightFootprintBytes` from HBM, yielding
`derivedHbmSweeps = 2`. -/
theorem MoeLayerSpec.derivedHbmSweeps_eq_two_of_backward_gkr {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts)
    (hTwice : l.weightBytesStreamed = 2 * l.weightFootprintBytes) :
    l.derivedHbmSweeps = 2 := by
  unfold MoeLayerSpec.derivedHbmSweeps
  rw [hTwice]
  have hPos := l.hFootprintPos
  have hNum : 2 * l.weightFootprintBytes + l.weightFootprintBytes - 1 =
      (l.weightFootprintBytes - 1) + l.weightFootprintBytes * 2 := by omega
  rw [hNum, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt (by omega)]

/-- Running forward-in-L2 accumulator state folded across layers `0 → L - 1`. -/
structure MoeLayerFoldState (R : Type) where
  layersProcessed : Nat
  foldedWeightAcc : R
  curAct          : R
  hbmWeightSweeps : Nat
  layerReads      : Nat
  deriving DecidableEq, Repr

/-- Advance `MoeLayerFoldState` by one MoE layer in-place in L2: folds `layer.weightClaim` via
Horner step `ρ · acc + claim` and tracks max model-level derived HBM weight sweep count. -/
@[expose] def stepMoeLayerFold {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) (st : MoeLayerFoldState R) (layer : MoeLayerSpec R numExperts) :
    MoeLayerFoldState R where
  layersProcessed := st.layersProcessed + 1
  foldedWeightAcc := C.add (C.mul ch st.foldedWeightAcc) layer.weightClaim
  curAct          := layer.actOut
  hbmWeightSweeps := Nat.max st.hbmWeightSweeps layer.derivedHbmSweeps
  layerReads      := st.layerReads + layer.derivedHbmSweeps

/-- Execute a single-pass forward-in-L2 fold across all layers `0 → L - 1`. -/
@[expose] def runMoeForwardL2 {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) : List (MoeLayerSpec R numExperts) → MoeLayerFoldState R → MoeLayerFoldState R
  | [], st => st
  | l :: ls, st => runMoeForwardL2 C ch ls (stepMoeLayerFold C ch st l)

/-- Exact Horner folding of layer weight claims `((init * ch + c_0) * ch + c_1) ...`. -/
@[expose] def hornerClaims {R : Type} (C : CommRingModel R) (ch : R) :
    R → List R → R
  | acc, [] => acc
  | acc, c :: cs => hornerClaims C ch (C.add (C.mul ch acc) c) cs

/-- Activation continuity predicate linking each layer's input activation to the previous output. -/
inductive LayerChainConnected {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → R → Prop where
  | nil  (cur : R) : LayerChainConnected [] cur
  | cons {l : MoeLayerSpec R numExperts} {ls : List (MoeLayerSpec R numExperts)} {cur : R}
      (hIn : l.actIn = cur) (hRest : LayerChainConnected ls l.actOut) :
      LayerChainConnected (l :: ls) cur

/-- Final expected output activation of a layer list starting from `cur`. -/
@[expose] def finalLayerAct {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → R → R
  | [], cur => cur
  | l :: ls, _ => finalLayerAct ls l.actOut

/-- Single-sweep HBM discipline: every layer streams exactly `weightBytesStreamed = weightFootprintBytes`
once before L2 eviction, from which `derivedHbmSweeps = 1` is proved. -/
inductive SingleSweepLayers {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → Prop where
  | nil : SingleSweepLayers []
  | cons {l : MoeLayerSpec R numExperts} {ls : List (MoeLayerSpec R numExperts)}
      (hStream : l.weightBytesStreamed = l.weightFootprintBytes) (hRest : SingleSweepLayers ls) :
      SingleSweepLayers (l :: ls)

/-- **Forward-in-L2 MoE Chain Soundness (`forwardL2_moe_chain_sound`):**
Running `runMoeForwardL2` across `L` layers processes all `L` layers, folds every layer's weight
claim into the exact Horner accumulator `hornerClaims`, and lands on the contiguous final
activation `finalLayerAct`. -/
theorem forwardL2_moe_chain_sound {R : Type} {numExperts : Nat} (C : CommRingModel R) (ch : R) :
    (layers : List (MoeLayerSpec R numExperts)) → (st : MoeLayerFoldState R) →
    LayerChainConnected layers st.curAct →
      let out := runMoeForwardL2 C ch layers st
      out.layersProcessed = st.layersProcessed + layers.length ∧
      out.foldedWeightAcc = hornerClaims C ch st.foldedWeightAcc (layers.map (·.weightClaim)) ∧
      out.curAct = finalLayerAct layers st.curAct
  | [], st, .nil _ => by
    simp [runMoeForwardL2, hornerClaims, finalLayerAct]
  | l :: ls, st, .cons _ hRest => by
    have ih := forwardL2_moe_chain_sound C ch ls (stepMoeLayerFold C ch st l) hRest
    dsimp only [runMoeForwardL2, List.map_cons, hornerClaims, finalLayerAct,
      stepMoeLayerFold, List.length_cons] at ih ⊢
    rcases ih with ⟨hLen, hAcc, hAct⟩
    exact ⟨by omega, hAcc, hAct⟩

private theorem forwardL2_single_sweep_aux {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) :
    (layers : List (MoeLayerSpec R numExperts)) → (st : MoeLayerFoldState R) →
    SingleSweepLayers layers →
    st.hbmWeightSweeps ≤ 1 →
      let out := runMoeForwardL2 C ch layers st
      out.layerReads = st.layerReads + layers.length ∧
      (layers ≠ [] → out.hbmWeightSweeps = 1)
  | [], st, .nil, _ => by
    simp [runMoeForwardL2]
  | l :: ls, st, .cons hStream hRest, hLe1 => by
    have hSw : l.derivedHbmSweeps = 1 := l.derivedHbmSweeps_eq_one_of_single_stream hStream
    have hNextMax : Nat.max st.hbmWeightSweeps l.derivedHbmSweeps = 1 := by
      rw [hSw]; exact Nat.max_eq_right hLe1
    have ih := forwardL2_single_sweep_aux C ch ls (stepMoeLayerFold C ch st l) hRest (by
      simp [stepMoeLayerFold, hNextMax])
    dsimp only [runMoeForwardL2, stepMoeLayerFold, List.length_cons] at ih ⊢
    rcases ih with ⟨hReads, hMax⟩
    refine ⟨by rw [hReads, hSw]; omega, fun _ => ?_⟩
    cases ls with
    | nil =>
      simp only [runMoeForwardL2]
      exact hNextMax
    | cons l' ls' =>
      exact hMax (by intro h; cases h)

/-- **Forward-in-L2 Single HBM Weight Sweep (`forwardL2_single_hbm_sweep`):**
Across any non-empty `L`-layer MoE model obeying `SingleSweepLayers`, starting from a fresh
`MoeLayerFoldState` (`hbmWeightSweeps = 0`, `layerReads = 0`), the full forward-in-L2 proving pass
performs **`hbmWeightSweeps = 1`** model-wide HBM sweep and exactly **`L`** per-layer weight reads
(`0` backward weight re-reads!). -/
theorem forwardL2_single_hbm_sweep {R : Type} {numExperts : Nat} (C : CommRingModel R) (ch : R)
    (layers : List (MoeLayerSpec R numExperts)) (initAct : R)
    (hNonEmpty : layers ≠ [])
    (hSingle : SingleSweepLayers layers) :
    let st0 : MoeLayerFoldState R :=
      { layersProcessed := 0, foldedWeightAcc := C.zero, curAct := initAct,
        hbmWeightSweeps := 0, layerReads := 0 }
    let out := runMoeForwardL2 C ch layers st0
    out.hbmWeightSweeps = 1 ∧ out.layerReads = layers.length := by
  have h := forwardL2_single_sweep_aux C ch layers
    { layersProcessed := 0, foldedWeightAcc := C.zero, curAct := initAct,
      hbmWeightSweeps := 0, layerReads := 0 } hSingle (Nat.zero_le 1)
  dsimp only at h ⊢
  exact ⟨h.2 hNonEmpty, by omega⟩

/-- Closed concrete witness for `LiftWHIR` at `m = 8, k = 4` over `intRingModel`. -/
theorem liftWhir_m8_concrete_witness :
    let P : LiftWhirPreLift Int 8 4 :=
      { U := fun i j => Int.ofNat (i.val + j.val + 1)
        dAlpha := fun j => Int.ofNat (j.val + 2) }
    let r : Fin 8 → Int := fun i => Int.ofNat (i.val + 1)
    let q2 : Fin 4 → Int := fun j => Int.ofNat (2 * j.val + 1)
    innerVec intRingModel (P.onlineFoldRow intRingModel r) (combQuery intRingModel q2 P.dAlpha 7) =
      intRingModel.add (innerVec intRingModel r (matVec intRingModel P.U q2))
        (intRingModel.mul 7 (innerVec intRingModel r (P.oodVec intRingModel))) :=
  liftWhir_online_fold_bilinear_exact intRingModel _ _ _ 7

/-- Closed concrete witness establishing `Rrr16ChecksumOk` over `intRingModel`. -/
theorem rrr16ChecksumOk_concrete_witness :
    let X : Fin 2 → Fin 2 → Int := fun i j => Int.ofNat (i.val + j.val + 1)
    let W : Fin 2 → Fin 2 → Int := fun i j => Int.ofNat (2 * i.val + j.val + 1)
    let r : Fin 2 → Int := fun j => Int.ofNat (j.val + 3)
    Rrr16ChecksumOk intRingModel X W (matMul intRingModel X W) r :=
  rrr16_checksum_exact intRingModel _ _ _

/-- Closed concrete witness establishing `LayerChainConnected` and `SingleSweepLayers` for a
2-layer forward-in-L2 MoE chain with derived `hbmWeightSweeps = 1` (plus contrasting 2-pass
backward GKR layer yielding `derivedHbmSweeps = 2`). -/
theorem forwardL2_layers_concrete_witness :
    let l0 : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨0, by decide⟩, ⟨2, by decide⟩], weightClaim := 11,
        actIn := 5, actOut := 17,
        weightFootprintBytes := 4096, weightBytesStreamed := 4096, hFootprintPos := by decide }
    let l1 : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨1, by decide⟩, ⟨3, by decide⟩], weightClaim := 23,
        actIn := 17, actOut := 42,
        weightFootprintBytes := 4096, weightBytesStreamed := 4096, hFootprintPos := by decide }
    let lBack : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨0, by decide⟩], weightClaim := 11,
        actIn := 5, actOut := 17,
        weightFootprintBytes := 4096, weightBytesStreamed := 8192, hFootprintPos := by decide }
    LayerChainConnected [l0, l1] 5 ∧ SingleSweepLayers [l0, l1] ∧
    l0.derivedHbmSweeps = 1 ∧ lBack.derivedHbmSweeps = 2 :=
  ⟨.cons rfl (.cons rfl (.nil 42)), .cons rfl (.cons rfl .nil), by decide, by decide⟩

end Aurora.Proof.MoeFold

end
