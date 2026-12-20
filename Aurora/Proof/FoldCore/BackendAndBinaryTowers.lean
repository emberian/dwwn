module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

public section

namespace Aurora.Proof.FoldCore

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `routeProofBackend`) -/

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

/-- Only the DA schedule opens before the butterfly. Pin the rates and
arities too, since well-formedness alone cannot distinguish the presets. -/
theorem presets_exact :
    binPcs = ⟨1,2,1,1,false⟩ ∧ gentleWhir = ⟨1,2,4,3,false⟩ ∧
    liftWhir = ⟨8,2,4,3,false⟩ ∧ tensorZodaStage0 = ⟨1,2,4,3,true⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each step consumes kStep bits, saturating at the singleton domain. -/
theorem foldedLog2Len_rounds (s : InterleavedCodeSchedule) (n r : Nat) :
    s.foldedLog2Len n 0 = n ∧
    s.foldedLog2Len n (r+1) = s.foldedLog2Len n r - s.kStep := by
  simp only [foldedLog2Len, Nat.zero_mul, Nat.sub_zero, Nat.succ_mul, Nat.sub_sub, and_self]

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

/-- The two floors are independent and both include equality. -/
theorem micciancioRegevHermiteGuard_iff (d k q b δ scale floor : Nat) :
    micciancioRegevHermiteGuard d k q b δ scale floor = true ↔
      floor ≤ d * k ∧ b * b * scale ≤ 4 * d * k * q * δ := by
  simp only [micciancioRegevHermiteGuard, Bool.and_eq_true, decide_eq_true_eq]

/-- Exact first accepted scaled log₂ δ₀ for the standard profile.
At twice the precision the boundary lands on an integer. -/
theorem micciancioRegevHermiteGuard_standard128_threshold (δ : Nat) :
    (micciancioRegevHermiteGuard 256 6 30 24 δ 100000 = true ↔ 313 ≤ δ) ∧
    (micciancioRegevHermiteGuard 256 6 30 24 δ 200000 = true ↔ 625 ≤ δ) := by
  simp only [micciancioRegevHermiteGuard_iff, minDimRankStandard128]
  omega

/-- Micciancio–Regev guard admits `Standard128` (`d = 256, k = 6, d*k = 1536 ≥ 1336`) and
refuses toy `d = 64, k = 2` (`d*k = 128 < 1336`). -/
theorem micciancioRegevHermiteGuard_standard128_witness :
    micciancioRegevHermiteGuard 256 6 30 24 450 100000 = true ∧
    micciancioRegevHermiteGuard 64 2 30 24 450 100000 = false := by
  decide

/-! ## Standardized Binary Towers (`SoA3_GF2_192`, Zero-Const-CLMUL `GF2_256`, `GF2_192x2`) & `BitZ` Moduli -/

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
