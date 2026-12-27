module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Core.ScalarWidth

public section

namespace Aurora.Core.CostModel

/-! ## 1. Symbolic Cost Expression AST (`CostExpr`) & Total Evaluator -/

/-- Symbolic first-principles cost expression AST evaluated identically in Lean and in the
interactive `auroradoc` browser workbench (zero hand-duplicated JS formulas). -/
inductive CostExpr where
  | const    (v : Nat)
  | param    (name : String)
  | add      (a b : CostExpr)
  | mul      (a b : CostExpr)
  | sub      (a b : CostExpr)
  | divCeil  (a b : CostExpr)
  | pow2     (e : CostExpr)
  | log2Ceil (a : CostExpr)
  | max      (a b : CostExpr)
  | ifLt     (lhs rhs thenE elseE : CostExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Structurally recursive helper computing `⌈log₂ n⌉` for `n > 1` (and `0` for `n ≤ 1`)
using explicit bit-width fuel (`0` `WellFounded.fix`, `0 Classical.choice`). -/
@[expose] def log2CeilFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    if cur ≤ 1 then acc
    else log2CeilFuel fuel ((cur + 1) / 2) (acc + 1)

/-- Total ceiling base-2 logarithm `⌈log₂ n⌉` (exact up to `2^64`). -/
@[expose] def natLog2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 0 else log2CeilFuel 64 n 0

/-- Total saturating ceiling division `⌈a / b⌉` (`0` when `b = 0`). -/
@[expose] def natDivCeil (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

/-- Total power-of-two helper capped at exponent `60` to prevent runaway allocations. -/
@[expose] def natPow2Capped (e : Nat) : Nat :=
  let clamped := if e ≤ 60 then e else 60
  Nat.pow 2 clamped

namespace CostExpr

/-- Total evaluator mapping symbolic `CostExpr` to `Nat` under a parameter assignment `env`. -/
@[expose] def eval (env : String → Nat) : CostExpr → Nat
  | .const v => v
  | .param name => env name
  | .add a b => eval env a + eval env b
  | .mul a b => eval env a * eval env b
  | .sub a b => eval env a - eval env b
  | .divCeil a b => natDivCeil (eval env a) (eval env b)
  | .pow2 e => natPow2Capped (eval env e)
  | .log2Ceil a => natLog2Ceil (eval env a)
  | .max a b =>
    let va := eval env a
    let vb := eval env b
    if va ≤ vb then vb else va
  | .ifLt lhs rhs thenE elseE =>
    if eval env lhs < eval env rhs then eval env thenE else eval env elseE

end CostExpr

/-! ## 2. Four-Tier Typed Cost Records & Hardware Roofline Profiles -/

/-- Epistemic status of a problem-level information-theoretic / complexity lower bound `L_problem`. -/
inductive BoundStatus where
  | known
  | open
  deriving DecidableEq, Repr, Inhabited

namespace BoundStatus

@[expose] def toTag : BoundStatus → String
  | .known => "known"
  | .open  => "open"

end BoundStatus

/-- Provenance tag for `C_impl` empirical or target numbers. Historical numbers from prior
repositories are explicitly quarantined under `.historicalUnauditedDww`. -/
inductive ImplProvenance where
  | measuredAurora
  | externalPublished
  | targetBudget
  | historicalUnauditedDww
  deriving DecidableEq, Repr, Inhabited

namespace ImplProvenance

@[expose] def toTag : ImplProvenance → String
  | .measuredAurora         => "measured_aurora"
  | .externalPublished      => "external_published"
  | .targetBudget           => "target_budget"
  | .historicalUnauditedDww => "historical_unaudited_dww"

end ImplProvenance

/-- Interactive slider parameter specification exported to `auroradoc`. -/
structure ParamSpec where
  name       : String
  label      : String
  unit       : String
  minVal     : Nat
  maxVal     : Nat
  defaultVal : Nat
  step       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Hardware or chain-VM roofline profile grounding wall-clock, memory-bandwidth, and gas/CU floors. -/
structure HardwareProfile where
  id                 : String
  label              : String
  category           : String
  dramBandwidthGBs   : Nat
  l2SramBandwidthGBs : Nat
  clmulGops          : Nat
  primeMulGops       : Nat
  hashMBs            : Nat
  gasOrCuLimit       : Nat
  clmulGasOrCuCost   : Nat
  hashGasOrCuCost    : Nat
  notes              : String
  deriving DecidableEq, Repr, Inhabited

/-- Tier 1 (`L_problem`): problem-level lower bound (explicitly marking `"known"` vs `"open"`). -/
structure LowerBoundSpec where
  status        : BoundStatus
  statement     : String
  ioBytesMin    : CostExpr
  ringOpsMin    : CostExpr
  proofBytesMin : CostExpr
  notes         : String
  deriving DecidableEq, Repr, Inhabited

/-- Tier 2 (`F_clear`): unverified cleartext execution baseline (native ops + irreducible memory traffic). -/
structure ClearBaselineSpec where
  nativeOps         : CostExpr
  memBytesReadWrite : CostExpr
  description       : String
  deriving DecidableEq, Repr, Inhabited

/-- Tier 3 (`C_theory`): typed straight-line proof-system resource vector over `CostExpr`. -/
structure TheoryCostVector where
  baseMuls           : CostExpr
  extMuls            : CostExpr
  spongeBlocks       : CostExpr
  committedBits      : CostExpr
  llcDramSweepBytes  : CostExpr
  /-- Optional full-receipt traffic when one sweep covers only part of a window. -/
  windowDramBytes    : Option CostExpr := none
  randomTableTouches : CostExpr
  proofBytes         : CostExpr
  verifierMuls       : CostExpr
  verifierHashes     : CostExpr
  rbrErrorLog2       : CostExpr
  deriving DecidableEq, Repr, Inhabited

/-- Tier 4 (`C_impl`): provenance-tagged empirical, external, target, or quarantined historical
implementation record separating `workSlop` (algorithmic work inflation over `C_theory`, in milli-×)
from `perOpSlop` (microarchitectural per-op overhead over hardware roofline, in milli-×). -/
structure ImplRecord where
  provenance          : ImplProvenance
  label               : String
  hardwareId          : String
  workSlopRatioMilli  : Nat
  perOpSlopRatioMilli : Nat
  wallUs              : Nat
  proofBytes          : Nat
  notes               : String
  deriving DecidableEq, Repr, Inhabited

/-- Cryptographic PCS / proof-system family classification for multi-family crypto-agility. -/
inductive PcsFamilyKind where
  | clearSlbc
  | voleInTheHead
  | hashCodewordBcs
  | akitaWhiteoutModuleSis
  | payPerSupportAjtai
  | coLatticeThresholdMpc
  deriving DecidableEq, Repr, Inhabited

namespace PcsFamilyKind

@[expose] def toTag : PcsFamilyKind → String
  | .clearSlbc              => "clear_slbc"
  | .voleInTheHead          => "vole_in_the_head"
  | .hashCodewordBcs        => "hash_codeword_bcs"
  | .akitaWhiteoutModuleSis => "akita_whiteout_module_sis"
  | .payPerSupportAjtai     => "pay_per_support_ajtai"
  | .coLatticeThresholdMpc  => "co_lattice_threshold_mpc"

end PcsFamilyKind

/-- Cryptographic security assumption stratum for a workload's PCS / folding backend. -/
inductive AssumptionKind where
  | unconditionalClear
  | romSpongeVole
  | qromSpongeCodeword
  | moduleSisRankGe2
  deriving DecidableEq, Repr, Inhabited

namespace AssumptionKind

@[expose] def toTag : AssumptionKind → String
  | .unconditionalClear => "unconditional_clear"
  | .romSpongeVole      => "rom_sponge_vole"
  | .qromSpongeCodeword => "qrom_sponge_codeword"
  | .moduleSisRankGe2   => "module_sis_rank_ge_2"

end AssumptionKind

/-- Witness extraction paradigm matching the workload's PCS family. -/
inductive ExtractorKind where
  | directWitness
  | straightLineVole
  | straightLineBcsQrom
  | algebraicModuleSisNorm
  deriving DecidableEq, Repr, Inhabited

namespace ExtractorKind

@[expose] def toTag : ExtractorKind → String
  | .directWitness          => "direct_witness"
  | .straightLineVole       => "straight_line_vole"
  | .straightLineBcsQrom    => "straight_line_bcs_qrom"
  | .algebraicModuleSisNorm => "algebraic_module_sis_norm"

end ExtractorKind

/-- Complete 4-tier parametric workload specification. -/
structure WorkloadSpec where
  id         : String
  title      : String
  summary    : String
  regime     : String
  pcsFamily  : PcsFamilyKind := .hashCodewordBcs
  assumption : AssumptionKind := .qromSpongeCodeword
  extractor  : ExtractorKind := .straightLineBcsQrom
  params     : List ParamSpec
  lProblem   : LowerBoundSpec
  fClear     : ClearBaselineSpec
  cTheory    : TheoryCostVector
  cImpls     : List ImplRecord
  deriving DecidableEq, Repr, Inhabited

/-- Build default parameter environment from a `WorkloadSpec`'s `ParamSpec` list. -/
@[expose] def defaultEnvOf (params : List ParamSpec) : String → Nat :=
  fun q =>
    match params.find? (fun p => p.name == q) with
    | some p => p.defaultVal
    | none => 0

/-- Symbolic minimum `min(a, b)` encoded via `CostExpr.ifLt` (100% browser-compatible AST). -/
@[expose] def minCost (a b : CostExpr) : CostExpr :=
  CostExpr.ifLt a b a b

/-! ## 3. Seven Named Hardware & Chain-VM Roofline Profiles -/

/-- Hypothetical accelerator bandwidth budget, in decimal GB/s.
Zeroes mark unmodelled resources. No throughput measurement is implied. -/
@[expose] def pastHbm3e : HardwareProfile :=
  { id := "PAST_HBM3e_8TBps"
    label := "PAST HBM3e accelerator (8 TB/s, DRAM only)"
    category := "dram_only"
    dramBandwidthGBs := 8000
    l2SramBandwidthGBs := 0
    clmulGops := 0
    primeMulGops := 0
    hashMBs := 0
    gasOrCuLimit := 0
    clmulGasOrCuCost := 0
    hashGasOrCuCost := 0
    notes := "Peak streaming budget for a hypothetical accelerator. Compute, SRAM and hashing are unpriced." }

@[expose] def hardwareProfiles : List HardwareProfile :=
  [ { id                 := "M4Max1T"
      label              := "Apple M4 Max (1T P-core)"
      category           := "cpu"
      dramBandwidthGBs   := 65
      l2SramBandwidthGBs := 1400
      clmulGops          := 1
      primeMulGops       := 1
      hashMBs            := 2600
      gasOrCuLimit       := 0
      clmulGasOrCuCost   := 0
      hashGasOrCuCost    := 0
      notes              := "Single P-core streaming DRAM bandwidth (~65 GB/s; full-SoC multi-core is 546 GB/s) with PMULL 128-bit carryless multiply." }
  , { id                 := "Zen5_1T"
      label              := "AMD Zen 5 (1T core, AVX-512 VPCLMUL/GFNI)"
      category           := "cpu"
      dramBandwidthGBs   := 60
      l2SramBandwidthGBs := 960
      clmulGops          := 1
      primeMulGops       := 1
      hashMBs            := 3200
      gasOrCuLimit       := 0
      clmulGasOrCuCost   := 0
      hashGasOrCuCost    := 0
      notes              := "Single Zen 5 thread (0.25 Gop/s scalar Ext3 GF(2^192) = 4.0 ns/mul across 6 CLMULs; 1 raw 128b VPCLMULQDQ Gop/s/core)." }
  , { id                 := "RX6750XT_RADV"
      label              := "AMD RX 6750 XT (RADV Vulkan compute)"
      category           := "gpu"
      dramBandwidthGBs   := 432
      l2SramBandwidthGBs := 2800
      clmulGops          := 85
      primeMulGops       := 220
      hashMBs            := 18000
      gasOrCuLimit       := 0
      clmulGasOrCuCost   := 0
      hashGasOrCuCost    := 0
      notes              := "RDNA2 GPU with 96 MiB Infinity Cache; binary field mul uses bit-sliced ALU kernels." }
  , pastHbm3e
  , { id                 := "SolanaSbfV3"
      label              := "Solana SBF v3 (1.4M CU tx limit)"
      category           := "chain_vm"
      dramBandwidthGBs   := 0
      l2SramBandwidthGBs := 0
      clmulGops          := 0
      primeMulGops       := 0
      hashMBs            := 0
      gasOrCuLimit       := 1400000
      clmulGasOrCuCost   := 45
      hashGasOrCuCost    := 133
      notes              := "Solana BPF v3 compute-unit budget (1.4M CU/tx); sol_keccak256 syscall (~133 CU/block) vs emulated GF(2^192)." }
  , { id                 := "CancunEvm"
      label              := "Ethereum Cancun EVM (30M gas block)"
      category           := "chain_vm"
      dramBandwidthGBs   := 0
      l2SramBandwidthGBs := 0
      clmulGops          := 0
      primeMulGops       := 0
      hashMBs            := 0
      gasOrCuLimit       := 30000000
      clmulGasOrCuCost   := 585
      hashGasOrCuCost    := 42
      notes              := "Cancun EVM emulated GF(2^192) costs ~585 gas/mul without native binary-field opcode; 1-tree PrefixBinPcs verifier targets <1.38M gas." }
  , { id                 := "Eip8288Draft"
      label              := "EVM + EIP-8288 Draft (MULFIELD opcode)"
      category           := "chain_vm"
      dramBandwidthGBs   := 0
      l2SramBandwidthGBs := 0
      clmulGops          := 0
      primeMulGops       := 0
      hashMBs            := 0
      gasOrCuLimit       := 30000000
      clmulGasOrCuCost   := 8
      hashGasOrCuCost    := 42
      notes              := "Draft EIP-8288 native carryless MULFIELD pricing eliminating ~73x emulated binary-field gas tax." }
  ]

/-! ## 4. Nine Flagship Parametric Workload Specifications -/

/-- Workload 1: Shielded spend (`shielded_d16_spend`) over `GF(2^192)` `BinPcs` + `SealC` + `BitZ`. -/
@[expose] def workloadShieldedD16Spend : WorkloadSpec :=
  let pDepth   := CostExpr.param "merkleDepth"
  let pNotes   := CostExpr.param "ioNotes"
  let pBits    := CostExpr.param "fieldBits"
  let pQueries := CostExpr.param "queries"
  let hashPerNote := CostExpr.mul pDepth (CostExpr.const 2)
  let totalHashes := CostExpr.mul pNotes (CostExpr.add hashPerNote (CostExpr.const 4))
  let witnessBits := CostExpr.mul totalHashes (CostExpr.const 2048)
  let logRows     := CostExpr.log2Ceil (CostExpr.max (CostExpr.const 64) witnessBits)
  let foldBits    := CostExpr.sub pBits (CostExpr.add logRows (CostExpr.const 8))
  let queryBits   := pQueries
  let rbrBits     := minCost foldBits queryBits
  { id      := "shielded_d16_spend"
    title   := "Depth-16 Shielded Spend"
    summary := "2-in/2-out shielded spend proving Merkle inclusion, nullifier derivation, and 64-bit value conservation via BinPcs(GF(2^192)) + SealC + BitZ."
    regime  := "GF(2^192) BinPcs + SealC + BitZ"
    params  :=
      [ { name := "merkleDepth", label := "Merkle tree depth", unit := "levels",
          minVal := 8, maxVal := 32, defaultVal := 16, step := 2 }
      , { name := "ioNotes", label := "Input/output notes", unit := "notes",
          minVal := 1, maxVal := 8, defaultVal := 2, step := 1 }
      , { name := "fieldBits", label := "Extension field width", unit := "bits",
          minVal := 128, maxVal := 256, defaultVal := 192, step := 64 }
      , { name := "queries", label := "PCS proximity queries", unit := "queries",
          minVal := 64, maxVal := 256, defaultVal := 128, step := 16 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Lower bound for SNARK prover work is open; I/O lower bound requires hashing all note openings and reading ≥1 Merkle path per note."
        ioBytesMin    := CostExpr.mul pNotes (CostExpr.mul pDepth (CostExpr.const 64))
        ringOpsMin    := CostExpr.mul totalHashes (CostExpr.const 192)
        proofBytesMin := CostExpr.mul pQueries (CostExpr.const 128)
        notes         := "Information-theoretic I/O floor is exact; algebraic SNARK lower bound remains open." }
    fClear :=
      { nativeOps         := CostExpr.mul totalHashes (CostExpr.const 240)
        memBytesReadWrite := CostExpr.mul pNotes (CostExpr.mul pDepth (CostExpr.const 128))
        description       := "Plaintext Merkle path verification + nullifier hash + 64-bit balance sum." }
    cTheory :=
      { baseMuls           := CostExpr.mul witnessBits (CostExpr.const 2)
        extMuls            := CostExpr.mul totalHashes (CostExpr.const 512)
        spongeBlocks       := CostExpr.add (CostExpr.mul totalHashes (CostExpr.const 4)) (CostExpr.mul pQueries (CostExpr.const 6))
        committedBits      := CostExpr.mul witnessBits (CostExpr.const 4)
        llcDramSweepBytes  := CostExpr.divCeil witnessBits (CostExpr.const 8)
        randomTableTouches := CostExpr.mul pQueries (CostExpr.const 8)
        proofBytes         := CostExpr.add (CostExpr.mul pQueries (CostExpr.const 256)) (CostExpr.mul logRows (CostExpr.const 192))
        verifierMuls       := CostExpr.add (CostExpr.mul logRows (CostExpr.const 32)) (CostExpr.mul pQueries (CostExpr.const 16))
        verifierHashes     := CostExpr.mul pQueries (CostExpr.add logRows (CostExpr.const 4))
        rbrErrorLog2       := rbrBits }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aurora BinPcs(GF(2^192)) 1T target"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1250
          perOpSlopRatioMilli := 1400
          wallUs              := 18500
          proofBytes          := 44000
          notes               := "Target design budget (not yet measured on Aurora Rust/Lean prover)." }
      , { provenance          := .historicalUnauditedDww
          label               := "Historical dww pool spend snapshot (quarantined)"
          hardwareId          := "M4Max1T"
          workSlopRatioMilli  := 3100
          perOpSlopRatioMilli := 2200
          wallUs              := 62000
          proofBytes          := 78000
          notes               := "Quarantined legacy workshop measurement prior to GF(2^192) & SealC refactor." }
      ] }

/-- Workload 2: Whole-slot Solana receipt (`solana_whole_slot_804tx`). -/
@[expose] def workloadSolanaWholeSlot : WorkloadSpec :=
  let pTx     := CostExpr.param "numTx"
  let pCu     := CostExpr.param "cuPerTx"
  let pAccts  := CostExpr.param "accountsTouched"
  let pPhases := CostExpr.param "foldingPhases"
  let totalSteps := CostExpr.mul pTx pCu
  let acctBytes  := CostExpr.mul pAccts (CostExpr.const 256)
  let logSteps   := CostExpr.log2Ceil (CostExpr.max (CostExpr.const 1024) totalSteps)
  let foldBits   := CostExpr.sub (CostExpr.const 192) (CostExpr.add logSteps (CostExpr.const 12))
  let queryBits  := CostExpr.const 144
  { id      := "solana_whole_slot_804tx"
    title   := "Solana Whole-Slot Receipt (804 Tx)"
    summary := "Full slot bank-hash fold, BLAKE3/Keccak account updates, sBPF execution trace, and Alpenglow finality cert folded via CWYZ26 + Twist."
    regime  := "GF(2^192) BinPcs + CWYZ26 + Twist"
    params  :=
      [ { name := "numTx", label := "Transactions in slot", unit := "tx",
          minVal := 100, maxVal := 4000, defaultVal := 804, step := 50 }
      , { name := "cuPerTx", label := "Average sBPF steps / tx", unit := "steps",
          minVal := 2000, maxVal := 200000, defaultVal := 15000, step := 1000 }
      , { name := "accountsTouched", label := "Accounts read/written", unit := "accts",
          minVal := 500, maxVal := 20000, defaultVal := 4800, step := 200 }
      , { name := "foldingPhases", label := "CWYZ26 staggered folding phases", unit := "phases",
          minVal := 1, maxVal := 16, defaultVal := 4, step := 1 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Must read every touched account delta and execute all sBPF state transitions; proving lower bound is open."
        ioBytesMin    := acctBytes
        ringOpsMin    := totalSteps
        proofBytesMin := CostExpr.mul pPhases (CostExpr.const 8192)
        notes         := "Clear replay I/O floor scales with accountsTouched; succinct proof size floor is polylog in totalSteps." }
    fClear :=
      { nativeOps         := CostExpr.mul totalSteps (CostExpr.const 4)
        memBytesReadWrite := CostExpr.add acctBytes (CostExpr.mul totalSteps (CostExpr.const 8))
        description       := "Native Agave/Firedancer slot replay + lattice/bank hash." }
    cTheory :=
      { baseMuls           := CostExpr.mul totalSteps (CostExpr.const 6)
        extMuls            := CostExpr.add (CostExpr.mul totalSteps (CostExpr.const 2)) (CostExpr.mul pAccts (CostExpr.const 128))
        spongeBlocks       := CostExpr.add (CostExpr.mul pAccts (CostExpr.const 16)) (CostExpr.mul pPhases (CostExpr.const 2048))
        committedBits      := CostExpr.mul totalSteps (CostExpr.const 128)
        llcDramSweepBytes  := CostExpr.mul totalSteps (CostExpr.const 32)
        randomTableTouches := CostExpr.mul pPhases (CostExpr.const 1024)
        proofBytes         := CostExpr.add (CostExpr.const 48000) (CostExpr.mul pPhases (CostExpr.const 6144))
        verifierMuls       := CostExpr.mul logSteps (CostExpr.mul pPhases (CostExpr.const 48))
        verifierHashes     := CostExpr.mul pPhases (CostExpr.mul logSteps (CostExpr.const 64))
        rbrErrorLog2       := minCost foldBits queryBits }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aurora CWYZ26 + Twist whole-slot target (GPU)"
          hardwareId          := "RX6750XT_RADV"
          workSlopRatioMilli  := 1350
          perOpSlopRatioMilli := 1600
          wallUs              := 420000
          proofBytes          := 74000
          notes               := "Target single-slot proof budget (< 400-500 ms slot cadence); not yet measured in Aurora." }
      , { provenance          := .historicalUnauditedDww
          label               := "Historical dww slot-receipt prototype (quarantined)"
          hardwareId          := "M4Max1T"
          workSlopRatioMilli  := 2800
          perOpSlopRatioMilli := 2600
          wallUs              := 2900000
          proofBytes          := 132000
          notes               := "Quarantined historical measurement before Twist/CWYZ26 consolidation." }
      ] }

/-- Expected union, rounded up to whole experts. Each token independently selects
a uniform eight-element subset of 256. Subtracting the floor of the unseen
count implements the ceiling without any intermediate floating-point rounding. -/
@[expose] def expectedActiveRoutedExperts (batchB : Nat) : Nat :=
  256 - 256 * 31 ^ batchB / 32 ^ batchB

theorem expectedActiveRoutedExperts_monotone_and_bounded :
    expectedActiveRoutedExperts 1 = 8 ∧
    (∀ b, expectedActiveRoutedExperts b ≤ expectedActiveRoutedExperts (b + 1)) ∧
    (∀ b, expectedActiveRoutedExperts b ≤ 256) := by
  refine ⟨rfl, ?_, fun _ => Nat.sub_le _ _⟩
  intro b
  apply Nat.sub_le_sub_left
  rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (show 31 ≤ 32 by decide)))
    (Nat.le_of_eq (Nat.mul_div_mul_right _ _ (by decide : 0 < 32)))

/-- The ceiling reaches 256 at B=175, so the browser needs only a finite table. -/
theorem expectedActiveRoutedExperts_saturated (b : Nat) (h : 175 ≤ b) :
    expectedActiveRoutedExperts b = 256 := by
  obtain ⟨_, step, bound⟩ := expectedActiveRoutedExperts_monotone_and_bounded
  induction h with
  | refl => decide
  | @step b _ ih => exact Nat.le_antisymm (bound _) (ih ▸ step b)

theorem expectedActiveRoutedExperts_landmarks :
    [0, 1, 8, 16, 32, 64, 128, 174, 175, 256].map expectedActiveRoutedExperts =
    [0, 8, 58, 102, 164, 223, 252, 255, 256, 256] := by decide

/-- Lower a finite table into existing comparisons. The compiler computes
each leaf in Nat, so the JSON evaluator never sees a power exceeding 2^53. -/
@[expose] def CostExpr.tabulate (f : Nat → Nat) (x : CostExpr) (lo : Nat) : Nat → CostExpr
  | 0 => .const (f lo)
  | depth + 1 =>
    let mid := lo + 2 ^ depth
    .ifLt x (.const mid) (tabulate f x lo depth) (tabulate f x mid depth)

theorem CostExpr.eval_tabulate (env : String → Nat) (f : Nat → Nat) (x : CostExpr)
    (lo depth : Nat) (hl : lo ≤ x.eval env) (hu : x.eval env < lo + 2 ^ depth) :
    (tabulate f x lo depth).eval env = f (x.eval env) := by
  induction depth generalizing lo with
  | zero =>
    have he : x.eval env = lo := Nat.le_antisymm (Nat.le_of_lt_add_one hu) hl
    rw [tabulate, eval, he]
  | succ depth ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hu
    change (if x.eval env < lo + 2 ^ depth then (tabulate f x lo depth).eval env
      else (tabulate f x (lo + 2 ^ depth) depth).eval env) = _
    split
    · exact ih lo hl ‹_›
    · rename_i h
      rw [← Nat.add_assoc] at hu
      exact ih _ (Nat.le_of_not_gt h) hu

/-- Eight comparisons over a balanced table. Inputs outside it saturate. -/
@[expose] def CostExpr.routedExperts (batch : CostExpr) : CostExpr :=
  .ifLt batch (.const 256) (tabulate expectedActiveRoutedExperts batch 0 8) (.const 256)

theorem CostExpr.eval_routedExperts (env : String → Nat) (batch : CostExpr) :
    (routedExperts batch).eval env = expectedActiveRoutedExperts (batch.eval env) := by
  change (if batch.eval env < 256 then (tabulate expectedActiveRoutedExperts batch 0 8).eval env
    else 256) = _
  split
  · exact eval_tabulate env _ batch 0 8 (Nat.zero_le _) ‹_›
  · rename_i h
    exact (expectedActiveRoutedExperts_saturated _
      (Nat.le_trans (by decide : 175 ≤ 256) (Nat.le_of_not_gt h))).symm

/-- The 40-layer text model visits these coefficients once per dispatch.
Count the shared expert and gate, both attention types including the QSA
indexer, hyper-connections, PLE projections and the full vocabulary head. -/
@[expose] def qwen4FixedMatrices : Nat :=
  40 * 3 * 2048 * 512 + 40 * 2048 * 257 +
  30 * 2048 * (8192 + 4096 + 4096 + 64) +
  10 * 2048 * (8192 + 512 + 512 + 4096 + 640) +
  81 * 2 * 8192 * 256 + 80 * 8192 * 4 +
  2048 * (8192 + 2048) + 248320 * 2048

/-- Scale blocks across 40 layers for one routed choice per layer. -/
@[expose] def qwen4BlocksPerChoice : Nat := 40 * 3 * 2048 * 512 / 32

/-- Beyond the matrix ledger include the 30 depthwise width-four GDN
convolutions, densely packed across 8192 channels. The optional active
weight floor models additional shared weights while preserving all routes. -/
@[expose] def qwen4FixedBlocks : CostExpr :=
  .max (.const ((qwen4FixedMatrices + 30 * 8192 * 4) / 32))
    (.sub (.mul (.param "activeParamsM") (.const 31250)) (.const (8 * qwen4BlocksPerChoice)))

/-- Three projections per routed expert, at all 40 layers. -/
@[expose] def qwen4RoutedBlocks (batch : CostExpr) : CostExpr :=
  .mul (.const qwen4BlocksPerChoice) (.routedExperts batch)

/-- One dispatch of the proof-side weight stream. This compares packing
*every* coefficient with expanding *every* coefficient to 24 bytes. -/
@[expose] def qwen4WeightSweep (batch : CostExpr) : CostExpr :=
  .mul (.ifLt (.param "usePacked4BitSvo") (.const 1) (.const 768) (.const 17))
    (.add qwen4FixedBlocks (qwen4RoutedBlocks batch))

/-- Opening payload rate of Keccak-384, as in `framed384Bytes`.
The 13-word rate for Merkle openings differs from the transcript rate. -/
@[expose] def qwen4OpeningRateBytes : Nat := 13 * 8

/-- Workload 3 models W successive dispatches of K proposals from B streams.
S is the visible context per query, held fixed for this scenario. Assume
independent routes, cold weights per dispatch, and a recurrent spill at
each position. The clear path keeps fixed weights in BF16 and packs routes.
The proof path compares uniform codecs and charges one opening per receipt. -/
@[expose] def workloadQwen4Mxfp4Moe : WorkloadSpec :=
  let batch := CostExpr.param "tokenBatch"
  let proposals := CostExpr.max (.const 1) (.param "proposalTokens")
  let steps := CostExpr.max (.const 1) (.param "receiptSteps")
  let context := CostExpr.param "contextTokens"
  let dispatch := CostExpr.mul batch proposals
  let positions := CostExpr.mul dispatch steps
  -- floor(S/4), including only complete groups, with saturating subtraction.
  let groups := CostExpr.divCeil (.sub context (.const 3)) (.const 4)
  let gdnCells := 30 * 32 * 128 * 128
  let gdnStateBytes := CostExpr.mul positions (.const (2 * gdnCells * 4))
  let qsaCandidates := CostExpr.mul positions (.mul (.const 10) groups)
  let qsaIndexBytes := CostExpr.mul qsaCandidates (.const (128 * 2))
  let stateAndIndex := CostExpr.add gdnStateBytes qsaIndexBytes
  let clearWeights := CostExpr.add (.mul (.const 64) qwen4FixedBlocks)
    (.mul (.const 17) (qwen4RoutedBlocks dispatch))
  let opening := CostExpr.const 3540000000
  let windowBytes := CostExpr.add (.mul steps (qwen4WeightSweep dispatch)) (.add stateAndIndex opening)
  let activeBlocks := CostExpr.add qwen4FixedBlocks (.const (8 * qwen4BlocksPerChoice))
  let activeWeights := CostExpr.mul activeBlocks (.const 32)
  let logWeights := CostExpr.log2Ceil activeWeights
  let weightMacs := CostExpr.mul positions activeWeights
  let qsaMacs := CostExpr.mul qsaCandidates (.const (4 * 128))
  -- Decay, three multiply-adds per state cell, then residual and beta per value.
  let gdnOps := CostExpr.mul positions (.const (7 * gdnCells + 2 * 30 * 32 * 128))
  let packedExtMuls := CostExpr.mul positions
    (.add activeBlocks (.mul logWeights (.const (40 * 4096))))
  let foldBits := CostExpr.sub (.const 192) (.add logWeights (.const 10))
  { id      := "qwen4_35b_a3b_mxfp4_moe"
    title   := "Qwen4 35B-A3B MXFP4 MoE Forward Pass"
    summary := "Each dispatch shares fixed weights across B × K queries. Routed traffic uses the ceiling of the expected union of independent top-eight selections. W counts dispatches per receipt."
    regime  := "MXFP4+E8M0 EinSumcheck + Batched-Window GentleWHIR (k=4, d=3) + LiftWHIR"
    params  :=
      [ { name := "tokenBatch", label := "Independent streams B", unit := "streams",
          minVal := 1, maxVal := 256, defaultVal := 1, step := 1 }
      , { name := "proposalTokens", label := "Proposals K per stream and dispatch", unit := "tokens",
          minVal := 1, maxVal := 16, defaultVal := 1, step := 1 }
      , { name := "receiptSteps", label := "Dispatches W per receipt", unit := "steps",
          minVal := 1, maxVal := 256, defaultVal := 1, step := 1 }
      , { name := "contextTokens", label := "Visible context S per query", unit := "tokens",
          minVal := 0, maxVal := 131072, defaultVal := 32768, step := 2048 }
      , { name := "activeParamsM", label := "Optional active weight floor (0 uses model shapes)", unit := "M params",
          minVal := 0, maxVal := 8000, defaultVal := 0, step := 250 }
      , { name := "usePacked4BitSvo", label := "Proof weights (1 packed, 0 expanded)", unit := "mode",
          minVal := 0, maxVal := 1, defaultVal := 1, step := 1 }
      ]
    lProblem :=
      { status        := .open
        statement     := "The cold-stream scenario estimates traffic. A tight inference lower bound remains open."
        ioBytesMin    := .mul (.const 17) activeBlocks
        ringOpsMin    := .const 0
        proofBytesMin := .const 0
        notes         := "One active set of packed weights is a conditional floor for a nonempty cold start. Repeated routes can reduce traffic below the expected union." }
    fClear :=
      { nativeOps         := .add (.mul (.const 2) (.add weightMacs qsaMacs)) gdnOps
        memBytesReadWrite := .add (.mul steps clearWeights) stateAndIndex
        description       := "Mixed BF16 fixed and MXFP4 routed weights, FP32 GDN state read and write, BF16 QSA key scan. Excludes attention values, activations and sampling." }
    cTheory :=
      { baseMuls           := .add weightMacs qsaMacs
        extMuls            := .ifLt (.param "usePacked4BitSvo") (.const 1) weightMacs packedExtMuls
        spongeBlocks       := .add (.const (40 * 128)) (.divCeil opening (.const qwen4OpeningRateBytes))
        committedBits      := .mul positions (.const (40 * 262144))
        llcDramSweepBytes  := qwen4WeightSweep dispatch
        windowDramBytes    := some windowBytes
        randomTableTouches := .add (.mul positions (.const (40 * 256))) qsaCandidates
        proofBytes         := .const (36864 + 40 * 384)
        verifierMuls       := .mul logWeights (.const (40 * 24))
        verifierHashes     := .const (40 * 160)
        rbrErrorLog2       := minCost foldBits (.const 144) }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Packed receipt target at B=64, K=W=1"
          hardwareId          := pastHbm3e.id
          workSlopRatioMilli  := 1220
          perOpSlopRatioMilli := 1250
          wallUs              := 4350
          proofBytes          := 52224
          notes               := "4.35 ms per receipt at the default context and weight floor. Peak DRAM covers the modelled traffic. Compute and hash throughput remain open." }
      , { provenance          := .targetBudget
          label               := "Expanded 24-byte proof weights at B=64, K=W=1"
          hardwareId          := "M4Max1T"
          workSlopRatioMilli  := 45176
          perOpSlopRatioMilli := 1500
          wallUs              := 198000
          proofBytes          := 145000
          notes               := "Illustrative per-token budget. The 768/17 factor compares weight bytes only." }
      ] }

/-! Constructive sanity and roofline theorems -/

/-- Symmetry of symbolic `CostExpr.max` under every environment `env`. -/
theorem costExpr_eval_max_comm (env : String → Nat) (a b : CostExpr) :
    CostExpr.eval env (.max a b) = CostExpr.eval env (.max b a) := by
  simp only [CostExpr.eval]
  by_cases h1 : CostExpr.eval env a ≤ CostExpr.eval env b
  · by_cases h2 : CostExpr.eval env b ≤ CostExpr.eval env a
    · simp only [h1, h2, ↓reduceIte]
      exact Nat.le_antisymm h2 h1
    · simp only [h1, h2, ↓reduceIte]
  · have h2 : CostExpr.eval env b ≤ CostExpr.eval env a := Nat.le_of_lt (Nat.lt_of_not_le h1)
    simp only [h1, h2, ↓reduceIte]

/-- `minCost a b` is always bounded above by `b` under every parameter assignment `env`. -/
theorem costExpr_eval_minCost_le_right (env : String → Nat) (a b : CostExpr) :
    CostExpr.eval env (minCost a b) ≤ CostExpr.eval env b := by
  simp only [minCost, CostExpr.eval]
  exact if h : CostExpr.eval env a < CostExpr.eval env b then
    by simp only [h, ↓reduceIte]; exact Nat.le_of_lt h
  else
    by simp only [h, ↓reduceIte]; exact Nat.le_refl _

/-- **Shielded-Spend Single-Query RBR Collapse Guard (`shieldedSpend_single_query_rbr_collapse`):**
With `rbrErrorLog2 = min(foldBits, queryBits)`, setting `queries = 1` collapses `rbrErrorLog2` to
at most `1` bit under **every** assignment of `merkleDepth`, `ioNotes`, and `fieldBits` (never
falsely reporting `167` bits of security from `1` query). -/
theorem shieldedSpend_single_query_rbr_collapse (env : String → Nat)
    (hQ : env "queries" = 1) :
    CostExpr.eval env workloadShieldedD16Spend.cTheory.rbrErrorLog2 ≤ 1 := by
  unfold workloadShieldedD16Spend
  dsimp only
  exact Nat.le_trans (costExpr_eval_minCost_le_right env _ _) (by simp only [CostExpr.eval, hQ]; exact Nat.le_refl 1)

/-- **Shielded-Spend DRAM Sweep Byte-Width Fix (`shieldedSpend_dram_sweep_bytes_not_bits`):**
At default parameters, `llcDramSweepBytes = ⌈witnessBits / 8⌉` is strictly smaller than
`witnessBits` (8× byte-vs-bit bug fixed). -/
theorem shieldedSpend_dram_sweep_bytes_not_bits :
    let env := defaultEnvOf workloadShieldedD16Spend.params
    CostExpr.eval env workloadShieldedD16Spend.cTheory.llcDramSweepBytes * 8 =
      CostExpr.eval env workloadShieldedD16Spend.cTheory.committedBits / 4 := by
  decide

/-- The B × K dispatch sweep depends on one fixed ledger and the
union, with each entire 32-element block charged at the selected rate. -/
theorem qwen4_weight_sweep_eq (env : String → Nat) :
    CostExpr.eval env workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes =
      (if env "usePacked4BitSvo" < 1 then 768 else 17) *
        (max 72376832 (env "activeParamsM" * 31250 - 31457280) +
          3932160 * expectedActiveRoutedExperts (env "tokenBatch" * max 1 (env "proposalTokens"))) := by
  simp only [workloadQwen4Mxfp4Moe, qwen4WeightSweep, qwen4FixedBlocks, qwen4RoutedBlocks,
    CostExpr.eval, CostExpr.eval_routedExperts]
  rfl

/-- GDN state traffic scales with token positions. QSA scans each complete
group of four visible keys once per layer, independently of expert reuse. -/
theorem qwen4_receipt_traffic (env : String → Nat) :
    let n := env "tokenBatch" * max 1 (env "proposalTokens")
    let w := max 1 (env "receiptSteps")
    let state := n * w * 125829120
    let keys := n * w * (10 * natDivCeil (env "contextTokens" - 3) 4) * 256
    let fixed := max 72376832 (env "activeParamsM" * 31250 - 31457280)
    let routed := 3932160 * expectedActiveRoutedExperts n
    CostExpr.eval env workloadQwen4Mxfp4Moe.fClear.memBytesReadWrite =
      w * (64 * fixed + 17 * routed) + (state + keys) ∧
    workloadQwen4Mxfp4Moe.cTheory.windowDramBytes.map (CostExpr.eval env) =
      some (w * ((if env "usePacked4BitSvo" < 1 then 768 else 17) * (fixed + routed)) +
        (state + keys + 3540000000)) := by
  simp only [workloadQwen4Mxfp4Moe, qwen4WeightSweep, qwen4FixedBlocks, qwen4RoutedBlocks,
    Option.map_some, CostExpr.eval, CostExpr.eval_routedExperts]
  exact ⟨rfl, rfl⟩

/-- For every window count all 256 MoE decisions per layer and all complete
QSA groups per indexer. Each compressed key costs four 128-wide MACs.
Include the GDN recurrence in the clear count and keep proof work separate. -/
theorem qwen4_receipt_operations (env : String → Nat) :
    let positions := env "tokenBatch" * max 1 (env "proposalTokens") * max 1 (env "receiptSteps")
    let groups := positions * (10 * (env "contextTokens" / 4))
    let blocks := max 72376832 (env "activeParamsM" * 31250 - 31457280) + 31457280
    let projections := positions * (blocks * 32)
    let macs := projections + groups * 512
    let w := workloadQwen4Mxfp4Moe
    w.cTheory.randomTableTouches.eval env = positions * 10240 + groups ∧
    w.fClear.nativeOps.eval env = 2 * macs + positions * 110346240 ∧
    w.cTheory.baseMuls.eval env = macs ∧
    w.cTheory.extMuls.eval env =
      if env "usePacked4BitSvo" < 1 then projections
      else positions * (blocks + natLog2Ceil (blocks * 32) * 163840) := by
  have hgroups (s : Nat) : natDivCeil (s - 3) 4 = s / 4 := by
    change (s - 3 + 4 - 1) / 4 = s / 4
    omega
  simp only [workloadQwen4Mxfp4Moe, qwen4FixedBlocks, CostExpr.eval, hgroups]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Pin the cold stream including the 983,040 conv4 weights. The packed
matrix-only ledger would give just under 7× reuse with whole experts. -/
theorem qwen4_weight_and_state_landmarks :
    let w := workloadQwen4Mxfp4Moe
    let env := defaultEnvOf w.params
    let b128 := fun k => if k == "tokenBatch" then 128 else env k
    qwen4FixedMatrices = 2315075584 ∧
    CostExpr.eval env w.fClear.memBytesReadWrite = 5313691648 ∧
    CostExpr.eval env w.cTheory.llcDramSweepBytes = 1765179904 ∧
    CostExpr.eval b128 w.cTheory.llcDramSweepBytes = 18075779584 := by
  decide

/-- For any equal dispatch size B × K and active-weight floor, expanding each 32-weight
block from 17 to 768 bytes changes weight bytes by exactly 768/17.
This ratio does not apply to recurrent state or the QSA key cache. -/
theorem qwen4_packed_mxfp4_e8m0_dram_savings (activeM batch : Nat)
    (envPacked envUnpacked : String → Nat)
    (hActP : envPacked "activeParamsM" = activeM)
    (hActU : envUnpacked "activeParamsM" = activeM)
    (hBatP : envPacked "tokenBatch" * max 1 (envPacked "proposalTokens") = batch)
    (hBatU : envUnpacked "tokenBatch" * max 1 (envUnpacked "proposalTokens") = batch)
    (hModeP : envPacked "usePacked4BitSvo" = 1)
    (hModeU : envUnpacked "usePacked4BitSvo" = 0) :
    17 * CostExpr.eval envUnpacked workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes =
      768 * CostExpr.eval envPacked workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes ∧
    45 * CostExpr.eval envPacked workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes ≤
      CostExpr.eval envUnpacked workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes := by
  rw [qwen4_weight_sweep_eq, qwen4_weight_sweep_eq, hActP, hActU, hBatP, hBatU, hModeP, hModeU,
    ite_eq_left (by decide : 0 < 1), ite_eq_right (by decide : ¬ (1 : Nat) < 1)]
  constructor
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc 768]
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

/-- The opening is charged once per receipt, independently of B, K and W. -/
theorem qwen4_opening_blocks (env : String → Nat) :
    workloadQwen4Mxfp4Moe.cTheory.spongeBlocks.eval env =
      40 * 128 + natDivCeil 3540000000 104 := rfl

/-- Even a fully saturated dispatch at the largest advertised active-weight
floor fits within the packed target's DRAM budget. This only bounds weights. -/
theorem qwen4_packed_bandwidth_floor (env : String → Nat)
    (hPacked : env "usePacked4BitSvo" = 1) (hActive : env "activeParamsM" ≤ 8000) :
    let sweepBytes := workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes.eval env
    let bwBytesPerUs := pastHbm3e.dramBandwidthGBs * 1000
    let targetUs := workloadQwen4Mxfp4Moe.cImpls.head?.map ImplRecord.wallUs
    sweepBytes ≤ bwBytesPerUs * targetUs.getD 0 := by
  rw [qwen4_weight_sweep_eq, hPacked]
  have hFixed : max 72376832 (env "activeParamsM" * 31250 - 31457280) ≤ 218542720 :=
    Nat.max_le.mpr ⟨by decide, Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hActive) _⟩
  have hRouted := expectedActiveRoutedExperts_monotone_and_bounded.2.2
  exact Nat.le_trans (Nat.mul_le_mul_left 17 (Nat.add_le_add hFixed
    (Nat.mul_le_mul_left 3932160 (hRouted _)))) (by decide)

/-- At the actual advertised point include the state, key scans and opening
in the bandwidth check. Match the budget to the exported hardware catalog. -/
theorem qwen4_receipt_bandwidth_floor :
    let w := workloadQwen4Mxfp4Moe
    let env := fun k => if k == "tokenBatch" then 64 else defaultEnvOf w.params k
    let target := w.cImpls.head?.getD default
    let bytes := w.cTheory.windowDramBytes.map (CostExpr.eval env)
    (hardwareProfiles.find? (fun hw => hw.id == target.hardwareId)).map
        HardwareProfile.dramBandwidthGBs = some 8000 ∧
    target.hardwareId = "PAST_HBM3e_8TBps" ∧ target.wallUs = 4350 ∧
    bytes = some 29072465664 ∧
    bytes.getD 0 ≤ pastHbm3e.dramBandwidthGBs * 1000 * target.wallUs := by
  decide

/-- Whole-expert rounding gives 16,137,224,704 bytes at B=64, or
252,144,136 bytes per token in a single all-packed weight sweep.
The 3.54 GB opening per receipt amortizes separately. -/
theorem qwen4_batched_window_coupon_amortization :
    let envBatch1 := defaultEnvOf workloadQwen4Mxfp4Moe.params
    let envBatch64 : String → Nat := fun k => if k == "tokenBatch" then 64 else envBatch1 k
    7 * CostExpr.eval envBatch64 workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes <
      64 * CostExpr.eval envBatch1 workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes ∧
    natDivCeil (CostExpr.eval envBatch64 workloadQwen4Mxfp4Moe.cTheory.llcDramSweepBytes) 64 < 256000000 ∧
    natDivCeil 3540000000 64 < 56000000 := by
  decide

/-! Term-Coupled Static Circuit Cost Bridge (`termStaticCostToTheoryVector`) -/

/-- Canonical alias linking `Aurora.Core.Syntax.CircuitMetrics` (`costStaticCircuit`) directly into
the symbolic `TheoryCostVector` roofline layer. -/
abbrev StaticCircuitCost := Aurora.Core.Syntax.CircuitMetrics

/-- Map a static circuit cost profile (`committedCells`, `maxDegree`, `lookupPorts`, `bridgeCuts`,
`transcriptSqueezes`) and effective scalar payload count `scalarElems` directly into
`TheoryCostVector` at extension-field width `fieldBits`. -/
@[expose] def staticCircuitCostToTheoryVector (cm : StaticCircuitCost)
    (fieldBits : Nat := 192) (scalarElems : Nat := cm.committedCells) : TheoryCostVector :=
  let effElems := max cm.committedCells scalarElems
  { baseMuls           := CostExpr.const (cm.committedCells * cm.maxDegree)
    extMuls            := CostExpr.const (cm.committedCells + cm.bridgeCuts * 16 + cm.transcriptSqueezes * 8)
    spongeBlocks       := CostExpr.const (cm.transcriptSqueezes + cm.bridgeCuts * 2)
    committedBits      := CostExpr.const (effElems * fieldBits)
    llcDramSweepBytes  := CostExpr.const (natDivCeil (effElems * fieldBits) 8)
    randomTableTouches := CostExpr.const cm.lookupPorts
    proofBytes         := CostExpr.const (cm.bridgeCuts * 2048 + cm.transcriptSqueezes * 192)
    verifierMuls       := CostExpr.const (cm.maxDegree + cm.bridgeCuts * 16)
    verifierHashes     := CostExpr.const (cm.transcriptSqueezes + cm.lookupPorts)
    rbrErrorLog2       := CostExpr.const (fieldBits - natLog2Ceil (Nat.max 2 (cm.committedCells + cm.maxDegree))) }

/-- The cost vector of a typed term, from `costStaticCircuit` and `Term.committedScalarElems`.
Committed bits and swept bytes are charged for `max cm.committedCells term.committedScalarElems`
field elements, so a commit of a tuple pays for each of its scalars. -/
@[expose] def termStaticCostToTheoryVector {Sig : Aurora.Core.Syntax.AlgSig}
    {Φ : List (Aurora.Core.Syntax.Ty Sig × Aurora.Core.Syntax.SecrecyLabel)}
    {Δ : List (Aurora.Core.Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {ty : Aurora.Core.Syntax.Ty Sig} {sec : Aurora.Core.Syntax.SecrecyLabel}
    (term : Aurora.Core.Syntax.Term Sig Φ Δ pIn pOut ty sec)
    (fieldBits : Nat := 192) : TheoryCostVector :=
  let cm := Aurora.Core.Syntax.costStaticCircuit term
  staticCircuitCostToTheoryVector cm fieldBits (max cm.committedCells term.committedScalarElems)

open Aurora.Core.Syntax in
/-- The executed scalar count fits both the compiler's committed-bit
reservation (at the chosen field width) and the actual commitment payload
in words. The latter excludes headers and squeezed challenges, and
requires a provisioned wire format at every executed commitment. -/
theorem termStaticCost_covers_executed_commits {Φ Δ p q a s}
    (t : Term stdAlgSig Φ Δ p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (env : String → Nat) (fieldBits : Nat)
    (h : ∀ e ∈ (evalTraced φ δ st t).trace.commits, e.Provisioned) :
    let tr := (evalTraced φ δ st t).trace
    tr.committedScalars * fieldBits ≤
        CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits ∧
    tr.committedScalars ≤ (tr.commits.map CommitEvent.payloadWords).sum := by
  intro tr
  refine ⟨?_, (evalSem_committed_scalar_bound t φ δ st h).2.1⟩
  simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector, CostExpr.eval]
  exact Nat.mul_le_mul_right fieldBits (Nat.le_trans (evalTraced_committed_le_static t φ δ st)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- For every `.shiftCommit` term `t`, the committed bits are
`max (costStaticCircuit t).committedCells t.committedScalarElems * fieldBits`, written out in
terms of the body; they equal `committedCells * fieldBits` when the committed value is at most one
scalar wide and the body commits no more scalars than cells. -/
theorem termStaticCost_shiftCommit_matches_committedBits
    {Sig : Aurora.Core.Syntax.AlgSig}
    {Φ : List (Aurora.Core.Syntax.Ty Sig × Aurora.Core.Syntax.SecrecyLabel)}
    {Δ₁ Δ₂ Δ : List (Aurora.Core.Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {a b : Aurora.Core.Syntax.Ty Sig} {secA sec : Aurora.Core.Syntax.SecrecyLabel}
    (holder : Aurora.Core.Syntax.CommitHolder) (tagWord : UInt64)
    (g : Aurora.Core.FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
    (sp : Aurora.Core.Syntax.SplitCtx Δ₁ Δ₂ Δ)
    (rhs : Aurora.Core.Syntax.Expr Sig Φ Δ₁ a secA)
    (body : Aurora.Core.Syntax.Term Sig Φ (⟨.downPos a, g, secA⟩ :: Δ₂) pIn pOut b sec)
    (env : String → Nat) (fieldBits : Nat) :
    let t : Aurora.Core.Syntax.Term Sig Φ Δ pIn pOut b sec :=
      .shiftCommit holder tagWord g hg sp rhs body
    let bodyCells := (Aurora.Core.Syntax.costStaticCircuitEnv
      (List.replicate Φ.length 1) (1 :: List.replicate Δ.length 1) body).committedCells
    CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits =
      max (Aurora.Core.Syntax.costStaticCircuit t).committedCells t.committedScalarElems * fieldBits ∧
    CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits =
      max (1 + bodyCells) (a.reservedScalarWidth + body.committedScalarElems) * fieldBits ∧
    (a.reservedScalarWidth ≤ 1 → body.committedScalarElems ≤ bodyCells →
      CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits =
        (Aurora.Core.Syntax.costStaticCircuit t).committedCells * fieldBits) := by
  have hMaxIdem (x y : Nat) : max x (max x y) = max x y := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector, CostExpr.eval, hMaxIdem]
  · simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector,
      Aurora.Core.Syntax.costStaticCircuit, Aurora.Core.Syntax.costStaticCircuitEnv,
      Aurora.Core.Syntax.CircuitMetrics.seq, Aurora.Core.Syntax.Term.committedScalarElems,
      CostExpr.eval, hMaxIdem]
  · intro hA hB
    simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector,
      Aurora.Core.Syntax.costStaticCircuit, Aurora.Core.Syntax.costStaticCircuitEnv,
      Aurora.Core.Syntax.CircuitMetrics.seq, Aurora.Core.Syntax.Term.committedScalarElems,
      CostExpr.eval, hMaxIdem]
    have hEq : max (1 + (Aurora.Core.Syntax.costStaticCircuitEnv
        (List.replicate Φ.length 1) (1 :: List.replicate Δ.length 1) body).committedCells)
        (a.reservedScalarWidth + body.committedScalarElems) =
      1 + (Aurora.Core.Syntax.costStaticCircuitEnv
        (List.replicate Φ.length 1) (1 :: List.replicate Δ.length 1) body).committedCells := by
      omega
    rw [hEq]

/-- Committing three algebraic elements packed as one nested pair `(a, (b, c))` in a single
`.shiftCommit` is charged at least `3 * fieldBits` committed bits and `natDivCeil (3 * fieldBits) 8`
swept bytes, although the circuit metrics count that commit as one cell. -/
theorem termStaticCost_tuple_commit_charges_each_element
    {Sig : Aurora.Core.Syntax.AlgSig}
    {Φ : List (Aurora.Core.Syntax.Ty Sig × Aurora.Core.Syntax.SecrecyLabel)}
    {Δa Δb Δc Δbc Δ₁ Δ₂ Δ : List (Aurora.Core.Syntax.BindEntry Sig)}
    {pIn pOut : Nat} {r : Sig.Regime} {outTy : Aurora.Core.Syntax.Ty Sig}
    {secA sec : Aurora.Core.Syntax.SecrecyLabel}
    (holder : Aurora.Core.Syntax.CommitHolder) (tagWord : UInt64)
    (g : Aurora.Core.FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
    (spBC : Aurora.Core.Syntax.SplitCtx Δb Δc Δbc)
    (spABC : Aurora.Core.Syntax.SplitCtx Δa Δbc Δ₁)
    (sp : Aurora.Core.Syntax.SplitCtx Δ₁ Δ₂ Δ)
    (a : Aurora.Core.Syntax.Expr Sig Φ Δa (.alg r) secA)
    (b : Aurora.Core.Syntax.Expr Sig Φ Δb (.alg r) secA)
    (c : Aurora.Core.Syntax.Expr Sig Φ Δc (.alg r) secA)
    (body : Aurora.Core.Syntax.Term Sig Φ
      (⟨.downPos (.prod (.alg r) (.prod (.alg r) (.alg r))), g, secA⟩ :: Δ₂)
      pIn pOut outTy sec)
    (env : String → Nat) (fieldBits : Nat) :
    let packed := Aurora.Core.Syntax.Expr.pair spABC a (Aurora.Core.Syntax.Expr.pair spBC b c)
    let t : Aurora.Core.Syntax.Term Sig Φ Δ pIn pOut outTy sec :=
      .shiftCommit holder tagWord g hg sp packed body
    t.committedScalarElems = 3 + body.committedScalarElems ∧
    3 * fieldBits ≤ CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits ∧
    natDivCeil (3 * fieldBits) 8 ≤
      CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).llcDramSweepBytes := by
  have hWidth : (Aurora.Core.Syntax.Ty.prod (.alg r)
      (.prod (.alg r) (.alg r) : Aurora.Core.Syntax.Ty Sig)).reservedScalarWidth = 3 := rfl
  have hMax3 (cells rest : Nat) : 3 ≤ max cells (max cells (3 + rest)) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [Aurora.Core.Syntax.Term.committedScalarElems, hWidth]
  · simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector,
      Aurora.Core.Syntax.Term.committedScalarElems, hWidth, CostExpr.eval]
    exact Nat.mul_le_mul_right fieldBits (hMax3 _ _)
  · simp only [termStaticCostToTheoryVector, staticCircuitCostToTheoryVector,
      Aurora.Core.Syntax.Term.committedScalarElems, hWidth, CostExpr.eval, natDivCeil]
    simp only [ (by decide : (8 == 0) = false), Bool.false_eq_true, ↓reduceIte]
    have hMul : 3 * fieldBits ≤
        max (Aurora.Core.Syntax.costStaticCircuit
          (Aurora.Core.Syntax.Term.shiftCommit holder tagWord g hg sp
            (Aurora.Core.Syntax.Expr.pair spABC a (Aurora.Core.Syntax.Expr.pair spBC b c)) body)).committedCells
          (max (Aurora.Core.Syntax.costStaticCircuit
            (Aurora.Core.Syntax.Term.shiftCommit holder tagWord g hg sp
              (Aurora.Core.Syntax.Expr.pair spABC a (Aurora.Core.Syntax.Expr.pair spBC b c)) body)).committedCells
            (3 + body.committedScalarElems)) * fieldBits :=
      Nat.mul_le_mul_right fieldBits (hMax3 _ _)
    exact Nat.div_le_div_right (by omega)

/-- Committing `(a, (b, c))` once and returning the committed value: one cell, three scalar
elements, and exactly `3 * fieldBits` committed bits (`576` at `fieldBits = 192`). -/
theorem termStaticCost_tuple_packing_single_commit_exact
    {Sig : Aurora.Core.Syntax.AlgSig}
    {Φ : List (Aurora.Core.Syntax.Ty Sig × Aurora.Core.Syntax.SecrecyLabel)}
    {sec : Aurora.Core.Syntax.SecrecyLabel} {r : Sig.Regime}
    (p : Nat) (holder : Aurora.Core.Syntax.CommitHolder) (tagWord : UInt64)
    (a b c : Aurora.Core.Syntax.Expr Sig Φ [] (.alg r) sec)
    (env : String → Nat) (fieldBits : Nat) :
    let packed := Aurora.Core.Syntax.Expr.pair .nil a (Aurora.Core.Syntax.Expr.pair .nil b c)
    let t : Aurora.Core.Syntax.Term Sig Φ [] p p
        (.prod (.alg r) (.prod (.alg r) (.alg r))) sec :=
      .shiftCommit holder tagWord .linExact (by decide) .nil packed
        (.ret (Nat.le_refl p) (.readCommitted (.deltaVar
          (.here (by decide) (Aurora.Core.Syntax.SecrecyLabel.le_refl sec) .nil))))
    (Aurora.Core.Syntax.costStaticCircuit t).committedCells = 1 ∧
    t.committedScalarElems = 3 ∧
    CostExpr.eval env (termStaticCostToTheoryVector t fieldBits).committedBits = 3 * fieldBits ∧
    CostExpr.eval env (termStaticCostToTheoryVector t 192).committedBits = 576 := by
  intro packed t
  have hBits : ∀ fb : Nat,
      CostExpr.eval env (termStaticCostToTheoryVector t fb).committedBits = 3 * fb :=
    fun _ => rfl
  exact ⟨rfl, rfl, hBits fieldBits, hBits 192⟩

end Aurora.Core.CostModel

end
