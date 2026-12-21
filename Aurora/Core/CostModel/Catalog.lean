module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.CostModel.Rooflines
public import Aurora.Protocol.Custody.JortsProfile

public section

namespace Aurora.Core.CostModel

/-- Workload 4: `Aul4` hypervisor guest memory loop (`aul4_hoisted_tlb_guest_loop`),
comparing 15-read full two-stage `Sv39×Sv39x4` page walks vs `hoisted_twostage_tlb_sound`. -/
@[expose] def workloadAul4HoistedTlb : WorkloadSpec :=
  let pOps     := CostExpr.param "loopMemOps"
  let pPages   := CostExpr.param "distinctPages"
  let pHoist   := CostExpr.param "useHoistedTlb"
  let pSelfMod := CostExpr.param "selfModPteStores"
  -- Full two-stage Sv39 x Sv39x4 walk performs 15 PTE reads + 1 data op per memory op.
  let fullReads    := CostExpr.mul pOps (CostExpr.const 16)
  -- Hoisted TLB pays 15 PTE reads once per distinct page (+ re-walk on self-modifying PTE store) + 1 data op/op.
  let hoistedReads := CostExpr.add
    (CostExpr.mul (CostExpr.add pPages pSelfMod) (CostExpr.const 15))
    pOps
  let totalReads := CostExpr.ifLt pHoist (CostExpr.const 1) fullReads hoistedReads
  let logReads   := CostExpr.log2Ceil (CostExpr.max (CostExpr.const 64) totalReads)
  let foldBits   := CostExpr.sub (CostExpr.const 192) (CostExpr.add logReads (CostExpr.const 8))
  let queryBits  := CostExpr.const 144
  { id      := "aul4_hoisted_tlb_guest_loop"
    title   := "Aul4 Sv39×Sv39x4 Hoisted TLB Guest Loop"
    summary := "RV64-H guest memory region comparing 15-PTE-read nested two-stage Sv39×Sv39x4 walks against Aul4 hoisted TLB LUT equivalence (hoisted_twostage_tlb_sound)."
    regime  := "Aul4 L-Mode + Twist Sparse Memory"
    params  :=
      [ { name := "loopMemOps", label := "Guest loads/stores in region", unit := "ops",
          minVal := 16, maxVal := 65536, defaultVal := 1024, step := 16 }
      , { name := "distinctPages", label := "Distinct guest pages touched", unit := "pages",
          minVal := 1, maxVal := 64, defaultVal := 4, step := 1 }
      , { name := "useHoistedTlb", label := "Hoisted TLB LUT (1=hoisted, 0=full 15-read walk)", unit := "mode",
          minVal := 0, maxVal := 1, defaultVal := 1, step := 1 }
      , { name := "selfModPteStores", label := "Self-modifying PTE stores in region", unit := "stores",
          minVal := 0, maxVal := 16, defaultVal := 0, step := 1 }
      ]
    lProblem :=
      { status        := .known
        statement     := "Must read at least 15 PTEs per distinct untouched page (nested 3-level Sv39 × 3-level Sv39x4) plus 1 word per guest memory op."
        ioBytesMin    := CostExpr.mul hoistedReads (CostExpr.const 8)
        ringOpsMin    := hoistedReads
        proofBytesMin := CostExpr.mul logReads (CostExpr.const 256)
        notes         := "Mechanized exactness proved in Aul4.KernelSpec.hoisted_twostage_tlb_sound." }
    fClear :=
      { nativeOps         := CostExpr.mul pOps (CostExpr.const 2)
        memBytesReadWrite := CostExpr.mul pOps (CostExpr.const 8)
        description       := "Hardware-TLB-hit guest loop executing native RV64 loads/stores." }
    cTheory :=
      { baseMuls           := CostExpr.mul totalReads (CostExpr.const 4)
        extMuls            := CostExpr.mul totalReads (CostExpr.const 2)
        spongeBlocks       := CostExpr.add (CostExpr.divCeil totalReads (CostExpr.const 16)) (CostExpr.const 32)
        committedBits      := CostExpr.mul totalReads (CostExpr.const 128)
        llcDramSweepBytes  := CostExpr.mul totalReads (CostExpr.const 32)
        randomTableTouches := CostExpr.mul pPages (CostExpr.const 15)
        proofBytes         := CostExpr.add (CostExpr.const 16384) (CostExpr.mul logReads (CostExpr.const 512))
        verifierMuls       := CostExpr.mul logReads (CostExpr.const 28)
        verifierHashes     := CostExpr.mul logReads (CostExpr.const 40)
        rbrErrorLog2       := minCost foldBits queryBits }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aul4 hoisted TLB + Twist target (1T)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1080
          perOpSlopRatioMilli := 1300
          wallUs              := 920
          proofBytes          := 22528
          notes               := "~15x memory-lookup reduction at loopMemOps=1024, distinctPages=4." }
      ] }

/-- Workload 5: 60 Hz reactive multiplayer Lair turn (`lair_60hz_reactive_turn`),
**explicitly separating `JortsKeccak` Ev80 post-quantum signature verification (hash ops) from
algebraic ZK turn field verification (`verifierMuls`)**! -/
@[expose] def workloadLair60HzTurn : WorkloadSpec :=
  let pUpdates   := CostExpr.param "stateUpdates"
  let pUseJorts  := CostExpr.param "includeJortsPqSig"
  let profile := Aurora.Protocol.CustodyAndSettlement.JortsProfile.ev80_1tx
  let includeCost := fun n => CostExpr.ifLt pUseJorts (CostExpr.const 1) (CostExpr.const 0) (CostExpr.const n)
  let jortsBlocks := includeCost profile.spongeBlocks
  let jortsHashes := includeCost profile.hashCalls
  let zkBlocks    := CostExpr.add (CostExpr.mul pUpdates (CostExpr.const 4)) (CostExpr.const 64)
  let logUpdates  := CostExpr.log2Ceil (CostExpr.max (CostExpr.const 32) pUpdates)
  let foldBits    := CostExpr.sub (CostExpr.const 192) (CostExpr.add logUpdates (CostExpr.const 10))
  let queryBits   := CostExpr.const 144
  { id      := "lair_60hz_reactive_turn"
    title   := "Lair 60 Hz Reactive Turn (JortsKeccak PQ-Sig + ZK Turn)"
    summary := "Single 16.67 ms multiplayer BeltLatch/SoonSlot turn explicitly separating Ev80 Keccak hashes from algebraic ZK turn field checks."
    regime  := "JortsKeccak (PQ-Sig) + BinPcs(GF(2^192)) ZK Turn"
    params  :=
      [ { name := "stateUpdates", label := "Umem / scene state updates per turn", unit := "updates",
          minVal := 8, maxVal := 512, defaultVal := 64, step := 8 }
      , { name := "includeJortsPqSig", label := "Include Ev80 verification", unit := "flag",
          minVal := 0, maxVal := 1, defaultVal := 1, step := 1 }
      , { name := "jortsKeccakCu", label := "Ev80 Keccak syscall subtotal", unit := "CU",
          minVal := profile.syscallCu, maxVal := profile.syscallCu, defaultVal := profile.syscallCu, step := 1 }
      , { name := "zkTurnVerifCu", label := "ZK turn verification budget (separate)", unit := "CU",
          minVal := 50000, maxVal := 600000, defaultVal := 180000, step := 10000 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Must authenticate sender signature (PQ hash-sig) and commit all modified scene/Umem cells within 16,667 us frame latency."
        ioBytesMin    := CostExpr.mul pUpdates (CostExpr.const 64)
        ringOpsMin    := CostExpr.mul pUpdates (CostExpr.const 64)
        proofBytesMin := CostExpr.const 4096
        notes         := "Ev80 uses 365 Keccak calls and 369 sponge blocks. The syscall subtotal excludes transaction overhead." }
    fClear :=
      { nativeOps         := CostExpr.mul pUpdates (CostExpr.const 32)
        memBytesReadWrite := CostExpr.mul pUpdates (CostExpr.const 128)
        description       := "Clear local actor turn + BeltLatch 256-bit state digest update." }
    cTheory :=
      { baseMuls           := CostExpr.mul pUpdates (CostExpr.const 256)
        extMuls            := CostExpr.mul pUpdates (CostExpr.const 64)
        spongeBlocks       := CostExpr.add jortsBlocks zkBlocks
        committedBits      := CostExpr.mul pUpdates (CostExpr.const 1024)
        llcDramSweepBytes  := CostExpr.mul pUpdates (CostExpr.const 512)
        randomTableTouches := CostExpr.mul pUpdates (CostExpr.const 4)
        proofBytes         := CostExpr.add (CostExpr.const 18432) (CostExpr.mul pUpdates (CostExpr.const 64))
        verifierMuls       := CostExpr.mul logUpdates (CostExpr.const 96)
        verifierHashes     := CostExpr.add jortsHashes (CostExpr.mul logUpdates (CostExpr.const 32))
        rbrErrorLog2       := minCost foldBits queryBits }
    cImpls :=
      [ { provenance          := .externalPublished
          label               := "QSAG Ev80 treasury transaction (85,054–85,195 CU)"
          hardwareId          := "SolanaSbfV3"
          workSlopRatioMilli  := 1000
          perOpSlopRatioMilli := 1000
          wallUs              := 120
          proofBytes          := profile.wireBytes
          notes               := "QSAG LiteSVM measurements include the leaf burn and transfer. The turn proof has a separate budget." }
      , { provenance          := .targetBudget
          label               := "ZK turn verification ONLY (180k CU target, excl. PQ-sig)"
          hardwareId          := "SolanaSbfV3"
          workSlopRatioMilli  := 1200
          perOpSlopRatioMilli := 1350
          wallUs              := 1100
          proofBytes          := 22528
          notes               := "Separate ZK turn proof verification budget." }
      , { provenance          := .targetBudget
          label               := "Client 60 Hz turn prover target (1T)"
          hardwareId          := "M4Max1T"
          workSlopRatioMilli  := 1250
          perOpSlopRatioMilli := 1300
          wallUs              := 6800
          proofBytes          := 22528
          notes               := "Leaves ~9.8 ms headroom inside a 16.67 ms 60 Hz reactive frame." }
      ] }

/-- Workload 6: Multi-family crypto-agile 4-family PCS matrix (`crypto_agile_4family_matrix`),
dynamically comparing `Clear SlbcCheckC`, `VOLEitH QuickSilver`, `Hash-BCS (BinPcs/LiftWHIR)`,
`Lattice Akita+Whiteout` (`κ ≥ 2` Module-SIS statistical hiding), `Pay-Per-Support One-Hot Ajtai`
(`Hotwire`/`Twist` sparse column lookup), and `co-Lattice Threshold MPC` via interactive `CostExpr.ifLt`
dispatch on `backendSelect`. -/
@[expose] def workloadCryptoAgileMatrix : WorkloadSpec :=
  let pLogN    := CostExpr.param "logWitnessBits"
  let pBackend := CostExpr.param "backendSelect"
  let pKappa   := CostExpr.param "moduleSisRankKappa"
  let pChal    := CostExpr.param "challengeBits"
  let pOnesPct := CostExpr.param "hotwireOnesPct"
  let pProxQ   := CostExpr.param "proxQueries"
  let selectBackend (e0 e1 e2 e3 e4 e5 : CostExpr) : CostExpr :=
    CostExpr.ifLt pBackend (CostExpr.const 1) e0
      (CostExpr.ifLt pBackend (CostExpr.const 2) e1
        (CostExpr.ifLt pBackend (CostExpr.const 3) e2
          (CostExpr.ifLt pBackend (CostExpr.const 4) e3
            (CostExpr.ifLt pBackend (CostExpr.const 5) e4 e5))))
  let witnessBits    := CostExpr.pow2 pLogN
  let witnessBytes   := CostExpr.divCeil witnessBits (CostExpr.const 8)
  let kappaSafe      := CostExpr.max (CostExpr.const 2) pKappa
  let sparseWorkUnit := CostExpr.max (CostExpr.const 1) (CostExpr.divCeil witnessBits (CostExpr.const 100))
  -- Proof bytes across backends 0..5:
  --   0 (Clear SlbcCheckC): raw witness bytes
  --   1 (VOLEitH): linear ~2 bits/gate + 5 KB seed/consistency (~7-21 KB at 2^12..2^16, 0 Merkle floor)
  --   2 (Hash-BCS): O(log^2 N) Merkle multiproof (~46-144 KB across 2^12..2^34)
  --   3 (Akita+Whiteout, rank kappa >= 2): flat ~50-78 KB across 2^20..2^34 with statistical hiding
  --   4 (Pay-Per-Support Ajtai): ~48-68 KB sparse one-hot column commitment
  --   5 (co-Lattice Threshold MPC): ~66-92 KB linear additive secret-shared lattice commitment
  let proofClear     := witnessBytes
  let proofVole      := CostExpr.add (CostExpr.const 5120) (CostExpr.divCeil witnessBits (CostExpr.const 4))
  let proofHashBcs   := CostExpr.add (CostExpr.const 32768) (CostExpr.mul pLogN (CostExpr.mul pLogN (CostExpr.const 96)))
  let proofAkita     := CostExpr.add (CostExpr.const 38912)
                          (CostExpr.add (CostExpr.mul pKappa (CostExpr.const 4096))
                            (CostExpr.mul pLogN (CostExpr.const 256)))
  let proofAjtai     := CostExpr.add (CostExpr.const 32768)
                          (CostExpr.add (CostExpr.mul pKappa (CostExpr.const 3072))
                            (CostExpr.mul pLogN (CostExpr.const 384)))
  let proofCoLattice := CostExpr.add (CostExpr.const 45056)
                          (CostExpr.add (CostExpr.mul pKappa (CostExpr.const 5120))
                            (CostExpr.mul pLogN (CostExpr.const 320)))
  -- Base-field / ring work across backends 0..5 (Ajtai scales strictly with hotwireOnesPct):
  let baseClear     := witnessBits
  let baseVole      := CostExpr.mul witnessBits (CostExpr.const 2)
  let baseHashBcs   := CostExpr.mul witnessBits (CostExpr.const 4)
  let baseAkita     := CostExpr.mul witnessBits kappaSafe
  let baseAjtai     := CostExpr.mul pOnesPct (CostExpr.mul kappaSafe sparseWorkUnit)
  let baseCoLattice := CostExpr.mul witnessBits (CostExpr.mul kappaSafe (CostExpr.const 2))
  { id         := "crypto_agile_4family_matrix"
    title      := "Crypto-Agile 4-Family PCS Matrix (Clear / VOLEitH / Hash-BCS / Lattice Akita+Whiteout+Ajtai)"
    summary    := "Interactive multi-family cryptographic agility matrix comparing Clear SlbcCheckC (0), VOLEitH QuickSilver (1), Hash-BCS BinPcs/LiftWHIR (2), Lattice Akita+Whiteout rank kappa>=2 statistical hiding (3), Pay-Per-Support One-Hot Ajtai (4), and co-Lattice Threshold MPC (5)."
    regime     := "Crypto-Agile 4-Family PCS (Clear / VOLEitH / Hash-BCS / Lattice Module-SIS kappa>=2)"
    pcsFamily  := .akitaWhiteoutModuleSis
    assumption := .moduleSisRankGe2
    extractor  := .algebraicModuleSisNorm
    params     :=
      [ { name := "logWitnessBits", label := "Log2 witness size", unit := "log2 bits",
          minVal := 12, maxVal := 34, defaultVal := 26, step := 2 }
      , { name := "backendSelect", label := "PCS backend (0=Clear,1=VOLEitH,2=Hash-BCS,3=Akita+Whiteout,4=Ajtai,5=co-Lattice)", unit := "backend",
          minVal := 0, maxVal := 5, defaultVal := 3, step := 1 }
      , { name := "moduleSisRankKappa", label := "Module-SIS rank kappa (>=2 defeats rank-1 filtration)", unit := "rank",
          minVal := 2, maxVal := 8, defaultVal := 4, step := 1 }
      , { name := "challengeBits", label := "Wide power-of-two extension challenge width", unit := "bits",
          minVal := 192, maxVal := 512, defaultVal := 256, step := 64 }
      , { name := "hotwireOnesPct", label := "Hotwire/Twist sparse non-zero support % (Ajtai)", unit := "%",
          minVal := 1, maxVal := 100, defaultVal := 5, step := 5 }
      , { name := "proxQueries", label := "PCS proximity queries (bounds RBR query error)", unit := "queries",
          minVal := 1, maxVal := 256, defaultVal := 168, step := 8 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Information-theoretic I/O requires reading the witness at least once; succinct PCS lower bounds differ across hash-BCS O(log^2 N) Merkle openings vs. flat Module-SIS lattice openings."
        ioBytesMin    := witnessBytes
        ringOpsMin    := witnessBits
        proofBytesMin := CostExpr.const 4096
        notes         := "Defeating rank-1 smooth-conductor filtration (Kim 2026/3208) mandates Module-SIS rank kappa >= 2 for all lattice backends." }
    fClear :=
      { nativeOps         := witnessBits
        memBytesReadWrite := witnessBytes
        description       := "Unverified cleartext witness check (Clear SlbcCheckC baseline)." }
    cTheory :=
      { baseMuls := selectBackend baseClear baseVole baseHashBcs baseAkita baseAjtai baseCoLattice
        extMuls := selectBackend
          (CostExpr.const 0)
          (CostExpr.divCeil witnessBits (CostExpr.const 16))
          (CostExpr.divCeil witnessBits (CostExpr.const 2))
          (CostExpr.mul pLogN (CostExpr.mul kappaSafe (CostExpr.const 4096)))
          (CostExpr.mul pLogN (CostExpr.mul kappaSafe (CostExpr.const 2048)))
          (CostExpr.mul pLogN (CostExpr.mul kappaSafe (CostExpr.const 6144)))
        spongeBlocks := selectBackend
          (CostExpr.const 0)
          (CostExpr.add (CostExpr.const 32) (CostExpr.divCeil witnessBits (CostExpr.const 256)))
          (CostExpr.divCeil witnessBits (CostExpr.const 8))
          (CostExpr.add (CostExpr.const 64) (CostExpr.mul pLogN (CostExpr.const 16)))
          (CostExpr.add (CostExpr.const 48) (CostExpr.mul pLogN (CostExpr.const 12)))
          (CostExpr.add (CostExpr.const 64) (CostExpr.mul pLogN (CostExpr.const 20)))
        committedBits := selectBackend
          witnessBits
          (CostExpr.mul witnessBits (CostExpr.const 2))
          (CostExpr.mul witnessBits (CostExpr.const 4))
          (CostExpr.mul witnessBits (CostExpr.const 2))
          (CostExpr.mul pOnesPct (CostExpr.mul sparseWorkUnit (CostExpr.const 2)))
          (CostExpr.mul witnessBits (CostExpr.const 3))
        llcDramSweepBytes := selectBackend
          witnessBytes
          (CostExpr.mul witnessBytes (CostExpr.const 2))
          (CostExpr.mul witnessBytes (CostExpr.const 8))
          (CostExpr.mul witnessBytes (CostExpr.const 4))
          (CostExpr.mul pOnesPct (CostExpr.divCeil witnessBytes (CostExpr.const 50)))
          (CostExpr.mul witnessBytes (CostExpr.const 6))
        randomTableTouches := selectBackend
          (CostExpr.const 0)
          (CostExpr.const 0)
          (CostExpr.mul pLogN (CostExpr.const 128))
          (CostExpr.mul kappaSafe (CostExpr.const 64))
          (CostExpr.mul pOnesPct sparseWorkUnit)
          (CostExpr.mul kappaSafe (CostExpr.const 96))
        proofBytes := selectBackend proofClear proofVole proofHashBcs proofAkita proofAjtai proofCoLattice
        verifierMuls := selectBackend
          witnessBits
          (CostExpr.divCeil witnessBits (CostExpr.const 32))
          (CostExpr.mul pLogN (CostExpr.const 64))
          (CostExpr.mul kappaSafe (CostExpr.mul pLogN (CostExpr.const 32)))
          (CostExpr.mul kappaSafe (CostExpr.mul pLogN (CostExpr.const 24)))
          (CostExpr.mul kappaSafe (CostExpr.mul pLogN (CostExpr.const 48)))
        verifierHashes := selectBackend
          (CostExpr.const 0)
          (CostExpr.add (CostExpr.const 16) (CostExpr.divCeil witnessBits (CostExpr.const 512)))
          (CostExpr.mul pLogN (CostExpr.const 96))
          (CostExpr.add (CostExpr.const 32) (CostExpr.mul pLogN (CostExpr.const 8)))
          (CostExpr.add (CostExpr.const 24) (CostExpr.mul pLogN (CostExpr.const 8)))
          (CostExpr.add (CostExpr.const 40) (CostExpr.mul pLogN (CostExpr.const 12)))
        rbrErrorLog2 := minCost
          (selectBackend
            (CostExpr.const 256)
            (CostExpr.sub pChal (CostExpr.add pLogN (CostExpr.const 12)))
            (CostExpr.sub pChal (CostExpr.add pLogN (CostExpr.const 16)))
            (CostExpr.sub pChal (CostExpr.add pLogN (CostExpr.const 20)))
            (CostExpr.sub pChal (CostExpr.add pLogN (CostExpr.const 18)))
            (CostExpr.sub pChal (CostExpr.add pLogN (CostExpr.const 22))))
          pProxQ }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Backend 0: Clear SlbcCheckC (<0.2 ms small .pub checks)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1000
          perOpSlopRatioMilli := 1050
          wallUs              := 180
          proofBytes          := 1024
          notes               := "Unconditional zero soundness error; raw witness checked directly for small public statements." }
      , { provenance          := .targetBudget
          label               := "Backend 1: VOLEitH QuickSilver (.hid mini-books ~7-20 KB)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1150
          perOpSlopRatioMilli := 1200
          wallUs              := 450
          proofBytes          := 7168
          notes               := "Linear ~2 bits/gate with zero Merkle auth floor; beats Hash-BCS on 2^12..2^14 policy mini-books." }
      , { provenance          := .targetBudget
          label               := "Backend 2: Hash-BCS BinPcs/LiftWHIR (<1.1 ms native verify)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1250
          perOpSlopRatioMilli := 1350
          wallUs              := 1050
          proofBytes          := 97664
          notes               := "Straight-line QROM BCS with O(log^2 N) Merkle multiproof bytes (~48-160 KB)." }
      , { provenance          := .targetBudget
          label               := "Backend 3: Akita+Whiteout+SetupDeferral (kappa>=2 flat ~62 KB)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1200
          perOpSlopRatioMilli := 1300
          wallUs              := 2400
          proofBytes          := 61952
          notes               := "Flat ~48-78 KB proof size across 2^20..2^34 with Whiteout statistical witness hiding (zero HNDL exposure)." }
      , { provenance          := .targetBudget
          label               := "Backend 4: Pay-Per-Support One-Hot Ajtai (Hotwire/Twist sparse)"
          hardwareId          := "M4Max1T"
          workSlopRatioMilli  := 1100
          perOpSlopRatioMilli := 1150
          wallUs              := 1600
          proofBytes          := 55040
          notes               := "Addition-only column lookup scaling strictly with hotwireOnesPct sparse non-zeros (0 full-domain FFTs)." }
      , { provenance          := .targetBudget
          label               := "Backend 5: co-Lattice Threshold MPC (linear additive homomorphic)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1300
          perOpSlopRatioMilli := 1400
          wallUs              := 3200
          proofBytes          := 73856
          notes               := "Linear additive secret-shared homomorphic commitment across N custodians (0 MPC hash-circuit blowup)." }
      ] }

/-- Workload 7: Parametric `Akita + SetupDeferral + Whiteout + payPerSupportAjtai` lattice agility
(`lattice_akita_whiteout_agility`), demonstrating flat `~48–78 KB` proof size across $2^{12} \to 2^{34}$
variables, sublinear `SetupDeferral` verifier work, and addition-only one-hot commitment savings. -/
@[expose] def workloadLatticeAkitaWhiteout : WorkloadSpec :=
  let pLogVars    := CostExpr.param "logVars"
  let pChalBits   := CostExpr.param "challengeBits"
  let pKappa      := CostExpr.param "moduleRankKappa"
  let pPaySupport := CostExpr.param "usePayPerSupportOneHot"
  let nVars          := CostExpr.pow2 pLogVars
  let extScale       := CostExpr.divCeil pChalBits (CostExpr.const 256)
  let denseBaseMuls  := CostExpr.mul pKappa (CostExpr.mul nVars (CostExpr.const 4))
  let sparseBaseMuls := CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 128))
  let foldBits       := CostExpr.sub pChalBits (CostExpr.add (CostExpr.mul pLogVars (CostExpr.const 2)) (CostExpr.const 16))
  let queryBits      := CostExpr.add (CostExpr.const 96) (CostExpr.mul pKappa (CostExpr.const 20))
  { id         := "lattice_akita_whiteout_agility"
    title      := "Akita + SetupDeferral + Whiteout Lattice Agility"
    summary    := "Rank kappa>=2 Module-SIS PCS with SetupDeferral sublinear verifier, Whiteout statistical witness hiding, and 0-mul payPerSupportAjtai one-hot commitments maintaining flat ~48-78 KB proofs across 2^12..2^34 variables."
    regime     := "Akita + SetupDeferral + Whiteout + payPerSupportAjtai (Module-SIS kappa>=2)"
    pcsFamily  := .akitaWhiteoutModuleSis
    assumption := .moduleSisRankGe2
    extractor  := .algebraicModuleSisNorm
    params     :=
      [ { name := "logVars", label := "Log2 multilinear variables", unit := "log2 vars",
          minVal := 12, maxVal := 34, defaultVal := 28, step := 2 }
      , { name := "challengeBits", label := "Extension challenge width (256b Everyday80 / 512b Standard128)", unit := "bits",
          minVal := 256, maxVal := 512, defaultVal := 256, step := 256 }
      , { name := "moduleRankKappa", label := "Module-SIS rank kappa (>=2)", unit := "rank",
          minVal := 2, maxVal := 8, defaultVal := 4, step := 1 }
      , { name := "usePayPerSupportOneHot", label := "payPerSupportAjtai 1-hot (1=0-mul lookup, 0=dense matvec)", unit := "mode",
          minVal := 0, maxVal := 1, defaultVal := 1, step := 1 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Must absorb non-zero support indices and evaluate deferred setup claim; rank kappa>=2 prevents rank-1 smooth-conductor filtration."
        ioBytesMin    := CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 64))
        ringOpsMin    := CostExpr.mul pKappa pLogVars
        proofBytesMin := CostExpr.const 32768
        notes         := "SetupDeferral eliminates the O(kappa * 2^logVars) verifier matrix scan." }
    fClear :=
      { nativeOps         := CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 64))
        memBytesReadWrite := CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 256))
        description       := "Clear linear commitment check on sparse one-hot support." }
    cTheory :=
      { baseMuls           := CostExpr.ifLt pPaySupport (CostExpr.const 1) denseBaseMuls sparseBaseMuls
        extMuls            := CostExpr.mul extScale (CostExpr.mul pLogVars (CostExpr.const 2048))
        spongeBlocks       := CostExpr.add (CostExpr.mul pKappa (CostExpr.const 32)) (CostExpr.mul pLogVars (CostExpr.const 8))
        committedBits      := CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 2048))
        llcDramSweepBytes  := CostExpr.ifLt pPaySupport (CostExpr.const 1)
                                (CostExpr.mul pKappa (CostExpr.mul nVars (CostExpr.const 8)))
                                (CostExpr.mul pKappa (CostExpr.mul pLogVars (CostExpr.const 4096)))
        randomTableTouches := CostExpr.mul pLogVars (CostExpr.const 16)
        proofBytes         := CostExpr.add (CostExpr.const 32768)
                                (CostExpr.add (CostExpr.mul extScale (CostExpr.const 8192))
                                  (CostExpr.add (CostExpr.mul pKappa (CostExpr.const 2048))
                                    (CostExpr.mul pLogVars (CostExpr.const 256))))
        verifierMuls       := CostExpr.mul extScale
                                (CostExpr.add (CostExpr.mul pKappa (CostExpr.const 64))
                                  (CostExpr.mul pLogVars (CostExpr.const 32)))
        verifierHashes     := CostExpr.add (CostExpr.mul pKappa (CostExpr.const 16))
                                (CostExpr.mul pLogVars (CostExpr.const 12))
        rbrErrorLog2       := minCost foldBits queryBits }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aurora Akita+SetupDeferral+Whiteout 256b target (2^28 vars)"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1180
          perOpSlopRatioMilli := 1250
          wallUs              := 2150
          proofBytes          := 56320
          notes               := "Flat ~55 KB proof size across 2^28 variables with Whiteout statistical hiding and O(kappa + logVars) verifier." }
      ] }

/-- Workload 8: Tier-1 `VOLEitH` (`QuickSilver` + `XorAnd` span-minimized policy mini-book,
`voleith_quicksilver_policy_minibook`), beating the Hash-BCS Merkle opening floor on small `.hid`
policy circuits. -/
@[expose] def workloadVoleithPolicyMinibook : WorkloadSpec :=
  let pAndRows := CostExpr.param "andRows"
  let pSecBits := CostExpr.param "secBits"
  let tauReps  := CostExpr.divCeil pSecBits (CostExpr.const 8)
  { id         := "voleith_quicksilver_policy_minibook"
    title      := "VOLEitH QuickSilver Policy Mini-Book (XorAnd)"
    summary    := "Tier-1 VOLE-in-the-Head QuickSilver proof for span-minimized XorAnd policy mini-books (4..4096 AND rows), delivering <5 KB proofs with zero Merkle authentication floor."
    regime     := "Tier-1 VOLEitH QuickSilver + XorAnd"
    pcsFamily  := .voleInTheHead
    assumption := .romSpongeVole
    extractor  := .straightLineVole
    params     :=
      [ { name := "andRows", label := "Span-minimized AND gates", unit := "rows",
          minVal := 4, maxVal := 4096, defaultVal := 64, step := 4 }
      , { name := "secBits", label := "VOLEitH security level", unit := "bits",
          minVal := 128, maxVal := 256, defaultVal := 128, step := 64 }
      ]
    lProblem :=
      { status        := .open
        statement     := "Must commit every non-linear AND gate witness bit and open VOLEitH GGM tree seeds across tau repetitions."
        ioBytesMin    := CostExpr.divCeil pAndRows (CostExpr.const 4)
        ringOpsMin    := pAndRows
        proofBytesMin := CostExpr.mul tauReps (CostExpr.const 128)
        notes         := "Zero Merkle opening overhead makes VOLEitH strictly smaller than Hash-BCS below ~10k AND gates." }
    fClear :=
      { nativeOps         := CostExpr.mul pAndRows (CostExpr.const 2)
        memBytesReadWrite := CostExpr.divCeil pAndRows (CostExpr.const 4)
        description       := "Clear Boolean XorAnd policy evaluation." }
    cTheory :=
      { baseMuls           := CostExpr.mul pAndRows (CostExpr.const 2)
        extMuls            := CostExpr.mul tauReps (CostExpr.add pAndRows (CostExpr.const 16))
        spongeBlocks       := CostExpr.add (CostExpr.mul tauReps (CostExpr.const 16))
                                (CostExpr.divCeil pAndRows (CostExpr.const 4))
        committedBits      := CostExpr.mul pAndRows (CostExpr.const 2)
        llcDramSweepBytes  := CostExpr.mul tauReps
                                (CostExpr.add (CostExpr.mul pAndRows (CostExpr.const 4)) (CostExpr.const 256))
        randomTableTouches := CostExpr.mul tauReps (CostExpr.const 8)
        proofBytes         := CostExpr.add (CostExpr.mul tauReps (CostExpr.const 288))
                                (CostExpr.mul pAndRows (CostExpr.const 2))
        verifierMuls       := CostExpr.add (CostExpr.mul pAndRows (CostExpr.const 2))
                                (CostExpr.mul tauReps (CostExpr.const 8))
        verifierHashes     := CostExpr.mul tauReps (CostExpr.const 16)
        rbrErrorLog2       := minCost pSecBits (CostExpr.mul tauReps (CostExpr.const 8)) }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aurora VOLEitH QuickSilver 64-AND mini-book target"
          hardwareId          := "Zen5_1T"
          workSlopRatioMilli  := 1120
          perOpSlopRatioMilli := 1180
          wallUs              := 260
          proofBytes          := 4736
          notes               := "4.7 KB proof at 128-bit security beats Hash-BCS Merkle opening floor by >7x." }
      ] }

/-- Workload 9: `D7.2` $C_{127}^{(7)}$ 30-Bit RNS Matrix-FHE LoRA + `vCKKS` pre-decrypt receipt
(`c127_rns30_matrix_fhe_lora`), demonstrating `80×` key-switching savings of rank-`r`
`relinearize_extract` ($O(2 \cdot d \cdot r \cdot L)$) vs full-`d` `ModDown` ($O(d^2 \cdot L)$)
at `d = 5120, r = 32`. -/
@[expose] def workloadC127MatrixFheLora : WorkloadSpec :=
  let pHidden  := CostExpr.param "hiddenDim"
  let pRank    := CostExpr.param "loraRank"
  let pLimbs   := CostExpr.param "rnsLimbs"
  let pUseRank := CostExpr.param "useRankRelinearize"
  let fullKeySwitch := CostExpr.mul pHidden (CostExpr.mul pHidden (CostExpr.mul pLimbs (CostExpr.const 127)))
  let rankKeySwitch := CostExpr.mul (CostExpr.const 2)
    (CostExpr.mul pHidden (CostExpr.mul pRank (CostExpr.mul pLimbs (CostExpr.const 127))))
  let foldBits      := CostExpr.const 168
  let queryBits     := CostExpr.add (CostExpr.const 120) (CostExpr.mul pLimbs (CostExpr.const 4))
  { id         := "c127_rns30_matrix_fhe_lora"
    title      := "C_127^(7) 30-Bit RNS Matrix-FHE LoRA + vCKKS Receipt"
    summary    := "Confidential LoRA adapter evaluation over C_127^(7) 30-bit RNS limbs with tropical noise guard and vCKKS pre-decrypt receipt; rank-r relinearize_extract (2*d*r*L) cuts key-switching vs full-d ModDown (d^2*L) by d/(2*r) = 80x at d=5120, r=32."
    regime     := "C_127^(7) 30-Bit RNS Matrix-FHE + vCKKS"
    pcsFamily  := .akitaWhiteoutModuleSis
    assumption := .moduleSisRankGe2
    extractor  := .algebraicModuleSisNorm
    params     :=
      [ { name := "hiddenDim", label := "Model hidden dimension d", unit := "dim",
          minVal := 1024, maxVal := 8192, defaultVal := 5120, step := 512 }
      , { name := "loraRank", label := "LoRA bottleneck rank r", unit := "rank",
          minVal := 8, maxVal := 128, defaultVal := 32, step := 8 }
      , { name := "rnsLimbs", label := "30-bit RNS limbs L", unit := "limbs",
          minVal := 4, maxVal := 12, defaultVal := 7, step := 1 }
      , { name := "useRankRelinearize", label := "Rank-r relinearize_extract (1=2*d*r*L, 0=full d^2*L ModDown)", unit := "mode",
          minVal := 0, maxVal := 1, defaultVal := 1, step := 1 }
      ]
    lProblem :=
      { status        := .known
        statement     := "Must read d * r LoRA adapter weights across L 30-bit RNS limbs and verify vCKKS pre-decrypt receipt before plaintext release."
        ioBytesMin    := CostExpr.mul pHidden (CostExpr.mul pRank (CostExpr.mul pLimbs (CostExpr.const 4)))
        ringOpsMin    := CostExpr.mul pHidden (CostExpr.mul pRank pLimbs)
        proofBytesMin := CostExpr.const 16384
        notes         := "Rank-r bottleneck relinearization (2*d*r*L) avoids full-d^2*L ciphertext ModDown key-switching." }
    fClear :=
      { nativeOps         := CostExpr.mul pHidden (CostExpr.mul pRank (CostExpr.const 2))
        memBytesReadWrite := CostExpr.mul pHidden (CostExpr.mul pRank (CostExpr.const 2))
        description       := "Clear BF16/FP16 LoRA low-rank projection x · A · B." }
    cTheory :=
      { baseMuls           := CostExpr.mul pHidden (CostExpr.mul pRank pLimbs)
        extMuls            := CostExpr.ifLt pUseRank (CostExpr.const 1) fullKeySwitch rankKeySwitch
        spongeBlocks       := CostExpr.add (CostExpr.mul pRank pLimbs) (CostExpr.const 64)
        committedBits      := CostExpr.mul pRank (CostExpr.mul pLimbs (CostExpr.const 3810))
        llcDramSweepBytes  := CostExpr.mul pHidden (CostExpr.mul pRank (CostExpr.mul pLimbs (CostExpr.const 4)))
        randomTableTouches := CostExpr.mul pLimbs (CostExpr.const 32)
        proofBytes         := CostExpr.add (CostExpr.const 24576) (CostExpr.mul pLimbs (CostExpr.const 2048))
        verifierMuls       := CostExpr.mul pLimbs (CostExpr.add (CostExpr.mul pRank (CostExpr.const 16)) (CostExpr.const 128))
        verifierHashes     := CostExpr.add (CostExpr.mul pLimbs (CostExpr.const 24)) (CostExpr.const 48)
        rbrErrorLog2       := minCost foldBits queryBits }
    cImpls :=
      [ { provenance          := .targetBudget
          label               := "Aurora C_127^(7) rank-32 relinearize_extract + vCKKS target"
          hardwareId          := "RX6750XT_RADV"
          workSlopRatioMilli  := 1150
          perOpSlopRatioMilli := 1250
          wallUs              := 3400
          proofBytes          := 38912
          notes               := "80x key-switching reduction at d=5120, r=32 (2*d*r = 327,680 vs d^2 = 26,214,400); vCKKS receipt blocks reaction oracles." }
      ] }

/-- Master list of all 9 flagship parametric workload specifications. -/
@[expose] def flagshipWorkloads : List WorkloadSpec :=
  [ workloadShieldedD16Spend
  , workloadSolanaWholeSlot
  , workloadQwen4Mxfp4Moe
  , workloadAul4HoistedTlb
  , workloadLair60HzTurn
  , workloadCryptoAgileMatrix
  , workloadLatticeAkitaWhiteout
  , workloadVoleithPolicyMinibook
  , workloadC127MatrixFheLora
  ]

/-! ## 5. Pure Constructive JSON Serialization (`CostExpr.toJsonString`, `catalogToJsonString`) -/

@[expose] def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _    => String.singleton c

@[expose] def jsonQuote (s : String) : String :=
  let escaped := String.join (s.toList.map jsonEscapeChar)
  "\"" ++ escaped ++ "\""

@[expose] def jsonArray (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

@[expose] def jsonObj (fields : List (String × String)) : String :=
  let pairs := fields.map fun (k, v) => jsonQuote k ++ ":" ++ v
  "{" ++ String.intercalate "," pairs ++ "}"

/-- Serialize a symbolic `CostExpr` AST directly to JSON (consumed 1:1 by the `auroradoc` browser evaluator). -/
@[expose] def CostExpr.toJsonString : CostExpr → String
  | .const v => jsonObj [("op", jsonQuote "const"), ("v", toString v)]
  | .param name => jsonObj [("op", jsonQuote "param"), ("name", jsonQuote name)]
  | .add a b => jsonObj [("op", jsonQuote "add"), ("a", a.toJsonString), ("b", b.toJsonString)]
  | .mul a b => jsonObj [("op", jsonQuote "mul"), ("a", a.toJsonString), ("b", b.toJsonString)]
  | .sub a b => jsonObj [("op", jsonQuote "sub"), ("a", a.toJsonString), ("b", b.toJsonString)]
  | .divCeil a b => jsonObj [("op", jsonQuote "divCeil"), ("a", a.toJsonString), ("b", b.toJsonString)]
  | .pow2 e => jsonObj [("op", jsonQuote "pow2"), ("e", e.toJsonString)]
  | .log2Ceil a => jsonObj [("op", jsonQuote "log2Ceil"), ("a", a.toJsonString)]
  | .max a b => jsonObj [("op", jsonQuote "max"), ("a", a.toJsonString), ("b", b.toJsonString)]
  | .ifLt lhs rhs t e =>
    jsonObj [ ("op", jsonQuote "ifLt")
            , ("lhs", lhs.toJsonString)
            , ("rhs", rhs.toJsonString)
            , ("then", t.toJsonString)
            , ("else", e.toJsonString) ]

@[expose] def ParamSpec.toJsonString (p : ParamSpec) : String :=
  jsonObj [ ("name", jsonQuote p.name)
          , ("label", jsonQuote p.label)
          , ("unit", jsonQuote p.unit)
          , ("minVal", toString p.minVal)
          , ("maxVal", toString p.maxVal)
          , ("defaultVal", toString p.defaultVal)
          , ("step", toString p.step) ]

@[expose] def HardwareProfile.toJsonString (h : HardwareProfile) : String :=
  jsonObj [ ("id", jsonQuote h.id)
          , ("label", jsonQuote h.label)
          , ("category", jsonQuote h.category)
          , ("dramBandwidthGBs", toString h.dramBandwidthGBs)
          , ("l2SramBandwidthGBs", toString h.l2SramBandwidthGBs)
          , ("clmulGops", toString h.clmulGops)
          , ("primeMulGops", toString h.primeMulGops)
          , ("hashMBs", toString h.hashMBs)
          , ("gasOrCuLimit", toString h.gasOrCuLimit)
          , ("clmulGasOrCuCost", toString h.clmulGasOrCuCost)
          , ("hashGasOrCuCost", toString h.hashGasOrCuCost)
          , ("notes", jsonQuote h.notes) ]

@[expose] def LowerBoundSpec.toJsonString (l : LowerBoundSpec) : String :=
  jsonObj [ ("status", jsonQuote l.status.toTag)
          , ("statement", jsonQuote l.statement)
          , ("ioBytesMin", l.ioBytesMin.toJsonString)
          , ("ringOpsMin", l.ringOpsMin.toJsonString)
          , ("proofBytesMin", l.proofBytesMin.toJsonString)
          , ("notes", jsonQuote l.notes) ]

@[expose] def ClearBaselineSpec.toJsonString (f : ClearBaselineSpec) : String :=
  jsonObj [ ("nativeOps", f.nativeOps.toJsonString)
          , ("memBytesReadWrite", f.memBytesReadWrite.toJsonString)
          , ("description", jsonQuote f.description) ]

@[expose] def TheoryCostVector.toJsonString (c : TheoryCostVector) : String :=
  jsonObj [ ("baseMuls", c.baseMuls.toJsonString)
          , ("extMuls", c.extMuls.toJsonString)
          , ("spongeBlocks", c.spongeBlocks.toJsonString)
          , ("committedBits", c.committedBits.toJsonString)
          , ("llcDramSweepBytes", c.llcDramSweepBytes.toJsonString)
          , ("windowDramBytes", (c.windowDramBytes.map CostExpr.toJsonString).getD "null")
          , ("randomTableTouches", c.randomTableTouches.toJsonString)
          , ("proofBytes", c.proofBytes.toJsonString)
          , ("verifierMuls", c.verifierMuls.toJsonString)
          , ("verifierHashes", c.verifierHashes.toJsonString)
          , ("rbrErrorLog2", c.rbrErrorLog2.toJsonString) ]

@[expose] def ImplRecord.toJsonString (r : ImplRecord) : String :=
  jsonObj [ ("provenance", jsonQuote r.provenance.toTag)
          , ("label", jsonQuote r.label)
          , ("hardwareId", jsonQuote r.hardwareId)
          , ("workSlopRatioMilli", toString r.workSlopRatioMilli)
          , ("perOpSlopRatioMilli", toString r.perOpSlopRatioMilli)
          , ("wallUs", toString r.wallUs)
          , ("proofBytes", toString r.proofBytes)
          , ("notes", jsonQuote r.notes) ]

@[expose] def WorkloadSpec.toJsonString (w : WorkloadSpec) : String :=
  jsonObj [ ("id", jsonQuote w.id)
          , ("title", jsonQuote w.title)
          , ("summary", jsonQuote w.summary)
          , ("regime", jsonQuote w.regime)
          , ("pcsFamily", jsonQuote w.pcsFamily.toTag)
          , ("assumption", jsonQuote w.assumption.toTag)
          , ("extractor", jsonQuote w.extractor.toTag)
          , ("params", jsonArray (w.params.map ParamSpec.toJsonString))
          , ("lProblem", w.lProblem.toJsonString)
          , ("fClear", w.fClear.toJsonString)
          , ("spongeBlockBytes", toString (if w.id == workloadQwen4Mxfp4Moe.id then qwen4OpeningRateBytes else 64))
          , ("cTheory", w.cTheory.toJsonString)
          , ("cImpls", jsonArray (w.cImpls.map ImplRecord.toJsonString)) ]

/-- Serialize the complete `costCatalog` JSON object (`hardwareProfiles` + `workloads`). -/
@[expose] def catalogToJsonString : String :=
  jsonObj [ ("hardwareProfiles", jsonArray (hardwareProfiles.map HardwareProfile.toJsonString))
          , ("workloads", jsonArray (flagshipWorkloads.map WorkloadSpec.toJsonString)) ]

/-- **`Aul4` Hoisted TLB Reduction Witness (`aul4_hoisted_tlb_default_reduction`):**
At the default 1024-op / 4-page guest loop, hoisted two-stage TLB cuts total memory/PTE reads from
`16384` down to `1084` (more than 15× reduction). -/
theorem aul4_hoisted_tlb_default_reduction :
    let envHoisted := defaultEnvOf workloadAul4HoistedTlb.params
    let envFull : String → Nat := fun k => if k == "useHoistedTlb" then 0 else envHoisted k
    CostExpr.eval envHoisted workloadAul4HoistedTlb.cTheory.committedBits <
      CostExpr.eval envFull workloadAul4HoistedTlb.cTheory.committedBits := by
  decide

/-- **Lair `JortsKeccak` PQ-Sig Hash/CLMUL Separation (`lair_jorts_cu_strictly_separated`):**
For every `stateUpdates`, toggling `includeJortsPqSig` from `0` to `1` adds `+369` sponge blocks
and `+365` verifier hashes while leaving algebraic `verifierMuls` **strictly invariant** (never
counting Keccak PQ-sig hashes as field `CLMUL`s). -/
theorem lair_jorts_cu_strictly_separated (updates : Nat)
    (envWith envNoJorts : String → Nat)
    (hUpW : envWith "stateUpdates" = updates)
    (hUpN : envNoJorts "stateUpdates" = updates)
    (hJw : envWith "includeJortsPqSig" = 1)
    (hJn : envNoJorts "includeJortsPqSig" = 0) :
    CostExpr.eval envNoJorts workloadLair60HzTurn.cTheory.spongeBlocks + 369 =
      CostExpr.eval envWith workloadLair60HzTurn.cTheory.spongeBlocks ∧
    CostExpr.eval envNoJorts workloadLair60HzTurn.cTheory.verifierHashes + 365 =
      CostExpr.eval envWith workloadLair60HzTurn.cTheory.verifierHashes ∧
    CostExpr.eval envNoJorts workloadLair60HzTurn.cTheory.verifierMuls =
      CostExpr.eval envWith workloadLair60HzTurn.cTheory.verifierMuls := by
  have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
  have h11 : ¬ ((1 : Nat) < 1) := Nat.lt_irrefl 1
  obtain ⟨calls,blocks,_⟩ := Aurora.Protocol.CustodyAndSettlement.JortsProfile.one_transaction_hash_costs
  refine ⟨?_, ?_, ?_⟩
  · simp only [workloadLair60HzTurn, blocks, CostExpr.eval, hUpW, hUpN, hJw, hJn, h01, h11, ↓reduceIte]
    omega
  · simp only [workloadLair60HzTurn, calls, CostExpr.eval, hUpW, hUpN, hJw, hJn, h01, h11, ↓reduceIte]
    omega
  · simp only [workloadLair60HzTurn, CostExpr.eval, hUpW, hUpN]

/-- **Default RBR Security Floor (`all_flagship_workloads_clear_128b_rbr`):**
Every flagship workload clears at least `128` bits of round-by-round security at its default parameters. -/
theorem all_flagship_workloads_clear_128b_rbr :
    flagshipWorkloads.all (fun w =>
      decide (128 ≤ CostExpr.eval (defaultEnvOf w.params) w.cTheory.rbrErrorLog2)) = true := by
  decide

/-- **`Akita + SetupDeferral` Sublinear Verifier Theorem (`akita_setupDeferral_sublinear_verifier`):**
Under `256`-bit extension challenges, `SetupDeferral` keeps verifier field work strictly linear in
`moduleRankKappa` and `logVars` (`64 * κ + 32 * logVars`, independent of $2^{\text{logVars}}$), and
below `2048` multiplies at $2^{28}$ variables (`κ = 4`). -/
theorem akita_setupDeferral_sublinear_verifier (kappa logVars : Nat)
    (env : String → Nat)
    (hChal : env "challengeBits" = 256)
    (hKap : env "moduleRankKappa" = kappa)
    (hLog : env "logVars" = logVars) :
    CostExpr.eval env workloadLatticeAkitaWhiteout.cTheory.verifierMuls =
      kappa * 64 + logVars * 32 := by
  have hOne : natDivCeil 256 256 = 1 := by decide
  simp only [workloadLatticeAkitaWhiteout, CostExpr.eval, hChal, hKap, hLog, hOne]
  omega

/-- **`payPerSupportAjtai` One-Hot Savings Theorem (`payPerSupport_saves_dense_muls`):**
At `logVars = 28` and any rank `kappa ≥ 2`, toggling `usePayPerSupportOneHot = 1` strictly reduces
`baseMuls` compared to a dense $2^{28}$-column matrix-vector commitment. -/
theorem payPerSupport_saves_dense_muls (kappa : Nat) (hKap : 2 ≤ kappa)
    (envSparse envDense : String → Nat)
    (hLogS : envSparse "logVars" = 28)
    (hLogD : envDense "logVars" = 28)
    (hKapS : envSparse "moduleRankKappa" = kappa)
    (hKapD : envDense "moduleRankKappa" = kappa)
    (hModeS : envSparse "usePayPerSupportOneHot" = 1)
    (hModeD : envDense "usePayPerSupportOneHot" = 0) :
    CostExpr.eval envSparse workloadLatticeAkitaWhiteout.cTheory.baseMuls <
      CostExpr.eval envDense workloadLatticeAkitaWhiteout.cTheory.baseMuls := by
  have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
  have h11 : ¬ ((1 : Nat) < 1) := Nat.lt_irrefl 1
  simp only [workloadLatticeAkitaWhiteout, CostExpr.eval, natPow2Capped,
    hLogS, hLogD, hKapS, hKapD, hModeS, hModeD, h01, h11, ↓reduceIte]
  have hConst : 28 * 128 < Nat.pow 2 28 * 4 := by decide
  exact Nat.mul_lt_mul_of_pos_left hConst (by omega)

/-- **`VOLEitH` Mini-Book Beats Merkle Opening Floor (`voleith_minibook_beats_merkle_floor`):**
At default `andRows = 64, secBits = 128`, `VOLEitH QuickSilver` proof size is strictly below
`16,384` bytes and strictly below `workloadShieldedD16Spend`'s default Merkle proof floor. -/
theorem voleith_minibook_beats_merkle_floor :
    let envVole := defaultEnvOf workloadVoleithPolicyMinibook.params
    let envDregg := defaultEnvOf workloadShieldedD16Spend.params
    CostExpr.eval envVole workloadVoleithPolicyMinibook.cTheory.proofBytes < 16384 ∧
    CostExpr.eval envVole workloadVoleithPolicyMinibook.cTheory.proofBytes <
      CostExpr.eval envDregg workloadShieldedD16Spend.cTheory.proofBytes := by
  decide

/-- **Crypto-Agile Matrix Single-Query RBR Collapse Guard (`cryptoAgileMatrix_single_query_rbr_collapse`):**
Wrapping `workloadCryptoAgileMatrix.cTheory.rbrErrorLog2` in `minCost ... proxQueries` ensures
that `proxQueries = 1` collapses `rbrErrorLog2` to at most `1` bit under every backend and
challenge width (never reporting `172`-bit security from 1 query). -/
theorem cryptoAgileMatrix_single_query_rbr_collapse (env : String → Nat)
    (hQ : env "proxQueries" = 1) :
    CostExpr.eval env workloadCryptoAgileMatrix.cTheory.rbrErrorLog2 ≤ 1 := by
  unfold workloadCryptoAgileMatrix
  dsimp only
  exact Nat.le_trans (costExpr_eval_minCost_le_right env _ _)
    (by simp only [CostExpr.eval, hQ]; exact Nat.le_refl 1)

/-- **`C_{127}^{(7)}` Matrix-FHE Rank-`r` Relinearization Savings (`matrixFhe_rank_relinearize_savings`):**
For every hidden dimension `0 < d`, LoRA bottleneck rank `2 * r < d`, and positive RNS limb count
`0 < limbs`, rank-`r` `relinearize_extract` ($2 \cdot d \cdot r \cdot L \cdot 127$) strictly cuts
key-switching work vs full-`d` `ModDown` ($d^2 \cdot L \cdot 127$) by the exact ratio `d / (2 * r)`,
while keeping `baseMuls` identical (`80×` at default `d = 5120, r = 32`). -/
theorem matrixFhe_rank_relinearize_savings (d r limbs : Nat)
    (hd : 0 < d) (h2r : 2 * r < d) (hLimbs : 0 < limbs)
    (envRank envFull : String → Nat)
    (hDR : envRank "hiddenDim" = d)
    (hDF : envFull "hiddenDim" = d)
    (hRR : envRank "loraRank" = r)
    (hRF : envFull "loraRank" = r)
    (hLR : envRank "rnsLimbs" = limbs)
    (hLF : envFull "rnsLimbs" = limbs)
    (hModeR : envRank "useRankRelinearize" = 1)
    (hModeF : envFull "useRankRelinearize" = 0) :
    2 * r * CostExpr.eval envFull workloadC127MatrixFheLora.cTheory.extMuls =
      d * CostExpr.eval envRank workloadC127MatrixFheLora.cTheory.extMuls ∧
    CostExpr.eval envRank workloadC127MatrixFheLora.cTheory.extMuls <
      CostExpr.eval envFull workloadC127MatrixFheLora.cTheory.extMuls ∧
    CostExpr.eval envRank workloadC127MatrixFheLora.cTheory.baseMuls =
      CostExpr.eval envFull workloadC127MatrixFheLora.cTheory.baseMuls := by
  have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
  have h11 : ¬ ((1 : Nat) < 1) := Nat.lt_irrefl 1
  simp only [workloadC127MatrixFheLora, CostExpr.eval,
    hDR, hDF, hRR, hRF, hLR, hLF, hModeR, hModeF, h01, h11, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · ac_rfl
  · have hPosTail : 0 < limbs * 127 := Nat.mul_pos hLimbs (by decide)
    have hPosScale : 0 < d * (limbs * 127) := Nat.mul_pos hd hPosTail
    have hLt := Nat.mul_lt_mul_of_pos_right h2r hPosScale
    have hL : 2 * (d * (r * (limbs * 127))) = (2 * r) * (d * (limbs * 127)) := by ac_rfl
    rw [hL]
    exact hLt

/-- Exact `80×` key-switching savings witness at default `hiddenDim = 5120, loraRank = 32`
(`2 * 5120 * 32 = 327,680` vs `5120^2 = 26,214,400`). -/
theorem matrixFhe_rank_relinearize_80x_default :
    let envRank := defaultEnvOf workloadC127MatrixFheLora.params
    let envFull : String → Nat := fun k => if k == "useRankRelinearize" then 0 else envRank k
    CostExpr.eval envFull workloadC127MatrixFheLora.cTheory.extMuls =
      80 * CostExpr.eval envRank workloadC127MatrixFheLora.cTheory.extMuls := by
  decide

/-- **VOLEitH Mini-Book Dominance (`voleInTheHead_smaller_than_hashBcs_at_minibook`):**
At `logWitnessBits = 13` (a `2^13`-bit `.hid` policy mini-book), `VOLEitH QuickSilver`
(`backendSelect = 1`, zero Merkle auth floor) emits strictly fewer `proofBytes` than `Hash-BCS`
(`backendSelect = 2`) for every assignment of all remaining parameters. -/
theorem voleInTheHead_smaller_than_hashBcs_at_minibook
    (envVole envBcs : String → Nat)
    (hLogV : envVole "logWitnessBits" = 13)
    (hLogB : envBcs "logWitnessBits" = 13)
    (hBackV : envVole "backendSelect" = 1)
    (hBackB : envBcs "backendSelect" = 2) :
    CostExpr.eval envVole workloadCryptoAgileMatrix.cTheory.proofBytes <
      CostExpr.eval envBcs workloadCryptoAgileMatrix.cTheory.proofBytes := by
  have h11 : ¬ ((1 : Nat) < 1) := by decide
  have h12 : (1 : Nat) < 2 := by decide
  have h21 : ¬ ((2 : Nat) < 1) := by decide
  have h22 : ¬ ((2 : Nat) < 2) := by decide
  have h23 : (2 : Nat) < 3 := by decide
  simp only [workloadCryptoAgileMatrix, CostExpr.eval, natDivCeil, natPow2Capped,
    hLogV, hLogB, hBackV, hBackB, h11, h12, h21, h22, h23, ↓reduceIte]
  decide

/-- **Akita+Whiteout Large-Scale Dominance (`akitaWhiteout_flat_proofBytes_beats_hashBcs_at_large_scale`):**
For every `logN ≥ 28`, `Akita+Whiteout` (`backendSelect = 3`) at default Module-SIS rank `κ = 4`
emits strictly fewer `proofBytes` than `Hash-BCS` (`backendSelect = 2`) whose `O(log² N)` Merkle
multiproof grows quadratically. -/
theorem akitaWhiteout_flat_proofBytes_beats_hashBcs_at_large_scale
    (logN : Nat) (hLarge : 28 ≤ logN)
    (envAkita envBcs : String → Nat)
    (hLogA : envAkita "logWitnessBits" = logN)
    (hLogB : envBcs "logWitnessBits" = logN)
    (hBackA : envAkita "backendSelect" = 3)
    (hBackB : envBcs "backendSelect" = 2)
    (hKappaA : envAkita "moduleSisRankKappa" = 4) :
    CostExpr.eval envAkita workloadCryptoAgileMatrix.cTheory.proofBytes <
      CostExpr.eval envBcs workloadCryptoAgileMatrix.cTheory.proofBytes := by
  have h31 : ¬ ((3 : Nat) < 1) := by decide
  have h32 : ¬ ((3 : Nat) < 2) := by decide
  have h33 : ¬ ((3 : Nat) < 3) := by decide
  have h34 : (3 : Nat) < 4 := by decide
  have h21 : ¬ ((2 : Nat) < 1) := by decide
  have h22 : ¬ ((2 : Nat) < 2) := by decide
  have h23 : (2 : Nat) < 3 := by decide
  simp only [workloadCryptoAgileMatrix, CostExpr.eval, hLogA, hLogB, hBackA, hBackB, hKappaA,
    h31, h32, h33, h34, h21, h22, h23, ↓reduceIte]
  have hQuad : 28 * logN ≤ logN * logN := Nat.mul_le_mul_right logN hLarge
  have hScaled : 2688 * logN ≤ logN * (logN * 96) := by
    have h1 : 96 * (28 * logN) ≤ 96 * (logN * logN) := Nat.mul_le_mul_left 96 hQuad
    have h2 : 96 * (28 * logN) = 2688 * logN := by rw [← Nat.mul_assoc]
    have h3 : 96 * (logN * logN) = logN * (logN * 96) := by
      rw [Nat.mul_comm 96 (logN * logN), Nat.mul_assoc]
    rw [h2, h3] at h1
    exact h1
  have hSplit : 2688 * logN = logN * 256 + 2432 * logN := by
    rw [Nat.mul_comm logN 256, ← Nat.add_mul]
  have hConst : 38912 + 4 * 4096 < 32768 + 2432 * logN := by
    have h1 : 2432 * 28 ≤ 2432 * logN := Nat.mul_le_mul_left 2432 hLarge
    have h2 : 38912 + 4 * 4096 < 32768 + 2432 * 28 := by decide
    exact Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h1 32768)
  have hStep1 : 38912 + (4 * 4096 + logN * 256) = (38912 + 4 * 4096) + logN * 256 := by
    rw [Nat.add_assoc]
  have hStep2 : (38912 + 4 * 4096) + logN * 256 < (32768 + 2432 * logN) + logN * 256 :=
    Nat.add_lt_add_right hConst (logN * 256)
  have hStep3 : (32768 + 2432 * logN) + logN * 256 = 32768 + (logN * 256 + 2432 * logN) := by
    rw [Nat.add_assoc, Nat.add_comm (2432 * logN) (logN * 256)]
  rw [hStep1]
  exact Nat.lt_of_lt_of_le (by rw [hStep3, ← hSplit] at hStep2; exact hStep2)
    (Nat.add_le_add_left hScaled 32768)

/-- **Pay-Per-Support Ajtai Sparsity Monotonicity (`payPerSupportAjtai_commit_monotone_in_sparsity`):**
For `Pay-Per-Support One-Hot Ajtai` (`backendSelect = 4`), reducing `hotwireOnesPct` from `s₂` to
`s₁ ≤ s₂` monotonically reduces `cTheory.baseMuls` — and strictly reduces it whenever `s₁ < s₂` —
across every witness scale `logN` and Module-SIS rank `kappa`. -/
theorem payPerSupportAjtai_commit_monotone_in_sparsity
    (logN kappa s₁ s₂ : Nat)
    (env₁ env₂ : String → Nat)
    (hLog₁ : env₁ "logWitnessBits" = logN)
    (hLog₂ : env₂ "logWitnessBits" = logN)
    (hKap₁ : env₁ "moduleSisRankKappa" = kappa)
    (hKap₂ : env₂ "moduleSisRankKappa" = kappa)
    (hBack₁ : env₁ "backendSelect" = 4)
    (hBack₂ : env₂ "backendSelect" = 4)
    (hS₁ : env₁ "hotwireOnesPct" = s₁)
    (hS₂ : env₂ "hotwireOnesPct" = s₂) :
    (s₁ ≤ s₂ →
      CostExpr.eval env₁ workloadCryptoAgileMatrix.cTheory.baseMuls ≤
        CostExpr.eval env₂ workloadCryptoAgileMatrix.cTheory.baseMuls) ∧
    (s₁ < s₂ →
      CostExpr.eval env₁ workloadCryptoAgileMatrix.cTheory.baseMuls <
        CostExpr.eval env₂ workloadCryptoAgileMatrix.cTheory.baseMuls) := by
  have h41 : ¬ ((4 : Nat) < 1) := by decide
  have h42 : ¬ ((4 : Nat) < 2) := by decide
  have h43 : ¬ ((4 : Nat) < 3) := by decide
  have h44 : ¬ ((4 : Nat) < 4) := by decide
  have h45 : (4 : Nat) < 5 := by decide
  simp only [workloadCryptoAgileMatrix, CostExpr.eval, hLog₁, hLog₂, hKap₁, hKap₂,
    hBack₁, hBack₂, hS₁, hS₂, h41, h42, h43, h44, h45, ↓reduceIte]
  have hFactorPos :
      0 < (if 2 ≤ kappa then kappa else 2) *
          (if 1 ≤ natDivCeil (natPow2Capped logN) 100 then natDivCeil (natPow2Capped logN) 100 else 1) := by
    have hK : 0 < (if 2 ≤ kappa then kappa else 2) :=
      if h : 2 ≤ kappa then by simp only [h, ↓reduceIte]; exact Nat.lt_of_lt_of_le (by decide) h
      else by simp only [h, ↓reduceIte]; decide
    have hU : 0 < (if 1 ≤ natDivCeil (natPow2Capped logN) 100 then natDivCeil (natPow2Capped logN) 100 else 1) :=
      if h : 1 ≤ natDivCeil (natPow2Capped logN) 100 then
        by simp only [h, ↓reduceIte]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one h
      else by simp only [h, ↓reduceIte]; exact Nat.zero_lt_one
    exact Nat.mul_pos hK hU
  exact ⟨fun hle => Nat.mul_le_mul_right _ hle,
         fun hlt => Nat.mul_lt_mul_of_pos_right hlt hFactorPos⟩

end Aurora.Core.CostModel

end
