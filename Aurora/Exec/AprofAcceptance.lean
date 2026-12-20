module

public import Aurora.Exec.AprofVerifier
-- The seven-bin accumulator reduces Nat.fold and compacting folds reduce Array.shrink.
import all Init.Data.Nat.Fold
import all Init.Data.Array.Basic
import all Aurora.Core.Syntax
import all Aurora.Prelude.Basic
import all Aurora.Proof.FoldCore.StateRestorationAndSumcheck
import all Aurora.Proof.FoldCore.SealAndHotwire
import all Aurora.Proof.FoldCore.BackendAndBinaryTowers
import all Aurora.Proof.FoldCore.RamAndAccumulator
import all Aurora.Proof.MBP
import all Aurora.Proof.OcpMxfp4AndTopK
import all Aurora.Proof.SplitEqSvoSumcheck
import all Aurora.Proof.MoeFold
import all Aurora.Proof.LatticeBackends
import all Aurora.Protocol.Pool5
-- Closed reductions need the defining modules of generated equality tests and loop workers.
import all Aurora.Exec.Clmul64
import all Aurora.Exec.FieldsSoA.GF64AndGF192
import all Aurora.Exec.FieldsSoA.SoAKernels
import all Aurora.Exec.FastReceiver
import all Aurora.Exec.Clmul4
import all Aurora.Exec.LazyDotWide
import all Aurora.Exec.LazyDotAndClmul4
import all Aurora.Exec.ReedSolomon
import all Aurora.Exec.KeccakBytes
import all Aurora.Exec.KeccakDuplexMerkle.DuplexSponge
import all Aurora.Exec.FlatHeap256
import all Aurora.Exec.KeccakDuplexMerkle.Merkle256AndSteiner
import all Aurora.Exec.Workloads
import all Aurora.Exec.SumcheckAndPcs
import all Aurora.Exec.AprofVerifier
import all Aurora.Exec.ProverInterface
import all Aurora.Target.TwoStratumReceiver

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

public section

namespace Aurora.Exec

open Aurora.Exec.KeccakDuplexMerkle

theorem keccakCompress256_ne_constZero : keccakCompress256 ≠ Aurora.Prelude.constZeroCompress256 := by
  intro he
  have h := congrArg (fun f => (f zeroHash256 zeroHash256).w0) he
  exact absurd h (by decide +kernel)

/- Check each closed execution separately so kernel reduction caches can be reclaimed. -/
set_option Elab.async false

private theorem accepts_1_3 :
    (runProver .w1StagedIsaBlock .voleInTheHeadQuicksilver).accept = true := by
  decide +kernel

private theorem accepts_2_3 :
    (runProver .w2DreggFiJoinSplit .voleInTheHeadQuicksilver).accept = true := by
  decide +kernel

private theorem accepts_3_3 :
    (runProver .w3Mxfp4MicroBlock .voleInTheHeadQuicksilver).accept = true := by
  decide +kernel

private theorem accepts_1_2 :
    (runProver .w1StagedIsaBlock .akitaWhiteoutAjtai).accept = true := by
  decide +kernel

private theorem accepts_2_2 :
    (runProver .w2DreggFiJoinSplit .akitaWhiteoutAjtai).accept = true := by
  decide +kernel

private theorem accepts_3_2 :
    (runProver .w3Mxfp4MicroBlock .akitaWhiteoutAjtai).accept = true := by
  decide +kernel

private theorem accepts_1_1 :
    (runProver .w1StagedIsaBlock .gentleWhirOpeningShipped).accept = true := by
  decide +kernel

private theorem accepts_2_1 :
    (runProver .w2DreggFiJoinSplit .gentleWhirOpeningShipped).accept = true := by
  decide +kernel

private theorem accepts_3_1 :
    (runProver .w3Mxfp4MicroBlock .gentleWhirOpeningShipped).accept = true := by
  decide +kernel

theorem honest_accepts (w : ExecWorkloadId) (m : ExecBackendMode) :
    verifyBytes (encodeAprof (proveWorkload w m)) = true := by
  rw [verify_encoded]
  cases w with
  | w1StagedIsaBlock =>
    cases m with
    | gentleWhirOpeningShipped => exact accepts_1_1
    | akitaWhiteoutAjtai => exact accepts_1_2
    | voleInTheHeadQuicksilver => exact accepts_1_3
  | w2DreggFiJoinSplit =>
    cases m with
    | gentleWhirOpeningShipped => exact accepts_2_1
    | akitaWhiteoutAjtai => exact accepts_2_2
    | voleInTheHeadQuicksilver => exact accepts_2_3
  | w3Mxfp4MicroBlock =>
    cases m with
    | gentleWhirOpeningShipped => exact accepts_3_1
    | akitaWhiteoutAjtai => exact accepts_3_2
    | voleInTheHeadQuicksilver => exact accepts_3_3

theorem verifyBytes_iff_profile (raw : ByteArray) :
    verifyBytes raw = true ↔ ∃ w m, raw = encodeAprof (proveWorkload w m) := by
  constructor
  · exact accepted_profile raw
  · rintro ⟨w,m,rfl⟩
    exact honest_accepts w m

end Aurora.Exec

end
